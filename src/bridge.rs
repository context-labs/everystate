//! Three-way bridge joining spec analysis (`everystate -analyze` / `analyze-sweep`),
//! code-location anchors (inline `\* @code ...` TLA+ comments and/or `-map M.json`),
//! trace probe coverage (`everystate conform -coverage-out`), and optional LCOV / Go coverprofile line coverage.
//!
//! Zero external crates; all file I/O goes through `HostRef` so `wasm32-unknown-unknown --lib`
//! compiles cleanly.
use crate::cli::basename;
use crate::conform::{parse_json, Json};
use crate::host::HostRef;
use std::collections::{HashMap, HashSet};

/// Exit status when `-fail-on divergence` (default) or `any` and >=1 `spec_code_divergence` is found.
pub const EXIT_DIVERGENCE: i32 = 23;
/// Exit status when `-fail-on dead` or `any` and >=1 `dead_code_candidate` is found.
pub const EXIT_DEAD_CANDIDATE: i32 = 24;

pub const USAGE: &str = concat!(
    "everystate bridge - join spec analysis, code anchors, trace coverage, and LCOV / Go coverprofile\n\n",
    "Usage: everystate bridge -analysis A.json [options]\n\n",
    "  -analysis FILE      analysis JSON from `everystate -json -analyze`, `-analyze-out`, or `analyze-sweep`\n",
    "  -spec FILE          TLA+ spec file to scan for inline `\\* @code path:start-end role=... symbol=...` comments\n",
    "                      (repeatable)\n",
    "  -map FILE           external JSON mapping file `[{anchor, file, lines, symbol, role}]` (repeatable)\n",
    "  -trace-cov FILE     trace probe coverage JSON from `everystate conform -coverage-out` (repeatable)\n",
    "  -lcov FILE          LCOV line-coverage file (`SF:` / `DA:`) (repeatable)\n",
    "  -go-cover FILE      Go coverprofile file (`mode: ...`, `file:start.col,end.col stmts count`) (repeatable)\n",
    "  -fail-on MODE       when to exit non-zero: divergence (default, exit 23), dead (exit 24), any, or none\n",
    "  -json               print a single JSON report object\n\n",
    "Roles: transition (default), guard, invariant, defensive, boundary, fault_handler.\n",
    "Exit status: 0 ok, 23 spec_code_divergence, 24 dead_code_candidate, 1 usage/IO error.\n"
);

#[derive(Clone, Copy, PartialEq, Eq)]
enum FailOn {
    Divergence,
    Dead,
    Any,
    None,
}

impl FailOn {
    fn parse(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "divergence" => Some(Self::Divergence),
            "dead" => Some(Self::Dead),
            "any" => Some(Self::Any),
            "none" => Some(Self::None),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
struct ProbeRecord {
    anchor: String,
    kind: String,
    owner: String,
    module: String,
    loc: [u32; 4],
    head_loc: [u32; 4],
    reached: Option<u64>,
    taken: u64,
    yielded: u64,
}

#[derive(Clone, Debug)]
struct FindingRecord {
    kind: String,
    original_kind: Option<String>,
    owner: Option<String>,
    anchor: Option<String>,
    confidence: String,
    caveats: Vec<String>,
}

#[derive(Clone, Debug)]
struct CodeMapping {
    source: String, // "inline" or "map"
    anchor: Option<String>,
    kind_hint: Option<String>,
    spec_module: Option<String>,
    spec_line: Option<u32>,
    spec_is_def_header: bool,
    file: String,
    line_start: u32,
    line_end: u32,
    symbol: Option<String>,
    role: String,
}

#[derive(Clone, Debug, Default)]
struct TraceHit {
    taken: u64,
    yielded: u64,
    traces: Vec<String>,
}

#[derive(Clone, Debug)]
enum CoverageQuery {
    Unmatched,
    UninstrumentedRange,
    Matched {
        total_hits: u64,
    },
    Ambiguous {
        candidates: Vec<String>,
    },
}

#[derive(Clone, Debug)]
struct LineCoverageData {
    /// Normalized source path -> (line_number -> total hits)
    files: HashMap<String, HashMap<u32, u64>>,
}

impl LineCoverageData {
    fn new() -> Self {
        Self { files: HashMap::new() }
    }

    fn parse_lcov(&mut self, text: &str) {
        let mut cur_file: Option<String> = None;
        for raw in text.lines() {
            let line = raw.trim();
            if let Some(sf) = line.strip_prefix("SF:") {
                let p = normalize_path(sf.trim());
                if !p.is_empty() {
                    cur_file = Some(p);
                }
            } else if let Some(da) = line.strip_prefix("DA:") {
                if let Some(ref f) = cur_file {
                    let mut parts = da.split(',');
                    if let (Some(ln_s), Some(hits_s)) = (parts.next(), parts.next()) {
                        if let (Ok(ln), Ok(hits)) = (ln_s.trim().parse::<u32>(), hits_s.trim().parse::<u64>()) {
                            let entry = self.files.entry(f.clone()).or_default();
                            *entry.entry(ln).or_insert(0) = entry.get(&ln).copied().unwrap_or(0).saturating_add(hits);
                        }
                    }
                }
            } else if line == "end_of_record" {
                cur_file = None;
            }
        }
    }

    /// Parses standard Go coverprofile format:
    /// `mode: set|count|atomic`
    /// `file:startLine.startCol,endLine.endCol numStmt count`
    fn parse_go_cover(&mut self, text: &str) -> Result<(), String> {
        let mut saw_mode = false;
        for (idx, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            if let Some(mode_rest) = line.strip_prefix("mode:") {
                let mode = mode_rest.trim();
                if !matches!(mode, "set" | "count" | "atomic") {
                    return Err(format!(
                        "invalid Go coverprofile mode '{}' on line {} (expected set, count, or atomic)",
                        mode,
                        idx + 1
                    ));
                }
                saw_mode = true;
                continue;
            }
            if !saw_mode {
                return Err(format!(
                    "Go coverprofile missing required `mode:` header before line {}: {}",
                    idx + 1,
                    line
                ));
            }
            let Some((rest, count_s)) = line.rsplit_once(char::is_whitespace) else {
                return Err(format!("invalid Go coverprofile line {}: {}", idx + 1, line));
            };
            let Some((loc_part, num_stmt_s)) = rest.trim_end().rsplit_once(char::is_whitespace) else {
                return Err(format!("invalid Go coverprofile line {}: {}", idx + 1, line));
            };
            let Ok(_num_stmt) = num_stmt_s.trim().parse::<u64>() else {
                return Err(format!("invalid statement count on Go coverprofile line {}: {}", idx + 1, line));
            };
            let Ok(count) = count_s.trim().parse::<u64>() else {
                return Err(format!("invalid hit count on Go coverprofile line {}: {}", idx + 1, line));
            };
            let Some((file_raw, span_part)) = loc_part.trim().rsplit_once(':') else {
                return Err(format!("invalid file:range on Go coverprofile line {}: {}", idx + 1, line));
            };
            let Some((start_pos, end_pos)) = span_part.split_once(',') else {
                return Err(format!("invalid line span on Go coverprofile line {}: {}", idx + 1, line));
            };
            let Some((start_line, start_col)) = parse_go_pos(start_pos) else {
                return Err(format!("invalid start line.col on Go coverprofile line {}: {}", idx + 1, line));
            };
            let Some((end_line, end_col)) = parse_go_pos(end_pos) else {
                return Err(format!("invalid end line.col on Go coverprofile line {}: {}", idx + 1, line));
            };
            if (start_line, start_col) > (end_line, end_col) {
                return Err(format!("inverted line.col range on Go coverprofile line {}: {}", idx + 1, line));
            }
            let file = normalize_path(file_raw);
            if file.is_empty() {
                return Err(format!("empty file path on Go coverprofile line {}: {}", idx + 1, line));
            }
            let entry = self.files.entry(file).or_default();
            for ln in start_line..=end_line {
                let cur = entry.entry(ln).or_insert(0);
                *cur = cur.saturating_add(count);
            }
        }
        if !saw_mode {
            return Err("Go coverprofile file is empty or missing required `mode:` header".to_string());
        }
        Ok(())
    }

    fn query_lines(lines: &HashMap<u32, u64>, lo: u32, hi: u32) -> CoverageQuery {
        let mut total_hits: u64 = 0;
        let mut instrumented_lines: usize = 0;
        for (&ln, &h) in lines {
            if ln >= lo && ln <= hi {
                instrumented_lines += 1;
                total_hits = total_hits.saturating_add(h);
            }
        }
        if instrumented_lines == 0 {
            CoverageQuery::UninstrumentedRange
        } else {
            CoverageQuery::Matched { total_hits }
        }
    }

    /// Resolves `file` using exact normalized match first, then longest unique path-segment suffix match.
    /// Absolute requested paths require an exact normalized match (never suffix-matched onto another directory).
    /// If multiple coverage files tie at the longest suffix match, returns `CoverageQuery::Ambiguous`
    /// instead of silently summing unrelated files.
    fn query(&self, file: &str, start: u32, end: u32) -> CoverageQuery {
        let want = normalize_path(file);
        if want.is_empty() {
            return CoverageQuery::Unmatched;
        }
        let (lo, hi) = if start <= end { (start, end) } else { (end, start) };

        // 1. Exact normalized match wins immediately.
        if let Some(lines) = self.files.get(&want) {
            return Self::query_lines(lines, lo, hi);
        }

        // Absolute requested paths must match exactly; never suffix-match `/src/s.go` to `/other/src/s.go`.
        if is_absolute_path(&want) {
            return CoverageQuery::Unmatched;
        }

        // 2. Longest unique path-segment suffix match for relative requested paths.
        let mut best_segs: usize = 0;
        let mut best_matches: Vec<&String> = Vec::new();
        for sf in self.files.keys() {
            if let Some(segs) = suffix_match_segments(sf, &want) {
                if segs > best_segs {
                    best_segs = segs;
                    best_matches.clear();
                    best_matches.push(sf);
                } else if segs == best_segs {
                    best_matches.push(sf);
                }
            }
        }

        match best_matches.len() {
            0 => CoverageQuery::Unmatched,
            1 => Self::query_lines(&self.files[best_matches[0]], lo, hi),
            _ => {
                let mut candidates: Vec<String> = best_matches.into_iter().cloned().collect();
                candidates.sort();
                CoverageQuery::Ambiguous { candidates }
            }
        }
    }
}

fn parse_go_pos(pos: &str) -> Option<(u32, u32)> {
    let (l_s, c_s) = pos.split_once('.')?;
    let line = l_s.parse::<u32>().ok()?;
    let col = c_s.parse::<u32>().ok()?;
    if line == 0 || col == 0 {
        return None;
    }
    Some((line, col))
}

fn is_absolute_path(p: &str) -> bool {
    if p.starts_with('/') {
        return true;
    }
    let b = p.as_bytes();
    b.len() >= 3 && b[0].is_ascii_alphabetic() && b[1] == b':' && b[2] == b'/'
}

fn normalize_path(p: &str) -> String {
    let mut s = p.replace('\\', "/");
    while s.contains("//") {
        s = s.replace("//", "/");
    }
    while let Some(rest) = s.strip_prefix("./") {
        s = rest.to_string();
    }
    while s.contains("/./") {
        s = s.replace("/./", "/");
    }
    while s.len() > 1 && s.ends_with('/') {
        s.pop();
    }
    s
}

/// Matches coverage file path `sf` against relative requested path `want` on a path-segment suffix
/// boundary. Returns the number of matched trailing segments, or `None` if no boundary match exists.
/// Never matches when `want` is absolute, and never suffix-matches an absolute `sf` onto a longer
/// relative `want`.
fn suffix_match_segments(sf: &str, want: &str) -> Option<usize> {
    if is_absolute_path(want) {
        return None;
    }
    let sf_abs = is_absolute_path(sf);
    let sf_trim = sf.trim_start_matches('/');
    let want_trim = want.trim_start_matches('/');
    if sf_trim.is_empty() || want_trim.is_empty() {
        return None;
    }
    let matched = if sf_trim == want_trim {
        true
    } else if sf_trim.len() > want_trim.len()
        && sf_trim.ends_with(want_trim)
        && sf_trim.as_bytes()[sf_trim.len() - want_trim.len() - 1] == b'/'
    {
        true
    } else if !sf_abs
        && want_trim.len() > sf_trim.len()
        && want_trim.ends_with(sf_trim)
        && want_trim.as_bytes()[want_trim.len() - sf_trim.len() - 1] == b'/'
    {
        true
    } else {
        false
    };
    if !matched {
        return None;
    }
    let sf_segs = sf_trim.split('/').filter(|s| !s.is_empty()).count();
    let want_segs = want_trim.split('/').filter(|s| !s.is_empty()).count();
    Some(sf_segs.min(want_segs))
}

fn json_field<'a>(j: &'a Json, key: &str) -> Option<&'a Json> {
    if let Json::Obj(fields) = j {
        fields.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    } else {
        None
    }
}

fn json_str<'a>(j: &'a Json, key: &str) -> Option<&'a str> {
    match json_field(j, key) {
        Some(Json::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

fn json_u64(j: &Json, key: &str) -> Option<u64> {
    match json_field(j, key) {
        Some(Json::Int(n)) if *n >= 0 => Some(*n as u64),
        _ => None,
    }
}

fn json_bool(j: &Json, key: &str) -> Option<bool> {
    match json_field(j, key) {
        Some(Json::Bool(b)) => Some(*b),
        _ => None,
    }
}

fn json_loc(j: &Json, key: &str) -> [u32; 4] {
    if let Some(Json::Arr(a)) = json_field(j, key) {
        if a.len() == 4 {
            let mut out = [0u32; 4];
            for (i, v) in a.iter().enumerate() {
                if let Json::Int(n) = v {
                    out[i] = (*n).max(0) as u32;
                }
            }
            return out;
        }
    }
    [0, 0, 0, 0]
}

fn json_str_list(j: &Json, key: &str) -> Vec<String> {
    match json_field(j, key) {
        Some(Json::Arr(a)) => a
            .iter()
            .filter_map(|v| match v {
                Json::Str(s) => Some(s.clone()),
                _ => None,
            })
            .collect(),
        _ => vec![],
    }
}

struct AnalysisInput {
    mode: Option<String>,
    exhaustive: bool,
    sweep_confirmed: bool,
    caveats: Vec<String>,
    probes: Vec<ProbeRecord>,
    findings: Vec<FindingRecord>,
}

fn load_analysis(root: &Json) -> Result<AnalysisInput, String> {
    // Accept either `{"analysis": {...}}` (everystate -json -analyze) or a top-level analysis/sweep object.
    let obj = match json_field(root, "analysis") {
        Some(a @ Json::Obj(_)) => a,
        _ => root,
    };
    if !matches!(obj, Json::Obj(_)) {
        return Err("analysis JSON must be an object".to_string());
    }
    let mode = json_str(obj, "mode").map(|s| s.to_string());
    let exhaustive = json_bool(obj, "exhaustive").unwrap_or(true);
    let sweep_confirmed = json_bool(obj, "sweepConfirmed").unwrap_or(false);
    let caveats = json_str_list(obj, "caveats");

    let mut probes = Vec::new();
    if let Some(Json::Arr(arr)) = json_field(obj, "probes") {
        for p in arr {
            let Some(anchor) = json_str(p, "anchor") else { continue };
            probes.push(ProbeRecord {
                anchor: anchor.to_string(),
                kind: json_str(p, "kind").unwrap_or("unknown").to_string(),
                owner: json_str(p, "owner").unwrap_or("").to_string(),
                module: json_str(p, "module").unwrap_or("").to_string(),
                loc: json_loc(p, "loc"),
                head_loc: json_loc(p, "headLoc"),
                reached: json_u64(p, "reached"),
                taken: json_u64(p, "taken").unwrap_or(0),
                yielded: json_u64(p, "yielded").unwrap_or(0),
            });
        }
    }

    let mut findings = Vec::new();
    if let Some(Json::Arr(arr)) = json_field(obj, "findings") {
        for f in arr {
            let Some(kind) = json_str(f, "kind") else { continue };
            findings.push(FindingRecord {
                kind: kind.to_string(),
                original_kind: json_str(f, "originalKind").map(|s| s.to_string()),
                owner: json_str(f, "owner").map(|s| s.to_string()),
                anchor: json_str(f, "probeAnchor")
                    .or_else(|| json_str(f, "anchor"))
                    .map(|s| s.to_string()),
                confidence: json_str(f, "confidence").unwrap_or("bounded").to_string(),
                caveats: json_str_list(f, "caveats"),
            });
        }
    }

    Ok(AnalysisInput { mode, exhaustive, sweep_confirmed, caveats, probes, findings })
}

/// Parses a `path:start-end` or `path:line` specifier.
fn parse_file_lines(spec: &str) -> Option<(String, u32, u32)> {
    // Find the last ':' that precedes digits (handles Windows drive letters like C:/foo.rs:10-20).
    let colon = spec.rfind(':')?;
    let file = &spec[..colon];
    let range = &spec[colon + 1..];
    if file.is_empty() || range.is_empty() {
        return None;
    }
    if let Some((a, b)) = range.split_once('-') {
        let s = a.parse::<u32>().ok()?;
        let e = b.parse::<u32>().ok()?;
        Some((normalize_path(file), s, e))
    } else {
        let s = range.parse::<u32>().ok()?;
        Some((normalize_path(file), s, s))
    }
}

/// Scans a TLA+ source file for TLC-compatible `\* @code path/file:start-end role=... symbol=...` comments.
fn scan_spec_annotations(spec_path: &str, text: &str) -> Vec<CodeMapping> {
    let lines: Vec<&str> = text.lines().collect();
    let mut module_name = basename(spec_path, ".tla").to_string();
    for line in &lines {
        let t = line.trim();
        if let Some(idx) = t.find("MODULE ") {
            let after = t[idx + "MODULE ".len()..].trim();
            if let Some(nm) = after.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').next() {
                if !nm.is_empty() {
                    module_name = nm.to_string();
                    break;
                }
            }
        }
    }

    // Collect parsed @code annotations with whether they were trailing on a code line or standalone comments.
    struct Pending {
        line_idx: usize, // 0-based
        trailing: bool,
        file: String,
        line_start: u32,
        line_end: u32,
        role: String,
        symbol: Option<String>,
        anchor: Option<String>,
        kind_hint: Option<String>,
    }

    let mut pending: Vec<Pending> = Vec::new();
    for (idx, raw) in lines.iter().enumerate() {
        let Some(cpos) = raw.find("\\*") else { continue };
        let before = raw[..cpos].trim();
        let comment = raw[cpos + 2..].trim();
        let Some(at_pos) = comment.find("@code") else { continue };
        let after_tag = comment[at_pos + "@code".len()..].trim();
        if after_tag.is_empty() {
            continue;
        }
        let mut tokens = after_tag.split_whitespace();
        let Some(first) = tokens.next() else { continue };
        let Some((file, line_start, line_end)) = parse_file_lines(first) else { continue };
        let mut role = "transition".to_string();
        let mut symbol: Option<String> = None;
        let mut anchor: Option<String> = None;
        let mut kind_hint: Option<String> = None;
        for tok in tokens {
            if let Some(v) = tok.strip_prefix("role=") {
                if !v.is_empty() {
                    role = v.to_ascii_lowercase();
                }
            } else if let Some(v) = tok.strip_prefix("symbol=") {
                if !v.is_empty() {
                    symbol = Some(v.to_string());
                }
            } else if let Some(v) = tok.strip_prefix("anchor=") {
                if !v.is_empty() {
                    anchor = Some(v.to_string());
                }
            } else if let Some(v) = tok.strip_prefix("kind=") {
                if !v.is_empty() {
                    kind_hint = Some(v.to_ascii_lowercase());
                }
            }
        }
        pending.push(Pending {
            line_idx: idx,
            trailing: !before.is_empty(),
            file,
            line_start,
            line_end,
            role,
            symbol,
            anchor,
            kind_hint,
        });
    }

    let is_def_header = |s: &str| -> bool {
        let code = match s.find("\\*") {
            Some(i) => &s[..i],
            None => s,
        };
        code.contains("==")
    };

    let mut out = Vec::new();
    for p in pending {
        let target_idx = if p.trailing {
            p.line_idx
        } else {
            // Find the next non-blank, non-comment TLA+ line.
            let mut j = p.line_idx + 1;
            while j < lines.len() {
                let t = lines[j].trim();
                if t.is_empty() || t.starts_with("\\*") {
                    j += 1;
                } else {
                    break;
                }
            }
            if j < lines.len() { j } else { p.line_idx }
        };
        let target_line = (target_idx + 1) as u32;
        let header = lines.get(target_idx).is_some_and(|l| is_def_header(l));
        out.push(CodeMapping {
            source: "inline".to_string(),
            anchor: p.anchor,
            kind_hint: p.kind_hint,
            spec_module: Some(module_name.clone()),
            spec_line: Some(target_line),
            spec_is_def_header: header,
            file: p.file,
            line_start: p.line_start,
            line_end: p.line_end,
            symbol: p.symbol,
            role: p.role,
        });
    }
    out
}

fn parse_map_lines(obj: &Json) -> Result<(u32, u32), String> {
    if let Some(v) = json_field(obj, "lines") {
        match v {
            Json::Arr(a) if a.len() == 2 => {
                let s = match a[0] {
                    Json::Int(n) if n >= 0 => n as u32,
                    _ => return Err("mapping `lines` array must contain non-negative integers".to_string()),
                };
                let e = match a[1] {
                    Json::Int(n) if n >= 0 => n as u32,
                    _ => return Err("mapping `lines` array must contain non-negative integers".to_string()),
                };
                return Ok((s, e));
            }
            Json::Arr(a) if a.len() == 1 => {
                if let Json::Int(n) = a[0] {
                    if n >= 0 {
                        return Ok((n as u32, n as u32));
                    }
                }
                return Err("mapping `lines` array must contain non-negative integers".to_string());
            }
            Json::Int(n) if *n >= 0 => return Ok((*n as u32, *n as u32)),
            Json::Str(s) => {
                if let Some((a, b)) = s.split_once('-') {
                    let s1 = a.trim().parse::<u32>().map_err(|_| format!("invalid lines range '{}'", s))?;
                    let s2 = b.trim().parse::<u32>().map_err(|_| format!("invalid lines range '{}'", s))?;
                    return Ok((s1, s2));
                }
                let n = s.trim().parse::<u32>().map_err(|_| format!("invalid line number '{}'", s))?;
                return Ok((n, n));
            }
            _ => return Err("mapping `lines` must be [start, end], \"start-end\", or an integer".to_string()),
        }
    }
    let s = json_u64(obj, "lineStart").or_else(|| json_u64(obj, "line")).unwrap_or(0) as u32;
    let e = json_u64(obj, "lineEnd").unwrap_or(s as u64) as u32;
    Ok((s, e))
}

fn load_map_json(j: &Json) -> Result<Vec<CodeMapping>, String> {
    let arr = match j {
        Json::Arr(a) => a,
        Json::Obj(_) => match json_field(j, "mappings") {
            Some(Json::Arr(a)) => a,
            _ => return Err("mapping JSON must be an array or an object with a `mappings` array".to_string()),
        },
        _ => return Err("mapping JSON must be an array or object".to_string()),
    };
    let mut out = Vec::new();
    for item in arr {
        let Some(anchor) = json_str(item, "anchor") else {
            return Err("each mapping entry must have a string `anchor`".to_string());
        };
        let Some(file) = json_str(item, "file") else {
            return Err("each mapping entry must have a string `file`".to_string());
        };
        let (line_start, line_end) = parse_map_lines(item)?;
        let role = json_str(item, "role").unwrap_or("transition").to_ascii_lowercase();
        let symbol = json_str(item, "symbol").map(|s| s.to_string());
        let kind_hint = json_str(item, "kind").map(|s| s.to_ascii_lowercase());
        out.push(CodeMapping {
            source: "map".to_string(),
            anchor: Some(anchor.to_string()),
            kind_hint,
            spec_module: None,
            spec_line: None,
            spec_is_def_header: false,
            file: normalize_path(file),
            line_start,
            line_end,
            symbol,
            role,
        });
    }
    Ok(out)
}

#[derive(Default)]
struct TraceCoverageHits {
    by_anchor_owner: HashMap<(String, String), TraceHit>,
    by_anchor_only: HashMap<String, TraceHit>,
}

impl TraceCoverageHits {
    fn lookup(&self, p: &ProbeRecord, anchor_counts: &HashMap<String, usize>) -> u64 {
        if !p.owner.is_empty() {
            if let Some(h) = self.by_anchor_owner.get(&(p.anchor.clone(), p.owner.clone())) {
                return h.taken;
            }
        }
        // Only fall back to anchor-only trace hits (legacy JSON without `owner`) when this probe's
        // anchor is unique across the analysis so colliding anchors never share coverage credit.
        if anchor_counts.get(&p.anchor).copied().unwrap_or(0) == 1 {
            if let Some(h) = self.by_anchor_only.get(&p.anchor) {
                return h.taken;
            }
        }
        0
    }
}

fn load_trace_cov(j: &Json, fallback_name: &str, hits: &mut TraceCoverageHits) -> Result<(), String> {
    let trace_name = json_str(j, "trace").unwrap_or(fallback_name).to_string();
    let status = json_str(j, "status");
    let ok = json_bool(j, "ok");
    let ambiguous = json_bool(j, "ambiguous").unwrap_or(false);
    let ambiguous_steps = json_u64(j, "ambiguousSteps").unwrap_or(0);
    let max_candidates = json_u64(j, "maxCandidates").unwrap_or(1);
    let candidates = json_u64(j, "candidates").unwrap_or(1);

    if ok == Some(false) {
        let st = status.unwrap_or("failed");
        return Err(format!(
            "trace coverage file {} failed conformance (ok=false, status={}) and cannot certify coverage",
            fallback_name, st
        ));
    }
    if let Some(st) = status {
        if st == "ambiguous" {
            return Err(format!(
                "trace coverage file {} is ambiguous (status=ambiguous) and cannot certify coverage",
                fallback_name
            ));
        }
        if st != "conforms" && st != "ok" {
            return Err(format!(
                "trace coverage file {} failed conformance (status={}) and cannot certify coverage",
                fallback_name, st
            ));
        }
    } else if ok != Some(true) {
        return Err(format!(
            "trace coverage file {} is missing conformance status (`status: \"conforms\"` or `ok: true`) and cannot certify coverage",
            fallback_name
        ));
    }
    if ambiguous || ambiguous_steps > 0 || max_candidates > 1 || candidates > 1 {
        return Err(format!(
            "trace coverage file {} is ambiguous (ambiguous={}, ambiguousSteps={}, maxCandidates={}, candidates={}) and cannot certify coverage",
            fallback_name, ambiguous, ambiguous_steps, max_candidates, candidates
        ));
    }

    let Some(Json::Arr(probes)) = json_field(j, "probes") else {
        return Err(format!("trace coverage file {} has no `probes` array", fallback_name));
    };
    for p in probes {
        let Some(anchor) = json_str(p, "anchor") else { continue };
        let owner = json_str(p, "owner").unwrap_or("");
        let taken = json_u64(p, "taken").unwrap_or(0);
        let yielded = json_u64(p, "yielded").unwrap_or(0);
        if taken > 0 || yielded > 0 {
            let entry = if !owner.is_empty() {
                hits.by_anchor_owner.entry((anchor.to_string(), owner.to_string())).or_default()
            } else {
                hits.by_anchor_only.entry(anchor.to_string()).or_default()
            };
            entry.taken = entry.taken.saturating_add(taken);
            entry.yielded = entry.yielded.saturating_add(yielded);
            if !entry.traces.contains(&trace_name) {
                entry.traces.push(trace_name.clone());
            }
        }
    }
    Ok(())
}

/// Resolves a `CodeMapping` to the best matching probe index in `analysis.probes`, if any.
fn resolve_probe_index(m: &CodeMapping, probes: &[ProbeRecord]) -> Option<usize> {
    if let Some(ref anchor) = m.anchor {
        // 1. Exact anchor match.
        if let Some(i) = probes.iter().position(|p| p.anchor == *anchor) {
            return Some(i);
        }
        // 1b. Legacy action anchor fallback (without `:{owner}` suffix), ONLY when unique across
        // all probes so shared-line collisions never cross-match ambiguously.
        let base_matches: Vec<usize> = probes
            .iter()
            .enumerate()
            .filter(|(_, p)| {
                if !p.owner.is_empty() {
                    let suffix = format!(":{}", p.owner);
                    if let Some(base) = p.anchor.strip_suffix(&suffix) {
                        return base == *anchor;
                    }
                }
                false
            })
            .map(|(i, _)| i)
            .collect();
        if base_matches.len() == 1 {
            return Some(base_matches[0]);
        }
        if base_matches.len() > 1 {
            return None;
        }
        // 2. Match by owner + optional kind_hint (preferring `action` probe when kind_hint is absent).
        if let Some(ref kh) = m.kind_hint {
            if let Some(i) = probes.iter().position(|p| p.owner == *anchor && p.kind == *kh) {
                return Some(i);
            }
        }
        if let Some(i) = probes.iter().position(|p| p.owner == *anchor && p.kind == "action") {
            return Some(i);
        }
        if let Some(i) = probes.iter().position(|p| p.owner == *anchor) {
            return Some(i);
        }
    }

    let line = m.spec_line?;
    let mod_ok = |p: &ProbeRecord| match &m.spec_module {
        Some(mm) => p.module == *mm,
        None => true,
    };

    let span_size = |loc: [u32; 4]| -> u64 {
        let dl = loc[2].saturating_sub(loc[0]) as u64;
        let dc = loc[3].saturating_sub(loc[1]) as u64;
        dl * 10_000 + dc
    };

    // Candidates starting on `line` (by `loc[0]` or `head_loc[0]`).
    let mut starts: Vec<usize> = probes
        .iter()
        .enumerate()
        .filter(|(_, p)| mod_ok(p) && (p.loc[0] == line || p.head_loc[0] == line))
        .map(|(i, _)| i)
        .collect();

    if let Some(ref kh) = m.kind_hint {
        let filtered: Vec<usize> = starts.iter().copied().filter(|&i| probes[i].kind == *kh).collect();
        if !filtered.is_empty() {
            starts = filtered;
        }
    }

    if !starts.is_empty() {
        // If annotation is on a `Def ==` header line without a specific non-action kind hint, prefer the `action` probe.
        if m.spec_is_def_header && m.kind_hint.is_none() {
            if let Some(&ai) = starts.iter().find(|&&i| probes[i].kind == "action") {
                return Some(ai);
            }
        }
        // Otherwise prefer non-action branch/arm/guard probes starting on this line, narrowest span first.
        let non_action: Vec<usize> = starts.iter().copied().filter(|&i| probes[i].kind != "action").collect();
        let pool = if !non_action.is_empty() && m.kind_hint.as_deref() != Some("action") {
            non_action
        } else {
            starts
        };
        return pool.into_iter().min_by_key(|&i| (span_size(probes[i].loc), i));
    }

    // Fallback: narrowest probe whose span contains `line`.
    let mut containing: Vec<usize> = probes
        .iter()
        .enumerate()
        .filter(|(_, p)| mod_ok(p) && p.loc[0] > 0 && p.loc[0] <= line && line <= p.loc[2])
        .map(|(i, _)| i)
        .collect();
    if let Some(ref kh) = m.kind_hint {
        let filtered: Vec<usize> = containing.iter().copied().filter(|&i| probes[i].kind == *kh).collect();
        if !filtered.is_empty() {
            containing = filtered;
        }
    }
    if !containing.is_empty() {
        return containing.into_iter().min_by_key(|&i| (span_size(probes[i].loc), i));
    }
    None
}

fn is_unreachable_dead_finding_kind(kind: &str) -> bool {
    matches!(kind, "dead_action" | "dead_branch" | "shadowed_case_arm")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProbeSpecStatus {
    Live,
    Dead,
    Fruitless,
}

fn is_defensive_role(role: &str) -> bool {
    matches!(role, "defensive" | "boundary" | "fault_handler")
}

struct BridgeItem {
    verdict: &'static str,
    severity: &'static str,
    suppressed: bool,
    spec_status: &'static str,
    spec_confidence: String,
    anchor: Option<String>,
    owner: Option<String>,
    probe_kind: Option<String>,
    file: Option<String>,
    lines: Option<(u32, u32)>,
    symbol: Option<String>,
    role: String,
    source: String,
    trace_hits: u64,
    code_hits: u64,
    lcov_matched: bool,
    finding_kind: Option<String>,
    caveats: Vec<String>,
    message: String,
}

impl BridgeItem {
    fn to_json(&self) -> Json {
        let mut fields: Vec<(String, Json)> = vec![
            ("verdict".into(), Json::Str(self.verdict.to_string())),
            ("severity".into(), Json::Str(self.severity.to_string())),
            ("suppressed".into(), Json::Bool(self.suppressed)),
            ("specStatus".into(), Json::Str(self.spec_status.to_string())),
            ("specConfidence".into(), Json::Str(self.spec_confidence.clone())),
            ("role".into(), Json::Str(self.role.clone())),
            ("source".into(), Json::Str(self.source.clone())),
            ("traceHits".into(), Json::Int(self.trace_hits as i64)),
            ("codeHits".into(), Json::Int(self.code_hits as i64)),
            ("lcovMatched".into(), Json::Bool(self.lcov_matched)),
        ];
        if let Some(a) = &self.anchor {
            fields.push(("anchor".into(), Json::Str(a.clone())));
        }
        if let Some(o) = &self.owner {
            fields.push(("owner".into(), Json::Str(o.clone())));
        }
        if let Some(k) = &self.probe_kind {
            fields.push(("probeKind".into(), Json::Str(k.clone())));
        }
        if let Some(f) = &self.file {
            fields.push(("file".into(), Json::Str(f.clone())));
        }
        if let Some((s, e)) = self.lines {
            fields.push(("lines".into(), Json::Arr(vec![Json::Int(s as i64), Json::Int(e as i64)])));
        }
        if let Some(sym) = &self.symbol {
            fields.push(("symbol".into(), Json::Str(sym.clone())));
        }
        if let Some(fk) = &self.finding_kind {
            fields.push(("findingKind".into(), Json::Str(fk.clone())));
        }
        fields.push((
            "caveats".into(),
            Json::Arr(self.caveats.iter().map(|c| Json::Str(c.clone())).collect()),
        ));
        fields.push(("message".into(), Json::Str(self.message.clone())));
        Json::Obj(fields)
    }
}

fn push_caveat(caveats: &mut Vec<String>, tag: &str) {
    if !caveats.iter().any(|c| c == tag) {
        caveats.push(tag.to_string());
    }
}

fn is_lossy_analysis_caveat(c: &str) -> bool {
    matches!(
        c,
        "view_lossy"
            | "symmetry_reduction"
            | "constraint_truncated"
            | "partial_run"
            | "simulated"
            | "missing_probe_instrumentation"
    )
}

fn is_hard_dead_caveat(c: &str) -> bool {
    is_lossy_analysis_caveat(c)
        || matches!(
            c,
            "non_distinct_configs"
                | "pcal_generated"
                | "ambiguous_coverage_path"
                | "coverage_unmatched"
                | "uninstrumented_range"
        )
}

fn probe_missing_instrumentation(probe: &ProbeRecord, analysis: &AnalysisInput) -> bool {
    if analysis.mode.as_deref() == Some("static") {
        return true;
    }
    let all_probes_unreached = !analysis.probes.is_empty()
        && analysis
            .probes
            .iter()
            .all(|p| p.reached.unwrap_or(0) == 0 && p.taken == 0 && p.yielded == 0);
    if all_probes_unreached {
        return true;
    }
    probe.kind == "action" && probe.reached.unwrap_or(0) == 0 && probe.taken == 0 && probe.yielded == 0
}

fn finding_matches_probe_owner(f: &FindingRecord, probe: &ProbeRecord) -> bool {
    match &f.owner {
        Some(fo) if !fo.is_empty() && !probe.owner.is_empty() => fo == &probe.owner,
        _ => true,
    }
}

/// Evaluates whether a probe is live, unreachable-dead, or fruitless (taken > 0, yielded == 0) in
/// the spec analysis, returning `(status, confidence, finding_kind, caveats, missing_instrumentation)`.
fn probe_spec_state(
    probe: &ProbeRecord,
    analysis: &AnalysisInput,
    findings_by_anchor: &HashMap<String, Vec<usize>>,
) -> (ProbeSpecStatus, String, Option<String>, Vec<String>, bool) {
    let missing_inst = probe_missing_instrumentation(probe, analysis);
    let dead_by_counter = probe.taken == 0 || (probe.kind == "action" && probe.yielded == 0);

    if let Some(indices) = findings_by_anchor.get(&probe.anchor) {
        for &idx in indices {
            let f = &analysis.findings[idx];
            if !finding_matches_probe_owner(f, probe) {
                continue;
            }
            let effective_kind = f.original_kind.as_deref().unwrap_or(f.kind.as_str());
            if (f.kind == "fruitless_branch" || effective_kind == "fruitless_branch") && probe.taken > 0 {
                let mut caveats = f.caveats.clone();
                for c in &analysis.caveats {
                    push_caveat(&mut caveats, c);
                }
                if missing_inst {
                    push_caveat(&mut caveats, "missing_probe_instrumentation");
                }
                return (ProbeSpecStatus::Fruitless, f.confidence.clone(), Some(f.kind.clone()), caveats, missing_inst);
            }
            // Only treat a probe as dead/unexercised when its counters confirm it was not taken
            // (so e.g. a simulated `always_true_guard` with `taken > 0` is never marked unexercised).
            let is_dead_finding = is_unreachable_dead_finding_kind(effective_kind)
                || (f.kind == "unexercised_in_partial_run" && f.original_kind.is_none());
            if dead_by_counter && is_dead_finding {
                let mut caveats = f.caveats.clone();
                for c in &analysis.caveats {
                    push_caveat(&mut caveats, c);
                }
                if missing_inst {
                    push_caveat(&mut caveats, "missing_probe_instrumentation");
                }
                return (ProbeSpecStatus::Dead, f.confidence.clone(), Some(f.kind.clone()), caveats, missing_inst);
            }
        }
    }
    // Even if findings were filtered (e.g., mode=branches vs guards), inspect probe counters directly.
    if dead_by_counter {
        let conf = if !analysis.exhaustive {
            "partial".to_string()
        } else if analysis.sweep_confirmed {
            "sweep_confirmed".to_string()
        } else {
            "bounded".to_string()
        };
        let mut caveats = Vec::new();
        for c in &analysis.caveats {
            push_caveat(&mut caveats, c);
        }
        if !analysis.exhaustive {
            push_caveat(&mut caveats, "partial_run");
        } else if !analysis.sweep_confirmed {
            push_caveat(&mut caveats, "bounded_model");
        }
        if missing_inst {
            push_caveat(&mut caveats, "missing_probe_instrumentation");
        }
        return (ProbeSpecStatus::Dead, conf, None, caveats, missing_inst);
    }
    let conf = if !analysis.exhaustive {
        "partial".to_string()
    } else if analysis.sweep_confirmed {
        "sweep_confirmed".to_string()
    } else {
        "bounded".to_string()
    };
    (ProbeSpecStatus::Live, conf, None, vec![], missing_inst)
}

/// CLI entrypoint for `everystate bridge ...` (arguments after `bridge`).
pub fn run_cli(argv: &[String], host: HostRef) -> i32 {
    let mut analysis_path: Option<String> = None;
    let mut spec_paths: Vec<String> = Vec::new();
    let mut map_paths: Vec<String> = Vec::new();
    let mut trace_cov_paths: Vec<String> = Vec::new();
    let mut lcov_paths: Vec<String> = Vec::new();
    let mut go_cover_paths: Vec<String> = Vec::new();
    let mut fail_on = FailOn::Divergence;
    let mut json = false;

    let usage_err = |msg: &str| -> i32 {
        host.print(&format!("Error: {}\n\n{}", msg, USAGE));
        1
    };

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-analysis" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => analysis_path = Some(v.clone()),
                    None => return usage_err("-analysis requires a file path"),
                }
            }
            "-spec" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => spec_paths.push(v.clone()),
                    None => return usage_err("-spec requires a file path"),
                }
            }
            "-map" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => map_paths.push(v.clone()),
                    None => return usage_err("-map requires a file path"),
                }
            }
            "-trace-cov" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => trace_cov_paths.push(v.clone()),
                    None => return usage_err("-trace-cov requires a file path"),
                }
            }
            "-lcov" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => lcov_paths.push(v.clone()),
                    None => return usage_err("-lcov requires a file path"),
                }
            }
            "-go-cover" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => go_cover_paths.push(v.clone()),
                    None => return usage_err("-go-cover requires a file path"),
                }
            }
            "-fail-on" => {
                i += 1;
                match argv.get(i).and_then(|v| FailOn::parse(v)) {
                    Some(f) => fail_on = f,
                    None => return usage_err("-fail-on expects divergence|dead|any|none"),
                }
            }
            "-json" => json = true,
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            _ if a.starts_with('-') => return usage_err(&format!("unknown option {}", a)),
            _ => return usage_err(&format!("unexpected argument {}", a)),
        }
        i += 1;
    }

    let analysis_file = match analysis_path {
        Some(p) => p,
        None => return usage_err("missing required -analysis FILE"),
    };

    let analysis_bytes = match host.read_file(&analysis_file) {
        Ok(b) => b,
        Err(e) => {
            host.print(&format!("Error: cannot read analysis file {}: {}\n", analysis_file, e));
            return 1;
        }
    };
    let analysis_json = match parse_json(&String::from_utf8_lossy(&analysis_bytes)) {
        Ok(j) => j,
        Err(e) => {
            host.print(&format!("Error: invalid JSON in {}: {}\n", analysis_file, e.message));
            return 1;
        }
    };
    let analysis = match load_analysis(&analysis_json) {
        Ok(a) => a,
        Err(e) => {
            host.print(&format!("Error: {}: {}\n", analysis_file, e));
            return 1;
        }
    };

    let mut mappings: Vec<CodeMapping> = Vec::new();
    for sp in &spec_paths {
        let bytes = match host.read_file(sp) {
            Ok(b) => b,
            Err(e) => {
                host.print(&format!("Error: cannot read spec file {}: {}\n", sp, e));
                return 1;
            }
        };
        mappings.extend(scan_spec_annotations(sp, &String::from_utf8_lossy(&bytes)));
    }
    for mp in &map_paths {
        let bytes = match host.read_file(mp) {
            Ok(b) => b,
            Err(e) => {
                host.print(&format!("Error: cannot read mapping file {}: {}\n", mp, e));
                return 1;
            }
        };
        let j = match parse_json(&String::from_utf8_lossy(&bytes)) {
            Ok(j) => j,
            Err(e) => {
                host.print(&format!("Error: invalid JSON in {}: {}\n", mp, e.message));
                return 1;
            }
        };
        match load_map_json(&j) {
            Ok(ms) => mappings.extend(ms),
            Err(e) => {
                host.print(&format!("Error: {}: {}\n", mp, e));
                return 1;
            }
        }
    }

    let mut trace_hits = TraceCoverageHits::default();
    for tp in &trace_cov_paths {
        let bytes = match host.read_file(tp) {
            Ok(b) => b,
            Err(e) => {
                host.print(&format!("Error: cannot read trace coverage file {}: {}\n", tp, e));
                return 1;
            }
        };
        let j = match parse_json(&String::from_utf8_lossy(&bytes)) {
            Ok(j) => j,
            Err(e) => {
                host.print(&format!("Error: invalid JSON in {}: {}\n", tp, e.message));
                return 1;
            }
        };
        if let Err(e) = load_trace_cov(&j, tp, &mut trace_hits) {
            host.print(&format!("Error: {}\n", e));
            return 1;
        }
    }

    let has_code_cov = !lcov_paths.is_empty() || !go_cover_paths.is_empty();
    let mut line_cov = LineCoverageData::new();
    for lp in &lcov_paths {
        let bytes = match host.read_file(lp) {
            Ok(b) => b,
            Err(e) => {
                host.print(&format!("Error: cannot read LCOV file {}: {}\n", lp, e));
                return 1;
            }
        };
        line_cov.parse_lcov(&String::from_utf8_lossy(&bytes));
    }
    for gp in &go_cover_paths {
        let bytes = match host.read_file(gp) {
            Ok(b) => b,
            Err(e) => {
                host.print(&format!("Error: cannot read Go coverprofile file {}: {}\n", gp, e));
                return 1;
            }
        };
        if let Err(e) = line_cov.parse_go_cover(&String::from_utf8_lossy(&bytes)) {
            host.print(&format!("Error: {}: {}\n", gp, e));
            return 1;
        }
    }

    let mut findings_by_anchor: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, f) in analysis.findings.iter().enumerate() {
        if let Some(a) = &f.anchor {
            findings_by_anchor.entry(a.clone()).or_default().push(idx);
        }
    }

    let mut anchor_counts: HashMap<String, usize> = HashMap::new();
    for p in &analysis.probes {
        *anchor_counts.entry(p.anchor.clone()).or_insert(0) += 1;
    }

    let mut items: Vec<BridgeItem> = Vec::new();
    let mut covered_probes: HashSet<usize> = HashSet::new();
    let mut warnings: Vec<String> = Vec::new();

    for m in &mappings {
        let probe_idx = resolve_probe_index(m, &analysis.probes);
        let (lcov_matched, code_hits, cov_ambiguous, cov_uninstrumented, ambig_candidates) =
            match line_cov.query(&m.file, m.line_start, m.line_end) {
                CoverageQuery::Unmatched => (false, 0, false, false, None),
                CoverageQuery::UninstrumentedRange => (false, 0, false, true, None),
                CoverageQuery::Matched { total_hits } => (true, total_hits, false, false, None),
                CoverageQuery::Ambiguous { candidates } => {
                    let w = format!(
                        "Ambiguous coverage path '{}' matched multiple files: {} (hits not summed; use a more specific path).",
                        m.file,
                        candidates.join(", ")
                    );
                    if !warnings.contains(&w) {
                        warnings.push(w);
                    }
                    (false, 0, true, false, Some(candidates))
                }
            };
        let defensive = is_defensive_role(&m.role);

        if let Some(pi) = probe_idx {
            let p = &analysis.probes[pi];
            covered_probes.insert(pi);
            let (spec_state, spec_conf, finding_kind, mut caveats, missing_inst) =
                probe_spec_state(p, &analysis, &findings_by_anchor);
            if cov_ambiguous {
                push_caveat(&mut caveats, "ambiguous_coverage_path");
            }
            if cov_uninstrumented {
                push_caveat(&mut caveats, "uninstrumented_range");
            }
            let t_hits = trace_hits.lookup(p, &anchor_counts);

            let (verdict, severity, suppressed, msg) = match spec_state {
                ProbeSpecStatus::Fruitless => {
                    push_caveat(&mut caveats, "non_yielding_branch");
                    (
                        "inconclusive",
                        "info",
                        false,
                        format!(
                            "Spec probe {} ({}) was taken {} time(s) but yielded 0 successors at {}:{}-{} (non-yielding branch, not unreachable dead code).",
                            p.anchor, p.owner, p.taken, m.file, m.line_start, m.line_end
                        ),
                    )
                }
                ProbeSpecStatus::Dead => {
                    let has_lossy_caveat = caveats.iter().any(|c| is_lossy_analysis_caveat(c));
                    if !analysis.exhaustive || spec_conf == "partial" {
                        (
                            "unexercised_in_partial_run",
                            "info",
                            false,
                            format!(
                                "Spec probe {} ({}) was unexercised in a partial analysis run ({} trace hit(s), {} code coverage hit(s)) at {}:{}-{}.",
                                p.anchor, p.owner, t_hits, code_hits, m.file, m.line_start, m.line_end
                            ),
                        )
                    } else if missing_inst {
                        (
                            "inconclusive",
                            "info",
                            false,
                            format!(
                                "Spec probe {} ({}) has missing/incomplete probe instrumentation (reached={}) at {}:{}-{}.",
                                p.anchor,
                                p.owner,
                                p.reached.unwrap_or(0),
                                m.file,
                                m.line_start,
                                m.line_end
                            ),
                        )
                    } else if t_hits > 0 || (!defensive && code_hits > 0) {
                        if has_lossy_caveat {
                            (
                                "inconclusive",
                                "info",
                                false,
                                format!(
                                    "Spec probe {} ({}) had 0 hits in lossy analysis ({}), while {} trace hit(s) and {} code coverage hit(s) were observed at {}:{}-{} (downgraded from divergence).",
                                    p.anchor,
                                    p.owner,
                                    caveats.join(", "),
                                    t_hits,
                                    code_hits,
                                    m.file,
                                    m.line_start,
                                    m.line_end
                                ),
                            )
                        } else {
                            (
                                "spec_code_divergence",
                                "error",
                                false,
                                format!(
                                    "Spec probe {} ({}) is dead in analysis, but observed {} trace hit(s) and {} code coverage hit(s) at {}:{}-{}.",
                                    p.anchor, p.owner, t_hits, code_hits, m.file, m.line_start, m.line_end
                                ),
                            )
                        }
                    } else if defensive {
                        (
                            "defensive_unmodeled",
                            "info",
                            true,
                            format!(
                                "Spec probe {} ({}) is dead in analysis, but {}:{}..{} has role '{}' (suppressed as unmodeled defensive code).",
                                p.anchor, p.owner, m.file, m.line_start, m.line_end, m.role
                            ),
                        )
                    } else {
                        if has_code_cov && !lcov_matched && !cov_ambiguous && !cov_uninstrumented {
                            push_caveat(&mut caveats, "coverage_unmatched");
                        }
                        let explicit_dead_proof = finding_kind
                            .as_deref()
                            .is_some_and(is_unreachable_dead_finding_kind);
                        let has_hard_caveat = caveats.iter().any(|c| is_hard_dead_caveat(c));
                        let has_bounded_caveat = caveats.iter().any(|c| c == "bounded_model");

                        if p.taken == 0
                            && (spec_conf == "exact" || spec_conf == "sweep_confirmed")
                            && explicit_dead_proof
                            && !has_hard_caveat
                            && !has_bounded_caveat
                            && (!has_code_cov || lcov_matched)
                        {
                            (
                                "dead_code_candidate",
                                "warning",
                                false,
                                format!(
                                    "Spec probe {} ({}) is confirmed dead ({}) with 0 trace/code hits at {}:{}-{} (role '{}').",
                                    p.anchor, p.owner, spec_conf, m.file, m.line_start, m.line_end, m.role
                                ),
                            )
                        } else if p.taken == 0 && !has_hard_caveat && spec_conf == "bounded" && (!has_code_cov || lcov_matched) {
                            (
                                "bounded_dead_candidate",
                                "info",
                                false,
                                format!(
                                    "Spec probe {} ({}) is dead within bounded model with 0 trace/code hits at {}:{}-{} (run analyze-sweep to confirm across bounds).",
                                    p.anchor, p.owner, m.file, m.line_start, m.line_end
                                ),
                            )
                        } else {
                            let reason = if let Some(ref cands) = ambig_candidates {
                                format!("ambiguous coverage path matched {}", cands.join(", "))
                            } else if !caveats.is_empty() {
                                format!("caveats: {}", caveats.join(", "))
                            } else {
                                "missing unambiguous dead-code proof".to_string()
                            };
                            (
                                "inconclusive",
                                "info",
                                false,
                                format!(
                                    "Spec probe {} ({}) at {}:{}-{} cannot be confirmed dead ({}).",
                                    p.anchor, p.owner, m.file, m.line_start, m.line_end, reason
                                ),
                            )
                        }
                    }
                }
                ProbeSpecStatus::Live => {
                    if t_hits == 0 && code_hits == 0 {
                        (
                            "untested_live_branch",
                            "info",
                            false,
                            format!(
                                "Spec probe {} ({}) is live in the spec (taken={}), but has 0 trace/code hits at {}:{}-{}.",
                                p.anchor, p.owner, p.taken, m.file, m.line_start, m.line_end
                            ),
                        )
                    } else if t_hits == 0 && code_hits > 0 {
                        (
                            "untested_in_conformance",
                            "info",
                            false,
                            format!(
                                "Spec probe {} ({}) is live in the spec and has {} code coverage hit(s) at {}:{}-{}, but 0 conformance trace hits.",
                                p.anchor, p.owner, code_hits, m.file, m.line_start, m.line_end
                            ),
                        )
                    } else {
                        (
                            "covered",
                            "ok",
                            false,
                            format!(
                                "Spec probe {} ({}) is live and covered ({} trace hit(s), {} code coverage hit(s)) at {}:{}-{}.",
                                p.anchor, p.owner, t_hits, code_hits, m.file, m.line_start, m.line_end
                            ),
                        )
                    }
                }
            };

            let spec_status_label = match spec_state {
                ProbeSpecStatus::Live => "live",
                ProbeSpecStatus::Dead => "dead",
                ProbeSpecStatus::Fruitless => "non_yielding",
            };

            items.push(BridgeItem {
                verdict,
                severity,
                suppressed,
                spec_status: spec_status_label,
                spec_confidence: spec_conf,
                anchor: Some(p.anchor.clone()),
                owner: Some(p.owner.clone()),
                probe_kind: Some(p.kind.clone()),
                file: Some(m.file.clone()),
                lines: Some((m.line_start, m.line_end)),
                symbol: m.symbol.clone(),
                role: m.role.clone(),
                source: m.source.clone(),
                trace_hits: t_hits,
                code_hits,
                lcov_matched,
                finding_kind,
                caveats,
                message: msg,
            });
        } else {
            // Mapping did not resolve to any probe in analysis.json.
            let mut caveats = Vec::new();
            if cov_ambiguous {
                caveats.push("ambiguous_coverage_path".to_string());
            }
            if cov_uninstrumented {
                caveats.push("uninstrumented_range".to_string());
            }
            items.push(BridgeItem {
                verdict: "unmatched_mapping",
                severity: "warning",
                suppressed: false,
                spec_status: "unknown",
                spec_confidence: "unknown".to_string(),
                anchor: m.anchor.clone(),
                owner: None,
                probe_kind: m.kind_hint.clone(),
                file: Some(m.file.clone()),
                lines: Some((m.line_start, m.line_end)),
                symbol: m.symbol.clone(),
                role: m.role.clone(),
                source: m.source.clone(),
                trace_hits: 0,
                code_hits,
                lcov_matched,
                finding_kind: None,
                caveats,
                message: format!(
                    "Code mapping {}:{}..{} could not be matched to any probe in {}.",
                    m.file, m.line_start, m.line_end, analysis_file
                ),
            });
        }
    }

    // Also catch any unmapped spec-dead probe that was actually executed in `-trace-cov`.
    for (pi, p) in analysis.probes.iter().enumerate() {
        if covered_probes.contains(&pi) {
            continue;
        }
        let t_hits = trace_hits.lookup(p, &anchor_counts);
        if t_hits == 0 {
            continue;
        }
        let (spec_state, spec_conf, finding_kind, caveats, missing_inst) =
            probe_spec_state(p, &analysis, &findings_by_anchor);
        if spec_state == ProbeSpecStatus::Dead && analysis.exhaustive && spec_conf != "partial" && !missing_inst {
            let has_lossy_caveat = caveats.iter().any(|c| is_lossy_analysis_caveat(c));
            let (verdict, severity, msg) = if has_lossy_caveat {
                (
                    "inconclusive",
                    "info",
                    format!(
                        "Unmapped spec probe {} ({}) had 0 hits in lossy analysis ({}), while trace coverage recorded {} hit(s) (downgraded from divergence).",
                        p.anchor,
                        p.owner,
                        caveats.join(", "),
                        t_hits
                    ),
                )
            } else {
                (
                    "spec_code_divergence",
                    "error",
                    format!(
                        "Unmapped spec probe {} ({}) is dead in analysis, but trace coverage recorded {} hit(s).",
                        p.anchor, p.owner, t_hits
                    ),
                )
            };
            items.push(BridgeItem {
                verdict,
                severity,
                suppressed: false,
                spec_status: "dead",
                spec_confidence: spec_conf,
                anchor: Some(p.anchor.clone()),
                owner: Some(p.owner.clone()),
                probe_kind: Some(p.kind.clone()),
                file: None,
                lines: None,
                symbol: None,
                role: "unmapped".to_string(),
                source: "trace-cov".to_string(),
                trace_hits: t_hits,
                code_hits: 0,
                lcov_matched: false,
                finding_kind,
                caveats,
                message: msg,
            });
        }
    }

    let count_verdict = |v: &str| items.iter().filter(|it| it.verdict == v).count();
    let divergences = count_verdict("spec_code_divergence");
    let dead_candidates = count_verdict("dead_code_candidate");
    let bounded_dead = count_verdict("bounded_dead_candidate");
    let inconclusive = count_verdict("inconclusive");
    let defensive_suppressed = count_verdict("defensive_unmodeled");
    let untested_live = count_verdict("untested_live_branch");
    let untested_in_conformance = count_verdict("untested_in_conformance");
    let covered = count_verdict("covered");
    let unmatched = count_verdict("unmatched_mapping");

    let exit_code = match fail_on {
        FailOn::Divergence if divergences > 0 => EXIT_DIVERGENCE,
        FailOn::Dead if dead_candidates > 0 => EXIT_DEAD_CANDIDATE,
        FailOn::Any if divergences > 0 => EXIT_DIVERGENCE,
        FailOn::Any if dead_candidates > 0 => EXIT_DEAD_CANDIDATE,
        _ => 0,
    };

    if json {
        let mut root_fields = vec![
            ("schemaVersion".into(), Json::Int(1)),
            ("exhaustive".into(), Json::Bool(analysis.exhaustive)),
            ("sweepConfirmed".into(), Json::Bool(analysis.sweep_confirmed)),
            (
                "summary".into(),
                Json::Obj(vec![
                    ("total".into(), Json::Int(items.len() as i64)),
                    ("specCodeDivergence".into(), Json::Int(divergences as i64)),
                    ("deadCodeCandidates".into(), Json::Int(dead_candidates as i64)),
                    ("boundedDeadCandidates".into(), Json::Int(bounded_dead as i64)),
                    ("inconclusive".into(), Json::Int(inconclusive as i64)),
                    ("defensiveUnmodeled".into(), Json::Int(defensive_suppressed as i64)),
                    ("untestedLiveBranches".into(), Json::Int(untested_live as i64)),
                    ("untestedInConformance".into(), Json::Int(untested_in_conformance as i64)),
                    ("covered".into(), Json::Int(covered as i64)),
                    ("unmatchedMappings".into(), Json::Int(unmatched as i64)),
                ]),
            ),
            ("items".into(), Json::Arr(items.iter().map(|it| it.to_json()).collect())),
        ];
        if !warnings.is_empty() {
            root_fields.push((
                "warnings".into(),
                Json::Arr(warnings.iter().map(|w| Json::Str(w.clone())).collect()),
            ));
        }
        let out = Json::Obj(root_fields);
        host.print(&format!("{}\n", out.text()));
    } else {
        host.print(&format!(
            "Bridge summary: {} item(s) (divergence={}, dead_candidate={}, bounded_dead={}, inconclusive={}, defensive={}, untested_live={}, untested_conformance={}, covered={}, unmatched={})\n",
            items.len(),
            divergences,
            dead_candidates,
            bounded_dead,
            inconclusive,
            defensive_suppressed,
            untested_live,
            untested_in_conformance,
            covered,
            unmatched
        ));
        for w in &warnings {
            host.print(&format!("  [warning] {}\n", w));
        }
        for it in &items {
            host.print(&format!("  [{}] ({}) {}\n", it.verdict, it.severity, it.message));
        }
    }

    exit_code
}
