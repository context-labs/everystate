//! Everything the checker needs from its environment. The core never touches the file system, the
//! clock or processes directly, so the same code runs natively and as WebAssembly.
use std::rc::Rc;

pub trait Host {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String>;
    /// (An error is the path and, in parentheses, the system's words for it, as Java's
    /// FileNotFoundException has them: "d/f (No such file or directory)".)
    fn write_file(&self, path: &str, data: &[u8]) -> Result<(), String>;
    fn append_file(&self, path: &str, data: &[u8]) -> Result<(), String>;
    /// Removes a file (used to clean up temporary configs during `explain -shrink`).
    fn remove_file(&self, _path: &str) -> Result<(), String> {
        Ok(())
    }
    /// Makes the directory a file is to be written in, for the writers that do so in TLC (the Json and
    /// CBOR modules); the others fail in a directory that is not there.
    fn make_parent(&self, _path: &str) {}
    fn exists(&self, path: &str) -> bool;
    fn env(&self) -> Vec<(String, String)>;
    /// Runs a command; returns (exit value, stdout, stderr).
    fn exec(&self, command: &[String], env: Option<&[(String, String)]>) -> Result<(i32, String, String), String>;
    /// Writes text to standard output (no newline is added).
    fn print(&self, s: &str);
    /// Milliseconds since the Unix epoch.
    fn now_ms(&self) -> f64;
    /// Lists entry names in a directory, sorted lexicographically (used by `audit -traces DIR`).
    fn list_dir(&self, path: &str) -> Result<Vec<String>, String> {
        Err(format!("{} (directory listing is not available in this environment)", path))
    }
    /// Current working directory (absolute), used to resolve relative spec paths.
    fn cwd(&self) -> String {
        "/".to_string()
    }
    /// Where the running program is: the `install` field of TLCGet("config"), which in TLC is the path
    /// of its jar ("unknown" when it cannot tell). A specification starts another check with it
    /// (`java -jar install ...`), which runs everystate only where `java` is its stand-in.
    fn install(&self) -> String {
        "unknown".to_string()
    }
}

/// A host without any capabilities (in-memory checking).
pub struct NullHost;
impl Host for NullHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        Err(format!("{} (file access is not available in this environment)", path))
    }
    fn write_file(&self, path: &str, _: &[u8]) -> Result<(), String> {
        Err(format!("{} (file access is not available in this environment)", path))
    }
    fn append_file(&self, path: &str, _: &[u8]) -> Result<(), String> {
        Err(format!("{} (file access is not available in this environment)", path))
    }
    fn exists(&self, _: &str) -> bool {
        false
    }
    fn env(&self) -> Vec<(String, String)> {
        vec![]
    }
    fn exec(&self, _: &[String], _: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        Err("process execution is not available in this environment".into())
    }
    fn print(&self, _: &str) {}
    fn now_ms(&self) -> f64 {
        0.0
    }
}

pub type HostRef = Rc<dyn Host>;

/// A host that prints nothing and is otherwise the one it wraps: for an evaluation that is made
/// again only to count (`Checker::cover_replay`).
pub struct Quiet(pub HostRef);
impl Host for Quiet {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.0.read_file(path)
    }
    fn write_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.0.write_file(path, data)
    }
    fn append_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.0.append_file(path, data)
    }
    fn remove_file(&self, path: &str) -> Result<(), String> {
        self.0.remove_file(path)
    }
    fn make_parent(&self, path: &str) {
        self.0.make_parent(path)
    }
    fn exists(&self, path: &str) -> bool {
        self.0.exists(path)
    }
    fn env(&self) -> Vec<(String, String)> {
        self.0.env()
    }
    fn exec(&self, command: &[String], env: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        self.0.exec(command, env)
    }
    fn print(&self, _: &str) {}
    fn now_ms(&self) -> f64 {
        self.0.now_ms()
    }
    fn list_dir(&self, path: &str) -> Result<Vec<String>, String> {
        self.0.list_dir(path)
    }
    fn cwd(&self) -> String {
        self.0.cwd()
    }
    fn install(&self) -> String {
        self.0.install()
    }
}

/// "yyyy-MM-dd HH:mm:ss" (UTC) for a time in milliseconds since the epoch.
pub fn timestamp(ms: f64) -> String {
    let secs = (ms / 1000.0).floor() as i64;
    let days = secs.div_euclid(86400);
    let rem = secs.rem_euclid(86400);
    // civil-from-days (Howard Hinnant)
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{:04}-{:02}-{:02} {:02}:{:02}:{:02}", y, m, d, rem / 3600, (rem % 3600) / 60, rem % 60)
}

/// The system's words for an error, without Rust's " (os error 2)".
#[cfg(not(target_arch = "wasm32"))]
fn os_words(e: &std::io::Error) -> String {
    let s = e.to_string();
    match s.rfind(" (os error ") {
        Some(i) => s[..i].to_string(),
        None => s,
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub struct NativeHost;
#[cfg(not(target_arch = "wasm32"))]
impl Host for NativeHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        std::fs::read(path).map_err(|e| format!("{} ({})", path, e))
    }
    fn write_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        std::fs::write(path, data).map_err(|e| format!("{} ({})", path, os_words(&e)))
    }
    fn append_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        use std::io::Write;
        std::fs::OpenOptions::new().create(true).append(true).open(path).and_then(|mut f| f.write_all(data)).map_err(|e| format!("{} ({})", path, os_words(&e)))
    }
    fn remove_file(&self, path: &str) -> Result<(), String> {
        std::fs::remove_file(path).map_err(|e| format!("{} ({})", path, os_words(&e)))
    }
    fn make_parent(&self, path: &str) {
        if let Some(p) = std::path::Path::new(path).parent() {
            if !p.as_os_str().is_empty() {
                let _ = std::fs::create_dir_all(p);
            }
        }
    }
    fn exists(&self, path: &str) -> bool {
        std::path::Path::new(path).exists()
    }
    fn env(&self) -> Vec<(String, String)> {
        std::env::vars_os().filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?))).collect()
    }
    fn exec(&self, command: &[String], env: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        if command.is_empty() {
            return Err("empty command".into());
        }
        let mut c = std::process::Command::new(&command[0]);
        c.args(&command[1..]);
        if let Some(e) = env {
            for (k, v) in e {
                c.env(k, v);
            }
        }
        match c.output() {
            Ok(o) => Ok((o.status.code().unwrap_or(1), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())),
            Err(e) => Err(e.to_string()),
        }
    }
    fn print(&self, s: &str) {
        use std::io::Write;
        let out = std::io::stdout();
        let mut l = out.lock();
        let _ = l.write_all(s.as_bytes());
    }
    fn list_dir(&self, path: &str) -> Result<Vec<String>, String> {
        let mut names = vec![];
        let entries = std::fs::read_dir(path).map_err(|e| format!("{} ({})", path, os_words(&e)))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("{} ({})", path, os_words(&e)))?;
            if let Ok(name) = entry.file_name().into_string() {
                names.push(name);
            }
        }
        names.sort();
        Ok(names)
    }
    fn cwd(&self) -> String {
        std::env::current_dir().map(|p| p.to_string_lossy().into_owned()).unwrap_or_else(|_| "/".into())
    }
    fn install(&self) -> String {
        std::env::current_exe().map(|p| p.to_string_lossy().into_owned()).unwrap_or_else(|_| "unknown".into())
    }
    fn now_ms(&self) -> f64 {
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64() * 1000.0).unwrap_or(0.0)
    }
}
