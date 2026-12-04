//! everystate command-line binary. `everystate ...` is the model checker; `everystate-java ...` (the
//! same binary under that name, or `everystate java ...`) stands in for `java -cp tla2tools.jar tlc2.TLC ...`.
use everystate::host::NativeHost;
use std::alloc::{GlobalAlloc, Layout};
use std::rc::Rc;

/// mimalloc. Its crate asks for every block through the entry points that take an alignment, which
/// go through three calls before they reach the page a small block comes from. A block of `mi_malloc`
/// has the alignment already when that is at most 16 and at most the size (mimalloc's own test,
/// `mi_malloc_is_naturally_aligned`), which is nearly every block we ask for: about 24 instructions
/// for a small block instead of 47, and a search allocates several times per state.
struct Alloc;

extern "C" {
    fn mi_malloc(size: usize) -> *mut std::ffi::c_void;
    fn mi_zalloc(size: usize) -> *mut std::ffi::c_void;
}

#[inline(always)]
fn natural(layout: &Layout) -> bool {
    layout.align() <= 16 && layout.align() <= layout.size()
}

unsafe impl GlobalAlloc for Alloc {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if natural(&layout) {
            mi_malloc(layout.size()) as *mut u8
        } else {
            mimalloc::MiMalloc.alloc(layout)
        }
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if natural(&layout) {
            mi_zalloc(layout.size()) as *mut u8
        } else {
            mimalloc::MiMalloc.alloc_zeroed(layout)
        }
    }
    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        mimalloc::MiMalloc.dealloc(ptr, layout)
    }
    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        mimalloc::MiMalloc.realloc(ptr, layout, new_size)
    }
}

#[global_allocator]
static GLOBAL: Alloc = Alloc;

fn main() {
    let mut argv: Vec<String> = std::env::args().collect();
    let exe = argv.remove(0);
    let exe_name = exe.rsplit(|c| c == '/' || c == '\\').next().unwrap_or("").to_string();
    let java = exe_name.starts_with("everystate-java") || exe_name == "java" || argv.first().map(|a| a == "java").unwrap_or(false) && { argv.remove(0); true };
    if argv.first().map(|a| a == "--ppr").unwrap_or(false) {
        // test hook: pretty-print the value on stdin at the given width (default 80), as TLC's Values.ppr does
        use std::io::{Read, Write};
        let width: i64 = argv.get(1).and_then(|w| w.parse().ok()).unwrap_or(80);
        let mut input = String::new();
        let _ = std::io::stdin().read_to_string(&mut input);
        let _ = std::io::stdout().write_all(everystate::pprint::ppr_width(&input, width).as_bytes());
        return;
    }
    // Evaluating deeply recursive TLA+ definitions needs far more stack than the main thread has.
    const STACK: usize = 1 << 30;
    let child = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            everystate::eval::set_stack_limit(STACK - (64 << 20));
            let host = Rc::new(NativeHost);
            let code = if java { everystate::cli::run_java_shim(&argv, host) } else { everystate::cli::run_cli(&argv, host, &[]) };
            use std::io::Write;
            let _ = std::io::stdout().flush();
            // skip destructors: the state store is torn down by the OS
            std::process::exit(code);
        })
        .expect("failed to start the worker thread");
    let _ = child.join();
}
