//! Internal compiler errors: raising them and printing the report.

use std::any::Any;
use std::backtrace::Backtrace;
use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};
use std::{env, fs, io};

use crate::hash::{Fingerprint, StableHash, StableHasher};
use crate::registry::Code;
use crate::span::Span;

/// Exit status of a compiler that hit an internal error.
pub const EXIT_CODE: i32 = 2;

/// The payload of a panic raised by `ice!`.
#[derive(Debug)]
pub struct Ice {
    pub code: Code,
    pub message: String,
    pub span: Option<Span>,
}

/// Panics with an internal compiler error.
#[macro_export]
macro_rules! ice {
    ($($arg:tt)*) => {
        $crate::ice::raise(format!($($arg)*), None)
    };
}

/// Panics with an internal compiler error about a place in the source.
#[macro_export]
macro_rules! span_ice {
    ($span:expr, $($arg:tt)*) => {
        $crate::ice::raise(format!($($arg)*), Some($span))
    };
}

pub fn raise(message: String, span: Option<Span>) -> ! {
    let code = Code::E9000;
    std::panic::panic_any(Ice {
        code,
        message,
        span,
    })
}

/// Panics with an internal compiler error that has its own code.
pub fn raise_code(code: Code, message: String) -> ! {
    std::panic::panic_any(Ice {
        code,
        message,
        span: None,
    })
}

/// One query in progress on this thread.
struct Frame {
    phase: &'static str,
    query: &'static str,
    args: String,
    sources: Vec<(String, Arc<str>)>,
}

thread_local! {
    static STACK: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
}

static DUMP: AtomicBool = AtomicBool::new(false);
static BUILD: OnceLock<(String, String)> = OnceLock::new();

/// Removes its frame when dropped.
pub struct ContextGuard(());

impl Drop for ContextGuard {
    fn drop(&mut self) {
        // The frame stays during a panic so the report can name it.
        if !std::thread::panicking() {
            STACK.with_borrow_mut(Vec::pop);
        }
    }
}

/// Records a query for the report. `args` holds ids and kinds, never paths.
pub fn ice_context(phase: &'static str, query: &'static str, args: String) -> ContextGuard {
    STACK.with_borrow_mut(|stack| {
        stack.push(Frame {
            phase,
            query,
            args,
            sources: Vec::new(),
        })
    });
    ContextGuard(())
}

/// Adds a source file of the current query to the reproduction bundle.
pub fn ice_source(name: String, text: Arc<str>) {
    STACK.with_borrow_mut(|stack| {
        if let Some(frame) = stack.last_mut() {
            frame.sources.push((name, text));
        }
    });
}

/// Writes a reproduction bundle on the next internal error.
pub fn set_ice_dump(on: bool) {
    DUMP.store(on, Relaxed);
}

fn message_of(payload: &(dyn Any + Send)) -> String {
    if let Some(ice) = payload.downcast_ref::<Ice>() {
        match ice.span {
            Some(span) => format!(
                "{} (file {}, bytes {}..{})",
                ice.message,
                span.file.index(),
                span.lo(),
                span.hi()
            ),
            None => ice.message.clone(),
        }
    } else if let Some(text) = payload.downcast_ref::<&str>() {
        text.to_string()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "panic without a message".to_string()
    }
}

/// The report for an internal error raised on this thread.
fn report(code: Code, message: &str, version: &str, target: &str) -> String {
    let mut out = format!(
        "internal compiler error[{}]: {message}\ncompiler: {version}\ntarget: {target}\n",
        code.as_str()
    );
    STACK.with_borrow(|stack| {
        if let Some(frame) = stack.last() {
            out.push_str(&format!("phase: {}\nqueries:\n", frame.phase));
            for frame in stack.iter().rev() {
                out.push_str(&format!("  {}({})\n", frame.query, frame.args));
            }
        }
    });
    out.push_str("note: this is a bug in the compiler; please report it with this output\n");
    out
}

/// Writes the command line and sources under `<root>/ice/<hash>/`.
fn dump(root: &Path, message: &str) -> io::Result<PathBuf> {
    let mut hasher = StableHasher::new();
    message.stable_hash(&mut hasher);
    STACK.with_borrow(|stack| {
        for frame in stack {
            frame.query.stable_hash(&mut hasher);
            frame.args.stable_hash(&mut hasher);
        }
    });
    let Fingerprint(hash) = hasher.finish();
    let directory = root.join("ice").join(format!("{hash:032x}"));
    fs::create_dir_all(&directory)?;
    let command: Vec<String> = env::args().collect();
    fs::write(directory.join("command.txt"), command.join("\n"))?;
    STACK.with_borrow(|stack| {
        let sources = stack.iter().flat_map(|frame| &frame.sources);
        for (index, (name, text)) in sources.enumerate() {
            let base = name.rsplit(['/', '\\']).next().unwrap_or(name);
            fs::write(directory.join(format!("{index}-{base}")), text.as_bytes())?;
        }
        Ok::<_, io::Error>(())
    })?;
    Ok(directory)
}

/// Makes every panic of the process print the report and exit with code 2.
pub fn install_ice_hook(version: &str, target: &str) {
    BUILD.get_or_init(|| (version.to_string(), target.to_string()));
    std::panic::set_hook(Box::new(|info| {
        let (version, target) = BUILD.get().expect("set before the hook");
        let message = message_of(info.payload());
        let code = info
            .payload()
            .downcast_ref::<Ice>()
            .map_or(Code::E9000, |i| i.code);
        eprint!("{}", report(code, &message, version, target));
        if DUMP.load(Relaxed) || env::var_os("MOTE_ICE_DUMP").is_some_and(|v| v == "1") {
            match dump(Path::new("target"), &message) {
                Ok(directory) => eprintln!("note: bundle written to {}", directory.display()),
                Err(error) => eprintln!("note: cannot write the bundle: {error}"),
            }
        }
        if env::var_os("MOTE_BACKTRACE").is_some_and(|v| v == "1") {
            eprintln!("{}", Backtrace::force_capture());
        }
        std::process::exit(EXIT_CODE);
    }));
}
