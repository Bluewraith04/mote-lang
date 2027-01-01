//! The command line: one table of flags and commands that parses and that
//! prints the help.

use std::path::PathBuf;

use mote_base::{Code, Diag, DiagSink, NormPath, RenderOptions, SourceMap, Span, render_human};

use mote_base::{Level, LintLevels, Target};
use mote_codegen_cranelift::{Opt, host_target};

/// The commands of this compiler and what each does.
const COMMANDS: &[(&str, &str)] = &[
    (
        "check",
        "report the errors of a program without building it",
    ),
    (
        "build",
        "compile a program into an executable or a Wasm module",
    ),
    ("run", "compile a program and run it"),
    ("test", "run the `@test` functions of a program"),
    ("fmt", "format source files"),
    ("help", "print the help of the tool or of one command"),
];

/// Which commands a flag belongs to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    /// Every command.
    All,
    /// `check`.
    Check,
    /// `check`, `build`, `run` and `test`.
    Compile,
    /// `build`, `run` and `test`.
    Code,
    /// `build`.
    Build,
    /// `test`.
    Test,
    /// `fmt`.
    Fmt,
}

struct Flag {
    name: &'static str,
    short: Option<char>,
    /// The name of the value, for the flags that take one.
    value: Option<&'static str>,
    repeat: bool,
    scope: Scope,
    help: &'static str,
}

const fn flag(
    name: &'static str,
    short: Option<char>,
    value: Option<&'static str>,
    repeat: bool,
    scope: Scope,
    help: &'static str,
) -> Flag {
    Flag {
        name,
        short,
        value,
        repeat,
        scope,
        help,
    }
}

const FLAGS: &[Flag] = &[
    flag(
        "format",
        None,
        Some("human|json"),
        false,
        Scope::All,
        "output format",
    ),
    flag(
        "color",
        None,
        Some("auto|always|never"),
        false,
        Scope::All,
        "when to colour the output",
    ),
    flag("verbose", Some('v'), None, true, Scope::All, "more detail"),
    flag("quiet", Some('q'), None, false, Scope::All, "errors only"),
    flag(
        "jobs",
        Some('j'),
        Some("N"),
        false,
        Scope::All,
        "worker threads",
    ),
    flag(
        "version",
        Some('V'),
        None,
        false,
        Scope::All,
        "print the version",
    ),
    flag("help", Some('h'), None, false, Scope::All, "print the help"),
    flag(
        "time-passes",
        None,
        None,
        false,
        Scope::Compile,
        "print the time each step of the compiler takes",
    ),
    flag(
        "no-db-cache",
        None,
        None,
        false,
        Scope::Compile,
        "neither read nor write the database cache",
    ),
    flag(
        "target",
        None,
        Some("TRIPLE|host"),
        false,
        Scope::Compile,
        "the target to compile for",
    ),
    flag(
        "all-targets",
        None,
        None,
        false,
        Scope::Check,
        "check the program for every target",
    ),
    flag(
        "comptime-steps",
        None,
        Some("N"),
        false,
        Scope::Compile,
        "most steps of one compile time evaluation",
    ),
    flag(
        "opt",
        None,
        Some("debug|speed|size"),
        false,
        Scope::Code,
        "optimization level",
    ),
    flag(
        "profile",
        None,
        Some("debug|speed|size"),
        false,
        Scope::Code,
        "build profile, the same as --opt",
    ),
    flag(
        "release",
        None,
        None,
        false,
        Scope::Code,
        "the same as --profile=speed",
    ),
    flag(
        "check-unsafe",
        None,
        None,
        false,
        Scope::Code,
        "check unsafe code as the debug profile does",
    ),
    flag(
        "exact",
        None,
        None,
        false,
        Scope::Test,
        "run the tests whose whole name a filter is",
    ),
    flag(
        "detect-leaks",
        None,
        None,
        false,
        Scope::Code,
        "report leaked objects and arenas in a release build too",
    ),
    flag(
        "deny-leaks",
        None,
        None,
        false,
        Scope::Code,
        "end with the status 101 when something leaked",
    ),
    flag(
        "emit",
        None,
        Some("ir[=l0|l1|l2]"),
        false,
        Scope::Compile,
        "also print what the compiler made",
    ),
    flag(
        "deny-warnings",
        None,
        None,
        false,
        Scope::Compile,
        "report every warning as an error",
    ),
    flag(
        "allow",
        None,
        Some("LINT"),
        true,
        Scope::Compile,
        "allow a lint",
    ),
    flag(
        "warn",
        None,
        Some("LINT"),
        true,
        Scope::Compile,
        "warn about a lint",
    ),
    flag(
        "deny",
        None,
        Some("LINT"),
        true,
        Scope::Compile,
        "report a lint as an error",
    ),
    flag(
        "error-limit",
        None,
        Some("N"),
        false,
        Scope::Compile,
        "most errors reported",
    ),
    flag(
        "no-object-cache",
        None,
        None,
        false,
        Scope::Build,
        "neither read nor write the object cache",
    ),
    flag(
        "output",
        None,
        Some("FILE"),
        false,
        Scope::Build,
        "where to write the program",
    ),
    flag(
        "check",
        None,
        None,
        false,
        Scope::Fmt,
        "write nothing, and fail if a file would change",
    ),
    flag(
        "diff",
        None,
        None,
        false,
        Scope::Fmt,
        "print the changes instead of writing them",
    ),
    flag(
        "stdin",
        None,
        None,
        false,
        Scope::Fmt,
        "format standard input to standard output",
    ),
    flag(
        "stdin-path",
        None,
        Some("FILE"),
        false,
        Scope::Fmt,
        "the file that standard input holds",
    ),
    flag(
        "range",
        None,
        Some("L:C-L:C"),
        false,
        Scope::Fmt,
        "format only what covers these lines and columns",
    ),
    flag(
        "force",
        None,
        None,
        false,
        Scope::Fmt,
        "format files with parse errors, keeping what holds them",
    ),
    flag(
        "fix-imports",
        None,
        None,
        false,
        Scope::Fmt,
        "also remove imports that are written twice",
    ),
    flag(
        "no-verify",
        None,
        None,
        false,
        Scope::Fmt,
        "skip the check that only the layout changed",
    ),
];

/// A line and a column, both from 1.
pub type Position = (usize, usize);

/// The flags of `fmt`.
#[derive(Clone, Debug, Default)]
pub struct FmtFlags {
    pub paths: Vec<PathBuf>,
    pub check: bool,
    pub diff: bool,
    pub stdin: bool,
    pub stdin_path: Option<PathBuf>,
    pub range: Option<(Position, Position)>,
    pub force: bool,
    pub fix_imports: bool,
    pub no_verify: bool,
}

fn parse_range(text: &str) -> Option<(Position, Position)> {
    let position = |part: &str| {
        let (line, column) = part.split_once(':')?;
        let line = line.parse::<usize>().ok().filter(|&n| n > 0)?;
        let column = column.parse::<usize>().ok().filter(|&n| n > 0)?;
        Some((line, column))
    };
    let (start, end) = text.split_once('-')?;
    let range = (position(start)?, position(end)?);
    (range.0 <= range.1).then_some(range)
}

fn fmt_command(
    args: &[String],
    given: &[Given],
    words: &[(usize, String)],
    rest: &[String],
) -> Result<FmtFlags, UsageError> {
    let value_of = |name: &str| given.iter().find(|g| g.flag.name == name);
    let has = |name: &str| value_of(name).is_some();
    let paths: Vec<PathBuf> = words[1..]
        .iter()
        .map(|(_, word)| PathBuf::from(word))
        .chain(rest.iter().map(PathBuf::from))
        .collect();
    let range = match value_of("range") {
        None => None,
        Some(g) => match g.value.as_deref().and_then(parse_range) {
            Some(range) => Some(range),
            None => return Err(bad_value(args, g, "a range is LINE:COL-LINE:COL, from 1")),
        },
    };
    let conflict = |name: &str, message: &str, label: &str| {
        Err(usage(
            Code::E8771,
            args,
            value_of(name).map(|g| g.at),
            message.to_string(),
            label,
        ))
    };
    if has("stdin") && !paths.is_empty() {
        return conflict("stdin", "`--stdin` and a path conflict", "give one of them");
    }
    if has("stdin-path") && !has("stdin") {
        return conflict(
            "stdin-path",
            "`--stdin-path` is given without `--stdin`",
            "it names the file that standard input holds",
        );
    }
    if range.is_some() && !has("stdin") && paths.len() != 1 {
        return conflict(
            "range",
            "`--range` needs one file",
            "name one file, or give `--stdin`",
        );
    }
    Ok(FmtFlags {
        paths,
        check: has("check"),
        diff: has("diff"),
        stdin: has("stdin"),
        stdin_path: value_of("stdin-path")
            .and_then(|g| g.value.clone())
            .map(PathBuf::from),
        range,
        force: has("force"),
        fix_imports: has("fix-imports"),
        no_verify: has("no-verify"),
    })
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    #[default]
    Human,
    Json,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Color {
    #[default]
    Auto,
    Always,
    Never,
}

/// How far to lower the IR that `--emit=ir` prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrLevel {
    L0,
    L1,
    L2,
}

/// The flags every command takes.
#[derive(Clone, Debug, Default)]
pub struct Global {
    pub format: Format,
    pub color: Color,
    pub verbose: u8,
    pub quiet: bool,
    pub jobs: Option<usize>,
    /// Whether the time of each step is printed.
    pub time_passes: bool,
}

/// Which tests `mote test` runs: all when no name is given.
#[derive(Clone, Debug)]
pub struct TestFilter {
    pub names: Vec<String>,
    pub exact: bool,
}

impl TestFilter {
    pub fn selects(&self, test: &str) -> bool {
        let matches = |name: &String| match self.exact {
            true => test == name,
            false => test.contains(name.as_str()),
        };
        self.names.is_empty() || self.names.iter().any(matches)
    }
}

/// The flags of the commands that compile a program.
#[derive(Clone, Debug)]
pub struct CompileFlags {
    pub file: PathBuf,
    /// The target the program is compiled for.
    pub target: Target,
    /// The level the flags set; `None` leaves it to the command.
    pub opt: Option<Opt>,
    /// Whether unsafe code is checked at every level.
    pub check_unsafe: bool,
    /// Whether leaks are found in a release profile too.
    pub detect_leaks: bool,
    pub deny_leaks: bool,
    /// Set by the tests of `std`; no flag does.
    pub std_internals: bool,
    /// The tests to run; set by `test` only.
    pub tests: Option<TestFilter>,
    pub emit_ir: Option<IrLevel>,
    pub deny_warnings: bool,
    pub levels: Vec<(String, Level)>,
    pub error_limit: Option<usize>,
    /// Whether `check` runs for every target.
    pub all_targets: bool,
    pub comptime_steps: Option<u64>,
    pub db_cache: bool,
    pub object_cache: bool,
    pub output: Option<PathBuf>,
}

#[derive(Clone, Debug)]
pub enum Command {
    Help(Option<String>),
    Version,
    Check(CompileFlags),
    Build(CompileFlags),
    Test(CompileFlags),
    Run(CompileFlags),
    Fmt(FmtFlags),
}

#[derive(Clone, Debug)]
pub struct Invocation {
    pub global: Global,
    pub command: Command,
}

/// A command line that is not understood.
#[derive(Clone, Debug)]
pub struct UsageError {
    code: Code,
    message: String,
    /// The index of the argument at fault.
    at: Option<usize>,
    label: String,
    help: Option<String>,
    args: Vec<String>,
}

impl UsageError {
    /// The error as text, with the command line as its source.
    pub fn render(&self, options: RenderOptions) -> String {
        let mut text = String::from("mote");
        let mut starts = Vec::new();
        for arg in &self.args {
            text.push(' ');
            starts.push((text.len(), text.len() + arg.len()));
            text.push_str(arg);
        }
        let mut map = SourceMap::new();
        let name = NormPath::new("<command line>");
        let Ok(file) = map.add_file(name, text) else {
            return format!("error[{}]: {}\n", self.code.as_str(), self.message);
        };
        let (start, end) = self
            .at
            .and_then(|i| starts.get(i).copied())
            .unwrap_or((0, 4));
        let rule = match self.code {
            Code::E8770 => "a flag is written `--name`, `--name=value` or `--name value`",
            Code::E8771 => "flags that set the same thing agree",
            Code::E8480 => "the first word of a command line names a command",
            Code::E7001 => "a target is `host` or a triple the compiler knows",
            Code::E7005 => "programs are made for the host and for wasm32-wasi",
            _ => "a construct this compiler does not implement is an error",
        };
        let mut diag = Diag::error(self.code, &self.message)
            .primary(Span::new(file, start as u32, end as u32), &self.label)
            .rule(rule);
        let default_help = match self.code {
            Code::E7001 | Code::E7005 => "run `mote help` for the targets of a command",
            Code::E8770 | Code::E8771 => "run `mote help COMMAND` for the flags of a command",
            Code::E8480 => "run `mote help` for the commands",
            _ => "run `mote help` for what this compiler accepts",
        };
        diag = diag.help(self.help.as_deref().unwrap_or(default_help));
        let mut sink = DiagSink::new();
        diag.emit(&mut sink);
        let report = sink.finish(&map, usize::MAX, false);
        render_human(&report, &map, options)
    }
}

fn usage(
    code: Code,
    args: &[String],
    at: Option<usize>,
    message: String,
    label: &str,
) -> UsageError {
    UsageError {
        code,
        message,
        at,
        label: label.to_string(),
        help: None,
        args: args.to_vec(),
    }
}

impl UsageError {
    fn help(mut self, help: String) -> UsageError {
        self.help = Some(help);
        self
    }
}

/// The nearest of `names` to `word`, if one is close.
fn nearest<'a>(word: &str, names: impl Iterator<Item = &'a str>) -> Option<&'a str> {
    names
        .map(|name| (distance(word, name), name))
        .filter(|(d, name)| *d <= 2.max(name.len() / 3))
        .min()
        .map(|(_, name)| name)
}

fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, &x) in a.iter().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, &y) in b.iter().enumerate() {
            let above = row[j + 1];
            row[j + 1] = (above + 1)
                .min(row[j] + 1)
                .min(diagonal + usize::from(x != y));
            diagonal = above;
        }
    }
    row[b.len()]
}

fn find_long(name: &str) -> Option<&'static Flag> {
    FLAGS.iter().find(|f| f.name == name)
}

fn find_short(short: char) -> Option<&'static Flag> {
    FLAGS.iter().find(|f| f.short == Some(short))
}

/// A flag as given: which one, its value and the argument it came from.
struct Given {
    flag: &'static Flag,
    value: Option<String>,
    at: usize,
}

fn commands_of(scope: Scope) -> &'static str {
    match scope {
        Scope::All => "every command",
        Scope::Check => "`check`",
        Scope::Compile => "`check`, `build`, `run` and `test`",
        Scope::Code => "`build`, `run` and `test`",
        Scope::Build => "`build`",
        Scope::Test => "`test`",
        Scope::Fmt => "`fmt`",
    }
}

fn in_scope(scope: Scope, command: &str) -> bool {
    match scope {
        Scope::All => true,
        Scope::Check => command == "check",
        Scope::Compile => matches!(command, "check" | "build" | "run" | "test"),
        Scope::Test => command == "test",
        Scope::Code => matches!(command, "build" | "run" | "test"),
        Scope::Build => command == "build",
        Scope::Fmt => command == "fmt",
    }
}

/// Splits the arguments into flags, the words before `--` and what follows.
/// The arguments of a command line, sorted.
struct Split {
    flags: Vec<Given>,
    /// The words before `--` and where each stands.
    words: Vec<(usize, String)>,
    /// What follows `--`.
    rest: Vec<String>,
}

fn split(args: &[String]) -> Result<Split, UsageError> {
    let mut given = Vec::new();
    let mut words = Vec::new();
    let mut rest = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "--" {
            rest = args[i + 1..].to_vec();
            break;
        }
        if let Some(long) = arg.strip_prefix("--") {
            let (name, inline) = match long.split_once('=') {
                Some((name, value)) => (name, Some(value.to_string())),
                None => (long, None),
            };
            let Some(flag) = find_long(name) else {
                let mut error = usage(
                    Code::E8770,
                    args,
                    Some(i),
                    format!("unknown flag `--{name}`"),
                    "this flag does not exist",
                );
                if let Some(near) = nearest(name, FLAGS.iter().map(|f| f.name)) {
                    error = error.help(format!("a flag with a similar name is `--{near}`"));
                }
                return Err(error);
            };
            let value = match (flag.value, inline) {
                (None, None) => None,
                (None, Some(_)) => {
                    return Err(usage(
                        Code::E8770,
                        args,
                        Some(i),
                        format!("`--{name}` takes no value"),
                        "remove the value",
                    ));
                }
                (Some(_), Some(value)) => Some(value),
                (Some(metavar), None) => {
                    i += 1;
                    match args.get(i) {
                        Some(value) if value != "--" => Some(value.clone()),
                        _ => {
                            return Err(usage(
                                Code::E8770,
                                args,
                                Some(i - 1),
                                format!("`--{name}` needs a value"),
                                &format!("give {metavar}"),
                            ));
                        }
                    }
                }
            };
            given.push(Given {
                flag,
                value,
                at: if flag.value.is_some() && arg.find('=').is_none() {
                    i - 1
                } else {
                    i
                },
            });
        } else if arg.len() > 1 && arg.starts_with('-') {
            let letters: Vec<char> = arg[1..].chars().collect();
            let mut at = 0;
            while at < letters.len() {
                let letter = letters[at];
                let Some(flag) = find_short(letter) else {
                    return Err(usage(
                        Code::E8770,
                        args,
                        Some(i),
                        format!("unknown flag `-{letter}`"),
                        "short flags are -v, -q, -j, -h and -V",
                    ));
                };
                if flag.value.is_some() {
                    let attached: String = letters[at + 1..].iter().collect();
                    let value = if attached.is_empty() {
                        i += 1;
                        match args.get(i) {
                            Some(value) => value.clone(),
                            None => {
                                return Err(usage(
                                    Code::E8770,
                                    args,
                                    Some(i - 1),
                                    format!("`-{letter}` needs a value"),
                                    "give a value after it",
                                ));
                            }
                        }
                    } else {
                        attached
                    };
                    given.push(Given {
                        flag,
                        value: Some(value),
                        at: i,
                    });
                    break;
                }
                given.push(Given {
                    flag,
                    value: None,
                    at: i,
                });
                at += 1;
            }
        } else {
            words.push((i, arg.clone()));
        }
        i += 1;
    }
    Ok(Split {
        flags: given,
        words,
        rest,
    })
}

fn parse_opt(args: &[String], given: &Given) -> Result<Opt, UsageError> {
    match given.value.as_deref() {
        Some("debug") => Ok(Opt::Debug),
        Some("speed") => Ok(Opt::Speed),
        Some("size") => Ok(Opt::Size),
        other => Err(usage(
            Code::E8770,
            args,
            Some(given.at),
            format!("`{}` is not a build profile", other.unwrap_or_default()),
            "the profiles are debug, speed and size",
        )),
    }
}

fn bad_value(args: &[String], given: &Given, expected: &str) -> UsageError {
    usage(
        Code::E8770,
        args,
        Some(given.at),
        format!(
            "`{}` is not a value of `--{}`",
            given.value.as_deref().unwrap_or_default(),
            given.flag.name
        ),
        expected,
    )
}

/// Parses the arguments after the program name.
pub fn parse(args: &[String]) -> Result<Invocation, UsageError> {
    let Split {
        flags: given,
        words,
        rest,
    } = split(args)?;
    let command_word = words.first().map(|(_, word)| word.as_str());
    let scope_command = command_word.unwrap_or("");

    let mut global = Global::default();
    let mut seen: Vec<&'static str> = Vec::new();
    for g in &given {
        if !g.flag.repeat && seen.contains(&g.flag.name) {
            return Err(usage(
                Code::E8770,
                args,
                Some(g.at),
                format!("`--{}` is given twice", g.flag.name),
                "give it once",
            ));
        }
        seen.push(g.flag.name);
        let known_command = COMMANDS.iter().any(|(name, _)| *name == scope_command);
        if known_command && !in_scope(g.flag.scope, scope_command) {
            return Err(usage(
                Code::E8770,
                args,
                Some(g.at),
                format!(
                    "`--{}` is not a flag of `mote {scope_command}`",
                    g.flag.name
                ),
                &format!("it belongs to {}", commands_of(g.flag.scope)),
            ));
        }
    }
    let has = |name: &str| given.iter().any(|g| g.flag.name == name);
    let value_of = |name: &str| given.iter().find(|g| g.flag.name == name);

    if has("help") {
        return Ok(Invocation {
            global,
            command: Command::Help(command_word.map(str::to_string)),
        });
    }
    if has("version") {
        return Ok(Invocation {
            global,
            command: Command::Version,
        });
    }

    if let Some(g) = value_of("format") {
        global.format = match g.value.as_deref() {
            Some("human") => Format::Human,
            Some("json") => Format::Json,
            _ => return Err(bad_value(args, g, "the formats are human and json")),
        };
    }
    if let Some(g) = value_of("color") {
        global.color = match g.value.as_deref() {
            Some("auto") => Color::Auto,
            Some("always") => Color::Always,
            Some("never") => Color::Never,
            _ => return Err(bad_value(args, g, "the choices are auto, always and never")),
        };
    }
    global.verbose = given.iter().filter(|g| g.flag.name == "verbose").count() as u8;
    global.quiet = has("quiet");
    global.time_passes = has("time-passes");
    if global.quiet && global.verbose > 0 {
        let at = value_of("quiet").map(|g| g.at);
        return Err(usage(
            Code::E8771,
            args,
            at,
            "`--quiet` and `--verbose` conflict".to_string(),
            "give one of them",
        ));
    }
    if let Some(g) = value_of("jobs") {
        match g.value.as_deref().and_then(|v| v.parse::<usize>().ok()) {
            Some(n) if n > 0 => global.jobs = Some(n),
            _ => return Err(bad_value(args, g, "give a number of threads above 0")),
        }
    }

    let Some((_, command)) = words.first() else {
        return Err(usage(
            Code::E8480,
            args,
            None,
            "no command given".to_string(),
            "the commands are check, build, run and fmt",
        ));
    };
    if command == "help" {
        let topic = words.get(1).map(|(_, word)| word.clone());
        return Ok(Invocation {
            global,
            command: Command::Help(topic),
        });
    }
    if command == "fmt" {
        let command = Command::Fmt(fmt_command(args, &given, &words, &rest)?);
        return Ok(Invocation { global, command });
    }
    if !matches!(command.as_str(), "check" | "build" | "run" | "test") {
        let at = words[0].0;
        let mut error = usage(
            Code::E8480,
            args,
            Some(at),
            format!("no such command `{command}`"),
            "this compiler has check, build, run, test and fmt",
        );
        if let Some(near) = nearest(command, COMMANDS.iter().map(|(name, _)| *name)) {
            error = error.help(format!("a command with a similar name is `{near}`"));
        }
        return Err(error);
    }
    if words.len() > 2 && command != "test" {
        return Err(usage(
            Code::E8770,
            args,
            Some(words[2].0),
            format!("`mote {command}` takes one source file"),
            "this is a second file",
        ));
    }
    let Some((_, file)) = words.get(1) else {
        return Err(usage(
            Code::E8770,
            args,
            Some(words[0].0),
            format!("`mote {command}` needs a source file"),
            "give the file after the command",
        ));
    };
    if !rest.is_empty() {
        let at = args.iter().position(|a| a == "--");
        return Err(usage(
            Code::E8775,
            args,
            at,
            "arguments for the program are not supported by this compiler".to_string(),
            "a program cannot read arguments",
        ));
    }

    let mut opt = None;
    let mut chosen: Vec<(Opt, usize)> = Vec::new();
    for g in &given {
        match g.flag.name {
            "opt" | "profile" => chosen.push((parse_opt(args, g)?, g.at)),
            "release" => chosen.push((Opt::Speed, g.at)),
            _ => {}
        }
    }
    if let Some(&(first, _)) = chosen.first() {
        if let Some(&(_, at)) = chosen.iter().find(|(o, _)| *o != first) {
            return Err(usage(
                Code::E8771,
                args,
                Some(at),
                "`--opt`, `--profile` and `--release` disagree".to_string(),
                "this sets another level",
            ));
        }
        opt = Some(first);
    }
    let emit_ir = match value_of("emit") {
        None => None,
        Some(g) => Some(match g.value.as_deref() {
            Some("ir" | "ir=l2") => IrLevel::L2,
            Some("ir=l0") => IrLevel::L0,
            Some("ir=l1") => IrLevel::L1,
            _ => {
                return Err(bad_value(
                    args,
                    g,
                    "this compiler emits ir, ir=l0, ir=l1 and ir=l2",
                ));
            }
        }),
    };
    let mut levels = Vec::new();
    for g in &given {
        let level = match g.flag.name {
            "allow" => Level::Allow,
            "warn" => Level::Warn,
            "deny" => Level::Deny,
            _ => continue,
        };
        let name = g.value.clone().unwrap_or_default();
        if LintLevels::default()
            .set_command_line(&name, level)
            .is_err()
        {
            return Err(usage(
                Code::E8770,
                args,
                Some(g.at),
                format!("`{name}` is not a lint or a lint group"),
                "no lint has this name",
            ));
        }
        levels.push((name, level));
    }
    let error_limit = match value_of("error-limit") {
        None => None,
        Some(g) => match g.value.as_deref().and_then(|v| v.parse::<usize>().ok()) {
            Some(n) if n > 0 => Some(n),
            _ => return Err(bad_value(args, g, "give a number above 0")),
        },
    };
    let comptime_steps = match value_of("comptime-steps") {
        None => None,
        Some(g) => match g.value.as_deref().and_then(|v| v.parse::<u64>().ok()) {
            Some(n) if n > 0 => Some(n),
            _ => return Err(bad_value(args, g, "give a number above 0")),
        },
    };
    if let (Some(all), true) = (value_of("all-targets"), has("target")) {
        return Err(usage(
            Code::E8771,
            args,
            Some(all.at),
            "`--target` and `--all-targets` conflict".to_string(),
            "give one of them",
        ));
    }
    let flags = CompileFlags {
        file: PathBuf::from(file),
        target: resolve_target(args, value_of("target"), command)?,
        opt,
        emit_ir,
        deny_warnings: has("deny-warnings"),
        levels,
        error_limit,
        all_targets: has("all-targets"),
        comptime_steps,
        db_cache: !has("no-db-cache"),
        object_cache: !has("no-object-cache"),
        check_unsafe: has("check-unsafe"),
        detect_leaks: has("detect-leaks"),
        deny_leaks: has("deny-leaks"),
        std_internals: false,
        tests: (command == "test").then(|| TestFilter {
            names: words[2..].iter().map(|(_, word)| word.clone()).collect(),
            exact: has("exact"),
        }),
        output: value_of("output")
            .and_then(|g| g.value.clone())
            .map(PathBuf::from),
    };
    let command = match command.as_str() {
        "check" => Command::Check(flags),
        "build" => Command::Build(flags),
        "test" => Command::Test(flags),
        _ => Command::Run(flags),
    };
    Ok(Invocation { global, command })
}

fn flag_line(flag: &Flag) -> String {
    let short = flag.short.map_or("    ".to_string(), |s| format!("-{s}, "));
    let value = flag.value.map_or(String::new(), |v| format!("={v}"));
    format!("  {short}--{}{value}", flag.name)
}

/// The help of the tool, or of one command.
pub fn help(topic: Option<&str>) -> Result<String, String> {
    let mut out = String::new();
    match topic {
        None => {
            out.push_str("usage: mote [FLAGS] COMMAND [FLAGS] FILE\n\ncommands:\n");
            for (name, about) in COMMANDS {
                out.push_str(&format!("  {name:<8}{about}\n"));
            }
            out.push_str("\nflags of every command:\n");
            push_flags(&mut out, Scope::All);
            out.push_str("\nRun `mote help COMMAND` for the flags of a command.\n");
        }
        Some(name) => {
            let Some((name, about)) = COMMANDS.iter().find(|(n, _)| *n == name) else {
                return Err(name.to_string());
            };
            out.push_str(&format!("mote {name}: {about}\n\n"));
            if *name == "help" {
                out.push_str("usage: mote help [COMMAND]\n");
            } else {
                let files = if *name == "fmt" { "[PATH ...]" } else { "FILE" };
                out.push_str(&format!("usage: mote {name} [FLAGS] {files}\n\nflags:\n"));
                for scope in [Scope::Compile, Scope::Code, Scope::Build, Scope::Fmt] {
                    if in_scope(scope, name) {
                        push_flags(&mut out, scope);
                    }
                }
                out.push_str("\nflags of every command:\n");
                push_flags(&mut out, Scope::All);
            }
        }
    }
    Ok(out)
}

fn push_flags(out: &mut String, scope: Scope) {
    let lines: Vec<(String, &str)> = FLAGS
        .iter()
        .filter(|f| f.scope == scope)
        .map(|f| (flag_line(f), f.help))
        .collect();
    let width = lines.iter().map(|(l, _)| l.len()).max().unwrap_or(0);
    for (line, help) in lines {
        out.push_str(&format!("{line:<width$}  {help}\n"));
    }
}

/// The name of the topic that `help` does not know, as an error.
pub fn unknown_topic(topic: &str) -> UsageError {
    let args = vec!["help".to_string(), topic.to_string()];
    usage(
        Code::E8480,
        &args,
        Some(1),
        format!("no such command `{topic}`"),
        "this compiler has check, build, run, test and fmt",
    )
}

/// The target a command compiles for: the host unless a flag names another.
fn resolve_target(
    args: &[String],
    given: Option<&Given>,
    command: &str,
) -> Result<Target, UsageError> {
    let at = given.map(|g| g.at);
    let target = match given.and_then(|g| g.value.as_deref()) {
        None | Some("host") => host_target().ok_or_else(|| {
            usage(
                Code::E7005,
                args,
                at,
                "this machine is not a target of this compiler".to_string(),
                "name a target with `--target`",
            )
        })?,
        Some(triple) => Target::from_triple(triple).ok_or_else(|| {
            usage(
                Code::E7001,
                args,
                at,
                format!("`{triple}` is not a target"),
                "this triple is not known",
            )
        })?,
    };
    let runs_here = Some(target) == host_target() || target == Target::Wasm32Wasi;
    if matches!(command, "run" | "test") && !runs_here {
        return Err(usage(
            Code::E7005,
            args,
            at,
            format!(
                "`mote {command}` does not make programs for {}",
                target.spec().triple
            ),
            "programs are made for the host and for wasm32-wasi",
        ));
    }
    Ok(target)
}
