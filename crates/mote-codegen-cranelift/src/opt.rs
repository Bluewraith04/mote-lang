//! How much effort the code generator spends on the code it makes.

/// The optimization level of generated code.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Opt {
    /// Fast to compile, with every value kept where the source puts it.
    #[default]
    Debug,
    /// Fast code.
    Speed,
    /// Small code.
    Size,
}

impl Opt {
    /// The value of the `opt_level` setting.
    pub(crate) fn level(self) -> &'static str {
        match self {
            Opt::Debug => "none",
            Opt::Speed => "speed",
            Opt::Size => "speed_and_size",
        }
    }

    /// The value of the `regalloc_algorithm` setting.
    pub(crate) fn allocator(self) -> &'static str {
        match self {
            Opt::Debug => "single_pass",
            Opt::Speed | Opt::Size => "backtracking",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Opt::Debug => "debug",
            Opt::Speed => "speed",
            Opt::Size => "size",
        }
    }
}
