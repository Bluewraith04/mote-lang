//! What the package is built for.

use std::sync::Arc;

use mote_base::{StableHash, StableHasher, Target};
use mote_db::{Cx, Durability, Writer, input};

/// The build profile.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Profile {
    #[default]
    Debug,
    Speed,
    Size,
}

impl Profile {
    pub fn name(self) -> &'static str {
        match self {
            Profile::Debug => "debug",
            Profile::Speed => "speed",
            Profile::Size => "size",
        }
    }
}

/// The target and profile of a build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BuildConfig {
    pub target: Target,
    pub profile: Profile,
    /// Unsafe code is checked in a release profile too.
    pub check_unsafe: bool,
    /// Objects are registered and leaks reported in a release profile too.
    pub detect_leaks: bool,
    /// A leak ends the program with the status 101.
    pub deny_leaks: bool,
    /// The leak report is JSON lines.
    pub leak_json: bool,
    /// The package may use what `std` declares `pub(pkg)`. Only the tests of
    /// `std` set it.
    pub std_internals: bool,
    /// The tests of the package are part of it.
    pub test: bool,
}

impl BuildConfig {
    /// Whether unsafe code is checked while the program runs.
    pub fn checks_unsafe(self) -> bool {
        self.check_unsafe || self.profile == Profile::Debug
    }

    /// Whether class objects and arenas are registered while the program runs.
    pub fn tracks_leaks(self) -> bool {
        self.detect_leaks || self.profile == Profile::Debug
    }
}

impl Default for BuildConfig {
    fn default() -> Self {
        BuildConfig {
            target: Target::X86_64LinuxGnu,
            profile: Profile::Debug,
            check_unsafe: false,
            detect_leaks: false,
            deny_leaks: false,
            leak_json: false,
            std_internals: false,
            test: false,
        }
    }
}

impl StableHash for BuildConfig {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.target.stable_hash(hasher);
        hasher.write_u8(self.profile as u8);
        hasher.write_u8(u8::from(self.check_unsafe));
        hasher.write_u8(u8::from(self.detect_leaks));
        hasher.write_u8(u8::from(self.deny_leaks));
        hasher.write_u8(u8::from(self.leak_json));
        hasher.write_u8(u8::from(self.std_internals));
        hasher.write_u8(u8::from(self.test));
    }
}

input! {
    /// The configuration of the build.
    pub struct Config as fn config_input(()) -> Arc<BuildConfig>
}

/// The configuration of the build, or the default one when none is set.
pub fn build_config(cx: &Cx<'_>) -> BuildConfig {
    config_input(cx, ()).map_or_else(BuildConfig::default, |config| *config)
}

pub fn set_build_config(writer: &mut Writer<'_>, config: BuildConfig) {
    writer.set::<Config>((), Arc::new(config), Durability::Low);
}
