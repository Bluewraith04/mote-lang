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
}

impl Default for BuildConfig {
    fn default() -> Self {
        BuildConfig {
            target: Target::X86_64LinuxGnu,
            profile: Profile::Debug,
        }
    }
}

impl StableHash for BuildConfig {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        self.target.stable_hash(hasher);
        hasher.write_u8(self.profile as u8);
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
