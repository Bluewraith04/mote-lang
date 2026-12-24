//! The supported targets and the facts about each.

use crate::hash::{StableHash, StableHasher};

/// A supported target.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Target {
    X86_64LinuxGnu,
    X86_64LinuxMusl,
    Aarch64LinuxGnu,
    Aarch64LinuxMusl,
    Riscv64LinuxMusl,
    X86_64WindowsMsvc,
    Aarch64WindowsMsvc,
    X86_64Macos,
    Aarch64Macos,
    Wasm32Browser,
    Wasm32BrowserThreads,
    Wasm32Wasi,
    Wasm32Freestanding,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    X86_64,
    Aarch64,
    Riscv64,
    Wasm32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Os {
    Linux,
    Windows,
    Macos,
    Browser,
    Wasi,
    Freestanding,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    Gnu,
    Musl,
    Msvc,
    None,
}

/// What the compiler knows about a target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetSpec {
    pub triple: &'static str,
    pub arch: Arch,
    pub os: Os,
    pub abi: Abi,
    /// 32 or 64.
    pub pointer_width: u8,
}

impl TargetSpec {
    /// The size of a pointer.
    pub fn pointer_bytes(&self) -> u64 {
        u64::from(self.pointer_width / 8)
    }
}

impl Target {
    pub const ALL: [Target; 13] = [
        Target::X86_64LinuxGnu,
        Target::X86_64LinuxMusl,
        Target::Aarch64LinuxGnu,
        Target::Aarch64LinuxMusl,
        Target::Riscv64LinuxMusl,
        Target::X86_64WindowsMsvc,
        Target::Aarch64WindowsMsvc,
        Target::X86_64Macos,
        Target::Aarch64Macos,
        Target::Wasm32Browser,
        Target::Wasm32BrowserThreads,
        Target::Wasm32Wasi,
        Target::Wasm32Freestanding,
    ];

    pub fn spec(self) -> TargetSpec {
        use {Abi::*, Arch::*, Os::*};
        let (triple, arch, os, abi) = match self {
            Target::X86_64LinuxGnu => ("x86_64-linux-gnu", X86_64, Linux, Gnu),
            Target::X86_64LinuxMusl => ("x86_64-linux-musl", X86_64, Linux, Musl),
            Target::Aarch64LinuxGnu => ("aarch64-linux-gnu", Aarch64, Linux, Gnu),
            Target::Aarch64LinuxMusl => ("aarch64-linux-musl", Aarch64, Linux, Musl),
            Target::Riscv64LinuxMusl => ("riscv64-linux-musl", Riscv64, Linux, Musl),
            Target::X86_64WindowsMsvc => ("x86_64-windows-msvc", X86_64, Windows, Msvc),
            Target::Aarch64WindowsMsvc => ("aarch64-windows-msvc", Aarch64, Windows, Msvc),
            Target::X86_64Macos => ("x86_64-macos", X86_64, Macos, None),
            Target::Aarch64Macos => ("aarch64-macos", Aarch64, Macos, None),
            Target::Wasm32Browser => ("wasm32-browser", Wasm32, Browser, None),
            Target::Wasm32BrowserThreads => ("wasm32-browser-threads", Wasm32, Browser, None),
            Target::Wasm32Wasi => ("wasm32-wasi", Wasm32, Wasi, None),
            Target::Wasm32Freestanding => ("wasm32-freestanding", Wasm32, Freestanding, None),
        };
        TargetSpec {
            triple,
            arch,
            os,
            abi,
            pointer_width: if arch == Wasm32 { 32 } else { 64 },
        }
    }

    /// The target a triple names.
    pub fn from_triple(triple: &str) -> Option<Target> {
        Target::ALL.into_iter().find(|t| t.spec().triple == triple)
    }
}

impl StableHash for Target {
    fn stable_hash(&self, hasher: &mut StableHasher) {
        hasher.write_bytes(self.spec().triple.as_bytes());
    }
}

impl TargetSpec {
    /// The CPU features every machine of the baseline has.
    pub fn features(self) -> &'static [&'static str] {
        match (self.arch, self.os) {
            (Arch::X86_64, _) => &[
                "sse", "sse2", "sse3", "ssse3", "sse4.1", "sse4.2", "popcnt", "cx16",
            ],
            (Arch::Aarch64, Os::Macos) => &["neon", "fp", "crc", "lse", "aes", "sha2", "dotprod"],
            (Arch::Aarch64, _) => &["neon", "fp"],
            (Arch::Riscv64, _) => &["g", "c"],
            (Arch::Wasm32, _) => &[],
        }
    }
}
