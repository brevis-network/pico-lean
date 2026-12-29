//! The optional gnark wrap of the proof, as Groth16 (groth16.rs) or as PLONK (plonk.rs): what
//! `prove` and `verify` hold where they do not care which.

use std::path::{Path, PathBuf};

use anyhow::Result;

use crate::{
    groth16,
    layout::{Layout, GROTH16_PROOF, PLONK_PROOF},
    plonk,
    verify::Failure,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum System {
    Groth16,
    Plonk,
}

impl System {
    pub fn name(self) -> &'static str {
        match self {
            Self::Groth16 => "Groth16",
            Self::Plonk => "PLONK",
        }
    }

    /// The flag that asks for this wrap, on `prove` and on `verify`.
    pub fn flag(self) -> &'static str {
        match self {
            Self::Groth16 => "--groth16",
            Self::Plonk => "--plonk",
        }
    }

    /// The proof's file in public/. Each system has its own name, so a proof is never read as
    /// the other system's.
    pub fn proof_file(self) -> &'static str {
        match self {
            Self::Groth16 => GROTH16_PROOF,
            Self::Plonk => PLONK_PROOF,
        }
    }
}

/// The prover's choice, from its flags.
pub enum Options {
    Groth16(groth16::Options),
    Plonk(plonk::Options),
}

/// A choice that passed its checks, before anything expensive was done.
pub enum Plan {
    Groth16(groth16::Plan),
    Plonk(plonk::Plan),
}

/// The verifier's choice, with the key it trusts for it.
pub enum Trust {
    Groth16(PathBuf),
    Plonk(plonk::Trust),
}

impl Options {
    pub fn prepare(self, public: &Path) -> Result<Plan> {
        Ok(match self {
            Self::Groth16(options) => Plan::Groth16(options.prepare(public)?),
            Self::Plonk(options) => Plan::Plonk(options.prepare(public)?),
        })
    }
}

impl Plan {
    pub fn system(&self) -> System {
        match self {
            Self::Groth16(_) => System::Groth16,
            Self::Plonk(_) => System::Plonk,
        }
    }

    /// Run gnark on the wrap's input, the two files Pico wrote into `input`, and return the
    /// proof file's bytes, already checked against the inputs a verifier will use. The files in
    /// `input` are copied for the run and left as they are.
    pub fn prove(
        self,
        input: &Path,
        out: &Layout,
        vkey: &str,
        committed: &[u8],
    ) -> Result<Vec<u8>> {
        match self {
            Self::Groth16(plan) => plan.prove(input, out, vkey, committed),
            Self::Plonk(plan) => plan.prove(input, out, vkey, committed),
        }
    }
}

impl Trust {
    pub fn system(&self) -> System {
        match self {
            Self::Groth16(_) => System::Groth16,
            Self::Plonk(_) => System::Plonk,
        }
    }

    /// Check the trusted key itself, once and before the proof: what the verifier is to be
    /// told of it, if anything.
    pub fn check_key(&self, public: &Path) -> Result<Option<String>> {
        match self {
            Self::Groth16(_) => Ok(None),
            Self::Plonk(trust) => plonk::check_key(public, trust),
        }
    }

    pub fn verify(
        &self,
        public: &Path,
        proof: &[u8],
        vkey: &str,
        committed: &[u8],
    ) -> Result<(), Failure> {
        match self {
            Self::Groth16(vk) => groth16::verify(public, vk, proof, vkey, committed),
            Self::Plonk(trust) => plonk::verify(public, trust, proof, vkey, committed),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Each wrap has its own flag and its own proof file, so a message names the wrap that was
    // asked for and a proof is never read as the other system's.
    #[test]
    fn each_system_has_its_own_flag_and_proof_file() {
        assert_eq!(System::Groth16.flag(), "--groth16");
        assert_eq!(System::Plonk.flag(), "--plonk");
        assert_eq!(System::Groth16.proof_file(), GROTH16_PROOF);
        assert_eq!(System::Plonk.proof_file(), PLONK_PROOF);
        assert_ne!(GROTH16_PROOF, PLONK_PROOF);
        assert!(crate::layout::PUBLIC_FILES.contains(&PLONK_PROOF));
    }
}
