//! Which checker the guest runs. Each choice is its own guest program with its own id:
//!
//! - `nanoda`: nanoda_lib alone, the default guest.
//! - `both`: con-ron and nanoda, both of which must accept every private declaration. Stricter
//!   and costlier; see the README's "Two checkers".
//!
//! The prover picks one with `--checker`, and the verifier must expect the same one: it changes
//! the program id to pin and the `checker_id` of the committed statement.

use std::{path::Path, sync::OnceLock};

use anyhow::{bail, ensure, Context, Result};

use crate::stmt::{self, GuestRequest, PublicStatement, PublicWitness};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum Checker {
    /// nanoda_lib alone: the default guest.
    #[default]
    Nanoda,
    /// con-ron, then nanoda: both must accept. Its own guest program and id.
    Both,
}

impl Checker {
    pub const ALL: [Checker; 2] = [Checker::Nanoda, Checker::Both];

    /// The spelling `--checker` takes.
    pub fn name(self) -> &'static str {
        match self {
            Checker::Nanoda => "nanoda",
            Checker::Both => "both",
        }
    }

    /// What a verified proof was accepted by, for the success line.
    pub fn accepted_by(self) -> &'static str {
        match self {
            Checker::Nanoda => "the pinned checker",
            Checker::Both => "con-ron and nanoda",
        }
    }

    /// The program id of this checker's embedded guest, if this build has one. Computing an id
    /// takes seconds, so the two are computed once, and only on paths that have already failed.
    pub fn embedded_vkey(self) -> Option<&'static str> {
        static IDS: OnceLock<[Option<String>; 2]> = OnceLock::new();
        let ids = IDS.get_or_init(|| {
            Checker::ALL.map(|c| {
                c.load_elf(None)
                    .and_then(|elf| crate::vkey::vkey_of_elf(&elf))
                    .ok()
            })
        });
        ids[self as usize].as_deref()
    }

    /// The checker whose embedded guest has this program id, if any.
    pub fn of_vkey(vkey: &str) -> Option<Checker> {
        Checker::ALL
            .into_iter()
            .find(|c| c.embedded_vkey() == Some(vkey))
    }

    /// The checker whose embedded guest is exactly these bytes, if any.
    pub fn of_elf(elf: &[u8]) -> Option<Checker> {
        Checker::ALL
            .into_iter()
            .find(|c| c.load_elf(None).is_ok_and(|embedded| embedded == elf))
    }

    /// The checker that commits this `checker_id`, if any.
    pub fn of_checker_id(id: &stmt::Digest32) -> Option<Checker> {
        Checker::ALL.into_iter().find(|c| c.checker_id() == *id)
    }

    /// `--elf` replaces the embedded guest of `--checker`. Refuse the one combination that is
    /// certainly a mistake: the ELF is this build's guest of the other checker, so the native
    /// check and the expected statement would be the wrong ones.
    pub fn refuse_the_other_guest(self, elf: &[u8]) -> Result<()> {
        if let Some(other) = Checker::of_elf(elf) {
            ensure!(
                other == self,
                "`--elf` is this build's `--checker {}` guest, but --checker is {}; pass \
                 `--checker {}`, or drop `--elf`",
                other.name(),
                self.name(),
                other.name()
            );
        }
        Ok(())
    }

    /// The `checker_id` this checker's guest commits.
    pub fn checker_id(self) -> stmt::Digest32 {
        match self {
            Checker::Nanoda => stmt::checker_id(),
            Checker::Both => pico_lean_conron::checker_id_both(),
        }
    }

    /// What this checker's guest runs, natively: on success, the statement the guest commits.
    pub fn check(
        self,
        request: &GuestRequest,
        export_bin: &[u8],
        witness: &PublicWitness,
    ) -> Result<PublicStatement> {
        Ok(match self {
            Checker::Nanoda => stmt::check_export_binary(request, export_bin, witness)?,
            Checker::Both => {
                pico_lean_conron::check_export_binary_both(request, export_bin, witness)?
            }
        })
    }

    /// The statement this checker's guest commits, given the default guest's: only the
    /// `checker_id` differs.
    pub fn stamp(self, mut statement: PublicStatement) -> PublicStatement {
        statement.checker_id = self.checker_id();
        statement
    }

    /// The guest program: `--elf`, else this checker's ELF embedded at build time.
    pub fn load_elf(self, elf: Option<&Path>) -> Result<Vec<u8>> {
        if let Some(p) = elf {
            return std::fs::read(p).with_context(|| format!("`{}`", p.display()));
        }
        match self {
            Checker::Nanoda => {
                #[cfg(pico_lean_embedded_elf)]
                return Ok(include_bytes!(env!("PICO_LEAN_GUEST_ELF")).to_vec());
                #[allow(unreachable_code)]
                {
                    bail!("this pico-lean was built without the guest ELF (guest/elf/pico-lean-guest.elf); pass --elf")
                }
            }
            Checker::Both => {
                #[cfg(pico_lean_embedded_elf_both)]
                return Ok(include_bytes!(env!("PICO_LEAN_GUEST_BOTH_ELF")).to_vec());
                #[allow(unreachable_code)]
                {
                    bail!("this pico-lean was built without the second guest ELF (guest/elf/pico-lean-guest-both.elf); pass --elf")
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The precheck models the heap of the guest it checks for. The second guest's image is
    /// larger than the default guest's, so its heap is smaller: 1907 MiB against 1909.
    #[test]
    fn each_embedded_guest_has_its_own_heap() {
        let heap = |c: Checker| {
            let elf = c.load_elf(None).ok()?;
            Some(crate::heapsim::guest_heap_bytes(&elf).unwrap())
        };
        let (Some(nanoda), Some(both)) = (heap(Checker::Nanoda), heap(Checker::Both)) else {
            return;
        };
        // `_heap_start` to `_heap_end` (0x777f0000) in the two shipped ELFs.
        assert_eq!(nanoda, 0x777f_0000 - 0x2c_7050);
        assert_eq!(both, 0x777f_0000 - 0x41_f050);
        assert_eq!((nanoda >> 20, both >> 20), (1909, 1907));
    }

    fn statement() -> PublicStatement {
        PublicStatement {
            format_version: stmt::FORMAT_VERSION,
            checker_id: stmt::checker_id(),
            lean_export_format: "3.1.0".into(),
            target: "Foo.t".into(),
            statement_digest: [2; 32],
            public_env_root: [3; 32],
            axiom_whitelist_digest: [4; 32],
        }
    }

    #[test]
    fn the_checker_changes_the_checker_id_and_nothing_else() {
        assert_eq!(Checker::Nanoda.stamp(statement()), statement());
        let both = Checker::Both.stamp(statement());
        assert_ne!(both.checker_id, statement().checker_id);
        assert_eq!(
            PublicStatement {
                checker_id: statement().checker_id,
                ..both
            },
            statement()
        );
    }

    /// The two guests are different programs with different ids, and an id or an ELF is traced
    /// back to its checker.
    #[test]
    #[cfg(all(pico_lean_embedded_elf, pico_lean_embedded_elf_both))]
    fn the_two_embedded_guests_have_different_ids() {
        let id = |c: Checker| c.embedded_vkey().unwrap();
        assert_ne!(id(Checker::Nanoda), id(Checker::Both));
        for c in Checker::ALL {
            let elf = c.load_elf(None).unwrap();
            assert_eq!(id(c), crate::vkey::vkey_of_elf(&elf).unwrap());
            assert_eq!(Checker::of_vkey(id(c)), Some(c));
            assert_eq!(Checker::of_elf(&elf), Some(c));
            assert_eq!(Checker::of_checker_id(&c.checker_id()), Some(c));
        }
        assert_eq!(Checker::of_vkey(&format!("0x{}", "00".repeat(32))), None);
        assert_eq!(Checker::of_elf(b"not an ELF"), None);
        assert_eq!(Checker::of_checker_id(&[0; 32]), None);
    }

    /// The README gives the program ids of the four embedded guests, and the checker ids of
    /// this source: one per single-run guest, and the one the leaf and the aggregator commit.
    /// They are those of the embedded ELFs and of this source, so a rebuilt ELF without the
    /// README fails here. And it gives no other: an id left from an earlier guest fails too.
    #[test]
    #[cfg(all(
        pico_lean_embedded_elf,
        pico_lean_embedded_elf_both,
        pico_lean_embedded_elf_leaf,
        pico_lean_embedded_elf_agg
    ))]
    fn the_readme_gives_the_ids_of_the_embedded_guests() {
        use crate::vkey::{vkey_of_elf, Program};
        let readme = include_str!("../../README.md");
        let mut stated = Vec::new();
        for c in Checker::ALL {
            let id = c.embedded_vkey().unwrap();
            assert!(readme.contains(id), "--checker {}: {id}", c.name());
            let checker_id = stmt::hex32(&c.checker_id());
            assert!(
                readme.contains(&checker_id),
                "--checker {}: {checker_id}",
                c.name()
            );
            stated.extend([id.to_string(), checker_id]);
        }
        for p in [Program::Leaf, Program::Agg] {
            let id = vkey_of_elf(p.embedded_elf().unwrap()).unwrap();
            assert!(readme.contains(&id), "--program {p:?}: {id}");
            stated.push(id);
        }
        let split = stmt::hex32(&stmt::checker_id_split());
        assert!(readme.contains(&split), "the split checker: {split}");
        stated.push(split);
        // And no other: whatever in the README has the form of an id is one of the seven.
        for word in readme.split(|c: char| !c.is_ascii_alphanumeric()) {
            if word.len() == 66 && word.starts_with("0x") {
                assert!(
                    stated.iter().any(|id| id == word),
                    "README.md gives {word}, which is no id of this build"
                );
            }
        }
    }

    /// `--elf` with the other checker's embedded guest is refused; any other ELF is taken.
    #[test]
    #[cfg(all(pico_lean_embedded_elf, pico_lean_embedded_elf_both))]
    fn the_other_checkers_guest_is_refused_as_elf() {
        let (nanoda, both) = (
            Checker::Nanoda.load_elf(None).unwrap(),
            Checker::Both.load_elf(None).unwrap(),
        );
        Checker::Nanoda.refuse_the_other_guest(&nanoda).unwrap();
        Checker::Both.refuse_the_other_guest(&both).unwrap();
        Checker::Both
            .refuse_the_other_guest(b"a guest built elsewhere")
            .unwrap();
        let e = Checker::Nanoda.refuse_the_other_guest(&both).unwrap_err();
        assert!(e.to_string().contains("`--checker both` guest"), "{e}");
        let e = Checker::Both.refuse_the_other_guest(&nanoda).unwrap_err();
        assert!(e.to_string().contains("`--checker nanoda` guest"), "{e}");
    }
}
