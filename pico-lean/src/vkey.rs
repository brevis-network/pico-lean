//! The guest program id a verifier pins, in its spellings, and the JSON form of a statement.

use anyhow::Result;

use crate::stmt::{self, PublicStatement};

/// `0x`/`0X`-optional, case-insensitive, 32 bytes.
pub fn normalize_vkey(s: &str) -> Result<String> {
    let t = s.trim();
    let h = crate::public::strip_0x(t).to_ascii_lowercase();
    anyhow::ensure!(
        h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit()),
        "--vkey must be 32 bytes of hex (as `pico-lean vkey` prints), got `{s}`"
    );
    Ok(format!("0x{h}"))
}

/// The guest identity a verifier pins: the bundle's `vm_vk` digest.
pub fn vkey_of_bundle(bundle: &[u8]) -> Result<String> {
    let b = pico_verifier::bundle::decode_vk_bundle_v3(bundle)
        .map_err(|e| anyhow::anyhow!("VK bundle: {e}"))?;
    Ok(b.vm_vk.digest_hex())
}

/// `pico-lean vkey`: the identity a whitelist-mode bundle names for `elf`, in the same spelling as
/// [`vkey_of_bundle`] (the 8-word `vm_vk` digest), without proving keygen.
pub fn vkey_of_elf(elf: &[u8]) -> Result<String> {
    let vm_vk =
        pico_vm::mle::machine::vk_bundle::riscv_vm_vk_for_elf(elf).map_err(anyhow::Error::msg)?;
    Ok(vm_vk.vm_vk().digest_hex())
}

/// One of the three guest programs this binary embeds (`pico-lean/build.rs`). Each has its own
/// program id.
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum Program {
    /// The guest that checks a whole proof in one run.
    Single,
    /// The leaf of a proof made in several parts: it checks one segment.
    Leaf,
    /// The aggregator of a proof made in several parts: it claims every leaf and commits the
    /// statement. Its id is the one a verifier of such a proof pins.
    Agg,
}

impl Program {
    /// The file of `guest/elf/` this program is built into.
    pub fn file_name(self) -> &'static str {
        match self {
            Program::Single => "pico-lean-guest.elf",
            Program::Leaf => "pico-lean-leaf.elf",
            Program::Agg => "pico-lean-agg.elf",
        }
    }

    /// What to say where this program is not built in. Only the single-run guest can be given
    /// with `--elf`; the commands that use the other two have no such flag.
    fn not_embedded(self) -> String {
        let missing = format!(
            "this pico-lean was built without the guest ELF guest/elf/{}",
            self.file_name()
        );
        match self {
            Program::Single => format!("{missing}; pass --elf"),
            Program::Leaf | Program::Agg => format!(
                "{missing}: a proof in several parts needs a pico-lean built with the leaf and \
                 aggregator ELFs of guest/elf/ in place"
            ),
        }
    }

    /// The ELF embedded at build time (`pico-lean/build.rs`, one cfg per file).
    pub fn embedded_elf(self) -> Result<&'static [u8]> {
        let elf: Option<&'static [u8]> = match self {
            Program::Single => {
                #[cfg(pico_lean_embedded_elf)]
                {
                    Some(include_bytes!(env!("PICO_LEAN_GUEST_ELF")))
                }
                #[cfg(not(pico_lean_embedded_elf))]
                {
                    None
                }
            }
            Program::Leaf => {
                #[cfg(pico_lean_embedded_elf_leaf)]
                {
                    Some(include_bytes!(env!("PICO_LEAN_LEAF_ELF")))
                }
                #[cfg(not(pico_lean_embedded_elf_leaf))]
                {
                    None
                }
            }
            Program::Agg => {
                #[cfg(pico_lean_embedded_elf_agg)]
                {
                    Some(include_bytes!(env!("PICO_LEAN_AGG_ELF")))
                }
                #[cfg(not(pico_lean_embedded_elf_agg))]
                {
                    None
                }
            }
        };
        elf.ok_or_else(|| anyhow::anyhow!(self.not_embedded()))
    }
}

/// The leaf's program id as the aggregator's source holds it, word for word: the file the
/// aggregator compiles. The aggregator claims leaf proofs under this id and no other.
#[cfg(all(
    test,
    pico_lean_embedded_elf,
    pico_lean_embedded_elf_leaf,
    pico_lean_embedded_elf_agg
))]
mod agg_source {
    include!("../../guest/agg/src/leaf_id.rs");
}

/// The program id of the embedded aggregator, if this build has one: the id a verifier of a
/// proof made in several parts pins. Computing an id takes seconds, so it is computed once, and
/// only on paths that have already failed.
pub fn aggregator_vkey() -> Option<&'static str> {
    static ID: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    ID.get_or_init(|| Program::Agg.embedded_elf().and_then(vkey_of_elf).ok())
        .as_deref()
}

/// The same id in the wrap circuit's / on-chain `vkey_hash` spelling (`ProgramId::vkey_hash`):
/// the 8 words packed base 2^31, first word most significant, as 32 big-endian bytes.
pub fn vkey_hash_bn254(vkey: &str) -> Result<String> {
    use pico_verifier::hash::{digest_from_u32s, digest_to_u32s};

    let h = normalize_vkey(vkey)?;
    let bytes = hex::decode(&h[2..])?;
    let words =
        std::array::from_fn(|i| u32::from_be_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap()));
    // The verifier supplies a raw digest. Reject any limb the field would reduce before
    // packing it in the same order as Pico's ProgramId::vkey_hash.
    anyhow::ensure!(
        digest_to_u32s(&digest_from_u32s(&words)) == words,
        "--vkey must contain eight canonical KoalaBear words"
    );
    let mut limbs = [0u64; 4];
    for word in words {
        let mut carry = u128::from(word);
        for limb in &mut limbs {
            let wide = (u128::from(*limb) << 31) + carry;
            *limb = wide as u64;
            carry = wide >> 64;
        }
    }
    let out: Vec<u8> = limbs.iter().rev().flat_map(|l| l.to_be_bytes()).collect();
    Ok(format!("0x{}", hex::encode(out)))
}

/// A statement as JSON (`statement.json`, and what `statement`/`decode`/`verify` print).
pub fn statement_json(s: &PublicStatement, vkey: Option<&str>) -> serde_json::Value {
    let mut v = serde_json::json!({
        "format_version": s.format_version,
        "checker_id": stmt::hex32(&s.checker_id),
        "lean_export_format": s.lean_export_format,
        "target": s.target,
        "statement_digest": stmt::hex32(&s.statement_digest),
        "public_env_root": stmt::hex32(&s.public_env_root),
        "axiom_whitelist_digest": stmt::hex32(&s.axiom_whitelist_digest),
        "committed_hex": hex::encode(s.encode()),
    });
    if let Some(k) = vkey {
        v["vkey"] = k.into();
        if let Ok(b) = vkey_hash_bn254(k) {
            v["vkey_hash_bn254"] = b.into();
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statement_json_has_the_fields_of_the_statement() {
        let s = PublicStatement {
            format_version: stmt::FORMAT_VERSION,
            checker_id: [1; 32],
            lean_export_format: "3.1.0".into(),
            target: "Foo.t".into(),
            statement_digest: [2; 32],
            public_env_root: [3; 32],
            axiom_whitelist_digest: [4; 32],
        };
        let v = statement_json(&s, None);
        let mut keys: Vec<&str> = v.as_object().unwrap().keys().map(String::as_str).collect();
        keys.sort_unstable();
        assert_eq!(
            keys,
            [
                "axiom_whitelist_digest",
                "checker_id",
                "committed_hex",
                "format_version",
                "lean_export_format",
                "public_env_root",
                "statement_digest",
                "target",
            ]
        );
        assert_eq!(v["committed_hex"], hex::encode(s.encode()));
        assert_eq!(v["format_version"], 1);
    }

    #[test]
    fn only_the_single_run_guest_is_offered_elf() {
        let single = Program::Single.not_embedded();
        assert!(single.ends_with("; pass --elf"), "{single}");
        for program in [Program::Leaf, Program::Agg] {
            let other = program.not_embedded();
            assert!(other.contains(program.file_name()), "{other}");
            assert!(!other.contains("--elf"), "{other}");
        }
    }

    #[test]
    fn vkey_spellings() {
        let h = "ab".repeat(32);
        assert_eq!(normalize_vkey(&h).unwrap(), format!("0x{h}"));
        assert_eq!(
            normalize_vkey(&format!("0x{}", h.to_uppercase())).unwrap(),
            format!("0x{h}")
        );
        assert_eq!(
            normalize_vkey(&format!("0X{}", h.to_uppercase())).unwrap(),
            format!("0x{h}")
        );
        assert!(normalize_vkey("0x1234").is_err());
        assert!(normalize_vkey(&"zz".repeat(32)).is_err());
    }

    #[test]
    fn vkey_hash_requires_canonical_koalabear_words() {
        assert!(super::vkey_hash_bn254(&"7f000000".repeat(8)).is_ok());
        for i in 0..8 {
            let mut words = ["00000000"; 8];
            words[i] = "7f000001"; // KoalaBear modulus, still fits in 31 bits.
            assert!(super::vkey_hash_bn254(&words.concat()).is_err());
        }
        assert!(super::vkey_hash_bn254(&"ff".repeat(32)).is_err());
    }

    #[test]
    fn vkey_hash_packs_base_2_31_first_word_high() {
        // Words [1, 0, ..., 0] pack to 2^(31*7) = 2^217: byte 4 (big-endian) holds 2.
        let v = format!("0x00000001{}", "0".repeat(56));
        let mut want = [0u8; 32];
        want[4] = 2;
        assert_eq!(
            super::vkey_hash_bn254(&v).unwrap(),
            format!("0x{}", hex::encode(want))
        );
        // [.., 0, 1]: the last word is the least significant.
        let v = format!("0x{}00000001", "0".repeat(56));
        let mut want = [0u8; 32];
        want[31] = 1;
        assert_eq!(
            super::vkey_hash_bn254(&v).unwrap(),
            format!("0x{}", hex::encode(want))
        );
    }

    /// The eight words of a printed id.
    /// Without the guest ELFs the tests of the program ids below are not compiled. This one
    /// then shows as ignored, with the reason, so that a run without them cannot be taken for
    /// a run with them.
    #[test]
    #[cfg(not(all(
        pico_lean_embedded_elf,
        pico_lean_embedded_elf_leaf,
        pico_lean_embedded_elf_agg
    )))]
    #[ignore = "built without the guest ELFs: the tests of the program ids are not compiled"]
    fn the_program_id_tests_need_the_guest_elfs() {}

    #[cfg(all(
        pico_lean_embedded_elf,
        pico_lean_embedded_elf_leaf,
        pico_lean_embedded_elf_agg
    ))]
    fn words(vkey: &str) -> [u32; 8] {
        let bytes = hex::decode(&vkey[2..]).unwrap();
        std::array::from_fn(|i| u32::from_be_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap()))
    }

    /// The aggregator claims leaves under the id its source holds, and the leaf this binary
    /// proves with is the embedded leaf ELF: the two must be one program, or no proof made in
    /// several parts closes. `guest/build-elfs.sh` writes the constant from the leaf ELF.
    #[test]
    #[cfg(all(
        pico_lean_embedded_elf,
        pico_lean_embedded_elf_leaf,
        pico_lean_embedded_elf_agg
    ))]
    fn the_aggregator_source_holds_the_id_of_the_embedded_leaf() {
        let leaf = vkey_of_elf(Program::Leaf.embedded_elf().unwrap()).unwrap();
        assert_eq!(
            agg_source::LEAF_ID,
            words(&leaf),
            "guest/agg/src/leaf_id.rs is not the embedded leaf ELF's id {leaf}: run \
             guest/build-elfs.sh"
        );
    }

    #[test]
    #[cfg(all(
        pico_lean_embedded_elf,
        pico_lean_embedded_elf_leaf,
        pico_lean_embedded_elf_agg
    ))]
    fn the_three_embedded_programs_have_three_ids() {
        let ids: Vec<String> = [Program::Single, Program::Leaf, Program::Agg]
            .iter()
            .map(|p| vkey_of_elf(p.embedded_elf().unwrap()).unwrap())
            .collect();
        assert!(
            ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2],
            "{ids:?}"
        );
    }
}
