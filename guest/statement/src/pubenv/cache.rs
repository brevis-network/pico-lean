//! The host-side public environment used by the CLI and ELF integration tests.

use crate::{put_str, AxiomSpec, Digest32, EnvLeaf, Error, PublicEnvTree, Reader};

const MAGIC: &[u8; 5] = b"PLPE\x03";

pub struct PublicEnv {
    pub root: Digest32,
    pub export_format: String,
    pub axiom_whitelist: Vec<AxiomSpec>,
    pub modules: Vec<String>,
    /// Sorted by key.
    pub leaves: Vec<EnvLeaf>,
}

impl PublicEnv {
    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }

    pub fn tree(&self) -> Result<PublicEnvTree, Error> {
        let tree = PublicEnvTree::new(self.leaves.clone())?;
        if tree.root() != self.root {
            return Err(Error::Decode(
                "cached public environment is corrupt (root mismatch); rerun with --refresh-env"
                    .into(),
            ));
        }
        Ok(tree)
    }

    /// Verify `self.root` against `self.leaves` in parallel and return sorted leaves for binary
    /// search without cloning `leaves` or storing internal Merkle levels.
    pub fn verified_leaves(&self) -> Result<std::borrow::Cow<'_, [EnvLeaf]>, Error> {
        if let Some(computed) = PublicEnvTree::compute_root_if_sorted(&self.leaves)? {
            if computed != self.root {
                return Err(Error::Decode(
                    "cached public environment is corrupt (root mismatch); rerun with --refresh-env"
                        .into(),
                ));
            }
            return Ok(std::borrow::Cow::Borrowed(&self.leaves));
        }
        Ok(std::borrow::Cow::Owned(self.tree()?.into_leaves()))
    }

    pub fn encode_bin(&self) -> Vec<u8> {
        fn put_len(out: &mut Vec<u8>, len: usize) {
            out.extend_from_slice(
                &u32::try_from(len)
                    .expect("length fits in u32")
                    .to_le_bytes(),
            );
        }
        let mut out = Vec::with_capacity(64 + self.leaves.len() * 80);
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&self.root);
        put_str(&mut out, &self.export_format);
        put_len(&mut out, self.axiom_whitelist.len());
        for axiom in &self.axiom_whitelist {
            put_str(&mut out, &axiom.name);
            out.extend_from_slice(&axiom.digest);
        }
        put_len(&mut out, self.modules.len());
        for module in &self.modules {
            put_str(&mut out, module);
        }
        put_len(&mut out, self.leaves.len());
        for leaf in &self.leaves {
            put_str(&mut out, &leaf.name);
            put_len(&mut out, leaf.key.len());
            out.extend_from_slice(&leaf.key);
            out.extend_from_slice(&leaf.digest);
            out.push(u8::from(leaf.axioms_ok));
        }
        out
    }

    pub fn decode_bin(bytes: &[u8]) -> Result<Self, Error> {
        fn entries<T>(
            r: &mut Reader<'_>,
            minimum_size: usize,
            mut read: impl FnMut(&mut Reader<'_>) -> Result<T, Error>,
        ) -> Result<Vec<T>, Error> {
            let count = r.u32()? as usize;
            if count > (r.b.len() - r.pos) / minimum_size {
                return Err(Error::Decode("cache entry count past end".into()));
            }
            (0..count).map(|_| read(r)).collect()
        }

        let mut r = Reader { b: bytes, pos: 0 };
        if r.take(MAGIC.len())? != MAGIC {
            return Err(Error::Decode("bad cache magic".into()));
        }
        let root = r.digest()?;
        let export_format = r.string()?;
        let axiom_whitelist = entries(&mut r, 4 + 32, |r| {
            Ok(AxiomSpec {
                name: r.string()?,
                digest: r.digest()?,
            })
        })?;
        let modules = entries(&mut r, 4, |r| r.string())?;
        let leaves = entries(&mut r, 4 + 4 + 32 + 1, |r| {
            Ok(EnvLeaf {
                name: r.string()?,
                key: r.bytes()?,
                digest: r.digest()?,
                axioms_ok: r.flag()?,
            })
        })?;
        if r.pos != bytes.len() {
            return Err(Error::Decode("trailing cache bytes".into()));
        }
        Ok(Self {
            root,
            export_format,
            axiom_whitelist,
            modules,
            leaves,
        })
    }
}
