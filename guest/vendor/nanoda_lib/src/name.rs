//! Implementaiton of the `Name` type (hierarchical names)
use crate::util::{CowStr, NamePtr, StringPtr, TcCtx};
use Name::*;

pub(crate) const ANON_HASH: u64 = 43;
pub(crate) const STR_HASH: u64 = 911;
pub(crate) const NUM_HASH: u64 = 103;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Name<'a> {
    Anon,
    Str(NamePtr<'a>, StringPtr<'a>, u64),
    Num(NamePtr<'a>, u64, u64),
}

impl<'a> std::hash::Hash for Name<'a> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u64(self.get_hash()) }
}

impl<'a> Name<'a> {
    fn get_hash(&self) -> u64 {
        match self {
            Anon => ANON_HASH,
            Str(.., hash) | Num(.., hash) => *hash,
        }
    }
}

impl<'x, 't: 'x, 'p: 't> TcCtx<'t, 'p> {
    pub(crate) fn get_pfx(&self, mut n: NamePtr<'t>) -> NamePtr<'t> {
        let anonymous = self.anonymous();
        loop {
            match self.read_name(n) {
                Anon => return n,
                Str(pfx, ..) | Num(pfx, ..) => { 
                    if pfx == anonymous {
                        return n
                    } else {
                        n = pfx 
                    }
                },
            }
        }
    }

    pub(crate) fn concat_name(&mut self, n1: NamePtr<'t>, n2: NamePtr<'t>) -> NamePtr<'t> {
        enum Seg<'a> {
            Str(StringPtr<'a>),
            Num(u64),
        }
        let mut segs = Vec::new();
        let mut cur = n2;
        loop {
            match self.read_name(cur) {
                Anon => break,
                Str(pfx, sfx, ..) => {
                    segs.push(Seg::Str(sfx));
                    cur = pfx;
                }
                Num(pfx, sfx, ..) => {
                    segs.push(Seg::Num(sfx));
                    cur = pfx;
                }
            }
        }
        let mut acc = n1;
        for seg in segs.into_iter().rev() {
            acc = match seg {
                Seg::Str(sfx) => self.str(acc, sfx),
                Seg::Num(sfx) => self.num(acc, sfx),
            };
        }
        acc
    }

    pub(crate) fn append_index_after(&mut self, n: NamePtr<'t>, idx: u64) -> NamePtr<'t> {
        match self.read_name(n) {
            Str(pfx, sfx, ..) => {
                let s = self.read_string(sfx);
                let s = self.alloc_string(CowStr::Owned(format!("{}_{}", s, idx)));
                self.str(pfx, s)
            }
            _ => {
                let s = self.alloc_string(CowStr::Owned(format!("_{}", idx)));
                self.str(n, s)
            }
        }
    }

    pub(crate) fn replace_pfx(&mut self, n: NamePtr<'t>, outgoing: NamePtr<'t>, incoming: NamePtr<'t>) -> NamePtr<'t> {
        enum Seg<'a> {
            Str(StringPtr<'a>),
            Num(u64),
        }
        let mut segs = Vec::new();
        let mut cur = n;
        let mut acc = loop {
            match self.read_name(cur) {
                Anon => {
                    break match self.read_name(outgoing) {
                        Anon => incoming,
                        _ => self.anonymous(),
                    };
                }
                Str(..) | Num(..) if cur == outgoing => break incoming,
                Str(pfx, sfx, ..) => {
                    segs.push(Seg::Str(sfx));
                    cur = pfx;
                }
                Num(pfx, sfx, ..) => {
                    segs.push(Seg::Num(sfx));
                    cur = pfx;
                }
            }
        };
        for seg in segs.into_iter().rev() {
            acc = match seg {
                Seg::Str(sfx) => self.str(acc, sfx),
                Seg::Num(sfx) => self.num(acc, sfx),
            };
        }
        acc
    }
}
