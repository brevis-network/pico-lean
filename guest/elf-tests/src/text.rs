//! An ELF's code read statically: the instructions as the prover decodes them (the rows of the
//! program table), the functions of the symbol table, and every `ecall` with the syscall it
//! makes.
//!
//! A guest's claims of other proofs bind only if its run ends through the SDK's halt, which
//! commits the SHA-256 of the output (eight `COMMIT` ecalls), then the digest the claims were
//! folded into (eight `COMMIT_DEFERRED_PROOFS` ecalls), then halts. A program that could commit
//! its output and halt without the second eight would prove with its claims unchecked.
//! [`Text::halt`] holds an ELF to the shape that excludes it.

use std::{collections::BTreeMap, sync::Arc};

use elf::{
    abi::{PF_X, PT_LOAD, STT_FUNC},
    endian::LittleEndian,
    ElfBytes,
};
use pico_vm::compiler::riscv::{instruction::Instruction, opcode::Opcode, program::Program};

/// Syscall codes, as the guest passes them in `t0` (`pico_sdk::riscv_ecalls`).
pub mod syscall {
    pub const HALT: u32 = 0x00;
    pub const WRITE: u32 = 0x02;
    pub const COMMIT: u32 = 0x10;
    pub const COMMIT_DEFERRED_PROOFS: u32 = 0x1a;
    pub const VERIFY_PICO_PROOF: u32 = 0x1b;
    pub const HINT_LEN: u32 = 0xf0;
    pub const HINT_READ: u32 = 0xf1;
    pub const MEMCPY: u32 = 0x136;
    pub const MEMSET: u32 = 0x137;
    pub const SHA_EXTEND: u32 = 0x0030_0105;
    pub const SHA_COMPRESS: u32 = 0x0001_0106;
}

const T0: u8 = 5;
const A0: u8 = 10;

/// A function of the symbol table.
#[derive(Debug, Clone)]
pub struct Function {
    pub name: String,
    pub start: u64,
    pub end: u64,
}

/// An `ecall` instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ecall {
    pub pc: u64,
    /// The syscall code, when the code loads a constant into `t0` in the straight line before
    /// the `ecall`.
    pub code: Option<u32>,
    /// The first argument, when `a0` is such a constant too.
    pub a0: Option<u64>,
}

/// The one place a program commits and halts.
#[derive(Debug, Clone)]
pub struct Halt {
    /// The function that holds every `COMMIT`, `COMMIT_DEFERRED_PROOFS` and `HALT` ecall.
    pub function: String,
    /// The first `COMMIT` ecall and the `HALT` ecall: the run of instructions between them.
    pub first_commit: u64,
    pub halt: u64,
    /// Conditional branches inside the run, each with its target. All leave the run.
    pub branches_out: Vec<(u64, u64)>,
}

pub struct Text {
    program: Arc<Program>,
    functions: Vec<Function>,
    /// Every named symbol with its value.
    symbols: BTreeMap<String, u64>,
    /// The loaded segments that are not code, each with its address.
    data: Vec<(u64, Vec<u8>)>,
    /// Where the loaded image ends in memory.
    image_end: u64,
}

impl Text {
    pub fn read(elf: &[u8]) -> Self {
        let program = crate::compile(elf);
        let file = ElfBytes::<LittleEndian>::minimal_parse(elf).expect("an ELF file");
        let (symbols, strings) = file
            .symbol_table()
            .expect("a readable symbol table")
            .expect("the ELF has a symbol table");
        let mut functions: Vec<Function> = symbols
            .iter()
            .filter(|s| s.st_symtype() == STT_FUNC && s.st_size > 0)
            .map(|s| Function {
                name: strings.get(s.st_name as usize).unwrap_or("").to_string(),
                start: s.st_value,
                end: s.st_value + s.st_size,
            })
            .collect();
        functions.sort_by_key(|f| (f.start, f.end));
        let symbols = symbols
            .iter()
            .filter_map(|s| {
                Some((
                    strings.get(s.st_name as usize).ok()?.to_string(),
                    s.st_value,
                ))
            })
            .collect();
        let data = file
            .segments()
            .expect("program headers")
            .iter()
            .filter(|segment| segment.p_type == PT_LOAD && segment.p_flags & PF_X == 0)
            .map(|segment| {
                let bytes = file
                    .segment_data(&segment)
                    .expect("a segment inside the file");
                (segment.p_vaddr, bytes.to_vec())
            })
            .collect();
        let image_end = file
            .segments()
            .expect("program headers")
            .iter()
            .filter(|segment| segment.p_type == PT_LOAD)
            .map(|segment| segment.p_vaddr + segment.p_memsz)
            .max()
            .expect("a loaded segment");
        Self {
            program,
            functions,
            symbols,
            data,
            image_end,
        }
    }

    /// The end of the last loaded segment in memory.
    pub fn image_end(&self) -> u64 {
        self.image_end
    }

    /// The address of the first word of the initial data.
    pub fn data_start(&self) -> u64 {
        self.data
            .first()
            .expect("a data segment")
            .0
            .next_multiple_of(4)
    }

    /// The address of the instruction that sets `t0` for the `ecall` at `pc`.
    pub fn code_load_before(&self, pc: u64) -> u64 {
        let mut index = ((pc - self.program.pc_base) / 4) as usize;
        loop {
            index -= 1;
            if self.instructions()[index].op_a == T0 {
                return self.pc(index);
            }
        }
    }

    /// The value of the symbol `name`.
    pub fn symbol(&self, name: &str) -> Option<u64> {
        self.symbols.get(name).copied()
    }

    pub fn instructions(&self) -> &[Instruction] {
        &self.program.instructions
    }

    pub fn pc(&self, index: usize) -> u64 {
        self.program.pc_base + 4 * index as u64
    }

    /// The function whose symbol covers `pc`.
    pub fn function_at(&self, pc: u64) -> Option<&Function> {
        self.functions.iter().find(|f| f.start <= pc && pc < f.end)
    }

    pub fn functions_named(&self, part: &str) -> Vec<&Function> {
        self.functions
            .iter()
            .filter(|f| f.name.contains(part))
            .collect()
    }

    /// The address the instruction at `index` goes to, when the code fixes it: a `jal`, a
    /// conditional branch, or the `jalr` of an `auipc`/`jalr` (or `lui`/`jalr`) pair, which is
    /// how this toolchain writes a call or a far jump. `None` for every other instruction, a
    /// `jalr` on a computed address included.
    pub fn direct_target(&self, index: usize) -> Option<u64> {
        let i = &self.instructions()[index];
        match i.opcode {
            Opcode::JAL => Some(self.pc(index).wrapping_add(i.op_b)),
            Opcode::BEQ | Opcode::BNE | Opcode::BLT | Opcode::BGE | Opcode::BLTU | Opcode::BGEU => {
                Some(self.pc(index).wrapping_add(i.op_c))
            }
            Opcode::JALR if index > 0 => {
                // `auipc` and `lui` are decoded as an addition of two immediates.
                let upper = &self.instructions()[index - 1];
                let pair = upper.opcode == Opcode::ADD
                    && upper.imm_b
                    && upper.imm_c
                    && u64::from(upper.op_a) == i.op_b
                    && upper.op_a != 0;
                pair.then(|| upper.op_b.wrapping_add(upper.op_c).wrapping_add(i.op_c))
            }
            _ => None,
        }
    }

    /// Every address the code names as the target of a jump, a call or a branch, with one of
    /// the instructions that go there.
    pub fn direct_targets(&self) -> BTreeMap<u64, u64> {
        (0..self.instructions().len())
            .filter_map(|i| Some((self.direct_target(i)?, self.pc(i))))
            .collect()
    }

    /// The `jalr` instructions on a computed address: returns, calls through a pointer, jumps
    /// through a table.
    pub fn indirect_jumps(&self) -> usize {
        (0..self.instructions().len())
            .filter(|&i| self.instructions()[i].opcode == Opcode::JALR)
            .filter(|&i| self.direct_target(i).is_none())
            .count()
    }

    /// The first address in `range` that the initial data holds as a 32-bit word, with where
    /// it is. A code address in data is 32 bits wide in a table of jump targets and the low
    /// half of a function pointer, so both are found.
    fn address_in_data(&self, range: std::ops::RangeInclusive<u64>) -> Option<(u64, u64)> {
        self.data.iter().find_map(|(base, bytes)| {
            // Words at every 4-byte step of the address.
            let skip = (4 - base % 4) as usize % 4;
            let (words, _) = bytes.get(skip..)?.as_chunks::<4>();
            words.iter().enumerate().find_map(|(n, word)| {
                let word = u64::from(u32::from_le_bytes(*word));
                range
                    .contains(&word)
                    .then_some((base + (skip + 4 * n) as u64, word))
            })
        })
    }

    /// The value of register `reg` just before the instruction at `index`, when the straight
    /// line of code above it sets it to a constant: `li`, `lui` with `addi` or `addiw`, or a
    /// move of such a register. `None` as soon as the line is not straight (an instruction that
    /// can go elsewhere, or one that a jump of the program arrives at) or the value is not a
    /// constant.
    fn constant_before(
        &self,
        index: usize,
        reg: u8,
        targets: &BTreeMap<u64, u64>,
        depth: u32,
    ) -> Option<u64> {
        if reg == 0 {
            return Some(0);
        }
        if depth == 0 {
            return None;
        }
        let mut at = index;
        loop {
            // Another path may arrive at `at` with another value in the register.
            if targets.contains_key(&self.pc(at)) || at == 0 {
                return None;
            }
            at -= 1;
            let i = &self.instructions()[at];
            match i.opcode {
                Opcode::JAL
                | Opcode::JALR
                | Opcode::BEQ
                | Opcode::BNE
                | Opcode::BLT
                | Opcode::BGE
                | Opcode::BLTU
                | Opcode::BGEU
                | Opcode::ECALL
                | Opcode::EBREAK
                | Opcode::UNIMP => return None,
                Opcode::SB | Opcode::SH | Opcode::SW | Opcode::SD => continue,
                _ => {}
            }
            if i.op_a != reg {
                continue;
            }
            return match (i.opcode, i.imm_b, i.imm_c) {
                // `lui`: both operands are immediates.
                (Opcode::ADD, true, true) => Some(i.op_b.wrapping_add(i.op_c)),
                // `addi rd, rs, imm`, which is also `li` (rs = zero) and `mv` (imm = 0).
                (Opcode::ADD, false, true) => {
                    let base = self.constant_before(at, i.op_b as u8, targets, depth - 1)?;
                    Some(base.wrapping_add(i.op_c))
                }
                // `addiw`: the 32-bit sum, sign-extended.
                (Opcode::ADDW, false, true) => {
                    let base = self.constant_before(at, i.op_b as u8, targets, depth - 1)?;
                    Some(base.wrapping_add(i.op_c) as u32 as i32 as i64 as u64)
                }
                _ => None,
            };
        }
    }

    /// Every `ecall` of the program.
    pub fn ecalls(&self) -> Vec<Ecall> {
        let targets = self.direct_targets();
        self.instructions()
            .iter()
            .enumerate()
            .filter(|(_, i)| i.opcode == Opcode::ECALL)
            .map(|(index, _)| Ecall {
                pc: self.pc(index),
                code: self
                    .constant_before(index, T0, &targets, 4)
                    .map(|code| code as u32),
                a0: self.constant_before(index, A0, &targets, 4),
            })
            .collect()
    }

    /// The `ecall`s by syscall code. Fails if the code of one cannot be read: an `ecall` with an
    /// unknown code could be any syscall.
    pub fn syscalls(&self) -> Result<BTreeMap<u32, Vec<Ecall>>, String> {
        let mut by_code: BTreeMap<u32, Vec<Ecall>> = BTreeMap::new();
        for ecall in self.ecalls() {
            let code = ecall.code.ok_or_else(|| {
                format!(
                    "the ecall at {:#x} ({}) takes a syscall code that is not a constant",
                    ecall.pc,
                    self.function_at(ecall.pc).map_or("?", |f| &f.name)
                )
            })?;
            by_code.entry(code).or_default().push(ecall);
        }
        Ok(by_code)
    }

    /// Holds the program to the one shape in which a run that commits its output and halts has
    /// also committed the digest of its claims:
    ///
    /// 1. the program has exactly eight `COMMIT` ecalls, eight `COMMIT_DEFERRED_PROOFS` ecalls
    ///    and one `HALT` ecall, in this order of addresses, with the word indices 0 to 7 as
    ///    constants, all inside the SDK's `halt_with_reason`;
    /// 2. from the first of them to the last the code is a straight line: no call, no jump, no
    ///    other ecall, and no instruction the program does not have; a conditional branch may
    ///    only leave the run;
    /// 3. no jump, call or branch whose target the code fixes arrives inside the run, from
    ///    anywhere in the program, and no word of the initial data is an address inside it (an
    ///    entry of a table of jump targets or a function pointer would be one).
    ///
    /// So the `HALT` ecall, the only one, is reached with all sixteen commits done or not at
    /// all. What this cannot see is a jump on a computed address into the middle of the run:
    /// the compiler makes such jumps only to function entries, return addresses and the
    /// entries of its tables, none of which is inside the run by 2 and 3, and the guests have
    /// no `unsafe` code of their own that could make another.
    pub fn halt(&self) -> Result<Halt, String> {
        let syscalls = self.syscalls()?;
        let sites = |code: u32| syscalls.get(&code).cloned().unwrap_or_default();
        let (commits, deferred, halts) = (
            sites(syscall::COMMIT),
            sites(syscall::COMMIT_DEFERRED_PROOFS),
            sites(syscall::HALT),
        );
        if (commits.len(), deferred.len(), halts.len()) != (8, 8, 1) {
            return Err(format!(
                "{} COMMIT, {} COMMIT_DEFERRED_PROOFS and {} HALT ecalls; expected 8, 8 and 1",
                commits.len(),
                deferred.len(),
                halts.len()
            ));
        }
        let sequence: Vec<Ecall> = commits
            .iter()
            .chain(&deferred)
            .chain(&halts)
            .copied()
            .collect();
        if !sequence.windows(2).all(|pair| pair[0].pc < pair[1].pc) {
            return Err("the commits and the halt are not in order of address".into());
        }
        for run in [&commits, &deferred] {
            let indices: Vec<Option<u64>> = run.iter().map(|e| e.a0).collect();
            if indices != (0..8).map(Some).collect::<Vec<_>>() {
                return Err(format!("a run of commits has the word indices {indices:?}"));
            }
        }
        let (first, last) = (sequence[0].pc, sequence[16].pc);
        let function = self
            .function_at(first)
            .filter(|f| f.name.contains("halt_with_reason"))
            .filter(|f| last < f.end)
            .ok_or("the commits and the halt are not inside `halt_with_reason`")?;

        let (from, to) = (
            ((first - self.program.pc_base) / 4) as usize,
            ((last - self.program.pc_base) / 4) as usize,
        );
        let mut branches_out = Vec::new();
        for index in from..=to {
            let (i, pc) = (&self.instructions()[index], self.pc(index));
            match i.opcode {
                Opcode::JAL | Opcode::JALR | Opcode::EBREAK | Opcode::UNIMP => {
                    return Err(format!(
                        "{:?} at {pc:#x}, inside the run of commits",
                        i.opcode
                    ))
                }
                Opcode::ECALL if !sequence.iter().any(|e| e.pc == pc) => {
                    return Err(format!(
                        "another ecall at {pc:#x}, inside the run of commits"
                    ))
                }
                _ => {}
            }
            if let Some(target) = self.direct_target(index) {
                if (first..=last).contains(&target) {
                    return Err(format!(
                        "the branch at {pc:#x} stays inside the run of commits"
                    ));
                }
                branches_out.push((pc, target));
            }
        }
        if let Some((target, source)) = self.direct_targets().range(first..=last).next() {
            return Err(format!(
                "the instruction at {source:#x} goes to {target:#x}, inside the run of commits"
            ));
        }
        if let Some((addr, word)) = self.address_in_data(first..=last) {
            return Err(format!(
                "the word at {addr:#x} of the initial data is {word:#x}, an address inside the \
                 run of commits"
            ));
        }
        Ok(Halt {
            function: function.name.clone(),
            first_commit: first,
            halt: last,
            branches_out,
        })
    }

    /// The functions that call the function `callee`.
    pub fn callers_of(&self, callee: &Function) -> Vec<&Function> {
        let mut callers: Vec<&Function> = (0..self.instructions().len())
            .filter(|&i| matches!(self.instructions()[i].opcode, Opcode::JAL | Opcode::JALR))
            .filter(|&i| self.direct_target(i) == Some(callee.start))
            .filter_map(|i| self.function_at(self.pc(i)))
            .collect();
        callers.dedup_by_key(|f| f.start);
        callers
    }
}

/// Instruction words for the controls of the tests, which overwrite instructions of an ELF.
pub mod encode {
    pub const NOP: u32 = 0x0000_0013;
    pub const ECALL: u32 = 0x0000_0073;

    /// `li t0, value`, for a value of up to eleven bits.
    pub const fn li_t0(value: u32) -> u32 {
        assert!(value < 1 << 11);
        value << 20 | 5 << 7 | 0x13
    }

    /// `j offset`: a jump of `offset` bytes from the instruction itself, keeping no return
    /// address.
    pub fn jump(offset: i64) -> u32 {
        assert!(offset % 2 == 0 && (-(1 << 20)..1 << 20).contains(&offset));
        let imm = offset as u32;
        (imm >> 20 & 1) << 31
            | (imm >> 1 & 0x3ff) << 21
            | (imm >> 11 & 1) << 20
            | (imm >> 12 & 0xff) << 12
            | 0x6f
    }
}

/// Overwrite the four bytes at the address `addr` of an ELF's loaded image.
pub fn patch(elf: &mut [u8], addr: u64, word: u32) {
    let offset = {
        let file = ElfBytes::<LittleEndian>::minimal_parse(elf).expect("an ELF file");
        let segment = file
            .segments()
            .expect("program headers")
            .iter()
            .find(|s| {
                s.p_type == PT_LOAD && s.p_vaddr <= addr && addr + 4 <= s.p_vaddr + s.p_filesz
            })
            .expect("an address of the file's image");
        (segment.p_offset + (addr - segment.p_vaddr)) as usize
    };
    elf[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
}
