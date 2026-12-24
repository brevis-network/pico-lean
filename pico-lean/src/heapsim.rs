//! The precheck child's estimate of the guest's heap use.
//!
//! The guest is RV64, so the checker makes the same allocation requests natively as in the guest.
//! This global allocator serves them from the selected host allocator, and in the precheck child
//! replays each one through a model of the guest's allocator (pico-sdk's `SimpleAlloc`: size
//! lists, a large list, a bump pointer that only moves up) to find how far the guest's bump
//! pointer would move. Past the guest's heap the child stops at once, as the guest would.
//! Everywhere else the model is off, and costs one relaxed load per request.

#[cfg(not(feature = "jemalloc"))]
use std::alloc::System as HostAllocator;
use std::{
    alloc::{GlobalAlloc, Layout},
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering},
};
#[cfg(feature = "jemalloc")]
use tikv_jemallocator::Jemalloc as HostAllocator;

/// The precheck child's exit code when the model runs out of guest heap.
pub const EXIT_OUT_OF_HEAP: i32 = 75;

// pico-sdk `heap.rs`: block sizes of 8..=1024 by 8, then four an octave up to 1 MiB.
const GRANULE: usize = 8;
const SMALL_MAX: usize = 1 << 10;
const MEDIUM_MAX: usize = 1 << 20;
const SMALL_SIZES: usize = SMALL_MAX / GRANULE;
const MEDIUM_SIZES: usize = 4 * (MEDIUM_MAX.ilog2() - SMALL_MAX.ilog2()) as usize;
const SIZES: usize = SMALL_SIZES + MEDIUM_SIZES;
/// Large free blocks the model remembers; new large free blocks past this are not remembered (a
/// pessimistic estimate).
const LARGE_CAP: usize = 4096;

fn size_index(size: usize) -> usize {
    if size <= SMALL_MAX {
        size.saturating_sub(1) / GRANULE
    } else {
        let s = size - 1;
        let octave = s.ilog2() as usize;
        SMALL_SIZES + 4 * (octave - SMALL_MAX.ilog2() as usize) + ((s >> (octave - 2)) & 3)
    }
}

fn list_size(index: usize) -> usize {
    if index < SMALL_SIZES {
        (index + 1) * GRANULE
    } else {
        let i = index - SMALL_SIZES;
        let octave = SMALL_MAX.ilog2() as usize + i / 4;
        (5 + i % 4) << (octave - 2)
    }
}

fn block_size(size: usize) -> usize {
    if size <= MEDIUM_MAX {
        list_size(size_index(size))
    } else {
        size.next_multiple_of(GRANULE)
    }
}

fn fitting_index(len: usize) -> usize {
    let index = size_index(len);
    if list_size(index) > len {
        index - 1
    } else {
        index
    }
}

/// What the model counts; read after the check.
#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    /// The guest heap the requests would take: the model's bump pointer at its highest.
    pub heap_peak: u64,
    /// Bytes requested by alloc and realloc: a measure of the checker's work.
    pub bytes: u64,
    /// How many requests those were.
    pub requests: u64,
}

struct Model {
    on: bool,
    /// The guest's heap size; 0 means no limit.
    limit: u64,
    free: [u64; SIZES],
    large: [usize; LARGE_CAP],
    large_len: usize,
    bump: u64,
    /// The host address of the block the bump pointer handed out last, and the bump pointer
    /// right after it: while they still match, that block grows in place.
    last: usize,
    last_end: u64,
    bytes: u64,
    requests: u64,
    /// Bytes requested and not freed yet, and their highest value since the last [`mark`].
    live: u64,
    live_peak: u64,
    /// The stack of the thread being profiled, as `(lowest address, highest address)`, and the
    /// lowest address a request came from since the last [`mark`]. `(0, 0)`: not tracked.
    stack: (usize, usize),
    stack_low: usize,
}

impl Model {
    const fn new() -> Self {
        Model {
            on: false,
            limit: 0,
            free: [0; SIZES],
            large: [0; LARGE_CAP],
            large_len: 0,
            bump: 0,
            last: 0,
            last_end: 0,
            bytes: 0,
            requests: 0,
            live: 0,
            live_peak: 0,
            stack: (0, 0),
            stack_low: usize::MAX,
        }
    }

    /// Count a request of `size` bytes (`freed` of them given back by a realloc), made by code
    /// whose stack pointer is about `sp`.
    fn requested(&mut self, size: usize, freed: usize, sp: usize) {
        self.bytes += size as u64;
        self.requests += 1;
        self.live = (self.live + size as u64).saturating_sub(freed as u64);
        self.live_peak = self.live_peak.max(self.live);
        if sp >= self.stack.0 && sp < self.stack.1 && sp < self.stack_low {
            self.stack_low = sp;
        }
    }

    /// New memory at the bump pointer, aligned as the guest aligns it (`take(len, align)`). The
    /// model counts from the heap's start, which is 16-aligned, so padding for larger alignments
    /// is approximate.
    fn take_new(&mut self, len: usize, align: usize, host: usize) -> bool {
        let start = self.bump.next_multiple_of(align.max(GRANULE) as u64);
        let end = start + len as u64;
        if self.limit != 0 && end > self.limit {
            return false;
        }
        self.bump = end;
        self.last = host;
        self.last_end = end;
        true
    }

    fn recycle(&mut self, len: usize) {
        if len > MEDIUM_MAX {
            self.push_large(len);
        } else if len >= GRANULE {
            self.free[fitting_index(len)] += 1;
        }
    }

    fn push_large(&mut self, len: usize) {
        if self.large_len < LARGE_CAP {
            self.large[self.large_len] = len;
            self.large_len += 1;
        }
    }

    fn take_large(&mut self, len: usize) -> bool {
        let best = self.large[..self.large_len]
            .iter()
            .enumerate()
            .filter(|(_, &l)| l >= len)
            .min_by_key(|(_, &l)| l)
            .map(|(i, &l)| (i, l));
        let Some((i, l)) = best else {
            return false;
        };
        self.large_len -= 1;
        self.large[i] = self.large[self.large_len];
        self.recycle(l - len);
        true
    }

    /// `alloc` for a request of `size` at `align` that the host served at `host`; false when the
    /// guest would be out of memory.
    fn alloc(&mut self, size: usize, align: usize, host: usize) -> bool {
        if size <= MEDIUM_MAX {
            let index = size_index(size);
            if self.free[index] > 0 {
                self.free[index] -= 1;
                return true;
            }
            if self.take_new(list_size(index), align, host) {
                return true;
            }
            // The heap is full: split a larger free block, as the guest does.
            let len = list_size(index);
            if let Some(larger) = (index + 1..SIZES).find(|&i| self.free[i] > 0) {
                self.free[larger] -= 1;
                self.recycle(list_size(larger) - len);
                return true;
            }
            return self.take_large(len);
        }
        let len = block_size(size);
        self.take_large(len) || self.take_new(len, align, host)
    }

    fn dealloc(&mut self, size: usize, host: usize) {
        // A freed block goes on a list: it no longer ends at the bump pointer as a live block.
        if self.last == host {
            self.last = 0;
        }
        if size <= MEDIUM_MAX {
            self.free[size_index(size)] += 1;
        } else {
            self.push_large(block_size(size));
        }
    }

    fn realloc(
        &mut self,
        old: usize,
        old_host: usize,
        new: usize,
        align: usize,
        new_host: usize,
    ) -> bool {
        let (old_len, new_len) = (block_size(old), block_size(new));
        if new_len <= old_len {
            if self.last == old_host {
                // A shrunk block no longer ends at the bump pointer: its tail went on a list.
                self.last = if new_len == old_len { new_host } else { 0 };
            }
            self.recycle(old_len - new_len);
            return true;
        }
        if self.last == old_host && self.last_end == self.bump {
            let end = self.bump + (new_len - old_len) as u64;
            if self.limit == 0 || end <= self.limit {
                self.bump = end;
                self.last = new_host;
                self.last_end = end;
                return true;
            }
        }
        let bump = self.bump;
        if !self.alloc(new, align, new_host) {
            return false;
        }
        if self.bump == bump {
            self.dealloc(old, old_host);
        } else {
            // A fresh guest block is now last. Freeing the old one must not clear
            // that marker when the host grew in place (old_host == new_host).
            self.recycle(old_len);
        }
        true
    }
}

struct Shared(UnsafeCell<Model>);
// SAFETY: every access holds `LOCK`.
unsafe impl Sync for Shared {}

static ON: AtomicBool = AtomicBool::new(false);
static LOCK: AtomicBool = AtomicBool::new(false);
static MODEL: Shared = Shared(UnsafeCell::new(Model::new()));

fn with_model<R>(f: impl FnOnce(&mut Model) -> R) -> R {
    while LOCK
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        std::hint::spin_loop();
    }
    // SAFETY: `LOCK` is held, and nothing in `f` allocates.
    let r = f(unsafe { &mut *MODEL.0.get() });
    LOCK.store(false, Ordering::Release);
    r
}

fn out_of_heap(limit: u64) -> ! {
    let msg = format_no_alloc(limit);
    // SAFETY: plain writes and exit; nothing here allocates.
    unsafe {
        libc::write(2, msg.as_ptr().cast(), msg.len());
        libc::_exit(EXIT_OUT_OF_HEAP);
    }
}

/// The out-of-heap message, built on the stack.
fn format_no_alloc(limit: u64) -> [u8; 96] {
    let mut buf = [b' '; 96];
    let head = b"precheck: the guest heap model ran out of memory (limit ";
    buf[..head.len()].copy_from_slice(head);
    let mut digits = [0u8; 20];
    let mut n = limit;
    let mut i = digits.len();
    loop {
        i -= 1;
        digits[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    let mut at = head.len();
    for &d in &digits[i..] {
        buf[at] = d;
        at += 1;
    }
    for &b in b" bytes)\n" {
        buf[at] = b;
        at += 1;
    }
    buf
}

/// The process's global allocator; see the module documentation.
pub struct GuestHeapModel;

unsafe impl GlobalAlloc for GuestHeapModel {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = HostAllocator.alloc(layout);
        if ON.load(Ordering::Relaxed) && !p.is_null() {
            let sp = stack_pointer();
            let (ok, limit) = with_model(|m| {
                m.requested(layout.size(), 0, sp);
                (
                    !m.on || m.alloc(layout.size(), layout.align(), p as usize),
                    m.limit,
                )
            });
            if !ok {
                out_of_heap(limit);
            }
        }
        p
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = HostAllocator.alloc_zeroed(layout);
        if ON.load(Ordering::Relaxed) && !p.is_null() {
            let sp = stack_pointer();
            let (ok, limit) = with_model(|m| {
                m.requested(layout.size(), 0, sp);
                (
                    !m.on || m.alloc(layout.size(), layout.align(), p as usize),
                    m.limit,
                )
            });
            if !ok {
                out_of_heap(limit);
            }
        }
        p
    }

    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        if ON.load(Ordering::Relaxed) {
            with_model(|m| {
                m.live = m.live.saturating_sub(layout.size() as u64);
                if m.on {
                    m.dealloc(layout.size(), p as usize);
                }
            });
        }
        HostAllocator.dealloc(p, layout)
    }

    #[inline]
    unsafe fn realloc(&self, p: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let q = HostAllocator.realloc(p, layout, new_size);
        if ON.load(Ordering::Relaxed) && !q.is_null() {
            let sp = stack_pointer();
            let (ok, limit) = with_model(|m| {
                m.requested(new_size, layout.size(), sp);
                (
                    !m.on
                        || m.realloc(
                            layout.size(),
                            p as usize,
                            new_size,
                            layout.align(),
                            q as usize,
                        ),
                    m.limit,
                )
            });
            if !ok {
                out_of_heap(limit);
            }
        }
        q
    }
}

/// An address in the caller's stack frame: how deep the stack is where a request is made.
#[inline(always)]
fn stack_pointer() -> usize {
    let here = 0u8;
    std::hint::black_box(&here) as *const u8 as usize
}

/// The model's counters at one moment of a profile run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Mark {
    /// Bytes requested so far, and in how many requests.
    pub bytes: u64,
    pub requests: u64,
    /// The model's bump pointer: the guest heap taken so far.
    pub bump: u64,
    /// Bytes requested and not freed.
    pub live: u64,
    /// The highest `live` since the mark before this one.
    pub live_peak: u64,
    /// The deepest stack a request came from since the mark before this one, in bytes below the
    /// top of the tracked thread's stack; 0 when no stack is tracked or nothing was requested.
    pub stack: u64,
}

/// Read the counters and start the peaks (`live_peak`, `stack`) again. Allocates nothing.
pub fn mark() -> Mark {
    with_model(|m| {
        let mark = Mark {
            bytes: m.bytes,
            requests: m.requests,
            bump: m.bump,
            live: m.live,
            live_peak: m.live_peak,
            stack: if m.stack_low == usize::MAX {
                0
            } else {
                (m.stack.1 - m.stack_low) as u64
            },
        };
        m.live_peak = m.live;
        m.stack_low = usize::MAX;
        mark
    })
}

/// Track the stack depth of the calling thread, whose stack is `size` bytes: requests made from
/// its stack count towards [`Mark::stack`]. Call on that thread, near the top of its stack.
pub fn track_stack(size: usize) {
    let top = stack_pointer();
    with_model(|m| {
        m.stack = (top.saturating_sub(size), top + 1);
        m.stack_low = usize::MAX;
    });
}

/// Start the model with a guest heap of `limit` bytes (0: no limit). Call once, in the child.
pub fn start(limit: u64) {
    with_model(|m| {
        m.on = true;
        m.limit = limit;
    });
    ON.store(true, Ordering::Relaxed);
}

/// Stop the model and return what it counted. Requests after this are not modelled.
pub fn stop() -> Stats {
    ON.store(false, Ordering::Relaxed);
    with_model(|m| {
        m.on = false;
        Stats {
            heap_peak: m.bump,
            bytes: m.bytes,
            requests: m.requests,
        }
    })
}

/// Cumulative bytes requested so far while the model is active (does not allocate).
pub fn current_bytes() -> u64 {
    with_model(|m| m.bytes)
}

/// The guest's heap size for `elf`: from the end of its image (`_heap_start`, right after
/// `.bss`) to Pico's fixed `HEAP_END`.
pub fn guest_heap_bytes(elf: &[u8]) -> anyhow::Result<u64> {
    use anyhow::{ensure, Context};
    let u16_at = |o: usize| u16::from_le_bytes(elf[o..o + 2].try_into().unwrap()) as usize;
    let u32_at = |o: usize| u32::from_le_bytes(elf[o..o + 4].try_into().unwrap());
    let u64_at = |o: usize| u64::from_le_bytes(elf[o..o + 8].try_into().unwrap());
    ensure!(
        elf.len() >= 64 && elf[..4] == *b"\x7fELF" && elf[4] == 2 && elf[5] == 1,
        "the guest ELF is not a little-endian ELF64"
    );
    let (phoff, phentsize, phnum) = (u64_at(0x20), u16_at(0x36), u16_at(0x38));
    let headers_end = usize::try_from(phoff)
        .ok()
        .and_then(|o| phnum.checked_mul(phentsize)?.checked_add(o));
    let phoff = match headers_end {
        Some(end) if phentsize >= 0x30 && end <= elf.len() => phoff as usize,
        _ => anyhow::bail!("the guest ELF's program headers are out of range"),
    };
    let mut image_end = 0u64;
    for h in (0..phnum).map(|i| phoff + i * phentsize) {
        if u32_at(h) == 1 {
            // PT_LOAD: p_vaddr + p_memsz.
            let end = u64_at(h + 0x10)
                .checked_add(u64_at(h + 0x28))
                .context("a guest ELF segment ends past the address space")?;
            image_end = image_end.max(end);
        }
    }
    let heap_end = pico_vm::primitives::layout::HEAP_END;
    ensure!(
        image_end < heap_end,
        "the guest image reaches past the heap"
    );
    // `pico.ld` starts the heap at the next multiple of 16.
    Ok(heap_end - image_end.next_multiple_of(16))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes_match_the_guest_allocator() {
        assert_eq!(SIZES, 168);
        assert_eq!(list_size(SIZES - 1), MEDIUM_MAX);
        for size in [
            1, 8, 9, 1024, 1025, 1280, 1281, 2048, 2049, 3000, MEDIUM_MAX,
        ] {
            let l = block_size(size);
            assert!(l >= size && (size_index(size) == 0 || list_size(size_index(size) - 1) < size));
        }
        assert_eq!(block_size(3000), 3072);
        assert_eq!(block_size(MEDIUM_MAX + 1), MEDIUM_MAX + 8);
    }

    #[test]
    fn freed_blocks_are_reused_and_the_last_block_grows_in_place() {
        let mut m = Model::new();
        assert!(m.alloc(100, 8, 1));
        assert!(m.alloc(100, 8, 2));
        m.dealloc(100, 2);
        assert!(m.alloc(97, 8, 3));
        assert_eq!(m.bump, 208);
        // Block 3 is not the last one handed out: growing moves it.
        assert!(m.alloc(64, 8, 4));
        assert!(m.realloc(64, 4, 4096, 8, 4));
        assert_eq!(m.bump, 208 + 4096);
        assert!(m.realloc(97, 3, 200, 8, 5));
        assert_eq!(m.bump, 208 + 4096 + 200);
    }

    #[test]
    fn guest_growth_does_not_depend_on_whether_the_host_moves_the_block() {
        for new_host in [1, 3] {
            let mut m = Model::new();
            assert!(m.alloc(8, 8, 1));
            assert!(m.alloc(8, 8, 2));
            // Only the host can grow block 1 in place. Its new guest block is now last.
            assert!(m.realloc(8, 1, 16, 8, new_host));
            assert!(m.realloc(16, new_host, 32, 8, new_host));
            assert_eq!(m.bump, 8 + 8 + 32);
        }
    }

    #[test]
    fn a_limit_stops_the_model_after_splitting_what_is_free() {
        let mut m = Model::new();
        m.limit = 4096;
        assert!(m.alloc(2048, 8, 1));
        assert!(m.alloc(2048, 8, 2));
        assert!(!m.alloc(8, 8, 3));
        m.dealloc(2048, 2);
        // Full: 8 bytes come out of the free 2 KiB block.
        assert!(m.alloc(8, 8, 4));
        assert_eq!(m.bump, 4096);
    }

    #[test]
    fn a_shrunk_or_freed_last_block_no_longer_grows_in_place() {
        let mut m = Model::new();
        assert!(m.alloc(4096, 8, 1));
        assert!(m.realloc(4096, 1, 2048, 8, 1));
        // The tail is on a list now, so growing takes new memory past it.
        assert!(m.realloc(2048, 1, 8192, 8, 2));
        assert_eq!(m.bump, 4096 + 8192);
        m.dealloc(8192, 2);
        // Taken again from its list (the host may reuse the address): it is not the block the
        // bump pointer handed out last, so growing it takes new memory.
        assert!(m.alloc(8192, 8, 2));
        assert!(m.realloc(8192, 2, 16384, 8, 3));
        assert_eq!(m.bump, 4096 + 8192 + 16384);
    }

    #[test]
    fn live_bytes_follow_requests_and_frees_and_keep_their_peak() {
        let mut m = Model::new();
        m.requested(100, 0, 0);
        m.requested(50, 0, 0);
        assert_eq!((m.bytes, m.live, m.live_peak), (150, 150, 150));
        assert_eq!(m.requests, 2);
        // A realloc from 50 to 80 bytes requests 80 and gives 50 back.
        m.requested(80, 50, 0);
        assert_eq!((m.bytes, m.live, m.live_peak), (230, 180, 180));
        m.live = m.live.saturating_sub(100);
        m.requested(10, 0, 0);
        assert_eq!((m.live, m.live_peak), (90, 180));
    }

    #[test]
    fn the_deepest_request_inside_the_tracked_stack_is_kept() {
        let mut m = Model::new();
        m.stack = (1000, 2001);
        m.requested(1, 0, 1500);
        m.requested(1, 0, 1800);
        assert_eq!(m.stack_low, 1500);
        // Requests from other threads' stacks do not count.
        m.requested(1, 0, 999);
        m.requested(1, 0, 2001);
        assert_eq!(m.stack_low, 1500);
        m.requested(1, 0, 1000);
        assert_eq!(m.stack_low, 1000);
    }

    #[test]
    fn new_memory_is_aligned_as_the_guest_aligns_it() {
        let mut m = Model::new();
        assert!(m.alloc(8, 8, 1));
        assert!(m.alloc(64, 64, 2));
        assert_eq!(m.bump, 64 + 64);
    }

    #[test]
    fn heap_size_of_the_shipped_guests() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../guest/elf");
        for name in [
            "pico-lean-guest.elf",
            "pico-lean-leaf.elf",
            "pico-lean-agg.elf",
        ] {
            let Ok(elf) = std::fs::read(dir.join(name)) else {
                continue;
            };
            // The heap runs from `_heap_start`, where the image ends (2 to 4 MiB up), to
            // `_heap_end` 0x777f0000. `guest/elf-tests` holds each ELF's `_heap_start` to the end
            // of its image, so no address of one build is written here.
            let heap = guest_heap_bytes(&elf).unwrap();
            assert!(
                (0x777f_0000 - 0x40_0000..=0x777f_0000 - 0x20_0000).contains(&heap),
                "{name}: {heap:#x}"
            );
            // Program headers past the end of the file are an error, not a panic.
            let mut bad = elf[..64].to_vec();
            bad[0x20..0x28].copy_from_slice(&u64::MAX.to_le_bytes());
            assert!(guest_heap_bytes(&bad).is_err());
        }
    }
}
