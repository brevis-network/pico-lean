//! The precheck child's estimate of the guest's heap use.
//!
//! The guest is RV64, so the checker makes the same allocation requests natively as in the guest.
//! This global allocator serves them from the selected host allocator, and in the precheck child
//! replays each one through a model of the guest's allocator (pico-sdk's `SimpleAlloc`: size
//! lists, a large list, a bump pointer that only moves up) to find how far the guest's bump
//! pointer would move. Past the guest's heap the child stops at once, as the guest would.
//! Everywhere else the model is off, and costs one relaxed load per request.
//!
//! One case is told apart from "the run does not fit": the check of one declaration that by
//! itself needs more than the guest's whole heap. No cut of the proof helps there, since every
//! part has the same heap. The model measures it: it notes where the bump pointer stood when a
//! declaration's check began, and when the run passes the guest's heap during that check it
//! lets the check go on, to see whether the pointer moves by a whole heap from that mark. That
//! movement is a lower bound of what the declaration needs in a run of its own, which starts
//! with no freed blocks to reuse and has its input to load as well. The child's memory is
//! bounded: it stops, at the latest, one guest heap past the mark, and a request of more than
//! 1 MiB that would cross that line is refused before the host serves it.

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

/// The exit code of a check child when the check of one declaration alone needs more than the
/// guest's whole heap. The child prints [`ALONE_LINE`] with the figures first.
pub const EXIT_ONE_DECLARATION_OVER_HEAP: i32 = 76;

/// How the line starts that a child prints on its standard output before it ends with
/// [`EXIT_ONE_DECLARATION_OVER_HEAP`]: `one-declaration moved=<bytes> asked=<bytes>
/// heap=<bytes>`. `moved` is how far the declaration's check had moved the bump pointer, `asked`
/// the request that would have crossed a whole heap from where the check began.
pub const ALONE_LINE: &str = "one-declaration";

/// [`Model::check_start`] while no declaration is in check.
const NOT_IN_CHECK: u64 = u64::MAX;

/// What the model makes of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    /// The guest would serve it.
    Served,
    /// The guest's heap does not hold the run so far.
    OutOfHeap,
    /// The check of the declaration in hand had moved the bump pointer by `moved` bytes when it
    /// asked for `asked` more, across a whole guest heap from where it began.
    OneDeclaration { moved: u64, asked: u64 },
}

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
    /// The guest's whole heap, for the test of one declaration alone; 0: no such test.
    alone: u64,
    /// The bump pointer when the check of the declaration now in check began; [`NOT_IN_CHECK`]
    /// between declarations.
    check_start: u64,
    /// The pointer was let past `limit` for the check in hand: the run as a whole is over the
    /// guest's heap, and ends as that when the check returns.
    past_limit: bool,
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
            alone: 0,
            check_start: NOT_IN_CHECK,
            past_limit: false,
        }
    }

    /// Whether a declaration is in check and its own movement is being held to a whole heap.
    fn tests_alone(&self) -> bool {
        self.alone != 0 && self.check_start != NOT_IN_CHECK
    }

    /// The highest the bump pointer may go for the request in hand: the guest's heap, or for a
    /// check that was let past it (and where there is no limit) one whole heap from where the
    /// check began. `u64::MAX`: no bound.
    fn ceiling(&self) -> u64 {
        if self.limit != 0 && !self.past_limit {
            self.limit
        } else if self.tests_alone() {
            self.check_start.saturating_add(self.alone)
        } else {
            u64::MAX
        }
    }

    /// A declaration's check begins: its own movement is counted from here.
    fn enter_check(&mut self) {
        self.check_start = self.bump;
    }

    /// The check in hand has returned. A check that was let past the guest's heap stayed
    /// within a whole heap of its own: the run is over the heap as a whole, and a cut can help.
    fn leave_check(&mut self) -> Verdict {
        self.check_start = NOT_IN_CHECK;
        if self.past_limit {
            Verdict::OutOfHeap
        } else {
            Verdict::Served
        }
    }

    /// What a request of `asked` bytes that the model could not serve under its ceiling means.
    /// `None`: the run has just passed the guest's heap inside a declaration's check, which is
    /// let go on up to a whole heap of its own; the request is to be tried again.
    fn refusal(&mut self, asked: usize) -> Option<Verdict> {
        if !self.tests_alone() {
            return Some(Verdict::OutOfHeap);
        }
        if self.limit != 0 && !self.past_limit {
            self.past_limit = true;
            return None;
        }
        Some(Verdict::OneDeclaration {
            moved: self.bump - self.check_start,
            asked: asked as u64,
        })
    }

    /// [`Self::alloc`], with what a refusal means.
    fn serve(&mut self, size: usize, align: usize, host: usize) -> Verdict {
        loop {
            if self.alloc(size, align, host) {
                return Verdict::Served;
            }
            if let Some(verdict) = self.refusal(size) {
                return verdict;
            }
        }
    }

    /// [`Self::realloc`], with what a refusal means.
    fn serve_realloc(
        &mut self,
        old: usize,
        old_host: usize,
        new: usize,
        align: usize,
        new_host: usize,
    ) -> Verdict {
        loop {
            if self.realloc(old, old_host, new, align, new_host) {
                return Verdict::Served;
            }
            if let Some(verdict) = self.refusal(new) {
                return verdict;
            }
        }
    }

    /// Whether a request of more than [`MEDIUM_MAX`] bytes is past everything the model could
    /// give it: no large free block holds it, and `grow` bytes of new memory at the bump
    /// pointer would cross the last line there is (the guest's heap, or a whole heap from where
    /// the check in hand began). Asked before the host serves the request, so that one enormous
    /// request cannot make the child allocate far past that line.
    fn beyond_all(&self, len: usize, grow: usize, align: usize) -> Option<Verdict> {
        let line = if self.tests_alone() {
            self.check_start.saturating_add(self.alone)
        } else if self.limit != 0 {
            self.limit
        } else {
            return None;
        };
        if self.large[..self.large_len].iter().any(|&l| l >= len) {
            return None;
        }
        let start = self.bump.next_multiple_of(align.max(GRANULE) as u64);
        if start.saturating_add(grow as u64) <= line {
            return None;
        }
        Some(if self.tests_alone() {
            Verdict::OneDeclaration {
                moved: self.bump - self.check_start,
                asked: grow as u64,
            }
        } else {
            Verdict::OutOfHeap
        })
    }

    /// [`Self::beyond_all`] for a new block of `size` bytes.
    fn alloc_beyond_all(&self, size: usize, align: usize) -> Option<Verdict> {
        if size <= MEDIUM_MAX {
            return None;
        }
        let len = block_size(size);
        self.beyond_all(len, len, align)
    }

    /// [`Self::beyond_all`] for a block of `old` bytes at `old_host` that is to hold `new`: the
    /// last block handed out grows in place, and needs only the difference.
    fn realloc_beyond_all(
        &self,
        old: usize,
        old_host: usize,
        new: usize,
        align: usize,
    ) -> Option<Verdict> {
        let (old_len, new_len) = (block_size(old), block_size(new));
        if new <= MEDIUM_MAX || new_len <= old_len {
            return None;
        }
        let in_place = self.last == old_host && self.last_end == self.bump;
        let grow = if in_place { new_len - old_len } else { new_len };
        self.beyond_all(new_len, grow, if in_place { 1 } else { align })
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
        if end > self.ceiling() {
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
            if end <= self.ceiling() {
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

/// End the child on a verdict other than `Served`. `limit` and `alone` are the model's.
fn conclude(verdict: Verdict, limit: u64, alone: u64) {
    match verdict {
        Verdict::Served => {}
        Verdict::OutOfHeap => out_of_heap(limit),
        Verdict::OneDeclaration { moved, asked } => one_declaration_over(moved, asked, alone),
    }
}

/// A line built on the stack: nothing here may allocate.
struct Line {
    buf: [u8; 200],
    len: usize,
}

impl Line {
    fn new() -> Self {
        Line {
            buf: [0; 200],
            len: 0,
        }
    }

    fn text(mut self, text: &[u8]) -> Self {
        let n = text.len().min(self.buf.len() - self.len);
        self.buf[self.len..self.len + n].copy_from_slice(&text[..n]);
        self.len += n;
        self
    }

    fn number(self, mut n: u64) -> Self {
        let mut digits = [0u8; 20];
        let mut i = digits.len();
        loop {
            i -= 1;
            digits[i] = b'0' + (n % 10) as u8;
            n /= 10;
            if n == 0 {
                break;
            }
        }
        self.text(&digits[i..])
    }

    fn write_to(&self, fd: i32) {
        // SAFETY: a plain write of this line's own bytes.
        unsafe {
            libc::write(fd, self.buf.as_ptr().cast(), self.len);
        }
    }
}

fn one_declaration_over(moved: u64, asked: u64, alone: u64) -> ! {
    // For the log, and the figures for the parent.
    Line::new()
        .text(b"precheck: the check of one declaration moved the guest heap model's pointer by ")
        .number(moved)
        .text(b" bytes and asked for ")
        .number(asked)
        .text(b" more: alone it is past the guest's whole heap (")
        .number(alone)
        .text(b" bytes)\n")
        .write_to(2);
    Line::new()
        .text(ALONE_LINE.as_bytes())
        .text(b" moved=")
        .number(moved)
        .text(b" asked=")
        .number(asked)
        .text(b" heap=")
        .number(alone)
        .text(b"\n")
        .write_to(1);
    // SAFETY: exit; nothing here allocates.
    unsafe { libc::_exit(EXIT_ONE_DECLARATION_OVER_HEAP) }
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
        refuse_beyond_all(layout);
        let p = HostAllocator.alloc(layout);
        if ON.load(Ordering::Relaxed) && !p.is_null() {
            served(layout, p);
        }
        p
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        refuse_beyond_all(layout);
        let p = HostAllocator.alloc_zeroed(layout);
        if ON.load(Ordering::Relaxed) && !p.is_null() {
            served(layout, p);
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
        if ON.load(Ordering::Relaxed) && new_size > MEDIUM_MAX {
            let (verdict, limit, alone) = with_model(|m| {
                let verdict = if m.on {
                    m.realloc_beyond_all(layout.size(), p as usize, new_size, layout.align())
                } else {
                    None
                };
                (verdict, m.limit, m.alone)
            });
            if let Some(verdict) = verdict {
                conclude(verdict, limit, alone);
            }
        }
        let q = HostAllocator.realloc(p, layout, new_size);
        if ON.load(Ordering::Relaxed) && !q.is_null() {
            let sp = stack_pointer();
            let (verdict, limit, alone) = with_model(|m| {
                m.requested(new_size, layout.size(), sp);
                let verdict = if m.on {
                    m.serve_realloc(
                        layout.size(),
                        p as usize,
                        new_size,
                        layout.align(),
                        q as usize,
                    )
                } else {
                    Verdict::Served
                };
                (verdict, m.limit, m.alone)
            });
            conclude(verdict, limit, alone);
        }
        q
    }
}

/// Before the host is asked for a large block: end the child if the model could not give it
/// in any case ([`Model::beyond_all`]).
#[inline]
fn refuse_beyond_all(layout: Layout) {
    if ON.load(Ordering::Relaxed) && layout.size() > MEDIUM_MAX {
        let (verdict, limit, alone) = with_model(|m| {
            let verdict = if m.on {
                m.alloc_beyond_all(layout.size(), layout.align())
            } else {
                None
            };
            (verdict, m.limit, m.alone)
        });
        if let Some(verdict) = verdict {
            conclude(verdict, limit, alone);
        }
    }
}

/// The host served a new block at `p`: count the request and replay it through the model.
#[inline]
fn served(layout: Layout, p: *mut u8) {
    let sp = stack_pointer();
    let (verdict, limit, alone) = with_model(|m| {
        m.requested(layout.size(), 0, sp);
        let verdict = if m.on {
            m.serve(layout.size(), layout.align(), p as usize)
        } else {
            Verdict::Served
        };
        (verdict, m.limit, m.alone)
    });
    conclude(verdict, limit, alone);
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
    start_with(limit, 0);
}

/// [`start`], with the test of one declaration alone: between [`enter_check`] and
/// [`leave_check`] a check that moves the bump pointer by more than `alone` bytes, the guest's
/// whole heap, ends the child with [`EXIT_ONE_DECLARATION_OVER_HEAP`] (0: no such test).
pub fn start_with(limit: u64, alone: u64) {
    with_model(|m| {
        m.on = true;
        m.limit = limit;
        m.alone = alone;
    });
    ON.store(true, Ordering::Relaxed);
}

/// The check of a declaration begins. Allocates nothing.
pub fn enter_check() {
    with_model(|m| m.enter_check());
}

/// The check of a declaration has returned. Ends the child with [`EXIT_OUT_OF_HEAP`] if the run
/// passed the guest's heap during it: over as a whole, not by this declaration alone.
pub fn leave_check() {
    let (verdict, limit, alone) = with_model(|m| (m.leave_check(), m.limit, m.alone));
    conclude(verdict, limit, alone);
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

    /// A model with a guest heap of `heap` bytes that tests one declaration alone against it.
    fn tested(heap: u64) -> Model {
        let mut m = Model::new();
        m.limit = heap;
        m.alone = heap;
        m
    }

    #[test]
    fn a_check_just_under_a_whole_heap_of_its_own_is_over_only_as_a_run() {
        let mut m = tested(8192);
        // Before any check: 4 KiB, as loading the input takes.
        assert_eq!(m.serve(4096, 8, 1), Verdict::Served);
        m.enter_check();
        // The check passes the guest's heap, and is let go on: its own movement is what counts.
        assert_eq!(m.serve(4096, 8, 2), Verdict::Served);
        assert!(!m.past_limit);
        assert_eq!(m.serve(2048, 8, 3), Verdict::Served);
        assert!(m.past_limit);
        // Up to exactly one whole heap of its own.
        assert_eq!(m.serve(2048, 8, 4), Verdict::Served);
        assert_eq!(m.bump - m.check_start, 8192);
        // It returns: the run is over the heap as a whole, which a cut can help.
        assert_eq!(m.leave_check(), Verdict::OutOfHeap);
    }

    #[test]
    fn a_check_that_moves_the_pointer_by_more_than_a_whole_heap_is_over_alone() {
        let mut m = tested(8192);
        assert_eq!(m.serve(4096, 8, 1), Verdict::Served);
        m.enter_check();
        assert_eq!(m.serve(4096, 8, 2), Verdict::Served);
        assert_eq!(m.serve(4096, 8, 3), Verdict::Served);
        // One block more than a whole heap from where the check began.
        assert_eq!(
            m.serve(8, 8, 4),
            Verdict::OneDeclaration {
                moved: 8192,
                asked: 8
            }
        );
        // The same from the heap's start, where the two lines are one.
        let mut m = tested(8192);
        m.enter_check();
        assert_eq!(m.serve(8192, 8, 1), Verdict::Served);
        assert_eq!(
            m.serve(8, 8, 2),
            Verdict::OneDeclaration {
                moved: 8192,
                asked: 8
            }
        );
    }

    #[test]
    fn two_checks_that_are_over_the_heap_only_together_are_not_over_alone() {
        let mut m = tested(8192);
        m.enter_check();
        assert_eq!(m.serve(6144, 8, 1), Verdict::Served);
        assert_eq!(m.leave_check(), Verdict::Served);
        m.enter_check();
        // The second passes the guest's heap, with 6 KiB of its own: the run is over, not it.
        assert_eq!(m.serve(6144, 8, 2), Verdict::Served);
        assert!(m.past_limit);
        assert_eq!(m.leave_check(), Verdict::OutOfHeap);
        // Outside any check there is nothing to tell apart: the run is over at the heap.
        let mut m = tested(8192);
        assert_eq!(m.serve(8192, 8, 1), Verdict::Served);
        assert_eq!(m.serve(8, 8, 2), Verdict::OutOfHeap);
        // Without the test the model is what it was: a check does not go past the heap.
        let mut m = Model::new();
        m.limit = 8192;
        m.enter_check();
        assert_eq!(m.serve(8192, 8, 1), Verdict::Served);
        assert_eq!(m.serve(8, 8, 2), Verdict::OutOfHeap);
    }

    #[test]
    fn what_a_check_frees_and_takes_again_is_not_its_movement() {
        let mut m = tested(8192);
        m.enter_check();
        // Sixteen times the heap is requested, and never more than a quarter of it is held.
        for host in 1..=64 {
            assert_eq!(m.serve(2048, 8, host), Verdict::Served);
            m.dealloc(2048, host);
        }
        assert_eq!(m.bump, 2048);
        assert_eq!(m.leave_check(), Verdict::Served);
        // At the guest's heap the model first splits what is free, as before: a check that
        // fits so is not let past the heap.
        let mut m = tested(4096);
        assert_eq!(m.serve(2048, 8, 1), Verdict::Served);
        assert_eq!(m.serve(2048, 8, 2), Verdict::Served);
        m.dealloc(2048, 2);
        m.enter_check();
        assert_eq!(m.serve(8, 8, 3), Verdict::Served);
        assert!(!m.past_limit);
        assert_eq!(m.bump, 4096);
    }

    #[test]
    fn a_profile_has_no_heap_for_the_run_and_a_whole_heap_for_each_check() {
        // No limit on the run, as in a split's profile.
        let mut m = Model::new();
        m.alone = 8192;
        for host in 1..=3 {
            m.enter_check();
            assert_eq!(m.serve(8192, 8, host), Verdict::Served);
            assert_eq!(m.leave_check(), Verdict::Served);
        }
        assert_eq!(m.bump, 3 * 8192);
        m.enter_check();
        assert_eq!(m.serve(8192, 8, 4), Verdict::Served);
        assert_eq!(
            m.serve(8, 8, 5),
            Verdict::OneDeclaration {
                moved: 8192,
                asked: 8
            }
        );
    }

    #[test]
    fn a_large_request_that_no_line_holds_is_refused_before_it_is_served() {
        let big = 4 * MEDIUM_MAX;
        // Inside a check: across a whole heap of its own.
        let mut m = tested(2 * big as u64);
        m.enter_check();
        assert_eq!(m.alloc_beyond_all(big, 8), None);
        assert_eq!(m.serve(big, 8, 1), Verdict::Served);
        assert_eq!(m.alloc_beyond_all(big, 8), None);
        assert_eq!(
            m.alloc_beyond_all(big + 8, 8),
            Some(Verdict::OneDeclaration {
                moved: big as u64,
                asked: big as u64 + 8
            })
        );
        // The last block grows in place, and needs only the difference.
        assert_eq!(m.realloc_beyond_all(big, 1, 2 * big, 8), None);
        assert!(m.realloc_beyond_all(big, 1, 2 * big + 8, 8).is_some());
        // Another block has to move, and needs the whole of its new length.
        assert!(m.realloc_beyond_all(big, 7, big + 8, 8).is_some());
        // A large free block that holds the request serves it.
        m.dealloc(big, 1);
        assert_eq!(m.alloc_beyond_all(big, 8), None);
        // Outside a check: across the guest's heap. Small requests are never asked about.
        let m = tested(big as u64);
        assert_eq!(m.alloc_beyond_all(big + 8, 8), Some(Verdict::OutOfHeap));
        assert_eq!(m.alloc_beyond_all(MEDIUM_MAX, 8), None);
        // No line at all: nothing is refused.
        assert_eq!(Model::new().alloc_beyond_all(usize::MAX / 2, 8), None);
    }

    #[test]
    fn a_line_is_built_without_the_allocator() {
        let line = Line::new()
            .text(b"moved=")
            .number(0)
            .text(b" asked=")
            .number(u64::MAX);
        assert_eq!(&line.buf[..line.len], b"moved=0 asked=18446744073709551615");
        // A line that does not fit is cut, not overrun.
        let long = Line::new().text(&[b'x'; 150]).text(&[b'y'; 150]);
        assert_eq!(long.len, 200);
    }
}
