//! The threads Pico's work runs on in this process: the workers of rayon's global pool, and the
//! threads this tool starts itself for such work.

use std::num::NonZeroUsize;

use anyhow::{Context, Result};

/// The stack of each such thread: 16 MiB.
///
/// Rust gives a thread 2 MiB unless it is told another size, by the code or by
/// `RUST_MIN_STACK`, and Pico's code names none. Pico's work nests on a worker's stack: a worker
/// that waits for a job it handed out takes another job meanwhile and runs it on top of the one
/// it holds. How deep a stack gets therefore depends on how the jobs fall, and on a busy machine
/// 2 MiB has not always held: the process then aborts with "has overflowed its stack". Pico's
/// own run scripts, `single_node_mle.sh` and `ethproofs_single_node_mle.sh`, run its prover
/// under `RUST_MIN_STACK=16777216`. This is that size, set in the code so that it does not
/// depend on the environment.
pub const WORKER_STACK: usize = 16 << 20;

/// rayon's pool as this tool builds it: workers with a stack of [`WORKER_STACK`], `threads` of
/// them, or for `None` rayon's own count (`RAYON_NUM_THREADS`, else all cores).
fn pool(threads: Option<NonZeroUsize>) -> rayon::ThreadPoolBuilder {
    let pool = rayon::ThreadPoolBuilder::new().stack_size(WORKER_STACK);
    match threads {
        Some(n) => pool.num_threads(n.get()),
        None => pool,
    }
}

/// Build rayon's global pool for this process, as [`pool`] says. The global pool is fixed at
/// its first use, so this comes before anything touches rayon: a command that can reach Pico's
/// prover, key generation or emulator calls it first, once.
pub fn build_global_pool(threads: Option<NonZeroUsize>) -> Result<()> {
    pool(threads)
        .build_global()
        .context("setting up the thread pool")
}

/// A thread of this tool's own that does Pico's work: with a stack of [`WORKER_STACK`].
pub fn worker() -> std::thread::Builder {
    std::thread::Builder::new().stack_size(WORKER_STACK)
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::{pool, worker, WORKER_STACK};

    /// A frame of [`FRAME`] bytes on the stack for each step down to `depth`.
    #[inline(never)]
    fn descend(depth: usize) -> usize {
        let mut frame = [depth; FRAME / std::mem::size_of::<usize>()];
        std::hint::black_box(&mut frame);
        match depth {
            0 => frame[0],
            _ => descend(depth - 1) + frame[frame.len() - 1],
        }
    }

    const FRAME: usize = 32 << 10;
    /// 4 MiB of frames: twice the stack Rust gives a thread by itself, and a quarter of
    /// [`WORKER_STACK`]. On a stack that does not hold them the process aborts.
    const DEEP: usize = 128;
    const _: () = assert!(DEEP * FRAME >= 2 * (2 << 20) && DEEP * FRAME <= WORKER_STACK / 4);

    #[test]
    fn a_worker_of_the_pool_has_the_stack_picos_work_needs() {
        assert_eq!(WORKER_STACK, 16 << 20);
        // A pool of its own, built as the global one is: both of its workers go that deep.
        let two = pool(NonZeroUsize::new(2)).build().unwrap();
        assert_eq!(two.current_num_threads(), 2);
        let (a, b) = two.join(|| descend(DEEP), || descend(DEEP));
        assert_eq!((a, b), (DEEP * (DEEP + 1) / 2, DEEP * (DEEP + 1) / 2));
        // Without a count, rayon's own.
        let own = pool(None).build().unwrap();
        assert_eq!(own.current_num_threads(), rayon::current_num_threads());
    }

    #[test]
    fn a_thread_of_this_tools_own_has_the_same_stack() {
        let deep = worker().spawn(|| descend(DEEP)).unwrap().join().unwrap();
        assert_eq!(deep, DEEP * (DEEP + 1) / 2);
    }
}
