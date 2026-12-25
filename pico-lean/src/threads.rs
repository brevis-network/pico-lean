//! The threads Pico's work runs on in this process: the workers of rayon's global pool, and the
//! threads this tool starts itself for such work.

use std::num::NonZeroUsize;

use anyhow::{Context, Result};

/// The least stack of each such thread: 16 MiB.
///
/// Rust gives a thread 2 MiB unless it is told another size, by the code or by
/// `RUST_MIN_STACK`, and Pico's code names none. Pico's work nests on a worker's stack: a worker
/// that waits for a job it handed out takes another job meanwhile and runs it on top of the one
/// it holds. How deep a stack gets therefore depends on how the jobs fall, and on a busy machine
/// 2 MiB has not always held: the process then aborts with "has overflowed its stack". Pico's
/// own run scripts, `single_node_mle.sh` and `ethproofs_single_node_mle.sh`, run its prover
/// under `RUST_MIN_STACK=16777216`. This is that size, set in the code so that no environment
/// gives these threads less ([`worker_stack`]).
pub const WORKER_STACK: usize = 16 << 20;

/// The stack this process gives each such thread: [`WORKER_STACK`], or the number of bytes
/// `RUST_MIN_STACK` names if that is more. The variable can raise the stack, for a proof that
/// needs more, and never lowers it: a small value, or one that is no number, is passed over.
pub fn worker_stack() -> usize {
    stack_for(std::env::var("RUST_MIN_STACK").ok().as_deref())
}

/// [`worker_stack`] for this value of `RUST_MIN_STACK`, read as Rust reads it: a number of
/// bytes.
fn stack_for(min_stack: Option<&str>) -> usize {
    let asked = min_stack.and_then(|bytes| bytes.parse::<usize>().ok());
    asked.map_or(WORKER_STACK, |bytes| bytes.max(WORKER_STACK))
}

/// rayon's pool with workers of this stack, `threads` of them, or for `None` rayon's own count
/// (`RAYON_NUM_THREADS`, else all cores).
fn pool_of(threads: Option<NonZeroUsize>, stack: usize) -> rayon::ThreadPoolBuilder {
    let pool = rayon::ThreadPoolBuilder::new().stack_size(stack);
    match threads {
        Some(n) => pool.num_threads(n.get()),
        None => pool,
    }
}

/// Build rayon's global pool for this process: workers with a stack of [`worker_stack`]. The
/// global pool is fixed at its first use, so this comes before anything touches rayon: a
/// command that can reach Pico's prover, key generation or emulator calls it first, once.
pub fn build_global_pool(threads: Option<NonZeroUsize>) -> Result<()> {
    pool_of(threads, worker_stack())
        .build_global()
        .context("setting up the thread pool")?;
    crate::stmt::set_host_threads(rayon::current_num_threads());
    Ok(())
}

/// A thread of this tool's own that does Pico's work: with a stack of [`worker_stack`].
pub fn worker() -> std::thread::Builder {
    std::thread::Builder::new().stack_size(worker_stack())
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::{pool_of, stack_for, WORKER_STACK};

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
    /// 24 MiB of frames: more than [`WORKER_STACK`] holds.
    const DEEPER: usize = 768;
    const _: () = assert!(DEEPER * FRAME > WORKER_STACK);

    fn sum_to(n: usize) -> usize {
        n * (n + 1) / 2
    }

    #[test]
    fn a_worker_of_the_pool_has_the_stack_picos_work_needs() {
        assert_eq!(WORKER_STACK, 16 << 20);
        // A pool of its own, built as the global one is: both of its workers go that deep.
        let two = pool_of(NonZeroUsize::new(2), stack_for(None))
            .build()
            .unwrap();
        assert_eq!(two.current_num_threads(), 2);
        let (a, b) = two.join(|| descend(DEEP), || descend(DEEP));
        assert_eq!((a, b), (sum_to(DEEP), sum_to(DEEP)));
        // Without a count, rayon's own.
        let own = pool_of(None, stack_for(None)).build().unwrap();
        assert_eq!(own.current_num_threads(), rayon::current_num_threads());
    }

    /// `RUST_MIN_STACK` raises the stack and never lowers it.
    #[test]
    fn the_environment_can_raise_the_stack_and_not_lower_it() {
        let mib = |n: usize| n << 20;
        assert_eq!(stack_for(None), mib(16));
        // Less than the least, as little as Rust's own default or a few pages: passed over.
        for small in ["262144", "2097152", "0", "16777215"] {
            assert_eq!(stack_for(Some(small)), mib(16), "{small}");
        }
        // More: taken.
        assert_eq!(stack_for(Some("16777217")), mib(16) + 1);
        assert_eq!(stack_for(Some("67108864")), mib(64));
        // No number, as Rust reads the variable: passed over.
        for other in ["", "64M", " 67108864", "-1", "lots"] {
            assert_eq!(stack_for(Some(other)), mib(16), "{other:?}");
        }
        // A worker of a pool built for the larger value holds what 16 MiB does not.
        let larger = pool_of(NonZeroUsize::new(1), stack_for(Some("67108864")))
            .build()
            .unwrap();
        assert_eq!(larger.install(|| descend(DEEPER)), sum_to(DEEPER));
    }

    #[test]
    fn a_thread_of_this_tools_own_has_the_same_stack() {
        let thread = std::thread::Builder::new().stack_size(stack_for(None));
        let deep = thread.spawn(|| descend(DEEP)).unwrap().join().unwrap();
        assert_eq!(deep, sum_to(DEEP));
    }
}
