//! Host builds only (feature `lookups`): which declarations a check looks up in the environment.
//!
//! The guest is built without the feature, so none of this is in it, and the one call to
//! [`note`] in `env.rs` is compiled out; a build for the guest's target with the feature on does
//! not compile. With the feature and no recording in progress, a lookup costs one thread-local
//! read more.
//!
//! The recorder only observes. `note` is told the index of a declaration the environment has
//! just found; nothing in the checker reads what is recorded, so a check takes the same path
//! and gives the same verdict with a recording in progress as without one.

use std::cell::Cell;

#[cfg(target_os = "zkvm")]
compile_error!("the feature `lookups` is for host builds: the guest is built without it");

/// Records the declarations looked up on one thread, by their index in the export, and counts
/// host-side `TypeChecker::eval` steps. Lookups come in batches: [`Lookups::take`] hands out a
/// batch and starts the next.
pub struct Lookups {
    /// Per declaration: the number of the batch that looked it up last.
    seen: Vec<u32>,
    batch: u32,
    /// The declarations of the current batch, each once, in the order first looked up.
    found: Vec<u32>,
    /// Number of `TypeChecker::eval` loop steps observed in the current batch.
    eval_steps: u64,
}

thread_local! {
    static ACTIVE: Cell<*mut Lookups> = const { Cell::new(std::ptr::null_mut()) };
}

/// Replace the thread-local recorder for the duration of a call, including on unwind.
fn with_recorder<R>(next: *mut Lookups, f: impl FnOnce(*mut Lookups) -> R) -> R {
    struct Restore<'a>(&'a Cell<*mut Lookups>, *mut Lookups);
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            self.0.set(self.1);
        }
    }
    ACTIVE.with(|slot| {
        let restore = Restore(slot, slot.replace(next));
        f(restore.1)
    })
}

impl Lookups {
    /// For an export of at most `declarations` declarations. All memory is taken here, so that
    /// recording never reaches the allocator.
    pub fn new(declarations: usize) -> Self {
        Self {
            seen: vec![0; declarations],
            batch: 1,
            found: Vec::with_capacity(declarations),
            eval_steps: 0,
        }
    }

    /// Run `f` with every environment lookup it makes on this thread recorded.
    pub fn record<R>(&mut self, f: impl FnOnce() -> R) -> R {
        with_recorder(self, |_| f())
    }

    /// The declarations looked up since the last [`Lookups::take`], each once: what a check that
    /// did not return had looked up by then.
    pub fn pending(&self) -> &[u32] {
        &self.found
    }

    /// The `TypeChecker::eval` steps recorded in the current batch so far.
    pub fn pending_steps(&self) -> u64 {
        self.eval_steps
    }

    /// Give `each` the declarations looked up since the last call, each once, and start the next
    /// batch. For the code being recorded (an observer of the check): outside [`Lookups::record`]
    /// `each` is not called.
    pub fn take(each: impl FnOnce(&[u32])) {
        Self::take_with_steps(|found, _| each(found));
    }

    /// Like [`Lookups::take`], also passing the number of `TypeChecker::eval` steps in the batch.
    pub fn take_with_steps(each: impl FnOnce(&[u32], u64)) {
        with_recorder(std::ptr::null_mut(), |active| {
            if !active.is_null() {
                // SAFETY: `record` holds the only other reference without using it. The slot
                // is clear while `each` has a borrow, so lookups during the callback cannot
                // access this recorder, including from a nested `record`.
                let lookups = unsafe { &mut *active };
                each(&lookups.found, lookups.eval_steps);
                lookups.found.clear();
                lookups.eval_steps = 0;
                lookups.batch += 1;
            }
        });
    }
}

/// Record one `TypeChecker::eval` frame step (host-only, compiled out in guest builds).
#[inline]
pub(crate) fn note_step() {
    ACTIVE.with(|a| {
        let active = a.get();
        if !active.is_null() {
            // SAFETY: `record` owns the active recorder throughout this call.
            let lookups = unsafe { &mut *active };
            lookups.eval_steps = lookups.eval_steps.saturating_add(1);
        }
    })
}

/// A declaration was found at `index` of the export.
#[inline]
pub(crate) fn note(index: usize) {
    ACTIVE.with(|a| {
        let active = a.get();
        if !active.is_null() {
            // SAFETY: `record` owns the active recorder throughout this call.
            let lookups = unsafe { &mut *active };
            if let (Some(seen), Ok(index)) = (lookups.seen.get_mut(index), u32::try_from(index)) {
                if *seen != lookups.batch {
                    *seen = lookups.batch;
                    // Each index enters a batch once, so this stays within the capacity.
                    lookups.found.push(index);
                }
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_batch_callback_can_record_separately() {
        let mut outer = Lookups::new(3);
        let mut inner = Lookups::new(3);
        outer.record(|| {
            note(0);
            note_step();
            Lookups::take_with_steps(|found, steps| {
                assert_eq!(found, &[0]);
                assert_eq!(steps, 1);
                note(1);
                Lookups::take(|_| panic!("the outer recorder is suspended"));
                inner.record(|| note(2));
            });
            note(1);
        });
        assert_eq!(inner.pending(), &[2]);
        assert_eq!(outer.pending(), &[1]);
        assert_eq!(outer.pending_steps(), 0);
    }
}
