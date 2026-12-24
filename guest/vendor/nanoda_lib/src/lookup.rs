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

/// Records the declarations looked up on one thread, by their index in the export. Lookups come
/// in batches: [`Lookups::take`] hands out a batch and starts the next.
pub struct Lookups {
    /// Per declaration: the number of the batch that looked it up last.
    seen: Vec<u32>,
    batch: u32,
    /// The declarations of the current batch, each once, in the order first looked up.
    found: Vec<u32>,
}

thread_local! {
    static ACTIVE: Cell<*mut Lookups> = const { Cell::new(std::ptr::null_mut()) };
}

impl Lookups {
    /// For an export of at most `declarations` declarations. All memory is taken here, so that
    /// recording never reaches the allocator.
    pub fn new(declarations: usize) -> Self {
        Self { seen: vec![0; declarations], batch: 1, found: Vec::with_capacity(declarations) }
    }

    /// Run `f` with every environment lookup it makes on this thread recorded.
    pub fn record<R>(&mut self, f: impl FnOnce() -> R) -> R {
        struct Stop;
        impl Drop for Stop {
            fn drop(&mut self) {
                ACTIVE.with(|a| a.set(std::ptr::null_mut()));
            }
        }
        ACTIVE.with(|a| a.set(self));
        let _stop = Stop;
        f()
    }

    /// The declarations looked up since the last [`Lookups::take`], each once: what a check that
    /// did not return had looked up by then.
    pub fn pending(&self) -> &[u32] {
        &self.found
    }

    /// Give `each` the declarations looked up since the last call, each once, and start the next
    /// batch. For the code being recorded (an observer of the check): outside [`Lookups::record`]
    /// `each` is not called.
    pub fn take(each: impl FnOnce(&[u32])) {
        ACTIVE.with(|a| {
            let active = a.get();
            if !active.is_null() {
                // SAFETY: `record` set the pointer for the duration of the call it wraps, on this
                // thread, and holds the only other reference without using it meanwhile.
                let lookups = unsafe { &mut *active };
                each(&lookups.found);
                lookups.found.clear();
                lookups.batch += 1;
            }
        })
    }
}

/// A declaration was found at `index` of the export.
#[inline]
pub(crate) fn note(index: usize) {
    ACTIVE.with(|a| {
        let active = a.get();
        if !active.is_null() {
            // SAFETY: as in `take`.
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
