//! The global row count: Pico's limit on the cross-chunk rows of one run, and an estimate of a
//! run's count from its predicted cycles.
//!
//! STAND-IN. The precheck's own estimate of the global row count is being added separately, as a
//! module of this name with these items (`LIMIT`, `Model`, `Estimate`, `Outlook`,
//! `NANODA_GUEST`, `percent`). This file holds only what the cutter needs of it, with the same
//! names and shapes and provisional constants, so that the real module replaces it without a
//! change to its callers.
//!
//! Memory carried from one chunk to another and syscalls handed to precompile chunks go through
//! one lookup argument that spans the run. Every record of a run has a share of its rows, and the
//! root of every proof refuses a run whose shares add up to more than [`LIMIT`].

/// The most the shares of one run may add up to, in Pico's unit of 1024 rows.
pub const LIMIT: u64 = 2_076_672;

/// `count` as a share of `limit`, for display: `0.04%`, `1.2%`, `118%`.
pub fn percent(count: u64, limit: u64) -> String {
    let p = count as f64 * 100.0 / limit as f64;
    if p < 0.095 {
        format!("{p:.2}%")
    } else if p < 99.95 {
        format!("{p:.1}%")
    } else {
        format!("{p:.0}%")
    }
}

/// How many global rows a guest program's run takes, per unit of what the precheck measures.
#[derive(Clone, Copy, Debug)]
pub struct Model {
    /// Units per million predicted cycles at chunks of 2^23 instructions: the lowest and the
    /// highest over measured runs.
    pub per_million_cycles: (f64, f64),
    /// The same at chunks of 2^22 instructions.
    pub per_million_cycles_small_chunks: (f64, f64),
    /// What the high end allows on top for a run of a few chunks.
    pub fixed: u64,
}

/// The default guest (nanoda). Provisional: 147 to 223 units per million true cycles were
/// measured on five proofs of this guest at 2^23, and the guest has run up to 25% more cycles
/// than predicted; per predicted cycle the high end is therefore near 290, and the low end is
/// moved outwards as well.
pub const NANODA_GUEST: Model = Model {
    per_million_cycles: (130.0, 290.0),
    per_million_cycles_small_chunks: (130.0, 390.0),
    fixed: 3000,
};

/// An estimate of a run's global row count: a band, in the unit of [`LIMIT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Estimate {
    pub low: u64,
    pub high: u64,
}

/// Where an estimate stands against the limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outlook {
    /// Even the high end is within the limit.
    Fits,
    /// The limit is inside the band.
    Unsure,
    /// Even the low end is over the limit.
    Over,
}

impl Model {
    /// The band for a run of `predicted_cycles`, at chunks of `2^chunk_log2` instructions, whose
    /// check takes `heap_peak` bytes of guest heap. The heap raises the high end by the rows of
    /// the memory records that end a run: one for every 8-byte word the run touched.
    pub fn estimate(&self, predicted_cycles: u64, heap_peak: u64, chunk_log2: u8) -> Estimate {
        let (low, high) = if chunk_log2 <= 22 {
            self.per_million_cycles_small_chunks
        } else {
            self.per_million_cycles
        };
        let cycles = predicted_cycles as f64 / 1e6;
        Estimate {
            low: (cycles * low) as u64,
            high: self.fixed + heap_peak / 8 / 1024 + (cycles * high).ceil() as u64,
        }
    }
}

impl Estimate {
    pub fn outlook(&self, limit: u64) -> Outlook {
        if self.low > limit {
            Outlook::Over
        } else if self.high > limit {
            Outlook::Unsure
        } else {
            Outlook::Fits
        }
    }

    /// The band as shares of `limit`: `0.04% to 0.07%`, `61% to 159%`.
    pub fn of_limit(&self, limit: u64) -> String {
        format!(
            "{} to {}",
            percent(self.low, limit),
            percent(self.high, limit)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_band_grows_with_cycles_and_heap_and_meets_the_limit_in_order() {
        let m = NANODA_GUEST;
        let small = m.estimate(1_000_000, 0, 23);
        assert_eq!((small.low, small.high), (130, 3000 + 290));
        // The heap adds one row per 8-byte word, in units of 1024 rows.
        assert_eq!(m.estimate(1_000_000, 8 << 20, 23).high, small.high + 1024);
        assert!(m.estimate(1_000_000, 0, 22).high > small.high);
        // 6 G predicted cycles and a full heap fit; 9 G may not; 20 G cannot.
        let heap = 1_900 << 20;
        assert_eq!(
            m.estimate(6_000_000_000, heap, 23).outlook(LIMIT),
            Outlook::Fits
        );
        assert_eq!(
            m.estimate(9_000_000_000, heap, 23).outlook(LIMIT),
            Outlook::Unsure
        );
        assert_eq!(
            m.estimate(20_000_000_000, heap, 23).outlook(LIMIT),
            Outlook::Over
        );
    }

    #[test]
    fn shares_print_with_the_digits_that_matter() {
        assert_eq!(percent(1, 10_000), "0.01%");
        assert_eq!(percent(12, 1000), "1.2%");
        assert_eq!(percent(1180, 1000), "118%");
        let e = Estimate {
            low: 610,
            high: 1590,
        };
        assert_eq!(e.of_limit(1000), "61.0% to 159%");
    }
}
