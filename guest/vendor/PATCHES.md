# Vendored crates

## nanoda_lib

Upstream https://github.com/ammkrn/nanoda_lib at `7aa17cf6d5aca6a298db935f5a317076db2d1e25` (0.4.33),
copied without `.git`, `target/` and `test_resources/`.

One change, in `src/env.rs`: the fields of `InductiveData` are `pub` instead of `pub(crate)`
(`info`, `is_recursive`, `is_nested`, `num_params`, `num_indices`, `all_ind_names`,
`all_ctor_names`). The statement crate hashes them into a public inductive block's digest, so a
trusted block binds every field the checker reads. No behaviour changes.

The guest never calls `check_all_declars` (it spawns a thread even with `num_threads = 1`); it
calls `ExportFile::check_declar` per declaration on the calling thread.

- `src/env.rs` uses `std::collections::HashSet` (RandomState) in a few places. Not patched: iteration order there does not reach any output, and the guest ran the T1/T2 test fixtures correctly on the pico target.
