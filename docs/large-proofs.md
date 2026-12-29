# Proofs too large for one run

One run of the guest is limited: about 1.9 GiB of heap, and Pico's bound on the rows that tie
the chunks of one proof together (the global rows), which this guest reaches somewhere between
6 and 20 G cycles, depending on what the proof does. A larger proof is proved in several parts,
which `prove` chooses by itself (the options are below): **leaves**, each a run that checks a
consecutive segment of the private
declarations and takes the earlier private declarations it uses as assumed, and one
**aggregator** run that ties the leaves together and commits the statement the single run
commits, with the split checker's `checker_id` in place of the single run's (see
[Two checkers](two-checkers.md#two-checkers)). The result is one proof, verified in one step: this is the way
to prove a large proof.

`prove` checks all parts first (below), runs each leaf's guest in the emulator for its exact
count of global rows, then proves them: every leaf to a proof of its
own, kept in the leaf's directory under `out/private/split/`, and the aggregator over those
proofs, to COMPRESS. `public/` then holds the same files as for an unsplit proof. **The program
id of such a proof is the aggregator's** (`pico-lean vkey --program agg`), not the single-run
guest's: `prove` prints it, and the verifier passes that id to `verify --vkey`. A leaf's proof
is private, like its input: it is a proof about a part of your Lean proof.

The two steps can also be run on their own, from what `prove ... --execute-only` (which
checks the parts, counts every leaf's global rows and proves nothing) or an interrupted `prove`
stored in `out/`:

```sh
pico-lean prove-leaf out     # every leaf that has no proof yet; --leaf N for one leaf
pico-lean aggregate out      # the aggregator over the stored leaf proofs; writes out/public
```

A leaf that already has its proof is skipped, so `prove-leaf` goes on where a run stopped, and
leaves can be proved one at a time and in any order. Before the aggregator is proved, each
stored leaf proof is held to what the aggregator will claim: a missing, stale or foreign file
is refused in seconds, by leaf.

Repeating `prove` on that directory does not go on with the run. Every `prove` that finds
its project, and is not refused for its options or its files, starts by taking over what an
earlier run left in its `--out`: it moves a proof that `public/` holds under
`private/earlier/` ([Prover](prover-reference.md#prover)), and it removes the stored split
with its leaf proofs, since a stored split was checked for the project as it was then. So it
is refused at its start, in every mode and before any of that is changed, while a leaf proof
is there. `prove-leaf` goes
on. To prove anew, give another `--out` or remove `out/private/split`.

`prove-leaf` and `aggregate` therefore work on the split of the last `prove` on the directory,
or find none and say so: a `prove` that ends in one run, or that is refused once it has
found its project and passed the checks of its options, leaves none. (A `prove` that does not
get that far, as one started in the wrong directory or with a wrap whose keys are not there,
removes nothing.) They have no Challenge to hold the split to, and may run on
a machine without the project. Each says first what the stored split is for (`the split
stored here is for ..., statement digest 0x...`); `pico-lean statement Challenge.lean
--theorem NAME` prints the digest of the Challenge as it is now.

The aggregator's proof is kept under `out/private/release/` from the moment it is made until
it is in `public/` (see [Prover](prover-reference.md#prover)). If its release fails, in `prove`
or in `aggregate`, `aggregate` run again releases the kept proof without proving: it holds it
to the statement of the stored split, as it holds a proof it makes itself. `prove` is not the
command for that: it is refused while the leaf proofs are stored.

One `pico-lean` at a time works on an output directory. `prove` and `aggregate` hold it alone;
several `prove-leaf` share it, each proving other leaves: a leaf that another run is proving
is skipped, with a line. A run that cannot have the directory is refused at once and changes
nothing.

A leaf is proved only with its count of global rows: taken on the input in its directory, by
this leaf program, at the chunk size and for the GPU memory tier it is proved with, and
within the limit of one proof. `prove-leaf --execute-only` counts again, for the machine it
runs on. `--uncounted` proves a leaf that has no count at all; it does not admit a count of
another input, program, chunk size or tier. `prove-leaf` and `aggregate` prove at the chunk
size the split was planned at, unless `--chunk-size-log2` says another.

Pico cuts the records of some precompiles by the memory of the cards, in two tiers: 30 GiB or
more, and less. A count holds for one tier. A planning run counts for the 32 GB tier unless
`PICO_GPU_MEM=24gb` is set, and says which before it starts. A leaf counted for another tier
than the machine proves at is refused before it is proved, and
`pico-lean prove-leaf out --leaf N --execute-only` on that machine counts it for its cards.
For cards under 30 GiB, set `PICO_GPU_MEM=24gb` for the planning run as well, so that its
counts are the ones those cards need.

With `--groth16` or `--plonk`, `prove` wraps the aggregator's proof as it wraps one run's, under
the same keys, and `aggregate` takes the same options (see [the two wrap sections](wraps.md)). The
leaves are proved as without a wrap. A build with `cuda` proves the leaves and the aggregator on
the GPU (`--gpu` on each command); what one build stored, the other proves from the same files.

- `--elf` names the single-run guest and is refused for a proof in several parts before any
  work: with `--split always` from the flags, otherwise as soon as the tool decides for several
  parts.
- `aggregate` takes `--gpu`, `--concurrency` (for a CPU build), `--threads` and
  `--chunk-size-log2`, and the wrap options of `prove`. It has no `--emulation-workers`. With
  `--gpu` it proves on the first visible card, and so does the aggregator's step of `prove`: the
  other cards may be in use ([GPU proving](gpu-and-memory.md#gpu-proving)).

The options of `prove` for a proof in several parts:

- Without `--split`, and with `--split auto`, `prove` chooses between one run and several parts.
  A check that does not fit the guest's heap takes several parts. Otherwise the estimate of the
  run's global rows decides where it can. It is a band, and there are three cases:
  - even its high end is within the limit of one proof less a margin of 5%: one run;
  - even its low end is over the limit: several parts;
  - between the two, the single-run guest is run once in the emulator, which counts the rows
    exactly, at the chunk size and for the GPU memory tier the run would be proved with. One
    run if the count is within the limit, several parts if not.

  One line, `choice: ...`, says what was chosen, which case decided, and the figures: in the
  third case, the exact count. `--split never`,
  `--split always` and `--checker both` print no such line.
- `--split never`: one run or none. Nothing is refused on an estimate: wherever the estimate
  does not say that one run holds the proof, the run is counted, and a count over the limit
  ends `prove` before anything is proved, with the figure. `--checker both`, which has no leaf
  program, is treated the same, and is counted with its own guest.
- `--split always`: several parts, whatever the estimate says. It is the way out when one
  run did not hold a proof it was chosen for. In the first case above `prove` takes one run
  on the estimate, without a count, and a run whose rows are then over the limit is refused
  by Pico while it is proved: `prove` ends with `one run does not hold this proof: the run's
  chunks hold too many cross-chunk events for one proof: ...`. So can a run with
  `--skip-precheck`, which has no estimate to choose on. The command with `--split always`,
  and without `--skip-precheck`, `--elf` and `--checker`, which a proof in several parts does
  not take, proves it in several parts: the plan is cut by the same estimate, every leaf is
  then counted in the emulator, and a leaf the count finds over the limit is cut again
  (below). It also shows a split on a proof that needs none.
- The count of a single run is kept in `out/private/emulated.txt` with what it was taken on:
  the input, the guest program, the chunk size and the memory tier. A proof in one run that had
  a count is made only on a count of exactly that; if the cards that prove are of the other
  tier, the run is counted again for them first. Counting takes several times as long as a dry
  run, and stops once the count has passed the limit.
- `--split-heap-mib N` (default 85% of the guest's heap): the heap budget of one leaf.
  `--split-cycles N` (no default): a cap on the predicted cycles of one leaf, for leaves
  smaller than the row limit allows.
- `--no-overlap`: finish counting every leaf's global rows, and store the plan, before starting
  GPU leaf proving, rather than proving counted leaves on the GPU while the remaining leaves are
  still being counted on the CPU. A leaf proof made during the counting is discarded if the run
  stops before the plan is stored, so this is the choice where counting takes long, as is
  `--execute-only` followed by `prove-leaf` and `aggregate`.

A split run:

1. checks the whole proof natively once more, as the leaves check it (a checked private theorem
   sealed from then on), without a heap limit and on a deep stack. It measures every private
   declaration and records which declarations each check looks up (so it needs host memory
   beyond the guest's 1.9 GiB). A proof that needs a private theorem's proof unfolded is refused
   here, with the advice;
2. cuts the private declarations, in the order they are checked, into consecutive leaves. A
   leaf is filled until the high end of its estimated global rows reaches 95% of the limit, or
   its heap budget. A declaration that is over a budget alone gets a leaf of its own. A leaf's
   cost includes loading the public and assumed declarations it is given, so cutting finer
   than the limits need costs cycles;
3. prints the plan: per leaf its estimated cycles, chunks, guest heap and global rows. No name
   is printed, and no count of declarations: only a leaf that is one declaration over a budget
   is marked as one. The lines that follow while leaves are proved name a leaf by its number in
   the plan, `leaf 3 of 7`; a leaf that is cut in two in step 4 or 5 moves the numbers after it.
   The files of a leaf are in a directory of its own under `out/private/split/`,
   `leaf-<first>-<end>`, named by the leaf's place among the private declarations: a message
   about such a file writes `leaf-*` for it. The cut is in `out/private/split/plan.json`: the
   two numbers of leaf N are the `units` of the N-th entry of `leaves`. A leaf that was cut in
   two leaves its directory behind. The figures still describe your proof: its size, the number
   of leaves and, through the aggregator's cycles, roughly how many private declarations it
   has. Share the output only as you would share that;
4. builds every leaf's input: its own declarations, and of all the others only those its
   checks looked up in step 1, those of the names the checker treats specially (such as `Nat`,
   `String` and `List.cons`) and, for the leaf that proves the theorem, those its statement
   needs. It runs the leaf's check natively on that input under a model of the guest's heap,
   several leaves at a time: twice as many as are counted at once in step 5, no fewer than
   eight where it has eight threads for this, never more than those threads, and 32 at most.
   Its threads for checking and counting the leaves are the host's (or `--threads`), less
   those set aside for the workers of the cards where `prove --gpu` proves leaves while it
   counts (below). A leaf that runs out of heap there is cut in two, and both
   halves go through this step again. One declaration that is over the heap alone cannot be
   proved in any cut: `prove` stops, and its name is in `out/private/split/failure.log`;
5. runs every leaf's guest in the emulator on the same input, with `--execute-only` and
   without. The guest must commit what the native check returned, and the run gives the
   **exact** global row count of every leaf that is proved. The run of a leaf of two or more
   declarations stops as soon as its count is over the limit; the leaf is cut in two and both
   halves go through steps 4 and 5 again. One declaration that is over the limit alone cannot
   be proved in any cut: `prove` stops, and its name is in `out/private/split/failure.log`;
6. runs the aggregator's check over the leaves and requires the Challenge's statement.

An example from an earlier guest build:

```
$ pico-lean prove MyProof.lean --theorem Bar.sumList_reverse --challenge Challenge.lean \
    --out out --split always --split-cycles 20000000 --execute-only
...
each leaf's guest is run in the emulator, for its exact count of global rows on GPU cards of the 32 GB tier (PICO_GPU_MEM=24gb counts for cards under 30 GiB): 8 at a time, 4 replay worker(s) and 2 row counter(s) each
...
estimate, in one run: guest heap 3 of 1909 MiB; about 94.4M cycles, 47.5M of it loading
split plan: 5 leaf run(s) and one aggregator run; a leaf is filled until the high end of its global rows reaches 95% of the limit, or 1622 MiB of heap, or 20.0M cycles
  leaf 1: about 10.1M cycles (6.7M of it loading), 2 chunk(s), guest heap 1 MiB, global rows estimated at 0.04% to 0.3% of the limit
  leaf 2: about 45.1M cycles (25.9M of it loading), 6 chunk(s), guest heap 4 MiB, global rows estimated at 0.2% to 0.8% of the limit (one declaration, over the budget alone)
  ...
  aggregator: about 0.5M cycles; its proof takes about 10 s more per leaf on a CPU host
  total: about 120.9M cycles, 73.5M of it the leaves loading their public and assumed declarations
  cycles are predicted from the native check: guest runs have taken from 26% fewer to 62% more, and fewer still where the kernel computes with large numerals
...
5 of 5 leaf input(s) reduced to what their checks look up; 0 refused when reduced
leaf guests run in the emulator (no proof): 5 of 5
  leaf 1: 9.7M cycles in 2 chunk(s), global rows 3856 of 2076672 (0.2%)
  leaf 2: 45.0M cycles in 6 chunk(s), global rows 10744 of 2076672 (0.5%)
  ...
  the most global rows of a leaf: 0.5% of the limit; cycles from -10.3% to -1.2% against the prediction
...
checked in 5 leaf run(s) and an aggregator run, natively (0 refused when reduced; 5 leaf guest(s) run in the emulator): they accept a statement for `Bar.sumList_reverse`; matches the challenge's: true
```

**The estimate plans, the emulator decides.** The global rows of a run follow from the shapes
of its chunks, and no figure the native check gives bounds them: per million cycles they
differ severalfold from one proof to another. The cycle prediction has an error of its own, and
a large one: it is made from what the native check asks of the allocator, and the checker reuses
most of its memory, so the same request can stand for very different amounts of work. So the
plan's figures are estimates, and nothing is refused on them: not on the rows, and
not on the heap, which the leaf's own check under the heap model settles (step 4). The count
of step 5 is Pico's own. It is exact for the leaf program, the input, the chunk size
(`--chunk-size-log2`; a run takes more rows at 2^22 than at 2^23) and the GPU memory tier it
was taken for, and it is kept in each leaf's directory with all four. Each leaf is counted on
Pico's snapshot pipeline without a GPU; a host emulates as many leaves at once as its thread
budget and memory budget allow (`8 + (workers - 1)` GiB per leaf, i.e. 11 GiB with 4 replay
workers, up to 32 leaves at once; fewer with a smaller `--threads`). Where `prove --gpu`
proves leaves while it counts (below), the counting has the threads and the memory that are
not set aside for the workers of the cards. `prove-leaf --execute-only`
counts stored leaves in batches with up to four replay workers and two shaping threads per leaf
under the same memory and 32-leaf limits. On a CUDA build, up to
four visible GPUs prove each leaf together in one process; with more than four visible GPUs and
two or more pending leaves, `prove` and `prove-leaf` partition the cards into balanced groups of
up to four GPUs (for example, two 4-GPU `prove-leaf` workers on an 8-GPU host) and balance
pending leaves across them while sharing the parent's thread budget. When a host has enough CPU
threads and memory for both, `prove --gpu` warms one persistent worker process per card group
when step 5 begins, proves settled leaves into temporary `.part` files as their counts finish,
and renames verified leaf proofs into place once `plan.json` is written; a run that stops before
then discards them (smaller hosts, and runs with `--no-overlap`, finish step 5 first and then
prove the leaves).

**What a leaf is given.** A leaf holds the declarations it checks, and of everything else only
what its checks look up, and the declarations of the names the checker treats specially. That is
the prover's choice of input, as the whole export is. It cannot make a false statement accepted:
the leaf guest binds every declaration it is given, by a Merkle proof, by the list of what it
assumes, or by its own check, and the aggregator holds the lists together. Reducing a leaf's input
in this way changes nothing about what the leaf accepts: each of its checks does what it would do
if the leaf were given everything its declarations reach. (How a leaf differs from the single run
is another matter, in the list below.) A check depends on two things: the declarations it looks
up, and which of about thirty special names the export holds (the checker reads literals and
reduces arithmetic through them, and takes them from the export's table of names without a lookup:
it can open the literal `""` only while `Char.ofNat` and `List.cons` are names of the export). A
leaf holds every declaration its checks looked up in the check of step 1, which checks the whole
proof as the leaves do, and every special name's declaration the whole export holds, so each check
does what it did there. The leaf's own check on the reduced input runs before anything is proved.
Should it refuse the leaf all the same, the leaf is checked once more with everything its
declarations reach, and the run's summary counts such leaves: they load more than they need, and
the proof is checked as before. None is expected.

Splitting costs cycles: every leaf loads the public declarations and the assumed ones it is
given, and checks their Merkle proofs and digests again. On the example above, cut far finer than
it needs, the five leaves take 117 M cycles against 93 M in one run. Measured with this checker, on
a proof of 13,951 private declarations over Mathlib (`examples/elliptic-logarithm-search`, `prove
--gpu --split-cycles 6000000000` on a host with 8 GPUs), planned before the constants of the
estimate were fitted to this checker: 13 leaves, 75.0 G cycles in all
(47.3 G of it the leaves loading public declarations); each leaf counted in the emulator 2 to
3.3 times the cycles planned for it (12.0 to 25.6 G), and the 7 over the rows limit were cut in
two by step 5: 20 leaves, 208.5 G cycles in 24,938 chunks, the largest 14.6 G cycles in 1,749
chunks (94% of the limit). The leaf proofs took 70 min on the 8 cards, each leaf on all of them. An
aggregator's proof is short beside its leaves': over the 30 leaf proofs of another development,
44 s on one card and 27 GiB of host memory. The same proof
of `elliptic-logarithm-search` on the build before this checker typed `let` as Lean's kernel does
took 222.7 G cycles in 31 leaves (the largest 9.7 G cycles, 1,184 chunks), and on the earlier,
recursive checker 176.1 G in 32 leaves of at most 5.97 G (about 712 chunks).

The constants of the estimate of step 2 are fitted to this checker, and a leaf is filled by the
high end of its estimated rows, so the counts come out lower: in a proof of 30 leaves over
Mathlib, planned without `--split-cycles`, the leaves that the estimate filled to the budget
were counted at between half and three quarters of the limit, and step 5 cut none of them
again.

What the cut cannot do:

- A declaration that alone needs more than the guest's heap, or more global rows than one
  proof has, cannot be proved in any cut. `prove` stops with its name in
  `out/private/split/failure.log`; its proof has to change
  ([When `prove` stops](../PROVING.md#6-when-prove-stops)). Neither is decided on an estimate: the heap by the
  declaration's own check under the heap model (already in the profile of step 1, which stops
  at a declaration whose check alone passes a whole heap), the rows by the emulator's count.
- A cut and one run differ by one rule, in both directions. In a leaf a private theorem counts
  as an axiom of its type as soon as it is checked, where the single run, like Lean's kernel,
  can still unfold its proof. A proof that needs that unfolding passes in one run and is
  refused in every cut; `prove` says so (`Why: ...`) and names the way out: state that theorem
  as a definition (`def`), whose value stays visible to the proofs after it. In the other
  direction, a check that fails only where the proof of an earlier private theorem is unfolded
  passes in a leaf and is refused in one run. What a leaf accepts in that case holds for any
  proof of the sealed theorem, so the statement it proves is true.
- Each leaf has its own salt. Unlike the salt of an unsplit run it is written to disk, with the
  leaf's other files under `out/private/split/`: it has to last until the aggregator has run.
