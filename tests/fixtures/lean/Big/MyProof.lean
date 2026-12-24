import Defs

/-!
One declaration whose check alone needs more than the guest's whole heap: the kernel evaluates
600000 steps of `spin`, and the checker keeps what it builds on the way (about 4 KiB a step).
Lean accepts it in seconds. A general statement proved by induction and instantiated checks in
no time: `tests/run_split.sh` holds the refusal, not the remedy.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Big

theorem spin_many : spin 600000 0 = true := by decide +kernel

theorem main : spin 600000 0 = true ∧ 1 + 1 = 2 := ⟨spin_many, rfl⟩

end Big
