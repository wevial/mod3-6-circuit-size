import Garden.TwoGateStep
import Garden.DirectRuns

/-!
# size(MOD3^2_7) = 15, and 15 ≤ size(MOD3^{0,1}_7) ≤ 16, from `lratdirect`'s checking function

`TwoGateStep.mod3_2_7_size_15` and `mod3_01_7_size_15_or_16` take the `n = 6` lower bounds
`LB 6 (mod3 r) 13` as hypotheses. `DirectRuns.mod3_6_size_13_direct` proves those bounds from
`LratDirect.checkJob` accepting some proof bytes for every job of the 22 runs. This file joins the
two, so the `n = 7` statements have exactly the hypotheses of the `n = 6` theorem and nothing else.

* **`mod3_2_7_size_15_direct`**: no circuit with fewer than 15 gates computes `MOD3^2_7`, and a
  15-gate circuit does.
* **`mod3_01_7_size_15_or_16_direct`**: `MOD3^0_7` and `MOD3^1_7` need at least 15 gates and have
  16-gate circuits.
* **`mod3_lower_all_direct`**: every `MOD3^r_n` with `n ≥ 7` needs at least `2n + 1` gates.

What the hypotheses mean, and what is trusted in discharging them, is as for the `n = 6` theorem
(`Garden/DirectRuns.lean`). No new SAT run is involved. Axioms: the standard three.
-/

namespace Mod3Seven
open CnfGen CnfSpecs CnfRuns CircuitDual Mod3SemBounds Garden.LratDirect

/-- **`size(MOD3^2_7) = 15`**, from the hypotheses of `DirectRuns.mod3_6_size_13_direct`. -/
theorem mod3_2_7_size_15_direct
    (hS : ∀ x ∈ scanList, ∀ r, x.lo ≤ r → r ≤ x.hi →
      ∃ bs, (checkJob (.scan x.name r) bs).verified = true)
    (hL : ∀ x ∈ splitList, ∀ i < x.leaves.length,
      ∃ bs, (checkJob (.leaf x.name i) bs).verified = true) :
    LB 7 (mod3 2) 15 ∧
      ∃ gs : List Gate, gs.length = 15 ∧ ∀ y : List Bool, y.length = 7 → out y gs = mod3 2 y :=
  TwoGateStep.mod3_2_7_size_15 (DirectRuns.mod3_6_size_13_direct hS hL).2.1

/-- **`15 ≤ size(MOD3^0_7) ≤ 16` and `15 ≤ size(MOD3^1_7) ≤ 16`**, from the same hypotheses. -/
theorem mod3_01_7_size_15_or_16_direct
    (hS : ∀ x ∈ scanList, ∀ r, x.lo ≤ r → r ≤ x.hi →
      ∃ bs, (checkJob (.scan x.name r) bs).verified = true)
    (hL : ∀ x ∈ splitList, ∀ i < x.leaves.length,
      ∃ bs, (checkJob (.leaf x.name i) bs).verified = true) :
    (LB 7 (mod3 0) 15 ∧
      ∃ gs : List Gate, gs.length = 16 ∧ ∀ y : List Bool, y.length = 7 → out y gs = mod3 0 y) ∧
    (LB 7 (mod3 1) 15 ∧
      ∃ gs : List Gate, gs.length = 16 ∧ ∀ y : List Bool, y.length = 7 → out y gs = mod3 1 y) :=
  have h := DirectRuns.mod3_6_size_13_direct hS hL
  TwoGateStep.mod3_01_7_size_15_or_16 h.1.1 h.2.1

/-- From `n = 7` on, every `MOD3^r` needs at least `2n + 1` gates, from the same hypotheses. -/
theorem mod3_lower_all_direct
    (hS : ∀ x ∈ scanList, ∀ r, x.lo ≤ r → r ≤ x.hi →
      ∃ bs, (checkJob (.scan x.name r) bs).verified = true)
    (hL : ∀ x ∈ splitList, ∀ i < x.leaves.length,
      ∃ bs, (checkJob (.leaf x.name i) bs).verified = true) :
    ∀ k r, r < 3 → LB (7 + k) (mod3 r) (2 * (7 + k) + 1) :=
  have h := DirectRuns.mod3_6_size_13_direct hS hL
  TwoGateStep.mod3_lower_all h.1.1 h.2.1

end Mod3Seven
