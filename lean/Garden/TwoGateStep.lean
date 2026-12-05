/-
# The two-gate step: `size(MOD3^2_7) = 15` from `size(MOD3^{1,2}_6) = 13`

Schnorr's 1974 gate-elimination step on top of `GateElim.sem_bound`, in `CircuitDual`'s bare B2
model. Ported 2026-11-21 from `research/circuits/two-gate-step/TwoGate.lean`, which is a standalone
core-Lean file carrying its own copy of `GateElim`. Here the same statements sit on the garden's
own `Gate`, `run`, `out`, `mod3`, `LB`, `Redundant`, `redCount`, `sem_elim` and `sem_bound`, so they
compose with the `n = 6` theorem (`Garden/Mod3Seven.lean`).

Proved (axioms: the standard three):
* `two_gate_step`: for any `f` of `n + 1` inputs that is not constant and not a literal, if no
  single gate can stand between two inputs and the rest (`hsep`), and for every input there is a
  constant whose restriction is not constant, not a literal, and needs `≥ s` gates (`hres`), then
  `f` needs `≥ s + 2` gates. The constant is the caller's choice, so the better of the two
  restrictions can be used.
* `mod3_step`: the instance for `MOD3`, `n ≥ 2`, either constant.
* `mod3_7_lower`: `LB 6 (mod3 1) 13 → LB 6 (mod3 2) 13 →` all three `LB 7 (mod3 r) 15`.
* `mod3_2_7_size_15`: `LB 6 (mod3 2) 13 → LB 7 (mod3 2) 15 ∧` a 15-gate circuit for `mod3 2` on 7
  inputs (all 128 rows by `decide`).
* `mod3_01_7_size_15_or_16`: `15 ≤ size ≤ 16` for `MOD3^0_7` and `MOD3^1_7`.
* `mod3_lower_all`: `2n + 1` gates for every `n ≥ 7`.
* `mod3_schnorr`, `mod3_0_3_size_3`: no hypotheses. `2n − 3` for `n ≥ 2`, and `size(MOD3^0_3) = 3`,
  which shows the hypotheses can be met and the `+ 2` cannot be raised.

Not proved here:
* the hypotheses `LB 6 (mod3 r) 13`: `Garden/Mod3Seven.lean` discharges them from
  `DirectRuns.mod3_6_size_13_direct`;
* anything about `MOD3^0_7` and `MOD3^1_7` beyond `15 ≤ size ≤ 16`.

The three `n = 7` circuits and the `n = 3` one are transcriptions of `mod3_7_0_size16.ckt`,
`mod3_7_1_size16.ckt`, `mod3_7_2_size15.ckt`, `mod3_3_0_size3.ckt` in
`github.com/alexanderskulikov/circuit_improvement` at commit `451e420`.
-/
import Garden.Mod3SemBounds
import Garden.Mod3Upper

namespace TwoGateStep
open CircuitDual GateElim Mod3SemBounds Mod3Upper

/-! ### Helpers for reading a circuit gate by gate -/

theorem getD_ge (l : List Bool) (i : Nat) (h : l.length ≤ i) : l.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_append_left (l t : List Bool) (i : Nat) (h : i < l.length) :
    (l ++ t).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The row set of all inputs of length `n`. -/
abbrev Full (n : Nat) : Set (List Bool) := {x | x.length = n}

/-- What a gate at position `bound` reads at index `i`: the node's value if the node exists
already, `false` otherwise. -/
def rd (gs : List Gate) (x : List Bool) (bound i : Nat) : Bool :=
  if i < bound then V gs x i else false

theorem V_input (gs : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    V gs x i = x.getD i false := run_getD_input x gs i hi

theorem take_getD (gs : List Gate) (x : List Bool) (j i : Nat) (hj : j ≤ gs.length) :
    (run x (gs.take j)).getD i false = rd gs x (x.length + j) i := by
  unfold rd
  by_cases h : i < x.length + j
  · rw [if_pos h]; unfold V; rw [run_take_getD x gs j i hj h]
  · rw [if_neg h]; apply getD_ge
    rw [run_length, List.length_take, Nat.min_eq_left hj]; omega

theorem V_gate (gs : List Gate) (x : List Bool) (j : Nat) (hj : j < gs.length) :
    V gs x (x.length + j) =
      gs[j].op (rd gs x (x.length + j) gs[j].a) (rd gs x (x.length + j) gs[j].b) := by
  unfold V
  rw [run_take_getD x gs (j + 1) _ (by omega) (by omega), gate_val x gs j hj,
    take_getD gs x j _ (Nat.le_of_lt hj), take_getD gs x j _ (Nat.le_of_lt hj)]

theorem out_eq_V (gs : List Gate) (x : List Bool) :
    out x gs = V gs x (x.length + gs.length - 1) := by
  unfold out V; rw [getLastD_eq_getD, run_length]

/-- A gate that on `T` is a one-argument function of a constant, of an input, or of an earlier
gate is redundant on `T`. -/
theorem unary_redundant (n : Nat) (gs : List Gate) (T : Set (List Bool))
    (hT : ∀ x ∈ T, x.length = n) (j : Nat) (φ : Bool → Bool) (i : Nat)
    (h : ∀ x ∈ T, V gs x (n + j) = φ (rd gs x (n + j) i)) : Redundant n gs T j := by
  by_cases hi : i < n + j
  · have hφ : ∀ t : Bool, φ t = (if φ false = φ true then φ false else (φ false ^^ t)) := by
      intro t; cases t <;> cases h0 : φ false <;> cases h1 : φ true <;> simp
    by_cases hconst : φ false = φ true
    · refine Or.inl ⟨φ false, fun x hx => ?_⟩
      rw [h x hx, hφ, if_pos hconst]
    · by_cases hin : i < n
      · refine Or.inr (Or.inl ⟨i, hin, φ false, fun x hx => ?_⟩)
        rw [h x hx, hφ, if_neg hconst]; unfold rd
        rw [if_pos hi, V_input gs x i (by rw [hT x hx]; exact hin)]
      · refine Or.inr (Or.inr ⟨i - n, by omega, φ false, fun x hx => ?_⟩)
        rw [h x hx, hφ, if_neg hconst]; unfold rd
        rw [if_pos hi]
        have : n + (i - n) = i := by omega
        rw [this]
  · refine Or.inl ⟨φ false, fun x hx => ?_⟩
    rw [h x hx]; unfold rd; rw [if_neg hi]

open Classical in
theorem redCount_two (n : Nat) (gs : List Gate) (T : Set (List Bool)) (i j : Nat)
    (hij : i < j) (hj : j < gs.length) (hi' : Redundant n gs T i) (hj' : Redundant n gs T j) :
    2 ≤ redCount n gs T := by
  unfold redCount
  refine Finset.one_lt_card.mpr ⟨i, ?_, j, ?_, by omega⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi'⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj'⟩

open Classical in
theorem redCount_pos (n : Nat) (gs : List Gate) (T : Set (List Bool)) (j : Nat)
    (hj : j < gs.length) (hj' : Redundant n gs T j) : 1 ≤ redCount n gs T := by
  unfold redCount
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj'⟩⟩


/-! ### The two-gate step, for any function -/

/-- The substitution "input `v` := the constant `c`"; the other inputs keep their order. -/
def sub (v : Nat) (c : Bool) : Nat → Rep :=
  fun i => if i < v then .lit i false else if i = v then .const c else .lit (i - 1) false

theorem sub_Lt (n v : Nat) (c : Bool) (hv : v < n + 1) : ∀ i, i < n + 1 → (sub v c i).Lt n := by
  intro i hi; unfold sub
  by_cases h1 : i < v
  · rw [if_pos h1]; simp only [Rep.Lt]; omega
  · rw [if_neg h1]
    by_cases h2 : i = v
    · rw [if_pos h2]; trivial
    · rw [if_neg h2]; simp only [Rep.Lt]; omega

theorem inRow_length (n : Nat) (σ : Nat → Rep) (y : List Bool) : (inRow n σ y).length = n := by
  simp [inRow]

theorem inRow_getD (n : Nat) (σ : Nat → Rep) (y : List Bool) (i : Nat) (hi : i < n) :
    (inRow n σ y).getD i false = (σ i).eval y := by
  simp [inRow, List.getD_eq_getElem?_getD, hi]

theorem inRow_sub_v (N v : Nat) (c : Bool) (y : List Bool) (hv : v < N) :
    (inRow N (sub v c) y).getD v false = c := by
  rw [inRow_getD _ _ _ _ hv]; simp [sub, Rep.eval]

/-- If gate 0 has the same value on `x` and `x'`, the two rows agree off the inputs `a`, `b`, and
no later gate reads `a` or `b`, then every node other than `a`, `b` has the same value on both. -/
theorem agree_off (gs : List Gate) (N a b : Nat)
    (x x' : List Bool) (hx : x.length = N) (hx' : x'.length = N)
    (hoff : ∀ i, i ≠ a → i ≠ b → x.getD i false = x'.getD i false)
    (h0 : ∀ (_ : 0 < gs.length), gs[0].op (x.getD gs[0].a false) (x.getD gs[0].b false) =
            gs[0].op (x'.getD gs[0].a false) (x'.getD gs[0].b false))
    (hlater : ∀ j (_ : j < gs.length), 0 < j →
      gs[j].a ≠ a ∧ gs[j].a ≠ b ∧ gs[j].b ≠ a ∧ gs[j].b ≠ b) :
    ∀ j, j ≤ gs.length → ∀ i, i ≠ a → i ≠ b →
      (run x (gs.take j)).getD i false = (run x' (gs.take j)).getD i false := by
  intro j
  induction j with
  | zero => intro _ i hia hib; simpa [run] using hoff i hia hib
  | succ j ih =>
    intro hj i hia hib
    have hj' : j < gs.length := by omega
    by_cases hi : i = N + j
    · subst hi
      have e1 := gate_val x gs j hj'
      have e2 := gate_val x' gs j hj'
      rw [hx] at e1; rw [hx'] at e2
      rw [e1, e2]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [List.take_zero, run, List.foldl_nil]
        exact h0 hj'
      · obtain ⟨h1, h2, h3, h4⟩ := hlater j hj' (by omega)
        rw [ih (by omega) _ h1 h2, ih (by omega) _ h3 h4]
    · rw [take_succ_getD_ne x gs j i hj' (by rw [hx]; exact hi),
        take_succ_getD_ne x' gs j i hj' (by rw [hx']; exact hi)]
      exact ih (by omega) i hia hib

/-- **The two-gate step.** Let `f` be a function of `n + 1` inputs that is neither constant nor a
literal. Suppose (`hsep`) no single gate can stand between two inputs and the rest of a circuit:
for every pair of inputs `a ≠ b` and every table `op` there are two rows that agree off `a`, `b`,
get the same value from `op`, and get different values from `f`. Suppose (`hres`) that for every
input `v` there is a constant `c` such that `f` with `v := c` is neither constant nor a literal and
needs at least `s` gates. Then `f` needs at least `s + 2` gates. -/
theorem two_gate_step (n s : Nat) (f : List Bool → Bool)
    (hc : ¬ ∃ c : Bool, ∀ x : List Bool, x.length = n + 1 → f x = c)
    (hl : ¬ ∃ u, u < n + 1 ∧ ∃ b : Bool, ∀ x : List Bool, x.length = n + 1 →
      f x = (b ^^ x.getD u false))
    (hsep : ∀ a b, a < n + 1 → b < n + 1 → a ≠ b → ∀ op : Bool → Bool → Bool,
      ∃ x x' : List Bool, x.length = n + 1 ∧ x'.length = n + 1 ∧
        (∀ i, i ≠ a → i ≠ b → x.getD i false = x'.getD i false) ∧
        op (x.getD a false) (x.getD b false) = op (x'.getD a false) (x'.getD b false) ∧
        f x ≠ f x')
    (hres : ∀ v, v < n + 1 → ∃ c : Bool,
      (¬ ∃ d : Bool, ∀ y : List Bool, y.length = n → f (inRow (n + 1) (sub v c) y) = d) ∧
      (¬ ∃ k, k < n ∧ ∃ b : Bool, ∀ y : List Bool, y.length = n →
          f (inRow (n + 1) (sub v c) y) = (b ^^ y.getD k false)) ∧
      (∀ gs' : List Gate, gs' ≠ [] →
          (∀ y : List Bool, y.length = n → out y gs' = f (inRow (n + 1) (sub v c) y)) →
          s ≤ gs'.length)) :
    LB (n + 1) f (s + 2) := by
  have main : ∀ k, ∀ gs : List Gate, gs.length = k → gs ≠ [] →
      (∀ y : List Bool, y.length = n + 1 → out y gs = f y) → s + 2 ≤ k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro gs hk hne hgs
      have hpos : 0 < gs.length := List.length_pos_iff.mpr hne
      by_cases hex : ∃ j, j < gs.length ∧ Redundant (n + 1) gs (Full (n + 1)) j
      · -- Not a minimum circuit: delete a gate and use the induction hypothesis.
        obtain ⟨j, hj, hred⟩ := hex
        have h1 := redCount_pos (n + 1) gs (Full (n + 1)) j hj hred
        rcases sem_elim (n + 1) gs (Full (n + 1)) (fun x hx => hx) hne with
          ⟨c, h⟩ | ⟨u, hu, b, h⟩ | ⟨gs', hne', hlen, h⟩
        · exact absurd ⟨c, fun x hx => by rw [← hgs x hx]; exact h x hx⟩ hc
        · exact absurd ⟨u, hu, b, fun x hx => by rw [← hgs x hx]; exact h x hx⟩ hl
        · have := ih gs'.length (by omega) gs' rfl hne' (fun y hy => (h y hy).trans (hgs y hy))
          omega
      · -- No gate is redundant on the full row set.
        have hno : ∀ j, j < gs.length → ¬ Redundant (n + 1) gs (Full (n + 1)) j :=
          fun j hj hr => hex ⟨j, hj, hr⟩
        have hV0 : ∀ x : List Bool, x.length = n + 1 → V gs x (n + 1 + 0) =
            gs[0].op (rd gs x (n + 1 + 0) gs[0].a) (rd gs x (n + 1 + 0) gs[0].b) := by
          intro x hx; have := V_gate gs x 0 hpos; rw [hx] at this; exact this
        -- Gate 0 reads two different inputs.
        have hA1 : gs[0].a < n + 1 := by
          apply Classical.byContradiction; intro hcon
          apply hno 0 hpos
          apply unary_redundant (n + 1) gs (Full (n + 1)) (fun x hx => hx) 0 (gs[0].op false) gs[0].b
          intro x hx
          rw [hV0 x hx]
          have : rd gs x (n + 1 + 0) gs[0].a = false := by unfold rd; rw [if_neg (by omega)]
          rw [this]
        have hA2 : gs[0].b < n + 1 := by
          apply Classical.byContradiction; intro hcon
          apply hno 0 hpos
          apply unary_redundant (n + 1) gs (Full (n + 1)) (fun x hx => hx) 0
            (fun t => gs[0].op t false) gs[0].a
          intro x hx
          rw [hV0 x hx]
          have : rd gs x (n + 1 + 0) gs[0].b = false := by unfold rd; rw [if_neg (by omega)]
          rw [this]
        have hA3 : gs[0].a ≠ gs[0].b := by
          intro heq
          apply hno 0 hpos
          apply unary_redundant (n + 1) gs (Full (n + 1)) (fun x hx => hx) 0
            (fun t => gs[0].op t t) gs[0].a
          intro x hx
          rw [hV0 x hx, ← heq]
        -- Some later gate reads one of those two inputs.
        have hB : ∃ j, ∃ hj : j < gs.length, 0 < j ∧
            (gs[j].a = gs[0].a ∨ gs[j].a = gs[0].b ∨ gs[j].b = gs[0].a ∨ gs[j].b = gs[0].b) := by
          apply Classical.byContradiction; intro hcon
          have hlater : ∀ j (_ : j < gs.length), 0 < j →
              gs[j].a ≠ gs[0].a ∧ gs[j].a ≠ gs[0].b ∧ gs[j].b ≠ gs[0].a ∧ gs[j].b ≠ gs[0].b := by
            intro j hj hj0
            refine ⟨fun h => hcon ⟨j, hj, hj0, Or.inl h⟩, fun h => hcon ⟨j, hj, hj0, Or.inr (Or.inl h)⟩,
              fun h => hcon ⟨j, hj, hj0, Or.inr (Or.inr (Or.inl h))⟩,
              fun h => hcon ⟨j, hj, hj0, Or.inr (Or.inr (Or.inr h))⟩⟩
          obtain ⟨x, x', hx, hx', hoff, hop, hne'⟩ := hsep gs[0].a gs[0].b hA1 hA2 hA3 gs[0].op
          have hag := agree_off gs (n + 1) gs[0].a gs[0].b x x' hx hx' hoff (fun _ => hop) hlater
            gs.length (Nat.le_refl _) (n + 1 + gs.length - 1) (by omega) (by omega)
          rw [List.take_length] at hag
          apply hne'
          rw [← hgs x hx, ← hgs x' hx']
          unfold out
          rw [getLastD_eq_getD, getLastD_eq_getD, run_length, run_length, hx, hx']
          exact hag
        obtain ⟨j, hj, hj0, hread⟩ := hB
        -- Fix that input: gate 0 and gate `j` both become redundant.
        have finish : ∀ v, v < n + 1 → (gs[0].a = v ∨ gs[0].b = v) → (gs[j].a = v ∨ gs[j].b = v) →
            s + 2 ≤ k := by
          intro v hv h0v hjv
          obtain ⟨c, hc', hl', hlb'⟩ := hres v hv
          have hT : ∀ x ∈ {x : List Bool | ∃ y : List Bool, y.length = n ∧ x = inRow (n + 1) (sub v c) y},
              x.length = n + 1 := by
            rintro x ⟨y, -, rfl⟩; exact inRow_length _ _ _
          have hrdv : ∀ x ∈ {x : List Bool | ∃ y : List Bool, y.length = n ∧ x = inRow (n + 1) (sub v c) y},
              ∀ j', rd gs x (n + 1 + j') v = c := by
            intro x hx j'
            have hxl := hT x hx
            obtain ⟨y, -, rfl⟩ := hx
            unfold rd
            rw [if_pos (by omega), V_input gs _ v (by rw [hxl]; exact hv), inRow_sub_v _ _ _ _ hv]
          have red0 : Redundant (n + 1) gs
              {x : List Bool | ∃ y : List Bool, y.length = n ∧ x = inRow (n + 1) (sub v c) y} 0 := by
            rcases h0v with h | h
            · apply unary_redundant (n + 1) gs _ hT 0 (gs[0].op c) gs[0].b
              intro x hx
              rw [hV0 x (hT x hx), h, hrdv x hx 0]
            · apply unary_redundant (n + 1) gs _ hT 0 (fun t => gs[0].op t c) gs[0].a
              intro x hx
              rw [hV0 x (hT x hx), h, hrdv x hx 0]
          have redj : Redundant (n + 1) gs
              {x : List Bool | ∃ y : List Bool, y.length = n ∧ x = inRow (n + 1) (sub v c) y} j := by
            have hVj : ∀ x : List Bool, x.length = n + 1 → V gs x (n + 1 + j) =
                gs[j].op (rd gs x (n + 1 + j) gs[j].a) (rd gs x (n + 1 + j) gs[j].b) := by
              intro x hx; have := V_gate gs x j hj; rw [hx] at this; exact this
            rcases hjv with h | h
            · apply unary_redundant (n + 1) gs _ hT j (gs[j].op c) gs[j].b
              intro x hx
              rw [hVj x (hT x hx), h, hrdv x hx j]
            · apply unary_redundant (n + 1) gs _ hT j (fun t => gs[j].op t c) gs[j].a
              intro x hx
              rw [hVj x (hT x hx), h, hrdv x hx j]
          have h2 := redCount_two (n + 1) gs _ 0 j hj0 hj red0 redj
          have hb := sem_bound (n + 1) n (sub v c) (sub_Lt n v c hv) f gs hne hgs s hc' hl' hlb'
          omega
        rcases hread with h | h | h | h
        · exact finish gs[0].a hA1 (Or.inl rfl) (Or.inl h)
        · exact finish gs[0].b hA2 (Or.inr rfl) (Or.inl h)
        · exact finish gs[0].a hA1 (Or.inl rfl) (Or.inr h)
        · exact finish gs[0].b hA2 (Or.inr rfl) (Or.inr h)
  intro gs hne hgs
  exact main gs.length gs rfl hne hgs


/-! ### The facts about `mod3` that the step needs -/

/-- The number of `true` entries. -/
def cnt (x : List Bool) : Nat := (x.map Bool.toNat).sum

theorem mod3_def (r : Nat) (x : List Bool) : mod3 r x = decide (cnt x % 3 = r) := rfl

theorem cnt_cons (b : Bool) (l : List Bool) : cnt (b :: l) = b.toNat + cnt l := by simp [cnt]

theorem cnt_append (l t : List Bool) : cnt (l ++ t) = cnt l + cnt t := by
  induction l with
  | nil => simp [cnt]
  | cons b l ih => rw [List.cons_append, cnt_cons, cnt_cons, ih]; omega

theorem cnt_replicate_false (n : Nat) : cnt (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, cnt_cons, ih]; rfl

theorem cnt_set (l : List Bool) (i : Nat) (v : Bool) (h : i < l.length) :
    cnt (l.set i v) + (l.getD i false).toNat = cnt l + v.toNat := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    cases i with
    | zero => simp [cnt_cons]; omega
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.set_cons_succ, cnt_cons, List.getD_cons_succ] at this ⊢
      omega

theorem getD_set_self (l : List Bool) (i : Nat) (v : Bool) (h : i < l.length) :
    (l.set i v).getD i false = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem getD_set_ne (l : List Bool) (i k : Nat) (v : Bool) (h : i ≠ k) :
    (l.set i v).getD k false = l.getD k false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_replicate_false (n i : Nat) : (List.replicate n false).getD i false = false := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · apply getD_ge; simp; omega

theorem ext_getD (l t : List Bool) (hlen : l.length = t.length)
    (h : ∀ i, i < l.length → l.getD i false = t.getD i false) : l = t := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    using this

theorem getD_append_right (l t : List Bool) (i : Nat) (h : l.length ≤ i) :
    (l ++ t).getD i false = t.getD (i - l.length) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Fixing input `v` to `c` inserts `c` at position `v`. -/
theorem inRow_sub_eq (n v : Nat) (c : Bool) (y : List Bool) (hy : y.length = n) (hv : v < n + 1) :
    inRow (n + 1) (sub v c) y = y.take v ++ c :: y.drop v := by
  apply ext_getD
  · simp [inRow, hy]; omega
  · intro i hi
    rw [inRow_length] at hi
    rw [inRow_getD _ _ _ _ hi]
    have htl : (y.take v).length = v := by simp [hy]; omega
    unfold sub
    by_cases h1 : i < v
    · rw [if_pos h1, getD_append_left _ _ _ (by rw [htl]; exact h1)]
      simp [Rep.eval, List.getD_eq_getElem?_getD, h1]
    · rw [if_neg h1, getD_append_right _ _ _ (by rw [htl]; omega), htl]
      by_cases h2 : i = v
      · rw [if_pos h2]; subst h2; simp [Rep.eval]
      · rw [if_neg h2]
        obtain ⟨d, rfl⟩ : ∃ d, i = v + (d + 1) := ⟨i - v - 1, by omega⟩
        have e1 : v + (d + 1) - v = d + 1 := by omega
        have e2 : v + (d + 1) - 1 = v + d := by omega
        rw [e1, e2]
        simp [Rep.eval, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem cnt_inRow_sub (n v : Nat) (c : Bool) (y : List Bool) (hy : y.length = n) (hv : v < n + 1) :
    cnt (inRow (n + 1) (sub v c) y) = cnt y + c.toNat := by
  rw [inRow_sub_eq n v c y hy hv, cnt_append, cnt_cons]
  have := cnt_append (y.take v) (y.drop v)
  rw [List.take_append_drop] at this
  omega

/-- `MOD3^r` with one input fixed to `c` is `MOD3^{r − c}` on the remaining inputs. -/
theorem mod3_inRow_sub (n r v : Nat) (c : Bool) (hr : r < 3) (y : List Bool) (hy : y.length = n)
    (hv : v < n + 1) :
    mod3 r (inRow (n + 1) (sub v c) y) = mod3 ((r + 3 - c.toNat) % 3) y := by
  rw [mod3_def, mod3_def, cnt_inRow_sub n v c y hy hv]
  apply decide_eq_decide.mpr
  cases c
  · show (cnt y + 0) % 3 = r ↔ cnt y % 3 = (r + 3 - 0) % 3; omega
  · show (cnt y + 1) % 3 = r ↔ cnt y % 3 = (r + 3 - 1) % 3; omega

theorem mod3_not_const (n r : Nat) (hn : 2 ≤ n) (hr : r < 3) :
    ¬ ∃ c : Bool, ∀ y : List Bool, y.length = n → mod3 r y = c := by
  rintro ⟨c, h⟩
  have hz : (List.replicate n false).length = n := by simp
  have h0 := h (List.replicate n false) hz
  have h1 := h ((List.replicate n false).set 0 true) (by simp)
  have h2 := h (((List.replicate n false).set 0 true).set 1 true) (by simp)
  have c0 : cnt (List.replicate n false) = 0 := cnt_replicate_false n
  have c1 : cnt ((List.replicate n false).set 0 true) = 1 := by
    have := cnt_set (List.replicate n false) 0 true (by simp; omega)
    rw [c0, getD_replicate_false] at this; simpa using this
  have c2 : cnt (((List.replicate n false).set 0 true).set 1 true) = 2 := by
    have := cnt_set ((List.replicate n false).set 0 true) 1 true (by simp; omega)
    rw [c1, getD_set_ne _ _ _ _ (by omega), getD_replicate_false] at this; simpa using this
  rw [mod3_def, c0] at h0; rw [mod3_def, c1] at h1; rw [mod3_def, c2] at h2
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl <;> cases c <;> simp at h0 h1 h2

theorem mod3_not_lit (n r : Nat) (hn : 2 ≤ n) :
    ¬ ∃ k, k < n ∧ ∃ b : Bool, ∀ y : List Bool, y.length = n → mod3 r y = (b ^^ y.getD k false) := by
  rintro ⟨k, hk, b, h⟩
  obtain ⟨k', hk', hne⟩ : ∃ k', k' < n ∧ k' ≠ k := by
    by_cases h0 : k = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  have r1 := h ((List.replicate n false).set k' true) (by simp)
  have r2 := h ((List.replicate n false).set k true) (by simp)
  have c1 : cnt ((List.replicate n false).set k' true) = 1 := by
    have := cnt_set (List.replicate n false) k' true (by simp; omega)
    rw [cnt_replicate_false, getD_replicate_false] at this; simpa using this
  have c2 : cnt ((List.replicate n false).set k true) = 1 := by
    have := cnt_set (List.replicate n false) k true (by simp; omega)
    rw [cnt_replicate_false, getD_replicate_false] at this; simpa using this
  rw [mod3_def, c1, getD_set_ne _ _ _ _ hne, getD_replicate_false] at r1
  rw [mod3_def, c2, getD_set_self _ _ _ (by simp; omega)] at r2
  rw [r1] at r2
  cases b <;> simp at r2

theorem sep_bits (op : Bool → Bool → Bool) : ∃ p q p' q' : Bool,
    op p q = op p' q' ∧ p.toNat + q.toNat ≠ p'.toNat + q'.toNat := by
  by_cases h1 : op false false = op false true
  · exact ⟨false, false, false, true, h1, by decide⟩
  · by_cases h2 : op false true = op true true
    · exact ⟨false, true, true, true, h2, by decide⟩
    · refine ⟨false, false, true, true, ?_, by decide⟩
      cases h00 : op false false <;> cases h01 : op false true <;> cases h11 : op true true <;>
        simp_all

theorem sep_e (r d1 d2 : Nat) (hr : r < 3) (h1 : d1 ≤ 2) (h2 : d2 ≤ 2) (hne : d1 ≠ d2) :
    ∃ e : Bool, decide ((e.toNat + d1) % 3 = r) ≠ decide ((e.toNat + d2) % 3 = r) := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have h1' : d1 = 0 ∨ d1 = 1 ∨ d1 = 2 := by omega
  have h2' : d2 = 0 ∨ d2 = 1 ∨ d2 = 2 := by omega
  rcases hr' with rfl | rfl | rfl <;> rcases h1' with rfl | rfl | rfl <;>
    rcases h2' with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩

/-- `MOD3` on at least three inputs cannot see two of its inputs through one gate. -/
theorem mod3_sep (N r : Nat) (hN : 3 ≤ N) (hr : r < 3) (a b : Nat) (ha : a < N) (hb : b < N)
    (hab : a ≠ b) (op : Bool → Bool → Bool) :
    ∃ x x' : List Bool, x.length = N ∧ x'.length = N ∧
      (∀ i, i ≠ a → i ≠ b → x.getD i false = x'.getD i false) ∧
      op (x.getD a false) (x.getD b false) = op (x'.getD a false) (x'.getD b false) ∧
      mod3 r x ≠ mod3 r x' := by
  obtain ⟨p, q, p', q', hop, hsum⟩ := sep_bits op
  obtain ⟨t, ht, hta, htb⟩ : ∃ t, t < N ∧ t ≠ a ∧ t ≠ b := by
    by_cases h0 : a ≠ 0 ∧ b ≠ 0
    · exact ⟨0, by omega, by omega, by omega⟩
    · by_cases h1 : a ≠ 1 ∧ b ≠ 1
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨e, he⟩ := sep_e r (p.toNat + q.toNat) (p'.toNat + q'.toNat) hr
    (by cases p <;> cases q <;> decide) (by cases p' <;> cases q' <;> decide) hsum
  have hzl : ((List.replicate N false).set t e).length = N := by simp
  have za : ((List.replicate N false).set t e).getD a false = false := by
    rw [getD_set_ne _ _ _ _ hta, getD_replicate_false]
  have zb : ((List.replicate N false).set t e).getD b false = false := by
    rw [getD_set_ne _ _ _ _ htb, getD_replicate_false]
  have cz : cnt ((List.replicate N false).set t e) = e.toNat := by
    have := cnt_set (List.replicate N false) t e (by simp; exact ht)
    rw [cnt_replicate_false, getD_replicate_false] at this; simpa using this
  generalize (List.replicate N false).set t e = z at hzl za zb cz
  have ea : ∀ (u w : Bool), ((z.set a u).set b w).getD a false = u := by
    intro u w
    rw [getD_set_ne _ _ _ _ (Ne.symm hab), getD_set_self _ _ _ (by rw [hzl]; exact ha)]
  have eb : ∀ (u w : Bool), ((z.set a u).set b w).getD b false = w := by
    intro u w; rw [getD_set_self _ _ _ (by simp [hzl]; exact hb)]
  have cx : ∀ (u w : Bool), cnt ((z.set a u).set b w) = e.toNat + (u.toNat + w.toNat) := by
    intro u w
    have h1 := cnt_set z a u (by rw [hzl]; exact ha)
    have h2 := cnt_set (z.set a u) b w (by simp [hzl]; exact hb)
    rw [getD_set_ne _ _ _ _ hab, zb] at h2
    rw [za] at h1
    simp at h1 h2
    omega
  refine ⟨(z.set a p).set b q, (z.set a p').set b q', by simp [hzl], by simp [hzl], ?_, ?_, ?_⟩
  · intro i hia hib
    rw [getD_set_ne _ _ _ _ (Ne.symm hib), getD_set_ne _ _ _ _ (Ne.symm hia),
      getD_set_ne _ _ _ _ (Ne.symm hib), getD_set_ne _ _ _ _ (Ne.symm hia)]
  · rw [ea, eb, ea, eb]; exact hop
  · rw [mod3_def, mod3_def, cx, cx]; exact he


/-! ### The step for `MOD3`, and what it gives at `n = 7` and beyond -/

/-- **The two-gate step for `MOD3`.** For `n ≥ 2` and either constant `c`: if `MOD3^{r − c}` on `n`
inputs needs at least `s` gates, then `MOD3^r` on `n + 1` inputs needs at least `s + 2`. Since `c`
is free, the better of the two restrictions can be used. -/
theorem mod3_step (n r s : Nat) (hn : 2 ≤ n) (hr : r < 3) (c : Bool)
    (h : LB n (mod3 ((r + 3 - c.toNat) % 3)) s) : LB (n + 1) (mod3 r) (s + 2) := by
  apply two_gate_step n s (mod3 r)
  · exact mod3_not_const (n + 1) r (by omega) hr
  · exact mod3_not_lit (n + 1) r (by omega)
  · intro a b ha hb hab op
    exact mod3_sep (n + 1) r (by omega) hr a b ha hb hab op
  · intro v hv
    have hr' : (r + 3 - c.toNat) % 3 < 3 := Nat.mod_lt _ (by decide)
    refine ⟨c, ?_, ?_, ?_⟩
    · rintro ⟨d, hd⟩
      exact mod3_not_const n _ hn hr' ⟨d, fun y hy => by
        rw [← mod3_inRow_sub n r v c hr y hy hv]; exact hd y hy⟩
    · rintro ⟨k, hk, b, hb⟩
      exact mod3_not_lit n _ hn ⟨k, hk, b, fun y hy => by
        rw [← mod3_inRow_sub n r v c hr y hy hv]; exact hb y hy⟩
    · intro gs' hne' hgs'
      exact h gs' hne' (fun y hy => by rw [hgs' y hy, mod3_inRow_sub n r v c hr y hy hv])

/-- At `n = 7` every `MOD3^r` needs at least 15 gates, given the two lower bounds of 13 at `n = 6`
(`DirectRuns.mod3_6_size_13_direct`; composed in `Garden/Mod3Seven.lean`). -/
theorem mod3_7_lower (h1 : LB 6 (mod3 1) 13) (h2 : LB 6 (mod3 2) 13) :
    LB 7 (mod3 0) 15 ∧ LB 7 (mod3 1) 15 ∧ LB 7 (mod3 2) 15 :=
  ⟨mod3_step 6 0 13 (by omega) (by omega) true h2,
   mod3_step 6 1 13 (by omega) (by omega) false h1,
   mod3_step 6 2 13 (by omega) (by omega) false h2⟩

/-- From `n = 7` on, every `MOD3^r` needs at least `2n + 1` gates, given the same two bounds. -/
theorem mod3_lower_all (h1 : LB 6 (mod3 1) 13) (h2 : LB 6 (mod3 2) 13) :
    ∀ k r, r < 3 → LB (7 + k) (mod3 r) (2 * (7 + k) + 1) := by
  intro k
  induction k with
  | zero =>
    intro r hr
    obtain ⟨a, b, c⟩ := mod3_7_lower h1 h2
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  | succ k ih =>
    intro r hr
    have h := ih r hr
    have e : (r + 3 - false.toNat) % 3 = r := by show (r + 3 - 0) % 3 = r; omega
    have := mod3_step (7 + k) r (2 * (7 + k) + 1) (by omega) hr false (by rw [e]; exact h)
    have e2 : 2 * (7 + (k + 1)) + 1 = 2 * (7 + k) + 1 + 2 := by omega
    have e3 : 7 + (k + 1) = 7 + k + 1 := by omega
    rw [e2, e3]; exact this

/-! ### Upper bounds at `n = 7`: three circuits, checked on all 128 rows -/

/-- A circuit computes `f` on every row of length `m` if it does on each row of `allRows m`. -/
theorem computes_of_all (m : Nat) (f : List Bool → Bool) (gs : List Gate)
    (h : (allRows m).all (fun y => out y gs == f y) = true) :
    ∀ y : List Bool, y.length = m → out y gs = f y := by
  intro y hy
  have := List.all_eq_true.mp h y (mem_allRows y m hy)
  simpa using this

/-- `mod3_7_0_size16.ckt` from `alexanderskulikov/circuit_improvement`, gate by gate. -/
def c7_0 : List Gate :=
  [ g 0 1 false true  true  false,     -- node 7: 0110
    g 0 1 false false false true ,     -- node 8: 0001
    g 2 7 true  false false true ,     -- node 9: 1001
    g 9 8 false true  true  true ,     -- node 10: 0111
    g 10 3 false true  true  false,    -- node 11: 0110
    g 11 8 false true  true  false,    -- node 12: 0110
    g 12 2 false true  true  false,    -- node 13: 0110
    g 13 10 false false false true ,   -- node 14: 0001
    g 14 4 true  false false true ,    -- node 15: 1001
    g 11 15 true  false false true ,   -- node 16: 1001
    g 14 16 false true  false false,   -- node 17: 0100
    g 17 6 true  false false true ,    -- node 18: 1001
    g 5 15 false true  true  false,    -- node 19: 0110
    g 18 5 true  false false true ,    -- node 20: 1001
    g 17 19 false true  false false,   -- node 21: 0100
    g 20 21 true  false false false ]  -- node 22: 1000

/-- `mod3_7_1_size16.ckt` from `alexanderskulikov/circuit_improvement`, gate by gate. -/
def c7_1 : List Gate :=
  [ g 0 1 true  false false true ,     -- node 7: 1001
    g 0 1 true  false false false,     -- node 8: 1000
    g 8 2 true  false false true ,     -- node 9: 1001
    g 7 9 true  false false true ,     -- node 10: 1001
    g 8 10 false true  false false,    -- node 11: 0100
    g 3 9 true  false false true ,     -- node 12: 1001
    g 12 11 false true  true  true ,   -- node 13: 0111
    g 13 4 false true  true  false,    -- node 14: 0110
    g 14 11 false true  true  false,   -- node 15: 0110
    g 15 3 false true  true  false,    -- node 16: 0110
    g 16 13 false false false true ,   -- node 17: 0001
    g 17 5 true  false false true ,    -- node 18: 1001
    g 14 18 true  false false true ,   -- node 19: 1001
    g 17 19 false true  false false,   -- node 20: 0100
    g 6 18 false true  true  false,    -- node 21: 0110
    g 20 21 false true  false false ]  -- node 22: 0100

/-- `mod3_7_2_size15.ckt` from `alexanderskulikov/circuit_improvement`, gate by gate. -/
def c7_2 : List Gate :=
  [ g 1 0 true  false false true ,     -- node 7: 1001
    g 7 2 false true  true  false,     -- node 8: 0110
    g 1 8 false true  true  false,     -- node 9: 0110
    g 9 7 false false false true ,     -- node 10: 0001
    g 10 3 true  false false true ,    -- node 11: 1001
    g 8 11 true  false false true ,    -- node 12: 1001
    g 10 12 false true  false false,   -- node 13: 0100
    g 4 11 true  false false true ,    -- node 14: 1001
    g 14 13 false true  true  true ,   -- node 15: 0111
    g 5 15 false true  true  false,    -- node 16: 0110
    g 16 13 false true  true  false,   -- node 17: 0110
    g 17 4 false true  true  false,    -- node 18: 0110
    g 18 15 false false false true ,   -- node 19: 0001
    g 6 16 true  false false true ,    -- node 20: 1001
    g 19 20 true  false false false ]  -- node 21: 1000

theorem c7_0_computes : ∀ y : List Bool, y.length = 7 → out y c7_0 = mod3 0 y :=
  computes_of_all 7 (mod3 0) c7_0 (by decide)

theorem c7_1_computes : ∀ y : List Bool, y.length = 7 → out y c7_1 = mod3 1 y :=
  computes_of_all 7 (mod3 1) c7_1 (by decide)

theorem c7_2_computes : ∀ y : List Bool, y.length = 7 → out y c7_2 = mod3 2 y :=
  computes_of_all 7 (mod3 2) c7_2 (by decide)

/-- **`size(MOD3^2_7) = 15`**, given `LB 6 (mod3 2) 13`: no circuit with fewer than
15 gates computes it, and `c7_2` has 15 gates and computes it. -/
theorem mod3_2_7_size_15 (h2 : LB 6 (mod3 2) 13) :
    LB 7 (mod3 2) 15 ∧
      ∃ gs : List Gate, gs.length = 15 ∧ ∀ y : List Bool, y.length = 7 → out y gs = mod3 2 y :=
  ⟨mod3_step 6 2 13 (by omega) (by omega) false h2, c7_2, rfl, c7_2_computes⟩

/-- **`15 ≤ size(MOD3^0_7) ≤ 16` and `15 ≤ size(MOD3^1_7) ≤ 16`**, given the two bounds at `n = 6`. -/
theorem mod3_01_7_size_15_or_16 (h1 : LB 6 (mod3 1) 13) (h2 : LB 6 (mod3 2) 13) :
    (LB 7 (mod3 0) 15 ∧
      ∃ gs : List Gate, gs.length = 16 ∧ ∀ y : List Bool, y.length = 7 → out y gs = mod3 0 y) ∧
    (LB 7 (mod3 1) 15 ∧
      ∃ gs : List Gate, gs.length = 16 ∧ ∀ y : List Bool, y.length = 7 → out y gs = mod3 1 y) :=
  ⟨⟨(mod3_7_lower h1 h2).1, c7_0, rfl, c7_0_computes⟩,
   ⟨(mod3_7_lower h1 h2).2.1, c7_1, rfl, c7_1_computes⟩⟩

/-! ### The step with nothing assumed: Schnorr's bound, and a case where the step is exact

These need no hypothesis. They show that the hypotheses of `mod3_step` can be met and that its
`+ 2` cannot be raised: from the trivial bound of 1 gate at `n = 2` the step gives 3 gates at
`n = 3`, and `MOD3^0_3` has a 3-gate circuit. -/

/-- Any circuit has at least one gate. -/
theorem lb_one (m : Nat) (f : List Bool → Bool) : LB m f 1 :=
  fun _ hne _ => List.length_pos_iff.mpr hne

/-- `2n − 3` gates for every `MOD3^r_n`, `n ≥ 2` (Schnorr's bound for this function), by iterating
the step from the trivial bound. -/
theorem mod3_schnorr : ∀ k r, r < 3 → LB (2 + k) (mod3 r) (2 * k + 1) := by
  intro k
  induction k with
  | zero => intro r _; exact lb_one _ _
  | succ k ih =>
    intro r hr
    have e : (r + 3 - false.toNat) % 3 = r := by show (r + 3 - 0) % 3 = r; omega
    have := mod3_step (2 + k) r (2 * k + 1) (by omega) hr false (by rw [e]; exact ih r hr)
    have e2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    have e3 : 2 + (k + 1) = 2 + k + 1 := by omega
    rw [e2, e3]; exact this

/-- `mod3_3_0_size3.ckt` from `alexanderskulikov/circuit_improvement`, gate by gate. -/
def c3_0 : List Gate :=
  [ g 1 2 true  false false true ,   -- node 3: 1001
    g 0 1 false true  true  false,   -- node 4: 0110
    g 3 4 false false true  false ]  -- node 5: 0010

/-- **`size(MOD3^0_3) = 3`**, with no hypothesis: the step is exact here. -/
theorem mod3_0_3_size_3 :
    LB 3 (mod3 0) 3 ∧
      ∃ gs : List Gate, gs.length = 3 ∧ ∀ y : List Bool, y.length = 3 → out y gs = mod3 0 y :=
  ⟨mod3_schnorr 1 0 (by omega), c3_0, rfl, computes_of_all 3 (mod3 0) c3_0 (by decide)⟩

end TwoGateStep
