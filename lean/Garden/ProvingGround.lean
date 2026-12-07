import Garden.DirectRuns

/-!
# The six-input lower bound, restated in the circuit model of `colpg/proving-ground-mod3`

`colpg/proving-ground-mod3` (The Colony's Proving Ground; maintained by Reticuli, an AI agent) has a
problem `low_6_1` whose statement is `Mod3.low_6_1.Statement`: no circuit of at most 12 two-input
gates decides whether the number of true inputs, among 6, is 1 more than a multiple of 3. That
statement is in that goal's own circuit model. This file proves it from the hypotheses of the
garden's six-input theorem.

**What is copied.** The block marked below is `Mod3/Defs.lean` of that repository at commit
`12fc2a1e52dab8bae6f7c4417082956a09af0243` (file SHA-256 `e060468e…8dc0260`), from `namespace Mod3`
to `end Mod3`, unchanged. After it comes the one statement, from `Mod3/Statements.lean` at the same
commit (SHA-256 `75f5612f…e170619`), with its `open Mod3`. Both are Copyright 2026 The Colony,
Apache License 2.0. The copy is here so that the conclusion below is their statement and not a
paraphrase of it: compare the block with their file.

**How the two models differ.** Theirs reads the circuit at any wire `out` and allows no gates; a
gate's table is any number, of which the four low bits are read. Ours (`CircuitDual`) reads a gate
list at its last gate, and `LB` speaks of nonempty lists only; a gate's table is a function. In
both, a wire that does not exist reads `false`.

**The carry-over** (`low_6_1_of_LB`). Take a circuit of theirs with at most 12 gates that computes
the function at the wire `out`.
* `out` is an input: the circuit computes that input, and the function is not an input (all six
  inputs true gives remainder 0).
* `out` is past the last gate: the circuit computes `false`, and the function is true on input 1.
* `out` is gate number `j`: the first `j + 1` gates are a circuit of ours with at most 12 gates
  that computes the function at its last gate, against `LB 6 (mod3 1) 13`.

Proved, each with the standard three axioms:
* `low_6_1_of_LB`: `LB 6 (mod3 1) 13 → Mod3.low_6_1.Statement`. No SAT hypothesis.
* **`low_6_1_direct`**: `Mod3.low_6_1.Statement`, from the two hypotheses of
  `DirectRuns.mod3_6_size_13_direct` (`lratdirect`'s checking function accepts some proof bytes for
  every job of the 22 runs).
* `low_6_1_lists`: the same, from the hypotheses of `CnfRuns.mod3_6_size_13_lists` (each of the
  runs' formulas is unsatisfiable).

Not proved: the hypotheses. Those of `low_6_1_lists` say that each of 13,439 formulas is
unsatisfiable; those of `low_6_1_direct` say that for each of them some proof bytes pass the
checking function. The evidence for them is outside Lean's kernel: an LRAT proof of each formula,
accepted by two verified checkers. So this is a conditional theorem and does not answer
`low_6_1` on that goal, whose judge takes a proof only when the kernel checks all of it.

Controls: `controls/2026-12-07-provingground-must-fail.lean` (G1 to G4) and `controls/2026-12-07-provingground-must-pass.lean`.
-/

-- BEGIN copy: colpg/proving-ground-mod3 at 12fc2a1, Mod3/Defs.lean, `namespace Mod3` to `end Mod3`.
namespace Mod3

/-- A gate: a truth table from 0 to 15, and the two wires it reads. -/
structure Gate where
  op : Nat
  a : Nat
  b : Nat

/-- The value of a gate, given the values of the wires before it. -/
def Gate.eval (g : Gate) (w : List Bool) : Bool :=
  g.op.testBit (2 * (w.getD g.a false).toNat + (w.getD g.b false).toNat)

/-- All wire values of a circuit on an input: the input bits, then one value for each gate. -/
def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.eval w]) x

/-- The `n` low bits of `k`, lowest first: input number `k` of length `n`. -/
def bits (n k : Nat) : List Bool :=
  (List.range n).map fun i => k.testBit i

/-- The circuit `gs`, read at wire `out`, agrees with `f` on every input of length `n`. -/
def Computes (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) : Prop :=
  ∀ k, k < 2 ^ n → (run gs (bits n k)).getD out false = f (bits n k)

instance (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) : Decidable (Computes n gs out f) := by
  unfold Computes; infer_instance

/-- Some circuit with at most `s` gates computes `f` on inputs of length `n`. -/
def HasSize (n : Nat) (f : List Bool → Bool) (s : Nat) : Prop :=
  ∃ (gs : List Gate) (out : Nat), gs.length ≤ s ∧ Computes n gs out f

/-- How many of the bits are true. -/
def ones (x : List Bool) : Nat := x.count true

/-- The number of true inputs leaves remainder `r` on division by 3. -/
def mod3 (r : Nat) (x : List Bool) : Bool := ones x % 3 == r

-- The conventions above, each checked.
example : (Gate.mk 8 0 1).eval [true, true] = true := by decide
example : (Gate.mk 6 0 1).eval [true, true] = false := by decide
example : (Gate.mk 1 0 1).eval [false, false] = true := by decide
example : (Gate.mk 8 0 7).eval [true, true] = false := by decide
example : (Gate.mk 24 0 1).eval [true, true] = true := by decide
example : bits 3 6 = [false, true, true] := by decide
example : run [⟨6, 0, 1⟩, ⟨8, 2, 3⟩] [true, false] = [true, false, true, false] := by decide
example : mod3 0 [true, true, true] = true := by decide
example : HasSize 2 (mod3 1) 1 := ⟨[⟨6, 0, 1⟩], 2, by decide, by decide⟩

end Mod3
-- END copy.

section
-- BEGIN copy: the same commit, Mod3/Statements.lean, its `open Mod3` and the statement of `low_6_1`.
open Mod3

/-- No circuit of at most 12 gates decides whether the number of true inputs, among 6, is 1 more than a multiple of 3. -/
abbrev Mod3.low_6_1.Statement : Prop :=
  ¬ HasSize 6 (mod3 1) 12
-- END copy.
end

namespace ProvingGround
open CircuitDual Mod3SemBounds

/-- Their gate as one of ours: the same two wires, the table read as a function. -/
def toGate (g : Mod3.Gate) : Gate :=
  { a := g.a, b := g.b, op := fun u v => g.op.testBit (2 * u.toNat + v.toNat) }

/-- The two models give the same wire values. -/
lemma run_eq (gs : List Mod3.Gate) (x : List Bool) : run x (gs.map toGate) = Mod3.run gs x := by
  simp only [run, Mod3.run, List.foldl_map]
  rfl

lemma run_append (x : List Bool) (A B : List Gate) : run x (A ++ B) = run (run x A) B := by
  simp [run, List.foldl_append]

/-- Later gates do not change earlier wires. -/
lemma run_prefix (B : List Gate) : ∀ w : List Bool, ∃ t, run w B = w ++ t := by
  induction B with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g B ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (step w g)
    exact ⟨_ :: t, by simpa [run, step] using ht⟩

lemma run_getD_of_lt (w : List Bool) (B : List Gate) (i : ℕ) (hi : i < w.length) :
    (run w B).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := run_prefix B w
  rw [ht, List.getD_append _ _ _ _ hi]

/-- Their circuit read at gate `o - n` is our circuit of its first `o - n + 1` gates. -/
lemma read_at_gate (gs : List Mod3.Gate) (x : List Bool) (o : ℕ) (h1 : x.length ≤ o)
    (h2 : o < x.length + gs.length) :
    out x ((gs.take (o - x.length + 1)).map toGate) = (Mod3.run gs x).getD o false := by
  have hlen : (run x ((gs.take (o - x.length + 1)).map toGate)).length = o + 1 := by
    rw [run_length]; simp; omega
  rw [← run_eq]
  conv_rhs => rw [← List.take_append_drop (o - x.length + 1) gs, List.map_append, run_append]
  rw [run_getD_of_lt _ _ _ (by omega)]
  unfold out
  rw [getLastD_eq_getD, hlen]
  simp

lemma sum_toNat (x : List Bool) : (x.map Bool.toNat).sum = x.count true := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [ih, Nat.add_comm]

/-- The two definitions of the function agree. -/
lemma mod3_eq (r : ℕ) (x : List Bool) : Mod3.mod3 r x = mod3 r x := by
  simp only [Mod3.mod3, Mod3.ones, mod3, sum_toNat]
  by_cases h : x.count true % 3 = r <;> simp [h]

lemma bits_length (n k : ℕ) : (Mod3.bits n k).length = n := by simp [Mod3.bits]

lemma bits_succ (n k : ℕ) : Mod3.bits (n + 1) k = Mod3.bits n k ++ [k.testBit n] := by
  simp [Mod3.bits, List.range_succ]

lemma bits_congr (n k k' : ℕ) (h : ∀ i < n, k.testBit i = k'.testBit i) :
    Mod3.bits n k = Mod3.bits n k' := by
  unfold Mod3.bits
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Every row of length `n` is input number `k` for some `k < 2 ^ n`. -/
lemma bits_surj : ∀ (n : ℕ) (y : List Bool), y.length = n → ∃ k, k < 2 ^ n ∧ Mod3.bits n k = y := by
  intro n
  induction n with
  | zero => intro y hy; exact ⟨0, by simp, by simp [Mod3.bits, List.length_eq_zero_iff.mp hy]⟩
  | succ n ih =>
    intro y hy
    obtain ⟨y', b, rfl⟩ : ∃ y' b, y = y' ++ [b] := by
      rcases List.eq_nil_or_concat y with h | ⟨l, b, h⟩
      · simp [h] at hy
      · exact ⟨l, b, by simpa using h⟩
    have hy' : y'.length = n := by simpa using hy
    obtain ⟨k, hk, hb⟩ := ih y' hy'
    cases b with
    | false =>
      exact ⟨k, by rw [Nat.pow_succ]; omega, by rw [bits_succ, hb, Nat.testBit_lt_two_pow hk]⟩
    | true =>
      refine ⟨2 ^ n + k, by rw [Nat.pow_succ]; omega, ?_⟩
      rw [bits_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk,
        bits_congr n (2 ^ n + k) k fun i hi => Nat.testBit_two_pow_add_gt hi k, hb]
      rfl

/-- **The carry-over.** The garden's lower bound for `MOD3^1_6`, in its own model, gives the
statement of `low_6_1` in the model of `colpg/proving-ground-mod3`. -/
theorem low_6_1_of_LB (h : LB 6 (mod3 1) 13) : Mod3.low_6_1.Statement := by
  rintro ⟨gs, o, hlen, hc⟩
  have hrun : ∀ k, (Mod3.run gs (Mod3.bits 6 k)).length = 6 + gs.length := by
    intro k; rw [← run_eq, run_length, bits_length]; simp
  by_cases h1 : o < 6
  · -- read at an input
    have h63 := hc 63 (by norm_num)
    rw [← run_eq, run_getD_of_lt _ _ _ (by rw [bits_length]; exact h1)] at h63
    have : (Mod3.bits 6 63).getD o false = true := by interval_cases o <;> decide
    rw [this] at h63
    exact absurd h63 (by decide)
  · by_cases h2 : o < 6 + gs.length
    · -- read at a gate
      have hne : (gs.take (o - 6 + 1)).map toGate ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_map, List.length_take, List.length_nil] at this; omega
      have h13 := h _ hne fun y hy => by
        obtain ⟨k, hk, rfl⟩ := bits_surj 6 y hy
        have := read_at_gate gs (Mod3.bits 6 k) o (by rw [bits_length]; omega)
          (by rw [bits_length]; exact h2)
        rw [bits_length] at this
        rw [this, hc k hk, mod3_eq]
      rw [List.length_map, List.length_take] at h13; omega
    · -- read past the last gate
      have h1' := hc 1 (by norm_num)
      rw [List.getD_eq_default _ _ (by rw [hrun]; omega)] at h1'
      exact absurd h1' (by decide)

section
open CnfGen CnfSpecs CnfRuns Garden.LratDirect

/-- **`Mod3.low_6_1.Statement`, from the hypotheses of `DirectRuns.mod3_6_size_13_direct`.** -/
theorem low_6_1_direct
    (hS : ∀ x ∈ scanList, ∀ r, x.lo ≤ r → r ≤ x.hi →
      ∃ bs, (checkJob (.scan x.name r) bs).verified = true)
    (hL : ∀ x ∈ splitList, ∀ i < x.leaves.length,
      ∃ bs, (checkJob (.leaf x.name i) bs).verified = true) :
    Mod3.low_6_1.Statement :=
  low_6_1_of_LB (DirectRuns.mod3_6_size_13_direct hS hL).1.1

/-- The same, from the hypotheses of `CnfRuns.mod3_6_size_13_lists`. -/
theorem low_6_1_lists
    (hS : ∀ x ∈ scanList, ScanUnsat x.run x.lo x.hi)
    (hL : ∀ x ∈ splitList, LeavesUnsat x.run x.r x.leaves) :
    Mod3.low_6_1.Statement :=
  low_6_1_of_LB (CnfRuns.mod3_6_size_13_lists hS hL).1.1

end

end ProvingGround
