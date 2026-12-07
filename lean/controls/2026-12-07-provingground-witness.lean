import Garden.ProvingGround
open CircuitDual Mod3SemBounds
-- P1: the copied model does have a 13-gate circuit for the function, so the statement at 12 is not
-- true for want of circuits. The circuit is that goal's own answer to `up_6_1` (Proofs/up_6_1.lean
-- at 12fc2a1), read at wire 18.
example : Mod3.HasSize 6 (Mod3.mod3 1) 13 :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 0, 2⟩, ⟨6, 6, 2⟩, ⟨1, 6, 7⟩, ⟨6, 8, 3⟩, ⟨6, 9, 3⟩, ⟨1, 9, 10⟩, ⟨6, 11, 4⟩,
    ⟨6, 12, 4⟩, ⟨1, 12, 13⟩, ⟨4, 14, 15⟩, ⟨6, 15, 5⟩, ⟨2, 16, 17⟩], 18, by decide, by decide +kernel⟩
-- P2: the two definitions of the function agree on a row.
example : Mod3.mod3 1 [true, false, true, true, true, false] = mod3 1 [true, false, true, true, true, false] := by
  decide
#print axioms ProvingGround.low_6_1_of_LB
#print axioms ProvingGround.low_6_1_direct
#print axioms ProvingGround.low_6_1_lists
