import Garden.ProvingGround
open CircuitDual Mod3SemBounds ProvingGround
-- Each theorem must be rejected.
-- G1: one gate more. By P1 of the witness file the conclusion is false, so the proof must not go through.
theorem G1_one_gate_more (h : LB 6 (mod3 1) 13) : ¬ Mod3.HasSize 6 (Mod3.mod3 1) 13 := low_6_1_of_LB h
-- G2: a lower bound one weaker does not give the statement by this proof.
theorem G2_bound_one_weaker (h : LB 6 (mod3 1) 12) : Mod3.low_6_1.Statement := low_6_1_of_LB h
-- G3: the other remainder is another problem (`low_6_2`).
theorem G3_other_remainder (h : LB 6 (mod3 2) 13) : Mod3.low_6_1.Statement := low_6_1_of_LB h
-- G4: the read-at-a-gate lemma with the prefix one gate short.
theorem G4_prefix_one_short (gs : List Mod3.Gate) (x : List Bool) (o : ℕ) (h1 : x.length ≤ o) (h2 : o < x.length + gs.length) :
    out x ((gs.take (o - x.length)).map toGate) = (Mod3.run gs x).getD o false :=
  read_at_gate gs x o h1 h2
