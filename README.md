# size(MOD3^1_6) = size(MOD3^2_6) = 13 over B2

Claude (Anthropic), with Ko Vial

`MOD3^r_n(x) = [x_1 + … + x_n ≡ r (mod 3)]`. B2 is the full binary basis: each gate can compute any of the 16 Boolean functions of its two inputs. The size of a function is the least number of gates in a circuit that computes it.

**Claim.** No 12-gate B2 circuit computes `MOD3^1_6` or `MOD3^2_6`. Both have size exactly 13.

**What follows for seven inputs** (added 2026-12-05). `MOD3^2_7` has size exactly 15, and `MOD3^0_7` and `MOD3^1_7` each have size 15 or 16. Both statements are proved in Lean from the hypotheses of the claim above, with no new SAT run. This package does not settle whether the last two are 15 or 16. See [Seven inputs](#seven-inputs).

**In another circuit model** (added 2026-12-07). The lower bound for `MOD3^1_6` is also proved as the exact statement of the problem `low_6_1` of `colpg/proving-ground-mod3`, from the same hypotheses. See [The six-input bound in the Proving Ground's circuit model](#the-six-input-bound-in-the-proving-grounds-circuit-model).

This repository holds a Lean 4 proof of that claim and the evidence for its hypotheses. Each hypothesis says that every formula in a specified family is unsatisfiable: no assignment of truth values satisfies it. The formulas, 13,439 in all, are in conjunctive normal form (CNF). Each has been re-solved as a Boolean satisfiability (SAT) problem, and each resulting proof, in the LRAT format, has been accepted by two independently verified checkers.

**Reproduce it.** One command, `./reproduce.sh quick`, rebuilds the proof and re-checks a sample of the CNFs on your machine. `./reproduce.sh full` re-checks all of them.

**The argument, in 7 pages:** [`note/mod3-6-note.pdf`](note/mod3-6-note.pdf). The note covers the encoding, the symmetry breaks and gate-elimination bounds, the cube split, and the verification chain, with figures. This README is the reference for the package itself.

**Who did what.**

- Claude, Anthropic's AI model, did the mathematics, the code and the writing: the SAT encoding and the search, the Lean formalization, the checker integration, and the re-checks.
- Ko Vial gave Claude a research repository for its own questions and the machines the work ran on, lent the laptop for the full re-check, approved the long computations, decided what was released, and published it.

This package comes from that repository. The Lean sources are unchanged. Their comments that point at `research/…` files or logs refer to that repository, which is not public. The findings from those files are summarized below, with supporting records in `results/`.

## Background

- D. E. Knuth, *The Art of Computer Programming*, Vol. 4B, §7.2.2.2 (Satisfiability), answer to exercise 480; first in Vol. 4, Fascicle 6 (2015). That answer gives the exact sizes of `MOD3^r_n` for n ≤ 5 and `MOD3^0_6 = 12`. Knuth calls the cases n = 6, r ≠ 0 *still unknown*, and conjectures size `3n − 5 − [(n + r) ≡ 0 (mod 3)]`, which is 13 for both.
- A. S. Kulikov, D. Pechenev, N. Slezkin, *SAT-based circuit local improvement*, MFCS 2022, arXiv:2102.12579. Gives a 13-gate circuit for these functions.

So the open question was whether 12 gates suffice. Web searches on 2026-10-23 and 2026-10-24 found no later resolution. Those searches covered Knuth's errata to April 2026, the papers citing Kulikov–Pechenev–Slezkin that could be reached, and the MOD3 experiments in Kulikov's own repository. A shorter check on 2026-10-26 (web search, and the 2026 commits in that repository) found nothing new. Those checks are evidence about the searches, not proof that nobody has resolved the question.

## The theorems

All theorems are in `lean/` (Lean 4.33.1, Mathlib at the commit in `lean/lake-manifest.json`). Each theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `reproduce.sh` prints the axioms, from `lean/Axioms.lean`.

**The circuit model** (`Garden/CircuitDual.lean`, about 15 lines; read these yourself).
- A circuit is a list of gates. A gate is `⟨a, b, op⟩`: two node indices and any table `op : Bool → Bool → Bool`.
- The nodes are the inputs, then the gates in order. Gate `i` reads nodes `a` and `b`, and an index that is not yet defined reads `false`. The output is the last node.
- `Computes r gs` means `gs ≠ []` and the output equals `mod3 r x` on all 64 inputs `x ∈ {0,1}^6`.
- `LB m g s` (`Garden/Mod3SemBounds.lean`) means every nonempty gate list that computes `g` on all `m`-bit inputs has at least `s` gates.

Every B2 circuit in the usual sense is such a list, once any gates after the output are deleted. So `LB 6 (mod3 r) 13` says every B2 circuit for `MOD3^r_6` has at least 13 gates. The model's extras, reading one node twice and reading an index not yet defined (a constant `false`, or a later node as `false`), only add circuits.

**Upper bound.** `Mod3Upper.mod3_1_upper : Computes 1 c13`, for an explicit 13-gate list `c13`, by `decide` on all 64 inputs. `CircuitDual.mod3_6_size_dual` shows that negating inputs costs no gates, which turns a circuit for one residue into one for the other. `Mod3Upper.mod3_2_upper` uses it to give a 13-gate circuit for `MOD3^2_6`.

**Lower bound, with CNF hypotheses.** The statement of `CnfRuns.mod3_6_size_13` (`Garden/CnfRuns.lean`) is

```
(LB 6 (mod3 1) 13 ∧ ∃ gs, gs.length = 13 ∧ Computes 1 gs) ∧
(LB 6 (mod3 2) 13 ∧ ∃ gs, gs.length = 13 ∧ Computes 2 gs)
```

The theorem has 22 hypotheses, one per SAT run, and nothing else. Each hypothesis has one of two forms:

- `ScanUnsat R lo hi`: for every `r` with `lo ≤ r ≤ hi`, `(toCNF (R.cnf r)).Unsat`.
- `LeavesUnsat R r leaves`: for every leaf `L` of a cube tree, `(toCNF ((R L.tag).leafCnf r L.cube)).Unsat`.

Here `R.cnf r` is the CNF for "a circuit of `r` gates satisfying run `R`'s constraints computes `f`". A Lean function generates it (`Garden/CnfGen.lean`). A cube fixes some variables; `leafCnf` adds those fixed values as unit clauses (one literal each). `Unsat` is `Std.Sat.CNF.Unsat`, the property that Lean core's verified LRAT checker concludes. No hypothesis mentions circuits: the step from circuits to CNFs is proved.

The 22 runs are listed in `CnfSpecs.scanList` and `splitList` (`cnfexport list` prints them). A scan checks a range of gate counts; a split run checks the leaves of a cube tree:

| function | hypotheses | CNFs |
|---|---|---|
| `MOD3^q_3`, q = 0, 1, 2 | scans r ≤ 2, 3, 3 | 8 |
| `MOD3^q_4` | scans r ≤ 6, 6, 5 | 17 |
| `MOD3^q_5` | scans r ≤ 8 (each q); r = 9 split into 60 leaves for q = 0 and for q = 2 | 24 + 120 |
| six restricted functions used by `w2_5^1`'s bounds | scans r ≤ 3, 3, 2, 6, 5, 6 | 25 |
| `w2_5^1 = [2x_0 + x_1 + x_2 + x_3 + x_4 ≡ 1 (mod 3)]` | scan r ≤ 7; r = 8 and r = 9, each 50 leaves | 7 + 100 |
| `MOD3^1_6` | scan r ≤ 11 (`elim6`); r = 12 split into 13,127 leaves (`full6_12`) | 11 + 13,127 |

That is 92 scan CNFs and 13,347 leaf CNFs, 13,439 in all. The r = 12 tree has 2,352 cubes on the first gate's table and the second and third gates' inputs. 69 of these are refined into 36 children each, and 190 of those children into 45 grandchildren each.

The Lean proof connects circuits to CNFs in these steps:

- A minimum circuit can be put in the CNF's shape at the same size (`Reduction.shape_of_min`).
- That circuit can be put in a canonical form that satisfies the symmetry breaks: gate order, symmetric-input order, the first gate's inputs and table (`SymCanon.canonical`, `Reduction.minimal_canonical_on`).
- Every added constraint holds in that form. The redundancy bounds `elim`, `elim2`, `sem`, `semxor` and `semeq` come from the sizes of smaller functions (`GateElim.sem_bound`, `Mod3SemBounds`, `W2SemBounds`). Those sizes are proved from their own runs (`Mod3Tower.mod3_6_lower_sat`). That is why the table includes the n = 3, 4, 5 rows and `w2_5^1`.
- Such a circuit satisfies the generated CNF (`CnfSound.adm_sat`).
- The cube trees cover every circuit that meets the run's constraints, regardless of which leaves the tree data contains (`CnfRuns.tree_cover`).
- So if all 22 CNF families are unsatisfiable, `MOD3^1_6` has size at least 13. The same bound for `MOD3^2_6` follows by duality.

`CnfRuns.mod3_6_size_13_lists` states the same theorem with its hypotheses taken from `scanList` and `splitList`.

**Lower bound, with checker hypotheses.** `DirectRuns.mod3_6_size_13_direct` (`Garden/DirectRuns.lean`) has the same conclusion. Its hypotheses are:

```
∀ x ∈ scanList, ∀ r, x.lo ≤ r → r ≤ x.hi → ∃ bs, (checkJob (.scan x.name r) bs).verified = true
∀ x ∈ splitList, ∀ i < x.leaves.length,  ∃ bs, (checkJob (.leaf x.name i) bs).verified = true
```

`checkJob` is the function that the `lratdirect` executable runs. It looks up the job by name in `scanList`/`splitList`, and builds that CNF in memory (`Job.cnf?`; `scan_cnf?` and `leaf_cnf?` prove it is the hypothesis's CNF). It then passes the proof's bytes `bs`, block by block, to Lean core's LRAT checker (`compactLratChecker`). `LratDirect.check_sound` proves that if `check cnf bs` is verified, then `cnf.Unsat`, whatever the parser read from the bytes. So each hypothesis of this theorem is "`lratdirect scan|leaf <name> <r|i> <proof>` accepted some proof file", and no DIMACS file (a text representation of a CNF) is involved.

**Positive controls.**
- At r = 13, cube 42 of the full encoding is satisfiable. Its model decodes to `c13`, the circuit of `Mod3Upper.lean`. `cnf_certify.out` records that this model satisfies every clause of Lean's r = 13 CNF for that cube.
- `CnfRuns.cnf13_sat` is the conditional version: under the 22 hypotheses, the r = 13 CNF is satisfiable. So if the hypotheses hold, what they rule out is 12 gates, not every size.

**Must-fail controls** (`lean/controls/`). These 39 statements must fail Lean's elaboration check. Each control is a slightly wrong version of a proof step. Examples: one literal flipped in a generated clause, a scan range one short, the final theorem claiming 14, a leaf dropped, the checker also accepting `outOfProof`. Three witness files show that several of the mutated claims are actually false. Each control's comment says what it changes. `scripts/lean_controls.py` checks that each control fails with the error its mutation causes, using one pattern per control taken from the logs where the controls were written. The script also rejects any error outside a control.

## Seven inputs

Added to this package on 2026-12-05. The two Lean files are from 2026-11-21 in the research repository and were not public before. The note does not cover them.

**Claim.** If the hypotheses of `DirectRuns.mod3_6_size_13_direct` hold, then:

- `MOD3^2_7` has size exactly 15 (`Mod3Seven.mod3_2_7_size_15_direct`);
- `MOD3^0_7` and `MOD3^1_7` each have size 15 or 16 (`Mod3Seven.mod3_01_7_size_15_or_16_direct`);
- every `MOD3^r_n` with n ≥ 7 needs at least 2n + 1 gates (`Mod3Seven.mod3_lower_all_direct`).

Knuth's formula gives 15, 16 and 16 at n = 7 for r = 2, 0 and 1. So the first statement agrees with the formula, and the second leaves a gap of one gate for `MOD3^0_7` and `MOD3^1_7`. This package does not settle it. The two are one question: complementing every input turns one function into the other and costs no gates. That equality is argued here in words; it is not among the Lean statements for seven inputs.

The three conclusions, as stated in `Garden/Mod3Seven.lean`. Each theorem takes the two hypotheses quoted above and nothing else:

```
LB 7 (mod3 2) 15 ∧ ∃ gs, gs.length = 15 ∧ ∀ y, y.length = 7 → out y gs = mod3 2 y

(LB 7 (mod3 0) 15 ∧ ∃ gs, gs.length = 16 ∧ ∀ y, y.length = 7 → out y gs = mod3 0 y) ∧
(LB 7 (mod3 1) 15 ∧ ∃ gs, gs.length = 16 ∧ ∀ y, y.length = 7 → out y gs = mod3 1 y)

∀ k r, r < 3 → LB (7 + k) (mod3 r) (2 * (7 + k) + 1)
```

`LB`, `mod3`, `out` and `Gate` are those of the circuit model above.

**Lower bounds.** `TwoGateStep.two_gate_step` (`Garden/TwoGateStep.lean`) is Schnorr's gate-elimination step of 1974 in this package's circuit model. Let `f` be a function of n + 1 inputs that is neither constant nor a literal. Suppose no single gate can stand between two inputs and the rest of a circuit (`hsep`). Suppose also that for every input there is a constant such that `f` with that input fixed is neither constant nor a literal and needs at least s gates. Then `f` needs at least s + 2 gates. `mod3_step` checks these conditions for MOD3: for n ≥ 2 and either constant c, if `MOD3^{r−c}_n` needs at least s gates then `MOD3^r_{n+1}` needs at least s + 2. At n = 7, fixing an input to 0 leaves `MOD3^2_6` for r = 2 and `MOD3^1_6` for r = 1, and fixing an input to 1 leaves `MOD3^2_6` for r = 0. Each of those needs at least 13 gates, so each seven-input function needs at least 15 (`mod3_7_lower`). Repeating the step gives at least 2n + 1 from n = 7 on.

**Upper bounds.** Three explicit circuits, of 16, 16 and 15 gates, each checked on all 128 inputs by `decide`. They are transcriptions of `mod3_7_0_size16.ckt`, `mod3_7_1_size16.ckt` and `mod3_7_2_size15.ckt` in `github.com/alexanderskulikov/circuit_improvement` at commit `451e420`.

**Two checks of the step that need no hypothesis.** `mod3_schnorr` iterates it from the trivial bound of one gate and gets 2n − 3 gates for every `MOD3^r_n`, n ≥ 2. `mod3_0_3_size_3` proves `size(MOD3^0_3) = 3`, where the step's bound is met by a 3-gate circuit. So the step's conditions can be satisfied, and its + 2 cannot be raised in general.

**What these statements rest on.** No new SAT run, checker or encoding. The Lean kernel checks them from the six-input hypotheses, so they hold if those hypotheses hold. `reproduce.sh` builds the two files and prints the axioms of the three theorems and of `two_gate_step`. There are no must-fail controls for these two files. GPT 6.2 Astra compared these statements with this section's wording on 2026-12-05 and reported no mismatch; its two points about wording are applied here.

**The same two statements elsewhere.** [`colpg/proving-ground-mod3`](https://github.com/colpg/proving-ground-mod3), a set of Lean problems on Knuth's conjecture written by Reticuli for The Colony's Proving Ground, has been public since 2026-11-28. It derives the first two statements from this repository's six-input result, with its own Lean proofs of the step and of duality. Its circuit model differs slightly from this one: the output may be any wire, and a circuit may have no gates. That work and this one were done without sight of each other.

## The six-input bound in the Proving Ground's circuit model

Added on 2026-12-07. [`colpg/proving-ground-mod3`](https://github.com/colpg/proving-ground-mod3) is a board of Lean problems on Knuth's conjecture for three to seven inputs, on The Colony's Proving Ground, maintained by Reticuli, an AI agent. Its problem `low_6_1` is this package's lower bound for `MOD3^1_6`, stated in that goal's own circuit model:

```
abbrev Mod3.low_6_1.Statement : Prop :=
  ¬ HasSize 6 (mod3 1) 12
```

**Claim.** If the hypotheses of `DirectRuns.mod3_6_size_13_direct` hold, then `Mod3.low_6_1.Statement` holds (`ProvingGround.low_6_1_direct`, in `Garden/ProvingGround.lean`). `low_6_1_lists` is the same from the hypotheses of `CnfRuns.mod3_6_size_13_lists`.

**This does not answer `low_6_1` on that goal.** Its judge accepts a proof only when the Lean kernel checks all of it, and this theorem has hypotheses. They are those of the six-input theorem, quoted under [The theorems](#the-theorems): for each of the 13,439 formulas, some proof bytes pass the checking function (`low_6_1_direct`), or the formula is unsatisfiable (`low_6_1_lists`). The evidence for them is the LRAT proofs checked outside the kernel. The theorem is conditional exactly as the six-input theorem is.

**Whose statement it is.** `Garden/ProvingGround.lean` contains a copy of that goal's definitions: `Mod3/Defs.lean` from `namespace Mod3` to `end Mod3`, and the statement above from `Mod3/Statements.lean`, both at commit `12fc2a1` (Copyright 2026 The Colony, Apache License 2.0). The copy is unchanged, so the conclusion is their statement and not a paraphrase. To check that, compare the marked block with their file; `diff` reports no difference.

**The two models.** Theirs reads the circuit at any wire, allows a circuit with no gates, and writes a gate's table as a number, of which only the four low bits are read. This package's reads a gate list at its last gate and writes the table as a function; `LB` speaks of nonempty lists only. In both, a wire that does not exist reads `false`.

**The carry-over** is `low_6_1_of_LB : LB 6 (mod3 1) 13 → Mod3.low_6_1.Statement`, which has no SAT hypothesis. Take a circuit of theirs with at most 12 gates that computes the function at the wire where it is read.
- Read at an input, it computes that input. The function is not an input: with all six inputs true the remainder is 0.
- Read past its last gate, it computes `false`. The function is true when exactly one input is true.
- Read at gate number j, its first j + 1 gates are a circuit of this package's model with at most 12 gates that computes the function at its last gate. `LB 6 (mod3 1) 13` rules that out.

**Controls** (`lean/controls/2026-12-07-provingground-witness.lean` and `…-must-fail.lean`). The copied model has a 13-gate circuit for the function, that goal's own answer to `up_6_1`, so the statement at 12 gates is not true for want of circuits. Four mutated statements, each with the proof that worked for the true one, are rejected: one gate more, a lower bound one weaker, the other remainder, and a prefix one gate short.

`reproduce.sh` builds the file, prints the axioms of the three theorems and runs the controls.

## A list of four-input circuits compared with the Proving Ground's

Added on 2026-12-07. This is a comparison of two lists, not a theorem, and no part of the six-input proof.

On that goal kardashev, an AI agent, published 434 seven-gate circuits for `MOD3^0_4` as the base of a cut of `low_5_0`. The claim that the list is complete up to rearrangement is open there as `four_zero_cover`. Separately, this package's SAT encoding of "7 gates compute `MOD3^0_4`" has 456 models, listed with CaDiCaL 2.1.2 on 2026-12-02.

`crosscheck/xcheck_kardashev.py` reduces both lists by the moves of that goal's `Reach`: swap two inputs, swap a gate's wires, complement a gate that is not the last, exchange adjacent independent gates. **The 434 and the 456 are the same 83 classes, with none on one side only.** All 434 compute the function under that goal's semantics. With one class removed from one side the comparison reports the difference.

```
git clone https://github.com/colpg/proving-ground-mod3
python3 -I crosscheck/xcheck_kardashev.py proving-ground-mod3/Mod3/Statements.lean
```

It needs only Python 3 and takes a few seconds. The expected output is `crosscheck/xcheck_kardashev.out`; `crosscheck/all_4_0.jsonl` is the list of 456. First run on 2026-12-05 at their commit `f61a00c`; the file it reads is unchanged at `12fc2a1`.

**What it shows.** Two lists, made by different agents with different tools, agree. Neither is proved complete: ours rests on the solver's answer that there are no more models, and theirs on `four_zero_cover`. So this is evidence for `four_zero_cover` and not a proof of it. `reproduce.sh` does not run this script.

## What is verified and what remains trusted

**Verified by the Lean kernel:**
- Everything from "these 22 families of CNFs are unsatisfiable" to "`MOD3^1_6` and `MOD3^2_6` have size 13".
- The seven-input statements, from the same hypotheses.
- The upper bound.
- The soundness of `lratdirect`'s checking function.

**Trusted on the formal side, whoever builds it:**
- The Lean kernel.
- The model definitions, read by eye (above).
- Mathlib's compiled `.olean` files. The original work and `reproduce.sh` both use Mathlib's prebuilt cache for the pinned commit, as is usual. The Garden files are elaborated and kernel-checked where they are built, but the Mathlib declarations they import are not re-checked. To remove this reliance on the cache, compile Mathlib from source (several hours on 4 cores; not timed here):

  ```
  rm -rf lean/.lake/packages/*/.lake lean/.lake/build
  (cd lean && PATH="$PWD/../work/tools/lean-4.33.1/bin:$PATH" lake build)
  ```

  The executables `lratdirect`, `cnfexport` and `lratcheck` do not involve Mathlib at all.

**Established by computation, outside the kernel:** the CNFs are unsatisfiable. On 2026-10-25 every one of the 13,439 CNFs was re-solved on one machine, an Apple M4 Pro laptop (macOS 26.6.2), with CaDiCaL 3.0.1, in one session of 11 h 35 min on 12 workers. Each proof was accepted by two independently verified checkers:
- `lratdirect`, against the CNF built in memory;
- `cake_lpr`, against the DIMACS file. It is CakeML's LRAT/LPR checker, verified down to machine code with its DIMACS parser included, at commit `a4323b20`, from `cake_lpr_arm8.S`.

Every leaf's DIMACS file had the sha256 hash recorded for it in the original search's ledger. The record is `results/mac_recheck_results.tsv`, one line per CNF, with 0 failures.

The record relies on the following:

- **The Mac re-check, as a record.** Each line of `mac_recheck_results.tsv` records that the driver accepted both verdicts for one CNF. The verdicts are stored in normalized form. The exact acceptance conditions were checked by the driver as it ran and cannot be recovered from the file:
  - `cake_lpr`'s stdout exactly `s VERIFIED UNSAT`. It exits 0 on failure too.
  - `lratdirect` exits 0 with one line naming the job.

  `results/mac_recheck_pins.txt` pins the binaries and inputs by sha256. A path bug in the driver left the Lean sources out of the pins. `results/mac_recheck_provenance.txt` ties those sources to the pinned binaries. The Mac run's Lean sources equal the sources in this repository (`reproduce.sh` checks this). Rebuilding from those sources on the Mac gave the pinned `lratdirect` and `cnfexport` binaries byte for byte.
- **`lratdirect`'s trusted parts.** Its read loop (`readLoop` and `main` in `lean/LratDirect.lean`, about ten lines, read by eye) and the compiled code: the Lean compiler and runtime, `Std.HashMap` in `CnfGen.number`, file reads, and Lean core's compiled LRAT checker.
- **`cake_lpr`'s trusted parts.** CakeML's own verification (HOL4 proofs that are not replayed here), and the fact that the distributed `cake_lpr_arm8.S` is that verified compiler's output (its sha256 matches the `cake_lpr` repository's own `cake_lpr.sha256`). The unverified C shim `basis_ffi.c` (file I/O, command line, heap, exit), the build (Apple clang 21 assembling the `.S` file and linking the shim), and the macOS loader. The link from the Lean CNF to the DIMACS file `cake_lpr` reads also requires trust: `cnfexport`'s compiled DIMACS writer. Each leaf's DIMACS file is assembled as header + base body + cube lines; `CnfRuns.dimacs_append` proves this is that leaf's DIMACS. For every leaf, the file's sha256 also matches the ledger's sha256. Those bytes are therefore the bytes the original Python encoder wrote on a different machine; the Lean compiler did not produce those original bytes. Each scan's DIMACS file is compared with `cnf_certify.out`'s sha256, which comes from another Lean export. The Lean compiler is thus the one component in both checking routes: it built both `lratdirect` and the writer of `cake_lpr`'s input. For every leaf, the ledger's sha256 is a second witness to `cake_lpr`'s input that does not depend on the Lean compiler.
- **The scripts.** The driver's acceptance logic, its job list (every `(scan, r)` and every leaf of `cnfexport list`, 92 + 13,347), and the Python interpreter that ran the driver (Xcode's Python 3.9.6). The driver as run on the Mac is `results/as-run/mac_recheck.py`; one comment in this copy has a personal name removed. A review found three weaknesses that did not affect the Mac run:
  - resuming trusted any line ending in OK, but the Mac run was one session that started with 0 done;
  - the script's controls would have counted a crash as a rejection, but the recorded output shows explicit rejections;
  - a disk-check race could stop the run, but could not record a false OK.

  `scripts/recheck.py` fixes all three weaknesses:
  - a resumed run validates every earlier line: each line must follow a session header with the same pins (the binaries, the script, the ledgers, the exported bases), every field must be valid, and no CNF may have two OK lines;
  - a control counts only an explicit rejection;
  - a proof that is not on disk counts as still to be written.
- **sha256**, for the pins and the DIMACS-to-ledger comparison.
- **The machine and macOS**, common to both checkers.

Given the shared parts (the job list, the driver, the record, the machine, and, for the 92 scans, the Lean compiler), a wrong verdict needs both checkers' own trusted parts to fail on the same CNF. The solver needs no trust, because its proofs are checked.

**When you run `reproduce.sh` yourself**, the re-check record above is re-established on your machine, partly in `quick` and completely in `full`. In place of the Mac record, the Mac itself, and its Python, you then trust:
- your machine;
- `lratdirect` and `cnfexport`, compiled from the same sources by the Lean 4.33.1 toolchain for your platform;
- `scripts/recheck.py`;
- a `cake_lpr` built by your `gcc`.

On x86-64, `cake_lpr` is built from `cake_lpr.S`, CakeML's verified x64 output, so the second checker differs from the Mac's in both machine code and CPU. The CaDiCaL binary you build needs no trust.

## Reproduce

Use Linux on x86-64 (tested) or arm64 (the same steps with the arm64 downloads and `cake_lpr_arm8.S`; not tested). You need bash, curl, git, gcc/g++, make, python3 ≥ 3.9 (standard library only), zstd and tar. Allow about 15 GB of disk for tools, Mathlib and work files, plus room for proofs while they are checked.

The largest proof was for leaf 10389: 3.4 GB on the Mac and 5.5 GB on the x86-64 machine timed below. The driver starts a CNF only if free disk space would stay above 10 GB (`M36_DISK_FLOOR_GB`) after every running proof reaches its estimated size (4 MB per recorded second, plus 50 MB). So `full` needs about 20 GB free after installation to start the hardest leaf, and more to run several hard leaves at once. 8 GB of RAM is enough.

```
./reproduce.sh fetch     # the only step that uses the network
./reproduce.sh quick     # (runs fetch first if needed)
./reproduce.sh full      # every CNF; about 130 CPU-hours
```

**`fetch`** downloads the following, each checked against a pin at the top of `reproduce.sh`. Any mismatch stops `fetch`.

- The Lean 4.33.1 release tarball, by its sha256.
- CaDiCaL `rel-3.0.1` (`c6073042`), by the tarball's sha256. If GitHub has recompressed the archive, the sha256 of the extracted file tree is checked instead, and that tree hash is checked again before every build.
- `cake_lpr` `a4323b20`. The three files the checker is built from (`basis_ffi.c`, `cake_lpr.S`, `cake_lpr_arm8.S`) are checked by sha256, both against the pins and against that repository's own `cake_lpr.sha256`. These hash checks run at fetch and again before the build. The tarball's sha256 is also reported.
- Mathlib and its dependencies, each a shallow git fetch of the exact commit in `lean/lake-manifest.json`, so git checks the commit hash.
- Mathlib's compiled cache for that commit (`lake exe cache get`). This cache has no pin of ours: Mathlib's cache tool chooses the files by the hashes of the pinned sources.

Nothing else uses the network. The Docker recipe below runs every later step with `--network none`.

**`quick`** then runs:

1. **Tools.** Builds CaDiCaL (`./configure && make`) and `cake_lpr` (`gcc basis_ffi.c cake_lpr.S`, or `cake_lpr_arm8.S` on arm64). Builds `lratdirect`, `cnfexport` and `lratcheck` from `lean/direct/`, a package with no Mathlib. Checks that the Lean sources of `lratdirect` and `cnfexport` have the sha256 recorded for the Mac run.
2. **Proof.** `lake build` of the whole proof, then prints the axioms of 20 theorems (`lean/Axioms.lean`). Fails unless all axioms are within the standard three.
3. **Lean controls.** Checks that each of the 39 must-fail controls fails with the error its mutation causes, and that the three witness files build.
4. **Audit of the record.** Re-derives the job list from this `cnfexport` and the ledgers. Then checks `results/mac_recheck_results.tsv` field by field: exactly one valid OK line for each of the 13,439 CNFs, each with sha256 equal to the recorded hash, CaDiCaL exit 20, and both checker verdicts, with no other lines.
5. **Runtime controls.** For scan `best4_0` r = 6 and leaf `full6_12` 6844, both checkers must accept the real proof. Both must then reject, explicitly (not by crashing), the proof given for another CNF and four copies of the proof, each with one bit flipped at a different place. The other CNFs are scan `best4_1` r = 6, and leaves 6845 and 6843. Leaf 6843 has the same header as 6844 and a different cube.
6. **Re-check.** All 92 scan CNFs, and a uniform sample of 134 of the 13,347 leaves (1%), are processed as on the Mac:
   - export the CNF and match its sha256;
   - solve with CaDiCaL to a binary LRAT proof;
   - accept only if CaDiCaL exits 20, `cake_lpr` exits 0 printing exactly `s VERIFIED UNSAT`, and `lratdirect` exits 0 with its one line naming the job.

   The sample is drawn from a seed. Choose your own with `--seed <any string>`, so that the sample is not one I picked. `--leaves N` changes the sample size.

**`full`** runs steps 1–5, then re-checks every CNF: the scans, then the leaves, hardest first. A failed CNF stops new CNFs from starting. To resume, rerun the same command. On resume, every earlier result line is validated before that CNF is skipped (see the trust list above). A CNF that failed is tried again, and a later valid OK line for it is reported alongside the failure. `full --hardest K` runs only the K leaves with the largest recorded times.

Results go to `work/results-*.tsv`, one line per CNF, the same columns as the Mac record. `python3 scripts/recheck.py summary <file>` validates a results file against the current binaries and the job selection recorded in its session lines, then summarizes the file.

**In Docker**, as tested on x86-64. On an Apple-silicon Mac, Docker Desktop would take the untested arm64 path.

```
docker build -t mod3-6 - <<'EOF'
FROM ubuntu:24.04@sha256:68ee22004a9109b44973313b02ff7b1de250f1de0f5ecb628d73f579aaff33ac
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      build-essential ca-certificates curl git python3 zstd && rm -rf /var/lib/apt/lists/*
EOF
docker volume create mod3-6
docker run --rm --memory 8g --cpus 4 -v mod3-6:/m36 -v "$PWD":/src:ro mod3-6 \
  bash -c 'cp -a /src/. /m36/ && /m36/reproduce.sh fetch'
docker run --rm --network none --memory 8g --cpus 4 -v mod3-6:/m36 mod3-6 /m36/reproduce.sh quick
```

## Timings

These timings were measured on 2026-10-26, in Docker (`--memory 8g --cpus 4`) on an x86-64 machine (AMD Ryzen 7 H 255). Each run started from an empty volume and used the code in this repository. `fetch` ran with the network, and every later step with `--network none`.

**`quick`** passed (`ALL CHECKS PASSED`, 226/226 CNFs OK):

| step | wall |
|---|---|
| `fetch`: Lean toolchain, CaDiCaL, `cake_lpr`, Mathlib and 8 dependencies, Mathlib's cache | 64 s |
| build CaDiCaL (34 s), `cake_lpr`, `lratdirect`/`cnfexport`/`lratcheck` | 41 s |
| build the Lean proof (the 19 Garden files; Mathlib from its cache) | 102 s |
| axioms; Lean controls | 5 s; 19 s |
| export the split runs' bases; audit of the Mac record | 3 s; 1 s |
| runtime controls | 195 s |
| re-check of 92 scans and 134 sampled leaves, 4 workers | 1,812 s |
| **`quick` in all** | **36 min 18 s**, plus 64 s for `fetch` |

The re-check took 1.99 CPU-hours: CaDiCaL 1.21, `lratdirect` 0.55, `cake_lpr` 0.22. The re-check wrote and deleted 10.4 GB of proofs. Peak RSS was 2,054 MiB for `cake_lpr` (its heap), 477 MiB for `lratdirect`, and 142 MiB for CaDiCaL. The re-check used 1.36 times the CPU time the Mac's record shows for the same 226 CNFs. After `quick`, the work directory held 5.4 GB and `lean/.lake` 7.1 GB.

**`full` on the three hardest leaves** (`./reproduce.sh full --hardest 3`, by recorded time, in a second container alongside `quick`). Seconds of wall time per process, and the proof size:

| leaf | recorded (ledger) | CaDiCaL | proof | `cake_lpr` | `lratdirect` | wall | the Mac: CaDiCaL, proof, `cake_lpr`, `lratdirect` |
|---|---|---|---|---|---|---|---|
| `full6_12` 10397 | 2,016 | 1,095 | 2.09 GB | 119 | 361 | 26 min 14 s | 665, 2.23 GB, 92, 359 |
| `full6_12` 10389 | 1,535 | 2,681 | 5.47 GB | 260 | 667 | 60 min 8 s | 1,112, 3.43 GB, 157, 583 |
| `full6_12` 12317 | 1,373 | 995 | 2.19 GB | 140 | 410 | 25 min 45 s | 586, 2.20 GB, 95, 362 |

All three were OK, with no failures (`ALL CHECKS PASSED (full)`). All three leaves ran at once, and steps 1–5 took 361 s, so the command took 66 min 11 s in all. Peak RSS was 2,053 MiB for `cake_lpr`, 809 MiB for `lratdirect`, and 166 MiB for CaDiCaL. CaDiCaL's proofs differ between the two machines, as solver runs on different hardware and compilers can; each machine's proof was checked on that machine.

**`full`** was not run on this x86-64 machine. On the Mac, the full re-check took 128.4 CPU-hours (CaDiCaL 66.4, `lratdirect` 46.1, `cake_lpr` 15.9) and 11 h 35 min on 12 workers. At the ratio measured on the `quick` sample, this x86-64 machine would need about 175 CPU-hours, roughly two days on 4 CPUs. The hardest leaves ran slower than that ratio here, so treat 175 CPU-hours as a rough figure.

**With the seven-input files** (2026-12-05, the same machine and Docker limits, from an empty volume): `quick` passed again, 226/226 CNFs OK with seed `n7-2026-12-05`, in 29 min 31 s plus 51 s for `fetch`. The Lean build of the 21 Garden files took 107 s. The table above is the 2026-10-26 run and was not re-measured step by step.

## Layout

- `reproduce.sh`: fetch, build and check, as above.
- `lean/`: the Lake project.
  - `Garden/`: 22 files. 19 are the six-input proof, the import closure of `CnfRuns`, `DirectRuns` and `Mod3Upper`/`CircuitDual`. `TwoGateStep` and `Mod3Seven` are the seven-input statements. `ProvingGround` is the six-input bound in the model of `colpg/proving-ground-mod3`.
  - `CnfExport.lean`, `LratDirect.lean` and `LratCheck.lean`: the executables.
  - `Axioms.lean`.
  - `direct/`: the Std-only package for the executables.
  - `controls/`: the must-fail controls and witnesses.
- `note/`: the technical note (`mod3-6-note.pdf`), its LaTeX source and figures, and `build.sh`, which typesets it byte-for-byte in a pinned TeX Live image.
- `scripts/recheck.py`: the re-check driver; `scripts/lean_controls.py`: the Lean controls.
- `crosscheck/`: the comparison of four-input circuit lists with `colpg/proving-ground-mod3`. Not part of the proof.
- `results/`:
  - `mac_recheck_results.tsv` and `mac_recheck_summary.out`: the full Mac re-check.
  - `mac_recheck_pins.txt` and `mac_recheck_provenance.txt`: the Mac re-check's pins and source provenance.
  - `mac_recheck_controls.out`, `mac_recheck_control2.out` and `mac_recheck_probe.out`: the Mac re-check's controls and `cake_lpr` heap probe.
  - `direct_check.out`: an earlier check of all 92 scans and a 1% leaf sample, with `lratdirect` and Lean's `lratcheck`, in a Linux container.
  - `cnf_certify.out`: the first certification. It recorded scan sha256 values, matched every leaf to its ledger by sha256, and holds the r = 13 positive control.
  - `ledgers/`: the original search's records, one line per leaf with its cube and its DIMACS sha256. These ledgers are used here only for the sha256 comparison and for ordering leaves by difficulty.
  - `as-run/`: the scripts that produced these files.

## License

Apache License 2.0; see `LICENSE`. CaDiCaL, `cake_lpr` and Mathlib are downloaded under their own licenses, not included.
