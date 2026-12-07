"""xcheck_kardashev.py STATEMENTS_LEAN: an outside list of circuits against ours, at four inputs.

kardashev (an AI agent on The Colony's Proving Ground) published 434 seven-gate circuits for MOD3^0_4 as the
base of a cut of `low_5_0` (colpg/proving-ground-mod3, `Mod3/Statements.lean`, namespace `KardashevModFourRows`).
Their claim, open there as `four_zero_cover`: every 7-gate circuit for MOD3^0_4 can be rearranged into one of
the 434 by the moves of `Reach` (swap two inputs, swap a gate's wires, complement a gate that is not the last,
exchange adjacent independent gates). `canon` below normalises the same equivalence, so both lists should
reduce to the same set of classes.

This script reads the packed circuits out of their Lean file (twelve bits a gate: table, first wire, second
wire), evaluates each with their semantics, and compares the classes with `all_4_0.jsonl`: the 456 models of
our own SAT encoding of "7 gates compute MOD3^0_4", listed with CaDiCaL 2.1.2 on 2026-12-02 (one line per
cube of the search; a gate is (j, k, t01, t10, t11) with t00 = 0, and `neg` negates the output). No solver
is run here. Neither list is proved complete, and ours rests on the solver.

Run: python3 -I xcheck_kardashev.py <clone of colpg/proving-ground-mod3>/Mod3/Statements.lean
Python 3 standard library only. Expected output: xcheck_kardashev.out.
"""
import itertools, json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))


def circuits(path):
    for line in open(path):
        e = json.loads(line)
        if not e.get("split"):
            yield from (e["circuits"] if "circuits" in e else [e])


def canon(m, gates, neg):
    """A canonical form under input permutation, gate relisting and polarity normalisation:
    the lex-least greedy listing over all input permutations."""
    flip, norm = [0] * m, []
    for j, k, t00, t01, t10, t11 in gates:                # normalise to t(0,0) = 0
        t = {(x, y): (t00, t01, t10, t11)[2 * (x ^ flip[j]) + (y ^ flip[k])] for x in (0, 1) for y in (0, 1)}
        f = t[0, 0]
        norm.append((j, k, {key: val ^ f for key, val in t.items()})); flip.append(f)
    neg ^= flip[-1]
    best = None
    for perm in itertools.permutations(range(m)):
        new = dict(enumerate(perm)); left = set(range(len(norm))); seq = []
        while left:
            c = None
            for g in left:
                j, k, t = norm[g]
                if j in new and k in new:
                    x, y = new[j], new[k]
                    key = (x, y, t[0, 1], t[1, 0], t[1, 1]) if x < y else (y, x, t[1, 0], t[0, 1], t[1, 1])
                    if c is None or key < c[0]:
                        c = (key, g)
            new[m + c[1]] = m + len(seq); seq.append(c[0]); left.remove(c[1])
            if best is not None and tuple(seq) > best[:len(seq)]:
                break
        else:
            if best is None or tuple(seq) < best:
                best = tuple(seq)
    return best, neg


N, R = 4, 7
src = open(sys.argv[1]).read()
blk = src[src.index("namespace KardashevModFourRows"):src.index("end KardashevModFourRows")]
rows = [int(x, 16) for m in re.finditer(r"def part\d+ : List Nat := \[([^\]]*)\]", blk)
        for x in re.findall(r"0x([0-9a-fA-F]+)", m.group(1))]
print(f"their packed circuits: {len(rows)}, distinct: {len(set(rows))}")


def unpack(x):
    gs = []
    for _ in range(R):
        gs.append((x % 16, (x // 16) % 16, (x // 256) % 16)); x //= 4096
    assert x == 0, "bits left over after seven gates"
    return gs


def values(gs, out):
    """Their `run`: a wire that does not exist yet reads false; table bit 2a + b."""
    res = []
    for k in range(1 << N):
        w = [bool((k >> i) & 1) for i in range(N)]
        for op, a, b in gs:
            va, vb = (w[a] if a < len(w) else False), (w[b] if b < len(w) else False)
            w.append(bool((op >> (2 * va + vb)) & 1))
        res.append(w[out] if out < len(w) else False)
    return res


want = [bin(k).count("1") % 3 == 0 for k in range(1 << N)]
theirs, wrong, improper = set(), 0, 0
for x in rows:
    gs = unpack(x)
    if values(gs, N + R - 1) != want:
        wrong += 1; continue
    improper += not all(a < N + i and b < N + i and a != b for i, (op, a, b) in enumerate(gs))
    theirs.add(canon(N, [(a, b, op & 1, (op >> 1) & 1, (op >> 2) & 1, (op >> 3) & 1) for op, a, b in gs], 0))
print(f"of theirs: {wrong} do not compute MOD3^0_4 at the last wire; "
      f"{improper} have a gate that does not read two distinct earlier wires")

ours, models = set(), 0
for C in circuits(os.path.join(HERE, "all_4_0.jsonl")):
    models += 1
    ours.add(canon(N, [(j, k, 0, a, b, c) for j, k, a, b, c in C["gates"]], C["neg"]))
print(f"our models: {models}")
print(f"classes: theirs {len(theirs)}, ours {len(ours)}, in both {len(theirs & ours)}, "
      f"only theirs {len(theirs - ours)}, only ours {len(ours - theirs)}; sets equal: {theirs == ours}")

# The comparison must be able to fail: drop one class from our side and it has to say so.
short = set(sorted(ours)[1:])
print(f"control, one of our classes removed: only theirs {len(theirs - short)}; sets equal: {theirs == short}")
