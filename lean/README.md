# Lean proof of "Lexicographic depth and the Erdős–Rogers exponent"

Lean 4 and Mathlib v4.37.0-rc2. This proves Theorems 1.1 and 1.2 of the [paper](../paper/exponents.pdf) in full: both bounds, the induced version, every uniformity, and depth `∞`. Corollary 1.3, which combines Theorem 1.1 with a published lower bound, and the remarks in Section 5 are not formalized.

| Theorem, in [Main.lean](ErdosRogers/Main.lean) | Says |
| --- | --- |
| `theorem_1_1 : Theorem_1_1` | Theorem 1.1, for Mathlib's graphs |
| `theorem_1_2 : Theorem_1_2` | Theorem 1.2, for `d`-uniform hypergraphs. Theorem 1.1 is derived from it. |
| `exponent_equipartite` | The two bounds together: the exponent for `K_s(t)` in `K_r`-free graphs tends to `1/⌈log_s r⌉` |

## What to read

[Statement.lean](ErdosRogers/Statement.lean) has the definitions and the two statements, and no proofs. It was written before any proof and has not changed since.

How the paper's words are written there:

- `n^(1/k + o(1))` as an upper bound means: for every `ε > 0`, at most `n^(1/k + ε)` for all large `n` (`∀ᶠ n in atTop`).
- "The largest `m` such that" is a supremum of natural numbers. [Sanity.lean](ErdosRogers/Sanity.lean) proves that it is attained, so it is a maximum.
- The paper's convention that `F` and `H` are finite and have an edge is a hypothesis.
- The depth takes values in `ℕ∞`, and the case `D = ∞` of Theorem 1.2 (ii) is a clause of its own.
- Containment is not induced unless the name says so. `K_s(t)` is Mathlib's `completeEquipartiteGraph s t`.

`Sanity.lean` also proves that no blow-up is needed for the depth when `H` covers pairs, and `depth_completeGraph` in `Graphs.lean` that `K_r` has depth `⌈log_s r⌉` over `K_s`, both as stated in the paper.

## What is trusted

`Statement.lean`, the Lean kernel and Mathlib. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`, and no outside theorem is assumed.

## Files

| File | Contents | Paper |
| --- | --- | --- |
| `Basic` | Containment, blow-ups and powers in terms of images; bounds for `f` | Section 1 |
| `Counting` | A tail bound for independent hits, disjoint events, a union bound | |
| `Replace` | Replacing the parts of a blow-up | Proposition 2.1 |
| `Labels` | The label `d`-graph `P` | Lemma 3.2 |
| `Construction` | The `d`-graph `G`, and why it contains no `H` | Lemma 3.3 |
| `Tournament` | Tournaments | Lemma 4.1 |
| `Random` | Random buckets and labels | Lemma 4.2, union bounds of 4.3 and 4.4 |
| `LargeSets` | Large sets contain an induced `F` | Lemmas 4.3 and 4.4, Proposition 3.4 |
| `Upper` | Choice of the constants, and the upper bound | Proposition 3.1 |
| `Hypergraphs` | The inclusions (3), the depth, and the lower bound | Theorem 1.2 (i) |
| `Graphs` | Graphs as `2`-graphs, and the depth of a clique | |
| `Main`, `Sanity`, `Audit` | The theorems; checks of the definitions; statements and axioms | |

## Where the proof differs from the paper

- **Labels (Lemma 3.2).** The paper takes random `q`-sets and deletes some. Here the sets are the lines of `𝔽_p³` with directions `(1, t, t²)`. Two of them share at most one point, and no three form a triangle because three different directions are linearly independent. Only the colouring of the points of each line by `V(F)` is random. Sets of `2q²h^(2/3)` of the `h = p³` labels then contain an induced `F`, where the paper has `h^(1-c)`.
- **Tournaments (Lemma 4.1).** The greedy family of choices is replaced by the explicit one `v_l = A_l(x + l y)`.
- **Popular labels (Lemma 4.4).** One union bound over all lists of label sets, with the same tail bound as Lemma 4.2, replaces the product over the sets `W`.
- All sizes are integer powers of one prime `p`, and real exponents enter only at the end.

## Check

With [Elan](https://github.com/leanprover/elan) installed, in this folder:

```sh
lake exe cache get && lake build && lake env lean ErdosRogers/Audit.lean | diff - audit.txt && echo VERIFIED
```

It downloads a prebuilt Mathlib (several GB), builds the proof and compares the statements and the axioms with [audit.txt](audit.txt). The last line printed should be `VERIFIED`.

With a prebuilt Mathlib elsewhere, a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel, one module at a time to spare memory:

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

AI systems wrote this proof. No person has checked it.
