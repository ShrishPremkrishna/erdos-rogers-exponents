# Lexicographic depth and the Erdős–Rogers exponent

Shrish Premkrishna · December 22, 2026

[Paper (PDF)](paper/exponents.pdf) · [LaTeX source](paper/exponents.tex) · [Lean proof](lean/README.md)

How large a set avoiding F can we find in every H-free graph, or d-uniform hypergraph, on n vertices?

- **Graphs (Theorem 1.1).** For all 2 ≤ s < r, when F is the complete s-partite graph with parts of size t and H = K_r, the
  exponent of n tends to exactly 1/⌈log_s r⌉ as t grows.
- **Every uniformity (Theorem 1.2).** If every pair of vertices of H lies in an edge, the exponent for large blow-ups of F tends
  to exactly 1/D, where D is the least number such that the D-th lexicographic power of F contains H.

Gishboliner, Janzer and Sudakov ([arXiv:2409.06650](https://arxiv.org/abs/2409.06650)) had proved the lower bound for s = 2 and an
upper bound of the right order. The paper says in detail what was known before.

## The Lean proof

Lean checks Theorems 1.1 and 1.2 in full, as `ErdosRogers.theorem_1_1` and `ErdosRogers.theorem_1_2`. It uses the three standard
axioms and assumes no result from the literature. **Not in Lean:** Corollary 1.3, which combines Theorem 1.1 with a published lower bound, and the remarks in Section 5.

With [Elan](https://github.com/leanprover/elan) installed, this rebuilds the proof and compares its statements and axioms with the
recorded ones:

```sh
cd lean && lake exe cache get && lake build && lake env lean ErdosRogers/Audit.lean | diff - audit.txt && echo VERIFIED
```

The last line it prints should be `VERIFIED`. The first step downloads a prebuilt Mathlib, several GB.

## Provenance and licences

AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote the
paper. No person has checked the argument. The literature search found no earlier proof but was not exhaustive.

`make pdf` rebuilds the paper. Licences: [CC BY 4.0](paper/LICENSE) for the paper, [MIT](lean/LICENSE) for the Lean code.
