import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Data.ENat.Lattice

/-!
# Statements for "Lexicographic depth and the Erdős–Rogers exponent"

This file has definitions only. It was committed before any proof. `Theorem_1_1` and `Theorem_1_2`
are the two main theorems of the paper, and `ErdosRogers/Main.lean` proves them.

The first part is about graphs and uses only mathlib's notions. The second part defines `d`-graphs
and the depth.
-/

open Filter

namespace ErdosRogers

/-! ## Graphs

In mathlib, `F ⊑ G` says that `G` has a subgraph isomorphic to `F`, not necessarily induced, and
`F ⊴ G` that it has an induced one. `G.induce U` is the subgraph of `G` induced by `U`. -/

open SimpleGraph in
/-- `f_{F,H}(n)` for graphs: the largest `m` such that every `H`-free graph on `n` vertices contains
a set of `m` vertices inducing an `F`-free subgraph. -/
noncomputable def graphF {V W : Type*} (F : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) : ℕ :=
  sSup {m | ∀ G : SimpleGraph (Fin n), ¬ H ⊑ G →
    ∃ U : Finset (Fin n), U.card = m ∧ ¬ F ⊑ G.induce (U : Set (Fin n))}

open SimpleGraph in
/-- `f^ind_{F,H}(n)` for graphs: the same, but only induced copies of `F` are forbidden. -/
noncomputable def graphFInd {V W : Type*} (F : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) : ℕ :=
  sSup {m | ∀ G : SimpleGraph (Fin n), ¬ H ⊑ G →
    ∃ U : Finset (Fin n), U.card = m ∧ ¬ F ⊴ G.induce (U : Set (Fin n))}

/-- **Theorem 1.1.** Let `2 ≤ s < r` and `k = ⌈log_s r⌉`.
(i) For every `ε > 0` there is a `t` such that `f_{K_s(t),K_r}(n) ≥ n^(1/k - ε)` for all large `n`.
(ii) For every graph `F` of clique number at most `s`, `f^ind_{F,K_r}(n) ≤ n^(1/k + o(1))`.

`completeEquipartiteGraph s t` is `K_s(t)`: `s` parts of `t` vertices. As everywhere in the paper,
`F` is a fixed finite graph with at least one edge. -/
def Theorem_1_1 : Prop :=
  ∀ s r : ℕ, 2 ≤ s → s < r →
    (∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / (⌈Real.logb s r⌉₊ : ℝ) - ε) ≤
        graphF (SimpleGraph.completeEquipartiteGraph s t) (SimpleGraph.completeGraph (Fin r)) n) ∧
    (∀ (V : Type) [Finite V] (F : SimpleGraph V), F ≠ ⊥ → F.cliqueNum ≤ s →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (graphFInd F (SimpleGraph.completeGraph (Fin r)) n : ℝ) ≤ (n : ℝ) ^ (1 / (⌈Real.logb s r⌉₊ : ℝ) + ε))

/-! ## `d`-graphs -/

/-- A `d`-graph, or `d`-uniform hypergraph, with vertex set `V`: a set of edges, each of which is a
set of `d` vertices. -/
structure DGraph (d : ℕ) (V : Type*) where
  edges : Set (Finset V)
  card_edge : ∀ e ∈ edges, e.card = d

namespace DGraph

variable {d : ℕ} {V W : Type*}

/-- `G` contains `H`: `H` is isomorphic to a subgraph of `G`, not necessarily induced. -/
def Contains (G : DGraph d V) (H : DGraph d W) : Prop :=
  ∃ φ : W ↪ V, ∀ e ∈ H.edges, e.map φ ∈ G.edges

/-- `G` contains an induced copy of `H`. -/
def ContainsInduced (G : DGraph d V) (H : DGraph d W) : Prop :=
  ∃ φ : W ↪ V, ∀ e : Finset W, e ∈ H.edges ↔ e.map φ ∈ G.edges

/-- The subgraph of `G` induced by a set `U` of vertices. -/
def induce (G : DGraph d V) (U : Finset V) : DGraph d U where
  edges := {e | e.map (Function.Embedding.subtype (· ∈ U)) ∈ G.edges}
  card_edge e he := by simpa using G.card_edge _ he

/-- `f_{F,H}(n)`: the largest `m` such that every `H`-free `d`-graph on `n` vertices contains a set
of `m` vertices inducing an `F`-free subgraph. -/
noncomputable def f (F : DGraph d V) (H : DGraph d W) (n : ℕ) : ℕ :=
  sSup {m | ∀ G : DGraph d (Fin n), ¬ G.Contains H →
    ∃ U : Finset (Fin n), U.card = m ∧ ¬ (G.induce U).Contains F}

/-- `f^ind_{F,H}(n)`: the same, but only induced copies of `F` are forbidden. -/
noncomputable def fInd (F : DGraph d V) (H : DGraph d W) (n : ℕ) : ℕ :=
  sSup {m | ∀ G : DGraph d (Fin n), ¬ G.Contains H →
    ∃ U : Finset (Fin n), U.card = m ∧ ¬ (G.induce U).ContainsInduced F}

/-- The blow-up `F(t)`: each vertex `x` is replaced by the `t` vertices `(x, a)`, and each edge `e`
by all sets with exactly one vertex in each part that belongs to `e`. -/
def blowup (F : DGraph d V) (t : ℕ) : DGraph d (V × Fin t) where
  edges := {e' | ∃ e ∈ F.edges, Set.BijOn Prod.fst (e' : Set (V × Fin t)) e}
  card_edge := by
    rintro e' ⟨e, he, h⟩
    rw [← F.card_edge e he, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← h.image_eq, h.injOn.ncard_image]

/-- The lexicographic power `F^{∘k}`. Its vertices are the words `x 0, …, x (k - 1)` over `V`. A set
of words is an edge if, for some position `i`, the words agree in all positions before `i` and their
letters in position `i` are different and form an edge of `F`. -/
def lexPower (F : DGraph d V) (k : ℕ) : DGraph d (Fin k → V) where
  edges := {e' | ∃ i : Fin k, (∀ x ∈ e', ∀ y ∈ e', ∀ j < i, x j = y j) ∧
    ∃ e ∈ F.edges, Set.BijOn (fun x : Fin k → V => x i) (e' : Set (Fin k → V)) e}
  card_edge := by
    rintro e' ⟨i, -, e, he, h⟩
    rw [← F.card_edge e he, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← h.image_eq, h.injOn.ncard_image]

/-- The depth `D_F(H)`: the least `k ≥ 1` such that some blow-up of `F^{∘k}` contains `H`, and `∞`
if there is no such `k`. -/
noncomputable def depth (F : DGraph d V) (H : DGraph d W) : ℕ∞ :=
  sInf {D | ∃ k : ℕ, D = k ∧ 1 ≤ k ∧ ∃ t : ℕ, ((F.lexPower k).blowup t).Contains H}

/-- `H` covers pairs: every two vertices of `H` lie in a common edge. -/
def CoversPairs (H : DGraph d W) : Prop :=
  ∀ v w : W, v ≠ w → ∃ e ∈ H.edges, v ∈ e ∧ w ∈ e

end DGraph

open DGraph in
/-- **Theorem 1.2.** Let `F` and `H` be `d`-graphs, `d ≥ 2`, and let `D = D_F(H)`.
(i) If `D < ∞`, then for every `ε > 0` there is a `t` such that `f_{F(t),H}(n) ≥ n^(1/D - ε)` for
all large `n`.
(ii) If `H` covers pairs, then `f^ind_{F,H}(n) ≤ n^(1/D + o(1))`, where `1/∞ = 0`.

The case `D = ∞` of (ii) is written out as the last clause. As everywhere in the paper, `F` and `H`
are fixed finite `d`-graphs with at least one edge. -/
def Theorem_1_2 : Prop :=
  ∀ (d : ℕ) (V W : Type) [Finite V] [Finite W] (F : DGraph d V) (H : DGraph d W),
    2 ≤ d → F.edges.Nonempty → H.edges.Nonempty →
    (∀ D : ℕ, depth F H = D →
      ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (1 / (D : ℝ) - ε) ≤ f (F.blowup t) H n) ∧
    (H.CoversPairs →
      (∀ D : ℕ, depth F H = D →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (fInd F H n : ℝ) ≤ (n : ℝ) ^ (1 / (D : ℝ) + ε)) ∧
      (depth F H = ⊤ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (fInd F H n : ℝ) ≤ (n : ℝ) ^ ε))

end ErdosRogers
