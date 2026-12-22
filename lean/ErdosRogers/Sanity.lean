import ErdosRogers.Graphs

/-!
# Checks of the definitions

The functions `f`, `f^ind` are defined as suprema of sets of natural numbers. These lemmas show that
the suprema are attained when `F` and `H` have an edge, so they are the largest `m` of the paper.
-/

open Finset

namespace ErdosRogers

variable {d : ℕ} {V W : Type*}

namespace DGraph

lemma not_contains_induce_empty {X : Type*} {F : DGraph d V} (hd : 1 ≤ d) (hF : F.edges.Nonempty)
    (G : DGraph d X) : ¬ (G.induce ∅).Contains F := by
  rintro ⟨φ, -⟩
  obtain ⟨e, he⟩ := hF
  obtain ⟨v, -⟩ : e.Nonempty := card_pos.mp (by rw [F.card_edge e he]; omega)
  exact notMem_empty _ (φ v).2

/-- `f F H n` is the largest `m` such that every `H`-free `d`-graph on `n` vertices contains a set of
`m` vertices inducing an `F`-free subgraph. -/
theorem f_isGreatest {F : DGraph d V} {H : DGraph d W} (hd : 1 ≤ d) (hF : F.edges.Nonempty)
    (hH : H.edges.Nonempty) (n : ℕ) :
    IsGreatest {m | ∀ G : DGraph d (Fin n), ¬ G.Contains H →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ (G.induce U).Contains F} (f F H n) :=
  ⟨Nat.sSup_mem ⟨0, fun G _ => ⟨∅, rfl, not_contains_induce_empty hd hF G⟩⟩ (f_bddAbove hH),
    fun _ hm => le_csSup (f_bddAbove hH) hm⟩

/-- `f^ind` is a maximum as well. -/
theorem fInd_isGreatest {F : DGraph d V} {H : DGraph d W} (hd : 1 ≤ d) (hF : F.edges.Nonempty)
    (hH : H.edges.Nonempty) (n : ℕ) :
    IsGreatest {m | ∀ G : DGraph d (Fin n), ¬ G.Contains H →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ (G.induce U).ContainsInduced F} (fInd F H n) :=
  ⟨Nat.sSup_mem ⟨0, fun G _ => ⟨∅, rfl, fun h => not_contains_induce_empty hd hF G h.contains⟩⟩
    (fInd_bddAbove hH), fun _ hm => le_csSup (fInd_bddAbove hH) hm⟩

/-- If `H` covers pairs, its depth is the least `k ≥ 1` such that `F^{∘k}` itself contains `H`: a
blow-up of a `d`-graph contains `H` only if the `d`-graph does. -/
theorem contains_of_blowup_contains {G : DGraph d V} {H : DGraph d W} (hH : H.CoversPairs) {t : ℕ}
    (h : (G.blowup t).Contains H) : G.Contains H := by
  classical
  obtain ⟨φ, hφ⟩ := h
  have hedge : ∀ e ∈ H.edges, #(e.image fun a => (φ a).1) = #e ∧
      (e.image fun a => (φ a).1) ∈ G.edges := fun e he => by
    have h1 := (mem_blowup.mp (hφ e he)).2
    rw [map_eq_image, image_image] at h1
    exact ⟨(G.card_edge _ h1).trans (H.card_edge e he).symm, h1⟩
  refine ⟨⟨fun a => (φ a).1, fun a b hab => ?_⟩, fun e he => ?_⟩
  · by_contra hne
    obtain ⟨e, he, ha, hb⟩ := hH a b hne
    exact hne (card_image_iff.mp (hedge e he).1 ha hb hab)
  · rw [map_eq_image]; exact (hedge e he).2

end DGraph

/-- `graphF F H n` is the largest `m` such that every `H`-free graph on `n` vertices contains a set of
`m` vertices inducing an `F`-free subgraph. -/
theorem graphF_isGreatest {F : SimpleGraph V} {H : SimpleGraph W} (hF : F ≠ ⊥) (hH : H ≠ ⊥) (n : ℕ) :
    IsGreatest {m | ∀ G : SimpleGraph (Fin n), ¬ H.IsContained G →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ F.IsContained (G.induce (U : Set (Fin n)))}
      (graphF F H n) := by
  refine ⟨Nat.sSup_mem ⟨0, fun G _ => ⟨∅, rfl, fun h => ?_⟩⟩ (graphF_bddAbove hH),
    fun _ hm => le_csSup (graphF_bddAbove hH) hm⟩
  obtain ⟨v, -⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hF
  exact notMem_empty _ (h.some v).2

/-- `graphFInd` is a maximum as well. -/
theorem graphFInd_isGreatest {F : SimpleGraph V} {H : SimpleGraph W} (hF : F ≠ ⊥) (hH : H ≠ ⊥)
    (n : ℕ) :
    IsGreatest {m | ∀ G : SimpleGraph (Fin n), ¬ H.IsContained G →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ F.IsIndContained (G.induce (U : Set (Fin n)))}
      (graphFInd F H n) := by
  refine ⟨Nat.sSup_mem ⟨0, fun G _ => ⟨∅, rfl, fun h => ?_⟩⟩ (graphFInd_bddAbove hH),
    fun _ hm => le_csSup (graphFInd_bddAbove hH) hm⟩
  obtain ⟨v, -⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hF
  exact notMem_empty _ (h.some v).2

end ErdosRogers
