import ErdosRogers.Statement

/-! # Basic facts about containment, blow-ups and lexicographic powers -/

open Finset

namespace ErdosRogers.DGraph

variable {d : ℕ} {U V W X : Type*}

/-- Edges defined through `Set.BijOn` in terms of images. -/
lemma exists_bijOn_iff [DecidableEq V] (F : DGraph d V) (g : X → V) (e' : Finset X) :
    (∃ e ∈ F.edges, Set.BijOn g (e' : Set X) e) ↔ e'.card = d ∧ e'.image g ∈ F.edges := by
  constructor
  · rintro ⟨e, he, h⟩
    have h1 : e'.image g = e := by
      apply Finset.coe_injective
      rw [Finset.coe_image, h.image_eq]
    refine ⟨?_, h1 ▸ he⟩
    rw [← F.card_edge e he, ← h1, Finset.card_image_of_injOn h.injOn]
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_, ?_, ?_⟩
    · intro x hx
      simpa using ⟨x, by simpa using hx, rfl⟩
    · exact Finset.card_image_iff.mp ((F.card_edge _ h2).trans h1.symm)
    · intro y hy
      simpa using hy

lemma mem_blowup [DecidableEq V] {F : DGraph d V} {t : ℕ} {e' : Finset (V × Fin t)} :
    e' ∈ (F.blowup t).edges ↔ e'.card = d ∧ e'.image Prod.fst ∈ F.edges :=
  exists_bijOn_iff F Prod.fst e'

lemma mem_lexPower [DecidableEq V] {F : DGraph d V} {k : ℕ} {e' : Finset (Fin k → V)} :
    e' ∈ (F.lexPower k).edges ↔ ∃ i : Fin k, (∀ x ∈ e', ∀ y ∈ e', ∀ j < i, x j = y j) ∧
      e'.card = d ∧ e'.image (fun x => x i) ∈ F.edges := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (exists_bijOn_iff F _ e').mp h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (exists_bijOn_iff F _ e').mpr h⟩

lemma Contains.trans {G : DGraph d U} {H : DGraph d V} {K : DGraph d W}
    (h1 : G.Contains H) (h2 : H.Contains K) : G.Contains K := by
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨ψ, hψ⟩ := h2
  refine ⟨ψ.trans φ, fun e he => ?_⟩
  rw [← Finset.map_map]
  exact hφ _ (hψ e he)

lemma ContainsInduced.contains {G : DGraph d V} {H : DGraph d W} (h : G.ContainsInduced H) :
    G.Contains H :=
  h.imp fun _ hφ e he => (hφ e).mp he

/-- Containment in an induced subgraph, without subtypes. -/
lemma induce_contains_iff {G : DGraph d X} {A : Finset X} {F : DGraph d V} :
    (G.induce A).Contains F ↔
      ∃ φ : V ↪ X, (∀ v, φ v ∈ A) ∧ ∀ e ∈ F.edges, e.map φ ∈ G.edges := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.trans (Function.Embedding.subtype _), fun v => (φ v).2, fun e he => ?_⟩
    have := hφ e he
    rwa [← Finset.map_map]
  · rintro ⟨φ, hA, hφ⟩
    refine ⟨⟨fun v => ⟨φ v, hA v⟩, fun v w h => φ.injective (by simpa using h)⟩, fun e he => ?_⟩
    change _ ∈ G.edges
    rw [Finset.map_map]
    exact hφ e he

lemma induce_containsInduced_iff {G : DGraph d X} {A : Finset X} {F : DGraph d V} :
    (G.induce A).ContainsInduced F ↔
      ∃ φ : V ↪ X, (∀ v, φ v ∈ A) ∧ ∀ e : Finset V, e ∈ F.edges ↔ e.map φ ∈ G.edges := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.trans (Function.Embedding.subtype _), fun v => (φ v).2, fun e => ?_⟩
    rw [hφ e, ← Finset.map_map]
    rfl
  · rintro ⟨φ, hA, hφ⟩
    refine ⟨⟨fun v => ⟨φ v, hA v⟩, fun v w h => φ.injective (by simpa using h)⟩, fun e => ?_⟩
    change _ ↔ _ ∈ G.edges
    rw [Finset.map_map]
    exact hφ e

/-- The `d`-graph without edges. -/
def empty (d : ℕ) (V : Type*) : DGraph d V := ⟨∅, by simp⟩

lemma not_empty_contains {H : DGraph d W} (hH : H.edges.Nonempty) :
    ¬ (empty d V).Contains H := by
  rintro ⟨φ, hφ⟩
  obtain ⟨e, he⟩ := hH
  exact hφ e he

section f

variable {F : DGraph d V} {H : DGraph d W} {n m : ℕ}

lemma f_bddAbove (hH : H.edges.Nonempty) :
    BddAbove {m | ∀ G : DGraph d (Fin n), ¬ G.Contains H →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ (G.induce U).Contains F} := by
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨U, rfl, -⟩ := hm (empty d _) (not_empty_contains hH)
  simpa using card_le_univ U

lemma fInd_bddAbove (hH : H.edges.Nonempty) :
    BddAbove {m | ∀ G : DGraph d (Fin n), ¬ G.Contains H →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ (G.induce U).ContainsInduced F} := by
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨U, rfl, -⟩ := hm (empty d _) (not_empty_contains hH)
  simpa using card_le_univ U

lemma le_f (hH : H.edges.Nonempty)
    (h : ∀ G : DGraph d (Fin n), ¬ G.Contains H →
      ∃ U : Finset (Fin n), m ≤ U.card ∧ ¬ (G.induce U).Contains F) : m ≤ f F H n := by
  refine le_csSup (f_bddAbove hH) fun G hG => ?_
  obtain ⟨U, hU, hF⟩ := h G hG
  obtain ⟨U', hU', hc⟩ := exists_subset_card_eq hU
  refine ⟨U', hc, fun hcon => hF ?_⟩
  rw [induce_contains_iff] at hcon ⊢
  obtain ⟨φ, hφ, h'⟩ := hcon
  exact ⟨φ, fun v => hU' (hφ v), h'⟩

/-- One `H`-free `d`-graph in which all large sets contain an induced `F` bounds `f^ind`. -/
lemma fInd_le (G : DGraph d (Fin n)) (hG : ¬ G.Contains H)
    (h : ∀ U : Finset (Fin n), m < U.card → (G.induce U).ContainsInduced F) : fInd F H n ≤ m := by
  refine csSup_le' fun a ha => ?_
  obtain ⟨U, rfl, hU⟩ := ha G hG
  exact not_lt.mp fun hlt => hU (h U hlt)

/-- `f^ind_{F,H}(n) ≤ n`. -/
lemma fInd_le_self (hH : H.edges.Nonempty) : fInd F H n ≤ n :=
  fInd_le (empty d _) (not_empty_contains hH) fun U hU => by
    have := card_le_univ U
    simp at this
    omega

end f

end ErdosRogers.DGraph
