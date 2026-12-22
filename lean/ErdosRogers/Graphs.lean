import ErdosRogers.Hypergraphs
import Mathlib.Data.Nat.Log

/-! # Graphs as `2`-graphs, and the depth of a clique -/

open Finset Filter

namespace ErdosRogers

variable {V W : Type*}

/-- A graph as a `2`-graph: its edges are the pairs of adjacent vertices. -/
def ofGraph (G : SimpleGraph V) : DGraph 2 V where
  edges := {e | ∃ v w, G.Adj v w ∧ (e : Set V) = {v, w}}
  card_edge := by
    classical
    rintro e ⟨v, w, h, he⟩
    have : e = {v, w} := by apply Finset.coe_injective; rw [he]; simp
    rw [this, card_pair h.ne]

lemma mem_ofGraph [DecidableEq V] {G : SimpleGraph V} {e : Finset V} :
    e ∈ (ofGraph G).edges ↔ ∃ v w, G.Adj v w ∧ e = {v, w} := by
  refine exists₂_congr fun v w => and_congr_right fun _ => ?_
  rw [← Finset.coe_inj]
  simp

lemma pair_mem_ofGraph [DecidableEq V] {G : SimpleGraph V} {v w : V} :
    {v, w} ∈ (ofGraph G).edges ↔ G.Adj v w := by
  rw [mem_ofGraph]
  constructor
  · rintro ⟨a, b, hab, h⟩
    have hne : v ≠ w := fun hvw => by
      subst hvw
      have := congrArg card h
      rw [card_pair hab.ne] at this
      simp at this
    have hv : v = a ∨ v = b := by simpa using h.subset (mem_insert_self v {w})
    have hw : w = a ∨ w = b := by
      simpa using h.subset (mem_insert_of_mem (mem_singleton_self w))
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl hne
    · exact hab
    · exact hab.symm
    · exact absurd rfl hne
  · exact fun h => ⟨v, w, h, rfl⟩

/-- Every `2`-graph comes from a graph. -/
lemma exists_ofGraph_eq (G : DGraph 2 V) : ∃ G' : SimpleGraph V, ofGraph G' = G := by
  classical
  refine ⟨⟨fun v w => v ≠ w ∧ {v, w} ∈ G.edges, ⟨fun v w h => ⟨h.1.symm, by
    rw [pair_comm]; exact h.2⟩⟩, ⟨fun v h => h.1 rfl⟩⟩, ?_⟩
  obtain ⟨E, hE⟩ := G
  simp only [ofGraph, DGraph.mk.injEq]
  ext e
  constructor
  · rintro ⟨v, w, h, he⟩
    have : e = {v, w} := by apply Finset.coe_injective; rw [he]; simp
    rw [this]; exact h.2
  · intro he
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp (hE e he)
    exact ⟨v, w, ⟨hvw, he⟩, by simp⟩

lemma ofGraph_contains_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (ofGraph G).Contains (ofGraph H) ↔ H.IsContained G := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨⟨φ, fun {a b} hab => ?_⟩, φ.injective⟩⟩
    have := hφ _ (pair_mem_ofGraph.mpr hab)
    rw [map_insert, map_singleton] at this
    exact pair_mem_ofGraph.mp this
  · rintro ⟨φ⟩
    refine ⟨⟨φ, φ.injective⟩, fun e he => ?_⟩
    obtain ⟨v, w, hvw, rfl⟩ := mem_ofGraph.mp he
    rw [map_insert, map_singleton]
    exact pair_mem_ofGraph.mpr (φ.toHom.map_adj hvw)

lemma ofGraph_containsInduced_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (ofGraph G).ContainsInduced (ofGraph H) ↔ H.IsIndContained G := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨φ, fun {a b} => ?_⟩⟩
    have := hφ {a, b}
    rw [map_insert, map_singleton, pair_mem_ofGraph, pair_mem_ofGraph] at this
    exact this.symm
  · rintro ⟨φ⟩
    refine ⟨φ.toEmbedding, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
    · obtain ⟨v, w, hvw, rfl⟩ := mem_ofGraph.mp he
      rw [map_insert, map_singleton]
      exact pair_mem_ofGraph.mpr (φ.map_adj_iff.mpr hvw)
    · have hc := (ofGraph G).card_edge _ he
      rw [card_map] at hc
      obtain ⟨v, w, -, rfl⟩ := card_eq_two.mp hc
      rw [map_insert, map_singleton] at he
      exact pair_mem_ofGraph.mpr (φ.map_adj_iff.mp (pair_mem_ofGraph.mp he))

lemma ofGraph_induce (G : SimpleGraph V) (U : Finset V) :
    ofGraph (G.induce (U : Set V)) = (ofGraph G).induce U := by
  classical
  simp only [ofGraph, DGraph.induce, DGraph.mk.injEq]
  ext e
  constructor
  · rintro ⟨v, w, h, he⟩
    refine ⟨v, w, h, ?_⟩
    rw [coe_map, he, Set.image_pair]
    rfl
  · rintro ⟨v, w, h, he⟩
    have hv : v ∈ e.map (Function.Embedding.subtype (· ∈ U)) := by
      rw [← mem_coe, he]; simp
    have hw : w ∈ e.map (Function.Embedding.subtype (· ∈ U)) := by
      rw [← mem_coe, he]; simp
    obtain ⟨v, -, rfl⟩ := mem_map.mp hv
    obtain ⟨w, -, rfl⟩ := mem_map.mp hw
    refine ⟨v, w, h, ?_⟩
    apply Set.image_injective.mpr (Function.Embedding.subtype (· ∈ U)).injective
    rw [← coe_map, he, Set.image_pair]

/-- The two definitions of `f_{F,H}(n)` agree. -/
lemma f_ofGraph (F : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) :
    DGraph.f (ofGraph F) (ofGraph H) n = graphF F H n := by
  unfold DGraph.f graphF
  congr 1
  ext m
  constructor
  · intro h G hG
    obtain ⟨U, hU, hF⟩ := h (ofGraph G) (fun h => hG (ofGraph_contains_iff.mp h))
    exact ⟨U, hU, fun h => hF (by rw [← ofGraph_induce]; exact ofGraph_contains_iff.mpr h)⟩
  · intro h G hG
    obtain ⟨G, rfl⟩ := exists_ofGraph_eq G
    obtain ⟨U, hU, hF⟩ := h G (fun h => hG (ofGraph_contains_iff.mpr h))
    exact ⟨U, hU, fun h => hF (by rw [← ofGraph_induce] at h; exact ofGraph_contains_iff.mp h)⟩

/-- The two definitions of `f^ind_{F,H}(n)` agree. -/
lemma fInd_ofGraph (F : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) :
    DGraph.fInd (ofGraph F) (ofGraph H) n = graphFInd F H n := by
  unfold DGraph.fInd graphFInd
  congr 1
  ext m
  constructor
  · intro h G hG
    obtain ⟨U, hU, hF⟩ := h (ofGraph G) (fun h => hG (ofGraph_contains_iff.mp h))
    exact ⟨U, hU, fun h => hF (by rw [← ofGraph_induce]; exact ofGraph_containsInduced_iff.mpr h)⟩
  · intro h G hG
    obtain ⟨G, rfl⟩ := exists_ofGraph_eq G
    obtain ⟨U, hU, hF⟩ := h G (fun h => hG (ofGraph_contains_iff.mpr h))
    exact ⟨U, hU, fun h => hF (by
      rw [← ofGraph_induce] at h; exact ofGraph_containsInduced_iff.mp h)⟩

lemma graphF_bddAbove {F : SimpleGraph V} {H : SimpleGraph W} (hH : H ≠ ⊥) {n : ℕ} :
    BddAbove {m | ∀ G : SimpleGraph (Fin n), ¬ H.IsContained G →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ F.IsContained (G.induce (U : Set (Fin n)))} := by
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨U, rfl, -⟩ := hm ⊥ (SimpleGraph.free_bot hH)
  simpa using card_le_univ U

lemma graphFInd_bddAbove {F : SimpleGraph V} {H : SimpleGraph W} (hH : H ≠ ⊥) {n : ℕ} :
    BddAbove {m | ∀ G : SimpleGraph (Fin n), ¬ H.IsContained G →
      ∃ U : Finset (Fin n), U.card = m ∧ ¬ F.IsIndContained (G.induce (U : Set (Fin n)))} := by
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨U, rfl, -⟩ := hm ⊥ (SimpleGraph.free_bot hH)
  simpa using card_le_univ U

/-- `f_{F,H}(n) ≤ f_{F',H}(n)` if `F ⊆ F'`. -/
lemma graphF_mono {V' : Type*} {F : SimpleGraph V} {F' : SimpleGraph V'} {H : SimpleGraph W}
    (hH : H ≠ ⊥) (h : F.IsContained F') (n : ℕ) : graphF F H n ≤ graphF F' H n :=
  csSup_le' fun _ hm => le_csSup (graphF_bddAbove hH) fun G hG =>
    (hm G hG).imp fun _ hU => ⟨hU.1, fun h' => hU.2 (h.trans h')⟩

/-- `f_{F,H}(n) ≤ f^ind_{F,H}(n)`. -/
lemma graphF_le_graphFInd {F : SimpleGraph V} {H : SimpleGraph W} (hH : H ≠ ⊥) (n : ℕ) :
    graphF F H n ≤ graphFInd F H n :=
  csSup_le' fun _ hm => le_csSup (graphFInd_bddAbove hH) fun G hG =>
    (hm G hG).imp fun _ hU => ⟨hU.1, fun h' => hU.2 h'.isContained⟩

lemma ofGraph_edges_nonempty {G : SimpleGraph V} (h : G ≠ ⊥) : (ofGraph G).edges.Nonempty := by
  classical
  obtain ⟨v, w, hvw⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp h
  exact ⟨{v, w}, pair_mem_ofGraph.mpr hvw⟩

/-- `K_s(t)` as a blow-up. -/
lemma ofGraph_equipartite (s t : ℕ) : ofGraph (SimpleGraph.completeEquipartiteGraph s t)
    = (ofGraph (SimpleGraph.completeGraph (Fin s))).blowup t := by
  classical
  have h : ∀ A B : DGraph 2 (Fin s × Fin t), (∀ e, e ∈ A.edges ↔ e ∈ B.edges) → A = B := by
    rintro ⟨A, _⟩ ⟨B, _⟩ h
    simp only [DGraph.mk.injEq]
    exact Set.ext h
  refine h _ _ fun e => ?_
  rw [DGraph.mem_blowup]
  constructor
  · intro he
    refine ⟨DGraph.card_edge _ e he, ?_⟩
    obtain ⟨v, w, hvw, rfl⟩ := mem_ofGraph.mp he
    rw [image_insert, image_singleton]
    exact pair_mem_ofGraph.mpr hvw
  · rintro ⟨hc, he⟩
    obtain ⟨v, w, -, rfl⟩ := card_eq_two.mp hc
    rw [image_insert, image_singleton] at he
    have hvw : (SimpleGraph.completeGraph (Fin s)).Adj v.1 w.1 := pair_mem_ofGraph.mp he
    exact pair_mem_ofGraph.mpr (SimpleGraph.completeEquipartiteGraph_adj.mpr hvw)

/-- Cliques in a lexicographic power: `ω(F^{∘k}) ≤ ω(F)^k`. -/
lemma le_pow_of_contains [Finite V] {F : SimpleGraph V} {s r : ℕ} (hF : F.cliqueNum ≤ s) (k : ℕ)
    (h : ((ofGraph F).lexPower k).Contains (ofGraph (SimpleGraph.completeGraph (Fin r)))) :
    r ≤ s ^ k := by
  classical
  have := Fintype.ofFinite V
  -- every set of words, two of which always form an edge, has at most `s ^ k` elements
  suffices hmain : ∀ k, ∀ A : Finset (Fin k → V),
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → {x, y} ∈ ((ofGraph F).lexPower k).edges) → #A ≤ s ^ k by
    obtain ⟨φ, hφ⟩ := h
    have := hmain k (univ.map φ) (by
      intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      obtain ⟨b, -, rfl⟩ := mem_map.mp hy
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have := hφ _ (pair_mem_ofGraph.mpr (show (SimpleGraph.completeGraph (Fin r)).Adj a b from hab))
      rwa [map_insert, map_singleton] at this)
    simpa using this
  intro k
  induction k with
  | zero => intro A _; simpa using card_le_univ A
  | succ k ih =>
    intro A hA
    -- the edge condition for two words
    have hadj : ∀ x ∈ A, ∀ y ∈ A, x 0 ≠ y 0 → F.Adj (x 0) (y 0) := by
      intro x hx y hy hne
      obtain ⟨i, hi, -, hF'⟩ := DGraph.mem_lexPower.mp (hA x hx y hy fun h => hne (by rw [h]))
      have h0 : i = 0 := by
        by_contra h
        exact hne (hi x (by simp) y (by simp) 0 (Fin.pos_of_ne_zero h))
      subst h0
      rw [image_insert, image_singleton] at hF'
      exact pair_mem_ofGraph.mp hF'
    have hheads : #(A.image fun x => x 0) ≤ s := by
      refine le_trans (SimpleGraph.IsClique.card_le_cliqueNum ?_) hF
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp ha)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hb)
      exact hadj x hx y hy hab
    have htails : ∀ a ∈ A.image (fun x => x 0), #{x ∈ A | x 0 = a} ≤ s ^ k := by
      intro a _
      have hinj : Set.InjOn (Fin.tail : (Fin (k + 1) → V) → Fin k → V) ({x ∈ A | x 0 = a} : Finset _) := by
        intro x hx y hy h
        have h1 := (mem_filter.mp (mem_coe.mp hx)).2
        have h2 := (mem_filter.mp (mem_coe.mp hy)).2
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h1, h2, h]
      rw [← card_image_of_injOn hinj]
      refine ih _ fun x' hx' y' hy' hne => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
      obtain ⟨hx, hx0⟩ := mem_filter.mp hx
      obtain ⟨hy, hy0⟩ := mem_filter.mp hy
      obtain ⟨i, hi, -, hF'⟩ := DGraph.mem_lexPower.mp (hA x hx y hy fun h => hne (by rw [h]))
      rw [image_insert, image_singleton] at hF'
      have h0 : i ≠ 0 := by
        rintro rfl
        have := pair_mem_ofGraph.mp hF'
        rw [hx0, hy0] at this
        exact this.ne rfl
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr h0
      refine DGraph.mem_lexPower.mpr ⟨j, ?_, card_pair hne, ?_⟩
      · intro u hu v hv t ht
        have hagree : ∀ u ∈ ({Fin.tail x, Fin.tail y} : Finset (Fin k → V)), u t = Fin.tail x t := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · rfl
          · rw [mem_singleton.mp hu]
            exact hi y (by simp) x (by simp) t.succ (Fin.succ_lt_succ_iff.mpr ht)
        rw [hagree u hu, hagree v hv]
      · rw [image_insert, image_singleton]
        exact hF'
    calc #A = ∑ a ∈ A.image (fun x => x 0), #{x ∈ A | x 0 = a} :=
          card_eq_sum_card_image _ _
      _ ≤ ∑ _a ∈ A.image (fun x => x 0), s ^ k := sum_le_sum htails
      _ ≤ s * s ^ k := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hheads
      _ = s ^ (k + 1) := by ring

/-- `K_{s^k} ⊆ K_s^{∘k}`. -/
lemma lexPower_contains_clique {s k r : ℕ} (hr : r ≤ s ^ k) :
    ((ofGraph (SimpleGraph.completeGraph (Fin s))).lexPower k).Contains
      (ofGraph (SimpleGraph.completeGraph (Fin r))) := by
  classical
  obtain ⟨φ⟩ : Nonempty (Fin r ↪ (Fin k → Fin s)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  refine ⟨φ, fun e he => ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := mem_ofGraph.mp he
  rw [map_insert, map_singleton]
  have hne : φ a ≠ φ b := φ.injective.ne hab
  -- the first position where the two words differ
  have hex : ∃ i, φ a i ≠ φ b i := Function.ne_iff.mp hne
  let D : Finset (Fin k) := {i | φ a i ≠ φ b i}
  have hD : D.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simpa [D] using hi⟩
  refine DGraph.mem_lexPower.mpr ⟨D.min' hD, ?_, card_pair hne, ?_⟩
  · have hagree : ∀ j < D.min' hD, φ a j = φ b j := by
      intro j hj
      by_contra h
      exact absurd (D.min'_le j (by simpa [D] using h)) (not_le.mpr hj)
    intro x hx y hy j hj
    have hall : ∀ x ∈ ({φ a, φ b} : Finset (Fin k → Fin s)), x j = φ a j := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rfl
      · rw [mem_singleton.mp hx, hagree j hj]
    rw [hall x hx, hall y hy]
  · rw [image_insert, image_singleton]
    exact pair_mem_ofGraph.mpr (by simpa [D] using D.min'_mem hD)

lemma completeGraph_coversPairs (r : ℕ) :
    (ofGraph (SimpleGraph.completeGraph (Fin r))).CoversPairs := by
  classical
  intro v w hvw
  exact ⟨{v, w}, pair_mem_ofGraph.mpr hvw, by simp, by simp⟩

/-- `D_F(K_r) = ⌈log_s r⌉` if the clique number of `F` is `s`; here only `≥`. -/
lemma clog_le_depth [Finite V] {F : SimpleGraph V} {s r : ℕ} (hF : F.cliqueNum ≤ s) :
    (Nat.clog s r : ℕ∞) ≤ DGraph.depth (ofGraph F) (ofGraph (SimpleGraph.completeGraph (Fin r))) := by
  classical
  refine le_sInf ?_
  rintro D ⟨k, rfl, -, t, ht⟩
  -- a clique in a blow-up lies in the graph itself
  have h : ((ofGraph F).lexPower k).Contains (ofGraph (SimpleGraph.completeGraph (Fin r))) := by
    obtain ⟨φ, hφ⟩ := ht
    have hinj : Function.Injective fun a => (φ a).1 := by
      intro a b h
      by_contra hab
      have h1 := hφ _ (pair_mem_ofGraph.mpr
        (show (SimpleGraph.completeGraph (Fin r)).Adj a b from hab))
      rw [map_insert, map_singleton] at h1
      obtain ⟨-, h2⟩ := DGraph.mem_blowup.mp h1
      have h3 := DGraph.card_edge _ _ h2
      rw [image_insert, image_singleton, show (φ a).1 = (φ b).1 from h] at h3
      simp at h3
    refine ⟨⟨_, hinj⟩, fun e he => ?_⟩
    have := (DGraph.mem_blowup.mp (hφ e he)).2
    rw [map_eq_image, image_image] at this
    rw [map_eq_image]
    exact this
  exact_mod_cast Nat.clog_le_of_le_pow (le_pow_of_contains hF k h)

lemma depth_completeGraph {s r : ℕ} (hs : 2 ≤ s) (hr : s < r) :
    DGraph.depth (ofGraph (SimpleGraph.completeGraph (Fin s)))
      (ofGraph (SimpleGraph.completeGraph (Fin r))) = Nat.clog s r := by
  refine le_antisymm ?_ (clog_le_depth ?_)
  · exact sInf_le ⟨_, rfl, Nat.clog_pos (by omega) (by omega), 1,
      (DGraph.blowup_one_contains _).trans
        (lexPower_contains_clique (Nat.le_pow_clog (by omega) r))⟩
  · obtain ⟨A, hA⟩ := (SimpleGraph.completeGraph (Fin s)).exists_isNClique_cliqueNum
    rw [← hA.card_eq]
    simpa using card_le_univ A

end ErdosRogers
