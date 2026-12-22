import ErdosRogers.Basic

/-! # The construction, and why it does not contain `H` (Section 3) -/

open Finset

namespace ErdosRogers

variable {d L m n k : ℕ} {Λ V W : Type*} [DecidableEq Λ]

/-- The `d`-graph `G` of Section 3, with conditions (G1), (G2) and (G3), for buckets `β`, labels `α`
in the `d`-graph `P`, and tournaments `T`. -/
def construction (P : DGraph d Λ) (β : Fin L → Fin n → Fin m) (α : Fin L → Fin n → Λ)
    (T : Fin L → Fin m → Fin m → Prop) : DGraph d (Fin n) where
  edges := {e | #e = d ∧
    (∀ v ∈ e, ∀ w ∈ e, v < w → ∀ i, β i v ≠ β i w → T i (β i v) (β i w)) ∧
    (∀ i, (∀ v ∈ e, ∀ w ∈ e, β i v = β i w) →
      (∀ v ∈ e, ∀ w ∈ e, α i v = α i w) ∨ e.image (α i) ∈ P.edges) ∧
    ∃ i, (∀ v ∈ e, ∀ w ∈ e, β i v = β i w) ∧ e.image (α i) ∈ P.edges}
  card_edge _ h := h.1

/-- The first step of **Lemma 3.3**: all of `U` lies in one bucket of some coordinate. Let `φ` be a
copy of `H` in the construction, let every two vertices of `U` lie in a common edge of `H` inside
`U`, and let the labels on `U` be constant in all coordinates of `C`. -/
lemma exists_common_bucket {P : DGraph d Λ}
    {β : Fin L → Fin n → Fin m} {α : Fin L → Fin n → Λ} {T : Fin L → Fin m → Fin m → Prop}
    {H : DGraph d W} (hT : ∀ i b b', T i b b' → ¬ T i b' b)
    (hβ : ∀ v w, v ≠ w → #{i | β i v = β i w} < k)
    (φ : W ↪ Fin n) (hφ : ∀ e ∈ H.edges, e.map φ ∈ (construction P β α T).edges)
    {U : Finset W} {C : Finset (Fin L)}
    (hU : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ e ∈ H.edges, e ⊆ U ∧ u ∈ e ∧ v ∈ e)
    (hsame : ∀ i ∈ C, ∀ u ∈ U, ∀ v ∈ U, β i (φ u) = β i (φ v) ∧ α i (φ u) = α i (φ v))
    (hne : ∃ u ∈ U, ∃ v ∈ U, u ≠ v) :
    ∃ i ∉ C, #C + 1 < k ∧ (∀ u ∈ U, ∀ v ∈ U, β i (φ u) = β i (φ v)) ∧
      ∃ v ∈ U, ∃ w ∈ U, α i (φ v) ≠ α i (φ w) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hne⟩ := hne
  obtain ⟨v, hv, hvmin⟩ := U.exists_min_image φ ⟨u₀, hu₀⟩
  obtain ⟨w, hw, hwmax⟩ := U.exists_max_image φ ⟨u₀, hu₀⟩
  have hvw : v ≠ w := by
    rintro rfl
    exact hne (φ.injective (((hvmin _ hu₀).antisymm (hwmax _ hu₀)).symm.trans
      ((hvmin _ hv₀).antisymm (hwmax _ hv₀))))
  obtain ⟨e, he, heU, hve, hwe⟩ := hU v hv w hw hvw
  obtain ⟨hec, -, -, i, hbucket, hlab⟩ := hφ e he
  have hbucket' : ∀ a ∈ e, ∀ b ∈ e, β i (φ a) = β i (φ b) := fun a ha b hb =>
    hbucket _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
  have hlabinj : Set.InjOn (α i) (e.map φ) :=
    card_image_iff.mp ((P.card_edge _ hlab).trans hec.symm)
  have hvwlab : α i (φ v) ≠ α i (φ w) := fun h =>
    hvw (φ.injective (hlabinj (mem_map_of_mem _ hve) (mem_map_of_mem _ hwe) h))
  have hiC : i ∉ C := fun hi => hvwlab (hsame i hi v hv w hw).2
  have hagree : #C + 1 < k := by
    rw [← card_insert_of_notMem hiC]
    refine lt_of_le_of_lt (card_le_card fun j hj => ?_) (hβ (φ v) (φ w) (φ.injective.ne hvw))
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact hbucket' v hve w hwe
    · exact (hsame j hj v hv w hw).1
  have hone : ∀ u ∈ U, β i (φ u) = β i (φ v) := by
    intro u hu
    by_contra hb
    have huv : v ≠ u := by rintro rfl; exact hb rfl
    have huw : u ≠ w := by rintro rfl; exact hb (hbucket' _ hwe _ hve)
    obtain ⟨e1, he1, -, h1, h2⟩ := hU v hv u hu huv
    obtain ⟨e2, he2, -, h3, h4⟩ := hU u hu w hw huw
    have a1 := (hφ e1 he1).2.1 _ (mem_map_of_mem _ h1) _ (mem_map_of_mem _ h2)
      (lt_of_le_of_ne (hvmin u hu) (φ.injective.ne huv)) i (Ne.symm hb)
    have a2 := (hφ e2 he2).2.1 _ (mem_map_of_mem _ h3) _ (mem_map_of_mem _ h4)
      (lt_of_le_of_ne (hwmax u hu) (φ.injective.ne huw)) i
      (by rw [← hbucket' v hve w hwe]; exact hb)
    rw [← hbucket' v hve w hwe] at a2
    exact hT _ _ _ a1 a2
  exact ⟨i, hiC, hagree, fun a ha b hb => (hone a ha).trans (hone b hb).symm, v, hv, w, hw, hvwlab⟩

/-- **Lemma 3.3**, in the form used for the induction. Let `φ` be a copy of `H` in the
construction, and let every two vertices of `U` lie in a common edge of `H` inside `U`. If the
vertices of `U` have the same bucket and the same label in all coordinates of `C`, and
`k ≤ #C + r + 1`, then `H[U]` is contained in `F^{∘r}`. -/
lemma exists_word_map [DecidableEq V] [DecidableEq W] [Nonempty V] {P : DGraph d Λ}
    {β : Fin L → Fin n → Fin m} {α : Fin L → Fin n → Λ} {T : Fin L → Fin m → Fin m → Prop}
    {F : DGraph d V} {H : DGraph d W} (hd : 2 ≤ d)
    (hT : ∀ i b b', T i b b' → ¬ T i b' b)
    (hβ : ∀ v w, v ≠ w → #{i | β i v = β i w} < k)
    (hP : ∀ S : Finset Λ, (∃ x ∈ S, ∃ y ∈ S, x ≠ y) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ e ∈ P.edges, x ∈ e ∧ y ∈ e) →
      ∃ φ : Λ → V, Set.InjOn φ S ∧ ∀ [DecidableEq V], ∀ e ∈ P.edges, e ⊆ S → e.image φ ∈ F.edges)
    (φ : W ↪ Fin n) (hφ : ∀ e ∈ H.edges, e.map φ ∈ (construction P β α T).edges) (r : ℕ) :
    ∀ (U : Finset W) (C : Finset (Fin L)),
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ e ∈ H.edges, e ⊆ U ∧ u ∈ e ∧ v ∈ e) →
      k ≤ #C + r + 1 →
      (∀ i ∈ C, ∀ u ∈ U, ∀ v ∈ U, β i (φ u) = β i (φ v) ∧ α i (φ u) = α i (φ v)) →
      ∃ ψ : W → Fin r → V, Set.InjOn ψ U ∧
        ∀ e ∈ H.edges, e ⊆ U → e.image ψ ∈ (F.lexPower r).edges := by
  induction r with
  | zero =>
    intro U C hU hC hsame
    have hsub : ∀ u ∈ U, ∀ v ∈ U, u = v := by
      by_contra! hsub
      obtain ⟨i, -, h, -⟩ := exists_common_bucket hT hβ φ hφ hU hsame hsub
      omega
    refine ⟨fun _ _ => Classical.arbitrary V, fun u hu v hv _ => hsub u hu v hv, ?_⟩
    intro e he heU
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [H.card_edge e he]; omega : 1 < #e)
    exact absurd (hsub a (heU ha) b (heU hb)) hab
  | succ r ih =>
    intro U C hU hC hsame
    by_cases hsub : ∀ u ∈ U, ∀ v ∈ U, u = v
    · -- at most one vertex
      refine ⟨fun _ _ => Classical.arbitrary V, fun u hu v hv _ => hsub u hu v hv, ?_⟩
      intro e he heU
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [H.card_edge e he]; omega : 1 < #e)
      exact absurd (hsub a (heU ha) b (heU hb)) hab
    push Not at hsub
    obtain ⟨i, hiC, hagree, hone, v, hv, w, hw, hvwlab⟩ :=
      exists_common_bucket hT hβ φ hφ hU hsame hsub
    -- on each edge the labels are all equal or form an edge of `P`
    have hsplit : ∀ e ∈ H.edges, e ⊆ U →
        (∀ a ∈ e, ∀ b ∈ e, α i (φ a) = α i (φ b)) ∨
          (e.image fun a => α i (φ a)) ∈ P.edges ∧ Set.InjOn (fun a => α i (φ a)) e := by
      intro e he heU
      obtain ⟨hc, -, h2, -⟩ := hφ e he
      have himg : (e.map φ).image (α i) = e.image fun a => α i (φ a) := by
        rw [map_eq_image, image_image]; rfl
      rcases h2 i (by
        simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact fun a ha b hb => hone a (heU ha) b (heU hb)) with h | h
      · exact Or.inl fun a ha b hb => h _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
      · rw [himg] at h
        exact Or.inr ⟨h, card_image_iff.mp ((P.card_edge _ h).trans (H.card_edge e he).symm)⟩
    -- the labels split `U`
    obtain ⟨χ, hχinj, hχ⟩ := hP (U.image fun a => α i (φ a))
      ⟨_, mem_image_of_mem _ hv, _, mem_image_of_mem _ hw, hvwlab⟩ (by
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        obtain ⟨e', he', heU', hae, hbe⟩ := hU a ha b hb (by rintro rfl; exact hxy rfl)
        rcases hsplit e' he' heU' with h | h
        · exact absurd (h a hae b hbe) hxy
        · exact ⟨_, h.1, mem_image_of_mem _ hae, mem_image_of_mem _ hbe⟩)
    have hrec : ∀ x : Λ, ∃ ψ : W → Fin r → V, Set.InjOn ψ (U.filter fun a => α i (φ a) = x) ∧
        ∀ e ∈ H.edges, e ⊆ (U.filter fun a => α i (φ a) = x) →
          e.image ψ ∈ (F.lexPower r).edges := by
      intro x
      refine ih _ (insert i C) ?_ (by rw [card_insert_of_notMem hiC]; omega) ?_
      · intro a ha b hb hab
        rw [mem_filter] at ha hb
        obtain ⟨e', he', heU', hae, hbe⟩ := hU a ha.1 b hb.1 hab
        refine ⟨e', he', fun c hc => mem_filter.mpr ⟨heU' hc, ?_⟩, hae, hbe⟩
        rcases hsplit e' he' heU' with h | h
        · exact (h c hc a hae).trans ha.2
        · exact absurd (h.2 hae hbe (ha.2.trans hb.2.symm)) hab
      · intro j hj a ha b hb
        rw [mem_filter] at ha hb
        rcases mem_insert.mp hj with rfl | hj
        · exact ⟨hone a ha.1 b hb.1, ha.2.trans hb.2.symm⟩
        · exact hsame j hj a ha.1 b hb.1
    choose ψ hψinj hψ using hrec
    let Ψ : W → Fin (r + 1) → V := fun u => Fin.cons (χ (α i (φ u))) (ψ (α i (φ u)) u)
    have hΨinj : Set.InjOn Ψ U := by
      intro a ha b hb hab
      have h0 : χ (α i (φ a)) = χ (α i (φ b)) := by simpa [Ψ] using congrFun hab 0
      have hl : α i (φ a) = α i (φ b) := hχinj (by simpa using ⟨a, ha, rfl⟩)
        (by simpa using ⟨b, hb, rfl⟩) h0
      refine hψinj (α i (φ b)) (by simpa using ⟨ha, hl⟩) (by simpa using hb) ?_
      funext j
      have := congrFun hab j.succ
      simpa [Ψ, hl] using this
    refine ⟨Ψ, hΨinj, fun e he heU => ?_⟩
    have hcard : #(e.image Ψ) = d := by
      rw [card_image_of_injOn (hΨinj.mono (by exact_mod_cast heU)), H.card_edge e he]
    rw [DGraph.mem_lexPower]
    rcases hsplit e he heU with h | h
    · -- all labels equal: the edge lies in one part
      obtain ⟨a₀, ha₀⟩ : e.Nonempty := card_pos.mp (by rw [H.card_edge e he]; omega)
      have hpart : e ⊆ (U.filter fun a => α i (φ a) = α i (φ a₀)) := fun c hc =>
        mem_filter.mpr ⟨heU hc, h c hc a₀ ha₀⟩
      obtain ⟨j, hj, -, hjF⟩ := DGraph.mem_lexPower.mp (hψ _ e he hpart)
      refine ⟨j.succ, ?_, hcard, ?_⟩
      · intro x hx y hy t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        refine Fin.cases ?_ (fun t ht => ?_) t ht
        · simp [Ψ, h a ha b hb]
        · have := hj _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) t
            (Fin.succ_lt_succ_iff.mp ht)
          simpa [Ψ, h a ha a₀ ha₀, h b hb a₀ ha₀] using this
      · rw [image_image] at hjF ⊢
        convert hjF using 1
        refine image_congr fun a ha => ?_
        simp [Ψ, h a ha a₀ ha₀]
    · -- the labels form an edge of `P`
      refine ⟨0, fun x _ y _ t ht => absurd ht (Fin.not_lt_zero t), hcard, ?_⟩
      have := hχ _ h.1 (image_subset_image heU)
      rw [image_image] at this ⊢
      convert this using 1
      exact image_congr fun a _ => by simp [Ψ]

/-- The construction does not contain `H` if `H` covers pairs and is not contained in
`F^{∘(k-1)}`. -/
lemma construction_not_contains [Nonempty V] [Finite W] {P : DGraph d Λ}
    {β : Fin L → Fin n → Fin m} {α : Fin L → Fin n → Λ} {T : Fin L → Fin m → Fin m → Prop}
    {F : DGraph d V} {H : DGraph d W} (hd : 2 ≤ d)
    (hT : ∀ i b b', T i b b' → ¬ T i b' b)
    (hβ : ∀ v w, v ≠ w → #{i | β i v = β i w} < k + 1)
    (hP : ∀ S : Finset Λ, (∃ x ∈ S, ∃ y ∈ S, x ≠ y) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ e ∈ P.edges, x ∈ e ∧ y ∈ e) →
      ∃ φ : Λ → V, Set.InjOn φ S ∧ ∀ [DecidableEq V], ∀ e ∈ P.edges, e ⊆ S → e.image φ ∈ F.edges)
    (hcov : H.CoversPairs) (hH : ¬ (F.lexPower k).Contains H) :
    ¬ (construction P β α T).Contains H := by
  classical
  have := Fintype.ofFinite W
  rintro ⟨φ, hφ⟩
  obtain ⟨ψ, hψ, hedge⟩ := exists_word_map hd hT hβ hP φ hφ k univ ∅
    (fun u _ v _ huv => by
      obtain ⟨e, he, h1, h2⟩ := hcov u v huv
      exact ⟨e, he, subset_univ _, h1, h2⟩) (by simp) (by simp)
  refine hH ⟨⟨ψ, fun a b h => hψ (by simp) (by simp) h⟩, fun e he => ?_⟩
  rw [map_eq_image]
  exact hedge e he (subset_univ _)

end ErdosRogers
