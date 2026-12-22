import ErdosRogers.Counting

/-! # Tournaments (Lemma 4.1) -/

open Finset

namespace ErdosRogers

/-- The oriented graph on the buckets of coordinate `i` given by the bits `ω`. -/
def arc {L m : ℕ} (ω : Fin L × Fin m × Fin m → Bool) (i : Fin L) (b b' : Fin m) : Prop :=
  (b < b' ∧ ω (i, b, b') = true) ∨ (b' < b ∧ ω (i, b', b) = false)

lemma arc_asymm {L m : ℕ} {ω : Fin L × Fin m × Fin m → Bool} {i : Fin L} {b b' : Fin m}
    (h : arc ω i b b') : ¬ arc ω i b' b := by
  rintro (h' | h') <;> rcases h with h | h
  · exact absurd h.1 h'.1.asymm
  · rw [h'.2] at h; simp at h
  · rw [h'.2] at h; simp at h
  · exact absurd h.1 h'.1.asymm

/-- **Lemma 4.1.** Fix all buckets `β`. There are tournaments `T i` such that the following holds
for every set `J` of coordinates and all sequences `A l` of `q p` vertices, `l < q`. If the vertices
`A l s` lie in different buckets of each coordinate in `J`, then one can choose a vertex `A l (s l)`
from every sequence such that all arcs in the coordinates of `J` go from smaller to larger ones. -/
lemma exists_tournament {L m n q p : ℕ} (β : Fin L → Fin n → Fin m)
    (hp : (2 : ℝ) ^ L * n ^ (q * p * q) * (1 - 1 / 2 ^ (L * q ^ 2)) ^ (p ^ 2) < 1) :
    ∃ T : Fin L → Fin m → Fin m → Prop, (∀ i b b', T i b b' → ¬ T i b' b) ∧
      ∀ (J : Finset (Fin L)) (A : Fin q → Fin (q * p) → Fin n),
        (∀ j ∈ J, Function.Injective fun u : Fin q × Fin (q * p) => β j (A u.1 u.2)) →
        ∃ s : Fin q → Fin (q * p), ∀ j ∈ J, ∀ l l', A l (s l) < A l' (s l') →
          T j (β j (A l (s l))) (β j (A l' (s l'))) := by
  classical
  -- a family of choices, no two of which have two vertices in common
  have hlt : ∀ (z : Fin p × Fin p) (l : Fin q), z.1.1 + l.1 * z.2.1 < q * p := by
    intro z l
    calc z.1.1 + l.1 * z.2.1 < p + l.1 * p := by
          have := z.1.2
          have := Nat.mul_le_mul_left l.1 z.2.2.le
          omega
      _ = (l.1 + 1) * p := by ring
      _ ≤ q * p := Nat.mul_le_mul_right _ l.2
  let s : Fin p × Fin p → Fin q → Fin (q * p) := fun z l => ⟨z.1.1 + l.1 * z.2.1, hlt z l⟩
  have hs : ∀ z z' l l', l ≠ l' → s z l = s z' l → s z l' = s z' l' → z = z' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ l l' hll h1 h2
    simp only [s, Fin.mk.injEq] at h1 h2
    have h3 : ((l : ℤ) - l') * ((y : ℤ) - y') = 0 := by
      have h1' : (x : ℤ) + l * y = x' + l * y' := by exact_mod_cast h1
      have h2' : (x : ℤ) + l' * y = x' + l' * y' := by exact_mod_cast h2
      linear_combination h1' - h2'
    have h4 : (y : ℤ) - y' = 0 := by
      refine (mul_eq_zero.mp h3).resolve_left fun h => hll ?_
      apply Fin.ext
      exact_mod_cast sub_eq_zero.mp h
    have hy : y = y' := Fin.ext (by exact_mod_cast sub_eq_zero.mp h4)
    subst hy
    have hx : x = x' := Fin.ext (by omega)
    rw [hx]
  let I := Finset (Fin L) × (Fin q → Fin (q * p) → Fin n)
  -- the bits used by one choice, and their required values
  let B : I → Fin p × Fin p → Finset (Fin L × Fin m × Fin m) := fun i z =>
    ((i.1 ×ˢ (univ : Finset (Fin q × Fin q))).image fun u =>
      (u.1, β u.1 (i.2 u.2.1 (s z u.2.1)), β u.1 (i.2 u.2.2 (s z u.2.2)))).filter
      fun x => x.2.1 < x.2.2
  let g : I → Fin p × Fin p → Fin L × Fin m × Fin m → Bool := fun i z x => decide
    (∃ l l', β x.1 (i.2 l (s z l)) = x.2.1 ∧ β x.1 (i.2 l' (s z l')) = x.2.2 ∧
      i.2 l (s z l) < i.2 l' (s z l'))
  let valid : I → Prop := fun i =>
    ∀ j ∈ i.1, Function.Injective fun u : Fin q × Fin (q * p) => β j (i.2 u.1 u.2)
  let bad : I → Finset (Fin L × Fin m × Fin m → Bool) := fun i =>
    if valid i then univ.filter fun ω => ∀ z ∈ (univ : Finset (Fin p × Fin p)), ∃ x ∈ B i z,
      ω x ≠ g i z x else ∅
  have hbad : ∀ i, (#(bad i) : ℝ)
      ≤ (1 - 1 / 2 ^ (L * q ^ 2)) ^ (p ^ 2) * Fintype.card (Fin L × Fin m × Fin m → Bool) := by
    intro i
    have hnn : (0 : ℝ) ≤ 1 - 1 / 2 ^ (L * q ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    simp only [bad]
    split_ifs with hv
    · have := card_avoid_le (B i) (g i) (L * q ^ 2) univ ?_ ?_
      · simpa [Fintype.card_prod, sq] using this
      · intro z _
        refine (card_filter_le _ _).trans (card_image_le.trans ?_)
        rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
      · intro z _ z' _ hne
        rw [disjoint_left]
        rintro ⟨j, b, b'⟩ hx hx'
        simp only [B, mem_filter, mem_image, mem_product, mem_univ, and_true] at hx hx'
        obtain ⟨⟨⟨j1, l, l'⟩, hj, e⟩, hbb⟩ := hx
        obtain ⟨⟨⟨j2, l1, l1'⟩, -, e'⟩, -⟩ := hx'
        simp only [Prod.mk.injEq] at e e' hj
        obtain ⟨rfl, h1, h2⟩ := e
        obtain ⟨rfl, h1', h2'⟩ := e'
        have e1 := hv _ hj (a₁ := (l, s z l)) (a₂ := (l1, s z' l1)) (h1.trans h1'.symm)
        have e2 := hv _ hj (a₁ := (l', s z l')) (a₂ := (l1', s z' l1')) (h2.trans h2'.symm)
        simp only [Prod.mk.injEq] at e1 e2
        obtain ⟨rfl, e1⟩ := e1
        obtain ⟨rfl, e2⟩ := e2
        refine hne (hs z z' l l' ?_ e1 e2)
        rintro rfl
        rw [← h1, ← h2] at hbb
        exact lt_irrefl _ hbb
    · simp only [card_empty, Nat.cast_zero]; positivity
  have hex : ∃ ω : Fin L × Fin m × Fin m → Bool, ω ∉ univ.biUnion bad := by
    by_contra! hcon
    have h1 : Fintype.card (Fin L × Fin m × Fin m → Bool) ≤ ∑ i, #(bad i) := by
      rw [← card_univ]
      exact (card_le_card fun ω _ => hcon ω).trans card_biUnion_le
    have hT : (0 : ℝ) < Fintype.card (Fin L × Fin m × Fin m → Bool) := by exact_mod_cast Fintype.card_pos
    have h2 : (Fintype.card (Fin L × Fin m × Fin m → Bool) : ℝ) ≤ (Fintype.card I : ℝ) *
        ((1 - 1 / 2 ^ (L * q ^ 2)) ^ (p ^ 2) * Fintype.card (Fin L × Fin m × Fin m → Bool)) := by
      calc (Fintype.card (Fin L × Fin m × Fin m → Bool) : ℝ) ≤ ∑ i, (#(bad i) : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _i : I, ((1 - 1 / 2 ^ (L * q ^ 2)) ^ (p ^ 2) * Fintype.card (Fin L × Fin m × Fin m → Bool) : ℝ) :=
            sum_le_sum fun i _ => hbad i
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
    have h3 : (Fintype.card I : ℝ) = 2 ^ L * n ^ (q * p * q) := by
      simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
      push_cast
      ring
    rw [h3] at h2
    nlinarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨arc ω, fun i b b' h => arc_asymm h, fun J A hA => ?_⟩
  have hnot : ω ∉ bad (J, A) := fun h => hω (mem_biUnion.mpr ⟨_, mem_univ _, h⟩)
  have hvalid : valid (J, A) := hA
  simp only [bad, ite_eq_left hvalid, mem_filter, mem_univ, true_and, forall_const] at hnot
  push Not at hnot
  obtain ⟨z, hz⟩ := hnot
  refine ⟨s z, fun j hj l l' hll => ?_⟩
  have hinj : ∀ a b, β j (A a (s z a)) = β j (A b (s z b)) → a = b := fun a b h => by
    have := hA j hj (a₁ := (a, s z a)) (a₂ := (b, s z b)) h
    exact (Prod.mk.inj this).1
  have hne : β j (A l (s z l)) ≠ β j (A l' (s z l')) := fun h => by
    obtain rfl := hinj _ _ h
    exact lt_irrefl _ hll
  have hmem : ∀ a b, β j (A a (s z a)) < β j (A b (s z b)) →
      (j, β j (A a (s z a)), β j (A b (s z b))) ∈ B (J, A) z := by
    intro a b hab
    simp only [B, mem_filter, mem_image, mem_product, mem_univ, and_true, Prod.mk.injEq,
      Prod.exists]
    exact ⟨⟨j, a, b, hj, rfl, rfl, rfl⟩, hab⟩
  rcases lt_or_gt_of_ne hne with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [hz _ (hmem _ _ h)]
    simp only [g, decide_eq_true_eq]
    exact ⟨l, l', rfl, rfl, hll⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [hz _ (hmem _ _ h)]
    simp only [g, decide_eq_false_iff_not]
    rintro ⟨a, b, ha, hb, hab⟩
    obtain rfl := hinj _ _ ha
    obtain rfl := hinj _ _ hb
    exact absurd hab hll.asymm

end ErdosRogers
