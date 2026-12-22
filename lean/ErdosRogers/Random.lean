import ErdosRogers.Counting

/-! # Random buckets and labels

The random choices of Lemmas 4.2, 4.3 and 4.4. The number of coordinates is `L = 32 l`. -/

open Finset

namespace ErdosRogers

/-- A union bound over all sets `Y` of at least `y₀` vertices and over at most `p ^ y₀` further
parameters `j`. -/
lemma card_biUnion_le_third {V J Ω : Type*} [Fintype V] [DecidableEq V] [Fintype J] [Fintype Ω]
    [DecidableEq Ω] (bad : Finset V × J → Finset Ω) {p l y₀ : ℕ} {E : ℝ} (hE : 0 ≤ E) (hp : 1 ≤ p)
    (hy₀ : 1 ≤ y₀) (hJ : (Fintype.card J : ℝ) ≤ p ^ y₀)
    (hsmall : ∀ Y j, #Y < y₀ → bad (Y, j) = ∅)
    (hbad : ∀ Y j, y₀ ≤ #Y → (#(bad (Y, j)) : ℝ) * p ^ (l * #Y) ≤ E ^ #Y * Fintype.card Ω)
    (hr : p * E / p ^ l * Fintype.card V ≤ 1 / 4) :
    (#(univ.biUnion bad) : ℝ) ≤ Fintype.card Ω / 3 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ∀ Y, (∑ j, (#(bad (Y, j)) : ℝ))
      ≤ if Y.Nonempty then (p * E / p ^ l) ^ #Y * Fintype.card Ω else 0 := by
    intro Y
    by_cases hY : #Y < y₀
    · rw [sum_eq_zero fun j _ => by rw [hsmall Y j hY]; simp]
      split_ifs <;> positivity
    · push Not at hY
      rw [ite_eq_left (card_pos.mp (by omega))]
      calc (∑ j, (#(bad (Y, j)) : ℝ))
          ≤ ∑ _j : J, E ^ #Y * Fintype.card Ω / p ^ (l * #Y) :=
            sum_le_sum fun j _ => (le_div_iff₀ (by positivity)).mpr (hbad Y j hY)
        _ = Fintype.card J * (E ^ #Y * Fintype.card Ω / p ^ (l * #Y)) := by
            rw [sum_const, nsmul_eq_mul, card_univ]
        _ ≤ p ^ #Y * (E ^ #Y * Fintype.card Ω / p ^ (l * #Y)) := by
            gcongr
            exact hJ.trans (pow_le_pow_right₀ (by exact_mod_cast hp) hY)
        _ = _ := by rw [div_pow, mul_pow, pow_mul]; ring
  calc (#(univ.biUnion bad) : ℝ) ≤ ∑ i, (#(bad i) : ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ Y, ∑ j, (#(bad (Y, j)) : ℝ) := Fintype.sum_prod_type _
    _ ≤ ∑ Y : Finset V, if Y.Nonempty then (p * E / p ^ l) ^ #Y * Fintype.card Ω else 0 :=
        sum_le_sum fun Y _ => h1 Y
    _ = (∑ Y : Finset V with Y.Nonempty, (p * E / p ^ l) ^ #Y) * Fintype.card Ω := by
        rw [← sum_filter, sum_mul]
    _ ≤ 1 / 3 * Fintype.card Ω := by
        gcongr
        exact sum_pow_card_le (by positivity) hr
    _ = _ := by ring

/-- A set of at most `s` elements is covered by a list of length `s`. -/
lemma exists_list {X : Type*} [Nonempty X] (A : Finset X) {s : ℕ} (h : #A ≤ s) :
    ∃ c : Fin s → X, ∀ a ∈ A, ∃ i, c i = a := by
  classical
  refine ⟨fun i => if h : i.1 < #A then A.equivFin.symm ⟨i, h⟩ else Classical.arbitrary X,
    fun a ha => ?_⟩
  refine ⟨⟨A.equivFin ⟨a, ha⟩, (Fin.is_lt _).trans_le h⟩, ?_⟩
  simp

/-- **Lemma 4.2 and the union bound of Lemma 4.3.** There are buckets `β` such that no two vertices
agree in `k` or more coordinates, and such that the following holds for every set `Y` of at least
`y₀` vertices, all disjoint sets `I₁`, `I₂` of coordinates with those in `I₂` diffuse on `Y`, and
all lists `S i j b` of at most `p⁵` buckets. There are fewer than `l |Y|` hits, that is, pairs
`(i, v) ∈ I₁ × Y` with `β j v ∈ S i j (β i v)` for some `j ∈ I₂`. -/
lemma exists_buckets {L l k p m n y₀ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 1 ≤ p) (hy₀ : 1 ≤ y₀)
    (h1 : 12 * n * Real.exp L ≤ (m : ℝ) ^ k)
    (h2 : (4 : ℝ) ^ L * m ^ (p ^ 5 * m * L * L) ≤ p ^ y₀)
    (h3 : p * Real.exp (L ^ 2) / p ^ l * (2 * n : ℕ) ≤ 1 / 4) :
    ∃ β : Fin L → Fin n → Fin m, (∀ v w, v ≠ w → #{i | β i v = β i w} < k) ∧
      ∀ Y : Finset (Fin n), y₀ ≤ #Y → ∀ I₁ I₂ : Finset (Fin L), Disjoint I₁ I₂ →
        (∀ j ∈ I₂, ∀ b, p ^ 6 * #{v ∈ Y | β j v = b} ≤ #Y) →
        ∀ S : Fin L → Fin L → Fin m → Finset (Fin m), (∀ i j b, #(S i j b) ≤ p ^ 5) →
          #{u ∈ I₁ ×ˢ Y | ∃ j ∈ I₂, β j u.2 ∈ S u.1 j (β u.1 u.2)} < l * #Y := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : NeZero m := ⟨by omega⟩
  let V := Fin (2 * n)
  let Ω := Fin L × V → Fin m
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  -- pairs that agree in `k` coordinates
  let agree : V × V → Finset Ω := fun x =>
    if x.1 = x.2 then ∅ else univ.filter fun β => k ≤ #{i | β (i, x.1) = β (i, x.2)}
  have hagree : ∀ x, (#(agree x) : ℝ) * m ^ k ≤ Real.exp L * Fintype.card Ω := by
    rintro ⟨v, w⟩
    simp only [agree]
    split_ifs with hvw
    · simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
    let A : Ω → Fin L × V → Finset (Fin m) := fun β u => if u.2 = v then {β (u.1, w)} else ∅
    have := card_hits_le_of_revealed (fun u : Fin L × V => u.2 ≠ v) A k (z := m) (μ := L / m)
      (by exact_mod_cast hm) ?_ ?_ ?_
    · rw [mul_div_cancel₀ _ hm0.ne'] at this
      convert this using 6 with β
      refine card_bij (fun i _ => (i, v)) ?_ ?_ ?_
      · intro i hi
        simpa [A] using hi
      · intro i _ j _ h
        exact (Prod.mk.inj h).1
      · rintro ⟨i, x⟩ hx
        simp only [mem_filter, mem_univ, true_and, A] at hx
        split_ifs at hx with h
        · subst h
          exact ⟨i, by simpa using hx, rfl⟩
        · simp at hx
    · intro β
      rw [Fintype.card_fin, mul_div_cancel₀ _ hm0.ne', Fintype.sum_prod_type]
      have : ∀ i : Fin L, ∑ x : V, (#(A β (i, x)) : ℝ) = 1 := by
        intro i
        rw [sum_eq_single v]
        · simp [A]
        · intro b _ hb; simp [A, hb]
        · simp
      simp [this]
    · intro β u hu
      simp [A, hu]
    · intro β β' h
      funext u
      simp only [A]
      split_ifs
      · rw [h (u.1, w) (fun h => hvw h.symm)]
      · rfl
  -- sets with many hits
  let J := Finset (Fin L) × Finset (Fin L) × (Fin L → Fin L → Fin m → Fin (p ^ 5) → Fin m)
  let diffuse : Finset V → Finset (Fin L) → Ω → Prop := fun Y I₂ β =>
    ∀ j ∈ I₂, ∀ b, p ^ 6 * #{v ∈ Y | β (j, v) = b} ≤ #Y
  let A : Finset V → J → Ω → Fin L × V → Finset (Fin m) := fun Y j β u =>
    if u.1 ∉ j.2.1 ∧ u.2 ∈ Y ∧ diffuse Y j.2.1 β then
      univ.filter fun b => ∃ i ∈ j.2.1, ∃ c, j.2.2 u.1 i b c = β (i, u.2) else ∅
  let bad : Finset V × J → Finset Ω := fun x =>
    if y₀ ≤ #x.1 then univ.filter fun β => l * #x.1 ≤ #{u | β u ∈ A x.1 x.2 β u} else ∅
  have hsum : ∀ Y j β, (∑ u, (#(A Y j β u) : ℝ)) ≤ m * (L ^ 2 * #Y / p) := by
    intro Y j β
    by_cases hd : diffuse Y j.2.1 β
    · have e1 : ∀ u : Fin L × V, #(A Y j β u) ≤ if u.2 ∈ Y then
          ∑ b, ∑ i ∈ j.2.1, ∑ c, (if β (i, u.2) = j.2.2 u.1 i b c then 1 else 0) else 0 := by
        intro u
        simp only [A]
        by_cases hu : u.1 ∉ j.2.1 ∧ u.2 ∈ Y ∧ diffuse Y j.2.1 β
        · rw [ite_eq_left hu, ite_eq_left hu.2.1, card_filter]
          refine sum_le_sum fun b _ => ?_
          split_ifs with h
          · obtain ⟨i, hi, c, hc⟩ := h
            calc 1 = (if β (i, u.2) = j.2.2 u.1 i b c then 1 else 0) := by rw [ite_eq_left hc.symm]
              _ ≤ ∑ c, (if β (i, u.2) = j.2.2 u.1 i b c then 1 else 0) :=
                  single_le_sum (f := fun c => if β (i, u.2) = j.2.2 u.1 i b c then 1 else 0)
                    (fun _ _ => Nat.zero_le _) (mem_univ c)
              _ ≤ _ := single_le_sum
                  (f := fun i => ∑ c, if β (i, u.2) = j.2.2 u.1 i b c then 1 else 0)
                    (fun _ _ => Nat.zero_le _) hi
          · exact Nat.zero_le _
        · rw [ite_eq_right hu, card_empty]; exact Nat.zero_le _
      have e2 : p ^ 6 * ∑ u, #(A Y j β u) ≤ L * (m * (L * (p ^ 5 * #Y))) := by
        calc p ^ 6 * ∑ u, #(A Y j β u)
            ≤ p ^ 6 * ∑ u : Fin L × V, if u.2 ∈ Y then
              ∑ b, ∑ i ∈ j.2.1, ∑ c, (if β (i, u.2) = j.2.2 u.1 i b c then 1 else 0) else 0 :=
              Nat.mul_le_mul_left _ (sum_le_sum fun u _ => e1 u)
          _ = ∑ a : Fin L, ∑ b : Fin m, ∑ i ∈ j.2.1, ∑ c : Fin (p ^ 5),
                p ^ 6 * #{v ∈ Y | β (i, v) = j.2.2 a i b c} := by
              rw [Fintype.sum_prod_type, mul_sum]
              refine sum_congr rfl fun a _ => ?_
              rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_comm, mul_sum]
              refine sum_congr rfl fun b _ => ?_
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun c _ => ?_
              rw [card_filter]
          _ ≤ ∑ a : Fin L, ∑ b : Fin m, ∑ i ∈ j.2.1, ∑ c : Fin (p ^ 5), #Y := by
              gcongr with a _ b _ i hi c _
              exact hd i hi _
          _ ≤ _ := by
              simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
              gcongr
              exact (card_le_univ _).trans (by simp)
      have e3 : (p : ℝ) ^ 6 * ∑ u, (#(A Y j β u) : ℝ) ≤ L * (m * (L * (p ^ 5 * #Y))) := by
        exact_mod_cast e2
      rw [← mul_div_assoc, le_div_iff₀ hp0]
      have h5 : (0 : ℝ) < p ^ 5 := by positivity
      refine le_of_mul_le_mul_left ?_ h5
      linarith
    · have : ∀ u, A Y j β u = ∅ := fun u => ite_eq_right fun h => hd h.2.2
      simp only [this, card_empty, Nat.cast_zero, sum_const_zero]
      positivity
  have hbadcard : (#(univ.biUnion bad) : ℝ) ≤ Fintype.card Ω / 3 := by
    refine card_biUnion_le_third bad (E := Real.exp (L ^ 2)) (l := l) (y₀ := y₀) (Real.exp_pos _).le hp hy₀
      ?_ ?_ ?_ (by simpa [V] using h3)
    · refine le_trans (le_of_eq ?_) h2
      simp only [J, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring
    · intro Y j hY
      exact ite_eq_right (by simpa using hY)
    · intro Y j hY
      simp only [bad, ite_eq_left hY]
      have := card_hits_le_of_revealed (fun u : Fin L × V => u.1 ∈ j.2.1) (A Y j) (l * #Y) (z := p)
        (μ := L ^ 2 * #Y / p) (by exact_mod_cast hp)
        (fun β => by rw [Fintype.card_fin]; exact hsum Y j β)
        (fun β u hu => ite_eq_right fun h => h.1 hu) ?_
      · rw [mul_div_cancel₀ _ hp0.ne'] at this
        rw [← Real.exp_natCast_mul, mul_comm (#Y : ℝ)]
        exact this
      · intro β β' h
        have hd : diffuse Y j.2.1 β ↔ diffuse Y j.2.1 β' := by
          simp only [diffuse]
          refine forall₂_congr fun i hi => forall_congr' fun b => ?_
          rw [filter_congr fun v _ => by rw [h (i, v) hi]]
        funext u
        simp only [A, hd]
        congr 1
        ext b
        simp only [mem_filter, mem_univ, true_and]
        exact exists_congr fun i => and_congr_right fun hi => by rw [h (i, u.2) hi]
  -- a good choice exists
  have hex : ∃ β : Ω, β ∉ univ.biUnion bad ∧ #{x : V × V | β ∈ agree x} ≤ n := by
    by_contra! hcon
    have c1 : Fintype.card Ω ≤ #(univ.biUnion bad) + #{β : Ω | n < #{x : V × V | β ∈ agree x}} := by
      rw [← card_univ]
      refine (card_le_card fun β _ => ?_).trans (card_union_le _ _)
      by_cases hβ : β ∈ univ.biUnion bad
      · exact mem_union_left _ hβ
      · exact mem_union_right _ (by simpa using hcon β hβ)
    have c2 : #{β : Ω | n < #{x : V × V | β ∈ agree x}} * n ≤ ∑ x, #(agree x) := by
      calc #{β : Ω | n < #{x : V × V | β ∈ agree x}} * n
          ≤ ∑ β : Ω with n < #{x : V × V | β ∈ agree x}, #{x : V × V | β ∈ agree x} := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun β hβ => (mem_filter.mp hβ).2.le
        _ ≤ ∑ β : Ω, #{x : V × V | β ∈ agree x} :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ = ∑ x, #(agree x) := by
            simp only [card_filter]
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            simp
    have c3 : (∑ x, (#(agree x) : ℝ)) * m ^ k ≤ (2 * n) ^ 2 * (Real.exp L * Fintype.card Ω) := by
      rw [sum_mul]
      refine (sum_le_sum fun x _ => hagree x).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
      push_cast; ring
    have c4 : (#{β : Ω | n < #{x : V × V | β ∈ agree x}} : ℝ) ≤ Fintype.card Ω / 3 := by
      have c2' : (#{β : Ω | n < #{x : V × V | β ∈ agree x}} : ℝ) * n ≤ ∑ x, (#(agree x) : ℝ) := by
        exact_mod_cast c2
      set a : ℝ := (#{β : Ω | n < #{x : V × V | β ∈ agree x}} : ℝ)
      have ha : 0 ≤ a := by positivity
      have hexp := Real.exp_pos (L : ℝ)
      have c5 : a * n * (12 * n * Real.exp L) ≤ (2 * n) ^ 2 * (Real.exp L * Fintype.card Ω) := by
        calc a * n * (12 * n * Real.exp L) ≤ a * n * m ^ k := by gcongr
          _ ≤ (∑ x, (#(agree x) : ℝ)) * m ^ k := by gcongr
          _ ≤ _ := c3
      have c6 : (4 * n ^ 2 * Real.exp L) * (3 * a) ≤ (4 * n ^ 2 * Real.exp L) * Fintype.card Ω := by
        linarith
      have := le_of_mul_le_mul_left c6 (by positivity)
      linarith
    have c1' : (Fintype.card Ω : ℝ) ≤ #(univ.biUnion bad)
        + #{β : Ω | n < #{x : V × V | β ∈ agree x}} := by exact_mod_cast c1
    linarith
  obtain ⟨β, hβ, hpairs⟩ := hex
  -- delete one vertex of every pair that agrees too often
  let D : Finset V := univ \ ({x : V × V | β ∈ agree x} : Finset _).image Prod.fst
  have hD : n ≤ #D := by
    have h1 : #(({x : V × V | β ∈ agree x} : Finset _).image Prod.fst) ≤ n :=
      card_image_le.trans hpairs
    have h2 := le_card_sdiff (({x : V × V | β ∈ agree x} : Finset _).image Prod.fst) univ
    rw [card_univ, Fintype.card_fin] at h2
    simp only [D]
    omega
  obtain ⟨D', hD', hDc⟩ := exists_subset_card_eq hD
  let e : Fin n ↪ V := (D'.orderEmbOfFin hDc).toEmbedding
  have heD : ∀ v, e v ∈ D := fun v => hD' (orderEmbOfFin_mem _ _ _)
  refine ⟨fun i v => β (i, e v), fun v w hvw => ?_, fun Y hY I₁ I₂ hI hdiff S hS => ?_⟩
  · by_contra! hk
    have h1 := heD v
    simp only [D, mem_sdiff, mem_univ, true_and, mem_image, mem_filter, Prod.exists,
      exists_and_right, exists_eq_right, not_exists] at h1
    apply h1 (e w)
    have hne : e v ≠ e w := e.injective.ne hvw
    simp only [agree, ite_eq_right hne, mem_filter, mem_univ, true_and]
    exact hk
  · choose σ hσ using fun i j b => exists_list (S i j b) (hS i j b)
    by_contra! hcon
    apply hβ
    refine mem_biUnion.mpr ⟨(Y.map e, I₁, I₂, σ), mem_univ _, ?_⟩
    simp only [bad, card_map, ite_eq_left hY, mem_filter, mem_univ, true_and]
    refine hcon.trans ?_
    refine card_le_card_of_injOn (fun u => (u.1, e u.2)) ?_ ?_
    · rintro ⟨i, v⟩ hu
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hu
      obtain ⟨⟨hi, hv⟩, j, hj, hS'⟩ := hu
      have hd : diffuse (Y.map e) I₂ β := by
        intro j hj b
        rw [card_map, filter_map, card_map]
        exact hdiff j hj b
      have hc : (i ∉ I₂ ∧ e v ∈ Y.map e ∧ diffuse (Y.map e) I₂ β) :=
        ⟨disjoint_left.mp hI hi, mem_map_of_mem _ hv, hd⟩
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, A, ite_eq_left hc, mem_filter]
      exact ⟨j, hj, hσ _ _ _ _ hS'⟩
    · rintro ⟨i, v⟩ _ ⟨j, w⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, e.injective h.2⟩

/-- **The union bound of Lemma 4.4.** Fix all buckets `β`. There are labels `α` such that, for every
set `Y` of at least `y₀` vertices and all sets `S i b` of at most `s` labels, fewer than `l |Y|`
pairs `(i, v)` with `v ∈ Y` satisfy `α i v ∈ S i (β i v)`. -/
lemma exists_labels {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {L l p m n y₀ s K : ℕ}
    (β : Fin L → Fin n → Fin m) (hp : 1 ≤ p) (hy₀ : 1 ≤ y₀) (hs : s * p ≤ K * Fintype.card X)
    (h2 : (2 : ℝ) ^ (Fintype.card X * m * L) ≤ p ^ y₀)
    (h3 : p * Real.exp (L * K) / p ^ l * n ≤ 1 / 4) :
    ∃ α : Fin L → Fin n → X, ∀ Y : Finset (Fin n), y₀ ≤ #Y →
      ∀ S : Fin L → Fin m → Finset X, (∀ i b, #(S i b) ≤ s) →
        #{u ∈ univ ×ˢ Y | α u.1 u.2 ∈ S u.1 (β u.1 u.2)} < l * #Y := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  let Ω := Fin L × Fin n → X
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let J := Fin L → Fin m → Finset X
  let A : Finset (Fin n) → J → Fin L × Fin n → Finset X := fun Y S u =>
    if u.2 ∈ Y then S u.1 (β u.1 u.2) else ∅
  let bad : Finset (Fin n) × J → Finset Ω := fun x =>
    if y₀ ≤ #x.1 ∧ ∀ i b, #(x.2 i b) ≤ s then
      univ.filter fun α => l * #x.1 ≤ #{u | α u ∈ A x.1 x.2 u} else ∅
  have hbadcard : (#(univ.biUnion bad) : ℝ) ≤ Fintype.card Ω / 3 := by
    refine card_biUnion_le_third bad (E := Real.exp (L * K)) (l := l) (y₀ := y₀) (Real.exp_pos _).le hp hy₀
      ?_ ?_ ?_ (by simpa using h3)
    · refine le_trans (le_of_eq ?_) h2
      simp only [J, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_assoc]
    · intro Y S hY
      exact ite_eq_right fun h => absurd h.1 (by simpa using hY)
    · intro Y S hY
      simp only [bad]
      split_ifs with h
      · have := card_hits_le (A Y S) (l * #Y) (z := p) (μ := L * K * #Y / p)
          (by exact_mod_cast hp) ?_
        · rw [mul_div_cancel₀ _ hp0.ne'] at this
          rw [← Real.exp_natCast_mul, mul_comm (#Y : ℝ)]
          exact this
        · rw [← mul_div_assoc, le_div_iff₀ hp0]
          have e1 : ∑ u, #(A Y S u) ≤ L * (#Y * s) := by
            rw [Fintype.sum_prod_type]
            calc ∑ i : Fin L, ∑ v, #(A Y S (i, v)) ≤ ∑ _i : Fin L, #Y * s := by
                  refine sum_le_sum fun i _ => ?_
                  calc ∑ v, #(A Y S (i, v)) ≤ ∑ v : Fin n, if v ∈ Y then s else 0 := by
                        refine sum_le_sum fun v _ => ?_
                        simp only [A]
                        split_ifs
                        · exact h.2 _ _
                        · simp
                    _ = #Y * s := by simp
              _ = _ := by simp
          have e2 : (∑ u, #(A Y S u)) * p ≤ Fintype.card X * (L * K * #Y) := by
            calc (∑ u, #(A Y S u)) * p ≤ L * (#Y * s) * p := Nat.mul_le_mul_right _ e1
              _ = L * #Y * (s * p) := by ring
              _ ≤ L * #Y * (K * Fintype.card X) := Nat.mul_le_mul_left _ hs
              _ = _ := by ring
          exact_mod_cast e2
      · simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  have hex : ∃ α : Ω, α ∉ univ.biUnion bad := by
    by_contra! hcon
    have : (univ.biUnion bad) = univ := eq_univ_of_forall hcon
    rw [this, card_univ] at hbadcard
    linarith
  obtain ⟨α, hα⟩ := hex
  refine ⟨fun i v => α (i, v), fun Y hY S hS => ?_⟩
  by_contra! hcon
  apply hα
  refine mem_biUnion.mpr ⟨(Y, S), mem_univ _, ?_⟩
  simp only [bad, ite_eq_left (show y₀ ≤ #Y ∧ ∀ i b, #(S i b) ≤ s from ⟨hY, hS⟩), mem_filter,
    mem_univ, true_and]
  refine hcon.trans (card_le_card fun u hu => ?_)
  simp only [mem_filter, mem_product, mem_univ, true_and] at hu ⊢
  simp only [A, ite_eq_left hu.1]
  exact hu.2

end ErdosRogers
