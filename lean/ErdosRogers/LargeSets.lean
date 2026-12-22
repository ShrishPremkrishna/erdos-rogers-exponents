import ErdosRogers.Construction
import ErdosRogers.Counting
import Mathlib.Combinatorics.Pigeonhole

/-! # Large sets contain the target (Section 4.3 and 4.4, without the random choices) -/

open Finset

namespace ErdosRogers

variable {d L l m n k p y₀ : ℕ} {Λ V : Type*} [DecidableEq Λ]

/-- **Finding `Y`** (Section 4.4). As long as some coordinate is not diffuse, pass to a popular
bucket and a popular label in it. -/
lemma exists_diffuse [Fintype Λ] {β : Fin L → Fin n → Fin m} {α : Fin L → Fin n → Λ}
    (hp : 1 ≤ p) (hΛ : Fintype.card Λ = p ^ 3) (hy₀ : 2 ≤ y₀)
    (hβ : ∀ v w, v ≠ w → #{i | β i v = β i w} < k) (t : ℕ) :
    ∀ (Y : Finset (Fin n)) (I : Finset (Fin L)), #(univ \ I) + t = k → p ^ (9 * t) * y₀ ≤ #Y →
      (∀ i ∉ I, ∀ v ∈ Y, ∀ w ∈ Y, β i v = β i w ∧ α i v = α i w) →
      ∃ Y' ⊆ Y, ∃ I' : Finset (Fin L), L ≤ #I' + k ∧ y₀ ≤ #Y' ∧
        (∀ i ∈ I', ∀ b, p ^ 6 * #{v ∈ Y' | β i v = b} ≤ #Y') ∧
        ∀ i ∉ I', ∀ v ∈ Y', ∀ w ∈ Y', β i v = β i w ∧ α i v = α i w := by
  induction t with
  | zero =>
    intro Y I hI hY hconst
    exfalso
    obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (by simp at hY; omega : 1 < #Y)
    have h1 := hβ v w hvw
    have h2 : #(univ \ I) ≤ #{i | β i v = β i w} := card_le_card fun i hi => by
      simp only [mem_sdiff, mem_univ, true_and, mem_filter] at hi ⊢
      exact (hconst i hi v hv w hw).1
    omega
  | succ t ih =>
    intro Y I hI hY hconst
    have hIc : #(univ \ I) + #I = L := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    by_cases hdiff : ∀ i ∈ I, ∀ b, p ^ 6 * #{v ∈ Y | β i v = b} ≤ #Y
    · refine ⟨Y, Subset.rfl, I, by omega, ?_, hdiff, hconst⟩
      exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hY
    push Not at hdiff
    obtain ⟨i, hi, b, hb⟩ := hdiff
    -- pass to the bucket `b` and its most frequent label `x`
    obtain ⟨x, -, hx⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := {v ∈ Y | β i v = b}) (t := (univ : Finset Λ)) (f := α i) (n := p ^ (9 * t) * y₀)
      (fun _ _ => mem_univ _) (by
        rw [card_univ, hΛ]
        refine Nat.lt_of_mul_lt_mul_left (a := p ^ 6) (lt_of_le_of_lt (le_trans (le_of_eq ?_) hY) hb)
        ring)
    rw [filter_filter] at hx
    obtain ⟨Y', hY', I', h1, h2, h3, h4⟩ := ih {v ∈ Y | β i v = b ∧ α i v = x} (I.erase i) (by
        have : univ \ I.erase i = insert i (univ \ I) := by
          ext j; simp only [mem_sdiff, mem_univ, true_and, mem_erase, mem_insert]; tauto
        rw [this, card_insert_of_notMem (by simp [hi])]
        omega) hx.le (by
        intro j hj v hv w hw
        rw [mem_filter] at hv hw
        by_cases hji : j = i
        · subst hji
          exact ⟨hv.2.1.trans hw.2.1.symm, hv.2.2.trans hw.2.2.symm⟩
        · exact hconst j (fun h => hj (mem_erase.mpr ⟨hji, h⟩)) v hv.1 w hw.1)
    exact ⟨Y', hY'.trans (filter_subset _ _), I', h1, h2, h3, h4⟩

/-- Vertices can be chosen one after the other if each choice excludes few vertices. -/
lemma exists_greedy {σ X : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq X] (C : σ → Finset X)
    (R : X → X → Prop) [DecidableRel R] (E : ℕ) (hR : ∀ v w, R v w → R w v)
    (hE : ∀ s s', ∀ v ∈ C s, #{w ∈ C s' | R v w} ≤ E)
    (hC : ∀ s, Fintype.card σ * E < #(C s)) :
    ∃ f : σ → X, (∀ s, f s ∈ C s) ∧ ∀ s s', s ≠ s' → ¬ R (f s) (f s') := by
  suffices h : ∀ S : Finset σ, ∃ f : σ → X, (∀ s, f s ∈ C s) ∧
      ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ¬ R (f s) (f s') by
    obtain ⟨f, h1, h2⟩ := h univ
    exact ⟨f, h1, fun s s' => h2 s (mem_univ _) s' (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    choose f hf using fun s => card_pos.mp ((Nat.zero_le _).trans_lt (hC s))
    exact ⟨f, hf, by simp⟩
  | insert a S ha ih =>
    obtain ⟨f, hf, hfR⟩ := ih
    have h1 : #(S.biUnion fun s => {w ∈ C a | R (f s) w}) < #(C a) := by
      refine lt_of_le_of_lt ?_ (hC a)
      refine (card_biUnion_le_card_mul _ _ E fun s _ => hE _ _ _ (hf s)).trans ?_
      exact Nat.mul_le_mul_right _ (card_le_univ _)
    obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card h1
    have hnR : ∀ s ∈ S, ¬ R (f s) w := fun s hs h =>
      hwn (mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hw, h⟩⟩)
    refine ⟨Function.update f a w, fun s => ?_, fun s hs s' hs' hne => ?_⟩
    · by_cases h : s = a
      · subst h; simpa using hw
      · rw [Function.update_of_ne h]; exact hf s
    · rcases mem_insert.mp hs with h | hsS <;> rcases mem_insert.mp hs' with h' | hsS'
      · exact absurd (h.trans h'.symm) hne
      · have : s' ≠ a := by rintro rfl; exact ha hsS'
        subst h
        rw [Function.update_self, Function.update_of_ne this]
        exact fun h => hnR s' hsS' (hR _ _ h)
      · have : s ≠ a := by rintro rfl; exact ha hsS
        subst h'
        rw [Function.update_self, Function.update_of_ne this]
        exact hnR s hsS
      · have h1 : s ≠ a := by rintro rfl; exact ha hsS
        have h2 : s' ≠ a := by rintro rfl; exact ha hsS'
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hfR s hsS s' hsS' hne

section marks

variable (β : Fin L → Fin n → Fin m) (p : ℕ) (Y : Finset (Fin n)) (I : Finset (Fin L))

/-- The buckets of coordinate `j` that hold more than a `p⁻⁵` fraction of the vertices of `Y` in the
bucket `b` of coordinate `i`. -/
def crowded (i j : Fin L) (b : Fin m) : Finset (Fin m) :=
  {b' | #{v ∈ Y | β i v = b} < p ^ 5 * #{v ∈ Y | β i v = b ∧ β j v = b'}}

/-- `(i, v)` is marked if `v` lies in a crowded bucket of some other coordinate. -/
def Marked (i : Fin L) (v : Fin n) : Prop :=
  ∃ j ∈ I, j ≠ i ∧ β j v ∈ crowded β p Y i j (β i v)

instance : DecidableRel (Marked β p Y I) := fun _ _ => by unfold Marked; infer_instance

lemma card_crowded_le (i j : Fin L) (b : Fin m) : #(crowded β p Y i j b) ≤ p ^ 5 := by
  have h1 : ∑ b', #{v ∈ Y | β i v = b ∧ β j v = b'} = #{v ∈ Y | β i v = b} := by
    rw [card_eq_sum_card_fiberwise (f := β j) (t := univ) (fun _ _ => by simp)]
    exact sum_congr rfl fun b' _ => by rw [filter_filter]
  rcases Nat.eq_zero_or_pos #{v ∈ Y | β i v = b} with h0 | hpos
  · have : crowded β p Y i j b = ∅ := by
      refine filter_eq_empty_iff.mpr fun b' _ => ?_
      have : #{v ∈ Y | β i v = b ∧ β j v = b'} = 0 := by
        have := single_le_sum (f := fun b' => #{v ∈ Y | β i v = b ∧ β j v = b'})
          (fun _ _ => Nat.zero_le _) (mem_univ b')
        omega
      rw [this, h0]; simp
    simp [this]
  · refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc #(crowded β p Y i j b) * #{v ∈ Y | β i v = b}
        ≤ ∑ b' ∈ crowded β p Y i j b, p ^ 5 * #{v ∈ Y | β i v = b ∧ β j v = b'} := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun b' hb' => (mem_filter.mp hb').2.le
      _ ≤ ∑ b', p ^ 5 * #{v ∈ Y | β i v = b ∧ β j v = b'} := sum_le_sum_of_subset (subset_univ _)
      _ = p ^ 5 * #{v ∈ Y | β i v = b} := by rw [← mul_sum, h1]

/-- **Lemma 4.3**, the bound on the number of marks. Split the coordinates into two parts at
random: every marked pair is a hit with probability at least `1/4`. -/
lemma card_marked_lt (hY : y₀ ≤ #Y)
    (hdiff : ∀ i ∈ I, ∀ b, p ^ 6 * #{v ∈ Y | β i v = b} ≤ #Y)
    (hits : ∀ Y : Finset (Fin n), y₀ ≤ #Y → ∀ I₁ I₂ : Finset (Fin L), Disjoint I₁ I₂ →
      (∀ j ∈ I₂, ∀ b, p ^ 6 * #{v ∈ Y | β j v = b} ≤ #Y) →
      ∀ S : Fin L → Fin L → Fin m → Finset (Fin m), (∀ i j b, #(S i j b) ≤ p ^ 5) →
        #{u ∈ I₁ ×ˢ Y | ∃ j ∈ I₂, β j u.2 ∈ S u.1 j (β u.1 u.2)} < l * #Y) :
    #{u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} < 4 * (l * #Y) := by
  classical
  let I₁ : (Fin L → Bool) → Finset (Fin L) := fun χ => {i ∈ I | χ i = true}
  let I₂ : (Fin L → Bool) → Finset (Fin L) := fun χ => {i ∈ I | χ i = false}
  let hit : (Fin L → Bool) → Finset (Fin L × Fin n) := fun χ =>
    {u ∈ I₁ χ ×ˢ Y | ∃ j ∈ I₂ χ, β j u.2 ∈ crowded β p Y u.1 j (β u.1 u.2)}
  have h1 : ∀ χ, #(hit χ) < l * #Y := fun χ => by
    refine hits Y hY _ _ ?_ ?_ _ fun i j b => card_crowded_le β p Y i j b
    · rw [disjoint_left]
      intro i h h'
      simp only [I₁, I₂, mem_filter] at h h'
      rw [h.2] at h'; simp at h'
    · exact fun j hj b => hdiff j (mem_filter.mp hj).1 b
  have h2 : ∀ u ∈ ({u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} : Finset _),
      2 ^ L ≤ 4 * #{χ : Fin L → Bool | u ∈ hit χ} := by
    rintro ⟨i, v⟩ hu
    simp only [mem_filter, mem_product] at hu
    obtain ⟨⟨hi, hv⟩, j, hj, hji, hc⟩ := hu
    have h3 := card_le_two_pow_mul (univ : Finset (Fin L → Bool)) {i, j} (fun x => decide (x = i))
      (fun _ _ => mem_univ _)
    rw [card_pair (Ne.symm hji)] at h3
    calc 2 ^ L = #(univ : Finset (Fin L → Bool)) := by simp
      _ ≤ _ := h3
      _ ≤ _ := by
        refine Nat.mul_le_mul_left 4 (card_le_card fun χ hχ => ?_)
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
          forall_eq] at hχ
        simp only [hit, I₁, I₂, mem_filter, mem_univ, true_and, mem_product]
        exact ⟨⟨⟨hi, by simpa using hχ.1⟩, hv⟩, j, ⟨hj, by simpa [hji] using hχ.2⟩, hc⟩
  have h3 : #{u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} * 2 ^ L ≤ 4 * ∑ χ, #(hit χ) := by
    calc #{u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} * 2 ^ L
        ≤ ∑ u ∈ I ×ˢ Y with Marked β p Y I u.1 u.2, 4 * #{χ : Fin L → Bool | u ∈ hit χ} := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum h2
      _ ≤ ∑ u : Fin L × Fin n, 4 * #{χ : Fin L → Bool | u ∈ hit χ} :=
          sum_le_sum_of_subset (subset_univ _)
      _ = 4 * ∑ χ, #(hit χ) := by
          rw [← mul_sum]
          simp only [card_filter]
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun χ _ => ?_
          simp
  have h4 : ∑ χ, #(hit χ) < 2 ^ L * (l * #Y) := by
    calc ∑ χ, #(hit χ) < ∑ _χ : Fin L → Bool, l * #Y :=
          sum_lt_sum_of_nonempty univ_nonempty fun χ _ => h1 χ
      _ = _ := by simp
  have h5 : #{u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} * 2 ^ L < 4 * (l * #Y) * 2 ^ L := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right h5

/-- The unmarked vertices of `Y` in the bucket `b` of coordinate `i`: the set `W` of Lemma 4.3. -/
def unmarked (i : Fin L) (b : Fin m) : Finset (Fin n) := {v ∈ Y | β i v = b ∧ ¬ Marked β p Y I i v}

/-- The bucket `b` of coordinate `i` is good if at most half of its vertices are marked. Then
`unmarked i b` is spread out from `i`. -/
def Good (i : Fin L) (b : Fin m) : Prop :=
  i ∈ I ∧ #{v ∈ Y | β i v = b ∧ Marked β p Y I i v} ≤ #(unmarked β p Y I i b) ∧
    0 < #(unmarked β p Y I i b)

/-- A label is popular on `W` in coordinate `i` if at least a fraction `1/(2 p³)` of the vertices of
`W` have it. -/
def popular [Fintype Λ] (α : Fin L → Fin n → Λ) (i : Fin L) (W : Finset (Fin n)) : Finset Λ :=
  {x | #W ≤ 2 * p ^ 3 * #{v ∈ W | α i v = x}}

lemma card_popular_ge [Fintype Λ] (hΛ : Fintype.card Λ = p ^ 3) (hp : 1 ≤ p)
    (α : Fin L → Fin n → Λ) (i : Fin L) (W : Finset (Fin n)) :
    #W ≤ 2 * #{v ∈ W | α i v ∈ popular p α i W} := by
  have h1 : #{v ∈ W | α i v ∈ popular p α i W} + #{v ∈ W | α i v ∉ popular p α i W} = #W :=
    card_filter_add_card_filter_not _
  have h2 : 2 * p ^ 3 * #{v ∈ W | α i v ∉ popular p α i W} ≤ p ^ 3 * #W := by
    calc 2 * p ^ 3 * #{v ∈ W | α i v ∉ popular p α i W}
        = ∑ x ∈ univ \ popular p α i W, 2 * p ^ 3 * #{v ∈ W | α i v = x} := by
          rw [← mul_sum, card_eq_sum_card_fiberwise (f := α i) (t := univ \ popular p α i W)
            (fun v hv => by simpa using (mem_filter.mp hv).2)]
          congr 1
          refine sum_congr rfl fun x hx => ?_
          rw [filter_filter]
          congr 1
          refine filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rw [h]
          exact (mem_sdiff.mp hx).2
      _ ≤ ∑ x ∈ univ \ popular p α i W, #W := by
          refine sum_le_sum fun x hx => ?_
          have := (mem_sdiff.mp hx).2
          simp only [popular, mem_filter, mem_univ, true_and, not_le] at this
          exact this.le
      _ ≤ p ^ 3 * #W := by
          rw [sum_const, smul_eq_mul, ← hΛ]
          exact Nat.mul_le_mul_right _ (card_le_univ _)
  have h3 : 2 * #{v ∈ W | α i v ∉ popular p α i W} ≤ #W := by
    refine Nat.le_of_mul_le_mul_left (c := p ^ 3) ?_ (Nat.pow_pos hp)
    linarith
  omega

/-- **Lemma 4.4**, without the random choices: some good bucket has many popular labels. -/
lemma exists_good [Fintype Λ] (hΛ : Fintype.card Λ = p ^ 3) (hp : 1 ≤ p) (α : Fin L → Fin n → Λ)
    {s : ℕ} (hY : y₀ ≤ #Y) (hL : 10 * l + k ≤ L) (hI : L ≤ #I + k)
    (hmarked : #{u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} < 4 * (l * #Y))
    (hits : ∀ Y : Finset (Fin n), y₀ ≤ #Y →
      ∀ S : Fin L → Fin m → Finset Λ, (∀ i b, #(S i b) ≤ s) →
        #{u ∈ univ ×ˢ Y | α u.1 u.2 ∈ S u.1 (β u.1 u.2)} < l * #Y) :
    ∃ i b, Good β p Y I i b ∧ s ≤ #(popular p α i (unmarked β p Y I i b)) := by
  classical
  by_contra! hcon
  let S : Fin L → Fin m → Finset Λ := fun i b =>
    if Good β p Y I i b then popular p α i (unmarked β p Y I i b) else ∅
  have h1 := hits Y hY S fun i b => by
    simp only [S]
    split_ifs with h
    · exact (hcon i b h).le
    · simp
  -- the inequality for one bucket
  have h2 : ∀ i ∈ I, ∀ b, #{v ∈ Y | β i v = b} ≤ 2 * #{v ∈ Y | β i v = b ∧ α i v ∈ S i b}
      + 2 * #{v ∈ Y | β i v = b ∧ Marked β p Y I i v} := by
    intro i hi b
    have e1 : #{v ∈ Y | β i v = b ∧ Marked β p Y I i v} + #(unmarked β p Y I i b)
        = #{v ∈ Y | β i v = b} := by
      rw [← card_filter_add_card_filter_not (s := {v ∈ Y | β i v = b}) (Marked β p Y I i),
        filter_filter, filter_filter]
      rfl
    by_cases hg : Good β p Y I i b
    · have e2 := card_popular_ge p hΛ hp α i (unmarked β p Y I i b)
      have e3 : #{v ∈ unmarked β p Y I i b | α i v ∈ popular p α i (unmarked β p Y I i b)}
          ≤ #{v ∈ Y | β i v = b ∧ α i v ∈ S i b} := by
        refine card_le_card fun v hv => ?_
        simp only [mem_filter, S, ite_eq_left hg] at hv ⊢
        have := mem_filter.mp hv.1
        exact ⟨this.1, this.2.1, hv.2⟩
      omega
    · have : #(unmarked β p Y I i b) ≤ #{v ∈ Y | β i v = b ∧ Marked β p Y I i v} := by
        by_contra! h
        exact hg ⟨hi, h.le, by omega⟩
      omega
  -- sum over all buckets
  have hfib : ∀ (Q : Fin L → Fin n → Prop) [∀ i, DecidablePred (Q i)] (i : Fin L),
      ∑ b, #{v ∈ Y | β i v = b ∧ Q i v} = #{v ∈ Y | Q i v} := by
    intro Q _ i
    rw [card_eq_sum_card_fiberwise (f := β i) (t := univ) (fun _ _ => by simp)]
    refine sum_congr rfl fun b _ => ?_
    rw [filter_filter]
    congr 1
    exact filter_congr fun v _ => and_comm
  have hprod : ∀ (Q : Fin L → Fin n → Prop) [∀ i, DecidablePred (Q i)] (K : Finset (Fin L)),
      #{u ∈ K ×ˢ Y | Q u.1 u.2} = ∑ i ∈ K, #{v ∈ Y | Q i v} := by
    intro Q _ K
    simp only [card_filter]
    rw [sum_product]
  have h3 : ∀ i ∈ I, #Y ≤ 2 * #{v ∈ Y | α i v ∈ S i (β i v)} + 2 * #{v ∈ Y | Marked β p Y I i v} := by
    intro i hi
    calc #Y = ∑ b, #{v ∈ Y | β i v = b} := card_eq_sum_card_fiberwise (fun _ _ => by simp)
      _ ≤ ∑ b, (2 * #{v ∈ Y | β i v = b ∧ α i v ∈ S i (β i v)}
          + 2 * #{v ∈ Y | β i v = b ∧ Marked β p Y I i v}) := by
          refine sum_le_sum fun b _ => (h2 i hi b).trans (le_of_eq ?_)
          congr 3
          refine filter_congr fun v _ => and_congr_right fun h => by rw [h]
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hfib (fun i v => α i v ∈ S i (β i v)) i,
            hfib (Marked β p Y I) i]
  have h4 : #I * #Y ≤ 2 * #{u ∈ univ ×ˢ Y | α u.1 u.2 ∈ S u.1 (β u.1 u.2)}
      + 2 * #{u ∈ I ×ˢ Y | Marked β p Y I u.1 u.2} := by
    rw [hprod (fun i v => α i v ∈ S i (β i v)), hprod (Marked β p Y I)]
    calc #I * #Y = ∑ _i ∈ I, #Y := by simp
      _ ≤ ∑ i ∈ I, (2 * #{v ∈ Y | α i v ∈ S i (β i v)} + 2 * #{v ∈ Y | Marked β p Y I i v}) :=
          sum_le_sum h3
      _ = 2 * ∑ i ∈ I, #{v ∈ Y | α i v ∈ S i (β i v)}
          + 2 * ∑ i ∈ I, #{v ∈ Y | Marked β p Y I i v} := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
          gcongr
          exact subset_univ _
  have h5 : 10 * l * #Y ≤ #I * #Y := Nat.mul_le_mul_right _ (by omega)
  have h6 : 10 * l * #Y = 10 * (l * #Y) := by ring
  omega

/-- In a good bucket, few unmarked vertices share a bucket of another coordinate with a given one. -/
lemma card_shared_le {i : Fin L} {b : Fin m} (hg : Good β p Y I i b) {v : Fin n}
    (hv : v ∈ unmarked β p Y I i b) :
    p ^ 5 * #{w ∈ unmarked β p Y I i b | ∃ j ∈ I.erase i, β j v = β j w}
      ≤ 2 * L * #(unmarked β p Y I i b) := by
  classical
  have hv' := mem_filter.mp hv
  have e1 : #{v ∈ Y | β i v = b ∧ Marked β p Y I i v} + #(unmarked β p Y I i b)
      = #{v ∈ Y | β i v = b} := by
    rw [← card_filter_add_card_filter_not (s := {v ∈ Y | β i v = b}) (Marked β p Y I i),
      filter_filter, filter_filter]
    rfl
  have h1 : ∀ j ∈ I.erase i, p ^ 5 * #{w ∈ unmarked β p Y I i b | β j v = β j w}
      ≤ 2 * #(unmarked β p Y I i b) := by
    intro j hj
    rw [mem_erase] at hj
    have h2 : β j v ∉ crowded β p Y i j b := fun h =>
      hv'.2.2 ⟨j, hj.2, hj.1, by rw [hv'.2.1]; exact h⟩
    simp only [crowded, mem_filter, mem_univ, true_and, not_lt] at h2
    have h3 : #{w ∈ unmarked β p Y I i b | β j v = β j w}
        ≤ #{w ∈ Y | β i w = b ∧ β j w = β j v} := card_le_card fun w hw => by
      simp only [mem_filter, unmarked] at hw ⊢
      exact ⟨hw.1.1, hw.1.2.1, hw.2.symm⟩
    have := hg.2.1
    calc _ ≤ p ^ 5 * #{w ∈ Y | β i w = b ∧ β j w = β j v} := Nat.mul_le_mul_left _ h3
      _ ≤ _ := h2
      _ ≤ _ := by omega
  calc p ^ 5 * #{w ∈ unmarked β p Y I i b | ∃ j ∈ I.erase i, β j v = β j w}
      ≤ p ^ 5 * ∑ j ∈ I.erase i, #{w ∈ unmarked β p Y I i b | β j v = β j w} := by
        refine Nat.mul_le_mul_left _ (le_trans (card_le_card fun w hw => ?_) card_biUnion_le)
        obtain ⟨hw, j, hj, h⟩ := mem_filter.mp hw
        exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hw, h⟩⟩
    _ ≤ ∑ _j ∈ I.erase i, 2 * #(unmarked β p Y I i b) := by
        rw [mul_sum]; exact sum_le_sum h1
    _ ≤ L * (2 * #(unmarked β p Y I i b)) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
    _ = _ := by ring

end marks

/-- **Proposition 3.4**, without the random choices: a large set in which no two vertices agree in
`k` coordinates contains an induced copy of `F`. The hypotheses are the conclusions of the lemmas
on tournaments, buckets, labels, and the label graph `P`. -/
lemma exists_induced_copy [Fintype Λ] [Fintype V] {F : DGraph d V} {P : DGraph d Λ}
    {β : Fin L → Fin n → Fin m} {α : Fin L → Fin n → Λ} {T : Fin L → Fin m → Fin m → Prop}
    {s : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hΛ : Fintype.card Λ = p ^ 3) (hy₀ : 2 ≤ y₀)
    (hL : 10 * l + k ≤ L) (hpL : 4 * L * Fintype.card V ^ 2 < p)
    (hβ : ∀ v w, v ≠ w → #{i | β i v = β i w} < k)
    (hbuckets : ∀ Y : Finset (Fin n), y₀ ≤ #Y → ∀ I₁ I₂ : Finset (Fin L), Disjoint I₁ I₂ →
      (∀ j ∈ I₂, ∀ b, p ^ 6 * #{v ∈ Y | β j v = b} ≤ #Y) →
      ∀ S : Fin L → Fin L → Fin m → Finset (Fin m), (∀ i j b, #(S i j b) ≤ p ^ 5) →
        #{u ∈ I₁ ×ˢ Y | ∃ j ∈ I₂, β j u.2 ∈ S u.1 j (β u.1 u.2)} < l * #Y)
    (hlabels : ∀ Y : Finset (Fin n), y₀ ≤ #Y →
      ∀ S : Fin L → Fin m → Finset Λ, (∀ i b, #(S i b) ≤ s) →
        #{u ∈ univ ×ˢ Y | α u.1 u.2 ∈ S u.1 (β u.1 u.2)} < l * #Y)
    (hT : ∀ (J : Finset (Fin L))
      (A : Fin (Fintype.card V) → Fin (Fintype.card V * p) → Fin n),
      (∀ j ∈ J, Function.Injective
        fun u : Fin (Fintype.card V) × Fin (Fintype.card V * p) => β j (A u.1 u.2)) →
      ∃ c : Fin (Fintype.card V) → Fin (Fintype.card V * p), ∀ j ∈ J, ∀ l l',
        A l (c l) < A l' (c l') → T j (β j (A l (c l))) (β j (A l' (c l'))))
    (hP : ∀ X : Finset Λ, s ≤ #X →
      ∃ x : V ↪ Λ, (∀ v, x v ∈ X) ∧ ∀ e : Finset V, e ∈ F.edges ↔ e.map x ∈ P.edges)
    (X : Finset (Fin n)) (hX : p ^ (9 * k) * y₀ ≤ #X) :
    ∃ x : V ↪ Fin n, (∀ v, x v ∈ X) ∧
      ∀ e : Finset V, e ∈ F.edges ↔ e.map x ∈ (construction P β α T).edges := by
  classical
  set q := Fintype.card V with hq
  obtain ⟨Y, hYX, I, hI, hY, hdiff, hconst⟩ := exists_diffuse hp hΛ hy₀ hβ k X univ
    (by simp) hX (by simp)
  obtain ⟨i, b, hg, hpop⟩ := exists_good β p Y I hΛ hp α hY hL hI
    (card_marked_lt β p Y I hY hdiff hbuckets) hlabels
  set W := unmarked β p Y I i b with hW
  obtain ⟨x, hxpop, hxF⟩ := hP _ hpop
  let en : V ≃ Fin q := Fintype.equivFin V
  -- candidates
  let C : Fin q × Fin (q * p) → Finset (Fin n) := fun u => {v ∈ W | α i v = x (en.symm u.1)}
  have hC : ∀ u, #W ≤ 2 * p ^ 3 * #(C u) := fun u =>
    (mem_filter.mp (hxpop (en.symm u.1))).2
  have hCW : ∀ u, C u ⊆ W := fun u => filter_subset _ _
  have hWpos : 0 < #W := hg.2.2
  obtain ⟨f, hfC, hfR⟩ := exists_greedy C (fun v w => ∃ j ∈ I.erase i, β j v = β j w)
    (2 * L * #W / p ^ 5) (fun v w ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩)
    (fun u u' v hv => by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
        (card_shared_le β p Y I hg (hCW u hv))
      exact filter_subset_filter _ (hCW u'))
    (fun u => by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hCpos : 0 < #(C u) := Nat.pos_of_ne_zero fun h => by
        have := hC u; rw [h] at this; omega
      refine Nat.lt_of_mul_lt_mul_left (a := p ^ 5) ?_
      calc p ^ 5 * (q * (q * p) * (2 * L * #W / p ^ 5))
          = q * (q * p) * (p ^ 5 * (2 * L * #W / p ^ 5)) := by ring
        _ ≤ q * (q * p) * (2 * L * #W) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ ≤ q * (q * p) * (2 * L * (2 * p ^ 3 * #(C u))) := by gcongr; exact hC u
        _ = (4 * L * q ^ 2) * (p ^ 4 * #(C u)) := by ring
        _ < p * (p ^ 4 * #(C u)) := Nat.mul_lt_mul_of_pos_right hpL (by positivity)
        _ = p ^ 5 * #(C u) := by ring)
  -- the copy
  obtain ⟨c, hc⟩ := hT (I.erase i) (fun l s => f (l, s)) (fun j hj u u' h => by
    by_contra hne
    exact hfR u u' hne ⟨j, hj, h⟩)
  let y : V → Fin n := fun v => f (en v, c (en v))
  have hyW : ∀ v, y v ∈ W := fun v => hCW _ (hfC _)
  have hyx : ∀ v, α i (y v) = x v := fun v => by
    simpa [C] using (mem_filter.mp (hfC (en v, c (en v)))).2
  have hyinj : Function.Injective y := fun v w h => x.injective (by rw [← hyx, ← hyx, h])
  have hyY : ∀ v, y v ∈ Y := fun v => (mem_filter.mp (hyW v)).1
  have hyb : ∀ v, β i (y v) = b := fun v => (mem_filter.mp (hyW v)).2.1
  have hyJ : ∀ j ∈ I.erase i, ∀ v w, v ≠ w → β j (y v) ≠ β j (y w) := fun j hj v w hvw h =>
    hfR (en v, c (en v)) (en w, c (en w)) (fun h => hvw (en.injective (Prod.mk.inj h).1)) ⟨j, hj, h⟩
  have hyarc : ∀ j ∈ I.erase i, ∀ v w, y v < y w → T j (β j (y v)) (β j (y w)) :=
    fun j hj v w h => hc j hj _ _ h
  have himg : ∀ e : Finset V, (e.map ⟨y, hyinj⟩).image (α i) = e.map x := fun e => by
    rw [map_eq_image, image_image, map_eq_image]
    exact image_congr fun v _ => hyx v
  refine ⟨⟨y, hyinj⟩, fun v => hYX (hyY v), fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨v₀, hv₀, w₀, hw₀, hvw₀⟩ := one_lt_card.mp (by rw [F.card_edge e he]; omega : 1 < #e)
    refine ⟨by rw [card_map, F.card_edge e he], ?_, ?_, i, ?_, by rw [himg]; exact (hxF e).mp he⟩
    · intro v' hv w' hw hlt j hne
      obtain ⟨v, -, rfl⟩ := mem_map.mp hv
      obtain ⟨w, -, rfl⟩ := mem_map.mp hw
      by_cases hj : j ∈ I.erase i
      · exact hyarc j hj v w hlt
      · exfalso
        apply hne
        by_cases hji : j = i
        · subst hji; exact (hyb v).trans (hyb w).symm
        · exact (hconst j (fun h => hj (mem_erase.mpr ⟨hji, h⟩)) _ (hyY v) _ (hyY w)).1
    · intro j hj
      by_cases hjJ : j ∈ I.erase i
      · exact absurd (hj _ (mem_map_of_mem _ hv₀) _ (mem_map_of_mem _ hw₀)) (hyJ j hjJ v₀ w₀ hvw₀)
      · by_cases hji : j = i
        · subst hji; right; rw [himg]; exact (hxF e).mp he
        · left
          intro v' hv w' hw
          obtain ⟨v, -, rfl⟩ := mem_map.mp hv
          obtain ⟨w, -, rfl⟩ := mem_map.mp hw
          exact (hconst j (fun h => hjJ (mem_erase.mpr ⟨hji, h⟩)) _ (hyY v) _ (hyY w)).2
    · intro v' hv w' hw
      obtain ⟨v, -, rfl⟩ := mem_map.mp hv
      obtain ⟨w, -, rfl⟩ := mem_map.mp hw
      exact (hyb v).trans (hyb w).symm
  · obtain ⟨hcard, -, -, j, hj, hedge⟩ := he
    rw [card_map] at hcard
    obtain ⟨v₀, hv₀, w₀, hw₀, hvw₀⟩ := one_lt_card.mp (by omega : 1 < #e)
    by_cases hjJ : j ∈ I.erase i
    · exact absurd (hj _ (mem_map_of_mem _ hv₀) _ (mem_map_of_mem _ hw₀)) (hyJ j hjJ v₀ w₀ hvw₀)
    · by_cases hji : j = i
      · subst hji; rw [himg] at hedge; exact (hxF e).mpr hedge
      · exfalso
        have hinj := card_image_iff.mp ((P.card_edge _ hedge).trans ((card_map _).trans hcard).symm)
        have hsame := (hconst j (fun h => hjJ (mem_erase.mpr ⟨hji, h⟩)) _ (hyY v₀) _ (hyY w₀)).2
        exact hvw₀ (hyinj (hinj (mem_map_of_mem _ hv₀) (mem_map_of_mem _ hw₀) hsame))

end ErdosRogers
