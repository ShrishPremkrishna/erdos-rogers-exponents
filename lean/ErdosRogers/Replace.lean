import ErdosRogers.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # The lower bound: replacing parts (Proposition 2.1) -/

open Finset

namespace ErdosRogers

/-! ## Random sets of size `u` -/

lemma choose_sub_mul_le {a u : ℕ} (hu : u ≤ a) (b : ℕ) (hb : b ≤ u) :
    (a - b).choose (u - b) * a ^ b ≤ u ^ b * a.choose u := by
  induction b with
  | zero => simp
  | succ b ih =>
    have ih' := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c, a - b = c + 1 := ⟨a - b - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, u - b = v + 1 := ⟨u - b - 1, by omega⟩
    have h1 : a - (b + 1) = c := by omega
    have h2 : u - (b + 1) = v := by omega
    rw [hc, hv] at ih'
    rw [h1, h2]
    have h3 := Nat.add_one_mul_choose_eq c v
    -- `(u - b) / (a - b) ≤ u / a`
    have h4 : a * (v + 1) ≤ u * (c + 1) := by
      have e1 : a = c + 1 + b := by omega
      have e2 : u = v + 1 + b := by omega
      have : v ≤ c := by omega
      rw [e1, e2]
      nlinarith [Nat.mul_le_mul_left b this]
    refine Nat.le_of_mul_le_mul_left (c := c + 1) ?_ (by omega)
    calc (c + 1) * (c.choose v * a ^ (b + 1)) = ((c + 1) * c.choose v) * a * a ^ b := by ring
      _ = (c + 1).choose (v + 1) * a ^ b * (a * (v + 1)) := by rw [h3]; ring
      _ ≤ (u ^ b * a.choose u) * (u * (c + 1)) := Nat.mul_le_mul ih' h4
      _ = _ := by ring

/-- A random `u`-subset of `A` contains `b` vertices of `N` with probability at most
`(#N u / #A) ^ b`. -/
lemma card_inter_ge_le {X : Type*} [DecidableEq X] (A N : Finset X) (hN : N ⊆ A) {u : ℕ}
    (hu : u ≤ #A) (b : ℕ) :
    #{U ∈ powersetCard u A | b ≤ #(N ∩ U)} * #A ^ b ≤ (#N * u) ^ b * #(powersetCard u A) := by
  by_cases hb : b ≤ u
  · have h1 : ∀ B ∈ powersetCard b N, #{U ∈ powersetCard u A | B ⊆ U} ≤ (#A - b).choose (u - b) := by
      intro B hB
      obtain ⟨hBN, hBc⟩ := mem_powersetCard.mp hB
      rw [← hBc, ← card_sdiff_of_subset (hBN.trans hN), ← card_powersetCard]
      refine card_le_card_of_injOn (fun U => U \ B) ?_ ?_
      · intro U hU
        obtain ⟨hU, hBU⟩ := mem_filter.mp (mem_coe.mp hU)
        obtain ⟨hUA, hUc⟩ := mem_powersetCard.mp hU
        exact mem_coe.mpr (mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff hUA Subset.rfl, by rw [card_sdiff_of_subset hBU, hUc]⟩)
      · intro U hU U' hU' h
        have h1 := (mem_filter.mp (mem_coe.mp hU)).2
        have h2 := (mem_filter.mp (mem_coe.mp hU')).2
        rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2]
        exact congrArg (· ∪ B) h
    have h2 : #{U ∈ powersetCard u A | b ≤ #(N ∩ U)}
        ≤ ∑ B ∈ powersetCard b N, #{U ∈ powersetCard u A | B ⊆ U} := by
      refine (card_le_card fun U hU => ?_).trans card_biUnion_le
      obtain ⟨hU, hbU⟩ := mem_filter.mp hU
      obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq hbU
      exact mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨hB.trans inter_subset_left, hBc⟩,
        mem_filter.mpr ⟨hU, hB.trans inter_subset_right⟩⟩
    have h3 : #{U ∈ powersetCard u A | b ≤ #(N ∩ U)} ≤ #N ^ b * (#A - b).choose (u - b) := by
      refine h2.trans ((sum_le_sum h1).trans ?_)
      rw [sum_const, smul_eq_mul, card_powersetCard]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    calc #{U ∈ powersetCard u A | b ≤ #(N ∩ U)} * #A ^ b
        ≤ #N ^ b * (#A - b).choose (u - b) * #A ^ b := Nat.mul_le_mul_right _ h3
      _ = #N ^ b * ((#A - b).choose (u - b) * #A ^ b) := by ring
      _ ≤ #N ^ b * (u ^ b * (#A).choose u) := Nat.mul_le_mul_left _ (choose_sub_mul_le hu b hb)
      _ = _ := by rw [card_powersetCard]; ring
  · have : ({U ∈ powersetCard u A | b ≤ #(N ∩ U)} : Finset _) = ∅ := by
      refine filter_eq_empty_iff.mpr fun U hU h => hb (h.trans ?_)
      rw [← (mem_powersetCard.mp hU).2]
      exact card_le_card inter_subset_right
    rw [this]; simp

/-! ## Sets joined like `F` -/

section joined

variable {d : ℕ} {V X : Type*} [DecidableEq X]

/-- The sets `S l`, `l ∈ V(F)`, are disjoint and joined like `F`: for every edge `e` of `F`, all sets
with one vertex in each `S l`, `l ∈ e`, are edges of `G`. (The choice `g` is made for all `l`, which
makes no difference for nonempty sets.) -/
def Joined (F : DGraph d V) (G : DGraph d X) (S : V → Finset X) : Prop :=
  (∀ l l', l ≠ l' → Disjoint (S l) (S l')) ∧
    ∀ e ∈ F.edges, ∀ g : V → X, (∀ l, g l ∈ S l) → e.image g ∈ G.edges

variable [DecidableEq V] {F : DGraph d V} {G : DGraph d X}

lemma joined_update_iff {S : V → Finset X} {i : V} {C : Finset X} (hC : C.Nonempty) :
    Joined F G (Function.update S i C) ↔ ∀ v ∈ C, Joined F G (Function.update S i {v}) := by
  constructor
  · rintro ⟨h1, h2⟩ v hv
    have hsub : ∀ l, Function.update S i {v} l ⊆ Function.update S i C l := by
      intro l
      by_cases h : l = i
      · subst h; simpa using hv
      · simp [h]
    exact ⟨fun l l' hl => (h1 l l' hl).mono (hsub l) (hsub l'),
      fun e he g hg => h2 e he g fun l => hsub l (hg l)⟩
  · intro h
    obtain ⟨v₀, hv₀⟩ := hC
    refine ⟨fun l l' hl => ?_, fun e he g hg => ?_⟩
    · rw [disjoint_left]
      intro x hx hx'
      by_cases hli : l = i
      · subst hli
        have hl' : l' ≠ l := hl.symm
        rw [Function.update_self] at hx
        rw [Function.update_of_ne hl'] at hx'
        have := (h x hx).1 l l' hl
        rw [Function.update_self, Function.update_of_ne hl'] at this
        exact disjoint_left.mp this (mem_singleton_self x) hx'
      · by_cases hli' : l' = i
        · subst hli'
          rw [Function.update_self] at hx'
          rw [Function.update_of_ne hli] at hx
          have := (h x hx').1 l l' hl
          rw [Function.update_self, Function.update_of_ne hli] at this
          exact disjoint_left.mp this hx (mem_singleton_self x)
        · rw [Function.update_of_ne hli] at hx
          rw [Function.update_of_ne hli'] at hx'
          have := (h v₀ hv₀).1 l l' hl
          rw [Function.update_of_ne hli, Function.update_of_ne hli'] at this
          exact disjoint_left.mp this hx hx'
    · have hgi : g i ∈ C := by simpa using hg i
      refine (h _ hgi).2 e he g fun l => ?_
      by_cases hl : l = i
      · subst hl; simp
      · have := hg l
        rw [Function.update_of_ne hl] at this ⊢
        exact this

/-- If each of the sets `S l` is the vertex set of a copy of `F^{∘j}` and they are joined like `F`,
then together they contain `F^{∘(j+1)}`. -/
lemma contains_of_joined (hd : 1 ≤ d) {S : V → Finset X} (hS : Joined F G S) {j : ℕ} {A : Finset X}
    (h : ∀ l, ∃ ψ : (Fin j → V) ↪ X, (∀ x, ψ x ∈ S l) ∧ (∀ x, ψ x ∈ A) ∧
      ∀ e ∈ (F.lexPower j).edges, e.map ψ ∈ G.edges) :
    (G.induce A).Contains (F.lexPower (j + 1)) := by
  choose ψ hψS hψA hψ using h
  rw [DGraph.induce_contains_iff]
  let Φ : (Fin (j + 1) → V) → X := fun w => ψ (w 0) (Fin.tail w)
  have hΦ : Function.Injective Φ := by
    intro w w' hw
    have h0 : w 0 = w' 0 := by
      by_contra hne
      refine disjoint_left.mp (hS.1 _ _ hne) (hψS (w 0) (Fin.tail w)) ?_
      change Φ w ∈ _
      rw [hw]
      exact hψS _ _
    have h1 : Fin.tail w = Fin.tail w' := by
      apply (ψ (w 0)).injective
      have : ψ (w 0) (Fin.tail w) = ψ (w' 0) (Fin.tail w') := hw
      rwa [← h0] at this
    rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h0, h1]
  refine ⟨⟨Φ, hΦ⟩, fun w => hψA _ _, fun e he => ?_⟩
  obtain ⟨i, hi, hcard, hedge⟩ := DGraph.mem_lexPower.mp he
  rw [map_eq_image]
  change e.image Φ ∈ _
  obtain ⟨w₀, hw₀⟩ : e.Nonempty := card_pos.mp (by omega)
  refine Fin.cases (fun _ hedge => ?_) (fun i hi hedge => ?_) i hi hedge
  · -- the first letters are different
    have hinj : Set.InjOn (fun w : Fin (j + 1) → V => w 0) e :=
      card_image_iff.mp ((F.card_edge _ hedge).trans hcard.symm)
    classical
    let g : V → X := fun l => if h : ∃ w ∈ e, w 0 = l then Φ h.choose else ψ l (Fin.tail w₀)
    have hg : ∀ w ∈ e, g (w 0) = Φ w := by
      intro w hw
      have hex : ∃ w' ∈ e, w' 0 = w 0 := ⟨w, hw, rfl⟩
      simp only [g, dite_eq_left hex]
      rw [hinj hex.choose_spec.1 hw hex.choose_spec.2]
    have hgS : ∀ l, g l ∈ S l := by
      intro l
      by_cases hex : ∃ w ∈ e, w 0 = l
      · obtain ⟨w, hw, rfl⟩ := hex
        rw [hg w hw]; exact hψS _ _
      · simp only [g, dite_eq_right hex]; exact hψS _ _
    have := hS.2 _ hedge g hgS
    rw [image_image] at this
    convert this using 1
    exact image_congr fun w hw => (hg w hw).symm
  · -- all words have the same first letter
    have h0 : ∀ w ∈ e, w 0 = w₀ 0 := fun w hw => hi w hw w₀ hw₀ 0 (Fin.succ_pos i)
    have himg : e.image Φ = (e.image Fin.tail).map (ψ (w₀ 0)) := by
      rw [map_eq_image, image_image]
      refine image_congr fun w hw => ?_
      simp only [Φ, Function.comp, h0 w hw]
    rw [himg]
    refine hψ _ _ (DGraph.mem_lexPower.mpr ⟨i, ?_, ?_, ?_⟩)
    · intro x hx y hy t ht
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨w', hw', rfl⟩ := mem_image.mp hy
      exact hi w hw w' hw' t.succ (Fin.succ_lt_succ_iff.mpr ht)
    · rw [card_image_of_injOn, hcard]
      intro w hw w' hw' h
      rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h0 w hw, h0 w' hw', h]
    · rw [image_image]
      exact hedge

end joined

/-- A list without repetitions of a set of given size. -/
lemma exists_image_eq {X : Type*} [DecidableEq X] (A : Finset X) {s : ℕ} (h : #A = s) :
    ∃ c : Fin s → X, univ.image c = A := by
  refine ⟨fun i => (A.equivFinOfCardEq h).symm i, ?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact coe_mem _
  · intro hx; exact ⟨A.equivFinOfCardEq h ⟨x, hx⟩, by simp⟩

/-- **Proposition 2.1**, with integers in place of powers of `n`. For all `k` and `E` there are `t`
and `w₀` such that the following holds for all `w ≥ w₀` and all `d`-graphs `G` on at most `w ^ E`
vertices. For `j ≤ k`, every set `A` of at least `(u w) ^ j` vertices without an `F^{∘j}` contains a
set of `u` vertices without an `F(t)`. -/
lemma exists_free_subset {d : ℕ} {V : Type*} [Finite V] [Nonempty V] (F : DGraph d V) (hd : 1 ≤ d)
    (k E : ℕ) : ∃ t w₀ : ℕ, ∀ w ≥ w₀, ∀ n ≤ w ^ E, ∀ (G : DGraph d (Fin n)) (u j : ℕ), j ≤ k →
      ∀ A : Finset (Fin n), (u * w) ^ j ≤ #A → ¬ (G.induce A).Contains (F.lexPower j) →
        ∃ U ⊆ A, #U = u ∧ ¬ (G.induce U).Contains (F.blowup t) := by
  classical
  have := Fintype.ofFinite V
  set p := Fintype.card V with hp
  have hp1 : 1 ≤ p := Fintype.card_pos
  let rk : V → ℕ := fun v => (Fintype.equivFin V v).1
  have hrk : ∀ v, rk v < p := fun v => (Fintype.equivFin V v).2
  have hrkinj : ∀ v v', rk v = rk v' → v = v' := fun v v' h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  have hrksurj : ∀ m < p, ∃ v, rk v = m := fun m hm =>
    ⟨(Fintype.equivFin V).symm ⟨m, hm⟩, by simp [rk]⟩
  -- the sizes of the parts, as in (2.1)
  set Q := p ^ k with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hp1
  set B := E * (p * Q + p) + 1 with hB
  have hB1 : 1 ≤ B := by omega
  let b : V → ℕ := fun v => B ^ (p - rk v)
  have hb1 : ∀ v, 1 ≤ b v := fun v => Nat.one_le_pow _ _ hB1
  have hbt : ∀ v, b v ≤ B ^ p := fun v => Nat.pow_le_pow_right hB1 (by omega)
  let sz : ℕ → V → V → ℕ := fun j i l =>
    if rk l < rk i then p ^ j else if rk i < rk l then b l else 0
  have hsz : ∀ j ≤ k, ∀ i, E * ∑ l, sz j i l + 1 ≤ b i := by
    intro j hj i
    have h1 : ∀ l, sz j i l ≤ (Q + 1) * B ^ (p - rk i - 1) := by
      intro l
      have h0 : 1 ≤ B ^ (p - rk i - 1) := Nat.one_le_pow _ _ hB1
      simp only [sz]
      split_ifs with h h'
      · calc p ^ j ≤ Q := Nat.pow_le_pow_right hp1 hj
          _ ≤ Q + 1 := by omega
          _ ≤ _ := Nat.le_mul_of_pos_right _ h0
      · calc b l ≤ B ^ (p - rk i - 1) := Nat.pow_le_pow_right hB1 (by omega)
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      · exact Nat.zero_le _
    have h2 : ∑ l, sz j i l ≤ p * ((Q + 1) * B ^ (p - rk i - 1)) := by
      calc ∑ l, sz j i l ≤ ∑ _l : V, (Q + 1) * B ^ (p - rk i - 1) := sum_le_sum fun l _ => h1 l
        _ = _ := by simp [hp]
    have h0 : 1 ≤ B ^ (p - rk i - 1) := Nat.one_le_pow _ _ hB1
    calc E * ∑ l, sz j i l + 1 ≤ E * (p * ((Q + 1) * B ^ (p - rk i - 1))) + B ^ (p - rk i - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h2) h0
      _ = B * B ^ (p - rk i - 1) := by rw [hB]; ring
      _ = b i := by
          rw [← pow_succ']
          have := hrk i
          exact congrArg (B ^ ·) (by omega)
  refine ⟨B ^ p, p + 1, fun w hw n hn G u j => ?_⟩
  have hw0 : 0 < w := by omega
  induction j with
  | zero =>
    intro _ A hA hfree
    exfalso
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by simpa using hA)
    apply hfree
    rw [DGraph.induce_contains_iff]
    refine ⟨⟨fun _ => a, fun x y _ => funext fun i => i.elim0⟩, fun _ => ha, ?_⟩
    rintro e ⟨i, -⟩
    exact i.elim0
  | succ j ih =>
    intro hj A hA hfree
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · refine ⟨∅, empty_subset _, rfl, fun h => ?_⟩
      obtain ⟨φ, hφ, -⟩ := DGraph.induce_contains_iff.mp h
      exact absurd (hφ (Classical.arbitrary V, ⟨0, Nat.pow_pos hB1⟩)) (notMem_empty _)
    set M := (u * w) ^ j with hM
    by_cases hcase : ∃ A' ⊆ A, M ≤ #A' ∧ ¬ (G.induce A').Contains (F.lexPower j)
    · obtain ⟨A', hA', h1, h2⟩ := hcase
      obtain ⟨U, hU, h3⟩ := ih (by omega) A' h1 h2
      exact ⟨U, hU.trans hA', h3⟩
    push Not at hcase
    have hApos : 0 < #A := lt_of_lt_of_le (by positivity) hA
    have huA : u ≤ #A := by
      calc u ≤ u * w := Nat.le_mul_of_pos_right _ hw0
        _ ≤ (u * w) ^ (j + 1) := Nat.le_self_pow (by omega) _
        _ ≤ _ := hA
    -- the common neighbourhoods, for all choices of the other parts
    let nb : (V → Finset (Fin n)) → V → Finset (Fin n) := fun S i =>
      {v ∈ A | Joined F G (Function.update S i {v})}
    let N : (i : V) → ((l : V) → Fin (sz j i l) → Fin n) → Finset (Fin n) := fun i c =>
      nb (fun l => univ.image (c l)) i
    let bad : (i : V) → ((l : V) → Fin (sz j i l) → Fin n) → Finset (Finset (Fin n)) := fun i c =>
      if #(N i c) < M then {U ∈ powersetCard u A | b i ≤ #(N i c ∩ U)} else ∅
    have hC : 0 < #(powersetCard u A) := by rw [card_powersetCard]; exact Nat.choose_pos huA
    have hbad : ∀ i c, #(bad i c) * w ^ b i ≤ #(powersetCard u A) := by
      intro i c
      simp only [bad]
      split_ifs with h
      · have h1 := card_inter_ge_le A (N i c) (filter_subset _ _) huA (b i)
        have h2 : #(N i c) * u * w ≤ #A := by
          calc #(N i c) * u * w ≤ M * u * w := by gcongr
            _ = (u * w) ^ (j + 1) := by rw [hM]; ring
            _ ≤ _ := hA
        refine Nat.le_of_mul_le_mul_right (c := #A ^ b i) ?_ (by positivity)
        calc _ = #{U ∈ powersetCard u A | b i ≤ #(N i c ∩ U)} * #A ^ b i * w ^ b i := by ring
          _ ≤ (#(N i c) * u) ^ b i * #(powersetCard u A) * w ^ b i := Nat.mul_le_mul_right _ h1
          _ = (#(N i c) * u * w) ^ b i * #(powersetCard u A) := by ring
          _ ≤ #A ^ b i * #(powersetCard u A) := by gcongr
          _ = _ := by ring
      · simp
    have hsum : ∀ i, (∑ c, #(bad i c)) * w ≤ #(powersetCard u A) := by
      intro i
      have h1 : Fintype.card ((l : V) → Fin (sz j i l) → Fin n) ≤ w ^ (E * ∑ l, sz j i l) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [prod_pow_eq_pow_sum, pow_mul]
        exact Nat.pow_le_pow_left hn _
      refine Nat.le_of_mul_le_mul_right (c := w ^ (E * ∑ l, sz j i l)) ?_ (by positivity)
      calc (∑ c, #(bad i c)) * w * w ^ (E * ∑ l, sz j i l)
          = (∑ c, #(bad i c)) * w ^ (E * ∑ l, sz j i l + 1) := by ring
        _ ≤ (∑ c, #(bad i c)) * w ^ b i := by
            gcongr
            exact hsz j (by omega) i
        _ = ∑ c, #(bad i c) * w ^ b i := by rw [sum_mul]
        _ ≤ ∑ _c : (l : V) → Fin (sz j i l) → Fin n, #(powersetCard u A) :=
            sum_le_sum fun c _ => hbad i c
        _ = Fintype.card ((l : V) → Fin (sz j i l) → Fin n) * #(powersetCard u A) := by simp
        _ ≤ w ^ (E * ∑ l, sz j i l) * #(powersetCard u A) := Nat.mul_le_mul_right _ h1
        _ = _ := by ring
    obtain ⟨U, hUmem, hU⟩ : ∃ U ∈ powersetCard u A, ∀ i c, U ∉ bad i c := by
      by_contra! hcon
      have h1 : #(powersetCard u A) ≤ ∑ i, ∑ c, #(bad i c) := by
        calc #(powersetCard u A) ≤ #(univ.biUnion fun i => univ.biUnion (bad i)) :=
              card_le_card fun U hU => by
                obtain ⟨i, c, h⟩ := hcon U hU
                exact mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨c, mem_univ _, h⟩⟩
          _ ≤ ∑ i, #(univ.biUnion (bad i)) := card_biUnion_le
          _ ≤ _ := sum_le_sum fun i _ => card_biUnion_le
      have h2 : #(powersetCard u A) * w ≤ p * #(powersetCard u A) := by
        calc #(powersetCard u A) * w ≤ (∑ i, ∑ c, #(bad i c)) * w := Nat.mul_le_mul_right _ h1
          _ = ∑ i, (∑ c, #(bad i c)) * w := by rw [sum_mul]
          _ ≤ ∑ _i : V, #(powersetCard u A) := sum_le_sum fun i _ => hsum i
          _ = _ := by simp [hp]
      nlinarith
    obtain ⟨hUA, hUc⟩ := mem_powersetCard.mp hUmem
    refine ⟨U, hUA, hUc, fun hcon => hfree ?_⟩
    -- a copy of `F(t)` in `U`, whose parts are replaced one at a time
    obtain ⟨φ, hφU, hφ⟩ := DGraph.induce_contains_iff.mp hcon
    let part : (l : V) → Fin (b l) → Fin n := fun l x => φ (l, Fin.castLE (hbt l) x)
    have hpartinj : ∀ l, Function.Injective (part l) := fun l x y h => by
      have := (Prod.mk.inj (φ.injective h)).2
      exact Fin.castLE_injective _ this
    let S₀ : V → Finset (Fin n) := fun l => univ.image (part l)
    have hS₀c : ∀ l, #(S₀ l) = b l := fun l => by
      rw [card_image_of_injective _ (hpartinj l)]; simp
    have hS₀U : ∀ l, S₀ l ⊆ U := fun l x hx => by
      obtain ⟨y, -, rfl⟩ := mem_image.mp hx
      exact hφU _
    have hS₀ : Joined F G S₀ := by
      constructor
      · intro l l' hl
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨y, -, rfl⟩ := mem_image.mp hx
        obtain ⟨y', -, h⟩ := mem_image.mp hx'
        exact hl (Prod.mk.inj (φ.injective h)).1.symm
      · intro e he g hg
        choose y _ hy using fun l => mem_image.mp (hg l)
        let z : V → V × Fin (B ^ p) := fun l => (l, Fin.castLE (hbt l) (y l))
        have hz : Function.Injective z := fun l l' h => (Prod.mk.inj h).1
        have : e.image g = (e.image z).map φ := by
          rw [map_eq_image, image_image]
          exact image_congr fun l _ => (hy l).symm
        rw [this]
        apply hφ
        rw [DGraph.mem_blowup, card_image_of_injective _ hz, image_image]
        refine ⟨F.card_edge e he, ?_⟩
        have : e.image (Prod.fst ∘ z) = e := by
          have h : (Prod.fst ∘ z) = id := rfl
          rw [h, image_id]
        rwa [this]
    have hreplace : ∀ m ≤ p, ∃ S : V → Finset (Fin n), Joined F G S ∧
        (∀ l, rk l < m → #(S l) = p ^ j ∧ ∃ ψ : (Fin j → V) ↪ Fin n, (∀ x, ψ x ∈ S l) ∧
          (∀ x, ψ x ∈ A) ∧ ∀ e ∈ (F.lexPower j).edges, e.map ψ ∈ G.edges) ∧
        ∀ l, m ≤ rk l → S l = S₀ l := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨S₀, hS₀, fun l hl => absurd hl (by omega), fun _ _ => rfl⟩
      | succ m ihm =>
        intro hm
        obtain ⟨S, hS, hold, hnew⟩ := ihm (by omega)
        obtain ⟨i, hi⟩ := hrksurj m (by omega)
        have hSi : S i = S₀ i := hnew i (by omega)
        -- the other parts are among the choices of the union bound
        have hc : ∀ l, ∃ c : Fin (sz j i l) → Fin n, l ≠ i → univ.image c = S l := by
          intro l
          by_cases hl : l = i
          · subst hl
            have : sz j l l = 0 := by simp [sz]
            exact ⟨fun x => absurd x.2 (by omega), fun h => absurd rfl h⟩
          · obtain ⟨c, hc⟩ := exists_image_eq (S l) (s := sz j i l) (by
              rcases lt_or_gt_of_ne (fun h => hl (hrkinj _ _ h) : rk l ≠ rk i) with h | h
              · rw [(hold l (by omega)).1]; simp [sz, h]
              · rw [hnew l (by omega), hS₀c]; simp [sz, h, h.not_gt])
            exact ⟨c, fun _ => hc⟩
        choose c hc using hc
        have hupd : ∀ C, Function.update (fun l => univ.image (c l)) i C = Function.update S i C := by
          intro C
          funext l
          by_cases hl : l = i
          · subst hl; simp
          · rw [Function.update_of_ne hl, Function.update_of_ne hl, hc l hl]
        have hNsub : S₀ i ⊆ N i c ∩ U := by
          have hj' : Joined F G (Function.update S i (S₀ i)) := by
            rw [← hSi, Function.update_eq_self]; exact hS
          have := (joined_update_iff (card_pos.mp (by rw [hS₀c]; exact hb1 i))).mp hj'
          intro v hv
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨hUA (hS₀U i hv), ?_⟩, hS₀U i hv⟩
          rw [hupd]
          exact this v hv
        have hbig : M ≤ #(N i c) := by
          by_contra! h
          apply hU i c
          simp only [bad, ite_eq_left h]
          exact mem_filter.mpr ⟨hUmem, by rw [← hS₀c i]; exact card_le_card hNsub⟩
        obtain ⟨ψ, hψN, hψ⟩ := DGraph.induce_contains_iff.mp (hcase _ (filter_subset _ _) hbig)
        have hψmem : ∀ v ∈ univ.map ψ, v ∈ N i c := fun v hv => by
          obtain ⟨x, -, rfl⟩ := mem_map.mp hv
          exact hψN x
        refine ⟨Function.update S i (univ.map ψ), ?_, fun l hl => ?_, fun l hl => ?_⟩
        · rw [joined_update_iff (by simp)]
          intro v hv
          have := (mem_filter.mp (hψmem v hv)).2
          rwa [hupd] at this
        · by_cases hli : l = i
          · subst hli
            rw [Function.update_self]
            exact ⟨by simp [hp], ψ, fun x => mem_map_of_mem _ (mem_univ _),
              fun x => (mem_filter.mp (hψN x)).1, hψ⟩
          · rw [Function.update_of_ne hli]
            have : rk l ≠ m := fun h => hli (hrkinj _ _ (h.trans hi.symm))
            exact hold l (by omega)
        · have : l ≠ i := by rintro rfl; omega
          rw [Function.update_of_ne this]
          exact hnew l (by omega)
    obtain ⟨S, hS, hold, -⟩ := hreplace p le_rfl
    exact contains_of_joined hd hS fun l => (hold l (hrk l)).2

end ErdosRogers
