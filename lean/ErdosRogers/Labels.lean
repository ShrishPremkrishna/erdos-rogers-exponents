import ErdosRogers.Basic
import ErdosRogers.Counting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! # The label `d`-graph (Lemma 3.2)

The paper takes a random collection of `q`-sets and deletes some of them. Here the sets come from
lines instead. The points are those of `𝔽_p³` and the lines are those with a direction
`(1, t, t²)`. Two points lie on at most one of these lines, and no three lines form a triangle,
because three different directions are linearly independent. The points of each line get random
colours in `V(F)`, and a `d`-set on a line is an edge if its colours form an edge of `F`. -/

open Finset

namespace ErdosRogers

/-- The points of `𝔽_p³`. -/
abbrev Pt (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- The line with direction `(1, t, t²)` through `x`, given by its point with first coordinate `0`. -/
def lineOf {p : ℕ} (t : ZMod p) (x : Pt p) : ZMod p × ZMod p :=
  (x.2.1 - t * x.1, x.2.2 - t ^ 2 * x.1)

variable {p : ℕ} [Fact p.Prime]

lemma eq_of_lineOf_eq_of_fst {t : ZMod p} {x y : Pt p} (h : lineOf t x = lineOf t y)
    (h1 : x.1 = y.1) : x = y := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [lineOf, Prod.mk.injEq] at h h1 ⊢
  subst h1
  simpa using h

/-- Two different points lie on at most one line. -/
lemma dir_unique {t u : ZMod p} {x y : Pt p} (hxy : x ≠ y) (ht : lineOf t x = lineOf t y)
    (hu : lineOf u x = lineOf u y) : t = u := by
  have h1 : x.1 - y.1 ≠ 0 := fun h => hxy (eq_of_lineOf_eq_of_fst ht (sub_eq_zero.mp h))
  simp only [lineOf, Prod.mk.injEq] at ht hu
  apply mul_right_cancel₀ h1
  linear_combination hu.1 - ht.1

/-- There are no triangles. -/
lemma no_triangle {t u w : ZMod p} {x y z : Pt p} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : lineOf t x = lineOf t y) (h2 : lineOf u y = lineOf u z)
    (h3 : lineOf w x = lineOf w z) : t = u ∧ t = w := by
  have a1 : x.1 - y.1 ≠ 0 := fun h => hxy (eq_of_lineOf_eq_of_fst h1 (sub_eq_zero.mp h))
  have a2 : y.1 - z.1 ≠ 0 := fun h => hyz (eq_of_lineOf_eq_of_fst h2 (sub_eq_zero.mp h))
  have a3 : x.1 - z.1 ≠ 0 := fun h => hxz (eq_of_lineOf_eq_of_fst h3 (sub_eq_zero.mp h))
  simp only [lineOf, Prod.mk.injEq] at h1 h2 h3
  have e1 : (x.1 - y.1) * (t - w) + (y.1 - z.1) * (u - w) = 0 := by
    linear_combination h3.1 - h1.1 - h2.1
  have e2 : (x.1 - y.1) * (t ^ 2 - w ^ 2) + (y.1 - z.1) * (u ^ 2 - w ^ 2) = 0 := by
    linear_combination h3.2 - h1.2 - h2.2
  have e3 : (x.1 - y.1) * ((t - w) * (t - u)) = 0 := by
    linear_combination e2 - (u + w) * e1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left a1) with h | h
  · have hw : t = w := sub_eq_zero.mp h
    subst hw
    have : u - t = 0 := by
      have : (y.1 - z.1) * (u - t) = 0 := by linear_combination e1
      exact (mul_eq_zero.mp this).resolve_left a2
    exact ⟨(sub_eq_zero.mp this).symm, rfl⟩
  · have hu : t = u := sub_eq_zero.mp h
    subst hu
    have : (x.1 - z.1) * (t - w) = 0 := by linear_combination e1
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left a3)⟩

/-- A random colouring of the points of every line: every large set of points contains points of all
colours on one line. -/
lemma exists_colouring {V : Type*} [Fintype V] [DecidableEq V] (hV : 1 ≤ Fintype.card V) :
    ∃ g : ZMod p × Pt p → V, ∀ X : Finset (Pt p), 2 * Fintype.card V ^ 2 * p ^ 2 ≤ #X →
      ∃ (t : ZMod p) (l : ZMod p × ZMod p), ∀ c : V, ∃ x ∈ X, lineOf t x = l ∧ g (t, x) = c := by
  by_contra! hcon
  set q := Fintype.card V with hq
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcardp : Fintype.card (ZMod p) = p := ZMod.card p
  have hPt : Fintype.card (Pt p) = p ^ 3 := by simp [Pt, hcardp]; ring
  -- every colouring fails for some set `X` and some choice `a` of a missing colour on each line
  let I := Finset (Pt p) × (ZMod p × ZMod p × ZMod p → V)
  let bad : I → Finset (ZMod p × Pt p → V) := fun i =>
    if 2 * q ^ 2 * p ^ 2 ≤ #i.1 then
      Fintype.piFinset fun u : ZMod p × Pt p =>
        if u.2 ∈ i.1 then univ.erase (i.2 (u.1, lineOf u.1 u.2)) else univ
    else ∅
  have hcover : (univ : Finset (ZMod p × Pt p → V)) ⊆ univ.biUnion bad := by
    intro g _
    obtain ⟨X, hX, h⟩ := hcon g
    choose a ha using h
    refine mem_biUnion.mpr ⟨(X, fun l => a l.1 l.2), mem_univ _, ?_⟩
    simp only [bad, ite_eq_left hX, Fintype.mem_piFinset]
    rintro ⟨t, x⟩
    split_ifs with hx
    · simpa using ha t _ x hx rfl
    · simp
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hV
  have hbad : ∀ i, (#(bad i) : ℝ) ≤ Real.exp (-(2 * q * p ^ 3)) * q ^ (p ^ 4) := by
    intro i
    simp only [bad]
    split_ifs with hX
    · rw [Fintype.card_piFinset]
      push_cast
      have h1 : ∀ u : ZMod p × Pt p, ((#(if u.2 ∈ i.1 then
          univ.erase (i.2 (u.1, lineOf u.1 u.2)) else univ) : ℕ) : ℝ)
          = q * (if u.2 ∈ i.1 then (1 - 1 / q : ℝ) else 1) := by
        intro u
        split_ifs
        · rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hV]
          field_simp
          simp [hq]
        · simp [hq]
      rw [prod_congr rfl fun u _ => h1 u, prod_mul_distrib, prod_const, prod_ite, prod_const,
        prod_const_one, mul_one, card_univ, Fintype.card_prod, hPt, hcardp]
      have h2 : #(univ.filter fun u : ZMod p × Pt p => u.2 ∈ i.1) = p * #i.1 := by
        have : (univ.filter fun u : ZMod p × Pt p => u.2 ∈ i.1) = univ ×ˢ i.1 := by ext; simp
        rw [this, card_product, card_univ, hcardp]
      rw [h2, mul_comm, show p * p ^ 3 = p ^ 4 by ring]
      gcongr
      have h3 : (0 : ℝ) ≤ 1 - 1 / q := by
        rw [sub_nonneg, div_le_one hqpos]; exact_mod_cast hV
      calc (1 - 1 / q : ℝ) ^ (p * #i.1) ≤ Real.exp (-(1 / q)) ^ (p * #i.1) := by
            gcongr
            linarith [Real.add_one_le_exp (-(1 / q) : ℝ)]
        _ = Real.exp (-(p * #i.1 / q)) := by
            rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            rw [neg_le_neg_iff, le_div_iff₀ hqpos]
            have : ((2 * q ^ 2 * p ^ 2 : ℕ) : ℝ) ≤ #i.1 := by exact_mod_cast hX
            push_cast at this
            nlinarith [(by exact_mod_cast hp : (0 : ℝ) < p)]
    · simp only [card_empty, Nat.cast_zero]; positivity
  have hI : (Fintype.card I : ℝ) = (2 * q) ^ (p ^ 3) := by
    have : Fintype.card I = 2 ^ (p ^ 3) * q ^ (p ^ 3) := by
      simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, hPt, ← hq]
    rw [this]; push_cast; ring
  have htotal : (q : ℝ) ^ (p ^ 4) ≤ (2 * q) ^ (p ^ 3) * (Real.exp (-(2 * q * p ^ 3)) * q ^ (p ^ 4)) := by
    have h1 : #(univ : Finset (ZMod p × Pt p → V)) = q ^ (p ^ 4) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_prod, hPt, hcardp]; ring
    have h2 := (card_le_card hcover).trans card_biUnion_le
    rw [h1] at h2
    calc (q : ℝ) ^ (p ^ 4) ≤ ∑ i, (#(bad i) : ℝ) := by exact_mod_cast h2
      _ ≤ ∑ _i : I, Real.exp (-(2 * q * p ^ 3)) * q ^ (p ^ 4) := sum_le_sum fun i _ => hbad i
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, hI]
  have hlt : (2 * q : ℝ) ^ (p ^ 3) * Real.exp (-(2 * q * p ^ 3)) < 1 := by
    have h1 : (2 * q : ℝ) < Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
    calc (2 * q : ℝ) ^ (p ^ 3) * Real.exp (-(2 * q * p ^ 3))
        < Real.exp (2 * q) ^ (p ^ 3) * Real.exp (-(2 * q * p ^ 3)) := by gcongr
      _ = 1 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          push_cast
          rw [show (p : ℝ) ^ 3 * (2 * q) + -(2 * q * p ^ 3) = 0 by ring, Real.exp_zero]
  have hpos : (0 : ℝ) < q ^ (p ^ 4) := by positivity
  nlinarith

variable {d : ℕ} {V : Type*}

/-- The `d`-graph on the points of `𝔽_p³` given by a colouring of the lines. -/
def labelGraph [DecidableEq V] (F : DGraph d V) (g : ZMod p × Pt p → V) : DGraph d (Pt p) where
  edges := {e | #e = d ∧ ∃ t : ZMod p, (∀ x ∈ e, ∀ y ∈ e, lineOf t x = lineOf t y) ∧
    e.image (fun x => g (t, x)) ∈ F.edges}
  card_edge _ h := h.1

/-- **Lemma 3.2.** For every prime `p` there is a `d`-graph `P` on `p³` vertices such that
(P1) every set of at least `2 |V(F)|² p²` vertices contains an induced copy of `F`, and
(P2) if every two vertices of `S` lie in a common edge of `P` and `S` has at least two vertices,
then `P[S]` is contained in `F`. -/
lemma exists_labelGraph [Fintype V] (F : DGraph d V) (hd : 2 ≤ d) (hV : 1 ≤ Fintype.card V)
    (p : ℕ) [Fact p.Prime] :
    ∃ P : DGraph d (Pt p),
      (∀ X : Finset (Pt p), 2 * Fintype.card V ^ 2 * p ^ 2 ≤ #X →
        ∃ x : V ↪ Pt p, (∀ v, x v ∈ X) ∧ ∀ e : Finset V, e ∈ F.edges ↔ e.map x ∈ P.edges) ∧
      (∀ S : Finset (Pt p), (∃ x ∈ S, ∃ y ∈ S, x ≠ y) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ e ∈ P.edges, x ∈ e ∧ y ∈ e) →
        ∃ φ : Pt p → V, Set.InjOn φ S ∧ ∀ [DecidableEq V], ∀ e ∈ P.edges, e ⊆ S → e.image φ ∈ F.edges) := by
  classical
  obtain ⟨g, hg⟩ := exists_colouring (p := p) hV
  refine ⟨labelGraph F g, fun X hX => ?_, fun S hS hcov => ?_⟩
  · obtain ⟨t, l, h⟩ := hg X hX
    choose x hx hl hc using h
    have hinj : Function.Injective x := fun a b hab => by rw [← hc a, ← hc b, hab]
    refine ⟨⟨x, hinj⟩, hx, fun e => ?_⟩
    have himg : (e.map ⟨x, hinj⟩).image (fun y => g (t, y)) = e := by
      ext c; simp [hc]
    constructor
    · intro he
      refine ⟨by rw [card_map, F.card_edge e he], t, ?_, by rwa [himg]⟩
      simp [hl]
    · rintro ⟨hcard, u, hu, he⟩
      rw [card_map] at hcard
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < #e)
      have : t = u := dir_unique (hinj.ne hab) ((hl a).trans (hl b).symm)
        (hu _ (by simpa using ha) _ (by simpa using hb))
      subst this
      rwa [himg] at he
  · obtain ⟨x, hx, y, hy, hxy⟩ := hS
    obtain ⟨e, ⟨-, t, ht, -⟩, hxe, hye⟩ := hcov x hx y hy hxy
    have hline : ∀ z ∈ S, lineOf t x = lineOf t z := by
      intro z hz
      by_cases hzx : x = z
      · rw [hzx]
      by_cases hzy : y = z
      · rw [← hzy]; exact ht x hxe y hye
      obtain ⟨e1, ⟨-, w, hw, -⟩, hxe1, hze1⟩ := hcov x hx z hz hzx
      obtain ⟨e2, ⟨-, u, hu, -⟩, hye2, hze2⟩ := hcov y hy z hz hzy
      have := no_triangle hxy hzy hzx (ht x hxe y hye) (hu y hye2 z hze2) (hw x hxe1 z hze1)
      rw [this.2]
      exact hw x hxe1 z hze1
    have hdir : ∀ e ∈ (labelGraph F g).edges, ∀ a ∈ e, ∀ b ∈ e, a ∈ S → b ∈ S → a ≠ b →
        (e.image (fun x => g (t, x)) ∈ F.edges) ∧ #e = d := by
      rintro e ⟨hc, u, hu, he⟩ a ha b hb haS hbS hab
      have : t = u := dir_unique hab ((hline a haS).symm.trans (hline b hbS)) (hu a ha b hb)
      subst this
      exact ⟨he, hc⟩
    refine ⟨fun x => g (t, x), ?_, ?_⟩
    · intro a ha b hb hab
      by_contra hne
      obtain ⟨e, he, hae, hbe⟩ := hcov a ha b hb hne
      obtain ⟨h1, h2⟩ := hdir e he a hae b hbe ha hb hne
      exact hne (card_image_iff.mp ((F.card_edge _ h1).trans h2.symm) hae hbe hab)
    · intro inst e he heS
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [he.1]; omega : 1 < #e)
      convert (hdir e he a ha b hb (heS ha) (heS hb) hab).1

end ErdosRogers
