import ErdosRogers.Replace
import ErdosRogers.Upper

/-! # Blow-ups, the depth, and Theorem 1.2 (i) -/

open Finset Filter

namespace ErdosRogers

variable {d : ℕ} {V W : Type*}

/-! ## Blow-ups and powers -/

namespace DGraph

/-- `F^{∘k}(u) ⊆ F(u)^{∘k}`, the first inclusion of (2.2). -/
lemma lexPower_blowup_contains (F : DGraph d V) {k : ℕ} (hk : 1 ≤ k) (u : ℕ) :
    ((F.blowup u).lexPower k).Contains ((F.lexPower k).blowup u) := by
  classical
  -- the index goes to the last letter
  let Φ : (Fin k → V) × Fin u → Fin k → V × Fin u := fun x i =>
    (x.1 i, if i.1 + 1 = k then x.2 else ⟨0, x.2.pos⟩)
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, a⟩ ⟨y, c⟩ h
    have h1 : x = y := funext fun i => (Prod.mk.inj (congrFun h i)).1
    have h2 := (Prod.mk.inj (congrFun h ⟨k - 1, by omega⟩)).2
    simp only [Nat.sub_add_cancel hk, ite_true] at h2
    rw [h1, h2]
  refine ⟨⟨Φ, hΦ⟩, fun e he => ?_⟩
  obtain ⟨hcard, hfst⟩ := mem_blowup.mp he
  obtain ⟨i, hi, hc, hF⟩ := mem_lexPower.mp hfst
  have hinj : Set.InjOn (fun x : (Fin k → V) × Fin u => x.1 i) e := by
    rw [image_image] at hF
    exact card_image_iff.mp ((F.card_edge _ hF).trans hcard.symm)
  refine mem_lexPower.mpr ⟨i, ?_, by rw [card_map, hcard], ?_⟩
  · intro x' hx y' hy j hj
    obtain ⟨x, hxe, rfl⟩ := mem_map.mp hx
    obtain ⟨y, hye, rfl⟩ := mem_map.mp hy
    have h1 := hi _ (mem_image_of_mem _ hxe) _ (mem_image_of_mem _ hye) j hj
    have h2 : j.1 + 1 ≠ k := by
      have := Fin.lt_def.mp hj
      have := i.2
      omega
    simp [Φ, h1, h2]
  · rw [map_eq_image, image_image, mem_blowup]
    constructor
    · rw [card_image_of_injOn, hcard]
      intro x hx y hy h
      exact hinj hx hy (Prod.mk.inj h).1
    · rw [image_image] at hF ⊢
      exact hF

/-- `F(u)(t) ⊆ F(u t)`. -/
lemma blowup_contains_blowup_blowup (F : DGraph d V) (u t : ℕ) :
    (F.blowup (u * t)).Contains ((F.blowup u).blowup t) := by
  classical
  refine ⟨⟨fun x => (x.1.1, finProdFinEquiv (x.1.2, x.2)), ?_⟩, fun e he => ?_⟩
  · rintro ⟨⟨x, a⟩, b⟩ ⟨⟨y, a'⟩, b'⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · obtain ⟨hcard, h⟩ := mem_blowup.mp he
    obtain ⟨-, h⟩ := mem_blowup.mp h
    refine mem_blowup.mpr ⟨by rw [card_map, hcard], ?_⟩
    rw [map_eq_image, image_image]
    rw [image_image] at h
    exact h

/-- `F ⊆ F(1)`. -/
lemma blowup_one_contains (F : DGraph d V) : (F.blowup 1).Contains F := by
  classical
  refine ⟨⟨fun x => (x, 0), fun x y h => (Prod.mk.inj h).1⟩, fun e he => ?_⟩
  refine mem_blowup.mpr ⟨by rw [card_map, F.card_edge e he], ?_⟩
  rw [map_eq_image, image_image]
  have : e.image (Prod.fst ∘ fun x : V => (x, (0 : Fin 1))) = e := image_id
  change e.image (Prod.fst ∘ fun x : V => (x, (0 : Fin 1))) ∈ _
  rwa [this]

/-! ## The depth -/

lemma depth_spec {F : DGraph d V} {H : DGraph d W} {D : ℕ} (h : depth F H = D) :
    1 ≤ D ∧ ∃ t, ((F.lexPower D).blowup t).Contains H := by
  have hne : {D : ℕ∞ | ∃ k : ℕ, D = k ∧ 1 ≤ k ∧ ∃ t : ℕ,
      ((F.lexPower k).blowup t).Contains H}.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    rw [depth, h0, sInf_empty] at h
    exact ENat.natCast_ne_top D h.symm
  obtain ⟨k, hk, h1, h2⟩ := csInf_mem hne
  have : D = k := by
    rw [depth, hk] at h
    exact_mod_cast h.symm
  rw [this]
  exact ⟨h1, h2⟩

lemma not_contains_of_lt_depth {F : DGraph d V} {H : DGraph d W} {k : ℕ} (hk : 1 ≤ k)
    (h : k < depth F H) : ¬ (F.lexPower k).Contains H := by
  intro hcon
  have : depth F H ≤ k :=
    sInf_le ⟨k, rfl, hk, 1, (blowup_one_contains _).trans hcon⟩
  exact absurd h (not_lt.mpr this)

/-! ## The lower bound -/

/-- **Proposition 2.1** in the form used: if `H` is contained in `F^{∘k}(u)`, then there is a `t`
such that `f_{F(t),H}(n) ≥ n^(1/k - ε)` for all large `n`. -/
lemma f_lower [Finite V] {F : DGraph d V} {H : DGraph d W} (hd : 1 ≤ d)
    (hH : H.edges.Nonempty) {k u : ℕ} (hk : 1 ≤ k)
    (hcon : ((F.lexPower k).blowup u).Contains H) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / (k : ℝ) - ε) ≤ f (F.blowup t) H n := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- `F(u)` has a vertex, since `H` is contained in `F^{∘k}(u)`
  have hne : Nonempty (V × Fin u) := by
    obtain ⟨φ, -⟩ := hcon
    obtain ⟨e, he⟩ := hH
    obtain ⟨v, -⟩ : e.Nonempty := card_pos.mp (by rw [H.card_edge e he]; omega)
    exact ⟨((φ v).1 ⟨0, hk⟩, (φ v).2)⟩
  set ε₁ := min ε (1 / k) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by positivity)
  obtain ⟨E, hE⟩ := exists_nat_ge (1 / (ε₁ / 2))
  have hE' : 1 ≤ ε₁ / 2 * E := by
    rw [div_le_iff₀ (by positivity)] at hE
    linarith
  obtain ⟨t, w₀, hmain⟩ := exists_free_subset (F.blowup u) hd k E
  refine ⟨u * t, ?_⟩
  have ht1 : ∀ᶠ n : ℕ in atTop, (w₀ : ℝ) ≤ (n : ℝ) ^ (ε₁ / 2) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ht2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ (ε₁ / 2) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [ht1, ht2, eventually_ge_atTop 1] with n h1 h2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r : ℝ := (n : ℝ) ^ (ε₁ / 2) with hr
  set w := ⌈r⌉₊ with hw
  have hrw : r ≤ w := Nat.le_ceil r
  have hw2 : (w : ℝ) ≤ 2 * r := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ r)).le
    linarith
  have hw0 : (0 : ℝ) < w := by linarith
  set v := ⌊(n : ℝ) ^ (1 / (k : ℝ)) / w⌋₊ with hv
  have hwn : n ≤ w ^ E := by
    have : (n : ℝ) ≤ w ^ E := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (ε₁ / 2 * E) := Real.rpow_le_rpow_of_exponent_le hn1 hE'
        _ = r ^ E := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ w ^ E := by gcongr
    exact_mod_cast this
  have hvw : (v * w) ^ k ≤ n := by
    have h3 : (v : ℝ) * w ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by
      rw [← le_div_iff₀ hw0]
      exact Nat.floor_le (by positivity)
    have : ((v : ℝ) * w) ^ k ≤ n := by
      calc ((v : ℝ) * w) ^ k ≤ ((n : ℝ) ^ (1 / (k : ℝ))) ^ k := by gcongr
        _ = n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk0.ne',
              Real.rpow_one]
    exact_mod_cast this
  have hf : v ≤ f (F.blowup (u * t)) H n := by
    refine le_f hH fun G hG => ?_
    have hG' : ¬ (G.induce univ).Contains ((F.blowup u).lexPower k) := fun h => by
      have h3 := (h.trans (lexPower_blowup_contains F hk u)).trans hcon
      obtain ⟨φ, -, hφ⟩ := induce_contains_iff.mp h3
      exact hG ⟨φ, hφ⟩
    obtain ⟨U, -, hU, hfree⟩ := hmain w (by exact_mod_cast h1.trans hrw) n hwn G v k le_rfl univ
      (by simpa using hvw) hG'
    exact ⟨U, hU.ge, fun h => hfree (h.trans (blowup_contains_blowup_blowup F u t))⟩
  have hexp : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ) - ε₁) :=
    Real.one_le_rpow hn1 (by linarith [min_le_right ε (1 / (k : ℝ))])
  calc (n : ℝ) ^ (1 / (k : ℝ) - ε) ≤ (n : ℝ) ^ (1 / (k : ℝ) - ε₁) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [min_le_left ε (1 / (k : ℝ))])
    _ ≤ (n : ℝ) ^ (1 / (k : ℝ) - ε₁) * (r / 2) - 1 := by nlinarith
    _ = (n : ℝ) ^ (1 / (k : ℝ)) / (2 * r) - 1 := by
        have : (n : ℝ) ^ (1 / (k : ℝ)) = (n : ℝ) ^ (1 / (k : ℝ) - ε₁) * (r * r) := by
          rw [hr, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
        rw [this]
        have : r ≠ 0 := by linarith
        field_simp
    _ ≤ (n : ℝ) ^ (1 / (k : ℝ)) / w - 1 := by gcongr
    _ ≤ v := (Nat.sub_one_lt_floor _).le
    _ ≤ _ := by exact_mod_cast hf

end DGraph

end ErdosRogers
