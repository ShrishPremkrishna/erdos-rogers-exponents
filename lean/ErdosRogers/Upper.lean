import ErdosRogers.Labels
import ErdosRogers.LargeSets
import ErdosRogers.Random
import ErdosRogers.Tournament
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The upper bound: Proposition 3.1 and Theorem 1.2 (ii) -/

open Finset Filter

namespace ErdosRogers

variable {d : ℕ} {V W : Type*}

/-- The number of vertices in Lemma 4.1 is at most a power of `p`, and the union bound holds for
all large `p`. -/
lemma eventually_tournament (L M c : ℕ) :
    ∀ᶠ p : ℕ in atTop, (2 : ℝ) ^ L * ((p : ℝ) ^ M) ^ p * (1 - 1 / 2 ^ c) ^ (p ^ 2) < 1 := by
  have hc : (0 : ℝ) < 1 / 2 ^ c := by positivity
  set δ : ℝ := 1 / 2 ^ c with hδ
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h1 : ∀ᶠ p : ℕ in atTop, M * Real.log p ≤ δ / 2 * p := by
    have := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
      (c := δ / (2 * (M + 1))) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with p hp hp1
    simp only [Function.comp, id, Real.norm_natCast] at hp
    have h2 := (le_abs_self _).trans hp
    have hM : (0 : ℝ) ≤ M := by positivity
    calc M * Real.log p ≤ M * (δ / (2 * (M + 1)) * p) := by gcongr
      _ = M / (M + 1) * (δ / 2 * p) := by field_simp
      _ ≤ 1 * (δ / 2 * p) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  filter_upwards [h1, eventually_ge_atTop 1,
    eventually_gt_atTop (⌈2 * (L : ℝ) / δ⌉₊)] with p hp hp1 hp2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hp3 : 2 * (L : ℝ) / δ < p := Nat.lt_of_ceil_lt hp2
  rw [div_lt_iff₀ hc] at hp3
  have e1 : (2 : ℝ) ^ L ≤ Real.exp L := by
    rw [← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2 : ((p : ℝ) ^ M) ^ p ≤ Real.exp (δ / 2 * p ^ 2) := by
    rw [← pow_mul, ← Real.exp_log hp0, ← Real.exp_natCast_mul, Real.exp_log hp0]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have e3 : (1 - δ) ^ (p ^ 2) ≤ Real.exp (-(δ * p ^ 2)) := by
    calc (1 - δ) ^ (p ^ 2) ≤ Real.exp (-δ) ^ (p ^ 2) := by
          gcongr
          linarith [Real.add_one_le_exp (-δ)]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hnn : 0 ≤ (1 - δ) ^ (p ^ 2) := pow_nonneg (by linarith) _
  calc (2 : ℝ) ^ L * ((p : ℝ) ^ M) ^ p * (1 - δ) ^ (p ^ 2)
      ≤ Real.exp L * Real.exp (δ / 2 * p ^ 2) * Real.exp (-(δ * p ^ 2)) := by gcongr
    _ = Real.exp (L - δ / 2 * p ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        nlinarith

/-- **Proposition 3.1** for special values of `n`. If `H` covers pairs and is not contained in
`F^{∘(k-1)}`, then `f^ind_{F,H}(n) ≤ p^(a + 9k + 7)` for `n ≤ p^(ak - 1)` and all large primes `p`.
Here `k = k' + 1` and `a k = e + 1`. -/
lemma fInd_le_pow [Finite V] [Finite W] {F : DGraph d V} {H : DGraph d W} (hd : 2 ≤ d)
    (hF : F.edges.Nonempty) (hcov : H.CoversPairs) {k' : ℕ} (hH : ¬ (F.lexPower k').Contains H)
    {a e : ℕ} (hae : a * (k' + 1) = e + 1) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, 1 ≤ n → n ≤ p ^ e →
      DGraph.fInd F H n ≤ p ^ (9 * (k' + 1)) * p ^ (a + 7) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨v₀, -⟩ : e₀.Nonempty := card_pos.mp (by rw [F.card_edge e₀ he₀]; omega)
  have hne : Nonempty V := ⟨v₀⟩
  set q := Fintype.card V with hq
  have hq1 : 1 ≤ q := Fintype.card_pos
  set k := k' + 1 with hk
  set l := a * k + 2 with hl
  set L := 10 * l + k with hL
  set K := 2 * q ^ 2 with hK
  filter_upwards [eventually_tournament L (e * q ^ 2) (L * q ^ 2),
    eventually_ge_atTop (4 * L * q ^ 2 + 1), eventually_ge_atTop (4 ^ L), eventually_ge_atTop
      (a * L ^ 2 + 1), eventually_ge_atTop ⌈12 * Real.exp L⌉₊,
    eventually_ge_atTop ⌈8 * Real.exp (L ^ 2)⌉₊, eventually_ge_atTop ⌈4 * Real.exp (L * K)⌉₊]
    with p ht hp1 hp2 hp3 hp4 hp5 hp6 hprime n hn hnp
  have : Fact p.Prime := ⟨hprime⟩
  have hp : 1 ≤ p := hprime.one_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpL : L ≤ p := by nlinarith [Nat.pow_pos (n := 2) hq1]
  rw [Nat.ceil_le] at hp4 hp5 hp6
  have hnp' : (n : ℝ) ≤ p ^ e := by exact_mod_cast hnp
  have hΛ : Fintype.card (Pt p) = p ^ 3 := by simp [Pt, ZMod.card]; ring
  have hy₀ : 2 ≤ p ^ (a + 7) := by
    calc 2 ≤ p := hprime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
  -- the label graph, the buckets, the labels and the tournaments
  obtain ⟨P, hP1, hP2⟩ := exists_labelGraph F hd hq1 p
  obtain ⟨β, hβ, hbuckets⟩ := exists_buckets (L := L) (l := l) (k := k) (p := p) (m := p ^ a)
    (n := n) (y₀ := p ^ (a + 7)) hn (Nat.pow_pos hp) hp (by omega) (by
      push_cast
      rw [← pow_mul, hae, pow_succ]
      have := Real.exp_pos (L : ℝ)
      calc 12 * n * Real.exp L = n * (12 * Real.exp L) := by ring
        _ ≤ p ^ e * p := by gcongr) (by
      push_cast
      calc (4 : ℝ) ^ L * (p ^ a) ^ (p ^ 5 * p ^ a * L * L)
          ≤ p * (p ^ a) ^ (p ^ 5 * p ^ a * L * L) := by gcongr; exact_mod_cast hp2
        _ = p ^ (1 + a * L ^ 2 * p ^ (a + 5)) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
        _ ≤ p ^ (p ^ (a + 7)) := by
            refine pow_le_pow_right₀ hp1' ?_
            have h1 : 1 ≤ p ^ (a + 5) := Nat.one_le_pow _ _ hp
            calc 1 + a * L ^ 2 * p ^ (a + 5) ≤ (a * L ^ 2 + 1) * p ^ (a + 5) := by nlinarith
              _ ≤ p * p ^ (a + 5) := Nat.mul_le_mul_right _ hp3
              _ = p ^ (a + 6) := by ring
              _ ≤ _ := Nat.pow_le_pow_right hp (by omega)) (by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (p : ℝ) ^ l = p ^ e * p * p * p := by rw [hl, hae]; ring
      rw [this]
      push_cast
      have h1 : (0 : ℝ) < p ^ e := by positivity
      calc (p : ℝ) * Real.exp (L ^ 2) * (2 * n) = n * p * (8 * Real.exp (L ^ 2)) * (1 / 4) := by ring
        _ ≤ p ^ e * p * p * (1 / 4) := by gcongr
        _ ≤ p ^ e * p * p * p * (1 / 4) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hp1'
        _ = _ := by ring)
  obtain ⟨α, hlabels⟩ := exists_labels (X := Pt p) (L := L) (l := l) (p := p) (n := n)
    (y₀ := p ^ (a + 7)) (s := 2 * q ^ 2 * p ^ 2) (K := K) β hp (by omega)
    (by rw [hΛ, hK]; apply le_of_eq; ring) (by
      rw [hΛ]
      calc (2 : ℝ) ^ (p ^ 3 * p ^ a * L) ≤ p ^ (p ^ 3 * p ^ a * L) := by
            gcongr; exact_mod_cast hprime.two_le
        _ ≤ p ^ (p ^ (a + 7)) := by
            refine pow_le_pow_right₀ hp1' ?_
            calc p ^ 3 * p ^ a * L ≤ p ^ 3 * p ^ a * p := Nat.mul_le_mul_left _ hpL
              _ = p ^ (a + 4) := by ring
              _ ≤ _ := Nat.pow_le_pow_right hp (by omega)) (by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (p : ℝ) ^ l = p ^ e * p * p * p := by rw [hl, hae]; ring
      rw [this]
      calc (p : ℝ) * Real.exp (L * K) * n = n * p * (4 * Real.exp (L * K)) * (1 / 4) := by ring
        _ ≤ p ^ e * p * p * (1 / 4) := by gcongr
        _ ≤ p ^ e * p * p * p * (1 / 4) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hp1'
        _ = _ := by ring)
  obtain ⟨T, hT, htour⟩ := exists_tournament (q := q) (p := p) β (by
    refine lt_of_le_of_lt ?_ ht
    have h1 : (0 : ℝ) ≤ 1 - 1 / 2 ^ (L * q ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h2 : (n : ℝ) ^ (q * p * q) ≤ (p ^ (e * q ^ 2)) ^ p := by
      calc (n : ℝ) ^ (q * p * q) ≤ (p ^ e) ^ (q * p * q) := by gcongr
        _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    gcongr)
  refine DGraph.fInd_le (construction P β α T)
    (construction_not_contains hd hT hβ (fun S h1 h2 => hP2 S h1 h2) hcov hH) fun U hU => ?_
  rw [DGraph.induce_containsInduced_iff]
  exact exists_induced_copy (l := l) (s := 2 * q ^ 2 * p ^ 2) hd hp hΛ hy₀ le_rfl
    (show 4 * L * q ^ 2 < p by omega) hβ
    hbuckets hlabels htour hP1 U hU.le

/-- **Proposition 3.1.** Let `k ≥ 1`. If `H` covers pairs and is not contained in `F^{∘(k-1)}`, then
`f^ind_{F,H}(n) ≤ n^(1/k + o(1))`. -/
lemma fInd_upper [Finite V] [Finite W] {F : DGraph d V} {H : DGraph d W} (hd : 2 ≤ d)
    (hF : F.edges.Nonempty) (hcov : H.CoversPairs) {k' : ℕ} (hH : ¬ (F.lexPower k').Contains H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (DGraph.fInd F H n : ℝ) ≤ (n : ℝ) ^ (1 / ((k' + 1 : ℕ) : ℝ) + ε) := by
  set k := k' + 1 with hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  -- the exponents
  set a := ⌈(9 * k + 8) / (ε / 2)⌉₊ + 2 with ha
  obtain ⟨e, he⟩ : ∃ e, a * k = e + 1 := ⟨a * k - 1, by
    have : 1 ≤ a * k := Nat.mul_pos (by omega) (by omega)
    omega⟩
  have he' : (a : ℝ) * k = e + 1 := by exact_mod_cast he
  have ha' : (9 * k + 8) / (ε / 2) + 2 ≤ (a : ℝ) := by
    rw [ha]; push_cast; gcongr; exact Nat.le_ceil _
  have hepos : (0 : ℝ) < e := by
    have : (0 : ℝ) ≤ (9 * k + 8) / (ε / 2) := by positivity
    nlinarith
  set E := 9 * k + (a + 7) with hE
  have hEe : (E : ℝ) / e ≤ 1 / k + ε / 2 := by
    rw [div_le_iff₀ hepos]
    have h1 : (9 * k + 8 : ℝ) ≤ (ε / 2) * e := by
      have : (9 * k + 8) / (ε / 2) ≤ e := by
        have : (a : ℝ) ≤ a * k := le_mul_of_one_le_right (by positivity) hk1
        linarith
      rwa [div_le_iff₀ (by positivity), mul_comm (e : ℝ)] at this
    have h2 : 1 / (k : ℝ) * e = a - 1 / k := by
      have : (e : ℝ) = a * k - 1 := by linarith
      rw [this]; field_simp
    have h3 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
    rw [add_mul, h2, hE]
    push_cast
    linarith
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (fInd_le_pow hd hF hcov hH he)
  have hlarge : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ^ E ≤ (n : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop 1, eventually_gt_atTop (p₀ ^ e)] with n h4 hn hnp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- a prime of the right size
  set r : ℝ := (n : ℝ) ^ (1 / (e : ℝ)) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hn1 (by positivity)
  obtain ⟨p, hprime, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈r⌉₊
    (Nat.ceil_pos.mpr (by linarith)).ne'
  have hrp : r ≤ p := (Nat.le_ceil r).trans (by exact_mod_cast hp1.le)
  have hre : r ^ e = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hepos.ne',
      Real.rpow_one]
  have hnpe : n ≤ p ^ e := by
    have : (n : ℝ) ≤ p ^ e := by rw [← hre]; gcongr
    exact_mod_cast this
  have hpp : p₀ ≤ p := by
    by_contra! h
    exact absurd (hnp.trans_le hnpe) (not_lt.mpr (Nat.pow_le_pow_left h.le e))
  have hp4 : (p : ℝ) ≤ 4 * r := by
    have h1 : (p : ℝ) ≤ 2 * (⌈r⌉₊ : ℝ) := by exact_mod_cast hp2
    have h2 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ r)).le
    linarith
  have hrE : r ^ E = (n : ℝ) ^ ((E : ℝ) / e) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  calc (DGraph.fInd F H n : ℝ) ≤ (p : ℝ) ^ E := by
        rw [hE, pow_add]; exact_mod_cast hp₀ p hpp hprime n hn hnpe
    _ ≤ (4 * r) ^ E := by gcongr
    _ = 4 ^ E * (n : ℝ) ^ ((E : ℝ) / e) := by rw [mul_pow, hrE]
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 / (k : ℝ) + ε / 2) := by
        gcongr
    _ = _ := by rw [← Real.rpow_add (by linarith)]; congr 1; ring

end ErdosRogers
