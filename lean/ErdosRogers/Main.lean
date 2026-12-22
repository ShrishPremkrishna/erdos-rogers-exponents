import ErdosRogers.Graphs

/-!
# The main theorems

`theorem_1_2` and `theorem_1_1` prove the statements in `ErdosRogers/Statement.lean`. The second is
derived from the first with `d = 2`. `exponent_equipartite` puts the two bounds of Theorem 1.1
together for the graphs `K_s(t)`.
-/

open Finset Filter

namespace ErdosRogers

open DGraph in
/-- **Theorem 1.2.** -/
theorem theorem_1_2 : Theorem_1_2 := by
  intro d V W _ _ F H hd hF hH
  refine ⟨fun D hD ε hε => ?_, fun hcov => ⟨fun D hD ε hε => ?_, fun hD ε hε => ?_⟩⟩
  · obtain ⟨h1, u, hu⟩ := depth_spec hD
    exact f_lower (by omega) hH h1 hu hε
  · obtain ⟨h1, -⟩ := depth_spec hD
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- depth one: the trivial bound
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc (fInd F H n : ℝ) ≤ n := by exact_mod_cast fInd_le_self hH
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by simp; exact hε.le)
    · refine fInd_upper hd hF hcov (not_contains_of_lt_depth hk ?_) hε
      rw [hD]
      exact_mod_cast Nat.lt_succ_self k
  · -- infinite depth: every power of `F` fails to contain `H`
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε / 2))
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by exact_mod_cast hk0
    filter_upwards [fInd_upper hd hF hcov
      (not_contains_of_lt_depth hk1 (by rw [hD]; exact ENat.natCast_lt_top k)) (half_pos hε),
      eventually_ge_atTop 1] with n h hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine h.trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
    have : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε / 2 := by
      rw [div_lt_iff₀ (by positivity)] at hk
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    linarith

/-- **Theorem 1.1.** -/
theorem theorem_1_1 : Theorem_1_1 := by
  intro s r hs hr
  rw [Real.natCeil_logb_natCast]
  have hne : ∀ m, 2 ≤ m → SimpleGraph.completeGraph (Fin m) ≠ ⊥ := fun m hm => by
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    exact SimpleGraph.ne_bot_iff_exists_adj.mpr
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hR := ofGraph_edges_nonempty (hne r (by omega))
  refine ⟨fun ε hε => ?_, fun V _ F hF hω ε hε => ?_⟩
  · obtain ⟨t, ht⟩ := (theorem_1_2 2 _ _ (ofGraph (SimpleGraph.completeGraph (Fin s)))
      (ofGraph (SimpleGraph.completeGraph (Fin r))) le_rfl (ofGraph_edges_nonempty (hne s hs))
      hR).1 _ (depth_completeGraph hs hr) ε hε
    refine ⟨t, ht.mono fun n hn => ?_⟩
    rwa [← ofGraph_equipartite, f_ofGraph] at hn
  · have h2 := (theorem_1_2 2 _ _ (ofGraph F) (ofGraph (SimpleGraph.completeGraph (Fin r))) le_rfl
      (ofGraph_edges_nonempty hF) hR).2 (completeGraph_coversPairs r)
    have hclog := clog_le_depth (F := F) (r := r) hω
    have hpos : 0 < Nat.clog s r := Nat.clog_pos (by omega) (by omega)
    have hpos' : (0 : ℝ) < Nat.clog s r := by exact_mod_cast hpos
    simp only [← fInd_ofGraph]
    cases hD : DGraph.depth (ofGraph F) (ofGraph (SimpleGraph.completeGraph (Fin r))) with
    | top =>
      filter_upwards [h2.2 hD ε hε, eventually_ge_atTop 1] with n h hn
      refine h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
      have : (0 : ℝ) ≤ 1 / Nat.clog s r := by positivity
      linarith
    | coe D =>
      rw [hD] at hclog
      have hle : (Nat.clog s r : ℝ) ≤ D := by exact_mod_cast hclog
      filter_upwards [h2.1 D hD ε hε, eventually_ge_atTop 1] with n h hn
      refine h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
      gcongr

/-- The exponent for `K_s(t)` in `K_r`-free graphs tends to `1/⌈log_s r⌉` as `t → ∞`, whether or not
copies have to be induced. The limits are taken first in `n` and then in `t`. -/
theorem exponent_equipartite {s r : ℕ} (hs : 2 ≤ s) (hr : s < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ᶠ n : ℕ in atTop,
      let F := SimpleGraph.completeEquipartiteGraph s t
      let H := SimpleGraph.completeGraph (Fin r)
      (n : ℝ) ^ (1 / (⌈Real.logb s r⌉₊ : ℝ) - ε) ≤ graphF F H n ∧
        graphF F H n ≤ graphFInd F H n ∧
        (graphFInd F H n : ℝ) ≤ (n : ℝ) ^ (1 / (⌈Real.logb s r⌉₊ : ℝ) + ε) := by
  obtain ⟨h1, h2⟩ := theorem_1_1 s r hs hr
  obtain ⟨t₀, ht₀⟩ := h1 ε hε
  refine ⟨t₀ + 1, fun t ht => ?_⟩
  have hbot : SimpleGraph.completeEquipartiteGraph s t ≠ ⊥ := by
    rw [Ne, SimpleGraph.completeEquipartiteGraph_eq_bot_iff]; omega
  have hclique : (SimpleGraph.completeEquipartiteGraph s t).cliqueNum ≤ s := by
    obtain ⟨A, hA⟩ := (SimpleGraph.completeEquipartiteGraph s t).exists_isNClique_cliqueNum
    rw [← hA.card_eq, ← card_image_of_injOn (f := Prod.fst) (s := A) fun a ha b hb hab => by
      by_contra hne
      exact SimpleGraph.completeEquipartiteGraph_adj.mp (hA.isClique ha hb hne) hab]
    simpa using card_le_univ (A.image Prod.fst)
  have hR : SimpleGraph.completeGraph (Fin r) ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hsub : (SimpleGraph.completeEquipartiteGraph s t₀).IsContained
      (SimpleGraph.completeEquipartiteGraph s t) :=
    ⟨⟨⟨fun x => (x.1, Fin.castLE (by omega) x.2), fun h => h⟩, fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (Fin.castLE_injective _ h2)⟩⟩
  filter_upwards [ht₀, h2 _ _ hbot hclique ε hε] with n hlow hup
  refine ⟨hlow.trans ?_, ?_, hup⟩
  · exact_mod_cast graphF_mono hR hsub n
  · exact graphF_le_graphFInd hR n

end ErdosRogers
