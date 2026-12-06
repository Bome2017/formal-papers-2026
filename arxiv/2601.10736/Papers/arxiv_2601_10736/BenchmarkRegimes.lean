module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_10736.BridgeWindows
public import Papers.arxiv_2601_10736.BenchmarkTransitions
public import Papers.arxiv_2601_10736.TubeConfinement

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2601_10736.BenchmarkDiscBounds

/-!
# Benchmark Confinement Regimes, Onset Bracketing, and Progressive Window Widening

Formalization of the remaining benchmark numerical/analytical regime results in Section 3
("Results", `paper4.tex`, lines 415--438 and 532--595; Figures 3--6) of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).

## Main declarations

- **Early-time uniform tube confinement (`0 ≤ t ≤ 10π`)**:
  `Papers.arxiv_2601_10736.Dynamics.benchmark_closed_early_interval`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_early_interval_cylinder_homeomorph`.
- **Closure at `t = 330π` and first bridge window in `(330π, 330.25π)`**:
  `Papers.arxiv_2601_10736.Dynamics.benchmark_closed_at_330_pi`,
  `Papers.arxiv_2601_10736.Dynamics.benchmark_first_window_in_330_cycle`.
- **Period-halving onset bracket (`365.25π < t* < 367.25π < 370π`)**:
  `Papers.arxiv_2601_10736.Dynamics.benchmark_period_halving_onset_bracket`.
- **Progressive widening of individual bridge windows**:
  `Papers.arxiv_2601_10736.Dynamics.benchmark_window_widening`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 3):
- Uniform early-time confinement and central cylinder homeomorphism on `[0, 10π]`
  (`Figure 3(a)`, lines 415--418, 434, 437):
  `benchmark_closed_early_interval`, `benchmark_early_interval_cylinder_homeomorph`.
- Closure at `t = 330π` and opening root in `(330π, 330.25π)` (`Figure 4`, lines 544--548):
  `benchmark_closed_at_330_pi`, `benchmark_first_window_in_330_cycle`.
- Period-halving transition occurring in `(365.25π, 367.25π)` before `370π` (`Figure 5(a)` and
  `Figure 6`, lines 534--537, 556--562, 585--588): `benchmark_period_halving_onset_bracket`.
- Progressive broadening of bridge windows from `< 0.04π` near `330.25π` to `≥ 0.07π` at
  `368.25π` and from `< 0.03π` near `367.25π` to `≥ 0.036π` at `375.25π` (`Figure 6`,
  lines 586--588, 594): `benchmark_window_widening`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

private lemma benchmarkIndicator_eq_one_of_disc_neg {t : ℝ} (ht : benchmarkDisc t < 0) :
    benchmarkIndicator t = 1 := by
  rw [benchmarkIndicator_def]
  rw [benchmarkDisc_def] at ht
  exact (bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg
    (yExpPert_pos zero_lt_one _ t) _ _).mpr ht

private lemma benchmarkIndicator_eq_zero_of_disc_pos {t : ℝ} (ht : 0 < benchmarkDisc t) :
    benchmarkIndicator t = 0 := by
  rw [benchmarkIndicator_def]
  rw [benchmarkDisc_def] at ht
  exact (bridgeIndicator_eq_zero_iff_bridgeDiscriminant_nonneg
    (yExpPert_pos zero_lt_one _ t) _ _).mpr ht.le

private lemma continuous_benchmarkDisc : Continuous benchmarkDisc := by
  have hfun : benchmarkDisc = bridgeDiscriminant (8 / 100) (yExpPert 1 (8 / 100))
      (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) :=
    funext benchmarkDisc_def
  rw [hfun]
  exact continuous_bridgeDiscriminant ((contDiff_yExpPert 1 (8 / 100)).of_le le_top)
    (yExpPert_pos zero_lt_one (8 / 100)) _ _

/-! ### 1. Uniform Early-Time Confinement on `[0, 10π]` -/

private lemma early_u_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 32) :
    -(6 / 100 : ℝ) ≤ pertExponent 1 (8 / 100) t ∧ pertExponent 1 (8 / 100) t ≤ 6 / 100 := by
  have hs1 := Real.neg_one_le_sin t; have hs1' := Real.sin_le_one t
  have hs2 := Real.neg_one_le_sin (2 * t); have hs2' := Real.sin_le_one (2 * t)
  have hc1 := Real.neg_one_le_cos t; have hc1' := Real.cos_le_one t
  have hc2 := Real.neg_one_le_cos (2 * t); have hc2' := Real.cos_le_one (2 * t)
  have hc3 := Real.neg_one_le_cos (3 * t); have hc3' := Real.cos_le_one (3 * t)
  have hc4 := Real.neg_one_le_cos (4 * t); have hc4' := Real.cos_le_one (4 * t)
  have hts : -32 ≤ t * Real.sin (2 * t) ∧ t * Real.sin (2 * t) ≤ 32 :=
    ⟨by nlinarith, by nlinarith⟩
  have hu_eq : pertExponent 1 (8 / 100) t =
      (8 / 100 : ℝ) * ((1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)) +
        (8 / 100 : ℝ) ^ 2 * (-(5 / 288 : ℝ) - (1 / 24 : ℝ) * Real.cos t +
          (19 / 288 : ℝ) * Real.cos (2 * t) - (1 / 72 : ℝ) * Real.cos (3 * t) +
          (1 / 144 : ℝ) * Real.cos (4 * t) + (5 / 96 : ℝ) * t * Real.sin (2 * t)) := by
    rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def]
  rw [hu_eq]
  exact ⟨by linarith [hts.1], by linarith [hts.2]⟩

private lemma early_du_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 32) :
    -(1 / 10 : ℝ) ≤ deriv (pertExponent 1 (8 / 100)) t ∧
      deriv (pertExponent 1 (8 / 100)) t ≤ 1 / 10 := by
  have hs1 := Real.neg_one_le_sin t; have hs1' := Real.sin_le_one t
  have hs2 := Real.neg_one_le_sin (2 * t); have hs2' := Real.sin_le_one (2 * t)
  have hs3 := Real.neg_one_le_sin (3 * t); have hs3' := Real.sin_le_one (3 * t)
  have hs4 := Real.neg_one_le_sin (4 * t); have hs4' := Real.sin_le_one (4 * t)
  have hc1 := Real.neg_one_le_cos t; have hc1' := Real.cos_le_one t
  have hc2 := Real.neg_one_le_cos (2 * t); have hc2' := Real.cos_le_one (2 * t)
  have htc : -32 ≤ t * Real.cos (2 * t) ∧ t * Real.cos (2 * t) ≤ 32 :=
    ⟨by nlinarith, by nlinarith⟩
  have hdu_eq : deriv (pertExponent 1 (8 / 100)) t =
      (8 / 100 : ℝ) * ((1 / 3 : ℝ) * Real.cos t - (1 / 3 : ℝ) * Real.cos (2 * t)) +
        (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.sin t - (23 / 288 : ℝ) * Real.sin (2 * t) +
          (1 / 24 : ℝ) * Real.sin (3 * t) - (1 / 36 : ℝ) * Real.sin (4 * t) +
          (5 / 48 : ℝ) * t * Real.cos (2 * t)) := by
    rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core]
  rw [hdu_eq]
  exact ⟨by linarith [htc.1], by linarith [htc.2]⟩

private lemma early_d2u_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 32) :
    -(13 / 100 : ℝ) ≤ deriv^[2] (pertExponent 1 (8 / 100)) t ∧
      deriv^[2] (pertExponent 1 (8 / 100)) t ≤ 13 / 100 := by
  have hs1 := Real.neg_one_le_sin t; have hs1' := Real.sin_le_one t
  have hs2 := Real.neg_one_le_sin (2 * t); have hs2' := Real.sin_le_one (2 * t)
  have hc1 := Real.neg_one_le_cos t; have hc1' := Real.cos_le_one t
  have hc2 := Real.neg_one_le_cos (2 * t); have hc2' := Real.cos_le_one (2 * t)
  have hc3 := Real.neg_one_le_cos (3 * t); have hc3' := Real.cos_le_one (3 * t)
  have hc4 := Real.neg_one_le_cos (4 * t); have hc4' := Real.cos_le_one (4 * t)
  have hts : -32 ≤ t * Real.sin (2 * t) ∧ t * Real.sin (2 * t) ≤ 32 :=
    ⟨by nlinarith, by nlinarith⟩
  have hd2u_eq : deriv^[2] (pertExponent 1 (8 / 100)) t =
      (8 / 100 : ℝ) * (-(1 / 3 : ℝ) * Real.sin t + (2 / 3 : ℝ) * Real.sin (2 * t)) +
        (8 / 100 : ℝ) ^ 2 * ((1 / 24 : ℝ) * Real.cos t - (1 / 18 : ℝ) * Real.cos (2 * t) +
          (1 / 8 : ℝ) * Real.cos (3 * t) - (1 / 9 : ℝ) * Real.cos (4 * t) -
          (5 / 24 : ℝ) * t * Real.sin (2 * t)) := by
    rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core]
  rw [hd2u_eq]
  exact ⟨by linarith [hts.2], by linarith [hts.1]⟩

private lemma early_exp_bounds {x : ℝ} (hlo : -(6 / 100 : ℝ) ≤ x) (hhi : x ≤ 6 / 100) :
    ((97 / 100 : ℝ) ≤ Real.exp (-x / 2) ∧ Real.exp (-x / 2) ≤ 104 / 100) ∧
      ((94 / 100 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ 107 / 100) := by
  have he1 : (97 / 100 : ℝ) ≤ Real.exp (-x / 2) := by
    linarith [Real.add_one_le_exp (-x / 2)]
  have he_pos : (97 / 100 : ℝ) ≤ Real.exp (x / 2) := by
    linarith [Real.add_one_le_exp (x / 2)]
  have he2 : Real.exp (-x / 2) ≤ 104 / 100 := by
    have hinv : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    rw [hinv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hy1 : (94 / 100 : ℝ) ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hy_neg : (94 / 100 : ℝ) ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hy2 : Real.exp x ≤ 107 / 100 := by
    have hinv : Real.exp x = (Real.exp (-x))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    rw [hinv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  exact ⟨⟨he1, he2⟩, ⟨hy1, hy2⟩⟩

private lemma early_discr_pos {e y B C cs : ℝ}
    (he1 : (97 / 100 : ℝ) ≤ e) (he2 : e ≤ 104 / 100)
    (hy1 : (94 / 100 : ℝ) ≤ y) (hy2 : y ≤ 107 / 100)
    (hB1 : (374 / 100 : ℝ) ≤ B) (hB2 : B ≤ 427 / 100)
    (hC1 : -(17 / 100 : ℝ) ≤ C) (hC2 : C ≤ 17 / 100)
    (hcs1 : 0 ≤ cs) (hcs2 : cs ≤ 1) :
    let a : ℝ := -(8 / 3 : ℝ) * e
    let b : ℝ := -y ^ 2 * B
    let c : ℝ := y * C
    let d : ℝ := (1 / 625 : ℝ) * cs + (7 / 24 : ℝ) * y
    0 < 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 -
      4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2 := by
  intro a b c d
  have ha1 : -(278 / 100 : ℝ) ≤ a := by dsimp only [a]; linarith
  have ha2 : a ≤ -(258 / 100 : ℝ) := by dsimp only [a]; linarith
  have hy2_lo : (8836 / 10000 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy2_hi : y ^ 2 ≤ (11449 / 10000 : ℝ) := by nlinarith
  have hb1 : -(489 / 100 : ℝ) ≤ b := by dsimp only [b]; nlinarith
  have hb2 : b ≤ -(330 / 100 : ℝ) := by dsimp only [b]; nlinarith
  have hc1 : -(19 / 100 : ℝ) ≤ c := by dsimp only [c]; nlinarith
  have hc2 : c ≤ (19 / 100 : ℝ) := by dsimp only [c]; nlinarith
  have hd1 : (27 / 100 : ℝ) ≤ d := by dsimp only [d]; linarith
  have hd2 : d ≤ (32 / 100 : ℝ) := by dsimp only [d]; linarith
  have hab1 : (85 / 10 : ℝ) ≤ a * b := by nlinarith
  have hab2 : a * b ≤ (136 / 10 : ℝ) := by nlinarith
  have hcd : -(61 / 1000 : ℝ) ≤ c * d := by nlinarith
  have h1 : -(15 : ℝ) ≤ 18 * a * b * c * d := by
    have hmul : 18 * (a * b) * (c * d) = 18 * a * b * c * d := by ring
    nlinarith
  have h2 : (388 / 10 : ℝ) ≤ -4 * b ^ 3 * d := by
    have hb3 : (330 / 100 : ℝ) ^ 3 ≤ (-b) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hm : 4 * (330 / 100 : ℝ) ^ 3 * (27 / 100) ≤ 4 * (-b) ^ 3 * d :=
      mul_le_mul (by linarith) hd1 (by norm_num) (by linarith)
    linarith [show 4 * (-b) ^ 3 * d = -4 * b ^ 3 * d by ring]
  have h3 : -(1 / 10 : ℝ) ≤ -4 * a * c ^ 3 := by
    have hc3_lo : -(19 / 100 : ℝ) ^ 3 ≤ c ^ 3 := by
      rcases le_total 0 c with hc0 | hc0
      · have : 0 ≤ c ^ 3 := pow_nonneg hc0 3
        linarith [show (0 : ℝ) ≤ (19 / 100) ^ 3 by norm_num]
      · have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ -c) (by linarith : -c ≤ 19 / 100) 3
        linarith [show (-c) ^ 3 = -c ^ 3 by ring]
    have hmul : (4 * (-a)) * (-(19 / 100 : ℝ) ^ 3) ≤ (4 * (-a)) * c ^ 3 :=
      mul_le_mul_of_nonneg_left hc3_lo (by linarith)
    have hmul2 : (4 * (278 / 100 : ℝ)) * (-(19 / 100 : ℝ) ^ 3) ≤
        (4 * (-a)) * (-(19 / 100 : ℝ) ^ 3) :=
      mul_le_mul_of_nonpos_right (by linarith) (by norm_num)
    linarith [show (4 * (-a)) * c ^ 3 = -4 * a * c ^ 3 by ring]
  have ha_sq : a ^ 2 ≤ (278 / 100 : ℝ) ^ 2 := by nlinarith
  have hd_sq : d ^ 2 ≤ (32 / 100 : ℝ) ^ 2 := by nlinarith
  have h4 : -(215 / 10 : ℝ) ≤ -27 * a ^ 2 * d ^ 2 := by
    have hmul : 27 * a ^ 2 * d ^ 2 ≤ 27 * (278 / 100 : ℝ) ^ 2 * (32 / 100 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg d]
    linarith
  nlinarith only [h1, h2, h3, h4, sq_nonneg b, sq_nonneg c]

/-- **Early-Time Tube Confinement on `[0, 10π]` (`paper4.tex`, Figure 3(a), lines 415--418,
434)**: throughout the entire early-time interval `0 ≤ t ≤ 10π`, `benchmarkDisc t > 0` and
`benchmarkIndicator t = 0`, confirming a closed tube geometry with no bridge openings. -/
theorem benchmark_closed_early_interval :
    ∀ t ∈ Set.Icc (0 : ℝ) (10 * Real.pi),
      0 < benchmarkDisc t ∧ benchmarkIndicator t = 0 := by
  intro t ht
  have ht32 : t ≤ 32 := by linarith [ht.2, Real.pi_lt_d4]
  obtain ⟨hu1, hu2⟩ := early_u_bounds ht.1 ht32
  obtain ⟨hdu1, hdu2⟩ := early_du_bounds ht.1 ht32
  obtain ⟨hd2u1, hd2u2⟩ := early_d2u_bounds ht.1 ht32
  obtain ⟨⟨he1, he2⟩, ⟨hy1, hy2⟩⟩ := early_exp_bounds hu1 hu2
  have hB1 : (374 / 100 : ℝ) ≤ (deriv (pertExponent 1 (8 / 100)) t) ^ 2 +
      2 * deriv^[2] (pertExponent 1 (8 / 100)) t + 4 := by
    nlinarith [sq_nonneg (deriv (pertExponent 1 (8 / 100)) t)]
  have hB2 : (deriv (pertExponent 1 (8 / 100)) t) ^ 2 +
      2 * deriv^[2] (pertExponent 1 (8 / 100)) t + 4 ≤ 427 / 100 := by
    nlinarith
  have hC1 : -(17 / 100 : ℝ) ≤
      -(8 / 100 : ℝ) * (deriv (pertExponent 1 (8 / 100)) t * Real.cos t + 2 * Real.sin t) := by
    nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t, Real.neg_one_le_sin t, Real.sin_le_one t]
  have hC2 :
      -(8 / 100 : ℝ) * (deriv (pertExponent 1 (8 / 100)) t * Real.cos t + 2 * Real.sin t) ≤
        17 / 100 := by
    nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t, Real.neg_one_le_sin t, Real.sin_le_one t]
  have hcs1 : 0 ≤ (Real.cos t) ^ 2 := sq_nonneg _
  have hcs2 : (Real.cos t) ^ 2 ≤ 1 := by
    nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]
  have hy2_eq : Real.exp (2 * pertExponent 1 (8 / 100) t) =
      (Real.exp (pertExponent 1 (8 / 100) t)) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hform := benchmarkDisc_formula t
  dsimp only at hform
  have hdisc : 0 < benchmarkDisc t := by
    rw [hform, hy2_eq]
    exact early_discr_pos he1 he2 hy1 hy2 hB1 hB2 hC1 hC2 hcs1 hcs2
  exact ⟨hdisc, benchmarkIndicator_eq_zero_of_disc_pos hdisc⟩

/-- **Early-Time Central Cylinder Homeomorphism and Uniform Confinement on `[0, 10π]`
(`paper4.tex`, Figure 3(a), lines 415--418, 434, 437)**: for `y₀ = 1`, `ε = 8 / 100`, `z₀ = 1 / 4`,
the central component of the invariant tube over `[0, 10π]` is homeomorphic to the cylinder
`Circle × Set.Icc (0 : ℝ) (10 * Real.pi)`, contains the initial point `(1 / 4, 0, 0)`, and
uniformly confines every continuous cross-section curve starting to the right of
`gapCriticalZ ... 0`. -/
theorem benchmark_early_interval_cylinder_homeomorph :
    Nonempty (Circle × Set.Icc (0 : ℝ) (10 * Real.pi) ≃ₜ
      {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc (0 : ℝ) (10 * Real.pi) ∧
        q ∈ invariantTube
          (fun x ↦ approxInvariantHom (8 / 100) (yExpPert 1 (8 / 100)) x.1 x.2.1 x.2.2)
          (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) ∧
        gapCriticalZ (8 / 100) (yExpPert 1 (8 / 100))
          (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) q.2.2 < q.1}) ∧
    ((1 / 4 : ℝ), 0, 0) ∈
      {q : ℝ × ℝ × ℝ | q.2.2 ∈ Set.Icc (0 : ℝ) (10 * Real.pi) ∧
        q ∈ invariantTube
          (fun x ↦ approxInvariantHom (8 / 100) (yExpPert 1 (8 / 100)) x.1 x.2.1 x.2.2)
          (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) ∧
        gapCriticalZ (8 / 100) (yExpPert 1 (8 / 100))
          (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) q.2.2 < q.1} ∧
    ∃ M : ℝ, ∀ {γ : ℝ → ℝ × ℝ}, ContinuousOn γ (Set.Icc 0 (10 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (10 * Real.pi),
        γ t ∈ tubeCrossSection (8 / 100) (yExpPert 1 (8 / 100))
          (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t) →
      gapCriticalZ (8 / 100) (yExpPert 1 (8 / 100))
        (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) 0 < (γ 0).1 →
      ∀ t ∈ Set.Icc 0 (10 * Real.pi),
        gapCriticalZ (8 / 100) (yExpPert 1 (8 / 100))
          (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t < (γ t).1 ∧
          |(γ t).1| ≤ M := by
  have hy_cd : ContDiff ℝ 2 (yExpPert 1 (8 / 100)) :=
    (contDiff_yExpPert 1 (8 / 100)).of_le le_top
  have hy_pos : ∀ t : ℝ, 0 < yExpPert 1 (8 / 100) t :=
    fun t ↦ yExpPert_pos zero_lt_one (8 / 100) t
  have hclosed : ∀ t ∈ Set.Icc (0 : ℝ) (10 * Real.pi),
      0 < bridgeDiscriminant (8 / 100) (yExpPert 1 (8 / 100))
        (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) t := by
    intro t ht
    rw [← benchmarkDisc_def]
    exact (benchmark_closed_early_interval t ht).1
  have h0_le : (0 : ℝ) ≤ 10 * Real.pi := by nlinarith [Real.pi_pos]
  have hy0 : yExpPert 1 (8 / 100) 0 = 1 := yExpPert_zero 1 (8 / 100)
  have hdy0 : deriv (yExpPert 1 (8 / 100)) 0 = 0 := deriv_yExpPert_zero 1 (8 / 100)
  have hd2y0 : deriv^[2] (yExpPert 1 (8 / 100)) 0 = 0 := deriv2_yExpPert_zero 1 (8 / 100)
  have ha0 : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100))
      (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) 0).a = -(8 / 3 : ℝ) := by
    rw [momentumDiscCubic_a, invariantCoeffA5_apply, invariantCoeffA6_apply, hy0, Real.one_rpow]
    norm_num
  have hb0 : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100))
      (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) 0).b = -(4 : ℝ) := by
    rw [momentumDiscCubic_b, invariantCoeffA4_apply, invariantCoeffA5_apply,
      invariantCoeffA3_apply, hy0, hdy0, hd2y0]
    norm_num
  have hc0 : (momentumDiscCubic (8 / 100) (yExpPert 1 (8 / 100))
      (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) 0).c = 0 := by
    rw [momentumDiscCubic_c, invariantCoeffA2_apply, invariantCoeffA4_apply,
      invariantCoeffA5_apply, invariantCoeffA1_apply, hdy0, Real.sin_zero]
    norm_num
  have hcrit0 : gapCriticalZ (8 / 100) (yExpPert 1 (8 / 100))
      (initialLevelK (8 / 100) (yExpPert 1 (8 / 100)) (1 / 4)) 0 < (1 / 4 : ℝ) := by
    rw [gapCriticalZ_apply, ha0, hb0, hc0]
    rw [show (4 * ((-(4 : ℝ)) ^ 2 - 3 * -(8 / 3 : ℝ) * 0)) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨closed_invariantTube_homeomorph_cylinder hy_cd hy_pos hclosed, ?_,
    timeVarying_central_tube_confinement hy_cd hy_pos h0_le hclosed⟩
  exact ⟨⟨le_rfl, h0_le⟩,
    (mem_invariantTube_iff _ _ _).mpr (initialLevelK_apply _ _ _).symm, hcrit0⟩

/-! ### 2. Closure at `t = 330π` and First Bridge Window in `(330π, 330.25π)` -/

private lemma trig_330_pi :
    Real.sin (330 * Real.pi) = 0 ∧ Real.cos (330 * Real.pi) = 1 ∧
      Real.sin (2 * (330 * Real.pi)) = 0 ∧ Real.cos (2 * (330 * Real.pi)) = 1 ∧
      Real.sin (3 * (330 * Real.pi)) = 0 ∧ Real.cos (3 * (330 * Real.pi)) = 1 ∧
      Real.sin (4 * (330 * Real.pi)) = 0 ∧ Real.cos (4 * (330 * Real.pi)) = 1 := by
  have h1 : 330 * Real.pi = 0 + (165 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h2 : 2 * (330 * Real.pi) = 0 + (330 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 3 * (330 * Real.pi) = 0 + (495 : ℕ) * (2 * Real.pi) := by push_cast; ring
  have h4 : 4 * (330 * Real.pi) = 0 + (660 : ℕ) * (2 * Real.pi) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  · rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_zero]

/-- **Tube Closure at `t = 330π` (`paper4.tex`, Figure 4 caption, lines 546--548)**: at the
integer cycle boundary `t = 330π`, the discriminant tongues have not yet merged (`benchmarkDisc
(330π) > 0`, `benchmarkIndicator (330π) = 0`); the first opening in that cycle occurs strictly
inside `(330π, 330.25π)` rather than at `332π`. -/
theorem benchmark_closed_at_330_pi :
    0 < benchmarkDisc (330 * Real.pi) ∧ benchmarkIndicator (330 * Real.pi) = 0 := by
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := trig_330_pi
  have hu : pertExponent 1 (8 / 100) (330 * Real.pi) = 0 := by
    rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def,
      hs1, hs2, hc1, hc2, hc3, hc4]
    ring
  have hdu : deriv (pertExponent 1 (8 / 100)) (330 * Real.pi) = (11 / 50 : ℝ) * Real.pi := by
    rw [deriv_pertExponent, deriv_rho1, deriv_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core, hs1, hs2, hs3, hs4, hc1, hc2]
    ring
  have hd2u : deriv^[2] (pertExponent 1 (8 / 100)) (330 * Real.pi) = 0 := by
    rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]
    simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core, hs1, hs2, hc1, hc2, hc3, hc4]
    ring
  have hform := benchmarkDisc_formula (330 * Real.pi)
  dsimp only at hform
  have hpi1 := Real.pi_gt_d4; have hpi2 := Real.pi_lt_d4
  have hdisc : 0 < benchmarkDisc (330 * Real.pi) := by
    rw [hform, hu, hdu, hd2u, hc1, hs1]
    simp only [neg_zero, zero_div, mul_zero, Real.exp_zero, one_pow, mul_one, add_zero, one_mul]
    set B : ℝ := ((11 / 50 : ℝ) * Real.pi) ^ 2 + 4
    set c : ℝ := -(8 / 100 : ℝ) * ((11 / 50 : ℝ) * Real.pi)
    have hB1 : (4 : ℝ) < B := by dsimp only [B]; nlinarith only [hpi1, Real.pi_pos]
    have hB2 : B < (5 : ℝ) := by dsimp only [B]; nlinarith only [hpi2, Real.pi_pos]
    have hc1' : -(1 / 10 : ℝ) < c := by dsimp only [c]; linarith only [hpi2]
    have hc2' : c < 0 := by dsimp only [c]; nlinarith only [hpi1]
    have hB3 : (64 : ℝ) < B ^ 3 := by
      have hB2_lo : (16 : ℝ) < B ^ 2 := by nlinarith only [hB1]
      nlinarith only [hB1, hB2_lo]
    have h1 : -(8 : ℝ) ≤ 18 * -(8 / 3 : ℝ) * (-1 * B) * (1 * c) * ((1 / 625 : ℝ) + 7 / 24) := by
      have hBc : -(1 / 2 : ℝ) ≤ B * c := by nlinarith only [hB1, hB2, hc1', hc2']
      linarith only [hBc]
    have h2 : (74 : ℝ) ≤ -4 * (-1 * B) ^ 3 * ((1 / 625 : ℝ) + 7 / 24) := by
      have hmul : -4 * (-1 * B : ℝ) ^ 3 = 4 * B ^ 3 := by ring
      linarith only [hmul, hB3]
    have h3 : -(1 : ℝ) ≤ -4 * -(8 / 3 : ℝ) * (1 * c) ^ 3 := by
      have hc2_hi : c ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith only [hc1', hc2']
      have hc3_lo : -(1 / 10 : ℝ) ^ 3 ≤ c ^ 3 := by nlinarith only [hc1', hc2', hc2_hi]
      linarith only [hc3_lo]
    linarith only [h1, h2, h3, sq_nonneg (-1 * B * (1 * c)),
      show (-1 * B : ℝ) ^ 2 * (1 * c) ^ 2 = (-1 * B * (1 * c)) ^ 2 by ring]
  exact ⟨hdisc, benchmarkIndicator_eq_zero_of_disc_pos hdisc⟩

/-- **First Bridge Window in the `330π` Cycle (`paper4.tex`, Figure 4)**: `330π` is closed
(`benchmarkIndicator = 0`), `330.25π` is open (`benchmarkIndicator = 1`), and `benchmarkDisc`
has a bridge-opening root `t₁ ∈ (330π, 330.25π)`. -/
theorem benchmark_first_window_in_330_cycle :
    benchmarkIndicator (330 * Real.pi) = 0 ∧
      benchmarkIndicator ((330 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      ∃ t₁ : ℝ, 330 * Real.pi < t₁ ∧ t₁ < (330 + 1 / 4 : ℝ) * Real.pi ∧
        benchmarkDisc t₁ = 0 := by
  have h330 := benchmark_closed_at_330_pi
  have h330q := benchmark_bridge_onset_transition.2.2.1
  have hdisc_q : benchmarkDisc ((330 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    rw [benchmarkDisc_def]
    rw [benchmarkIndicator_def] at h330q
    exact (bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg
      (yExpPert_pos zero_lt_one _ _) _ _).mp h330q
  have hle : 330 * Real.pi ≤ (330 + 1 / 4 : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ :=
    intermediate_value_Icc' hle continuous_benchmarkDisc.continuousOn
    ⟨hdisc_q.le, h330.1.le⟩
  have ht₁_gt : 330 * Real.pi < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1 fun h ↦ ?_
    rw [← h] at ht₁_zero; linarith [h330.1]
  have ht₁_lt : t₁ < (330 + 1 / 4 : ℝ) * Real.pi := by
    refine lt_of_le_of_ne ht₁_mem.2 fun h ↦ ?_
    rw [h] at ht₁_zero; linarith
  exact ⟨h330.2, h330q, t₁, ht₁_gt, ht₁_lt, ht₁_zero⟩

/-! ### 3. Period-Halving Onset Bracket and Progressive Window Widening -/

/-- **Period-Halving Transition Bracket (`paper4.tex`, Section 3, lines 534--537; Figures 5(a)
and 6, lines 556--562, 585--588)**: the transition from one opening per `2π` cycle (at
`365.25π`) to consecutive `π`-spaced windows separated by closed gaps (`366.25π .. 369.25π`)
occurs across a transition root `t_star ∈ (365.25π, 367.25π)` strictly prior to `370π`. -/
theorem benchmark_period_halving_onset_bracket :
    (365 + 1 / 4 : ℝ) * Real.pi < (367 + 1 / 4 : ℝ) * Real.pi ∧
      (369 + 1 / 4 : ℝ) * Real.pi < 370 * Real.pi ∧
      benchmarkIndicator ((365 + 1 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((366 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((366 + 3 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((367 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((367 + 3 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((368 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      benchmarkIndicator ((368 + 3 / 4 : ℝ) * Real.pi) = 0 ∧
      benchmarkIndicator ((369 + 1 / 4 : ℝ) * Real.pi) = 1 ∧
      ∃ t_star : ℝ,
        (365 + 1 / 4 : ℝ) * Real.pi < t_star ∧
        t_star < (367 + 1 / 4 : ℝ) * Real.pi ∧
        benchmarkDisc t_star = 0 := by
  have h365_ind := benchmark_single_window_per_two_pi_before_transition.2.2.2.2.2
  obtain ⟨h366, h367, h368, h369, _, _, _⟩ := benchmark_period_halving_pi_spaced_windows
  have hgap366 := (benchmark_period_halving_alternating_closed_gaps 366 (by decide) (by decide)).2.1
  have hgap367 := (benchmark_period_halving_alternating_closed_gaps 367 (by decide) (by decide)).2.1
  have hgap368 := (benchmark_period_halving_alternating_closed_gaps 368 (by decide) (by decide)).2.1
  have h365_pos : 0 < benchmarkDisc ((365 + 1 / 4 : ℝ) * Real.pi) :=
    benchmarkDisc_pos_of_shift_iv 365 0 1 0 1 (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by decide)
  have h367_neg : benchmarkDisc ((367 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    rw [benchmarkDisc_def]
    rw [benchmarkIndicator_def] at h367
    exact (bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg
      (yExpPert_pos zero_lt_one _ _) _ _).mp h367
  have hle : (365 + 1 / 4 : ℝ) * Real.pi ≤ (367 + 1 / 4 : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  obtain ⟨t_star, ht_mem, ht_zero⟩ :=
    intermediate_value_Icc' hle continuous_benchmarkDisc.continuousOn
    ⟨h367_neg.le, h365_pos.le⟩
  have ht_gt : (365 + 1 / 4 : ℝ) * Real.pi < t_star := by
    refine lt_of_le_of_ne ht_mem.1 fun h ↦ ?_
    rw [← h] at ht_zero; linarith
  have ht_lt : t_star < (367 + 1 / 4 : ℝ) * Real.pi := by
    refine lt_of_le_of_ne ht_mem.2 fun h ↦ ?_
    rw [h] at ht_zero; linarith
  exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos],
    h365_ind, h366, hgap366, h367, hgap367, h368, hgap368, h369,
    t_star, ht_gt, ht_lt, ht_zero⟩

/-- **Progressive Bridge-Window Widening (`paper4.tex`, Figure 6 caption, lines 586--588, and
line 594)**:
1. The initial bridge window near `330.25π` has boundary roots `t₁ ∈ (330.23π, 330.25π)` and
   `t₂ ∈ (330.25π, 330.27π)` with width `t₂ - t₁ < 0.04π`, whereas the later even-phase
   window around `368.25π` remains open across the entire interval `[368.215π, 368.285π]` of
   width `0.07π`.
2. The newly emerged odd-phase window near `367.25π` has boundary roots
   `s₁ ∈ (367.235π, 367.25π)` and `s₂ ∈ (367.25π, 367.265π)` with width `s₂ - s₁ < 0.03π`,
   whereas at `375.25π` the odd-phase window remains open across `[375.232π, 375.268π]` of
   width `0.036π`. -/
theorem benchmark_window_widening :
    (∃ t₁ t₂ : ℝ,
      (330 + 23 / 100 : ℝ) * Real.pi < t₁ ∧ t₁ < (330 + 1 / 4 : ℝ) * Real.pi ∧
      (330 + 1 / 4 : ℝ) * Real.pi < t₂ ∧ t₂ < (330 + 27 / 100 : ℝ) * Real.pi ∧
      benchmarkDisc t₁ = 0 ∧ benchmarkDisc t₂ = 0 ∧
      t₂ - t₁ < (4 / 100 : ℝ) * Real.pi) ∧
    (∀ t ∈ Set.Icc ((368 + 215 / 1000 : ℝ) * Real.pi) ((368 + 285 / 1000 : ℝ) * Real.pi),
      benchmarkIndicator t = 1) ∧
    (∃ s₁ s₂ : ℝ,
      (367 + 235 / 1000 : ℝ) * Real.pi < s₁ ∧ s₁ < (367 + 1 / 4 : ℝ) * Real.pi ∧
      (367 + 1 / 4 : ℝ) * Real.pi < s₂ ∧ s₂ < (367 + 265 / 1000 : ℝ) * Real.pi ∧
      benchmarkDisc s₁ = 0 ∧ benchmarkDisc s₂ = 0 ∧
      s₂ - s₁ < (30 / 1000 : ℝ) * Real.pi) ∧
    (∀ t ∈ Set.Icc ((375 + 232 / 1000 : ℝ) * Real.pi) ((375 + 268 / 1000 : ℝ) * Real.pi),
      benchmarkIndicator t = 1) := by
  have h330_23 : 0 < benchmarkDisc ((330 + 23 / 100 : ℝ) * Real.pi) :=
    benchmarkDisc_pos_of_shift_iv 330 (-2) 100 (-2) 100 (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by decide)
  have h330_27 : 0 < benchmarkDisc ((330 + 27 / 100 : ℝ) * Real.pi) :=
    benchmarkDisc_pos_of_shift_iv 330 2 100 2 100 (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by decide)
  have h330_25 : benchmarkDisc ((330 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have h330q := benchmark_bridge_onset_transition.2.2.1
    rw [benchmarkDisc_def]
    rw [benchmarkIndicator_def] at h330q
    exact (bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg
      (yExpPert_pos zero_lt_one _ _) _ _).mp h330q
  have h367_235 : 0 < benchmarkDisc ((367 + 235 / 1000 : ℝ) * Real.pi) :=
    benchmarkDisc_pos_of_shift_iv 367 (-15) 1000 (-15) 1000 (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by decide)
  have h367_265 : 0 < benchmarkDisc ((367 + 265 / 1000 : ℝ) * Real.pi) :=
    benchmarkDisc_pos_of_shift_iv 367 15 1000 15 1000 (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by decide)
  have h367_25 : benchmarkDisc ((367 + 1 / 4 : ℝ) * Real.pi) < 0 := by
    have h367q := benchmark_period_halving_pi_spaced_windows.2.1
    rw [benchmarkDisc_def]
    rw [benchmarkIndicator_def] at h367q
    exact (bridgeIndicator_eq_one_iff_bridgeDiscriminant_neg
      (yExpPert_pos zero_lt_one _ _) _ _).mp h367q
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := intermediate_value_Icc'
      (by nlinarith [Real.pi_pos] : (330 + 23 / 100 : ℝ) * Real.pi ≤ (330 + 1 / 4 : ℝ) * Real.pi)
      continuous_benchmarkDisc.continuousOn ⟨h330_25.le, h330_23.le⟩
    obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc
      (by nlinarith [Real.pi_pos] : (330 + 1 / 4 : ℝ) * Real.pi ≤ (330 + 27 / 100 : ℝ) * Real.pi)
      continuous_benchmarkDisc.continuousOn ⟨h330_25.le, h330_27.le⟩
    have ht₁_gt : (330 + 23 / 100 : ℝ) * Real.pi < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1 fun h ↦ ?_; rw [← h] at ht₁_zero; linarith
    have ht₁_lt : t₁ < (330 + 1 / 4 : ℝ) * Real.pi := by
      refine lt_of_le_of_ne ht₁_mem.2 fun h ↦ ?_; rw [h] at ht₁_zero; linarith
    have ht₂_gt : (330 + 1 / 4 : ℝ) * Real.pi < t₂ := by
      refine lt_of_le_of_ne ht₂_mem.1 fun h ↦ ?_; rw [← h] at ht₂_zero; linarith
    have ht₂_lt : t₂ < (330 + 27 / 100 : ℝ) * Real.pi := by
      refine lt_of_le_of_ne ht₂_mem.2 fun h ↦ ?_; rw [h] at ht₂_zero; linarith
    exact ⟨t₁, t₂, ht₁_gt, ht₁_lt, ht₂_gt, ht₂_lt, ht₁_zero, ht₂_zero, by linarith⟩
  · intro t ht
    have hdisc : benchmarkDisc t < 0 :=
      benchmarkDisc_neg_of_shift_iv 368 (-35) 1000 35 1000 (by decide) (by decide)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2]) (by decide +kernel)
    exact benchmarkIndicator_eq_one_of_disc_neg hdisc
  · obtain ⟨s₁, hs₁_mem, hs₁_zero⟩ := intermediate_value_Icc'
      (by nlinarith [Real.pi_pos] :
        (367 + 235 / 1000 : ℝ) * Real.pi ≤ (367 + 1 / 4 : ℝ) * Real.pi)
      continuous_benchmarkDisc.continuousOn ⟨h367_25.le, h367_235.le⟩
    obtain ⟨s₂, hs₂_mem, hs₂_zero⟩ := intermediate_value_Icc
      (by nlinarith [Real.pi_pos] :
        (367 + 1 / 4 : ℝ) * Real.pi ≤ (367 + 265 / 1000 : ℝ) * Real.pi)
      continuous_benchmarkDisc.continuousOn ⟨h367_25.le, h367_265.le⟩
    have hs₁_gt : (367 + 235 / 1000 : ℝ) * Real.pi < s₁ := by
      refine lt_of_le_of_ne hs₁_mem.1 fun h ↦ ?_; rw [← h] at hs₁_zero; linarith
    have hs₁_lt : s₁ < (367 + 1 / 4 : ℝ) * Real.pi := by
      refine lt_of_le_of_ne hs₁_mem.2 fun h ↦ ?_; rw [h] at hs₁_zero; linarith
    have hs₂_gt : (367 + 1 / 4 : ℝ) * Real.pi < s₂ := by
      refine lt_of_le_of_ne hs₂_mem.1 fun h ↦ ?_; rw [← h] at hs₂_zero; linarith
    have hs₂_lt : s₂ < (367 + 265 / 1000 : ℝ) * Real.pi := by
      refine lt_of_le_of_ne hs₂_mem.2 fun h ↦ ?_; rw [h] at hs₂_zero; linarith
    exact ⟨s₁, s₂, hs₁_gt, hs₁_lt, hs₂_gt, hs₂_lt, hs₁_zero, hs₂_zero, by linarith⟩
  · intro t ht
    have hdisc : benchmarkDisc t < 0 :=
      benchmarkDisc_neg_of_shift_iv 375 (-18) 1000 18 1000 (by decide) (by decide)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2]) (by decide +kernel)
    exact benchmarkIndicator_eq_one_of_disc_neg hdisc

end Papers.arxiv_2601_10736.Dynamics

end
