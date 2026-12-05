module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.WlsExpectedCriterion
public import Papers.arxiv_2606_02065.AnMoments

/-! # WLS Estimators, Objective Decomposition, and Normal Equations (Section 4.1)

Formalization of the WLS criterion decomposition `(8)–(9)` and closed-form estimators
`(\hat{λ}_n, \hat{c}_n)` (`main.tex:391–457`) of `arXiv:2606.02065v1`, proved under standard
Lean axioms:
- `centroid_sq_dist_identity` (`(8)`, `main.tex:402`) and `critFun_eq_const_add_wlsObj` (`(9)`),
- `wlsMeas`, `hatDenom`, `hatLambda`, `hatC`, `hatDenom_pos_of_two_generators`, and
  `hatLambda_hatC_isMinOn` (`main.tex:415–430`),
- `wlsDesignMatrix`, `wlsRhsVec`, and `hatLambda_hatC_normal_eq` (`(10)` and `X β = u`,
  `main.tex:442–457`).
-/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology BigOperators
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

section WlsEstimatorsAndNormalEquations

/-- Centroid squared-distance decomposition `(8)` (`main.tex:402`): for any bounded measurable set
`K ⊂ ℝ^d` and any `a ∈ ℝ^d`, `∫ x in K, ‖x - a‖² = ∫ x in K, ‖x - c(K)‖² + ν_d(K) ‖a - c(K)‖²`.
-/
theorem centroid_sq_dist_identity {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKm : MeasurableSet K) (hKb : Bornology.IsBounded K) (a : EuclideanSpace ℝ (Fin d)) :
    ∫ x in K, ‖x - a‖ ^ 2 =
      (∫ x in K, ‖x - Convex.centroid K‖ ^ 2) + volume.real K * ‖a - Convex.centroid K‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hKb.subset_closedBall 0
  have hK_lt : volume K < ∞ :=
    (measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  have hfm : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK_lt⟩
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) K volume :=
    (continuousOn_id.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hint_sq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x - Convex.centroid K‖ ^ 2) K volume :=
    ((continuousOn_id.sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall 0 R) |>.mono_set hR
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
      ‖a - Convex.centroid K‖ ^ 2) K volume :=
    integrableOn_const hK_lt.ne
  have hint_in : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪Convex.centroid K - a, x - Convex.centroid K⟫)
      K volume :=
    (((innerSL ℝ (Convex.centroid K - a)).integrable_comp
      (hint_id.sub (integrableOn_const hK_lt.ne))).const_mul 2)
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - a‖ ^ 2) =
      fun x ↦ (‖x - Convex.centroid K‖ ^ 2 + ‖a - Convex.centroid K‖ ^ 2) +
        2 * ⟪Convex.centroid K - a, x - Convex.centroid K⟫ := by
    ext1 x
    rw [show x - a = (x - Convex.centroid K) + (Convex.centroid K - a) by abel,
      norm_add_sq_real, norm_sub_rev (Convex.centroid K) a, real_inner_comm]
    ring
  have hcross : ∫ x in K, 2 * ⟪Convex.centroid K - a, x - Convex.centroid K⟫ = 0 := by
    have hint_diff : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x - Convex.centroid K)
        K volume := hint_id.sub (integrableOn_const hK_lt.ne)
    have hinner_comm : ∫ x in K, ⟪Convex.centroid K - a, x - Convex.centroid K⟫ =
        ⟪Convex.centroid K - a, ∫ x in K, (x - Convex.centroid K)⟫ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (Convex.centroid K - a)).integral_comp_comm hint_diff
    rw [integral_const_mul, hinner_comm]
    have hdiff : ∫ x in K, (x - Convex.centroid K) = 0 := by
      rw [integral_sub hint_id (integrableOn_const hK_lt.ne), integral_const,
        measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
      by_cases h0 : volume.real K = 0
      · have hK0 : volume K = 0 := by
          rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
          exact h0.resolve_right hK_lt.ne
        have hI0 : ∫ x in K, (x : EuclideanSpace ℝ (Fin d)) = 0 := by
          rw [Measure.restrict_eq_zero.mpr hK0, integral_zero_measure]
        rw [hI0, h0, zero_smul, sub_zero]
      · rw [Convex.centroid_def, smul_smul, mul_inv_cancel₀ h0, one_smul, sub_self]
    rw [hdiff, inner_zero_right, mul_zero]
  have hint_sqc : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x - Convex.centroid K‖ ^ 2 + ‖a - Convex.centroid K‖ ^ 2) K volume :=
    hint_sq.add hint_c
  rw [setIntegral_congr_fun hKm fun x _ ↦ congrFun hfun x, integral_add hint_sqc hint_in, hcross,
    add_zero, integral_add hint_sq hint_c, integral_const, measureReal_def,
    Measure.restrict_apply_univ, ← measureReal_def, smul_eq_mul, mul_comm (volume.real K)]

/-- Transformed window measure `(μ.map (f0 lam0 c0)).restrict (W₀ ×ˢ univ)`. -/
def wlsMeas {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (μ.map (f0 lam0 c0)).restrict (transformedWindow W lam0 c0 ×ˢ Set.univ)

/-- Definitional equality for `wlsMeas`. -/
lemma wlsMeas_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    wlsMeas W lam0 c0 μ =
      (μ.map (f0 lam0 c0)).restrict (transformedWindow W lam0 c0 ×ˢ Set.univ) := by rfl

/-- Weighted variance denominator for the WLS estimator (`main.tex:427`). -/
def hatDenom {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  (∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖∫ p, cellVol μ₀ p • p.1 ∂ν‖ ^ 2

/-- Definitional equality for `hatDenom`. -/
lemma hatDenom_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0)
    let ν := wlsMeas W lam0 c0 μ
    hatDenom W lam0 c0 μ =
      (∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) -
        ‖∫ p, cellVol μ₀ p • p.1 ∂ν‖ ^ 2 := by rfl

/-- Closed-form WLS scale estimator `\hat{λ}_n` (`main.tex:427`). -/
def hatLambda {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  ((∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
    ⟪∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν, ∫ p, cellVol μ₀ p • p.1 ∂ν⟫) /
    hatDenom W lam0 c0 μ

/-- Definitional equality for `hatLambda`. -/
lemma hatLambda_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0)
    let ν := wlsMeas W lam0 c0 μ
    hatLambda W lam0 c0 μ =
      ((∫ p, cellVol μ₀ p ∂ν) * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν) -
        ⟪∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν, ∫ p, cellVol μ₀ p • p.1 ∂ν⟫) /
        hatDenom W lam0 c0 μ := by rfl

/-- Closed-form WLS shift estimator `\hat{c}_n` (`main.tex:428`). -/
def hatC {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν
  V⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν) -
    hatLambda W lam0 c0 μ • (V⁻¹ • ∫ p, cellVol μ₀ p • p.1 ∂ν)

/-- Definitional equality for `hatC`. -/
lemma hatC_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0)
    let ν := wlsMeas W lam0 c0 μ
    let V := ∫ p, cellVol μ₀ p ∂ν
    hatC W lam0 c0 μ =
      V⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν) -
        hatLambda W lam0 c0 μ • (V⁻¹ • ∫ p, cellVol μ₀ p • p.1 ∂ν) := by rfl

/-- Quadratic expansion of the weighted least-squares objective. -/
lemma integral_wls_quad_est {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hv0 : ∀ p, 0 ≤ v p) (hvm : Measurable v) (hum : Measurable u) (hv : Integrable v ν)
    (hx2 : Integrable (fun p ↦ v p * ‖p.1‖ ^ 2) ν) (hu2 : Integrable (fun p ↦ v p * ‖u p‖ ^ 2) ν)
    (l : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p ↦ v p * ‖l • p.1 + a - u p‖ ^ 2) ν ∧
      ∫ p, v p * ‖l • p.1 + a - u p‖ ^ 2 ∂ν =
        l ^ 2 * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) + (∫ p, v p ∂ν) * ‖a‖ ^ 2 + (∫ p, v p * ‖u p‖ ^ 2 ∂ν) +
          2 * l * ⟪∫ p, v p • p.1 ∂ν, a⟫ - 2 * l * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) -
          2 * ⟪∫ p, v p • u p ∂ν, a⟫ := by
  have hlin (w : _ → EuclideanSpace ℝ (Fin d)) (hwm : Measurable w)
      (hw2 : Integrable (fun p ↦ v p * ‖w p‖ ^ 2) ν) :
      Integrable (fun p ↦ v p * ⟪w p, a⟫) ν ∧ ∫ p, v p * ⟪w p, a⟫ ∂ν = ⟪∫ p, v p • w p ∂ν, a⟫ := by
    have hw : Integrable (fun p ↦ v p • w p) ν :=
      (hv.add hw2).mono' (hvm.smul hwm).aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only [Pi.add_apply]; rw [norm_smul, Real.norm_of_nonneg (hv0 p)]
        nlinarith [hv0 p, sq_nonneg (‖w p‖ - 1)])
    rw [show (fun p ↦ v p * ⟪w p, a⟫) = fun p ↦ (innerSL ℝ a) (v p • w p) by
      ext1 p; rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]]
    exact ⟨(innerSL ℝ a).integrable_comp hw,
      by rw [ContinuousLinearMap.integral_comp_comm _ hw, innerSL_apply_apply, real_inner_comm]⟩
  obtain ⟨hxa, h_xa⟩ := hlin Prod.fst measurable_fst hx2
  obtain ⟨hua, h_ua⟩ := hlin u hum hu2
  have hux : Integrable (fun p ↦ v p * ⟪u p, p.1⟫) ν := (hu2.add hx2).mono'
    (hvm.mul (continuous_inner.measurable.comp (hum.prodMk measurable_fst))).aestronglyMeasurable
    (.of_forall fun p ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv0 p)]
      nlinarith [hv0 p, abs_real_inner_le_norm (u p) p.1, sq_nonneg (‖u p‖ - ‖p.1‖)])
  let f1 p := l ^ 2 * (v p * ‖p.1‖ ^ 2); let f2 p := v p * ‖a‖ ^ 2; let f3 p := v p * ‖u p‖ ^ 2
  let f4 p := (2 * l) * (v p * ⟪p.1, a⟫); let f5 p := (2 * l) * (v p * ⟪u p, p.1⟫)
  let f6 p := 2 * (v p * ⟪u p, a⟫)
  have i1 := hx2.const_mul (l ^ 2); have i2 := hv.mul_const (‖a‖ ^ 2)
  have i4 := hxa.const_mul (2 * l); have i5 := hux.const_mul (2 * l); have i6 := hua.const_mul 2
  have hexp : (fun p ↦ v p * ‖l • p.1 + a - u p‖ ^ 2) = ((((f1 + f2) + f3) + f4) - f5) - f6 := by
    ext1 p; dsimp only [Pi.add_apply, Pi.sub_apply, f1, f2, f3, f4, f5, f6]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (u p) p.1,
      real_inner_comm a (u p)]; ring
  have hadd {g1 g2 : _ → ℝ} (h1 : Integrable g1 ν) (h2 : Integrable g2 ν) :
      ∫ p, (g1 + g2) p ∂ν = ∫ p, g1 p ∂ν + ∫ p, g2 p ∂ν := integral_add h1 h2
  have hsub {g1 g2 : _ → ℝ} (h1 : Integrable g1 ν) (h2 : Integrable g2 ν) :
      ∫ p, (g1 - g2) p ∂ν = ∫ p, g1 p ∂ν - ∫ p, g2 p ∂ν := integral_sub h1 h2
  refine ⟨hexp ▸ ((((i1.add i2).add hu2).add i4).sub i5).sub i6, ?_⟩
  rw [hexp, hsub ((((i1.add i2).add hu2).add i4).sub i5) i6, hsub (((i1.add i2).add hu2).add i4) i5,
    hadd ((i1.add i2).add hu2) i4, hadd (i1.add i2) hu2, hadd i1 i2, integral_const_mul,
    integral_mul_const, integral_const_mul, integral_const_mul, integral_const_mul, h_xa, h_ua]

private lemma integral_wls_sub_eq_est {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hv0 : ∀ p, 0 ≤ v p) (hvm : Measurable v) (hum : Measurable u) (hv : Integrable v ν)
    (hx2 : Integrable (fun p ↦ v p * ‖p.1‖ ^ 2) ν) (hu2 : Integrable (fun p ↦ v p * ‖u p‖ ^ 2) ν)
    (hDpos : 0 < (∫ p, v p ∂ν) * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) - ‖∫ p, v p • p.1 ∂ν‖ ^ 2)
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    let V := ∫ p, v p ∂ν; let X := ∫ p, v p • p.1 ∂ν; let C := ∫ p, v p • u p ∂ν
    let D := V * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2
    let lamHat := (V * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) - ⟪C, X⟫) / D
    let cHat := V⁻¹ • C - lamHat • (V⁻¹ • X)
    (∫ p, v p * ‖lam • p.1 + c - u p‖ ^ 2 ∂ν) - (∫ p, v p * ‖lamHat • p.1 + cHat - u p‖ ^ 2 ∂ν) =
      (D / V) * (lam - lamHat) ^ 2 + V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2 := by
  intro V X C D lamHat cHat
  have hVpos : 0 < V := lt_of_le_of_ne (integral_nonneg hv0) fun h0 ↦ not_lt_of_ge (show D ≤ 0 by
    dsimp only [D]; rw [← h0, zero_mul, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)) hDpos
  have hquad (l : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
      ∫ p, v p * ‖l • p.1 + a - u p‖ ^ 2 ∂ν = l ^ 2 * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) + V * ‖a‖ ^ 2 +
        (∫ p, v p * ‖u p‖ ^ 2 ∂ν) + 2 * l * ⟪X, a⟫ - 2 * l * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) -
        2 * ⟪C, a⟫ := (integral_wls_quad_est hv0 hvm hum hv hx2 hu2 l a).2
  have hsub : V * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) = D * lamHat + ⟪C, X⟫ := by
    linarith [mul_div_cancel₀ (V * (∫ p, v p * ⟪u p, p.1⟫ ∂ν) - ⟪C, X⟫) hDpos.ne']
  rw [hquad lam c, hquad lamHat cHat]; dsimp only [cHat]
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_add_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm c C,
    real_inner_self_eq_norm_sq, mul_pow, sq_abs]
  rw [real_inner_comm C X]; field_simp [hVpos.ne']
  have hD : D = V * (∫ p, v p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2 := rfl
  linear_combination -2 * (lam - lamHat) * hsub + (lam - lamHat) ^ 2 * hD

private def localF0Homeomorph {d : ℕ} {lam0 : ℝ} (hlam0 : lam0 ≠ 0)
    (c0 : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun := f0 lam0 c0
  invFun := fun q ↦ ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2)
  left_inv p := by
    dsimp only
    rw [fInv_f0_eq hlam0]; ext <;> simp
  right_inv q := by
    dsimp only
    have hinv : ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2) =
        Metric.laguerreTransform lam0 c0 (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q := by
      simp [fInv_apply, Metric.laguerreTransform_apply, sub_eq_add_neg]
    rw [hinv, f0_def]
    have hcomp := Metric.laguerreTransform_comp lam0⁻¹ lam0 (-(lam0⁻¹ • c0)) c0 0
      (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q
    rw [inv_mul_cancel₀ hlam0] at hcomp
    rw [hcomp, Metric.laguerreTransform_apply]
    have hvec : lam0⁻¹ • c0 + -(lam0⁻¹ • c0) = 0 := add_neg_cancel _
    rw [hvec]
    ext
    · simp
    · simp only [one_mul, sub_self, zero_mul, sub_zero, mul_neg, mul_zero,
        inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inner_zero_right, add_zero]
      field_simp [hlam0]; ring
  continuous_toFun := continuous_f0 lam0 c0
  continuous_invFun :=
    ((continuous_fst.comp (continuous_fInv lam0 c0)).prodMk
      ((continuous_snd.comp (continuous_fInv lam0 c0)).sub continuous_const))

/-- Decomposition `(9)` (`main.tex:409–412`): when every cell of `μ` in `W` is bounded,
`critFun W lam0 c0 μ lam c` decomposes into a `(lam, c)`-independent within-cell variance term plus
`(volume.real W)⁻¹` times the WLS objective over `wlsMeas W lam0 c0 μ`. -/
theorem critFun_eq_const_add_wlsObj {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWm : MeasurableSet W) {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hbd : ∀ p ∈ μ.support, p.1 ∈ W → Bornology.IsBounded (Metric.laguerreCell μ.support p))
    (hint1 : IntegrableOn
      (fun p ↦ ∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ)
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (hint2 : IntegrableOn
      (fun p ↦ cellVol μ p * ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2)
      (W ×ˢ Set.univ) μ) :
    critFun W lam0 c0 μ lam c =
      (volume.real W)⁻¹ * (∫ p in W ×ˢ Set.univ,
        (∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2) ∂μ) +
      (volume.real W)⁻¹ * (∫ p, cellVol (μ.map (f0 lam0 c0)) p *
        ‖lam • p.1 + c - cellCentroid (μ.map (f0 lam0 c0)) p‖ ^ 2
        ∂(wlsMeas W lam0 c0 μ)) := by
  rw [critFun_eq hlam0]
  have hsupp_ae : ∀ᵐ p ∂(μ.restrict (W ×ˢ Set.univ)), p ∈ μ.support :=
    ae_restrict_of_ae (mem_ae_iff.mpr (by simp))
  have hae_ae : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ∫ y in Metric.laguerreCell μ.support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) =ᵐ[μ.restrict (W ×ˢ Set.univ)]
      fun p ↦ (∫ y in Metric.laguerreCell μ.support p, ‖y - cellCentroid μ p‖ ^ 2) +
        cellVol μ p * ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (hWm.prod MeasurableSet.univ), hsupp_ae] with p hpW hp_supp
    rw [cellCentroid_def, cellVol_def, ← centroid_sq_dist_identity
      (Metric.measurableSet_laguerreCell μ.support p) (hbd p hp_supp hpW.1)]
    congr 1 with y
    rw [norm_sub_rev]
  rw [integral_congr_ae hae_ae, integral_add hint1 hint2, mul_add]
  congr 2
  let E := EuclideanSpace ℝ (Fin d) × ℝ
  let e := localF0Homeomorph hlam0.ne' c0
  have he' : (e : E → E) = f0 lam0 c0 := rfl
  have hpre : e ⁻¹' (transformedWindow W lam0 c0 ×ˢ (Set.univ : Set ℝ)) =
      W ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, h⟩
    simp only [mem_preimage, Set.mem_prod, mem_univ, and_true, he',
      mem_transformedWindow_iff hlam0.ne', f0_apply]
    have hvec : lam0 • (lam0⁻¹ • x - lam0⁻¹ • c0) + c0 = x := by
      simp [smul_sub, smul_smul, hlam0.ne']
    rw [hvec]
  have hf_eq : (fun p ↦ cellVol (μ.map e) (e p) *
        ‖lam • (e p).1 + c - cellCentroid (μ.map e) (e p)‖ ^ 2) =
      fun p ↦ cellVol μ p *
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - cellCentroid μ p‖ ^ 2 := by
    ext1 p
    rw [he', cellVol_map_f0 hlam0, cellCentroid_map_f0 hlam0, f0_apply]
  rw [wlsMeas_def, show μ.map (f0 lam0 c0) = μ.map e from rfl,
    e.measurableEmbedding.setIntegral_map
      (fun p ↦ cellVol (μ.map e) p * ‖lam • p.1 + c - cellCentroid (μ.map e) p‖ ^ 2)
      (transformedWindow W lam0 c0 ×ˢ Set.univ), hpre, hf_eq]

/-- Positivity of `hatDenom` when two generators with distinct locations in
`μ.map (f0 lam0 c0)` carry positive finite mass and positive cell volume in `W₀`. -/
theorem hatDenom_pos_of_two_generators {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p) (wlsMeas W lam0 c0 μ))
    (hX2 : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2)
      (wlsMeas W lam0 c0 μ))
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) × ℝ} (hne : p₁.1 ≠ p₂.1)
    (hp₁W : p₁.1 ∈ transformedWindow W lam0 c0)
    (hp₂W : p₂.1 ∈ transformedWindow W lam0 c0)
    (hμ₁_pos : 0 < (μ.map (f0 lam0 c0)) {p₁}) (hμ₁_fin : (μ.map (f0 lam0 c0)) {p₁} ≠ ∞)
    (hμ₂_pos : 0 < (μ.map (f0 lam0 c0)) {p₂}) (hμ₂_fin : (μ.map (f0 lam0 c0)) {p₂} ≠ ∞)
    (hv₁ : 0 < cellVol (μ.map (f0 lam0 c0)) p₁) (hv₂ : 0 < cellVol (μ.map (f0 lam0 c0)) p₂) :
    0 < hatDenom W lam0 c0 μ := by
  let μ₀ := μ.map (f0 lam0 c0); let ν := wlsMeas W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν; let X := ∫ p, cellVol μ₀ p • p.1 ∂ν; let μx := V⁻¹ • X
  have hsing (p : _ × ℝ) (hpW : p.1 ∈ transformedWindow W lam0 c0) (f : _ → ℝ) :
      ∫ q in ({p} : Set _), f q ∂ν = (μ₀ {p}).toReal * f p := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      show ν {p} = μ₀ {p} by
        dsimp only [ν]
        rw [wlsMeas_def, Measure.restrict_apply (measurableSet_singleton p)]
        congr 1; ext x; simp only [mem_inter_iff, mem_singleton_iff, and_iff_left_iff_imp]
        rintro rfl; exact ⟨hpW, mem_univ _⟩]
  have hVpos : 0 < V := lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hμ₁_pos.ne' hμ₁_fin) hv₁) <| by
    rw [← hsing p₁ hp₁W]; exact setIntegral_le_integral hV (.of_forall fun p ↦ cellVol_nonneg μ₀ p)
  have hu0 : Integrable (fun p ↦ cellVol μ₀ p * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) ν := by
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; exact integrable_zero _ _ _
  obtain ⟨hint_q, hval_q⟩ := integral_wls_quad_est (cellVol_nonneg μ₀)
    ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id)) measurable_const
    hV hX2 hu0 1 (-μx)
  have hfun : (fun q ↦ cellVol μ₀ q * ‖(1 : ℝ) • q.1 + (-μx) - 0‖ ^ 2) =
      fun q ↦ cellVol μ₀ q * ‖q.1 - μx‖ ^ 2 := by ext1 q; rw [one_smul, sub_zero, ← sub_eq_add_neg]
  rw [hfun] at hint_q hval_q
  obtain ⟨p, hpW, hμp_pos, hμp_fin, hvp, hp_ne⟩ : ∃ p, p.1 ∈ transformedWindow W lam0 c0 ∧
      0 < μ₀ {p} ∧ μ₀ {p} ≠ ∞ ∧ 0 < cellVol μ₀ p ∧ p.1 ≠ μx :=
    if h1 : p₁.1 = μx then ⟨p₂, hp₂W, hμ₂_pos, hμ₂_fin, hv₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    else ⟨p₁, hp₁W, hμ₁_pos, hμ₁_fin, hv₁, h1⟩
  have hpos_cent : 0 < ∫ q, cellVol μ₀ q * ‖q.1 - μx‖ ^ 2 ∂ν :=
    lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hμp_pos.ne' hμp_fin)
      (mul_pos hvp (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne))))) <| by
      rw [← hsing p hpW (fun q ↦ cellVol μ₀ q * ‖q.1 - μx‖ ^ 2)]
      exact setIntegral_le_integral hint_q
        (.of_forall fun q ↦ mul_nonneg (cellVol_nonneg μ₀ q) (sq_nonneg _))
  have hcent : ∫ q, cellVol μ₀ q * ‖q.1 - μx‖ ^ 2 ∂ν = hatDenom W lam0 c0 μ / V := by
    rw [hval_q, hatDenom_def]; dsimp only [μx, V, X, ν, μ₀]
    simp only [one_pow, one_mul, norm_neg, norm_zero, zero_pow two_ne_zero, mul_zero,
      integral_zero, inner_zero_left, smul_zero, add_zero, sub_zero, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    field_simp [show (∫ p, cellVol (μ.map (f0 lam0 c0)) p ∂wlsMeas W lam0 c0 μ) ≠ 0
      from hVpos.ne']; ring
  rw [hcent] at hpos_cent; exact (div_pos_iff_of_pos_right hVpos).mp hpos_cent

/-- `(hatLambda, hatC)` is the unique global minimizer of `wlsObj` on the transformed window
(`main.tex:391, 415–430`). -/
theorem hatLambda_hatC_isMinOn {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (hW0pos : 0 < volume.real (transformedWindow W lam0 c0))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hV : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p) (wlsMeas W lam0 c0 μ))
    (hX2 : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2)
      (wlsMeas W lam0 c0 μ))
    (hC2 : Integrable (fun p ↦ cellVol (μ.map (f0 lam0 c0)) p *
      ‖cellCentroid (μ.map (f0 lam0 c0)) p‖ ^ 2) (wlsMeas W lam0 c0 μ))
    (hDpos : 0 < hatDenom W lam0 c0 μ) :
    IsMinOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        wlsObj (transformedWindow W lam0 c0) (μ.map (f0 lam0 c0)) q.1 q.2)
        Set.univ (hatLambda W lam0 c0 μ, hatC W lam0 c0 μ) ∧
      ∀ lam c,
        wlsObj (transformedWindow W lam0 c0) (μ.map (f0 lam0 c0)) lam c =
          wlsObj (transformedWindow W lam0 c0) (μ.map (f0 lam0 c0))
            (hatLambda W lam0 c0 μ) (hatC W lam0 c0 μ) →
        lam = hatLambda W lam0 c0 μ ∧ c = hatC W lam0 c0 μ := by
  let μ₀ := μ.map (f0 lam0 c0); let ν := wlsMeas W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν; let X := ∫ p, cellVol μ₀ p • p.1 ∂ν
  let C := ∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν
  have hDpos' : 0 < V * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2 := by
    simpa only [hatDenom_def] using hDpos
  have hVpos : 0 < V := lt_of_le_of_ne (integral_nonneg (cellVol_nonneg μ₀)) fun h0 ↦
    not_lt_of_ge (show V * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν) - ‖X‖ ^ 2 ≤ 0 by
      rw [← h0, zero_mul, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)) hDpos'
  have hsub (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
      wlsObj (transformedWindow W lam0 c0) μ₀ lam c -
        wlsObj (transformedWindow W lam0 c0) μ₀ (hatLambda W lam0 c0 μ) (hatC W lam0 c0 μ) =
      (volume.real (transformedWindow W lam0 c0))⁻¹ *
        ((hatDenom W lam0 c0 μ / V) * (lam - hatLambda W lam0 c0 μ) ^ 2 +
          V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2) := by
    rw [wlsObj_def, wlsObj_def, ← mul_sub]
    exact congrArg ((volume.real (transformedWindow W lam0 c0))⁻¹ * ·)
      (integral_wls_sub_eq_est (cellVol_nonneg μ₀)
        ((measurable_cellVol d).comp (measurable_const.prodMk measurable_id))
        ((measurable_cellCentroid d).comp (measurable_const.prodMk measurable_id))
        hV hX2 hC2 hDpos' lam c)
  refine ⟨fun ⟨lam, c⟩ _ ↦ sub_nonneg.mp ?_, fun lam c heq ↦ ?_⟩
  · rw [hsub lam c]
    exact mul_nonneg (inv_nonneg.mpr hW0pos.le)
      (add_nonneg (mul_nonneg (div_nonneg hDpos.le hVpos.le) (sq_nonneg _))
        (mul_nonneg hVpos.le (sq_nonneg _)))
  · have hzero : (volume.real (transformedWindow W lam0 c0))⁻¹ *
        ((hatDenom W lam0 c0 μ / V) * (lam - hatLambda W lam0 c0 μ) ^ 2 +
          V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2) = 0 := by
      rw [← hsub lam c, heq, sub_self]
    have hsum0 : (hatDenom W lam0 c0 μ / V) * (lam - hatLambda W lam0 c0 μ) ^ 2 +
        V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hW0pos.ne')
    have ht1 : (hatDenom W lam0 c0 μ / V) * (lam - hatLambda W lam0 c0 μ) ^ 2 = 0 := by
      linarith [mul_nonneg (div_nonneg hDpos.le hVpos.le)
        (sq_nonneg (lam - hatLambda W lam0 c0 μ)),
        mul_nonneg hVpos.le (sq_nonneg ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖)]
    have ht2 : V * ‖lam • (V⁻¹ • X) + c - V⁻¹ • C‖ ^ 2 = 0 := by linarith
    have hlam : lam = hatLambda W lam0 c0 μ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp ht1).resolve_left (div_pos hDpos hVpos).ne'))
    have hvec : lam • (V⁻¹ • X) + c - V⁻¹ • C = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left hVpos.ne'))
    rw [hlam] at hvec
    exact ⟨hlam, by rw [hatC_def]; exact eq_sub_of_add_eq' (sub_eq_zero.mp hvec)⟩

/-- `(d + 1) × (d + 1)` block design matrix `X` (`main.tex:444–447`) for the normal equations
`X β = u`. -/
def wlsDesignMatrix {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν
  let xbar := V⁻¹ • (∫ p, cellVol μ₀ p • p.1 ∂ν)
  let sxx := V⁻¹ * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν)
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases sxx (fun j' : Fin d ↦ xbar j') j)
      (fun i' : Fin d ↦
        Fin.lastCases (xbar i') (fun j' : Fin d ↦ if i' = j' then (1 : ℝ) else 0) j)
      i

/-- Definitional equality for `wlsDesignMatrix`. -/
lemma wlsDesignMatrix_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0)
    let ν := wlsMeas W lam0 c0 μ
    let V := ∫ p, cellVol μ₀ p ∂ν
    let xbar := V⁻¹ • (∫ p, cellVol μ₀ p • p.1 ∂ν)
    let sxx := V⁻¹ * (∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν)
    wlsDesignMatrix W lam0 c0 μ = Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases sxx (fun j' : Fin d ↦ xbar j') j)
        (fun i' : Fin d ↦
          Fin.lastCases (xbar i') (fun j' : Fin d ↦ if i' = j' then (1 : ℝ) else 0) j)
        i := by rfl

/-- Right-hand side vector `u ∈ ℝ^{d + 1}` (`main.tex:449–452`) for the normal equations
`X β = u`. -/
def wlsRhsVec {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Fin (d + 1) → ℝ :=
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν
  let cbar := V⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν)
  let scx := V⁻¹ * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν)
  Fin.snoc cbar scx

/-- Definitional equality for `wlsRhsVec`. -/
lemma wlsRhsVec_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let μ₀ := μ.map (f0 lam0 c0)
    let ν := wlsMeas W lam0 c0 μ
    let V := ∫ p, cellVol μ₀ p ∂ν
    let cbar := V⁻¹ • (∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν)
    let scx := V⁻¹ * (∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν)
    wlsRhsVec W lam0 c0 μ = Fin.snoc cbar scx := by rfl

/-- Normal equation equivalence `X β = u` (`main.tex:442–457`): when `0 < V` and `0 < hatDenom`,
`β = (c, λ)` solves `X *ᵥ β = u` if and only if `(c, λ) = (hatC, hatLambda)`. -/
theorem hatLambda_hatC_normal_eq {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hVpos : 0 < ∫ p, cellVol (μ.map (f0 lam0 c0)) p ∂(wlsMeas W lam0 c0 μ))
    (hDpos : 0 < hatDenom W lam0 c0 μ)
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Matrix.mulVec (wlsDesignMatrix W lam0 c0 μ) (Fin.snoc (c : Fin d → ℝ) lam) =
        wlsRhsVec W lam0 c0 μ ↔
      c = hatC W lam0 c0 μ ∧ lam = hatLambda W lam0 c0 μ := by
  let μ₀ := μ.map (f0 lam0 c0)
  let ν := wlsMeas W lam0 c0 μ
  let V := ∫ p, cellVol μ₀ p ∂ν
  let Xvec := ∫ p, cellVol μ₀ p • p.1 ∂ν
  let Cvec := ∫ p, cellVol μ₀ p • cellCentroid μ₀ p ∂ν
  let Sxx := ∫ p, cellVol μ₀ p * ‖p.1‖ ^ 2 ∂ν
  let Scx := ∫ p, cellVol μ₀ p * ⟪cellCentroid μ₀ p, p.1⟫ ∂ν
  let xbar := V⁻¹ • Xvec
  let cbar := V⁻¹ • Cvec
  have htop (i : Fin d) :
      Matrix.mulVec (wlsDesignMatrix W lam0 c0 μ) (Fin.snoc (c : Fin d → ℝ) lam) i.castSucc =
        c i + lam * xbar i := by
    dsimp only [Matrix.mulVec, dotProduct, wlsDesignMatrix, Matrix.of_apply]
    simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hsum : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * c j) = c i := by
      simp
    rw [hsum]
    ring
  have hbot :
      Matrix.mulVec (wlsDesignMatrix W lam0 c0 μ) (Fin.snoc (c : Fin d → ℝ) lam) (Fin.last d) =
        ⟪xbar, c⟫ + lam * (V⁻¹ * Sxx) := by
    dsimp only [Matrix.mulVec, dotProduct, wlsDesignMatrix, Matrix.of_apply]
    simp only [Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hdot : (∑ j : Fin d, xbar j * c j) = ⟪xbar, c⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    rw [hdot]
    change ⟪xbar, c⟫ + (V⁻¹ * Sxx) * lam = ⟪xbar, c⟫ + lam * (V⁻¹ * Sxx)
    ring
  have hiff_sys :
      Matrix.mulVec (wlsDesignMatrix W lam0 c0 μ) (Fin.snoc (c : Fin d → ℝ) lam) =
          wlsRhsVec W lam0 c0 μ ↔
        (c + lam • xbar = cbar) ∧ (⟪xbar, c⟫ + lam * (V⁻¹ * Sxx) = V⁻¹ * Scx) := by
    rw [funext_iff, Fin.forall_iff_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, wlsRhsVec]
    constructor
    · rintro ⟨hlast, hcast⟩
      refine ⟨PiLp.ext fun i ↦ ?_, by rwa [← hbot]⟩
      have hci := hcast i
      rw [htop i] at hci
      dsimp only [cbar, V, Cvec, ν, μ₀]
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hci
    · rintro ⟨hc_eq, hlast⟩
      refine ⟨by rwa [hbot], fun i ↦ ?_⟩
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hc_eq
      rw [htop i]
      dsimp only [cbar, V, Cvec, ν, μ₀] at hi ⊢
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hi
  rw [hiff_sys]
  have hD_rel : V⁻¹ * Sxx - ‖xbar‖ ^ 2 = V⁻¹ ^ 2 * hatDenom W lam0 c0 μ := by
    dsimp only [xbar]
    rw [hatDenom_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change V⁻¹ * Sxx - (V⁻¹) ^ 2 * ‖Xvec‖ ^ 2 = (V⁻¹) ^ 2 * (V * Sxx - ‖Xvec‖ ^ 2)
    field_simp [hVpos.ne']
  have hnum_rel : V⁻¹ * Scx - ⟪xbar, cbar⟫ =
      V⁻¹ ^ 2 * (V * Scx - ⟪Cvec, Xvec⟫) := by
    dsimp only [xbar, cbar]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm Xvec Cvec]
    field_simp [hVpos.ne']
  constructor
  · rintro ⟨hc_eq, hlast⟩
    have hc_sub : c = cbar - lam • xbar := eq_sub_of_add_eq hc_eq
    rw [hc_sub] at hlast
    simp_rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hlast
    have hlam_mul : lam * (V⁻¹ * Sxx - ‖xbar‖ ^ 2) = V⁻¹ * Scx - ⟪xbar, cbar⟫ := by linarith
    rw [hD_rel, hnum_rel] at hlam_mul
    have hV2_ne : (V⁻¹ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (inv_ne_zero hVpos.ne')
    have hlam_eq : lam = hatLambda W lam0 c0 μ := by
      rw [hatLambda_def]
      change lam = (V * Scx - ⟪Cvec, Xvec⟫) / hatDenom W lam0 c0 μ
      rw [eq_div_iff hDpos.ne']
      exact mul_left_cancel₀ hV2_ne (by linear_combination hlam_mul)
    refine ⟨?_, hlam_eq⟩
    rw [hc_sub, hlam_eq, hatC_def]
  · rintro ⟨rfl, rfl⟩
    have hc_eq : hatC W lam0 c0 μ + hatLambda W lam0 c0 μ • xbar = cbar := by
      rw [hatC_def]; exact sub_add_cancel _ _
    refine ⟨hc_eq, ?_⟩
    have hlam_mul : hatLambda W lam0 c0 μ * (V⁻¹ * Sxx - ‖xbar‖ ^ 2) =
        V⁻¹ * Scx - ⟪xbar, cbar⟫ := by
      rw [hD_rel, hnum_rel, hatLambda_def]
      change ((V * Scx - ⟪Cvec, Xvec⟫) / hatDenom W lam0 c0 μ) *
          (V⁻¹ ^ 2 * hatDenom W lam0 c0 μ) = V⁻¹ ^ 2 * (V * Scx - ⟪Cvec, Xvec⟫)
      field_simp [hDpos.ne']
    have hc_sub : hatC W lam0 c0 μ = cbar - hatLambda W lam0 c0 μ • xbar :=
      eq_sub_of_add_eq hc_eq
    rw [hc_sub]
    simp_rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith

/-- Change of variables for integrals against `wlsMeas W lam0 c0 μ`. -/
lemma wlsMeas_integral_eq {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : EuclideanSpace ℝ (Fin d) × ℝ → F) :
    ∫ p, g p ∂(wlsMeas W lam0 c0 μ) =
      ∫ p in W ×ˢ Set.univ, g (f0 lam0 c0 p) ∂μ := by
  let E := EuclideanSpace ℝ (Fin d) × ℝ
  let e := localF0Homeomorph hlam0.ne' c0
  have he' : (e : E → E) = f0 lam0 c0 := rfl
  have hpre : e ⁻¹' (transformedWindow W lam0 c0 ×ˢ (Set.univ : Set ℝ)) =
      W ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, h⟩
    simp only [mem_preimage, Set.mem_prod, mem_univ, and_true, he',
      mem_transformedWindow_iff hlam0.ne', f0_apply]
    have hvec : lam0 • (lam0⁻¹ • x - lam0⁻¹ • c0) + c0 = x := by
      simp [smul_sub, smul_smul, hlam0.ne']
    rw [hvec]
  rw [wlsMeas_def, show μ.map (f0 lam0 c0) = μ.map e from rfl,
    e.measurableEmbedding.setIntegral_map g (transformedWindow W lam0 c0 ×ˢ Set.univ), hpre]
  rfl

end WlsEstimatorsAndNormalEquations

end Papers.arxiv_2606_02065
end
