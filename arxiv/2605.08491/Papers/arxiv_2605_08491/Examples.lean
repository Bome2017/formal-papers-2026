module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Palaisti, "Local Nonconvexity
   Indices for \(C^{1,1}\) Functions via Generalized Hessians", arXiv:2605.08491,
   https://arxiv.org/abs/2605.08491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_08491.GeneralizedHessian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Explicit Examples and Benchmarks for Generalized Hessian Local Nonconvexity Indices

Formalization of Section 7 ("Examples") of Marina Palaisti,
*Local Nonconvexity Indices for \(C^{1,1}\) Functions via Generalized Hessians*
(`arXiv:2605.08491`).

## Main declarations

* Smooth benchmark: `smoothBenchmark`, `smoothBenchmark_def`, `isC11On_smoothBenchmark`,
  `hessianMatrix_smoothBenchmark`, `generalizedHessian_smoothBenchmark`,
  `lowerLoc_smoothBenchmark`, and `upperLoc_smoothBenchmark`.
* One-dimensional `C^{1,1} \setminus C^2` model: `piecewiseQuad`, `piecewiseQuad_def`,
  `isC11On_piecewiseQuad`, `not_contDiffAt_two_piecewiseQuad_zero`,
  `limitingHessian_piecewiseQuad_zero`, `generalizedHessian_piecewiseQuad_zero`,
  `lowerLoc_piecewiseQuad_zero`, `upperLoc_piecewiseQuad_zero`,
  `locInterval_piecewiseQuad_zero`, `locInterval_piecewiseQuad_zero_of_nonneg`,
  `locInterval_piecewiseQuad_zero_of_nonpos`, and `locInterval_piecewiseQuad_zero_of_mixed`.
* Fully nonconvex kink: `nonconvexKink`, `nonconvexKink_def`, `nonconvexKink_eq_piecewiseQuad`,
  `generalizedHessian_nonconvexKink_zero`, `locInterval_nonconvexKink_zero`,
  `lowerLoc_nonconvexKink_zero`, `upperLoc_nonconvexKink_zero`, `lowerNloc_nonconvexKink_zero`,
  and `upperNloc_nonconvexKink_zero`.
* Mixed generalized curvature: `mixedCurvature`, `mixedCurvature_def`,
  `mixedCurvature_eq_piecewiseQuad`, `generalizedHessian_mixedCurvature_zero`,
  `locInterval_mixedCurvature_zero`, `lowerLoc_mixedCurvature_zero`,
  `upperLoc_mixedCurvature_zero`, `lowerNloc_mixedCurvature_zero`, and
  `upperNloc_mixedCurvature_zero`.

## Source correspondence

Corresponds to Section 7 of `arXiv:2605.08491`:
* Subsection 7.1 (A smooth benchmark): `smoothBenchmark`, `isC11On_smoothBenchmark`,
  `hessianMatrix_smoothBenchmark`, `generalizedHessian_smoothBenchmark`,
  `lowerLoc_smoothBenchmark`, `upperLoc_smoothBenchmark`.
* Subsection 7.2 (A one-dimensional `C^{1,1} \setminus C^2` model): `piecewiseQuad`,
  `isC11On_piecewiseQuad`, `not_contDiffAt_two_piecewiseQuad_zero`,
  `limitingHessian_piecewiseQuad_zero`, `generalizedHessian_piecewiseQuad_zero`,
  `lowerLoc_piecewiseQuad_zero`, `upperLoc_piecewiseQuad_zero`,
  `locInterval_piecewiseQuad_zero`, `locInterval_piecewiseQuad_zero_of_nonneg`,
  `locInterval_piecewiseQuad_zero_of_nonpos`, `locInterval_piecewiseQuad_zero_of_mixed`.
* Example 7.1 (Fully nonconvex kink): `nonconvexKink`, `nonconvexKink_eq_piecewiseQuad`,
  `generalizedHessian_nonconvexKink_zero`, `locInterval_nonconvexKink_zero`,
  `lowerLoc_nonconvexKink_zero`, `upperLoc_nonconvexKink_zero`, `lowerNloc_nonconvexKink_zero`,
  `upperNloc_nonconvexKink_zero`.
* Example 7.2 (Mixed generalized curvature): `mixedCurvature`, `mixedCurvature_eq_piecewiseQuad`,
  `generalizedHessian_mixedCurvature_zero`, `locInterval_mixedCurvature_zero`,
  `lowerLoc_mixedCurvature_zero`, `upperLoc_mixedCurvature_zero`,
  `lowerNloc_mixedCurvature_zero`, `upperNloc_mixedCurvature_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2605_08491

/-! ### Private Helpers -/

private lemma gradient_apply_eq_fderiv {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient h x i = fderiv ℝ h x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient h x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient h x i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← h1, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

private lemma gradient_apply_eq_deriv {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h x) (i : Fin d) :
    gradient h x i = deriv (fun t : ℝ ↦ h (x + t • EuclideanSpace.single i 1)) 0 := by
  rw [gradient_apply_eq_fderiv]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hx0 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hh.hasFDerivAt
  exact (hx0.comp_hasDerivAt 0 hline).deriv.symm

private lemma coord_add_smul_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (j i : Fin d) (t : ℝ) :
    (x + t • EuclideanSpace.single j (1 : ℝ)) i = if i = j then x i + t else x i := by
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
    smul_eq_mul]
  split_ifs with hij <;> simp [hij]

private lemma spectralNonconvexity_diagonal_one (q : ℝ) :
    spectralNonconvexity (Matrix.diagonal ![q]) = max (-q) 0 := by
  have hQ : (Matrix.diagonal ![q]).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ isSelfAdjoint_iff.mpr rfl
  rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ, Matrix.traceNorm_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Matrix.cons_val_fin_one, Real.norm_eq_abs]
  rcases le_total q 0 with hq | hq
  · rw [abs_of_nonpos hq, max_eq_left (neg_nonneg.mpr hq)]; ring
  · rw [abs_of_nonneg hq, max_eq_right (neg_nonpos.mpr hq)]; ring

private lemma spectralNonconvexity_diagonal_two (a b : ℝ) :
    spectralNonconvexity (Matrix.diagonal ![a, b]) = max (-a) 0 + max (-b) 0 := by
  have hQ : (Matrix.diagonal ![a, b]).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ isSelfAdjoint_iff.mpr rfl
  rw [spectralNonconvexity_eq_half_traceNorm_sub_trace hQ, Matrix.traceNorm_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [abs_of_nonpos ha, abs_of_nonpos hb,
      max_eq_left (neg_nonneg.mpr ha), max_eq_left (neg_nonneg.mpr hb)]; ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb,
      max_eq_left (neg_nonneg.mpr ha), max_eq_right (neg_nonpos.mpr hb)]; ring
  · rw [abs_of_nonneg ha, abs_of_nonpos hb,
      max_eq_right (neg_nonpos.mpr ha), max_eq_left (neg_nonneg.mpr hb)]; ring
  · rw [abs_of_nonneg ha, abs_of_nonneg hb,
      max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hb)]; ring

/-! ### Subsection 7.1: A Smooth Benchmark -/

/-- Two-dimensional smooth benchmark function `h(x) = -\cos(x_0) - \cos(x_1)`. -/
noncomputable def smoothBenchmark (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.cos (x 0) - Real.cos (x 1)

/-- Definitional unfolding of `smoothBenchmark`. -/
theorem smoothBenchmark_def (x : EuclideanSpace ℝ (Fin 2)) :
    smoothBenchmark x = -Real.cos (x 0) - Real.cos (x 1) := rfl

private lemma contDiff_smoothBenchmark : ContDiff ℝ 2 smoothBenchmark := by
  have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).of_le le_top
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).of_le le_top
  exact h0.neg.sub h1

/-- The smooth benchmark `smoothBenchmark` is `C^{1,1}_{loc}` on every open set `G`. -/
theorem isC11On_smoothBenchmark {G : Set (EuclideanSpace ℝ (Fin 2))} (hG : IsOpen G) :
    IsC11On G smoothBenchmark :=
  ContDiffOn.isC11On contDiff_smoothBenchmark.contDiffOn hG

private lemma hasDerivAt_cos_add (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c + t)) (-Real.sin c) 0 := by
  have hadd : HasDerivAt (fun t : ℝ ↦ c + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add c
  convert (Real.hasDerivAt_cos (c + 0)).comp 0 hadd using 1
  · rfl
  · simp

private lemma hasDerivAt_sin_add (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c + t)) (Real.cos c) 0 := by
  have hadd : HasDerivAt (fun t : ℝ ↦ c + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add c
  convert (Real.hasDerivAt_sin (c + 0)).comp 0 hadd using 1
  · rfl
  · simp

private lemma gradient_smoothBenchmark_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient smoothBenchmark x i = Real.sin (x i) := by
  have hdiff : DifferentiableAt ℝ smoothBenchmark x :=
    contDiff_smoothBenchmark.differentiable (by norm_num) x
  rw [gradient_apply_eq_deriv hdiff i]
  fin_cases i
  · have hd : HasDerivAt (fun t : ℝ ↦ smoothBenchmark (x + t • EuclideanSpace.single 0 1))
        (Real.sin (x 0)) 0 := by
      convert ((hasDerivAt_cos_add (x 0)).neg.sub
        (hasDerivAt_const 0 (Real.cos (x 1)))).congr_of_eventuallyEq
        (.of_forall fun t ↦ ?_) using 1
      · ring
      · simp [smoothBenchmark_def]
    exact hd.deriv
  · have hd : HasDerivAt (fun t : ℝ ↦ smoothBenchmark (x + t • EuclideanSpace.single 1 1))
        (Real.sin (x 1)) 0 := by
      convert ((hasDerivAt_const 0 (-Real.cos (x 0))).sub
        (hasDerivAt_cos_add (x 1))).congr_of_eventuallyEq
        (.of_forall fun t ↦ ?_) using 1
      · ring
      · simp [smoothBenchmark_def]
    exact hd.deriv

/-- Classical Hessian matrix of `smoothBenchmark` at `x`: `\mathrm{diag}(\cos x_0, \cos x_1)`. -/
theorem hessianMatrix_smoothBenchmark (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix smoothBenchmark x = Matrix.diagonal ![Real.cos (x 0), Real.cos (x 1)] := by
  have hg : DifferentiableAt ℝ (gradient smoothBenchmark) x :=
    (contDiff_smoothBenchmark.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  rw [hessianMatrix_def]
  ext i j
  rw [VariationalAnalysis.euclideanCLMToMatrix_fderiv_apply hg i j]
  simp_rw [gradient_smoothBenchmark_apply, coord_add_smul_single]
  fin_cases i <;> fin_cases j
  · simpa using (hasDerivAt_sin_add (x 0)).deriv
  · simp
  · simp
  · simpa using (hasDerivAt_sin_add (x 1)).deriv

/-- Generalized Hessian set of `smoothBenchmark` at `x`:
`\{\mathrm{diag}(\cos x_0, \cos x_1)\}`. -/
theorem generalizedHessian_smoothBenchmark (x : EuclideanSpace ℝ (Fin 2)) :
    generalizedHessian smoothBenchmark x =
      {Matrix.diagonal ![Real.cos (x 0), Real.cos (x 1)]} := by
  rw [generalizedHessian_eq_singleton_of_contDiffAt contDiff_smoothBenchmark.contDiffAt,
    hessianMatrix_smoothBenchmark]

/-- Lower local nonconvexity index of `smoothBenchmark` at `x`:
`(-\cos x_0)^+ + (-\cos x_1)^+`. -/
theorem lowerLoc_smoothBenchmark (x : EuclideanSpace ℝ (Fin 2)) :
    lowerLoc smoothBenchmark x = max (-Real.cos (x 0)) 0 + max (-Real.cos (x 1)) 0 := by
  rw [lowerLoc_def, generalizedHessian_smoothBenchmark, Set.image_singleton, csInf_singleton,
    spectralNonconvexity_diagonal_two]

/-- Upper local nonconvexity index of `smoothBenchmark` at `x`:
`(-\cos x_0)^+ + (-\cos x_1)^+`. -/
theorem upperLoc_smoothBenchmark (x : EuclideanSpace ℝ (Fin 2)) :
    upperLoc smoothBenchmark x = max (-Real.cos (x 0)) 0 + max (-Real.cos (x 1)) 0 := by
  rw [upperLoc_def, generalizedHessian_smoothBenchmark, Set.image_singleton, csSup_singleton,
    spectralNonconvexity_diagonal_two]

/-! ### Subsection 7.2: A One-Dimensional `C^{1,1} \setminus C^2` Model -/

/-- One-dimensional piecewise quadratic model `h_{a,b}(x) = \frac{a}{2} x_0^2` for `x_0 \ge 0` and
`\frac{b}{2} x_0^2` for `x_0 < 0`. -/
noncomputable def piecewiseQuad (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then (a / 2) * (x 0) ^ 2 else (b / 2) * (x 0) ^ 2

/-- Definitional unfolding of `piecewiseQuad`. -/
theorem piecewiseQuad_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    piecewiseQuad a b x =
      if 0 ≤ x 0 then (a / 2) * (x 0) ^ 2 else (b / 2) * (x 0) ^ 2 := rfl

private noncomputable def pwqScalar (a b t : ℝ) : ℝ :=
  if 0 ≤ t then (a / 2) * t ^ 2 else (b / 2) * t ^ 2

private def pwqDeriv (a b t : ℝ) : ℝ := a * max t 0 + b * min t 0

private lemma pwqDeriv_of_nonneg (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    pwqDeriv a b t = a * t := by
  simp [pwqDeriv, max_eq_left ht, min_eq_right ht]

private lemma pwqDeriv_of_nonpos (a b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    pwqDeriv a b t = b * t := by
  simp [pwqDeriv, max_eq_right ht, min_eq_left ht]

private lemma hasDerivAt_pwqScalar (a b t : ℝ) :
    HasDerivAt (pwqScalar a b) (pwqDeriv a b t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : pwqScalar a b =ᶠ[𝓝 t] fun s ↦ (b / 2) * s ^ 2 := by
      refine Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ ?_
      simp only [pwqScalar]
      split_ifs with h
      · exact absurd h (not_le_of_gt hs)
      · rfl
    have hd : HasDerivAt (fun s : ℝ ↦ (b / 2) * s ^ 2) (pwqDeriv a b t) t := by
      rw [pwqDeriv_of_nonpos a b ht.le]
      convert (hasDerivAt_pow 2 t).const_mul (b / 2) using 1
      ring
    exact hd.congr_of_eventuallyEq hev
  · rw [pwqDeriv_of_nonneg a b le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ s : ℝ, ‖s⁻¹ • (pwqScalar a b (0 + s) - pwqScalar a b 0)‖ ≤
        max ‖a / 2‖ ‖b / 2‖ * ‖s‖ := by
      intro s
      by_cases hs0 : s = 0
      · subst hs0; simp
      · have h0 : pwqScalar a b 0 = 0 := by simp [pwqScalar]
        rw [zero_add, h0, sub_zero, smul_eq_mul]
        by_cases hs : 0 ≤ s
        · have hval : s⁻¹ * pwqScalar a b s = (a / 2) * s := by
            simp only [pwqScalar, hs, ↓reduceIte]
            field_simp
          rw [hval, norm_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg s)
        · have hval : s⁻¹ * pwqScalar a b s = (b / 2) * s := by
            simp only [pwqScalar, hs, ↓reduceIte]
            field_simp
          rw [hval, norm_mul]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg s)
    have hlim : Tendsto (fun s : ℝ ↦ max ‖a / 2‖ ‖b / 2‖ * ‖s‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := max ‖a / 2‖ ‖b / 2‖)).mul
        ((continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    exact squeeze_zero_norm hbound hlim
  · have hev : pwqScalar a b =ᶠ[𝓝 t] fun s ↦ (a / 2) * s ^ 2 := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ ?_
      simp only [pwqScalar]
      split_ifs with h
      · rfl
      · exact absurd hs.le h
    have hd : HasDerivAt (fun s : ℝ ↦ (a / 2) * s ^ 2) (pwqDeriv a b t) t := by
      rw [pwqDeriv_of_nonneg a b ht.le]
      convert (hasDerivAt_pow 2 t).const_mul (a / 2) using 1
      ring
    exact hd.congr_of_eventuallyEq hev

private lemma hasFDerivAt_piecewiseQuad (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (piecewiseQuad a b)
      ((pwqDeriv a b (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) x := by
  change HasFDerivAt (fun y ↦ pwqScalar a b (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 y)) _ x
  exact (hasDerivAt_pwqScalar a b (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt

private lemma gradient_piecewiseQuad (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (piecewiseQuad a b) x =
      (pwqDeriv a b (x 0)) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  fin_cases i
  rw [gradient_apply_eq_fderiv, (hasFDerivAt_piecewiseQuad a b x).fderiv]
  simp

private lemma lipschitzWith_pwqDeriv (a b : ℝ) :
    LipschitzWith (‖a‖₊ + ‖b‖₊) (pwqDeriv a b) := by
  have h1 : LipschitzWith ‖a‖₊ (fun t : ℝ ↦ a * max t 0) := by
    convert (lipschitzWith_smul a).comp (LipschitzWith.id.max (LipschitzWith.const 0)) using 1
    · simp
    · rfl
  have h2 : LipschitzWith ‖b‖₊ (fun t : ℝ ↦ b * min t 0) := by
    convert (lipschitzWith_smul b).comp (LipschitzWith.id.min (LipschitzWith.const 0)) using 1
    · simp
    · rfl
  exact h1.add h2

/-- For all `a, b ∈ ℝ`, `piecewiseQuad a b` is `C^{1,1}_{loc}` on `Set.univ`. -/
theorem isC11On_piecewiseQuad (a b : ℝ) : IsC11On Set.univ (piecewiseQuad a b) := by
  rw [isC11On_iff]
  refine ⟨?_, ?_⟩
  · refine contDiffOn_univ.mpr (contDiff_one_iff_fderiv.mpr ⟨fun x ↦
      (hasFDerivAt_piecewiseQuad a b x).differentiableAt, ?_⟩)
    have hfderiv : fderiv ℝ (piecewiseQuad a b) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦
          (pwqDeriv a b (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 :=
      funext fun x ↦ (hasFDerivAt_piecewiseQuad a b x).fderiv
    rw [hfderiv]
    have hcont : Continuous (pwqDeriv a b) := (lipschitzWith_pwqDeriv a b).continuous
    exact (hcont.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous).smul
      continuous_const
  · have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
      simp
    have hlip : LipschitzWith (‖a‖₊ + ‖b‖₊) (gradient (piecewiseQuad a b)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [gradient_piecewiseQuad, gradient_piecewiseQuad, dist_eq_norm, ← sub_smul, norm_smul,
        hsingle, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (pwqDeriv a b (x 0)) (pwqDeriv a b (y 0))
          ≤ (‖a‖₊ + ‖b‖₊ : ℝ) * dist (x 0) (y 0) := (lipschitzWith_pwqDeriv a b).dist_le_mul _ _
        _ ≤ (‖a‖₊ + ‖b‖₊ : ℝ) * dist x y := by
            refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg (‖a‖₊ + ‖b‖₊))
            rw [Real.dist_eq, ← Real.norm_eq_abs, dist_eq_norm]
            exact PiLp.norm_apply_le (x - y) 0
    exact fun x _ ↦ ⟨‖a‖₊ + ‖b‖₊, Set.univ, self_mem_nhdsWithin, hlip.lipschitzOnWith⟩

private lemma not_differentiableAt_gradient_piecewiseQuad_zero {a b : ℝ} (hab : a ≠ b) :
    ¬ DifferentiableAt ℝ (gradient (piecewiseQuad a b)) 0 := by
  intro hdiff
  let line : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ)
  have hline : DifferentiableAt ℝ line 0 :=
    (differentiableAt_id.smul_const (EuclideanSpace.single 0 (1 : ℝ)))
  have hline0 : line 0 = 0 := by simp [line]
  have hdiff' : DifferentiableAt ℝ (gradient (piecewiseQuad a b)) (line 0) := hline0 ▸ hdiff
  have hcomp0 : DifferentiableAt ℝ (fun t : ℝ ↦ gradient (piecewiseQuad a b) (line t)) 0 :=
    hdiff'.comp 0 hline
  have hcomp : DifferentiableAt ℝ (pwqDeriv a b) 0 := by
    have hfun : pwqDeriv a b =
        fun t : ℝ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
          (gradient (piecewiseQuad a b) (line t)) := by
      ext t
      simp [line, gradient_piecewiseQuad]
    rw [hfun]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).differentiableAt.comp 0 hcomp0
  have hslope := hasDerivAt_iff_tendsto_slope.1 hcomp.hasDerivAt
  have hpos : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        .of_forall fun k ↦ ne_of_gt (by positivity)⟩
  have hneg : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
        .of_forall fun k ↦ neg_ne_zero.mpr (ne_of_gt (by positivity))⟩
  have ha : deriv (pwqDeriv a b) 0 = a := by
    refine tendsto_nhds_unique (hslope.comp hpos) (tendsto_const_nhds.congr fun k ↦ ?_)
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    simp only [Function.comp_def, slope, vsub_eq_sub,
      pwqDeriv_of_nonneg a b hk.le, pwqDeriv_of_nonneg a b le_rfl, sub_zero, smul_eq_mul]
    field_simp
    ring
  have hb : deriv (pwqDeriv a b) 0 = b := by
    refine tendsto_nhds_unique (hslope.comp hneg) (tendsto_const_nhds.congr fun k ↦ ?_)
    have hk : -((k : ℝ) + 1)⁻¹ < (0 : ℝ) := neg_lt_zero.mpr (by positivity)
    simp only [Function.comp_def, slope, vsub_eq_sub,
      pwqDeriv_of_nonpos a b hk.le, pwqDeriv_of_nonneg a b le_rfl, sub_zero, smul_eq_mul]
    field_simp
    ring
  exact hab (ha.symm.trans hb)

/-- Unless `a = b`, `piecewiseQuad a b` is not `C²` at `0`. -/
theorem not_contDiffAt_two_piecewiseQuad_zero {a b : ℝ} (hab : a ≠ b) :
    ¬ ContDiffAt ℝ 2 (piecewiseQuad a b) 0 := by
  intro h2
  have h1 : ContDiffAt ℝ 1 (gradient (piecewiseQuad a b)) 0 :=
    h2.gradient_right (m := 1) le_rfl
  exact not_differentiableAt_gradient_piecewiseQuad_zero hab (h1.differentiableAt one_ne_zero)

private lemma hessianMatrix_piecewiseQuad_of_pos (a b : ℝ) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : 0 < u 0) :
    DifferentiableAt ℝ (gradient (piecewiseQuad a b)) u ∧
      hessianMatrix (piecewiseQuad a b) u = Matrix.diagonal ![a] := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight
      (EuclideanSpace.single 0 (1 : ℝ))
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  have hev : gradient (piecewiseQuad a b) =ᶠ[𝓝 u] L := by
    refine Filter.mem_of_superset (hopen.mem_nhds hu) fun z (hz : 0 < z 0) ↦ ?_
    simp [gradient_piecewiseQuad, pwqDeriv_of_nonneg a b hz.le, L]
  refine ⟨L.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hessianMatrix_def, hev.fderiv_eq, L.fderiv]
  ext i j
  fin_cases i
  fin_cases j
  simp [L]

private lemma hessianMatrix_piecewiseQuad_of_neg (a b : ℝ) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u 0 < 0) :
    DifferentiableAt ℝ (gradient (piecewiseQuad a b)) u ∧
      hessianMatrix (piecewiseQuad a b) u = Matrix.diagonal ![b] := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight
      (EuclideanSpace.single 0 (1 : ℝ))
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 0} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous continuous_const
  have hev : gradient (piecewiseQuad a b) =ᶠ[𝓝 u] L := by
    refine Filter.mem_of_superset (hopen.mem_nhds hu) fun z (hz : z 0 < 0) ↦ ?_
    simp [gradient_piecewiseQuad, pwqDeriv_of_nonpos a b hz.le, L]
  refine ⟨L.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hessianMatrix_def, hev.fderiv_eq, L.fderiv]
  ext i j
  fin_cases i
  fin_cases j
  simp [L]

private lemma hessianMatrix_piecewiseQuad_mem (a b : ℝ) {u : EuclideanSpace ℝ (Fin 1)}
    (hud : DifferentiableAt ℝ (gradient (piecewiseQuad a b)) u) :
    hessianMatrix (piecewiseQuad a b) u ∈
      ({Matrix.diagonal ![a], Matrix.diagonal ![b]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) := by
  rcases lt_trichotomy (u 0) 0 with hu | hu | hu
  · exact Or.inr (hessianMatrix_piecewiseQuad_of_neg a b hu).2
  · have hu0 : u = 0 := by
      ext i
      fin_cases i
      exact hu
    subst hu0
    by_cases hab : a = b
    · subst hab
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight
          (EuclideanSpace.single 0 (1 : ℝ))
      have heq : gradient (piecewiseQuad a a) = L := by
        ext z i
        fin_cases i
        rcases le_total 0 (z 0) with hz | hz
        · simp [gradient_piecewiseQuad, pwqDeriv_of_nonneg a a hz, L]
        · simp [gradient_piecewiseQuad, pwqDeriv_of_nonpos a a hz, L]
      left
      rw [hessianMatrix_def, heq, L.fderiv]
      ext i j
      fin_cases i
      fin_cases j
      simp [L]
    · exact absurd hud (not_differentiableAt_gradient_piecewiseQuad_zero hab)
  · exact Or.inl (hessianMatrix_piecewiseQuad_of_pos a b hu).2

/-- Limiting Hessian set of `piecewiseQuad a b` at `0`: `\{\mathrm{diag}(a), \mathrm{diag}(b)\}`. -/
theorem limitingHessian_piecewiseQuad_zero (a b : ℝ) :
    limitingHessian (piecewiseQuad a b) 0 = {Matrix.diagonal ![a], Matrix.diagonal ![b]} := by
  ext Q
  rw [mem_limitingHessian_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, _, hud, huf⟩
    exact (isClosed_singleton.union isClosed_singleton).mem_of_tendsto huf
      (.of_forall fun k ↦ hessianMatrix_piecewiseQuad_mem a b (hud k))
  · rintro (rfl | rfl)
    · let u : ℕ → EuclideanSpace ℝ (Fin 1) :=
        fun k ↦ ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 (1 : ℝ)
      have hpos : ∀ k, 0 < u k 0 := fun k ↦ by
        simp only [u, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        positivity
      refine ⟨u, ?_, fun k ↦ (hessianMatrix_piecewiseQuad_of_pos a b (hpos k)).1,
        tendsto_const_nhds.congr fun k ↦
          (hessianMatrix_piecewiseQuad_of_pos a b (hpos k)).2.symm⟩
      simpa [u, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (EuclideanSpace.single 0 (1 : ℝ))
    · let u : ℕ → EuclideanSpace ℝ (Fin 1) :=
        fun k ↦ (-((k : ℝ) + 1)⁻¹) • EuclideanSpace.single 0 (1 : ℝ)
      have hneg : ∀ k, u k 0 < 0 := fun k ↦ by
        simp only [u, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul, mul_one, neg_lt_zero]
        positivity
      refine ⟨u, ?_, fun k ↦ (hessianMatrix_piecewiseQuad_of_neg a b (hneg k)).1,
        tendsto_const_nhds.congr fun k ↦
          (hessianMatrix_piecewiseQuad_of_neg a b (hneg k)).2.symm⟩
      simpa [u, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.smul_const
          (EuclideanSpace.single 0 (1 : ℝ))

/-- Generalized Hessian set of `piecewiseQuad a b` at `0`:
`\{\mathrm{diag}(q) \mid q \in [\min(a, b), \max(a, b)]\}`. -/
theorem generalizedHessian_piecewiseQuad_zero (a b : ℝ) :
    generalizedHessian (piecewiseQuad a b) 0 =
      (fun q : ℝ ↦ Matrix.diagonal ![q]) '' Set.Icc (min a b) (max a b) := by
  rw [generalizedHessian_eq_convexHull isOpen_univ (isC11On_piecewiseQuad a b) (Set.mem_univ 0),
    limitingHessian_piecewiseQuad_zero]
  let φ : ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
    { toFun := fun q ↦ Matrix.diagonal ![q]
      map_add' := fun x y ↦ by ext i j; fin_cases i; fin_cases j; simp
      map_smul' := fun r x ↦ by ext i j; fin_cases i; fin_cases j; simp }
  change convexHull ℝ _ = φ '' Set.Icc (min a b) (max a b)
  have hpair : ({Matrix.diagonal ![a], Matrix.diagonal ![b]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) =
      φ '' {min a b, max a b} := by
    rcases le_total a b with hab | hba
    · simp [φ, min_eq_left hab, max_eq_right hab]
    · simp [φ, min_eq_right hba, max_eq_left hba, Set.pair_comm]
  rw [hpair, ← φ.image_convexHull, convexHull_pair,
    segment_eq_Icc (min_le_max : min a b ≤ max a b)]

/-- Local nonconvexity interval of `piecewiseQuad a b` at `0`:
`[\min((-a)^+, (-b)^+), \max((-a)^+, (-b)^+)]`. -/
theorem locInterval_piecewiseQuad_zero (a b : ℝ) :
    locInterval (piecewiseQuad a b) 0 =
      Set.Icc (min (max (-a) 0) (max (-b) 0)) (max (max (-a) 0) (max (-b) 0)) := by
  rw [locInterval_def, generalizedHessian_piecewiseQuad_zero, Set.image_image]
  simp_rw [spectralNonconvexity_diagonal_one]
  let g : ℝ → ℝ := fun q ↦ max (-q) 0
  have hg_cont : Continuous g := by fun_prop
  have hg_anti : Antitone g := fun x y hxy ↦ max_le_max_right 0 (neg_le_neg hxy)
  have himg : g '' Set.Icc (min a b) (max a b) = Set.Icc (g (max a b)) (g (min a b)) := by
    refine Set.Subset.antisymm ?_
      (intermediate_value_Icc' (min_le_max : min a b ≤ max a b) hg_cont.continuousOn)
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨hg_anti hq2, hg_anti hq1⟩
  change g '' Set.Icc (min a b) (max a b) = _
  rw [himg]
  rcases le_total a b with hab | hba
  · have hmax : max (-a) 0 ≥ max (-b) 0 := max_le_max_right 0 (neg_le_neg hab)
    simp [g, min_eq_left hab, max_eq_right hab, min_eq_right hmax, max_eq_left hmax]
  · have hmax : max (-b) 0 ≥ max (-a) 0 := max_le_max_right 0 (neg_le_neg hba)
    simp [g, min_eq_right hba, max_eq_left hba, min_eq_left hmax, max_eq_right hmax]

/-- Lower local nonconvexity index of `piecewiseQuad a b` at `0`:
`\min((-a)^+, (-b)^+)`. -/
theorem lowerLoc_piecewiseQuad_zero (a b : ℝ) :
    lowerLoc (piecewiseQuad a b) 0 = min (max (-a) 0) (max (-b) 0) := by
  rw [lowerLoc_def, ← locInterval_def, locInterval_piecewiseQuad_zero,
    csInf_Icc (min_le_max : min (max (-a) 0) (max (-b) 0) ≤ max (max (-a) 0) (max (-b) 0))]

/-- Upper local nonconvexity index of `piecewiseQuad a b` at `0`:
`\max((-a)^+, (-b)^+)`. -/
theorem upperLoc_piecewiseQuad_zero (a b : ℝ) :
    upperLoc (piecewiseQuad a b) 0 = max (max (-a) 0) (max (-b) 0) := by
  rw [upperLoc_def, ← locInterval_def, locInterval_piecewiseQuad_zero,
    csSup_Icc (min_le_max : min (max (-a) 0) (max (-b) 0) ≤ max (max (-a) 0) (max (-b) 0))]

/-- Convex regime (`a, b \ge 0`) for `piecewiseQuad a b` at `0`: `\mathcal{I}_{h_{a,b}}(0) = \{0\}`.
-/
theorem locInterval_piecewiseQuad_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    locInterval (piecewiseQuad a b) 0 = {0} := by
  rw [locInterval_piecewiseQuad_zero, max_eq_right (neg_nonpos.mpr ha),
    max_eq_right (neg_nonpos.mpr hb), min_self, max_self, Set.Icc_self]

/-- Fully nonconvex regime (`a, b \le 0`) for `piecewiseQuad a b` at `0`:
`\mathcal{I}_{h_{a,b}}(0) = [\min(-a, -b), \max(-a, -b)]`. -/
theorem locInterval_piecewiseQuad_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    locInterval (piecewiseQuad a b) 0 = Set.Icc (min (-a) (-b)) (max (-a) (-b)) := by
  rw [locInterval_piecewiseQuad_zero, max_eq_left (neg_nonneg.mpr ha),
    max_eq_left (neg_nonneg.mpr hb)]

/-- Mixed regime (`\min(a, b) < 0 < \max(a, b)`) for `piecewiseQuad a b` at `0`:
`\mathcal{I}_{h_{a,b}}(0) = [0, \max(-a, -b)]`. -/
theorem locInterval_piecewiseQuad_zero_of_mixed {a b : ℝ}
    (hmin : min a b < 0) (hmax : 0 < max a b) :
    locInterval (piecewiseQuad a b) 0 = Set.Icc 0 (max (-a) (-b)) := by
  rw [locInterval_piecewiseQuad_zero]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    have ha : max (-a) 0 = -a := max_eq_left (neg_nonneg.mpr hmin.le)
    have hb : max (-b) 0 = 0 := max_eq_right (neg_nonpos.mpr hmax.le)
    have hle : -b ≤ -a := neg_le_neg hab
    rw [ha, hb, min_eq_right (neg_nonneg.mpr hmin.le), max_eq_left (neg_nonneg.mpr hmin.le),
      max_eq_left hle]
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have ha : max (-a) 0 = 0 := max_eq_right (neg_nonpos.mpr hmax.le)
    have hb : max (-b) 0 = -b := max_eq_left (neg_nonneg.mpr hmin.le)
    have hle : -a ≤ -b := neg_le_neg hba
    rw [ha, hb, min_eq_left (neg_nonneg.mpr hmin.le), max_eq_right (neg_nonneg.mpr hmin.le),
      max_eq_right hle]

/-! ### Example 7.1: Fully Nonconvex Kink -/

/-- Fully nonconvex kink function `h(x) = -x_0^2 + \frac{1}{2} x_0 |x_0|`. -/
noncomputable def nonconvexKink (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(x 0) ^ 2 + (1 / 2 : ℝ) * (x 0) * |x 0|

/-- Definitional unfolding of `nonconvexKink`. -/
theorem nonconvexKink_def (x : EuclideanSpace ℝ (Fin 1)) :
    nonconvexKink x = -(x 0) ^ 2 + (1 / 2 : ℝ) * (x 0) * |x 0| := rfl

/-- Identification of `nonconvexKink` with `piecewiseQuad (-1) (-3)`. -/
theorem nonconvexKink_eq_piecewiseQuad : nonconvexKink = piecewiseQuad (-1) (-3) := by
  ext x
  simp only [nonconvexKink_def, piecewiseQuad_def]
  split_ifs with hx
  · rw [abs_of_nonneg hx]; ring
  · rw [abs_of_neg (lt_of_not_ge hx)]; ring

/-- Generalized Hessian set of `nonconvexKink` at `0`: `\{\mathrm{diag}(q) \mid q \in [-3, -1]\}`.
-/
theorem generalizedHessian_nonconvexKink_zero :
    generalizedHessian nonconvexKink 0 =
      (fun q : ℝ ↦ Matrix.diagonal ![q]) '' Set.Icc (-3) (-1) := by
  rw [nonconvexKink_eq_piecewiseQuad, generalizedHessian_piecewiseQuad_zero]
  norm_num

/-- Local nonconvexity interval of `nonconvexKink` at `0`: `[1, 3]`. -/
theorem locInterval_nonconvexKink_zero : locInterval nonconvexKink 0 = Set.Icc 1 3 := by
  rw [nonconvexKink_eq_piecewiseQuad,
    locInterval_piecewiseQuad_zero_of_nonpos (by norm_num) (by norm_num)]
  norm_num

/-- Lower local nonconvexity index of `nonconvexKink` at `0`: `1`. -/
theorem lowerLoc_nonconvexKink_zero : lowerLoc nonconvexKink 0 = 1 := by
  rw [nonconvexKink_eq_piecewiseQuad, lowerLoc_piecewiseQuad_zero]
  norm_num

/-- Upper local nonconvexity index of `nonconvexKink` at `0`: `3`. -/
theorem upperLoc_nonconvexKink_zero : upperLoc nonconvexKink 0 = 3 := by
  rw [nonconvexKink_eq_piecewiseQuad, upperLoc_piecewiseQuad_zero]
  norm_num

private lemma traceNorm_diagonal_one (q : ℝ) :
    (Matrix.diagonal ![q]).traceNorm = |q| := by
  rw [Matrix.traceNorm_diagonal, Fin.sum_univ_one]
  simp

private lemma diagonal_one_eq_zero_iff (q : ℝ) :
    Matrix.diagonal ![q] = 0 ↔ q = 0 := by
  constructor
  · intro h
    simpa using congr_fun (congr_fun h 0) 0
  · rintro rfl
    ext i j
    fin_cases i
    fin_cases j
    simp

private lemma normalizedImage_nonconvexKink_zero :
    ((fun Q : Matrix (Fin 1) (Fin 1) ℝ ↦ spectralNonconvexity Q / Q.traceNorm) ''
      (generalizedHessian nonconvexKink 0 \ {0})) = {1} := by
  ext r
  simp only [Set.mem_image, Set.mem_sdiff, generalizedHessian_nonconvexKink_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, ⟨⟨q, hq, rfl⟩, hQ0⟩, rfl⟩
    have hq0 : q ≠ 0 := (diagonal_one_eq_zero_iff q).not.mp hQ0
    have hqneg : q < 0 := lt_of_le_of_ne (hq.2.trans (by norm_num)) hq0
    rw [spectralNonconvexity_diagonal_one, traceNorm_diagonal_one,
      max_eq_left (neg_nonneg.mpr hqneg.le), abs_of_neg hqneg, div_self (neg_ne_zero.mpr hq0)]
  · rintro rfl
    refine ⟨Matrix.diagonal ![(-1 : ℝ)], ⟨⟨-1, by norm_num, rfl⟩, ?_⟩, ?_⟩
    · exact (diagonal_one_eq_zero_iff (-1)).not.mpr (by norm_num)
    · rw [spectralNonconvexity_diagonal_one, traceNorm_diagonal_one]
      norm_num

private lemma nonempty_generalizedHessian_nonconvexKink_zero_sdiff :
    (generalizedHessian nonconvexKink 0 \ {0}).Nonempty := by
  refine ⟨Matrix.diagonal ![(-1 : ℝ)], ?_, ?_⟩
  · rw [generalizedHessian_nonconvexKink_zero]
    exact ⟨-1, by norm_num, rfl⟩
  · exact Set.mem_singleton_iff.not.mpr ((diagonal_one_eq_zero_iff (-1)).not.mpr (by norm_num))

/-- Normalized lower local nonconvexity index of `nonconvexKink` at `0`: `1`. -/
theorem lowerNloc_nonconvexKink_zero : lowerNloc nonconvexKink 0 = 1 := by
  classical
  rw [lowerNloc_def]
  split_ifs with hne
  · rw [normalizedImage_nonconvexKink_zero, csInf_singleton]
  · exact absurd nonempty_generalizedHessian_nonconvexKink_zero_sdiff hne

/-- Normalized upper local nonconvexity index of `nonconvexKink` at `0`: `1`. -/
theorem upperNloc_nonconvexKink_zero : upperNloc nonconvexKink 0 = 1 := by
  classical
  rw [upperNloc_def]
  split_ifs with hne
  · rw [normalizedImage_nonconvexKink_zero, csSup_singleton]
  · exact absurd nonempty_generalizedHessian_nonconvexKink_zero_sdiff hne

/-! ### Example 7.2: Mixed Generalized Curvature -/

/-- Mixed generalized curvature function `h(x) = \frac{1}{2} x_0 |x_0|`. -/
noncomputable def mixedCurvature (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (x 0) * |x 0|

/-- Definitional unfolding of `mixedCurvature`. -/
theorem mixedCurvature_def (x : EuclideanSpace ℝ (Fin 1)) :
    mixedCurvature x = (1 / 2 : ℝ) * (x 0) * |x 0| := rfl

/-- Identification of `mixedCurvature` with `piecewiseQuad 1 (-1)`. -/
theorem mixedCurvature_eq_piecewiseQuad : mixedCurvature = piecewiseQuad 1 (-1) := by
  ext x
  simp only [mixedCurvature_def, piecewiseQuad_def]
  split_ifs with hx
  · rw [abs_of_nonneg hx]; ring
  · rw [abs_of_neg (lt_of_not_ge hx)]; ring

/-- Generalized Hessian set of `mixedCurvature` at `0`: `\{\mathrm{diag}(q) \mid q \in [-1, 1]\}`.
-/
theorem generalizedHessian_mixedCurvature_zero :
    generalizedHessian mixedCurvature 0 =
      (fun q : ℝ ↦ Matrix.diagonal ![q]) '' Set.Icc (-1) 1 := by
  rw [mixedCurvature_eq_piecewiseQuad, generalizedHessian_piecewiseQuad_zero]
  norm_num

/-- Local nonconvexity interval of `mixedCurvature` at `0`: `[0, 1]`. -/
theorem locInterval_mixedCurvature_zero : locInterval mixedCurvature 0 = Set.Icc 0 1 := by
  rw [mixedCurvature_eq_piecewiseQuad,
    locInterval_piecewiseQuad_zero_of_mixed (by norm_num) (by norm_num)]
  norm_num

/-- Lower local nonconvexity index of `mixedCurvature` at `0`: `0`. -/
theorem lowerLoc_mixedCurvature_zero : lowerLoc mixedCurvature 0 = 0 := by
  rw [mixedCurvature_eq_piecewiseQuad, lowerLoc_piecewiseQuad_zero]
  norm_num

/-- Upper local nonconvexity index of `mixedCurvature` at `0`: `1`. -/
theorem upperLoc_mixedCurvature_zero : upperLoc mixedCurvature 0 = 1 := by
  rw [mixedCurvature_eq_piecewiseQuad, upperLoc_piecewiseQuad_zero]
  norm_num

/-- Normalized lower local nonconvexity index of `mixedCurvature` at `0`: `0`. -/
theorem lowerNloc_mixedCurvature_zero : lowerNloc mixedCurvature 0 = 0 := by
  refine le_antisymm ?_ (lowerNloc_nonneg mixedCurvature 0)
  classical
  rw [lowerNloc_def]
  split_ifs with hne
  · refine csInf_le ⟨0, ?_⟩ ⟨Matrix.diagonal ![(1 : ℝ)], ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨Q, _, rfl⟩
      exact div_nonneg (spectralNonconvexity_nonneg Q) (Matrix.traceNorm_nonneg Q)
    · rw [generalizedHessian_mixedCurvature_zero]
      exact ⟨1, by norm_num, rfl⟩
    · exact Set.mem_singleton_iff.not.mpr ((diagonal_one_eq_zero_iff 1).not.mpr (by norm_num))
    · dsimp only
      rw [spectralNonconvexity_diagonal_one, traceNorm_diagonal_one]
      norm_num
  · exact le_rfl

/-- Normalized upper local nonconvexity index of `mixedCurvature` at `0`: `1`. -/
theorem upperNloc_mixedCurvature_zero : upperNloc mixedCurvature 0 = 1 := by
  refine le_antisymm (upperNloc_le_one mixedCurvature 0) ?_
  classical
  rw [upperNloc_def]
  split_ifs with hne
  · refine le_csSup ⟨1, ?_⟩ ⟨Matrix.diagonal ![(-1 : ℝ)], ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨Q, hQ, rfl⟩
      have hpos : 0 < Q.traceNorm :=
        Matrix.traceNorm_pos_iff_ne_zero.mpr (Set.mem_singleton_iff.not.mp hQ.2)
      exact (div_le_one hpos).mpr (spectralNonconvexity_le_traceNorm Q)
    · rw [generalizedHessian_mixedCurvature_zero]
      exact ⟨-1, by norm_num, rfl⟩
    · exact Set.mem_singleton_iff.not.mpr ((diagonal_one_eq_zero_iff (-1)).not.mpr (by norm_num))
    · dsimp only
      rw [spectralNonconvexity_diagonal_one, traceNorm_diagonal_one]
      norm_num
  · exfalso
    apply hne
    refine ⟨Matrix.diagonal ![(-1 : ℝ)], ?_, ?_⟩
    · rw [generalizedHessian_mixedCurvature_zero]
      exact ⟨-1, by norm_num, rfl⟩
    · exact Set.mem_singleton_iff.not.mpr ((diagonal_one_eq_zero_iff (-1)).not.mpr (by norm_num))

end Papers.arxiv_2605_08491
