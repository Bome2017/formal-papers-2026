module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.KernelFamilies
public import Papers.arxiv_2605_27316.TransformFamilies
public import Papers.arxiv_2605_27316.ObjectiveSmoothness
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genuine-Carrier Errata Counterexamples for Missing Hypotheses

This module proves genuine-carrier counterexamples under standard Lean axioms showing why each
repaired assumption in `arXiv:2605.27316v1` is mathematically necessary for the literal theorem
statements:

- `Papers.«arxiv-2605.27316».erratum_asm_p_non_deg`: a smooth `C²`, compactly supported symmetric
  unimodal Fisher-regular density (`bumpDensity`) satisfying Assumptions 4.1–4.2 for which both
  uniform non-degeneracy infima in `\label{asm:p-non-deg}` vanish when strict positivity and
  strict decrease on `(0, ∞)` are omitted.
- `Papers.«arxiv-2605.27316».erratum_thm_existence_general`: a strictly increasing,
  ratio-monotone transformation taking negative values (`y ↦ -exp(-y / θ)`) for which the smoothed
  objective of `\label{thm:existence-general}` is strictly negative everywhere and vanishes at
  `+∞`, admitting no global maximizer when nonnegativity is omitted.
- `Papers.«arxiv-2605.27316».erratum_thm_invariance`: an instance with the standard Gaussian
  kernel and the paper's own Table 2 `softplusTransform` (which is monotone, nonnegative, and
  ratio-monotone on `(0, ∞)`) satisfying all unamended hypotheses of `\label{thm:invariance}` and
  `\label{cor:pgs-epgs-conv}`, yet violating both the exterior gradient-sign condition at `μ = 0`
  and local-maximizer confinement in `cube(x*; δ)` for every `θ ≥ 2` because `softplusTransform`
  lacks unbounded ratio amplification (`IsAmplifyingOn`).

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{asm:p-non-deg}`, `\label{thm:invariance}`,
  `\label{thm:existence-general}`, `\label{cor:pgs-epgs-conv}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology Interval

section FinOneHelpers

/-- Reduces a Lebesgue set integral over `lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r` to an
interval integral on `[-r, r]`. -/
lemma setIntegral_lInfCube_finOne {r : ℝ} (hr : 0 ≤ r) (φ : ℝ → ℝ) :
    ∫ x in lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r, φ (x 0) =
      ∫ t in (-r)..r, φ t := by
  have hind : (lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r).indicator
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ∏ i : Fin 1, (Icc (-r) r).indicator φ (x i) := by
    ext x
    rw [Fin.prod_univ_one]
    by_cases hx : x 0 ∈ Icc (-r) r
    · have hx_cube : x ∈ lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r :=
        mem_lInfCube_iff.mpr fun i ↦ by
          fin_cases i; simp only [PiLp.zero_apply, sub_zero, abs_le]; exact hx
      rw [Set.indicator_of_mem hx_cube, Set.indicator_of_mem hx]
    · have hx_cube : x ∉ lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r := fun hmem ↦
        hx (by simpa [abs_le] using mem_lInfCube_iff.mp hmem 0)
      rw [Set.indicator_of_notMem hx_cube, Set.indicator_of_notMem hx]
  rw [← integral_indicator (measurableSet_lInfCube 0 r), hind, integral_prod_euclideanSpace,
    Fin.prod_univ_one, integral_indicator measurableSet_Icc,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]

/-- Evaluates coordinate `0` of `isoSmoothedGrad` on `lInfCube 0 r` as a 1D interval integral. -/
lemma isoSmoothedGrad_lInfCube_finOne {r : ℝ} (hr : 0 ≤ r) (f1d : ℝ → ℝ) {p : ℝ → ℝ}
    {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ σ : ℝ} (hreg : IsFisherRegularKernel p I K)
    (hf : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ f1d (x 0))
      (lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r))
    (hmono : Monotone (g θ)) (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin 1)) :
    isoSmoothedGrad 1 (lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r)
        (fun x ↦ f1d (x 0)) p g θ σ μ 0 =
      ∫ t in (-r)..r,
        g θ (f1d t) * (σ⁻¹ * p ((t - μ 0) / σ)) *
          (-(σ⁻¹ * kernelScore p ((t - μ 0) / σ))) := by
  have hhr := isFisherRegularKernel_iff.mp hreg
  have hdiff : Differentiable ℝ p := hhr.1.differentiable (by decide)
  have hS : IsCompact (lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r) := isCompact_lInfCube 0 r
  have hψ : Integrable (fun t : ℝ ↦ -((σ⁻¹ ^ 2) * deriv p ((t - μ 0) / σ))) volume :=
    ((integrable_affine_scale (integrable_deriv_of_fisherRegular hreg)
      (μ 0) σ hσ).const_mul (σ⁻¹ ^ 2)).neg
  have hvec_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      prodKernel 1 p μ (fun _ ↦ σ) x • scoreVec 1 p μ (fun _ ↦ σ) x) volume := by
    have hrew : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        prodKernel 1 p μ (fun _ ↦ σ) x • scoreVec 1 p μ (fun _ ↦ σ) x) =
        fun x ↦ (-((σ⁻¹ ^ 2) * deriv p ((x 0 - μ 0) / σ)) *
          ∏ k ∈ Finset.univ.erase (0 : Fin 1),
            ((fun _ : Fin 1 ↦ σ) k)⁻¹ * p ((x k - μ k) / σ)) •
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      funext x
      ext i
      fin_cases i
      change prodKernel 1 p μ (fun _ ↦ σ) x * scoreVec 1 p μ (fun _ ↦ σ) x 0 =
        (-((σ⁻¹ ^ 2) * deriv p ((x 0 - μ 0) / σ)) *
          ∏ k ∈ Finset.univ.erase (0 : Fin 1),
            ((fun _ : Fin 1 ↦ σ) k)⁻¹ * p ((x k - μ k) / σ)) *
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0
      rw [WithLp.ofLp_toLp, mul_one,
        prodKernel_mul_scoreVec_coord hdiff hhr.2.1 μ (fun _ ↦ σ) x 0]
    rw [hrew]
    exact (prod_replace_one hhr.2.2.1 hhr.2.2.2.1 hψ μ (fun _ ↦ hσ) 0).1.smul_const _
  obtain ⟨x₀, _, hx₀⟩ := hS.exists_isMinOn (nonempty_lInfCube 0 hr) hf
  obtain ⟨x₁, _, hx₁⟩ := hS.exists_isMaxOn (nonempty_lInfCube 0 hr) hf
  let M : ℝ := |g θ (f1d (x₀ 0))| + |g θ (f1d (x₁ 0))|
  have hM : ∀ x ∈ lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r, |g θ (f1d (x 0))| ≤ M :=
    fun x hx ↦ abs_le.mpr
      ⟨by linarith [hmono (hx₀ hx), neg_abs_le (g θ (f1d (x₀ 0))), abs_nonneg (g θ (f1d (x₁ 0)))],
       by linarith [hmono (hx₁ hx), le_abs_self (g θ (f1d (x₁ 0))), abs_nonneg (g θ (f1d (x₀ 0)))]⟩
  have hint_vec : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (g θ (f1d (x 0)) * prodKernel 1 p μ (fun _ ↦ σ) x) •
        scoreVec 1 p μ (fun _ ↦ σ) x) (lInfCube 0 r) volume := by
    refine (hvec_int.norm.const_mul M).integrableOn.mono' ?_
      (ae_restrict_of_forall_mem (measurableSet_lInfCube 0 r) fun x hx ↦ ?_)
    · rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (g θ (f1d (x 0)) * prodKernel 1 p μ (fun _ ↦ σ) x) •
            scoreVec 1 p μ (fun _ ↦ σ) x) =
          fun x ↦ g θ (f1d (x 0)) •
            (prodKernel 1 p μ (fun _ ↦ σ) x • scoreVec 1 p μ (fun _ ↦ σ) x) from
        funext fun _ ↦ mul_smul ..]
      exact ((hmono.measurable.comp_aemeasurable
        (hf.aemeasurable (measurableSet_lInfCube 0 r))).aestronglyMeasurable).smul
        hvec_int.aestronglyMeasurable.restrict
    · rw [mul_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  rw [isoSmoothedGrad_def, smoothedGrad_def]
  change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (∫ x in lInfCube 0 r, _) = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm hint_vec]
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (EuclideanSpace.proj (𝕜 := ℝ) 0)
        ((g θ (f1d (x 0)) * prodKernel 1 p μ (fun _ ↦ σ) x) •
          scoreVec 1 p μ (fun _ ↦ σ) x)) =
      fun x ↦ g θ (f1d (x 0)) * (σ⁻¹ * p ((x 0 - μ 0) / σ)) *
        (-(σ⁻¹ * kernelScore p ((x 0 - μ 0) / σ))) := by
    ext x
    simp [EuclideanSpace.proj, smul_eq_mul, prodKernel_def, scoreVec_apply]
  rw [heq]
  exact setIntegral_lInfCube_finOne hr
    (fun t ↦ g θ (f1d t) * (σ⁻¹ * p ((t - μ 0) / σ)) * (-(σ⁻¹ * kernelScore p ((t - μ 0) / σ))))

end FinOneHelpers

/-! ### Erratum 1: Smooth Compactly Supported Density Refuting `asm:p-non-deg` -/

section BumpCounterexample

/-- Compactly supported `C²` symmetric unimodal density `p(z) = (315/256)(1 - z²)⁴ 1_{|z| ≤ 1}`.
-/
noncomputable def bumpDensity (z : ℝ) : ℝ :=
  if |z| ≤ 1 then (315 / 256 : ℝ) * (1 - z ^ 2) ^ 4 else 0

private noncomputable def bumpDeriv (z : ℝ) : ℝ :=
  if |z| ≤ 1 then -(315 / 32 : ℝ) * z * (1 - z ^ 2) ^ 3 else 0

private noncomputable def bumpDeriv2 (z : ℝ) : ℝ :=
  if |z| ≤ 1 then (315 / 32 : ℝ) * (7 * z ^ 2 - 1) * (1 - z ^ 2) ^ 2 else 0

private lemma hasDerivAt_zero_of_bound {φ : ℝ → ℝ} {z C : ℝ} (hφz : φ z = 0)
    (hbd : ∀ y : ℝ, |y - z| ≤ 1 → |φ y| ≤ C * |y - z| ^ 2) :
    HasDerivAt φ 0 z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * |t|) ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hφz, sub_zero, abs_inv]
    have hbd' := hbd (z + t) (by simpa [add_sub_cancel_left] using ht.le)
    rw [add_sub_cancel_left] at hbd'
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · calc |t|⁻¹ * |φ (z + t)| ≤ |t|⁻¹ * (C * |t| ^ 2) :=
            mul_le_mul_of_nonneg_left hbd' (inv_nonneg.mpr (abs_nonneg _))
        _ = C * |t| := by field_simp [abs_ne_zero.mpr ht0]
  · have ht : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ C * |t|).tendsto 0
    exact ht.mono_left nhdsWithin_le_nhds

private lemma bumpDensity_hasDerivAt (z : ℝ) :
    HasDerivAt bumpDensity (bumpDeriv z) z := by
  by_cases hlt : |z| < 1
  · have hev : bumpDensity =ᶠ[𝓝 z] fun t : ℝ ↦ (315 / 256 : ℝ) * (1 - t ^ 2) ^ 4 := by
      filter_upwards [(continuous_abs.tendsto z).eventually (Iio_mem_nhds hlt)] with t ht
      simp [bumpDensity, ht.le]
    have hd : HasDerivAt (fun t : ℝ ↦ (315 / 256 : ℝ) * (1 - t ^ 2) ^ 4)
        (-(315 / 32 : ℝ) * z * (1 - z ^ 2) ^ 3) z := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z :=
        ((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
      exact ((h1.pow 4).const_mul (315 / 256 : ℝ)).congr_deriv (by dsimp; ring)
    simpa [bumpDeriv, hlt.le] using hd.congr_of_eventuallyEq hev
  · by_cases hgt : 1 < |z|
    · have hev : bumpDensity =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_abs.tendsto z).eventually (Ioi_mem_nhds hgt)] with t ht
        simp [bumpDensity, not_le_of_gt ht]
      simpa [bumpDeriv, not_le_of_gt hgt] using
        (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
    · have hz1 : |z| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hd0 : bumpDeriv z = 0 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hz1 with rfl | rfl <;>
          simp [bumpDeriv]
      have hfz : bumpDensity z = 0 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hz1 with rfl | rfl <;>
          simp [bumpDensity]
      rw [hd0]
      refine hasDerivAt_zero_of_bound (C := 20) hfz fun y hy ↦ ?_
      by_cases hy1 : |y| ≤ 1
      · simp only [bumpDensity, hy1, ↓reduceIte, abs_mul, abs_pow,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 315 / 256)]
        have h1y : |1 - y ^ 2| ≤ 2 * |y - z| := by
          have hsub : abs (1 - |y|) ≤ |y - z| := by
            rw [← hz1, abs_sub_comm]; exact abs_abs_sub_abs_le y z
          have hsq : |1 - y ^ 2| = abs (1 - |y|) * (1 + |y|) := by
            rw [show 1 - y ^ 2 = (1 - |y|) * (1 + |y|) by rw [← sq_abs y]; ring,
              abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|)]
          rw [hsq]
          calc abs (1 - |y|) * (1 + |y|) ≤ |y - z| * 2 :=
                mul_le_mul hsub (by linarith [hy1]) (by positivity) (abs_nonneg _)
            _ = 2 * |y - z| := by ring
        calc (315 / 256 : ℝ) * |1 - y ^ 2| ^ 4
            ≤ (315 / 256 : ℝ) * (2 * |y - z|) ^ 4 := by gcongr
          _ = (315 / 16 : ℝ) * |y - z| ^ 2 * |y - z| ^ 2 := by ring
          _ ≤ 20 * |y - z| ^ 2 * 1 := by
              have hsq1 : |y - z| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (y - z)]
              have h315 : (315 / 16 : ℝ) ≤ 20 := by norm_num
              gcongr
          _ = 20 * |y - z| ^ 2 := by ring
      · have h0 : bumpDensity y = 0 := by simp [bumpDensity, hy1]
        rw [h0, abs_zero]
        positivity

private lemma bumpDeriv_hasDerivAt (z : ℝ) :
    HasDerivAt bumpDeriv (bumpDeriv2 z) z := by
  by_cases hlt : |z| < 1
  · have hev : bumpDeriv =ᶠ[𝓝 z] fun t : ℝ ↦ -(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3 := by
      filter_upwards [(continuous_abs.tendsto z).eventually (Iio_mem_nhds hlt)] with t ht
      simp [bumpDeriv, ht.le]
    have hd : HasDerivAt (fun t : ℝ ↦ -(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3)
        ((315 / 32 : ℝ) * (7 * z ^ 2 - 1) * (1 - z ^ 2) ^ 2) z := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z :=
        ((hasDerivAt_pow 2 z).const_sub 1).congr_deriv (by ring)
      have hm := (hasDerivAt_id' z).fun_mul (h1.pow 3)
      rw [show (fun t : ℝ ↦ -(315 / 32 : ℝ) * t * (1 - t ^ 2) ^ 3) =
          fun t ↦ -(315 / 32 : ℝ) * (t * (1 - t ^ 2) ^ 3) from funext fun _ ↦ by ring]
      exact (hm.const_mul (-(315 / 32 : ℝ))).congr_deriv (by dsimp; ring)
    simpa [bumpDeriv2, hlt.le] using hd.congr_of_eventuallyEq hev
  · by_cases hgt : 1 < |z|
    · have hev : bumpDeriv =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_abs.tendsto z).eventually (Ioi_mem_nhds hgt)] with t ht
        simp [bumpDeriv, not_le_of_gt ht]
      simpa [bumpDeriv2, not_le_of_gt hgt] using
        (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
    · have hz1 : |z| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hd0 : bumpDeriv2 z = 0 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hz1 with rfl | rfl <;>
          simp [bumpDeriv2]
      have hfz : bumpDeriv z = 0 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hz1 with rfl | rfl <;>
          simp [bumpDeriv]
      rw [hd0]
      refine hasDerivAt_zero_of_bound (C := 80) hfz fun y hy ↦ ?_
      by_cases hy1 : |y| ≤ 1
      · simp only [bumpDeriv, hy1, ↓reduceIte, abs_mul, abs_neg, abs_pow,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 315 / 32)]
        have h1y : |1 - y ^ 2| ≤ 2 * |y - z| := by
          have hsub : abs (1 - |y|) ≤ |y - z| := by
            rw [← hz1, abs_sub_comm]; exact abs_abs_sub_abs_le y z
          have hsq : |1 - y ^ 2| = abs (1 - |y|) * (1 + |y|) := by
            rw [show 1 - y ^ 2 = (1 - |y|) * (1 + |y|) by rw [← sq_abs y]; ring,
              abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|)]
          rw [hsq]
          calc abs (1 - |y|) * (1 + |y|) ≤ |y - z| * 2 :=
                mul_le_mul hsub (by linarith [hy1]) (by positivity) (abs_nonneg _)
            _ = 2 * |y - z| := by ring
        calc (315 / 32 : ℝ) * |y| * |1 - y ^ 2| ^ 3
            ≤ (315 / 32 : ℝ) * 1 * (2 * |y - z|) ^ 3 := by gcongr
          _ = (315 / 4 : ℝ) * |y - z| * |y - z| ^ 2 := by ring
          _ ≤ 80 * 1 * |y - z| ^ 2 := by
              have h315 : (315 / 4 : ℝ) ≤ 80 := by norm_num
              gcongr
          _ = 80 * |y - z| ^ 2 := by ring
      · have h0 : bumpDeriv y = 0 := by simp [bumpDeriv, hy1]
        rw [h0, abs_zero]
        positivity

private lemma bumpDeriv2_eq_max (z : ℝ) :
    bumpDeriv2 z = (315 / 32 : ℝ) * (7 * z ^ 2 - 1) * (max 0 (1 - z ^ 2)) ^ 2 := by
  unfold bumpDeriv2
  split_ifs with hz
  · have h1 : 0 ≤ 1 - z ^ 2 := sub_nonneg.mpr (by rw [← sq_abs z]; nlinarith [abs_nonneg z])
    rw [max_eq_right h1]
  · have h1 : 1 - z ^ 2 ≤ 0 := sub_nonpos.mpr (by rw [← sq_abs z]; nlinarith [not_le.mp hz])
    rw [max_eq_left h1]; ring

/-- Counterexample to `\label{asm:p-non-deg}` (`main.tex:528-536`): `bumpDensity` satisfies
Assumptions 4.1–4.2 (`IsFisherRegularKernel` and `IsSymmUnimodalKernel`), yet for `c = 3, r = 1,
δ = 1` (`|c| > r + δ`), both non-degeneracy infima in `\label{asm:p-non-deg}` fail because `F(x+δ)
- F(x-δ) = 0` and `|p(x+δ) - p(x-δ)| = 0` at `x = 3`. -/
theorem erratum_asm_p_non_deg :
    (∃ I K : ℝ, IsFisherRegularKernel bumpDensity I K ∧ IsSymmUnimodalKernel bumpDensity) ∧
      let c : ℝ := 3
      let r : ℝ := 1
      let δ : ℝ := 1
      (|c| > r + δ) ∧
        (¬ ∃ C > 0, ∀ x : ℝ, |x - c| ≤ r → C ≤ kernelCDF bumpDensity (x + δ) -
          kernelCDF bumpDensity (x - δ)) ∧
        (¬ ∃ c₀ > 0, ∀ x : ℝ, |x - c| ≤ r → c₀ ≤ |bumpDensity (x + δ) - bumpDensity (x - δ)|) := by
  have hcont2 : Continuous bumpDeriv2 := by
    rw [show bumpDeriv2 = fun z ↦ (315 / 32 : ℝ) * (7 * z ^ 2 - 1) * (max 0 (1 - z ^ 2)) ^ 2 from
      funext bumpDeriv2_eq_max]
    fun_prop
  have hC2 : ContDiff ℝ 2 bumpDensity :=
    contDiff_two_of_hasDerivAt bumpDensity_hasDerivAt bumpDeriv_hasDerivAt hcont2
  have hnn : ∀ z : ℝ, 0 ≤ bumpDensity z := fun z ↦ by
    unfold bumpDensity; split_ifs <;> positivity
  have hsupp_bd : ∀ {φ : ℝ → ℝ}, (∀ z, 1 < |z| → φ z = 0) → Continuous φ →
      Integrable φ volume := fun {φ} h0 hc ↦ by
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -1) (b := 1)) fun z hz ↦ ?_)
    by_contra hmem
    have hgt : 1 < |z| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with h | h
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl (by linarith))
    exact hz (h0 z hgt)
  have hint_p : Integrable bumpDensity volume :=
    hsupp_bd (fun z hz ↦ by simp [bumpDensity, not_le_of_gt hz])
      (hC2.continuous)
  have hmass : ∫ z : ℝ, bumpDensity z = 1 := by
    have hcompl : ∀ z ∉ Icc (-1 : ℝ) 1, bumpDensity z = 0 := fun z hz ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      have hgt : 1 < |z| := by
        rcases hz with h | h
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl (by linarith))
      simp [bumpDensity, not_le_of_gt hgt]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcongr : EqOn bumpDensity (fun t : ℝ ↦ (315 / 256 : ℝ) * (1 - t ^ 2) ^ 4)
        ([[(-1 : ℝ), 1]]) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [bumpDensity, abs_le.mpr ht]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t ↦
      (315 / 256 : ℝ) * (t - 4 / 3 * t ^ 3 + 6 / 5 * t ^ 5 - 4 / 7 * t ^ 7 + 1 / 9 * t ^ 9)
    have hF : ∀ t ∈ [[(-1 : ℝ), 1]], HasDerivAt F ((315 / 256 : ℝ) * (1 - t ^ 2) ^ 4) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦
            x - 4 / 3 * x ^ 3 + 6 / 5 * x ^ 5 - 4 / 7 * x ^ 7 + 1 / 9 * x ^ 9)
            (1 - 4 * t ^ 2 + 6 * t ^ 4 - 4 * t ^ 6 + t ^ 8) t := by
          have hd1 := hasDerivAt_id' t
          have hd3 := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
          have hd5 := (hasDerivAt_pow 5 t).const_mul (6 / 5 : ℝ)
          have hd7 := (hasDerivAt_pow 7 t).const_mul (4 / 7 : ℝ)
          have hd9 := (hasDerivAt_pow 9 t).const_mul (1 / 9 : ℝ)
          exact ((((hd1.fun_sub hd3).fun_add hd5).fun_sub hd7).fun_add hd9).congr_deriv
            (by dsimp; ring)
        exact (h1.const_mul (315 / 256 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ ↦ (315 / 256 : ℝ) * (1 - x ^ 2) ^ 4).intervalIntegrable
        (-1) 1)]
    dsimp [F]; norm_num
  have hscore_eq : (fun z : ℝ ↦ (deriv bumpDensity z) ^ 2 / bumpDensity z) =
      fun z : ℝ ↦ (315 / 4 : ℝ) * z ^ 2 * (max 0 (1 - z ^ 2)) ^ 2 := by
    ext z
    rw [(bumpDensity_hasDerivAt z).deriv]
    by_cases hlt : |z| < 1
    · have h1z : 0 < 1 - z ^ 2 := sub_pos.mpr (by rw [← sq_abs z]; nlinarith [abs_nonneg z])
      simp only [bumpDeriv, bumpDensity, hlt.le, ↓reduceIte, max_eq_right h1z.le]
      field_simp [h1z.ne']; ring
    · have hge : 1 ≤ |z| := not_lt.mp hlt
      have h1z : 1 - z ^ 2 ≤ 0 := sub_nonpos.mpr (by rw [← sq_abs z]; nlinarith [hge])
      rw [max_eq_left h1z, zero_pow two_ne_zero, mul_zero]
      rcases eq_or_lt_of_le hge with hz1 | hzgt
      · rcases abs_eq zero_le_one |>.mp hz1.symm with rfl | rfl <;>
          simp [bumpDeriv, bumpDensity]
      · simp [bumpDeriv, bumpDensity, not_le_of_gt hzgt]
  have hint_score : Integrable (fun z : ℝ ↦ (deriv bumpDensity z) ^ 2 / bumpDensity z) volume := by
    rw [hscore_eq]
    refine hsupp_bd (fun z hz ↦ ?_) (by fun_prop)
    have h1z : 1 - z ^ 2 ≤ 0 := sub_nonpos.mpr (by rw [← sq_abs z]; nlinarith [hz])
    rw [max_eq_left h1z, zero_pow two_ne_zero, mul_zero]
  have hint_curv : Integrable (fun z : ℝ ↦ |iteratedDeriv 2 bumpDensity z|) volume := by
    have heq : (fun z : ℝ ↦ |iteratedDeriv 2 bumpDensity z|) = fun z ↦ |bumpDeriv2 z| :=
      funext fun z ↦ by rw [iteratedDeriv_two_eq bumpDensity_hasDerivAt bumpDeriv_hasDerivAt]
    rw [heq]
    exact hsupp_bd (fun z hz ↦ by simp [bumpDeriv2, not_le_of_gt hz]) (continuous_abs.comp hcont2)
  have hsym : IsSymmUnimodalKernel bumpDensity := isSymmUnimodalKernel_iff.mpr
    ⟨fun z ↦ by simp [bumpDensity],
     fun z hz ↦ by
        rw [(bumpDensity_hasDerivAt z).deriv]
        unfold bumpDeriv
        split_ifs with h
        · rw [abs_of_pos hz] at h
          have h1 : 0 ≤ (1 - z ^ 2) ^ 3 := pow_nonneg (by nlinarith [hz, h]) 3
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz]) h1
        · exact le_rfl,
     tendsto_nhds_of_eventually_eq (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
        simp [bumpDensity, not_le_of_gt (lt_abs.mpr (Or.inl hz))])⟩
  refine ⟨⟨∫ z, (deriv bumpDensity z) ^ 2 / bumpDensity z,
      ∫ z, |iteratedDeriv 2 bumpDensity z|, ?_, hsym⟩, ?_⟩
  · exact isFisherRegularKernel_iff.mpr
      ⟨hC2, hnn, hint_p, hmass, integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (hnn _),
       hint_score, rfl, integral_nonneg fun _ ↦ abs_nonneg _, hint_curv, rfl⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · rintro ⟨C, hC, hbound⟩
      have h3 := hbound 3 (by norm_num)
      have hcdf : kernelCDF bumpDensity (3 + 1) - kernelCDF bumpDensity (3 - 1) = 0 := by
        rw [kernelCDF_sub_kernelCDF hint_p (by norm_num)]
        have hzero : EqOn bumpDensity (fun _ ↦ (0 : ℝ)) ([[(3 - 1 : ℝ), 3 + 1]]) := fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hgt : 1 < |t| := lt_abs.mpr (Or.inl (by linarith [ht.1]))
          simp [bumpDensity, not_le_of_gt hgt]
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      linarith
    · rintro ⟨c₀, hc₀, hbound⟩
      have h3 := hbound 3 (by norm_num)
      have h4 : bumpDensity (3 + 1) = 0 := by
        simp [bumpDensity, (by norm_num : ¬ |(3 + 1 : ℝ)| ≤ 1)]
      have h2 : bumpDensity (3 - 1) = 0 := by
        simp [bumpDensity, (by norm_num : ¬ |(3 - 1 : ℝ)| ≤ 1)]
      rw [h4, h2, sub_self, abs_zero] at h3
      linarith

end BumpCounterexample

/-! ### Erratum 2: Nonnegativity Requirement in `thm:existence-general` -/

section ExistenceCounterexample

/-- Counterexample to `\label{thm:existence-general}` (`main.tex:643-648`) when transform
nonnegativity (`IsNonnegTransform g`) is omitted: `g(θ, y) = -exp(-y / θ)` is strictly
increasing and ratio-monotone on `(0, ∞)` (since `g(θ, a)/g(θ, b) = exp((b - a)/θ)` strictly
increases in `θ > 0` for `a > b`), yet `isoSmoothedObj` is strictly negative everywhere while
approaching `0` at `+∞`, admitting no global maximizer. -/
theorem erratum_thm_existence_general :
    let d : ℕ := 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := lInfCube 0 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := fun θ y ↦ -Real.exp (-y / θ)
    IsCompact S ∧ ContinuousOn f S ∧ IsUniqueGlobalMaxOn S f xStar ∧
      IsFisherRegularKernel p 1 gaussianK ∧ IsSymmUnimodalKernel p ∧
      IsStrictPosDecreasingKernel p ∧ IsMonotoneTransform g ∧ IsRatioMonotoneTransform g ∧
      (∀ μ₀ : EuclideanSpace ℝ (Fin 1), ∃ μ₁ : EuclideanSpace ℝ (Fin 1),
        isoSmoothedObj d S f p g 1 1 μ₀ < isoSmoothedObj d S f p g 1 1 μ₁) := by
  intro d S xStar f p g
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hmono : IsMonotoneTransform g := by
    rw [isMonotoneTransform_iff]; intro θ hθ y₁ y₂ hlt
    dsimp [g]; exact neg_lt_neg (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hθ))
  have hratio : IsRatioMonotoneTransform g := by
    rw [isRatioMonotoneTransform_iff, isRatioMonotoneOn_iff]
    intro a _ b _ hba θ₁ hθ₁ θ₂ hθ₂ hlt
    simp only [g, neg_div_neg_eq, ← Real.exp_sub]
    have hdiv : (-a / θ₁ - -b / θ₁) < (-a / θ₂ - -b / θ₂) := by
      have hid : ∀ θ : ℝ, -a / θ - -b / θ = -((a - b) / θ) := fun θ ↦ by ring
      rw [hid, hid, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left (sub_pos.mpr hba) hθ₁.out hlt
    exact Real.exp_lt_exp.mpr hdiv
  refine ⟨isCompact_lInfCube 0 1, hf_cont.continuousOn, ?_, isFisherRegularKernel_gaussian,
    isSymmUnimodalKernel_gaussian, isStrictPosDecreasingKernel_gaussian, hmono, hratio, ?_⟩
  · refine isUniqueGlobalMaxOn_iff.mpr ⟨mem_lInfCube_self 0 zero_le_one, fun x _ hne ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    dsimp [f, xStar]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hx0)
  · intro μ₀
    have heq_obj : ∀ μ : EuclideanSpace ℝ (Fin 1),
        isoSmoothedObj d S f p g 1 1 μ =
          ∫ t in (-1 : ℝ)..1, -Real.exp (t ^ 2) * p (t - μ 0) := fun μ ↦ by
      rw [isoSmoothedObj_def, smoothedObj_def]
      have hrewrite : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          g 1 (f x) * prodKernel 1 p μ (fun _ ↦ 1) x) =
          fun x ↦ -Real.exp ((x 0) ^ 2) * p (x 0 - μ 0) := by
        ext x
        simp [g, f, prodKernel_def]
      dsimp only [S]
      rw [hrewrite]
      exact setIntegral_lInfCube_finOne zero_le_one (fun t : ℝ ↦ -Real.exp (t ^ 2) * p (t - μ 0))
    have hneg : isoSmoothedObj d S f p g 1 1 μ₀ < 0 := by
      rw [heq_obj μ₀]
      have hcont_pos : ContinuousOn
          (fun t : ℝ ↦ Real.exp (t ^ 2) * p (t - μ₀ 0)) (Icc (-1) 1) :=
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t - μ₀ 0) ^ 2 / 2))).congr
          (fun t ↦ by simp [p, gaussianPDFReal_def])).continuousOn
      have hpos_neg : 0 < ∫ t in (-1 : ℝ)..1, Real.exp (t ^ 2) * p (t - μ₀ 0) := by
        refine intervalIntegral.integral_pos (by norm_num) hcont_pos
          (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg 0 1 _))
          ⟨0, by norm_num, ?_⟩
        have hp0 := gaussianPDFReal_pos 0 1 (0 - μ₀ 0) one_ne_zero
        simpa [p] using hp0
      have heq_neg : (∫ t in (-1 : ℝ)..1, -Real.exp (t ^ 2) * p (t - μ₀ 0)) =
          -(∫ t in (-1 : ℝ)..1, Real.exp (t ^ 2) * p (t - μ₀ 0)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ by ring
      linarith
    have htend_tail : Tendsto (fun R : ℝ ↦ p (1 - R)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun R : ℝ ↦ R - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_id
      have h2 : Tendsto (fun R : ℝ ↦ -(R - 1) ^ 2 / 2) atTop atBot := by
        have hsq := (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp
          hsub)).atBot_div_const (by norm_num : (0 : ℝ) < 2)
        exact hsq.congr fun _ ↦ by dsimp
      have hp_eq : (fun R : ℝ ↦ p (1 - R)) =
          fun R ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(R - 1) ^ 2 / 2) := by
        ext R; simp only [p, gaussianPDFReal_def, NNReal.coe_one, mul_one]
        congr 2
        ring
      rw [hp_eq]
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    obtain ⟨R, hR⟩ := ((htend_tail.const_mul (2 * Real.exp 1)).eventually
      (Iio_mem_nhds (by simpa using neg_pos.mpr hneg :
        2 * Real.exp 1 * 0 < -isoSmoothedObj d S f p g 1 1 μ₀))).and
      (eventually_ge_atTop (1 : ℝ)) |>.exists
    let μ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ R
    refine ⟨μ₁, ?_⟩
    rw [heq_obj μ₁]
    have hlow : -(2 * Real.exp 1 * p (1 - R)) ≤
        ∫ t in (-1 : ℝ)..1, -Real.exp (t ^ 2) * p (t - μ₁ 0) := by
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ -Real.exp (t ^ 2) * p (t - μ₁ 0)) volume (-1) 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ -Real.exp (t ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t - μ₁ 0) ^ 2 / 2))).congr
          (fun t ↦ by simp [p, gaussianPDFReal_def]) |>.intervalIntegrable _ _
      calc -(2 * Real.exp 1 * p (1 - R))
          = ∫ _t in (-1 : ℝ)..1, -(Real.exp 1 * p (1 - R)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in (-1 : ℝ)..1, -Real.exp (t ^ 2) * p (t - μ₁ 0) := by
            refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint1
              fun t ht ↦ ?_
            have hle_exp : Real.exp (t ^ 2) ≤ Real.exp 1 :=
              Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
            have hle_p : p (t - μ₁ 0) ≤ p (1 - R) := by
              dsimp only [p]
              rw [show t - μ₁ 0 = -(R - t) from by dsimp [μ₁]; ring,
                (isSymmUnimodalKernel_iff.mp isSymmUnimodalKernel_gaussian).1,
                show (1 : ℝ) - R = -(R - 1) from by ring,
                (isSymmUnimodalKernel_iff.mp isSymmUnimodalKernel_gaussian).1]
              exact (isStrictPosDecreasingKernel_iff.mp
                isStrictPosDecreasingKernel_gaussian).2.antitoneOn
                (show 0 ≤ R - 1 by linarith [hR.2]) (show 0 ≤ R - t by linarith [hR.2, ht.2])
                (by linarith [ht.2])
            have hprod := mul_le_mul hle_exp hle_p
              (gaussianPDFReal_nonneg 0 1 _) (Real.exp_pos 1).le
            linarith
    linarith [hR.1]

end ExistenceCounterexample

/-! ### Erratum 3: Unbounded Ratio Amplification Requirement in `thm:invariance` -/

section InvarianceCounterexample

private def invCeFun1d (t : ℝ) : ℝ :=
  1 + min 1 (max 0 (1 - t)) + 2 * max 0 (1 - |t - 8|)

private lemma invCeFun1d_eq_two_of_le_zero {t : ℝ} (ht : t ≤ 0) : invCeFun1d t = 2 := by
  unfold invCeFun1d
  rw [max_eq_right (by linarith : 0 ≤ 1 - t), min_eq_left (by linarith : 1 ≤ 1 - t)]
  have h8 : 1 - |t - 8| ≤ 0 := by rw [abs_of_nonpos (by linarith)]; linarith
  rw [max_eq_left h8]; ring

private lemma invCeFun1d_le_two_of_le_seven {t : ℝ} (ht : t ≤ 7) : invCeFun1d t ≤ 2 := by
  unfold invCeFun1d
  have h1 : min 1 (max 0 (1 - t)) ≤ 1 := min_le_left _ _
  have h8 : 1 - |t - 8| ≤ 0 := by rw [abs_of_nonpos (by linarith)]; linarith
  rw [max_eq_left h8]; linarith

private lemma invCeFun1d_le_three (t : ℝ) : invCeFun1d t ≤ 3 := by
  by_cases ht : t ≤ 7
  · exact (invCeFun1d_le_two_of_le_seven ht).trans (by norm_num)
  · have h1 : 1 - t ≤ 0 := by linarith
    have h2 : max 0 (1 - |t - 8|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (t - 8)])
    unfold invCeFun1d
    rw [max_eq_left h1, min_eq_right zero_le_one]
    linarith

private lemma invCeFun1d_eq_one_of_one_le_le_seven {t : ℝ} (ht1 : 1 ≤ t) (ht7 : t ≤ 7) :
    invCeFun1d t = 1 := by
  unfold invCeFun1d
  rw [max_eq_left (by linarith : 1 - t ≤ 0), min_eq_right zero_le_one]
  have h8 : 1 - |t - 8| ≤ 0 := by rw [abs_of_nonpos (by linarith)]; linarith
  rw [max_eq_left h8]; ring

/-- Counterexample to `\label{thm:invariance}` (`main.tex:631-634`) and localization in
`\label{cor:pgs-epgs-conv}` (`main.tex:697-702`) when unbounded ratio amplification
`IsAmplifyingOn g (Ioi 0)` is omitted: the paper's own Table 2 transform `softplusTransform`
satisfies monotonicity, nonnegativity, and ratio-monotonicity on `(0, ∞)` alongside the standard
Gaussian kernel, yet for EVERY `θ ≥ 2`:
1. `isoSmoothedGrad ... 0 0 < 0` at `μ = 0 < x* - δ = 7`, refuting the exterior sign condition of
   `thm:invariance`, and
2. `isoSmoothedObj` attains a local maximizer `μ₀ ∈ (-8, 0)` with `|μ₀ 0| < 9` and
   `isoSmoothedGrad ... μ₀ = 0` strictly outside `lInfCube x* δ`, refuting stationary-point /
   local-maximizer confinement. -/
theorem erratum_thm_invariance :
    let d : ℕ := 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := lInfCube 0 10
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 8
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ 1 + min 1 (max 0 (1 - x 0)) + 2 * max 0 (1 - |x 0 - 8|)
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := softplusTransform
    let σ : ℝ := 1
    let δ : ℝ := 1
    let M : ℝ := 9
    IsCompact S ∧ ContinuousOn f S ∧ IsUniqueGlobalMaxOn S f xStar ∧ 0 < f xStar ∧
      IsFisherRegularKernel p 1 gaussianK ∧ IsSymmUnimodalKernel p ∧
      IsStrictPosDecreasingKernel p ∧ IsMonotoneTransform g ∧ IsNonnegTransform g ∧
      IsRatioMonotoneTransform g ∧ lInfCube xStar δ ⊆ S ∧
      ∀ θ : ℝ, 2 ≤ θ →
        (∃ μ : EuclideanSpace ℝ (Fin 1), (∀ k : Fin 1, |μ k| < M) ∧ μ 0 < xStar 0 - δ ∧
          isoSmoothedGrad d S f p g θ σ μ 0 < 0) ∧
        (∃ μ₀ : EuclideanSpace ℝ (Fin 1), (∀ k : Fin 1, |μ₀ k| < M) ∧
          IsLocalMax (isoSmoothedObj d S f p g θ σ) μ₀ ∧
          isoSmoothedGrad d S f p g θ σ μ₀ = 0 ∧ μ₀ ∉ lInfCube xStar δ) := by
  intro d S xStar f p g σ δ M
  have hinv_cont : Continuous invCeFun1d := by unfold invCeFun1d; fun_prop
  have hf_eq : f = fun x ↦ invCeFun1d (x 0) := rfl
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact hinv_cont.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hmax : IsUniqueGlobalMaxOn S f xStar := by
    refine isUniqueGlobalMaxOn_iff.mpr
      ⟨mem_lInfCube_iff.mpr fun i ↦ by fin_cases i; norm_num [xStar], fun x _ hne ↦ ?_⟩
    have hx8 : x 0 ≠ 8 := fun h ↦ hne (by ext i; fin_cases i; simpa [xStar] using h)
    dsimp [f, xStar]
    have hx_abs : 0 < |x 0 - 8| := abs_pos.mpr (sub_ne_zero.mpr hx8)
    have hx_1 : min 1 (max 0 (1 - x 0)) ≤ 1 := min_le_left _ _
    have hx_8 : max 0 (1 - |x 0 - 8|) < 1 := by
      rcases le_or_gt (1 - |x 0 - 8|) 0 with h | h
      · rw [max_eq_left h]; exact zero_lt_one
      · rw [max_eq_right h.le]; linarith
    have h_at_8 : (1 : ℝ) + min 1 (max 0 (1 - 8)) + 2 * max 0 (1 - |(8 : ℝ) - 8|) = 3 := by
      norm_num
    rw [h_at_8]
    by_cases hlt : |x 0 - 8| < 1
    · have h1x : 1 - x 0 ≤ 0 := by linarith [(abs_sub_lt_iff.mp hlt).2]
      rw [max_eq_left h1x, min_eq_right zero_le_one]
      linarith
    · rw [max_eq_left (by linarith [not_lt.mp hlt] : 1 - |x 0 - 8| ≤ 0)]
      linarith
  have hfx_pos : 0 < f xStar := by dsimp [f, xStar]; norm_num
  have hcube : lInfCube xStar δ ⊆ S := fun x hx ↦ mem_lInfCube_iff.mpr fun i ↦ by
    have hi := mem_lInfCube_iff.mp hx i
    fin_cases i
    simp only [xStar, PiLp.zero_apply, sub_zero, δ] at hi ⊢
    rw [abs_le] at hi ⊢
    constructor <;> linarith
  refine ⟨isCompact_lInfCube 0 10, hf_cont.continuousOn, hmax, hfx_pos,
    isFisherRegularKernel_gaussian, isSymmUnimodalKernel_gaussian,
    isStrictPosDecreasingKernel_gaussian, isMonotoneTransform_softplusTransform,
    isNonnegTransform_softplusTransform, isRatioMonotoneTransform_softplusTransform, hcube, ?_⟩
  intro θ hθ
  have hθ_pos : 0 < θ := by linarith
  have hmono_θ : Monotone (g θ) :=
    ((isMonotoneTransform_iff.mp isMonotoneTransform_softplusTransform) θ hθ_pos).monotone
  have hsoft_cont : Continuous (g θ) := by
    rw [show g θ = fun y : ℝ ↦ Real.log (1 + Real.exp (θ * y)) from
      funext (softplusTransform_apply θ)]
    exact (by fun_prop : Continuous fun y : ℝ ↦ 1 + Real.exp (θ * y)).log
      fun y ↦ by positivity
  have hp_std : ∀ z : ℝ, p z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := fun z ↦ by
    simp [p, gaussianPDFReal_def]
  have hp_cont : Continuous p := by
    rw [show p = fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) from
      funext hp_std]
    fun_prop
  have hgrad_1d : ∀ μ : EuclideanSpace ℝ (Fin 1),
      isoSmoothedGrad d S f p g θ σ μ 0 =
        ∫ t in (-10 : ℝ)..10, g θ (invCeFun1d t) * p (t - μ 0) * (t - μ 0) := fun μ ↦ by
    dsimp only [d, S, f, g, σ]
    change isoSmoothedGrad 1 (lInfCube 0 10) (fun x ↦ invCeFun1d (x 0)) p softplusTransform
      θ 1 μ 0 = _
    rw [isoSmoothedGrad_lInfCube_finOne (by norm_num) invCeFun1d isFisherRegularKernel_gaussian
      hf_cont.continuousOn hmono_θ zero_lt_one μ]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hscore : kernelScore (gaussianPDFReal 0 1) ((t - μ 0) / 1) = -((t - μ 0) / 1) := by
      rw [kernelScore_def, div_one]
      have hgauss : gaussianPDFReal 0 1 =
          fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) :=
        funext fun z ↦ by simp [gaussianPDFReal_def]
      have hpow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-(t - μ 0)) (t - μ 0) :=
        (((hasDerivAt_pow 2 (t - μ 0)).fun_neg).div_const 2).congr_deriv (by ring)
      have hd : HasDerivAt (gaussianPDFReal 0 1)
          (-(t - μ 0) * gaussianPDFReal 0 1 (t - μ 0)) (t - μ 0) := by
        rw [hgauss]
        exact (hpow.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
      rw [hd.deriv]
      field_simp [(gaussianPDFReal_pos 0 1 (t - μ 0) one_ne_zero).ne']
    rw [hscore]
    simp only [inv_one, one_mul, div_one, neg_neg]
    rfl
  have hcont_g : ∀ μ : EuclideanSpace ℝ (Fin 1),
      Continuous fun t : ℝ ↦ g θ (invCeFun1d t) * p (t - μ 0) * (t - μ 0) := fun μ ↦
    ((hsoft_cont.comp hinv_cont).mul
      (hp_cont.comp (continuous_id.sub continuous_const))).mul
      (continuous_id.sub continuous_const)
  have hint_g : ∀ (μ : EuclideanSpace ℝ (Fin 1)) (a b : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ g θ (invCeFun1d t) * p (t - μ 0) * (t - μ 0)) volume a b :=
    fun μ a b ↦ (hcont_g μ).intervalIntegrable a b
  have hneg0 : isoSmoothedGrad d S f p g θ σ 0 0 < 0 := by
    rw [hgrad_1d 0]
    simp only [PiLp.zero_apply, sub_zero]
    let φ : ℝ → ℝ := fun t ↦ g θ (invCeFun1d t) * p t * t
    have hsplit1 : (∫ t in (-10 : ℝ)..10, φ t) =
        (∫ t in (-10 : ℝ)..(-7), φ t) + (∫ t in (-7 : ℝ)..7, φ t) +
          (∫ t in (7 : ℝ)..10, φ t) := by
      have hi1 : IntervalIntegrable φ volume (-10) (-7) := by
        simpa [φ] using hint_g 0 (-10) (-7)
      have hi2 : IntervalIntegrable φ volume (-7) 7 := by
        simpa [φ] using hint_g 0 (-7) 7
      have hi3 : IntervalIntegrable φ volume 7 10 := by
        simpa [φ] using hint_g 0 7 10
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft : ∫ t in (-10 : ℝ)..(-7), φ t ≤ 0 := by
      have hi1 : IntervalIntegrable φ volume (-10) (-7) := by
        simpa [φ] using hint_g 0 (-10) (-7)
      calc ∫ t in (-10 : ℝ)..(-7), φ t
          ≤ ∫ _t in (-10 : ℝ)..(-7), (0 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) hi1 intervalIntegrable_const
              fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (softplusTransform_pos θ _).le (gaussianPDFReal_nonneg 0 1 t))
                (by linarith [ht.2])
        _ = 0 := intervalIntegral.integral_zero
    have hmid_pair : ∫ t in (-7 : ℝ)..7, φ t =
        ∫ u in (0 : ℝ)..7, (g θ (invCeFun1d u) - g θ 2) * p u * u := by
      have hi_m : IntervalIntegrable φ volume (-7) 0 := by
        simpa [φ] using hint_g 0 (-7) 0
      have hi_p : IntervalIntegrable φ volume 0 7 := by
        simpa [φ] using hint_g 0 0 7
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_m hi_p]
      have hneg_part : ∫ t in (-7 : ℝ)..0, φ t =
          -(∫ u in (0 : ℝ)..7, g θ 2 * p u * u) := by
        have hcongr : EqOn φ (fun t ↦ -(g θ 2 * p (-t) * (-t))) ([[(-7 : ℝ), 0]]) := fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hp_neg : p (-t) = p t := by simp [hp_std]
          dsimp [φ]
          rw [invCeFun1d_eq_two_of_le_zero ht.2, hp_neg]
          ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (f := fun u ↦ g θ 2 * p u * u), neg_zero, neg_neg]
      rw [hneg_part]
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ g θ 2 * p u * u) volume 0 7 :=
        ((continuous_const.mul hp_cont).mul continuous_id).intervalIntegrable 0 7
      rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hi_p hi2]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [φ]; ring
    have hmid_split : ∫ u in (0 : ℝ)..7, (g θ (invCeFun1d u) - g θ 2) * p u * u =
        (∫ u in (0 : ℝ)..1, (g θ (invCeFun1d u) - g θ 2) * p u * u) +
        (∫ u in (1 : ℝ)..2, (g θ (invCeFun1d u) - g θ 2) * p u * u) +
        (∫ u in (2 : ℝ)..7, (g θ (invCeFun1d u) - g θ 2) * p u * u) := by
      have hc_diff : Continuous fun u : ℝ ↦ (g θ (invCeFun1d u) - g θ 2) * p u * u :=
        (((hsoft_cont.comp hinv_cont).sub continuous_const).mul hp_cont).mul continuous_id
      have hi_diff : ∀ a b : ℝ,
          IntervalIntegrable (fun u : ℝ ↦ (g θ (invCeFun1d u) - g θ 2) * p u * u) volume a b :=
        fun a b ↦ hc_diff.intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hi_diff 0 1).trans (hi_diff 1 2))
          (hi_diff 2 7),
        ← intervalIntegral.integral_add_adjacent_intervals (hi_diff 0 1) (hi_diff 1 2)]
    have hc_diff : Continuous fun u : ℝ ↦ (g θ (invCeFun1d u) - g θ 2) * p u * u :=
      (((hsoft_cont.comp hinv_cont).sub continuous_const).mul hp_cont).mul continuous_id
    have h01 : ∫ u in (0 : ℝ)..1, (g θ (invCeFun1d u) - g θ 2) * p u * u ≤ 0 := by
      calc ∫ u in (0 : ℝ)..1, (g θ (invCeFun1d u) - g θ 2) * p u * u
          ≤ ∫ _u in (0 : ℝ)..1, (0 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one (hc_diff.intervalIntegrable 0 1)
              intervalIntegrable_const fun u hu ↦
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg
                    (sub_nonpos.mpr
                      (hmono_θ (invCeFun1d_le_two_of_le_seven (by linarith [hu.2]))))
                    (gaussianPDFReal_nonneg 0 1 u))
                  hu.1
        _ = 0 := intervalIntegral.integral_zero
    have h27 : ∫ u in (2 : ℝ)..7, (g θ (invCeFun1d u) - g θ 2) * p u * u ≤ 0 := by
      calc ∫ u in (2 : ℝ)..7, (g θ (invCeFun1d u) - g θ 2) * p u * u
          ≤ ∫ _u in (2 : ℝ)..7, (0 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) (hc_diff.intervalIntegrable 2 7)
              intervalIntegrable_const fun u hu ↦
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg
                    (sub_nonpos.mpr (hmono_θ (invCeFun1d_le_two_of_le_seven hu.2)))
                    (gaussianPDFReal_nonneg 0 1 u))
                  (by linarith [hu.1])
        _ = 0 := intervalIntegral.integral_zero
    have hgap : θ / 2 ≤ g θ 2 - g θ 1 := by
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hfrac : Real.exp θ / 2 ≤ (1 + Real.exp (θ * 2)) / (1 + Real.exp (θ * 1)) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        have hexp : Real.exp θ ≤ Real.exp (θ * 2) := Real.exp_le_exp.mpr (by linarith)
        have hsq : Real.exp θ * Real.exp (θ * 1) = Real.exp (θ * 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_add, hsq]
        linarith [hexp, Real.exp_pos (θ * 2)]
      have hlog : Real.log (Real.exp θ / 2) ≤
          Real.log ((1 + Real.exp (θ * 2)) / (1 + Real.exp (θ * 1))) :=
        Real.log_le_log (by positivity) hfrac
      rw [Real.log_div (Real.exp_pos θ).ne' two_ne_zero, Real.log_exp,
        Real.log_div (by positivity) (by positivity)] at hlog
      simp only [g, softplusTransform_apply] at *
      linarith
    have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h12 : ∫ u in (1 : ℝ)..2, (g θ (invCeFun1d u) - g θ 2) * p u * u ≤
        -(θ / 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2))) := by
      calc ∫ u in (1 : ℝ)..2, (g θ (invCeFun1d u) - g θ 2) * p u * u
          ≤ ∫ _u in (1 : ℝ)..2, -(θ / 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2))) := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                (hc_diff.intervalIntegrable 1 2) intervalIntegrable_const fun u hu ↦ ?_
              rw [invCeFun1d_eq_one_of_one_le_le_seven hu.1 (by linarith [hu.2])]
              have hpu : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) ≤ p u := by
                rw [hp_std]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2]))
                  hc_pos.le
              have hpuu : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) ≤ p u * u := by
                calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
                    = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) * 1 := (mul_one _).symm
                  _ ≤ p u * u := mul_le_mul hpu hu.1 zero_le_one (gaussianPDFReal_nonneg 0 1 u)
              have hprod : θ / 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)) ≤
                  (g θ 2 - g θ 1) * (p u * u) :=
                mul_le_mul hgap hpuu (by positivity) (by linarith)
              linarith
        _ = -(θ / 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hg3 : g θ 3 ≤ 4 * θ := by
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h1 : 1 + Real.exp (θ * 3) ≤ 2 * Real.exp (θ * 3) := by
        have : 1 ≤ Real.exp (θ * 3) := Real.one_le_exp (by positivity)
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
      simp only [g, softplusTransform_apply] at *
      linarith
    have h710 : ∫ t in (7 : ℝ)..10, φ t ≤
        3 * (4 * θ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(49 / 2))) * 10) := by
      have hi710 : IntervalIntegrable φ volume 7 10 := by
        simpa [φ] using hint_g 0 7 10
      calc ∫ t in (7 : ℝ)..10, φ t
          ≤ ∫ _t in (7 : ℝ)..10,
              4 * θ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(49 / 2))) * 10 := by
              refine intervalIntegral.integral_mono_on (by norm_num) hi710
                intervalIntegrable_const fun t ht ↦ ?_
              have hg_t : g θ (invCeFun1d t) ≤ 4 * θ :=
                (hmono_θ (invCeFun1d_le_three t)).trans hg3
              have hp_t : p t ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(49 / 2)) := by
                rw [hp_std]
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])) hc_pos.le
              have hmul1 : g θ (invCeFun1d t) * p t ≤
                  4 * θ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(49 / 2))) :=
                mul_le_mul hg_t hp_t (gaussianPDFReal_nonneg 0 1 t) (by linarith)
              exact mul_le_mul hmul1 ht.2 (by linarith [ht.1])
                (mul_nonneg (by linarith) (mul_nonneg hc_pos.le (Real.exp_pos _).le))
        _ = 3 * (4 * θ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(49 / 2))) * 10) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hexp_cmp : 120 * Real.exp (-(49 / 2)) < (1 / 2 : ℝ) * Real.exp (-2) := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hexp22 : (2 : ℝ) ^ (22 : ℕ) ≤ Real.exp 22 := by
        rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ zero_le_two hexp1.le 22
      have hexp_split : Real.exp (-(49 / 2)) ≤ Real.exp (-2) * Real.exp (-22) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
      have hexp_neg22 : Real.exp (-22) ≤ (2 : ℝ)⁻¹ ^ (22 : ℕ) := by
        rw [Real.exp_neg, inv_pow]; exact inv_anti₀ (by positivity) hexp22
      calc 120 * Real.exp (-(49 / 2))
          ≤ 120 * (Real.exp (-2) * (2 : ℝ)⁻¹ ^ (22 : ℕ)) := by
            gcongr
            exact hexp_split.trans (mul_le_mul_of_nonneg_left hexp_neg22 (Real.exp_pos _).le)
        _ < (1 / 2 : ℝ) * Real.exp (-2) := by
            nlinarith [Real.exp_pos (-2), (by norm_num : (120 : ℝ) * (2 : ℝ)⁻¹ ^ (22 : ℕ) < 1 / 2)]
    have htotal_neg : -(θ / 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2))) +
        3 * (4 * θ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(49 / 2))) * 10) < 0 := by
      have hfac := mul_lt_mul_of_pos_left hexp_cmp (mul_pos hθ_pos hc_pos)
      linarith
    have hmid_le : ∫ t in (-7 : ℝ)..7, φ t ≤
        -(θ / 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2))) := by
      rw [hmid_pair, hmid_split]; linarith
    dsimp [φ] at hsplit1 hleft hmid_le h710
    linarith
  have hpos_m8 : 0 < isoSmoothedGrad d S f p g θ σ (WithLp.toLp 2 fun _ ↦ -8) 0 := by
    rw [hgrad_1d (WithLp.toLp 2 fun _ ↦ -8)]
    change 0 < ∫ t in (-10 : ℝ)..10, g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8))
    have hsplit : (∫ t in (-10 : ℝ)..10, g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8))) =
        (∫ t in (-10 : ℝ)..(-6), g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8))) +
        (∫ t in (-6 : ℝ)..10, g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8))) :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hint_g (WithLp.toLp 2 fun _ ↦ -8) (-10) (-6))
        (hint_g (WithLp.toLp 2 fun _ ↦ -8) (-6) 10)).symm
    have hcancel : ∫ t in (-10 : ℝ)..(-6), g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8)) = 0 := by
      have hcongr : EqOn (fun t ↦ g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8)))
          (fun t ↦ g θ 2 * p (t + 8) * (t + 8)) ([[(-10 : ℝ), -6]]) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp only
        rw [invCeFun1d_eq_two_of_le_zero (by linarith [ht.2]), sub_neg_eq_add]
      have hshift : ∫ t in (-10 : ℝ)..(-6), g θ 2 * p (t + 8) * (t + 8) =
          ∫ u in (-2 : ℝ)..2, g θ 2 * p u * u := by
        rw [intervalIntegral.integral_comp_add_right (fun u ↦ g θ 2 * p u * u) 8]
        norm_num
      rw [intervalIntegral.integral_congr hcongr, hshift]
      have hc2 : Continuous fun u : ℝ ↦ g θ 2 * p u * u :=
        (continuous_const.mul hp_cont).mul continuous_id
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (-2 : ℝ)) (b := 0) (c := 2) (hc2.intervalIntegrable (-2) 0)
        (hc2.intervalIntegrable 0 2)
      have hcomp_neg : ∫ u in (-2 : ℝ)..0, g θ 2 * p u * u =
          -(∫ u in (0 : ℝ)..2, g θ 2 * p u * u) := by
        have heq_neg : EqOn (fun u ↦ g θ 2 * p u * u)
            (fun u ↦ -(g θ 2 * p (-u) * (-u))) ([[(-2 : ℝ), 0]]) := fun u _ ↦ by
          have hp_neg : p (-u) = p u := by simp [hp_std]
          dsimp only; rw [hp_neg]; ring
        rw [intervalIntegral.integral_congr heq_neg, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (f := fun u ↦ g θ 2 * p u * u), neg_zero, neg_neg]
      linarith
    have hpos_right : 0 < ∫ t in (-6 : ℝ)..10, g θ (invCeFun1d t) * p (t - (-8)) * (t - (-8)) :=
      intervalIntegral.integral_pos (by norm_num)
        (hcont_g (WithLp.toLp 2 fun _ ↦ -8)).continuousOn
        (fun t ht ↦ mul_nonneg
          (mul_nonneg (softplusTransform_pos θ _).le (gaussianPDFReal_nonneg 0 1 _))
          (by linarith [ht.1]))
        ⟨0, by norm_num, mul_pos
          (mul_pos (softplusTransform_pos θ _) (gaussianPDFReal_pos 0 1 _ one_ne_zero))
          (by norm_num)⟩
    linarith
  refine ⟨⟨0, fun i ↦ by fin_cases i; norm_num [M], by norm_num [xStar, δ], hneg0⟩, ?_⟩
  let G1d : ℝ → ℝ := fun u ↦ isoSmoothedObj d S f p g θ σ (WithLp.toLp 2 fun _ ↦ u)
  have hline_deriv : ∀ u : ℝ,
      HasDerivAt G1d (isoSmoothedGrad d S f p g θ σ (WithLp.toLp 2 (fun _ ↦ u)) 0) u := by
    intro u
    have hfd : HasFDerivAt (isoSmoothedObj d S f p g θ σ)
        (innerSL ℝ (isoSmoothedGrad d S f p g θ σ (WithLp.toLp 2 (fun _ ↦ u))))
        (WithLp.toLp 2 (fun _ ↦ u)) := by
      simpa only [show isoSmoothedObj d S f p g θ σ = smoothedObj d S f p g θ (fun _ ↦ σ) from
          funext fun _ ↦ isoSmoothedObj_def .., isoSmoothedGrad_def] using
        hasFDerivAt_smoothedObj (isCompact_lInfCube 0 10) hf_cont.continuousOn
          isFisherRegularKernel_gaussian hmono_θ (fun _ ↦ zero_lt_one) (WithLp.toLp 2 (fun _ ↦ u))
    have hunit : (fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t) =
        fun t : ℝ ↦ t • (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext t i; simp [PiLp.smul_apply, smul_eq_mul]
    have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) u := by
      rw [hunit]
      simpa using (hasDerivAt_id' u).smul_const (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    refine (hfd.comp_hasDerivAt u hline).congr_deriv ?_
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hG1d_cont : Continuous G1d :=
    continuous_iff_continuousAt.mpr fun u ↦ (hline_deriv u).continuousAt
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨-8, by norm_num⟩ : (Icc (-8 : ℝ) 0).Nonempty)
      hG1d_cont.continuousOn
  have hu₀_ne_left : u₀ ≠ -8 := by
    rintro rfl
    have hioi : 𝓝[>] (-8 : ℝ) ≤ 𝓝[≠] (-8) :=
      nhdsWithin_mono (-8) fun _ (h : (-8 : ℝ) < _) ↦ ne_of_gt h
    have hslope := ((hasDerivAt_iff_tendsto_slope.mp (hline_deriv (-8))).mono_left hioi).eventually
      (Ioi_mem_nhds hpos_m8)
    obtain ⟨t, ht_pos, ht_mem⟩ := (hslope.and (Ioo_mem_nhdsGT (by norm_num : (-8 : ℝ) < 0))).exists
    rw [slope_def_field] at ht_pos
    have hgt : G1d (-8) < G1d t :=
      sub_pos.mp ((div_pos_iff_of_pos_right (by linarith [ht_mem.1])).mp ht_pos)
    exact not_lt_of_ge (hu₀_max ⟨ht_mem.1.le, ht_mem.2.le⟩) hgt
  have hu₀_ne_right : u₀ ≠ 0 := by
    rintro rfl
    have hiio : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono 0 fun _ (h : _ < (0 : ℝ)) ↦ ne_of_lt h
    have hslope := ((hasDerivAt_iff_tendsto_slope.mp (hline_deriv 0)).mono_left hiio).eventually
      (Iio_mem_nhds hneg0)
    obtain ⟨t, ht_neg, ht_mem⟩ := (hslope.and (Ioo_mem_nhdsLT (by norm_num : (-8 : ℝ) < 0))).exists
    rw [slope_def_field] at ht_neg
    have hgt : G1d 0 < G1d t := by
      have hsub : G1d t - G1d 0 > 0 := by
        by_contra! hle
        exact not_lt_of_ge (div_nonneg_of_nonpos hle (by linarith [ht_mem.2])) ht_neg
      linarith
    exact not_lt_of_ge (hu₀_max ⟨ht_mem.1.le, ht_mem.2.le⟩) hgt
  have hu₀_oo : u₀ ∈ Ioo (-8 : ℝ) 0 :=
    ⟨lt_of_le_of_ne hu₀_mem.1 hu₀_ne_left.symm, lt_of_le_of_ne hu₀_mem.2 hu₀_ne_right⟩
  let μ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ u₀
  have hloc_max : IsLocalMax (isoSmoothedObj d S f p g θ σ) μ₀ := by
    have hnhds : {μ : EuclideanSpace ℝ (Fin 1) | μ 0 ∈ Ioo (-8 : ℝ) 0} ∈ 𝓝 μ₀ :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).mem_nhds hu₀_oo
    filter_upwards [hnhds] with μ hμ
    have heq : isoSmoothedObj d S f p g θ σ μ = G1d (μ 0) := by
      dsimp [G1d]; congr 1; ext i; fin_cases i; rfl
    rw [heq]
    exact hu₀_max ⟨hμ.1.le, hμ.2.le⟩
  have hfd₀ : HasFDerivAt (isoSmoothedObj d S f p g θ σ)
      (innerSL ℝ (isoSmoothedGrad d S f p g θ σ μ₀)) μ₀ := by
    simpa only [show isoSmoothedObj d S f p g θ σ = smoothedObj d S f p g θ (fun _ ↦ σ) from
        funext fun _ ↦ isoSmoothedObj_def .., isoSmoothedGrad_def] using
      hasFDerivAt_smoothedObj (isCompact_lInfCube 0 10) hf_cont.continuousOn
        isFisherRegularKernel_gaussian hmono_θ (fun _ ↦ zero_lt_one) μ₀
  have hgrad₀ : isoSmoothedGrad d S f p g θ σ μ₀ = 0 := inner_self_eq_zero.mp <| by
    simpa only [innerSL_apply_apply, zero_apply] using
      DFunLike.congr_fun (hloc_max.hasFDerivAt_eq_zero hfd₀) (isoSmoothedGrad d S f p g θ σ μ₀)
  refine ⟨μ₀, fun k ↦ by fin_cases k; simp [μ₀, M, abs_lt]; constructor <;> linarith [hu₀_oo.1,
    hu₀_oo.2], hloc_max, hgrad₀, fun hmem ↦ ?_⟩
  have hle := mem_lInfCube_iff.mp hmem 0
  simp only [μ₀, xStar, δ, abs_le] at hle
  linarith [hu₀_oo.2]

end InvarianceCounterexample

end Papers.arxiv_2605_27316
