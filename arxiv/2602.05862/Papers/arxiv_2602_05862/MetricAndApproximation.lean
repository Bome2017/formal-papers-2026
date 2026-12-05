module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2602_05862.Defs
public import Papers.arxiv_2602_05862.TVProperties

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Continuous
import TauCeti.Analysis.Calculus.Gradient

/-!
# Metric and Smooth-Density Approximation Properties of Blurred TV

This module formalizes two results introduced in `arXiv:2602.05862v3`:

1. Proposition `prop:blurred_TV_metric` (`main.tex:282-285`, proof `main.tex:713-721`):
   `blurredTvDist` is always a pseudometric on probability measures on `ℝ^d`
   (`prop_blurred_TV_pseudometric`), and is a proper metric whenever the characteristic function of
   the kernel is nonzero on a dense subset of `ℝ^d` (`prop_blurred_TV_metric`), verified
   explicitly for the Gaussian kernel (`prop_blurred_TV_metric_gaussian`).
2. Theorem `thm:blurred_tv_approximation` and Equation `eq:tv_blurred_tv_gap`
   (`main.tex:1880-1904`, proof `main.tex:1906-1970`): for distributions with a `C^1` Lebesgue
   density whose gradient norm is integrable (`IsSmoothDensity`) and kernels with finite first
   moment, `probTvDist P (P ∗ ψ_h)` and `probTvDist P Q - blurredTvDist P Q ψ h` are bounded
   linearly in `h`, verified jointly on Gaussian distributions
   (`thm_blurred_tv_approximation_witness`).

## Main declarations

- `Papers.«arxiv-2602.05862».prop_blurred_TV_pseudometric`
- `Papers.«arxiv-2602.05862».prop_blurred_TV_metric`
- `Papers.«arxiv-2602.05862».dense_charFun_gaussianKernel`
- `Papers.«arxiv-2602.05862».prop_blurred_TV_metric_gaussian`
- `Papers.«arxiv-2602.05862».IsSmoothDensity`, `Papers.«arxiv-2602.05862».isSmoothDensity_iff`
- `Papers.«arxiv-2602.05862».thm_blurred_tv_approximation`
- `Papers.«arxiv-2602.05862».thm_blurred_tv_gap`
- `Papers.«arxiv-2602.05862».integrable_norm_gaussianKernel`
- `Papers.«arxiv-2602.05862».isSmoothDensity_gaussianKernel`
- `Papers.«arxiv-2602.05862».thm_blurred_tv_approximation_witness`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{prop:blurred_TV_metric}` (`main.tex:282-285`, proof `main.tex:713-721`):
    `prop_blurred_TV_pseudometric`, `prop_blurred_TV_metric`, `dense_charFun_gaussianKernel`,
    `prop_blurred_TV_metric_gaussian`.
  - `\label{thm:blurred_tv_approximation}` and `\label{eq:tv_blurred_tv_gap}`
    (`main.tex:1880-1904`, proof `main.tex:1906-1970`): `IsSmoothDensity`,
    `thm_blurred_tv_approximation`, `thm_blurred_tv_gap`, `thm_blurred_tv_approximation_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_05862

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Pseudometric and Metric Properties (`prop:blurred_TV_metric`) -/

section BlurredTVMetric

/-- Blurred total variation distance is a pseudometric on probability measures on `ℝ^d` for any
kernel `ψ` and bandwidth `h > 0`. -/
theorem prop_blurred_TV_pseudometric {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (P Q R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
    0 ≤ blurredTvDist P Q ψ h ∧
      blurredTvDist P P ψ h = 0 ∧
      blurredTvDist P Q ψ h = blurredTvDist Q P ψ h ∧
      blurredTvDist P Q ψ h ≤ blurredTvDist P R ψ h + blurredTvDist R Q ψ h := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  simp only [blurredTvDist_of_pos _ _ _ hh]
  exact ⟨probTvDist_nonneg _ _, probTvDist_self _, probTvDist_comm _ _,
    probTvDist_triangle _ _ _⟩

/-- Blurred total variation distance is a proper metric on probability measures on `ℝ^d` whenever
`h > 0` and the characteristic function of `kernelMeasure ψ` is nonzero on a dense subset of
`ℝ^d`. -/
theorem prop_blurred_TV_metric {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (hdense : Dense {t : EuclideanSpace ℝ (Fin d) | charFun (kernelMeasure ψ) t ≠ 0})
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    blurredTvDist P Q ψ h = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun hPQ ↦ hPQ ▸ blurredTvDist_self P ψ h⟩
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  rw [blurredTvDist_of_pos P Q ψ hh] at h0
  have hconv_eq : P ∗ scaledKernelMeasure ψ h = Q ∗ scaledKernelMeasure ψ h :=
    probTvDist_eq_zero_iff.1 h0
  have hdense_h : Dense {t : EuclideanSpace ℝ (Fin d) |
      charFun (kernelMeasure ψ) (h • t) ≠ 0} :=
    hdense.preimage (isOpenMap_smul₀ hh.ne')
  have heq_on : Set.EqOn (charFun P) (charFun Q)
      {t : EuclideanSpace ℝ (Fin d) | charFun (kernelMeasure ψ) (h • t) ≠ 0} := by
    intro t ht
    have hcf := congrArg (fun μ ↦ charFun μ t) hconv_eq
    rw [MeasureTheory.charFun_conv, MeasureTheory.charFun_conv,
      scaledKernelMeasure_def, MeasureTheory.charFun_map_smul] at hcf
    exact mul_right_cancel₀ ht hcf
  have hcf_eq : charFun P = charFun Q :=
    Continuous.ext_on hdense_h MeasureTheory.continuous_charFun
      MeasureTheory.continuous_charFun heq_on
  exact MeasureTheory.Measure.ext_of_charFun hcf_eq

/-- The characteristic function of the standard Gaussian kernel is nonzero everywhere, hence on a
dense subset of `ℝ^d`. -/
theorem dense_charFun_gaussianKernel (d : ℕ) :
    Dense {t : EuclideanSpace ℝ (Fin d) | charFun (kernelMeasure (gaussianKernel d)) t ≠ 0} := by
  have huniv : {t : EuclideanSpace ℝ (Fin d) |
      charFun (kernelMeasure (gaussianKernel d)) t ≠ 0} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [kernelMeasure_gaussianKernel, ProbabilityTheory.charFun_stdGaussian]
    exact Complex.exp_ne_zero _
  rw [huniv]
  exact dense_univ

/-- Non-vacuity witness for `prop_blurred_TV_metric`: for the Gaussian kernel and any `h > 0`,
`blurredTvDist` is a proper metric on probability measures on `ℝ^d`. -/
theorem prop_blurred_TV_metric_gaussian (d : ℕ) {h : ℝ} (hh : 0 < h)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    blurredTvDist P Q (gaussianKernel d) h = 0 ↔ P = Q :=
  prop_blurred_TV_metric (isKernel_gaussianKernel d) hh (dense_charFun_gaussianKernel d) P Q

end BlurredTVMetric

/-! ### 2. Smooth Density Class and Blurred TV Approximation (`thm:blurred_tv_approximation`) -/

section SmoothApproximation

/-- A distribution `P` on `ℝ^d` has a smooth integrable-gradient density `p` if `p` is `C^1`,
nonnegative, serves as the Lebesgue density of `P`, and satisfies `∫ ‖∇ p(x)‖ dx < ∞`. -/
structure IsSmoothDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 p
  nonneg : ∀ x, 0 ≤ p x
  withDensity_eq : P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  integrable_grad_norm : Integrable (fun x ↦ ‖gradient p x‖) volume

@[simp]
theorem isSmoothDensity_iff {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothDensity P p ↔
      ContDiff ℝ 1 p ∧ (∀ x, 0 ≤ p x) ∧
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
        Integrable (fun x ↦ ‖gradient p x‖) volume :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma integrable_of_isSmoothDensity {d : ℕ} {P : Measure (Euc d)}
    [IsProbabilityMeasure P] {p : Euc d → ℝ} (hP : IsSmoothDensity P p) :
    Integrable p volume := by
  refine ⟨hP.contDiff.continuous.aestronglyMeasurable, ?_⟩
  have h1 : (∫⁻ x, ‖p x‖ₑ ∂(volume : Measure (Euc d))) = P Set.univ := by
    rw [hP.withDensity_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hP.nonneg x)]
  rw [hasFiniteIntegral_iff_eNorm, h1, measure_univ]
  exact ENNReal.one_lt_top

private lemma conv_scaledKernelMeasure_eq_withDensity_lintegral {d : ℕ}
    (P : Measure (Euc d)) [IsProbabilityMeasure P] {p : Euc d → ℝ} (hP : IsSmoothDensity P p)
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    P ∗ scaledKernelMeasure ψ h =
      volume.withDensity (fun x ↦ ∫⁻ ξ, ENNReal.ofReal (p (x - h • ξ)) ∂kernelMeasure ψ) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hp_meas : Measurable p := hP.contDiff.continuous.measurable
  have hm_smul : Measurable (fun ξ : Euc d ↦ h • ξ) := (continuous_const_smul h).measurable
  have hm_joint_swap :
      Measurable (fun q : Euc d × Euc d ↦ ENNReal.ofReal (p (q.2 - h • q.1))) :=
    (hp_meas.comp (measurable_snd.sub (hm_smul.comp measurable_fst))).ennreal_ofReal
  ext A hA
  rw [← lintegral_indicator_one hA, Measure.lintegral_conv (measurable_one.indicator hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hinner (x : Euc d) :
      ∫⁻ y, A.indicator (1 : Euc d → ℝ≥0∞) (x + y) ∂scaledKernelMeasure ψ h =
        ∫⁻ ξ, A.indicator (1 : Euc d → ℝ≥0∞) (x + h • ξ) ∂kernelMeasure ψ := by
    have hm_f : Measurable fun y : Euc d ↦ A.indicator (1 : Euc d → ℝ≥0∞) (x + y) :=
      (measurable_one.indicator hA).comp (measurable_const_add x)
    rw [scaledKernelMeasure_def]
    exact lintegral_map hm_f hm_smul
  simp_rw [hinner]
  have hm_ind : Measurable (Function.uncurry fun x ξ : Euc d ↦
      A.indicator (1 : Euc d → ℝ≥0∞) (x + h • ξ)) :=
    (measurable_one.indicator hA).comp (measurable_fst.add (hm_smul.comp measurable_snd))
  rw [lintegral_lintegral_swap hm_ind.aemeasurable]
  have hswap (ξ : Euc d) :
      ∫⁻ x, A.indicator (1 : Euc d → ℝ≥0∞) (x + h • ξ) ∂P =
        ∫⁻ x, A.indicator (fun z ↦ ENNReal.ofReal (p (z - h • ξ))) x ∂volume := by
    have hg : Measurable fun z : Euc d ↦ A.indicator (1 : Euc d → ℝ≥0∞) (z + h • ξ) :=
      (measurable_one.indicator hA).comp (measurable_add_const (h • ξ))
    rw [hP.withDensity_eq, lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hg]
    simp only [Pi.mul_apply]
    rw [← lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (p z) *
        A.indicator (1 : Euc d → ℝ≥0∞) (z + h • ξ)) (h • ξ)]
    refine lintegral_congr fun z ↦ ?_
    rw [sub_add_cancel]
    by_cases hz : z ∈ A <;> simp [hz]
  simp_rw [hswap]
  have hm_rhs : Measurable (Function.uncurry fun ξ x : Euc d ↦
      A.indicator (fun z ↦ ENNReal.ofReal (p (z - h • ξ))) x) := by
    convert hm_joint_swap.indicator (measurable_snd hA) using 1
    ext ⟨ξ, x⟩
    by_cases hx : x ∈ A <;> simp [hx]
  rw [lintegral_lintegral_swap hm_rhs.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

private lemma lintegral_abs_sub_shift_le {d : ℕ} {p : Euc d → ℝ} (hp : ContDiff ℝ 1 p)
    (u : Euc d) :
    ∫⁻ x, ENNReal.ofReal |p x - p (x - u)| ∂(volume : Measure (Euc d)) ≤
      ENNReal.ofReal ‖u‖ * ∫⁻ z, ENNReal.ofReal ‖gradient p z‖ ∂volume := by
  have hp_diff : Differentiable ℝ p := hp.differentiable_one
  have hgrad_cont : Continuous (gradient p) := hp.continuous_gradient one_ne_zero
  have hpt (x : Euc d) :
      |p x - p (x - u)| ≤ ∫ t in (0 : ℝ)..1, ‖gradient p (x - t • u)‖ * ‖u‖ := by
    let g : ℝ → ℝ := fun t ↦ p (x - t • u)
    let g' : ℝ → ℝ := fun t ↦ -⟪gradient p (x - t • u), u⟫_ℝ
    have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
      have hγ : HasDerivAt (fun s : ℝ ↦ x - s • u) (-u) t := by
        have h1 := (hasDerivAt_const t x).sub ((hasDerivAt_id' t).smul_const u)
        rw [zero_sub, one_smul] at h1
        exact h1
      have hgrad := (hp_diff (x - t • u)).hasGradientAt
      have hcomp : HasDerivAt g (fderiv ℝ p (x - t • u) (-u)) t :=
        hgrad.differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ
      have hval : fderiv ℝ p (x - t • u) (-u) = g' t := by
        dsimp only [g']
        rw [hgrad.fderiv_apply, inner_neg_right]
      exact hval ▸ hcomp
    have hg'_cont : Continuous g' := by
      dsimp only [g']
      exact (continuous_inner.comp
        ((hgrad_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).prodMk
          continuous_const)).neg
    have hftc : ∫ t in (0 : ℝ)..1, g' t = p (x - u) - p x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable 0 1)]
      simp [g]
    have habs : |p x - p (x - u)| = |∫ t in (0 : ℝ)..1, g' t| := by
      rw [hftc, abs_sub_comm]
    have hnorm_cont : Continuous fun t : ℝ ↦ ‖gradient p (x - t • u)‖ * ‖u‖ :=
      ((hgrad_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm).mul
        continuous_const
    rw [habs]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      (hg'_cont.abs.intervalIntegrable 0 1) (hnorm_cont.intervalIntegrable 0 1) fun t _ ↦ ?_
    dsimp only [g']
    rw [abs_neg]
    exact abs_real_inner_le_norm (gradient p (x - t • u)) u
  have hpt_enn (x : Euc d) :
      ENNReal.ofReal |p x - p (x - u)| ≤
        ENNReal.ofReal ‖u‖ *
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖gradient p (x - t • u)‖ ∂volume := by
    have hcont_t : Continuous fun t : ℝ ↦ ‖gradient p (x - t • u)‖ * ‖u‖ :=
      ((hgrad_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm).mul
        continuous_const
    have hint_t : IntegrableOn (fun t : ℝ ↦ ‖gradient p (x - t • u)‖ * ‖u‖) (Set.Ioc 0 1)
        volume :=
      (hcont_t.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle1 : ENNReal.ofReal |p x - p (x - u)| ≤
        ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖gradient p (x - t • u)‖ * ‖u‖) :=
      ENNReal.ofReal_le_ofReal (hpt x)
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ ↦ by positivity)]
      at hle1
    refine hle1.trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (norm_nonneg _)]
  have hm_joint :
      Measurable (fun q : Euc d × ℝ ↦ ENNReal.ofReal ‖gradient p (q.1 - q.2 • u)‖) :=
    ((hgrad_cont.comp (continuous_fst.sub
      (continuous_snd.smul continuous_const))).norm.measurable).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal |p x - p (x - u)| ∂(volume : Measure (Euc d))
      ≤ ∫⁻ x, ENNReal.ofReal ‖u‖ *
          (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖gradient p (x - t • u)‖ ∂volume)
            ∂volume :=
        lintegral_mono hpt_enn
    _ = ENNReal.ofReal ‖u‖ *
          ∫⁻ x, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖gradient p (x - t • u)‖ ∂volume
            ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ‖u‖ *
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal ‖gradient p (x - t • u)‖ ∂volume
            ∂volume := by
        rw [lintegral_lintegral_swap hm_joint.aemeasurable]
    _ = ENNReal.ofReal ‖u‖ * ∫⁻ z, ENNReal.ofReal ‖gradient p z‖ ∂volume := by
        have htrans (t : ℝ) :
            ∫⁻ x, ENNReal.ofReal ‖gradient p (x - t • u)‖ ∂(volume : Measure (Euc d)) =
              ∫⁻ z, ENNReal.ofReal ‖gradient p z‖ ∂volume :=
          lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal ‖gradient p z‖) (t • u)
        rw [lintegral_congr fun t ↦ htrans t, setLIntegral_const, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one, mul_one]

/-- **Quantitative blurring approximation error**: for a probability distribution `P` with smooth
integrable-gradient density `p` and a kernel `ψ` with finite first moment,
`probTvDist P (P ∗ scaledKernelMeasure ψ h)` is bounded by
`(h / 2) * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ x, ‖gradient p x‖ ∂volume)`. -/
theorem thm_blurred_tv_approximation {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {p : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsSmoothDensity P p)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (hξ : Integrable (fun ξ ↦ ‖ξ‖) (kernelMeasure ψ)) {h : ℝ} (hh : 0 < h) :
    probTvDist P (P ∗ scaledKernelMeasure ψ h) ≤
      (h / 2) * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ x, ‖gradient p x‖ ∂volume) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hp_int := integrable_of_isSmoothDensity hP
  have hp_meas : Measurable p := hP.contDiff.continuous.measurable
  have hm_smul : Measurable (fun ξ : Euc d ↦ h • ξ) := (continuous_const_smul h).measurable
  have hm_joint : Measurable (fun q : Euc d × Euc d ↦ ENNReal.ofReal (p (q.1 - h • q.2))) :=
    (hp_meas.comp (measurable_fst.sub (hm_smul.comp measurable_snd))).ennreal_ofReal
  let q_enn : Euc d → ℝ≥0∞ := fun x ↦ ∫⁻ ξ, ENNReal.ofReal (p (x - h • ξ)) ∂kernelMeasure ψ
  let q : Euc d → ℝ := fun x ↦ (q_enn x).toReal
  have hq_enn_meas : Measurable q_enn := hm_joint.lintegral_prod_right'
  have hconv_eq : P ∗ scaledKernelMeasure ψ h = volume.withDensity q_enn :=
    conv_scaledKernelMeasure_eq_withDensity_lintegral P hP hψ h
  have hq_enn_int_one : ∫⁻ x, q_enn x ∂(volume : Measure (Euc d)) = 1 := by
    have hu : (P ∗ scaledKernelMeasure ψ h) Set.univ = 1 := measure_univ
    rwa [hconv_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hq_enn_lt_top : ∫⁻ x, q_enn x ∂(volume : Measure (Euc d)) ≠ ⊤ := by
    rw [hq_enn_int_one]; exact ENNReal.one_ne_top
  have hae_fin : ∀ᵐ x ∂(volume : Measure (Euc d)), q_enn x < ⊤ :=
    ae_lt_top hq_enn_meas hq_enn_lt_top
  have hwd_eq : volume.withDensity q_enn = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hae_fin] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hq_meas : Measurable q := hq_enn_meas.ennreal_toReal
  have hq_int : Integrable q volume := by
    refine ⟨hq_meas.aestronglyMeasurable, ?_⟩
    have hle : (∫⁻ x, ‖q x‖ₑ ∂(volume : Measure (Euc d))) ≤ ∫⁻ x, q_enn x ∂volume := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hq_enn_lt_top)
  have htv_eq : probTvDist P (P ∗ scaledKernelMeasure ψ h) =
      (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂volume := by
    rw [hconv_eq, hwd_eq, hP.withDensity_eq]
    exact probTvDist_withDensity_eq_half_integral_abs_sub volume hp_int hq_int hP.nonneg
      fun _ ↦ ENNReal.toReal_nonneg
  have hae_jensen : ∀ᵐ x ∂(volume : Measure (Euc d)),
      ENNReal.ofReal |p x - q x| ≤
        ∫⁻ ξ, ENNReal.ofReal |p x - p (x - h • ξ)| ∂kernelMeasure ψ := by
    filter_upwards [hae_fin] with x hx
    let f_x : Euc d → ℝ := fun ξ ↦ p (x - h • ξ)
    have hf_meas : Measurable f_x := hp_meas.comp (measurable_const.sub hm_smul)
    have hf_int : Integrable f_x (kernelMeasure ψ) := by
      refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
      have hlen : (∫⁻ ξ, ‖f_x ξ‖ₑ ∂kernelMeasure ψ) = q_enn x := by
        refine lintegral_congr fun ξ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hP.nonneg _)]
      rw [hasFiniteIntegral_iff_eNorm, hlen]
      exact hx
    have hq_int_eq : q x = ∫ ξ, f_x ξ ∂kernelMeasure ψ := by
      have hof := ofReal_integral_eq_lintegral_ofReal hf_int
        (Eventually.of_forall fun ξ ↦ hP.nonneg _)
      have hnn : 0 ≤ ∫ ξ, f_x ξ ∂kernelMeasure ψ :=
        integral_nonneg fun ξ ↦ hP.nonneg _
      have hto : (q_enn x).toReal = (ENNReal.ofReal (∫ ξ, f_x ξ ∂kernelMeasure ψ)).toReal :=
        congrArg ENNReal.toReal hof.symm
      rwa [ENNReal.toReal_ofReal hnn] at hto
    have hsub_int : Integrable (fun ξ ↦ p x - f_x ξ) (kernelMeasure ψ) :=
      (integrable_const (p x)).sub hf_int
    have hsub_eq : p x - q x = ∫ ξ, (p x - f_x ξ) ∂kernelMeasure ψ := by
      rw [integral_sub (integrable_const (p x)) hf_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, hq_int_eq]
    have hle_real : |p x - q x| ≤ ∫ ξ, |p x - f_x ξ| ∂kernelMeasure ψ := by
      rw [hsub_eq]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ξ ↦ p x - f_x ξ)
    have hof_abs := ofReal_integral_eq_lintegral_ofReal hsub_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq hof_abs
  have hm_abs_joint :
      Measurable (fun q : Euc d × Euc d ↦ ENNReal.ofReal |p q.1 - p (q.1 - h • q.2)|) :=
    (continuous_abs.measurable.comp ((hp_meas.comp measurable_fst).sub
      (hp_meas.comp (measurable_fst.sub (hm_smul.comp measurable_snd))))).ennreal_ofReal
  have hint_abs :
      ENNReal.ofReal (∫ x, |p x - q x| ∂volume) ≤
        ENNReal.ofReal (h * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ z, ‖gradient p z‖ ∂volume)) := by
    calc ENNReal.ofReal (∫ x, |p x - q x| ∂volume)
        = ∫⁻ x, ENNReal.ofReal |p x - q x| ∂volume :=
          ofReal_integral_eq_lintegral_ofReal (hp_int.sub hq_int).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal |p x - p (x - h • ξ)| ∂kernelMeasure ψ ∂volume :=
          lintegral_mono_ae hae_jensen
      _ = ∫⁻ ξ, ∫⁻ x, ENNReal.ofReal |p x - p (x - h • ξ)| ∂volume ∂kernelMeasure ψ :=
          lintegral_lintegral_swap hm_abs_joint.aemeasurable
      _ ≤ ∫⁻ ξ, ENNReal.ofReal ‖h • ξ‖ *
            (∫⁻ z, ENNReal.ofReal ‖gradient p z‖ ∂volume) ∂kernelMeasure ψ :=
          lintegral_mono fun ξ ↦ lintegral_abs_sub_shift_le hP.contDiff (h • ξ)
      _ = ∫⁻ ξ, (ENNReal.ofReal h * ENNReal.ofReal ‖ξ‖) *
            (∫⁻ z, ENNReal.ofReal ‖gradient p z‖ ∂volume) ∂kernelMeasure ψ := by
          refine lintegral_congr fun ξ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg hh.le, ENNReal.ofReal_mul hh.le]
      _ = ENNReal.ofReal h * (∫⁻ ξ, ENNReal.ofReal ‖ξ‖ ∂kernelMeasure ψ) *
            (∫⁻ z, ENNReal.ofReal ‖gradient p z‖ ∂volume) := by
          have hm_mul : Measurable fun ξ : Euc d ↦ ENNReal.ofReal h * ENNReal.ofReal ‖ξ‖ :=
            measurable_const.mul continuous_norm.measurable.ennreal_ofReal
          rw [lintegral_mul_const _ hm_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (h * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) *
            (∫ z, ‖gradient p z‖ ∂volume)) := by
          have hξ_enn := ofReal_integral_eq_lintegral_ofReal hξ
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
          have hgrad_enn := ofReal_integral_eq_lintegral_ofReal hP.integrable_grad_norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
          symm
          rw [ENNReal.ofReal_mul (mul_nonneg hh.le (integral_nonneg fun _ ↦ norm_nonneg _)),
            ENNReal.ofReal_mul hh.le, hξ_enn, hgrad_enn]
  have hreal_bound :
      ∫ x, |p x - q x| ∂volume ≤
        h * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ z, ‖gradient p z‖ ∂volume) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hh.le
      (integral_nonneg fun _ ↦ norm_nonneg _)) (integral_nonneg fun _ ↦ norm_nonneg _))).1
      hint_abs
  rw [htv_eq]
  calc (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂volume
      ≤ (1 / 2 : ℝ) * (h * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ z, ‖gradient p z‖ ∂volume)) :=
        mul_le_mul_of_nonneg_left hreal_bound (by norm_num)
    _ = (h / 2) * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ x, ‖gradient p x‖ ∂volume) := by ring

/-- **Gap between classical TV and blurred TV**: for probability distributions `P, Q` with smooth
integrable-gradient densities `p, q` and a kernel `ψ` with finite first moment,
`0 ≤ probTvDist P Q - blurredTvDist P Q ψ h ≤ (h / 2) * E‖ξ‖ * (∫‖∇p‖ + ∫‖∇q‖)`. -/
theorem thm_blurred_tv_gap {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsSmoothDensity P p) (hQ : IsSmoothDensity Q q)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (hξ : Integrable (fun ξ ↦ ‖ξ‖) (kernelMeasure ψ)) {h : ℝ} (hh : 0 < h) :
    0 ≤ probTvDist P Q - blurredTvDist P Q ψ h ∧
      probTvDist P Q - blurredTvDist P Q ψ h ≤
        (h / 2) * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) *
          ((∫ x, ‖gradient p x‖ ∂volume) + (∫ x, ‖gradient q x‖ ∂volume)) := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  refine ⟨sub_nonneg.2 (blurredTvDist_le_probTvDist P Q hψ h), ?_⟩
  have htri1 := probTvDist_triangle P (P ∗ scaledKernelMeasure ψ h) Q
  have htri2 := probTvDist_triangle (P ∗ scaledKernelMeasure ψ h) (Q ∗ scaledKernelMeasure ψ h) Q
  have hP_err := thm_blurred_tv_approximation P hP hψ hξ hh
  have hQ_err := thm_blurred_tv_approximation Q hQ hψ hξ hh
  rw [probTvDist_comm (Q ∗ scaledKernelMeasure ψ h) Q] at htri2
  rw [blurredTvDist_of_pos P Q ψ hh]
  linarith

/-- The norm `‖ξ‖` is integrable with respect to `kernelMeasure (gaussianKernel d)`. -/
theorem integrable_norm_gaussianKernel (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖) (kernelMeasure (gaussianKernel d)) := by
  rw [kernelMeasure_gaussianKernel]
  have hm : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 1
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ProbabilityTheory.IsGaussian.memLp_id _ 1 ENNReal.one_ne_top
  exact (memLp_one_iff_integrable.1 hm).norm

/-- The standard Gaussian measure `kernelMeasure (gaussianKernel d)` belongs to
`IsSmoothDensity`. -/
theorem isSmoothDensity_gaussianKernel (d : ℕ) :
    IsSmoothDensity (kernelMeasure (gaussianKernel d)) (gaussianKernel d) := by
  have hcd : ContDiff ℝ 1 (gaussianKernel d) := by
    have hcd_eq : gaussianKernel d =
        fun u : Euc d ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) :=
      funext (gaussianKernel_def d)
    rw [hcd_eq]
    have hnsq : ContDiff ℝ 1 (fun u : Euc d ↦ ‖u‖ ^ 2) := contDiff_norm_sq ℝ
    exact contDiff_const.mul ((hnsq.neg.div_const 2).exp)
  have hgrad (x : Euc d) : gradient (gaussianKernel d) x = -(gaussianKernel d x) • x := by
    have hq : HasGradientAt (fun y : Euc d ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) ((-1 : ℝ) • x) x :=
      TauCeti.hasGradientAt_mul_norm_sq_add (-1) 0 x
    have hq' : HasGradientAt (fun y : Euc d ↦ -‖y‖ ^ 2 / 2) (-x) x := by
      convert hq using 1
      · ext y; ring
      · simp
    have hexp : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp t)
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) (-‖x‖ ^ 2 / 2) :=
      (Real.hasDerivAt_exp _).const_mul _
    have hfull := hexp.comp_hasGradientAt (g := fun y : Euc d ↦ -‖y‖ ^ 2 / 2) hq'
    have hfull' : HasGradientAt (gaussianKernel d) (-(gaussianKernel d x) • x) x := by
      convert hfull using 1
      · exact funext (gaussianKernel_def d)
      · rw [gaussianKernel_def, smul_neg, neg_smul]
    exact hfull'.gradient
  have hint_grad : Integrable (fun x : Euc d ↦ ‖gradient (gaussianKernel d) x‖) volume := by
    have hm : Measurable fun x : Euc d ↦ ‖gradient (gaussianKernel d) x‖ :=
      (hcd.continuous_gradient one_ne_zero).norm.measurable
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have hlen :
        (∫⁻ x, ‖‖gradient (gaussianKernel d) x‖‖ₑ ∂(volume : Measure (Euc d))) =
          ∫⁻ x, ENNReal.ofReal ‖x‖ ∂(kernelMeasure (gaussianKernel d)) := by
      rw [kernelMeasure_def, lintegral_withDensity_eq_lintegral_mul volume
        (isKernel_gaussianKernel d).measurable.ennreal_ofReal
        continuous_norm.measurable.ennreal_ofReal]
      refine lintegral_congr fun x ↦ ?_
      have hnn : 0 ≤ gaussianKernel d x := (isKernel_gaussianKernel d).nonneg x
      rw [hgrad x, norm_smul, norm_neg, Real.norm_of_nonneg hnn, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg hnn (norm_nonneg x)), Pi.mul_apply, ENNReal.ofReal_mul hnn]
    have hnorm_int := integrable_norm_gaussianKernel d
    have hlen2 :
        (∫⁻ x, ENNReal.ofReal ‖x‖ ∂(kernelMeasure (gaussianKernel d))) =
          ∫⁻ x, ‖‖x‖‖ₑ ∂(kernelMeasure (gaussianKernel d)) := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg x)]
    rw [hasFiniteIntegral_iff_eNorm, hlen, hlen2]
    exact hnorm_int.hasFiniteIntegral
  exact ⟨hcd, (isKernel_gaussianKernel d).nonneg, kernelMeasure_def (gaussianKernel d), hint_grad⟩

private lemma isSmoothDensity_map_add {d : ℕ} {P : Measure (Euc d)} {p : Euc d → ℝ}
    (hP : IsSmoothDensity P p) (a : Euc d) :
    IsSmoothDensity (P.map (· + a)) (fun x ↦ p (x - a)) := by
  have hcd : ContDiff ℝ 1 (fun x : Euc d ↦ p (x - a)) :=
    hP.contDiff.comp (contDiff_id.sub contDiff_const)
  have hwd : P.map (· + a) = volume.withDensity (fun x ↦ ENNReal.ofReal (p (x - a))) := by
    have hm_add : Measurable (fun x : Euc d ↦ x + a) := measurable_add_const a
    ext A hA
    have hmap := Measure.map_apply (μ := P) hm_add hA
    change (P.map (fun x : Euc d ↦ x + a)) A = _
    rw [hmap, hP.withDensity_eq, withDensity_apply _ (hm_add hA),
      withDensity_apply _ hA, ← lintegral_indicator (hm_add hA), ← lintegral_indicator hA,
      ← lintegral_sub_right_eq_self (fun z ↦ ((fun x : Euc d ↦ x + a) ⁻¹' A).indicator
        (fun w ↦ ENNReal.ofReal (p w)) z) a]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ A <;> simp [hz, sub_add_cancel]
  have hgrad (x : Euc d) : gradient (fun y ↦ p (y - a)) x = gradient p (x - a) := by
    have hp_diff : Differentiable ℝ p := hP.contDiff.differentiable_one
    have hfp : HasFDerivAt p (InnerProductSpace.toDual ℝ (Euc d) (gradient p (x - a))) (x - a) :=
      hasGradientAt_iff_hasFDerivAt.1 (hp_diff (x - a)).hasGradientAt
    exact (hasGradientAt_iff_hasFDerivAt.2 ((hasFDerivAt_comp_sub a).2 hfp)).gradient
  have hint_grad : Integrable (fun x : Euc d ↦ ‖gradient (fun y ↦ p (y - a)) x‖) volume := by
    simpa only [hgrad] using hP.integrable_grad_norm.comp_sub_right a
  exact ⟨hcd, fun x ↦ hP.nonneg (x - a), hwd, hint_grad⟩

/-- Non-vacuity witness for `thm_blurred_tv_approximation` and `thm_blurred_tv_gap`: two distinct
smooth Gaussian distributions on `EuclideanSpace ℝ (Fin 1)` together with the Gaussian kernel and
bandwidth `h = 1` jointly satisfy all hypotheses and both bounds. -/
theorem thm_blurred_tv_approximation_witness :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P)
      (_ : IsProbabilityMeasure Q) (p q ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (h : ℝ),
      P ≠ Q ∧ IsSmoothDensity P p ∧ IsSmoothDensity Q q ∧ IsKernel 1 ψ ∧
        Integrable (fun ξ ↦ ‖ξ‖) (kernelMeasure ψ) ∧ 0 < h ∧
        probTvDist P (P ∗ scaledKernelMeasure ψ h) ≤
          (h / 2) * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) * (∫ x, ‖gradient p x‖ ∂volume) ∧
        0 ≤ probTvDist P Q - blurredTvDist P Q ψ h ∧
        probTvDist P Q - blurredTvDist P Q ψ h ≤
          (h / 2) * (∫ ξ, ‖ξ‖ ∂kernelMeasure ψ) *
            ((∫ x, ‖gradient p x‖ ∂volume) + (∫ x, ‖gradient q x‖ ∂volume)) := by
  let e₁ : Euc 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  let P : Measure (Euc 1) := kernelMeasure (gaussianKernel 1)
  let Q : Measure (Euc 1) := P.map (· + e₁)
  let ψ : Euc 1 → ℝ := gaussianKernel 1
  have hψ : IsKernel 1 ψ := isKernel_gaussianKernel 1
  have := hψ.isProbabilityMeasure_kernelMeasure
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const e₁).aemeasurable).2 inferInstance
  have hP_sm : IsSmoothDensity P ψ := isSmoothDensity_gaussianKernel 1
  have hQ_sm : IsSmoothDensity Q (fun x ↦ ψ (x - e₁)) := isSmoothDensity_map_add hP_sm e₁
  have hξ : Integrable (fun ξ ↦ ‖ξ‖) (kernelMeasure ψ) := integrable_norm_gaussianKernel 1
  have hPQ : P ≠ Q := by
    intro heq
    have hintP : ∫ x, x ∂P = 0 := by
      dsimp only [P]
      rw [kernelMeasure_gaussianKernel]
      exact ProbabilityTheory.integral_id_stdGaussian
    have hintQ : ∫ x, x ∂Q = e₁ := by
      dsimp only [Q, P]
      rw [integral_map (f := fun x : Euc 1 ↦ x) (measurable_add_const e₁).aemeasurable
          continuous_id.aestronglyMeasurable,
        kernelMeasure_gaussianKernel]
      have hid_int : Integrable (fun x : Euc 1 ↦ x) (stdGaussian (Euc 1)) :=
        ProbabilityTheory.isGaussian_stdGaussian.integrable_id
      rw [integral_add hid_int (integrable_const e₁), ProbabilityTheory.integral_id_stdGaussian,
        integral_const, probReal_univ, one_smul, zero_add]
    have h01 : (0 : Euc 1) = e₁ := by rw [← hintP, ← hintQ, heq]
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) h01
    simp [e₁] at h0
  obtain ⟨hgap0, hgap1⟩ := thm_blurred_tv_gap P Q hP_sm hQ_sm hψ hξ one_pos
  exact ⟨P, Q, inferInstance, hQ_prob, ψ, fun x ↦ ψ (x - e₁), ψ, 1, hPQ, hP_sm, hQ_sm, hψ, hξ,
    one_pos, thm_blurred_tv_approximation P hP_sm hψ hξ one_pos, hgap0, hgap1⟩

end SmoothApproximation

end Papers.arxiv_2602_05862
