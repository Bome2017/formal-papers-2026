module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_19336.Algorithm
public import Papers.arxiv_2604_19336.ConvexRegret
public import Papers.arxiv_2604_19336.StronglyConvexRegret
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.Strong

/-!
# Intended-Domain Non-Vacuity Witnesses for FedSEA

Provides joint intended-domain non-vacuity checks in `EuclideanSpace ℝ (Fin 2)` with shifted
symmetric Rademacher stochastic gradients, strictly positive gradient variance, spatial
heterogeneity, and temporal heterogeneity, verifying all hypotheses and conclusions of the tuned
convex and strongly convex `FedSEA` regret bounds on `Metric.closedBall 0 10`.

## Main declarations

* `Papers.arxiv_2604_19336.nonvacuity_convex_fedsea_euclid2`: joint intended-domain
  non-vacuity witness for `regret_bound_convex_tuned` on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2604_19336.nonvacuity_stronglyConvex_fedsea_euclid2`: joint intended-domain
  non-vacuity witness for `regret_bound_stronglyConvex_bounded_domain` on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Sanity checks for Theorem 1 and Theorem 2 of
`main.tex` (`arXiv:2604.19336v1`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section IntendedDomainNonVacuity

/-- Clamped stochastic linear multiplier keeping gradients Lipschitz and iterates inside the
closed ball of radius `10` in `EuclideanSpace ℝ (Fin 2)`. -/
def nvClamp (ξ : ℝ) : ℝ := max (-4) (min 4 ξ)

private lemma nvClamp_abs_le (ξ : ℝ) : |nvClamp ξ| ≤ 4 := by
  dsimp only [nvClamp]
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma continuous_nvClamp : Continuous nvClamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- First canonical unit vector in `EuclideanSpace ℝ (Fin 2)`. -/
def nvUnit0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private lemma nvUnit0_norm_eq : ‖nvUnit0‖ = 1 := by
  have hsq : ‖nvUnit0‖ ^ 2 = 1 := by
    rw [nvUnit0, EuclideanSpace.real_norm_sq_eq]
    simp [EuclideanSpace.single]
  nlinarith [norm_nonneg nvUnit0]

/-- Non-vacuity quadratic loss `f(x, ξ) = ‖x‖^2 / 2 - nvClamp ξ * ⟪x, nvUnit0⟫` on
`EuclideanSpace ℝ (Fin 2)`. -/
def nvLoss (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : ℝ :=
  ‖x‖ ^ 2 / 2 - nvClamp ξ * ⟪x, nvUnit0⟫

/-- Non-vacuity stochastic gradient `∇f(x, ξ) = x - nvClamp ξ • nvUnit0` on
`EuclideanSpace ℝ (Fin 2)`. -/
def nvGrad (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x - nvClamp ξ • nvUnit0

/-- Shifted symmetric Rademacher client data distribution at round `t` and client `m`:
mean shift `(if m = 0 then 1 else -1) + (if t = 0 then 0 else 1)`, generating nonzero spatial,
temporal, and stochastic gradient variance simultaneously. -/
def nvShift (t : ℕ) (m : Fin 2) : ℝ :=
  (if m = 0 then 1 else -1) + (if t = 0 then 0 else 1)

/-- Client data distribution `D_{t,m}` realized by pushing forward
`TauCeti.Probability.rademacherMeasure` along `r ↦ r + nvShift t m`. -/
def nvDist (t : ℕ) (m : Fin 2) : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.rademacherMeasure.map (fun r : ℝ ↦ r + nvShift t m), inferInstance⟩

private lemma nvShift_abs_le (t : ℕ) (m : Fin 2) : |nvShift t m| ≤ 2 := by
  dsimp only [nvShift]
  split_ifs <;> norm_num

private lemma nvClamp_add_nvShift_eq (t : ℕ) (m : Fin 2) {r : ℝ} (hr : r = -1 ∨ r = 1) :
    nvClamp (r + nvShift t m) = r + nvShift t m := by
  have h1 : |r + nvShift t m| ≤ 3 := by
    have hs := nvShift_abs_le t m
    rcases hr with rfl | rfl <;> rw [abs_le] at hs ⊢ <;> constructor <;> linarith
  rw [abs_le] at h1
  dsimp only [nvClamp]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma integral_nvDist_of_continuous (t : ℕ) (m : Fin 2) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ ξ, g ξ ∂(nvDist t m : Measure ℝ) =
      (1 / 2 : ℝ) * g (-1 + nvShift t m) + (1 / 2 : ℝ) * g (1 + nvShift t m) := by
  have hmeas : Measurable (fun r : ℝ ↦ r + nvShift t m) :=
    (continuous_id.add continuous_const).measurable
  have hae : AEStronglyMeasurable g (TauCeti.Probability.rademacherMeasure.map
      (fun r : ℝ ↦ r + nvShift t m)) :=
    hg.stronglyMeasurable.aestronglyMeasurable
  have heq : (nvDist t m : Measure ℝ) =
      TauCeti.Probability.rademacherMeasure.map (fun r : ℝ ↦ r + nvShift t m) := rfl
  rw [heq, integral_map hmeas.aemeasurable hae, TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul]

private lemma integral_nvClamp_nvDist (t : ℕ) (m : Fin 2) :
    ∫ ξ, nvClamp ξ ∂(nvDist t m : Measure ℝ) = nvShift t m := by
  rw [integral_nvDist_of_continuous t m continuous_nvClamp,
    nvClamp_add_nvShift_eq t m (Or.inl rfl), nvClamp_add_nvShift_eq t m (Or.inr rfl)]
  ring

private lemma nvGrad_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry nvGrad) := by
  have hcont : Continuous (Function.uncurry nvGrad) :=
    continuous_fst.sub ((continuous_nvClamp.comp continuous_snd).smul continuous_const)
  exact hcont.stronglyMeasurable

private lemma nvGrad_memLp (t : ℕ) (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    MemLp (nvGrad x) 2 (nvDist t m : Measure ℝ) := by
  have hcont : Continuous (nvGrad x) :=
    continuous_const.sub (continuous_nvClamp.smul continuous_const)
  refine MemLp.of_bound hcont.stronglyMeasurable.aestronglyMeasurable (‖x‖ + 4) ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  dsimp only [nvGrad]
  have h1 : ‖nvClamp ξ • nvUnit0‖ ≤ 4 := by
    rw [norm_smul, nvUnit0_norm_eq, mul_one, Real.norm_eq_abs]
    exact nvClamp_abs_le ξ
  exact (norm_sub_le _ _).trans (add_le_add_right h1 ‖x‖)

private lemma nvClamp_integrable (t : ℕ) (m : Fin 2) :
    Integrable nvClamp (nvDist t m : Measure ℝ) :=
  Integrable.of_bound continuous_nvClamp.stronglyMeasurable.aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun ξ ↦ by simpa only [Real.norm_eq_abs] using nvClamp_abs_le ξ)

private lemma nv_expectedLocalLoss_eq (t : ℕ) (m : Fin 2) :
    expectedLocalLoss nvLoss (nvDist t m) =
      fun x ↦ ‖x‖ ^ 2 / 2 - nvShift t m * ⟪x, nvUnit0⟫ := by
  funext x
  rw [expectedLocalLoss_def]
  have hint1 : Integrable (fun _ : ℝ ↦ ‖x‖ ^ 2 / 2) (nvDist t m : Measure ℝ) :=
    integrable_const _
  have hint2 : Integrable (fun ξ : ℝ ↦ nvClamp ξ * ⟪x, nvUnit0⟫) (nvDist t m : Measure ℝ) :=
    (nvClamp_integrable t m).mul_const ⟪x, nvUnit0⟫
  change ∫ ξ, (‖x‖ ^ 2 / 2 - nvClamp ξ * ⟪x, nvUnit0⟫) ∂(nvDist t m : Measure ℝ) = _
  rw [integral_sub hint1 hint2, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_mul_const, integral_nvClamp_nvDist]

private lemma nv_expectedLocalGrad_eq (t : ℕ) (m : Fin 2) :
    expectedLocalGrad nvGrad (nvDist t m) =
      fun x ↦ x - nvShift t m • nvUnit0 := by
  funext x
  rw [expectedLocalGrad_def]
  have hint1 : Integrable (fun _ : ℝ ↦ x) (nvDist t m : Measure ℝ) := integrable_const _
  have hint2 : Integrable (fun ξ : ℝ ↦ nvClamp ξ • nvUnit0) (nvDist t m : Measure ℝ) :=
    (nvClamp_integrable t m).smul_const nvUnit0
  change ∫ ξ, (x - nvClamp ξ • nvUnit0) ∂(nvDist t m : Measure ℝ) = _
  rw [integral_sub hint1 hint2, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_smul_const, integral_nvClamp_nvDist]

private lemma nvLoss_smooth (t : ℕ) (m : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (expectedLocalLoss nvLoss (nvDist t m))
      (expectedLocalGrad nvGrad (nvDist t m)) := by
  rw [nv_expectedLocalLoss_eq, nv_expectedLocalGrad_eq]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq
      (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt x
    have h2fn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ nvShift t m * ⟪z, nvUnit0⟫) =
        innerSL ℝ (nvShift t m • nvUnit0) := by
      funext z
      simp [real_inner_comm]
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ nvShift t m * ⟪z, nvUnit0⟫)
        (innerSL ℝ (nvShift t m • nvUnit0)) x := by
      rw [h2fn]
      exact (innerSL ℝ (nvShift t m • nvUnit0)).hasFDerivAt
    have hsub := h1.sub h2
    refine hsub.congr_fderiv ?_
    ext v
    simp
  · simp

private lemma nvLoss_strongConvex (t : ℕ) (m : Fin 2) :
    StrongConvexOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10) 1
      (expectedLocalLoss nvLoss (nvDist t m)) := by
  rw [nv_expectedLocalLoss_eq]
  have hsc : StrongConvexOn Set.univ (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * ‖x‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq 1
  refine ⟨convex_closedBall _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hq := hsc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hinner : ⟪a • x + b • y, nvUnit0⟫ = a * ⟪x, nvUnit0⟫ + b * ⟪y, nvUnit0⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [smul_eq_mul] at hq ⊢
  rw [hinner]
  linarith

private lemma nvLoss_convex (t : ℕ) (m : Fin 2) :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10)
      (expectedLocalLoss nvLoss (nvDist t m)) :=
  (nvLoss_strongConvex t m).convexOn fun _ ↦ by positivity

private lemma integral_nvClamp_sub_nvShift_sq (t : ℕ) (m : Fin 2) :
    ∫ ξ, (nvClamp ξ - nvShift t m) ^ 2 ∂(nvDist t m : Measure ℝ) = 1 := by
  have hc : Continuous (fun ξ : ℝ ↦ (nvClamp ξ - nvShift t m) ^ 2) :=
    (continuous_nvClamp.sub continuous_const).pow 2
  rw [integral_nvDist_of_continuous t m hc,
    nvClamp_add_nvShift_eq t m (Or.inl rfl), nvClamp_add_nvShift_eq t m (Or.inr rfl)]
  ring

private lemma nv_var_le_one (t : ℕ) (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ, ‖nvGrad x ξ - expectedLocalGrad nvGrad (nvDist t m) x‖ ^ 2
        ∂(nvDist t m : Measure ℝ) ≤ (1 : ℝ) ^ 2 := by
  rw [nv_expectedLocalGrad_eq]
  have hsub : ∀ ξ : ℝ, ‖nvGrad x ξ - (x - nvShift t m • nvUnit0)‖ ^ 2 =
      (nvClamp ξ - nvShift t m) ^ 2 := fun ξ ↦ by
    dsimp only [nvGrad]
    have hv : (x - nvClamp ξ • nvUnit0) - (x - nvShift t m • nvUnit0) =
        -(nvClamp ξ - nvShift t m) • nvUnit0 := by module
    rw [hv, norm_smul, nvUnit0_norm_eq, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hsub]
  rw [integral_nvClamp_sub_nvShift_sq]
  norm_num

private lemma nv_fGlobal_eq (t : ℕ) :
    expectedGlobalLoss (fun m ↦ expectedLocalLoss nvLoss (nvDist t m)) =
      fun x ↦ ‖x‖ ^ 2 / 2 - (if t = 0 then 0 else 1) * ⟪x, nvUnit0⟫ := by
  funext x
  rw [expectedGlobalLoss_def, Fin.sum_univ_two, nv_expectedLocalLoss_eq, nv_expectedLocalLoss_eq]
  dsimp only [nvShift]
  norm_num [Fin.ext_iff]
  split_ifs <;> ring

private lemma nv_gradGlobal_eq (t : ℕ) :
    expectedGlobalGrad (fun m ↦ expectedLocalGrad nvGrad (nvDist t m)) =
      fun x ↦ x - (if t = 0 then (0 : ℝ) else 1) • nvUnit0 := by
  funext x
  rw [expectedGlobalGrad_def, Fin.sum_univ_two, nv_expectedLocalGrad_eq, nv_expectedLocalGrad_eq]
  dsimp only [nvShift]
  have hfin : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [↓reduceIte, hfin]
  split_ifs <;> module

private lemma nv_timeStar_isMinOn (t : ℕ) :
    IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss nvLoss (nvDist t m))) Set.univ
      ((if t = 0 then (0 : ℝ) else 1) • nvUnit0) := by
  intro x _
  rw [nv_fGlobal_eq]
  set c : ℝ := if t = 0 then 0 else 1
  have hid : ‖x - c • nvUnit0‖ ^ 2 / 2 =
      (‖x‖ ^ 2 / 2 - c * ⟪x, nvUnit0⟫) -
        (‖c • nvUnit0‖ ^ 2 / 2 - c * ⟪c • nvUnit0, nvUnit0⟫) := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, nvUnit0_norm_eq]
    ring
  change ‖c • nvUnit0‖ ^ 2 / 2 - c * ⟪c • nvUnit0, nvUnit0⟫ ≤ ‖x‖ ^ 2 / 2 - c * ⟪x, nvUnit0⟫
  rw [← sub_nonneg, ← hid]
  positivity

private lemma nv_xClient_mem_closedBall (η : ℕ → ℝ) (hη0 : ∀ t, 0 ≤ η t) (hη1 : ∀ t, η t ≤ 1)
    (t : ℕ) (m : Fin 2) (ω : ℕ × Fin 2 → ℝ) :
    fedSeaClientIter nvGrad η 2 (0 : EuclideanSpace ℝ (Fin 2)) (fun s j ω' ↦ ω' (s, j)) t m ω ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
  induction t generalizing m with
  | zero =>
    rw [fedSeaClientIter_zero]
    exact Metric.mem_closedBall_self (by norm_num)
  | succ t ih =>
    let ξ : ℕ → Fin 2 → (ℕ × Fin 2 → ℝ) → ℝ := fun s j ω' ↦ ω' (s, j)
    let xC := fedSeaClientIter nvGrad η 2 (0 : EuclideanSpace ℝ (Fin 2)) ξ
    have hstep : ∀ j, xC t j ω - η t • nvGrad (xC t j ω) (ω (t, j)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
      intro j
      have hj : ‖xC t j ω‖ ≤ 10 := by
        simpa [xC, ξ, Metric.mem_closedBall, dist_zero_right] using ih j
      have h0 := hη0 t
      have h1 := hη1 t
      have heq : xC t j ω - η t • nvGrad (xC t j ω) (ω (t, j)) =
          (1 - η t) • xC t j ω + (η t * nvClamp (ω (t, j))) • nvUnit0 := by
        dsimp only [nvGrad]
        module
      rw [Metric.mem_closedBall, dist_zero_right, heq]
      have hn1 : ‖(1 - η t) • xC t j ω‖ ≤ (1 - η t) * 10 := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
        exact mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h1)
      have hn2 : ‖(η t * nvClamp (ω (t, j))) • nvUnit0‖ ≤ η t * 4 := by
        rw [norm_smul, nvUnit0_norm_eq, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (nvClamp_abs_le _) h0
      have htri := norm_add_le ((1 - η t) • xC t j ω) ((η t * nvClamp (ω (t, j))) • nvUnit0)
      linarith
    by_cases hmod : t % 2 = 0
    · rw [fedSeaClientIter_succ]
      simp only [hmod, ↓reduceIte, Fin.sum_univ_two]
      have hm := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10).midpoint_mem
        (hstep 0) (hstep 1)
      rw [midpoint_eq_smul_add, invOf_eq_inv] at hm
      exact hm
    · rw [fedSeaClientIter_succ]
      simp only [hmod, ↓reduceIte]
      exact hstep m

/-- Non-strongly-convex quadratic loss `f(x, ξ) = (x 0)^2 / 2 - nvClamp ξ * (x 0)` on
`EuclideanSpace ℝ (Fin 2)`. It is `1`-smooth and convex, yet flat along coordinate `1`, so it is
not `μ`-strongly convex on `Metric.closedBall 0 10` for any `μ > 0`. -/
def nvConvLoss (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : ℝ :=
  (x 0) ^ 2 / 2 - nvClamp ξ * x 0

/-- Stochastic gradient `∇f(x, ξ) = (x 0 - nvClamp ξ) • nvUnit0` of `nvConvLoss` on
`EuclideanSpace ℝ (Fin 2)`. -/
def nvConvGrad (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 - nvClamp ξ) • nvUnit0

private lemma nvConvGrad_stronglyMeasurable :
    StronglyMeasurable (Function.uncurry nvConvGrad) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
  have hcont : Continuous (Function.uncurry nvConvGrad) :=
    (h0.sub (continuous_nvClamp.comp continuous_snd)).smul continuous_const
  exact hcont.stronglyMeasurable

private lemma nvConvGrad_memLp (t : ℕ) (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    MemLp (nvConvGrad x) 2 (nvDist t m : Measure ℝ) := by
  have hcont : Continuous (nvConvGrad x) :=
    (continuous_const.sub continuous_nvClamp).smul continuous_const
  refine MemLp.of_bound hcont.stronglyMeasurable.aestronglyMeasurable (|x 0| + 4) ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  dsimp only [nvConvGrad]
  rw [norm_smul, nvUnit0_norm_eq, mul_one, Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add_right (nvClamp_abs_le ξ) |x 0|)

private lemma nvConv_expectedLocalLoss_eq (t : ℕ) (m : Fin 2) :
    expectedLocalLoss nvConvLoss (nvDist t m) =
      fun x ↦ (x 0) ^ 2 / 2 - nvShift t m * x 0 := by
  funext x
  rw [expectedLocalLoss_def]
  have hint1 : Integrable (fun _ : ℝ ↦ (x 0) ^ 2 / 2) (nvDist t m : Measure ℝ) :=
    integrable_const _
  have hint2 : Integrable (fun ξ : ℝ ↦ nvClamp ξ * x 0) (nvDist t m : Measure ℝ) :=
    (nvClamp_integrable t m).mul_const (x 0)
  change ∫ ξ, ((x 0) ^ 2 / 2 - nvClamp ξ * x 0) ∂(nvDist t m : Measure ℝ) = _
  rw [integral_sub hint1 hint2, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_mul_const, integral_nvClamp_nvDist]

private lemma nvConv_expectedLocalGrad_eq (t : ℕ) (m : Fin 2) :
    expectedLocalGrad nvConvGrad (nvDist t m) =
      fun x ↦ (x 0 - nvShift t m) • nvUnit0 := by
  funext x
  rw [expectedLocalGrad_def]
  have hfn : ∀ ξ : ℝ, nvConvGrad x ξ = (x 0 • nvUnit0) - (nvClamp ξ • nvUnit0) := fun ξ ↦ by
    dsimp only [nvConvGrad]
    rw [sub_smul]
  simp_rw [hfn]
  have hint1 : Integrable (fun _ : ℝ ↦ x 0 • nvUnit0) (nvDist t m : Measure ℝ) :=
    integrable_const _
  have hint2 : Integrable (fun ξ : ℝ ↦ nvClamp ξ • nvUnit0) (nvDist t m : Measure ℝ) :=
    (nvClamp_integrable t m).smul_const nvUnit0
  rw [integral_sub hint1 hint2, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_smul_const, integral_nvClamp_nvDist, sub_smul]

private lemma inner_nvUnit0_eq (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, nvUnit0⟫ = x 0 := by
  rw [nvUnit0, EuclideanSpace.inner_single_right]
  simp

private lemma nvConvLoss_smooth (t : ℕ) (m : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (expectedLocalLoss nvConvLoss (nvDist t m))
      (expectedLocalGrad nvConvGrad (nvDist t m)) := by
  rw [nvConv_expectedLocalLoss_eq, nvConv_expectedLocalGrad_eq]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (innerSL ℝ nvUnit0) x := by
      have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = innerSL ℝ nvUnit0 := by
        funext z
        simp only [innerSL_apply_apply]
        rw [real_inner_comm, inner_nvUnit0_eq]
      rw [hfn]
      exact (innerSL ℝ nvUnit0).hasFDerivAt
    have hq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - nvShift t m * u) (x 0 - nvShift t m) (x 0) := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (x 0) (x 0) := by
        simpa using ((hasDerivAt_pow 2 (x 0)).div_const 2)
      have h2 : HasDerivAt (fun u : ℝ ↦ nvShift t m * u) (nvShift t m) (x 0) := by
        simpa using (hasDerivAt_id (x 0)).const_mul (nvShift t m)
      exact h1.sub h2
    have hcomp := hq.comp_hasFDerivAt x hproj
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  · have hsub : (x 0 - nvShift t m) • nvUnit0 - (y 0 - nvShift t m) • nvUnit0 =
        (x 0 - y 0) • nvUnit0 := by
      rw [← sub_smul]
      congr 1
      ring
    rw [hsub, norm_smul, nvUnit0_norm_eq, mul_one, Real.norm_eq_abs, one_mul]
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
    exact hcoord

private lemma nvConvLoss_convex (t : ℕ) (m : Fin 2) :
    ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10)
      (expectedLocalLoss nvConvLoss (nvDist t m)) := by
  rw [nvConv_expectedLocalLoss_eq]
  refine ⟨convex_closedBall _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (a * x 0 + b * y 0) ^ 2 / 2 ≤ a * ((x 0) ^ 2 / 2) + b * ((y 0) ^ 2 / 2) := by
    have hdiff : a * ((x 0) ^ 2 / 2) + b * ((y 0) ^ 2 / 2) - (a * x 0 + b * y 0) ^ 2 / 2 =
        a * b * (x 0 - y 0) ^ 2 / 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 / 2 := by positivity
    linarith
  linarith

private lemma nvConvLoss_not_strongConvex (t : ℕ) (m : Fin 2) {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10) μ
        (expectedLocalLoss nvConvLoss (nvDist t m)) := by
  intro hsc
  rw [nvConv_expectedLocalLoss_eq] at hsc
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      dsimp only [e1]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg e1]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 :=
    Metric.mem_closedBall_self (by norm_num)
  have he1_mem : e1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
    rw [Metric.mem_closedBall, dist_zero_right, he1_norm]
    norm_num
  have hineq := hsc.2 h0_mem he1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have he10 : e1 0 = 0 := by simp [e1, EuclideanSpace.single]
  have hmid0 : (((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • e1) 0) = 0 := by
    simp [he10]
  have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e1‖ = 1 := by
    rw [zero_sub, norm_neg, he1_norm]
  simp only [hmid0, he10, PiLp.zero_apply, hnorm0, smul_eq_mul] at hineq
  norm_num at hineq
  linarith

private lemma nvConv_var_le_one (t : ℕ) (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ξ, ‖nvConvGrad x ξ - expectedLocalGrad nvConvGrad (nvDist t m) x‖ ^ 2
        ∂(nvDist t m : Measure ℝ) ≤ (1 : ℝ) ^ 2 := by
  rw [nvConv_expectedLocalGrad_eq]
  have hsub : ∀ ξ : ℝ, ‖nvConvGrad x ξ - (x 0 - nvShift t m) • nvUnit0‖ ^ 2 =
      (nvClamp ξ - nvShift t m) ^ 2 := fun ξ ↦ by
    dsimp only [nvConvGrad]
    have hv : (x 0 - nvClamp ξ) • nvUnit0 - (x 0 - nvShift t m) • nvUnit0 =
        -(nvClamp ξ - nvShift t m) • nvUnit0 := by
      rw [← sub_smul]
      congr 1
      ring
    rw [hv, norm_smul, nvUnit0_norm_eq, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hsub]
  rw [integral_nvClamp_sub_nvShift_sq]
  norm_num

private lemma nvConv_fGlobal_eq (t : ℕ) :
    expectedGlobalLoss (fun m ↦ expectedLocalLoss nvConvLoss (nvDist t m)) =
      fun x ↦ (x 0) ^ 2 / 2 - (if t = 0 then 0 else 1) * x 0 := by
  funext x
  rw [expectedGlobalLoss_def, Fin.sum_univ_two, nvConv_expectedLocalLoss_eq,
    nvConv_expectedLocalLoss_eq]
  dsimp only [nvShift]
  norm_num [Fin.ext_iff]
  split_ifs <;> ring

private lemma nvConv_gradGlobal_eq (t : ℕ) :
    expectedGlobalGrad (fun m ↦ expectedLocalGrad nvConvGrad (nvDist t m)) =
      fun x ↦ (x 0 - (if t = 0 then (0 : ℝ) else 1)) • nvUnit0 := by
  funext x
  rw [expectedGlobalGrad_def, Fin.sum_univ_two, nvConv_expectedLocalGrad_eq,
    nvConv_expectedLocalGrad_eq]
  dsimp only [nvShift]
  have hfin : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [↓reduceIte, hfin]
  split_ifs <;> module

private lemma nvConv_timeStar_isMinOn (t : ℕ) :
    IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss nvConvLoss (nvDist t m))) Set.univ
      ((if t = 0 then (0 : ℝ) else 1) • nvUnit0) := by
  intro x _
  rw [nvConv_fGlobal_eq]
  set c : ℝ := if t = 0 then 0 else 1
  have hc0 : (c • nvUnit0) 0 = c := by
    simp [nvUnit0, EuclideanSpace.single]
  change ((c • nvUnit0) 0) ^ 2 / 2 - c * (c • nvUnit0) 0 ≤ (x 0) ^ 2 / 2 - c * x 0
  rw [hc0]
  have hsq : 0 ≤ (x 0 - c) ^ 2 / 2 := by positivity
  linarith

private lemma nvConv_xClient_mem_closedBall (η : ℕ → ℝ) (hη0 : ∀ t, 0 ≤ η t)
    (hη1 : ∀ t, η t ≤ 1) (t : ℕ) (m : Fin 2) (ω : ℕ × Fin 2 → ℝ) :
    fedSeaClientIter nvConvGrad η 2 (0 : EuclideanSpace ℝ (Fin 2))
        (fun s j ω' ↦ ω' (s, j)) t m ω ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
  let ξ : ℕ → Fin 2 → (ℕ × Fin 2 → ℝ) → ℝ := fun s j ω' ↦ ω' (s, j)
  let xC := fedSeaClientIter nvConvGrad η 2 (0 : EuclideanSpace ℝ (Fin 2)) ξ
  have hcoord : ∀ s j, |xC s j ω 0| ≤ 10 ∧ xC s j ω 1 = 0 := by
    intro s
    induction s with
    | zero =>
      intro j
      change |(0 : ℝ)| ≤ 10 ∧ (0 : ℝ) = 0
      exact ⟨by norm_num, rfl⟩
    | succ s ih =>
      have hstep : ∀ j, |((xC s j ω - η s • nvConvGrad (xC s j ω) (ω (s, j))) 0)| ≤ 10 ∧
          ((xC s j ω - η s • nvConvGrad (xC s j ω) (ω (s, j))) 1) = 0 := by
        intro j
        have h0s := hη0 s
        have h1s := hη1 s
        have hxj := (ih j).1
        have hyj := (ih j).2
        have hu0 : nvUnit0 0 = 1 := by simp [nvUnit0, EuclideanSpace.single]
        have hu1 : nvUnit0 1 = 0 := by simp [nvUnit0, EuclideanSpace.single]
        constructor
        · have heq0 : (xC s j ω - η s • nvConvGrad (xC s j ω) (ω (s, j))) 0 =
              (1 - η s) * xC s j ω 0 + η s * nvClamp (ω (s, j)) := by
            simp only [PiLp.sub_apply, PiLp.smul_apply, nvConvGrad, hu0, smul_eq_mul]
            ring
          rw [heq0]
          have htri := abs_add_le ((1 - η s) * xC s j ω 0) (η s * nvClamp (ω (s, j)))
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1s), abs_mul, abs_of_nonneg h0s] at htri
          have hc := nvClamp_abs_le (ω (s, j))
          nlinarith
        · simp only [PiLp.sub_apply, PiLp.smul_apply, nvConvGrad, hu1, smul_eq_mul, mul_zero,
            sub_zero, hyj]
      intro j
      by_cases hmod : s % 2 = 0
      · dsimp only [xC]
        rw [fedSeaClientIter_succ]
        simp only [hmod, ↓reduceIte, Fin.sum_univ_two, Nat.cast_ofNat]
        have ha := hstep 0
        have hb := hstep 1
        constructor
        · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
          have htri := abs_add_le
            ((xC s 0 ω - η s • nvConvGrad (xC s 0 ω) (ω (s, 0))) 0)
            ((xC s 1 ω - η s • nvConvGrad (xC s 1 ω) (ω (s, 1))) 0)
          dsimp only [xC] at htri ha hb
          linarith
        · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          dsimp only [xC] at ha hb
          rw [ha.2, hb.2]
          ring
      · dsimp only [xC]
        rw [fedSeaClientIter_succ]
        simp only [hmod, ↓reduceIte]
        exact hstep j
  have hc := hcoord t m
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖xC t m ω‖ ^ 2 ≤ 10 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hc.2]
    have h0sq : (xC t m ω 0) ^ 2 ≤ 10 ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (xC t m ω 0)]) hc.1
    nlinarith
  nlinarith [norm_nonneg (xC t m ω)]

/-- Joint intended-domain non-vacuity witness for the tuned smooth convex regret bound on
`EuclideanSpace ℝ (Fin 2)`: exhibits a concrete `2`-client, `τ = 2`, `T = 4`, `L = 1`-smooth
convex `FedSEA` instance whose expected local losses are genuinely non-strongly-convex (failing
`StrongConvexOn X μ` for every `μ > 0`), with shifted Rademacher noise (`nvDist`), strictly
positive gradient variance, spatial heterogeneity, and temporal heterogeneity, and horizon
iterate membership inside `Metric.closedBall 0 10`. -/
theorem nonvacuity_convex_fedsea_euclid2 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
    let fG := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss nvConvLoss (nvDist t m))
    let gL := fun t m ↦ expectedLocalGrad nvConvGrad (nvDist t m)
    let gG := fun t ↦ expectedGlobalGrad (gL t)
    let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
    let xStar : EuclideanSpace ℝ (Fin 2) := nvUnit0
    let xTimeStar : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (if t = 0 then (0 : ℝ) else 1) • nvUnit0
    let η := tunedConvexStepSize 1 2 2 1 4 (avgGradVarianceSq σ 4)
      (avgSpatialHeterogeneitySq gL gG X 4) (avgTemporalHeterogeneitySq fG xStar xTimeStar 4)
    (∀ μ > 0, ∀ t m, ¬ StrongConvexOn X μ (expectedLocalLoss nvConvLoss (nvDist t m))) ∧
      0 < avgGradVarianceSq σ 4 ∧
      0 < avgSpatialHeterogeneitySq gL gG X 4 ∧
      0 < avgTemporalHeterogeneitySq fG xStar xTimeStar 4 ∧
      expectedRegret (seaProductMeasure 2 nvDist) fG
        (fedSeaClientIter nvConvGrad (fun _ ↦ η) 2 0 fun t m ω ↦ ω (t, m)) xStar 4 ≤
        4 * 1 * Real.sqrt (4 * (avgGradVarianceSq σ 4 / 2 +
          1 * avgTemporalHeterogeneitySq fG xStar xTimeStar 4)) +
        22 * 1 * 1 ^ 2 * 2 * (2 : ℝ) ^ 2 +
        2 * (1 ^ 4 * (4 * 1 * ((2 : ℝ) - 1) ^ 2 *
          avgSpatialHeterogeneitySq gL gG X 4)) ^ (1 / 3 : ℝ) := by
  intro X fG gL gG σ xStar xTimeStar η
  have hσ_eq : avgGradVarianceSq σ 4 = 1 := by
    simp [avgGradVarianceSq_def, σ]
  have hζ_pos : 0 < avgSpatialHeterogeneitySq gL gG X 4 := by
    rw [avgSpatialHeterogeneitySq_def]
    have h0 : spatialHeterogeneitySq gL gG X 0 = 1 := by
      rw [spatialHeterogeneitySq_def]
      have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
          (2 : ℝ)⁻¹ * ∑ m : Fin 2, ‖gL 0 m x - gG 0 x‖ ^ 2 = 1 := by
        intro x
        dsimp only [gL, gG]
        rw [nvConv_gradGlobal_eq, Fin.sum_univ_two, nvConv_expectedLocalGrad_eq,
          nvConv_expectedLocalGrad_eq]
        simp only [nvShift, ↓reduceIte, add_zero, sub_zero]
        have hfin : ((1 : Fin 2) = 0) ↔ False := by decide
        simp only [hfin, ↓reduceIte]
        have hsub0 : (x 0 - 1) • nvUnit0 - x 0 • nvUnit0 = (-1 : ℝ) • nvUnit0 := by module
        have hsub1 : (x 0 - -1) • nvUnit0 - x 0 • nvUnit0 = (1 : ℝ) • nvUnit0 := by module
        rw [hsub0, hsub1, norm_smul, norm_smul, nvUnit0_norm_eq]
        norm_num
      have himg : ((fun z ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ m : Fin 2,
          ‖gL 0 m z - gG 0 z‖ ^ 2) '' X) = {(1 : ℝ)} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, _, rfl⟩
          exact hpt x
        · rintro rfl
          exact ⟨0, Metric.mem_closedBall_self (by norm_num), hpt 0⟩
      rw [himg, csSup_singleton]
    have hnn : ∀ t, 0 ≤ spatialHeterogeneitySq gL gG X t := fun t ↦
      spatialHeterogeneitySq_nonneg gL gG ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ t
    have hsum_pos : 1 ≤ ∑ t ∈ Finset.range 4, spatialHeterogeneitySq gL gG X t := by
      calc (1 : ℝ) = spatialHeterogeneitySq gL gG X 0 := h0.symm
        _ ≤ ∑ t ∈ Finset.range 4, spatialHeterogeneitySq gL gG X t :=
            Finset.single_le_sum (fun t _ ↦ hnn t) (by decide)
    have h4 : (0 : ℝ) < 4⁻¹ := by norm_num
    nlinarith
  have hK_pos : 0 < avgTemporalHeterogeneitySq fG xStar xTimeStar 4 := by
    rw [avgTemporalHeterogeneitySq_def]
    have h0 : temporalHeterogeneitySq fG xStar xTimeStar 0 = 1 / 2 := by
      rw [temporalHeterogeneitySq_def]
      dsimp only [fG, xStar, xTimeStar]
      rw [nvConv_fGlobal_eq]
      simp [nvUnit0, EuclideanSpace.single]
    have hnn : ∀ t, 0 ≤ temporalHeterogeneitySq fG xStar xTimeStar t := fun t ↦
      temporalHeterogeneitySq_nonneg fG (Set.mem_univ xStar) nvConv_timeStar_isMinOn t
    have hsum_pos : (1 / 2 : ℝ) ≤
        ∑ t ∈ Finset.range 4, temporalHeterogeneitySq fG xStar xTimeStar t := by
      calc (1 / 2 : ℝ) = temporalHeterogeneitySq fG xStar xTimeStar 0 := h0.symm
        _ ≤ ∑ t ∈ Finset.range 4, temporalHeterogeneitySq fG xStar xTimeStar t :=
            Finset.single_le_sum (fun t _ ↦ hnn t) (by decide)
    nlinarith
  have hxStar_mem : xStar ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [xStar, nvUnit0_norm_eq]
  have hx0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - xStar‖ ≤ 1 := by
    simp [xStar, nvUnit0_norm_eq]
  have hη0 : 0 ≤ η := (tunedConvexStepSize_pos 1 2 2 1 4 _ _ _).le
  have hη1 : η ≤ 1 := by
    have h16 := sixteen_mul_lipschitz_mul_tunedConvexStepSize_le_one zero_le_one 2
      (by norm_num : 1 ≤ 2) 1 4 (avgGradVarianceSq σ 4)
      (avgSpatialHeterogeneitySq gL gG X 4) (avgTemporalHeterogeneitySq fG xStar xTimeStar 4)
    change 16 * 1 * η ≤ 1 at h16
    linarith
  have hreg := regret_bound_convex_tuned nvConvLoss nvConvGrad nvDist σ 2 0
    (by norm_num : 1 ≤ 2) nvConvGrad_stronglyMeasurable nvConvGrad_memLp nvConv_var_le_one
    nvConvLoss_smooth nvConvLoss_convex Metric.isBounded_closedBall (convex_closedBall _ _)
    zero_lt_one xStar hxStar_mem hx0 xTimeStar nvConv_timeStar_isMinOn 4 (by norm_num)
    (fun t _ m ω ↦ nvConv_xClient_mem_closedBall (fun _ ↦ η) (fun _ ↦ hη0) (fun _ ↦ hη1) t m ω)
  exact ⟨fun μ hμ t m ↦ nvConvLoss_not_strongConvex t m hμ, by linarith, hζ_pos, hK_pos, hreg⟩

/-- Joint intended-domain non-vacuity witness for the bounded-domain smooth strongly convex regret
bound on `EuclideanSpace ℝ (Fin 2)`: exhibits a concrete `2`-client, `τ = 2`, `T = 4`, `L = 1`,
`μ = 1` strongly convex `FedSEA` instance with shifted step size `η_t = 2 / (t + 8)` (`s = 7`) and
domain `Metric.closedBall 0 10`, verifying strictly positive variance, spatial heterogeneity, and
temporal heterogeneity alongside the regret bound. -/
theorem nonvacuity_stronglyConvex_fedsea_euclid2 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
    let fG := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss nvLoss (nvDist t m))
    let gL := fun t m ↦ expectedLocalGrad nvGrad (nvDist t m)
    let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
    let xStar : EuclideanSpace ℝ (Fin 2) := nvUnit0
    let xTimeStar : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (if t = 0 then (0 : ℝ) else 1) • nvUnit0
    let η : ℕ → ℝ := fun t ↦ 2 / ((1 : ℝ) * ((t : ℝ) + (7 : ℝ) + 1))
    0 < maxGradVarianceSq σ 4 ∧
      0 < maxSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X 4 ∧
      0 < maxTemporalHeterogeneitySq fG xStar xTimeStar 4 ∧
      expectedRegret (seaProductMeasure 2 nvDist) fG
        (fedSeaClientIter nvGrad η 2 0 fun t m ω ↦ ω (t, m)) xStar 4 ≤
        (20 * maxGradVarianceSq σ 4 / (2 * 1) +
          8 * 1 * maxTemporalHeterogeneitySq fG xStar xTimeStar 4 / 1) * (1 + Real.log 4) +
        (208 * 1 ^ 2 * ((2 : ℝ) - 1) / 1 ^ 3) * maxGradVarianceSq σ 4 +
        (1512 * 1 ^ 2 * (2 : ℝ) ^ 2 / 1 ^ 3) *
          (maxSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X 4 +
            1 * maxTemporalHeterogeneitySq fG xStar xTimeStar 4) +
        (1 * (7 : ℝ) / 2 +
          8 * 1 ^ 2 / 1 * (1 + Real.log (thresholdTimeStronglyConvex 1 1 2)) +
          288 * 1 ^ 4 * ((2 : ℝ) - 1) ^ 2 / 1 ^ 3) * 20 ^ 2 := by
  intro X fG gL σ xStar xTimeStar η
  have hσ_pos : 0 < maxGradVarianceSq σ 4 := by
    have h0 := gradVarianceSq_le_max σ (T := 4) (t := 0) (by decide)
    have hval : (2 : ℝ)⁻¹ * ∑ m : Fin 2, (σ 0 m) ^ 2 = 1 := by simp [σ]
    linarith
  have hζ_pos : 0 < maxSpatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X 4 := by
    have h0 := spatialHeterogeneitySq_le_max gL (fun t ↦ expectedGlobalGrad (gL t)) X (T := 4)
      (t := 0) (by decide)
    have hval : spatialHeterogeneitySq gL (fun t ↦ expectedGlobalGrad (gL t)) X 0 = 1 := by
      rw [spatialHeterogeneitySq_def]
      have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
          (2 : ℝ)⁻¹ * ∑ m : Fin 2, ‖gL 0 m x - expectedGlobalGrad (gL 0) x‖ ^ 2 = 1 := by
        intro x
        dsimp only [gL]
        rw [nv_gradGlobal_eq, Fin.sum_univ_two, nv_expectedLocalGrad_eq, nv_expectedLocalGrad_eq]
        simp [nvShift, nvUnit0_norm_eq]
        norm_num
      have himg : ((fun z ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ m : Fin 2,
          ‖gL 0 m z - expectedGlobalGrad (gL 0) z‖ ^ 2) '' X) = {(1 : ℝ)} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, _, rfl⟩
          exact hpt x
        · rintro rfl
          exact ⟨0, Metric.mem_closedBall_self (by norm_num), hpt 0⟩
      rw [himg, csSup_singleton]
    linarith
  have hK_pos : 0 < maxTemporalHeterogeneitySq fG xStar xTimeStar 4 := by
    have h0 := temporalHeterogeneitySq_le_max fG xStar xTimeStar (T := 4) (t := 0) (by decide)
    have hval : temporalHeterogeneitySq fG xStar xTimeStar 0 = 1 / 2 := by
      rw [temporalHeterogeneitySq_def]
      dsimp only [fG, xStar, xTimeStar]
      rw [nv_fGlobal_eq]
      simp [nvUnit0_norm_eq]
    linarith
  have hxStar_mem : xStar ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [xStar, nvUnit0_norm_eq]
  have hxTimeStar_mem : ∀ t, xTimeStar t ∈ X := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [xTimeStar]
    split_ifs
    · norm_num
    · simp [nvUnit0_norm_eq]
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ (20 : ℝ) := fun x hx y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    exact (norm_sub_le x y).trans (by linarith)
  have hη0 : ∀ t, 0 ≤ η t := fun t ↦ by dsimp only [η]; positivity
  have hη1 : ∀ t, η t ≤ 1 := fun t ↦ by
    dsimp only [η]
    rw [div_le_one (by positivity)]
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hreg := regret_bound_stronglyConvex_bounded_domain nvLoss nvGrad nvDist σ 2 0
    (by norm_num : 1 ≤ 4) (by norm_num : 1 ≤ 2) zero_lt_one nvLoss_strongConvex nvLoss_smooth
    nvGrad_stronglyMeasurable nvGrad_memLp nv_var_le_one Metric.isBounded_closedBall
    (convex_closedBall _ _) hdiam 7 (by norm_num)
    (fun t _ m ω ↦ nv_xClient_mem_closedBall η hη0 hη1 t m ω) xStar hxStar_mem
    xTimeStar hxTimeStar_mem nv_timeStar_isMinOn
  exact ⟨hσ_pos, hζ_pos, hK_pos, hreg⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2604_19336
