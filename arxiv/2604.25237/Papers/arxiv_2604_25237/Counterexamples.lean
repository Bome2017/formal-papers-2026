module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2604_25237.BiasAndVariance
public import Papers.arxiv_2604_25237.CounterexampleMoments
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Generalized Context-Aware LPR: Counterexample 2 (Consistency Failure Without Compact Support)

This module constructs **Counterexample 2**, showing that the standing regularity assumptions of
Section 5.1 (`IsDesignSmoothAt`, `IsObservationRegressionModel`, `IsEuclideanKernelRegular`,
`IsContextKernelRegularAt`, `IsContextWeightPositiveAt`, and `IsResidualMomentRegularAt`) do not
imply consistency in probability of the unmodified local-constant estimator `m̂_n(0)` when the
Euclidean base kernel `K_0` lacks compact support.

Specifically, for `d = 1`, `p = 0`, the positive rational kernel
`rationalKernel t = (2 / π) (1 + t_0^2)^{-2}` (having finite moments through order `p + 2 = 2`
and nonsingular `M_0`, but `¬ HasCompactSupport rationalKernel`), `Uniform(-1, 1)` design,
bandwidth `H_n = (n + 2)^{-1/3} I_1`, and noiseless regression function
`ce2MeanFn u = (1 - |u_0|)^{-4} 1_{3/4 ≤ |u_0| < 1}`, every standing Section 5.1 assumption holds
at `x★ = 0`, `m_W(0; 0) = 0`, yet `m̂_n(0)` fails to converge in probability to `0`.

See `Papers/arxiv-2604.25237/CounterexampleMoments.lean` for Counterexample 1 and
`README.md#formalization-notes` for mathematical discussion.

## Main declarations

- `Papers.«arxiv-2604.25237».rationalKernel`, `Papers.«arxiv-2604.25237».ce2_kernel_regular`:
  positive rational kernel lacking compact support while satisfying `IsEuclideanKernelRegular` for
  `p = 0` and `counterexampleBandwidth`.
- `Papers.«arxiv-2604.25237».ce2Measure`, `Papers.«arxiv-2604.25237».ce2Kernel`,
  `Papers.«arxiv-2604.25237».ce2X`, `Papers.«arxiv-2604.25237».ce2MeanFn`,
  `Papers.«arxiv-2604.25237».ce2Y`, `Papers.«arxiv-2604.25237».ce2CondKernelX`,
  `Papers.«arxiv-2604.25237».ce2CondKernelY`, `Papers.«arxiv-2604.25237».ce2CondKernel`:
  Counterexample 2 data-generating process and noiseless local-constant kernel setup.
- `Papers.«arxiv-2604.25237».ce2_smoothedMean_zero`, `Papers.«arxiv-2604.25237».ce2_assumptions`:
  verification that `m_W(0; 0) = 0` and all Section 5.1 assumptions hold (without compact support).
- `Papers.«arxiv-2604.25237».ce2_not_tendstoInMeasure`:
  disproof of convergence in probability `¬ TendstoInMeasure ... m̂_n(0) ... m_W(0; 0)`.

## Source correspondence

- Section 5.1 (`gclpr.tex:331-393`, `\label{ass:data}`–`\label{ass:variance_moment}`)
- Section 5.2 (`gclpr.tex:494, 498-503`, `\label{cor:mw_consistency}`)
- Appendix A.4 (`gclpr.tex:975-978`)
-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix ENNReal

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)

/-! ### Positive rational base kernel (`p = 0`, `d = 1`) -/

/-- Positive rational base kernel `K_0(t) = (2 / π) (1 + t_0^2)^{-2}` on `ℝ^1`, which has finite
moments up to order `2` and nonsingular `M_0` but lacks compact support. -/
noncomputable def rationalKernel (t : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (2 / Real.pi) * ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹

lemma rationalKernel_def :
    rationalKernel = fun t : EuclideanSpace ℝ (Fin 1) ↦
      (2 / Real.pi) * ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹ := by rfl

@[simp]
lemma rationalKernel_apply (t : EuclideanSpace ℝ (Fin 1)) :
    rationalKernel t = (2 / Real.pi) * ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹ := by rfl

private lemma rationalKernel_pos (t : E₁) : 0 < rationalKernel t := by
  rw [rationalKernel_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < (1 + (t.ofLp 0) ^ 2) ^ 2 := by positivity
  positivity

private lemma rationalKernel_nonneg (t : E₁) : 0 ≤ rationalKernel t :=
  (rationalKernel_pos t).le

private lemma rationalKernel_le_two_div_pi (t : E₁) :
    rationalKernel t ≤ 2 / Real.pi := by
  rw [rationalKernel_apply]
  have h1 : (1 : ℝ) ≤ (1 + (t.ofLp 0) ^ 2) ^ 2 := by
    have hbase : 1 ≤ 1 + (t.ofLp 0) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    nlinarith
  have hinv : ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hcoeff : 0 ≤ 2 / Real.pi := by positivity
  simpa using mul_le_mul_of_nonneg_left hinv hcoeff

private lemma rationalKernel_even (t : E₁) :
    rationalKernel (-t) = rationalKernel t := by
  simp [rationalKernel_apply]

private lemma continuous_rationalKernel : Continuous rationalKernel := by
  have hden : Continuous (fun t : E₁ ↦ (1 + (t.ofLp 0) ^ 2) ^ 2) :=
    (continuous_const.add (continuous_ofLp₀.pow 2)).pow 2
  have hne : ∀ t : E₁, (1 + (t.ofLp 0) ^ 2) ^ 2 ≠ 0 := fun t ↦ by positivity
  rw [rationalKernel_def]
  exact continuous_const.mul (Continuous.inv₀ hden hne)

private lemma not_hasCompactSupport_rationalKernel : ¬ HasCompactSupport rationalKernel := by
  intro hComp
  have hSupp : Function.support rationalKernel = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ (rationalKernel_pos t).ne'
  have hTsupp : tsupport rationalKernel = Set.univ := by
    rw [tsupport, hSupp, closure_univ]
  have hBdd : Bornology.IsBounded (Set.univ : Set E₁) := by
    simpa [hTsupp] using hComp.isBounded
  rcases hBdd.subset_closedBall (0 : E₁) with ⟨R, hR⟩
  have hmem := hR (Set.mem_univ (toE₁ (max R 0 + 1)))
  rw [Metric.mem_closedBall, dist_zero_right, norm_e₁, toE₁_ofLp,
    abs_of_pos (by positivity)] at hmem
  linarith [le_max_left R 0]

private noncomputable def rationalAntideriv (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.arctan r + r / (1 + r ^ 2))

private lemma hasDerivAt_rationalAntideriv (r : ℝ) :
    HasDerivAt rationalAntideriv (((1 + r ^ 2) ^ 2)⁻¹) r := by
  have h1 : HasDerivAt Real.arctan (1 / (1 + r ^ 2)) r := Real.hasDerivAt_arctan r
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    have hpow := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)
    convert hpow using 1
    ring
  have hne : 1 + r ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2))
      ((1 * (1 + r ^ 2) - r * (2 * r)) / (1 + r ^ 2) ^ 2) r :=
    (hasDerivAt_id r).div hden hne
  have hsum := (h1.add h2).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 / (1 + r ^ 2) +
      (1 * (1 + r ^ 2) - r * (2 * r)) / (1 + r ^ 2) ^ 2) = ((1 + r ^ 2) ^ 2)⁻¹ := by
    field_simp [hne]
    ring
  rw [hval] at hsum
  exact hsum

private lemma integrable_inv_one_add_sq_sq :
    Integrable (fun r : ℝ ↦ ((1 + r ^ 2) ^ 2)⁻¹) volume := by
  have hCont : Continuous (fun r : ℝ ↦ ((1 + r ^ 2) ^ 2)⁻¹) :=
    Continuous.inv₀ ((continuous_const.add (continuous_pow 2)).pow 2) (fun r ↦ by positivity)
  refine integrable_inv_one_add_sq.mono' hCont.aestronglyMeasurable ?_
  filter_upwards with r
  have h1 : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ 2 := by
    have hbase : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
    nlinarith
  have hpos : 0 < 1 + r ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hpos h1

private lemma integral_inv_one_add_sq_sq :
    ∫ r : ℝ, ((1 + r ^ 2) ^ 2)⁻¹ = Real.pi / 2 := by
  have hFTC : ∀ R : ℝ,
      ∫ r in (-R)..R, ((1 + r ^ 2) ^ 2)⁻¹ = rationalAntideriv R - rationalAntideriv (-R) := by
    intro R
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_rationalAntideriv r) ?_
    have hCont : Continuous (fun r : ℝ ↦ ((1 + r ^ 2) ^ 2)⁻¹) :=
      Continuous.inv₀ ((continuous_const.add (continuous_pow 2)).pow 2) (fun r ↦ by positivity)
    exact hCont.intervalIntegrable _ _
  have hIntTend : Tendsto (fun R : ℝ ↦ ∫ r in (-R)..R, ((1 + r ^ 2) ^ 2)⁻¹) atTop
      (𝓝 (∫ r : ℝ, ((1 + r ^ 2) ^ 2)⁻¹)) :=
    intervalIntegral_tendsto_integral integrable_inv_one_add_sq_sq
      tendsto_neg_atTop_atBot tendsto_id
  have hDiffEq : ∀ R : ℝ,
      rationalAntideriv R - rationalAntideriv (-R) = Real.arctan R + R / (1 + R ^ 2) := by
    intro R
    simp only [rationalAntideriv, Real.arctan_neg, neg_sq]
    ring
  have hDivZero : Tendsto (fun R : ℝ ↦ R / (1 + R ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero'
      (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR ↦ div_nonneg (by linarith) (by positivity))
      ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    have hle : R ^ 2 ≤ 1 + R ^ 2 := le_add_of_nonneg_left zero_le_one
    calc
      R / (1 + R ^ 2) ≤ R / R ^ 2 :=
        div_le_div_of_nonneg_left hRpos.le (sq_pos_of_pos hRpos) hle
      _ = R⁻¹ := by field_simp [hRpos.ne']
  have hArctan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1
  have hLim : Tendsto (fun R : ℝ ↦ rationalAntideriv R - rationalAntideriv (-R)) atTop
      (𝓝 (Real.pi / 2)) := by
    simp_rw [hDiffEq]
    simpa using hArctan.add hDivZero
  exact tendsto_nhds_unique (hIntTend.congr (fun R ↦ hFTC R)) hLim

private lemma rationalKernel_integral_one :
    ∫ t : E₁, rationalKernel t = 1 := by
  have hEq : rationalKernel = fun t : E₁ ↦ (2 / Real.pi) * ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹ :=
    rationalKernel_def
  rw [hEq, integral_e₁ (fun r : ℝ ↦ (2 / Real.pi) * ((1 + r ^ 2) ^ 2)⁻¹),
    integral_const_mul, integral_inv_one_add_sq_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma integrable_rationalKernel_moment (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun t : E₁ ↦ ‖t‖ ^ k * rationalKernel t) volume := by
  have hBase : Integrable (fun t : E₁ ↦ (2 / Real.pi) * (1 + (t.ofLp 0) ^ 2)⁻¹) volume := by
    have hComp : Integrable (fun t : E₁ ↦ (1 + (t.ofLp 0) ^ 2)⁻¹) volume := by
      have hm := (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1))
      have he : (fun t : E₁ ↦ (1 + (t.ofLp 0) ^ 2)⁻¹) =
          (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
      rw [he]
      exact (hm.integrable_comp_emb (TauCeti.measurableEmbedding_euclideanSpace_proj 0)).mpr
        integrable_inv_one_add_sq
    exact hComp.const_mul (2 / Real.pi)
  refine hBase.mono'
    (((continuous_norm.pow k).mul continuous_rationalKernel).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  have hnn : 0 ≤ ‖t‖ ^ k * rationalKernel t :=
    mul_nonneg (pow_nonneg (norm_nonneg t) k) (rationalKernel_nonneg t)
  rw [Real.norm_of_nonneg hnn, norm_e₁, rationalKernel_apply]
  have hPow : |t.ofLp 0| ^ k ≤ 1 + (t.ofLp 0) ^ 2 := by
    interval_cases k
    · simpa using le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg (t.ofLp 0))
    · have hsq : 0 ≤ (|t.ofLp 0| - 1 / 2) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at hsq
      linarith
    · simp [sq_abs]
  have hden_pos : 0 < 1 + (t.ofLp 0) ^ 2 := by positivity
  calc
    |t.ofLp 0| ^ k * ((2 / Real.pi) * ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹)
      ≤ (1 + (t.ofLp 0) ^ 2) * ((2 / Real.pi) * ((1 + (t.ofLp 0) ^ 2) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = (2 / Real.pi) * (1 + (t.ofLp 0) ^ 2)⁻¹ := by
        field_simp [hden_pos.ne']

private lemma multiIndex_one_zero_eq_zero (α : MultiIndex 1 0) :
    α = zeroMultiIndex 1 0 := by
  ext j
  have hle : α.exp j ≤ 0 := α.exp_le j
  simp [zeroMultiIndex_exp, Nat.eq_zero_of_le_zero hle]

private instance instUniqueMultiIndexOneZero : Unique (MultiIndex 1 0) where
  default := zeroMultiIndex 1 0
  uniq := multiIndex_one_zero_eq_zero

private lemma isUnit_det_M0_rational :
    IsUnit (kernelMomentMatrix 1 0 rationalKernel).det := by
  rw [Matrix.det_unique]
  simp only [kernelMomentMatrix_apply, default, monomialBasis_zero_index, one_mul]
  rw [rationalKernel_integral_one]
  exact isUnit_one

/-- `¬ HasCompactSupport rationalKernel` together with `IsEuclideanKernelRegular 0` for
`rationalKernel` and `counterexampleBandwidth`. -/
theorem ce2_kernel_regular :
    ¬ HasCompactSupport rationalKernel ∧
      IsEuclideanKernelRegular 0 rationalKernel counterexampleBandwidth where
  left := not_hasCompactSupport_rationalKernel
  right :=
    { measurable_K₀ := continuous_rationalKernel.measurable
      nonneg_K₀ := rationalKernel_nonneg
      even_K₀ := rationalKernel_even
      integrable_moment := fun k hk ↦ integrable_rationalKernel_moment k hk
      integral_eq_one := rationalKernel_integral_one
      posDef_H := posDef_counterexampleBandwidth
      tendsto_opNorm_zero := tendsto_bandwidthOpNorm_counterexampleBandwidth
      tendsto_nh_top := tendsto_nh_top_counterexampleBandwidth
      integrable_M₀ := fun α γ ↦ by
        rw [multiIndex_one_zero_eq_zero α, multiIndex_one_zero_eq_zero γ]
        simpa [monomialBasis_zero_index] using integrable_rationalKernel_moment 0 (by omega)
      integrable_Ω₀ := fun α γ ↦ by
        rw [multiIndex_one_zero_eq_zero α, multiIndex_one_zero_eq_zero γ]
        simp only [monomialBasis_zero_index, one_mul]
        have hInt0 : Integrable rationalKernel volume := by
          simpa only [pow_zero, one_mul] using integrable_rationalKernel_moment 0 (by omega)
        refine (hInt0.const_mul (2 / Real.pi)).mono'
          (continuous_rationalKernel.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (rationalKernel_le_two_div_pi t)
          (rationalKernel_nonneg t)
      isUnit_det_M₀ := isUnit_det_M0_rational }

/-! ### Counterexample 2 setup and verification of Section 5.1 assumptions -/

/-- Canonical i.i.d. `Uniform(-1, 1)` probability measure on `ℕ → ℝ` for Counterexample 2. -/
noncomputable def ce2Measure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (-1) 1)

instance instIsProbabilityMeasureCe2Measure : IsProbabilityMeasure ce2Measure := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [ce2Measure]
  infer_instance

/-- Classical local-constant (`p = 0`, `J = 0`) kernel using `rationalKernel` for
Counterexample 2. -/
noncomputable def ce2Kernel :
    DecomposedKernel (EuclideanSpace ℝ (Fin 1)) 1 0
      (Fin.elim0 : Fin 0 → Type) (Fin.elim0 : Fin 0 → Type) :=
  standardLprKernel.{0, 0} 1 rationalKernel

/-- Predictor sample `X_i(ω) ∈ ℝ^1` for Counterexample 2, distributed `Uniform(-1, 1)`. -/
def ce2X (i : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  toE₁ (ω i)

lemma ce2X_def (i : ℕ) (ω : ℕ → ℝ) : ce2X i ω = toE₁ (ω i) := by rfl

@[simp]
lemma ce2X_apply (i : ℕ) (ω : ℕ → ℝ) : ce2X i ω = toE₁ (ω i) := by rfl

/-- Noiseless regression function `m(u) = (1 - |u_0|)^{-4} 1_{3/4 ≤ |u_0| < 1}` on `ℝ^1`. -/
noncomputable def ce2MeanFn (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if |u.ofLp 0| < 3 / 4 then 0
  else if |u.ofLp 0| < 1 then ((1 - |u.ofLp 0|) ^ 4)⁻¹
  else 0

lemma ce2MeanFn_def :
    ce2MeanFn = fun u : EuclideanSpace ℝ (Fin 1) ↦
      if |u.ofLp 0| < 3 / 4 then 0
      else if |u.ofLp 0| < 1 then ((1 - |u.ofLp 0|) ^ 4)⁻¹
      else 0 := by rfl

@[simp]
lemma ce2MeanFn_apply (u : EuclideanSpace ℝ (Fin 1)) :
    ce2MeanFn u =
      if |u.ofLp 0| < 3 / 4 then 0
      else if |u.ofLp 0| < 1 then ((1 - |u.ofLp 0|) ^ 4)⁻¹
      else 0 := by rfl

private lemma ce2MeanFn_nonneg (u : E₁) : 0 ≤ ce2MeanFn u := by
  rw [ce2MeanFn_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · have : 0 < 1 - |u.ofLp 0| := sub_pos.mpr h2
    positivity
  · exact le_rfl

private lemma measurable_ce2MeanFn : Measurable ce2MeanFn := by
  have hmAbs : Measurable (fun u : E₁ ↦ |u.ofLp 0|) := continuous_ofLp₀.abs.measurable
  have hm1 : MeasurableSet {u : E₁ | |u.ofLp 0| < 3 / 4} := measurableSet_lt hmAbs measurable_const
  have hm2 : MeasurableSet {u : E₁ | |u.ofLp 0| < 1} := measurableSet_lt hmAbs measurable_const
  have hmPow : Measurable (fun u : E₁ ↦ ((1 - |u.ofLp 0|) ^ 4)⁻¹) :=
    ((measurable_const.sub hmAbs).pow_const 4).inv
  rw [ce2MeanFn_def]
  exact Measurable.ite hm1 measurable_const (Measurable.ite hm2 hmPow measurable_const)

/-- Noiseless response sample `Y_i(ω) = ce2MeanFn (ce2X i ω)` for Counterexample 2. -/
noncomputable def ce2Y (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ce2MeanFn (ce2X i ω)

lemma ce2Y_def (i : ℕ) (ω : ℕ → ℝ) : ce2Y i ω = ce2MeanFn (ce2X i ω) := by rfl

@[simp]
lemma ce2Y_apply (i : ℕ) (ω : ℕ → ℝ) : ce2Y i ω = ce2MeanFn (ce2X i ω) := by rfl

/-- Conditional predictor kernel `κ_X(u) = δ_u` for Counterexample 2. -/
noncomputable def ce2CondKernelX :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  Kernel.deterministic id measurable_id

/-- Conditional response kernel `κ_Y(x') = δ_{ce2MeanFn x'}` for Counterexample 2. -/
noncomputable def ce2CondKernelY : Kernel (EuclideanSpace ℝ (Fin 1)) ℝ :=
  Kernel.deterministic ce2MeanFn measurable_ce2MeanFn

/-- Joint conditional distribution kernel `κ(u) = δ_{(u, ce2MeanFn u)}` for Counterexample 2. -/
noncomputable def ce2CondKernel :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  ce2CondKernelX ⊗ₖ (ce2CondKernelY.comap Prod.snd measurable_snd)

instance instIsMarkovKernelCe2CondKernelX : IsMarkovKernel ce2CondKernelX := by
  change IsMarkovKernel (Kernel.deterministic id measurable_id)
  infer_instance

instance instIsMarkovKernelCe2CondKernelY : IsMarkovKernel ce2CondKernelY := by
  change IsMarkovKernel (Kernel.deterministic ce2MeanFn measurable_ce2MeanFn)
  infer_instance

instance instIsMarkovKernelCe2CondKernel : IsMarkovKernel ce2CondKernel := by
  change IsMarkovKernel (ce2CondKernelX ⊗ₖ (ce2CondKernelY.comap Prod.snd measurable_snd))
  infer_instance

private lemma ce2CondKernel_apply (u : E₁) :
    ce2CondKernel u = Measure.dirac (u, ce2MeanFn u) := by
  ext s hs
  rw [ce2CondKernel, Kernel.compProd_apply hs, ce2CondKernelX, Kernel.deterministic_apply,
    lintegral_dirac, id_eq, Kernel.comap_apply, ce2CondKernelY, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hs), Measure.dirac_apply' _ hs]
  rfl

private lemma ce2_condWeight (u : E₁) :
    ce2Kernel.condWeight ce2CondKernel 0 u = 1 := by
  rw [DecomposedKernel.condWeight_apply, ce2CondKernel_apply]
  have h1 : (fun xy : E₁ × ℝ ↦ ce2Kernel.contextWeight 0 xy.1) = fun _ ↦ (1 : ℝ) := by
    ext xy; simp [ce2Kernel]
  rw [h1, integral_dirac]

private lemma ce2_smoothedMean (u : E₁) :
    ce2Kernel.smoothedMean ce2CondKernel 0 u = ce2MeanFn u := by
  rw [DecomposedKernel.smoothedMean_apply, ce2_condWeight, div_one,
    DecomposedKernel.condWeightedResponse_apply, ce2CondKernel_apply]
  have h1 : (fun xy : E₁ × ℝ ↦ xy.2 * ce2Kernel.contextWeight 0 xy.1) = fun xy ↦ xy.2 := by
    ext xy; simp [ce2Kernel]
  rw [h1, integral_dirac]

/-- At the query `0`, the population smoothed mean vanishes: `m_W(0; 0) = 0`. -/
theorem ce2_smoothedMean_zero :
    ce2Kernel.smoothedMean ce2CondKernel 0 0 = 0 := by
  rw [ce2_smoothedMean, ce2MeanFn_apply]
  simp

private lemma ce2_hasCondDistrib :
    HasCondDistrib (fun ω ↦ (ce2X 0 ω, ce2Y 0 ω)) (fun ω ↦ ce2Kernel.chart (ce2X 0 ω))
      ce2CondKernel ce2Measure := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hm0 : Measurable (fun ω : ℕ → ℝ ↦ ω 0) := (continuous_apply 0).measurable
  have hmX : Measurable (ce2X 0) := measurable_toE₁.comp hm0
  have hmY : Measurable (ce2Y 0) := measurable_ce2MeanFn.comp hmX
  have hChart : ce2Kernel.chart = id := standardLprKernel_chart 1 rationalKernel
  have hmChart : Measurable (fun ω ↦ ce2Kernel.chart (ce2X 0 ω)) := by
    rw [hChart]; exact hmX
  refine ⟨(hmChart.prodMk (hmX.prodMk hmY)).aemeasurable, ?_⟩
  have hEval0 : ce2Measure.map (fun ω ↦ ω 0) = TauCeti.Probability.uniformMeasure (-1) 1 := by
    rw [ce2Measure, Measure.infinitePi_map_eval]
  have hMapX : ce2Measure.map (ce2X 0) = (TauCeti.Probability.uniformMeasure (-1) 1).map toE₁ := by
    have hComp : ce2X 0 = toE₁ ∘ (fun ω : ℕ → ℝ ↦ ω 0) := rfl
    rw [hComp, ← Measure.map_map measurable_toE₁ hm0, hEval0]
  have hMapChart : ce2Measure.map (fun ω ↦ ce2Kernel.chart (ce2X 0 ω)) =
      (TauCeti.Probability.uniformMeasure (-1) 1).map toE₁ := by
    rw [hChart]; exact hMapX
  have hMeasPair : Measurable (fun u : E₁ ↦ (u, (u, ce2MeanFn u))) :=
    measurable_id.prodMk (measurable_id.prodMk measurable_ce2MeanFn)
  have hLHS : ce2Measure.map (fun ω ↦ (ce2Kernel.chart (ce2X 0 ω), (ce2X 0 ω, ce2Y 0 ω))) =
      ((TauCeti.Probability.uniformMeasure (-1) 1).map toE₁).map
        (fun u : E₁ ↦ (u, (u, ce2MeanFn u))) := by
    rw [hChart]
    have hComp : (fun ω : ℕ → ℝ ↦ (id (ce2X 0 ω), (ce2X 0 ω, ce2Y 0 ω))) =
        (fun u : E₁ ↦ (u, (u, ce2MeanFn u))) ∘ (ce2X 0) := rfl
    rw [hComp, ← Measure.map_map hMeasPair hmX, hMapX]
  rw [hLHS, hMapChart]
  ext s hs
  rw [Measure.map_apply hMeasPair hs, Measure.compProd_apply hs]
  have hInd : (fun u : E₁ ↦ ce2CondKernel u (Prod.mk u ⁻¹' s)) =
      ((fun u : E₁ ↦ (u, (u, ce2MeanFn u))) ⁻¹' s).indicator (fun _ ↦ 1) := by
    ext u
    rw [ce2CondKernel_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    by_cases hu : (u, (u, ce2MeanFn u)) ∈ s
    · have hu₁ : (u, ce2MeanFn u) ∈ Prod.mk u ⁻¹' s := hu
      have hu₂ : u ∈ (fun u ↦ (u, (u, ce2MeanFn u))) ⁻¹' s := hu
      rw [Set.indicator_of_mem hu₁, Set.indicator_of_mem hu₂]
      rfl
    · have hu₁ : (u, ce2MeanFn u) ∉ Prod.mk u ⁻¹' s := hu
      have hu₂ : u ∉ (fun u ↦ (u, (u, ce2MeanFn u))) ⁻¹' s := hu
      rw [Set.indicator_of_notMem hu₁, Set.indicator_of_notMem hu₂]
  rw [hInd, lintegral_indicator (hMeasPair hs), setLIntegral_one]

/-- Every standing Section 5.1 assumption (`IsDesignSmoothAt`, `IsObservationRegressionModel`,
`IsEuclideanKernelRegular`, `IsContextKernelRegularAt`, `IsContextWeightPositiveAt`, and
`IsResidualMomentRegularAt`) holds on Counterexample 2, while `HasCompactSupport rationalKernel`
fails. -/
theorem ce2_assumptions :
    IsDesignSmoothAt (p := 0) ce2Measure ce2X ce2Y (ce2X 0) (ce2Y 0) ce2Kernel ce2CondKernel
        uniformDesignDensity 0 ∧
      IsObservationRegressionModel ce2Kernel (fun _ : EuclideanSpace ℝ (Fin 1) ↦ ())
        (fun _ ↦ ce2MeanFn) (fun _ _ ↦ 0) ce2CondKernelX ce2CondKernelY ∧
      IsEuclideanKernelRegular 0 rationalKernel counterexampleBandwidth ∧
      ¬ HasCompactSupport rationalKernel ∧
      IsContextKernelRegularAt ce2Kernel ce2CondKernel 0 ∧
      IsContextWeightPositiveAt ce2Kernel ce2CondKernel 0 ∧
      IsResidualMomentRegularAt ce2Kernel ce2CondKernel 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmX : ∀ i, Measurable (ce2X i) := fun i ↦
    measurable_toE₁.comp (continuous_apply i).measurable
  have hmY : ∀ i, Measurable (ce2Y i) := fun i ↦
    measurable_ce2MeanFn.comp (hmX i)
  have hChart : ce2Kernel.chart = id := standardLprKernel_chart 1 rationalKernel
  have hData : IsDesignSmoothAt (p := 0) ce2Measure ce2X ce2Y (ce2X 0) (ce2Y 0)
      ce2Kernel ce2CondKernel uniformDesignDensity 0 :=
    { measurable_chart := by rw [hChart]; exact measurable_id
      measurable_X₀ := hmX 0
      measurable_Y₀ := hmY 0
      measurable_X := hmX
      measurable_Y := hmY
      iid_indep := iIndepFun_infinitePi fun _ ↦
        measurable_toE₁.prodMk (measurable_ce2MeanFn.comp measurable_toE₁)
      iid_ident := fun i ↦
        { aemeasurable_fst := ((hmX i).prodMk (hmY i)).aemeasurable
          aemeasurable_snd := ((hmX 0).prodMk (hmY 0)).aemeasurable
          map_eq := by
            have hMap (k : ℕ) : ce2Measure.map (fun ω ↦ (ce2X k ω, ce2Y k ω)) =
                (TauCeti.Probability.uniformMeasure (-1) 1).map
                  (fun r ↦ (toE₁ r, ce2MeanFn (toE₁ r))) := by
              have hC : (fun ω ↦ (ce2X k ω, ce2Y k ω)) =
                  (fun r : ℝ ↦ (toE₁ r, ce2MeanFn (toE₁ r))) ∘ (fun ω ↦ ω k) := rfl
              have hmp : Measurable (fun r : ℝ ↦ (toE₁ r, ce2MeanFn (toE₁ r))) :=
                measurable_toE₁.prodMk (measurable_ce2MeanFn.comp measurable_toE₁)
              rw [hC, ← Measure.map_map hmp (continuous_apply k).measurable,
                ce2Measure, Measure.infinitePi_map_eval]
            rw [hMap i, hMap 0] }
      hasCondDistrib := ce2_hasCondDistrib
      fZ_nonneg := uniformDesignDensity_nonneg
      measurable_fZ := measurable_uniformDesignDensity
      hasLaw_Z := ⟨Measurable.aemeasurable (by rw [hChart]; exact measurable_id.comp (hmX 0)), by
        rw [hChart]
        have hComp : (fun ω : ℕ → ℝ ↦ id (ce2X 0 ω)) = toE₁ ∘ (fun ω ↦ ω 0) := rfl
        rw [hComp, ← Measure.map_map measurable_toE₁ (continuous_apply 0).measurable,
          ce2Measure, Measure.infinitePi_map_eval, map_toE₁_uniformMeasure]⟩
      fZ_pos := by
        rw [hChart, id_eq, uniformDesignDensity_eq_half (by simp)]
        norm_num
      exists_local_smooth := by
        refine ⟨Metric.ball (0 : E₁) (1 / 2), Metric.isOpen_ball,
          by rw [hChart, id_eq]; exact Metric.mem_ball_self (by norm_num), ?_, ?_, ?_⟩
        · have hEq : Set.EqOn uniformDesignDensity (fun _ ↦ (1 / 2 : ℝ))
              (Metric.ball 0 (1 / 2)) := fun u hu ↦ by
            have hu1 : |u.ofLp 0| < 1 := by
              have hlt : |u.ofLp 0| < 1 / 2 := by simpa [norm_e₁] using hu
              linarith
            exact uniformDesignDensity_eq_half hu1
          exact continuousOn_const.congr hEq
        · intro u _
          rw [ce2CondKernel_apply]
          exact integrable_dirac eNorm_lt_top
        · have hEq : Set.EqOn (ce2Kernel.smoothedMean ce2CondKernel 0) (fun _ ↦ (0 : ℝ))
              (Metric.ball 0 (1 / 2)) := fun u hu ↦ by
            rw [ce2_smoothedMean, ce2MeanFn_apply]
            have hlt : |u.ofLp 0| < 3 / 4 := by
              have hlt' : |u.ofLp 0| < 1 / 2 := by simpa [norm_e₁] using hu
              linarith
            exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
          exact (contDiffOn_const (c := (0 : ℝ))).congr hEq }
  have hModel : IsObservationRegressionModel ce2Kernel (fun _ : E₁ ↦ ())
      (fun _ ↦ ce2MeanFn) (fun _ _ ↦ 0) ce2CondKernelX ce2CondKernelY :=
    { chart_ae_eq := fun u ↦ by
        rw [ce2CondKernelX, Kernel.deterministic_apply]
        simp [ce2Kernel]
      integrable_sq := fun x' ↦ by
        rw [ce2CondKernelY, Kernel.deterministic_apply]
        exact integrable_dirac eNorm_lt_top
      cond_mean_eq := fun x' ↦ by
        rw [ce2CondKernelY, Kernel.deterministic_apply, integral_dirac]
        simp [ce2Kernel]
      cond_var_eq := fun x' ↦ by
        rw [ce2CondKernelY, Kernel.deterministic_apply, integral_dirac]
        simp [ce2Kernel] }
  have hCtx : IsContextKernelRegularAt ce2Kernel ce2CondKernel 0 :=
    { symm_factor := fun j ↦ Fin.elim0 j
      nonneg_factor := fun j ↦ Fin.elim0 j
      exists_upper_bound := ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
      measurable_weight := by
        have hEq : ce2Kernel.contextWeight 0 = fun _ ↦ 1 := by ext u; simp [ce2Kernel]
        rw [hEq]; exact measurable_const
      locally_lipschitz := ⟨0, le_rfl, 1, zero_lt_one, fun u _ ↦ by simp⟩ }
  have hPos : IsContextWeightPositiveAt ce2Kernel ce2CondKernel 0 := by
    rw [isContextWeightPositiveAt_iff_pos, ce2_condWeight]
    exact zero_lt_one
  have hVar : IsResidualMomentRegularAt ce2Kernel ce2CondKernel 0 := by
    have hResZero : ∀ u, ce2Kernel.residualMoment ce2CondKernel 0 u = 0 := fun u ↦ by
      rw [DecomposedKernel.residualMoment_apply, ce2CondKernel_apply, integral_dirac,
        ce2_smoothedMean]
      simp [ce2Kernel]
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, fun u _ ↦ ?_, 0, le_rfl, fun u _ ↦ ?_⟩, ?_⟩
    · rw [ce2CondKernel_apply]
      exact integrable_dirac eNorm_lt_top
    · rw [hResZero u]
    · have hEq : ce2Kernel.residualMoment ce2CondKernel 0 = fun _ ↦ 0 := funext hResZero
      rw [hEq]
      exact continuousAt_const
  exact ⟨hData, hModel, ce2_kernel_regular.2, ce2_kernel_regular.1, hCtx, hPos, hVar⟩

/-! ### Disproof of convergence in probability -/

private noncomputable def ce2Denom (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, rationalKernel (toE₁ (ω i / ceScalarBandwidth n))

private noncomputable def ce2Numer (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, rationalKernel (toE₁ (ω i / ceScalarBandwidth n)) * ce2Y i ω

private lemma ce2Denom_pos {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) :
    0 < ce2Denom n ω := by
  let i0 : Fin n := ⟨0, hn⟩
  have hle : rationalKernel (toE₁ (ω i0 / ceScalarBandwidth n)) ≤ ce2Denom n ω :=
    Finset.single_le_sum (f := fun i : Fin n ↦ rationalKernel (toE₁ (ω i / ceScalarBandwidth n)))
      (fun i _ ↦ rationalKernel_nonneg _) (Finset.mem_univ i0)
  exact lt_of_lt_of_le (rationalKernel_pos _) hle

private lemma ce2_sampleEstimator_eq {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) :
    sampleEstimator 0 ce2Kernel counterexampleBandwidth ce2X ce2Y 0 n ω =
      ce2Numer n ω / ce2Denom n ω := by
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hInvH : (counterexampleBandwidth n)⁻¹ = h⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [counterexampleBandwidth_eq, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hh_pos.ne',
      one_smul]
  have hArg (i : Fin n) :
      applyMatrix (counterexampleBandwidth n)⁻¹
          (ce2Kernel.chart (ce2X i ω) - ce2Kernel.chart 0) =
        toE₁ (ω i / h) := by
    simp only [ce2Kernel, standardLprKernel_chart, id_eq, sub_zero, hInvH, applyMatrix_smul_one]
    ext j
    rw [Fin.eq_zero j]
    simp only [ce2X_apply, PiLp.smul_apply, smul_eq_mul, toE₁_ofLp, div_eq_inv_mul]
  have hEval (i : Fin n) :
      ce2Kernel.eval (counterexampleBandwidth n) 0 (ce2X i ω) =
        h⁻¹ * rationalKernel (toE₁ (ω i / h)) := by
    have hBaseEven : ∀ t : E₁, ce2Kernel.baseKernel (-t) = ce2Kernel.baseKernel t := fun t ↦ by
      rw [ce2Kernel, standardLprKernel_baseKernel]
      exact rationalKernel_even t
    rw [ce2Kernel.eval_eq_chart_sub hBaseEven]
    simp only [ce2Kernel, standardLprKernel_contextWeight, mul_one, rescaledKernel_apply,
      standardLprKernel_baseKernel, counterexampleBandwidth_det]
    rw [abs_of_pos (ceScalarBandwidth_pos n)]
    have harg := hArg i
    simp only [ce2Kernel] at harg
    rw [harg]
  let Xω : Fin n → E₁ := fun i ↦ ce2X i ω
  let Yω : Fin n → ℝ := fun i ↦ ce2Y i ω
  set G := ce2Kernel.localGram 0 (counterexampleBandwidth n) 0 Xω
  set r := ce2Kernel.rhsVec 0 (counterexampleBandwidth n) 0 Xω Yω
  have hG0 : G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0) = h⁻¹ * ce2Denom n ω := by
    dsimp [G, Xω]
    rw [DecomposedKernel.localGram_apply]
    simp_rw [monomialBasis_zero_index, mul_one, hEval]
    rw [← Finset.mul_sum]
    rfl
  have hr0 : r (zeroMultiIndex 1 0) = h⁻¹ * ce2Numer n ω := by
    dsimp [r, Xω, Yω]
    rw [DecomposedKernel.rhsVec_apply]
    simp_rw [monomialBasis_zero_index, mul_one, hEval, mul_assoc]
    rw [← Finset.mul_sum]
    rfl
  have hGne : G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0) ≠ 0 := by
    rw [hG0]
    exact mul_ne_zero (inv_ne_zero hh_pos.ne') (ce2Denom_pos hn ω).ne'
  let Ginv : Matrix (MultiIndex 1 0) (MultiIndex 1 0) ℝ :=
    Matrix.of fun _ _ ↦ (G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0))⁻¹
  have hInv : G⁻¹ = Ginv := by
    refine Matrix.inv_eq_right_inv ?_
    ext α β
    rw [multiIndex_one_zero_eq_zero α, multiIndex_one_zero_eq_zero β, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.one_apply_eq]
    change G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0) *
      (G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0))⁻¹ = 1
    exact mul_inv_cancel₀ hGne
  rw [sampleEstimator_apply, DecomposedKernel.estimator_eq_betaHat_zero,
    DecomposedKernel.betaHat_def, hInv, Matrix.mulVec, dotProduct, Fintype.sum_unique]
  change (G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0))⁻¹ * r (zeroMultiIndex 1 0) =
    ce2Numer n ω / ce2Denom n ω
  rw [hG0, hr0]
  field_simp [hh_pos.ne', (ce2Denom_pos hn ω).ne']

private def ce2HitEvent (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ i : Fin n, ω i ∈ Set.Ioc (1 - 3 / (n : ℝ)) (1 - 1 / (n : ℝ))}

private lemma measurableSet_ce2HitEvent (n : ℕ) : MeasurableSet (ce2HitEvent n) := by
  have hEq : ce2HitEvent n =
      ⋃ i : Fin n, (fun ω : ℕ → ℝ ↦ ω i.1) ⁻¹' Set.Ioc (1 - 3 / (n : ℝ)) (1 - 1 / (n : ℝ)) := by
    ext ω
    simp [ce2HitEvent]
  rw [hEq]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_Ioc.preimage (continuous_apply i.1).measurable

private lemma ce2Measure_hitEvent_ge {n : ℕ} (hn : 12 ≤ n) :
    ENNReal.ofReal (1 / 2) ≤ ce2Measure (ce2HitEvent n) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let I : Set ℝ := Set.Ioc (1 - 3 / (n : ℝ)) (1 - 1 / (n : ℝ))
  have hI_meas : MeasurableSet I := measurableSet_Ioc
  have hCompl : (ce2HitEvent n)ᶜ = Set.pi (Finset.range n) (fun _ ↦ Iᶜ) := by
    ext ω
    simp only [ce2HitEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range, I]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have ha : (-1 : ℝ) ≤ 1 - 3 / (n : ℝ) := by
    have : 3 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 3 ≤ n))
    linarith
  have hb : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hI_val : TauCeti.Probability.uniformMeasure (-1) 1 I = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [uniformMeasure_sub_interval ha hb]
    congr 1
    ring
  have hIc_val :
      TauCeti.Probability.uniformMeasure (-1) 1 Iᶜ = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
    rw [prob_compl_eq_one_sub hI_meas, hI_val, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity)]
  have hCompl_val : ce2Measure (ce2HitEvent n)ᶜ =
      ENNReal.ofReal ((1 - 1 / (n : ℝ)) ^ n) := by
    rw [hCompl, ce2Measure, Measure.infinitePi_pi _ (fun _ _ ↦ hI_meas.compl),
      Finset.prod_const, Finset.card_range, hIc_val, ← ENNReal.ofReal_pow]
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hPow_le : (1 - 1 / (n : ℝ)) ^ n ≤ 1 / 2 := by
    have h1 : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
    exact h1.trans h2.le
  have hCompl_le : ce2Measure (ce2HitEvent n)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [hCompl_val]
    exact ENNReal.ofReal_le_ofReal hPow_le
  rw [← compl_compl (ce2HitEvent n), prob_compl_eq_one_sub (measurableSet_ce2HitEvent n).compl]
  have hSub : ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [hSub]
  exact tsub_le_tsub_left hCompl_le 1

private lemma ce2Numer_ge_on_hitEvent {n : ℕ} (hn : 12 ≤ n) {ω : ℕ → ℝ}
    (hω : ω ∈ ce2HitEvent n) :
    (1 / (2 * Real.pi)) * (ceScalarBandwidth n) ^ 4 * ((n : ℝ) / 3) ^ 4 ≤ ce2Numer n ω := by
  rcases hω with ⟨i₀, hi₀⟩
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hh_lt : h < 1 := ceScalarBandwidth_lt_one n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hGe34 : (3 / 4 : ℝ) ≤ ω i₀ := by
    have h3 : 3 / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have : (12 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith [hi₀.1]
  have hLt1 : ω i₀ < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith [hi₀.2]
  have hAbs : |ω i₀| = ω i₀ := abs_of_nonneg (by linarith)
  have hY : ((n : ℝ) / 3) ^ 4 ≤ ce2Y i₀ ω := by
    rw [ce2Y_apply, ce2MeanFn_apply, ce2X_apply, toE₁_ofLp, hAbs,
      ite_eq_right_iff.mpr fun hlt ↦ False.elim (by linarith),
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hLt1)]
    have hSub_pos : 0 < 1 - ω i₀ := by linarith
    have hSub_le : 1 - ω i₀ < 3 / (n : ℝ) := by linarith [hi₀.1]
    have hPow_lt : (1 - ω i₀) ^ 4 < (3 / (n : ℝ)) ^ 4 :=
      pow_lt_pow_left₀ hSub_le hSub_pos.le (by norm_num)
    have hInv := inv_anti₀ (pow_pos hSub_pos 4) hPow_lt.le
    calc
      ((n : ℝ) / 3) ^ 4 = ((3 / (n : ℝ)) ^ 4)⁻¹ := by
        rw [← inv_pow, inv_div]
      _ ≤ ((1 - ω i₀) ^ 4)⁻¹ := hInv
  have hK : (1 / (2 * Real.pi)) * h ^ 4 ≤ rationalKernel (toE₁ (ω i₀ / h)) := by
    rw [rationalKernel_apply, toE₁_ofLp]
    have hωSq : (ω i₀) ^ 2 ≤ 1 := by nlinarith
    have hhSq_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
    have hhSq_lt : h ^ 2 < 1 := by nlinarith
    have hDen_le : 1 + (ω i₀ / h) ^ 2 ≤ 2 / h ^ 2 := by
      calc
        1 + (ω i₀ / h) ^ 2 = (h ^ 2 + (ω i₀) ^ 2) / h ^ 2 := by
          field_simp [hh_pos.ne']
        _ ≤ (1 + 1) / h ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hhSq_pos.le
        _ = 2 / h ^ 2 := by norm_num
    have hSq_le : (1 + (ω i₀ / h) ^ 2) ^ 2 ≤ (2 / h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDen_le 2
    have hInv := inv_anti₀ (by positivity : 0 < (1 + (ω i₀ / h) ^ 2) ^ 2) hSq_le
    calc
      (1 / (2 * Real.pi)) * h ^ 4 = (2 / Real.pi) * ((2 / h ^ 2) ^ 2)⁻¹ := by
        field_simp [Real.pi_ne_zero, hh_pos.ne']
      _ ≤ (2 / Real.pi) * ((1 + (ω i₀ / h) ^ 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
  have hTerm_le : rationalKernel (toE₁ (ω i₀ / h)) * ce2Y i₀ ω ≤ ce2Numer n ω :=
    Finset.single_le_sum (f := fun i : Fin n ↦ rationalKernel (toE₁ (ω i / h)) * ce2Y i ω)
      (fun i _ ↦ mul_nonneg (rationalKernel_nonneg _) (ce2MeanFn_nonneg _))
      (Finset.mem_univ i₀)
  have hProd := mul_le_mul hK hY (by positivity) (rationalKernel_nonneg _)
  linarith [hTerm_le, hProd]

private noncomputable def ce2DenomBoundEvent (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ce2Denom n ω ≤ 2 * (n : ℝ) * ceScalarBandwidth n}

private lemma ce2Measure_denomBoundEvent_compl_le {n : ℕ} (hn : 0 < n) :
    ce2Measure (ce2DenomBoundEvent n)ᶜ ≤ ENNReal.ofReal (1 / 4) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hTermCont : ∀ i : Fin n, Continuous (fun ω : ℕ → ℝ ↦ rationalKernel (toE₁ (ω i / h))) :=
    fun i ↦ continuous_rationalKernel.comp (continuous_toE₁.comp
      (Continuous.div_const (continuous_apply (i : ℕ) : Continuous fun ω : ℕ → ℝ ↦ ω i) h))
  have hTermInt : ∀ i : Fin n,
      Integrable (fun ω : ℕ → ℝ ↦ rationalKernel (toE₁ (ω i / h))) ce2Measure := fun i ↦
    Integrable.of_bound (hTermCont i).aestronglyMeasurable (2 / Real.pi)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (rationalKernel_nonneg _)]
        exact rationalKernel_le_two_div_pi _)
  have hDenomInt : Integrable (ce2Denom n) ce2Measure :=
    integrable_finsetSum Finset.univ fun i _ ↦ hTermInt i
  have hFullInt : Integrable (fun r : ℝ ↦ rationalKernel (toE₁ r)) volume := by
    have he : (fun r : ℝ ↦ rationalKernel (toE₁ r)) =
        (fun r : ℝ ↦ (2 / Real.pi) * ((1 + r ^ 2) ^ 2)⁻¹) := by
      ext r; simp [rationalKernel_apply]
    rw [he]
    exact integrable_inv_one_add_sq_sq.const_mul (2 / Real.pi)
  have hTermMean (i : Fin n) :
      ∫ ω, rationalKernel (toE₁ (ω i / h)) ∂ce2Measure ≤ (1 / 2 : ℝ) * h := by
    have hMap : ce2Measure.map (fun ω ↦ ω i.1) = TauCeti.Probability.uniformMeasure (-1) 1 := by
      rw [ce2Measure, Measure.infinitePi_map_eval]
    have hgCont : Continuous (fun r : ℝ ↦ rationalKernel (toE₁ (r / h))) :=
      continuous_rationalKernel.comp (continuous_toE₁.comp (continuous_id.div_const h))
    have hEqInt : ∫ ω, rationalKernel (toE₁ (ω i.1 / h)) ∂ce2Measure =
        ∫ r, rationalKernel (toE₁ (r / h)) ∂(ce2Measure.map (fun ω ↦ ω i.1)) :=
      (integral_map (μ := ce2Measure) ((continuous_apply i.1).measurable.aemeasurable)
        hgCont.aestronglyMeasurable).symm
    rw [hEqInt, hMap, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
    norm_num only
    have hCompInt : Integrable (fun r : ℝ ↦ rationalKernel (toE₁ (r / h))) volume :=
      hFullInt.comp_div hh_pos.ne'
    have hSetLe : ∫ r in Set.Ioc (-1 : ℝ) 1, rationalKernel (toE₁ (r / h)) ≤
        ∫ r : ℝ, rationalKernel (toE₁ (r / h)) :=
      setIntegral_le_integral hCompInt (Eventually.of_forall fun _ ↦ rationalKernel_nonneg _)
    have hCompDiv : ∫ r : ℝ, rationalKernel (toE₁ (r / h)) =
        h * ∫ r : ℝ, rationalKernel (toE₁ r) := by
      rw [Measure.integral_comp_div (fun r : ℝ ↦ rationalKernel (toE₁ r)) h, smul_eq_mul,
        abs_of_pos hh_pos]
    have hUnit : ∫ r : ℝ, rationalKernel (toE₁ r) = 1 := by
      have he : (fun r : ℝ ↦ rationalKernel (toE₁ r)) =
          fun r ↦ (2 / Real.pi) * ((1 + r ^ 2) ^ 2)⁻¹ := by
        ext r; simp [rationalKernel_apply]
      rw [he, integral_const_mul, integral_inv_one_add_sq_sq]
      field_simp [Real.pi_ne_zero]
    have hLe : ∫ r in Set.Ioc (-1 : ℝ) 1, rationalKernel (toE₁ (r / h)) ≤ h := by
      simpa only [hCompDiv, hUnit, mul_one] using hSetLe
    exact mul_le_mul_of_nonneg_left hLe (by norm_num)
  have hDenomMean : ∫ ω, ce2Denom n ω ∂ce2Measure ≤ (n : ℝ) * h / 2 := by
    have hDenEq : ce2Denom n = fun ω ↦ ∑ i : Fin n, rationalKernel (toE₁ (ω i / h)) := rfl
    rw [hDenEq, integral_finsetSum Finset.univ fun i _ ↦ hTermInt i]
    calc
      ∑ i : Fin n, ∫ ω, rationalKernel (toE₁ (ω i / h)) ∂ce2Measure
        ≤ ∑ _i : Fin n, (1 / 2 : ℝ) * h := Finset.sum_le_sum fun i _ ↦ hTermMean i
      _ = (n : ℝ) * ((1 / 2 : ℝ) * h) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ) * h / 2 := by ring
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ rationalKernel_nonneg _)
    hDenomInt (2 * (n : ℝ) * h)
  have hSub : (ce2DenomBoundEvent n)ᶜ ⊆ {ω | 2 * (n : ℝ) * h ≤ ce2Denom n ω} := by
    intro ω hω
    simp only [ce2DenomBoundEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    exact hω.le
  have hMeasLe : ce2Measure.real (ce2DenomBoundEvent n)ᶜ ≤
      ce2Measure.real {ω | 2 * (n : ℝ) * h ≤ ce2Denom n ω} :=
    measureReal_mono hSub
  have hRealLe : ce2Measure.real (ce2DenomBoundEvent n)ᶜ ≤ 1 / 4 := by
    have hCpos : 0 < 2 * (n : ℝ) * h := by positivity
    have h1 : 2 * (n : ℝ) * h * ce2Measure.real (ce2DenomBoundEvent n)ᶜ ≤ (n : ℝ) * h / 2 :=
      le_trans (mul_le_mul_of_nonneg_left hMeasLe hCpos.le) (hMarkov.trans hDenomMean)
    have h2 : 2 * (n : ℝ) * h * ce2Measure.real (ce2DenomBoundEvent n)ᶜ ≤
        2 * (n : ℝ) * h * (1 / 4 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left h2 hCpos
  rw [← ofReal_measureReal (measure_ne_top ce2Measure _)]
  exact ENNReal.ofReal_le_ofReal hRealLe

private lemma ce2Measure_inter_ge {n : ℕ} (hn : 12 ≤ n) :
    ENNReal.ofReal (1 / 4) ≤ ce2Measure (ce2HitEvent n ∩ ce2DenomBoundEvent n) := by
  have hHit : ce2Measure (ce2HitEvent n)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have hGe := ce2Measure_hitEvent_ge hn
    rw [← compl_compl (ce2HitEvent n),
      prob_compl_eq_one_sub (measurableSet_ce2HitEvent n).compl] at hGe
    have hSum : ENNReal.ofReal (1 / 2) + ce2Measure (ce2HitEvent n)ᶜ ≤
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      calc
        ENNReal.ofReal (1 / 2) + ce2Measure (ce2HitEvent n)ᶜ
          ≤ (1 - ce2Measure (ce2HitEvent n)ᶜ) + ce2Measure (ce2HitEvent n)ᶜ :=
            add_le_add hGe le_rfl
        _ = 1 := tsub_add_cancel_of_le prob_le_one
        _ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hSum
  have hDen := ce2Measure_denomBoundEvent_compl_le (by omega : 0 < n)
  have hUnion : ce2Measure (ce2HitEvent n ∩ ce2DenomBoundEvent n)ᶜ ≤ ENNReal.ofReal (3 / 4) := by
    rw [Set.compl_inter]
    calc
      ce2Measure ((ce2HitEvent n)ᶜ ∪ (ce2DenomBoundEvent n)ᶜ)
        ≤ ce2Measure (ce2HitEvent n)ᶜ + ce2Measure (ce2DenomBoundEvent n)ᶜ :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) := add_le_add hHit hDen
      _ = ENNReal.ofReal (3 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hMeasInter : MeasurableSet (ce2HitEvent n ∩ ce2DenomBoundEvent n) := by
    refine (measurableSet_ce2HitEvent n).inter ?_
    have hMeasDenom : Measurable (ce2Denom n) := Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_rationalKernel.comp
        (continuous_toE₁.comp ((continuous_apply i.1).div_const _))).measurable
    exact measurableSet_le hMeasDenom measurable_const
  rw [← compl_compl (ce2HitEvent n ∩ ce2DenomBoundEvent n),
    prob_compl_eq_one_sub hMeasInter.compl]
  have hSub : ENNReal.ofReal (1 / 4) = 1 - ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [hSub]
  exact tsub_le_tsub_left hUnion 1

/-- Without compact support on `K_0`, the unmodified local-constant estimator `m̂_n(0)` fails to
converge in probability to `m_W(0; 0) = 0`, even though every standing Section 5.1 assumption
holds (`ce2_assumptions`). -/
theorem ce2_not_tendstoInMeasure :
    ¬ TendstoInMeasure ce2Measure
      (sampleEstimator 0 ce2Kernel counterexampleBandwidth ce2X ce2Y 0) atTop
      (fun _ ↦ ce2Kernel.smoothedMean ce2CondKernel 0 0) := by
  intro hTend
  have hLim := tendstoInMeasure_iff_dist.mp hTend 1 zero_lt_one
  have hPos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hEvLt : ∀ᶠ n in atTop,
      ce2Measure {ω | 1 ≤ dist
        (sampleEstimator 0 ce2Kernel counterexampleBandwidth ce2X ce2Y 0 n ω)
        (ce2Kernel.smoothedMean ce2CondKernel 0 0)} < ENNReal.ofReal (1 / 4) :=
    hLim.eventually (Iio_mem_nhds hPos)
  rcases (hEvLt.and (eventually_ge_atTop 4000)).exists with ⟨n, hLt, hn4000⟩
  have hn12 : 12 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hSub : ce2HitEvent n ∩ ce2DenomBoundEvent n ⊆
      {ω | 1 ≤ dist
        (sampleEstimator 0 ce2Kernel counterexampleBandwidth ce2X ce2Y 0 n ω)
        (ce2Kernel.smoothedMean ce2CondKernel 0 0)} := by
    intro ω ⟨hHit, hDen⟩
    set h := ceScalarBandwidth n
    have hh_pos : 0 < h := ceScalarBandwidth_pos n
    have hDen_pos : 0 < ce2Denom n ω := ce2Denom_pos hn0 ω
    have hDen_le : ce2Denom n ω ≤ 2 * (n : ℝ) * h := hDen
    have hNum_ge := ce2Numer_ge_on_hitEvent hn12 hHit
    have hNum_nn : 0 ≤ ce2Numer n ω := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (rationalKernel_nonneg _) (ce2MeanFn_nonneg _)
    have hEst_eq := ce2_sampleEstimator_eq hn0 ω
    have hEst_ge : (n : ℝ) ^ 3 / (324 * Real.pi * ((n : ℝ) + 2)) ≤
        sampleEstimator 0 ce2Kernel counterexampleBandwidth ce2X ce2Y 0 n ω := by
      rw [hEst_eq]
      have hDiv1 : (1 / (2 * Real.pi)) * h ^ 4 * ((n : ℝ) / 3) ^ 4 / (2 * (n : ℝ) * h) ≤
          ce2Numer n ω / ce2Denom n ω := by
        calc
          (1 / (2 * Real.pi)) * h ^ 4 * ((n : ℝ) / 3) ^ 4 / (2 * (n : ℝ) * h)
            ≤ ce2Numer n ω / (2 * (n : ℝ) * h) :=
              div_le_div_of_nonneg_right hNum_ge (by positivity)
          _ ≤ ce2Numer n ω / ce2Denom n ω :=
              div_le_div_of_nonneg_left hNum_nn hDen_pos hDen_le
      have hPow3 : h ^ 3 = ((n : ℝ) + 2)⁻¹ := ceScalarBandwidth_pow_three n
      have hId : (1 / (2 * Real.pi)) * h ^ 4 * ((n : ℝ) / 3) ^ 4 / (2 * (n : ℝ) * h) =
          (n : ℝ) ^ 3 / (324 * Real.pi * ((n : ℝ) + 2)) := by
        have hEq1 : (1 / (2 * Real.pi)) * h ^ 4 * ((n : ℝ) / 3) ^ 4 / (2 * (n : ℝ) * h) =
            (h ^ 3 * (n : ℝ) ^ 3) / (324 * Real.pi) := by
          field_simp [Real.pi_ne_zero, hh_pos.ne', (by positivity : (0 : ℝ) < n).ne']
          ring
        rw [hEq1, hPow3]
        field_simp [Real.pi_ne_zero, (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']
      linarith [hDiv1, hId]
    have hnR : (4000 : ℝ) ≤ n := by exact_mod_cast hn4000
    have hPoly : 324 * Real.pi * ((n : ℝ) + 2) ≤ (n : ℝ) ^ 3 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hn2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by linarith
      calc
        324 * Real.pi * ((n : ℝ) + 2) ≤ 324 * 4 * (2 * (n : ℝ)) := by
          gcongr
        _ = 2592 * (n : ℝ) := by ring
        _ ≤ (4000 * 4000) * (n : ℝ) := by linarith
        _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    have hGeOne : (1 : ℝ) ≤
        sampleEstimator 0 ce2Kernel counterexampleBandwidth ce2X ce2Y 0 n ω := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 / (324 * Real.pi * ((n : ℝ) + 2)) :=
        (one_le_div (by positivity)).mpr hPoly
      exact h1.trans hEst_ge
    rw [Set.mem_ofPred_eq, ce2_smoothedMean_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (zero_le_one.trans hGeOne)]
    exact hGeOne
  have hGe := (ce2Measure_inter_ge hn12).trans (measure_mono hSub)
  exact not_lt_of_ge hGe hLt

/-- Although unconditional moments fail for Counterexample 1, the probability that the empirical
local Gram matrix `G_n(0)` is nonsingular converges to `1` (`gclpr.tex:196`). -/
theorem ce1_tendsto_prob_isUnit_localGram :
    Tendsto (fun n ↦ ce1Measure {ω |
        IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω)).det})
      atTop (𝓝 1) := by
  have hA := ce1_assumptions
  have hData : IsDesignSmoothAt (p := 1) ce1Measure ce1X ce1Y (ce1X 0) (ce1Y 0)
      ce1Kernel ce1CondKernel uniformDesignDensity 0 := hA.1
  have hK : IsEuclideanKernelRegular 1 ce1Kernel.baseKernel counterexampleBandwidth := by
    rw [ce1Kernel_baseKernel]; exact hA.2.2.1
  have hSupp : HasCompactSupport ce1Kernel.baseKernel := by
    rw [ce1Kernel_baseKernel]; exact hA.2.2.2.1
  have hCtx := hA.2.2.2.2.1
  have hPos := hA.2.2.2.2.2.1
  have hScaled := tendsto_prob_isUnit_sampleScaledMomentMatrix hData hK hCtx hSupp hPos
  refine hScaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sampleScaledMomentMatrix_def]
  exact (ce1Kernel.isUnit_localGram_iff_scaledMomentMatrix 1 hK.even_K₀ hn
    (hK.isUnit_det_H n) 0 (fun i : Fin n ↦ ce1X i ω)).symm

/-- Asymptotic negation on Counterexample 1 expressed directly in terms of `sampleEstimator`. -/
theorem ce1_not_eventually_moments_sampleEstimator :
    (¬ ∀ᶠ n in atTop,
        Integrable (sampleEstimator 1 ce1Kernel counterexampleBandwidth ce1X ce1Y 0 n)
          ce1Measure) ∧
      (¬ ∀ᶠ n in atTop,
        MemLp (sampleEstimator 1 ce1Kernel counterexampleBandwidth ce1X ce1Y 0 n) 2
          ce1Measure) := by
  refine ⟨?_, ?_⟩
  · simpa only [sampleEstimator_def] using ce1_not_eventually_integrable_and_memLp.1
  · simpa only [sampleEstimator_def] using ce1_not_eventually_integrable_and_memLp.2.2.1

/-- On Counterexample 2, the empirical local Gram matrix `G_n(0)` is strictly nonsingular for
every sample size `n > 0` and every realization `ω`. -/
theorem ce2_isUnit_localGram {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) :
    IsUnit (ce2Kernel.localGram 0 (counterexampleBandwidth n) 0
      (fun i : Fin n ↦ ce2X i ω)).det := by
  let Xω : Fin n → E₁ := fun i ↦ ce2X i ω
  set G := ce2Kernel.localGram 0 (counterexampleBandwidth n) 0 Xω
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hBaseEven : ∀ t : E₁, ce2Kernel.baseKernel (-t) = ce2Kernel.baseKernel t := fun t ↦ by
    rw [ce2Kernel, standardLprKernel_baseKernel.{0, 0}]
    exact rationalKernel_even t
  have hInvH : (counterexampleBandwidth n)⁻¹ = h⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [counterexampleBandwidth_eq, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hh_pos.ne',
      one_smul]
  have hArg (i : Fin n) :
      applyMatrix (counterexampleBandwidth n)⁻¹
          (ce2Kernel.chart (ce2X i ω) - ce2Kernel.chart 0) =
        toE₁ (ω i / h) := by
    simp only [ce2Kernel, standardLprKernel_chart.{0, 0}, id_eq, sub_zero, hInvH,
      applyMatrix_smul_one]
    ext j
    rw [Fin.eq_zero j]
    simp only [ce2X_apply, PiLp.smul_apply, smul_eq_mul, toE₁_ofLp, div_eq_inv_mul]
  have hEval (i : Fin n) :
      ce2Kernel.eval (counterexampleBandwidth n) 0 (ce2X i ω) =
        h⁻¹ * rationalKernel (toE₁ (ω i / h)) := by
    rw [ce2Kernel.eval_eq_chart_sub hBaseEven]
    simp only [ce2Kernel, standardLprKernel_contextWeight.{0, 0}, mul_one, rescaledKernel_apply,
      standardLprKernel_baseKernel.{0, 0}, counterexampleBandwidth_det]
    rw [abs_of_pos hh_pos]
    have harg := hArg i
    simp only [ce2Kernel] at harg
    rw [harg]
  have hG0 : G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0) = h⁻¹ * ce2Denom n ω := by
    dsimp [G, Xω]
    rw [DecomposedKernel.localGram_apply]
    simp_rw [monomialBasis_zero_index, mul_one, hEval]
    rw [← Finset.mul_sum]
    rfl
  rw [Matrix.det_unique]
  change IsUnit (G (zeroMultiIndex 1 0) (zeroMultiIndex 1 0))
  rw [hG0, isUnit_iff_ne_zero]
  exact mul_ne_zero (inv_ne_zero hh_pos.ne') (ce2Denom_pos hn ω).ne'

end Papers.arxiv_2604_25237
