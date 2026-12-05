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

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2604_25237.Assumptions
public import Papers.arxiv_2604_25237.PopulationTarget
public import Papers.arxiv_2604_25237.ScaledBasis
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Generalized Context-Aware LPR: Counterexample 1 (Unbounded Moments)

This module constructs shared 1D Euclidean transport, uniform design density, and shrinking
bandwidth sequence, together with **Counterexample 1**, instantiating every standing assumption of
Section 5.1 (`IsDesignSmoothAt`, `IsObservationRegressionModel`, `IsEuclideanKernelRegular`,
`HasCompactSupport`, `IsContextKernelRegularAt`, `IsContextWeightPositiveAt`, and
`IsResidualMomentRegularAt`) on `standardLprKernel` with `d = 1`, `p = 1` (local linear
regression), the Epanechnikov kernel, `Uniform(-1, 1)` design, and independent Rademacher `±1`
responses, while proving that for every `n ≥ 2` the unmodified estimator `m̂(0)` fails to be `L¹`-
or `L²`-integrable both unconditionally and when restricted via `Set.indicator` to the
nonsingular-Gram event.

See `Papers/arxiv-2604.25237/Counterexamples.lean` for Counterexample 2 (consistency failure
without compact support) and `README.md#formalization-notes` for mathematical discussion.

## Main declarations

- `Papers.«arxiv-2604.25237».toE₁`, `Papers.«arxiv-2604.25237».integral_e₁`,
  `Papers.«arxiv-2604.25237».counterexampleBandwidth`,
  `Papers.«arxiv-2604.25237».uniformDesignDensity`: 1D Euclidean transport, shared bandwidth
  sequence `H_n = (n + 2)^{-1/3} I_1`, and `Uniform(-1, 1)` design density.
- `Papers.«arxiv-2604.25237».epanechnikovKernel`, `Papers.«arxiv-2604.25237».ce1Kernel`,
  `Papers.«arxiv-2604.25237».ce1_kernel_regular`, `Papers.«arxiv-2604.25237».ce1_assumptions`:
  Counterexample 1 setup verifying every standing Section 5.1 assumption under compact support.
- `Papers.«arxiv-2604.25237».ce1_not_integrable_indicator_nonsingular`,
  `Papers.«arxiv-2604.25237».ce1_not_integrable_estimator`,
  `Papers.«arxiv-2604.25237».ce1_not_memLp_two_indicator_nonsingular`,
  `Papers.«arxiv-2604.25237».ce1_not_memLp_two_estimator`,
  `Papers.«arxiv-2604.25237».ce1_not_eventually_integrable_and_memLp`:
  disproofs of finite unconditional `L¹` and `L²` moments for unmodified `m̂(0)` on `n ≥ 2`.

## Source correspondence

- Section 5.1 (`gclpr.tex:331-393`, `\label{ass:data}`–`\label{ass:variance_moment}`)
- Section 5.2 (`gclpr.tex:432, 463, 494`, `\label{prop:bias}`, `\label{prop:variance}`,
  `\label{cor:mw_consistency}`)
- Appendix A.1, A.3–A.4 (`gclpr.tex:850, 928, 986`)
-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix ENNReal

/-! ### Shared 1D Euclidean transport, uniform design density, and bandwidth sequence -/

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)

/-- Canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
def toE₁ (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

private lemma toE₁_def (r : ℝ) :
    toE₁ r = WithLp.toLp 2 (fun _ : Fin 1 ↦ r) := by rfl

@[simp]
lemma toE₁_ofLp (r : ℝ) : (toE₁ r).ofLp 0 = r := by rfl

lemma toE₁_surj (t : EuclideanSpace ℝ (Fin 1)) : toE₁ (t.ofLp 0) = t := by
  ext i
  rw [Fin.eq_zero i]
  rfl

lemma toE₁_inj : Function.Injective toE₁ := fun r₁ r₂ h ↦ by
  simpa [toE₁_ofLp] using congrArg (fun t : E₁ ↦ t.ofLp 0) h

lemma norm_e₁ (t : EuclideanSpace ℝ (Fin 1)) : ‖t‖ = |t.ofLp 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]

lemma continuous_ofLp₀ : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

lemma measurable_ofLp₀ : Measurable (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) :=
  continuous_ofLp₀.measurable

lemma continuous_toE₁ : Continuous toE₁ := by
  change Continuous (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

lemma measurable_toE₁ : Measurable toE₁ :=
  continuous_toE₁.measurable

private lemma measurePreserving_ofLp₀ :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) volume volume :=
  TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)

lemma measurePreserving_toE₁ : MeasurePreserving toE₁ volume volume := by
  let e : E₁ ≃ᵐ ℝ :=
    { toFun := fun t ↦ t.ofLp 0
      invFun := toE₁
      left_inv := toE₁_surj
      right_inv := toE₁_ofLp
      measurable_toFun := measurable_ofLp₀
      measurable_invFun := measurable_toE₁ }
  have he : MeasurePreserving e volume volume := measurePreserving_ofLp₀
  exact he.symm

lemma integral_e₁ (f : ℝ → ℝ) :
    ∫ t : EuclideanSpace ℝ (Fin 1), f (t.ofLp 0) = ∫ r : ℝ, f r := by
  simpa using TauCeti.setIntegral_comp_euclideanSpace_proj_preimage f Set.univ (0 : Fin 1)

/-- Scalar shrinking bandwidth `(n + 2)^{-1/3}` shared by both counterexamples. -/
noncomputable def ceScalarBandwidth (n : ℕ) : ℝ :=
  (n + 2 : ℝ) ^ (-(1 / 3 : ℝ))

lemma ceScalarBandwidth_def (n : ℕ) :
    ceScalarBandwidth n = (n + 2 : ℝ) ^ (-(1 / 3 : ℝ)) := by rfl

/-- Shared shrinking 1×1 bandwidth matrix `H_n = (n + 2)^{-1/3} I_1` used in both
counterexamples. -/
noncomputable def counterexampleBandwidth (n : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ((n + 2 : ℝ) ^ (-(1 / 3 : ℝ))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

lemma counterexampleBandwidth_eq (n : ℕ) :
    counterexampleBandwidth n = ceScalarBandwidth n • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [ceScalarBandwidth_def]
  rfl

lemma ceScalarBandwidth_pos (n : ℕ) : 0 < ceScalarBandwidth n := by
  rw [ceScalarBandwidth_def]
  exact Real.rpow_pos_of_pos (by positivity) _

lemma ceScalarBandwidth_lt_one (n : ℕ) : ceScalarBandwidth n < 1 := by
  have hbase : (1 : ℝ) < (n + 2 : ℝ) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpow : (1 : ℝ) < (n + 2 : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_lt_rpow hbase (by norm_num)
  have hEq : ceScalarBandwidth n = ((n + 2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [ceScalarBandwidth_def, Real.rpow_neg (by positivity)]
  rw [hEq]
  exact inv_lt_one_of_one_lt₀ hpow

lemma ceScalarBandwidth_pow_three (n : ℕ) :
    (ceScalarBandwidth n) ^ 3 = (n + 2 : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ n + 2 := by positivity
  rw [ceScalarBandwidth_def, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num [Real.rpow_neg_one]

private lemma tendsto_ceScalarBandwidth_zero :
    Tendsto ceScalarBandwidth atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases Metric.tendsto_atTop.mp hinv (ε ^ 3) (pow_pos hε 3) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (ceScalarBandwidth_pos n)]
  have hlt : ((n : ℝ) + 2)⁻¹ < ε ^ 3 := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      using hN n hn
  have hpow : (ceScalarBandwidth n) ^ 3 < ε ^ 3 := by
    rwa [ceScalarBandwidth_pow_three]
  exact lt_of_pow_lt_pow_left₀ 3 hε.le hpow

lemma counterexampleBandwidth_det (n : ℕ) :
    (counterexampleBandwidth n).det = ceScalarBandwidth n := by
  rw [counterexampleBandwidth_eq, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
    mul_one]

lemma posDef_counterexampleBandwidth (n : ℕ) :
    (counterexampleBandwidth n).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [counterexampleBandwidth_eq]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.conjTranspose_apply]
  · rw [counterexampleBandwidth_eq]
    have hsum : ∀ f : Fin 1 → ℝ → ℝ, (∀ i, f i 0 = 0) → x.sum f = f 0 (x 0) := fun f hf ↦ by
      rw [Finsupp.sum_fintype _ _ hf, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
    rw [hsum _ (fun i ↦ by simp)]
    rw [hsum _ (fun j ↦ by simp)]
    simp only [star_trivial, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      exact Finsupp.ext fun j ↦ by rw [Fin.eq_zero j]; exact h0
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    calc
      0 < ceScalarBandwidth n * (x 0 * x 0) := mul_pos (ceScalarBandwidth_pos n) hsq
      _ = x 0 * ceScalarBandwidth n * x 0 := by ring

lemma tendsto_bandwidthOpNorm_counterexampleBandwidth :
    Tendsto (fun n ↦ bandwidthOpNorm (counterexampleBandwidth n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ bandwidthOpNorm_nonneg _) (fun n ↦ ?_)
    tendsto_ceScalarBandwidth_zero
  rw [bandwidthOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (ceScalarBandwidth_pos n).le fun v ↦ ?_
  have hApp : (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (counterexampleBandwidth n))) v =
      applyMatrix (counterexampleBandwidth n) v := by
    rw [applyMatrix_def]; rfl
  rw [hApp, counterexampleBandwidth_eq, applyMatrix_smul_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos (ceScalarBandwidth_pos n)]

lemma tendsto_nh_top_counterexampleBandwidth :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * |(counterexampleBandwidth n).det|) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B : ℝ := max b 0
  refine ⟨max 2 (Nat.ceil (3 * B ^ 3)), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : 3 * B ^ 3 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  rw [counterexampleBandwidth_det, abs_of_pos (ceScalarBandwidth_pos n)]
  have hnonneg : 0 ≤ (n : ℝ) * ceScalarBandwidth n :=
    mul_nonneg (Nat.cast_nonneg n) (ceScalarBandwidth_pos n).le
  have hpow : B ^ 3 ≤ ((n : ℝ) * ceScalarBandwidth n) ^ 3 := by
    rw [mul_pow, ceScalarBandwidth_pow_three]
    have hn_pos : (0 : ℝ) < n := by positivity
    have h2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      linarith
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
      linarith
    calc
      B ^ 3 ≤ (n : ℝ) / 3 := by linarith
      _ ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
      _ = (n : ℝ) ^ 3 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) + 2)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (by positivity) (by positivity)).mpr h2) (by positivity)
  exact le_trans (le_max_left b 0) (le_of_pow_le_pow_left₀ three_ne_zero hnonneg hpow)

/-- Design density `f_Z(u) = uniformPDFReal (-1) 1 (u_0)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def uniformDesignDensity (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  TauCeti.Probability.uniformPDFReal (-1) 1 (u.ofLp 0)

@[simp]
lemma uniformDesignDensity_apply (u : EuclideanSpace ℝ (Fin 1)) :
    uniformDesignDensity u = TauCeti.Probability.uniformPDFReal (-1) 1 (u.ofLp 0) := by rfl

lemma uniformDesignDensity_nonneg (u : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ uniformDesignDensity u := by
  rw [uniformDesignDensity_apply]
  by_cases hu : u.ofLp 0 ∈ Set.Ioc (-1 : ℝ) 1
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hu]; norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hu]

lemma measurable_uniformDesignDensity : Measurable uniformDesignDensity :=
  TauCeti.Probability.measurable_uniformPDFReal.comp measurable_ofLp₀

lemma uniformDesignDensity_eq_half {u : EuclideanSpace ℝ (Fin 1)} (hu : |u.ofLp 0| < 1) :
    uniformDesignDensity u = 1 / 2 := by
  rw [uniformDesignDensity_apply, TauCeti.Probability.uniformPDFReal_of_mem]
  · norm_num
  · rcases abs_lt.mp hu with ⟨h1, h2⟩
    exact ⟨h1, h2.le⟩

lemma map_toE₁_uniformMeasure :
    (TauCeti.Probability.uniformMeasure (-1) 1).map toE₁ =
      volume.withDensity fun u : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (uniformDesignDensity u) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  have hDens : (fun r : ℝ ↦ pdf.uniformPDF (Set.Ioc (-1 : ℝ) 1) r volume) =
      fun r ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (-1) 1 r) := by
    ext r
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal r
  rw [hDens]
  ext s hs
  rw [Measure.map_apply measurable_toE₁ hs,
    withDensity_apply _ (measurable_toE₁ hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_toE₁ hs), ← lintegral_indicator hs]
  have hInd : (toE₁ ⁻¹' s).indicator
      (fun r ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (-1) 1 r)) =
      (fun r ↦ s.indicator (fun u : E₁ ↦ ENNReal.ofReal (uniformDesignDensity u))
        (toE₁ r)) := by
    ext r
    by_cases hr : toE₁ r ∈ s <;> simp [hr, Set.mem_preimage, uniformDesignDensity_apply, toE₁_ofLp]
  rw [hInd]
  exact measurePreserving_toE₁.lintegral_comp_emb (measurable_toE₁.measurableEmbedding toE₁_inj)
    (fun u ↦ s.indicator (fun u ↦ ENNReal.ofReal (uniformDesignDensity u)) u)

lemma uniformMeasure_sub_interval {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure (-1) 1 (Set.Ioc a b) = ENNReal.ofReal ((b - a) / 2) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Ioc a b ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc a b :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb)
  rw [hinter, Real.volume_Ioc, show (1 : ℝ) - (-1) = 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by norm_num), mul_comm, div_eq_mul_inv]

private lemma uniformMeasure_Icc_sub_interval {a b : ℝ} (ha : -1 < a) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure (-1) 1 (Set.Icc a b) = ENNReal.ofReal ((b - a) / 2) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1 = Set.Icc a b :=
    Set.inter_eq_left.mpr fun _ hx ↦ ⟨lt_of_lt_of_le ha hx.1, le_trans hx.2 hb⟩
  rw [hinter, Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by norm_num), mul_comm, div_eq_mul_inv]

/-! ### Counterexample 1: Unbounded unconditional moments of `m̂(0)` -/

/-- Epanechnikov kernel `K_0(t) = (3 / 4) (1 - t_0^2) 1_{|t_0| ≤ 1}` on `ℝ^1`. -/
noncomputable def epanechnikovKernel (t : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if |t.ofLp 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (t.ofLp 0) ^ 2) else 0

@[simp]
lemma epanechnikovKernel_apply (t : EuclideanSpace ℝ (Fin 1)) :
    epanechnikovKernel t =
      if |t.ofLp 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (t.ofLp 0) ^ 2) else 0 := by rfl

private lemma epanechnikovKernel_eq_max (t : E₁) :
    epanechnikovKernel t = max 0 ((3 / 4 : ℝ) * (1 - (t.ofLp 0) ^ 2)) := by
  rw [epanechnikovKernel_apply]
  split_ifs with ht
  · have hsq : (t.ofLp 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (t.ofLp 0), abs_le.mp ht]
    exact (max_eq_right (by linarith)).symm
  · have hlt : 1 < |t.ofLp 0| := lt_of_not_ge ht
    have hsq : 1 < (t.ofLp 0) ^ 2 := by nlinarith [sq_abs (t.ofLp 0)]
    exact (max_eq_left (by linarith)).symm

private lemma continuous_epanechnikovKernel : Continuous epanechnikovKernel := by
  rw [show epanechnikovKernel = fun t : E₁ ↦ max 0 ((3 / 4 : ℝ) * (1 - (t.ofLp 0) ^ 2)) from
    funext epanechnikovKernel_eq_max]
  exact continuous_const.max (continuous_const.mul (continuous_const.sub (continuous_ofLp₀.pow 2)))

private lemma hasCompactSupport_epanechnikovKernel :
    HasCompactSupport epanechnikovKernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₁) 1) ?_
  intro t ht
  rw [Function.mem_support, epanechnikovKernel_apply] at ht
  have hle : |t.ofLp 0| ≤ 1 := by
    by_contra hnot
    exact ht (ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h))
  simpa [Metric.mem_closedBall, dist_zero_right, norm_e₁] using hle

private lemma epanechnikovKernel_nonneg (t : E₁) : 0 ≤ epanechnikovKernel t := by
  rw [epanechnikovKernel_eq_max]
  exact le_max_left _ _

private lemma epanechnikovKernel_even (t : E₁) :
    epanechnikovKernel (-t) = epanechnikovKernel t := by
  simp [epanechnikovKernel_apply]

private lemma epanechnikovKernel_integral_one :
    ∫ t : E₁, epanechnikovKernel t = 1 := by
  have h1 : (fun t : E₁ ↦ epanechnikovKernel t) =
      fun t ↦ Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun r ↦ (3 / 4 : ℝ) * (1 - r ^ 2)) (t.ofLp 0) := by
    ext t
    simp only [epanechnikovKernel_apply, Set.indicator_apply, Set.mem_Icc, abs_le]
  rw [h1, integral_e₁, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable
      (continuous_pow 2) _ _),
    intervalIntegral.integral_const, integral_pow]
  norm_num

private lemma epanechnikovKernel_integral_lin :
    ∫ t : E₁, t.ofLp 0 * epanechnikovKernel t = 0 := by
  have h1 : (fun t : E₁ ↦ t.ofLp 0 * epanechnikovKernel t) =
      fun t ↦ Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun r ↦ r * ((3 / 4 : ℝ) * (1 - r ^ 2))) (t.ofLp 0) := by
    ext t
    simp only [epanechnikovKernel_apply, Set.indicator_apply, Set.mem_Icc, abs_le]
    split_ifs <;> ring
  rw [h1, integral_e₁, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hEq : (fun r : ℝ ↦ r * ((3 / 4 : ℝ) * (1 - r ^ 2))) =
      fun r ↦ (3 / 4 : ℝ) * (r - r ^ 3) := by ext r; ring
  rw [hEq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((continuous_pow 3).intervalIntegrable _ _)]
  simp only [integral_pow]
  change (3 / 4 : ℝ) * ((∫ x : ℝ in (-1 : ℝ)..1, x) - _) = 0
  rw [integral_id]
  norm_num

private lemma epanechnikovKernel_integral_sq :
    ∫ t : E₁, (t.ofLp 0) ^ 2 * epanechnikovKernel t = 1 / 5 := by
  have h1 : (fun t : E₁ ↦ (t.ofLp 0) ^ 2 * epanechnikovKernel t) =
      fun t ↦ Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun r ↦ r ^ 2 * ((3 / 4 : ℝ) * (1 - r ^ 2))) (t.ofLp 0) := by
    ext t
    simp only [epanechnikovKernel_apply, Set.indicator_apply, Set.mem_Icc, abs_le]
    split_ifs <;> ring
  rw [h1, integral_e₁, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hEq : (fun r : ℝ ↦ r ^ 2 * ((3 / 4 : ℝ) * (1 - r ^ 2))) =
      fun r ↦ (3 / 4 : ℝ) * (r ^ 2 - r ^ 4) := by ext r; ring
  rw [hEq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (continuous_pow 2) _ _)
      (Continuous.intervalIntegrable (continuous_pow 4) _ _),
    integral_pow, integral_pow]
  norm_num

private def multiIndex11EquivFin2 : MultiIndex 1 1 ≃ Fin 2 where
  toFun α := ⟨α.exp 0, Nat.lt_succ_of_le (α.exp_le 0)⟩
  invFun k := ⟨fun _ ↦ k.1, by simp [Nat.le_of_lt_succ k.2]⟩
  left_inv α := by ext j; rw [Fin.eq_zero j]
  right_inv k := by ext; rfl

private lemma isUnit_det_M0_epanechnikov :
    IsUnit (kernelMomentMatrix 1 1 epanechnikovKernel).det := by
  let e := multiIndex11EquivFin2
  rw [← Matrix.det_reindex_self e (kernelMomentMatrix 1 1 epanechnikovKernel),
    Matrix.det_fin_two]
  have h00 : (kernelMomentMatrix 1 1 epanechnikovKernel).reindex e e 0 0 = 1 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, kernelMomentMatrix_apply]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      e, multiIndex11EquivFin2, Equiv.coe_fn_symm_mk, Fin.val_zero, pow_zero, one_mul]
    exact epanechnikovKernel_integral_one
  have h01 : (kernelMomentMatrix 1 1 epanechnikovKernel).reindex e e 0 1 = 0 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, kernelMomentMatrix_apply]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      e, multiIndex11EquivFin2, Equiv.coe_fn_symm_mk, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_mul]
    exact epanechnikovKernel_integral_lin
  have h10 : (kernelMomentMatrix 1 1 epanechnikovKernel).reindex e e 1 0 = 0 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, kernelMomentMatrix_apply]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      e, multiIndex11EquivFin2, Equiv.coe_fn_symm_mk, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      mul_one]
    exact epanechnikovKernel_integral_lin
  have h11 : (kernelMomentMatrix 1 1 epanechnikovKernel).reindex e e 1 1 = 1 / 5 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, kernelMomentMatrix_apply]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      e, multiIndex11EquivFin2, Equiv.coe_fn_symm_mk, Fin.val_one, pow_one, ← sq]
    exact epanechnikovKernel_integral_sq
  rw [h00, h01, h10, h11]
  norm_num

/-- `HasCompactSupport` and `IsEuclideanKernelRegular` for `epanechnikovKernel` with `p = 1` and
`counterexampleBandwidth`. -/
theorem ce1_kernel_regular :
    HasCompactSupport epanechnikovKernel ∧
      IsEuclideanKernelRegular 1 epanechnikovKernel counterexampleBandwidth where
  left := hasCompactSupport_epanechnikovKernel
  right :=
    { measurable_K₀ := continuous_epanechnikovKernel.measurable
      nonneg_K₀ := epanechnikovKernel_nonneg
      even_K₀ := epanechnikovKernel_even
      integrable_moment := fun k _ ↦
        ((continuous_norm.pow k).mul continuous_epanechnikovKernel).integrable_of_hasCompactSupport
          (hasCompactSupport_epanechnikovKernel.mul_left)
      integral_eq_one := epanechnikovKernel_integral_one
      posDef_H := posDef_counterexampleBandwidth
      tendsto_opNorm_zero := tendsto_bandwidthOpNorm_counterexampleBandwidth
      tendsto_nh_top := tendsto_nh_top_counterexampleBandwidth
      integrable_M₀ := fun α γ ↦ by
        have hCont : Continuous (fun t : E₁ ↦
            monomialBasis 1 1 t α * monomialBasis 1 1 t γ * epanechnikovKernel t) := by
          simp_rw [monomialBasis_apply]
          exact ((continuous_finsetProd Finset.univ fun j _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.pow _).mul
            (continuous_finsetProd Finset.univ fun j _ ↦
              (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.pow _)).mul
            continuous_epanechnikovKernel
        exact hCont.integrable_of_hasCompactSupport hasCompactSupport_epanechnikovKernel.mul_left
      integrable_Ω₀ := fun α γ ↦ by
        have hEq : (fun t : E₁ ↦
            monomialBasis 1 1 t α * monomialBasis 1 1 t γ * (epanechnikovKernel t) ^ 2) =
            fun t ↦ (monomialBasis 1 1 t α * monomialBasis 1 1 t γ * epanechnikovKernel t) *
              epanechnikovKernel t := by ext t; ring
        have hCont : Continuous (fun t : E₁ ↦
            (monomialBasis 1 1 t α * monomialBasis 1 1 t γ * epanechnikovKernel t) *
              epanechnikovKernel t) := by
          simp_rw [monomialBasis_apply]
          exact (((continuous_finsetProd Finset.univ fun j _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.pow _).mul
            (continuous_finsetProd Finset.univ fun j _ ↦
              (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.pow _)).mul
            continuous_epanechnikovKernel).mul continuous_epanechnikovKernel
        rw [hEq]
        exact hCont.integrable_of_hasCompactSupport hasCompactSupport_epanechnikovKernel.mul_left
      isUnit_det_M₀ := isUnit_det_M0_epanechnikov }

private noncomputable def ce1BoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance instIsProbabilityMeasureCe1Bool : IsProbabilityMeasure ce1BoolMeasure := by
  refine ⟨?_⟩
  rw [ce1BoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, ← two_mul]
  rw [mul_one]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma ce1BoolMeasure_singleton (b : Bool) : ce1BoolMeasure {b} = 2⁻¹ := by
  rw [ce1BoolMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

private lemma ce1BoolMeasure_integral (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂ce1BoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  have hInt : ∀ μ : Measure Bool, [IsFiniteMeasure μ] → Integrable f μ := fun μ _ ↦
    Integrable.of_finite
  rw [ce1BoolMeasure, integral_smul_measure, integral_add_measure (hInt _) (hInt _),
    integral_dirac, integral_dirac]
  norm_num

private noncomputable def ce1StepMeasure : Measure (ℝ × Bool) :=
  (TauCeti.Probability.uniformMeasure (-1) 1).prod ce1BoolMeasure

private instance instIsProbabilityMeasureCe1Step : IsProbabilityMeasure ce1StepMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  unfold ce1StepMeasure
  infer_instance

/-- Canonical i.i.d. probability measure for Counterexample 1 on `ℕ → ℝ × Bool`. -/
noncomputable def ce1Measure : Measure (ℕ → ℝ × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ ce1StepMeasure)

instance instIsProbabilityMeasureCe1Measure : IsProbabilityMeasure ce1Measure := by
  unfold ce1Measure
  infer_instance

/-- Classical local-linear Epanechnikov kernel (`J = 0`) for Counterexample 1. -/
noncomputable def ce1Kernel :
    DecomposedKernel (EuclideanSpace ℝ (Fin 1)) 1 0
      (Fin.elim0 : Fin 0 → Type) (Fin.elim0 : Fin 0 → Type) :=
  standardLprKernel.{0, 0} 1 epanechnikovKernel

@[simp]
lemma ce1Kernel_baseKernel : ce1Kernel.baseKernel = epanechnikovKernel :=
  standardLprKernel_baseKernel.{0, 0} 1 epanechnikovKernel

/-- Predictor sample `X_i(ω) ∈ ℝ^1` for Counterexample 1, distributed `Uniform(-1, 1)`. -/
def ce1X (i : ℕ) (ω : ℕ → ℝ × Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (ω i).1)

/-- Response sample `Y_i(ω) ∈ {-1, 1}` (independent Rademacher noise) for Counterexample 1. -/
def ce1Y (i : ℕ) (ω : ℕ → ℝ × Bool) : ℝ :=
  if (ω i).2 then 1 else -1

private def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def ce1RademacherMeasure : Measure ℝ :=
  ce1BoolMeasure.map rademacherVal

private instance instIsProbabilityMeasureCe1Rademacher :
    IsProbabilityMeasure ce1RademacherMeasure := by
  refine ⟨?_⟩
  rw [ce1RademacherMeasure, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Conditional predictor kernel `κ_X(u) = δ_u` for Counterexample 1. -/
noncomputable def ce1CondKernelX :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  Kernel.deterministic id measurable_id

/-- Conditional response kernel `κ_Y(x') = Rademacher` for Counterexample 1. -/
noncomputable def ce1CondKernelY : Kernel (EuclideanSpace ℝ (Fin 1)) ℝ :=
  Kernel.const (EuclideanSpace ℝ (Fin 1)) ce1RademacherMeasure

/-- Joint conditional distribution kernel `κ(u) = δ_u ⊗ Rademacher` for Counterexample 1. -/
noncomputable def ce1CondKernel :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  ce1CondKernelX ⊗ₖ (ce1CondKernelY.comap Prod.snd measurable_snd)

instance instIsMarkovKernelCe1CondKernelX : IsMarkovKernel ce1CondKernelX := by
  unfold ce1CondKernelX; infer_instance

instance instIsMarkovKernelCe1CondKernelY : IsMarkovKernel ce1CondKernelY := by
  unfold ce1CondKernelY; infer_instance

instance instIsMarkovKernelCe1CondKernel : IsMarkovKernel ce1CondKernel := by
  unfold ce1CondKernel; infer_instance

private lemma ce1CondKernel_apply (u : E₁) :
    ce1CondKernel u = (Measure.dirac u).prod ce1RademacherMeasure := by
  have hComap : ce1CondKernelY.comap Prod.snd measurable_snd =
      Kernel.const (E₁ × E₁) ce1RademacherMeasure := by
    ext p s hs; rfl
  rw [ce1CondKernel, hComap]
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.prod_apply hs]
  simp [ce1CondKernelX, Kernel.deterministic_apply]

private lemma ce1_condWeight (u : E₁) :
    ce1Kernel.condWeight ce1CondKernel 0 u = 1 := by
  rw [DecomposedKernel.condWeight_apply]
  have h1 : (fun xy : E₁ × ℝ ↦ ce1Kernel.contextWeight 0 xy.1) = fun _ ↦ (1 : ℝ) := by
    ext xy; simp [ce1Kernel]
  rw [h1]
  simp [probReal_univ]

private lemma ce1Rademacher_integrable_id :
    Integrable (fun y : ℝ ↦ y) ce1RademacherMeasure := by
  rw [ce1RademacherMeasure]
  exact (integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable).mpr
    Integrable.of_finite

private lemma ce1Rademacher_integrable_sq :
    Integrable (fun y : ℝ ↦ y ^ 2) ce1RademacherMeasure := by
  rw [ce1RademacherMeasure]
  exact (integrable_map_measure (by fun_prop) (measurable_of_finite _).aemeasurable).mpr
    Integrable.of_finite

private lemma ce1Rademacher_integral_id :
    ∫ y : ℝ, y ∂ce1RademacherMeasure = 0 := by
  rw [ce1RademacherMeasure, integral_map (measurable_of_finite _).aemeasurable
    (by fun_prop), ce1BoolMeasure_integral]
  simp [rademacherVal]

private lemma ce1Rademacher_integral_sq :
    ∫ y : ℝ, y ^ 2 ∂ce1RademacherMeasure = 1 := by
  rw [ce1RademacherMeasure, integral_map (measurable_of_finite _).aemeasurable
    (by fun_prop), ce1BoolMeasure_integral]
  simp [rademacherVal]
  norm_num

private lemma ce1_smoothedMean (u : E₁) :
    ce1Kernel.smoothedMean ce1CondKernel 0 u = 0 := by
  rw [DecomposedKernel.smoothedMean_apply, ce1_condWeight, div_one,
    DecomposedKernel.condWeightedResponse_apply, ce1CondKernel_apply]
  have h1 : (fun xy : E₁ × ℝ ↦ xy.2 * ce1Kernel.contextWeight 0 xy.1) = fun xy ↦ xy.2 := by
    ext xy; simp [ce1Kernel]
  rw [h1, integral_prod_symm _ (ce1Rademacher_integrable_id.comp_snd (μ := Measure.dirac u))]
  simp [ce1Rademacher_integral_id]

private lemma ce1_hasCondDistrib :
    HasCondDistrib (fun ω ↦ (ce1X 0 ω, ce1Y 0 ω)) (fun ω ↦ ce1Kernel.chart (ce1X 0 ω))
      ce1CondKernel ce1Measure := by
  have hmX : Measurable (ce1X 0) :=
    measurable_toE₁.comp (measurable_fst.comp (continuous_apply 0).measurable)
  have hmY : Measurable (ce1Y 0) :=
    (measurable_of_finite rademacherVal).comp (measurable_snd.comp (continuous_apply 0).measurable)
  have hChart : ce1Kernel.chart = id := standardLprKernel_chart 1 epanechnikovKernel
  have hmChart : Measurable (fun ω ↦ ce1Kernel.chart (ce1X 0 ω)) := by
    rw [hChart]
    exact hmX
  refine ⟨(hmChart.prodMk (hmX.prodMk hmY)).aemeasurable, ?_⟩
  have hEval0 : ce1Measure.map (fun ω ↦ ω 0) = ce1StepMeasure := by
    rw [ce1Measure, Measure.infinitePi_map_eval]
  have hm0 : Measurable (fun ω : ℕ → ℝ × Bool ↦ ω 0) := (continuous_apply 0).measurable
  have hPair0 : ce1Measure.map (fun ω ↦ (ce1X 0 ω, ce1Y 0 ω)) =
      ((TauCeti.Probability.uniformMeasure (-1) 1).map toE₁).prod ce1RademacherMeasure := by
    have hComp : (fun ω : ℕ → ℝ × Bool ↦ (ce1X 0 ω, ce1Y 0 ω)) =
        Prod.map toE₁ rademacherVal ∘ (fun ω ↦ ω 0) := rfl
    rw [hComp, ← Measure.map_map (measurable_toE₁.prodMap (measurable_of_finite rademacherVal))
      hm0, hEval0, ce1StepMeasure,
      ← Measure.map_prod_map _ _ measurable_toE₁ (measurable_of_finite rademacherVal)]
    rfl
  have hMapX : ce1Measure.map (fun ω ↦ ce1Kernel.chart (ce1X 0 ω)) =
      (TauCeti.Probability.uniformMeasure (-1) 1).map toE₁ := by
    rw [hChart]
    have hComp : (fun ω : ℕ → ℝ × Bool ↦ id (ce1X 0 ω)) =
        toE₁ ∘ Prod.fst ∘ (fun ω ↦ ω 0) := rfl
    rw [hComp, ← Measure.map_map measurable_toE₁ (measurable_fst.comp hm0),
      ← Measure.map_map measurable_fst hm0, hEval0, ce1StepMeasure]
    rw [show Measure.map Prod.fst
          ((TauCeti.Probability.uniformMeasure (-1) 1).prod ce1BoolMeasure) =
        ((TauCeti.Probability.uniformMeasure (-1) 1).prod ce1BoolMeasure).fst from rfl,
      Measure.fst_prod]
  have hLHS : ce1Measure.map (fun ω ↦ (ce1Kernel.chart (ce1X 0 ω), (ce1X 0 ω, ce1Y 0 ω))) =
      (((TauCeti.Probability.uniformMeasure (-1) 1).map toE₁).prod ce1RademacherMeasure).map
        (fun p : E₁ × ℝ ↦ (p.1, p)) := by
    rw [hChart]
    have hMeasPair : Measurable (fun p : E₁ × ℝ ↦ (p.1, p)) := measurable_fst.prodMk measurable_id
    have hComp : (fun ω : ℕ → ℝ × Bool ↦ (id (ce1X 0 ω), (ce1X 0 ω, ce1Y 0 ω))) =
        (fun p : E₁ × ℝ ↦ (p.1, p)) ∘ (fun ω ↦ (ce1X 0 ω, ce1Y 0 ω)) := rfl
    rw [hComp, ← Measure.map_map hMeasPair (hmX.prodMk hmY), hPair0]
  rw [hLHS, hMapX]
  ext s hs
  have hMeasPair : Measurable (fun p : E₁ × ℝ ↦ (p.1, p)) := measurable_fst.prodMk measurable_id
  rw [Measure.map_apply hMeasPair hs, Measure.compProd_apply hs,
    Measure.prod_apply (hMeasPair hs)]
  congr 1
  ext u
  rw [ce1CondKernel_apply, Measure.prod_apply (measurable_prodMk_left hs), lintegral_dirac]
  rfl

/-- All standing Section 5.1 assumptions (`IsDesignSmoothAt`, `IsObservationRegressionModel`,
`IsEuclideanKernelRegular`, `HasCompactSupport`, `IsContextKernelRegularAt`,
`IsContextWeightPositiveAt`, and `IsResidualMomentRegularAt`) hold on Counterexample 1. -/
theorem ce1_assumptions :
    IsDesignSmoothAt (p := 1) ce1Measure ce1X ce1Y (ce1X 0) (ce1Y 0) ce1Kernel ce1CondKernel
        uniformDesignDensity 0 ∧
      IsObservationRegressionModel ce1Kernel (fun _ : EuclideanSpace ℝ (Fin 1) ↦ ())
        (fun _ _ ↦ 0) (fun _ _ ↦ 1) ce1CondKernelX ce1CondKernelY ∧
      IsEuclideanKernelRegular 1 epanechnikovKernel counterexampleBandwidth ∧
      HasCompactSupport epanechnikovKernel ∧
      IsContextKernelRegularAt ce1Kernel ce1CondKernel 0 ∧
      IsContextWeightPositiveAt ce1Kernel ce1CondKernel 0 ∧
      IsResidualMomentRegularAt ce1Kernel ce1CondKernel 0 := by
  have hmX : ∀ i, Measurable (ce1X i) := fun i ↦
    measurable_toE₁.comp (measurable_fst.comp (continuous_apply i).measurable)
  have hmY : ∀ i, Measurable (ce1Y i) := fun i ↦
    (measurable_of_finite rademacherVal).comp (measurable_snd.comp (continuous_apply i).measurable)
  have hChart : ce1Kernel.chart = id := standardLprKernel_chart 1 epanechnikovKernel
  have hData : IsDesignSmoothAt (p := 1) ce1Measure ce1X ce1Y (ce1X 0) (ce1Y 0)
      ce1Kernel ce1CondKernel uniformDesignDensity 0 :=
    { measurable_chart := by rw [hChart]; exact measurable_id
      measurable_X₀ := hmX 0
      measurable_Y₀ := hmY 0
      measurable_X := hmX
      measurable_Y := hmY
      iid_indep := iIndepFun_infinitePi fun i ↦
        (measurable_toE₁.comp measurable_fst).prodMk
          ((measurable_of_finite rademacherVal).comp measurable_snd)
      iid_ident := fun i ↦
        { aemeasurable_fst := ((hmX i).prodMk (hmY i)).aemeasurable
          aemeasurable_snd := ((hmX 0).prodMk (hmY 0)).aemeasurable
          map_eq := by
            have hMap (k : ℕ) : ce1Measure.map (fun ω ↦ (ce1X k ω, ce1Y k ω)) =
                ce1StepMeasure.map (fun p ↦ (toE₁ p.1, rademacherVal p.2)) := by
              have hC : (fun ω ↦ (ce1X k ω, ce1Y k ω)) =
                  (fun p : ℝ × Bool ↦ (toE₁ p.1, rademacherVal p.2)) ∘ (fun ω ↦ ω k) := rfl
              have hmp : Measurable (fun p : ℝ × Bool ↦ (toE₁ p.1, rademacherVal p.2)) :=
                (measurable_toE₁.comp measurable_fst).prodMk
                  ((measurable_of_finite rademacherVal).comp measurable_snd)
              have hmk : Measurable (fun ω : ℕ → ℝ × Bool ↦ ω k) :=
                (continuous_apply k).measurable
              rw [hC, ← Measure.map_map hmp hmk, ce1Measure, Measure.infinitePi_map_eval]
            rw [hMap i, hMap 0] }
      hasCondDistrib := ce1_hasCondDistrib
      fZ_nonneg := uniformDesignDensity_nonneg
      measurable_fZ := measurable_uniformDesignDensity
      hasLaw_Z := ⟨Measurable.aemeasurable (by rw [hChart]; exact measurable_id.comp (hmX 0)), by
        rw [hChart]
        have hm0 : Measurable (fun ω : ℕ → ℝ × Bool ↦ ω 0) := (continuous_apply 0).measurable
        have hComp : (fun ω : ℕ → ℝ × Bool ↦ id (ce1X 0 ω)) =
            toE₁ ∘ Prod.fst ∘ (fun ω ↦ ω 0) := rfl
        rw [hComp, ← Measure.map_map measurable_toE₁ (measurable_fst.comp hm0),
          ← Measure.map_map measurable_fst hm0, ce1Measure, Measure.infinitePi_map_eval,
          ce1StepMeasure]
        rw [show Measure.map Prod.fst ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            ce1BoolMeasure) = ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            ce1BoolMeasure).fst from rfl,
          Measure.fst_prod, map_toE₁_uniformMeasure]⟩
      fZ_pos := by
        rw [hChart, id_eq, uniformDesignDensity_eq_half (by simp)]
        norm_num
      exists_local_smooth := by
        refine ⟨Metric.ball (0 : E₁) 1, Metric.isOpen_ball,
          by rw [hChart, id_eq]; exact Metric.mem_ball_self zero_lt_one, ?_, ?_, ?_⟩
        · have hEq : Set.EqOn uniformDesignDensity (fun _ ↦ (1 / 2 : ℝ)) (Metric.ball 0 1) :=
            fun u hu ↦ uniformDesignDensity_eq_half (by simpa [norm_e₁] using hu)
          exact continuousOn_const.congr hEq
        · intro u _
          rw [ce1CondKernel_apply]
          have hEq : (fun xy : E₁ × ℝ ↦ xy.2 * ce1Kernel.contextWeight 0 xy.1) = fun xy ↦ xy.2 := by
            ext xy; simp [ce1Kernel]
          rw [hEq]
          exact ce1Rademacher_integrable_id.comp_snd (μ := Measure.dirac u)
        · have hEq : Set.EqOn (ce1Kernel.smoothedMean ce1CondKernel 0) (fun _ ↦ (0 : ℝ))
              (Metric.ball 0 1) := fun u _ ↦ ce1_smoothedMean u
          exact (contDiffOn_const (c := (0 : ℝ))).congr hEq }
  have hModel : IsObservationRegressionModel ce1Kernel (fun _ : E₁ ↦ ())
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) ce1CondKernelX ce1CondKernelY :=
    { chart_ae_eq := fun u ↦ by
        simp [ce1Kernel, ce1CondKernelX, Kernel.deterministic_apply]
      integrable_sq := fun _ ↦ ce1Rademacher_integrable_sq
      cond_mean_eq := fun _ ↦ ce1Rademacher_integral_id
      cond_var_eq := fun _ ↦ by
        rw [ce1CondKernelY, Kernel.const_apply]
        simpa using ce1Rademacher_integral_sq }
  have hCtx : IsContextKernelRegularAt ce1Kernel ce1CondKernel 0 :=
    { symm_factor := fun j ↦ Fin.elim0 j
      nonneg_factor := fun j ↦ Fin.elim0 j
      exists_upper_bound := ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
      measurable_weight := by
        have hEq : ce1Kernel.contextWeight 0 = fun _ ↦ 1 := by ext u; simp [ce1Kernel]
        rw [hEq]; exact measurable_const
      locally_lipschitz := ⟨0, le_rfl, 1, zero_lt_one, fun u _ ↦ by simp⟩ }
  have hPos : IsContextWeightPositiveAt ce1Kernel ce1CondKernel 0 := by
    rw [isContextWeightPositiveAt_iff_pos, ce1_condWeight]
    exact zero_lt_one
  have hVar : IsResidualMomentRegularAt ce1Kernel ce1CondKernel 0 := by
    have hResConst : ∀ u, ce1Kernel.residualMoment ce1CondKernel 0 u = 1 := fun u ↦ by
      rw [DecomposedKernel.residualMoment_apply, ce1CondKernel_apply]
      have hEq : (fun xy : E₁ × ℝ ↦ (ce1Kernel.contextWeight 0 xy.1) ^ 2 *
          (xy.2 - ce1Kernel.smoothedMean ce1CondKernel 0 u) ^ 2) = fun xy ↦ xy.2 ^ 2 := by
        ext xy
        rw [ce1_smoothedMean]
        simp [ce1Kernel]
      rw [hEq, integral_prod_symm _ (ce1Rademacher_integrable_sq.comp_snd (μ := Measure.dirac u))]
      simp [ce1Rademacher_integral_sq]
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, fun u _ ↦ ?_, 1, zero_le_one, fun u _ ↦ ?_⟩, ?_⟩
    · rw [ce1CondKernel_apply]
      have hEq : (fun xy : E₁ × ℝ ↦ (ce1Kernel.contextWeight 0 xy.1) ^ 2 *
          (xy.2 - ce1Kernel.smoothedMean ce1CondKernel 0 u) ^ 2) = fun xy ↦ xy.2 ^ 2 := by
        ext xy
        rw [ce1_smoothedMean]
        simp [ce1Kernel]
      rw [hEq]
      exact ce1Rademacher_integrable_sq.comp_snd (μ := Measure.dirac u)
    · rw [hResConst u]
    · have hEq : ce1Kernel.residualMoment ce1CondKernel 0 = fun _ ↦ 1 := funext hResConst
      rw [hEq]
      exact continuousAt_const
  exact ⟨hData, hModel, ce1_kernel_regular.2, ce1_kernel_regular.1, hCtx, hPos, hVar⟩

/-! ### Counterexample 1: Disproof of finite moments of `m̂(0)` -/

private def ce1Event (k n : ℕ) (ω : ℕ → ℝ × Bool) : Prop :=
  let h := ceScalarBandwidth n
  (ω 0).1 ∈ Set.Icc (h / 4) (3 * h / 8) ∧
    (ω 1).1 ∈ Set.Ioc ((ω 0).1 + h * (2 : ℝ)⁻¹ ^ (k + 1)) ((ω 0).1 + h * (2 : ℝ)⁻¹ ^ k) ∧
    (∀ i : Fin n, 2 ≤ i.1 → (ω i).1 ∈ Set.Ioc h 1) ∧
    (ω 0).2 = true ∧ (ω 1).2 = false

private def ce1Set (k n : ℕ) : Set (ℕ → ℝ × Bool) :=
  {ω | ce1Event k n ω}

private lemma ce1Set_pairwise_disjoint (n : ℕ) :
    Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (ce1Set (m₁ + 3) n) (ce1Set (m₂ + 3) n) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases h1 with ⟨_, h1_ioc, _, _, _⟩
  rcases h2 with ⟨_, h2_ioc, _, _, _⟩
  have hpos : 0 < ceScalarBandwidth n := ceScalarBandwidth_pos n
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this hne.symm h2_ioc h1_ioc (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hpow : (2 : ℝ)⁻¹ ^ (m₂ + 3) ≤ (2 : ℝ)⁻¹ ^ (m₁ + 3 + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h1a : (ω 0).1 + ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (m₁ + 3 + 1) < (ω 1).1 := h1_ioc.1
  have h2b : (ω 1).1 ≤ (ω 0).1 + ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (m₂ + 3) := h2_ioc.2
  have hmul := mul_le_mul_of_nonneg_left hpow hpos.le
  linarith

private lemma ce1Set_measurable (k n : ℕ) : MeasurableSet (ce1Set k n) := by
  have h01 : Measurable (fun ω : ℕ → ℝ × Bool ↦ (ω 0).1) :=
    measurable_fst.comp (continuous_apply 0).measurable
  have h11 : Measurable (fun ω : ℕ → ℝ × Bool ↦ (ω 1).1) :=
    measurable_fst.comp (continuous_apply 1).measurable
  have h02 : Measurable (fun ω : ℕ → ℝ × Bool ↦ (ω 0).2) :=
    measurable_snd.comp (continuous_apply 0).measurable
  have h12 : Measurable (fun ω : ℕ → ℝ × Bool ↦ (ω 1).2) :=
    measurable_snd.comp (continuous_apply 1).measurable
  have hs0 : MeasurableSet {ω : ℕ → ℝ × Bool |
      (ω 0).1 ∈ Set.Icc (ceScalarBandwidth n / 4) (3 * ceScalarBandwidth n / 8)} :=
    measurableSet_Icc.preimage h01
  have hs1 : MeasurableSet {ω : ℕ → ℝ × Bool |
      (ω 1).1 - (ω 0).1 ∈
        Set.Ioc (ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (k + 1))
          (ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ k)} :=
    measurableSet_Ioc.preimage (h11.sub h01)
  have hsTail : MeasurableSet (⋂ i : Fin n,
      if 2 ≤ i.1 then {ω : ℕ → ℝ × Bool | (ω i).1 ∈ Set.Ioc (ceScalarBandwidth n) 1}
      else Set.univ) :=
    MeasurableSet.iInter fun i ↦ by
      split_ifs
      · exact measurableSet_Ioc.preimage (measurable_fst.comp (continuous_apply i.1).measurable)
      · exact MeasurableSet.univ
  have hb0 : MeasurableSet {ω : ℕ → ℝ × Bool | (ω 0).2 = true} :=
    (measurableSet_singleton true).preimage h02
  have hb1 : MeasurableSet {ω : ℕ → ℝ × Bool | (ω 1).2 = false} :=
    (measurableSet_singleton false).preimage h12
  have hEq : ce1Set k n =
      ({ω : ℕ → ℝ × Bool |
        (ω 0).1 ∈ Set.Icc (ceScalarBandwidth n / 4) (3 * ceScalarBandwidth n / 8)} ∩
      {ω : ℕ → ℝ × Bool |
        (ω 1).1 - (ω 0).1 ∈
          Set.Ioc (ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (k + 1))
            (ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ k)}) ∩
      ((⋂ i : Fin n,
        if 2 ≤ i.1 then {ω : ℕ → ℝ × Bool | (ω i).1 ∈ Set.Ioc (ceScalarBandwidth n) 1}
        else Set.univ) ∩
      ({ω : ℕ → ℝ × Bool | (ω 0).2 = true} ∩ {ω : ℕ → ℝ × Bool | (ω 1).2 = false})) := by
    ext ω
    simp only [ce1Set, ce1Event, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_Ioc]
    constructor
    · rintro ⟨h0, ⟨h1a, h1b⟩, ht, hb0', hb1'⟩
      refine ⟨⟨h0, ⟨by linarith, by linarith⟩⟩, ⟨fun i ↦ ?_, hb0', hb1'⟩⟩
      split_ifs with hi
      · exact ht i hi
      · exact Set.mem_univ _
    · rintro ⟨⟨h0, ⟨h1a, h1b⟩⟩, ⟨ht, hb0', hb1'⟩⟩
      refine ⟨h0, ⟨by linarith, by linarith⟩, fun i hi ↦ ?_, hb0', hb1'⟩
      have hti := ht i
      simp only [hi, ↓reduceIte] at hti
      exact hti
  rw [hEq]
  exact (hs0.inter hs1).inter (hsTail.inter (hb0.inter hb1))

private lemma ce1_on_event {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) {ω : ℕ → ℝ × Bool}
    (hω : ω ∈ ce1Set k n) :
    IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0 (fun i : Fin n ↦ ce1X i ω)).det ∧
      (2 : ℝ) ^ (k - 1) ≤
        |ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)| := by
  rcases hω with ⟨h0, h1, htail, hb0, hb1⟩
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  set t0 : ℝ := (ω 0).1 / h
  set t1 : ℝ := (ω 1).1 / h
  have ht0_mem : t0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hh_pos]; linarith [h0.1]
    · rw [div_le_iff₀ hh_pos]; linarith [h0.2]
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
    have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    linarith [show (2 : ℝ)⁻¹ ^ 3 = 1 / 8 by norm_num]
  have ht1_gap : (2 : ℝ)⁻¹ ^ (k + 1) < t1 - t0 ∧ t1 - t0 ≤ (2 : ℝ)⁻¹ ^ k := by
    refine ⟨?_, ?_⟩
    · have : h * (2 : ℝ)⁻¹ ^ (k + 1) < (ω 1).1 - (ω 0).1 := by linarith [h1.1]
      rw [← sub_div, lt_div_iff₀ hh_pos]
      linarith
    · have : (ω 1).1 - (ω 0).1 ≤ h * (2 : ℝ)⁻¹ ^ k := by linarith [h1.2]
      rw [← sub_div, div_le_iff₀ hh_pos]
      linarith
  have ht1_mem : t1 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      linarith [ht0_mem.1, ht1_gap.1]
    · linarith [ht0_mem.2, ht1_gap.2, hpow_le]
  have hInvH : (counterexampleBandwidth n)⁻¹ = h⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [counterexampleBandwidth_eq, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hh_pos.ne',
      one_smul]
  have hArg (i : Fin n) :
      applyMatrix (counterexampleBandwidth n)⁻¹ (ce1Kernel.chart (ce1X i ω) - ce1Kernel.chart 0) =
        toE₁ ((ω i).1 / h) := by
    simp only [ce1Kernel, standardLprKernel_chart, id_eq, sub_zero]
    rw [hInvH, applyMatrix_smul_one]
    ext j
    rw [Fin.eq_zero j]
    simp [ce1X, toE₁, div_eq_inv_mul]
  have hk0_pos : 0 < epanechnikovKernel (toE₁ t0) := by
    rw [epanechnikovKernel_apply, toE₁_ofLp,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (abs_le.mpr
        ⟨by linarith [ht0_mem.1], by linarith [ht0_mem.2]⟩))]
    nlinarith [ht0_mem.1, ht0_mem.2]
  have hk1_pos : 0 < epanechnikovKernel (toE₁ t1) := by
    rw [epanechnikovKernel_apply, toE₁_ofLp,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (abs_le.mpr
        ⟨by linarith [ht1_mem.1], by linarith [ht1_mem.2]⟩))]
    nlinarith [ht1_mem.1, ht1_mem.2]
  have hTailZero : ∀ i : Fin n, 2 ≤ i.1 →
      epanechnikovKernel (toE₁ ((ω i).1 / h)) = 0 := by
    intro i hi
    have hgt1 : 1 < (ω i).1 / h := (one_lt_div hh_pos).mpr (htail i hi).1
    rw [epanechnikovKernel_apply, toE₁_ofLp]
    exact ite_eq_right_iff.mpr fun hle ↦
      False.elim (not_le_of_gt (lt_of_lt_of_le hgt1 (le_abs_self _)) hle)
  set Xω : Fin n → E₁ := fun i ↦ ce1X i ω
  set Yω : Fin n → ℝ := fun i ↦ ce1Y i ω
  have hDetS : IsUnit (ce1Kernel.scaledMomentMatrix 1 (counterexampleBandwidth n) 0 Xω).det := by
    let e := multiIndex11EquivFin2
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    set S := ce1Kernel.scaledMomentMatrix 1 (counterexampleBandwidth n) 0 Xω
    have hEntry (a b : Fin 2) :
        S.reindex e e a b = ((n : ℝ) * |h|)⁻¹ *
          (epanechnikovKernel (toE₁ t0) * t0 ^ a.1 * t0 ^ b.1 +
            epanechnikovKernel (toE₁ t1) * t1 ^ a.1 * t1 ^ b.1) := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      dsimp only [S]
      rw [DecomposedKernel.scaledMomentMatrix_apply, counterexampleBandwidth_det]
      congr 1
      have hSum2 : ∀ f : Fin n → ℝ, (∀ i : Fin n, 2 ≤ i.1 → f i = 0) →
          ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, by omega⟩)]
        have hmem1 : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
          simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase _ f hmem1, Finset.sum_eq_zero, add_zero]
        intro i hi
        have hi0 : i.1 ≠ 0 := fun h0 ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h0)
        have hi1 : i.1 ≠ 1 := fun h1 ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h1)
        exact hf i (by omega)
      rw [hSum2]
      · dsimp only [Xω]
        rw [hArg ⟨0, by omega⟩, hArg ⟨1, by omega⟩]
        simp only [ce1Kernel, standardLprKernel_contextWeight, standardLprKernel_baseKernel,
          mul_one, monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.prod_singleton, toE₁_ofLp]
        dsimp only [e, multiIndex11EquivFin2]
        rfl
      · intro i hi
        dsimp only [Xω]
        rw [hArg i]
        simp only [ce1Kernel, standardLprKernel_contextWeight, standardLprKernel_baseKernel,
          mul_one, hTailZero i hi, zero_mul]
    rw [hEntry 0 0, hEntry 0 1, hEntry 1 0, hEntry 1 1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one]
    have hc_pos : 0 < ((n : ℝ) * |h|)⁻¹ := by positivity
    have hVal :
        ((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) + epanechnikovKernel (toE₁ t1)) *
            (((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) * t0 * t0 +
              epanechnikovKernel (toE₁ t1) * t1 * t1)) -
          ((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) * t0 +
            epanechnikovKernel (toE₁ t1) * t1) *
            (((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) * t0 +
              epanechnikovKernel (toE₁ t1) * t1)) =
        ((n : ℝ) * |h|)⁻¹ ^ 2 * epanechnikovKernel (toE₁ t0) *
          epanechnikovKernel (toE₁ t1) * (t1 - t0) ^ 2 := by ring
    rw [hVal]
    refine isUnit_iff_ne_zero.mpr (ne_of_gt ?_)
    have hgap : 0 < t1 - t0 := by
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      linarith [ht1_gap.1]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hc_pos) hk0_pos) hk1_pos) (sq_pos_of_pos hgap)
  have hBaseEven : ∀ t : E₁, ce1Kernel.baseKernel (-t) = ce1Kernel.baseKernel t := by
    intro t
    rw [ce1Kernel, standardLprKernel_baseKernel]
    exact epanechnikovKernel_even t
  have hDetG : IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0 Xω).det :=
    (ce1Kernel.isUnit_localGram_iff_scaledMomentMatrix 1 hBaseEven
      (by omega) (isUnit_iff_ne_zero.mpr (by rw [counterexampleBandwidth_det]; exact hh_pos.ne'))
      0 Xω).mpr hDetS
  refine ⟨hDetG, ?_⟩
  have hgap_pos : 0 < t1 - t0 := by
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    linarith [ht1_gap.1]
  let βStar : MultiIndex 1 1 → ℝ := fun α ↦
    if α.exp 0 = 0 then (t1 + t0) / (t1 - t0) else -2 / (h * (t1 - t0))
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hPoly0 : localPoly (ce1Kernel.chart 0) (ce1Kernel.chart (Xω i0)) βStar = Yω i0 := by
    rw [localPoly_def, dotProduct]
    have hSum : ∑ α : MultiIndex 1 1,
        monomialBasis 1 1 (ce1Kernel.chart (Xω i0) - ce1Kernel.chart 0) α * βStar α =
        (monomialBasis 1 1 (Xω i0) (multiIndex11EquivFin2.symm 0) *
            βStar (multiIndex11EquivFin2.symm 0)) +
          (monomialBasis 1 1 (Xω i0) (multiIndex11EquivFin2.symm 1) *
            βStar (multiIndex11EquivFin2.symm 1)) := by
      rw [← Equiv.sum_comp multiIndex11EquivFin2.symm]
      simp [Fin.sum_univ_two, ce1Kernel]
    rw [hSum]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      multiIndex11EquivFin2, Equiv.coe_fn_symm_mk, βStar, Xω, ce1X, Yω, ce1Y, i0]
    simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one, one_ne_zero, hb0]
    have hω0 : (ω 0).1 = h * t0 := by simp [t0, mul_div_cancel₀ _ hh_pos.ne']
    rw [hω0]
    field_simp [hh_pos.ne', hgap_pos.ne']
    ring
  have hPoly1 : localPoly (ce1Kernel.chart 0) (ce1Kernel.chart (Xω i1)) βStar = Yω i1 := by
    rw [localPoly_def, dotProduct]
    have hSum : ∑ α : MultiIndex 1 1,
        monomialBasis 1 1 (ce1Kernel.chart (Xω i1) - ce1Kernel.chart 0) α * βStar α =
        (monomialBasis 1 1 (Xω i1) (multiIndex11EquivFin2.symm 0) *
            βStar (multiIndex11EquivFin2.symm 0)) +
          (monomialBasis 1 1 (Xω i1) (multiIndex11EquivFin2.symm 1) *
            βStar (multiIndex11EquivFin2.symm 1)) := by
      rw [← Equiv.sum_comp multiIndex11EquivFin2.symm]
      simp [Fin.sum_univ_two, ce1Kernel]
    rw [hSum]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      multiIndex11EquivFin2, Equiv.coe_fn_symm_mk, βStar, Xω, ce1X, Yω, ce1Y, i1]
    simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one, one_ne_zero, hb1,
      Bool.false_eq_true]
    have hω1 : (ω 1).1 = h * t1 := by simp [t1, mul_div_cancel₀ _ hh_pos.ne']
    rw [hω1]
    field_simp [hh_pos.ne', hgap_pos.ne']
    ring
  have hEvalZero : ∀ i : Fin n, 2 ≤ i.1 →
      ce1Kernel.eval (counterexampleBandwidth n) 0 (Xω i) = 0 := by
    intro i hi
    rw [ce1Kernel.eval_eq_chart_sub hBaseEven]
    simp only [ce1Kernel, standardLprKernel_contextWeight, mul_one, rescaledKernel_apply,
      standardLprKernel_baseKernel]
    have harg := hArg i
    simp only [ce1Kernel] at harg
    rw [harg, hTailZero i hi, mul_zero]
  have hLossZero : ce1Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω βStar = 0 := by
    rw [DecomposedKernel.loss_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · have hi : i = i0 := Fin.ext hi0
      rw [hi, hPoly0, sub_self, sq, zero_mul, zero_mul]
    · by_cases hi1 : i.1 = 1
      · have hi : i = i1 := Fin.ext hi1
        rw [hi, hPoly1, sub_self, sq, zero_mul, zero_mul]
      · rw [hEvalZero i (by omega), mul_zero]
  have hBaseNn : ∀ t : E₁, 0 ≤ ce1Kernel.baseKernel t := by
    intro t
    rw [ce1Kernel, standardLprKernel_baseKernel]
    exact epanechnikovKernel_nonneg t
  have hWeight_nn : ∀ i : Fin n, 0 ≤ ce1Kernel.eval (counterexampleBandwidth n) 0 (Xω i) :=
    fun i ↦ ce1Kernel.eval_nonneg hBaseNn (fun j ↦ Fin.elim0 j) _ _ _
  have hLoss_nn : 0 ≤ ce1Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω
      (ce1Kernel.betaHat 1 (counterexampleBandwidth n) 0 Xω Yω) := by
    rw [DecomposedKernel.loss_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hWeight_nn i)
  have hMin := ce1Kernel.betaHat_isUniqueMin Yω hWeight_nn hDetG
  have hEqLoss : ce1Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω βStar =
      ce1Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω
        (ce1Kernel.betaHat 1 (counterexampleBandwidth n) 0 Xω Yω) :=
    le_antisymm (hLossZero.symm ▸ hLoss_nn) (hMin.1 βStar)
  have hBetaEq : βStar = ce1Kernel.betaHat 1 (counterexampleBandwidth n) 0 Xω Yω :=
    (hMin.2 βStar).mp hEqLoss
  have hEstEq : ce1Kernel.estimator 1 (counterexampleBandwidth n) 0 Xω Yω =
      (t1 + t0) / (t1 - t0) := by
    rw [DecomposedKernel.estimator_eq_betaHat_zero, ← hBetaEq]
    simp [βStar, zeroMultiIndex_exp]
  rw [hEstEq]
  have hEstPos : 0 ≤ (t1 + t0) / (t1 - t0) := div_nonneg (by linarith [ht0_mem.1, ht1_mem.1])
    hgap_pos.le
  rw [abs_of_nonneg hEstPos, le_div_iff₀ hgap_pos]
  have h2pow : (2 : ℝ) ^ (k - 1) * (t1 - t0) ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ)⁻¹ ^ k :=
    mul_le_mul_of_nonneg_left ht1_gap.2 (by positivity)
  have h2simp : (2 : ℝ) ^ (k - 1) * (2 : ℝ)⁻¹ ^ k = 1 / 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rhs; rw [hk1, pow_succ]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    norm_num
  linarith [ht0_mem.1, ht1_mem.1, h2pow, h2simp]

private lemma ce1Measure_ce1Set {k n : ℕ} (hk : 3 ≤ k) :
    ce1Measure (ce1Set k n) =
      ENNReal.ofReal
        (ceScalarBandwidth n ^ 2 / 64 * (2 : ℝ)⁻¹ ^ (k + 2) *
          ((1 - ceScalarBandwidth n) / 2) ^ (n - 2)) := by
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hh_lt : h < 1 := ceScalarBandwidth_lt_one n
  let A : Set ((ℝ × Bool) × (ℝ × Bool)) :=
    {p | p.1.1 ∈ Set.Icc (h / 4) (3 * h / 8) ∧ p.1.2 = true ∧
      p.2.1 ∈ Set.Ioc (p.1.1 + h * (2 : ℝ)⁻¹ ^ (k + 1)) (p.1.1 + h * (2 : ℝ)⁻¹ ^ k) ∧
      p.2.2 = false}
  let S : Finset ℕ := {0, 1}
  let T : Finset ℕ := Finset.Ico 2 n
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hxS hxT
    omega
  have hInd : IndepFun (fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1)
      (fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ce1Measure :=
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ × Bool → ℝ × Bool))
      (fun _ ↦ measurable_id)).indepFun_finset S T hST fun i ↦ (continuous_apply i).measurable
  let AS : Set (S → ℝ × Bool) :=
    {f | (f ⟨0, by simp [S]⟩, f ⟨1, by simp [S]⟩) ∈ A}
  let AT : Set (T → ℝ × Bool) :=
    Set.univ.pi (fun _ ↦ Set.Ioc h 1 ×ˢ Set.univ)
  have hA_meas : MeasurableSet A := by
    have h01 : Measurable (fun p : (ℝ × Bool) × (ℝ × Bool) ↦ p.1.1) :=
      measurable_fst.comp measurable_fst
    have h02 : Measurable (fun p : (ℝ × Bool) × (ℝ × Bool) ↦ p.1.2) :=
      measurable_snd.comp measurable_fst
    have h11 : Measurable (fun p : (ℝ × Bool) × (ℝ × Bool) ↦ p.2.1) :=
      measurable_fst.comp measurable_snd
    have h12 : Measurable (fun p : (ℝ × Bool) × (ℝ × Bool) ↦ p.2.2) :=
      measurable_snd.comp measurable_snd
    have hEqA : A =
        {p : (ℝ × Bool) × (ℝ × Bool) | p.1.1 ∈ Set.Icc (h / 4) (3 * h / 8)} ∩
        ({p | p.1.2 = true} ∩
        ({p | p.2.1 - p.1.1 ∈ Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k)} ∩
        {p | p.2.2 = false})) := by
      ext p
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨hp0, hp0b, ⟨hp1a, hp1b⟩, hp1c⟩
        exact ⟨hp0, hp0b, ⟨by linarith, by linarith⟩, hp1c⟩
      · rintro ⟨hp0, hp0b, ⟨hp1a, hp1b⟩, hp1c⟩
        exact ⟨hp0, hp0b, ⟨by linarith, by linarith⟩, hp1c⟩
    rw [hEqA]
    exact (measurableSet_Icc.preimage h01).inter
      (((measurableSet_singleton true).preimage h02).inter
      ((measurableSet_Ioc.preimage (h11.sub h01)).inter
      ((measurableSet_singleton false).preimage h12)))
  have hAS_meas : MeasurableSet AS :=
    hA_meas.preimage ((continuous_apply _).measurable.prodMk (continuous_apply _).measurable)
  have hAT_meas : MeasurableSet AT :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod MeasurableSet.univ
  have hPreEq : ce1Set k n =
      ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) ∩
      ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) := by
    ext ω
    simp only [ce1Set, ce1Event, Set.mem_inter_iff, Set.mem_preimage, AS, AT, A,
      Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, and_true, T]
    constructor
    · rintro ⟨h0, h1, htail, hb0, hb1⟩
      exact ⟨⟨h0, hb0, h1, hb1⟩, fun i ↦ htail ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩
        (Finset.mem_Ico.mp i.2).1⟩
    · rintro ⟨⟨h0, hb0, h1, hb1⟩, htail⟩
      refine ⟨h0, h1, fun i hi ↦ ?_, hb0, hb1⟩
      exact htail ⟨i.1, Finset.mem_Ico.mpr ⟨hi, i.2⟩⟩
  rw [hPreEq, hInd.measure_inter_preimage_eq_mul AS AT hAS_meas hAT_meas]
  have hTailEq :
      ce1Measure ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) =
        ENNReal.ofReal (((1 - h) / 2) ^ (n - 2)) := by
    have hPiSet : ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) =
        Set.pi T (fun _ ↦ Set.Ioc h 1 ×ˢ Set.univ) := by
      ext ω
      simp [AT, T]
    rw [hPiSet, ce1Measure, Measure.infinitePi_pi (fun _ ↦ ce1StepMeasure)
        fun _ _ ↦ measurableSet_Ioc.prod MeasurableSet.univ,
      Finset.prod_const, Nat.card_Ico]
    have hStep : ce1StepMeasure (Set.Ioc h 1 ×ˢ Set.univ) = ENNReal.ofReal ((1 - h) / 2) := by
      rw [ce1StepMeasure, Measure.prod_prod, measure_univ, mul_one]
      exact uniformMeasure_sub_interval (by linarith) le_rfl
    rw [hStep, ENNReal.ofReal_pow (by linarith)]
  have hHeadEq :
      ce1Measure ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) =
        ENNReal.ofReal (h ^ 2 / 64 * (2 : ℝ)⁻¹ ^ (k + 2)) := by
    have hPre01 : ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) =
        (fun ω ↦ (ω 0, ω 1)) ⁻¹' A := by
      ext ω; rfl
    rw [hPre01, ← Measure.map_apply ((continuous_apply 0).measurable.prodMk
        (continuous_apply 1).measurable) hA_meas,
      ce1Measure, Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1),
      Measure.prod_apply hA_meas]
    let B₀ : Set (ℝ × Bool) := Set.Icc (h / 4) (3 * h / 8) ×ˢ {true}
    have hB₀_meas : MeasurableSet B₀ := measurableSet_Icc.prod (measurableSet_singleton true)
    have hFib : (fun p₀ : ℝ × Bool ↦ ce1StepMeasure (Prod.mk p₀ ⁻¹' A)) =
        B₀.indicator (fun _ ↦ ENNReal.ofReal (h * (2 : ℝ)⁻¹ ^ (k + 2)) * 2⁻¹) := by
      ext p₀
      by_cases hp : p₀ ∈ B₀
      · rw [Set.indicator_of_mem hp]
        rcases hp with ⟨hp_r, hp_b⟩
        rw [Set.mem_singleton_iff] at hp_b
        have hSlice : Prod.mk p₀ ⁻¹' A =
            Set.Ioc (p₀.1 + h * (2 : ℝ)⁻¹ ^ (k + 1)) (p₀.1 + h * (2 : ℝ)⁻¹ ^ k) ×ˢ {false} := by
          ext p₁
          simp [A, hp_b, Set.mem_Icc.mp hp_r]
        rw [hSlice, ce1StepMeasure, Measure.prod_prod, ce1BoolMeasure_singleton false]
        congr 1
        have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
          have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hk
          linarith [show (2 : ℝ)⁻¹ ^ 3 = 1 / 8 by norm_num]
        have hpow_le' : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have ha : -1 ≤ p₀.1 + h * (2 : ℝ)⁻¹ ^ (k + 1) := by
          have : 0 ≤ h * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
          linarith [hp_r.1]
        have hb : p₀.1 + h * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
          have hle : h * (2 : ℝ)⁻¹ ^ k ≤ h / 8 := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (by simpa using hpow_le) hh_pos.le
          linarith [hp_r.2]
        rw [uniformMeasure_sub_interval ha hb]
        congr 1
        have hdiff : ((p₀.1 + h * (2 : ℝ)⁻¹ ^ k) - (p₀.1 + h * (2 : ℝ)⁻¹ ^ (k + 1))) / 2 =
            h * (2 : ℝ)⁻¹ ^ (k + 2) := by
          have hpow1 : (2 : ℝ)⁻¹ ^ k = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
            rw [pow_succ]; ring
          have hpow2 : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ (k + 1) / 2 := by
            rw [pow_succ]; ring
          calc
            ((p₀.1 + h * (2 : ℝ)⁻¹ ^ k) - (p₀.1 + h * (2 : ℝ)⁻¹ ^ (k + 1))) / 2
              = h * ((2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ (k + 1)) / 2 := by ring
            _ = h * (2 : ℝ)⁻¹ ^ (k + 2) := by rw [hpow1, hpow2]; ring
        rw [hdiff]
      · rw [Set.indicator_of_notMem hp]
        have hEmpty : Prod.mk p₀ ⁻¹' A = ∅ := by
          ext p₁
          simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h0, hb0, _, _⟩
          exact hp ⟨h0, Set.mem_singleton_iff.mpr hb0⟩
        rw [hEmpty, measure_empty]
    rw [hFib, lintegral_indicator hB₀_meas, setLIntegral_const]
    have hB₀_val : ce1StepMeasure B₀ = ENNReal.ofReal (h / 16) * 2⁻¹ := by
      rw [ce1StepMeasure, Measure.prod_prod, ce1BoolMeasure_singleton true,
        uniformMeasure_Icc_sub_interval (by linarith) (by linarith)]
      congr 2
      ring
    rw [hB₀_val]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
      norm_num
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hHeadEq, hTailEq, ← ENNReal.ofReal_mul (by positivity)]

private lemma ce1_lintegral_indicator_top {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ ω, ‖Set.indicator
        {ω | IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω)).det}
        (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)) ω‖ₑ ∂ce1Measure = ⊤ := by
  let Sns : Set (ℕ → ℝ × Bool) :=
    {ω | IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
      (fun i : Fin n ↦ ce1X i ω)).det}
  let est : (ℕ → ℝ × Bool) → ℝ := fun ω ↦
    ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
      (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)
  let c : ℝ := ceScalarBandwidth n ^ 2 / 512 * ((1 - ceScalarBandwidth n) / 2) ^ (n - 2)
  have hc_pos : 0 < c := by
    have hh_pos : 0 < ceScalarBandwidth n := ceScalarBandwidth_pos n
    have hh_lt : ceScalarBandwidth n < 1 := ceScalarBandwidth_lt_one n
    dsimp [c]
    positivity
  have hSub : ⋃ m : ℕ, ce1Set (m + 3) n ⊆ Sns := by
    intro ω hω
    rcases Set.mem_iUnion.mp hω with ⟨m, hm⟩
    exact (ce1_on_event (by omega) hn hm).1
  have hEach : ∀ m : ℕ,
      ENNReal.ofReal c ≤ ∫⁻ ω in ce1Set (m + 3) n, ‖Set.indicator Sns est ω‖ₑ ∂ce1Measure := by
    intro m
    have hLow : ∀ ω ∈ ce1Set (m + 3) n,
        ENNReal.ofReal ((2 : ℝ) ^ (m + 2)) ≤ ‖Set.indicator Sns est ω‖ₑ := by
      intro ω hω
      have hOn := ce1_on_event (by omega : 3 ≤ m + 3) hn hω
      rw [Set.indicator_of_mem hOn.1, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hOn.2
    have hIntLe := setLIntegral_mono' (μ := ce1Measure) (ce1Set_measurable (m + 3) n) hLow
    rw [setLIntegral_const, ce1Measure_ce1Set (by omega)] at hIntLe
    refine le_trans (le_of_eq ?_) hIntLe
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (2 : ℝ) ^ (m + 2) * (2 : ℝ)⁻¹ ^ (m + 3 + 2) = 1 / 8 := by
      have hexp : m + 3 + 2 = (m + 2) + 3 := by omega
      rw [hexp, pow_add (2 : ℝ)⁻¹ (m + 2) 3, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      norm_num
    calc
      c = ceScalarBandwidth n ^ 2 / 64 * (1 / 8) * ((1 - ceScalarBandwidth n) / 2) ^ (n - 2) := by
          dsimp [c]; ring
      _ = (2 : ℝ) ^ (m + 2) * (ceScalarBandwidth n ^ 2 / 64 * (2 : ℝ)⁻¹ ^ (m + 3 + 2) *
            ((1 - ceScalarBandwidth n) / 2) ^ (n - 2)) := by
          rw [← hpow]; ring
  have hUnion :
      ∫⁻ ω in ⋃ m : ℕ, ce1Set (m + 3) n, ‖Set.indicator Sns est ω‖ₑ ∂ce1Measure ≤
        ∫⁻ ω, ‖Set.indicator Sns est ω‖ₑ ∂ce1Measure :=
    setLIntegral_le_lintegral _ _
  rw [lintegral_iUnion (fun m ↦ ce1Set_measurable (m + 3) n)
    (ce1Set_pairwise_disjoint n)] at hUnion
  have hTop : (⊤ : ℝ≥0∞) ≤
      ∑' m : ℕ, ∫⁻ ω in ce1Set (m + 3) n, ‖Set.indicator Sns est ω‖ₑ ∂ce1Measure := by
    have hconst := ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (ENNReal.ofReal_pos.mpr hc_pos).ne'
    exact hconst.symm.trans_le (tsum_le_tsum hEach)
  exact top_unique (hTop.trans hUnion)

/-- For every `n ≥ 2`, the unmodified local-linear Epanechnikov estimator restricted to the
nonsingular-Gram event fails to be `L¹`-integrable on Counterexample 1. -/
theorem ce1_not_integrable_indicator_nonsingular (n : ℕ) (hn : 2 ≤ n) :
    ¬ Integrable (Set.indicator
      {ω | IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω)).det}
      (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω))) ce1Measure := by
  intro hInt
  have hFin := hInt.hasFiniteIntegral
  rw [HasFiniteIntegral, ce1_lintegral_indicator_top hn] at hFin
  exact lt_irrefl _ hFin

/-- For every `n ≥ 2`, the unmodified local-linear Epanechnikov estimator fails to be
`L¹`-integrable on Counterexample 1. -/
theorem ce1_not_integrable_estimator (n : ℕ) (hn : 2 ≤ n) :
    ¬ Integrable (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
      (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)) ce1Measure := by
  intro hInt
  have hTop :
      ∫⁻ ω, ‖ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)‖ₑ ∂ce1Measure = ⊤ := by
    refine top_unique ?_
    rw [← ce1_lintegral_indicator_top hn]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω)).det
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      simp
  have hFin := hInt.hasFiniteIntegral
  rw [HasFiniteIntegral, hTop] at hFin
  exact lt_irrefl _ hFin

/-- For every `n ≥ 2`, the unmodified local-linear Epanechnikov estimator restricted to the
nonsingular-Gram event fails to be in `L²` on Counterexample 1. -/
theorem ce1_not_memLp_two_indicator_nonsingular (n : ℕ) (hn : 2 ≤ n) :
    ¬ MemLp (Set.indicator
      {ω | IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω)).det}
      (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω))) 2 ce1Measure :=
  fun hMem ↦ ce1_not_integrable_indicator_nonsingular n hn (hMem.integrable one_le_two)

/-- For every `n ≥ 2`, the unmodified local-linear Epanechnikov estimator fails to be in `L²` on
Counterexample 1. -/
theorem ce1_not_memLp_two_estimator (n : ℕ) (hn : 2 ≤ n) :
    ¬ MemLp (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
      (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)) 2 ce1Measure :=
  fun hMem ↦ ce1_not_integrable_estimator n hn (hMem.integrable one_le_two)

/-- Asymptotic negation: neither `Integrable` nor `MemLp · 2` holds eventually as `n → ∞`,
either unconditionally or on the nonsingular-Gram event. -/
theorem ce1_not_eventually_integrable_and_memLp :
    (¬ ∀ᶠ n in atTop, Integrable (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)) ce1Measure) ∧
      (¬ ∀ᶠ n in atTop, Integrable (Set.indicator
        {ω | IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω)).det}
        (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω))) ce1Measure) ∧
      (¬ ∀ᶠ n in atTop, MemLp (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
        (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω)) 2 ce1Measure) ∧
      (¬ ∀ᶠ n in atTop, MemLp (Set.indicator
        {ω | IsUnit (ce1Kernel.localGram 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω)).det}
        (fun ω ↦ ce1Kernel.estimator 1 (counterexampleBandwidth n) 0
          (fun i : Fin n ↦ ce1X i ω) (fun i : Fin n ↦ ce1Y i ω))) 2 ce1Measure) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hEv
    rcases (hEv.and (eventually_ge_atTop 2)).exists with ⟨n, hn1, hn2⟩
    exact ce1_not_integrable_estimator n hn2 hn1
  · intro hEv
    rcases (hEv.and (eventually_ge_atTop 2)).exists with ⟨n, hn1, hn2⟩
    exact ce1_not_integrable_indicator_nonsingular n hn2 hn1
  · intro hEv
    rcases (hEv.and (eventually_ge_atTop 2)).exists with ⟨n, hn1, hn2⟩
    exact ce1_not_memLp_two_estimator n hn2 hn1
  · intro hEv
    rcases (hEv.and (eventually_ge_atTop 2)).exists with ⟨n, hn1, hn2⟩
    exact ce1_not_memLp_two_indicator_nonsingular n hn2 hn1

end Papers.arxiv_2604_25237
