module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Measure Model and Weighted Power-Series Hilbert Space

Formalizes Section 2 (through eq. (2.10)) of James Tian, *Normalized Orbit Frames and Essential
Spectrum* (`arXiv:2609.23804`):

1. **Moments, normalized monomials, and outer radius** (`eq:2-1`, `eq:2-1a`, `eq:2-2`): for a finite
   Borel measure `μ` supported on the closed unit disk `Metric.closedBall (0 : ℂ) 1`, the power
   moments `moment μ n = ∫ z, ‖z‖ ^ (2 * n) ∂μ`, the normalized monomials
   `normMonomial μ n : Lp ℂ 2 μ`, the outer radius `outerRadius μ`, and radius normalization via
   `scaleMeasure` and `scaleLpEquiv`.
2. **Moment root asymptotics** (`eq:2-3`): `Tendsto (fun n ↦ (moment μ n) ^ (1 / n)) atTop (𝓝 1)`
   when `outerRadius μ = 1` and all moments are positive.
3. **Weighted power-series RKHS** (`eq:b-5`, `eq:b-6`, `eq:2-5`, `eq:2-6`, `eq:b-7`, `lem:2-2`):
   `WeightedPowerSeriesSpace w hw` isometric to `ℓ²(ℕ, ℂ)` with orthonormal basis `basisVec`,
   holomorphic point evaluation `evalFun` on `Metric.ball (0 : ℂ) 1`, locally uniform convergence
   of partial sums and norm-convergent sequences, and reproducing kernel `kernelVec`.
4. **Analysis and synthesis operators** (`eq:2-8`, `eq:2-9`, `eq:2-10`): for a Bessel family
   `(normMonomial μ)`, the bounded analysis operator `analysisOp : Lp ℂ 2 μ →L[ℂ] H0Space μ hm`
   and its adjoint synthesis operator `synthesisOp : H0Space μ hm →L[ℂ] Lp ℂ 2 μ`, agreeing a.e.
   with polynomial evaluation on `polyVec`.

## Main declarations

- `moment`, `normMonomial`, `norm_normMonomial`, `inner_normMonomial_apply`
- `outerRadius`, `outerRadius_nonneg`, `outerRadius_le_one`, `measure_lt_outerRadius_pos`
- `scaleMeasure`, `moment_scaleMeasure`, `outerRadius_scaleMeasure_eq_one`, `scaleLpEquiv`,
  `scaleLpEquiv_normMonomial`
- `tendsto_moment_rpow_inv_nat`
- `WeightedPowerSeriesSpace`, `toLpEquiv`, `coeff`, `inner_eq_tsum`, `norm_sq_eq_tsum`,
  `basisVec`, `orthonormal_basisVec`, `hilbertBasis_basisVec`
- `summable_inv_weight_of_tendsto_rpow`, `evalFun`, `analyticOnNhd_evalFun`,
  `tendstoUniformlyOn_evalFun_partialSum`, `tendstoUniformlyOn_evalFun_of_tendsto`
- `kernelVec`, `inner_kernelVec_left`, `inner_kernelVec_kernelVec`, `norm_sum_kernelVec_sq`
- `H0Space`, `analysisOp`, `inner_basisVec_analysisOp`, `norm_analysisOp_sq`,
  `synthesisOp`, `synthesisOp_basisVec`, `polyVec`, `synthesisOp_poly`

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`, Section 2, lines 223–352):

- `\label{eq:2-1}`: `moment`, `normMonomial`, `norm_normMonomial`, `inner_normMonomial_apply`.
- `\label{eq:2-1a}` & `\label{eq:2-2}`: `outerRadius`, `outerRadius_nonneg`, `outerRadius_le_one`,
  `measure_lt_outerRadius_pos`, `scaleMeasure`, `moment_scaleMeasure`,
  `outerRadius_scaleMeasure_eq_one`, `scaleLpEquiv`, `scaleLpEquiv_normMonomial`.
- `\label{eq:2-3}`: `tendsto_moment_rpow_inv_nat`.
- `\label{eq:b-5}` & `\label{eq:b-6}`: `WeightedPowerSeriesSpace`, `coeff`, `inner_eq_tsum`,
  `norm_sq_eq_tsum`, `H0Space`.
- `\label{lem:2-2}`: `summable_inv_weight_of_tendsto_rpow`, `evalFun`, `analyticOnNhd_evalFun`,
  `tendstoUniformlyOn_evalFun_partialSum`, `tendstoUniformlyOn_evalFun_of_tendsto`.
- `\label{eq:2-5}`, `\label{eq:b-7}`: `toLpEquiv`, `basisVec`,
  `orthonormal_basisVec`, `hilbertBasis_basisVec`, `kernelVec`, `inner_kernelVec_left`,
  `inner_kernelVec_kernelVec`, `norm_sum_kernelVec_sq`.
- `\label{eq:2-8}`, `\label{eq:2-10}`: `analysisOp`, `inner_basisVec_analysisOp`,
  `norm_analysisOp_sq`, `synthesisOp`, `synthesisOp_basisVec`, `polyVec`, `synthesisOp_poly`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2609_23804

/-! ### Moments, normalized monomials, and outer radius -/

section MomentsAndRadius

/-- Even power moment `m_n = ∫ ‖z‖ ^ (2 * n) ∂μ` of a Borel measure `μ` on `ℂ` (`eq:2-1`). -/
noncomputable def moment (μ : Measure ℂ) (n : ℕ) : ℝ :=
  ∫ z, ‖z‖ ^ (2 * n) ∂μ

/-- Definitional equation for `moment`. -/
theorem moment_def (μ : Measure ℂ) (n : ℕ) :
    moment μ n = ∫ z, ‖z‖ ^ (2 * n) ∂μ := by
  unfold moment
  rfl

/-- Power moments are nonnegative. -/
theorem moment_nonneg (μ : Measure ℂ) (n : ℕ) : 0 ≤ moment μ n :=
  integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _

/-- The zeroth moment equals the total mass `μ.real Set.univ`. -/
theorem moment_zero_eq (μ : Measure ℂ) : moment μ 0 = μ.real Set.univ := by
  simp [moment, measureReal_def]

private lemma ae_norm_le_one_of_closedBall_compl_eq_zero {μ : Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) : ∀ᵐ z ∂μ, ‖z‖ ≤ 1 := by
  filter_upwards [compl_mem_ae_iff.mpr hμ] with z hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- On a finite measure supported in `Metric.closedBall 0 1`, `z ↦ ‖z‖ ^ (2 * n)` is integrable. -/
theorem integrable_norm_pow_two_mul {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (n : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * n)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_norm_le_one_of_closedBall_compl_eq_zero hμ] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_one₀ (norm_nonneg _) hz

/-- Every moment of a finite measure on `Metric.closedBall 0 1` is bounded by `moment μ 0`. -/
theorem moment_le_moment_zero {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (n : ℕ) :
    moment μ n ≤ moment μ 0 := by
  refine integral_mono_ae (integrable_norm_pow_two_mul hμ n) (integrable_norm_pow_two_mul hμ 0) ?_
  filter_upwards [ae_norm_le_one_of_closedBall_compl_eq_zero hμ] with z hz
  simpa using pow_le_one₀ (norm_nonneg _) hz

/-- Moments of a finite measure on `Metric.closedBall 0 1` are antitone in `n`. -/
theorem moment_antitone {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {m n : ℕ} (hmn : m ≤ n) :
    moment μ n ≤ moment μ m := by
  refine integral_mono_ae (integrable_norm_pow_two_mul hμ n) (integrable_norm_pow_two_mul hμ m) ?_
  filter_upwards [ae_norm_le_one_of_closedBall_compl_eq_zero hμ] with z hz
  exact pow_le_pow_of_le_one (norm_nonneg _) hz (Nat.mul_le_mul_left 2 hmn)

/-- `z ↦ z ^ n / √(moment μ n)` belongs to `L²(μ)` for finite `μ` on `Metric.closedBall 0 1`. -/
theorem memLp_monomial_div_sqrt {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (n : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ n / (Real.sqrt (moment μ n) : ℂ)) 2 μ := by
  refine MemLp.of_bound (by fun_prop) ‖(Real.sqrt (moment μ n) : ℂ)‖⁻¹ ?_
  filter_upwards [ae_norm_le_one_of_closedBall_compl_eq_zero hμ] with z hz
  rw [norm_div, norm_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) (pow_le_one₀ (norm_nonneg _) hz)

/-- Normalized monomial `u_n(z) = z ^ n / √(moment μ n)` in `Lp ℂ 2 μ` (`eq:2-1`). -/
noncomputable def normMonomial (μ : Measure ℂ) (n : ℕ) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (fun z : ℂ ↦ z ^ n / (Real.sqrt (moment μ n) : ℂ)) 2 μ then h.toLp _ else 0

/-- Almost-everywhere formula for `normMonomial μ n`. -/
theorem normMonomial_ae_eq {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (n : ℕ) :
    (normMonomial μ n : ℂ → ℂ) =ᵐ[μ] fun z ↦ z ^ n / (Real.sqrt (moment μ n) : ℂ) := by
  classical
  have h := memLp_monomial_div_sqrt hμ n
  simpa [normMonomial, h] using h.coeFn_toLp

/-- Inner product `⟪normMonomial μ n, f⟫_ℂ` written as a Bochner integral against `μ`. -/
theorem inner_normMonomial_apply {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (n : ℕ) (f : Lp ℂ 2 μ) :
    ⟪normMonomial μ n, f⟫_ℂ =
      ∫ z, (starRingEnd ℂ z) ^ n / (Real.sqrt (moment μ n) : ℂ) * f z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [normMonomial_ae_eq hμ n] with z hz
  rw [hz, RCLike.inner_apply, map_div₀, map_pow, Complex.conj_ofReal, mul_comm]

/-- Each normalized monomial has unit `L²(μ)` norm when `0 < moment μ n`. -/
theorem norm_normMonomial {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {n : ℕ} (hm : 0 < moment μ n) :
    ‖normMonomial μ n‖ = 1 := by
  have hsq : ‖normMonomial μ n‖ ^ 2 = 1 := by
    have h1 : (‖normMonomial μ n‖ ^ 2 : ℂ) = ⟪normMonomial μ n, normMonomial μ n⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : ⟪normMonomial μ n, normMonomial μ n⟫_ℂ = 1 := by
      rw [inner_normMonomial_apply hμ n]
      have hae : (fun z : ℂ ↦ (starRingEnd ℂ z) ^ n / (Real.sqrt (moment μ n) : ℂ) *
          (normMonomial μ n : ℂ → ℂ) z) =ᵐ[μ]
          fun z ↦ (((moment μ n)⁻¹ * ‖z‖ ^ (2 * n) : ℝ) : ℂ) := by
        filter_upwards [normMonomial_ae_eq hμ n] with z hz
        rw [hz, div_mul_div_comm, ← mul_pow, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hm.le, ← pow_mul,
          mul_comm 2 n, pow_mul, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [integral_congr_ae hae, integral_complex_ofReal, integral_const_mul, ← moment_def,
        inv_mul_cancel₀ hm.ne', Complex.ofReal_one]
    exact_mod_cast h1.trans h2
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (normMonomial μ n)])

/-- Outer support radius `r_μ = inf {r ≥ 0 : μ({z : ‖z‖ > r}) = 0}` (`eq:2-1a`). -/
noncomputable def outerRadius (μ : Measure ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ μ {z : ℂ | r < ‖z‖} = 0}

/-- Definitional equation for `outerRadius`. -/
theorem outerRadius_def (μ : Measure ℂ) :
    outerRadius μ = sInf {r : ℝ | 0 ≤ r ∧ μ {z : ℂ | r < ‖z‖} = 0} := by
  unfold outerRadius
  rfl

/-- The outer radius is nonnegative. -/
theorem outerRadius_nonneg (μ : Measure ℂ) : 0 ≤ outerRadius μ :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- A measure supported in `Metric.closedBall 0 1` has `outerRadius μ ≤ 1`. -/
theorem outerRadius_le_one {μ : Measure ℂ} (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    outerRadius μ ≤ 1 := by
  have h1 : (1 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ μ {z : ℂ | r < ‖z‖} = 0} := by
    refine ⟨zero_le_one, ?_⟩
    have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rwa [hset]
  exact csInf_le ⟨0, fun _ hr ↦ hr.1⟩ h1

/-- Every radius strictly below `outerRadius μ` leaves positive mass in `{z : r < ‖z‖}`. -/
theorem measure_lt_outerRadius_pos {μ : Measure ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < outerRadius μ) :
    0 < μ {z : ℂ | r < ‖z‖} := by
  by_contra hnot
  have hzero : μ {z : ℂ | r < ‖z‖} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  exact not_le_of_gt hr (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr0, hzero⟩)

/-- For a measure on `Metric.closedBall 0 1`, `{z : outerRadius μ < ‖z‖}` is `μ`-null. -/
theorem measure_outerRadius_lt_eq_zero {μ : Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) :
    μ {z : ℂ | outerRadius μ < ‖z‖} = 0 := by
  have hne : {r : ℝ | 0 ≤ r ∧ μ {z : ℂ | r < ‖z‖} = 0}.Nonempty := by
    refine ⟨1, zero_le_one, ?_⟩
    have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rwa [hset]
  have hunion : {z : ℂ | outerRadius μ < ‖z‖} =
      ⋃ n : ℕ, {z : ℂ | outerRadius μ + 1 / ((n : ℝ) + 1) < ‖z‖} := by
    ext z; simp only [Set.mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion, measure_iUnion_null_iff]
  intro n
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hlt : outerRadius μ < outerRadius μ + 1 / ((n : ℝ) + 1) := by linarith
  obtain ⟨r, hr, hrl⟩ := exists_lt_of_csInf_lt hne hlt
  exact measure_mono_null (fun z hz ↦ lt_trans hrl hz) hr.2

end MomentsAndRadius

/-! ### Measure scaling and moment root asymptotics -/

section ScalingAndAsymptotics

/-- Rescaled measure `ν(E) = μ(r E)` realized as pushforward under `z ↦ r⁻¹ * z` (`eq:2-1a`). -/
noncomputable def scaleMeasure (μ : Measure ℂ) (r : ℝ) : Measure ℂ :=
  Measure.map (fun z : ℂ ↦ (r⁻¹ : ℂ) * z) μ

/-- Definitional equation for `scaleMeasure`. -/
theorem scaleMeasure_def (μ : Measure ℂ) (r : ℝ) :
    scaleMeasure μ r = Measure.map (fun z : ℂ ↦ (r⁻¹ : ℂ) * z) μ := by
  unfold scaleMeasure
  rfl

instance instIsFiniteMeasureScaleMeasure (μ : Measure ℂ) [IsFiniteMeasure μ] (r : ℝ) :
    IsFiniteMeasure (scaleMeasure μ r) :=
  Measure.isFiniteMeasure_map μ _

/-- If `μ {z : r < ‖z‖} = 0` and `0 < r`, then `scaleMeasure μ r` lives on `closedBall 0 1`. -/
theorem scaleMeasure_closedBall_compl_eq_zero {μ : Measure ℂ} {r : ℝ} (hr : 0 < r)
    (hμr : μ {z : ℂ | r < ‖z‖} = 0) :
    scaleMeasure μ r (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
  rw [scaleMeasure_def,
    Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet.compl]
  have hpre : (fun z : ℂ ↦ (r⁻¹ : ℂ) * z) ⁻¹' (Metric.closedBall (0 : ℂ) 1)ᶜ =
      {z : ℂ | r < ‖z‖} := by
    ext z
    simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, Set.mem_ofPred_eq]
    rw [inv_mul_eq_div, one_lt_div hr]
  rwa [hpre]

/-- Moment scaling law `moment (scaleMeasure μ r) n = r ^ (-(2 * n : ℤ)) * moment μ n`. -/
theorem moment_scaleMeasure (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    moment (scaleMeasure μ r) n = r ^ (-(2 * n : ℤ)) * moment μ n := by
  rw [moment_def, scaleMeasure_def,
    integral_map_of_stronglyMeasurable (by fun_prop) (by fun_prop)]
  have hfn : (fun z : ℂ ↦ ‖(r⁻¹ : ℂ) * z‖ ^ (2 * n)) =
      fun z : ℂ ↦ r ^ (-(2 * n : ℤ)) * ‖z‖ ^ (2 * n) := by
    ext z
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow,
      inv_pow, ← zpow_natCast r (2 * n), Nat.cast_mul, Nat.cast_ofNat, ← zpow_neg]
  rw [hfn, integral_const_mul, moment_def]

/-- Scaling by `r > 0` preserves positivity of moments. -/
theorem moment_scaleMeasure_pos {μ : Measure ℂ} {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hm : 0 < moment μ n) :
    0 < moment (scaleMeasure μ r) n := by
  rw [moment_scaleMeasure μ hr n]
  exact mul_pos (zpow_pos hr _) hm

/-- Scaling by `r = outerRadius μ > 0` normalizes the outer radius to `1` (`eq:2-2`). -/
theorem outerRadius_scaleMeasure_eq_one {μ : Measure ℂ}
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : 0 < outerRadius μ) :
    outerRadius (scaleMeasure μ (outerRadius μ)) = 1 := by
  refine le_antisymm
    (outerRadius_le_one (scaleMeasure_closedBall_compl_eq_zero hr
      (measure_outerRadius_lt_eq_zero hμ)))
    (le_csInf ⟨1, zero_le_one, ?_⟩ ?_)
  · have hset : {z : ℂ | (1 : ℝ) < ‖z‖} = (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    exact scaleMeasure_closedBall_compl_eq_zero hr (measure_outerRadius_lt_eq_zero hμ)
  · rintro s ⟨hs0, hsnull⟩
    by_contra hlt
    push Not at hlt
    have hmeas : MeasurableSet {z : ℂ | s < ‖z‖} := isOpen_lt continuous_const continuous_norm
      |>.measurableSet
    rw [scaleMeasure_def, Measure.map_apply (by fun_prop) hmeas] at hsnull
    have hpre : (fun z : ℂ ↦ ((outerRadius μ)⁻¹ : ℂ) * z) ⁻¹' {z : ℂ | s < ‖z‖} =
        {z : ℂ | outerRadius μ * s < ‖z‖} := by
      ext z
      simp only [mem_preimage, Set.mem_ofPred_eq, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      rw [mul_comm (outerRadius μ)⁻¹ ‖z‖, ← div_eq_mul_inv, lt_div_iff₀ hr, mul_comm]
    rw [hpre] at hsnull
    have hpos := measure_lt_outerRadius_pos (mul_nonneg hr.le hs0) (mul_lt_of_lt_one_right hr hlt)
    exact hpos.ne' hsnull

private noncomputable def scaleMeasEquiv {r : ℝ} (hr : 0 < r) : ℂ ≃ᵐ ℂ :=
  (Homeomorph.mulLeft₀ (r⁻¹ : ℂ)
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))).toMeasurableEquiv

private lemma scaleMeasEquiv_apply {r : ℝ} (hr : 0 < r) (z : ℂ) :
    scaleMeasEquiv hr z = (r⁻¹ : ℂ) * z := rfl

private lemma scaleMeasEquiv_symm_apply {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (scaleMeasEquiv hr).symm w = (r : ℂ) * w := by
  simp [scaleMeasEquiv]

private lemma measurePreserving_scaleMeasEquiv (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (scaleMeasEquiv hr) μ (scaleMeasure μ r) :=
  (scaleMeasEquiv hr).measurable.measurePreserving μ

private lemma measurePreserving_scaleMeasEquiv_symm (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (scaleMeasEquiv hr).symm (scaleMeasure μ r) μ where
  measurable := (scaleMeasEquiv hr).symm.measurable
  map_eq := by
    rw [scaleMeasure_def, Measure.map_map (scaleMeasEquiv hr).symm.measurable (by fun_prop)]
    have hcomp : ((scaleMeasEquiv hr).symm ∘ fun z : ℂ ↦ (r⁻¹ : ℂ) * z) = id := by
      ext z
      simp [scaleMeasEquiv_symm_apply hr, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
    rw [hcomp, Measure.map_id]

/-- Unitary dilation `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (scaleMeasure μ r)` (`f ↦ (w ↦ f (r * w))`). -/
noncomputable def scaleLpEquiv (μ : Measure ℂ) {r : ℝ} (hr : 0 < r) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (scaleMeasure μ r) where
  toFun := Lp.compMeasurePreservingₗᵢ ℂ (scaleMeasEquiv hr).symm
    (measurePreserving_scaleMeasEquiv_symm μ hr)
  map_add' f g := map_add _ f g
  map_smul' c f := map_smul _ c f
  norm_map' f := (Lp.compMeasurePreservingₗᵢ ℂ (scaleMeasEquiv hr).symm
    (measurePreserving_scaleMeasEquiv_symm μ hr)).norm_map f
  invFun := Lp.compMeasurePreservingₗᵢ ℂ (scaleMeasEquiv hr)
    (measurePreserving_scaleMeasEquiv μ hr)
  left_inv f := by
    ext1
    have h1 := Lp.coeFn_compMeasurePreserving f (measurePreserving_scaleMeasEquiv_symm μ hr)
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (scaleMeasEquiv hr).symm
        (measurePreserving_scaleMeasEquiv_symm μ hr) f)
      (measurePreserving_scaleMeasEquiv μ hr)
    filter_upwards [h2, (measurePreserving_scaleMeasEquiv μ hr).quasiMeasurePreserving.ae h1]
      with z hz2 hz1
    simpa [Function.comp_apply] using hz2.trans hz1
  right_inv g := by
    ext1
    have h1 := Lp.coeFn_compMeasurePreserving g (measurePreserving_scaleMeasEquiv μ hr)
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (scaleMeasEquiv hr) (measurePreserving_scaleMeasEquiv μ hr) g)
      (measurePreserving_scaleMeasEquiv_symm μ hr)
    filter_upwards [h2,
      (measurePreserving_scaleMeasEquiv_symm μ hr).quasiMeasurePreserving.ae h1] with w hw2 hw1
    simpa [Function.comp_apply] using hw2.trans hw1

/-- Almost-everywhere evaluation of `scaleLpEquiv μ hr f`. -/
theorem scaleLpEquiv_apply_ae {μ : Measure ℂ} {r : ℝ} (hr : 0 < r) (f : Lp ℂ 2 μ) :
    (scaleLpEquiv μ hr f : ℂ → ℂ) =ᵐ[scaleMeasure μ r] fun w ↦ f ((r : ℂ) * w) := by
  unfold scaleLpEquiv
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_scaleMeasEquiv_symm μ hr)]
    with w hw
  exact hw.trans (by simp [scaleMeasEquiv_symm_apply hr])

/-- Almost-everywhere evaluation of `(scaleLpEquiv μ hr).symm g`. -/
theorem scaleLpEquiv_symm_apply_ae {μ : Measure ℂ} {r : ℝ} (hr : 0 < r)
    (g : Lp ℂ 2 (scaleMeasure μ r)) :
    ((scaleLpEquiv μ hr).symm g : ℂ → ℂ) =ᵐ[μ] fun z ↦ g ((r⁻¹ : ℂ) * z) := by
  unfold scaleLpEquiv
  filter_upwards [Lp.coeFn_compMeasurePreserving g (measurePreserving_scaleMeasEquiv μ hr)]
    with z hz
  exact hz.trans (by simp [scaleMeasEquiv_apply hr])

/-- `scaleLpEquiv` maps `normMonomial μ n` to `normMonomial (scaleMeasure μ r) n`. -/
theorem scaleLpEquiv_normMonomial {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {r : ℝ} (hr : 0 < r)
    (hμr : μ {z : ℂ | r < ‖z‖} = 0) {n : ℕ} (hm : 0 < moment μ n) :
    scaleLpEquiv μ hr (normMonomial μ n) = normMonomial (scaleMeasure μ r) n := by
  ext1
  have hsc := scaleMeasure_closedBall_compl_eq_zero hr hμr
  have h1 := scaleLpEquiv_apply_ae hr (normMonomial μ n)
  have h2 := (measurePreserving_scaleMeasEquiv_symm μ hr).quasiMeasurePreserving.ae
    (normMonomial_ae_eq hμ n)
  have h3 := normMonomial_ae_eq hsc n
  have hsqrt : Real.sqrt (moment (scaleMeasure μ r) n) =
      Real.sqrt (moment μ n) / r ^ n := by
    rw [eq_div_iff (pow_ne_zero n hr.ne')]
    refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr.le n))
      (Real.sqrt_nonneg _)).mp ?_
    have hpow : r ^ (-(2 : ℤ) * n) * (r ^ n) ^ 2 = 1 := by
      rw [zpow_mul, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
      field_simp [hr.ne']
      rw [← pow_mul, mul_comm]
    rw [mul_pow, Real.sq_sqrt (moment_scaleMeasure_pos hr hm).le, Real.sq_sqrt hm.le,
      moment_scaleMeasure μ hr n]
    calc (r ^ (-(2 : ℤ) * n) * moment μ n) * (r ^ n) ^ 2 =
          moment μ n * (r ^ (-(2 : ℤ) * n) * (r ^ n) ^ 2) := by ring
      _ = moment μ n * 1 := by rw [hpow]
      _ = moment μ n := mul_one _
  filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
  rw [scaleMeasEquiv_symm_apply hr] at hw2
  rw [hw1, hw2, hw3, hsqrt, mul_pow, Complex.ofReal_div, Complex.ofReal_pow,
    div_div_eq_mul_div, mul_comm (w ^ n)]

/-- **Lemma (eq. 2.3)**: if `outerRadius μ = 1` and `∀ n, 0 < moment μ n`, then
`(moment μ n) ^ (1 / n) → 1` as `n → ∞`. -/
theorem tendsto_moment_rpow_inv_nat {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) :
    Tendsto (fun n : ℕ ↦ (moment μ n) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases ha0 : a ≤ 0
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact lt_of_le_of_lt ha0 (Real.rpow_pos_of_pos (hm n) _)
    push Not at ha0
    set r : ℝ := Real.sqrt ((a + 1) / 2)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have har2 : a < r ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    have hpos : 0 < μ {z : ℂ | r < ‖z‖} :=
      measure_lt_outerRadius_pos hr0.le (hr ▸ hr1)
    set c : ℝ := μ.real {z : ℂ | r < ‖z‖}
    have hc0 : 0 < c := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
    have hlim : Tendsto (fun n : ℕ ↦ r ^ 2 * c ^ ((1 : ℝ) / n)) atTop (𝓝 (r ^ 2)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ c ^ ((1 : ℝ) / n)) atTop (𝓝 (c ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hc0.ne').tendsto.comp h1
      simpa using tendsto_const_nhds.mul h2
    filter_upwards [hlim.eventually (lt_mem_nhds har2), eventually_ge_atTop 1] with n hlt hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmeas : MeasurableSet {z : ℂ | r < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hlow : r ^ (2 * n) * c ≤ moment μ n := by
      calc r ^ (2 * n) * c
          = ∫ _ in {z : ℂ | r < ‖z‖}, r ^ (2 * n) ∂μ := by simp [c, mul_comm]
        _ ≤ ∫ z in {z : ℂ | r < ‖z‖}, ‖z‖ ^ (2 * n) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
              (integrable_norm_pow_two_mul hμ n).integrableOn hmeas fun z hz ↦ ?_
            exact pow_le_pow_left₀ hr0.le (le_of_lt hz) _
        _ ≤ moment μ n :=
            setIntegral_le_integral (integrable_norm_pow_two_mul hμ n)
              (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
    have hrpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr0.le _) hc0.le) hlow
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow (pow_nonneg hr0.le _) hc0.le, ← Real.rpow_natCast r (2 * n),
      ← Real.rpow_mul hr0.le] at hrpow
    have hexp : ((2 * n : ℕ) : ℝ) * ((1 : ℝ) / n) = (2 : ℝ) := by
      push_cast; field_simp [hn0]
    rw [hexp, Real.rpow_two] at hrpow
    exact lt_of_lt_of_le hlt hrpow
  · have hlim : Tendsto (fun n : ℕ ↦ (moment μ 0) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ (moment μ 0) ^ ((1 : ℝ) / n)) atTop
          (𝓝 ((moment μ 0) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow (hm 0).ne').tendsto.comp h1
      simpa using h2
    filter_upwards [hlim.eventually (gt_mem_nhds hb), eventually_ge_atTop 1] with n hgt hn1
    have hle := Real.rpow_le_rpow (hm n).le (moment_le_moment_zero hμ n)
      (one_div_nonneg.mpr (Nat.cast_nonneg n))
    exact lt_of_le_of_lt hle hgt

end ScalingAndAsymptotics

/-! ### Weighted power-series Hilbert space -/

section WeightedPowerSeries

/-- Weighted power-series Hilbert space `ℋ_w` with norm `‖∑ c_n z^n‖^2 = ∑ |c_n|^2 w_n`
(`eq:b-5`, `eq:b-6`). -/
@[ext]
structure WeightedPowerSeriesSpace (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) where
  /-- Underlying `ℓ²(ℕ, ℂ)` sequence `(c_n √(w_n))_{n ≥ 0}`. -/
  toLp : lp (fun _ : ℕ ↦ ℂ) 2

section Instances

variable {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}

noncomputable instance instZeroWeightedPowerSeriesSpace :
    Zero (WeightedPowerSeriesSpace w hw) := ⟨⟨0⟩⟩
noncomputable instance instAddWeightedPowerSeriesSpace : Add (WeightedPowerSeriesSpace w hw) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
noncomputable instance instNegWeightedPowerSeriesSpace : Neg (WeightedPowerSeriesSpace w hw) :=
  ⟨fun f ↦ ⟨-f.toLp⟩⟩
noncomputable instance instSubWeightedPowerSeriesSpace : Sub (WeightedPowerSeriesSpace w hw) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
noncomputable instance instSMulNatWeightedPowerSeriesSpace :
    SMul ℕ (WeightedPowerSeriesSpace w hw) :=
  ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
noncomputable instance instSMulIntWeightedPowerSeriesSpace :
    SMul ℤ (WeightedPowerSeriesSpace w hw) :=
  ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
noncomputable instance instSMulComplexWeightedPowerSeriesSpace :
    SMul ℂ (WeightedPowerSeriesSpace w hw) :=
  ⟨fun c f ↦ ⟨c • f.toLp⟩⟩
noncomputable instance instInnerWeightedPowerSeriesSpace :
    Inner ℂ (WeightedPowerSeriesSpace w hw) :=
  ⟨fun f g ↦ ⟪f.toLp, g.toLp⟫_ℂ⟩

noncomputable instance instAddCommGroupWeightedPowerSeriesSpace :
    AddCommGroup (WeightedPowerSeriesSpace w hw) :=
  Function.Injective.addCommGroup WeightedPowerSeriesSpace.toLp
    (fun _ _ h ↦ WeightedPowerSeriesSpace.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleComplexWeightedPowerSeriesSpace :
    Module ℂ (WeightedPowerSeriesSpace w hw) :=
  Function.Injective.module ℂ
    { toFun := WeightedPowerSeriesSpace.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedPowerSeriesSpace.ext h) (fun _ _ ↦ rfl)

noncomputable instance instNormedAddCommGroupWeightedPowerSeriesSpace :
    NormedAddCommGroup (WeightedPowerSeriesSpace w hw) :=
  NormedAddCommGroup.induced (WeightedPowerSeriesSpace w hw) (lp (fun _ : ℕ ↦ ℂ) 2)
    ({ toFun := WeightedPowerSeriesSpace.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      WeightedPowerSeriesSpace w hw →+ lp (fun _ : ℕ ↦ ℂ) 2)
    (fun _ _ h ↦ WeightedPowerSeriesSpace.ext h)

noncomputable instance instNormedSpaceComplexWeightedPowerSeriesSpace :
    NormedSpace ℂ (WeightedPowerSeriesSpace w hw) :=
  NormedSpace.induced ℂ (WeightedPowerSeriesSpace w hw) (lp (fun _ : ℕ ↦ ℂ) 2)
    ({ toFun := WeightedPowerSeriesSpace.toLp,
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } :
      WeightedPowerSeriesSpace w hw →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)

noncomputable instance instInnerProductSpaceWeightedPowerSeriesSpace :
    InnerProductSpace ℂ (WeightedPowerSeriesSpace w hw) where
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) f.toLp
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) f.toLp g.toLp
  add_left f₁ f₂ g := inner_add_left (𝕜 := ℂ) f₁.toLp f₂.toLp g.toLp
  smul_left f g c := inner_smul_left (𝕜 := ℂ) f.toLp g.toLp c

@[simp] theorem toLp_zero : (0 : WeightedPowerSeriesSpace w hw).toLp = 0 := rfl
@[simp] theorem toLp_add (f g : WeightedPowerSeriesSpace w hw) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_neg (f : WeightedPowerSeriesSpace w hw) : (-f).toLp = -f.toLp := rfl
@[simp] theorem toLp_sub (f g : WeightedPowerSeriesSpace w hw) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_nsmul (n : ℕ) (f : WeightedPowerSeriesSpace w hw) :
    (n • f).toLp = n • f.toLp := rfl
@[simp] theorem toLp_zsmul (n : ℤ) (f : WeightedPowerSeriesSpace w hw) :
    (n • f).toLp = n • f.toLp := rfl
@[simp] theorem toLp_smul (c : ℂ) (f : WeightedPowerSeriesSpace w hw) :
    (c • f).toLp = c • f.toLp := rfl
@[simp] theorem norm_eq_norm_toLp (f : WeightedPowerSeriesSpace w hw) : ‖f‖ = ‖f.toLp‖ := rfl
@[simp] theorem inner_eq_inner_toLp (f g : WeightedPowerSeriesSpace w hw) :
    ⟪f, g⟫_ℂ = ⟪f.toLp, g.toLp⟫_ℂ := rfl

noncomputable instance instCompleteSpaceWeightedPowerSeriesSpace :
    CompleteSpace (WeightedPowerSeriesSpace w hw) := by
  have hiso : IsUniformInducing (WeightedPowerSeriesSpace.toLp :
      WeightedPowerSeriesSpace w hw → lp (fun _ : ℕ ↦ ℂ) 2) :=
    Isometry.isUniformInducing (f := WeightedPowerSeriesSpace.toLp) fun x y ↦ by
      simp [edist_dist, dist_eq_norm, norm_eq_norm_toLp]
  have hrange : Set.range (WeightedPowerSeriesSpace.toLp :
      WeightedPowerSeriesSpace w hw → lp (fun _ : ℕ ↦ ℂ) 2) = Set.univ :=
    Set.eq_univ_of_forall fun a ↦ ⟨⟨a⟩, rfl⟩
  rw [completeSpace_iff_isComplete_range hiso, hrange]
  exact isComplete_univ

end Instances

/-- Canonical unitary equivalence `WeightedPowerSeriesSpace w hw ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`
(`eq:2-6`). -/
@[expose] noncomputable def toLpEquiv (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) :
    WeightedPowerSeriesSpace w hw ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := f.toLp
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := norm_eq_norm_toLp f

@[simp] theorem toLpEquiv_apply {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) :
    toLpEquiv w hw f = f.toLp := by
  unfold toLpEquiv
  rfl

@[simp] theorem toLpEquiv_symm_apply {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    (toLpEquiv w hw).symm a = ⟨a⟩ := by
  unfold toLpEquiv
  rfl

/-- `n`-th power-series coefficient `c_n = a_n / √(w_n)` of `f : WeightedPowerSeriesSpace w hw`. -/
noncomputable def coeff {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) (n : ℕ) : ℂ :=
  ((f.toLp : ℕ → ℂ) n) / (Real.sqrt (w n) : ℂ)

/-- Definitional equation for `coeff`. -/
theorem coeff_def {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) (n : ℕ) :
    coeff f n = ((f.toLp : ℕ → ℂ) n) / (Real.sqrt (w n) : ℂ) := by
  unfold coeff
  rfl

theorem toLp_apply_eq_coeff_mul_sqrt {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) (n : ℕ) :
    (f.toLp : ℕ → ℂ) n = coeff f n * (Real.sqrt (w n) : ℂ) := by
  have hne : (Real.sqrt (w n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hw n)).ne'
  rw [coeff_def, div_mul_cancel₀ _ hne]

/-- Two elements of `WeightedPowerSeriesSpace w hw` with equal coefficients are equal. -/
theorem ext_coeff {w : ℕ → ℝ} {hw : ∀ n, 0 < w n} {f g : WeightedPowerSeriesSpace w hw}
    (h : ∀ n, coeff f n = coeff g n) : f = g := by
  ext n
  rw [toLp_apply_eq_coeff_mul_sqrt f n, toLp_apply_eq_coeff_mul_sqrt g n, h n]

@[simp] theorem coeff_zero {w : ℕ → ℝ} {hw : ∀ n, 0 < w n} (n : ℕ) :
    coeff (0 : WeightedPowerSeriesSpace w hw) n = 0 := by
  simp [coeff_def]

@[simp] theorem coeff_add {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f g : WeightedPowerSeriesSpace w hw) (n : ℕ) :
    coeff (f + g) n = coeff f n + coeff g n := by
  simp [coeff_def, add_div]

@[simp] theorem coeff_sub {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f g : WeightedPowerSeriesSpace w hw) (n : ℕ) :
    coeff (f - g) n = coeff f n - coeff g n := by
  simp [coeff_def, sub_div]

@[simp] theorem coeff_neg {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) (n : ℕ) :
    coeff (-f) n = -coeff f n := by
  simp [coeff_def, neg_div]

@[simp] theorem coeff_smul {w : ℕ → ℝ} {hw : ∀ n, 0 < w n} (c : ℂ)
    (f : WeightedPowerSeriesSpace w hw) (n : ℕ) :
    coeff (c • f) n = c * coeff f n := by
  simp [coeff_def, mul_div_assoc]

/-- Weighted inner product identity `⟪f, g⟫_ℂ = ∑' n, conj (coeff f n) * coeff g n * w n`. -/
theorem inner_eq_tsum {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f g : WeightedPowerSeriesSpace w hw) :
    ⟪f, g⟫_ℂ = ∑' n, starRingEnd ℂ (coeff f n) * coeff g n * (w n : ℂ) := by
  rw [inner_eq_inner_toLp, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [toLp_apply_eq_coeff_mul_sqrt f n, toLp_apply_eq_coeff_mul_sqrt g n, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (w n) : ℂ) * (Real.sqrt (w n) : ℂ) = (w n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hw n).le
  calc (coeff g n * (Real.sqrt (w n) : ℂ)) *
        (starRingEnd ℂ (coeff f n) * (Real.sqrt (w n) : ℂ))
      = starRingEnd ℂ (coeff f n) * coeff g n *
          ((Real.sqrt (w n) : ℂ) * (Real.sqrt (w n) : ℂ)) := by ring
    _ = starRingEnd ℂ (coeff f n) * coeff g n * (w n : ℂ) := by rw [hsq]

/-- Weighted norm-squared identity `‖f‖ ^ 2 = ∑' n, ‖coeff f n‖ ^ 2 * w n` (`eq:b-6`). -/
theorem norm_sq_eq_tsum {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) :
    ‖f‖ ^ 2 = ∑' n, ‖coeff f n‖ ^ 2 * w n := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f.toLp
  rw [h2, ← norm_eq_norm_toLp] at hn
  rw [← Real.rpow_two, hn]
  refine tsum_congr fun n ↦ ?_
  rw [Real.rpow_two, toLp_apply_eq_coeff_mul_sqrt f n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n).le]

/-- Summability of `‖coeff f n‖ ^ 2 * w n` for `f : WeightedPowerSeriesSpace w hw`. -/
theorem summable_norm_coeff_sq_mul {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) :
    Summable (fun n ↦ ‖coeff f n‖ ^ 2 * w n) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hs := (lp.memℓp f.toLp).summable (by rw [h2]; positivity)
  rw [h2] at hs
  refine hs.congr fun n ↦ ?_
  rw [Real.rpow_two, toLp_apply_eq_coeff_mul_sqrt f n, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n).le]

/-- `n`-th canonical basis vector `u_n(z) = z ^ n / √(w_n)` in `WeightedPowerSeriesSpace w hw`. -/
@[expose] noncomputable def basisVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    WeightedPowerSeriesSpace w hw :=
  ⟨lp.single 2 n 1⟩

@[simp] theorem toLp_basisVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    (basisVec w hw n).toLp = lp.single 2 n 1 := rfl

/-- Coefficient sequence of `basisVec w hw n` is `Pi.single n (1 / √(w_n))`. -/
theorem coeff_basisVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n k : ℕ) :
    coeff (basisVec w hw n) k =
      Pi.single (M := fun _ : ℕ ↦ ℂ) n (1 / (Real.sqrt (w n) : ℂ)) k := by
  rw [coeff_def, toLp_basisVec, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

@[simp] theorem coeff_basisVec_self (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    coeff (basisVec w hw n) n = 1 / (Real.sqrt (w n) : ℂ) := by
  rw [coeff_basisVec, Pi.single_eq_same]

theorem coeff_basisVec_ne {w : ℕ → ℝ} {hw : ∀ n, 0 < w n} {n k : ℕ} (h : k ≠ n) :
    coeff (basisVec w hw n) k = 0 := by
  rw [coeff_basisVec, Pi.single_eq_of_ne h]

/-- `(basisVec w hw n)_{n ≥ 0}` is an orthonormal family in `WeightedPowerSeriesSpace w hw`. -/
theorem orthonormal_basisVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) :
    Orthonormal ℂ (basisVec w hw) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_eq_inner_toLp, toLp_basisVec, toLp_basisVec, lp.inner_single_left]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, lp.single_apply]

/-- Orthonormal basis `(basisVec w hw n)_{n ≥ 0}` of `WeightedPowerSeriesSpace w hw` (`eq:2-5`). -/
noncomputable def hilbertBasis_basisVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) :
    HilbertBasis ℕ ℂ (WeightedPowerSeriesSpace w hw) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_basisVec w hw) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    apply WeightedPowerSeriesSpace.ext
    ext n
    have h0 := hf (basisVec w hw n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [inner_eq_inner_toLp, toLp_basisVec, lp.inner_single_left] at h0
    simpa using h0

@[simp] theorem hilbertBasis_basisVec_apply (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    hilbertBasis_basisVec w hw n = basisVec w hw n := by
  unfold hilbertBasis_basisVec
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

@[simp] theorem hilbertBasis_basisVec_repr (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (f : WeightedPowerSeriesSpace w hw) :
    (hilbertBasis_basisVec w hw).repr f = f.toLp := by
  ext n
  rw [HilbertBasis.repr_apply_apply, hilbertBasis_basisVec_apply, inner_eq_inner_toLp,
    toLp_basisVec, lp.inner_single_left]
  simp

/-- Unconditional series expansion of `f` along `basisVec w hw`. -/
theorem hasSum_coeff_smul_basisVec {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) :
    HasSum (fun n ↦ (coeff f n * (Real.sqrt (w n) : ℂ)) • basisVec w hw n) f := by
  have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) f.toLp
  have hm := ((toLpEquiv w hw).symm.continuous.tendsto f.toLp).comp hs
  have hf_eq : (toLpEquiv w hw).symm f.toLp = f := WeightedPowerSeriesSpace.ext rfl
  rw [hf_eq] at hm
  rw [HasSum]
  refine Filter.Tendsto.congr (fun s ↦ ?_) hm
  dsimp [Function.comp_def]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  apply WeightedPowerSeriesSpace.ext
  ext k
  simp [toLp_apply_eq_coeff_mul_sqrt, basisVec, lp.single_apply, Pi.single_apply]

end WeightedPowerSeries

/-! ### Analytic evaluation and reproducing kernel -/

section AnalyticAndKernel

/-- Root-limit condition `w_n ^ (1 / n) → 1` implies `∑ r ^ (2 * n) / w_n < ∞` for `0 ≤ r < 1`. -/
theorem summable_inv_weight_of_tendsto_rpow {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hlim : Tendsto (fun n : ℕ ↦ (w n) ^ ((1 : ℝ) / n)) atTop (𝓝 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n ↦ r ^ (2 * n) / w n) := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    rw [zero_pow (Nat.mul_ne_zero (by norm_num) hn0), zero_div]
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 (by norm_num)
  set q : ℝ := (r ^ 2 + 1) / 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hratio : r ^ 2 / q < 1 := (div_lt_one hq0).mpr (by dsimp [q]; linarith)
  have hev : ∀ᶠ n : ℕ in atTop, r ^ (2 * n) / w n ≤ q ^ n := by
    filter_upwards [hlim.eventually (lt_mem_nhds hratio), eventually_ge_atTop 1] with n hlt hn1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := Real.rpow_le_rpow (by positivity) hlt.le (Nat.cast_nonneg n)
    rw [Real.rpow_natCast, ← Real.rpow_mul (hw n).le] at hpow
    have hexp : ((1 : ℝ) / n) * (n : ℝ) = 1 := one_div_mul_cancel hn0
    rw [hexp, Real.rpow_one, div_pow] at hpow
    rw [pow_mul, div_le_iff₀ (hw n)]
    calc (r ^ 2) ^ n = ((r ^ 2) ^ n / q ^ n) * q ^ n := by
          rw [div_mul_cancel₀ _ (pow_ne_zero n hq0.ne')]
      _ ≤ w n * q ^ n := mul_le_mul_of_nonneg_right hpow (pow_nonneg hq0.le n)
      _ = q ^ n * w n := mul_comm _ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg hr0 _) (hw _).le)
    (fun n ↦ hN (n + N) (by omega))
    ((summable_geometric_of_lt_one hq0.le hq1).comp_injective (add_left_injective N))

/-- On `Metric.ball 0 1`, `n ↦ coeff f n * z ^ n` is summable. -/
theorem summable_coeff_mul_pow {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (f : WeightedPowerSeriesSpace w hw) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n ↦ coeff f n * z ^ n) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hmaj : Summable (fun n ↦ (‖coeff f n‖ ^ 2 * w n + r ^ (2 * n) / w n) / 2) :=
    ((summable_norm_coeff_sq_mul f).add (hsum r hr0 hr1)).div_const 2
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  rw [norm_mul, norm_pow]
  have hwpos := hw n
  have hsq : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt hwpos.le
  have hle : ‖coeff f n‖ * ‖z‖ ^ n ≤ ‖coeff f n‖ * r ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by dsimp [r]; linarith) n)
      (norm_nonneg _)
  have hamgm : ‖coeff f n‖ * r ^ n ≤
      ((‖coeff f n‖ * Real.sqrt (w n)) ^ 2 + (r ^ n / Real.sqrt (w n)) ^ 2) / 2 := by
    have h1 := two_mul_le_add_sq (‖coeff f n‖ * Real.sqrt (w n)) (r ^ n / Real.sqrt (w n))
    have hprod : (‖coeff f n‖ * Real.sqrt (w n)) * (r ^ n / Real.sqrt (w n)) =
        ‖coeff f n‖ * r ^ n := by
      field_simp [(Real.sqrt_pos.mpr hwpos).ne']
    linarith
  have hsimp : ((‖coeff f n‖ * Real.sqrt (w n)) ^ 2 + (r ^ n / Real.sqrt (w n)) ^ 2) / 2 =
      (‖coeff f n‖ ^ 2 * w n + r ^ (2 * n) / w n) / 2 := by
    rw [mul_pow, div_pow, hsq, ← pow_mul, mul_comm n 2]
  exact hle.trans (hamgm.trans_eq hsimp)

/-- Power-series evaluation `z ↦ ∑' n, coeff f n * z ^ n` (`eq:2-5`). -/
noncomputable def evalFun {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) (z : ℂ) : ℂ :=
  ∑' n, coeff f n * z ^ n

/-- Definitional equation for `evalFun`. -/
theorem evalFun_def {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (f : WeightedPowerSeriesSpace w hw) (z : ℂ) :
    evalFun f z = ∑' n, coeff f n * z ^ n := by
  unfold evalFun
  rfl

@[simp] theorem evalFun_zero {w : ℕ → ℝ} {hw : ∀ n, 0 < w n} (z : ℂ) :
    evalFun (0 : WeightedPowerSeriesSpace w hw) z = 0 := by
  simp [evalFun_def]

theorem evalFun_add {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (f g : WeightedPowerSeriesSpace w hw) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalFun (f + g) z = evalFun f z + evalFun g z := by
  simp only [evalFun_def, coeff_add, add_mul]
  exact (summable_coeff_mul_pow hsum f hz).tsum_add (summable_coeff_mul_pow hsum g hz)

theorem evalFun_sub {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (f g : WeightedPowerSeriesSpace w hw) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalFun (f - g) z = evalFun f z - evalFun g z := by
  simp only [evalFun_def, coeff_sub, sub_mul]
  exact (summable_coeff_mul_pow hsum f hz).tsum_sub (summable_coeff_mul_pow hsum g hz)

theorem evalFun_smul {w : ℕ → ℝ} {hw : ∀ n, 0 < w n} (c : ℂ)
    (f : WeightedPowerSeriesSpace w hw) (z : ℂ) :
    evalFun (c • f) z = c * evalFun f z := by
  simp only [evalFun_def, coeff_smul, mul_assoc, tsum_mul_left]

/-- Point evaluation of `basisVec w hw n` is `z ^ n / √(w_n)`. -/
theorem evalFun_basisVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) (z : ℂ) :
    evalFun (basisVec w hw n) z = z ^ n / (Real.sqrt (w n) : ℂ) := by
  rw [evalFun_def, tsum_eq_single n]
  · simp [div_eq_inv_mul]
  · intro k hk; simp [coeff_basisVec_ne hk]

/-- Reproducing-kernel pointwise bound on `Metric.closedBall (0 : ℂ) r` for `0 ≤ r < 1`. -/
theorem norm_evalFun_le {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (f : WeightedPowerSeriesSpace w hw) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖evalFun f z‖ ≤ ‖f‖ * Real.sqrt (∑' n, r ^ (2 * n) / w n) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hz hr1
  have h1 : ‖evalFun f z‖ ≤ ∑' n, ‖coeff f n‖ * r ^ n := by
    refine (norm_tsum_le_tsum_norm (summable_coeff_mul_pow hsum f hz1).norm).trans ?_
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_coeff_mul_pow hsum f hz1).norm ?_
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
    · have hmaj : Summable (fun n ↦ (‖coeff f n‖ ^ 2 * w n + r ^ (2 * n) / w n) / 2) :=
        ((summable_norm_coeff_sq_mul f).add (hsum r hr0 hr1)).div_const 2
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
      have hsq : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt (hw n).le
      have hamgm := two_mul_le_add_sq (‖coeff f n‖ * Real.sqrt (w n)) (r ^ n / Real.sqrt (w n))
      have hprod : (‖coeff f n‖ * Real.sqrt (w n)) * (r ^ n / Real.sqrt (w n)) =
          ‖coeff f n‖ * r ^ n := by
        field_simp [(Real.sqrt_pos.mpr (hw n)).ne']
      rw [mul_pow, div_pow, hsq, ← pow_mul, mul_comm n 2] at hamgm
      linarith
  have hsum_maj : Summable (fun n ↦ ‖coeff f n‖ * r ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((summable_norm_coeff_sq_mul f).add (hsum r hr0 hr1)).div_const 2)
    have hsq : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt (hw n).le
    have hamgm := two_mul_le_add_sq (‖coeff f n‖ * Real.sqrt (w n)) (r ^ n / Real.sqrt (w n))
    have hprod : (‖coeff f n‖ * Real.sqrt (w n)) * (r ^ n / Real.sqrt (w n)) =
        ‖coeff f n‖ * r ^ n := by
      field_simp [(Real.sqrt_pos.mpr (hw n)).ne']
    rw [mul_pow, div_pow, hsq, ← pow_mul, mul_comm n 2] at hamgm
    linarith
  have hcs : (∑' n, ‖coeff f n‖ * r ^ n) ^ 2 ≤ ‖f‖ ^ 2 * (∑' n, r ^ (2 * n) / w n) := by
    have hpart : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, ‖coeff f n‖ * r ^ n) ^ 2 ≤
          ‖f‖ ^ 2 * (∑' n, r ^ (2 * n) / w n) := fun N ↦ by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun n ↦ ‖coeff f n‖ * Real.sqrt (w n)) (fun n ↦ r ^ n / Real.sqrt (w n))
      have heq : ∑ n ∈ Finset.range N,
          (‖coeff f n‖ * Real.sqrt (w n)) * (r ^ n / Real.sqrt (w n)) =
          ∑ n ∈ Finset.range N, ‖coeff f n‖ * r ^ n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        field_simp [(Real.sqrt_pos.mpr (hw n)).ne']
      rw [heq] at h2
      have hnorm_nonneg : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
      refine h2.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnorm_nonneg)
      · rw [norm_sq_eq_tsum]
        refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
          ((summable_norm_coeff_sq_mul f).sum_le_tsum _
            fun k _ ↦ mul_nonneg (sq_nonneg _) (hw k).le)
        rw [mul_pow, Real.sq_sqrt (hw n).le]
      · refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
          ((hsum r hr0 hr1).sum_le_tsum _
            fun k _ ↦ div_nonneg (pow_nonneg hr0 _) (hw k).le)
        rw [div_pow, Real.sq_sqrt (hw n).le, ← pow_mul, mul_comm n 2]
    have hlim := (continuous_pow 2).continuousAt.tendsto.comp hsum_maj.hasSum.tendsto_sum_nat
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hpart)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)),
    Real.sqrt_mul (sq_nonneg ‖f‖), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact h1.trans hsqrt

/-- **Lemma 2.2 (`lem:2-2`, analyticity)**: every `evalFun f` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_evalFun {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (f : WeightedPowerSeriesSpace w hw) :
    AnalyticOnNhd ℂ (evalFun f) (Metric.ball (0 : ℂ) 1) := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (coeff f)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rw [ENNReal.coe_lt_one_iff] at hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    have hmaj : Summable (fun n ↦ (‖coeff f n‖ ^ 2 * w n + (r : ℝ) ^ (2 * n) / w n) / 2) :=
      ((summable_norm_coeff_sq_mul f).add (hsum r r.2 hr)).div_const 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hmaj
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    have hsq : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt (hw n).le
    have hamgm := two_mul_le_add_sq (‖coeff f n‖ * Real.sqrt (w n)) ((r : ℝ) ^ n / Real.sqrt (w n))
    have hprod : (‖coeff f n‖ * Real.sqrt (w n)) * ((r : ℝ) ^ n / Real.sqrt (w n)) =
        ‖coeff f n‖ * (r : ℝ) ^ n := by
      field_simp [(Real.sqrt_pos.mpr (hw n)).ne']
    rw [mul_pow, div_pow, hsq, ← pow_mul, mul_comm n 2] at hamgm
    linarith
  have hfps : HasFPowerSeriesOnBall (evalFun f) p 0 1 := by
    have h0 := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hrad)).mono
      (by norm_num) hrad
    have heq : p.sum = evalFun f := by
      ext z
      simp [p, FormalMultilinearSeries.sum, evalFun_def, mul_comm]
    exact heq ▸ h0
  have heball : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
    ext z
    simp only [Metric.mem_ball, dist_zero_right, Metric.mem_eball, edist_zero_right]
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]
  rw [heball]
  exact hfps.analyticOnNhd

/-- **Lemma 2.2 (`lem:2-2`, partial-sum uniformity)**: power-series partial sums converge
uniformly to `evalFun f` on every closed disk `Metric.closedBall (0 : ℂ) r` (`0 ≤ r < 1`). -/
theorem tendstoUniformlyOn_evalFun_partialSum {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (f : WeightedPowerSeriesSpace w hw) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range N, coeff f n * z ^ n)
      (evalFun f) atTop (Metric.closedBall (0 : ℂ) r) := by
  have hmaj : Summable (fun n ↦ (‖coeff f n‖ ^ 2 * w n + r ^ (2 * n) / w n) / 2) :=
    ((summable_norm_coeff_sq_mul f).add (hsum r hr0 hr1)).div_const 2
  refine tendstoUniformlyOn_tsum_nat hmaj fun n z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [norm_mul, norm_pow]
  have hle : ‖coeff f n‖ * ‖z‖ ^ n ≤ ‖coeff f n‖ * r ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
  have hsq : Real.sqrt (w n) ^ 2 = w n := Real.sq_sqrt (hw n).le
  have hamgm := two_mul_le_add_sq (‖coeff f n‖ * Real.sqrt (w n)) (r ^ n / Real.sqrt (w n))
  have hprod : (‖coeff f n‖ * Real.sqrt (w n)) * (r ^ n / Real.sqrt (w n)) =
      ‖coeff f n‖ * r ^ n := by
    field_simp [(Real.sqrt_pos.mpr (hw n)).ne']
  rw [mul_pow, div_pow, hsq, ← pow_mul, mul_comm n 2] at hamgm
  linarith

/-- **Lemma 2.2 (`lem:2-2`, norm-to-locally-uniform convergence)**: convergence in
`WeightedPowerSeriesSpace w hw` implies locally uniform convergence on `Metric.ball 0 1`. -/
theorem tendstoUniformlyOn_evalFun_of_tendsto {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    {ι : Type*} {l : Filter ι} {u : ι → WeightedPowerSeriesSpace w hw}
    {f : WeightedPowerSeriesSpace w hw} (hu : Tendsto u l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i z ↦ evalFun (u i) z) (evalFun f) l
      (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hz₀r : ‖z₀‖ < r := by dsimp [r]; linarith
  set C : ℝ := Real.sqrt (∑' n, r ^ (2 * n) / w n)
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hcb_nhds : Metric.closedBall (0 : ℂ) r ∈ 𝓝 z₀ := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (sub_pos.mpr hz₀r)) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_le_insert' z z₀
    linarith
  refine ⟨Metric.closedBall (0 : ℂ) r ∩ Metric.ball (0 : ℂ) 1,
    Filter.inter_mem (nhdsWithin_le_nhds hcb_nhds) self_mem_nhdsWithin, ?_⟩
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [hu.eventually (Metric.ball_mem_nhds f (div_pos hε hC1))] with i hi z hz
  rw [dist_eq_norm] at hi
  rw [dist_eq_norm, norm_sub_rev, ← evalFun_sub hsum (u i) f hz.2]
  calc ‖evalFun (u i - f) z‖
      ≤ ‖u i - f‖ * C := norm_evalFun_le hsum (u i - f) hr0 hr1 hz.1
    _ ≤ ‖u i - f‖ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hi hC1
    _ = ε := div_mul_cancel₀ ε hC1.ne'

private lemma memℓp_kernel_seq {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Memℓp (fun n : ℕ ↦ (starRingEnd ℂ z) ^ n / (Real.sqrt (w n) : ℂ)) 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]
  have hs := hsum ‖z‖ (norm_nonneg z) hz
  refine hs.congr fun n ↦ ?_
  rw [Real.rpow_two, norm_div, norm_pow, RingHomIsometric.norm_map, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hw n).le, pow_mul']

/-- Reproducing kernel vector `K_z` (`eq:b-7`) for `z ∈ Metric.ball (0 : ℂ) 1` (and `0` outside). -/
noncomputable def kernelVec (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (z : ℂ) : WeightedPowerSeriesSpace w hw := by
  classical
  exact if hz : z ∈ Metric.ball (0 : ℂ) 1 then
    ⟨⟨fun n ↦ (starRingEnd ℂ z) ^ n / (Real.sqrt (w n) : ℂ),
      @memℓp_kernel_seq w hw hsum z hz⟩⟩
  else 0

/-- Power-series coefficients of `kernelVec w hw hsum z` for `z ∈ Metric.ball 0 1`. -/
theorem coeff_kernelVec {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    coeff (kernelVec w hw hsum z) n = (starRingEnd ℂ z) ^ n / (w n : ℂ) := by
  classical
  have hsq : (Real.sqrt (w n) : ℂ) * (Real.sqrt (w n) : ℂ) = (w n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hw n).le
  unfold kernelVec
  simp only [hz, dite_true, coeff_def, div_div, hsq]

/-- Reproducing kernel property `⟪K_z, f⟫_ℂ = evalFun f z` (`eq:b-7`). -/
theorem inner_kernelVec_left {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedPowerSeriesSpace w hw) :
    ⟪kernelVec w hw hsum z, f⟫_ℂ = evalFun f z := by
  rw [inner_eq_tsum, evalFun_def]
  refine tsum_congr fun n ↦ ?_
  have hwne : (w n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw n).ne'
  rw [coeff_kernelVec hsum hz n, map_div₀, map_pow, starRingEnd_self_apply, Complex.conj_ofReal]
  calc (z ^ n / (w n : ℂ)) * coeff f n * (w n : ℂ)
      = coeff f n * z ^ n * ((w n : ℂ) / (w n : ℂ)) := by ring
    _ = coeff f n * z ^ n := by rw [div_self hwne, mul_one]

/-- Inner product of two reproducing kernels `⟪K_{z₁}, K_{z₂}⟫_ℂ = K(z₁, z₂)` (`eq:b-7`). -/
theorem inner_kernelVec_kernelVec {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) :
    ⟪kernelVec w hw hsum z₁, kernelVec w hw hsum z₂⟫_ℂ =
      ∑' n, (z₁ * starRingEnd ℂ z₂) ^ n / (w n : ℂ) := by
  rw [inner_kernelVec_left hsum hz₁, evalFun_def]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_kernelVec hsum hz₂ n, mul_pow, div_mul_eq_mul_div, mul_comm]

/-- Squared norm of a finite linear combination of reproducing kernels. -/
theorem norm_sum_kernelVec_sq {ι : Type*} {w : ℕ → ℝ} {hw : ∀ n, 0 < w n}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n ↦ r ^ (2 * n) / w n))
    (s : Finset ι) (c : ι → ℂ) (z : ι → ℂ) (hz : ∀ i ∈ s, z i ∈ Metric.ball (0 : ℂ) 1) :
    ‖∑ i ∈ s, c i • kernelVec w hw hsum (z i)‖ ^ 2 =
      ∑' n, (1 / w n) * ‖∑ i ∈ s, c i * (starRingEnd ℂ (z i)) ^ n‖ ^ 2 := by
  classical
  rw [norm_sq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hwpos := hw n
  have hcoeff : coeff (∑ i ∈ s, c i • kernelVec w hw hsum (z i)) n =
      (∑ i ∈ s, c i * (starRingEnd ℂ (z i)) ^ n) / (w n : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp [coeff_zero]
    | @insert a s' ha ih =>
      have ha_mem : z a ∈ Metric.ball (0 : ℂ) 1 := hz a (Finset.mem_insert_self a s')
      have hs'_mem : ∀ i ∈ s', z i ∈ Metric.ball (0 : ℂ) 1 :=
        fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
      conv_lhs => rw [Finset.sum_insert ha]
      rw [coeff_add, coeff_smul, coeff_kernelVec hsum ha_mem n, ih hs'_mem,
        Finset.sum_insert ha, ← mul_div_assoc, add_div]
  rw [hcoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg hwpos.le, div_pow, one_div]
  field_simp [hwpos.ne']

end AnalyticAndKernel

/-! ### Measure-induced space `ℋ₀`, analysis `J`, and synthesis `J*` -/

section MeasureSpaceAndOperators

/-- Weighted power-series Hilbert space `ℋ₀` associated with the moment sequence `(moment μ n)`
(`eq:b-5`). -/
abbrev H0Space (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) : Type :=
  WeightedPowerSeriesSpace (moment μ) hm

/-- When `outerRadius μ = 1`, `∑ r ^ (2 * n) / moment μ n < ∞` for all `0 ≤ r < 1`. -/
theorem moment_summable_of_outerRadius_eq_one {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hr : outerRadius μ = 1)
    (hm : ∀ n, 0 < moment μ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n ↦ r ^ (2 * n) / moment μ n) :=
  summable_inv_weight_of_tendsto_rpow hm (tendsto_moment_rpow_inv_nat hμ hr hm) hr0 hr1

/-- Analysis operator `J : Lp ℂ 2 μ →L[ℂ] H0Space μ hm`, `f ↦ ∑' n, ⟪u_n, f⟫ u_n` (`eq:2-8`). -/
@[expose] noncomputable def analysisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    Lp ℂ 2 μ →L[ℂ] H0Space μ hm :=
  (toLpEquiv (moment μ) hm).symm.toLinearIsometry.toContinuousLinearMap.comp hB.analysisCLM

/-- Definitional equation for `analysisOp`. -/
theorem analysisOp_def (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    analysisOp μ hm hB =
      (toLpEquiv (moment μ) hm).symm.toLinearIsometry.toContinuousLinearMap.comp hB.analysisCLM :=
  rfl

@[simp] theorem toLp_analysisOp_apply (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (f : Lp ℂ 2 μ) (n : ℕ) :
    ((analysisOp μ hm hB f).toLp : ℕ → ℂ) n = ⟪normMonomial μ n, f⟫_ℂ := by
  unfold analysisOp
  simp

/-- `n`-th power-series coefficient of `analysisOp μ hm hB f`. -/
theorem coeff_analysisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (f : Lp ℂ 2 μ) (n : ℕ) :
    coeff (analysisOp μ hm hB f) n =
      ⟪normMonomial μ n, f⟫_ℂ / (Real.sqrt (moment μ n) : ℂ) := by
  rw [coeff_def, toLp_analysisOp_apply]

/-- Inner product of `analysisOp μ hm hB f` with `basisVec (moment μ) hm n`. -/
theorem inner_basisVec_analysisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (n : ℕ) (f : Lp ℂ 2 μ) :
    ⟪basisVec (moment μ) hm n, analysisOp μ hm hB f⟫_ℂ = ⟪normMonomial μ n, f⟫_ℂ := by
  rw [inner_eq_inner_toLp, toLp_basisVec, lp.inner_single_left]
  simp

/-- Unconditional basis expansion `∑' n, ⟪u_n, f⟫ • basisVec n = analysisOp μ hm hB f`
(`eq:2-8`). -/
theorem hasSum_analysisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (f : Lp ℂ 2 μ) :
    HasSum (fun n ↦ ⟪normMonomial μ n, f⟫_ℂ • basisVec (moment μ) hm n) (analysisOp μ hm hB f) := by
  have hs :=
    lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) (hB.analysisCLM f)
  have hm' := ((toLpEquiv (moment μ) hm).symm.continuous.tendsto (hB.analysisCLM f)).comp hs
  have hlim : (toLpEquiv (moment μ) hm).symm (hB.analysisCLM f) = analysisOp μ hm hB f := rfl
  rw [hlim] at hm'
  rw [HasSum]
  refine Filter.Tendsto.congr (fun s ↦ ?_) hm'
  dsimp [Function.comp_def]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  apply WeightedPowerSeriesSpace.ext
  ext k
  have h1 : ((toLpEquiv (moment μ) hm).symm (lp.single 2 n (hB.analysisCLM f n))).toLp k =
      (lp.single 2 n (hB.analysisCLM f n) : ℕ → ℂ) k := rfl
  have h2 : (⟪normMonomial μ n, f⟫_ℂ • basisVec (moment μ) hm n).toLp k =
      ⟪normMonomial μ n, f⟫_ℂ * (lp.single 2 n (1 : ℂ) : ℕ → ℂ) k := rfl
  rw [h1, h2, lp.single_apply, lp.single_apply,
    InnerProductSpace.IsBesselFamily.analysisCLM_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

/-- Squared `ℋ₀`-norm of `analysisOp μ hm hB f` equals `∑' n, ‖⟪u_n, f⟫_ℂ‖ ^ 2`. -/
theorem norm_analysisOp_sq (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (f : Lp ℂ 2 μ) :
    ‖analysisOp μ hm hB f‖ ^ 2 = ∑' n, ‖⟪normMonomial μ n, f⟫_ℂ‖ ^ 2 := by
  rw [analysisOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map, hB.norm_analysisCLM_apply_sq]

/-- Operator norm bound `‖analysisOp μ hm hB‖ ≤ √B`. -/
theorem norm_analysisOp_le (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    ‖analysisOp μ hm hB‖ ≤ Real.sqrt B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun f ↦ ?_
  rw [analysisOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]
  exact hB.analysisCLM.le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right hB.norm_analysisCLM_le (norm_nonneg f))

/-- Synthesis operator `J^* : H0Space μ hm →L[ℂ] Lp ℂ 2 μ` (`eq:2-9`). -/
@[expose] noncomputable def synthesisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    H0Space μ hm →L[ℂ] Lp ℂ 2 μ :=
  (analysisOp μ hm hB).adjoint

/-- Definitional equation for `synthesisOp`. -/
theorem synthesisOp_def (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    synthesisOp μ hm hB = (analysisOp μ hm hB).adjoint := rfl

/-- Adjointness relation `⟪synthesisOp μ hm hB g, f⟫_ℂ = ⟪g, analysisOp μ hm hB f⟫_ℂ`. -/
theorem inner_synthesisOp_left (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B)
    (g : H0Space μ hm) (f : Lp ℂ 2 μ) :
    ⟪synthesisOp μ hm hB g, f⟫_ℂ = ⟪g, analysisOp μ hm hB f⟫_ℂ :=
  (analysisOp μ hm hB).adjoint_inner_left f g

@[simp] theorem adjoint_synthesisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) :
    (synthesisOp μ hm hB).adjoint = analysisOp μ hm hB :=
  (analysisOp μ hm hB).adjoint_adjoint

/-- `synthesisOp` maps the `n`-th basis vector of `ℋ₀` to `normMonomial μ n`. -/
@[simp] theorem synthesisOp_basisVec (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (n : ℕ) :
    synthesisOp μ hm hB (basisVec (moment μ) hm n) = normMonomial μ n :=
  ext_inner_right ℂ fun f ↦ by
    rw [inner_synthesisOp_left, inner_basisVec_analysisOp]

/-- Unconditional synthesis series `∑' n, a_n • normMonomial μ n = synthesisOp μ hm hB g`
(`eq:2-9`). -/
theorem hasSum_synthesisOp (μ : Measure ℂ) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (g : H0Space μ hm) :
    HasSum (fun n ↦ ((g.toLp : ℕ → ℂ) n) • normMonomial μ n) (synthesisOp μ hm hB g) := by
  have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) g.toLp
  have hm1 := ((toLpEquiv (moment μ) hm).symm.continuous.tendsto g.toLp).comp hs
  have hg_eq : (toLpEquiv (moment μ) hm).symm g.toLp = g := WeightedPowerSeriesSpace.ext rfl
  rw [hg_eq] at hm1
  have hm2 := ((synthesisOp μ hm hB).continuous.tendsto g).comp hm1
  rw [HasSum]
  refine Filter.Tendsto.congr (fun s ↦ ?_) hm2
  dsimp [Function.comp_def]
  rw [map_sum (toLpEquiv (moment μ) hm).symm, map_sum (synthesisOp μ hm hB)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hvec : (toLpEquiv (moment μ) hm).symm (lp.single 2 n ((g.toLp : ℕ → ℂ) n)) =
      ((g.toLp : ℕ → ℂ) n) • basisVec (moment μ) hm n := by
    apply WeightedPowerSeriesSpace.ext
    ext k
    simp only [basisVec, lp.single_apply, toLp_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  rw [hvec, map_smul, synthesisOp_basisVec]

/-- Embed a complex polynomial `p : Polynomial ℂ` into `WeightedPowerSeriesSpace w hw`. -/
noncomputable def polyVec {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (p : Polynomial ℂ) :
    WeightedPowerSeriesSpace w hw :=
  ∑ n ∈ p.support, (p.coeff n * (Real.sqrt (w n) : ℂ)) • basisVec w hw n

/-- Definitional equation for `polyVec`. -/
theorem polyVec_def {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (p : Polynomial ℂ) :
    polyVec hw p = ∑ n ∈ p.support, (p.coeff n * (Real.sqrt (w n) : ℂ)) • basisVec w hw n := by
  unfold polyVec
  rfl

/-- The `n`-th coefficient of `polyVec hw p` equals `p.coeff n`. -/
theorem coeff_polyVec {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (p : Polynomial ℂ) (n : ℕ) :
    coeff (polyVec hw p) n = p.coeff n := by
  have hne : (Real.sqrt (w n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hw n)).ne'
  have hsum : ∀ s : Finset ℕ,
      coeff (∑ k ∈ s, (p.coeff k * (Real.sqrt (w k) : ℂ)) • basisVec w hw k) n =
        if n ∈ s then p.coeff n else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [coeff_zero]
    | @insert a s' ha ih =>
      conv_lhs => rw [Finset.sum_insert ha]
      rw [coeff_add, coeff_smul, ih]
      by_cases hna : n = a
      · subst hna
        simp [ha, mul_inv_cancel_right₀ hne]
      · simp [hna, coeff_basisVec_ne hna]
  rw [polyVec_def, hsum]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

/-- Evaluating `polyVec hw p` via `evalFun` recovers `p.eval z`. -/
theorem evalFun_polyVec {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (p : Polynomial ℂ) (z : ℂ) :
    evalFun (polyVec hw p) z = p.eval z := by
  rw [evalFun_def, Polynomial.eval_eq_sum]
  simp_rw [coeff_polyVec hw p]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hn, zero_mul]

/-- **Equation (2.10)**: `synthesisOp` agrees almost everywhere with `z ↦ p.eval z` on
polynomials `polyVec hm p`. -/
theorem synthesisOp_poly {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) (hm : ∀ n, 0 < moment μ n) {B : ℝ}
    (hB : InnerProductSpace.IsBesselFamily ℂ (normMonomial μ) B) (p : Polynomial ℂ) :
    (synthesisOp μ hm hB (polyVec hm p) : ℂ → ℂ) =ᵐ[μ] fun z ↦ p.eval z := by
  have hmap : synthesisOp μ hm hB (polyVec hm p) =
      ∑ n ∈ p.support, (p.coeff n * (Real.sqrt (moment μ n) : ℂ)) • normMonomial μ n := by
    rw [polyVec_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, synthesisOp_basisVec]
  rw [hmap]
  have hae_sum :
      (∑ n ∈ p.support, (p.coeff n * (Real.sqrt (moment μ n) : ℂ)) • normMonomial μ n :
        Lp ℂ 2 μ) =ᵐ[μ]
      fun z ↦ ∑ n ∈ p.support,
        (p.coeff n * (Real.sqrt (moment μ n) : ℂ)) *
          ((normMonomial μ n : ℂ → ℂ) z) := by
    induction p.support using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 μ
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [
        Lp.coeFn_add ((p.coeff a * (Real.sqrt (moment μ a) : ℂ)) • normMonomial μ a)
          (∑ x ∈ s, (p.coeff x * (Real.sqrt (moment μ x) : ℂ)) • normMonomial μ x),
        Lp.coeFn_smul (p.coeff a * (Real.sqrt (moment μ a) : ℂ)) (normMonomial μ a), ih]
        with z hadd hsmul hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]
  have hae_mon : ∀ᵐ z ∂μ, ∀ n ∈ p.support,
      (normMonomial μ n : ℂ → ℂ) z = z ^ n / (Real.sqrt (moment μ n) : ℂ) :=
    (ae_ball_iff p.support.countable_toSet).mpr fun n _ ↦ normMonomial_ae_eq hμ n
  filter_upwards [hae_sum, hae_mon] with z hz1 hz2
  rw [hz1, Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hne : (Real.sqrt (moment μ n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hm n)).ne'
  rw [hz2 n hn]
  field_simp [hne]

end MeasureSpaceAndOperators

end Papers.arxiv_2609_23804
