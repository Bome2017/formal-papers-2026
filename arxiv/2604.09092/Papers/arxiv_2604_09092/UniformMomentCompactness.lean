module

public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Papers.arxiv_2604_09092.GaussianSubsequence
public import Papers.arxiv_2604_09092.SupportConvergence
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Uniform Second-Moment Fernique Bounds and Relative Compactness of Sample Convex Hulls

This module formalizes the mathematical analysis surrounding the concluding Remark of Youri Davydov,
*A counter-example linked to Gaussian convex hulls* (`arXiv:2604.09092v1`,
https://arxiv.org/abs/2604.09092, lines 375–376):

1. **Quantitative uniform Fernique bound under bounded second moments**: for every $M > 0$ there
   exist explicit constants $\gamma(M) > 0$ (`ProbabilityTheory.uniformFerniqueGamma`) and $K > 0$
   (`ProbabilityTheory.uniformFerniqueBound`) depending only on $M$ (with $K$ universal) such that
   every centered Gaussian Borel measure $\mu$ on a separable real Banach space $B$ with
   $\int \|x\|^2\,d\mu \le M$ satisfies $\int \exp(\gamma(M)\|x\|^2)\,d\mu \le K$
   (`ProbabilityTheory.exists_uniform_fernique_bound`). Via Borel–Cantelli, any centered Gaussian
   sequence with uniformly bounded second moments obeys an almost-sure logarithmic norm envelope
   (`ProbabilityTheory.ae_eventually_norm_le_mul_gaussianHullScale`) and uniform closed-ball
   containment (`ProbabilityTheory.ae_exists_smul_sampleConvexHull_subset_closedBall`,
   `ProbabilityTheory.ae_exists_smul_sampleConvexHullIcc_subset_closedBall`).
2. **Repaired relative compactness in finite dimensions**: when $B$ is finite-dimensional,
   Blaschke's selection theorem yields almost-sure Hausdorff total boundedness and closure
   compactness (`ProbabilityTheory.ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional`,
   `ProbabilityTheory.ae_totallyBounded_sampleConvexHullBody_of_finiteDimensional`, and $1$-indexed
   counterparts).
3. **Infinite-dimensional counterexample to relative compactness**: on $\ell^2(\mathbb{N},
   \mathbb{R})$, the independent centered orthonormal Gaussian vectors $X_k(\omega) = \omega_k e_k$
   (`ProbabilityTheory.orthoGaussianSeq`) satisfy $\int \|X_k\|^2 = 1$, yet almost surely refute
   total boundedness and closure compactness under both $0$-indexed and $1$-indexed conventions
   (`ProbabilityTheory.ae_not_totallyBounded_orthoGaussianSeq`,
   `ProbabilityTheory.ae_not_isCompact_closure_orthoGaussianSeq`,
   `ProbabilityTheory.orthoGaussianSeq_counterexample`).
4. **Unconditional compactness of Hausdorff limit sets in arbitrary Banach spaces**: for any
   sequence $X : \mathbb{N} \to B$ in a Banach space $B$ and closed $V \subseteq B$, convergence of
   $b(n)^{-1} W_n$ to $V$ in `hausdorffEDist` (or `hausdorffDist` when $V$ is nonempty and bounded)
   forces $V$ to be compact and convex
   (`ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`,
   `ProbabilityTheory.ae_isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`,
   `ProbabilityTheory.isCompact_convex_of_ae_hausdorffEDist_sampleConvexHullIcc`).

## Main declarations

* `ProbabilityTheory.uniformFerniqueGamma`, `ProbabilityTheory.uniformFerniqueBound`,
  `ProbabilityTheory.IsGaussian.integrable_exp_uniformFerniqueGamma_sq_norm`,
  `ProbabilityTheory.IsGaussian.integral_exp_uniformFerniqueGamma_sq_norm_le`,
  `ProbabilityTheory.exists_uniform_fernique_bound`,
  `ProbabilityTheory.HasGaussianLaw.integrable_exp_uniformFerniqueGamma_sq_norm`,
  `ProbabilityTheory.HasGaussianLaw.integral_exp_uniformFerniqueGamma_sq_norm_le`,
  `ProbabilityTheory.ae_eventually_norm_le_mul_gaussianHullScale`,
  `ProbabilityTheory.ae_exists_smul_sampleConvexHull_subset_closedBall`,
  `ProbabilityTheory.ae_exists_smul_sampleConvexHullIcc_subset_closedBall`.
* `ProbabilityTheory.ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional`,
  `ProbabilityTheory.ae_totallyBounded_sampleConvexHullBody_of_finiteDimensional`,
  `ProbabilityTheory.ae_isCompact_sampleConvexHullBody_succ_of_finiteDimensional`,
  `ProbabilityTheory.ae_totallyBounded_sampleConvexHullBody_succ_of_finiteDimensional`.
* `ProbabilityTheory.orthoGaussianSeq`, `ProbabilityTheory.iIndepFun_orthoGaussianSeq`,
  `ProbabilityTheory.hasGaussianLaw_orthoGaussianSeq`,
  `ProbabilityTheory.integral_orthoGaussianSeq`,
  `ProbabilityTheory.integral_norm_sq_orthoGaussianSeq`,
  `ProbabilityTheory.ae_not_totallyBounded_orthoGaussianSeq`,
  `ProbabilityTheory.ae_not_isCompact_closure_orthoGaussianSeq`,
  `ProbabilityTheory.ae_not_totallyBounded_orthoGaussianSeq_succ`,
  `ProbabilityTheory.ae_not_isCompact_closure_orthoGaussianSeq_succ`,
  `ProbabilityTheory.orthoGaussianSeq_counterexample`.
* `ConvexBody.isCompact_and_convex_of_tendsto_hausdorffEDist`,
  `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull`,
  `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`,
  `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHull`,
  `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHullIcc`,
  `ProbabilityTheory.ae_isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull`,
  `ProbabilityTheory.ae_isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`,
  `ProbabilityTheory.isCompact_convex_of_ae_hausdorffEDist_sampleConvexHull`,
  `ProbabilityTheory.isCompact_convex_of_ae_hausdorffEDist_sampleConvexHullIcc`,
  `ProbabilityTheory.isCompact_convex_of_ae_hausdorffDist_sampleConvexHull`,
  `ProbabilityTheory.isCompact_convex_of_ae_hausdorffDist_sampleConvexHullIcc`.

## Source correspondence

Source file: `Contrexample-engl.tex` (`arXiv:2604.09092v1`).
* Lines 375–376 (Fernique step & norm bound): `ProbabilityTheory.exists_uniform_fernique_bound`,
  `ProbabilityTheory.ae_eventually_norm_le_mul_gaussianHullScale`,
  `ProbabilityTheory.ae_exists_smul_sampleConvexHull_subset_closedBall`,
  `ProbabilityTheory.ae_exists_smul_sampleConvexHullIcc_subset_closedBall`.
* Lines 375–376 (finite-dimensional repair & $\ell^2$ counterexample):
  `ProbabilityTheory.ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional`,
  `ProbabilityTheory.ae_totallyBounded_sampleConvexHullBody_of_finiteDimensional`,
  `ProbabilityTheory.orthoGaussianSeq`, `ProbabilityTheory.orthoGaussianSeq_counterexample`.
* Lines 375–376 (limit compactness): `ConvexBody.isCompact_and_convex_of_tendsto_hausdorffEDist`,
  `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`,
  `ProbabilityTheory.ae_isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`,
  `ProbabilityTheory.isCompact_convex_of_ae_hausdorffEDist_sampleConvexHullIcc`.

## Formalization notes

* Statement discrepancy in the concluding Remark (`arXiv:2604.09092v1`, lines 375–376): the Remark
  asserts that if $\sup_k \mathbf{E}\|X_k\|^2 < \infty$ for independent centered Gaussian vectors
  $\{X_k\}$ in a separable Banach space $\mathbb{B}$, then adapting the Borel–Cantelli argument via
  Fernique's theorem yields relative compactness of $\{\frac{1}{b(n)} W_n\}$, so that any limit set
  is compact. Uniformly bounded second moments do give a uniform quadratic-exponential bound
  (`ProbabilityTheory.exists_uniform_fernique_bound`) and almost-sure norm boundedness, yielding
  relative compactness when $\mathbb{B}$ is finite-dimensional
  (`ProbabilityTheory.ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional`). In infinite
  dimensions, however, on $\ell^2(\mathbb{N}, \mathbb{R})$ the orthonormal Gaussian sequence
  $X_k(\omega) = \omega_k e_k$ has $\mathbf{E}\|X_k\|^2 = 1$ while $\{\frac{1}{b(n)} W_n\}$ is
  almost surely not totally bounded and has non-compact closure
  (`ProbabilityTheory.orthoGaussianSeq_counterexample`). The Remark's concluding statement—that any
  Hausdorff limit set of $\{\frac{1}{b(n)} W_n\}$ is compact—still holds unconditionally in every
  Banach space (`ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Real Topology lp

namespace Papers.«arxiv_2604_09092»

open _root_.ProbabilityTheory

/-! ### 1. Quantitative Uniform Fernique Bound & Sample-Hull Norm Boundedness -/

namespace ProbabilityTheory

/-- Explicit quadratic-exponential rate $\gamma(M) = \mathrm{logRatio}(3/4) / (4 M)$ for centered
Gaussian measures with second moment at most $M > 0$. -/
noncomputable def uniformFerniqueGamma (M : ℝ) : ℝ :=
  Fernique.logRatio (3 / 4 : ℝ≥0∞) / (4 * M)

/-- Definitional formula for `ProbabilityTheory.uniformFerniqueGamma`. -/
theorem uniformFerniqueGamma_def (M : ℝ) :
    uniformFerniqueGamma M = Fernique.logRatio (3 / 4 : ℝ≥0∞) / (4 * M) := by rfl

private lemma ofReal_three_div_four : ENNReal.ofReal (3 / 4 : ℝ) = (3 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num

private lemma three_div_four_gt_inv_two : (2 : ℝ≥0∞)⁻¹ < (3 / 4 : ℝ≥0∞) := by
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [← h1, ← ofReal_three_div_four]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

private lemma logRatio_three_div_four_pos : 0 < Fernique.logRatio (3 / 4 : ℝ≥0∞) := by
  refine Fernique.logRatio_pos three_div_four_gt_inv_two ?_
  rw [← ofReal_three_div_four, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- For every $M > 0$, `ProbabilityTheory.uniformFerniqueGamma M` is strictly positive. -/
theorem uniformFerniqueGamma_pos {M : ℝ} (hM : 0 < M) : 0 < uniformFerniqueGamma M :=
  div_pos logRatio_three_div_four_pos (by positivity)

/-- Universal upper bound on $\int \exp(\gamma(M) \|x\|^2)\,d\mu$ across all separable Banach
spaces and all centered Gaussian Borel measures with $\int \|x\|^2\,d\mu \le M$. -/
noncomputable def uniformFerniqueBound : ℝ :=
  Real.exp (Fernique.logRatio (3 / 4 : ℝ≥0∞)) +
    ∑' n : ℕ, Real.exp (-4 * (1 + √2) ^ 2 * Fernique.logRatio (3 / 4 : ℝ≥0∞) * 2 ^ n)

/-- Definitional formula for `ProbabilityTheory.uniformFerniqueBound`. -/
theorem uniformFerniqueBound_def :
    uniformFerniqueBound =
      Real.exp (Fernique.logRatio (3 / 4 : ℝ≥0∞)) +
        ∑' n : ℕ, Real.exp (-4 * (1 + √2) ^ 2 * Fernique.logRatio (3 / 4 : ℝ≥0∞) * 2 ^ n) := by
  rfl

/-- The dyadic-annulus series defining `ProbabilityTheory.uniformFerniqueBound` is summable. -/
theorem summable_uniformFerniqueBound_term :
    Summable fun n : ℕ ↦
      Real.exp (-4 * (1 + √2) ^ 2 * Fernique.logRatio (3 / 4 : ℝ≥0∞) * 2 ^ n) := by
  refine Real.summable_exp_nat_mul_of_ge ?_ (fun n ↦ mod_cast (Nat.lt_pow_self one_lt_two).le)
  have hpos : 0 < 4 * (1 + √2) ^ 2 * Fernique.logRatio (3 / 4 : ℝ≥0∞) :=
    mul_pos (by positivity) logRatio_three_div_four_pos
  linarith

/-- `ProbabilityTheory.uniformFerniqueBound` is strictly positive. -/
theorem uniformFerniqueBound_pos : 0 < uniformFerniqueBound := by
  rw [uniformFerniqueBound_def]
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

section UniformFerniqueMeasure

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SeparableSpace B] [MeasurableSpace B] [BorelSpace B]

private lemma three_div_four_le_measure_norm_le_two_mul_sqrt (μ : Measure B) [IsGaussian μ]
    {M : ℝ} (hM : 0 < M) (hmom : ∫ x, ‖x‖ ^ 2 ∂μ ≤ M) :
    (3 / 4 : ℝ≥0∞) ≤ μ {x : B | ‖x‖ ≤ 2 * √M} := by
  set a : ℝ := 2 * √M
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 4 * M := by dsimp only [a]; rw [mul_pow, Real.sq_sqrt hM.le]; ring
  have hint : Integrable (fun x : B ↦ ‖x‖ ^ 2) μ :=
    (IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow two_ne_zero
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun x : B ↦ ‖x‖ ^ 2) (ae_of_all _ fun _ ↦ sq_nonneg _) hint (a ^ 2)
  have hsub : {x : B | a < ‖x‖} ⊆ {x : B | a ^ 2 ≤ ‖x‖ ^ 2} := fun x hx ↦
    (pow_lt_pow_left₀ hx ha_pos.le two_ne_zero).le
  have htail_mul : 4 * M * μ.real {x : B | a < ‖x‖} ≤ M := by
    calc 4 * M * μ.real {x : B | a < ‖x‖} = a ^ 2 * μ.real {x : B | a < ‖x‖} := by rw [ha_sq]
      _ ≤ a ^ 2 * μ.real {x : B | a ^ 2 ≤ ‖x‖ ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg a)
      _ ≤ M := hmarkov.trans hmom
  have htail_le : μ.real {x : B | a < ‖x‖} ≤ 1 / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; nlinarith
  have hmeas_ball : MeasurableSet {x : B | ‖x‖ ≤ a} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hcompl_eq : {x : B | a < ‖x‖} = {x : B | ‖x‖ ≤ a}ᶜ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  have hprob_ball : 3 / 4 ≤ μ.real {x : B | ‖x‖ ≤ a} := by
    rw [hcompl_eq, probReal_compl_eq_one_sub hmeas_ball] at htail_le; linarith
  rw [← ofReal_three_div_four, ← ENNReal.ofReal_toReal (measure_ne_top μ {x : B | ‖x‖ ≤ a}),
    ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hprob_ball

private lemma lintegral_exp_uniformFerniqueGamma_le (μ : Measure B) [IsGaussian μ]
    (hmean : ∫ x, x ∂μ = 0) {M : ℝ} (hM : 0 < M) (hmom : ∫ x, ‖x‖ ^ 2 ∂μ ≤ M) :
    ∫⁻ x : B, ENNReal.ofReal (Real.exp (uniformFerniqueGamma M * ‖x‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal uniformFerniqueBound := by
  set a : ℝ := 2 * √M
  have ha_sq : a⁻¹ ^ 2 = 1 / (4 * M) := by
    dsimp only [a]; rw [inv_pow, mul_pow, Real.sq_sqrt hM.le, one_div]; ring
  have hgamma_eq : uniformFerniqueGamma M = Fernique.logRatio (3 / 4 : ℝ≥0∞) * a⁻¹ ^ 2 := by
    rw [uniformFerniqueGamma_def, ha_sq, div_eq_mul_one_div]
  have hlint := lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self
    (IsGaussian.map_rotation_eq_self hmean (-(Real.pi / 4)))
    (three_div_four_le_measure_norm_le_two_mul_sqrt μ hM hmom) three_div_four_gt_inv_two
  have hlog_eq : -2⁻¹ * Real.log (((3 / 4 : ℝ≥0∞) / (1 - (3 / 4 : ℝ≥0∞))).toReal) =
      -4 * (1 + √2) ^ 2 * Fernique.logRatio (3 / 4 : ℝ≥0∞) := by
    rw [ENNReal.toReal_div]; unfold Fernique.logRatio
    have hpos : (8 : ℝ) * (1 + √2) ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  rw [hgamma_eq]
  refine hlint.trans_eq ?_
  simp_rw [hlog_eq]
  rw [uniformFerniqueBound_def, ENNReal.ofReal_add (Real.exp_pos _).le
    (tsum_nonneg fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
      summable_uniformFerniqueBound_term]

/-- Every centered Gaussian Borel probability measure $\mu$ on a separable real Banach space $B$
satisfying $\int \|x\|^2\,d\mu \le M$ ($M > 0$) integrates $x \mapsto \exp(\gamma(M) \|x\|^2)$. -/
theorem IsGaussian.integrable_exp_uniformFerniqueGamma_sq_norm (μ : Measure B) [IsGaussian μ]
    (hmean : ∫ x, x ∂μ = 0) {M : ℝ} (hM : 0 < M) (hmom : ∫ x, ‖x‖ ^ 2 ∂μ ≤ M) :
    Integrable (fun x : B ↦ Real.exp (uniformFerniqueGamma M * ‖x‖ ^ 2)) μ := by
  refine ⟨by fun_prop, ?_⟩
  simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs, Real.abs_exp]
  exact (lintegral_exp_uniformFerniqueGamma_le μ hmean hM hmom).trans_lt ENNReal.ofReal_lt_top

/-- Uniform quantitative Fernique upper bound: for every centered Gaussian Borel measure $\mu$ on a
separable real Banach space $B$ with $\int \|x\|^2\,d\mu \le M$ ($M > 0$),
$\int \exp(\gamma(M) \|x\|^2)\,d\mu \le \mathrm{uniformFerniqueBound}$. -/
theorem IsGaussian.integral_exp_uniformFerniqueGamma_sq_norm_le (μ : Measure B) [IsGaussian μ]
    (hmean : ∫ x, x ∂μ = 0) {M : ℝ} (hM : 0 < M) (hmom : ∫ x, ‖x‖ ^ 2 ∂μ ≤ M) :
    ∫ x : B, Real.exp (uniformFerniqueGamma M * ‖x‖ ^ 2) ∂μ ≤ uniformFerniqueBound := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_exp_uniformFerniqueGamma_le μ hmean hM hmom)).trans_eq
    (ENNReal.toReal_ofReal uniformFerniqueBound_pos.le)

end UniformFerniqueMeasure

universe u

/-- **Quantitative Uniform Fernique Theorem**: for every $M > 0$, there exist constants
$\gamma > 0$ and $K > 0$ depending only on $M$ such that for *every* separable real Banach space
$B$ and *every* centered Gaussian Borel measure $\mu$ on $B$ with $\int \|x\|^2\,d\mu \le M$, the
quadratic exponential $x \mapsto \exp(\gamma \|x\|^2)$ is $\mu$-integrable with integral at most
$K$. -/
theorem exists_uniform_fernique_bound {M : ℝ} (hM : 0 < M) :
    ∃ γ > 0, ∃ K > 0,
      ∀ {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        [SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
        (μ : Measure B) [IsGaussian μ],
        ∫ x, x ∂μ = 0 → ∫ x, ‖x‖ ^ 2 ∂μ ≤ M →
        Integrable (fun x : B ↦ Real.exp (γ * ‖x‖ ^ 2)) μ ∧
          ∫ x : B, Real.exp (γ * ‖x‖ ^ 2) ∂μ ≤ K :=
  ⟨uniformFerniqueGamma M, uniformFerniqueGamma_pos hM,
    uniformFerniqueBound, uniformFerniqueBound_pos,
    fun μ _ hmean hmom ↦
      ⟨IsGaussian.integrable_exp_uniformFerniqueGamma_sq_norm μ hmean hM hmom,
        IsGaussian.integral_exp_uniformFerniqueGamma_sq_norm_le μ hmean hM hmom⟩⟩

section UniformFerniqueRandomElement

variable {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SeparableSpace B]
  [MeasurableSpace B] [BorelSpace B]

/-- Random-element form of `IsGaussian.integrable_exp_uniformFerniqueGamma_sq_norm` for a centered
Gaussian random element $X : \Omega \to B$ satisfying $\int \|X(\omega)\|^2\,dP \le M$. -/
theorem HasGaussianLaw.integrable_exp_uniformFerniqueGamma_sq_norm {X : Ω → B}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) {M : ℝ} (hM : 0 < M)
    (hmom : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ M) :
    Integrable (fun ω : Ω ↦ Real.exp (uniformFerniqueGamma M * ‖X ω‖ ^ 2)) P := by
  have := hX.isGaussian_map
  have hmean_map : ∫ x : B, x ∂(P.map X) = 0 := by
    rwa [integral_map hX.aemeasurable (f := fun x : B ↦ x) aestronglyMeasurable_id]
  have hmom_map : ∫ x : B, ‖x‖ ^ 2 ∂(P.map X) ≤ M := by
    rwa [integral_map hX.aemeasurable (f := fun x : B ↦ ‖x‖ ^ 2) (by fun_prop)]
  exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp
    (IsGaussian.integrable_exp_uniformFerniqueGamma_sq_norm (P.map X) hmean_map hM hmom_map)

/-- Random-element form of `IsGaussian.integral_exp_uniformFerniqueGamma_sq_norm_le` for a centered
Gaussian random element $X : \Omega \to B$ satisfying $\int \|X(\omega)\|^2\,dP \le M$. -/
theorem HasGaussianLaw.integral_exp_uniformFerniqueGamma_sq_norm_le {X : Ω → B}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) {M : ℝ} (hM : 0 < M)
    (hmom : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ M) :
    ∫ ω : Ω, Real.exp (uniformFerniqueGamma M * ‖X ω‖ ^ 2) ∂P ≤ uniformFerniqueBound := by
  have := hX.isGaussian_map
  have hmean_map : ∫ x : B, x ∂(P.map X) = 0 := by
    rwa [integral_map hX.aemeasurable (f := fun x : B ↦ x) aestronglyMeasurable_id]
  have hmom_map : ∫ x : B, ‖x‖ ^ 2 ∂(P.map X) ≤ M := by
    rwa [integral_map hX.aemeasurable (f := fun x : B ↦ ‖x‖ ^ 2) (by fun_prop)]
  rw [← integral_map hX.aemeasurable
    (f := fun x : B ↦ Real.exp (uniformFerniqueGamma M * ‖x‖ ^ 2)) (by fun_prop)]
  exact IsGaussian.integral_exp_uniformFerniqueGamma_sq_norm_le (P.map X) hmean_map hM hmom_map

/-- **Almost-sure logarithmic norm envelope under uniformly bounded second moments**: for *any*
sequence $X : \mathbb{N} \to \Omega \to B$ of centered Gaussian random elements in a separable real
Banach space $B$ with uniformly bounded second moments (requiring no independence), there exists a
deterministic constant $C > 0$ such that almost surely $\|X_n(\omega)\| \le C\,b(n)$ eventually. -/
theorem ae_eventually_norm_le_mul_gaussianHullScale {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖X n ω‖ ≤ C * gaussianHullScale n := by
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  obtain ⟨M₀, hM₀⟩ := hmom
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hmom' : ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M := fun n ↦ (hM₀ n).trans (le_max_left M₀ 1)
  set γ : ℝ := uniformFerniqueGamma M
  have hγ_pos : 0 < γ := uniformFerniqueGamma_pos hM_pos
  set C : ℝ := √(1 / γ) + 1
  have hC_pos : 0 < C := by positivity
  have hp_gt : 1 < 2 * γ * C ^ 2 := by
    have h1 : 1 / γ < C ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_lt
        (pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero)
    linarith [(div_lt_iff₀' hγ_pos).mp h1]
  refine ⟨C, hC_pos, ?_⟩
  set E : ℕ → Set Ω := fun n ↦ {ω | C * gaussianHullScale n < ‖X n ω‖}
  have hsum_dom : Summable fun n : ℕ ↦ uniformFerniqueBound / (n : ℝ) ^ (2 * γ * C ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_rpow.mpr hp_gt).mul_left uniformFerniqueBound
  have hsum_real : Summable fun n : ℕ ↦ P.real (E n) := by
    refine Summable.of_norm_bounded_eventually_nat hsum_dom ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    rw [Real.norm_of_nonneg measureReal_nonneg]
    set t : ℝ := C * gaussianHullScale n
    have ht_nonneg : 0 ≤ t := mul_nonneg hC_pos.le (gaussianHullScale_nonneg n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp_eq : Real.exp (γ * t ^ 2) = (n : ℝ) ^ (2 * γ * C ^ 2) := by
      dsimp only [t]
      rw [mul_pow, gaussianHullScale_sq hn1, Real.rpow_def_of_pos (zero_lt_one.trans_le hn1)]
      congr 1; ring
    have hsub : E n ⊆ {ω : Ω | Real.exp (γ * t ^ 2) ≤ Real.exp (γ * ‖X n ω‖ ^ 2)} := fun ω hω ↦
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (pow_lt_pow_left₀ hω ht_nonneg two_ne_zero).le hγ_pos.le)
    have hint_n :=
      HasGaussianLaw.integrable_exp_uniformFerniqueGamma_sq_norm (hX n) (hmean n) hM_pos (hmom' n)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω : Ω ↦ Real.exp (γ * ‖X n ω‖ ^ 2))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint_n (Real.exp (γ * t ^ 2))
    have hle : Real.exp (γ * t ^ 2) * P.real (E n) ≤ uniformFerniqueBound :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov).trans
        (HasGaussianLaw.integral_exp_uniformFerniqueGamma_sq_norm_le (hX n) (hmean n) hM_pos
          (hmom' n))
    rwa [← hexp_eq, le_div_iff₀ (Real.exp_pos _), mul_comm]
  have htsum_ne_top : (∑' n : ℕ, P (E n)) ≠ ⊤ := by
    have hconv : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) := by
      ext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω hω
  filter_upwards [hω] with n hn using not_lt.mp hn

end UniformFerniqueRandomElement

section DeterministicHullBallBound

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma exists_closedBall_bound_of_eventually_norm_le {Y : ℕ → B} {C : ℝ} (hC : 0 < C)
    (hY : ∀ᶠ k in atTop, ‖Y k‖ ≤ C * gaussianHullScale k) :
    ∃ R > 0, ∀ n : ℕ, 2 ≤ n → ∀ {I : Set ℕ}, (∀ k ∈ I, k ≤ n) →
      (gaussianHullScale n)⁻¹ • closure (convexHull ℝ (Y '' I)) ⊆
        Metric.closedBall (0 : B) R := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hY
  have hb2_pos : 0 < gaussianHullScale (2 : ℕ) := gaussianHullScale_nat_pos le_rfl
  set M_init : ℝ := ∑ j ∈ Finset.range (N + 2), ‖Y j‖
  set R : ℝ := C + M_init / gaussianHullScale (2 : ℕ)
  have hM_div_nn : 0 ≤ M_init / gaussianHullScale (2 : ℕ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hb2_pos.le
  refine ⟨R, add_pos_of_pos_of_nonneg hC hM_div_nn, fun n hn2 {I} hI ↦ ?_⟩
  have hbn_ge : gaussianHullScale (2 : ℕ) ≤ gaussianHullScale n :=
    monotoneOn_gaussianHullScale_nat (Set.mem_Ici.mpr (by omega))
      (Set.mem_Ici.mpr (by omega)) hn2
  have hbn_pos : 0 < gaussianHullScale n := hb2_pos.trans_le hbn_ge
  have hpts : Y '' I ⊆ Metric.closedBall (0 : B) (R * gaussianHullScale n) := by
    rintro _ ⟨k, hkI, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hkn : k ≤ n := hI k hkI
    rcases lt_or_ge k (N + 2) with hk_lt | hk_ge
    · calc ‖Y k‖ ≤ M_init :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk_lt)
        _ = (M_init / gaussianHullScale (2 : ℕ)) * gaussianHullScale (2 : ℕ) :=
            (div_mul_cancel₀ M_init hb2_pos.ne').symm
        _ ≤ (M_init / gaussianHullScale (2 : ℕ)) * gaussianHullScale n :=
            mul_le_mul_of_nonneg_left hbn_ge hM_div_nn
        _ ≤ R * gaussianHullScale n :=
            mul_le_mul_of_nonneg_right (by dsimp only [R]; linarith) hbn_pos.le
    · have hbk_le : gaussianHullScale k ≤ gaussianHullScale n :=
        monotoneOn_gaussianHullScale_nat (Set.mem_Ici.mpr (by omega))
          (Set.mem_Ici.mpr (by omega)) hkn
      calc ‖Y k‖ ≤ C * gaussianHullScale k := hN k (by omega)
        _ ≤ C * gaussianHullScale n := mul_le_mul_of_nonneg_left hbk_le hC.le
        _ ≤ R * gaussianHullScale n :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM_div_nn) hbn_pos.le
  have hcl_sub : closure (convexHull ℝ (Y '' I)) ⊆
      Metric.closedBall (0 : B) (R * gaussianHullScale n) :=
    closure_minimal (convexHull_min hpts (convex_closedBall 0 _)) isClosed_closedBall
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbn_pos.le),
    inv_mul_le_iff₀' hbn_pos]
  exact mem_closedBall_zero_iff.mp (hcl_sub hw)

end DeterministicHullBallBound

section UniformSampleHullBoundedness

variable {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SeparableSpace B]
  [MeasurableSpace B] [BorelSpace B]

/-- Almost-sure uniform closed-ball containment of normalized $0$-indexed sample convex hulls for
centered Gaussian sequences with uniformly bounded second moments (requiring no independence). -/
theorem ae_exists_smul_sampleConvexHull_subset_closedBall {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∀ᵐ ω ∂P, ∃ R > 0, ∀ n : ℕ, 2 ≤ n →
      (gaussianHullScale n)⁻¹ • sampleConvexHull (fun k ↦ X k ω) n ⊆
        Metric.closedBall (0 : B) R := by
  obtain ⟨C, hC_pos, hAE⟩ := ae_eventually_norm_le_mul_gaussianHullScale hX hmean hmom
  filter_upwards [hAE] with ω hω
  obtain ⟨R, hR_pos, hR⟩ := exists_closedBall_bound_of_eventually_norm_le hC_pos hω
  refine ⟨R, hR_pos, fun n hn2 ↦ ?_⟩
  rw [sampleConvexHull_def]
  exact hR n hn2 fun _ hk ↦ le_of_lt hk

/-- Almost-sure uniform closed-ball containment of normalized $1$-indexed sample convex hulls
`sampleConvexHullIcc` for centered Gaussian sequences with uniformly bounded second moments. -/
theorem ae_exists_smul_sampleConvexHullIcc_subset_closedBall {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∀ᵐ ω ∂P, ∃ R > 0, ∀ n : ℕ, 2 ≤ n →
      (gaussianHullScale n)⁻¹ • sampleConvexHullIcc (fun k ↦ X k ω) n ⊆
        Metric.closedBall (0 : B) R := by
  obtain ⟨C, hC_pos, hAE⟩ := ae_eventually_norm_le_mul_gaussianHullScale hX hmean hmom
  filter_upwards [hAE] with ω hω
  obtain ⟨R, hR_pos, hR⟩ := exists_closedBall_bound_of_eventually_norm_le hC_pos hω
  refine ⟨R, hR_pos, fun n hn2 ↦ ?_⟩
  rw [sampleConvexHullIcc_def]
  exact hR n hn2 fun _ hk ↦ hk.2

end UniformSampleHullBoundedness

/-! ### 2. Repaired Relative Compactness in Finite-Dimensional Normed Spaces -/

section FiniteDimensionalRelativeCompactness

private lemma isCompact_closure_range_of_subset_closedBall {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {S : ℕ → ConvexBody B} {R : ℝ}
    (hsub : ∀ n : ℕ, (S n : Set B) ⊆ Metric.closedBall (0 : B) R) :
    IsCompact (closure (Set.range S)) := by
  have hcpt : IsCompact {K : ConvexBody B | (K : Set B) ⊆ Metric.closedBall (0 : B) R} :=
    ConvexBody.isCompact_setOf_subset_of_isClosed_of_isBounded isClosed_closedBall
      isBounded_closedBall
  have hrange : Set.range S ⊆ {K : ConvexBody B | (K : Set B) ⊆ Metric.closedBall (0 : B) R} := by
    rintro _ ⟨n, rfl⟩; exact hsub n
  exact hcpt.of_isClosed_subset isClosed_closure (closure_minimal hrange hcpt.isClosed)

variable {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B]

/-- **Repaired Relative Compactness Theorem (compact closure, $0$-indexed)**: in a
finite-dimensional real normed space $B$, for any sequence $X : \mathbb{N} \to \Omega \to B$ of
centered Gaussian random vectors with uniformly bounded second moments (requiring no independence),
almost surely `closure (Set.range fun n ↦ b(n + 2)⁻¹ • W_{n + 2})` is compact in `ConvexBody B`. -/
theorem ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∀ᵐ ω ∂P, IsCompact (closure (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ X k ω) (by omega : 1 ≤ n + 2))) := by
  filter_upwards [ae_exists_smul_sampleConvexHull_subset_closedBall hX hmean hmom] with ω
    ⟨R, _, hR⟩
  refine isCompact_closure_range_of_subset_closedBall (R := R) fun n ↦ ?_
  have hsub := hR (n + 2) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat] at hsub
  rwa [ConvexBody.coe_smul, coe_sampleConvexHullBody]

/-- **Repaired Relative Compactness Theorem (total boundedness, $0$-indexed)**: in a
finite-dimensional real normed space $B$, for any sequence $X : \mathbb{N} \to \Omega \to B$ of
centered Gaussian random vectors with uniformly bounded second moments, almost surely the sequence
$b(n + 2)^{-1} \cdot W_{n + 2}$ is totally bounded in `ConvexBody B`. -/
theorem ae_totallyBounded_sampleConvexHullBody_of_finiteDimensional {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∀ᵐ ω ∂P, TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ X k ω) (by omega : 1 ≤ n + 2)) := by
  filter_upwards [ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional hX hmean hmom]
    with ω hCpt using hCpt.totallyBounded.subset subset_closure

/-- **Repaired Relative Compactness Theorem (compact closure, $1$-indexed)**: in a
finite-dimensional real normed space $B$, for any sequence $X : \mathbb{N} \to \Omega \to B$ of
centered Gaussian random vectors with uniformly bounded second moments, almost surely the closure
of the $1$-indexed normalized sample convex-hull sequence in `ConvexBody B` is compact. -/
theorem ae_isCompact_sampleConvexHullBody_succ_of_finiteDimensional {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∀ᵐ ω ∂P, IsCompact (closure (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ X (k + 1) ω) (by omega : 1 ≤ n + 2))) := by
  filter_upwards [ae_exists_smul_sampleConvexHullIcc_subset_closedBall hX hmean hmom] with ω
    ⟨R, _, hR⟩
  refine isCompact_closure_range_of_subset_closedBall (R := R) fun n ↦ ?_
  rw [ConvexBody.coe_smul, coe_sampleConvexHullBody,
    ← sampleConvexHullIcc_eq_sampleConvexHull_succ (fun k ↦ X k ω) (n + 2)]
  have hsub := hR (n + 2) (by omega)
  rwa [Nat.cast_add, Nat.cast_ofNat] at hsub

/-- **Repaired Relative Compactness Theorem (total boundedness, $1$-indexed)**: in a
finite-dimensional real normed space $B$, for any sequence $X : \mathbb{N} \to \Omega \to B$ of
centered Gaussian random vectors with uniformly bounded second moments, almost surely the
$1$-indexed normalized sample convex-hull sequence is totally bounded in `ConvexBody B`. -/
theorem ae_totallyBounded_sampleConvexHullBody_succ_of_finiteDimensional {X : ℕ → Ω → B}
    (hX : ∀ n : ℕ, HasGaussianLaw (X n) P) (hmean : ∀ n : ℕ, ∫ ω, X n ω ∂P = 0)
    (hmom : ∃ M : ℝ, ∀ n : ℕ, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    ∀ᵐ ω ∂P, TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ X (k + 1) ω) (by omega : 1 ≤ n + 2)) := by
  filter_upwards [ae_isCompact_sampleConvexHullBody_succ_of_finiteDimensional hX hmean hmom]
    with ω hCpt using hCpt.totallyBounded.subset subset_closure

end FiniteDimensionalRelativeCompactness

/-! ### 3. Infinite-Dimensional Counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section OrthoGaussianCounterexample

/-- Sequence of independent centered orthonormal Gaussian random vectors in
$\ell^2(\mathbb{N}, \mathbb{R})$ on $(\mathbb{N} \to \mathbb{R},\; \mathrm{stdGaussianSeqMeasure})$,
defined by $X_k(\omega) = \omega_k \cdot e_k$. -/
noncomputable def orthoGaussianSeq (k : ℕ) (ω : ℕ → ℝ) : ℓ^2(ℕ, ℝ) :=
  ω k • lp.single 2 k (1 : ℝ)

/-- Definitional formula for `ProbabilityTheory.orthoGaussianSeq`. -/
theorem orthoGaussianSeq_def (k : ℕ) (ω : ℕ → ℝ) :
    orthoGaussianSeq k ω = ω k • lp.single 2 k (1 : ℝ) := by rfl

/-- Single-coordinate representation `orthoGaussianSeq k ω = lp.single 2 k (ω k)`. -/
theorem orthoGaussianSeq_eq_single (k : ℕ) (ω : ℕ → ℝ) :
    orthoGaussianSeq k ω = lp.single 2 k (ω k) := by
  rw [orthoGaussianSeq_def, ← lp.single_smul, smul_eq_mul, mul_one]

@[simp, grind =]
theorem orthoGaussianSeq_apply (k : ℕ) (ω : ℕ → ℝ) (j : ℕ) :
    orthoGaussianSeq k ω j = if j = k then ω k else 0 := by
  rw [orthoGaussianSeq_eq_single, lp.single_apply, Pi.single_apply]

@[simp, grind =]
theorem norm_orthoGaussianSeq (k : ℕ) (ω : ℕ → ℝ) :
    ‖orthoGaussianSeq k ω‖ = |ω k| := by
  rw [orthoGaussianSeq_eq_single, lp.norm_single (by norm_num), Real.norm_eq_abs]

/-- The $1$-indexed sample convex hull body `sampleConvexHullBody (fun k ↦ orthoGaussianSeq (k + 1)
ω) hn` has carrier equal to `sampleConvexHullIcc (fun k ↦ orthoGaussianSeq k ω) n`. -/
theorem coe_smul_sampleConvexHullBody_orthoGaussianSeq_succ (ω : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) :
    ((c • sampleConvexHullBody (fun k ↦ orthoGaussianSeq (k + 1) ω) hn : ConvexBody ℓ^2(ℕ, ℝ)) :
        Set ℓ^2(ℕ, ℝ)) =
      c • sampleConvexHullIcc (fun k ↦ orthoGaussianSeq k ω) n := by
  rw [ConvexBody.coe_smul, coe_sampleConvexHullBody, sampleConvexHullIcc_eq_sampleConvexHull_succ]

/-- Under any Borel measurable structure on $\ell^2(\mathbb{N}, \mathbb{R})$, the random vectors
`orthoGaussianSeq` are mutually independent with respect to `stdGaussianSeqMeasure`. -/
theorem iIndepFun_orthoGaussianSeq {mB : MeasurableSpace ℓ^2(ℕ, ℝ)} [BorelSpace ℓ^2(ℕ, ℝ)] :
    iIndepFun orthoGaussianSeq stdGaussianSeqMeasure := by
  let L : ℕ → ℝ →L[ℝ] ℓ^2(ℕ, ℝ) :=
    fun k ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (lp.single 2 k (1 : ℝ))
  exact iIndepFun_eval_stdGaussianSeqMeasure.comp (fun k x ↦ L k x)
    (fun k ↦ (L k).continuous.measurable)

/-- Under any Borel measurable structure on $\ell^2(\mathbb{N}, \mathbb{R})$, each random vector
`orthoGaussianSeq k` has a Gaussian law with respect to `stdGaussianSeqMeasure`. -/
theorem hasGaussianLaw_orthoGaussianSeq {mB : MeasurableSpace ℓ^2(ℕ, ℝ)} [BorelSpace ℓ^2(ℕ, ℝ)]
    (k : ℕ) : HasGaussianLaw (orthoGaussianSeq k) stdGaussianSeqMeasure := by
  let L : ℝ →L[ℝ] ℓ^2(ℕ, ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (lp.single 2 k (1 : ℝ))
  exact (HasLaw.hasGaussianLaw
    ⟨(measurable_pi_apply k).aemeasurable, map_eval_stdGaussianSeqMeasure k⟩).map_fun L

/-- Each random vector `orthoGaussianSeq k` is centered (`∫ ω, orthoGaussianSeq k ω = 0`). -/
@[simp, grind =]
theorem integral_orthoGaussianSeq (k : ℕ) :
    ∫ ω, orthoGaussianSeq k ω ∂stdGaussianSeqMeasure = 0 := by
  let L : ℝ →L[ℝ] ℓ^2(ℕ, ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (lp.single 2 k (1 : ℝ))
  have hint : Integrable (fun ω : ℕ → ℝ ↦ ω k) stdGaussianSeqMeasure := by
    refine (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply k).aemeasurable).mp ?_
    rw [map_eval_stdGaussianSeqMeasure k]
    exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hmean_coord : ∫ ω : ℕ → ℝ, ω k ∂stdGaussianSeqMeasure = 0 := by
    rw [← integral_map (φ := fun ω : ℕ → ℝ ↦ ω k) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id,
      map_eval_stdGaussianSeqMeasure k, integral_id_gaussianReal]
  change ∫ ω, L (ω k) ∂stdGaussianSeqMeasure = 0
  rw [L.integral_comp_comm hint, hmean_coord, map_zero]

/-- Each random vector `orthoGaussianSeq k` has unit second moment
(`∫ ω, ‖orthoGaussianSeq k ω‖ ^ 2 = 1`). -/
theorem integral_norm_sq_orthoGaussianSeq (k : ℕ) :
    ∫ ω, ‖orthoGaussianSeq k ω‖ ^ 2 ∂stdGaussianSeqMeasure = 1 := by
  simp_rw [norm_orthoGaussianSeq, sq_abs]
  rw [← integral_map (φ := fun ω : ℕ → ℝ ↦ ω k) (f := fun x : ℝ ↦ x ^ 2)
    (measurable_pi_apply k).aemeasurable (by fun_prop), map_eval_stdGaussianSeqMeasure k]
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa only [sub_zero, NNReal.coe_one] using hvar

private lemma gaussianHullScale_succ_le_two_mul {k : ℕ} (hk : 2 ≤ k) :
    gaussianHullScale (k + 1 : ℕ) ≤ 2 * gaussianHullScale k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  have hk_sq : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (show k + 1 ≤ k ^ 2 by nlinarith)
  have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) :=
    (Real.log_le_log (zero_lt_one.trans_le hk1_ge) hk_sq).trans_eq (Real.log_pow (k : ℝ) 2)
  have hsq_le : gaussianHullScale (k + 1 : ℕ) ^ 2 ≤ (2 * gaussianHullScale k) ^ 2 := by
    rw [gaussianHullScale_sq hk1_ge, mul_pow, gaussianHullScale_sq hk1]
    linarith [Real.log_nonneg hk1]
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg zero_le_two (gaussianHullScale_nonneg k)) hsq_le

private lemma not_totallyBounded_of_pairwise_dist_gt {α : Type*} [PseudoMetricSpace α]
    {U : Set α} {z : ℕ → α} (hzU : ∀ m : ℕ, z m ∈ U) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → δ < dist (z m₁) (z m₂)) :
    ¬ TotallyBounded U := by
  intro hTB
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hTB (δ / 2) (half_pos hδ)
  have : Finite F := hF_fin.to_subtype
  have hnear : ∀ m : ℕ, ∃ y : F, dist (z m) y.1 < δ / 2 := fun m ↦ by
    obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hF_cov (hzU m))
    exact ⟨⟨y, hyF⟩, mem_ball.mp hzy⟩
  let g : ℕ → F := fun m ↦ (hnear m).choose
  obtain ⟨m₁, m₂, hm_ne, hgm_eq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hd1 : dist (z m₁) (g m₂).1 < δ / 2 := hgm_eq ▸ (hnear m₁).choose_spec
  have hd2 : dist (z m₂) (g m₂).1 < δ / 2 := (hnear m₂).choose_spec
  have htri : dist (z m₁) (z m₂) < δ := by
    calc dist (z m₁) (z m₂) ≤ dist (z m₁) (g m₂).1 + dist (g m₂).1 (z m₂) := dist_triangle _ _ _
      _ = dist (z m₁) (g m₂).1 + dist (z m₂) (g m₂).1 := by rw [dist_comm (g m₂).1]
      _ < δ / 2 + δ / 2 := add_lt_add hd1 hd2
      _ = δ := add_halves δ
  exact lt_asymm (hsep hm_ne) htri

private lemma ae_not_totallyBounded_shifted_orthoGaussianSeq {ι : ℕ → ℕ}
    (hι : Function.Injective ι) :
    ∀ᵐ ω ∂stdGaussianSeqMeasure, ¬ TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ orthoGaussianSeq (ι k) ω) (by omega : 1 ≤ n + 2)) := by
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (ι k)
  filter_upwards [ae_exists_injective_gt_half_gaussianHullScale
    (fun k ↦ (measurable_pi_apply (ι k)).aemeasurable)
    (iIndepFun_eval_stdGaussianSeqMeasure.precomp hι)
    (fun k ↦ map_eval_stdGaussianSeqMeasure (ι k))] with ω ⟨φ, hφ_inj, hφ⟩ hTB
  have hU_TB := ConvexBody.totallyBounded_iUnion_of_totallyBounded_range hTB
  let z : ℕ → ℓ^2(ℕ, ℝ) :=
    fun m ↦ (gaussianHullScale (φ m + 1 : ℕ))⁻¹ • orthoGaussianSeq (ι (φ m)) ω
  have hz_mem : ∀ m : ℕ, z m ∈ ⋃ n : ℕ,
      (((gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ orthoGaussianSeq (ι k) ω) (by omega : 1 ≤ n + 2) :
          ConvexBody ℓ^2(ℕ, ℝ)) : Set ℓ^2(ℕ, ℝ)) := fun m ↦ by
    have h2 : 2 ≤ φ m := (hφ m).1
    refine mem_iUnion.mpr ⟨φ m - 1, ?_⟩
    rw [ConvexBody.coe_smul, coe_sampleConvexHullBody]
    have hscale : gaussianHullScale (((φ m - 1 : ℕ) : ℝ) + 2) =
        gaussianHullScale (φ m + 1 : ℕ) :=
      congrArg gaussianHullScale (by exact_mod_cast (show (φ m - 1) + 2 = φ m + 1 by omega))
    rw [hscale]
    exact smul_mem_smul_set (subset_sampleConvexHull _ (by omega))
  have hsep : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → (1 / 4 : ℝ) < dist (z m₁) (z m₂) := by
    intro m₁ m₂ hm_ne
    obtain ⟨h2_m₁, hgt_m₁⟩ := hφ m₁
    have hb_succ_pos : 0 < gaussianHullScale (φ m₁ + 1 : ℕ) :=
      gaussianHullScale_nat_pos (by omega)
    have hb_succ_le := gaussianHullScale_succ_le_two_mul h2_m₁
    have hidx_ne : ι (φ m₁) ≠ ι (φ m₂) := fun h ↦ hm_ne (hφ_inj (hι h))
    have hcoord_m₁ : z m₁ (ι (φ m₁)) =
        (gaussianHullScale (φ m₁ + 1 : ℕ))⁻¹ * ω (ι (φ m₁)) := by
      dsimp only [z]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, orthoGaussianSeq_apply, ite_eq_left rfl]
    have hcoord_m₂ : z m₂ (ι (φ m₁)) = 0 := by
      dsimp only [z]
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, orthoGaussianSeq_apply, ite_eq_right hidx_ne,
        mul_zero]
    have hcoord_gt : (1 / 4 : ℝ) < |z m₁ (ι (φ m₁)) - z m₂ (ι (φ m₁))| := by
      rw [hcoord_m₁, hcoord_m₂, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hb_succ_pos),
        inv_mul_eq_div, lt_div_iff₀ hb_succ_pos]
      calc (1 / 4 : ℝ) * gaussianHullScale (φ m₁ + 1 : ℕ)
          ≤ (1 / 4 : ℝ) * (2 * gaussianHullScale (φ m₁)) := by linarith
        _ = gaussianHullScale (φ m₁) / 2 := by ring
        _ < |ω (ι (φ m₁))| := hgt_m₁
    have hnorm_ge : |z m₁ (ι (φ m₁)) - z m₂ (ι (φ m₁))| ≤ ‖z m₁ - z m₂‖ := by
      simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (z m₁ - z m₂) (ι (φ m₁))
    exact dist_eq_norm (z m₁) (z m₂) ▸ hcoord_gt.trans_le hnorm_ge
  exact not_totallyBounded_of_pairwise_dist_gt hz_mem (by norm_num) hsep hU_TB

/-- **Infinite-Dimensional Counterexample ($0$-indexed total boundedness)**: on
$\ell^2(\mathbb{N}, \mathbb{R})$, almost surely the normalized sample convex-hull sequence
$b(n + 2)^{-1} \cdot W_{n + 2}$ for `orthoGaussianSeq` is *not* totally bounded in
`ConvexBody ℓ^2(ℕ, ℝ)`. -/
theorem ae_not_totallyBounded_orthoGaussianSeq :
    ∀ᵐ ω ∂stdGaussianSeqMeasure, ¬ TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ orthoGaussianSeq k ω) (by omega : 1 ≤ n + 2)) :=
  ae_not_totallyBounded_shifted_orthoGaussianSeq Function.injective_id

/-- **Infinite-Dimensional Counterexample ($0$-indexed relative compactness)**: on
$\ell^2(\mathbb{N}, \mathbb{R})$, almost surely the closure of
$\{b(n + 2)^{-1} \cdot W_{n + 2} \mid n \in \mathbb{N}\}$ is *not* compact in
`ConvexBody ℓ^2(ℕ, ℝ)`. -/
theorem ae_not_isCompact_closure_orthoGaussianSeq :
    ∀ᵐ ω ∂stdGaussianSeqMeasure, ¬ IsCompact (closure (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ orthoGaussianSeq k ω) (by omega : 1 ≤ n + 2))) := by
  filter_upwards [ae_not_totallyBounded_orthoGaussianSeq] with ω hnot hCpt
  exact hnot (hCpt.totallyBounded.subset subset_closure)

/-- **Infinite-Dimensional Counterexample ($1$-indexed total boundedness)**: almost surely the
$1$-indexed normalized sample convex-hull sequence for `orthoGaussianSeq` is *not* totally bounded
in `ConvexBody ℓ^2(ℕ, ℝ)`. -/
theorem ae_not_totallyBounded_orthoGaussianSeq_succ :
    ∀ᵐ ω ∂stdGaussianSeqMeasure, ¬ TotallyBounded (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ orthoGaussianSeq (k + 1) ω) (by omega : 1 ≤ n + 2)) :=
  ae_not_totallyBounded_shifted_orthoGaussianSeq Nat.succ_injective

/-- **Infinite-Dimensional Counterexample ($1$-indexed relative compactness)**: almost surely the
closure of the $1$-indexed normalized sample convex-hull sequence for `orthoGaussianSeq` is *not*
compact in `ConvexBody ℓ^2(ℕ, ℝ)`. -/
theorem ae_not_isCompact_closure_orthoGaussianSeq_succ :
    ∀ᵐ ω ∂stdGaussianSeqMeasure, ¬ IsCompact (closure (Set.range fun n : ℕ ↦
      (gaussianHullScale (n + 2))⁻¹ •
        sampleConvexHullBody (fun k ↦ orthoGaussianSeq (k + 1) ω) (by omega : 1 ≤ n + 2))) := by
  filter_upwards [ae_not_totallyBounded_orthoGaussianSeq_succ] with ω hnot hCpt
  exact hnot (hCpt.totallyBounded.subset subset_closure)

/-- **Joint Infinite-Dimensional Counterexample Theorem on $\ell^2(\mathbb{N}, \mathbb{R})$**:
equipping $\ell^2(\mathbb{N}, \mathbb{R})$ with its Borel $\sigma$-algebra, `orthoGaussianSeq`
satisfies separability, mutual independence, centered Gaussian laws, and unit second moments, while
almost surely refuting Hausdorff total boundedness and relative compactness under both $0$-indexed
and $1$-indexed conventions. -/
theorem orthoGaussianSeq_counterexample :
    let mB : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    BorelSpace ℓ^2(ℕ, ℝ) ∧ SeparableSpace ℓ^2(ℕ, ℝ) ∧
      iIndepFun orthoGaussianSeq stdGaussianSeqMeasure ∧
      (∀ k : ℕ, HasGaussianLaw (orthoGaussianSeq k) stdGaussianSeqMeasure) ∧
      (∀ k : ℕ, ∫ ω, orthoGaussianSeq k ω ∂stdGaussianSeqMeasure = 0) ∧
      (∀ k : ℕ, ∫ ω, ‖orthoGaussianSeq k ω‖ ^ 2 ∂stdGaussianSeqMeasure = 1) ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure,
        ¬ TotallyBounded (Set.range fun n : ℕ ↦ (gaussianHullScale (n + 2))⁻¹ •
            sampleConvexHullBody (fun k ↦ orthoGaussianSeq k ω) (by omega : 1 ≤ n + 2)) ∧
          ¬ IsCompact (closure (Set.range fun n : ℕ ↦ (gaussianHullScale (n + 2))⁻¹ •
            sampleConvexHullBody (fun k ↦ orthoGaussianSeq k ω) (by omega : 1 ≤ n + 2))) ∧
          ¬ TotallyBounded (Set.range fun n : ℕ ↦ (gaussianHullScale (n + 2))⁻¹ •
            sampleConvexHullBody (fun k ↦ orthoGaussianSeq (k + 1) ω) (by omega : 1 ≤ n + 2)) ∧
          ¬ IsCompact (closure (Set.range fun n : ℕ ↦ (gaussianHullScale (n + 2))⁻¹ •
            sampleConvexHullBody (fun k ↦ orthoGaussianSeq (k + 1) ω)
              (by omega : 1 ≤ n + 2)))) := by
  let mB : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  refine ⟨hBorel, lp.separableSpace (by norm_num), iIndepFun_orthoGaussianSeq,
    hasGaussianLaw_orthoGaussianSeq, integral_orthoGaussianSeq,
    integral_norm_sq_orthoGaussianSeq, ?_⟩
  filter_upwards [ae_not_totallyBounded_orthoGaussianSeq,
    ae_not_isCompact_closure_orthoGaussianSeq,
    ae_not_totallyBounded_orthoGaussianSeq_succ,
    ae_not_isCompact_closure_orthoGaussianSeq_succ] with ω h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

end OrthoGaussianCounterexample

end ProbabilityTheory

/-! ### 4. Unconditional Compactness of Hausdorff Limit Sets in Arbitrary Banach Spaces -/

namespace ConvexBody

open _root_.ConvexBody

section HausdorffEDistLimit

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- In any complete real normed space $B$ (finite- or infinite-dimensional), if a sequence
$S : \mathbb{N} \to \mathrm{ConvexBody}\;B$ converges in `Metric.hausdorffEDist` to a closed set
$V \subseteq B$, then $V$ is automatically nonempty, bounded, compact, and convex over
$\mathbb{R}$. -/
theorem isCompact_and_convex_of_tendsto_hausdorffEDist {S : ℕ → ConvexBody B} {V : Set B}
    (hV_cl : IsClosed V)
    (hlim : Tendsto (fun n ↦ Metric.hausdorffEDist (S n : Set B) V) atTop (𝓝 0)) :
    IsCompact V ∧ Convex ℝ V ∧ V.Nonempty := by
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists
  have hV_ne : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨x, hx⟩ := (S n₀).nonempty
      have htop : (⊤ : ℝ≥0∞) ≤ Metric.hausdorffEDist (S n₀ : Set B) ∅ :=
        Metric.infEDist_empty.symm.trans_le (Metric.infEDist_le_hausdorffEDist_of_mem hx)
      exact (not_top_lt (htop.trans_lt hn₀)).elim
    · exact hne
  obtain ⟨R, _, hR⟩ := (S n₀).isBounded.exists_pos_norm_le
  have hV_bdd : Bornology.IsBounded V := by
    refine (isBounded_closedBall (x := (0 : B)) (r := 1 + R)).subset fun v hv ↦ ?_
    have hVS : Metric.hausdorffEDist V (S n₀ : Set B) < 1 := by
      rwa [Metric.hausdorffEDist_comm]
    have hinf_lt : Metric.infEDist v (S n₀ : Set B) < ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact (Metric.infEDist_le_hausdorffEDist_of_mem hv).trans_lt hVS
    obtain ⟨x, hxS, hvx⟩ := Metric.infEDist_lt_iff.mp hinf_lt
    rw [edist_dist] at hvx
    have hdist : dist v x < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hvx
    rw [mem_closedBall_zero_iff]
    calc ‖v‖ = ‖(v - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - x‖ + ‖x‖ := norm_add_le _ _
      _ = dist v x + ‖x‖ := by rw [dist_eq_norm]
      _ ≤ 1 + R := add_le_add hdist.le (hR x hxS)
  have hlim_dist : Tendsto (fun n ↦ Metric.hausdorffDist (S n : Set B) V) atTop (𝓝 0) := by
    have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
      simpa only [ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) ENNReal.zero_ne_top).tendsto
    exact htoReal.comp hlim
  obtain ⟨hV_cpt, hV_conv⟩ :=
    isCompact_and_convex_of_tendsto_hausdorffDist hV_ne hV_cl hV_bdd hlim_dist
  exact ⟨hV_cpt, hV_conv, hV_ne⟩

end HausdorffEDistLimit

end ConvexBody

namespace ProbabilityTheory

section UnconditionalLimitSetCompactness

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- **Unconditional Limit-Set Compactness ($0$-indexed, `hausdorffEDist`)**: in *every* complete
real normed space $B$, if $b(n)^{-1} \cdot \mathrm{sampleConvexHull}(X, n)$ converges in
`Metric.hausdorffEDist` to a closed set $V \subseteq B$, then $V$ is compact, convex, and
nonempty. -/
theorem isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull {X : ℕ → B} {V : Set B}
    (hV_cl : IsClosed V)
    (hlim : Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHull X n) V) atTop (𝓝 0)) :
    IsCompact V ∧ Convex ℝ V ∧ V.Nonempty := by
  let S : ℕ → ConvexBody B :=
    fun n ↦ (gaussianHullScale (n + 2))⁻¹ • sampleConvexHullBody X (by omega : 1 ≤ n + 2)
  have hlim_S : Tendsto (fun n : ℕ ↦ Metric.hausdorffEDist (S n : Set B) V) atTop (𝓝 0) := by
    refine (hlim.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, S]
    rw [ConvexBody.coe_smul, coe_sampleConvexHullBody, Nat.cast_add, Nat.cast_ofNat]
  exact ConvexBody.isCompact_and_convex_of_tendsto_hausdorffEDist hV_cl hlim_S

/-- **Unconditional Limit-Set Compactness ($1$-indexed, `hausdorffEDist`)**: in *every* complete
real normed space $B$, if $b(n)^{-1} \cdot \mathrm{sampleConvexHullIcc}(X, n)$ converges in
`Metric.hausdorffEDist` to a closed set $V \subseteq B$, then $V$ is compact, convex, and
nonempty. -/
theorem isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc {X : ℕ → B} {V : Set B}
    (hV_cl : IsClosed V) (hlim : Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc X n) V) atTop (𝓝 0)) :
    IsCompact V ∧ Convex ℝ V ∧ V.Nonempty :=
  isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull hV_cl
    (hlim.congr fun n ↦ by rw [sampleConvexHullIcc_eq_sampleConvexHull_succ])

/-- **Unconditional Limit-Set Compactness ($0$-indexed, `hausdorffDist`)**: in *every* complete
real normed space $B$, any nonempty closed bounded `Metric.hausdorffDist` limit $V \subseteq B$ of
$b(n)^{-1} \cdot \mathrm{sampleConvexHull}(X, n)$ is compact and convex over $\mathbb{R}$. -/
theorem isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHull {X : ℕ → B} {V : Set B}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hV_bdd : Bornology.IsBounded V)
    (hlim : Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist ((gaussianHullScale n)⁻¹ • sampleConvexHull X n) V) atTop (𝓝 0)) :
    IsCompact V ∧ Convex ℝ V := by
  let S : ℕ → ConvexBody B :=
    fun n ↦ (gaussianHullScale (n + 2))⁻¹ • sampleConvexHullBody X (by omega : 1 ≤ n + 2)
  refine ConvexBody.isCompact_and_convex_of_tendsto_hausdorffDist (S := S) hV_ne hV_cl hV_bdd ?_
  refine (hlim.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ ?_
  dsimp only [Function.comp_apply, S]
  rw [ConvexBody.coe_smul, coe_sampleConvexHullBody, Nat.cast_add, Nat.cast_ofNat]

/-- **Unconditional Limit-Set Compactness ($1$-indexed, `hausdorffDist`)**: in *every* complete
real normed space $B$, any nonempty closed bounded `Metric.hausdorffDist` limit $V \subseteq B$ of
$b(n)^{-1} \cdot \mathrm{sampleConvexHullIcc}(X, n)$ is compact and convex over $\mathbb{R}$. -/
theorem isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHullIcc {X : ℕ → B} {V : Set B}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hV_bdd : Bornology.IsBounded V)
    (hlim : Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc X n) V) atTop (𝓝 0)) :
    IsCompact V ∧ Convex ℝ V :=
  isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHull hV_ne hV_cl hV_bdd
    (hlim.congr fun n ↦ by rw [sampleConvexHullIcc_eq_sampleConvexHull_succ])

section PathwiseRandomLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Pathwise random limit-set compactness ($0$-indexed, `hausdorffEDist`): almost surely
`hausdorffEDist` convergence of $b(n)^{-1} \cdot \mathrm{sampleConvexHull}(X(\omega), n)$ to an
almost-surely closed set $V(\omega)$ implies that $V(\omega)$ is compact, convex, and nonempty. -/
theorem ae_isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull
    {X : ℕ → Ω → B} {V : Ω → Set B} (hV_cl : ∀ᵐ ω ∂P, IsClosed (V ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHull (fun k ↦ X k ω) n)
        (V ω)) atTop (𝓝 0) → IsCompact (V ω) ∧ Convex ℝ (V ω) ∧ (V ω).Nonempty := by
  filter_upwards [hV_cl] with ω hcl hlim using
    isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull hcl hlim

/-- Pathwise random limit-set compactness ($1$-indexed, `hausdorffEDist`): almost surely
`hausdorffEDist` convergence of $b(n)^{-1} \cdot \mathrm{sampleConvexHullIcc}(X(\omega), n)$ to an
almost-surely closed set $V(\omega)$ implies that $V(\omega)$ is compact, convex, and nonempty. -/
theorem ae_isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc
    {X : ℕ → Ω → B} {V : Ω → Set B} (hV_cl : ∀ᵐ ω ∂P, IsClosed (V ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (fun k ↦ X k ω) n)
        (V ω)) atTop (𝓝 0) → IsCompact (V ω) ∧ Convex ℝ (V ω) ∧ (V ω).Nonempty := by
  filter_upwards [hV_cl] with ω hcl hlim using
    isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc hcl hlim

end PathwiseRandomLimit

section DeterministicAE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost-sure deterministic limit-set compactness ($0$-indexed, `hausdorffEDist`): if
$b(n)^{-1} \cdot \mathrm{sampleConvexHull}(X(\omega), n)$ converges almost surely in
`Metric.hausdorffEDist` to a closed set $V \subseteq B$, then $V$ is compact, convex, and
nonempty. -/
theorem isCompact_convex_of_ae_hausdorffEDist_sampleConvexHull {X : ℕ → Ω → B} {V : Set B}
    (hV_cl : IsClosed V) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHull (fun k ↦ X k ω) n) V)
      atTop (𝓝 0)) : IsCompact V ∧ Convex ℝ V ∧ V.Nonempty :=
  isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHull hV_cl hlim.exists.choose_spec

/-- Almost-sure deterministic limit-set compactness ($1$-indexed, `hausdorffEDist`): if
$b(n)^{-1} \cdot \mathrm{sampleConvexHullIcc}(X(\omega), n)$ converges almost surely in
`Metric.hausdorffEDist` to a closed set $V \subseteq B$, then $V$ is compact, convex, and
nonempty. -/
theorem isCompact_convex_of_ae_hausdorffEDist_sampleConvexHullIcc {X : ℕ → Ω → B} {V : Set B}
    (hV_cl : IsClosed V) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Metric.hausdorffEDist ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (fun k ↦ X k ω) n) V)
      atTop (𝓝 0)) : IsCompact V ∧ Convex ℝ V ∧ V.Nonempty :=
  isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc hV_cl hlim.exists.choose_spec

/-- Almost-sure deterministic limit-set compactness ($0$-indexed, `hausdorffDist`): if
$b(n)^{-1} \cdot \mathrm{sampleConvexHull}(X(\omega), n)$ converges almost surely in
`Metric.hausdorffDist` to a nonempty closed bounded set $V \subseteq B$, then $V$ is compact and
convex. -/
theorem isCompact_convex_of_ae_hausdorffDist_sampleConvexHull {X : ℕ → Ω → B} {V : Set B}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hV_bdd : Bornology.IsBounded V)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist ((gaussianHullScale n)⁻¹ • sampleConvexHull (fun k ↦ X k ω) n) V)
      atTop (𝓝 0)) : IsCompact V ∧ Convex ℝ V :=
  isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHull hV_ne hV_cl hV_bdd
    hlim.exists.choose_spec

/-- Almost-sure deterministic limit-set compactness ($1$-indexed, `hausdorffDist`): if
$b(n)^{-1} \cdot \mathrm{sampleConvexHullIcc}(X(\omega), n)$ converges almost surely in
`Metric.hausdorffDist` to a nonempty closed bounded set $V \subseteq B$, then $V$ is compact and
convex. -/
theorem isCompact_convex_of_ae_hausdorffDist_sampleConvexHullIcc {X : ℕ → Ω → B} {V : Set B}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hV_bdd : Bornology.IsBounded V)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist ((gaussianHullScale n)⁻¹ • sampleConvexHullIcc (fun k ↦ X k ω) n) V)
      atTop (𝓝 0)) : IsCompact V ∧ Convex ℝ V :=
  isCompact_convex_of_tendsto_hausdorffDist_sampleConvexHullIcc hV_ne hV_cl hV_bdd
    hlim.exists.choose_spec

end DeterministicAE

end UnconditionalLimitSetCompactness

end ProbabilityTheory

end Papers.«arxiv_2604_09092»

end
