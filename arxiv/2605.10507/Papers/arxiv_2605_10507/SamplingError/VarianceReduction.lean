module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.EquilibriumSampling
public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.ConditionalProbability

/-!
# Equilibrium Variance Reduction Methods (§2.5)

This module formalizes Section 2.5 (`\label{sec:equilibrium_variance_reduction}`, lines 513–534)
of `arXiv:2605.10507` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
covering all five variance reduction techniques for equilibrium Monte Carlo and trajectory
estimators:

1. **Stratification**: Partitioning phase space into measurable strata `A k`, law of total
   expectation (`integral_eq_sum_stratified`, `integral_eq_sum_cond_stratified`), law of total
   variance (`law_of_total_variance_stratified`), stratified Monte Carlo estimator
   (`stratifiedEstimator`), unbiasedness (`integral_stratifiedEstimator_eq`), exact variance
   decomposition (`variance_stratifiedEstimator_eq`), and variance reduction under proportional
   stratum allocation (`variance_stratifiedEstimator_le_of_proportional`).
2. **Control variates**: Unbiasedness of zero-mean subtractions (`controlVariate_unbiased`),
   exact mean-zero generator images for overdamped and underdamped Langevin dynamics
   (`overdamped_controlVariate_unbiased`, `underdamped_controlVariate_unbiased`), and optimal
   static control-variate coefficient (`variance_sub_mul_controlVariate_min`,
   `variance_sub_optimal_controlVariate_eq`).
3. **Preconditioning**: Constant-diffusion preconditioned overdamped Langevin generator
   (`preconditionedOverdampedGen`), weighted $L^2(\nu)$-adjoint factorization
   (`preconditionedOverdampedGen_eq_weighted_adjoint`), Boltzmann–Gibbs invariance
   (`integral_preconditionedOverdampedGen_eq_zero`), preconditioned Dirichlet-form identity
   (`integral_preconditionedOverdampedGen_mul_eq`), and coercive lower bound
   (`integral_preconditionedOverdampedGen_dirichlet_ge`).
4. **Importance sampling and Effective Sample Size**: Biased potential $V + U$ integrability
   equivalence and reweighting on `canonicalPositionMeasure`
   (`integrable_canonicalPosition_iff_importanceSampling`,
   `integral_canonicalPosition_eq_importanceSampling`,
   `integral_canonicalPosition_eq_selfNormalized_importanceSampling`), together with Kish's formula
   and the sharp range $1 \le \mathrm{ESS}(w) \le J$ for canonical normalized weights
   `ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w)`
   (`effectiveSampleSize_normalizeWeights_eq`, `effectiveSampleSize_bounds`).
5. **Symmetrization**: Group/orbit averaging (`symmetrizedObs`), expectation invariance under
   measure-preserving maps (`integral_symmetrizedObs_eq`), Jensen second-moment and variance
   contraction (`variance_symmetrizedObs_le`), and concrete momentum-reversal symmetrization on
   `canonicalPhaseMeasure` (`momentumSymmetrizedObs`, `variance_momentumSymmetrizedObs_le`).

## Source correspondence

* `noneq_review.tex` §2.5 (`\label{sec:equilibrium_variance_reduction}`, L513–534):
  - Bullet 1 (Stratification, L519): `integral_eq_sum_stratified`,
    `integral_eq_sum_cond_stratified`, `law_of_total_variance_stratified`,
    `stratifiedEstimator`, `integral_stratifiedEstimator_eq`,
    `variance_stratifiedEstimator_eq`, `variance_stratifiedEstimator_le_of_proportional`.
  - Bullet 2 (Control variates, L520): `controlVariate_unbiased`,
    `overdamped_controlVariate_unbiased`, `underdamped_controlVariate_unbiased`,
    `variance_sub_mul_controlVariate_min`, `variance_sub_optimal_controlVariate_eq`.
  - Bullet 3 (Preconditioning, L521): `preconditionedOverdampedGen`,
    `preconditionedOverdampedGen_eq_weighted_adjoint`,
    `integral_preconditionedOverdampedGen_mul_eq`,
    `integral_preconditionedOverdampedGen_eq_zero`,
    `integral_preconditionedOverdampedGen_dirichlet_ge`.
  - Bullet 4 (Importance sampling & ESS, L522):
    `integrable_canonicalPosition_iff_importanceSampling`,
    `integral_canonicalPosition_eq_importanceSampling`,
    `integral_canonicalPosition_eq_selfNormalized_importanceSampling`,
    `effectiveSampleSize_normalizeWeights_eq`, `effectiveSampleSize_bounds`.
  - Bullet 5 (Symmetrization, L524–532): `symmetrizedObs`, `integral_symmetrizedObs_eq`,
    `variance_symmetrizedObs_le`, `momentumSymmetrizedObs`,
    `variance_momentumSymmetrizedObs_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators Matrix

namespace Papers.arxiv_2605_10507

section VarianceReduction

/-! ### 1. Stratification -/

private lemma volume_ne_zero_fin_vr (d : ℕ) : (volume : Measure (Fin d → ℝ)) ≠ 0 := by
  intro h
  have h1 : (volume : Measure (Fin d → ℝ)) (Set.Icc (0 : Fin d → ℝ) 1) = 0 := by
    rw [h, FunLike.coe_zero, Pi.zero_apply]
  have hpos : 0 < (volume : Measure (Fin d → ℝ)) (Set.Icc (0 : Fin d → ℝ) 1) := by
    rw [Real.volume_Icc_pi]; simp [zero_lt_one]
  exact hpos.ne' h1

private lemma differentiable_coordPartial_of_contDiff_vr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (coordPartial i f) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hcp : coordPartial i f =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ f q) :=
    funext fun q ↦ by rw [coordPartial_apply, (hdf q).lineDeriv_eq_fderiv]; rfl
  rw [hcp]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf2

/-- **Stratification decomposition**: decomposing the state space into pairwise disjoint
measurable strata `A k` splits $\int \varphi\,\mathrm{d}\pi = \sum_k \int_{A_k} \varphi\,
\mathrm{d}\pi$. -/
theorem integral_eq_sum_stratified {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {π : Measure E} {A : ι → Set E}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k))
    (hA_univ : ⋃ k, A k = Set.univ)
    {φ : E → ℝ} (hφ : Integrable φ π) :
    ∫ x, φ x ∂π = ∑ k : ι, ∫ x in A k, φ x ∂π := by
  rw [← setIntegral_univ, ← hA_univ,
    integral_iUnion hA_meas hA_disj (by simpa [hA_univ] using hφ), tsum_fintype]

private lemma real_mul_integral_cond_eq_setIntegral {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsFiniteMeasure π] (s : Set E) (f : E → ℝ) :
    π.real s * ∫ x, f x ∂π[|s] = ∫ x in s, f x ∂π := by
  have hs : π s ≠ ⊤ := measure_ne_top π s
  have h := Measure.toNNReal_smul_integral_cond_eq_setIntegral π s f hs
  rw [NNReal.smul_def, smul_eq_mul] at h
  exact h

private lemma integrable_cond_of_integrable {E : Type*} [MeasurableSpace E]
    {π : Measure E} {s : Set E} (hs : π s ≠ 0) {f : E → ℝ} (hf : Integrable f π) :
    Integrable f π[|s] := by
  have hset : IntegrableOn f s π := hf.integrableOn
  have hcond : π[|s] = (π s)⁻¹ • π.restrict s := rfl
  rw [hcond]
  exact hset.smul_measure (ENNReal.inv_ne_top.mpr hs)

private lemma memLp_two_cond_of_memLp_two {E : Type*} [MeasurableSpace E]
    {π : Measure E} {s : Set E} (hs : π s ≠ 0) {φ : E → ℝ} (hφ : MemLp φ 2 π) :
    MemLp φ 2 π[|s] := by
  have hsm : AEStronglyMeasurable φ π[|s] :=
    hφ.aestronglyMeasurable.mono_ac cond_absolutelyContinuous
  rw [memLp_two_iff_integrable_sq hsm]
  exact integrable_cond_of_integrable hs hφ.integrable_sq

/-- **Conditional-expectation stratification identity**: for a finite measurable partition `A`
under a finite measure `π`, $\int \varphi\,\mathrm{d}\pi = \sum_k \pi(A_k)\int \varphi\,
\mathrm{d}\pi(\cdot \mid A_k)$. -/
theorem integral_eq_sum_cond_stratified {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {π : Measure E} [IsFiniteMeasure π] {A : ι → Set E}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k))
    (hA_univ : ⋃ k, A k = Set.univ)
    {φ : E → ℝ} (hφ : Integrable φ π) :
    ∫ x, φ x ∂π = ∑ k : ι, π.real (A k) * ∫ x, φ x ∂π[|A k] := by
  rw [integral_eq_sum_stratified hA_meas hA_disj hA_univ hφ]
  exact Finset.sum_congr rfl fun k _ ↦ (real_mul_integral_cond_eq_setIntegral π (A k) φ).symm

/-- **Law of total variance across a finite measurable partition**: for any $L^2(\pi)$ observable
`φ` and measurable partition `A`, the total variance decomposes into within-stratum variance plus
between-strata variance:
$\mathrm{Var}_\pi(\varphi) = \sum_k \pi(A_k)\,\mathrm{Var}_{\pi(\cdot\mid A_k)}(\varphi) +
\sum_k \pi(A_k)\bigl(\mathbb{E}_{\pi(\cdot\mid A_k)}[\varphi] - \mathbb{E}_\pi[\varphi]\bigr)^2$. -/
theorem law_of_total_variance_stratified {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {π : Measure E} [IsProbabilityMeasure π] {A : ι → Set E}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k))
    (hA_univ : ⋃ k, A k = Set.univ)
    {φ : E → ℝ} (hφ : MemLp φ 2 π) :
    variance φ π =
      (∑ k : ι, π.real (A k) * variance φ π[|A k]) +
        ∑ k : ι, π.real (A k) * (∫ x, φ x ∂π[|A k] - ∫ x, φ x ∂π) ^ 2 := by
  let μ_tot : ℝ := ∫ x, φ x ∂π
  have hsub_int : Integrable (fun x ↦ (φ x - μ_tot) ^ 2) π :=
    (hφ.sub (memLp_const μ_tot)).integrable_sq
  have hvar_tot : variance φ π = ∑ k : ι, ∫ x in A k, (φ x - μ_tot) ^ 2 ∂π := by
    rw [variance_eq_integral hφ.aemeasurable]
    exact integral_eq_sum_stratified hA_meas hA_disj hA_univ hsub_int
  rw [hvar_tot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne (π (A k)) 0 with hk0 | hk_pos
  · have hset0 : ∫ x in A k, (φ x - μ_tot) ^ 2 ∂π = 0 := by
      rw [Measure.restrict_eq_zero.mpr hk0, integral_zero_measure]
    simp [measureReal_def, hk0, hset0]
  · have : IsProbabilityMeasure π[|A k] := cond_isProbabilityMeasure hk_pos
    have hφ_cond : MemLp φ 2 π[|A k] := memLp_two_cond_of_memLp_two hk_pos hφ
    have hφ_cond_int : Integrable φ π[|A k] := hφ_cond.integrable one_le_two
    have hset_eq : ∫ x in A k, (φ x - μ_tot) ^ 2 ∂π =
        π.real (A k) * ∫ x, (φ x - μ_tot) ^ 2 ∂π[|A k] :=
      (real_mul_integral_cond_eq_setIntegral π (A k) (fun x ↦ (φ x - μ_tot) ^ 2)).symm
    rw [hset_eq]
    let m_k : ℝ := ∫ x, φ x ∂π[|A k]
    have hvar_k : variance φ π[|A k] = ∫ x, (φ x - m_k) ^ 2 ∂π[|A k] :=
      variance_eq_integral hφ_cond.aemeasurable
    have hcross_zero : ∫ x, (φ x - m_k) * (m_k - μ_tot) ∂π[|A k] = 0 := by
      rw [integral_mul_const, integral_sub hφ_cond_int (integrable_const m_k),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      dsimp only [m_k]
      ring
    have hsplit : ∫ x, (φ x - μ_tot) ^ 2 ∂π[|A k] =
        variance φ π[|A k] + (m_k - μ_tot) ^ 2 := by
      have hpt : (fun x ↦ (φ x - μ_tot) ^ 2) =
          fun x ↦ ((φ x - m_k) ^ 2 + 2 * ((φ x - m_k) * (m_k - μ_tot))) + (m_k - μ_tot) ^ 2 := by
        ext x; ring
      have hint1 : Integrable (fun x ↦ (φ x - m_k) ^ 2) π[|A k] :=
        (hφ_cond.sub (memLp_const m_k)).integrable_sq
      have hint2 : Integrable (fun x ↦ 2 * ((φ x - m_k) * (m_k - μ_tot))) π[|A k] :=
        ((hφ_cond_int.sub (integrable_const m_k)).mul_const (m_k - μ_tot)).const_mul 2
      have hint3 : Integrable (fun _ : E ↦ (m_k - μ_tot) ^ 2) π[|A k] := integrable_const _
      rw [hpt, integral_add (f := fun x ↦ (φ x - m_k) ^ 2 + 2 * ((φ x - m_k) * (m_k - μ_tot)))
          (g := fun _ ↦ (m_k - μ_tot) ^ 2) (hint1.add hint2) hint3,
        integral_add (f := fun x ↦ (φ x - m_k) ^ 2)
          (g := fun x ↦ 2 * ((φ x - m_k) * (m_k - μ_tot))) hint1 hint2,
        integral_const_mul, hcross_zero, mul_zero, add_zero, integral_const, probReal_univ,
        smul_eq_mul, one_mul, ← hvar_k]
    rw [hsplit, mul_add]

/-- Stratified Monte Carlo estimator
$\widehat{\varphi}_{\mathrm{strat}}(\omega) = \sum_{k} w_k \frac{1}{N_k} \sum_{j=1}^{N_k}
\varphi(X_{k,j}(\omega))$ with stratum weights `w k` and sample sizes `N k`. -/
noncomputable def stratifiedEstimator {Ω E ι : Type*} [Fintype ι]
    (w : ι → ℝ) (N : ι → ℕ) (φ : E → ℝ) (X : (k : ι) → Fin (N k) → Ω → E) (ω : Ω) : ℝ :=
  ∑ k : ι, w k * (N k : ℝ)⁻¹ * ∑ j : Fin (N k), φ (X k j ω)

/-- Function-level definitional equation for `stratifiedEstimator`. -/
theorem stratifiedEstimator_def {Ω E ι : Type*} [Fintype ι]
    (w : ι → ℝ) (N : ι → ℕ) (φ : E → ℝ) (X : (k : ι) → Fin (N k) → Ω → E) :
    stratifiedEstimator w N φ X =
      fun ω ↦ ∑ k : ι, w k * (N k : ℝ)⁻¹ * ∑ j : Fin (N k), φ (X k j ω) := by
  rfl

/-- Pointwise evaluation of `stratifiedEstimator`. -/
@[simp, grind =]
theorem stratifiedEstimator_apply {Ω E ι : Type*} [Fintype ι]
    (w : ι → ℝ) (N : ι → ℕ) (φ : E → ℝ) (X : (k : ι) → Fin (N k) → Ω → E) (ω : Ω) :
    stratifiedEstimator w N φ X ω =
      ∑ k : ι, w k * (N k : ℝ)⁻¹ * ∑ j : Fin (N k), φ (X k j ω) := by
  rfl

/-- **Unbiasedness of the stratified Monte Carlo estimator**: if for each stratum `k` with
`π(A k) ≠ 0`, `N k > 0` and each `X k j` has law `π[|A k]`, and `w k = π.real (A k)`, then
$\mathbb{E}[\widehat{\varphi}_{\mathrm{strat}}] = \int \varphi\,\mathrm{d}\pi$. -/
theorem integral_stratifiedEstimator_eq {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] {P : Measure Ω}
    {π : Measure E} [IsProbabilityMeasure π] {A : ι → Set E}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k))
    (hA_univ : ⋃ k, A k = Set.univ)
    {N : ι → ℕ} (hN : ∀ k, π (A k) ≠ 0 → 0 < N k)
    {X : (k : ι) → Fin (N k) → Ω → E}
    (hX_law : ∀ k j, π (A k) ≠ 0 → MeasurePreserving (X k j) P π[|A k])
    {φ : E → ℝ} (hφ : Integrable φ π)
    (hX_int : ∀ k j, Integrable (fun ω ↦ φ (X k j ω)) P) :
    ∫ ω, stratifiedEstimator (fun k ↦ π.real (A k)) N φ X ω ∂P = ∫ x, φ x ∂π := by
  rw [stratifiedEstimator_def, integral_finsetSum Finset.univ fun k _ ↦
    (integrable_finsetSum Finset.univ fun j _ ↦ hX_int k j).const_mul _,
    integral_eq_sum_cond_stratified hA_meas hA_disj hA_univ hφ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hX_int k j]
  rcases eq_or_ne (π (A k)) 0 with hk0 | hk_pos
  · simp [measureReal_def, hk0]
  · have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (hN k hk_pos)
    have hφ_cond : Integrable φ π[|A k] := integrable_cond_of_integrable hk_pos hφ
    have hj_eq (j : Fin (N k)) : ∫ ω, φ (X k j ω) ∂P = ∫ x, φ x ∂π[|A k] := by
      have hmp := hX_law k j hk_pos
      have hm : AEStronglyMeasurable φ (P.map (X k j)) := by
        rw [hmp.map_eq]; exact hφ_cond.aestronglyMeasurable
      rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
    simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNk_pos.ne']

/-- **Exact variance formula for independent stratified sampling**: for mutually independent
stratum samples `(X k j)` with marginal law `π_k` and `N k > 0`,
$\mathrm{Var}(\widehat{\varphi}_{\mathrm{strat}}) = \sum_k \frac{w_k^2}{N_k}
\mathrm{Var}_{\pi_k}(\varphi)$. -/
theorem variance_stratifiedEstimator_eq {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {π_strat : ι → Measure E}
    {w : ι → ℝ} {N : ι → ℕ} (hN : ∀ k, 0 < N k)
    {X : (k : ι) → Fin (N k) → Ω → E}
    (hX_indep : iIndepFun (fun p : Sigma (fun k : ι ↦ Fin (N k)) ↦ X p.1 p.2) P)
    (hX_law : ∀ k j, MeasurePreserving (X k j) P (π_strat k))
    {φ : E → ℝ} (hφ_meas : Measurable φ)
    (hφ_L2 : ∀ k, MemLp φ 2 (π_strat k)) :
    variance (stratifiedEstimator w N φ X) P =
      ∑ k : ι, (w k) ^ 2 * variance φ (π_strat k) / (N k : ℝ) := by
  classical
  let S := Sigma (fun k : ι ↦ Fin (N k))
  let Y : S → Ω → ℝ := fun p ↦ (fun x ↦ (w p.1 * (N p.1 : ℝ)⁻¹) * φ x) ∘ X p.1 p.2
  have hY_indep : iIndepFun Y P :=
    hX_indep.comp (fun p x ↦ (w p.1 * (N p.1 : ℝ)⁻¹) * φ x)
      (fun p ↦ measurable_const.mul hφ_meas)
  have hX_mem (k : ι) (j : Fin (N k)) : MemLp (fun ω ↦ φ (X k j ω)) 2 P := by
    have hmp := hX_law k j
    have hsm : AEStronglyMeasurable φ (P.map (X k j)) := by
      rw [hmp.map_eq]; exact (hφ_L2 k).aestronglyMeasurable
    exact (memLp_map_measure_iff hsm hmp.measurable.aemeasurable).mp
      (by rw [hmp.map_eq]; exact hφ_L2 k)
  have hY_mem (p : S) : MemLp (Y p) 2 P := (hX_mem p.1 p.2).const_mul _
  have heq : stratifiedEstimator w N φ X = fun ω ↦ ∑ p : S, Y p ω := by
    ext ω
    rw [stratifiedEstimator_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    rfl
  rw [heq, variance_fun_sum hY_mem]
  have hdiag (p : S) : ∑ q : S, cov[Y p, Y q; P] = variance (Y p) P := by
    rw [Finset.sum_eq_single p]
    · exact covariance_self (hY_mem p).aemeasurable
    · intro q _ hqp
      exact (hY_indep.indepFun hqp.symm).covariance_eq_zero (hY_mem p) (hY_mem q)
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [hdiag]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvar_p (j : Fin (N k)) :
      variance (Y ⟨k, j⟩) P = (w k * (N k : ℝ)⁻¹) ^ 2 * variance φ (π_strat k) := by
    change variance (fun ω ↦ (w k * (N k : ℝ)⁻¹) * φ (X k j ω)) P = _
    rw [variance_const_mul, (hX_law k j).variance_fun_comp hφ_meas.aemeasurable]
  simp_rw [hvar_p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNk_pos : (0 : ℝ) < N k := Nat.cast_pos.mpr (hN k)
  field_simp [hNk_pos.ne']

/-- **Proportional-allocation variance reduction**: under proportional sample allocation
$w_k / N_k = N_{\mathrm{tot}}^{-1}$ (i.e. $N_k = w_k N_{\mathrm{tot}}$ with $w_k = \pi(A_k) > 0$),
the stratified estimator eliminates the nonnegative between-strata variance:
$\mathrm{Var}(\widehat{\varphi}_{\mathrm{strat}}) =
N_{\mathrm{tot}}^{-1}\sum_k \pi(A_k)\,\mathrm{Var}_{\pi(\cdot\mid A_k)}(\varphi) \le
\mathrm{Var}_\pi(\varphi) / N_{\mathrm{tot}}$. -/
theorem variance_stratifiedEstimator_le_of_proportional
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Measure E} [IsProbabilityMeasure π] {A : ι → Set E}
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise fun j k ↦ Disjoint (A j) (A k))
    (hA_univ : ⋃ k, A k = Set.univ)
    (hA_pos : ∀ k, π (A k) ≠ 0)
    {N : ι → ℕ} (hN : ∀ k, 0 < N k) {N_tot : ℕ} (hN_tot : 0 < N_tot)
    (hprop : ∀ k, π.real (A k) / (N k : ℝ) = (N_tot : ℝ)⁻¹)
    {X : (k : ι) → Fin (N k) → Ω → E}
    (hX_indep : iIndepFun (fun p : Sigma (fun k : ι ↦ Fin (N k)) ↦ X p.1 p.2) P)
    (hX_law : ∀ k j, MeasurePreserving (X k j) P π[|A k])
    {φ : E → ℝ} (hφ_meas : Measurable φ) (hφ_L2 : MemLp φ 2 π) :
    variance (stratifiedEstimator (fun k ↦ π.real (A k)) N φ X) P =
        (N_tot : ℝ)⁻¹ * ∑ k : ι, π.real (A k) * variance φ π[|A k] ∧
      variance (stratifiedEstimator (fun k ↦ π.real (A k)) N φ X) P ≤
        variance φ π / (N_tot : ℝ) := by
  have hφ_cond_L2 (k : ι) : MemLp φ 2 π[|A k] := memLp_two_cond_of_memLp_two (hA_pos k) hφ_L2
  have hvar_eq := variance_stratifiedEstimator_eq (w := fun k ↦ π.real (A k))
    hN hX_indep hX_law hφ_meas hφ_cond_L2
  have hprop_eq : ∑ k : ι, (π.real (A k)) ^ 2 * variance φ π[|A k] / (N k : ℝ) =
      (N_tot : ℝ)⁻¹ * ∑ k : ι, π.real (A k) * variance φ π[|A k] := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (π.real (A k)) ^ 2 * variance φ π[|A k] / (N k : ℝ) =
        (π.real (A k) / (N k : ℝ)) * (π.real (A k) * variance φ π[|A k]) := by ring
    rw [hk, hprop k]
  rw [hprop_eq] at hvar_eq
  refine ⟨hvar_eq, ?_⟩
  rw [hvar_eq, law_of_total_variance_stratified hA_meas hA_disj hA_univ hφ_L2, div_eq_inv_mul]
  have hN_tot_pos : (0 : ℝ) < N_tot := Nat.cast_pos.mpr hN_tot
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_tot_pos.le)
  have hbetween_nn :
      0 ≤ ∑ k : ι, π.real (A k) * (∫ x, φ x ∂π[|A k] - ∫ x, φ x ∂π) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  linarith

/-! ### 2. Control Variates -/

/-- **Control variate unbiasedness**: subtracting any `π`-mean-zero observable `ψ` preserves the
expectation $\int (\varphi - \psi)\,\mathrm{d}\pi = \int \varphi\,\mathrm{d}\pi$. -/
theorem controlVariate_unbiased {E : Type*} [MeasurableSpace E] {π : Measure E}
    {φ ψ : E → ℝ} (hφ : Integrable φ π) (hψ : Integrable ψ π) (hzero : ∫ x, ψ x ∂π = 0) :
    ∫ x, (φ x - ψ x) ∂π = ∫ x, φ x ∂π := by
  rw [integral_sub hφ hψ, hzero, sub_zero]

/-- **Optimal static control variate bound**: for any scalar $c \in \mathbb{R}$ and $L^2(\pi)$
control variate $\psi$ with $\mathrm{Var}_\pi(\psi) > 0$,
$\mathrm{Var}_\pi(\varphi - c\psi) = \mathrm{Var}_\pi(\varphi) -
\frac{\mathrm{Cov}_\pi(\varphi, \psi)^2}{\mathrm{Var}_\pi(\psi)} +
\mathrm{Var}_\pi(\psi)\bigl(c - \frac{\mathrm{Cov}_\pi(\varphi, \psi)}{\mathrm{Var}_\pi(\psi)}
\bigr)^2 \ge \mathrm{Var}_\pi(\varphi) -
\frac{\mathrm{Cov}_\pi(\varphi, \psi)^2}{\mathrm{Var}_\pi(\psi)}$. -/
theorem variance_sub_mul_controlVariate_min {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {φ ψ : E → ℝ}
    (hφ : MemLp φ 2 π) (hψ : MemLp ψ 2 π) (hvar_pos : 0 < variance ψ π) (c : ℝ) :
    variance (fun x ↦ φ x - c * ψ x) π =
        variance φ π - (cov[φ, ψ; π]) ^ 2 / variance ψ π +
          variance ψ π * (c - cov[φ, ψ; π] / variance ψ π) ^ 2 ∧
      variance φ π - (cov[φ, ψ; π]) ^ 2 / variance ψ π ≤
        variance (fun x ↦ φ x - c * ψ x) π := by
  have h1 : variance (fun x ↦ φ x - c * ψ x) π =
      variance φ π - 2 * (c * cov[φ, ψ; π]) + c ^ 2 * variance ψ π := by
    rw [variance_fun_sub hφ (hψ.const_mul c), covariance_const_mul_right, variance_const_mul]
  have hid : variance φ π - 2 * (c * cov[φ, ψ; π]) + c ^ 2 * variance ψ π =
      variance φ π - (cov[φ, ψ; π]) ^ 2 / variance ψ π +
        variance ψ π * (c - cov[φ, ψ; π] / variance ψ π) ^ 2 := by
    field_simp [hvar_pos.ne']
    ring
  rw [h1, hid]
  refine ⟨rfl, ?_⟩
  have hnn : 0 ≤ variance ψ π * (c - cov[φ, ψ; π] / variance ψ π) ^ 2 :=
    mul_nonneg hvar_pos.le (sq_nonneg _)
  linarith

/-- **Optimal control variate variance formula**: choosing $c^\star =
\mathrm{Cov}_\pi(\varphi,\psi) / \mathrm{Var}_\pi(\psi)$ achieves the minimum variance
$\mathrm{Var}_\pi(\varphi) - \mathrm{Cov}_\pi(\varphi,\psi)^2 / \mathrm{Var}_\pi(\psi)$. -/
theorem variance_sub_optimal_controlVariate_eq {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {φ ψ : E → ℝ}
    (hφ : MemLp φ 2 π) (hψ : MemLp ψ 2 π) (hvar_pos : 0 < variance ψ π) :
    variance (fun x ↦ φ x - (cov[φ, ψ; π] / variance ψ π) * ψ x) π =
      variance φ π - (cov[φ, ψ; π]) ^ 2 / variance ψ π := by
  have h := (variance_sub_mul_controlVariate_min hφ hψ hvar_pos
    (cov[φ, ψ; π] / variance ψ π)).1
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h
  exact h

/-- **Overdamped Langevin generator control variates**: subtracting $\mathcal{L}_0\Phi$ preserves
the canonical position expectation $\mathbb{E}_\nu[\varphi - \mathcal{L}_0\Phi] =
\mathbb{E}_\nu[\varphi]$. -/
theorem overdamped_controlVariate_unbiased {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_int : Integrable (canonicalPositionDensity β V) volume)
    {φ Φ : (Fin d → ℝ) → ℝ} (hφ_int : Integrable φ (canonicalPositionMeasure β V volume))
    (hΦ : ContDiff ℝ 2 Φ)
    (h1 : ∀ i, Integrable (fun q ↦ coordPartial i Φ q) (canonicalPositionMeasure β V volume))
    (h2 : ∀ i, Integrable (fun q ↦ coordPartial i V q * coordPartial i Φ q)
      (canonicalPositionMeasure β V volume))
    (h3 : ∀ i, Integrable (fun q ↦ coordPartial i (coordPartial i Φ) q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, (φ q - overdampedGenerator β V Φ q) ∂(canonicalPositionMeasure β V volume) =
      ∫ q, φ q ∂(canonicalPositionMeasure β V volume) := by
  have hL_int : Integrable (overdampedGenerator β V Φ) (canonicalPositionMeasure β V volume) := by
    have heq : overdampedGenerator β V Φ = fun q ↦
        -∑ i : Fin d, coordPartial i V q * coordPartial i Φ q +
          β⁻¹ * ∑ i : Fin d, coordPartial i (coordPartial i Φ) q := by
      ext q; rw [overdampedGenerator_apply]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h2 i).neg.add
      ((integrable_finsetSum Finset.univ fun i _ ↦ h3 i).const_mul β⁻¹)
  have hpos_int (i : Fin d) : Integrable (posGibbsAdjoint β V i (coordPartial i Φ))
      (canonicalPositionMeasure β V volume) := by
    have heq : posGibbsAdjoint β V i (coordPartial i Φ) = fun q ↦
        -coordPartial i (coordPartial i Φ) q + β * (coordPartial i V q * coordPartial i Φ q) := by
      ext q; rw [posGibbsAdjoint_apply]; ring
    rw [heq]; exact (h3 i).neg.add ((h2 i).const_mul β)
  have hVd : Differentiable ℝ V := hV.differentiable two_ne_zero
  exact controlVariate_unbiased hφ_int hL_int
    (integral_overdampedGenerator_eq_zero hβ.ne' hVd hΦ hV_int h1 hpos_int)

/-- **Underdamped Langevin generator control variates**: subtracting $\mathcal{L}_0\Phi$ preserves
the canonical phase-space expectation $\mathbb{E}_\mu[\varphi - \mathcal{L}_0\Phi] =
\mathbb{E}_\mu[\varphi]$. -/
theorem underdamped_controlVariate_unbiased {d : ℕ} {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    {φ Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ_int : Integrable φ (canonicalPhaseMeasure β m V volume))
    (hΦ : ContDiff ℝ 2 Φ)
    (h_p_Φ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * Φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_dV_Φ : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * Φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pdV_Φ : ∀ i : Fin d, Integrable
      (fun x ↦ (x.2 i / m i) * coordPartial i V x.1 * Φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pQ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * phasePartialQ i Φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_pP : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * phasePartialP i Φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_dP : ∀ i : Fin d, Integrable (fun x ↦ phasePartialP i Φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_mom : ∀ i : Fin d, Integrable
      (fun x ↦ phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i Φ y.1 y.2) x.1 x.2)
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, (φ x - underdampedGenerator β γ m V Φ x) ∂(canonicalPhaseMeasure β m V volume) =
      ∫ x, φ x ∂(canonicalPhaseMeasure β m V volume) := by
  let μ := canonicalPhaseMeasure β m V volume
  have hham_int : Integrable (hamiltonianGenerator m V Φ) μ := by
    have heq : hamiltonianGenerator m V Φ = fun x ↦
        (∑ i : Fin d, (x.2 i / m i) * phasePartialQ i Φ x.1 x.2) -
          ∑ i : Fin d, coordPartial i V x.1 * phasePartialP i Φ x.1 x.2 := by
      ext ⟨q, p⟩; rw [hamiltonianGenerator_apply]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_pQ i).sub
      (integrable_finsetSum Finset.univ fun i _ ↦ h_pP i)
  have hou_int : Integrable (ouMomentumGenerator β m Φ) μ := by
    have heq : ouMomentumGenerator β m Φ = fun x ↦ -β⁻¹ * ∑ i : Fin d,
        phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i Φ y.1 y.2) x.1 x.2 :=
      funext fun ⟨q, p⟩ ↦ ouMomentumGenerator_eq_neg_weighted_adjoint hβ.ne' m Φ q p
    rw [heq]; exact (integrable_finsetSum Finset.univ fun i _ ↦ h_mom i).const_mul (-β⁻¹)
  have hL_int : Integrable (underdampedGenerator β γ m V Φ) μ := by
    have heq : underdampedGenerator β γ m V Φ =
        fun x ↦ hamiltonianGenerator m V Φ x + γ * ouMomentumGenerator β m Φ x := by
      ext ⟨q, p⟩; rw [underdampedGenerator_apply]
    rw [heq]
    exact hham_int.add (hou_int.const_mul γ)
  exact controlVariate_unbiased hφ_int hL_int
    (integral_underdampedGenerator_eq_zero hβ γ hm hV hZ_int hΦ h_p_Φ h_dV_Φ h_pdV_Φ
      h_pQ h_pP h_dP h_mom)

/-! ### 3. Preconditioning -/

/-- Preconditioned overdamped Langevin generator
$\mathcal{L}_D \varphi = -(\nabla V)^\top D \nabla\varphi + \beta^{-1}\nabla\cdot(D\nabla\varphi)$
for a constant diffusion matrix $D \in \mathbb{R}^{d\times d}$. -/
noncomputable def preconditionedOverdampedGen {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial j V q * coordPartial i φ q +
    β⁻¹ * ∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial i (coordPartial j φ) q

/-- Function-level definitional equation for `preconditionedOverdampedGen`. -/
theorem preconditionedOverdampedGen_def {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) :
    preconditionedOverdampedGen β V D φ = fun q ↦
      -∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial j V q * coordPartial i φ q +
        β⁻¹ * ∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial i (coordPartial j φ) q := by
  rfl

/-- Pointwise evaluation of `preconditionedOverdampedGen`. -/
@[simp, grind =]
theorem preconditionedOverdampedGen_apply {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    preconditionedOverdampedGen β V D φ q =
      -∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial j V q * coordPartial i φ q +
        β⁻¹ * ∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial i (coordPartial j φ) q := by
  rfl

/-- Weighted $L^2(\nu)$-adjoint factorization for symmetric diffusion matrices $D = D^\top$:
$\mathcal{L}_D \varphi = -\beta^{-1}\sum_{i,j} D_{ij}\,\partial_{q_i}^\star\partial_{q_j}\varphi$.
-/
theorem preconditionedOverdampedGen_eq_weighted_adjoint {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (V : (Fin d → ℝ) → ℝ) {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    (φ : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    preconditionedOverdampedGen β V D φ q =
      -β⁻¹ * ∑ i : Fin d, ∑ j : Fin d, D i j * posGibbsAdjoint β V i (coordPartial j φ) q := by
  rw [preconditionedOverdampedGen_apply]
  have hdrift : ∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial j V q * coordPartial i φ q =
      ∑ i : Fin d, ∑ j : Fin d, D i j * coordPartial i V q * coordPartial j φ q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : D j i = D i j := hD.apply i j
    rw [hji]
  rw [hdrift]
  have hpos (i j : Fin d) :
      D i j * posGibbsAdjoint β V i (coordPartial j φ) q =
        -(D i j * coordPartial i (coordPartial j φ) q) +
          β * (D i j * coordPartial i V q * coordPartial j φ q) := by
    rw [posGibbsAdjoint_apply]; ring
  simp_rw [hpos, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  field_simp [hβ]
  ring

/-- **Preconditioned Dirichlet-form identity** on $L^2(\nu)$ for symmetric $D$:
$\int (\mathcal{L}_D f)\,g\,\mathrm{d}\nu =
-\beta^{-1}\sum_{i,j} D_{ij} \int (\partial_{q_i} g)(\partial_{q_j} f)\,\mathrm{d}\nu$. -/
theorem integral_preconditionedOverdampedGen_mul_eq {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {V f g : (Fin d → ℝ) → ℝ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    (hV : Differentiable ℝ V) (hf : ContDiff ℝ 2 f) (hg : Differentiable ℝ g)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdf_g : ∀ j : Fin d, Integrable (fun q ↦ coordPartial j f q * g q)
      (canonicalPositionMeasure β V volume))
    (hdf_dg : ∀ i j : Fin d, Integrable (fun q ↦ coordPartial j f q * coordPartial i g q)
      (canonicalPositionMeasure β V volume))
    (hpos_int : ∀ i j : Fin d,
      Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial j f) q * g q)
        (canonicalPositionMeasure β V volume)) :
    ∫ q, preconditionedOverdampedGen β V D f q * g q ∂(canonicalPositionMeasure β V volume) =
      -β⁻¹ * ∑ i : Fin d, ∑ j : Fin d, D i j *
        ∫ q, coordPartial i g q * coordPartial j f q ∂(canonicalPositionMeasure β V volume) := by
  have hprod_eq : (fun q ↦ preconditionedOverdampedGen β V D f q * g q) =
      fun q ↦ ∑ i : Fin d, ∑ j : Fin d,
        (-β⁻¹ * D i j) * (posGibbsAdjoint β V i (coordPartial j f) q * g q) := by
    ext q
    rw [preconditionedOverdampedGen_eq_weighted_adjoint hβ V hD f q, mul_assoc,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hprod_eq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hpos_int i j).const_mul _]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hpos_int i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_assoc]
  congr 1
  have hibp := integral_coordPartial_mul_canonicalPositionMeasure β i hV hg
    (differentiable_coordPartial_of_contDiff_vr j hf) hZ_int
    ((hdf_g j).congr (.of_forall fun q ↦ mul_comm _ _))
    ((hdf_dg i j).congr (.of_forall fun q ↦ mul_comm _ _))
    ((hpos_int i j).congr (.of_forall fun q ↦ mul_comm _ _))
  rw [show (fun q ↦ posGibbsAdjoint β V i (coordPartial j f) q * g q) =
      fun q ↦ g q * posGibbsAdjoint β V i (coordPartial j f) q from
      funext fun q ↦ mul_comm _ _, ← hibp]

/-- **Invariance of the Boltzmann–Gibbs measure under preconditioning**: for any symmetric
matrix $D$, $\int \mathcal{L}_D \varphi\,\mathrm{d}\nu = 0$. -/
theorem integral_preconditionedOverdampedGen_eq_zero {d : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {V φ : (Fin d → ℝ) → ℝ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    (hV : Differentiable ℝ V) (hφ : ContDiff ℝ 2 φ)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdφ : ∀ j : Fin d, Integrable (coordPartial j φ) (canonicalPositionMeasure β V volume))
    (hpos : ∀ i j : Fin d, Integrable (posGibbsAdjoint β V i (coordPartial j φ))
      (canonicalPositionMeasure β V volume)) :
    ∫ q, preconditionedOverdampedGen β V D φ q ∂(canonicalPositionMeasure β V volume) = 0 := by
  have h1 := integral_preconditionedOverdampedGen_mul_eq hβ hD hV hφ
    (differentiable_const (1 : ℝ)) hZ_int
    (fun j ↦ (hdφ j).congr (.of_forall fun q ↦ (mul_one _).symm))
    (fun _ _ ↦ (integrable_zero (Fin d → ℝ) ℝ (canonicalPositionMeasure β V volume)).congr
      (.of_forall fun q ↦ by simp))
    (fun i j ↦ (hpos i j).congr (.of_forall fun q ↦ (mul_one _).symm))
  simpa only [mul_one, coordPartial_const, zero_mul, mul_zero, integral_zero,
    Finset.sum_const_zero] using h1

/-- **Preconditioned Dirichlet form and coercive lower bound**: for symmetric $D$ with
$D - \lambda_{\min} I_d \succeq 0$ and $\beta > 0$,
$\int \varphi(-\mathcal{L}_D\varphi)\,\mathrm{d}\nu =
\beta^{-1}\int (\nabla\varphi)^\top D (\nabla\varphi)\,\mathrm{d}\nu \ge
\lambda_{\min}\beta^{-1}\int |\nabla\varphi|^2\,\mathrm{d}\nu$. -/
theorem integral_preconditionedOverdampedGen_dirichlet_ge {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {V φ : (Fin d → ℝ) → ℝ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm)
    {lamMin : ℝ} (hcoer : (D - lamMin • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hV : Differentiable ℝ V) (hφ : ContDiff ℝ 2 φ)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdφ_φ : ∀ j : Fin d, Integrable (fun q ↦ coordPartial j φ q * φ q)
      (canonicalPositionMeasure β V volume))
    (hdφ_dφ : ∀ i j : Fin d, Integrable (fun q ↦ coordPartial j φ q * coordPartial i φ q)
      (canonicalPositionMeasure β V volume))
    (hpos : ∀ i j : Fin d,
      Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial j φ) q * φ q)
        (canonicalPositionMeasure β V volume)) :
    ∫ q, φ q * (-preconditionedOverdampedGen β V D φ q)
        ∂(canonicalPositionMeasure β V volume) =
      β⁻¹ * ∫ q, (∑ i : Fin d, ∑ j : Fin d,
        D i j * coordPartial i φ q * coordPartial j φ q)
        ∂(canonicalPositionMeasure β V volume) ∧
    lamMin * β⁻¹ * ∫ q, (∑ i : Fin d, (coordPartial i φ q) ^ 2)
        ∂(canonicalPositionMeasure β V volume) ≤
      ∫ q, φ q * (-preconditionedOverdampedGen β V D φ q)
        ∂(canonicalPositionMeasure β V volume) := by
  let ν := canonicalPositionMeasure β V volume
  have hibp := integral_preconditionedOverdampedGen_mul_eq hβ.ne' hD hV hφ
    (hφ.differentiable (by norm_num)) hZ_int hdφ_φ hdφ_dφ hpos
  have hterm_int (i j : Fin d) :
      Integrable (fun q ↦ D i j * coordPartial i φ q * coordPartial j φ q) ν := by
    have hcomm : (fun q ↦ D i j * coordPartial i φ q * coordPartial j φ q) =
        fun q ↦ D i j * (coordPartial j φ q * coordPartial i φ q) := funext fun q ↦ by ring
    rw [hcomm]; exact (hdφ_dφ i j).const_mul (D i j)
  have hquad_int : Integrable (fun q ↦ ∑ i : Fin d, ∑ j : Fin d,
      D i j * coordPartial i φ q * coordPartial j φ q) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  have hnorm_int : Integrable (fun q ↦ ∑ i : Fin d, (coordPartial i φ q) ^ 2) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦ by simpa only [sq] using hdφ_dφ i i
  have hdir : ∫ q, φ q * (-preconditionedOverdampedGen β V D φ q) ∂ν =
      β⁻¹ * ∫ q, (∑ i : Fin d, ∑ j : Fin d,
        D i j * coordPartial i φ q * coordPartial j φ q) ∂ν := by
    have hneg : (fun q ↦ φ q * (-preconditionedOverdampedGen β V D φ q)) =
        fun q ↦ -(preconditionedOverdampedGen β V D φ q * φ q) := funext fun q ↦ by ring
    rw [hneg, integral_neg, hibp, neg_mul, neg_neg]
    congr 1
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (fun q ↦ D i j * coordPartial i φ q * coordPartial j φ q) =
        fun q ↦ D i j * (coordPartial i φ q * coordPartial j φ q) := funext fun q ↦ mul_assoc _ _ _
    rw [hmul, integral_const_mul]
  refine ⟨hdir, ?_⟩
  rw [hdir]
  have hlhs : lamMin * β⁻¹ * ∫ q, (∑ i : Fin d, (coordPartial i φ q) ^ 2) ∂ν =
      β⁻¹ * ∫ q, lamMin * (∑ i : Fin d, (coordPartial i φ q) ^ 2) ∂ν := by
    rw [integral_const_mul]; ring
  change lamMin * β⁻¹ * ∫ q, (∑ i : Fin d, (coordPartial i φ q) ^ 2) ∂ν ≤ _
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left (integral_mono (hnorm_int.const_mul lamMin) hquad_int fun q ↦ ?_)
    (inv_nonneg.mpr hβ.le)
  let g : Fin d → ℝ := fun i ↦ coordPartial i φ q
  have hpsd := hcoer.dotProduct_mulVec_nonneg g
  have hstar : star g = g := rfl
  rw [hstar] at hpsd
  have hexpand : g ⬝ᵥ ((D - lamMin • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ g) =
      (∑ i : Fin d, ∑ j : Fin d, D i j * g i * g j) -
        lamMin * ∑ i : Fin d, (g i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub_j : (∑ j : Fin d, (D i j - lamMin * if i = j then 1 else 0) * g j) =
        (∑ j : Fin d, D i j * g j) - lamMin * g i := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsub_j]
    have hmul_i : g i * (∑ j : Fin d, D i j * g j) = ∑ j : Fin d, D i j * g i * g j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [mul_sub, hmul_i]
    ring
  dsimp only [g] at hexpand ⊢
  linarith [hpsd, hexpand]

/-! ### 4. Importance Sampling and Effective Sample Size -/

/-- **Importance sampling integrability equivalence** on `canonicalPositionMeasure`: an observable
$\varphi$ is integrable under the target Boltzmann–Gibbs measure $\nu$ (potential $V$) if and only
if the reweighted observable $\varphi e^{\beta U}$ is integrable under the biased measure
$\tilde{\nu}$ (potential $V + U$). -/
theorem integrable_canonicalPosition_iff_importanceSampling {d : ℕ} (β : ℝ)
    {V U : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    (href : refPos ≠ 0)
    (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (hVU_int : Integrable (canonicalPositionDensity β (V + U)) refPos)
    (hV_meas : Measurable V) (hU_meas : Measurable U) {φ : (Fin d → ℝ) → ℝ} :
    Integrable φ (canonicalPositionMeasure β V refPos) ↔
      Integrable (fun q ↦ φ q * Real.exp (β * U q))
        (canonicalPositionMeasure β (V + U) refPos) := by
  have hZV_pos : 0 < positionPartitionFn β V refPos := positionPartitionFn_pos β href hV_int
  have hZVU_pos : 0 < positionPartitionFn β (V + U) refPos :=
    positionPartitionFn_pos β href hVU_int
  let cV : ℝ := (positionPartitionFn β V refPos)⁻¹
  let cVU : ℝ := (positionPartitionFn β (V + U) refPos)⁻¹
  have hcV_pos : 0 < cV := inv_pos.mpr hZV_pos
  have hcVU_pos : 0 < cVU := inv_pos.mpr hZVU_pos
  have hcV_m : Measurable fun q ↦ ENNReal.ofReal (cV * canonicalPositionDensity β V q) :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul hV_meas))).ennreal_ofReal
  have hcVU_m : Measurable fun q ↦
      ENNReal.ofReal (cVU * canonicalPositionDensity β (V + U) q) :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hV_meas.add hU_meas)))).ennreal_ofReal
  have hlt : ∀ᵐ q ∂refPos, ENNReal.ofReal (cV * canonicalPositionDensity β V q) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hlt2 : ∀ᵐ q ∂refPos, ENNReal.ofReal (cVU * canonicalPositionDensity β (V + U) q) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hL_eq : (fun q ↦ φ q * (ENNReal.ofReal (cV * canonicalPositionDensity β V q)).toReal) =
      fun q ↦ cV * (φ q * canonicalPositionDensity β V q) := by
    ext q
    have hnn : 0 ≤ cV * canonicalPositionDensity β V q :=
      mul_nonneg hcV_pos.le (canonicalPositionDensity_pos β V q).le
    rw [ENNReal.toReal_ofReal hnn]; ring
  have hR_eq : (fun q ↦
        φ q * Real.exp (β * U q) *
          (ENNReal.ofReal (cVU * canonicalPositionDensity β (V + U) q)).toReal) =
      fun q ↦ cVU * (φ q * canonicalPositionDensity β V q) := by
    ext q
    have hnn : 0 ≤ cVU * canonicalPositionDensity β (V + U) q :=
      mul_nonneg hcVU_pos.le (canonicalPositionDensity_pos β (V + U) q).le
    rw [ENNReal.toReal_ofReal hnn, canonicalPositionDensity_apply,
      canonicalPositionDensity_apply, Pi.add_apply]
    have hexp : Real.exp (-β * (V q + U q)) * Real.exp (β * U q) = Real.exp (-β * V q) := by
      rw [← Real.exp_add]; congr 1; ring
    calc φ q * Real.exp (β * U q) * (cVU * Real.exp (-β * (V q + U q)))
        = cVU * (φ q * (Real.exp (-β * (V q + U q)) * Real.exp (β * U q))) := by ring
      _ = cVU * (φ q * Real.exp (-β * V q)) := by rw [hexp]
  rw [canonicalPositionMeasure_def, canonicalPositionMeasure_def,
    integrable_withDensity_iff hcV_m hlt, integrable_withDensity_iff hcVU_m hlt2,
    hL_eq, hR_eq, integrable_const_mul_iff hcV_pos.ne'.isUnit,
    integrable_const_mul_iff hcVU_pos.ne'.isUnit]

/-- **Importance sampling reweighting** on `canonicalPositionMeasure`: for any $\nu$-integrable
observable $\varphi$, the reweighted observable $\varphi e^{\beta U}$ is $\tilde{\nu}$-integrable
under the biased potential $V + U$, and its expectation recovers $\int \varphi\,\mathrm{d}\nu$ up
to the partition-function ratio $Z_{V+U} / Z_V$. -/
theorem integral_canonicalPosition_eq_importanceSampling {d : ℕ} (β : ℝ)
    {V U : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    (href : refPos ≠ 0)
    (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (hVU_int : Integrable (canonicalPositionDensity β (V + U)) refPos)
    (hV_meas : Measurable V) (hU_meas : Measurable U) {φ : (Fin d → ℝ) → ℝ}
    (hφ_int : Integrable φ (canonicalPositionMeasure β V refPos)) :
    Integrable (fun q ↦ φ q * Real.exp (β * U q)) (canonicalPositionMeasure β (V + U) refPos) ∧
      ∫ q, φ q ∂(canonicalPositionMeasure β V refPos) =
        (positionPartitionFn β (V + U) refPos / positionPartitionFn β V refPos) *
          ∫ q, φ q * Real.exp (β * U q) ∂(canonicalPositionMeasure β (V + U) refPos) := by
  refine ⟨(integrable_canonicalPosition_iff_importanceSampling β href hV_int hVU_int
      hV_meas hU_meas).mp hφ_int, ?_⟩
  have hZV_pos : 0 < positionPartitionFn β V refPos := positionPartitionFn_pos β href hV_int
  have hZVU_pos : 0 < positionPartitionFn β (V + U) refPos :=
    positionPartitionFn_pos β href hVU_int
  let cV : ℝ := (positionPartitionFn β V refPos)⁻¹
  let cVU : ℝ := (positionPartitionFn β (V + U) refPos)⁻¹
  have hcV_m : Measurable fun q ↦ ENNReal.ofReal (cV * canonicalPositionDensity β V q) :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul hV_meas))).ennreal_ofReal
  have hcVU_m : Measurable fun q ↦
      ENNReal.ofReal (cVU * canonicalPositionDensity β (V + U) q) :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hV_meas.add hU_meas)))).ennreal_ofReal
  have hlt : ∀ᵐ q ∂refPos, ENNReal.ofReal (cV * canonicalPositionDensity β V q) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hlt2 : ∀ᵐ q ∂refPos, ENNReal.ofReal (cVU * canonicalPositionDensity β (V + U) q) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hLHS : ∫ q, φ q ∂(canonicalPositionMeasure β V refPos) =
      cV * ∫ q, φ q * canonicalPositionDensity β V q ∂refPos := by
    rw [canonicalPositionMeasure_def, integral_withDensity_eq_integral_toReal_smul hcV_m hlt,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ cV * canonicalPositionDensity β V q :=
      mul_nonneg (inv_nonneg.mpr hZV_pos.le) (canonicalPositionDensity_pos β V q).le
    dsimp only; rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]; ring
  have hRHS : ∫ q, φ q * Real.exp (β * U q) ∂(canonicalPositionMeasure β (V + U) refPos) =
      cVU * ∫ q, φ q * canonicalPositionDensity β V q ∂refPos := by
    rw [canonicalPositionMeasure_def, integral_withDensity_eq_integral_toReal_smul hcVU_m hlt2,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ cVU * canonicalPositionDensity β (V + U) q :=
      mul_nonneg (inv_nonneg.mpr hZVU_pos.le) (canonicalPositionDensity_pos β (V + U) q).le
    dsimp only
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, canonicalPositionDensity_apply,
      canonicalPositionDensity_apply, Pi.add_apply]
    have hexp : Real.exp (-β * (V q + U q)) * Real.exp (β * U q) = Real.exp (-β * V q) := by
      rw [← Real.exp_add]; congr 1; ring
    calc cVU * Real.exp (-β * (V q + U q)) * (φ q * Real.exp (β * U q))
        = cVU * (φ q * (Real.exp (-β * (V q + U q)) * Real.exp (β * U q))) := by ring
      _ = cVU * (φ q * Real.exp (-β * V q)) := by rw [hexp]
  rw [hLHS, hRHS]
  dsimp only [cV, cVU]
  field_simp [hZV_pos.ne', hZVU_pos.ne']

/-- **Self-normalized importance sampling ratio** on `canonicalPositionMeasure`: for any
$\nu$-integrable $\varphi$, $\varphi e^{\beta U}$ is $\tilde{\nu}$-integrable and
$\mathbb{E}_\nu[\varphi] = \mathbb{E}_{\tilde\nu}[\varphi e^{\beta U}] /
\mathbb{E}_{\tilde\nu}[e^{\beta U}]$ without unknown normalizing constants. -/
theorem integral_canonicalPosition_eq_selfNormalized_importanceSampling {d : ℕ} (β : ℝ)
    {V U : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)}
    (href : refPos ≠ 0)
    (hV_int : Integrable (canonicalPositionDensity β V) refPos)
    (hVU_int : Integrable (canonicalPositionDensity β (V + U)) refPos)
    (hV_meas : Measurable V) (hU_meas : Measurable U) {φ : (Fin d → ℝ) → ℝ}
    (hφ_int : Integrable φ (canonicalPositionMeasure β V refPos)) :
    Integrable (fun q ↦ φ q * Real.exp (β * U q)) (canonicalPositionMeasure β (V + U) refPos) ∧
      ∫ q, φ q ∂(canonicalPositionMeasure β V refPos) =
        (∫ q, φ q * Real.exp (β * U q) ∂(canonicalPositionMeasure β (V + U) refPos)) /
          ∫ q, Real.exp (β * U q) ∂(canonicalPositionMeasure β (V + U) refPos) := by
  have hZV_pos : 0 < positionPartitionFn β V refPos := positionPartitionFn_pos β href hV_int
  have hZVU_pos : 0 < positionPartitionFn β (V + U) refPos :=
    positionPartitionFn_pos β href hVU_int
  have : IsProbabilityMeasure (canonicalPositionMeasure β V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure β href hV_int
  have h1 := (integral_canonicalPosition_eq_importanceSampling β href hV_int hVU_int hV_meas hU_meas
    (φ := fun _ ↦ (1 : ℝ)) (integrable_const 1)).2
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h1
  have hden : ∫ q, Real.exp (β * U q) ∂(canonicalPositionMeasure β (V + U) refPos) =
      positionPartitionFn β V refPos / positionPartitionFn β (V + U) refPos := by
    field_simp [hZV_pos.ne', hZVU_pos.ne'] at h1 ⊢; linarith
  have h2 := integral_canonicalPosition_eq_importanceSampling β href hV_int hVU_int hV_meas hU_meas
    hφ_int
  refine ⟨h2.1, ?_⟩
  rw [h2.2, hden]
  field_simp [hZV_pos.ne', hZVU_pos.ne']

/-- **Kish's formula for normalized weights**: when $\sum_{j=1}^J w_j \ne 0$, the canonical
effective sample size `ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w)`
equals $(\sum_{j=1}^J w_j)^2 / \sum_{j=1}^J w_j^2$. -/
theorem effectiveSampleSize_normalizeWeights_eq {J : ℕ} {w : Fin J → ℝ}
    (hsum : ∑ j : Fin J, w j ≠ 0) :
    ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) =
      (∑ j : Fin J, w j) ^ 2 / ∑ j : Fin J, (w j) ^ 2 := by
  have hsq_ne : ∑ j : Fin J, (w j) ^ 2 ≠ 0 := by
    intro h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j)).mp h0
    apply hsum
    exact Finset.sum_eq_zero fun j hj ↦ sq_eq_zero_iff.mp (hall j hj)
  rw [ProbabilityTheory.effectiveSampleSize_apply]
  simp_rw [ProbabilityTheory.normalizeWeights_apply, div_pow, ← Finset.sum_div]
  field_simp [hsum, hsq_ne]

/-- **Effective sample size bounds**: for nonnegative weights $w_j \ge 0$ with at least one
strictly positive weight $w_{j_0} > 0$, the canonical effective sample size of the normalized
weights satisfies $1 \le \mathrm{ESS}(\tilde{w}) \le J$. -/
theorem effectiveSampleSize_bounds {J : ℕ} {w : Fin J → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) :
    1 ≤ ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) ∧
      ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) ≤ (J : ℝ) := by
  refine ⟨ProbabilityTheory.one_le_effectiveSampleSize_normalizeWeights hw_nn hw_pos, ?_⟩
  simpa only [Fintype.card_fin] using
    ProbabilityTheory.effectiveSampleSize_normalizeWeights_le_card hw_nn hw_pos

/-! ### 5. Symmetrization -/

/-- Symmetrized observable $\bar{\varphi}(x) = \int_G \varphi(\psi_g(x))\,\mu_G(\mathrm{d}g)$
averaging along a family of symmetry transformations `ψ g`. -/
noncomputable def symmetrizedObs {G E : Type*} [MeasurableSpace G] (ψ : G → E → E)
    (μ_G : Measure G) (φ : E → ℝ) (x : E) : ℝ :=
  ∫ g, φ (ψ g x) ∂μ_G

/-- Function-level definitional equation for `symmetrizedObs`. -/
theorem symmetrizedObs_def {G E : Type*} [MeasurableSpace G] (ψ : G → E → E) (μ_G : Measure G)
    (φ : E → ℝ) :
    symmetrizedObs ψ μ_G φ = fun x ↦ ∫ g, φ (ψ g x) ∂μ_G := by
  rfl

/-- Pointwise evaluation of `symmetrizedObs`. -/
@[simp, grind =]
theorem symmetrizedObs_apply {G E : Type*} [MeasurableSpace G] (ψ : G → E → E) (μ_G : Measure G)
    (φ : E → ℝ) (x : E) :
    symmetrizedObs ψ μ_G φ x = ∫ g, φ (ψ g x) ∂μ_G := by
  rfl

/-- **Unbiasedness of group symmetrization**: whenever every `ψ g` preserves `π` and `μ_G` is a
probability measure on `G`, $\mathbb{E}_\pi[\bar{\varphi}] = \mathbb{E}_\pi[\varphi]$. -/
theorem integral_symmetrizedObs_eq {G E : Type*} [MeasurableSpace G] [MeasurableSpace E]
    {μ_G : Measure G} [IsProbabilityMeasure μ_G] {π : Measure E} [SFinite π]
    {ψ : G → E → E} (hψ_inv : ∀ g, MeasurePreserving (ψ g) π π)
    {φ : E → ℝ} (hφ_meas : AEStronglyMeasurable φ π)
    (hφ_int : Integrable (fun p : G × E ↦ φ (ψ p.1 p.2)) (μ_G.prod π)) :
    ∫ x, symmetrizedObs ψ μ_G φ x ∂π = ∫ x, φ x ∂π := by
  rw [symmetrizedObs_def, ← integral_prod_symm _ hφ_int, integral_prod _ hφ_int]
  have hslice (g : G) : ∫ x, φ (ψ g x) ∂π = ∫ x, φ x ∂π := by
    have hm : AEStronglyMeasurable φ (π.map (ψ g)) := by
      rw [(hψ_inv g).map_eq]; exact hφ_meas
    rw [← integral_map (hψ_inv g).measurable.aemeasurable hm, (hψ_inv g).map_eq]
  simp_rw [hslice, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Jensen second-moment and variance contraction for symmetrization**:
$\mathbb{E}_\pi[\bar{\varphi}^2] \le \mathbb{E}_\pi[\int_G (\varphi\circ\psi_g)^2\,
\mathrm{d}\mu_G] = \mathbb{E}_\pi[\varphi^2]$ and
$\mathrm{Var}_\pi(\bar{\varphi}) \le \mathrm{Var}_\pi(\varphi)$. -/
theorem variance_symmetrizedObs_le {G E : Type*} [MeasurableSpace G] [MeasurableSpace E]
    {μ_G : Measure G} [IsProbabilityMeasure μ_G] {π : Measure E} [IsProbabilityMeasure π]
    {ψ : G → E → E} (hψ_inv : ∀ g, MeasurePreserving (ψ g) π π)
    {φ : E → ℝ}
    (hφ_prod1 : Integrable (fun p : G × E ↦ φ (ψ p.1 p.2)) (μ_G.prod π))
    (hφ_prod2 : Integrable (fun p : G × E ↦ φ (ψ p.1 p.2) ^ 2) (μ_G.prod π))
    (hφ_L2 : MemLp φ 2 π) :
    (∫ x, symmetrizedObs ψ μ_G φ x ^ 2 ∂π ≤
        ∫ x, (∫ g, φ (ψ g x) ^ 2 ∂μ_G) ∂π) ∧
      (∫ x, (∫ g, φ (ψ g x) ^ 2 ∂μ_G) ∂π = ∫ x, φ x ^ 2 ∂π) ∧
      variance (symmetrizedObs ψ μ_G φ) π ≤ variance φ π := by
  have hL2_eq : ∫ x, (∫ g, φ (ψ g x) ^ 2 ∂μ_G) ∂π = ∫ x, φ x ^ 2 ∂π := by
    rw [← integral_prod_symm _ hφ_prod2, integral_prod _ hφ_prod2]
    have hslice (g : G) : ∫ x, φ (ψ g x) ^ 2 ∂π = ∫ x, φ x ^ 2 ∂π := by
      have hm : AEStronglyMeasurable (fun y ↦ φ y ^ 2) (π.map (ψ g)) := by
        rw [(hψ_inv g).map_eq]; exact hφ_L2.aestronglyMeasurable.pow 2
      rw [← integral_map (hψ_inv g).measurable.aemeasurable hm, (hψ_inv g).map_eq]
    simp_rw [hslice, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hjensen_pt : ∀ᵐ x ∂π, symmetrizedObs ψ μ_G φ x ^ 2 ≤ ∫ g, φ (ψ g x) ^ 2 ∂μ_G := by
    filter_upwards [hφ_prod1.prod_left_ae, hφ_prod2.prod_left_ae] with x hx1 hx2
    rw [symmetrizedObs_apply]
    let m : ℝ := ∫ g, φ (ψ g x) ∂μ_G
    have h0 : 0 ≤ ∫ g, (φ (ψ g x) - m) ^ 2 ∂μ_G := integral_nonneg fun _ ↦ sq_nonneg _
    have hpt : (fun g ↦ (φ (ψ g x) - m) ^ 2) =
        fun g ↦ (φ (ψ g x) ^ 2 - 2 * m * φ (ψ g x)) + m ^ 2 := funext fun g ↦ by ring
    have hm1 : Integrable (fun g ↦ 2 * m * φ (ψ g x)) μ_G := hx1.const_mul (2 * m)
    have hm2 : Integrable (fun _ : G ↦ m ^ 2) μ_G := integrable_const _
    rw [hpt, integral_add (f := fun g ↦ φ (ψ g x) ^ 2 - 2 * m * φ (ψ g x))
        (g := fun _ ↦ m ^ 2) (hx2.sub hm1) hm2,
      integral_sub (f := fun g ↦ φ (ψ g x) ^ 2) (g := fun g ↦ 2 * m * φ (ψ g x)) hx2 hm1,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
    dsimp only [m] at h0
    nlinarith
  have hsym_meas : AEStronglyMeasurable (symmetrizedObs ψ μ_G φ) π := by
    rw [symmetrizedObs_def]
    exact hφ_prod1.integral_prod_right.aestronglyMeasurable
  have hrhs_int : Integrable (fun x ↦ ∫ g, φ (ψ g x) ^ 2 ∂μ_G) π := hφ_prod2.integral_prod_right
  have hsym_L2 : MemLp (symmetrizedObs ψ μ_G φ) 2 π := by
    rw [memLp_two_iff_integrable_sq hsym_meas]
    exact Integrable.mono' hrhs_int (hsym_meas.pow 2)
      (hjensen_pt.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hx)
  have hsq_le : ∫ x, symmetrizedObs ψ μ_G φ x ^ 2 ∂π ≤ ∫ x, (∫ g, φ (ψ g x) ^ 2 ∂μ_G) ∂π :=
    integral_mono_ae hsym_L2.integrable_sq hrhs_int hjensen_pt
  refine ⟨hsq_le, hL2_eq, ?_⟩
  rw [variance_eq_sub hsym_L2, variance_eq_sub hφ_L2,
    integral_symmetrizedObs_eq hψ_inv hφ_L2.aestronglyMeasurable hφ_prod1]
  dsimp only [Pi.pow_apply]
  linarith [hsq_le, hL2_eq]

/-- Momentum-reversal symmetrized observable $\bar{\varphi}(q, p) =
\frac{1}{2}(\varphi(q, p) + \varphi(q, -p))$ on phase space. -/
noncomputable def momentumSymmetrizedObs {d : ℕ}
    (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (φ x + φ (momentumReversal x)) / 2

/-- Function-level definitional equation for `momentumSymmetrizedObs`. -/
theorem momentumSymmetrizedObs_def {d : ℕ} (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) :
    momentumSymmetrizedObs φ = fun x ↦ (φ x + φ (momentumReversal x)) / 2 := by
  rfl

/-- Pointwise evaluation of `momentumSymmetrizedObs`. -/
@[simp, grind =]
theorem momentumSymmetrizedObs_apply {d : ℕ} (φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    momentumSymmetrizedObs φ x = (φ x + φ (momentumReversal x)) / 2 := by
  rfl

/-- **Momentum-reversal symmetrization on `canonicalPhaseMeasure`**: averaging $\varphi(q, p)$
with its momentum-reversed partner $\varphi(q, -p)$ is realized as `symmetrizedObs` over
`Bool`, preserves the canonical phase-space expectation, and contracts variance:
$\mathrm{Var}_\mu(\bar{\varphi}) \le \mathrm{Var}_\mu(\varphi)$. -/
theorem variance_momentumSymmetrizedObs_le {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    {φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hφ_L2 : MemLp φ 2 (canonicalPhaseMeasure β m V volume)) :
    (momentumSymmetrizedObs φ =
      symmetrizedObs (fun b x ↦ if b then momentumReversal x else x)
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) φ) ∧
      ∫ x, momentumSymmetrizedObs φ x ∂(canonicalPhaseMeasure β m V volume) =
        ∫ x, φ x ∂(canonicalPhaseMeasure β m V volume) ∧
      variance (momentumSymmetrizedObs φ) (canonicalPhaseMeasure β m V volume) ≤
        variance φ (canonicalPhaseMeasure β m V volume) := by
  let μ := canonicalPhaseMeasure β m V volume
  have : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (canonicalPositionMeasure β V volume) :=
      isProbabilityMeasure_canonicalPositionMeasure β (volume_ne_zero_fin_vr d) hZ_int
    dsimp only [μ]
    rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm
      (volume_ne_zero_fin_vr d) hZ_int]
    infer_instance
  let μ_B : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  let ψ : Bool → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun b x ↦ if b then momentumReversal x else x
  have hsym_eq : momentumSymmetrizedObs φ = symmetrizedObs ψ μ_B φ := by
    ext x
    rw [momentumSymmetrizedObs_apply, symmetrizedObs_apply]
    dsimp only [μ_B]
    have hint_f : Integrable (fun b : Bool ↦ φ (ψ b x)) (Measure.dirac false) :=
      integrable_dirac (by simp)
    have hint_t : Integrable (fun b : Bool ↦ φ (ψ b x)) (Measure.dirac true) :=
      integrable_dirac (by simp)
    rw [integral_smul_measure, integral_add_measure hint_f hint_t,
      integral_dirac _ false, integral_dirac _ true]
    have htoReal : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [htoReal, smul_eq_mul]
    simp only [ψ, Bool.false_eq_true, ↓reduceIte]
    ring
  have hmp_rev : MeasurePreserving momentumReversal μ μ :=
    measurePreserving_momentumReversal_canonicalPhaseMeasure hβ hm hZ_int
  have hφ_int : Integrable φ μ := hφ_L2.integrable one_le_two
  have hφ_rev_L2 : MemLp (fun x ↦ φ (momentumReversal x)) 2 μ := by
    have hsm : AEStronglyMeasurable φ (μ.map momentumReversal) := by
      rw [hmp_rev.map_eq]; exact hφ_L2.aestronglyMeasurable
    exact (memLp_map_measure_iff hsm hmp_rev.measurable.aemeasurable).mp
      (by rw [hmp_rev.map_eq]; exact hφ_L2)
  have hφ_rev_int : Integrable (fun x ↦ φ (momentumReversal x)) μ :=
    hφ_rev_L2.integrable one_le_two
  have hrev_mean : ∫ x, φ (momentumReversal x) ∂μ = ∫ x, φ x ∂μ := by
    have hm : AEStronglyMeasurable φ (μ.map momentumReversal) := by
      rw [hmp_rev.map_eq]; exact hφ_L2.aestronglyMeasurable
    rw [← integral_map hmp_rev.measurable.aemeasurable hm, hmp_rev.map_eq]
  have hmean_eq : ∫ x, momentumSymmetrizedObs φ x ∂μ = ∫ x, φ x ∂μ := by
    rw [momentumSymmetrizedObs_def]
    have hdiv : (fun x ↦ (φ x + φ (momentumReversal x)) / 2) =
        fun x ↦ (2 : ℝ)⁻¹ * (φ x + φ (momentumReversal x)) := funext fun x ↦ by ring
    rw [hdiv, integral_const_mul,
      integral_add (f := φ) (g := fun x ↦ φ (momentumReversal x)) hφ_int hφ_rev_int, hrev_mean]
    ring
  have hsym_L2 : MemLp (momentumSymmetrizedObs φ) 2 μ := by
    have heq : momentumSymmetrizedObs φ =
        fun x ↦ (2 : ℝ)⁻¹ * (φ x + φ (momentumReversal x)) := funext fun x ↦ by
      rw [momentumSymmetrizedObs_apply]; ring
    rw [heq]
    exact (hφ_L2.add hφ_rev_L2).const_mul (2 : ℝ)⁻¹
  have hrev_sq : ∫ x, φ (momentumReversal x) ^ 2 ∂μ = ∫ x, φ x ^ 2 ∂μ := by
    have hm : AEStronglyMeasurable (fun y ↦ φ y ^ 2) (μ.map momentumReversal) := by
      rw [hmp_rev.map_eq]; exact hφ_L2.aestronglyMeasurable.pow 2
    rw [← integral_map hmp_rev.measurable.aemeasurable hm, hmp_rev.map_eq]
  have hsq_le : ∫ x, momentumSymmetrizedObs φ x ^ 2 ∂μ ≤ ∫ x, φ x ^ 2 ∂μ := by
    have hpt (x : (Fin d → ℝ) × (Fin d → ℝ)) :
        momentumSymmetrizedObs φ x ^ 2 ≤ (2 : ℝ)⁻¹ * (φ x ^ 2 + φ (momentumReversal x) ^ 2) := by
      rw [momentumSymmetrizedObs_apply]
      nlinarith [sq_nonneg (φ x - φ (momentumReversal x))]
    have hrhs_int : Integrable (fun x ↦ (2 : ℝ)⁻¹ * (φ x ^ 2 + φ (momentumReversal x) ^ 2)) μ :=
      (hφ_L2.integrable_sq.add hφ_rev_L2.integrable_sq).const_mul (2 : ℝ)⁻¹
    have hle := integral_mono hsym_L2.integrable_sq hrhs_int hpt
    rw [integral_const_mul, integral_add (μ := μ)
        (f := fun x ↦ φ x ^ 2) (g := fun x ↦ φ (momentumReversal x) ^ 2)
        hφ_L2.integrable_sq hφ_rev_L2.integrable_sq, hrev_sq] at hle
    linarith
  refine ⟨hsym_eq, hmean_eq, ?_⟩
  rw [variance_eq_sub hsym_L2, variance_eq_sub hφ_L2, hmean_eq]
  dsimp only [Pi.pow_apply]
  linarith [hsq_le]

end VarianceReduction

end Papers.arxiv_2605_10507
