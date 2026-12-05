module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hyuk Ko, Andrus Giraldo, Deok-Sun Lee,
   "Watch your neighbors: Training statistically accurate chaotic systems with local phase space
   information", arXiv:2605.14405 (v1), https://arxiv.org/abs/2605.14405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Maximum Mean Discrepancy, Empirical Estimators, and Rational Quadratic Mixture Kernels

This module formalizes under standard Lean axioms the population Maximum Mean Discrepancy
($\mathrm{MMD}^2$), its empirical V-statistic, U-statistic, and mixed sample estimators, and
the rational quadratic and four-scale mixture kernels used to compare pushforward distributions
of evolved phase-space neighborhoods in `arXiv:2605.14405v1`.

## Main declarations

* `Papers.arxiv_2605_14405.populationMMDSq`: population squared Maximum Mean Discrepancy
  $\mathrm{MMD}^2(\kappa, \mu, \nu)$, together with symmetry, self-vanishing, and the Hilbert
  space mean-embedding identity $\mathrm{MMD}^2(\kappa, \mu, \nu) = \|\mathbb{E}_\mu[\Phi] -
  \mathbb{E}_\nu[\Phi]\|^2$ for feature maps $\kappa(x, y) = \langle \Phi(x), \Phi(y) \rangle$.
* `Papers.arxiv_2605_14405.empiricalMMDSqV`, `Papers.arxiv_2605_14405.empiricalMMDSqU`,
  `Papers.arxiv_2605_14405.empiricalMMDSq`: biased V-statistic, unbiased U-statistic, and
  mixed empirical $\widehat{\mathrm{MMD}^2}$ estimator, with nonnegativity of the V-statistic for
  positive-semidefinite kernels, exact algebraic decomposition relating `empiricalMMDSq` and
  `empiricalMMDSqU`, concrete negative-value witnesses for paired identical samples, and exact
  unbiasedness $\mathbb{E}[\widehat{\mathrm{MMD}^2}(u, v)] = \mathrm{MMD}^2(\kappa, \mu, \nu)$
  under independent product probability measures.
* `Papers.arxiv_2605_14405.rationalQuadraticKernel`,
  `Papers.arxiv_2605_14405.paperScaleMixtureSigmas`,
  `Papers.arxiv_2605_14405.paperMixtureRQKernel`: rational quadratic kernel
  $\kappa_\sigma(u, v) = \sigma^2 / (\sigma^2 + \|u - v\|^2)$ and the four-scale mixture kernel
  with $\boldsymbol{\sigma} = (0.2, 0.5, 0.9, 1.3)$.
* `Papers.arxiv_2605_14405.rationalQuadraticKernel_eq_integral_exp`,
  `Papers.arxiv_2605_14405.isStrictlyPosDef_rationalQuadraticKernel`,
  `Papers.arxiv_2605_14405.isStrictlyPosDef_paperMixtureRQKernel`: Laplace--Gaussian
  scale-mixture identity and strict positive definiteness on any real inner-product space.
* `Papers.arxiv_2605_14405.eq_of_populationMMDSq_rationalQuadraticKernel_eq_zero`,
  `Papers.arxiv_2605_14405.eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero`: characteristic
  kernel property $\mathrm{MMD}^2(\kappa, \mu, \nu) = 0 \iff \mu = \nu$ for finite Borel
  measures on any finite-dimensional real inner-product space (including
  `EuclideanSpace ℝ (Fin d)`).

## Source correspondence

* `neurips_2026.tex`:
  - Section 4, Eq. `\label{eqn: mmd}`, and Appendix D.2:
    `Papers.arxiv_2605_14405.empiricalMMDSq`,
    `Papers.arxiv_2605_14405.integral_empiricalMMDSq_eq_populationMMDSq`,
    `Papers.arxiv_2605_14405.rationalQuadraticKernel`,
    `Papers.arxiv_2605_14405.paperScaleMixtureSigmas`,
    `Papers.arxiv_2605_14405.paperMixtureRQKernel`,
    `Papers.arxiv_2605_14405.eq_of_populationMMDSq_rationalQuadraticKernel_eq_zero`,
    `Papers.arxiv_2605_14405.eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2605_14405

/-! ### 1. Population Maximum Mean Discrepancy -/

section PopulationMMD

/-- Population squared Maximum Mean Discrepancy $\mathrm{MMD}^2(\kappa, \mu, \nu)$ between two
measures $\mu, \nu$ with respect to a kernel $\kappa : X \to X \to \mathbb{R}$. -/
noncomputable def populationMMDSq {X : Type*} [MeasurableSpace X]
    (κ : X → X → ℝ) (μ ν : Measure X) : ℝ :=
  (∫ x, ∫ x', κ x x' ∂μ ∂μ) + (∫ y, ∫ y', κ y y' ∂ν ∂ν) - 2 * (∫ x, ∫ y, κ x y ∂ν ∂μ)

/-- Definitional unfolding of `Papers.arxiv_2605_14405.populationMMDSq`. -/
theorem populationMMDSq_def {X : Type*} [MeasurableSpace X]
    (κ : X → X → ℝ) (μ ν : Measure X) :
    populationMMDSq κ μ ν =
      (∫ x, ∫ x', κ x x' ∂μ ∂μ) + (∫ y, ∫ y', κ y y' ∂ν ∂ν) -
        2 * (∫ x, ∫ y, κ x y ∂ν ∂μ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_14405.populationMMDSq`. -/
@[grind =]
theorem populationMMDSq_apply {X : Type*} [MeasurableSpace X]
    (κ : X → X → ℝ) (μ ν : Measure X) :
    populationMMDSq κ μ ν =
      (∫ x, ∫ x', κ x x' ∂μ ∂μ) + (∫ y, ∫ y', κ y y' ∂ν ∂ν) -
        2 * (∫ x, ∫ y, κ x y ∂ν ∂μ) :=
  rfl

/-- The population squared MMD of a measure with itself vanishes identically. -/
@[simp]
theorem populationMMDSq_self {X : Type*} [MeasurableSpace X]
    (κ : X → X → ℝ) (μ : Measure X) :
    populationMMDSq κ μ μ = 0 := by
  rw [populationMMDSq_apply]
  ring

/-- Symmetry of `populationMMDSq` in its two measure arguments for a symmetric integrable kernel. -/
theorem populationMMDSq_comm {X : Type*} [MeasurableSpace X]
    {κ : X → X → ℝ} (hκ_symm : ∀ x y, κ x y = κ y x)
    {μ ν : Measure X} [SFinite μ] [SFinite ν]
    (hκ_int : Integrable (Function.uncurry κ) (μ.prod ν)) :
    populationMMDSq κ μ ν = populationMMDSq κ ν μ := by
  rw [populationMMDSq_apply, populationMMDSq_apply]
  have hswap : (∫ x, ∫ y, κ x y ∂ν ∂μ) = ∫ y, ∫ x, κ y x ∂μ ∂ν := by
    rw [integral_integral_swap hκ_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    exact hκ_symm x y
  rw [hswap]
  ring

/-- Symmetry of `populationMMDSq` in its two measure arguments for a bounded measurable symmetric
kernel on finite measure spaces. -/
theorem populationMMDSq_comm_of_bounded {X : Type*} [MeasurableSpace X]
    {κ : X → X → ℝ} (hκ_symm : ∀ x y, κ x y = κ y x)
    (hκ_meas : Measurable (Function.uncurry κ)) (hκ_bd : ∃ C : ℝ, ∀ x y, |κ x y| ≤ C)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    populationMMDSq κ μ ν = populationMMDSq κ ν μ := by
  obtain ⟨C, hC⟩ := hκ_bd
  have hint : Integrable (Function.uncurry κ) (μ.prod ν) :=
    (integrable_const C).mono' hκ_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Function.uncurry_apply_pair, Real.norm_eq_abs]; exact hC p.1 p.2)
  exact populationMMDSq_comm hκ_symm hint

private theorem integral_integral_inner_eq_inner_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ ν : Measure X} {Φ : X → H} (hμ : Integrable Φ μ) (hν : Integrable Φ ν) :
    (∫ x, ∫ y, ⟪Φ x, Φ y⟫_ℝ ∂ν ∂μ) = ⟪∫ x, Φ x ∂μ, ∫ y, Φ y ∂ν⟫_ℝ := by
  calc (∫ x, ∫ y, ⟪Φ x, Φ y⟫_ℝ ∂ν ∂μ)
      = ∫ x, ⟪Φ x, ∫ y, Φ y ∂ν⟫_ℝ ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ integral_inner hν (Φ x))
    _ = ∫ x, ⟪∫ y, Φ y ∂ν, Φ x⟫_ℝ ∂μ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])
    _ = ⟪∫ y, Φ y ∂ν, ∫ x, Φ x ∂μ⟫_ℝ := integral_inner hμ (∫ y, Φ y ∂ν)
    _ = ⟪∫ x, Φ x ∂μ, ∫ y, Φ y ∂ν⟫_ℝ := real_inner_comm _ _

/-- Representation of `populationMMDSq` as the squared Hilbert norm of the difference of Bochner
mean embeddings for any integrable feature map. -/
theorem populationMMDSq_eq_norm_sub_sq_of_integrable {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {κ : X → X → ℝ} {μ ν : Measure X} {Φ : X → H}
    (hμ : Integrable Φ μ) (hν : Integrable Φ ν)
    (hκ : ∀ x y, κ x y = ⟪Φ x, Φ y⟫_ℝ) :
    populationMMDSq κ μ ν = ‖(∫ x, Φ x ∂μ) - ∫ y, Φ y ∂ν‖ ^ 2 := by
  simp_rw [populationMMDSq_apply, hκ, integral_integral_inner_eq_inner_integral hμ hμ,
    integral_integral_inner_eq_inner_integral hν hν,
    integral_integral_inner_eq_inner_integral hμ hν,
    norm_sub_sq_real, real_inner_self_eq_norm_sq]
  ring

/-- Representation of `populationMMDSq` as the squared Hilbert norm of the difference of Bochner
mean embeddings for a bounded strongly measurable feature map into a real Hilbert space. -/
theorem populationMMDSq_eq_norm_sub_sq {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {κ : X → X → ℝ} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Φ : X → H} (hΦ_meas : StronglyMeasurable Φ) (hΦ_bd : ∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C)
    (hκ : ∀ x y, κ x y = ⟪Φ x, Φ y⟫_ℝ) :
    populationMMDSq κ μ ν = ‖(∫ x, Φ x ∂μ) - ∫ y, Φ y ∂ν‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hΦ_bd
  have hμ : Integrable Φ μ :=
    (integrable_const C).mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ hC)
  have hν : Integrable Φ ν :=
    (integrable_const C).mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ hC)
  exact populationMMDSq_eq_norm_sub_sq_of_integrable hμ hν hκ

/-- Nonnegativity of `populationMMDSq` when the kernel arises from a bounded strongly measurable
Hilbert-space feature map. -/
theorem populationMMDSq_nonneg_of_inner {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {κ : X → X → ℝ} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Φ : X → H} (hΦ_meas : StronglyMeasurable Φ) (hΦ_bd : ∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C)
    (hκ : ∀ x y, κ x y = ⟪Φ x, Φ y⟫_ℝ) :
    0 ≤ populationMMDSq κ μ ν := by
  rw [populationMMDSq_eq_norm_sub_sq hΦ_meas hΦ_bd hκ]
  exact sq_nonneg _

end PopulationMMD

/-! ### 2. Empirical Squared MMD Estimators and Unbiasedness -/

section EmpiricalMMD

/-- Biased V-statistic estimator of $\mathrm{MMD}^2$ from two $K$-tuples $u, v : \mathrm{Fin}\,K \to
X$. -/
noncomputable def empiricalMMDSqV {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) : ℝ :=
  (1 / (K : ℝ) ^ 2) *
    (∑ k, ∑ k', κ (u k) (u k') + ∑ k, ∑ k', κ (v k) (v k') - 2 * ∑ k, ∑ k', κ (u k) (v k'))

/-- Definitional unfolding of `Papers.arxiv_2605_14405.empiricalMMDSqV`. -/
theorem empiricalMMDSqV_def {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSqV κ u v =
      (1 / (K : ℝ) ^ 2) *
        (∑ k, ∑ k', κ (u k) (u k') + ∑ k, ∑ k', κ (v k) (v k') -
          2 * ∑ k, ∑ k', κ (u k) (v k')) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_14405.empiricalMMDSqV`. -/
@[grind =]
theorem empiricalMMDSqV_apply {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSqV κ u v =
      (1 / (K : ℝ) ^ 2) *
        (∑ k, ∑ k', κ (u k) (u k') + ∑ k, ∑ k', κ (v k) (v k') -
          2 * ∑ k, ∑ k', κ (u k) (v k')) :=
  rfl

/-- On paired identical samples $v = u$, the V-statistic estimator vanishes identically. -/
@[simp]
theorem empiricalMMDSqV_self {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u : Fin K → X) :
    empiricalMMDSqV κ u u = 0 := by
  rw [empiricalMMDSqV_apply]
  ring

/-- Symmetry of `empiricalMMDSqV` in its sample tuples for a symmetric kernel. -/
theorem empiricalMMDSqV_comm {X : Type*} {κ : X → X → ℝ} (hκ : ∀ x y, κ x y = κ y x)
    {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSqV κ u v = empiricalMMDSqV κ v u := by
  rw [empiricalMMDSqV_apply, empiricalMMDSqV_apply]
  have hcross : (∑ k, ∑ k', κ (u k) (v k')) = ∑ k, ∑ k', κ (v k) (u k') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ hκ (u k) (v k')
  rw [hcross]
  ring

/-- Nonnegativity of the empirical V-statistic estimator `empiricalMMDSqV` whenever the kernel
matrix `Matrix.of κ` is positive semidefinite. -/
theorem empiricalMMDSqV_nonneg {X : Type*} {κ : X → X → ℝ}
    (hκ : (Matrix.of κ).PosSemidef) {K : ℕ} (u v : Fin K → X) :
    0 ≤ empiricalMMDSqV κ u v := by
  rw [empiricalMMDSqV_apply]
  refine mul_nonneg (by positivity) ?_
  let w : Fin K ⊕ Fin K → X := Sum.elim u v
  let c : Fin K ⊕ Fin K → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hquad := (hκ.submatrix w).dotProduct_mulVec_nonneg c
  have hsymm : ∀ x y, κ x y = κ y x := fun x y ↦ by
    simpa using hκ.isHermitian.apply y x
  have hcross : (∑ k, ∑ k', κ (v k) (u k')) = ∑ k, ∑ k', κ (u k) (v k') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ hsymm (v k) (u k')
  have heq : star c ⬝ᵥ ((Matrix.of κ).submatrix w w *ᵥ c) =
      ∑ k, ∑ k', κ (u k) (u k') + ∑ k, ∑ k', κ (v k) (v k') -
        2 * ∑ k, ∑ k', κ (u k) (v k') := by
    simp only [dotProduct, mulVec, Matrix.submatrix_apply, Matrix.of_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum, Fintype.sum_sum_type, c, w, Sum.elim_inl, Sum.elim_inr,
      one_mul, mul_one, neg_mul, mul_neg]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hcross]
    ring
  exact heq ▸ hquad

/-- Unbiased U-statistic estimator of $\mathrm{MMD}^2$ from two $K$-tuples
$u, v : \mathrm{Fin}\,K \to X$. -/
noncomputable def empiricalMMDSqU {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) : ℝ :=
  (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
    (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k),
      (κ (u k) (u k') + κ (v k) (v k') - 2 * κ (u k) (v k')))

/-- Definitional unfolding of `Papers.arxiv_2605_14405.empiricalMMDSqU`. -/
theorem empiricalMMDSqU_def {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSqU κ u v =
      (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
        (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k),
          (κ (u k) (u k') + κ (v k) (v k') - 2 * κ (u k) (v k'))) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_14405.empiricalMMDSqU`. -/
@[grind =]
theorem empiricalMMDSqU_apply {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSqU κ u v =
      (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
        (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k),
          (κ (u k) (u k') + κ (v k) (v k') - 2 * κ (u k) (v k'))) :=
  rfl

/-- On paired identical samples $v = u$, the U-statistic estimator vanishes identically. -/
@[simp]
theorem empiricalMMDSqU_self {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u : Fin K → X) :
    empiricalMMDSqU κ u u = 0 := by
  rw [empiricalMMDSqU_apply]
  simp [two_mul]

/-- Symmetry of `empiricalMMDSqU` in its sample tuples for a symmetric kernel. -/
theorem empiricalMMDSqU_comm {X : Type*} {κ : X → X → ℝ} (hκ : ∀ x y, κ x y = κ y x)
    {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSqU κ u v = empiricalMMDSqU κ v u := by
  rw [empiricalMMDSqU_apply, empiricalMMDSqU_apply]
  congr 1
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hcross :
      (∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), κ (u k) (v k')) =
        ∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), κ (v k) (u k') := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact hκ (u k) (v k')
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [hcross]
  ring

/-- Empirical $\widehat{\mathrm{MMD}^2}$ estimator combining U-statistic within-sample terms and
the full $K \times K$ cross-sample mean. -/
noncomputable def empiricalMMDSq {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) : ℝ :=
  (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
    (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (u k) (u k') + κ (v k) (v k'))) -
    (2 / (K : ℝ) ^ 2) * (∑ k, ∑ k', κ (u k) (v k'))

/-- Definitional unfolding of `Papers.arxiv_2605_14405.empiricalMMDSq`. -/
theorem empiricalMMDSq_def {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSq κ u v =
      (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
        (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (u k) (u k') + κ (v k) (v k'))) -
        (2 / (K : ℝ) ^ 2) * (∑ k, ∑ k', κ (u k) (v k')) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_14405.empiricalMMDSq`. -/
@[simp, grind =]
theorem empiricalMMDSq_apply {X : Type*} (κ : X → X → ℝ) {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSq κ u v =
      (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
        (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (u k) (u k') + κ (v k) (v k'))) -
        (2 / (K : ℝ) ^ 2) * (∑ k, ∑ k', κ (u k) (v k')) :=
  rfl

/-- Symmetry of `empiricalMMDSq` in its two sample tuples for a symmetric kernel. -/
theorem empiricalMMDSq_comm {X : Type*} {κ : X → X → ℝ} (hκ : ∀ x y, κ x y = κ y x)
    {K : ℕ} (u v : Fin K → X) :
    empiricalMMDSq κ u v = empiricalMMDSq κ v u := by
  rw [empiricalMMDSq_apply, empiricalMMDSq_apply]
  have h1 : (∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (u k) (u k') + κ (v k) (v k'))) =
      ∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (v k) (v k') + κ (u k) (u k')) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ add_comm _ _
  have h2 : (∑ k : Fin K, ∑ k' : Fin K, κ (u k) (v k')) =
      ∑ k : Fin K, ∑ k' : Fin K, κ (v k) (u k') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ hκ (u k) (v k')
  rw [h1, h2]

private lemma sum_univ_eq_diag_add_offDiag {K : ℕ} (f : Fin K → Fin K → ℝ) :
    (∑ k : Fin K, ∑ k' : Fin K, f k k') =
      (∑ k : Fin K, f k k) + ∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), f k k' := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilter : Finset.univ.filter (· ≠ k) = Finset.univ.erase k := by
    ext k'
    simp [and_comm]
  rw [hfilter, Finset.add_sum_erase Finset.univ (f k) (Finset.mem_univ k)]

/-- Exact algebraic decomposition relating `empiricalMMDSq` to the U-statistic `empiricalMMDSqU`
for sample sizes $K \ge 2$. -/
theorem empiricalMMDSq_eq_empiricalMMDSqU_sub {X : Type*} (κ : X → X → ℝ)
    {K : ℕ} (hK : 2 ≤ K) (u v : Fin K → X) :
    empiricalMMDSq κ u v = empiricalMMDSqU κ u v +
      (2 / ((K : ℝ) ^ 2 * ((K : ℝ) - 1))) *
        (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k), κ (u k) (v k')) -
      (2 / (K : ℝ) ^ 2) * (∑ k, κ (u k) (v k)) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKm1_ne : (K : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : K ≠ 1))
  rw [empiricalMMDSq_apply, empiricalMMDSqU_apply]
  have hU :
      (∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k),
        (κ (u k) (u k') + κ (v k) (v k') - 2 * κ (u k) (v k'))) =
      (∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (u k) (u k') + κ (v k) (v k'))) -
        2 * (∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k), κ (u k) (v k')) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hU, sum_univ_eq_diag_add_offDiag (fun k k' ↦ κ (u k) (v k'))]
  field_simp
  ring

/-- Closed-form identity for `empiricalMMDSq` on paired identical samples $v = u$ when $K \ge 2$.
-/
theorem empiricalMMDSq_self {X : Type*} (κ : X → X → ℝ) {K : ℕ} (hK : 2 ≤ K) (u : Fin K → X) :
    empiricalMMDSq κ u u =
      (2 / ((K : ℝ) ^ 2 * ((K : ℝ) - 1))) *
        (∑ k, ∑ k' ∈ Finset.univ.filter (· ≠ k), κ (u k) (u k')) -
      (2 / (K : ℝ) ^ 2) * (∑ k, κ (u k) (u k)) := by
  rw [empiricalMMDSq_eq_empiricalMMDSqU_sub κ hK u u, empiricalMMDSqU_self, zero_add]

private lemma measurePreserving_eval_prod_eval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : ℕ} {k k' : Fin K} (hk : k ≠ k') :
    MeasurePreserving (fun u : Fin K → X ↦ (u k, u k'))
      (Measure.pi fun _ : Fin K ↦ μ) (μ.prod μ) := by
  classical
  refine ⟨(measurable_pi_apply k).prodMk (measurable_pi_apply k'),
    (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply k')) (hs.prod ht)]
  have hpre : (fun u : Fin K → X ↦ (u k, u k')) ⁻¹' (s ×ˢ t) =
      (({k, k'} : Finset (Fin K)) : Set (Fin K)).pi (fun i ↦ if i = k then s else t) := by
    ext u
    simp [hk.symm]
  rw [hpre, Measure.pi_pi_finset, Finset.prod_pair hk]
  simp only [↓reduceIte, hk.symm]

private lemma measurable_kernel_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : X → X → ℝ} (hκ : Measurable (Function.uncurry κ)) {f g : Y → X}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun y : Y ↦ κ (f y) (g y)) :=
  hκ.comp (hf.prodMk hg)

private lemma integrable_uncurry_of_bounded {X : Type*} [MeasurableSpace X]
    {κ : X → X → ℝ} (hκ_meas : Measurable (Function.uncurry κ))
    (hκ_bd : ∃ C : ℝ, ∀ x y, |κ x y| ≤ C) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (Function.uncurry κ) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := hκ_bd
  exact (integrable_const C).mono' hκ_meas.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Function.uncurry_apply_pair, Real.norm_eq_abs]; exact hC p.1 p.2)

private lemma integral_pi_offDiag {X : Type*} [MeasurableSpace X]
    {κ : X → X → ℝ} (hκ_meas : Measurable (Function.uncurry κ))
    (hκ_bd : ∃ C : ℝ, ∀ x y, |κ x y| ≤ C)
    (μ : Measure X) [IsProbabilityMeasure μ] {K : ℕ} {k k' : Fin K} (hk : k ≠ k') :
    (∫ u : Fin K → X, κ (u k) (u k') ∂(Measure.pi fun _ : Fin K ↦ μ)) =
      ∫ x, ∫ x', κ x x' ∂μ ∂μ := by
  have hint : Integrable (Function.uncurry κ) (μ.prod μ) :=
    integrable_uncurry_of_bounded hκ_meas hκ_bd μ μ
  have hmp := measurePreserving_eval_prod_eval μ hk
  have hint_map : AEStronglyMeasurable (Function.uncurry κ)
      (Measure.map (fun u : Fin K → X ↦ (u k, u k')) (Measure.pi fun _ : Fin K ↦ μ)) :=
    hmp.map_eq ▸ hint.aestronglyMeasurable
  have him := integral_map hmp.measurable.aemeasurable hint_map
  rw [hmp.map_eq, integral_prod _ hint] at him
  exact him.symm

private lemma integral_pi_prod_cross {X : Type*} [MeasurableSpace X]
    {κ : X → X → ℝ} (hκ_meas : Measurable (Function.uncurry κ))
    (hκ_bd : ∃ C : ℝ, ∀ x y, |κ x y| ≤ C)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℕ} (k k' : Fin K) :
    (∫ p : (Fin K → X) × (Fin K → X), κ (p.1 k) (p.2 k')
        ∂((Measure.pi fun _ : Fin K ↦ μ).prod (Measure.pi fun _ : Fin K ↦ ν))) =
      ∫ x, ∫ y, κ x y ∂ν ∂μ := by
  obtain ⟨C, hC⟩ := hκ_bd
  let μK : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ μ
  let νK : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ ν
  have hmeas_p : Measurable (fun p : (Fin K → X) × (Fin K → X) ↦ κ (p.1 k) (p.2 k')) :=
    measurable_kernel_comp hκ_meas ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply k').comp measurable_snd)
  have hint_p : Integrable (fun p : (Fin K → X) × (Fin K → X) ↦ κ (p.1 k) (p.2 k'))
      (μK.prod νK) :=
    (integrable_const C).mono' hmeas_p.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hC (p.1 k) (p.2 k'))
  rw [integral_prod _ hint_p]
  have hinner (u : Fin K → X) :
      (∫ v : Fin K → X, κ (u k) (v k') ∂νK) = ∫ y, κ (u k) y ∂ν := by
    have hmeas_y : Measurable (fun y : X ↦ κ (u k) y) :=
      measurable_kernel_comp hκ_meas measurable_const measurable_id
    exact integral_comp_eval (μ := fun _ : Fin K ↦ ν) hmeas_y.aestronglyMeasurable
  simp_rw [hinner]
  have hmeas_x : StronglyMeasurable (fun x : X ↦ ∫ y, κ x y ∂ν) :=
    hκ_meas.stronglyMeasurable.integral_prod_right
  exact integral_comp_eval (μ := fun _ : Fin K ↦ μ) hmeas_x.aestronglyMeasurable

/-- Unbiasedness of the empirical estimator `empiricalMMDSq` under independent product probability
measures for $K \ge 2$ and bounded measurable kernels. -/
theorem integral_empiricalMMDSq_eq_populationMMDSq {X : Type*} [MeasurableSpace X]
    {κ : X → X → ℝ} (hκ_meas : Measurable (Function.uncurry κ))
    (hκ_bd : ∃ C : ℝ, ∀ x y, |κ x y| ≤ C)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℕ} (hK : 2 ≤ K) :
    (∫ p : (Fin K → X) × (Fin K → X), empiricalMMDSq κ p.1 p.2
        ∂((Measure.pi fun _ : Fin K ↦ μ).prod (Measure.pi fun _ : Fin K ↦ ν))) =
      populationMMDSq κ μ ν := by
  obtain ⟨C, hC⟩ := hκ_bd
  let μK : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ μ
  let νK : Measure (Fin K → X) := Measure.pi fun _ : Fin K ↦ ν
  let P : Measure ((Fin K → X) × (Fin K → X)) := μK.prod νK
  have hint_uu (k k' : Fin K) :
      Integrable (fun p : (Fin K → X) × (Fin K → X) ↦ κ (p.1 k) (p.1 k')) P :=
    (integrable_const C).mono'
      (measurable_kernel_comp hκ_meas ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k').comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hC (p.1 k) (p.1 k'))
  have hint_vv (k k' : Fin K) :
      Integrable (fun p : (Fin K → X) × (Fin K → X) ↦ κ (p.2 k) (p.2 k')) P :=
    (integrable_const C).mono'
      (measurable_kernel_comp hκ_meas ((measurable_pi_apply k).comp measurable_snd)
        ((measurable_pi_apply k').comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hC (p.2 k) (p.2 k'))
  have hint_uv (k k' : Fin K) :
      Integrable (fun p : (Fin K → X) × (Fin K → X) ↦ κ (p.1 k) (p.2 k')) P :=
    (integrable_const C).mono'
      (measurable_kernel_comp hκ_meas ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k').comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hC (p.1 k) (p.2 k'))
  have hint_within : Integrable (fun p : (Fin K → X) × (Fin K → X) ↦
      (1 / ((K : ℝ) * ((K : ℝ) - 1))) *
        (∑ k : Fin K, ∑ k' ∈ Finset.univ.filter (· ≠ k),
          (κ (p.1 k) (p.1 k') + κ (p.2 k) (p.2 k')))) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦
      (hint_uu k k').add (hint_vv k k')).const_mul _
  have hint_cross : Integrable (fun p : (Fin K → X) × (Fin K → X) ↦
      (2 / (K : ℝ) ^ 2) * (∑ k : Fin K, ∑ k' : Fin K, κ (p.1 k) (p.2 k'))) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun k' _ ↦
      hint_uv k k').const_mul _
  simp_rw [empiricalMMDSq_apply]
  change (∫ p, _ - _ ∂P) = populationMMDSq κ μ ν
  rw [integral_sub hint_within hint_cross, integral_const_mul, integral_const_mul]
  rw [integral_finsetSum (f := fun (k : Fin K) (p : (Fin K → X) × (Fin K → X)) ↦
      ∑ k' ∈ Finset.univ.filter (· ≠ k), (κ (p.1 k) (p.1 k') + κ (p.2 k) (p.2 k')))
    Finset.univ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ (hint_uu k k').add (hint_vv k k')]
  rw [integral_finsetSum (f := fun (k : Fin K) (p : (Fin K → X) × (Fin K → X)) ↦
      ∑ k' : Fin K, κ (p.1 k) (p.2 k'))
    Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun k' _ ↦ hint_uv k k']
  have hsum_within :
      (∑ k : Fin K, ∫ p, ∑ k' ∈ Finset.univ.filter (· ≠ k),
        (κ (p.1 k) (p.1 k') + κ (p.2 k) (p.2 k')) ∂P) =
      ((K : ℝ) * ((K : ℝ) - 1)) *
        ((∫ x, ∫ x', κ x x' ∂μ ∂μ) + ∫ y, ∫ y', κ y y' ∂ν ∂ν) := by
    have hinner (k : Fin K) :
        (∫ p, ∑ k' ∈ Finset.univ.filter (· ≠ k),
          (κ (p.1 k) (p.1 k') + κ (p.2 k) (p.2 k')) ∂P) =
        ((K : ℝ) - 1) * ((∫ x, ∫ x', κ x x' ∂μ ∂μ) + ∫ y, ∫ y', κ y y' ∂ν ∂ν) := by
      rw [integral_finsetSum (f := fun (k' : Fin K) (p : (Fin K → X) × (Fin K → X)) ↦
          κ (p.1 k) (p.1 k') + κ (p.2 k) (p.2 k'))
        (Finset.univ.filter (· ≠ k)) fun k' _ ↦ (hint_uu k k').add (hint_vv k k')]
      have hterm (k' : Fin K) (hk' : k' ∈ Finset.univ.filter (· ≠ k)) :
          (∫ p, κ (p.1 k) (p.1 k') + κ (p.2 k) (p.2 k') ∂P) =
            (∫ x, ∫ x', κ x x' ∂μ ∂μ) + ∫ y, ∫ y', κ y y' ∂ν ∂ν := by
        have hne : k ≠ k' := (Finset.mem_filter.mp hk').2.symm
        rw [integral_add (hint_uu k k') (hint_vv k k')]
        have hu : (∫ p, κ (p.1 k) (p.1 k') ∂P) = ∫ x, ∫ x', κ x x' ∂μ ∂μ := by
          have hint_u : Integrable (fun u : Fin K → X ↦ κ (u k) (u k')) μK :=
            (integrable_const C).mono'
              (measurable_kernel_comp hκ_meas (measurable_pi_apply k)
                (measurable_pi_apply k')).aestronglyMeasurable
              (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hC (u k) (u k'))
          have hprod_u : (∫ p, κ (p.1 k) (p.1 k') ∂P) = ∫ u, κ (u k) (u k') ∂μK := by
            rw [integral_prod _ (hint_u.comp_fst νK)]
            simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
          rw [hprod_u, integral_pi_offDiag hκ_meas ⟨C, hC⟩ μ hne]
        have hv : (∫ p, κ (p.2 k) (p.2 k') ∂P) = ∫ y, ∫ y', κ y y' ∂ν ∂ν := by
          have hint_v : Integrable (fun v : Fin K → X ↦ κ (v k) (v k')) νK :=
            (integrable_const C).mono'
              (measurable_kernel_comp hκ_meas (measurable_pi_apply k)
                (measurable_pi_apply k')).aestronglyMeasurable
              (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs]; exact hC (v k) (v k'))
          have hprod_v : (∫ p, κ (p.2 k) (p.2 k') ∂P) = ∫ v, κ (v k) (v k') ∂νK := by
            rw [integral_prod_symm _ (hint_v.comp_snd μK)]
            simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
          rw [hprod_v, integral_pi_offDiag hκ_meas ⟨C, hC⟩ ν hne]
        rw [hu, hv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (· ≠ k)).card = K - 1 := by
        have hfilter : Finset.univ.filter (· ≠ k) = Finset.univ.erase k := by
          ext k'; simp [and_comm]
        rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  have hsum_cross :
      (∑ k : Fin K, ∫ p, ∑ k' : Fin K, κ (p.1 k) (p.2 k') ∂P) =
      (K : ℝ) ^ 2 * ∫ x, ∫ y, κ x y ∂ν ∂μ := by
    have hinner (k : Fin K) :
        (∫ p, ∑ k' : Fin K, κ (p.1 k) (p.2 k') ∂P) =
          (K : ℝ) * ∫ x, ∫ y, κ x y ∂ν ∂μ := by
      rw [integral_finsetSum Finset.univ fun k' _ ↦ hint_uv k k']
      have hterm (k' : Fin K) :
          (∫ p, κ (p.1 k) (p.2 k') ∂P) = ∫ x, ∫ y, κ x y ∂ν ∂μ :=
        integral_pi_prod_cross hκ_meas ⟨C, hC⟩ μ ν k k'
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_within, hsum_cross, populationMMDSq_apply]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKm1_ne : (K : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : K ≠ 1))
  field_simp

end EmpiricalMMD

/-! ### 3. Rational Quadratic Kernel, Four-Scale Mixture, and Characteristic Property -/

section RationalQuadraticAndMixture

/-- Rational quadratic kernel $\kappa_\sigma(u, v) = \sigma^2 / (\sigma^2 + \|u - v\|^2)$ on a
normed additive commutative group $E$. -/
noncomputable def rationalQuadraticKernel {E : Type*} [NormedAddCommGroup E]
    (σ : ℝ) (u v : E) : ℝ :=
  σ ^ 2 / (σ ^ 2 + ‖u - v‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2605_14405.rationalQuadraticKernel`. -/
theorem rationalQuadraticKernel_def {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (u v : E) :
    rationalQuadraticKernel σ u v = σ ^ 2 / (σ ^ 2 + ‖u - v‖ ^ 2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_14405.rationalQuadraticKernel`. -/
@[simp, grind =]
theorem rationalQuadraticKernel_apply {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (u v : E) :
    rationalQuadraticKernel σ u v = σ ^ 2 / (σ ^ 2 + ‖u - v‖ ^ 2) :=
  rfl

/-- Nonnegativity of `rationalQuadraticKernel`. -/
theorem rationalQuadraticKernel_nonneg {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (u v : E) :
    0 ≤ rationalQuadraticKernel σ u v := by
  rw [rationalQuadraticKernel_apply]
  positivity

/-- Uniform unit upper bound $\kappa_\sigma(u, v) \le 1$ on `rationalQuadraticKernel`. -/
theorem rationalQuadraticKernel_le_one {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (u v : E) :
    rationalQuadraticKernel σ u v ≤ 1 := by
  rw [rationalQuadraticKernel_apply]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg ‖u - v‖)) (by positivity)

/-- Diagonal normalization $\kappa_\sigma(u, u) = 1$ for every nonzero scale $\sigma \ne 0$. -/
theorem rationalQuadraticKernel_self {E : Type*} [NormedAddCommGroup E]
    {σ : ℝ} (hσ : σ ≠ 0) (u : E) :
    rationalQuadraticKernel σ u u = 1 := by
  rw [rationalQuadraticKernel_apply, sub_self, norm_zero]
  norm_num [hσ]

/-- Symmetry of `rationalQuadraticKernel`. -/
theorem rationalQuadraticKernel_symm {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (u v : E) :
    rationalQuadraticKernel σ u v = rationalQuadraticKernel σ v u := by
  simp only [rationalQuadraticKernel_apply, norm_sub_rev u v]

/-- Joint continuity of `rationalQuadraticKernel` for every scale $\sigma \in \mathbb{R}$. -/
theorem continuous_rationalQuadraticKernel {E : Type*} [NormedAddCommGroup E] (σ : ℝ) :
    Continuous (Function.uncurry (rationalQuadraticKernel (E := E) σ)) := by
  by_cases hσ : σ = 0
  · subst σ
    simp only [Function.uncurry_def, rationalQuadraticKernel_apply]
    norm_num
    exact continuous_const
  · simp only [Function.uncurry_def, rationalQuadraticKernel_apply]
    exact Continuous.div continuous_const (by fun_prop) fun p ↦ by positivity

/-- Scale vector $\boldsymbol{\sigma} = (0.2, 0.5, 0.9, 1.3)$ used in the four-scale rational
quadratic mixture kernel of Appendix D.2. -/
noncomputable def paperScaleMixtureSigmas : Fin 4 → ℝ := ![0.2, 0.5, 0.9, 1.3]

/-- Definitional unfolding of `Papers.arxiv_2605_14405.paperScaleMixtureSigmas`. -/
theorem paperScaleMixtureSigmas_def :
    paperScaleMixtureSigmas = ![0.2, 0.5, 0.9, 1.3] :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2605_14405.paperScaleMixtureSigmas`. -/
@[simp, grind =]
theorem paperScaleMixtureSigmas_apply (q : Fin 4) :
    paperScaleMixtureSigmas q = (![0.2, 0.5, 0.9, 1.3] : Fin 4 → ℝ) q :=
  rfl

/-- Strict positivity of every scale parameter in `paperScaleMixtureSigmas`. -/
theorem paperScaleMixtureSigmas_pos (q : Fin 4) : 0 < paperScaleMixtureSigmas q := by
  fin_cases q <;> norm_num

/-- Nonvanishing of every scale parameter in `paperScaleMixtureSigmas`. -/
theorem paperScaleMixtureSigmas_ne_zero (q : Fin 4) : paperScaleMixtureSigmas q ≠ 0 :=
  (paperScaleMixtureSigmas_pos q).ne'

/-- Four-scale mixture of rational quadratic kernels
$\kappa(u, v) = \sum_{q=0}^3 \sigma_q^2 / (\sigma_q^2 + \|u - v\|^2)$ with
$\boldsymbol{\sigma} = (0.2, 0.5, 0.9, 1.3)$. -/
noncomputable def paperMixtureRQKernel {E : Type*} [NormedAddCommGroup E] (u v : E) : ℝ :=
  ∑ q : Fin 4, rationalQuadraticKernel (paperScaleMixtureSigmas q) u v

/-- Definitional unfolding of `Papers.arxiv_2605_14405.paperMixtureRQKernel`. -/
theorem paperMixtureRQKernel_def {E : Type*} [NormedAddCommGroup E] (u v : E) :
    paperMixtureRQKernel u v =
      ∑ q : Fin 4, rationalQuadraticKernel (paperScaleMixtureSigmas q) u v :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2605_14405.paperMixtureRQKernel`. -/
@[simp, grind =]
theorem paperMixtureRQKernel_apply {E : Type*} [NormedAddCommGroup E] (u v : E) :
    paperMixtureRQKernel u v =
      ∑ q : Fin 4, rationalQuadraticKernel (paperScaleMixtureSigmas q) u v :=
  rfl

/-- Strict positivity $0 < \kappa(u, v)$ of the four-scale rational quadratic mixture kernel. -/
theorem paperMixtureRQKernel_pos {E : Type*} [NormedAddCommGroup E] (u v : E) :
    0 < paperMixtureRQKernel u v := by
  rw [paperMixtureRQKernel_apply]
  refine Finset.sum_pos' (fun q _ ↦ rationalQuadraticKernel_nonneg _ u v)
    ⟨0, Finset.mem_univ 0, ?_⟩
  rw [rationalQuadraticKernel_apply]
  have h0 : 0 < paperScaleMixtureSigmas 0 := paperScaleMixtureSigmas_pos 0
  positivity

/-- Uniform upper bound $\kappa(u, v) \le 4$ on the four-scale rational quadratic mixture kernel.
-/
theorem paperMixtureRQKernel_le_four {E : Type*} [NormedAddCommGroup E] (u v : E) :
    paperMixtureRQKernel u v ≤ 4 := by
  rw [paperMixtureRQKernel_apply]
  calc ∑ q : Fin 4, rationalQuadraticKernel (paperScaleMixtureSigmas q) u v
      ≤ ∑ _q : Fin 4, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ rationalQuadraticKernel_le_one _ u v
    _ = 4 := by norm_num

/-- Diagonal normalization $\kappa(u, u) = 4$ for the four-scale rational quadratic mixture
kernel. -/
theorem paperMixtureRQKernel_self {E : Type*} [NormedAddCommGroup E] (u : E) :
    paperMixtureRQKernel u u = 4 := by
  rw [paperMixtureRQKernel_apply]
  simp_rw [fun q ↦ rationalQuadraticKernel_self (paperScaleMixtureSigmas_ne_zero q) u]
  norm_num

/-- Symmetry of `paperMixtureRQKernel`. -/
theorem paperMixtureRQKernel_symm {E : Type*} [NormedAddCommGroup E] (u v : E) :
    paperMixtureRQKernel u v = paperMixtureRQKernel v u := by
  simp only [paperMixtureRQKernel_apply, rationalQuadraticKernel_symm]

/-- Joint continuity of `paperMixtureRQKernel`. -/
theorem continuous_paperMixtureRQKernel {E : Type*} [NormedAddCommGroup E] :
    Continuous (Function.uncurry (paperMixtureRQKernel (E := E))) := by
  simp only [Function.uncurry_def, paperMixtureRQKernel_apply]
  exact continuous_finsetSum Finset.univ fun q _ ↦
    (continuous_rationalQuadraticKernel (paperScaleMixtureSigmas q))

/-- Concrete witness showing `empiricalMMDSq` can take strictly negative values on paired
identical samples even for the strictly positive definite four-scale mixture kernel
`paperMixtureRQKernel` (while `empiricalMMDSqV` remains nonnegative). -/
theorem exists_empiricalMMDSq_self_neg :
    ∃ (K : ℕ) (u : Fin K → ℝ), 2 ≤ K ∧
      empiricalMMDSq paperMixtureRQKernel u u < 0 ∧
      0 ≤ empiricalMMDSqV paperMixtureRQKernel u u := by
  refine ⟨2, (![0, 10] : Fin 2 → ℝ), le_rfl, ?_, by rw [empiricalMMDSqV_self]⟩
  rw [empiricalMMDSq_self paperMixtureRQKernel le_rfl (![0, 10] : Fin 2 → ℝ)]
  have hfilter0 : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
  have hfilter1 : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
  simp only [Fin.sum_univ_two, hfilter0, hfilter1, Finset.sum_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, paperMixtureRQKernel_self]
  have h01 : paperMixtureRQKernel (0 : ℝ) 10 = paperMixtureRQKernel (10 : ℝ) 0 :=
    paperMixtureRQKernel_symm 0 10
  have hbd : paperMixtureRQKernel (10 : ℝ) 0 < 1 := by
    norm_num [paperMixtureRQKernel_apply, Fin.sum_univ_four, rationalQuadraticKernel_apply,
      paperScaleMixtureSigmas_apply, Real.norm_eq_abs]
  linarith

/-- **Laplace--Gaussian scale-mixture identity.** For any $\sigma \ne 0$ and $u, v \in E$,
$\sigma^2 / (\sigma^2 + \|u - v\|^2) = \int_{t \in (0, \infty)} e^{-t} \exp(-(t / \sigma^2)
\|u - v\|^2)\,dt$. -/
theorem rationalQuadraticKernel_eq_integral_exp {E : Type*} [NormedAddCommGroup E]
    {σ : ℝ} (hσ : σ ≠ 0) (u v : E) :
    rationalQuadraticKernel σ u v =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖u - v‖ ^ 2) := by
  let a : ℝ := -(1 + ‖u - v‖ ^ 2 / σ ^ 2)
  have ha : a < 0 := by
    have hpos : 0 < 1 + ‖u - v‖ ^ 2 / σ ^ 2 := by positivity
    linarith
  have hexp : (fun t : ℝ ↦ Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖u - v‖ ^ 2)) =
      fun t : ℝ ↦ Real.exp (a * t) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  rw [hexp, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero, rationalQuadraticKernel_apply]
  dsimp [a]
  field_simp

private lemma stdGaussian_isOpenPosMeasure {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (stdGaussian V).IsOpenPosMeasure := by
  let d := Module.finrank ℝ V
  have hpi_open : (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)).IsOpenPosMeasure :=
    (TauCeti.Probability.pi_volume_absolutelyContinuous_pi_gaussianReal
      (Fin d)).isOpenPosMeasure
  let φ : (Fin d → ℝ) → V := fun x ↦ ∑ i, x i • stdOrthonormalBasis ℝ V i
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_surj : Function.Surjective φ := fun v ↦
    ⟨fun i ↦ ⟪stdOrthonormalBasis ℝ V i, v⟫_ℝ, (stdOrthonormalBasis ℝ V).sum_repr' v⟩
  rw [stdGaussian]
  exact hφ_cont.isOpenPosMeasure_map (Z := V) hφ_surj

private lemma isStrictlyPosDef_gaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    Matrix.IsStrictlyPosDef fun x y : E ↦ Real.exp (-r * ‖x - y‖ ^ 2) := by
  refine Matrix.isStrictlyPosDef_iff_re_sum_pos.mpr ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · simp [norm_sub_rev x y]
  · let W := Submodule.span ℝ (Set.range x)
    let _ : FiniteDimensional ℝ W := .span_of_finite ℝ (Set.finite_range x)
    let _mW : MeasurableSpace W := borel W
    have : BorelSpace W := ⟨rfl⟩
    let w : Fin n → W := fun i ↦ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hw : Function.Injective w := fun i j hij ↦ hx (Subtype.ext_iff.mp hij)
    have hstd_open : (stdGaussian W).IsOpenPosMeasure := stdGaussian_isOpenPosMeasure
    have hcf_strict := (TauCeti.isStrictlyPositiveDefiniteSub_charFun
      (stdGaussian W)).comp_smul_of_ne_zero (c := Real.sqrt (2 * r))
      (Real.sqrt_ne_zero'.mpr (by positivity))
    have hre_strict := hcf_strict.re
    have heq_kernel : (fun v : W ↦
        ((charFun (stdGaussian W) (Real.sqrt (2 * r) • v)).re : ℂ)) =
        fun v : W ↦ (Real.exp (-r * ‖v‖ ^ 2) : ℂ) := by
      ext v
      rw [TauCeti.charFun_stdGaussian_sqrt_smul hr.le v, neg_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    have hW_strict : Matrix.IsStrictlyPosDef fun u v : W ↦ Real.exp (-r * ‖u - v‖ ^ 2) :=
      (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
        (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp (heq_kernel ▸ hre_strict))
    have hpos := (Matrix.isStrictlyPosDef_iff_re_sum_pos.mp hW_strict).2 n w hw c hc
    have hnorm (i j : Fin n) : ‖w i - w j‖ = ‖x i - x j‖ := rfl
    simpa [hnorm] using hpos

/-- **Strict positive definiteness of `rationalQuadraticKernel`.** For every $\sigma \ne 0$ and
any real inner-product space $E$, the rational quadratic kernel is strictly positive definite. -/
theorem isStrictlyPosDef_rationalQuadraticKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (rationalQuadraticKernel (E := E) σ) := by
  refine Matrix.isStrictlyPosDef_iff_re_sum_pos.mpr ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · simpa using rationalQuadraticKernel_symm σ x y
  · simp only [RCLike.re_to_real]
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t) *
      ∑ i : Fin n, ∑ j : Fin n, c i * Real.exp (-(t / σ ^ 2) * ‖x i - x j‖ ^ 2) * c j
    have hg_term_int (i j : Fin n) : IntegrableOn
        (fun t : ℝ ↦ c i * c j * (Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖x i - x j‖ ^ 2)))
        (Set.Ioi 0) := by
      let a : ℝ := -(1 + ‖x i - x j‖ ^ 2 / σ ^ 2)
      have ha : a < 0 := by
        have hpos : 0 < 1 + ‖x i - x j‖ ^ 2 / σ ^ 2 := by positivity
        linarith
      have hexp : ∀ t : ℝ, Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖x i - x j‖ ^ 2) =
          Real.exp (a * t) := fun t ↦ by
        rw [← Real.exp_add]; congr 1; dsimp [a]; ring
      simp_rw [hexp]
      exact (integrableOn_exp_mul_Ioi ha 0).const_mul (c i * c j)
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      have hg_eq : g = fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * (Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖x i - x j‖ ^ 2)) := by
        ext t
        simp only [g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hg_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hg_term_int i j
    have hg_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g t := fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hr_pos : 0 < t / σ ^ 2 := div_pos ht_pos (sq_pos_of_ne_zero hσ)
      have hquad := (Matrix.isStrictlyPosDef_iff_re_sum_pos.mp
        (isStrictlyPosDef_gaussianKernel (E := E) hr_pos)).2 n x hx c hc
      simp only [RCLike.re_to_real] at hquad
      exact mul_pos (Real.exp_pos (-t)) hquad
    have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), g t := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hg_pos t ht).le) hg_int]
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support g := fun t ht ↦ (hg_pos t ht).ne'
      have hmeas_pos : 0 < volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
        rw [Measure.restrict_apply_self]
        exact isOpen_Ioi.measure_pos volume Set.nonempty_Ioi
      exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
    have hint_eq : (∫ t in Set.Ioi (0 : ℝ), g t) =
        ∑ i : Fin n, ∑ j : Fin n, c i * rationalQuadraticKernel σ (x i) (x j) * c j := by
      have hg_eq : g = fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * (Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖x i - x j‖ ^ 2)) := by
        ext t
        simp only [g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hg_eq, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hg_term_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hg_term_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, ← rationalQuadraticKernel_eq_integral_exp hσ]
      ring
    exact hint_eq ▸ hint_pos

/-- Positive semidefiniteness of `rationalQuadraticKernel` on any real inner-product space. -/
theorem posSemidef_rationalQuadraticKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.PosSemidef (rationalQuadraticKernel (E := E) σ) :=
  (isStrictlyPosDef_rationalQuadraticKernel hσ).posSemidef

/-- **Strict positive definiteness of `paperMixtureRQKernel`.** The four-scale rational quadratic
mixture kernel is strictly positive definite on any real inner-product space $E$. -/
theorem isStrictlyPosDef_paperMixtureRQKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Matrix.IsStrictlyPosDef (paperMixtureRQKernel (E := E)) := by
  have h0 : Matrix.IsStrictlyPosDef
      (rationalQuadraticKernel (E := E) (paperScaleMixtureSigmas 0)) :=
    isStrictlyPosDef_rationalQuadraticKernel (paperScaleMixtureSigmas_ne_zero 0)
  have h1 : Matrix.IsStrictlyPosDef
      (rationalQuadraticKernel (E := E) (paperScaleMixtureSigmas 1)) :=
    isStrictlyPosDef_rationalQuadraticKernel (paperScaleMixtureSigmas_ne_zero 1)
  have h2 : Matrix.IsStrictlyPosDef
      (rationalQuadraticKernel (E := E) (paperScaleMixtureSigmas 2)) :=
    isStrictlyPosDef_rationalQuadraticKernel (paperScaleMixtureSigmas_ne_zero 2)
  have h3 : Matrix.IsStrictlyPosDef
      (rationalQuadraticKernel (E := E) (paperScaleMixtureSigmas 3)) :=
    isStrictlyPosDef_rationalQuadraticKernel (paperScaleMixtureSigmas_ne_zero 3)
  have hsum : Matrix.IsStrictlyPosDef (fun u v : E ↦
      rationalQuadraticKernel (paperScaleMixtureSigmas 0) u v +
      rationalQuadraticKernel (paperScaleMixtureSigmas 1) u v +
      rationalQuadraticKernel (paperScaleMixtureSigmas 2) u v +
      rationalQuadraticKernel (paperScaleMixtureSigmas 3) u v) :=
    ((h0.add h1).add h2).add h3
  have heq : (fun u v : E ↦
      rationalQuadraticKernel (paperScaleMixtureSigmas 0) u v +
      rationalQuadraticKernel (paperScaleMixtureSigmas 1) u v +
      rationalQuadraticKernel (paperScaleMixtureSigmas 2) u v +
      rationalQuadraticKernel (paperScaleMixtureSigmas 3) u v) =
      paperMixtureRQKernel (E := E) := by
    ext u v
    simp only [paperMixtureRQKernel_apply, Fin.sum_univ_four]
  exact heq ▸ hsum

/-- Positive semidefiniteness of `paperMixtureRQKernel` on any real inner-product space. -/
theorem posSemidef_paperMixtureRQKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Matrix.PosSemidef (paperMixtureRQKernel (E := E)) :=
  (isStrictlyPosDef_paperMixtureRQKernel (E := E)).posSemidef

/-- Centered isotropic Gaussian measure $\gamma_c = (\mathrm{stdGaussian}\;E)_*(\sqrt{2c}\,\cdot)$
on a finite-dimensional real inner-product space $E$, whose characteristic function is $\xi \mapsto
\exp(-c\|\xi\|^2)$ for $c \ge 0$. -/
noncomputable def gaussianKernelMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (c : ℝ) : Measure E :=
  (stdGaussian E).map (fun ξ : E ↦ Real.sqrt (2 * c) • ξ)

/-- Definitional unfolding of `Papers.arxiv_2605_14405.gaussianKernelMeasure`. -/
theorem gaussianKernelMeasure_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (c : ℝ) :
    gaussianKernelMeasure E c = (stdGaussian E).map (fun ξ : E ↦ Real.sqrt (2 * c) • ξ) :=
  rfl

/-- Evaluation unfolding of `Papers.arxiv_2605_14405.gaussianKernelMeasure`. -/
@[simp, grind =]
theorem gaussianKernelMeasure_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (c : ℝ) :
    gaussianKernelMeasure E c = (stdGaussian E).map (fun ξ : E ↦ Real.sqrt (2 * c) • ξ) :=
  rfl

private instance instIsProbabilityMeasureGaussianKernelMeasure (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) :
    IsProbabilityMeasure (gaussianKernelMeasure E c) :=
  ⟨by rw [gaussianKernelMeasure_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

private lemma gaussianKernelMeasure_isOpenPosMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : 0 < c) :
    (gaussianKernelMeasure E c).IsOpenPosMeasure := by
  have hstd : (stdGaussian E).IsOpenPosMeasure := stdGaussian_isOpenPosMeasure
  have hr : Real.sqrt (2 * c) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsurj : Function.Surjective (fun ξ : E ↦ Real.sqrt (2 * c) • ξ) := fun y ↦ by
    dsimp only
    exact ⟨(Real.sqrt (2 * c))⁻¹ • y, by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩
  rw [gaussianKernelMeasure_apply]
  exact (by fun_prop : Continuous fun ξ : E ↦ Real.sqrt (2 * c) • ξ).isOpenPosMeasure_map
    (Z := E) hsurj

private lemma continuous_charFun_finite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (charFun μ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun x : E ↦
      Complex.exp (⟪x, t⟫_ℝ * Complex.I)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
      simp [Complex.norm_exp_ofReal_mul_I])
    (integrable_const (1 : ℝ))
    (ae_of_all _ fun x ↦ (by fun_prop : Continuous fun t : E ↦
      Complex.exp (⟪x, t⟫_ℝ * Complex.I)).continuousAt)

private lemma doubleIntegral_gaussian_eq_charFun_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {c : ℝ} (hc : 0 ≤ c) :
    ((∫ x, ∫ y, Real.exp (-c * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁ : ℝ) : ℂ) =
      ∫ ξ, charFun μ₁ ξ * star (charFun μ₂ ξ) ∂(gaussianKernelMeasure E c) := by
  let γ := gaussianKernelMeasure E c
  have hcf_exp (z : E) :
      (∫ ξ, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂γ) = (Real.exp (-c * ‖z‖ ^ 2) : ℂ) := by
    have h1 : (∫ ξ, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂γ) = charFun γ z := by
      rw [charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [real_inner_comm]
    rw [h1]
    change charFun (gaussianKernelMeasure E c) z = _
    rw [gaussianKernelMeasure_apply, charFun_map_smul,
      TauCeti.charFun_stdGaussian_sqrt_smul hc z]
    push_cast
    rw [neg_mul]
  have hinner_real (x : E) :
      ((∫ y, Real.exp (-c * ‖x - y‖ ^ 2) ∂μ₂ : ℝ) : ℂ) =
        ∫ ξ, (∫ y, Complex.exp (⟪x - y, ξ⟫_ℝ * Complex.I) ∂μ₂) ∂γ := by
    rw [← integral_complex_ofReal]
    simp_rw [← hcf_exp]
    have hint_prod : Integrable (fun p : E × E ↦ Complex.exp (⟪x - p.1, p.2⟫_ℝ * Complex.I))
        (μ₂.prod γ) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun p : E × E ↦
        Complex.exp (⟪x - p.1, p.2⟫_ℝ * Complex.I)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    exact (integral_prod _ hint_prod).symm.trans (integral_prod_symm _ hint_prod)
  rw [← integral_complex_ofReal]
  simp_rw [hinner_real]
  have hsplit (x ξ : E) :
      (∫ y, Complex.exp (⟪x - y, ξ⟫_ℝ * Complex.I) ∂μ₂) =
        Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) * star (charFun μ₂ ξ) := by
    have hexp : (fun y : E ↦ Complex.exp (⟪x - y, ξ⟫_ℝ * Complex.I)) =
        fun y : E ↦ Complex.exp (⟪x, ξ⟫_ℝ * Complex.I) *
          starRingEnd ℂ (Complex.exp (⟪y, ξ⟫_ℝ * Complex.I)) := by
      ext y
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      rw [inner_sub_left]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
      ring
    rw [hexp, integral_const_mul, charFun_apply, integral_conj, RCLike.star_def]
  simp_rw [hsplit]
  have hcont_cf : Continuous (charFun μ₂) := continuous_charFun_finite μ₂
  have hint_outer :
      Integrable (fun p : E × E ↦ Complex.exp (⟪p.1, p.2⟫_ℝ * Complex.I) * star (charFun μ₂ p.2))
        (μ₁.prod γ) := by
    refine (integrable_const (μ₂.real Set.univ)).mono'
      (by fun_prop : Continuous fun p : E × E ↦
        Complex.exp (⟪p.1, p.2⟫_ℝ * Complex.I) * star (charFun μ₂ p.2)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_star]
    exact norm_charFun_le p.2
  rw [(integral_prod _ hint_outer).symm.trans (integral_prod_symm _ hint_outer)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [integral_mul_const, ← charFun_apply]

private lemma populationMMDSq_gaussian_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c) :
    populationMMDSq (fun x y : E ↦ Real.exp (-c * ‖x - y‖ ^ 2)) μ ν =
      ∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂(gaussianKernelMeasure E c) := by
  let γ := gaussianKernelMeasure E c
  have hint (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
      Integrable (fun ξ ↦ charFun μ₁ ξ * star (charFun μ₂ ξ)) γ := by
    refine (integrable_const (μ₁.real Set.univ * μ₂.real Set.univ)).mono'
      ((continuous_charFun_finite μ₁).mul
        (continuous_star.comp (continuous_charFun_finite μ₂))).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _) (by positivity)
  have hre (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
      (∫ x, ∫ y, Real.exp (-c * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) =
        ∫ ξ, RCLike.re (charFun μ₁ ξ * star (charFun μ₂ ξ)) ∂γ := by
    have h1 := congrArg Complex.re (doubleIntegral_gaussian_eq_charFun_integral μ₁ μ₂ hc)
    rw [Complex.ofReal_re] at h1
    change _ = RCLike.re (∫ ξ, charFun μ₁ ξ * star (charFun μ₂ ξ) ∂γ) at h1
    rw [← integral_re (hint μ₁ μ₂)] at h1
    exact h1
  have h2 : (2 : ℝ) * (∫ ξ, RCLike.re (charFun μ ξ * star (charFun ν ξ)) ∂γ) =
      ∫ ξ, 2 * RCLike.re (charFun μ ξ * star (charFun ν ξ)) ∂γ :=
    (integral_const_mul _ _).symm
  have h12 : Integrable (fun ξ : E ↦
      RCLike.re (charFun μ ξ * star (charFun μ ξ)) +
      RCLike.re (charFun ν ξ * star (charFun ν ξ))) γ :=
    (hint μ μ).re.add (hint ν ν).re
  rw [populationMMDSq_apply, hre μ μ, hre ν ν, hre μ ν, h2,
    ← integral_add (hint μ μ).re (hint ν ν).re,
    ← integral_sub h12 ((hint μ ν).re.const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hsq (z : ℂ) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
    simp only [RCLike.star_def, Complex.mul_conj', RCLike.re_to_complex, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  dsimp only
  rw [← hsq (charFun μ ξ - charFun ν ξ)]
  simp only [star_sub, sub_mul, mul_sub, RCLike.re_to_complex, Complex.sub_re]
  have hcomm : (charFun ν ξ * star (charFun μ ξ)).re =
      (charFun μ ξ * star (charFun ν ξ)).re := by
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

private lemma doubleIntegral_rationalQuadraticKernel_eq_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {σ : ℝ} (hσ : σ ≠ 0) :
    (∫ x, ∫ y, rationalQuadraticKernel σ x y ∂μ₂ ∂μ₁) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
        (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) := by
  let ν₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  have hae_Ioi : ∀ (μ : Measure E), ∀ᵐ p : E × ℝ ∂(μ.prod ν₀), 0 < p.2 := by
    intro μ
    rw [ae_iff]
    have hset : {p : E × ℝ | ¬ (0 < p.2)} = Set.univ ×ˢ (Set.Ioi (0 : ℝ))ᶜ := by
      ext p; simp
    rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  have hinner (x : E) :
      (∫ y, rationalQuadraticKernel σ x y ∂μ₂) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
          (∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂) := by
    have hcongr : (∫ y, rationalQuadraticKernel σ x y ∂μ₂) =
        ∫ y, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2))
          ∂μ₂ :=
      integral_congr_ae (ae_of_all _ fun y ↦ rationalQuadraticKernel_eq_integral_exp hσ x y)
    rw [hcongr]
    have hint : Integrable (fun p : E × ℝ ↦
        Real.exp (-p.2) * Real.exp (-(p.2 / σ ^ 2) * ‖x - p.1‖ ^ 2)) (μ₂.prod ν₀) := by
      have hconst_exp : Integrable (fun p : E × ℝ ↦ (1 : ℝ) * Real.exp (-p.2)) (μ₂.prod ν₀) :=
        Integrable.mul_prod (integrable_const (1 : ℝ)) (integrableOn_exp_neg_Ioi 0)
      refine hconst_exp.mono'
        (by fun_prop : Continuous fun p : E × ℝ ↦
          Real.exp (-p.2) * Real.exp (-(p.2 / σ ^ 2) * ‖x - p.1‖ ^ 2)).aestronglyMeasurable ?_
      filter_upwards [hae_Ioi μ₂] with p ht_pos
      have hexp1 : Real.exp (-(p.2 / σ ^ 2) * ‖x - p.1‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg ht_pos.le (sq_nonneg σ))) (sq_nonneg _))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hexp1
    have hswap := (integral_prod _ hint).symm.trans (integral_prod_symm _ hint)
    simp_rw [integral_const_mul] at hswap
    exact hswap
  simp_rw [hinner]
  have hmeas_inner : StronglyMeasurable (fun q : E × (E × ℝ) ↦
      Real.exp (-(q.2.2 / σ ^ 2) * ‖q.2.1 - q.1‖ ^ 2)) :=
    (by fun_prop : Measurable fun q : E × (E × ℝ) ↦
      Real.exp (-(q.2.2 / σ ^ 2) * ‖q.2.1 - q.1‖ ^ 2)).stronglyMeasurable
  have hmeas_outer : StronglyMeasurable (fun p : E × ℝ ↦
      Real.exp (-p.2) * ∫ y, Real.exp (-(p.2 / σ ^ 2) * ‖p.1 - y‖ ^ 2) ∂μ₂) :=
    (by fun_prop : StronglyMeasurable fun p : E × ℝ ↦ Real.exp (-p.2)).mul
      hmeas_inner.integral_prod_left
  have hint_outer : Integrable (fun p : E × ℝ ↦
      Real.exp (-p.2) * ∫ y, Real.exp (-(p.2 / σ ^ 2) * ‖p.1 - y‖ ^ 2) ∂μ₂) (μ₁.prod ν₀) := by
    have hconst_exp : Integrable (fun p : E × ℝ ↦ μ₂.real Set.univ * Real.exp (-p.2))
        (μ₁.prod ν₀) :=
      Integrable.mul_prod (integrable_const (μ₂.real Set.univ)) (integrableOn_exp_neg_Ioi 0)
    refine hconst_exp.mono' hmeas_outer.aestronglyMeasurable ?_
    filter_upwards [hae_Ioi μ₁] with p ht_pos
    have hinner_bd : ‖∫ y, Real.exp (-(p.2 / σ ^ 2) * ‖p.1 - y‖ ^ 2) ∂μ₂‖ ≤ μ₂.real Set.univ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∀ y : E, ‖Real.exp (-(p.2 / σ ^ 2) * ‖p.1 - y‖ ^ 2)‖ ≤ 1 := fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg ht_pos.le (sq_nonneg σ))) (sq_nonneg _)
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const 1) (ae_of_all _ hle)).trans_eq (by simp)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hinner_bd (Real.exp_pos _).le
  have hswap := (integral_prod _ hint_outer).symm.trans (integral_prod_symm _ hint_outer)
  simp_rw [integral_const_mul] at hswap
  exact hswap

private lemma integrableOn_exp_doubleIntegral_gaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (σ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) *
      (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁)) (Set.Ioi (0 : ℝ)) := by
  have hmeas_inner : StronglyMeasurable (fun q : E × (E × ℝ) ↦
      Real.exp (-(q.2.2 / σ ^ 2) * ‖q.2.1 - q.1‖ ^ 2)) :=
    (by fun_prop : Measurable fun q : E × (E × ℝ) ↦
      Real.exp (-(q.2.2 / σ ^ 2) * ‖q.2.1 - q.1‖ ^ 2)).stronglyMeasurable
  have hmeas_top : StronglyMeasurable (fun t : ℝ ↦
      ∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) :=
    hmeas_inner.integral_prod_left.integral_prod_left
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (μ₁.real Set.univ * μ₂.real Set.univ)).mono'
    ((by fun_prop : StronglyMeasurable fun t : ℝ ↦ Real.exp (-t)).mul
      hmeas_top).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hle_xy : ∀ x y : E, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ≤ 1 := fun x y ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg ht_pos.le (sq_nonneg σ))) (sq_nonneg _))
  have hinner_bd (x : E) :
      (∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂) ≤ μ₂.real Set.univ :=
    (integral_mono_of_nonneg (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
      (integrable_const 1) (ae_of_all _ (hle_xy x))).trans_eq (by simp)
  have houter_nonneg : 0 ≤ ∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁ :=
    integral_nonneg fun x ↦ integral_nonneg fun y ↦ (Real.exp_pos _).le
  have houter_bd :
      (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂ ∂μ₁) ≤
        μ₁.real Set.univ * μ₂.real Set.univ := by
    have hm_yx : StronglyMeasurable (fun q : E × E ↦
        Real.exp (-(t / σ ^ 2) * ‖q.2 - q.1‖ ^ 2)) :=
      (by fun_prop : Measurable fun q : E × E ↦
        Real.exp (-(t / σ ^ 2) * ‖q.2 - q.1‖ ^ 2)).stronglyMeasurable
    have hint_x : Integrable (fun x : E ↦ ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ₂) μ₁ :=
      (integrable_const (μ₂.real Set.univ)).mono'
        hm_yx.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
          exact hinner_bd x)
    exact (integral_mono hint_x (integrable_const _) hinner_bd).trans_eq
      (by simp [smul_eq_mul])
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg houter_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right houter_bd (Real.exp_pos _).le

/-- **Laplace--Gaussian Fourier representation of population MMD for `rationalQuadraticKernel`.**
For any $\sigma \ne 0$ and any two finite Borel measures $\mu, \nu$ on a finite-dimensional real
inner-product space $E$,
$\mathrm{MMD}^2(\kappa_\sigma, \mu, \nu) = \int_{t \in (0, \infty)} e^{-t} \left(\int_E
\|\widehat{\mu}(\xi) - \widehat{\nu}(\xi)\|^2 \, d\gamma_{t/\sigma^2}(\xi)\right) dt$. -/
theorem populationMMDSq_rationalQuadraticKernel_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : σ ≠ 0) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    populationMMDSq (rationalQuadraticKernel σ) μ ν =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
        (∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂(gaussianKernelMeasure E (t / σ ^ 2))) := by
  rw [populationMMDSq_apply,
    doubleIntegral_rationalQuadraticKernel_eq_integral μ μ hσ,
    doubleIntegral_rationalQuadraticKernel_eq_integral ν ν hσ,
    doubleIntegral_rationalQuadraticKernel_eq_integral μ ν hσ]
  have h1 := integrableOn_exp_doubleIntegral_gaussian μ μ σ
  have h2 := integrableOn_exp_doubleIntegral_gaussian ν ν σ
  have h3 := integrableOn_exp_doubleIntegral_gaussian μ ν σ
  have h2_eq : (2 : ℝ) * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
      (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂ν ∂μ)) =
      ∫ t in Set.Ioi (0 : ℝ), 2 * (Real.exp (-t) *
        (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂ν ∂μ)) :=
    (integral_const_mul _ _).symm
  have h12 : IntegrableOn (fun t : ℝ ↦
      Real.exp (-t) * (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ ∂μ) +
      Real.exp (-t) * (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂ν ∂ν))
      (Set.Ioi 0) := h1.add h2
  rw [h2_eq, ← integral_add h1 h2, ← integral_sub h12 (h3.const_mul 2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hc_nonneg : 0 ≤ t / σ ^ 2 := div_nonneg ht_pos.le (sq_nonneg σ)
  rw [← populationMMDSq_gaussian_eq_integral μ ν hc_nonneg, populationMMDSq_apply]
  ring

/-- Nonnegativity of `populationMMDSq (rationalQuadraticKernel σ) μ ν` for all scales
$\sigma \in \mathbb{R}$ and all finite Borel measures $\mu, \nu$ on a finite-dimensional real
inner-product space $E$. -/
theorem populationMMDSq_rationalQuadraticKernel_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : ℝ) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ populationMMDSq (rationalQuadraticKernel σ) μ ν := by
  by_cases hσ : σ = 0
  · subst σ
    simp [populationMMDSq_apply, rationalQuadraticKernel_apply]
  · rw [populationMMDSq_rationalQuadraticKernel_eq_integral hσ μ ν]
    refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Characteristic property of the rational quadratic kernel.** If two finite Borel measures
$\mu, \nu$ on a finite-dimensional real inner-product space $E$ satisfy
$\mathrm{MMD}^2(\kappa_\sigma, \mu, \nu) = 0$ for some $\sigma \ne 0$, then $\mu = \nu$. -/
theorem eq_of_populationMMDSq_rationalQuadraticKernel_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : σ ≠ 0) {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmmd : populationMMDSq (rationalQuadraticKernel σ) μ ν = 0) :
    μ = ν := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) *
    ∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂(gaussianKernelMeasure E (t / σ ^ 2))
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have h1 := integrableOn_exp_doubleIntegral_gaussian μ μ σ
    have h2 := integrableOn_exp_doubleIntegral_gaussian ν ν σ
    have h3 := integrableOn_exp_doubleIntegral_gaussian μ ν σ
    have hg_eq : Set.EqOn g (fun t : ℝ ↦
        Real.exp (-t) * (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂μ ∂μ) +
        Real.exp (-t) * (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂ν ∂ν) -
        2 * (Real.exp (-t) * (∫ x, ∫ y, Real.exp (-(t / σ ^ 2) * ‖x - y‖ ^ 2) ∂ν ∂μ)))
        (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
      have hc : 0 ≤ t / σ ^ 2 := div_nonneg (Set.mem_Ioi.mp ht).le (sq_nonneg σ)
      change Real.exp (-t) *
        ∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂(gaussianKernelMeasure E (t / σ ^ 2)) = _
      rw [← populationMMDSq_gaussian_eq_integral μ ν hc, populationMMDSq_apply]
      ring
    exact ((h1.add h2).sub (h3.const_mul 2)).congr_fun hg_eq.symm measurableSet_Ioi
  have hg_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))] g :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hg_int_zero : (∫ t in Set.Ioi (0 : ℝ), g t) = 0 := by
    rw [← populationMMDSq_rationalQuadraticKernel_eq_integral hσ μ ν]
    exact hmmd
  have hg_ae_zero : g =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_int_zero
  have hex_t : ∃ t₀ ∈ Set.Ioi (0 : ℝ), g t₀ = 0 := by
    by_contra! hne
    have hnull : volume (Set.Ioi (0 : ℝ)) = 0 := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | g t ≠ 0} := fun t ht ↦ hne t ht
      have hae : (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) {t : ℝ | g t ≠ 0} = 0 :=
        ae_iff.mp hg_ae_zero
      rw [Measure.restrict_apply₀ (by measurability)] at hae
      exact measure_mono_null (Set.subset_inter hsub Set.Subset.rfl) hae
    simp [Real.volume_Ioi] at hnull
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := hex_t
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀_mem
  have hc₀_pos : 0 < t₀ / σ ^ 2 := div_pos ht₀_pos (sq_pos_of_ne_zero hσ)
  let γ₀ := gaussianKernelMeasure E (t₀ / σ ^ 2)
  have hinner_zero : (∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂γ₀) = 0 :=
    (mul_eq_zero.mp ht₀_zero).resolve_left (Real.exp_pos (-t₀)).ne'
  have hinner_int : Integrable (fun ξ : E ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) γ₀ := by
    refine (integrable_const ((μ.real Set.univ + ν.real Set.univ) ^ 2)).mono'
      (((continuous_charFun_finite μ).sub (continuous_charFun_finite ν)).norm.pow
        2).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le ξ) (norm_charFun_le ξ))
  have hae_sq_zero : (fun ξ : E ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) =ᵐ[γ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hinner_int).mp
      hinner_zero
  have hae_cf : charFun μ =ᵐ[γ₀] charFun ν := by
    filter_upwards [hae_sq_zero] with ξ hξ
    have hnorm0 : ‖charFun μ ξ - charFun ν ξ‖ = 0 := sq_eq_zero_iff.mp hξ
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hopen_γ₀ : γ₀.IsOpenPosMeasure := gaussianKernelMeasure_isOpenPosMeasure E hc₀_pos
  have hcf_eq : charFun μ = charFun ν :=
    Measure.eq_of_ae_eq hae_cf (continuous_charFun_finite μ) (continuous_charFun_finite ν)
  exact Measure.ext_of_charFun hcf_eq

/-- Characterization $\mathrm{MMD}^2(\kappa_\sigma, \mu, \nu) = 0 \iff \mu = \nu$ for finite
Borel measures on a finite-dimensional real inner-product space $E$. -/
theorem populationMMDSq_rationalQuadraticKernel_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : σ ≠ 0) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    populationMMDSq (rationalQuadraticKernel σ) μ ν = 0 ↔ μ = ν :=
  ⟨eq_of_populationMMDSq_rationalQuadraticKernel_eq_zero hσ,
    fun h ↦ h ▸ populationMMDSq_self _ _⟩

private lemma doubleIntegral_paperMixtureRQKernel_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (∫ x, ∫ y, paperMixtureRQKernel x y ∂μ₂ ∂μ₁) =
      ∑ q : Fin 4, ∫ x, ∫ y, rationalQuadraticKernel (paperScaleMixtureSigmas q) x y ∂μ₂ ∂μ₁ := by
  have hint_y (x : E) (q : Fin 4) :
      Integrable (fun y : E ↦ rationalQuadraticKernel (paperScaleMixtureSigmas q) x y) μ₂ :=
    (integrable_const (1 : ℝ)).mono'
      ((continuous_rationalQuadraticKernel (paperScaleMixtureSigmas q)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (rationalQuadraticKernel_nonneg _ x y)]
        exact rationalQuadraticKernel_le_one _ x y)
  have hint_x (q : Fin 4) :
      Integrable (fun x : E ↦
        ∫ y, rationalQuadraticKernel (paperScaleMixtureSigmas q) x y ∂μ₂) μ₁ := by
    refine (integrable_const (μ₂.real Set.univ)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have hm : StronglyMeasurable (fun p : E × E ↦
          rationalQuadraticKernel (paperScaleMixtureSigmas q) p.2 p.1) :=
        ((continuous_rationalQuadraticKernel (paperScaleMixtureSigmas q)).comp
          (continuous_snd.prodMk continuous_fst)).stronglyMeasurable
      exact hm.integral_prod_left.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ rationalQuadraticKernel_nonneg _ x y)]
      exact (integral_mono_of_nonneg (ae_of_all _ fun y ↦ rationalQuadraticKernel_nonneg _ x y)
        (integrable_const 1) (ae_of_all _ fun y ↦ rationalQuadraticKernel_le_one _ x y)).trans_eq
        (by simp)
  have hinner (x : E) :
      (∫ y, paperMixtureRQKernel x y ∂μ₂) =
        ∑ q : Fin 4, ∫ y, rationalQuadraticKernel (paperScaleMixtureSigmas q) x y ∂μ₂ := by
    simp_rw [paperMixtureRQKernel_apply]
    exact integral_finsetSum Finset.univ fun q _ ↦ hint_y x q
  simp_rw [hinner]
  exact integral_finsetSum Finset.univ fun q _ ↦ hint_x q

/-- Expansion of `populationMMDSq paperMixtureRQKernel μ ν` as the sum of the four scale
components. -/
theorem populationMMDSq_paperMixtureRQKernel_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    populationMMDSq paperMixtureRQKernel μ ν =
      ∑ q : Fin 4, populationMMDSq (rationalQuadraticKernel (paperScaleMixtureSigmas q)) μ ν := by
  rw [populationMMDSq_apply,
    doubleIntegral_paperMixtureRQKernel_eq_sum μ μ,
    doubleIntegral_paperMixtureRQKernel_eq_sum ν ν,
    doubleIntegral_paperMixtureRQKernel_eq_sum μ ν]
  simp_rw [populationMMDSq_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Nonnegativity of `populationMMDSq paperMixtureRQKernel μ ν` for finite Borel measures on any
finite-dimensional real inner-product space $E$. -/
theorem populationMMDSq_paperMixtureRQKernel_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ populationMMDSq paperMixtureRQKernel μ ν := by
  rw [populationMMDSq_paperMixtureRQKernel_eq_sum μ ν]
  exact Finset.sum_nonneg fun q _ ↦
    populationMMDSq_rationalQuadraticKernel_nonneg (paperScaleMixtureSigmas q) μ ν

/-- **Characteristic property of the paper's four-scale mixture kernel.** If two finite Borel
measures $\mu, \nu$ on a finite-dimensional real inner-product space $E$ (such as
`EuclideanSpace ℝ (Fin d)`) satisfy $\mathrm{MMD}^2(\kappa_{\mathrm{RQ}}, \mu, \nu) = 0$, then
$\mu = \nu$. -/
theorem eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmmd : populationMMDSq paperMixtureRQKernel μ ν = 0) :
    μ = ν := by
  rw [populationMMDSq_paperMixtureRQKernel_eq_sum μ ν] at hmmd
  have hcomp := (Finset.sum_eq_zero_iff_of_nonneg (fun q (_ : q ∈ Finset.univ) ↦
    populationMMDSq_rationalQuadraticKernel_nonneg (paperScaleMixtureSigmas q) μ ν)).mp
    hmmd 0 (Finset.mem_univ 0)
  exact eq_of_populationMMDSq_rationalQuadraticKernel_eq_zero
    (paperScaleMixtureSigmas_ne_zero 0) hcomp

/-- Characterization $\mathrm{MMD}^2(\kappa_{\mathrm{RQ}}, \mu, \nu) = 0 \iff \mu = \nu$ for
finite Borel measures on any finite-dimensional real inner-product space $E$. -/
theorem populationMMDSq_paperMixtureRQKernel_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    populationMMDSq paperMixtureRQKernel μ ν = 0 ↔ μ = ν :=
  ⟨eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero,
    fun h ↦ h ▸ populationMMDSq_self _ _⟩

end RationalQuadraticAndMixture

end Papers.arxiv_2605_14405
