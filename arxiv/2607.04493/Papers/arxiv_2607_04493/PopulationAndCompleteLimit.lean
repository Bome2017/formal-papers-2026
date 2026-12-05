module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2607_04493.EmpiricalProjection
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Population Transfer Limit and Complete-Basis Convergence

This module formalizes Equation (26) (`\label{eq:CSA_population_transfer}`), Proposition 3
(`\label{prop:infinite_data_transfer_projection}`), and Proposition 4
(`\label{prop:complete_basis_composition_convergence}`) in Appendix H of Godara, Tay, and
Mattar, *"Beyond DSA: Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`).

## Main declarations

* `Papers.«arxiv-2607.04493».populationGramMatrix`,
  `Papers.«arxiv-2607.04493».populationCrossVector`,
  `Papers.«arxiv-2607.04493».populationCrossMatrix`,
  `Papers.«arxiv-2607.04493».populationTransferRow`,
  `Papers.«arxiv-2607.04493».populationTransferMatrix`,
  `Papers.«arxiv-2607.04493».populationRowLoss`,
  `Papers.«arxiv-2607.04493».populationMeanSqLoss`: population counterparts over $(X, \mu_X)$
  (`\label{eq:CSA_population_transfer}`).
* `Papers.«arxiv-2607.04493».population_residual_orthogonal_dictSpan`,
  `Papers.«arxiv-2607.04493».populationMeanSqLoss_ge`,
  `Papers.«arxiv-2607.04493».populationMeanSqLoss_eq_iff`,
  `Papers.«arxiv-2607.04493».populationProjection_unique`,
  `Papers.«arxiv-2607.04493».populationTransferMatrix_mulVec_orthogonal`: Proposition 3,
  orthogonal projection and operator-matrix characterization.
* `Papers.«arxiv-2607.04493».tendsto_empiricalTransferMatrix_ae`,
  `Papers.«arxiv-2607.04493».tendsto_empiricalTransferMatrix_frobenius_ae`,
  `Papers.«arxiv-2607.04493».tendsto_empiricalTransferMatrix_norm_ae`: Proposition 3,
  almost-sure convergence $P_{\theta,M} \to P_\theta$ in any finite-dimensional matrix norm.
* `Papers.«arxiv-2607.04493».projectedOperator`,
  `Papers.«arxiv-2607.04493».norm_projectedOperator_sub_le`,
  `Papers.«arxiv-2607.04493».tendsto_norm_projectedOperator_sub`,
  `Papers.«arxiv-2607.04493».tendsto_projectedOperator_sot`,
  `Papers.«arxiv-2607.04493».HasBoundedPullback`,
  `Papers.«arxiv-2607.04493».compositionCLMOfHasBoundedPullback`,
  `Papers.«arxiv-2607.04493».tendsto_projectedComposition_sot`: Proposition 4
  (`\label{prop:complete_basis_composition_convergence}`), strong operator convergence
  $\Pi_m^X \mathcal{C}_{h_\theta} \Pi_n^Y \to \mathcal{C}_{h_\theta}$ as $m, n \to \infty$.

## Source correspondence

* Equation (26) (`\label{eq:CSA_population_transfer}`) $\leftrightarrow$
  `populationMeanSqLoss`, `populationTransferMatrix`.
* Proposition 3 (`\label{prop:infinite_data_transfer_projection}`) $\leftrightarrow$
  `population_residual_orthogonal_dictSpan`, `populationMeanSqLoss_ge`,
  `populationMeanSqLoss_eq_iff`, `populationProjection_unique`,
  `populationTransferMatrix_mulVec_orthogonal`, `tendsto_empiricalTransferMatrix_ae`,
  `tendsto_empiricalTransferMatrix_frobenius_ae`, `tendsto_empiricalTransferMatrix_norm_ae`.
* Proposition 4 (`\label{prop:complete_basis_composition_convergence}`) $\leftrightarrow$
  `norm_projectedOperator_sub_le`, `tendsto_norm_projectedOperator_sub`,
  `tendsto_projectedOperator_sot`, `tendsto_projectedComposition_sot`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix InnerProductSpace ENNReal

namespace Papers.arxiv_2607_04493

/-! ### 1. Population Gram Matrix, Transfer Matrix, and Proposition 3 Part A -/

/-- The population Gram matrix
$G_\Phi = \int_X \Phi(z)\Phi(z)^\top\,d\mu_X(z) \in \mathbb{R}^{m\times m}$
(Proposition 3, `\label{prop:infinite_data_transfer_projection}`). -/
noncomputable def populationGramMatrix {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ ∫ z, Φ z i * Φ z k ∂μ_X

theorem populationGramMatrix_def {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ) :
    populationGramMatrix μ_X Φ = Matrix.of fun i k ↦ ∫ z, Φ z i * Φ z k ∂μ_X := by
  rfl

@[simp, grind =]
theorem populationGramMatrix_apply {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ) (i k : Fin m) :
    populationGramMatrix μ_X Φ i k = ∫ z, Φ z i * Φ z k ∂μ_X := by
  rfl

/-- The population Gram matrix $G_\Phi$ is symmetric. -/
@[simp]
theorem populationGramMatrix_transpose {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ) :
    (populationGramMatrix μ_X Φ)ᵀ = populationGramMatrix μ_X Φ := by
  ext i k
  simp [mul_comm]

/-- The $j$-th population cross-covariance vector
$\int_X \Phi(z)\psi_j(h(z))\,d\mu_X(z) \in \mathbb{R}^m$
(Proposition 3, `\label{prop:infinite_data_transfer_projection}`). -/
noncomputable def populationCrossVector {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) : Fin m → ℝ :=
  fun i ↦ ∫ z, Φ z i * Ψ (h z) j ∂μ_X

theorem populationCrossVector_def {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) :
    populationCrossVector μ_X Φ Ψ h j = fun i ↦ ∫ z, Φ z i * Ψ (h z) j ∂μ_X := by
  rfl

@[simp, grind =]
theorem populationCrossVector_apply {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) (i : Fin m) :
    populationCrossVector μ_X Φ Ψ h j i = ∫ z, Φ z i * Ψ (h z) j ∂μ_X := by
  rfl

/-- The population cross-covariance matrix
$\int_X \Phi(z)\Psi(h(z))^\top\,d\mu_X(z) \in \mathbb{R}^{m\times n}$. -/
noncomputable def populationCrossMatrix {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ populationCrossVector μ_X Φ Ψ h j i

theorem populationCrossMatrix_def {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) :
    populationCrossMatrix μ_X Φ Ψ h =
      Matrix.of fun i j ↦ populationCrossVector μ_X Φ Ψ h j i := by
  rfl

@[simp, grind =]
theorem populationCrossMatrix_apply {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (i : Fin m) (j : Fin n) :
    populationCrossMatrix μ_X Φ Ψ h i j = populationCrossVector μ_X Φ Ψ h j i := by
  rfl

/-- The $j$-th row $p_j = G_\Phi^{-1} \int_X \Phi(z)\psi_j(h(z))\,d\mu_X(z)$ of the population
CSA transfer matrix $P_\theta$ (proof of Proposition 3,
`\label{prop:infinite_data_transfer_projection}`). -/
noncomputable def populationTransferRow {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) : Fin m → ℝ :=
  (populationGramMatrix μ_X Φ)⁻¹.mulVec (populationCrossVector μ_X Φ Ψ h j)

theorem populationTransferRow_def {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) :
    populationTransferRow μ_X Φ Ψ h j =
      (populationGramMatrix μ_X Φ)⁻¹.mulVec (populationCrossVector μ_X Φ Ψ h j) := by
  rfl

/-- The population CSA basis-transfer matrix $P_\theta \in \mathbb{R}^{n\times m}$
(Equation (26), `\label{eq:CSA_population_transfer}`,
`\label{prop:infinite_data_transfer_projection}`). -/
noncomputable def populationTransferMatrix {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ populationTransferRow μ_X Φ Ψ h j i

theorem populationTransferMatrix_def {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) :
    populationTransferMatrix μ_X Φ Ψ h =
      Matrix.of fun j i ↦ populationTransferRow μ_X Φ Ψ h j i := by
  rfl

@[simp, grind =]
theorem populationTransferMatrix_apply {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) (i : Fin m) :
    populationTransferMatrix μ_X Φ Ψ h j i = populationTransferRow μ_X Φ Ψ h j i := by
  rfl

/-- The population row least-squares loss
$\int_X (\psi_j(h(z)) - p^\top \Phi(z))^2\,d\mu_X(z)$ for the $j$-th target observable. -/
noncomputable def populationRowLoss {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) (p : Fin m → ℝ) : ℝ :=
  ∫ z, (Ψ (h z) j - dotProduct p (Φ z)) ^ 2 ∂μ_X

theorem populationRowLoss_def {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (j : Fin n) (p : Fin m → ℝ) :
    populationRowLoss μ_X Φ Ψ h j p =
      ∫ z, (Ψ (h z) j - dotProduct p (Φ z)) ^ 2 ∂μ_X := by
  rfl

/-- The full population CSA least-squares objective
$\int_X \|\Psi(h(z)) - P\Phi(z)\|_2^2\,d\mu_X(z)$
(Equation (26), `\label{eq:CSA_population_transfer}`). -/
noncomputable def populationMeanSqLoss {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (P : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∫ z, (∑ j : Fin n, (Ψ (h z) j - P.mulVec (Φ z) j) ^ 2) ∂μ_X

theorem populationMeanSqLoss_def {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ)
    (h : X → Y) (P : Matrix (Fin n) (Fin m) ℝ) :
    populationMeanSqLoss μ_X Φ Ψ h P =
      ∫ z, (∑ j : Fin n, (Ψ (h z) j - P.mulVec (Φ z) j) ^ 2) ∂μ_X := by
  rfl

/-- Normal equation for the $j$-th population transfer row: when $G_\Phi$ is invertible,
$G_\Phi p_j$ equals the population cross-covariance vector. -/
theorem populationGramMatrix_mulVec_populationTransferRow {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det) (j : Fin n) :
    (populationGramMatrix μ_X Φ).mulVec (populationTransferRow μ_X Φ Ψ h j) =
      populationCrossVector μ_X Φ Ψ h j := by
  rw [populationTransferRow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG,
    Matrix.one_mulVec]

/-- Square-integrability of dictionary functions implies square-integrability of any dictionary
reconstruction `reconstructObs Φ p`. -/
theorem memLp_reconstructObs {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X) (p : Fin m → ℝ) :
    MemLp (reconstructObs Φ p) 2 μ_X := by
  have h_eq : reconstructObs Φ p = fun z ↦ ∑ i : Fin m, p i * Φ z i := by
    ext z
    simp [dotProduct]
  rw [h_eq]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (hΦ i).const_mul (p i)

/-- The integral of the product of a dictionary element and a dictionary reconstruction equals
the action of `populationGramMatrix μ_X Φ`. -/
theorem integral_mul_reconstructObs {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ)
    (hΦ : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X)
    (i : Fin m) (p : Fin m → ℝ) :
    ∫ z, Φ z i * reconstructObs Φ p z ∂μ_X =
      (populationGramMatrix μ_X Φ).mulVec p i := by
  have h_eq : (fun z ↦ Φ z i * reconstructObs Φ p z) =
      fun z ↦ ∑ k : Fin m, (Φ z i * Φ z k) * p k := by
    ext z
    simp only [reconstructObs_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h_eq, integral_finsetSum Finset.univ fun k _ ↦ (hΦ i k).mul_const (p k)]
  simp only [Matrix.mulVec, dotProduct, populationGramMatrix_apply, integral_mul_const]

/-- The integral of the product of two dictionary reconstructions is the quadratic form defined
by `populationGramMatrix μ_X Φ`. -/
theorem integral_reconstructObs_mul_reconstructObs {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ)
    (hΦ : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X)
    (p q : Fin m → ℝ) :
    ∫ z, reconstructObs Φ p z * reconstructObs Φ q z ∂μ_X =
      dotProduct p ((populationGramMatrix μ_X Φ).mulVec q) := by
  have h_int_row (i : Fin m) : Integrable (fun z ↦ Φ z i * reconstructObs Φ q z) μ_X := by
    have h_eq : (fun z ↦ Φ z i * reconstructObs Φ q z) =
        fun z ↦ ∑ k : Fin m, (Φ z i * Φ z k) * q k := by
      ext z
      simp only [reconstructObs_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hΦ i k).mul_const (q k)
  have h_eq : (fun z ↦ reconstructObs Φ p z * reconstructObs Φ q z) =
      fun z ↦ ∑ i : Fin m, p i * (Φ z i * reconstructObs Φ q z) := by
    ext z
    simp only [reconstructObs_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_eq, integral_finsetSum Finset.univ fun i _ ↦ (h_int_row i).const_mul (p i)]
  simp only [dotProduct, integral_const_mul, integral_mul_reconstructObs μ_X Φ hΦ]

/-- **Proposition 3, Part A** (`\label{prop:infinite_data_transfer_projection}`): for every
$j \in \mathrm{Fin}\, n$ and every dictionary element $\phi_i$, the population residual
$\psi_j \circ h - p_j^\top \Phi$ is $L^2(\mu_X)$-orthogonal to $\phi_i$. -/
theorem population_residual_orthogonal {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X)
    (hΦΨ : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) μ_X)
    (j : Fin n) (i : Fin m) :
    ∫ z, (Ψ (h z) j - reconstructObs Φ (populationTransferRow μ_X Φ Ψ h j) z) * Φ z i ∂μ_X = 0 := by
  let p_j := populationTransferRow μ_X Φ Ψ h j
  have h_int_rec : Integrable (fun z ↦ Φ z i * reconstructObs Φ p_j z) μ_X := by
    have h_eq : (fun z ↦ Φ z i * reconstructObs Φ p_j z) =
        fun z ↦ ∑ k : Fin m, (Φ z i * Φ z k) * p_j k := by
      ext z
      simp only [reconstructObs_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hΦ i k).mul_const (p_j k)
  have h_split :
      (fun z ↦ (Ψ (h z) j - reconstructObs Φ p_j z) * Φ z i) =
        fun z ↦ Φ z i * Ψ (h z) j - Φ z i * reconstructObs Φ p_j z := by
    ext z
    ring
  rw [h_split, integral_sub (hΦΨ i j) h_int_rec,
    integral_mul_reconstructObs μ_X Φ hΦ i p_j]
  have h_norm := congr_fun (populationGramMatrix_mulVec_populationTransferRow μ_X Φ Ψ h hG j) i
  rw [h_norm, populationCrossVector_apply, sub_self]

/-- **Proposition 3, Part A** (`\label{prop:infinite_data_transfer_projection}`): for every
$j \in \mathrm{Fin}\, n$ and every $g \in V_\Phi = \mathrm{dictSpan}\,\Phi$, the
population residual $\psi_j \circ h - \sum_{i=1}^m (P_\theta)_{ji} \phi_i$ is
$L^2(\mu_X)$-orthogonal to $g$. Thus
$\sum_{i=1}^m (P_\theta)_{ji} \phi_i = \Pi_\Phi^{\mu_X} \mathcal{C}_h \psi_j$. -/
theorem population_residual_orthogonal_dictSpan {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X)
    (hΦΨ : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) μ_X)
    (j : Fin n) {g : X → ℝ} (hg : g ∈ dictSpan Φ) :
    ∫ z, (Ψ (h z) j - reconstructObs Φ (populationTransferRow μ_X Φ Ψ h j) z) * g z ∂μ_X = 0 := by
  rcases (mem_dictSpan_iff Φ g).mp hg with ⟨q, rfl⟩
  let r : X → ℝ := fun z ↦ Ψ (h z) j - reconstructObs Φ (populationTransferRow μ_X Φ Ψ h j) z
  have h_int_r (i : Fin m) : Integrable (fun z ↦ r z * Φ z i) μ_X := by
    let p_j := populationTransferRow μ_X Φ Ψ h j
    have h_int_rec : Integrable (fun z ↦ Φ z i * reconstructObs Φ p_j z) μ_X := by
      have h_eq : (fun z ↦ Φ z i * reconstructObs Φ p_j z) =
          fun z ↦ ∑ k : Fin m, (Φ z i * Φ z k) * p_j k := by
        ext z
        simp only [reconstructObs_apply, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [h_eq]
      exact integrable_finsetSum Finset.univ fun k _ ↦ (hΦ i k).mul_const (p_j k)
    have h_split : (fun z ↦ r z * Φ z i) =
        fun z ↦ Φ z i * Ψ (h z) j - Φ z i * reconstructObs Φ p_j z := by
      ext z
      dsimp [r]
      ring
    rw [h_split]
    exact (hΦΨ i j).sub h_int_rec
  have h_eq : (fun z ↦ r z * reconstructObs Φ q z) =
      fun z ↦ ∑ i : Fin m, q i * (r z * Φ z i) := by
    ext z
    simp only [reconstructObs_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_eq, integral_finsetSum Finset.univ fun i _ ↦ (h_int_r i).const_mul (q i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, population_residual_orthogonal μ_X Φ Ψ h hG hΦ hΦΨ j i, mul_zero]

/-- The quadratic form of `populationGramMatrix μ_X Φ` is nonnegative. -/
theorem populationGramMatrix_quad_nonneg {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ)
    (hΦ : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X) (d : Fin m → ℝ) :
    0 ≤ dotProduct d ((populationGramMatrix μ_X Φ).mulVec d) := by
  rw [← integral_reconstructObs_mul_reconstructObs μ_X Φ hΦ d d]
  exact integral_nonneg fun z ↦ mul_self_nonneg (reconstructObs Φ d z)

/-- When `populationGramMatrix μ_X Φ` is invertible, its quadratic form vanishes if and only if
the vector vanishes. -/
theorem populationGramMatrix_quad_eq_zero_iff {X : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m : ℕ} (Φ : X → Fin m → ℝ)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X) (d : Fin m → ℝ) :
    dotProduct d ((populationGramMatrix μ_X Φ).mulVec d) = 0 ↔ d = 0 := by
  have hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X :=
    fun i k ↦ (hΦ i).integrable_mul (hΦ k)
  constructor
  · intro hd
    rw [← integral_reconstructObs_mul_reconstructObs μ_X Φ hΦ_int d d] at hd
    have h_rec_L2 : MemLp (reconstructObs Φ d) 2 μ_X := memLp_reconstructObs μ_X Φ hΦ d
    have h_int_sq : Integrable (fun z ↦ reconstructObs Φ d z * reconstructObs Φ d z) μ_X :=
      h_rec_L2.integrable_mul h_rec_L2
    have h_ae_sq : (fun z ↦ reconstructObs Φ d z * reconstructObs Φ d z) =ᵐ[μ_X] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ mul_self_nonneg _) h_int_sq).mp hd
    have h_ae : reconstructObs Φ d =ᵐ[μ_X] 0 := by
      filter_upwards [h_ae_sq] with z hz
      exact mul_self_eq_zero.mp hz
    have hmul0 : (populationGramMatrix μ_X Φ).mulVec d = 0 := by
      ext i
      rw [← integral_mul_reconstructObs μ_X Φ hΦ_int i d]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h_ae] with z hz
      simp at hz
      simp [hz]
    calc
      d = ((populationGramMatrix μ_X Φ)⁻¹ * populationGramMatrix μ_X Φ).mulVec d := by
        rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
      _ = (populationGramMatrix μ_X Φ)⁻¹.mulVec ((populationGramMatrix μ_X Φ).mulVec d) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [hmul0]
  · rintro rfl
    simp

/-- Pythagorean decomposition of the population row least-squares loss around
`populationTransferRow μ_X Φ Ψ h j`. -/
theorem populationRowLoss_eq_add_quad {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (j : Fin n) (p : Fin m → ℝ) :
    populationRowLoss μ_X Φ Ψ h j p =
      populationRowLoss μ_X Φ Ψ h j (populationTransferRow μ_X Φ Ψ h j) +
        dotProduct (p - populationTransferRow μ_X Φ Ψ h j)
          ((populationGramMatrix μ_X Φ).mulVec (p - populationTransferRow μ_X Φ Ψ h j)) := by
  have hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X :=
    fun i k ↦ (hΦ i).integrable_mul (hΦ k)
  have hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) μ_X :=
    fun i j' ↦ (hΦ i).integrable_mul (hΨ j')
  let p_star := populationTransferRow μ_X Φ Ψ h j
  let r : X → ℝ := fun z ↦ Ψ (h z) j - reconstructObs Φ p_star z
  let δ : X → ℝ := reconstructObs Φ (p - p_star)
  have hr_L2 : MemLp r 2 μ_X := (hΨ j).sub (memLp_reconstructObs μ_X Φ hΦ p_star)
  have hδ_L2 : MemLp δ 2 μ_X := memLp_reconstructObs μ_X Φ hΦ (p - p_star)
  have hr2_int : Integrable (fun z ↦ r z ^ 2) μ_X := by
    have hmul : Integrable (fun z ↦ r z * r z) μ_X := hr_L2.integrable_mul hr_L2
    simpa only [sq] using hmul
  have hδ2_int : Integrable (fun z ↦ δ z ^ 2) μ_X := by
    have hmul : Integrable (fun z ↦ δ z * δ z) μ_X := hδ_L2.integrable_mul hδ_L2
    simpa only [sq] using hmul
  have hrδ_int : Integrable (fun z ↦ r z * δ z) μ_X := hr_L2.integrable_mul hδ_L2
  have horth : ∫ z, r z * δ z ∂μ_X = 0 :=
    population_residual_orthogonal_dictSpan μ_X Φ Ψ h hG hΦ_int hΦΨ_int j
      (reconstructObs_mem_dictSpan Φ (p - p_star))
  have hquad : ∫ z, δ z ^ 2 ∂μ_X =
      dotProduct (p - p_star) ((populationGramMatrix μ_X Φ).mulVec (p - p_star)) := by
    simpa only [sq] using
      integral_reconstructObs_mul_reconstructObs μ_X Φ hΦ_int (p - p_star) (p - p_star)
  have h_pt : (fun z ↦ (Ψ (h z) j - dotProduct p (Φ z)) ^ 2) =
      fun z ↦ (r z ^ 2 - 2 * (r z * δ z)) + δ z ^ 2 := by
    ext z
    have hsub : dotProduct (p - p_star) (Φ z) = dotProduct p (Φ z) - dotProduct p_star (Φ z) :=
      sub_dotProduct p p_star (Φ z)
    simp only [r, δ, reconstructObs_apply, hsub]
    ring
  rw [populationRowLoss_def, h_pt]
  have h_add :
      ∫ z, (r z ^ 2 - 2 * (r z * δ z)) + δ z ^ 2 ∂μ_X =
        ∫ z, (r z ^ 2 - 2 * (r z * δ z)) ∂μ_X + ∫ z, δ z ^ 2 ∂μ_X :=
    integral_add (hr2_int.sub (hrδ_int.const_mul 2)) hδ2_int
  have h_sub :
      ∫ z, r z ^ 2 - 2 * (r z * δ z) ∂μ_X =
        ∫ z, r z ^ 2 ∂μ_X - ∫ z, 2 * (r z * δ z) ∂μ_X :=
    integral_sub hr2_int (hrδ_int.const_mul 2)
  have hr_eq : (fun z ↦ r z ^ 2) =
      fun z ↦ (Ψ (h z) j - dotProduct p_star (Φ z)) ^ 2 := by
    ext z
    simp only [r, reconstructObs_apply]
  rw [h_add, h_sub, integral_const_mul, horth, hquad, mul_zero, sub_zero, hr_eq,
    ← populationRowLoss_def]

/-- `populationTransferRow μ_X Φ Ψ h j` minimizes `populationRowLoss μ_X Φ Ψ h j`. -/
theorem populationRowLoss_ge {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (j : Fin n) (p : Fin m → ℝ) :
    populationRowLoss μ_X Φ Ψ h j (populationTransferRow μ_X Φ Ψ h j) ≤
      populationRowLoss μ_X Φ Ψ h j p := by
  have hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X :=
    fun i k ↦ (hΦ i).integrable_mul (hΦ k)
  rw [populationRowLoss_eq_add_quad μ_X Φ Ψ h hG hΦ hΨ j p]
  linarith [populationGramMatrix_quad_nonneg μ_X Φ hΦ_int (p - populationTransferRow μ_X Φ Ψ h j)]

/-- `populationTransferRow μ_X Φ Ψ h j` is the unique minimizer of
`populationRowLoss μ_X Φ Ψ h j`. -/
theorem populationRowLoss_eq_iff {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (j : Fin n) (p : Fin m → ℝ) :
    populationRowLoss μ_X Φ Ψ h j p =
      populationRowLoss μ_X Φ Ψ h j (populationTransferRow μ_X Φ Ψ h j) ↔
        p = populationTransferRow μ_X Φ Ψ h j := by
  rw [populationRowLoss_eq_add_quad μ_X Φ Ψ h hG hΦ hΨ j p, add_eq_left,
    populationGramMatrix_quad_eq_zero_iff μ_X Φ hG hΦ, sub_eq_zero]

/-- Uniqueness of the population $L^2(\mu_X)$-orthogonal projection onto `dictSpan Φ` when
$G_\Phi$ is invertible. -/
theorem populationProjection_unique {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (j : Fin n) {g : X → ℝ} (hg : g ∈ dictSpan Φ)
    (horth : ∀ w ∈ dictSpan Φ, ∫ z, (Ψ (h z) j - g z) * w z ∂μ_X = 0) :
    g = reconstructObs Φ (populationTransferRow μ_X Φ Ψ h j) := by
  rcases (mem_dictSpan_iff Φ g).mp hg with ⟨p, rfl⟩
  have hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X :=
    fun i k ↦ (hΦ i).integrable_mul (hΦ k)
  have hΦΨ_int : ∀ i j', Integrable (fun z ↦ Φ z i * Ψ (h z) j') μ_X :=
    fun i j' ↦ (hΦ i).integrable_mul (hΨ j')
  let p_star := populationTransferRow μ_X Φ Ψ h j
  let δ := reconstructObs Φ (p - p_star)
  have hδ_mem : δ ∈ dictSpan Φ := reconstructObs_mem_dictSpan Φ (p - p_star)
  have h1 := horth δ hδ_mem
  have h2 := population_residual_orthogonal_dictSpan μ_X Φ Ψ h hG hΦ_int hΦΨ_int j hδ_mem
  have h_int1 : Integrable (fun z ↦ (Ψ (h z) j - reconstructObs Φ p_star z) * δ z) μ_X :=
    ((hΨ j).sub (memLp_reconstructObs μ_X Φ hΦ p_star)).integrable_mul
      (memLp_reconstructObs μ_X Φ hΦ (p - p_star))
  have h_int2 : Integrable (fun z ↦ (Ψ (h z) j - reconstructObs Φ p z) * δ z) μ_X :=
    ((hΨ j).sub (memLp_reconstructObs μ_X Φ hΦ p)).integrable_mul
      (memLp_reconstructObs μ_X Φ hΦ (p - p_star))
  have h_eq_fn : (fun z ↦ δ z * δ z) =
      fun z ↦ (Ψ (h z) j - reconstructObs Φ p_star z) * δ z -
        (Ψ (h z) j - reconstructObs Φ p z) * δ z := by
    ext z
    simp only [δ, reconstructObs_apply, sub_dotProduct]
    ring
  have hquad : dotProduct (p - p_star) ((populationGramMatrix μ_X Φ).mulVec (p - p_star)) = 0 := by
    rw [← integral_reconstructObs_mul_reconstructObs μ_X Φ hΦ_int (p - p_star) (p - p_star)]
    change ∫ z, δ z * δ z ∂μ_X = 0
    rw [h_eq_fn, integral_sub h_int1 h_int2, h2, h1, sub_zero]
  rw [populationGramMatrix_quad_eq_zero_iff μ_X Φ hG hΦ] at hquad
  rw [sub_eq_zero.mp hquad]

/-- Operator-matrix characterization in Proposition 3
(`\label{prop:infinite_data_transfer_projection}`): $P_\theta$ is the row-coefficient matrix of
the population projected composition operator
$\Pi_\Phi^{\mu_X} \mathcal{C}_h|_{V_\Psi} : V_\Psi \to V_\Phi$. -/
theorem populationTransferMatrix_mulVec_orthogonal {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (q : Fin n → ℝ) {g : X → ℝ} (hg : g ∈ dictSpan Φ) :
    ∫ z, (reconstructObs Ψ q (h z) -
        reconstructObs Φ ((populationTransferMatrix μ_X Φ Ψ h)ᵀ.mulVec q) z) * g z ∂μ_X = 0 := by
  rcases (mem_dictSpan_iff Φ g).mp hg with ⟨r, rfl⟩
  have hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) μ_X :=
    fun i k ↦ (hΦ i).integrable_mul (hΦ k)
  have hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) μ_X :=
    fun i j ↦ (hΦ i).integrable_mul (hΨ j)
  have h_lin :
      (fun z ↦ (reconstructObs Ψ q (h z) -
        reconstructObs Φ ((populationTransferMatrix μ_X Φ Ψ h)ᵀ.mulVec q) z) *
          reconstructObs Φ r z) =
        fun z ↦ ∑ j : Fin n, q j *
          ((Ψ (h z) j - reconstructObs Φ (populationTransferRow μ_X Φ Ψ h j) z) *
            reconstructObs Φ r z) := by
    ext z
    simp only [reconstructObs_apply, dotProduct, Matrix.mulVec_transpose, Matrix.vecMul,
      populationTransferMatrix_apply]
    have hswap :
        ∑ i : Fin m, (∑ j : Fin n, q j * populationTransferRow μ_X Φ Ψ h j i) * Φ z i =
          ∑ j : Fin n, q j * ∑ i : Fin m, populationTransferRow μ_X Φ Ψ h j i * Φ z i := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hswap, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h_int (j : Fin n) :
      Integrable (fun z ↦ q j *
        ((Ψ (h z) j - reconstructObs Φ (populationTransferRow μ_X Φ Ψ h j) z) *
          reconstructObs Φ r z)) μ_X := by
    refine Integrable.const_mul ?_ (q j)
    exact ((hΨ j).sub (memLp_reconstructObs μ_X Φ hΦ _)).integrable_mul
      (memLp_reconstructObs μ_X Φ hΦ r)
  rw [h_lin, integral_finsetSum Finset.univ fun j _ ↦ h_int j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul,
    population_residual_orthogonal_dictSpan μ_X Φ Ψ h hG hΦ_int hΦΨ_int j
      (reconstructObs_mem_dictSpan Φ r), mul_zero]

/-- The full population CSA least-squares objective separates into the sum of population row
losses over $j \in \mathrm{Fin}\, n$. -/
theorem populationMeanSqLoss_eq_sum_populationRowLoss {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    populationMeanSqLoss μ_X Φ Ψ h P =
      ∑ j : Fin n, populationRowLoss μ_X Φ Ψ h j (P j) := by
  have h_int (j : Fin n) : Integrable (fun z ↦ (Ψ (h z) j - P.mulVec (Φ z) j) ^ 2) μ_X := by
    have h_L2 : MemLp (fun z ↦ Ψ (h z) j - reconstructObs Φ (P j) z) 2 μ_X :=
      (hΨ j).sub (memLp_reconstructObs μ_X Φ hΦ (P j))
    have h_sq : Integrable (fun z ↦ (Ψ (h z) j - reconstructObs Φ (P j) z) ^ 2) μ_X := by
      have h_mul : Integrable (fun z ↦
          (Ψ (h z) j - reconstructObs Φ (P j) z) *
            (Ψ (h z) j - reconstructObs Φ (P j) z)) μ_X :=
        h_L2.integrable_mul h_L2
      simpa only [sq] using h_mul
    simpa only [Matrix.mulVec, reconstructObs_apply] using h_sq
  rw [populationMeanSqLoss_def, integral_finsetSum Finset.univ fun j _ ↦ h_int j]
  rfl

/-- `populationTransferMatrix μ_X Φ Ψ h` minimizes `populationMeanSqLoss μ_X Φ Ψ h`
(Equation (26), `\label{eq:CSA_population_transfer}`). -/
theorem populationMeanSqLoss_ge {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    populationMeanSqLoss μ_X Φ Ψ h (populationTransferMatrix μ_X Φ Ψ h) ≤
      populationMeanSqLoss μ_X Φ Ψ h P := by
  rw [populationMeanSqLoss_eq_sum_populationRowLoss μ_X Φ Ψ h hΦ hΨ,
    populationMeanSqLoss_eq_sum_populationRowLoss μ_X Φ Ψ h hΦ hΨ]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact populationRowLoss_ge μ_X Φ Ψ h hG hΦ hΨ j (P j)

/-- `populationTransferMatrix μ_X Φ Ψ h` is the unique minimizer of `populationMeanSqLoss μ_X Φ Ψ h`
when $G_\Phi$ is invertible (`\label{eq:CSA_population_transfer}`,
`\label{prop:infinite_data_transfer_projection}`). -/
theorem populationMeanSqLoss_eq_iff {X Y : Type*} [MeasurableSpace X]
    (μ_X : Measure X) {m n : ℕ} (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hG : IsUnit (populationGramMatrix μ_X Φ).det)
    (hΦ : ∀ i, MemLp (fun z ↦ Φ z i) 2 μ_X)
    (hΨ : ∀ j, MemLp (fun z ↦ Ψ (h z) j) 2 μ_X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    populationMeanSqLoss μ_X Φ Ψ h P =
      populationMeanSqLoss μ_X Φ Ψ h (populationTransferMatrix μ_X Φ Ψ h) ↔
        P = populationTransferMatrix μ_X Φ Ψ h := by
  constructor
  · intro h_eq
    rw [populationMeanSqLoss_eq_sum_populationRowLoss μ_X Φ Ψ h hΦ hΨ,
      populationMeanSqLoss_eq_sum_populationRowLoss μ_X Φ Ψ h hΦ hΨ] at h_eq
    have h_row : ∀ j : Fin n,
        populationRowLoss μ_X Φ Ψ h j (P j) =
          populationRowLoss μ_X Φ Ψ h j (populationTransferRow μ_X Φ Ψ h j) := by
      have h_diff :
          ∑ j : Fin n,
            (populationRowLoss μ_X Φ Ψ h j (P j) -
              populationRowLoss μ_X Φ Ψ h j (populationTransferRow μ_X Φ Ψ h j)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact h_eq
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        sub_nonneg.mpr (populationRowLoss_ge μ_X Φ Ψ h hG hΦ hΨ j' (P j'))).mp h_diff j
        (Finset.mem_univ j)
      exact sub_eq_zero.mp hj
    ext j i
    have hj := (populationRowLoss_eq_iff μ_X Φ Ψ h hG hΦ hΨ j (P j)).mp (h_row j)
    exact congr_fun hj i
  · rintro rfl
    rfl

/-! ### 2. Proposition 3, Part B: Almost-Sure Convergence $P_{\theta,M} \to P_\theta$ -/

/-- Auxiliary strong law of large numbers for an integrable observable $f : X \to \mathbb{R}$
along i.i.d. samples $x : \mathbb{N} \to \Omega \to X$ with law
$\mu_X = \mathrm{Measure.map}\,(x_0)\,\mu_\Omega$. -/
theorem tendsto_empiricalMean_ae {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μΩ : Measure Ω} {x : ℕ → Ω → X}
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    {f : X → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f (Measure.map (x 0) μΩ)) :
    ∀ᵐ ω ∂μΩ,
      Tendsto (fun M : ℕ ↦ (1 / ((M + 1 : ℕ) : ℝ)) * ∑ ℓ : Fin (M + 1), f (x ℓ.val ω))
        atTop (𝓝 (∫ z, f z ∂Measure.map (x 0) μΩ)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ f (x k ω)
  have hY0_int : Integrable (Y 0) μΩ :=
    (integrable_map_measure hf_meas.aestronglyMeasurable (hx_meas 0).aemeasurable).mp hf_int
  have hY_indep : Pairwise (fun a b ↦ IndepFun (Y a) (Y b) μΩ) :=
    fun a b hab ↦ (hindep hab).comp hf_meas hf_meas
  have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) μΩ μΩ :=
    fun k ↦ (hident k).comp hf_meas
  have h_slln := strong_law_ae_real Y hY0_int hY_indep hY_ident
  have h_int_eq : ∫ ω, Y 0 ω ∂μΩ = ∫ z, f z ∂Measure.map (x 0) μΩ :=
    (integral_map (hx_meas 0).aemeasurable hf_meas.aestronglyMeasurable).symm
  filter_upwards [h_slln] with ω hω
  rw [h_int_eq] at hω
  have h_comp := hω.comp (tendsto_add_atTop_nat 1)
  refine h_comp.congr fun M ↦ ?_
  dsimp [Y]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (x k ω)) (M + 1), one_div_mul_eq_div]

/-- Almost-sure convergence of the empirical Gram matrix $G_{\Phi,M} \to G_\Phi$ as $M \to \infty$
under i.i.d. sampling from $\mu_X = \mathrm{Measure.map}\,(x_0)\,\mu_\Omega$
(proof of Proposition 3, `\label{prop:infinite_data_transfer_projection}`). -/
theorem tendsto_empiricalGramMatrix_ae {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μΩ : Measure Ω} {x : ℕ → Ω → X} {m : ℕ} (Φ : X → Fin m → ℝ)
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    (hΦ_meas : ∀ i, Measurable (fun z ↦ Φ z i))
    (hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) (Measure.map (x 0) μΩ)) :
    ∀ᵐ ω ∂μΩ,
      Tendsto (fun M : ℕ ↦ empiricalGramMatrix Φ (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω))
        atTop (𝓝 (populationGramMatrix (Measure.map (x 0) μΩ) Φ)) := by
  have h_all : ∀ᵐ ω ∂μΩ, ∀ i k : Fin m,
      Tendsto (fun M : ℕ ↦ empiricalGramMatrix Φ (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) i k)
        atTop (𝓝 (populationGramMatrix (Measure.map (x 0) μΩ) Φ i k)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ by
      simp_rw [empiricalGramMatrix_apply, populationGramMatrix_apply]
      exact tendsto_empiricalMean_ae hx_meas hindep hident
        ((hΦ_meas i).mul (hΦ_meas k)) (hΦ_int i k)
  filter_upwards [h_all] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ hω i k

/-- Almost-sure convergence of the $j$-th empirical cross-covariance vector to the population
cross-covariance vector as $M \to \infty$ under i.i.d. sampling
(proof of Proposition 3, `\label{prop:infinite_data_transfer_projection}`). -/
theorem tendsto_empiricalCrossVector_ae {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μΩ : Measure Ω} {x : ℕ → Ω → X} {m n : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    (hΦ_meas : ∀ i, Measurable (fun z ↦ Φ z i))
    (hΨ_meas : ∀ j, Measurable (fun z ↦ Ψ (h z) j))
    (hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) (Measure.map (x 0) μΩ))
    (j : Fin n) :
    ∀ᵐ ω ∂μΩ,
      Tendsto (fun M : ℕ ↦ empiricalCrossVector Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) j)
        atTop (𝓝 (populationCrossVector (Measure.map (x 0) μΩ) Φ Ψ h j)) := by
  have h_all : ∀ᵐ ω ∂μΩ, ∀ i : Fin m,
      Tendsto (fun M : ℕ ↦ empiricalCrossVector Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) j i)
        atTop (𝓝 (populationCrossVector (Measure.map (x 0) μΩ) Φ Ψ h j i)) :=
    ae_all_iff.mpr fun i ↦ by
      simp_rw [empiricalCrossVector_apply, populationCrossVector_apply]
      exact tendsto_empiricalMean_ae hx_meas hindep hident
        ((hΦ_meas i).mul (hΨ_meas j)) (hΦΨ_int i j)
  filter_upwards [h_all] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ hω i

/-- Matrix inversion is continuous at any real matrix with invertible determinant. -/
theorem continuousAt_matrix_inv_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) : ContinuousAt Inv.inv A := by
  refine continuousAt_matrix_inv A ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hA.ne_zero

/-- Almost-sure convergence of the $j$-th empirical transfer row $p_{j,M} \to p_j$ as $M \to \infty$
under i.i.d. sampling (proof of Proposition 3, `\label{prop:infinite_data_transfer_projection}`). -/
theorem tendsto_empiricalTransferRow_ae {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μΩ : Measure Ω} {x : ℕ → Ω → X} {m n : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    (hΦ_meas : ∀ i, Measurable (fun z ↦ Φ z i))
    (hΨ_meas : ∀ j, Measurable (fun z ↦ Ψ (h z) j))
    (hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) (Measure.map (x 0) μΩ))
    (hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) (Measure.map (x 0) μΩ))
    (hG : IsUnit (populationGramMatrix (Measure.map (x 0) μΩ) Φ).det)
    (j : Fin n) :
    ∀ᵐ ω ∂μΩ,
      Tendsto (fun M : ℕ ↦ empiricalTransferRow Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) j)
        atTop (𝓝 (populationTransferRow (Measure.map (x 0) μΩ) Φ Ψ h j)) := by
  have hG_ae := tendsto_empiricalGramMatrix_ae Φ hx_meas hindep hident hΦ_meas hΦ_int
  have hC_ae :=
    tendsto_empiricalCrossVector_ae Φ Ψ h hx_meas hindep hident hΦ_meas hΨ_meas hΦΨ_int j
  have h_inv_cont : ContinuousAt Inv.inv (populationGramMatrix (Measure.map (x 0) μΩ) Φ) :=
    continuousAt_matrix_inv_of_isUnit_det hG
  have h_mulVec_cont :
      Continuous fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) ↦ p.1.mulVec p.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  filter_upwards [hG_ae, hC_ae] with ω hGω hCω
  have h_inv :
      Tendsto (fun M : ℕ ↦ (empiricalGramMatrix Φ (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω))⁻¹)
        atTop (𝓝 (populationGramMatrix (Measure.map (x 0) μΩ) Φ)⁻¹) :=
    h_inv_cont.tendsto.comp hGω
  simp_rw [empiricalTransferRow_def, populationTransferRow_def]
  exact (h_mulVec_cont.tendsto _).comp (h_inv.prodMk_nhds hCω)

/-- **Proposition 3, Part B** (`\label{prop:infinite_data_transfer_projection}`): under i.i.d.
sampling from $\mu_X = \mathrm{Measure.map}\,(x_0)\,\mu_\Omega$ with invertible population Gram
matrix $G_\Phi$ and integrable dictionary products, the empirical CSA transfer matrix $P_{\theta,M}$
converges almost surely to the population CSA transfer matrix $P_\theta$ as $M \to \infty$. -/
theorem tendsto_empiricalTransferMatrix_ae {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μΩ : Measure Ω} {x : ℕ → Ω → X} {m n : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    (hΦ_meas : ∀ i, Measurable (fun z ↦ Φ z i))
    (hΨ_meas : ∀ j, Measurable (fun z ↦ Ψ (h z) j))
    (hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) (Measure.map (x 0) μΩ))
    (hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) (Measure.map (x 0) μΩ))
    (hG : IsUnit (populationGramMatrix (Measure.map (x 0) μΩ) Φ).det) :
    ∀ᵐ ω ∂μΩ,
      Tendsto (fun M : ℕ ↦ empiricalTransferMatrix Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω))
        atTop (𝓝 (populationTransferMatrix (Measure.map (x 0) μΩ) Φ Ψ h)) := by
  have h_rows : ∀ᵐ ω ∂μΩ, ∀ j : Fin n,
      Tendsto (fun M : ℕ ↦ empiricalTransferRow Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) j)
        atTop (𝓝 (populationTransferRow (Measure.map (x 0) μΩ) Φ Ψ h j)) :=
    ae_all_iff.mpr fun j ↦
      tendsto_empiricalTransferRow_ae Φ Ψ h hx_meas hindep hident hΦ_meas hΨ_meas
        hΦ_int hΦΨ_int hG j
  filter_upwards [h_rows] with ω hω
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  simpa only [empiricalTransferMatrix_apply, populationTransferMatrix_apply] using
    (tendsto_pi_nhds.mp (hω j)) i

/-- Almost-sure convergence $P_{\theta,M} \to P_\theta$ in the Frobenius norm
(`Matrix.Norms.Frobenius`) (`\label{prop:infinite_data_transfer_projection}`). -/
theorem tendsto_empiricalTransferMatrix_frobenius_ae {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    {μΩ : Measure Ω} {x : ℕ → Ω → X} {m n : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    (hΦ_meas : ∀ i, Measurable (fun z ↦ Φ z i))
    (hΨ_meas : ∀ j, Measurable (fun z ↦ Ψ (h z) j))
    (hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) (Measure.map (x 0) μΩ))
    (hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) (Measure.map (x 0) μΩ))
    (hG : IsUnit (populationGramMatrix (Measure.map (x 0) μΩ) Φ).det) :
    let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin m) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    ∀ᵐ ω ∂μΩ,
      Tendsto
        (fun M : ℕ ↦ ‖empiricalTransferMatrix Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) -
          populationTransferMatrix (Measure.map (x 0) μΩ) Φ Ψ h‖)
        atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin n) (Fin m) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  have h_ae := tendsto_empiricalTransferMatrix_ae Φ Ψ h hx_meas hindep hident
    hΦ_meas hΨ_meas hΦ_int hΦΨ_int hG
  filter_upwards [h_ae] with ω hω
  exact tendsto_iff_norm_sub_tendsto_zero.mp hω

/-- Almost-sure convergence $P_{\theta,M} \to P_\theta$ in **any** real finite-dimensional norm
on `Matrix (Fin n) (Fin m) ℝ` (`\label{prop:infinite_data_transfer_projection}`). -/
theorem tendsto_empiricalTransferMatrix_norm_ae {Ω X Y V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μΩ : Measure Ω} {x : ℕ → Ω → X} {m n : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y)
    (L : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] V)
    (hx_meas : ∀ k, Measurable (x k))
    (hindep : Pairwise (fun a b ↦ IndepFun (x a) (x b) μΩ))
    (hident : ∀ k, IdentDistrib (x k) (x 0) μΩ μΩ)
    (hΦ_meas : ∀ i, Measurable (fun z ↦ Φ z i))
    (hΨ_meas : ∀ j, Measurable (fun z ↦ Ψ (h z) j))
    (hΦ_int : ∀ i k, Integrable (fun z ↦ Φ z i * Φ z k) (Measure.map (x 0) μΩ))
    (hΦΨ_int : ∀ i j, Integrable (fun z ↦ Φ z i * Ψ (h z) j) (Measure.map (x 0) μΩ))
    (hG : IsUnit (populationGramMatrix (Measure.map (x 0) μΩ) Φ).det) :
    ∀ᵐ ω ∂μΩ,
      Tendsto
        (fun M : ℕ ↦ ‖L (empiricalTransferMatrix Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω) -
          populationTransferMatrix (Measure.map (x 0) μΩ) Φ Ψ h)‖)
        atTop (𝓝 0) := by
  have h_ae := tendsto_empiricalTransferMatrix_ae Φ Ψ h hx_meas hindep hident
    hΦ_meas hΨ_meas hΦ_int hΦΨ_int hG
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  filter_upwards [h_ae] with ω hω
  have hL : Tendsto (fun M : ℕ ↦
      L (empiricalTransferMatrix Φ Ψ h (fun ℓ : Fin (M + 1) ↦ x ℓ.val ω)))
      atTop (𝓝 (L (populationTransferMatrix (Measure.map (x 0) μΩ) Φ Ψ h))) :=
    (hcont.tendsto _).comp hω
  simpa only [map_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hL

/-! ### 3. Proposition 4: Complete-Basis Strong Operator Convergence -/

section CompleteBasis

variable {𝕜 H_X H_Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X] [CompleteSpace H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y] [CompleteSpace H_Y]

/-- The finite-section projected composition operator
$\Pi_m^X \mathcal{C} \Pi_n^Y : \mathcal{H}_Y \toL[\mathbb{k}] \mathcal{H}_X$ formed by sandwiching
a bounded linear operator $\mathcal{C} : \mathcal{H}_Y \toL[\mathbb{k}] \mathcal{H}_X$ between
the orthogonal projections `bY.finiteProjection n` and `bX.finiteProjection m` onto the first
$n + 1$ and $m + 1$ basis vectors of countable Hilbert bases `bY` and `bX`
(Proposition 4, `\label{prop:complete_basis_composition_convergence}`). -/
noncomputable def projectedOperator
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (m n : ℕ) : H_Y →L[𝕜] H_X :=
  (bX.finiteProjection m).comp (C.comp (bY.finiteProjection n))

theorem projectedOperator_def
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (m n : ℕ) :
    projectedOperator bX bY C m n =
      (bX.finiteProjection m).comp (C.comp (bY.finiteProjection n)) := by
  rfl

@[simp, grind =]
theorem projectedOperator_apply
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (m n : ℕ) (u : H_Y) :
    projectedOperator bX bY C m n u =
      bX.finiteProjection m (C (bY.finiteProjection n u)) := by
  rfl

/-- The operator norm of `projectedOperator bX bY C m n` is bounded by `‖C‖`. -/
theorem norm_projectedOperator_le
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (m n : ℕ) :
    ‖projectedOperator bX bY C m n‖ ≤ ‖C‖ := by
  calc
    ‖(bX.finiteProjection m).comp (C.comp (bY.finiteProjection n))‖
      ≤ ‖bX.finiteProjection m‖ * (‖C‖ * ‖bY.finiteProjection n‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖C‖ * 1) := by
        gcongr
        · exact bX.norm_finiteProjection_le m
        · exact bY.norm_finiteProjection_le n
    _ = ‖C‖ := by ring

/-- The two-term triangle-inequality estimate from the proof of Proposition 4
(`\label{prop:complete_basis_composition_convergence}`):
$\|\Pi_m^X \mathcal{C} \Pi_n^Y u - \mathcal{C} u\|_{\mathcal{H}_X}
\le \|\mathcal{C}\| \, \|\Pi_n^Y u - u\|_{\mathcal{H}_Y}
+ \|\Pi_m^X (\mathcal{C} u) - \mathcal{C} u\|_{\mathcal{H}_X}$. -/
theorem norm_projectedOperator_sub_le
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (m n : ℕ) (u : H_Y) :
    ‖projectedOperator bX bY C m n u - C u‖ ≤
      ‖C‖ * ‖bY.finiteProjection n u - u‖ + ‖bX.finiteProjection m (C u) - C u‖ := by
  have h_split :
      projectedOperator bX bY C m n u - C u =
        bX.finiteProjection m (C (bY.finiteProjection n u - u)) +
          (bX.finiteProjection m (C u) - C u) := by
    simp only [projectedOperator_apply, map_sub]
    abel
  rw [h_split]
  calc
    ‖bX.finiteProjection m (C (bY.finiteProjection n u - u)) +
        (bX.finiteProjection m (C u) - C u)‖
      ≤ ‖bX.finiteProjection m (C (bY.finiteProjection n u - u))‖ +
          ‖bX.finiteProjection m (C u) - C u‖ :=
        norm_add_le _ _
    _ ≤ ‖bX.finiteProjection m‖ * ‖C (bY.finiteProjection n u - u)‖ +
          ‖bX.finiteProjection m (C u) - C u‖ := by
        gcongr
        exact (bX.finiteProjection m).le_opNorm _
    _ ≤ 1 * (‖C‖ * ‖bY.finiteProjection n u - u‖) +
          ‖bX.finiteProjection m (C u) - C u‖ := by
        gcongr
        · exact bX.norm_finiteProjection_le m
        · exact C.le_opNorm _
    _ = ‖C‖ * ‖bY.finiteProjection n u - u‖ + ‖bX.finiteProjection m (C u) - C u‖ := by
        ring

/-- **Proposition 4** (`\label{prop:complete_basis_composition_convergence}`), norm form:
for every $u \in \mathcal{H}_Y$,
$\|\Pi_m^X \mathcal{C} \Pi_n^Y u - \mathcal{C} u\|_{\mathcal{H}_X} \to 0$ as
$(m, n) \to (\infty, \infty)$. -/
theorem tendsto_norm_projectedOperator_sub
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (u : H_Y) :
    Tendsto (fun mn : ℕ × ℕ ↦ ‖projectedOperator bX bY C mn.1 mn.2 u - C u‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hY : Tendsto (fun mn : ℕ × ℕ ↦ ‖bY.finiteProjection mn.2 u - u‖)
      (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (bY.tendsto_finiteProjection u)).comp tendsto_snd
  have hX : Tendsto (fun mn : ℕ × ℕ ↦ ‖bX.finiteProjection mn.1 (C u) - C u‖)
      (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (bX.tendsto_finiteProjection (C u))).comp tendsto_fst
  have h_rhs :
      Tendsto (fun mn : ℕ × ℕ ↦
        ‖C‖ * ‖bY.finiteProjection mn.2 u - u‖ + ‖bX.finiteProjection mn.1 (C u) - C u‖)
        (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (hY.const_mul ‖C‖).add hX
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun mn ↦ norm_projectedOperator_sub_le bX bY C mn.1 mn.2 u) h_rhs

/-- **Proposition 4** (`\label{prop:complete_basis_composition_convergence}`):
if $\{\phi_i\}$ and $\{\psi_j\}$ are countable orthonormal bases of $\mathcal{H}_X$ and
$\mathcal{H}_Y$ and $\mathcal{C} : \mathcal{H}_Y \toL[\mathbb{k}] \mathcal{H}_X$ is bounded,
then the projected operators $\Pi_m^X \mathcal{C} \Pi_n^Y$ converge strongly to $\mathcal{C}$
as $(m, n) \to (\infty, \infty)$. -/
theorem tendsto_projectedOperator_sot
    (bX : HilbertBasis ℕ 𝕜 H_X) (bY : HilbertBasis ℕ 𝕜 H_Y)
    (C : H_Y →L[𝕜] H_X) (u : H_Y) :
    Tendsto (fun mn : ℕ × ℕ ↦ projectedOperator bX bY C mn.1 mn.2 u)
      (atTop ×ˢ atTop) (𝓝 (C u)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_projectedOperator_sub bX bY C u)

end CompleteBasis

section L2CompositionSpecialization

/-- A measurable map $h : X \to Y$ has a bounded pullback $L^2(\mu_Y) \to L^2(\mu_X)$ with
constant $C \ge 0$ if $\|f \circ h\|_{L^2(\mu_X)} \le C \|f\|_{L^2(\mu_Y)}$ in $[0, \infty]$
for every real-valued observable $f : Y \to \mathbb{R}$. -/
def HasBoundedPullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) (h : X → Y) (C : ℝ) : Prop :=
  0 ≤ C ∧ Measurable h ∧ ∀ f : Y → ℝ, eLpNorm (f ∘ h) 2 μX ≤ ENNReal.ofReal C * eLpNorm f 2 μY

theorem hasBoundedPullback_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) (h : X → Y) (C : ℝ) :
    HasBoundedPullback μX μY h C =
      (0 ≤ C ∧ Measurable h ∧
        ∀ f : Y → ℝ, eLpNorm (f ∘ h) 2 μX ≤ ENNReal.ofReal C * eLpNorm f 2 μY) := by
  rfl

@[simp, grind =]
theorem hasBoundedPullback_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ} :
    HasBoundedPullback μX μY h C ↔
      0 ≤ C ∧ Measurable h ∧
        ∀ f : Y → ℝ, eLpNorm (f ∘ h) 2 μX ≤ ENNReal.ofReal C * eLpNorm f 2 μY := by
  exact Iff.rfl

theorem HasBoundedPullback.nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hh : HasBoundedPullback μX μY h C) : 0 ≤ C :=
  hh.1

theorem HasBoundedPullback.measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hh : HasBoundedPullback μX μY h C) : Measurable h :=
  hh.2.1

private lemma ofReal_sq_rpow_half_l2 {C : ℝ} (hC : 0 ≤ C) :
    (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal C := by
  have htwo : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [htwo, sq, ENNReal.ofReal_mul hC, ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma eLpNorm_comp_le_of_map_le_two {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hC : 0 ≤ C) (hh : Measurable h) (hmap : μX.map h ≤ ENNReal.ofReal (C ^ 2) • μY) (f : Y → E) :
    eLpNorm (f ∘ h) 2 μX ≤ ENNReal.ofReal C * eLpNorm f 2 μY := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hμ0 : μX = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have htop : (μX.map h) Set.univ ≤ (ENNReal.ofReal ((0 : ℝ) ^ 2) • μY) Set.univ :=
        hmap Set.univ
      rw [Measure.map_apply hh MeasurableSet.univ, Set.preimage_univ] at htop
      simpa using htop
    subst hμ0
    simp
  · by_cases hf : AEStronglyMeasurable f μY
    · have hf_map : AEStronglyMeasurable f (μX.map h) :=
        (hf.smul_measure (ENNReal.ofReal (C ^ 2))).mono_measure hmap
      rw [← eLpNorm_map_measure hf_map hh.aemeasurable]
      calc
        eLpNorm f 2 (μX.map h)
          ≤ (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm f 2 μY :=
            eLpNorm_le_of_measure_le_smul hmap
        _ = ENNReal.ofReal C * eLpNorm f 2 μY := by
            rw [smul_eq_mul, ofReal_sq_rpow_half_l2 hC_pos.le]
    · rw [eLpNorm_of_not_aestronglyMeasurable hf,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
      exact le_top

/-- Sufficient pushforward-domination criterion for bounded $L^2(\mu_Y) \to L^2(\mu_X)$
pullback: $h_\# \mu_X \le C^2 \mu_Y$. -/
theorem hasBoundedPullback_of_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hC : 0 ≤ C) (hh : Measurable h) (hmap : μX.map h ≤ ENNReal.ofReal (C ^ 2) • μY) :
    HasBoundedPullback μX μY h C :=
  ⟨hC, hh, eLpNorm_comp_le_of_map_le_two hC hh hmap⟩

/-- Necessary pushforward-domination condition for bounded $L^2$ pullback. -/
theorem HasBoundedPullback.map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hh : HasBoundedPullback μX μY h C) :
    μX.map h ≤ ENNReal.ofReal (C ^ 2) • μY := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hh.measurable hs, smul_apply, smul_eq_mul]
  let f : Y → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hcomp : f ∘ h = (h ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : h x ∈ s <;> simp [f, hx]
  have hle := hh.2.2 f
  rw [hcomp, eLpNorm_indicator_const (hh.measurable hs).nullMeasurableSet (by norm_num)
      ENNReal.ofNat_ne_top,
    eLpNorm_indicator_const hs.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top] at hle
  rw [show ‖(1 : ℝ)‖ₑ = 1 by simp, one_mul, one_mul,
    show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hle
  have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have hsq : ENNReal.ofReal C ^ (2 : ℝ) = ENNReal.ofReal (C ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq, sq,
      ENNReal.ofReal_mul hh.nonneg]
  rwa [hsq] at hpow

/-- Every measure-preserving map $h : (X, \mu_X) \to (Y, \mu_Y)$ has bounded $L^2$ pullback with
constant $1$. -/
theorem hasBoundedPullback_of_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y} {h : X → Y}
    (hh : MeasurePreserving h μX μY) : HasBoundedPullback μX μY h 1 :=
  hasBoundedPullback_of_map_le zero_le_one hh.measurable (by rw [hh.map_eq]; simp)

/-- Every self-map with `Dynamics.Semigroup.HasBoundedKoopmanPullback` has `HasBoundedPullback`. -/
theorem hasBoundedPullback_of_hasBoundedKoopmanPullback {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) :
    HasBoundedPullback μ μ T C :=
  ⟨hT.nonneg, hT.measurable, fun f ↦ hT.eLpNorm_comp_le f⟩

/-- A map with bounded $L^2$ pullback is quasi-measure-preserving. -/
theorem HasBoundedPullback.quasiMeasurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hh : HasBoundedPullback μX μY h C) : QuasiMeasurePreserving h μX μY where
  aemeasurable := hh.measurable.aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
    le_antisymm ((hh.map_le s).trans (by simp [hμs])) zero_le

/-- Normed-codomain upgrade of `HasBoundedPullback`. -/
theorem HasBoundedPullback.eLpNorm_comp_le {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hh : HasBoundedPullback μX μY h C) (f : Y → E) :
    eLpNorm (f ∘ h) 2 μX ≤ ENNReal.ofReal C * eLpNorm f 2 μY :=
  eLpNorm_comp_le_of_map_le_two hh.nonneg hh.measurable hh.map_le f

/-- Pullback under a map with `HasBoundedPullback` preserves `MemLp _ 2`. -/
theorem HasBoundedPullback.memLp_comp {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μX : Measure X} {μY : Measure Y} {h : X → Y} {C : ℝ}
    (hh : HasBoundedPullback μX μY h C) {f : Y → E} (hf : MemLp f 2 μY) :
    MemLp (f ∘ h) 2 μX :=
  (hh.eLpNorm_comp_le f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Bounded pullback composition operator
$\mathcal{C}_h : L^2(Y, \mu_Y) \toL[\mathbb{k}] L^2(X, \mu_X)$ induced by a map
$h : X \to Y$ satisfying `HasBoundedPullback μX μY h C`. -/
noncomputable def compositionCLMOfHasBoundedPullback {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    {h : X → Y} {C : ℝ} (hh : HasBoundedPullback μX μY h C) :
    Lp 𝕜 2 μY →L[𝕜] Lp 𝕜 2 μX :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hh.memLp_comp (Lp.memLp u)).toLp (⇑u ∘ h)
      map_add' := fun u v ↦ Lp.ext_iff.mpr (by
        have hae1 := (hh.memLp_comp (Lp.memLp (u + v))).coeFn_toLp
        have hae2 := (hh.memLp_comp (Lp.memLp u)).coeFn_toLp
        have hae3 := (hh.memLp_comp (Lp.memLp v)).coeFn_toLp
        have hcomp : (fun x ↦ (u + v) (h x)) =ᵐ[μX] fun x ↦ u (h x) + v (h x) :=
          hh.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v)
        have hadd := Lp.coeFn_add ((hh.memLp_comp (Lp.memLp u)).toLp (⇑u ∘ h))
          ((hh.memLp_comp (Lp.memLp v)).toLp (⇑v ∘ h))
        filter_upwards [hae1, hcomp, hae2, hae3, hadd] with x hx1 hx2 hx3 hx4 hx5
        simp only [Function.comp_apply, Pi.add_apply] at hx1 hx3 hx4 hx5
        rw [hx1, hx2, ← hx3, ← hx4, ← hx5])
      map_smul' := fun c u ↦ Lp.ext_iff.mpr (by
        have hae1 := (hh.memLp_comp (Lp.memLp (c • u))).coeFn_toLp
        have hae2 := (hh.memLp_comp (Lp.memLp u)).coeFn_toLp
        have hcomp : (fun x ↦ (c • u) (h x)) =ᵐ[μX] fun x ↦ c • u (h x) :=
          hh.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)
        have hlsm := Lp.coeFn_smul c ((hh.memLp_comp (Lp.memLp u)).toLp (⇑u ∘ h))
        filter_upwards [hae1, hcomp, hae2, hlsm] with x hx1 hx2 hx3 hx4
        simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at hx1 hx3 hx4 ⊢
        rw [hx1, hx2, ← hx3, ← hx4]) }
    C
    (fun u ↦ by
      change ‖(hh.memLp_comp (Lp.memLp u)).toLp (⇑u ∘ h)‖ ≤ C * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hh.nonneg ENNReal.toReal_nonneg) (by
        rw [ENNReal.ofReal_mul hh.nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
        exact hh.eLpNorm_comp_le u))

@[simp]
theorem coeFn_compositionCLMOfHasBoundedPullback {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    {h : X → Y} {C : ℝ} (hh : HasBoundedPullback μX μY h C) (u : Lp 𝕜 2 μY) :
    ⇑(compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u) =ᵐ[μX] fun x ↦ u (h x) :=
  (hh.memLp_comp (Lp.memLp u)).coeFn_toLp

/-- Operator-norm bound for `compositionCLMOfHasBoundedPullback`. -/
theorem norm_compositionCLMOfHasBoundedPullback_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    {h : X → Y} {C : ℝ} (hh : HasBoundedPullback μX μY h C) :
    ‖compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hh.nonneg _

/-- **Proposition 4** specialized to the bounded $L^2$ composition operator
$\mathcal{C}_h : L^2(Y, \mu_Y) \toL[\mathbb{k}] L^2(X, \mu_X)$:
$\Pi_m^X \mathcal{C}_h \Pi_n^Y \to \mathcal{C}_h$ in the strong operator topology. -/
theorem tendsto_projectedComposition_sot {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    {h : X → Y} {C : ℝ} (hh : HasBoundedPullback μX μY h C)
    (bX : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μX)) (bY : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μY)) (u : Lp 𝕜 2 μY) :
    Tendsto
      (fun mn : ℕ × ℕ ↦
        projectedOperator bX bY (compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh) mn.1 mn.2 u)
      (atTop ×ˢ atTop) (𝓝 (compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u)) :=
  tendsto_projectedOperator_sot bX bY (compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh) u

end L2CompositionSpecialization

end Papers.arxiv_2607_04493
