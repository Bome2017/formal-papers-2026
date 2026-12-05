module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.TabularModel
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Truncated-Gaussian Mixture Posterior for Tabular Models

Exact truncated-Gaussian mixture representation of the Gaussian-relaxed tabular posterior
(Proposition 1 `\label{prop:psrl_new}`, Eq. `\label{eqn:gaussianintegralformula}`,
`sections/appendix.tex:315-381`) and its extension to noisy Gaussian rewards with repeated
state-action visits (Remark 3 `\label{rmk:psrl_extension}`) under standard Lean axioms for
`arXiv:2606.04845v1`.

## Main declarations

- `Papers.«arxiv-2606.04845».bellmanObsCov`,
  `Papers.«arxiv-2606.04845».bellmanPrecision`,
  `Papers.«arxiv-2606.04845».bellmanCondMean`,
  `Papers.«arxiv-2606.04845».bellmanCondCov`: marginal precision `Γ^ℓ`, conditional mean
  `μ^ℓ_{θ|r}`, and conditional covariance `Σ^ℓ_{θ|r}` (`sections/theoretical_results.tex:101`).
- `Papers.«arxiv-2606.04845».multivariateGaussianPDFReal_bellman_factorization`: exact
  joint-to-marginal-times-conditional Gaussian density factorization derived via `TauCeti`
  conditioning.
- `Papers.«arxiv-2606.04845».FiniteMDP.obsNextStateSupport`,
  `Papers.«arxiv-2606.04845».FiniteMDP.SupportChoice`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.greedySupportCone`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.bellmanPolicyMatrix`: support next-state space
  `\mathcal{S}^{\mathcal{D}_\tau}`, action-selection space `\mathcal{L}^{\mathcal{D}_\tau}`,
  greedy partition cones `E^ℓ`, and linearized residual matrices `B^ℓ`.
- `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.obsGaussianPosterior_eq_mixture`,
  `Papers.«arxiv-2606.04845».FiniteMDP.TabularQ.gaussianApproxPosterior_eq_mixture`:
  Remark 3 (`\label{rmk:psrl_extension}`) and Proposition 1 (`\label{prop:psrl_new}`,
  Eq. `\label{eqn:gaussianintegralformula}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Real

namespace Papers.arxiv_2606_04845

private lemma continuous_finset_prod_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    have hfn : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finsetMax_fn {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ finsetMax s hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t ha ih =>
    by_cases hne : t.Nonempty
    · have hfun : (fun x ↦ finsetMax (insert a t) hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (finsetMax t hne (fun i ↦ f i x)) := by
        funext x
        refine le_antisymm ((finsetMax_le_iff _).2 fun i hi ↦ ?_)
          (max_le (le_finsetMax_iff hs (f := fun i ↦ f i x) (Finset.mem_insert_self a t))
            ((finsetMax_le_iff hne).2 fun i hi ↦
              le_finsetMax_iff hs (f := fun i ↦ f i x) (Finset.mem_insert_of_mem hi)))
        rcases Finset.mem_insert.1 hi with rfl | hit
        · exact le_max_left _ _
        · exact (le_finsetMax_iff hne (f := fun i ↦ f i x) hit).trans (le_max_right _ _)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hte
      have hfun : (fun x ↦ finsetMax (insert a ∅) hs (fun i ↦ f i x)) = f a := by
        funext x
        simp [finsetMax_def]
      rw [hfun]
      exact hf a (Finset.mem_insert_self a ∅)

section GaussianLinearConjugacy

/-- Isotropic zero-mean Gaussian prior density `∏ j, 𝒩(θ_j; 0, σ^2)`. -/
def gaussianPriorDensity {dΘ : ℕ} (σ : ℝ) (θ : EuclideanSpace ℝ (Fin dΘ)) : ℝ :=
  ∏ j : Fin dΘ, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (θ j)

lemma gaussianPriorDensity_def {dΘ : ℕ} (σ : ℝ) (θ : EuclideanSpace ℝ (Fin dΘ)) :
    gaussianPriorDensity σ θ =
      ∏ j : Fin dΘ, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (θ j) := rfl

lemma gaussianPriorDensity_nonneg {dΘ : ℕ} (σ : ℝ) (θ : EuclideanSpace ℝ (Fin dΘ)) :
    0 ≤ gaussianPriorDensity σ θ :=
  Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _

lemma continuous_gaussianPriorDensity {dΘ : ℕ} (σ : ℝ) :
    Continuous (gaussianPriorDensity (dΘ := dΘ) σ) := by
  change Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦
    ∏ j : Fin dΘ, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (θ j))
  simp only [gaussianPDFReal]
  refine continuous_finset_prod_fn Finset.univ _ fun j _ ↦ ?_
  have hproj : Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦ θ j) :=
    (EuclideanSpace.proj j).continuous
  fun_prop

/-- Marginal observation covariance `(Γ^ℓ)⁻¹ = σ^2 B Bᵀ + η^2 I_m`
(`theoretical_results.tex:101`). -/
def bellmanObsCov {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  σ ^ 2 • (B * Bᵀ) + η ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Marginal precision matrix `Γ^ℓ = (σ^2 B Bᵀ + η^2 I_m)⁻¹`. -/
def bellmanPrecision {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (bellmanObsCov σ η B)⁻¹

/-- Conditional posterior mean `μ^ℓ_{θ|r} = σ^2 Bᵀ Γ^ℓ r` (`theoretical_results.tex:101`). -/
def bellmanCondMean {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  (σ ^ 2 • Bᵀ * bellmanPrecision σ η B).toEuclideanLin r

/-- Conditional posterior covariance `Σ^ℓ_{θ|r} = σ^2 I_d - σ^4 Bᵀ Γ^ℓ B`
(`theoretical_results.tex:101`). -/
def bellmanCondCov {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - σ ^ 4 • (Bᵀ * bellmanPrecision σ η B * B)

/-- Joint block covariance matrix of `(θ, r)` in `apd:proofpsrl`
(`eqn:jointgaussian:apdproofpsrl`). -/
def bellmanJointCov {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) (σ ^ 2 • Bᵀ)
    (σ ^ 2 • B) (bellmanObsCov σ η B)

private def blockLowerTriangular {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 B (1 : Matrix (Fin m) (Fin m) ℝ)

private def blockLowerTriangularInv {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 (-B) (1 : Matrix (Fin m) (Fin m) ℝ)

private def blockDiagCov {d m : ℕ} (σ η : ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
    (η ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))

private def blockDiagCovInv {d m : ℕ} (σ η : ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
    ((η ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))

private lemma bellmanJointCov_eq_mul {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    bellmanJointCov σ η B =
      blockLowerTriangular B * blockDiagCov σ η * (blockLowerTriangular B)ᵀ := by
  simp only [bellmanJointCov, bellmanObsCov, blockLowerTriangular, blockDiagCov,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
    smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, add_comm]

private lemma blockLowerTriangular_mul_inv {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    blockLowerTriangular B * blockLowerTriangularInv B = 1 := by
  rw [blockLowerTriangular, blockLowerTriangularInv, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma blockLowerTriangularInv_mul {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    blockLowerTriangularInv B * blockLowerTriangular B = 1 := by
  rw [blockLowerTriangularInv, blockLowerTriangular, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

private lemma blockLowerTriangular_det {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    (blockLowerTriangular B).det = 1 := by
  rw [blockLowerTriangular, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]

private lemma blockDiagCov_mul_inv {d m : ℕ} {σ η : ℝ} (hσ : σ ≠ 0) (hη : η ≠ 0) :
    blockDiagCov (d := d) (m := m) σ η * blockDiagCovInv (d := d) (m := m) σ η = 1 := by
  rw [blockDiagCov, blockDiagCovInv, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_smul, smul_smul, pow_ne_zero 2 hσ, pow_ne_zero 2 hη, Matrix.fromBlocks_one]

private lemma blockDiagCov_det {d m : ℕ} (σ η : ℝ) :
    (blockDiagCov (d := d) (m := m) σ η).det = (σ ^ 2) ^ d * (η ^ 2) ^ m := by
  rw [blockDiagCov, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, Fintype.card_fin, Fintype.card_fin, mul_one, mul_one]

private lemma blockDiagCov_posDef {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    (blockDiagCov (d := d) (m := m) σ η).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext (i | j) (k | l) <;> simp [blockDiagCov, Matrix.one_apply, eq_comm]
  · have hmul_inl : ∀ i : Fin d, (blockDiagCov (d := d) (m := m) σ η *ᵥ x) (Sum.inl i) =
        σ ^ 2 * x (Sum.inl i) := fun i ↦ by
      simp [blockDiagCov, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    have hmul_inr : ∀ j : Fin m, (blockDiagCov (d := d) (m := m) σ η *ᵥ x) (Sum.inr j) =
        η ^ 2 * x (Sum.inr j) := fun j ↦ by
      simp [blockDiagCov, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    have hquad : star x ⬝ᵥ blockDiagCov (d := d) (m := m) σ η *ᵥ x =
        ∑ i : Fin d, σ ^ 2 * (x (Sum.inl i)) ^ 2 +
          ∑ j : Fin m, η ^ 2 * (x (Sum.inr j)) ^ 2 := by
      simp only [dotProduct, Fintype.sum_sum_type, star_trivial, hmul_inl, hmul_inr]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad]
    have hex : ∃ z : Fin d ⊕ Fin m, x z ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext h0)
    rcases hex with ⟨i | j, hne⟩
    · have hi : 0 < σ ^ 2 * (x (Sum.inl i)) ^ 2 := by positivity
      have hsum₁ : σ ^ 2 * (x (Sum.inl i)) ^ 2 ≤
          ∑ k : Fin d, σ ^ 2 * (x (Sum.inl k)) ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ σ ^ 2 * (x (Sum.inl k)) ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      have hsum₂ : 0 ≤ ∑ l : Fin m, η ^ 2 * (x (Sum.inr l)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    · have hj : 0 < η ^ 2 * (x (Sum.inr j)) ^ 2 := by positivity
      have hsum₁ : 0 ≤ ∑ k : Fin d, σ ^ 2 * (x (Sum.inl k)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsum₂ : η ^ 2 * (x (Sum.inr j)) ^ 2 ≤
          ∑ l : Fin m, η ^ 2 * (x (Sum.inr l)) ^ 2 :=
        Finset.single_le_sum (f := fun l ↦ η ^ 2 * (x (Sum.inr l)) ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j)
      linarith

lemma bellmanJointCov_posDef {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (B : Matrix (Fin m) (Fin d) ℝ) : (bellmanJointCov σ η B).PosDef := by
  rw [bellmanJointCov_eq_mul]
  have hunit : IsUnit (blockLowerTriangular B) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [blockLowerTriangular_det]; exact isUnit_one)
  have hvinj : Function.Injective (blockLowerTriangular B).vecMul :=
    Matrix.vecMul_injective_of_isUnit hunit
  have hpos := (blockDiagCov_posDef (d := d) (m := m) hσ hη).mul_mul_conjTranspose_same hvinj
  have htr : (blockLowerTriangular B)ᴴ = (blockLowerTriangular B)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose]
  rwa [htr] at hpos

lemma bellmanObsCov_posDef {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (B : Matrix (Fin m) (Fin d) ℝ) : (bellmanObsCov σ η B).PosDef := by
  have hsub : (bellmanJointCov σ η B).submatrix Sum.inr Sum.inr = bellmanObsCov σ η B := rfl
  rw [← hsub]
  exact (bellmanJointCov_posDef hσ hη B).submatrix Sum.inr_injective

lemma bellmanCondCov_posDef {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (B : Matrix (Fin m) (Fin d) ℝ) : (bellmanCondCov σ η B).PosDef := by
  have hS := bellmanJointCov_posDef hσ hη B
  have hS₂₂ : ((bellmanJointCov σ η B).submatrix Sum.inr Sum.inr).PosDef :=
    bellmanObsCov_posDef hσ hη B
  have hcond : (bellmanJointCov σ η B).gaussianCondCov = bellmanCondCov σ η B := by
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
    change σ ^ 2 • 1 - σ ^ 2 • Bᵀ * (bellmanObsCov σ η B)⁻¹ * (σ ^ 2 • B) =
      bellmanCondCov σ η B
    simp only [bellmanCondCov, bellmanPrecision, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    have hpow : σ ^ 2 * σ ^ 2 = σ ^ 4 := by ring
    rw [hpow]
  rw [← hcond]
  exact hS.gaussianCondCov

private lemma bellmanJointCov_inv {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (B : Matrix (Fin m) (Fin d) ℝ) :
    (bellmanJointCov σ η B)⁻¹ =
      (blockLowerTriangularInv B)ᵀ * blockDiagCovInv σ η * blockLowerTriangularInv B := by
  apply Matrix.inv_eq_right_inv
  rw [bellmanJointCov_eq_mul]
  have hL : (blockLowerTriangular B)ᵀ * (blockLowerTriangularInv B)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, blockLowerTriangularInv_mul, Matrix.transpose_one]
  calc blockLowerTriangular B * blockDiagCov σ η * (blockLowerTriangular B)ᵀ *
        ((blockLowerTriangularInv B)ᵀ * blockDiagCovInv σ η * blockLowerTriangularInv B)
      = blockLowerTriangular B * (blockDiagCov σ η *
          ((blockLowerTriangular B)ᵀ * (blockLowerTriangularInv B)ᵀ) *
            blockDiagCovInv σ η) * blockLowerTriangularInv B := by
          simp only [Matrix.mul_assoc]
    _ = blockLowerTriangular B * (blockDiagCov σ η * blockDiagCovInv σ η) *
          blockLowerTriangularInv B := by rw [hL, Matrix.mul_one]
    _ = blockLowerTriangular B * blockLowerTriangularInv B := by
          rw [blockDiagCov_mul_inv hσ.ne' hη.ne', Matrix.mul_one]
    _ = 1 := blockLowerTriangular_mul_inv B

private lemma bellmanJointCov_det {d m : ℕ} (σ η : ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    (bellmanJointCov σ η B).det = (σ ^ 2) ^ d * (η ^ 2) ^ m := by
  rw [bellmanJointCov_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    blockLowerTriangular_det, mul_one, one_mul, blockDiagCov_det]

private lemma gaussianPDFReal_prod_eq_rpow {k : ℕ} {c : ℝ} (hc : 0 < c)
    (μ x : Fin k → ℝ) :
    (∏ i : Fin k, gaussianPDFReal (μ i) ⟨c ^ 2, sq_nonneg c⟩ (x i)) =
      (2 * π) ^ (-(k : ℝ) / 2) * ((c ^ 2) ^ k) ^ (-(1 : ℝ) / 2) *
        Real.exp (-∑ i : Fin k, (x i - μ i) ^ 2 / (2 * c ^ 2)) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  calc (∏ i : Fin k, gaussianPDFReal (μ i) ⟨c ^ 2, sq_nonneg c⟩ (x i))
      = ∏ i : Fin k, (√(2 * π * c ^ 2))⁻¹ * Real.exp (-(x i - μ i) ^ 2 / (2 * c ^ 2)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [gaussianPDFReal]
        rfl
    _ = ((√(2 * π * c ^ 2))⁻¹) ^ k *
          Real.exp (-∑ i : Fin k, (x i - μ i) ^ 2 / (2 * c ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
          ← Finset.sum_neg_distrib]
        simp only [neg_div]
    _ = (2 * π) ^ (-(k : ℝ) / 2) * ((c ^ 2) ^ k) ^ (-(1 : ℝ) / 2) *
          Real.exp (-∑ i : Fin k, (x i - μ i) ^ 2 / (2 * c ^ 2)) := by
        congr 1
        have h1 : (√(2 * π * c ^ 2))⁻¹ = (2 * π * c ^ 2) ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
          congr 1; ring
        rw [h1, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
          show (-(1 : ℝ) / 2) * (k : ℝ) = -(k : ℝ) / 2 by ring,
          Real.mul_rpow (by positivity) hc2.le, ← Real.rpow_natCast (c ^ 2) k,
          ← Real.rpow_mul hc2.le, show (k : ℝ) * (-(1 : ℝ) / 2) = -(k : ℝ) / 2 by ring]

private lemma bellmanJointCov_density_eq {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (B : Matrix (Fin m) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (r : EuclideanSpace ℝ (Fin m)) :
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d ⊕ Fin m)) (bellmanJointCov σ η B)
        (EuclideanSpace.sumEquivProd.symm (θ, r)) =
      gaussianPriorDensity σ θ *
        ∏ t : Fin m, gaussianPDFReal ((B.toEuclideanLin θ) t) ⟨η ^ 2, sq_nonneg η⟩ (r t) := by
  let z : EuclideanSpace ℝ (Fin d ⊕ Fin m) := EuclideanSpace.sumEquivProd.symm (θ, r)
  let w : EuclideanSpace ℝ (Fin d ⊕ Fin m) := (blockLowerTriangularInv B).toEuclideanLin z
  have hz_inl : ∀ i : Fin d, z (Sum.inl i) = θ i := fun _ ↦ rfl
  have hz_inr : ∀ j : Fin m, z (Sum.inr j) = r j := fun _ ↦ rfl
  have hw_inl : ∀ i : Fin d, w (Sum.inl i) = θ i := fun i ↦ by
    change ((blockLowerTriangularInv B).toEuclideanLin z).ofLp (Sum.inl i) = θ i
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp [blockLowerTriangularInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply, hz_inl]
  have hw_inr : ∀ j : Fin m, w (Sum.inr j) = r j - (B.toEuclideanLin θ) j := fun j ↦ by
    change ((blockLowerTriangularInv B).toEuclideanLin z).ofLp (Sum.inr j) =
      r j - (B.toEuclideanLin θ).ofLp j
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp only [blockLowerTriangularInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, neg_mul, Finset.sum_neg_distrib, hz_inl, hz_inr]
    have h1 : (∑ x : Fin m, (if j = x then (1 : ℝ) else 0) * r x) = r j := by simp
    rw [h1, sub_eq_add_neg, add_comm]
  have hinner : ⟪z, (bellmanJointCov σ η B)⁻¹.toEuclideanLin z⟫ =
      ∑ i : Fin d, (θ i) ^ 2 / σ ^ 2 +
        ∑ t : Fin m, (r t - (B.toEuclideanLin θ) t) ^ 2 / η ^ 2 := by
    rw [bellmanJointCov_inv hσ hη B, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    have hmul : (((blockLowerTriangularInv B)ᵀ * blockDiagCovInv σ η *
          blockLowerTriangularInv B) *ᵥ z.ofLp) =
        (blockLowerTriangularInv B)ᵀ *ᵥ (blockDiagCovInv σ η *ᵥ w.ofLp) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    have hw_mul : (blockLowerTriangularInv B) *ᵥ z.ofLp = w.ofLp := by
      change (blockLowerTriangularInv B) *ᵥ z.ofLp =
        ((blockLowerTriangularInv B).toEuclideanLin z).ofLp
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [hmul, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw_mul]
    have hd_inl : ∀ i : Fin d, (blockDiagCovInv σ η *ᵥ w.ofLp) (Sum.inl i) =
        (σ ^ 2)⁻¹ * θ i := fun i ↦ by
      simp [blockDiagCovInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
        hw_inl]
    have hd_inr : ∀ t : Fin m, (blockDiagCovInv σ η *ᵥ w.ofLp) (Sum.inr t) =
        (η ^ 2)⁻¹ * (r t - (B.toEuclideanLin θ) t) := fun t ↦ by
      simp [blockDiagCovInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
        hw_inr]
    simp only [dotProduct, Fintype.sum_sum_type, hw_inl, hw_inr, hd_inl, hd_inr]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [multivariateGaussianPDFReal_def]
  simp only [sub_zero, Fintype.card_sum, Fintype.card_fin]
  have hp1 := gaussianPDFReal_prod_eq_rpow hσ (fun _ : Fin d ↦ (0 : ℝ)) θ.ofLp
  have hp2 := gaussianPDFReal_prod_eq_rpow hη (B.toEuclideanLin θ).ofLp r.ofLp
  rw [hinner, bellmanJointCov_det σ η B, gaussianPriorDensity_def]
  change _ = (∏ j : Fin d, gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (θ.ofLp j)) *
    ∏ t : Fin m, gaussianPDFReal ((B.toEuclideanLin θ).ofLp t) ⟨η ^ 2, sq_nonneg η⟩ (r.ofLp t)
  simp only [hp1, hp2]
  have hπ_pow : (2 * π) ^ (-((d + m : ℕ) : ℝ) / 2) =
      (2 * π) ^ (-(d : ℝ) / 2) * (2 * π) ^ (-(m : ℝ) / 2) := by
    rw [Nat.cast_add, neg_add, add_div, Real.rpow_add (by positivity)]
  have hdet_pow : ((σ ^ 2) ^ d * (η ^ 2) ^ m) ^ (-(1 : ℝ) / 2) =
      ((σ ^ 2) ^ d) ^ (-(1 : ℝ) / 2) * ((η ^ 2) ^ m) ^ (-(1 : ℝ) / 2) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hexp : Real.exp (-(∑ i : Fin d, (θ i) ^ 2 / σ ^ 2 +
        ∑ t : Fin m, (r t - (B.toEuclideanLin θ) t) ^ 2 / η ^ 2) / 2) =
      Real.exp (-∑ i : Fin d, (θ i - 0) ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-∑ t : Fin m, (r t - (B.toEuclideanLin θ) t) ^ 2 / (2 * η ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    rw [neg_add, add_div, neg_div, neg_div, Finset.sum_div, Finset.sum_div]
    simp only [sub_zero]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hπ_pow, hdet_pow, hexp]
  ring

private lemma continuous_multivariateGaussianPDFReal_fixed {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      multivariateGaussianPDFReal p.1 S p.2) := by
  simp_rw [multivariateGaussianPDFReal_def]
  have hnorm : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫) := by
    have hdiff : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        p.2 - p.1) := continuous_snd.sub continuous_fst
    exact hdiff.inner (S⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hdiff)
  fun_prop

/-- **Joint-to-marginal-times-conditional Gaussian density factorization** for `Prop 1` and
`Remark 3`: for `σ, η > 0` and `B ∈ ℝ^{m × d}`,
`∏ j, 𝒩(θ_j; 0, σ^2) * ∏ t, 𝒩(r_t; (B θ)_t, η^2)` equals
`𝒩(r; 0, (Γ^ℓ)⁻¹) * 𝒩(θ; μ^ℓ_{θ|r}, Σ^ℓ_{θ|r})`. -/
theorem multivariateGaussianPDFReal_bellman_factorization {d m : ℕ} {σ η : ℝ} (hσ : 0 < σ)
    (hη : 0 < η) (B : Matrix (Fin m) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin m)) :
    gaussianPriorDensity σ θ *
        (∏ t : Fin m, gaussianPDFReal ((B.toEuclideanLin θ) t) ⟨η ^ 2, sq_nonneg η⟩ (r t)) =
      multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin m)) (bellmanObsCov σ η B) r *
        multivariateGaussianPDFReal (bellmanCondMean σ η B r) (bellmanCondCov σ η B) θ := by
  let S := bellmanJointCov σ η B
  have hS : S.PosDef := bellmanJointCov_posDef hσ hη B
  have hS₂₂ : (bellmanObsCov σ η B).PosDef := bellmanObsCov_posDef hσ hη B
  have hS₂₂_sub : (S.submatrix Sum.inr Sum.inr).PosDef := hS₂₂
  have hSc : (bellmanCondCov σ η B).PosDef := bellmanCondCov_posDef hσ hη B
  let e₀ : EuclideanSpace ℝ (Fin d ⊕ Fin m) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin m)).toHomeomorph.toMeasurableEquiv
  let e : EuclideanSpace ℝ (Fin d ⊕ Fin m) ≃ᵐ
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) :=
    e₀.trans MeasurableEquiv.prodComm
  have he₀ : MeasurePreserving e₀ volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
      (LinearIsometryEquiv.measurePreserving
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin m ↦ ℝ)))
  have he : MeasurePreserving e volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp he₀
  let p_lhs : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    gaussianPriorDensity σ p.2 *
      ∏ t : Fin m, gaussianPDFReal ((B.toEuclideanLin p.2) t) ⟨η ^ 2, sq_nonneg η⟩ (p.1 t)
  let p_rhs : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin m)) (bellmanObsCov σ η B) p.1 *
      multivariateGaussianPDFReal (bellmanCondMean σ η B p.1) (bellmanCondCov σ η B) p.2
  have heq_meas :
      (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))).withDensity
          (fun p ↦ ENNReal.ofReal (p_lhs p)) =
        (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))).withDensity
          (fun p ↦ ENNReal.ofReal (p_rhs p)) := by
    have hL : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin m)) S).map e =
        (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))).withDensity
          (fun p ↦ ENNReal.ofReal (p_lhs p)) := by
      rw [multivariateGaussian_eq_withDensity hS 0, e.map_withDensity,
        he.map_eq, Measure.volume_eq_prod]
      refine withDensity_congr_ae (ae_of_all _ fun ⟨r', θ'⟩ ↦ ?_)
      have hsymm : e.symm (r', θ') = EuclideanSpace.sumEquivProd.symm (θ', r') := rfl
      change multivariateGaussianPDF 0 S (e.symm (r', θ')) = ENNReal.ofReal (p_lhs (r', θ'))
      dsimp only [S]
      rw [multivariateGaussianPDF_def]
      dsimp only
      rw [hsymm, bellmanJointCov_density_eq hσ hη]
    have hR : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin m)) S).map e =
        (volume : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d))).withDensity
          (fun p ↦ ENNReal.ofReal (p_rhs p)) := by
      have he_fun : (⇑e : EuclideanSpace ℝ (Fin d ⊕ Fin m) →
            EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) =
          fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) := rfl
      rw [he_fun, EuclideanSpace.map_snd_fst_multivariateGaussian 0 hS.posSemidef]
      have hmarg : multivariateGaussian (EuclideanSpace.sumEquivProd
            (0 : EuclideanSpace ℝ (Fin d ⊕ Fin m))).2 (S.submatrix Sum.inr Sum.inr) =
          volume.withDensity (multivariateGaussianPDF
            (0 : EuclideanSpace ℝ (Fin m)) (bellmanObsCov σ η B)) :=
        multivariateGaussian_eq_withDensity hS₂₂ 0
      have hg_meas : Measurable (Function.uncurry fun r' θ' ↦
          multivariateGaussianPDF (bellmanCondMean σ η B r') (bellmanCondCov σ η B) θ') := by
        have hm : Continuous (fun r' ↦ bellmanCondMean σ η B r') :=
          (σ ^ 2 • Bᵀ * bellmanPrecision σ η B).toEuclideanLin.continuous_of_finiteDimensional
        rw [show (Function.uncurry fun r' θ' ↦
              multivariateGaussianPDF (bellmanCondMean σ η B r') (bellmanCondCov σ η B) θ') =
            (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (multivariateGaussianPDFReal (bellmanCondMean σ η B p.1)
                (bellmanCondCov σ η B) p.2)) by
          funext p
          rw [Function.uncurry_apply_pair, multivariateGaussianPDF_def]]
        exact ((continuous_multivariateGaussianPDFReal_fixed (bellmanCondCov σ η B)).comp
          ((hm.comp continuous_fst).prodMk continuous_snd)).measurable.ennreal_ofReal
      have hkern : (0 : EuclideanSpace ℝ (Fin d ⊕ Fin m)).gaussianCondKernel S =
          (Kernel.const _ volume).withDensity (fun r' θ' ↦
            multivariateGaussianPDF (bellmanCondMean σ η B r') (bellmanCondCov σ η B) θ') := by
        ext r' : 1
        rw [EuclideanSpace.gaussianCondKernel_apply, Kernel.withDensity_apply _ hg_meas,
          Kernel.const_apply]
        have hmean : (0 : EuclideanSpace ℝ (Fin d ⊕ Fin m)).gaussianCondMean S r' =
            bellmanCondMean σ η B r' := by
          rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂_sub]
          change 0 + (σ ^ 2 • Bᵀ * bellmanPrecision σ η B).toEuclideanLin (r' - 0) = _
          rw [sub_zero, zero_add]
          rfl
        have hcov : S.gaussianCondCov = bellmanCondCov σ η B := by
          rw [Matrix.gaussianCondCov_of_posDef hS₂₂_sub]
          change σ ^ 2 • 1 - σ ^ 2 • Bᵀ * bellmanPrecision σ η B * (σ ^ 2 • B) = _
          simp only [bellmanCondCov, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
          have hpow : σ ^ 2 * σ ^ 2 = σ ^ 4 := by ring
          rw [hpow]
        rw [hmean, hcov, multivariateGaussian_eq_withDensity hSc]
      have hk_sfin : IsSFiniteKernel ((Kernel.const (EuclideanSpace ℝ (Fin m))
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).withDensity (fun r' θ' ↦
            multivariateGaussianPDF (bellmanCondMean σ η B r') (bellmanCondCov σ η B) θ')) := by
        rw [← hkern]
        infer_instance
      have hf_meas : Measurable (multivariateGaussianPDF
          (0 : EuclideanSpace ℝ (Fin m)) (bellmanObsCov σ η B)) :=
        measurable_multivariateGaussianPDF _ _
      rw [hmarg, hkern,
        @Measure.withDensity_compProd_withDensity _ _ _ _ _ _ _ _ _ _ hk_sfin hf_meas hg_meas,
        Measure.compProd_const, ← Measure.volume_eq_prod]
      refine withDensity_congr_ae (ae_of_all _ fun ⟨r', θ'⟩ ↦ ?_)
      simp only [multivariateGaussianPDF_def, p_rhs]
      rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
    exact hL.symm.trans hR
  have hp_lhs_cont : Continuous p_lhs := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        gaussianPriorDensity σ p.2) :=
      (continuous_gaussianPriorDensity σ).comp continuous_snd
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        ∏ t : Fin m, gaussianPDFReal ((B.toEuclideanLin p.2) t) ⟨η ^ 2, sq_nonneg η⟩ (p.1 t)) := by
      refine continuous_finset_prod_fn Finset.univ _ fun t _ ↦ ?_
      have hb : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
          (B.toEuclideanLin p.2) t) :=
        (EuclideanSpace.proj t).continuous.comp
          (B.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_snd)
      have hr : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦ p.1 t) :=
        (EuclideanSpace.proj t).continuous.comp continuous_fst
      simp only [gaussianPDFReal]
      fun_prop
    exact h1.mul h2
  have hp_rhs_cont : Continuous p_rhs := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin m)) (bellmanObsCov σ η B) p.1) :=
      (continuous_multivariateGaussianPDFReal_fixed (bellmanObsCov σ η B)).comp
        (continuous_const.prodMk continuous_fst)
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        multivariateGaussianPDFReal (bellmanCondMean σ η B p.1) (bellmanCondCov σ η B) p.2) := by
      have hm : Continuous (fun r' ↦ bellmanCondMean σ η B r') :=
        (σ ^ 2 • Bᵀ * bellmanPrecision σ η B).toEuclideanLin.continuous_of_finiteDimensional
      exact (continuous_multivariateGaussianPDFReal_fixed (bellmanCondCov σ η B)).comp
        ((hm.comp continuous_fst).prodMk continuous_snd)
    exact h1.mul h2
  have hp_lhs_nn : 0 ≤ p_lhs := fun ⟨r', θ'⟩ ↦
    mul_nonneg (gaussianPriorDensity_nonneg σ θ')
      (Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
  have hp_rhs_nn : 0 ≤ p_rhs := fun ⟨r', θ'⟩ ↦
    mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
      (multivariateGaussianPDFReal_nonneg _ _ _)
  have heq := MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hp_lhs_cont hp_rhs_cont
    hp_lhs_nn hp_rhs_nn heq_meas
  exact congrFun heq (r, θ)

end GaussianLinearConjugacy

section TabularSupportPartition

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Dataset next-state support `\mathcal{S}^{\mathcal{D}_\tau}` for a sequence of observations
`obs : Fin m → S × A × ℝ` (allowing repeated pairs as in Remark 3 `\label{rmk:psrl_extension}`). -/
def obsNextStateSupport {m : ℕ} (obs : Fin m → S × A × ℝ) : Set S :=
  {s' : S | ∃ t : Fin m, s' ∈ (M.trans (obs t).1 (obs t).2.1).support}

lemma obsNextStateSupport_dataset {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (rObs : Fin n → ℝ) :
    M.obsNextStateSupport (fun i ↦ (D.state i, D.action i, rObs i)) = M.nextStateSupport D :=
  rfl

/-- Element of `\mathcal{L}^{\mathcal{D}_\tau}`: a stationary admissible action choice restricted
to a set `S₀ ⊆ S` (`sections/theoretical_results.tex:94-96`). -/
@[ext]
structure SupportChoice (S₀ : Set S) where
  /-- Action selected at each state `s ∈ S₀`. -/
  act : S₀ → A
  /-- Admissibility at every state in `S₀`. -/
  adm : ∀ s : S₀, act s ∈ M.admissible s.1

lemma finite_supportChoice (S₀ : Set S) : Finite (M.SupportChoice S₀) :=
  Finite.of_injective (fun ℓ ↦ ℓ.act) fun _ _ h ↦ SupportChoice.ext h

instance instFintypeSupportChoice [DecidableEq S] {S₀ : Set S}
    [DecidablePred (· ∈ S₀)] : Fintype (M.SupportChoice S₀) :=
  Fintype.ofEquiv ((s : S₀) → {a : A // a ∈ M.admissible s.1})
    { toFun := fun f ↦ ⟨fun s ↦ (f s).1, fun s ↦ (f s).2⟩
      invFun := fun ℓ s ↦ ⟨ℓ.act s, ℓ.adm s⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ SupportChoice.ext rfl }

/-- Gaussian-kernel observation likelihood `∏ t, 𝒩(r_t; g_{s_t, a_t}(θ), η^2)` over a trajectory
or batch `obs : Fin m → S × A × ℝ` (`Remark 3`, `eqn:llhpstarnoisyfull`). -/
def obsGaussianLikelihood {Θ : Type*} (Qparam : Θ → S → A → ℝ) {m : ℕ}
    (obs : Fin m → S × A × ℝ) (η : ℝ) (θ : Θ) : ℝ :=
  ∏ t : Fin m, gaussianKernel η (M.bellmanResidual Qparam θ (obs t).1 (obs t).2.1) (obs t).2.2

lemma obsGaussianLikelihood_def {Θ : Type*} (Qparam : Θ → S → A → ℝ) {m : ℕ}
    (obs : Fin m → S × A × ℝ) (η : ℝ) (θ : Θ) :
    M.obsGaussianLikelihood Qparam obs η θ =
      ∏ t : Fin m, gaussianKernel η (M.bellmanResidual Qparam θ (obs t).1 (obs t).2.1)
        (obs t).2.2 := rfl

lemma obsGaussianLikelihood_nonneg {Θ : Type*} (Qparam : Θ → S → A → ℝ) {m : ℕ}
    (obs : Fin m → S × A × ℝ) (η : ℝ) (θ : Θ) :
    0 ≤ M.obsGaussianLikelihood Qparam obs η θ :=
  Finset.prod_nonneg fun _ _ ↦ gaussianKernel_nonneg _ _ _

lemma obsGaussianLikelihood_dataset {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (ε : ℝ) (θ : Θ) :
    M.obsGaussianLikelihood Qparam
        (fun i ↦ (D.state i, D.action i, M.meanReward (D.state i) (D.action i))) ε θ =
      M.gaussianApproxLikelihood D Qparam ε θ :=
  rfl

/-- Normalizing constant for the noisy-Gaussian / Gaussian-relaxed posterior over `obs`. -/
def obsGaussianNormalizing {dΘ m : ℕ} (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ)
    (obs : Fin m → S × A × ℝ) (η : ℝ) (pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ : EuclideanSpace ℝ (Fin dΘ),
    ENNReal.ofReal (pPrior θ * M.obsGaussianLikelihood Qparam obs η θ) ∂volume

/-- Posterior measure `\propto p^Θ(θ) ∏ t, 𝒩(r_t; g_{s_t, a_t}(θ), η^2)` on `EuclideanSpace`
(`Remark 3`, `eqn:abcpos`). -/
def obsGaussianPosterior {dΘ m : ℕ} (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ)
    (obs : Fin m → S × A × ℝ) (η : ℝ) (pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin dΘ)) :=
  (M.obsGaussianNormalizing Qparam obs η pPrior)⁻¹ •
    volume.withDensity
      (fun θ ↦ ENNReal.ofReal (pPrior θ * M.obsGaussianLikelihood Qparam obs η θ))

lemma obsGaussianPosterior_apply {dΘ m : ℕ} (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ)
    (obs : Fin m → S × A × ℝ) (η : ℝ) (pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ)
    {E : Set (EuclideanSpace ℝ (Fin dΘ))} (hE : MeasurableSet E) :
    M.obsGaussianPosterior Qparam obs η pPrior E =
      (M.obsGaussianNormalizing Qparam obs η pPrior)⁻¹ *
        ∫⁻ θ in E, ENNReal.ofReal (pPrior θ * M.obsGaussianLikelihood Qparam obs η θ) ∂volume := by
  rw [obsGaussianPosterior, smul_apply, smul_eq_mul, withDensity_apply _ hE]

lemma obsGaussianPosterior_dataset {sg : S} {dΘ n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ) (ε : ℝ)
    (pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ) :
    M.obsGaussianPosterior Qparam
        (fun i ↦ (D.state i, D.action i, M.meanReward (D.state i) (D.action i))) ε pPrior =
      M.gaussianApproxPosterior D Qparam ε pPrior := rfl

namespace TabularQ

variable {M} {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

/-- Greedy parameter cone `E^ℓ` (`sections/theoretical_results.tex:95`):
`{θ | ∀ s ∈ S_0, ∀ a ∈ A_s, Q_θ(s, a) ≤ Q_θ(s, ℓ(s))}`. -/
def greedySupportCone [DecidableEq S] [DecidableEq A] {S₀ : Set S} (ℓ : M.SupportChoice S₀) :
    Set (EuclideanSpace ℝ (Fin dΘ)) :=
  {θ : EuclideanSpace ℝ (Fin dΘ) |
    ∀ s : S₀, ∀ a ∈ M.admissible s.1, T.qVal θ s.1 a ≤ T.qVal θ s.1 (ℓ.act s)}

lemma isClosed_greedySupportCone [DecidableEq S] [DecidableEq A] {S₀ : Set S}
    (ℓ : M.SupportChoice S₀) : IsClosed (T.greedySupportCone ℓ) := by
  have heq : T.greedySupportCone ℓ =
      ⋂ s : S₀, ⋂ a : A, ⋂ _ : a ∈ M.admissible s.1,
        {θ : EuclideanSpace ℝ (Fin dΘ) | T.qVal θ s.1 a ≤ T.qVal θ s.1 (ℓ.act s)} := by
    ext θ
    simp [greedySupportCone]
  rw [heq]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (T.continuous_qVal s.1 a) (T.continuous_qVal s.1 (ℓ.act s))

lemma measurableSet_greedySupportCone [DecidableEq S] [DecidableEq A] {S₀ : Set S}
    (ℓ : M.SupportChoice S₀) : MeasurableSet (T.greedySupportCone ℓ) :=
  (T.isClosed_greedySupportCone ℓ).measurableSet

lemma iUnion_greedySupportCone_eq_univ [DecidableEq S] [DecidableEq A] (S₀ : Set S) :
    ⋃ ℓ : M.SupportChoice S₀, T.greedySupportCone ℓ = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun θ ↦ Set.mem_iUnion.2 ?_
  have hex : ∀ s : S₀, ∃ a : A, a ∈ finsetArgmax (M.admissible s.1) (T.qVal θ s.1) :=
    fun s ↦ finsetArgmax_nonempty (M.nonempty_admissible s.1) (T.qVal θ s.1)
  choose act hact using hex
  refine ⟨⟨act, fun s ↦ (hact s).1⟩, fun s a ha ↦ (hact s).2 a ha⟩

lemma volume_greedySupportCone_inter_eq_zero [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {S₀ : Set S} {ℓ₁ ℓ₂ : M.SupportChoice S₀} (hne : ℓ₁ ≠ ℓ₂) :
    (volume : Measure (EuclideanSpace ℝ (Fin dΘ)))
      (T.greedySupportCone ℓ₁ ∩ T.greedySupportCone ℓ₂) = 0 := by
  have hact_ne : ∃ s : S₀, ℓ₁.act s ≠ ℓ₂.act s := by
    by_contra h
    push Not at h
    exact hne (SupportChoice.ext (funext h))
  obtain ⟨s, hs_ne⟩ := hact_ne
  have hs_ng : s.1 ≠ sg := by
    intro hsg
    have h1 : ℓ₁.act s = ag := by
      have hm := ℓ₁.adm s
      rw [hsg, hSSP.admissible_goal, Finset.mem_singleton] at hm
      exact hm
    have h2 : ℓ₂.act s = ag := by
      have hm := ℓ₂.adm s
      rw [hsg, hSSP.admissible_goal, Finset.mem_singleton] at hm
      exact hm
    exact hs_ne (h1.trans h2.symm)
  let j₁ : Fin dΘ := T.idx hs_ng (ℓ₁.adm s)
  let j₂ : Fin dΘ := T.idx hs_ng (ℓ₂.adm s)
  have hj_ne : j₁ ≠ j₂ := fun heq ↦ hs_ne (T.idx_injective hs_ng hs_ng (ℓ₁.adm s) (ℓ₂.adm s) heq).2
  let f : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j₁ : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ] ℝ) -
      (EuclideanSpace.proj (𝕜 := ℝ) j₂ : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ] ℝ)
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin dΘ)) := LinearMap.ker f
  have hH_top : H ≠ ⊤ := by
    intro htop
    let e₁ : EuclideanSpace ℝ (Fin dΘ) := EuclideanSpace.single j₁ (1 : ℝ)
    have hmem : e₁ ∈ H := by rw [htop]; trivial
    have h0 : f e₁ = 0 := LinearMap.mem_ker.1 hmem
    have hval : f e₁ = 1 := by
      simp [f, e₁, EuclideanSpace.single, hj_ne.symm]
    linarith
  have hsub : T.greedySupportCone ℓ₁ ∩ T.greedySupportCone ℓ₂ ⊆ (H : Set _) := by
    intro θ ⟨h1, h2⟩
    have hle₁ : θ j₂ ≤ θ j₁ := by
      simpa [T.qVal_of_ne θ hs_ng (ℓ₂.adm s), T.qVal_of_ne θ hs_ng (ℓ₁.adm s)] using
        h1 s (ℓ₂.act s) (ℓ₂.adm s)
    have hle₂ : θ j₁ ≤ θ j₂ := by
      simpa [T.qVal_of_ne θ hs_ng (ℓ₁.adm s), T.qVal_of_ne θ hs_ng (ℓ₂.adm s)] using
        h2 s (ℓ₁.act s) (ℓ₁.adm s)
    change f θ = 0
    simp only [f, LinearMap.sub_apply, ContinuousLinearMap.coe_coe]
    change θ.ofLp j₁ - θ.ofLp j₂ = 0
    linarith
  exact measure_mono_null hsub (Measure.addHaar_submodule volume H hH_top)

/-- Linearized residual matrix `B^ℓ ∈ ℝ^{m × dΘ}` associated with support choice `ℓ`
(`sections/theoretical_results.tex:101`). -/
def bellmanPolicyMatrix [DecidableEq S] {m : ℕ} (obs : Fin m → S × A × ℝ)
    (hobs_ne : ∀ t : Fin m, (obs t).1 ≠ sg)
    (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1)
    [instF_obs : Fintype ↥(M.obsNextStateSupport obs)]
    (ℓ : M.SupportChoice (M.obsNextStateSupport obs)) :
    Matrix (Fin m) (Fin dΘ) ℝ :=
  Matrix.of fun t j ↦
    (if j = T.idx (hobs_ne t) (hobs_adm t) then (1 : ℝ) else 0) -
      ∑ s' : ↥(M.obsNextStateSupport obs),
        if hs' : s'.1 ≠ sg then
          if j = T.idx hs' (ℓ.adm s') then (M.trans (obs t).1 (obs t).2.1 s'.1).toReal else 0
        else 0

lemma bellmanPolicyMatrix_toEuclideanLin_eq [DecidableEq S] [DecidableEq A] {m : ℕ}
    (obs : Fin m → S × A × ℝ) (hobs_ne : ∀ t : Fin m, (obs t).1 ≠ sg)
    (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1)
    [instF_obs : Fintype ↥(M.obsNextStateSupport obs)]
    (ℓ : M.SupportChoice (M.obsNextStateSupport obs))
    {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.greedySupportCone ℓ) (t : Fin m) :
    ((T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ).toEuclideanLin θ) t =
      M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1 := by
  classical
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_eq_sum]
  simp only [op_smul_eq_smul]
  have hrow : (∑ j : Fin dΘ, θ.ofLp j •
      ((T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ)ᵀ j)) t =
      θ (T.idx (hobs_ne t) (hobs_adm t)) -
        ∑ s' : ↥(M.obsNextStateSupport obs),
          (M.trans (obs t).1 (obs t).2.1 s'.1).toReal * T.qVal θ s'.1 (ℓ.act s') := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      bellmanPolicyMatrix, Matrix.of_apply, mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (T.idx (hobs_ne t) (hobs_adm t))
        (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      by_cases hs' : s'.1 ≠ sg
      · have hite : ∀ j : Fin dΘ,
            (if h : s'.1 ≠ sg then
                if j = T.idx h (ℓ.adm s') then (M.trans (obs t).1 (obs t).2.1 s'.1).toReal else 0
              else 0) =
              if j = T.idx hs' (ℓ.adm s') then (M.trans (obs t).1 (obs t).2.1 s'.1).toReal else 0 :=
          fun j ↦ dite_eq_left hs'
        simp_rw [hite]
        rw [Finset.sum_eq_single (T.idx hs' (ℓ.adm s'))
          (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [T.qVal_of_ne θ hs' (ℓ.adm s'), mul_comm]
      · have hite : ∀ j : Fin dΘ,
            (if h : s'.1 ≠ sg then
                if j = T.idx h (ℓ.adm s') then (M.trans (obs t).1 (obs t).2.1 s'.1).toReal else 0
              else 0) = 0 :=
          fun j ↦ dite_eq_right hs'
        simp_rw [hite, mul_zero, Finset.sum_const_zero]
        have hs'_eq : s'.1 = sg := not_not.1 hs'
        rw [hs'_eq, T.qVal_goal, mul_zero]
  have hsum_supp : (∑ s' : ↥(M.obsNextStateSupport obs),
      (M.trans (obs t).1 (obs t).2.1 s'.1).toReal * T.qVal θ s'.1 (ℓ.act s')) =
      ∑ s' : S, (M.trans (obs t).1 (obs t).2.1 s').toReal *
        finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s') := by
    have hsplit : (∑ s' : S, (M.trans (obs t).1 (obs t).2.1 s').toReal *
          finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')) =
        ∑ s' ∈ Finset.univ.filter (· ∈ M.obsNextStateSupport obs),
          (M.trans (obs t).1 (obs t).2.1 s').toReal *
            finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s') := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
        (· ∈ M.obsNextStateSupport obs)]
      have h0 : ∑ s' ∈ Finset.univ.filter (fun x ↦ x ∉ M.obsNextStateSupport obs),
          (M.trans (obs t).1 (obs t).2.1 s').toReal *
            finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s') = 0 := by
        refine Finset.sum_eq_zero fun s' hs' ↦ ?_
        have hn : s' ∉ M.obsNextStateSupport obs := (Finset.mem_filter.1 hs').2
        have hp0 : M.trans (obs t).1 (obs t).2.1 s' = 0 := by
          by_contra hpne
          exact hn ⟨t, (PMF.mem_support_iff _ _).2 hpne⟩
        rw [hp0, ENNReal.toReal_zero, zero_mul]
      rw [h0, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun s' _ ↦ s'.1)
      (fun s' _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s'.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.1 hb).2⟩, Finset.mem_univ _, rfl⟩)
      fun s' _ ↦ ?_
    congr 1
    exact le_antisymm (le_finsetMax_iff (M.nonempty_admissible s'.1) (ℓ.adm s'))
      ((finsetMax_le_iff _).2 fun a ha ↦ hθ s' a ha)
  rw [hrow, hsum_supp, M.bellmanResidual_def, T.qVal_of_ne θ (hobs_ne t) (hobs_adm t)]

lemma obsGaussianLikelihood_eq_on_greedySupportCone [DecidableEq S] [DecidableEq A] {m : ℕ}
    (obs : Fin m → S × A × ℝ) (hobs_ne : ∀ t : Fin m, (obs t).1 ≠ sg)
    (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1)
    [instF_obs : Fintype ↥(M.obsNextStateSupport obs)]
    (ℓ : M.SupportChoice (M.obsNextStateSupport obs))
    (η : ℝ) {θ : EuclideanSpace ℝ (Fin dΘ)} (hθ : θ ∈ T.greedySupportCone ℓ) :
    M.obsGaussianLikelihood T.qVal obs η θ =
      ∏ t : Fin m,
        gaussianPDFReal ((T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ).toEuclideanLin θ t)
          ⟨η ^ 2, sq_nonneg η⟩ ((obs t).2.2) := by
  rw [obsGaussianLikelihood_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [gaussianKernel_def, T.bellmanPolicyMatrix_toEuclideanLin_eq obs hobs_ne hobs_adm ℓ hθ t]

end TabularQ

end FiniteMDP

end TabularSupportPartition

section TruncatedGaussianMixture

private lemma multivariateGaussian_measure_eq_ofReal_integral {dΘ : ℕ}
    (μ : EuclideanSpace ℝ (Fin dΘ)) {S_cov : Matrix (Fin dΘ) (Fin dΘ) ℝ} (hS : S_cov.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin dΘ))} (hA : MeasurableSet A) :
    multivariateGaussian μ S_cov A =
      ENNReal.ofReal (∫ θ in A, multivariateGaussianPDFReal μ S_cov θ ∂volume) := by
  have hwd : multivariateGaussian μ S_cov =
      volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ S_cov x)) := by
    simpa only [multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hS μ
  have hint : Integrable (fun θ ↦ multivariateGaussianPDFReal μ S_cov θ) volume :=
    integrable_of_eq_withDensity hwd
      (measurable_multivariateGaussianPDFReal μ S_cov).aemeasurable
      (ae_of_all _ fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
  rw [hwd, withDensity_apply _ hA]
  exact (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)).symm

namespace FiniteMDP

namespace TabularQ

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] {M : FiniteMDP S A}
variable {sg : S} {ag : A} {dΘ : ℕ} (T : M.TabularQ sg ag dΘ)

/-- **Remark 3 (`\label{rmk:psrl_extension}`) & Proposition 1 decomposition (general `obs`)**:
for any tabular model `Q_θ` under Assumption 1, isotropic Gaussian prior `∏_j 𝒩(θ_j; 0, σ^2)`,
and Gaussian-likelihood observations `obs : Fin m → S × A × ℝ` (possibly repeated with noisy
rewards), the posterior is a mixture of truncated Gaussians over `L^{D_τ}` with exact
`ENNReal` and Lebesgue-integral forms, and positive finite normalizing constant. -/
theorem obsGaussianPosterior_eq_mixture [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {m : ℕ} (obs : Fin m → S × A × ℝ)
    (hobs_ne : ∀ t : Fin m, (obs t).1 ≠ sg)
    (hobs_adm : ∀ t : Fin m, (obs t).2.1 ∈ M.admissible (obs t).1)
    [instF_obs : Fintype ↥(M.obsNextStateSupport obs)]
    [instC_obs : Fintype (M.SupportChoice (M.obsNextStateSupport obs))]
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    let rVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun t ↦ (obs t).2.2
    let w : M.SupportChoice (M.obsNextStateSupport obs) → ℝ := fun ℓ ↦
      multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin m))
        (bellmanObsCov σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ)) rVec
    let postLaw : M.SupportChoice (M.obsNextStateSupport obs) →
        Measure (EuclideanSpace ℝ (Fin dΘ)) := fun ℓ ↦
      multivariateGaussian
        (bellmanCondMean σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ) rVec)
        (bellmanCondCov σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ))
    0 < M.obsGaussianNormalizing T.qVal obs η (gaussianPriorDensity σ) ∧
      M.obsGaussianNormalizing T.qVal obs η (gaussianPriorDensity σ) < ⊤ ∧
      (∀ (E : Set (EuclideanSpace ℝ (Fin dΘ))), MeasurableSet E →
        M.obsGaussianPosterior T.qVal obs η (gaussianPriorDensity σ) E =
          (∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
              ENNReal.ofReal (w ℓ) * postLaw ℓ (E ∩ T.greedySupportCone ℓ)) /
            (∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
              ENNReal.ofReal (w ℓ) * postLaw ℓ (T.greedySupportCone ℓ))) ∧
      (∀ (E : Set (EuclideanSpace ℝ (Fin dΘ))), MeasurableSet E →
        (M.obsGaussianPosterior T.qVal obs η (gaussianPriorDensity σ)).real E =
          (∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
              w ℓ * ∫ θ in E ∩ T.greedySupportCone ℓ,
                multivariateGaussianPDFReal
                  (bellmanCondMean σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ) rVec)
                  (bellmanCondCov σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ)) θ
                    ∂volume) /
            (∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
              w ℓ * ∫ θ in T.greedySupportCone ℓ,
                multivariateGaussianPDFReal
                  (bellmanCondMean σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ) rVec)
                  (bellmanCondCov σ η (T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ)) θ
                    ∂volume)) := by
  classical
  dsimp only
  set rVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun t ↦ (obs t).2.2
  let Bfn := fun ℓ : M.SupportChoice (M.obsNextStateSupport obs) ↦
    T.bellmanPolicyMatrix obs hobs_ne hobs_adm ℓ
  let w : M.SupportChoice (M.obsNextStateSupport obs) → ℝ := fun ℓ ↦
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin m)) (bellmanObsCov σ η (Bfn ℓ)) rVec
  let postLaw : M.SupportChoice (M.obsNextStateSupport obs) →
      Measure (EuclideanSpace ℝ (Fin dΘ)) := fun ℓ ↦
    multivariateGaussian (bellmanCondMean σ η (Bfn ℓ) rVec) (bellmanCondCov σ η (Bfn ℓ))
  let dens : EuclideanSpace ℝ (Fin dΘ) → ℝ := fun θ ↦
    gaussianPriorDensity σ θ * M.obsGaussianLikelihood T.qVal obs η θ
  have hpiece : ∀ ℓ (θ : EuclideanSpace ℝ (Fin dΘ)), θ ∈ T.greedySupportCone ℓ →
      dens θ = w ℓ * multivariateGaussianPDFReal (bellmanCondMean σ η (Bfn ℓ) rVec)
        (bellmanCondCov σ η (Bfn ℓ)) θ := fun ℓ θ hθ ↦ by
    dsimp only [dens]
    rw [T.obsGaussianLikelihood_eq_on_greedySupportCone obs hobs_ne hobs_adm ℓ η hθ]
    simpa [rVec, w, Bfn] using
      multivariateGaussianPDFReal_bellman_factorization hσ hη (Bfn ℓ) θ rVec
  have hw_pos : ∀ ℓ, 0 < w ℓ := fun ℓ ↦
    multivariateGaussianPDFReal_pos (bellmanObsCov_posDef hσ hη (Bfn ℓ)).det_pos 0 rVec
  have hpiece_lint : ∀ (E : Set (EuclideanSpace ℝ (Fin dΘ))) (ℓ), MeasurableSet E →
      ∫⁻ θ in E ∩ T.greedySupportCone ℓ, ENNReal.ofReal (dens θ) ∂volume =
        ENNReal.ofReal (w ℓ) * postLaw ℓ (E ∩ T.greedySupportCone ℓ) := by
    intro E ℓ hE
    have hcongr : ∫⁻ θ in E ∩ T.greedySupportCone ℓ, ENNReal.ofReal (dens θ) ∂volume =
        ∫⁻ θ in E ∩ T.greedySupportCone ℓ,
          ENNReal.ofReal (w ℓ) * multivariateGaussianPDF
            (bellmanCondMean σ η (Bfn ℓ) rVec) (bellmanCondCov σ η (Bfn ℓ)) θ ∂volume := by
      refine setLIntegral_congr_fun (hE.inter (T.measurableSet_greedySupportCone ℓ))
        fun θ hθ ↦ ?_
      rw [hpiece ℓ θ hθ.2, ENNReal.ofReal_mul (hw_pos ℓ).le, multivariateGaussianPDF_def]
    dsimp only [postLaw]
    rw [hcongr, lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _),
      multivariateGaussian_eq_withDensity (bellmanCondCov_posDef hσ hη (Bfn ℓ)),
      withDensity_apply _ (hE.inter (T.measurableSet_greedySupportCone ℓ))]
  have hnum_lint : ∀ (E : Set (EuclideanSpace ℝ (Fin dΘ))), MeasurableSet E →
      ∫⁻ θ in E, ENNReal.ofReal (dens θ) ∂volume =
        ∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
          ENNReal.ofReal (w ℓ) * postLaw ℓ (E ∩ T.greedySupportCone ℓ) := by
    intro E hE
    have hcover : E = ⋃ ℓ ∈ (Finset.univ : Finset (M.SupportChoice (M.obsNextStateSupport obs))),
        (E ∩ T.greedySupportCone ℓ) := by
      ext θ
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hθE
        have hmem :
            θ ∈ ⋃ ℓ : M.SupportChoice (M.obsNextStateSupport obs), T.greedySupportCone ℓ := by
          rw [T.iUnion_greedySupportCone_eq_univ]; trivial
        obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.1 hmem
        exact ⟨ℓ, hθE, hℓ⟩
      · rintro ⟨_, hθE, _⟩; exact hθE
    conv_lhs => rw [hcover]
    rw [lintegral_biUnion_finset₀
      (fun ℓ₁ _ ℓ₂ _ hne ↦ measure_mono_null
        (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
        (T.volume_greedySupportCone_inter_eq_zero hSSP hne))
      (fun ℓ _ ↦ (hE.inter (T.measurableSet_greedySupportCone ℓ)).nullMeasurableSet)]
    exact Finset.sum_congr rfl fun ℓ _ ↦ hpiece_lint E ℓ hE
  have hZ_eq : M.obsGaussianNormalizing T.qVal obs η (gaussianPriorDensity σ) =
      ∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
        ENNReal.ofReal (w ℓ) * postLaw ℓ (T.greedySupportCone ℓ) := by
    rw [obsGaussianNormalizing, ← setLIntegral_univ]
    have heq := hnum_lint Set.univ MeasurableSet.univ
    simpa only [Set.univ_inter] using heq
  have hZ_lt : M.obsGaussianNormalizing T.qVal obs η (gaussianPriorDensity σ) < ⊤ := by
    rw [hZ_eq, ENNReal.sum_lt_top]
    intro ℓ _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hZ_pos : 0 < M.obsGaussianNormalizing T.qVal obs η (gaussianPriorDensity σ) := by
    rw [obsGaussianNormalizing, ← setLIntegral_univ, setLIntegral_pos_iff]
    · have hsupp : Function.support
          (fun θ ↦ ENNReal.ofReal (gaussianPriorDensity σ θ *
            M.obsGaussianLikelihood T.qVal obs η θ)) = Set.univ := by
        ext θ
        simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
          not_le]
        refine mul_pos (Finset.prod_pos fun _ _ ↦
            gaussianPDFReal_pos _ _ _ (NNReal.coe_ne_zero.1 (pow_ne_zero 2 hσ.ne'))) ?_
        rw [obsGaussianLikelihood_def]
        exact Finset.prod_pos fun _ _ ↦ gaussianKernel_pos hη.ne' _ _
      rw [hsupp, Set.univ_inter]
      exact IsOpen.measure_pos volume isOpen_univ Set.univ_nonempty
    · have hcont_like : Continuous (M.obsGaussianLikelihood T.qVal obs η) := by
        change Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦
          M.obsGaussianLikelihood T.qVal obs η θ)
        simp only [obsGaussianLikelihood_def, gaussianKernel_def, gaussianPDFReal]
        refine continuous_finset_prod_fn Finset.univ _ fun t _ ↦ ?_
        have hbell : Continuous (fun θ : EuclideanSpace ℝ (Fin dΘ) ↦
            M.bellmanResidual T.qVal θ (obs t).1 (obs t).2.1) := by
          simp_rw [M.bellmanResidual_def]
          have h1 : Continuous (fun θ ↦ T.qVal θ (obs t).1 (obs t).2.1) :=
            T.continuous_qVal _ _
          have h2 : Continuous (fun θ ↦ ∑ s' : S,
              (M.trans (obs t).1 (obs t).2.1 s').toReal *
                finsetMax (M.admissible s') (M.nonempty_admissible s') (T.qVal θ s')) :=
            continuous_finset_sum_fn Finset.univ _ fun s' _ ↦
              continuous_const.mul (continuous_finsetMax_fn (M.admissible s')
                (M.nonempty_admissible s') (fun a θ ↦ T.qVal θ s' a)
                (fun a _ ↦ T.continuous_qVal s' a))
          exact h1.sub h2
        fun_prop
      exact ((continuous_gaussianPriorDensity σ).mul hcont_like).measurable.ennreal_ofReal
  refine ⟨hZ_pos, hZ_lt, fun E hE ↦ ?_, fun E hE ↦ ?_⟩
  · rw [M.obsGaussianPosterior_apply T.qVal obs η (gaussianPriorDensity σ) hE,
      hnum_lint E hE, hZ_eq, div_eq_mul_inv, mul_comm]
  · have hlint_eq_real : ∀ (F : Set (EuclideanSpace ℝ (Fin dΘ))) (ℓ), MeasurableSet F →
        postLaw ℓ (F ∩ T.greedySupportCone ℓ) =
          ENNReal.ofReal (∫ θ in F ∩ T.greedySupportCone ℓ,
            multivariateGaussianPDFReal (bellmanCondMean σ η (Bfn ℓ) rVec)
              (bellmanCondCov σ η (Bfn ℓ)) θ ∂volume) :=
      fun F ℓ hF ↦ multivariateGaussian_measure_eq_ofReal_integral _
        (bellmanCondCov_posDef hσ hη (Bfn ℓ)) (hF.inter (T.measurableSet_greedySupportCone ℓ))
    have hZ_real : (M.obsGaussianNormalizing T.qVal obs η (gaussianPriorDensity σ)).toReal =
        ∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
          w ℓ * ∫ θ in T.greedySupportCone ℓ,
            multivariateGaussianPDFReal (bellmanCondMean σ η (Bfn ℓ) rVec)
              (bellmanCondCov σ η (Bfn ℓ)) θ ∂volume := by
      rw [hZ_eq, ENNReal.toReal_sum (fun ℓ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _))]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hU := hlint_eq_real Set.univ ℓ MeasurableSet.univ
      rw [Set.univ_inter] at hU
      rw [hU, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_pos ℓ).le,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
          multivariateGaussianPDFReal_nonneg _ _ _)]
    have hE_real : (∫⁻ θ in E, ENNReal.ofReal (dens θ) ∂volume).toReal =
        ∑ ℓ : M.SupportChoice (M.obsNextStateSupport obs),
          w ℓ * ∫ θ in E ∩ T.greedySupportCone ℓ,
            multivariateGaussianPDFReal (bellmanCondMean σ η (Bfn ℓ) rVec)
              (bellmanCondCov σ η (Bfn ℓ)) θ ∂volume := by
      rw [hnum_lint E hE, ENNReal.toReal_sum (fun ℓ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _))]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hlint_eq_real E ℓ hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_pos ℓ).le,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
          multivariateGaussianPDFReal_nonneg _ _ _)]
    rw [measureReal_def, M.obsGaussianPosterior_apply T.qVal obs η (gaussianPriorDensity σ) hE,
      ENNReal.toReal_mul, ENNReal.toReal_inv, hZ_real, hE_real, div_eq_mul_inv, mul_comm]

/-- **Proposition 1 (`\label{prop:psrl_new}`, Eq. `\label{eqn:gaussianintegralformula}`)**:
for a tabular parametrisation `Q_θ` under Assumption 1, isotropic Gaussian prior
`∏_j 𝒩(θ_j; 0, σ^2)`, and Gaussian smoothing kernel `K_ε` (`ε > 0`), the approximate
posterior `\hat{p}_ε(E | D_τ)` is the truncated-Gaussian mixture over `ℓ ∈ L^{D_τ}`. -/
theorem gaussianApproxPosterior_eq_mixture [DecidableEq S] [DecidableEq A]
    (hSSP : M.IsSSP sg ag) {n : ℕ} (D : M.UniqueDataset sg n)
    [instF : Fintype ↥(M.nextStateSupport D)]
    [instC : Fintype (M.SupportChoice (M.nextStateSupport D))]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    let obs : Fin n → S × A × ℝ := fun i ↦
      (D.state i, D.action i, M.meanReward (D.state i) (D.action i))
    let rBar : EuclideanSpace ℝ (Fin n) := M.datasetMeanReward D
    let w : M.SupportChoice (M.nextStateSupport D) → ℝ := fun ℓ ↦
      multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n))
        (bellmanObsCov σ ε
          (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ))
        rBar
    let postLaw : M.SupportChoice (M.nextStateSupport D) →
        Measure (EuclideanSpace ℝ (Fin dΘ)) := fun ℓ ↦
      multivariateGaussian
        (bellmanCondMean σ ε
          (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ) rBar)
        (bellmanCondCov σ ε
          (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ))
    ∀ (E : Set (EuclideanSpace ℝ (Fin dΘ))), MeasurableSet E →
      M.gaussianApproxPosterior D T.qVal ε (gaussianPriorDensity σ) E =
        (∑ ℓ : M.SupportChoice (M.nextStateSupport D),
            ENNReal.ofReal (w ℓ) * postLaw ℓ (E ∩ T.greedySupportCone ℓ)) /
          (∑ ℓ : M.SupportChoice (M.nextStateSupport D),
            ENNReal.ofReal (w ℓ) * postLaw ℓ (T.greedySupportCone ℓ)) ∧
      (M.gaussianApproxPosterior D T.qVal ε (gaussianPriorDensity σ)).real E =
        (∑ ℓ : M.SupportChoice (M.nextStateSupport D),
            w ℓ * ∫ θ in E ∩ T.greedySupportCone ℓ,
              multivariateGaussianPDFReal
                (bellmanCondMean σ ε
                  (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ) rBar)
                (bellmanCondCov σ ε
                  (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ)) θ
                    ∂volume) /
          (∑ ℓ : M.SupportChoice (M.nextStateSupport D),
            w ℓ * ∫ θ in T.greedySupportCone ℓ,
              multivariateGaussianPDFReal
                (bellmanCondMean σ ε
                  (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ) rBar)
                (bellmanCondCov σ ε
                  (T.bellmanPolicyMatrix obs D.ne_goal D.admissible (instF_obs := instF) ℓ)) θ
                    ∂volume) := by
  intro obs rBar w postLaw E hE
  dsimp only [w, postLaw]
  obtain ⟨_, _, h1, h2⟩ :=
    T.obsGaussianPosterior_eq_mixture hSSP obs D.ne_goal D.admissible
      (instF_obs := instF) (instC_obs := instC) hσ hε
  have hr : (WithLp.toLp 2 fun t ↦ (obs t).2.2) = rBar := rfl
  have hobs : M.obsGaussianPosterior T.qVal obs ε (gaussianPriorDensity σ) =
      M.gaussianApproxPosterior D T.qVal ε (gaussianPriorDensity σ) :=
    M.obsGaussianPosterior_dataset D T.qVal ε (gaussianPriorDensity σ)
  rw [← hobs, ← hr]
  exact ⟨h1 E hE, h2 E hE⟩

end TabularQ

end FiniteMDP

end TruncatedGaussianMixture

end Papers.arxiv_2606_04845

end
end
