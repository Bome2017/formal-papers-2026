module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2607_13243.Identifiability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Likelihood Invariance, Local Non-Identifiability, and Generic Submersion

Formalizes Sections 2 and 3 introduction of Wang, Han, and Li (`\label{sec:pre}`,
`\eqref{eq:prior}`, `\eqref{eq:xi}`–`\eqref{eq:dxi}`, L134–218): Bayesian
likelihood invariance along level sets `\mathcal{M}_{\boldsymbol{c}}`, implicit-function local
non-identifiability, and the generic rank-`q` algebraic variety null-locus and coarea theorems.

## Main declarations
- `Papers.arxiv_2607_13243.negativeLogLikelihoodSum`,
  `Papers.arxiv_2607_13243.unnormalizedLikelihood`,
  `Papers.arxiv_2607_13243.normalizedPosterior`,
  `Papers.arxiv_2607_13243.normalizedPosterior_div_eq_on_identifiableLevelSet`: likelihood and
  posterior ratio invariance along identifiable level sets.
- `Papers.arxiv_2607_13243.evalJacobianMatrix`,
  `Papers.arxiv_2607_13243.isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero`,
  `Papers.arxiv_2607_13243.exists_isStructurallyNonIdentifiableCoord_of_generic_rank_lt`:
  implicit-function local non-identifiability when `q < p + n`.
- `Papers.arxiv_2607_13243.exists_minorPoly_ne_zero_of_generic_rank`,
  `Papers.arxiv_2607_13243.volume_not_surjective_fderiv_eq_zero`,
  `Papers.arxiv_2607_13243.lintegral_posterior_eq_lintegral_marginal_of_generic_rank`: algebraic
  variety null-locus theorem and generic coarea marginalization.

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 2 (`\label{sec:pre}`, `\eqref{eq:prior}`) and Section 3 (`\label{sec:meth}`,
  `\eqref{eq:xi}`–`\eqref{eq:dxi}`, `\eqref{eq:pic}`).
-/

public section
noncomputable section

open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2607_13243

/-! ### 1. Likelihood Invariance and Posterior Ratios on Level Sets -/
section LikelihoodInvariance

section LikelihoodDefs
variable {T m : ℕ} {E : Type*} (ρ : EuclideanSpace ℝ (Fin m) → ℝ)
  (yObs : Fin T → EuclideanSpace ℝ (Fin m)) (yPred : E → Fin T → EuclideanSpace ℝ (Fin m))

/-- Negative log-likelihood sum `\sum_{i=1}^T \rho(y_i - y(t_i; \theta))`. -/
@[expose] def negativeLogLikelihoodSum (θ : E) : ℝ := ∑ k : Fin T, ρ (yObs k - yPred θ k)
theorem negativeLogLikelihoodSum_def : negativeLogLikelihoodSum ρ yObs yPred =
    fun θ ↦ ∑ k : Fin T, ρ (yObs k - yPred θ k) := rfl
@[simp, grind =] theorem negativeLogLikelihoodSum_apply (θ : E) :
    negativeLogLikelihoodSum ρ yObs yPred θ = ∑ k : Fin T, ρ (yObs k - yPred θ k) := rfl

/-- Unnormalized likelihood `L(\theta; D) = \exp(-\sum_{i=1}^T \rho(y_i - y(t_i; \theta)))`. -/
@[expose] def unnormalizedLikelihood (θ : E) : ℝ :=
  Real.exp (-negativeLogLikelihoodSum ρ yObs yPred θ)
theorem unnormalizedLikelihood_def : unnormalizedLikelihood ρ yObs yPred =
    fun θ ↦ Real.exp (-negativeLogLikelihoodSum ρ yObs yPred θ) := rfl
@[simp, grind =] theorem unnormalizedLikelihood_apply (θ : E) :
    unnormalizedLikelihood ρ yObs yPred θ =
      Real.exp (-negativeLogLikelihoodSum ρ yObs yPred θ) := rfl
end LikelihoodDefs

section PosteriorDefs
variable {E : Type*} (likelihood prior₀ : E → ℝ) (Θ : Set E)

/-- Product `\tilde{\pi}(\theta) = L(\theta; D) \mathbf{1}_{\theta\in\Theta} p_0(\theta)`. -/
theorem unnormalizedPosterior_eq_mul (θ : E) :
    unnormalizedPosterior likelihood prior₀ Θ θ = likelihood θ * Θ.indicator prior₀ θ := by
  by_cases hθ : θ ∈ Θ <;> simp [unnormalizedPosterior_apply, hθ]

/-- Normalized Bayesian posterior density `\pi(\theta \mid D) = L(\theta; D) p(\theta) / Z`. -/
@[expose] def normalizedPosterior (Z : ℝ) (θ : E) : ℝ :=
  unnormalizedPosterior likelihood prior₀ Θ θ / Z
theorem normalizedPosterior_def (Z : ℝ) : normalizedPosterior likelihood prior₀ Θ Z =
    fun θ ↦ unnormalizedPosterior likelihood prior₀ Θ θ / Z := rfl
@[simp, grind =] theorem normalizedPosterior_apply (Z : ℝ) (θ : E) :
    normalizedPosterior likelihood prior₀ Θ Z θ =
      unnormalizedPosterior likelihood prior₀ Θ θ / Z := rfl

/-- When `Z = \int_\Theta L(\theta; D) p_0(\theta) d\mu \neq 0`, `\pi(\theta \mid D)` integrates
to `1`. -/
theorem integral_normalizedPosterior_eq_one [MeasurableSpace E] (μ : Measure E)
    (hΘ : MeasurableSet Θ) (hZ : (∫ θ in Θ, likelihood θ * prior₀ θ ∂μ) ≠ 0) :
    ∫ θ, normalizedPosterior likelihood prior₀ Θ
      (∫ x in Θ, likelihood x * prior₀ x ∂μ) θ ∂μ = 1 := by
  simp_rw [normalizedPosterior_apply, unnormalizedPosterior_apply]
  rw [integral_div, integral_indicator hΘ, div_self hZ]
end PosteriorDefs

section ObsLevelSet
variable {p n m q T : ℕ} (M : ParametricODEModel p n m) (ξ : RationalCombinationMap (p + n) q)
  (Θ : Set (EuclideanSpace ℝ (Fin (p + n)))) (I : Set ℝ) (c : EuclideanSpace ℝ (Fin q))

/-- Parameters in the same identifiable level set produce identical observable outputs on `I`. -/
theorem outputAt_eq_of_mem_identifiableLevelSet
    (hobs : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ξ.eval θ₁ = ξ.eval θ₂ → M.IsObsEquivalentOn I θ₁ θ₂)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin (p + n))} (h₁ : θ₁ ∈ identifiableLevelSet ξ Θ c)
    (h₂ : θ₂ ∈ identifiableLevelSet ξ Θ c) {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx₁ : M.IsTrajectory θ₁ I x₁) (hx₂ : M.IsTrajectory θ₂ I x₂) {t : ℝ} (ht : t ∈ I) :
    M.outputAt θ₁ x₁ t = M.outputAt θ₂ x₂ t :=
  hobs θ₁ h₁.1 θ₂ h₂.1 (h₁.2.trans h₂.2.symm) x₁ x₂ hx₁ hx₂ t ht

section DiscreteObs
variable (hobs : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ξ.eval θ₁ = ξ.eval θ₂ → M.IsObsEquivalentOn I θ₁ θ₂)
  (xSol : EuclideanSpace ℝ (Fin (p + n)) → ℝ → EuclideanSpace ℝ (Fin n))
  (hx : ∀ θ ∈ Θ, M.IsTrajectory θ I (xSol θ)) (tObs : Fin T → ℝ) (ht : ∀ k : Fin T, tObs k ∈ I)
  (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (yObs : Fin T → EuclideanSpace ℝ (Fin m))
include hobs hx ht

/-- The negative log-likelihood sum is constant on each `identifiableLevelSet ξ Θ c`. -/
theorem negativeLogLikelihoodSum_eq_on_identifiableLevelSet {θ₁ θ₂}
    (h₁ : θ₁ ∈ identifiableLevelSet ξ Θ c) (h₂ : θ₂ ∈ identifiableLevelSet ξ Θ c) :
    negativeLogLikelihoodSum ρ yObs (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k)) θ₁ =
      negativeLogLikelihoodSum ρ yObs (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k)) θ₂ :=
  Finset.sum_congr rfl fun k _ ↦ congrArg (fun y ↦ ρ (yObs k - y))
    (outputAt_eq_of_mem_identifiableLevelSet M ξ Θ I c hobs h₁ h₂ (hx θ₁ h₁.1) (hx θ₂ h₂.1)
      (ht k))

/-- The unnormalized likelihood `L(\theta; D)` is constant on `identifiableLevelSet ξ Θ c`. -/
theorem unnormalizedLikelihood_eq_on_identifiableLevelSet {θ₁ θ₂}
    (h₁ : θ₁ ∈ identifiableLevelSet ξ Θ c) (h₂ : θ₂ ∈ identifiableLevelSet ξ Θ c) :
    unnormalizedLikelihood ρ yObs (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k)) θ₁ =
      unnormalizedLikelihood ρ yObs (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k)) θ₂ := by
  simp only [unnormalizedLikelihood_apply, negativeLogLikelihoodSum_eq_on_identifiableLevelSet M ξ Θ
    I c hobs xSol hx tObs ht ρ yObs h₁ h₂]

/-- On `identifiableLevelSet ξ Θ c`, `\tilde{\pi}(\theta_1) p_0(\theta_2) =
\tilde{\pi}(\theta_2) p_0(\theta_1)`. -/
theorem unnormalizedPosterior_mul_prior_eq_on_identifiableLevelSet
    (p₀ : EuclideanSpace ℝ (Fin (p + n)) → ℝ) {θ₁ θ₂}
    (h₁ : θ₁ ∈ identifiableLevelSet ξ Θ c) (h₂ : θ₂ ∈ identifiableLevelSet ξ Θ c) :
    unnormalizedPosterior (unnormalizedLikelihood ρ yObs
        (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k))) p₀ Θ θ₁ * p₀ θ₂ =
      unnormalizedPosterior (unnormalizedLikelihood ρ yObs
        (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k))) p₀ Θ θ₂ * p₀ θ₁ := by
  simp only [unnormalizedPosterior_apply, indicator_of_mem h₁.1, indicator_of_mem h₂.1,
    unnormalizedLikelihood_eq_on_identifiableLevelSet M ξ Θ I c hobs xSol hx tObs ht ρ yObs h₁ h₂]
  ring

/-- On `identifiableLevelSet ξ Θ c`, `\tilde{\pi}(\theta_1) / \tilde{\pi}(\theta_2) =
p_0(\theta_1) / p_0(\theta_2)`. -/
theorem unnormalizedPosterior_div_eq_on_identifiableLevelSet
    (p₀ : EuclideanSpace ℝ (Fin (p + n)) → ℝ) {θ₁ θ₂}
    (h₁ : θ₁ ∈ identifiableLevelSet ξ Θ c) (h₂ : θ₂ ∈ identifiableLevelSet ξ Θ c) :
    unnormalizedPosterior (unnormalizedLikelihood ρ yObs
        (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k))) p₀ Θ θ₁ /
      unnormalizedPosterior (unnormalizedLikelihood ρ yObs
        (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k))) p₀ Θ θ₂ = p₀ θ₁ / p₀ θ₂ := by
  simp only [unnormalizedPosterior_apply, indicator_of_mem h₁.1, indicator_of_mem h₂.1,
    unnormalizedLikelihood_apply,
    negativeLogLikelihoodSum_eq_on_identifiableLevelSet M ξ Θ I c hobs xSol hx tObs ht ρ yObs h₁ h₂]
  exact mul_div_mul_left (p₀ θ₁) (p₀ θ₂) (Real.exp_ne_zero _)

/-- On `identifiableLevelSet ξ Θ c`, for `Z ≠ 0`, `\pi(\theta_1 \mid D) / \pi(\theta_2 \mid D)
= p_0(\theta_1) / p_0(\theta_2)`. -/
theorem normalizedPosterior_div_eq_on_identifiableLevelSet
    (p₀ : EuclideanSpace ℝ (Fin (p + n)) → ℝ) {Z : ℝ} (hZ : Z ≠ 0) {θ₁ θ₂}
    (h₁ : θ₁ ∈ identifiableLevelSet ξ Θ c) (h₂ : θ₂ ∈ identifiableLevelSet ξ Θ c) :
    normalizedPosterior (unnormalizedLikelihood ρ yObs
        (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k))) p₀ Θ Z θ₁ /
      normalizedPosterior (unnormalizedLikelihood ρ yObs
        (fun θ k ↦ M.outputAt θ (xSol θ) (tObs k))) p₀ Θ Z θ₂ = p₀ θ₁ / p₀ θ₂ := by
  simp only [normalizedPosterior_apply, div_div_div_cancel_right₀ hZ]
  exact unnormalizedPosterior_div_eq_on_identifiableLevelSet M ξ Θ I c hobs xSol hx tObs ht ρ
    yObs p₀ h₁ h₂
end DiscreteObs
end ObsLevelSet
end LikelihoodInvariance

/-! ### 2. Local Non-Identifiability from Rational Identifiable Combinations -/
section LocalNonIdentifiability

/-- Rank-nullity: if `q < d`, every continuous linear map `ℝ^d → ℝ^q` has a nonzero kernel. -/
theorem exists_ker_ne_zero_of_lt {d q : ℕ} (hq : q < d)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    ∃ v : EuclideanSpace ℝ (Fin d), L v = 0 ∧ v ≠ 0 := by
  have hpos : 0 < Module.finrank ℝ L.toLinearMap.ker := by
    have := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have : Module.finrank ℝ L.toLinearMap.range ≤ q :=
      (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := q))
    have : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot fun (hb : L.toLinearMap.ker = ⊥) ↦
    Nat.lt_irrefl 0 (by rwa [hb, finrank_bot] at hpos)

/-- Jacobian matrix `D\boldsymbol{\xi}(\boldsymbol{\theta}) \in \mathbb{R}^{q \times d}`. -/
@[expose] def evalJacobianMatrix {d q : ℕ} (ξ : RationalCombinationMap d q)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin q) (Fin d) ℝ :=
  Matrix.of fun j i ↦ fderiv ℝ ξ.eval θ (EuclideanSpace.single i 1) j
theorem evalJacobianMatrix_def {d q : ℕ} (ξ : RationalCombinationMap d q) : evalJacobianMatrix ξ =
    fun θ ↦ Matrix.of fun j i ↦ fderiv ℝ ξ.eval θ (EuclideanSpace.single i 1) j := rfl
@[simp, grind =] theorem evalJacobianMatrix_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin q) (i : Fin d) :
    evalJacobianMatrix ξ θ j i = fderiv ℝ ξ.eval θ (EuclideanSpace.single i 1) j := rfl

private theorem fderiv_sum_single_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (θ : EuclideanSpace ℝ (Fin d)) (σ : Fin q → Fin d) (u : Fin q → ℝ) (j : Fin q) :
    fderiv ℝ ξ.eval θ (∑ k : Fin q, u k • EuclideanSpace.single (σ k) 1) j =
      ((evalJacobianMatrix ξ θ).submatrix id σ).mulVec u j := by
  rw [_root_.map_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- A nonsingular `q × q` column minor of `Dξ(θStar)` along `σ` implies surjectivity. -/
theorem surjective_fderiv_of_minor_det_ne_zero {d q : ℕ} (ξ : RationalCombinationMap d q)
    {θStar : EuclideanSpace ℝ (Fin d)} (σ : Fin q → Fin d)
    (hdet : ((evalJacobianMatrix ξ θStar).submatrix id σ).det ≠ 0) :
    Surjective (fderiv ℝ ξ.eval θStar) := by
  let A := (evalJacobianMatrix ξ θStar).submatrix id σ
  refine fun y ↦ ⟨∑ k : Fin q, (A⁻¹.mulVec y.ofLp) k • EuclideanSpace.single (σ k) 1, ?_⟩
  ext j; rw [fderiv_sum_single_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- A nonsingular `q × q` column minor along `σ` and `i ∉ Set.range σ` yield a kernel vector
with nonzero `i`-th entry. -/
theorem exists_ker_coord_ne_zero_of_minor_det_ne_zero {d q : ℕ} (ξ : RationalCombinationMap d q)
    {θStar : EuclideanSpace ℝ (Fin d)} (σ : Fin q → Fin d) {i : Fin d} (hi : i ∉ Set.range σ)
    (hdet : ((evalJacobianMatrix ξ θStar).submatrix id σ).det ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin d), fderiv ℝ ξ.eval θStar v = 0 ∧ v i ≠ 0 := by
  let A := (evalJacobianMatrix ξ θStar).submatrix id σ
  let b : Fin q → ℝ := fun j ↦ -fderiv ℝ ξ.eval θStar (EuclideanSpace.single i 1) j
  refine ⟨EuclideanSpace.single i 1 +
      ∑ k : Fin q, (A⁻¹.mulVec b) k • EuclideanSpace.single (σ k) 1, ?_, ?_⟩
  · ext j; rw [map_add, WithLp.ofLp_add, Pi.add_apply, fderiv_sum_single_apply,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]; simp [b]
  · simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi ⟨k, h.symm⟩), mul_zero]]; simp

/-- Smooth curve in `Θ ∩ ξ.regularDomain` through `θStar` along a kernel vector `v` of
`Dξ(θStar)` on which `ξ.eval` is locally constant. -/
theorem exists_smooth_curve_on_levelSet_of_surjective {d q : ℕ} (ξ : RationalCombinationMap d q)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θStar v : EuclideanSpace ℝ (Fin d)}
    (hint : θStar ∈ interior Θ) (hreg : θStar ∈ ξ.regularDomain)
    (hsurj : Surjective (fderiv ℝ ξ.eval θStar)) (hv : fderiv ℝ ξ.eval θStar v = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), γ 0 = θStar ∧ ContDiffAt ℝ ⊤ γ 0 ∧
      HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Θ ∩ ξ.regularDomain ∧ ξ.eval (γ t) = ξ.eval θStar := by
  have hf_cd := (contDiffOn_eval ξ).contDiffAt ((isOpen_regularDomain ξ).mem_nhds hreg)
  obtain ⟨P, hP⟩ := (fderiv ℝ ξ.eval θStar).ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin q))
      (fderiv ℝ ξ.eval θStar).ker :=
    { leftFun := ξ.eval, leftDeriv := fderiv ℝ ξ.eval θStar, rightFun := fun x ↦ P (x - θStar),
      rightDeriv := P, pt := θStar, hasStrictFDerivAt_leftFun := hf_cd.hasStrictFDerivAt_fderiv
        (by simp), hasStrictFDerivAt_rightFun := P.hasStrictFDerivAt.comp θStar
        ((hasStrictFDerivAt_id θStar).sub_const θStar), range_leftDeriv :=
        LinearMap.range_eq_top.mpr hsurj, range_rightDeriv := LinearMap.range_eq_of_proj hP,
      isCompl_ker := LinearMap.isCompl_of_proj hP }
  have hprod : φ.prodFun φ.pt = (ξ.eval θStar, 0) := by simp [ImplicitFunctionData.prodFun_apply, φ]
  let vKer : (fderiv ℝ ξ.eval θStar).ker := ⟨v, hv⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ φ.implicitFunction (ξ.eval θStar) (t • vKer)
  have hγ0 : γ 0 = θStar := by simpa [γ, φ] using φ.implicitFunction_apply_image.self_of_nhds
  have hγ_cd : ContDiffAt ℝ ⊤ γ 0 := by
    have hφ : ContDiffAt ℝ ⊤ φ.implicitFunction.uncurry (ξ.eval θStar, (0 : ℝ) • vKer) := by
      simpa only [zero_smul] using hprod ▸ φ.contDiffAt_implicitFunction hf_cd
        ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt) (by simp)
    change ContDiffAt ℝ ⊤ (φ.implicitFunction.uncurry ∘ fun t : ℝ ↦ (ξ.eval θStar, t • vKer)) 0
    exact hφ.comp 0 (contDiff_const.prodMk (contDiff_id.smul contDiff_const)).contDiffAt
  have hγ_deriv : HasDerivAt γ v 0 := by
    let incl := (fderiv ℝ ξ.eval θStar).ker.subtypeL
    exact (by simpa [φ] using (φ.hasStrictFDerivAt_implicitFunction incl
      (by ext x; simp [φ, incl, hP]) (by ext x; simp [φ, incl])).hasFDerivAt :
      HasFDerivAt (φ.implicitFunction (ξ.eval θStar)) incl ((0 : ℝ) • vKer)).comp_hasDerivAt
        (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const vKer)
  have hc : Continuous fun t : ℝ ↦ t • vKer := continuous_id.smul continuous_const
  have hleft := φ.leftFun_implicitFunction; rw [hprod] at hleft
  refine ⟨γ, hγ0, hγ_cd, hγ_deriv, ((hγ_deriv.continuousAt.tendsto.eventually (hγ0.symm ▸
    (isOpen_interior.inter (isOpen_regularDomain ξ)).mem_nhds ⟨hint, hreg⟩)).mono
      fun _ ht ↦ ⟨interior_subset ht.1, ht.2⟩).and ?_⟩
  simpa [γ, φ] using (tendsto_const_nhds.prodMk_nhds
    (by simpa only [zero_smul] using hc.tendsto 0)).eventually hleft

/-- Around a regular submersion point `θStar ∈ interior Θ ∩ ξ.regularDomain` with kernel vector
`v` having `v i ≠ 0`, every open `V ∋ θStar` meets the level set with `θ i ≠ θStar i`. -/
theorem exists_nearby_mem_levelSet_coord_ne_of_surjective {d q : ℕ} (ξ : RationalCombinationMap d q)
    {Θ V : Set (EuclideanSpace ℝ (Fin d))} {θStar v : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hint : θStar ∈ interior Θ) (hreg : θStar ∈ ξ.regularDomain)
    (hsurj : Surjective (fderiv ℝ ξ.eval θStar)) (hv : fderiv ℝ ξ.eval θStar v = 0)
    (hvi : v i ≠ 0) (hVopen : IsOpen V) (hVmem : θStar ∈ V) :
    ∃ θ ∈ Θ ∩ ξ.regularDomain ∩ V, ξ.eval θ = ξ.eval θStar ∧ θ i ≠ θStar i := by
  obtain ⟨γ, hγ0, _, hγ_deriv, hev⟩ :=
    exists_smooth_curve_on_levelSet_of_surjective ξ hint hreg hsurj hv
  have hproj : HasDerivAt (fun t ↦ γ t i) (v i) 0 :=
    ((ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t i - γ 0 i)) (𝓝[≠] 0) (𝓝 (v i)) := by
    simpa only [zero_add] using hproj.tendsto_slope_zero
  have hev_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t i ≠ θStar i :=
    (hsl.eventually (isOpen_ne.mem_nhds hvi)).mono fun t ht hEq ↦ ht (by simp [hγ0, hEq])
  obtain ⟨t, ht⟩ := (((hev.and (hγ_deriv.continuousAt.tendsto.eventually
    (hγ0.symm ▸ hVopen.mem_nhds hVmem))).filter_mono nhdsWithin_le_nhds).and hev_ne).exists
  exact ⟨γ t, ⟨ht.1.1.1, ht.1.2⟩, ht.1.1.2, ht.2⟩

/-- Around an interior regular submersion point `θStar` with `q < d`, some coordinate `i` varies
along the level set inside every neighborhood of `θStar`. -/
theorem exists_coord_nearby_mem_levelSet_of_lt {d q : ℕ} (hq : q < d)
    (ξ : RationalCombinationMap d q) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θStar : EuclideanSpace ℝ (Fin d)} (hint : θStar ∈ interior Θ)
    (hreg : θStar ∈ ξ.regularDomain) (hsurj : Surjective (fderiv ℝ ξ.eval θStar)) :
    ∃ i : Fin d, ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → θStar ∈ V →
      ∃ θ ∈ Θ ∩ ξ.regularDomain ∩ V, ξ.eval θ = ξ.eval θStar ∧ θ i ≠ θStar i := by
  obtain ⟨v, hv, hvne⟩ := exists_ker_ne_zero_of_lt hq (fderiv ℝ ξ.eval θStar)
  have ⟨i, hvi⟩ : ∃ i : Fin d, v i ≠ 0 := not_forall.mp fun h ↦ hvne (by ext i; simpa using h i)
  exact ⟨i, fun V hVopen hVmem ↦
    exists_nearby_mem_levelSet_coord_ne_of_surjective ξ hint hreg hsurj hv hvi hVopen hVmem⟩

/-- Structural local non-identifiability of `i` when a.e. admissible point is an interior regular
submersion point with a kernel vector having nonzero `i`-th entry. -/
theorem isStructurallyNonIdentifiableCoord_of_ae_ker_ne_zero {p n m q : ℕ}
    (M : ParametricODEModel p n m) (ξ : RationalCombinationMap (p + n) q) (I : Set ℝ)
    (i : Fin (p + n)) (hobs : ∀ θ₁ ∈ M.admissible, ∀ θ₂ ∈ M.admissible,
      ξ.eval θ₁ = ξ.eval θ₂ → M.IsObsEquivalentOn I θ₁ θ₂)
    (hae : ∀ᵐ θStar ∂(volume.restrict M.admissible),
      θStar ∈ interior M.admissible ∧ θStar ∈ ξ.regularDomain ∧
      Surjective (fderiv ℝ ξ.eval θStar) ∧
      ∃ v : EuclideanSpace ℝ (Fin (p + n)), fderiv ℝ ξ.eval θStar v = 0 ∧ v i ≠ 0) :
    IsStructurallyNonIdentifiableCoord M I i :=
  isStructurallyNonIdentifiableCoord_of_ae_exists_nearby M I i
    (hae.mono fun θStar ⟨hint, hreg, hsurj, v, hv, hvi⟩ V hVopen hVmem ↦ by
      obtain ⟨θ, ⟨⟨hθadm, _⟩, hθV⟩, hev, hne⟩ :=
        exists_nearby_mem_levelSet_coord_ne_of_surjective ξ hint hreg hsurj hv hvi hVopen hVmem
      exact ⟨θ, ⟨hθadm, hθV⟩, hobs θ hθadm θStar (interior_subset hint) hev, hne⟩)

/-- Structural local non-identifiability of coordinate `i` lying outside a `q`-element regular
dependent coordinate selection `σ` almost everywhere on `M.admissible`. -/
theorem isStructurallyNonIdentifiableCoord_of_ae_regular_split {p n m q : ℕ}
    (M : ParametricODEModel p n m) (ξ : RationalCombinationMap (p + n) q) (I : Set ℝ)
    (i : Fin (p + n)) (hobs : ∀ θ₁ ∈ M.admissible, ∀ θ₂ ∈ M.admissible,
      ξ.eval θ₁ = ξ.eval θ₂ → M.IsObsEquivalentOn I θ₁ θ₂)
    (hae : ∀ᵐ θStar ∂(volume.restrict M.admissible),
      θStar ∈ interior M.admissible ∧ θStar ∈ ξ.regularDomain ∧
      ∃ σ : Fin q → Fin (p + n), i ∉ Set.range σ ∧
        ((evalJacobianMatrix ξ θStar).submatrix id σ).det ≠ 0) :
    IsStructurallyNonIdentifiableCoord M I i :=
  isStructurallyNonIdentifiableCoord_of_ae_ker_ne_zero M ξ I i hobs
    (hae.mono fun _ ⟨hint, hreg, σ, hi, hdet⟩ ↦
      ⟨hint, hreg, surjective_fderiv_of_minor_det_ne_zero ξ σ hdet,
        exists_ker_coord_ne_zero_of_minor_det_ne_zero ξ σ hi hdet⟩)

end LocalNonIdentifiability

/-! ### 3. Generic Rank `q`, Algebraic Variety Null Locus, and Coarea -/
section GenericSubmersion

section JacobianPolys
variable {d q : ℕ} (ξ : RationalCombinationMap d q)

/-- Numerator polynomial of `(j, i)`-entry of `D\boldsymbol{\xi}` cleared by `Q_j^2`. -/
@[expose] def rationalJacobianPolyNum (j : Fin q) (i : Fin d) : MvPolynomial (Fin d) ℝ :=
  ξ.den j * MvPolynomial.pderiv i (ξ.num j) - ξ.num j * MvPolynomial.pderiv i (ξ.den j)
theorem rationalJacobianPolyNum_def : rationalJacobianPolyNum ξ = fun j i ↦
    ξ.den j * MvPolynomial.pderiv i (ξ.num j) - ξ.num j * MvPolynomial.pderiv i (ξ.den j) := rfl
@[simp, grind =] theorem rationalJacobianPolyNum_apply (j : Fin q) (i : Fin d) :
    rationalJacobianPolyNum ξ j i =
      ξ.den j * MvPolynomial.pderiv i (ξ.num j) - ξ.num j * MvPolynomial.pderiv i (ξ.den j) := rfl

/-- Polynomial `q × d` Jacobian matrix `(Q_j^2 (D\boldsymbol{\xi})_{j, i})`. -/
@[expose] def rationalJacobianPolyMatrix : Matrix (Fin q) (Fin d) (MvPolynomial (Fin d) ℝ) :=
  Matrix.of fun j i ↦ rationalJacobianPolyNum ξ j i
theorem rationalJacobianPolyMatrix_def :
    rationalJacobianPolyMatrix ξ = Matrix.of fun j i ↦ rationalJacobianPolyNum ξ j i := rfl
@[simp, grind =] theorem rationalJacobianPolyMatrix_apply (j : Fin q) (i : Fin d) :
    rationalJacobianPolyMatrix ξ j i = rationalJacobianPolyNum ξ j i := rfl

/-- On `ξ.regularDomain`, `evalPoly (rationalJacobianPolyNum ξ j i) θ = Q_j(θ)^2 (Dξ(θ))_{j,i}`. -/
theorem evalPoly_rationalJacobianPolyNum {θ : EuclideanSpace ℝ (Fin d)}
    (hreg : θ ∈ ξ.regularDomain) (j : Fin q) (i : Fin d) :
    evalPoly (rationalJacobianPolyNum ξ j i) θ =
      (evalPoly (ξ.den j) θ) ^ 2 * fderiv ℝ ξ.eval θ (EuclideanSpace.single i 1) j := by
  have hp : evalPoly (MvPolynomial.pderiv i (ξ.num j)) θ =
      fderiv ℝ (evalPoly (ξ.num j)) θ (EuclideanSpace.single i 1) :=
    (MvPolynomial.fderiv_eval_euclidean_single (ξ.num j) θ i).symm
  have hq : evalPoly (MvPolynomial.pderiv i (ξ.den j)) θ =
      fderiv ℝ (evalPoly (ξ.den j)) θ (EuclideanSpace.single i 1) :=
    (MvPolynomial.fderiv_eval_euclidean_single (ξ.den j) θ i).symm
  have hQ : evalPoly (ξ.den j) θ ≠ 0 := hreg j
  rw [rationalJacobianPolyNum_apply, evalPoly_apply, map_sub, map_mul, map_mul]
  change evalPoly (ξ.den j) θ * evalPoly (MvPolynomial.pderiv i (ξ.num j)) θ -
      evalPoly (ξ.num j) θ * evalPoly (MvPolynomial.pderiv i (ξ.den j)) θ = _
  rw [hp, hq, fderiv_eval_apply ξ hreg (EuclideanSpace.single i 1) j]; field_simp [hQ]

/-- Polynomial `q × q` minor determinant of `rationalJacobianPolyMatrix ξ` along columns `col`. -/
@[expose] def rationalJacobianMinorPoly (col : Fin q → Fin d) : MvPolynomial (Fin d) ℝ :=
  ((rationalJacobianPolyMatrix ξ).submatrix id col).det
theorem rationalJacobianMinorPoly_def : rationalJacobianMinorPoly ξ =
    fun col ↦ ((rationalJacobianPolyMatrix ξ).submatrix id col).det := rfl
@[simp, grind =] theorem rationalJacobianMinorPoly_apply (col : Fin q → Fin d) :
    rationalJacobianMinorPoly ξ col = ((rationalJacobianPolyMatrix ξ).submatrix id col).det := rfl

/-- On `ξ.regularDomain`, `evalPoly (rationalJacobianMinorPoly ξ col) θ =
(\prod_j Q_j(θ)^2) * det (Dξ(θ)_{·, col})`. -/
theorem evalPoly_rationalJacobianMinorPoly (col : Fin q → Fin d)
    {θ : EuclideanSpace ℝ (Fin d)} (hreg : θ ∈ ξ.regularDomain) :
    evalPoly (rationalJacobianMinorPoly ξ col) θ =
      (∏ j : Fin q, (evalPoly (ξ.den j) θ) ^ 2) *
        ((evalJacobianMatrix ξ θ).submatrix id col).det := by
  let ev : MvPolynomial (Fin d) ℝ →+* ℝ := MvPolynomial.eval (fun i ↦ θ i)
  have hmat : ((rationalJacobianPolyMatrix ξ).map ev).submatrix id col =
      Matrix.diagonal (fun j ↦ (evalPoly (ξ.den j) θ) ^ 2) *
        ((evalJacobianMatrix ξ θ).submatrix id col) := by
    ext j k; simpa [evalPoly_apply, ev] using evalPoly_rationalJacobianPolyNum ξ hreg j (col k)
  rw [rationalJacobianMinorPoly_apply, evalPoly_apply,
    show ev ((rationalJacobianPolyMatrix ξ).submatrix id col).det =
      (((rationalJacobianPolyMatrix ξ).map ev).submatrix id col).det from
        ev.map_det_submatrix (rationalJacobianPolyMatrix ξ) id col,
    hmat, Matrix.det_mul, Matrix.det_diagonal]
end JacobianPolys

private theorem volume_evalPoly_eq_zero {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (hP : P ≠ 0) :
    volume {θ : EuclideanSpace ℝ (Fin d) | evalPoly P θ = 0} = 0 := by
  have hvol : (volume : Measure (Fin d → ℝ)).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp (Fin d)).map_eq
  rw [← hvol, MeasurableEquiv.map_apply]; exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP

private theorem exists_col_minor_det_ne_zero {d q : ℕ} (J : Matrix (Fin q) (Fin d) ℝ)
    (hsurj : Surjective J.mulVec) : ∃ col : Fin q ↪ Fin d, (J.submatrix id col).det ≠ 0 := by
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range J.col)) = q := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range J.col)
  let _ : Fintype b := ((Set.finite_range J.col).subset hb_sub).fintype
  let e : Fin q ≃ b := (Fintype.equivFinOfCardEq
    ((finrank_span_eq_card hb_li).symm.trans (by rw [Subtype.range_coe, hb_span, hfr]))).symm
  let colFun : Fin q → Fin d := fun k ↦ Classical.choose (hb_sub (e k).2)
  have hspec : ∀ k, J.col (colFun k) = (e k).1 := fun k ↦ Classical.choose_spec (hb_sub (e k).2)
  have hli : LinearIndependent ℝ (J.submatrix id colFun).col :=
    (by ext k j; simpa [Matrix.col_apply] using (congrFun (hspec k) j).symm :
      ((↑) : b → Fin q → ℝ) ∘ e = (J.submatrix id colFun).col) ▸ hb_li.comp e e.injective
  exact ⟨⟨colFun, fun k₁ k₂ h ↦ e.injective (Subtype.ext (by rw [← hspec k₁, ← hspec k₂, h]))⟩,
    isUnit_iff_ne_zero.mp <|
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hli)⟩

private theorem mulVec_surjective_evalJacobianMatrix {d q : ℕ} (ξ : RationalCombinationMap d q)
    {θ : EuclideanSpace ℝ (Fin d)} (hsurj : Surjective (fderiv ℝ ξ.eval θ)) :
    Surjective (evalJacobianMatrix ξ θ).mulVec := by
  intro y; obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 y); refine ⟨x.ofLp, ?_⟩; ext j
  have hsum : x = ∑ i : Fin d, x i • EuclideanSpace.single i 1 := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp
  have hxj := congrArg (fun u : EuclideanSpace ℝ (Fin q) ↦ u j) hx; rw [hsum, _root_.map_sum] at hxj
  simpa [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul, Matrix.mulVec,
    dotProduct, evalJacobianMatrix_apply, mul_comm] using hxj

private theorem rationalJacobianMinorPoly_ne_zero {d q : ℕ} (ξ : RationalCombinationMap d q)
    (col : Fin q → Fin d) {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg₀ : θ₀ ∈ ξ.regularDomain)
    (hdet₀ : ((evalJacobianMatrix ξ θ₀).submatrix id col).det ≠ 0) :
    rationalJacobianMinorPoly ξ col ≠ 0 := by
  intro hzero
  have hev : evalPoly (rationalJacobianMinorPoly ξ col) θ₀ = 0 := by
    rw [hzero, evalPoly_apply, map_zero]
  rw [evalPoly_rationalJacobianMinorPoly ξ col hreg₀, mul_eq_zero] at hev
  exact hev.elim (fun hprod ↦ let ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    hreg₀ j (sq_eq_zero_iff.mp hj)) hdet₀

/-- Under generic rank `q`, there exists a nonzero `q × q` minor polynomial `detMinor` whose
zero locus contains `{θ ∈ ξ.regularDomain | ¬ Surjective (fderiv ℝ ξ.eval θ)}`. -/
theorem exists_minorPoly_ne_zero_of_generic_rank {d q : ℕ} (ξ : RationalCombinationMap d q)
    (hgen : ∃ θ₀ ∈ ξ.regularDomain, Surjective (fderiv ℝ ξ.eval θ₀)) :
    ∃ (col : Fin q ↪ Fin d) (detMinor : MvPolynomial (Fin d) ℝ),
      detMinor = rationalJacobianMinorPoly ξ col ∧ detMinor ≠ 0 ∧
      {θ ∈ ξ.regularDomain | ¬ Surjective (fderiv ℝ ξ.eval θ)} ⊆
        {θ | evalPoly detMinor θ = 0} := by
  obtain ⟨θ₀, hreg₀, hsurj₀⟩ := hgen
  obtain ⟨col, hdet₀⟩ := exists_col_minor_det_ne_zero (evalJacobianMatrix ξ θ₀)
    (mulVec_surjective_evalJacobianMatrix ξ hsurj₀)
  refine ⟨col, rationalJacobianMinorPoly ξ col, rfl,
    rationalJacobianMinorPoly_ne_zero ξ col hreg₀ hdet₀, fun θ ⟨hreg, hnsurj⟩ ↦ ?_⟩
  have hminor0 : ((evalJacobianMatrix ξ θ).submatrix id col).det = 0 :=
    by_contra fun hne ↦ hnsurj (surjective_fderiv_of_minor_det_ne_zero ξ col hne)
  rw [Set.mem_ofPred_eq, evalPoly_rationalJacobianMinorPoly ξ col hreg, hminor0, mul_zero]

section GenericRank
variable {d q : ℕ} (ξ : RationalCombinationMap d q) (hQ : ∀ j : Fin q, ξ.den j ≠ 0)
  (hgen : ∃ θ₀ ∈ ξ.regularDomain, Surjective (fderiv ℝ ξ.eval θ₀))
include hQ hgen

/-- Under generic rank `q`, `{θ | ¬ Surjective (fderiv ℝ ξ.eval θ)}` has Lebesgue measure zero. -/
theorem volume_not_surjective_fderiv_eq_zero :
    volume {θ : EuclideanSpace ℝ (Fin d) | ¬ Surjective (fderiv ℝ ξ.eval θ)} = 0 := by
  obtain ⟨_, detMinor, _, hne, hsub⟩ := exists_minorPoly_ne_zero_of_generic_rank ξ hgen
  exact measure_mono_null (fun θ hθ ↦ by_cases (fun hreg ↦ Or.inr (hsub ⟨hreg, hθ⟩)) Or.inl)
    (measure_union_null (volume_compl_regularDomain_eq_zero ξ hQ)
      (volume_evalPoly_eq_zero detMinor hne))

/-- Under generic rank `q`, the complement of regular submersion points has measure zero. -/
theorem volume_not_regularDomain_or_not_surjective_eq_zero :
    volume {θ : EuclideanSpace ℝ (Fin d) |
      θ ∉ ξ.regularDomain ∨ ¬ Surjective (fderiv ℝ ξ.eval θ)} = 0 :=
  measure_union_null (volume_compl_regularDomain_eq_zero ξ hQ)
    (volume_not_surjective_fderiv_eq_zero ξ hQ hgen)

/-- Under generic rank `q`, `\boldsymbol{\xi}` is a regular submersion almost everywhere. -/
theorem ae_regularDomain_and_surjective_fderiv :
    ∀ᵐ θ : EuclideanSpace ℝ (Fin d) ∂volume,
      θ ∈ ξ.regularDomain ∧ Surjective (fderiv ℝ ξ.eval θ) := by
  rw [ae_iff]
  exact (by ext θ; exact not_and_or :
      {θ : EuclideanSpace ℝ (Fin d) | ¬(θ ∈ ξ.regularDomain ∧ Surjective (fderiv ℝ ξ.eval θ))} =
      {θ | θ ∉ ξ.regularDomain ∨ ¬ Surjective (fderiv ℝ ξ.eval θ)}) ▸
    volume_not_regularDomain_or_not_surjective_eq_zero ξ hQ hgen

omit hQ hgen in
/-- Measurability of `ξ.eval` everywhere on `ℝ^d`. -/
theorem measurable_rationalCombination_eval : Measurable ξ.eval :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.measurable.comp <|
    measurable_pi_iff.mpr fun j ↦ (contDiff_evalPoly (ξ.num j)).continuous.measurable.div
      (contDiff_evalPoly (ξ.den j)).continuous.measurable

/-- Generic coarea marginalization: on `Θ' = Θ ∩ ξ.regularDomain ∩ {θ | Surjective (Dξ(θ))}`,
`volume (Θ \ Θ') = 0` and `\int_Θ π(θ) dθ = \int_C π_C(c) dc` (`\eqref{eq:pic}`). -/
theorem lintegral_posterior_eq_lintegral_marginal_of_generic_rank
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : MeasurableSet Θ)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ θ ∈ Θ, 0 ≤ π θ)
    (hπ_int : IntegrableOn π Θ volume) :
    let Θ' := Θ ∩ ξ.regularDomain ∩ {θ | Surjective (fderiv ℝ ξ.eval θ)}
    volume (Θ \ Θ') = 0 ∧ ∫⁻ θ in Θ, ENNReal.ofReal (π θ) =
        ∫⁻ c, ENNReal.ofReal (marginalPosteriorDensity ξ.eval π Θ' c) := by
  intro Θ'
  have hnull : volume (Θ \ Θ') = 0 := measure_mono_null (fun θ ⟨hθΘ, hnot⟩ ↦
    by_cases (fun hreg ↦ Or.inr fun hs ↦ hnot ⟨⟨hθΘ, hreg⟩, hs⟩) Or.inl)
      (volume_not_regularDomain_or_not_surjective_eq_zero ξ hQ hgen)
  have hae_eq : (Θ' : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] Θ := ae_eq_set.mpr
    ⟨measure_mono_null (Set.sdiff_eq_empty.mpr (inter_subset_left.trans inter_subset_left)).subset
      (by simp), hnull⟩
  have hsurj_meas : MeasurableSet {θ | Surjective (fderiv ℝ ξ.eval θ)} :=
    (by ext θ; exact (coareaJacobian_pos_iff_surjective ξ.eval θ).symm :
        {θ | Surjective (fderiv ℝ ξ.eval θ)} = (fun θ ↦ coareaJacobian ξ.eval θ) ⁻¹' Ioi 0) ▸
      (ContinuousLinearMap.continuous_normDet.measurable.comp
        (ContinuousLinearMap.adjoint.continuous.measurable.comp
          (measurable_fderiv ℝ ξ.eval))) measurableSet_Ioi
  have hΘ' : MeasurableSet Θ' := (hΘ.inter (isOpen_regularDomain ξ).measurableSet).inter hsurj_meas
  have hd : ∀ θ ∈ Θ', DifferentiableAt ℝ ξ.eval θ := fun θ hθ ↦
    ((contDiffOn_eval ξ).contDiffAt ((isOpen_regularDomain ξ).mem_nhds hθ.1.2)).differentiableAt
      (by simp)
  refine ⟨hnull, ?_⟩; rw [← Measure.restrict_congr_set hae_eq]
  exact lintegral_posterior_eq_lintegral_marginal hΘ' hd (fun _ hθ ↦ hθ.2) hπ_meas
    (fun θ hθ ↦ hπ_nn θ hθ.1.1) (hπ_int.mono_set (inter_subset_left.trans inter_subset_left))
    (measurable_rationalCombination_eval ξ)
end GenericRank

/-- Combined structural non-identifiability from a nonzero `q × q` minor outside coordinate `i`. -/
theorem isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero {p n m q : ℕ}
    (M : ParametricODEModel p n m) (ξ : RationalCombinationMap (p + n) q) (I : Set ℝ)
    (i : Fin (p + n)) (hopen : IsOpen M.admissible) (hQ : ∀ j : Fin q, ξ.den j ≠ 0)
    (hobs : ∀ θ₁ ∈ M.admissible, ∀ θ₂ ∈ M.admissible,
      ξ.eval θ₁ = ξ.eval θ₂ → M.IsObsEquivalentOn I θ₁ θ₂)
    (σ : Fin q → Fin (p + n)) (hi : i ∉ Set.range σ) {θ₀ : EuclideanSpace ℝ (Fin (p + n))}
    (hreg₀ : θ₀ ∈ ξ.regularDomain)
    (hdet₀ : ((evalJacobianMatrix ξ θ₀).submatrix id σ).det ≠ 0) :
    IsStructurallyNonIdentifiableCoord M I i := by
  have hae_vol : ∀ᵐ θStar ∂volume, θStar ∈ ξ.regularDomain ∧
      ((evalJacobianMatrix ξ θStar).submatrix id σ).det ≠ 0 := by
    rw [ae_iff]; refine measure_mono_null (fun θ hθ ↦ by_cases (fun hreg ↦ Or.inr (by
      have hdet : ((evalJacobianMatrix ξ θ).submatrix id σ).det = 0 :=
        by_contra fun hne ↦ hθ ⟨hreg, hne⟩
      rw [Set.mem_ofPred_eq, evalPoly_rationalJacobianMinorPoly ξ σ hreg, hdet, mul_zero])) Or.inl)
      (measure_union_null (volume_compl_regularDomain_eq_zero ξ hQ)
        (volume_evalPoly_eq_zero _ (rationalJacobianMinorPoly_ne_zero ξ σ hreg₀ hdet₀)))
  exact isStructurallyNonIdentifiableCoord_of_ae_regular_split M ξ I i hobs <|
    ((ae_restrict_mem hopen.measurableSet).and (ae_restrict_of_ae hae_vol)).mono
      fun _ ⟨_, hreg, hdet⟩ ↦ ⟨by rwa [hopen.interior_eq], hreg, σ, hi, hdet⟩

/-- Whenever `q < p + n` and `ξ` has generic rank `q` on open `M.admissible`, some coordinate
`θ_i` is structurally non-identifiable. -/
theorem exists_isStructurallyNonIdentifiableCoord_of_generic_rank_lt {p n m q : ℕ}
    (hq : q < p + n) (M : ParametricODEModel p n m) (ξ : RationalCombinationMap (p + n) q)
    (I : Set ℝ) (hopen : IsOpen M.admissible) (hQ : ∀ j : Fin q, ξ.den j ≠ 0)
    (hobs : ∀ θ₁ ∈ M.admissible, ∀ θ₂ ∈ M.admissible,
      ξ.eval θ₁ = ξ.eval θ₂ → M.IsObsEquivalentOn I θ₁ θ₂)
    (hgen : ∃ θ₀ ∈ ξ.regularDomain, Surjective (fderiv ℝ ξ.eval θ₀)) :
    ∃ i : Fin (p + n), IsStructurallyNonIdentifiableCoord M I i := by
  obtain ⟨θ₀, hreg₀, hsurj₀⟩ := hgen
  obtain ⟨col, hdet₀⟩ := exists_col_minor_det_ne_zero (evalJacobianMatrix ξ θ₀)
    (mulVec_surjective_evalJacobianMatrix ξ hsurj₀)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_image_le.trans_lt (by simpa using hq) :
      (Finset.image col Finset.univ).card < Fintype.card (Fin (p + n)))
  exact ⟨i, isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero M ξ I i hopen hQ hobs col
    (fun ⟨k, hk⟩ ↦ hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)) hreg₀ hdet₀⟩

end GenericSubmersion
end Papers.arxiv_2607_13243
