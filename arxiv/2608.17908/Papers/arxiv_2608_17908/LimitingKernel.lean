module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Papers.arxiv_2608_17908.MarginalizedKernel

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import PaperLib.NumericalAnalysis.Approximation.Kernel
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Diffuse-Prior Limiting Kernel Operator $R_\infty$ and Limiting Kernel $r_\infty$

Formalization of Section 2.3 of `arXiv:2608.17908v3` under standard Lean axioms:

1. **Gram operator and Woodbury identity**: `gramOp` ($S = X_L^* A^{-1} X_L$), `shiftedGramEquiv`,
   `gramEquiv`, `gramInvMatrix`, finite-$\tau$ operator `equivKernelFiniteCLM` ($R_\tau$), and
   `equivKernelFiniteCLM_eq_woodbury`.
2. **Diffuse-prior operator convergence**: `limitingKernelCLM` ($R_\infty$), spectral
   diagonalization bound `norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le_spectral`, and uniform
   operator-norm convergence `tendsto_equivKernelFiniteCLM_limitingKernelCLM`.
3. **Limiting continuous kernel and RKHS**: `resolvedFixedEffect` ($a_i = A^{-1} x_i$),
   continuous limiting kernel `limitingKernelCont` ($r_\infty$ in Eq. (2.10)),
   `kernelLpCLM_limitingKernelCont`, `exists_rkhs_limitingKernelCont`, and the two-point
   prefactor-necessity witness `exists_naiveLimitingKernelCont_ne_limitingKernelCLM`.

## Main declarations

* `Papers.arxiv_2608_17908.gramOp`,
  `Papers.arxiv_2608_17908.gramEquiv`,
  `Papers.arxiv_2608_17908.shiftedGramEquiv`,
  `Papers.arxiv_2608_17908.gramInvMatrix`,
  `Papers.arxiv_2608_17908.equivKernelFiniteCLM`,
  `Papers.arxiv_2608_17908.equivKernelFiniteCLM_eq_woodbury`.
* `Papers.arxiv_2608_17908.limitingKernelCLM`,
  `Papers.arxiv_2608_17908.norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le_spectral`,
  `Papers.arxiv_2608_17908.norm_equivKernelFiniteCLM_sub_limitingKernelCLM_le`,
  `Papers.arxiv_2608_17908.tendsto_equivKernelFiniteCLM_limitingKernelCLM`,
  `Papers.arxiv_2608_17908.isPositive_limitingKernelCLM`,
  `Papers.arxiv_2608_17908.isSelfAdjoint_limitingKernelCLM`.
* `Papers.arxiv_2608_17908.resolvedFixedEffect`,
  `Papers.arxiv_2608_17908.limitingKernelCont`,
  `Papers.arxiv_2608_17908.limitingKernelCont_posSemidef`,
  `Papers.arxiv_2608_17908.kernelLpCLM_limitingKernelCont`,
  `Papers.arxiv_2608_17908.exists_rkhs_limitingKernelCont`,
  `Papers.arxiv_2608_17908.naiveLimitingKernelCont`,
  `Papers.arxiv_2608_17908.exists_naiveLimitingKernelCont_ne_limitingKernelCLM`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Section 2.3: `equivKernelFiniteCLM_eq_woodbury`.
  - Lemma 2.1 (Eq. (2.7)–(2.9)):
    `limitingKernelCLM`, `norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le_spectral`,
    `norm_equivKernelFiniteCLM_sub_limitingKernelCLM_le`,
    `tendsto_equivKernelFiniteCLM_limitingKernelCLM`.
  - Proposition 2.1 (Eq. (2.10)): `resolvedFixedEffect`, `limitingKernelCont`,
    `kernelLpCLM_limitingKernelCont`, `exists_rkhs_limitingKernelCont`.
-/
namespace Papers.arxiv_2608_17908
public section
open ContinuousLinearMap Filter InnerProductSpace MeasureTheory
open scoped BigOperators InnerProductSpace Matrix Topology
noncomputable section
universe u
section GramAndWoodbury

variable {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}
variable (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
  (hc : 0 < c) (hγ : 0 < γ)

/-- Finite-dimensional Gram operator `S = X_L^* A⁻¹ X_L` on `EuclideanSpace ℝ (Fin p)`. -/
def gramOp : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (fixedEffectsLpCLM X μ).adjoint.comp
    ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
      (fixedEffectsLpCLM X μ))

/-- Unfolding formula for `gramOp`. -/
theorem gramOp_def : gramOp c γ k hk X μ hc hγ = (fixedEffectsLpCLM X μ).adjoint.comp
    ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
      (fixedEffectsLpCLM X μ)) := by rfl

/-- Evaluation formula for `gramOp`. -/
@[simp, grind =]
theorem gramOp_apply (β : EuclideanSpace ℝ (Fin p)) : gramOp c γ k hk X μ hc hγ β =
    (fixedEffectsLpCLM X μ).adjoint
      ((shiftedKernelEquiv c γ k hk μ hc hγ).symm ((X β).toLp 2 μ ℝ)) := by
  rw [gramOp_def, comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, fixedEffectsLpCLM_apply]

/-- Positivity of `gramOp` on `EuclideanSpace ℝ (Fin p)`. -/
theorem isPositive_gramOp : (gramOp c γ k hk X μ hc hγ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  have hsymA := (isSelfAdjoint_shiftedKernelEquiv_symm c γ k hk μ hc hγ).isSymmetric
  obtain ⟨m, hm, hcoer⟩ :=
    exists_pos_mul_norm_sq_le_inner_shiftedKernelEquiv_symm c γ k hk μ hc hγ
  refine ⟨fun u v ↦ ?_, fun β ↦ ?_⟩
  · change ⟪gramOp c γ k hk X μ hc hγ u, v⟫_ℝ = ⟪u, gramOp c γ k hk X μ hc hγ v⟫_ℝ
    simp only [gramOp_def, comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hsymA _ _
  · simp only [gramOp_def, comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (mul_nonneg hm.le (sq_nonneg _)).trans (hcoer _)

/-- Self-adjointness of `gramOp` on `EuclideanSpace ℝ (Fin p)`. -/
theorem isSelfAdjoint_gramOp : IsSelfAdjoint (gramOp c γ k hk X μ hc hγ) :=
  (isPositive_gramOp c γ k hk X μ hc hγ).isSelfAdjoint

/-- Shifted finite-`τ` Gram equivalence `(c * τ ^ 2)⁻¹ • 1 + S` for `0 < τ`. -/
def shiftedGramEquiv {τ : ℝ} (hτ : 0 < τ) :
    EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ContinuousLinearMap.posAddSmulEquiv (gramOp c γ k hk X μ hc hγ)
    (isPositive_gramOp c γ k hk X μ hc hγ) (inv_pos.mpr (mul_pos hc (sq_pos_of_pos hτ)))

/-- Unfolding formula for `shiftedGramEquiv`. -/
theorem shiftedGramEquiv_def {τ : ℝ} (hτ : 0 < τ) : shiftedGramEquiv c γ k hk X μ hc hγ hτ =
    ContinuousLinearMap.posAddSmulEquiv (gramOp c γ k hk X μ hc hγ)
      (isPositive_gramOp c γ k hk X μ hc hγ)
      (inv_pos.mpr (mul_pos hc (sq_pos_of_pos hτ))) := by rfl

/-- Evaluation formula for `shiftedGramEquiv`. -/
@[simp, grind =]
theorem shiftedGramEquiv_apply {τ : ℝ} (hτ : 0 < τ) (β : EuclideanSpace ℝ (Fin p)) :
    shiftedGramEquiv c γ k hk X μ hc hγ hτ β =
      gramOp c γ k hk X μ hc hγ β + (c * τ ^ 2)⁻¹ • β := by
  rw [shiftedGramEquiv_def, ContinuousLinearMap.posAddSmulEquiv_apply]

/-- Finite-`τ` equivalent kernel operator `R_τ = K_τ (c K_τ + γ I)⁻¹` on `Lp ℝ 2 μ`. -/
def equivKernelFiniteCLM (τ : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  equivKernelZeroCLM c γ (marginalizedKernel k X τ) (marginalizedKernel_posSemidef hk X τ) μ hc hγ

/-- Unfolding formula for `equivKernelFiniteCLM`. -/
theorem equivKernelFiniteCLM_def (τ : ℝ) : equivKernelFiniteCLM c γ k hk X μ hc hγ τ =
    equivKernelZeroCLM c γ (marginalizedKernel k X τ)
      (marginalizedKernel_posSemidef hk X τ) μ hc hγ := by rfl

/-- Evaluation formula for `equivKernelFiniteCLM`. -/
@[simp, grind =]
theorem equivKernelFiniteCLM_apply (τ : ℝ) (h : Lp ℝ 2 μ) :
    equivKernelFiniteCLM c γ k hk X μ hc hγ τ h = kernelLpCLM (marginalizedKernel k X τ) μ
      ((shiftedKernelEquiv c γ (marginalizedKernel k X τ)
        (marginalizedKernel_posSemidef hk X τ) μ hc hγ).symm h) := by
  rw [equivKernelFiniteCLM_def, equivKernelZeroCLM_apply]

/-- Positivity of `equivKernelFiniteCLM` on `Lp ℝ 2 μ`. -/
theorem isPositive_equivKernelFiniteCLM (τ : ℝ) :
    (equivKernelFiniteCLM c γ k hk X μ hc hγ τ).IsPositive :=
  isPositive_equivKernelZeroCLM c γ _ (marginalizedKernel_posSemidef hk X τ) μ hc hγ

/-- Self-adjointness of `equivKernelFiniteCLM` on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_equivKernelFiniteCLM (τ : ℝ) :
    IsSelfAdjoint (equivKernelFiniteCLM c γ k hk X μ hc hγ τ) :=
  isSelfAdjoint_equivKernelZeroCLM c γ _ (marginalizedKernel_posSemidef hk X τ) μ hc hγ

/-- **Woodbury identity for finite-`τ` equivalent kernel operators**: for `0 < τ`,
`R_τ = c⁻¹ • (1 - γ • (A⁻¹ - A⁻¹ ∘ X_L ∘ S_τ⁻¹ ∘ X_L^* ∘ A⁻¹))`. -/
theorem equivKernelFiniteCLM_eq_woodbury {τ : ℝ} (hτ : 0 < τ) :
    equivKernelFiniteCLM c γ k hk X μ hc hγ τ =
      c⁻¹ • (1 - γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap -
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
          ((fixedEffectsLpCLM X μ).comp
            ((shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap.comp
              ((fixedEffectsLpCLM X μ).adjoint.comp
                (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap))))) := by
  rw [equivKernelFiniteCLM_def, equivKernelZeroCLM_eq_sub]; congr 3; ext1 h
  set Aτ := shiftedKernelEquiv c γ (marginalizedKernel k X τ)
    (marginalizedKernel_posSemidef hk X τ) μ hc hγ
  set A := shiftedKernelEquiv c γ k hk μ hc hγ; set Sτ := shiftedGramEquiv c γ k hk X μ hc hγ hτ
  set w := Sτ.symm ((fixedEffectsLpCLM X μ).adjoint (A.symm h))
  simp only [sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe]
  apply Aτ.injective; rw [Aτ.apply_symm_apply]
  have hAdj : (fixedEffectsLpCLM X μ).adjoint (A.symm h - A.symm (fixedEffectsLpCLM X μ w)) =
      (c * τ ^ 2)⁻¹ • w := by
    rw [map_sub]; change _ - gramOp c γ k hk X μ hc hγ w = _
    rw [← Sτ.apply_symm_apply ((fixedEffectsLpCLM X μ).adjoint (A.symm h)),
      shiftedGramEquiv_apply]; abel
  have hAinv (u : Lp ℝ 2 μ) : c • kernelLpCLM k μ (A.symm u) + γ • A.symm u = u := by
    rw [← shiftedKernelEquiv_apply c γ k hk μ hc hγ, A.apply_symm_apply]
  dsimp only [Aτ]; rw [shiftedKernelEquiv_apply, kernelLpCLM_marginalizedKernel,
    add_apply, smul_apply, comp_apply, map_sub, hAdj, smul_add, smul_sub, smul_sub]
  calc h = (c • kernelLpCLM k μ (A.symm h) + γ • A.symm h) -
          (c • kernelLpCLM k μ (A.symm (fixedEffectsLpCLM X μ w)) +
            γ • A.symm (fixedEffectsLpCLM X μ w)) +
          c • (τ ^ 2 • fixedEffectsLpCLM X μ ((c * τ ^ 2)⁻¹ • w)) := by
        rw [hAinv, hAinv, map_smul, smul_smul, smul_smul,
          mul_inv_cancel₀ (mul_ne_zero hc.ne' (pow_ne_zero 2 hτ.ne')), one_smul]; abel
    _ = c • (kernelLpCLM k μ (A.symm h) - kernelLpCLM k μ (A.symm (fixedEffectsLpCLM X μ w))) +
          c • (τ ^ 2 • fixedEffectsLpCLM X μ ((c * τ ^ 2)⁻¹ • w)) +
          (γ • A.symm h - γ • A.symm (fixedEffectsLpCLM X μ w)) := by rw [smul_sub]; abel
    _ = _ := by rw [smul_sub]

/-- Orthonormal eigenvector basis of `gramOp` on `EuclideanSpace ℝ (Fin p)`. -/
def gramEigenvectorBasis : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  ((isPositive_gramOp c γ k hk X μ hc hγ).isSymmetric).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- Eigenvalues of `gramOp` corresponding to `gramEigenvectorBasis`. -/
def gramEigenvalues : Fin p → ℝ :=
  ((isPositive_gramOp c γ k hk X μ hc hγ).isSymmetric).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- Action of `gramOp` on `gramEigenvectorBasis`. -/
theorem gramOp_apply_eigenvectorBasis (j : Fin p) :
    gramOp c γ k hk X μ hc hγ (gramEigenvectorBasis c γ k hk X μ hc hγ j) =
      gramEigenvalues c γ k hk X μ hc hγ j • gramEigenvectorBasis c γ k hk X μ hc hγ j :=
  ((isPositive_gramOp c γ k hk X μ hc hγ).isSymmetric).apply_eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) j

/-- Continuous resolved fixed-effect function `a_i = A⁻¹ x_i ∈ C(Ω, ℝ)` for `i : Fin p`. -/
def resolvedFixedEffect (i : Fin p) : C(Ω, ℝ) :=
  shiftedKernelContInvCLM c γ k hk μ hc hγ (X (EuclideanSpace.basisFun (Fin p) ℝ i))

/-- Unfolding formula for `resolvedFixedEffect`. -/
theorem resolvedFixedEffect_def (i : Fin p) :
    resolvedFixedEffect c γ k hk X μ hc hγ i = shiftedKernelContInvCLM c γ k hk μ hc hγ
      (X (EuclideanSpace.basisFun (Fin p) ℝ i)) := by rfl

/-- Pointwise evaluation of `resolvedFixedEffect`. -/
@[simp, grind =]
theorem resolvedFixedEffect_apply (i : Fin p) (s : Ω) :
    resolvedFixedEffect c γ k hk X μ hc hγ i s =
      γ⁻¹ * (X (EuclideanSpace.basisFun (Fin p) ℝ i) s - c * kernelContCLM k μ
        ((shiftedKernelEquiv c γ k hk μ hc hγ).symm
          ((X (EuclideanSpace.basisFun (Fin p) ℝ i)).toLp 2 μ ℝ)) s) := by
  rw [resolvedFixedEffect_def, shiftedKernelContInvCLM_apply]

/-- Embedding `resolvedFixedEffect ... i` into $L^2(\Omega, \mu)$ yields `A⁻¹ (X_L e_i)`. -/
theorem toLp_resolvedFixedEffect (i : Fin p) :
    (resolvedFixedEffect c γ k hk X μ hc hγ i).toLp 2 μ ℝ =
      (shiftedKernelEquiv c γ k hk μ hc hγ).symm
        (fixedEffectsLpCLM X μ (EuclideanSpace.basisFun (Fin p) ℝ i)) := by
  rw [resolvedFixedEffect_def, toLp_shiftedKernelContInvCLM, fixedEffectsLpCLM_apply]
end GramAndWoodbury
section LimitingOperatorAndKernel
variable {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {p : ℕ}
variable (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
  [hOpenPos : μ.IsOpenPosMeasure] (hc : 0 < c) (hγ : 0 < γ) (hX : Function.Injective X)
include hOpenPos hX

/-- Strict coercivity of `gramOp` under `[μ.IsOpenPosMeasure]` and injective `X`. -/
theorem exists_pos_mul_norm_sq_le_inner_gramOp :
    ∃ m > 0, ∀ β : EuclideanSpace ℝ (Fin p),
      m * ‖β‖ ^ 2 ≤ ⟪gramOp c γ k hk X μ hc hγ β, β⟫_ℝ := by
  obtain ⟨m₁, hm₁, hA⟩ :=
    exists_pos_mul_norm_sq_le_inner_shiftedKernelEquiv_symm c γ k hk μ hc hγ
  obtain ⟨m₂, hm₂, hXL⟩ := exists_pos_mul_norm_le_fixedEffectsLpCLM (μ := μ) hX
  refine ⟨m₁ * m₂ ^ 2, by positivity, fun β ↦ ?_⟩
  simp only [gramOp_def, comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hsq : m₂ ^ 2 * ‖β‖ ^ 2 ≤ ‖fixedEffectsLpCLM X μ β‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hXL β) 2
  exact (show m₁ * m₂ ^ 2 * ‖β‖ ^ 2 = m₁ * (m₂ ^ 2 * ‖β‖ ^ 2) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hsq hm₁.le).trans (hA _))

private lemma isUnit_gramOp : IsUnit (gramOp c γ k hk X μ hc hγ) := by
  obtain ⟨m, hm, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_gramOp c γ k hk X μ hc hγ hX
  exact ContinuousLinearMap.isUnit_of_coercive (gramOp c γ k hk X μ hc hγ) hm fun β ↦ by
    simpa only [RCLike.re_to_real] using hcoer β

/-- Boundedly invertible Gram operator `S = X_L^* A⁻¹ X_L` as a continuous linear equivalence. -/
def gramEquiv : EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ContinuousLinearEquiv.ofUnit (isUnit_gramOp c γ k hk X μ hc hγ hX).unit

/-- Unfolding formula for `gramEquiv`. -/
theorem gramEquiv_def :
    (gramEquiv c γ k hk X μ hc hγ hX :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) = gramOp c γ k hk X μ hc hγ := by
  ext1 β; exact congrArg (fun T : _ →L[ℝ] _ ↦ T β) (isUnit_gramOp c γ k hk X μ hc hγ hX).unit_spec

/-- Evaluation formula for `gramEquiv`. -/
@[simp, grind =]
theorem gramEquiv_apply (β : EuclideanSpace ℝ (Fin p)) :
    gramEquiv c γ k hk X μ hc hγ hX β = (fixedEffectsLpCLM X μ).adjoint
      ((shiftedKernelEquiv c γ k hk μ hc hγ).symm ((X β).toLp 2 μ ℝ)) := by
  rw [← gramOp_apply c γ k hk X μ hc hγ β]
  exact congrArg (fun T : _ →L[ℝ] _ ↦ T β) (gramEquiv_def c γ k hk X μ hc hγ hX)

/-- Self-adjointness of `(gramEquiv ...).symm`. -/
theorem isSelfAdjoint_gramEquiv_symm :
    IsSelfAdjoint (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v; set G := gramEquiv c γ k hk X μ hc hγ hX
  have hsym := (isSelfAdjoint_gramOp c γ k hk X μ hc hγ).isSymmetric (G.symm u) (G.symm v)
  change ⟪G.symm u, v⟫_ℝ = ⟪u, G.symm v⟫_ℝ
  calc ⟪G.symm u, v⟫_ℝ = ⟪G.symm u, (G : _ →L[ℝ] _) (G.symm v)⟫_ℝ := by
        rw [ContinuousLinearEquiv.coe_coe, G.apply_symm_apply]
    _ = ⟪(G : _ →L[ℝ] _) (G.symm u), G.symm v⟫_ℝ := by rw [gramEquiv_def]; exact hsym.symm
    _ = ⟪u, G.symm v⟫_ℝ := by rw [ContinuousLinearEquiv.coe_coe, G.apply_symm_apply]

/-- Strict coercivity of `(gramEquiv ...).symm`. -/
theorem exists_pos_mul_norm_sq_le_inner_gramEquiv_symm :
    ∃ m > 0, ∀ v : EuclideanSpace ℝ (Fin p),
      m * ‖v‖ ^ 2 ≤ ⟪(gramEquiv c γ k hk X μ hc hγ hX).symm v, v⟫_ℝ := by
  set G := gramEquiv c γ k hk X μ hc hγ hX; set T := G.toContinuousLinearMap
  obtain ⟨m, hm, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_gramOp c γ k hk X μ hc hγ hX
  refine ⟨m / (‖T‖ + 1) ^ 2, by positivity, fun v ↦ ?_⟩
  set u := G.symm v
  have hv_sq : ‖v‖ ^ 2 ≤ (‖T‖ + 1) ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖v‖ = ‖T u‖ := by rw [← G.apply_symm_apply v]; rfl
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ (‖T‖ + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
  have hinner : ⟪G.symm v, v⟫_ℝ = ⟪gramOp c γ k hk X μ hc hγ u, u⟫_ℝ := by
    calc ⟪G.symm v, v⟫_ℝ = ⟪u, G u⟫_ℝ := by rw [← G.apply_symm_apply v, G.symm_apply_apply]
      _ = ⟪(G : _ →L[ℝ] _) u, u⟫_ℝ := real_inner_comm _ _
      _ = ⟪gramOp c γ k hk X μ hc hγ u, u⟫_ℝ := by rw [gramEquiv_def]
  rw [hinner, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hv_sq hm.le).trans (by nlinarith [hcoer u])

/-- Matrix entries `S⁻¹_{i,j} = ⟪e_i, S⁻¹ e_j⟫_ℝ` in the standard basis. -/
def gramInvMatrix (i j : Fin p) : ℝ :=
  ⟪EuclideanSpace.basisFun (Fin p) ℝ i,
    (gramEquiv c γ k hk X μ hc hγ hX).symm (EuclideanSpace.basisFun (Fin p) ℝ j)⟫_ℝ

/-- Unfolding formula for `gramInvMatrix`. -/
theorem gramInvMatrix_def (i j : Fin p) :
    gramInvMatrix c γ k hk X μ hc hγ hX i j =
      ⟪EuclideanSpace.basisFun (Fin p) ℝ i,
        (gramEquiv c γ k hk X μ hc hγ hX).symm (EuclideanSpace.basisFun (Fin p) ℝ j)⟫_ℝ := by rfl

/-- Symmetry of `gramInvMatrix`. -/
theorem gramInvMatrix_symm (i j : Fin p) :
    gramInvMatrix c γ k hk X μ hc hγ hX i j = gramInvMatrix c γ k hk X μ hc hγ hX j i := by
  rw [gramInvMatrix_def, gramInvMatrix_def, real_inner_comm]
  exact (isSelfAdjoint_gramEquiv_symm c γ k hk X μ hc hγ hX).isSymmetric _ _

/-- Bilinear expansion of `⟪∑ i, u i • e_i, S⁻¹ (∑ j, v j • e_j)⟫_ℝ`. -/
theorem inner_gramEquiv_symm_eq_sum (u v : Fin p → ℝ) :
    ⟪∑ i, u i • EuclideanSpace.basisFun (Fin p) ℝ i,
      (gramEquiv c γ k hk X μ hc hγ hX).symm
        (∑ j, v j • EuclideanSpace.basisFun (Fin p) ℝ j)⟫_ℝ =
      ∑ i, ∑ j, u i * gramInvMatrix c γ k hk X μ hc hγ hX i j * v j := by
  rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, gramInvMatrix_def]; ring

/-- Limiting kernel operator `R_∞ = c⁻¹ • (1 - γ • (A⁻¹ - A⁻¹ ∘ X_L ∘ S⁻¹ ∘ X_L^* ∘ A⁻¹))`. -/
def limitingKernelCLM : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  c⁻¹ • (1 - γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap -
    (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
      ((fixedEffectsLpCLM X μ).comp
        ((gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap.comp
          ((fixedEffectsLpCLM X μ).adjoint.comp
            (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap)))))

/-- Unfolding formula for `limitingKernelCLM`. -/
theorem limitingKernelCLM_def :
    limitingKernelCLM c γ k hk X μ hc hγ hX =
      c⁻¹ • (1 - γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap -
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
          ((fixedEffectsLpCLM X μ).comp
            ((gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap.comp
              ((fixedEffectsLpCLM X μ).adjoint.comp
                (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap))))) := by rfl

/-- Additive decomposition `R_∞ = R₀ + (γ / c) • (A⁻¹ ∘ X_L ∘ S⁻¹ ∘ X_L^* ∘ A⁻¹)`. -/
theorem limitingKernelCLM_eq_add :
    limitingKernelCLM c γ k hk X μ hc hγ hX =
      equivKernelZeroCLM c γ k hk μ hc hγ +
        (γ / c) • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
          ((fixedEffectsLpCLM X μ).comp
            ((gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap.comp
              ((fixedEffectsLpCLM X μ).adjoint.comp
                (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap)))) := by
  rw [limitingKernelCLM_def, equivKernelZeroCLM_eq_sub, div_eq_mul_inv]; ext1 h
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul,
    mul_comm c⁻¹ γ]; abel

/-- Evaluation formula for `limitingKernelCLM`. -/
@[simp, grind =]
theorem limitingKernelCLM_apply (h : Lp ℝ 2 μ) :
    limitingKernelCLM c γ k hk X μ hc hγ hX h =
      c⁻¹ • (h - γ • ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h -
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm
          ((X ((gramEquiv c γ k hk X μ hc hγ hX).symm
            ((fixedEffectsLpCLM X μ).adjoint
              ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h)))).toLp 2 μ ℝ))) := by
  rw [limitingKernelCLM_def]
  simp only [smul_apply, sub_apply, one_apply_eq_self, comp_apply, ContinuousLinearEquiv.coe_coe,
    fixedEffectsLpCLM_apply]

/-- Positivity of eigenvalues of `gramOp` under `[μ.IsOpenPosMeasure]` and injective `X`. -/
theorem gramEigenvalues_pos (j : Fin p) : 0 < gramEigenvalues c γ k hk X μ hc hγ j := by
  obtain ⟨m, hm, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_gramOp c γ k hk X μ hc hγ hX
  have h1 := hcoer (gramEigenvectorBasis c γ k hk X μ hc hγ j)
  rw [gramOp_apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (gramEigenvectorBasis c γ k hk X μ hc hγ).orthonormal.norm_eq_one j, one_pow, mul_one,
    mul_one] at h1
  exact lt_of_lt_of_le hm h1

private lemma gramEquiv_symm_eigenvectorBasis (j : Fin p) :
    (gramEquiv c γ k hk X μ hc hγ hX).symm (gramEigenvectorBasis c γ k hk X μ hc hγ j) =
      (gramEigenvalues c γ k hk X μ hc hγ j)⁻¹ • gramEigenvectorBasis c γ k hk X μ hc hγ j := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  change _ = (gramEquiv c γ k hk X μ hc hγ hX :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) _
  rw [gramEquiv_def, map_smul, gramOp_apply_eigenvectorBasis, smul_smul,
    inv_mul_cancel₀ (gramEigenvalues_pos c γ k hk X μ hc hγ hX j).ne', one_smul]

private lemma shiftedGramEquiv_symm_eigenvectorBasis {τ : ℝ} (hτ : 0 < τ) (j : Fin p) :
    (shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm (gramEigenvectorBasis c γ k hk X μ hc hγ j) =
      (gramEigenvalues c γ k hk X μ hc hγ j + (c * τ ^ 2)⁻¹)⁻¹ •
        gramEigenvectorBasis c γ k hk X μ hc hγ j := by
  rw [ContinuousLinearEquiv.symm_apply_eq, map_smul, shiftedGramEquiv_apply,
    gramOp_apply_eigenvectorBasis, ← add_smul, smul_smul, inv_mul_cancel₀
      (add_pos (gramEigenvalues_pos c γ k hk X μ hc hγ hX j)
        (inv_pos.mpr (mul_pos hc (sq_pos_of_pos hτ)))).ne', one_smul]

/-- Spectral diagonalization bound on `‖S_τ⁻¹ - S⁻¹‖` for `0 < p` and `0 < τ`. -/
theorem norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le_spectral (hp : 0 < p) {τ : ℝ}
    (hτ : 0 < τ) :
    ‖(shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap -
        (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap‖ ≤
      (c * τ ^ 2)⁻¹ * Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        (fun j : Fin p ↦ (gramEigenvalues c γ k hk X μ hc hγ j *
          (gramEigenvalues c γ k hk X μ hc hγ j + (c * τ ^ 2)⁻¹))⁻¹) := by
  set d := (c * τ ^ 2)⁻¹; have hd : 0 < d := inv_pos.mpr (mul_pos hc (sq_pos_of_pos hτ))
  set e := gramEigenvectorBasis c γ k hk X μ hc hγ; set lam := gramEigenvalues c γ k hk X μ hc hγ
  set M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j : Fin p ↦ (lam j * (lam j + d))⁻¹)
  have hM_nn : 0 ≤ M := by
    have hlam0 := gramEigenvalues_pos c γ k hk X μ hc hγ hX ⟨0, hp⟩
    exact le_trans (by positivity)
      (Finset.le_sup' (fun j ↦ (lam j * (lam j + d))⁻¹) (Finset.mem_univ ⟨0, hp⟩))
  refine opNorm_le_bound _ (mul_nonneg hd.le hM_nn) fun v ↦ ?_
  have hexp : ((shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap -
        (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap) v =
      ∑ j, ((e.repr v).ofLp j * ((lam j + d)⁻¹ - (lam j)⁻¹)) • e j := by
    conv_lhs =>
      rw [sub_apply, ← e.sum_repr v, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, shiftedGramEquiv_symm_eigenvectorBasis c γ k hk X μ hc hγ hX hτ j,
      gramEquiv_symm_eigenvectorBasis c γ k hk X μ hc hγ hX j, smul_smul, smul_smul, ← sub_smul,
      mul_sub]
  have hnorm_sq : ‖∑ j, ((e.repr v).ofLp j * ((lam j + d)⁻¹ - (lam j)⁻¹)) • e j‖ ^ 2 =
      ∑ j, ((e.repr v).ofLp j * ((lam j + d)⁻¹ - (lam j)⁻¹)) ^ 2 := by
    have heq : (∑ j, ((e.repr v).ofLp j * ((lam j + d)⁻¹ - (lam j)⁻¹)) • e j) = e.repr.symm
        (WithLp.toLp 2 fun j ↦ (e.repr v).ofLp j * ((lam j + d)⁻¹ - (lam j)⁻¹)) := by
      conv_rhs => rw [← e.sum_repr (e.repr.symm _)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [heq, e.repr.symm.norm_map, PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, mul_pow, sq_abs]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hd.le hM_nn) (norm_nonneg _))).mp ?_
  rw [hexp, hnorm_sq, mul_pow, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlamj := gramEigenvalues_pos c γ k hk X μ hc hγ hX j
  have hdiff : ((lam j + d)⁻¹ - (lam j)⁻¹) ^ 2 = (d * (lam j * (lam j + d))⁻¹) ^ 2 := by
    rw [show (lam j + d)⁻¹ - (lam j)⁻¹ = -(d * (lam j * (lam j + d))⁻¹) by
      rw [← neg_mul, ← div_eq_mul_inv, eq_div_iff (mul_pos hlamj (add_pos hlamj hd)).ne',
        sub_mul, mul_left_comm _ (lam j) (lam j + d), inv_mul_cancel₀ (add_pos hlamj hd).ne',
        ← mul_assoc, inv_mul_cancel₀ hlamj.ne']; ring, neg_sq]
  have hj_sq : (d * (lam j * (lam j + d))⁻¹) ^ 2 ≤ (d * M) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i ↦ (lam i * (lam i + d))⁻¹) (Finset.mem_univ j)) hd.le) 2
  rw [mul_pow, hdiff, e.repr_apply_apply, Real.norm_eq_abs, sq_abs, mul_comm ((d * M) ^ 2)]
  exact mul_le_mul_of_nonneg_left hj_sq (sq_nonneg _)

/-- Uniform norm bound `‖S_τ⁻¹ - S⁻¹‖ ≤ (c * τ ^ 2)⁻¹ * M` for arbitrary `p : ℕ`. -/
theorem exists_norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le :
    ∃ M ≥ 0, ∀ {τ : ℝ} (hτ : 0 < τ),
      ‖(shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap -
          (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap‖ ≤
        (c * τ ^ 2)⁻¹ * M := by
  by_cases hp : 0 < p
  · set lam := gramEigenvalues c γ k hk X μ hc hγ
    set M := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j : Fin p ↦ (lam j ^ 2)⁻¹)
    refine ⟨M, le_trans (by positivity)
      (Finset.le_sup' (fun j ↦ (lam j ^ 2)⁻¹) (Finset.mem_univ ⟨0, hp⟩)), fun {τ} hτ ↦ ?_⟩
    refine (norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le_spectral
      c γ k hk X μ hc hγ hX hp hτ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sup'_le ⟨⟨0, hp⟩, Finset.mem_univ _⟩ _ fun j _ ↦ ?_
    have hlamj := gramEigenvalues_pos c γ k hk X μ hc hγ hX j
    have hd : 0 < (c * τ ^ 2)⁻¹ := inv_pos.mpr (mul_pos hc (sq_pos_of_pos hτ))
    exact (inv_le_inv₀ (mul_pos hlamj (add_pos hlamj hd)) (sq_pos_of_pos hlamj) |>.mpr
      (by nlinarith)).trans (Finset.le_sup' (fun i ↦ (lam i ^ 2)⁻¹) (Finset.mem_univ j))
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp; subst hp0
    refine ⟨0, le_rfl, fun {τ} hτ ↦ ?_⟩
    have hz : (shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap -
        (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap = 0 := by
      ext1 v; exact Subsingleton.elim _ _
    rw [hz, norm_zero, mul_zero]

/-- Operator-norm bound for `R_τ - R_∞` in terms of `‖X_L^* A⁻¹‖ ^ 2 * ‖S_τ⁻¹ - S⁻¹‖`. -/
theorem norm_equivKernelFiniteCLM_sub_limitingKernelCLM_le {τ : ℝ} (hτ : 0 < τ) :
    ‖equivKernelFiniteCLM c γ k hk X μ hc hγ τ - limitingKernelCLM c γ k hk X μ hc hγ hX‖ ≤
      (γ / c) * ‖(fixedEffectsLpCLM X μ).adjoint.comp
          (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap‖ ^ 2 *
        ‖(shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap -
          (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap‖ := by
  set B := (fixedEffectsLpCLM X μ).adjoint.comp
    (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap
  set D := (shiftedGramEquiv c γ k hk X μ hc hγ hτ).symm.toContinuousLinearMap -
    (gramEquiv c γ k hk X μ hc hγ hX).symm.toContinuousLinearMap
  have hBadj : B.adjoint = (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
      (fixedEffectsLpCLM X μ) := by
    rw [ContinuousLinearMap.adjoint_comp,
      (isSelfAdjoint_shiftedKernelEquiv_symm c γ k hk μ hc hγ).adjoint_eq,
      ContinuousLinearMap.adjoint_adjoint]
  have hdiff : equivKernelFiniteCLM c γ k hk X μ hc hγ τ -
      limitingKernelCLM c γ k hk X μ hc hγ hX = (γ / c) • (B.adjoint.comp (D.comp B)) := by
    rw [equivKernelFiniteCLM_eq_woodbury c γ k hk X μ hc hγ hτ, limitingKernelCLM_def, hBadj]
    ext1 h; simp only [sub_apply, smul_apply, one_apply_eq_self, comp_apply, D, B, div_eq_mul_inv,
      smul_sub, map_sub, smul_smul, mul_comm c⁻¹ γ]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hγ hc)]
  calc (γ / c) * ‖B.adjoint.comp (D.comp B)‖
      ≤ (γ / c) * (‖B.adjoint‖ * (‖D‖ * ‖B‖)) :=
        mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))) (div_pos hγ hc).le
    _ = (γ / c) * ‖B‖ ^ 2 * ‖D‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- As `τ → ∞`, `equivKernelFiniteCLM` converges uniformly in operator norm to
`limitingKernelCLM`. -/
theorem tendsto_equivKernelFiniteCLM_limitingKernelCLM :
    Tendsto (fun τ ↦ equivKernelFiniteCLM c γ k hk X μ hc hγ τ) atTop
      (𝓝 (limitingKernelCLM c γ k hk X μ hc hγ hX)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  obtain ⟨M, hM, hS⟩ :=
    exists_norm_shiftedGramEquiv_symm_sub_gramEquiv_symm_le c γ k hk X μ hc hγ hX
  set B := (fixedEffectsLpCLM X μ).adjoint.comp
    (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap
  set C := (γ / c) * ‖B‖ ^ 2 * c⁻¹ * M
  have hlim : Tendsto (fun τ : ℝ ↦ C * (τ ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [dist_eq_norm]
  calc ‖equivKernelFiniteCLM c γ k hk X μ hc hγ τ - limitingKernelCLM c γ k hk X μ hc hγ hX‖
      ≤ (γ / c) * ‖B‖ ^ 2 * ((c * τ ^ 2)⁻¹ * M) :=
        (norm_equivKernelFiniteCLM_sub_limitingKernelCLM_le c γ k hk X μ hc hγ hX hτ).trans
          (mul_le_mul_of_nonneg_left (hS hτ) (by positivity))
    _ = C * (τ ^ 2)⁻¹ := by rw [mul_inv]; simp only [C]; ring

/-- Positivity of `limitingKernelCLM`, inherited from `equivKernelFiniteCLM`. -/
theorem isPositive_limitingKernelCLM : (limitingKernelCLM c γ k hk X μ hc hγ hX).IsPositive := by
  have hApp (w : Lp ℝ 2 μ) :
      Tendsto (fun τ ↦ equivKernelFiniteCLM c γ k hk X μ hc hγ τ w) atTop
        (𝓝 (limitingKernelCLM c γ k hk X μ hc hγ hX w)) :=
    ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) w).continuous.tendsto _).comp
      (tendsto_equivKernelFiniteCLM_limitingKernelCLM c γ k hk X μ hc hγ hX)
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · have heq : (fun τ ↦ ⟪equivKernelFiniteCLM c γ k hk X μ hc hγ τ u, v⟫_ℝ) =
        fun τ ↦ ⟪u, equivKernelFiniteCLM c γ k hk X μ hc hγ τ v⟫_ℝ := funext fun τ ↦
      (isSelfAdjoint_equivKernelFiniteCLM c γ k hk X μ hc hγ τ).isSymmetric u v
    exact tendsto_nhds_unique (heq ▸ (hApp u).inner tendsto_const_nhds)
      (tendsto_const_nhds.inner (hApp v))
  · exact ge_of_tendsto ((hApp v).inner tendsto_const_nhds) (Eventually.of_forall fun τ ↦ by
      simpa only [RCLike.re_to_real] using
        (isPositive_equivKernelFiniteCLM c γ k hk X μ hc hγ τ).re_inner_nonneg_left v)

/-- Self-adjointness of `limitingKernelCLM`. -/
theorem isSelfAdjoint_limitingKernelCLM :
    IsSelfAdjoint (limitingKernelCLM c γ k hk X μ hc hγ hX) :=
  (isPositive_limitingKernelCLM c γ k hk X μ hc hγ hX).isSelfAdjoint

/-- Continuity of the finite-rank bilinear kernel `(s, t) ↦ ∑ i, ∑ j, S⁻¹_{i,j} a_i(s) a_j(t)`. -/
theorem continuous_finiteRankKernel :
    Continuous (fun q : Ω × Ω ↦ ∑ i : Fin p, ∑ j : Fin p,
      gramInvMatrix c γ k hk X μ hc hγ hX i j *
        resolvedFixedEffect c γ k hk X μ hc hγ i q.1 *
        resolvedFixedEffect c γ k hk X μ hc hγ j q.2) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul
      ((resolvedFixedEffect c γ k hk X μ hc hγ i).continuous.comp continuous_fst)).mul
      ((resolvedFixedEffect c γ k hk X μ hc hγ j).continuous.comp continuous_snd)

/-- Continuous diffuse-prior limiting kernel (Eq. (2.10))
`r_∞(s, t) = r_0(s, t) + (γ / c) * ∑ i, ∑ j, S⁻¹_{i,j} a_i(s) a_j(t)`. -/
def limitingKernelCont : C(Ω × Ω, ℝ) :=
  ⟨fun q ↦ equivKernelZeroCont c γ k hk μ hc hγ q + (γ / c) * ∑ i : Fin p, ∑ j : Fin p,
      gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i q.1 *
        resolvedFixedEffect c γ k hk X μ hc hγ j q.2,
    (equivKernelZeroCont c γ k hk μ hc hγ).continuous.add
      (continuous_const.mul (continuous_finiteRankKernel c γ k hk X μ hc hγ hX))⟩

/-- Unfolding formula for `limitingKernelCont`. -/
theorem limitingKernelCont_def : limitingKernelCont c γ k hk X μ hc hγ hX =
    ⟨fun q ↦ equivKernelZeroCont c γ k hk μ hc hγ q + (γ / c) * ∑ i : Fin p, ∑ j : Fin p,
        gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i q.1 *
          resolvedFixedEffect c γ k hk X μ hc hγ j q.2,
      (equivKernelZeroCont c γ k hk μ hc hγ).continuous.add
        (continuous_const.mul (continuous_finiteRankKernel c γ k hk X μ hc hγ hX))⟩ := by rfl

/-- Pointwise evaluation of `limitingKernelCont`. -/
@[simp, grind =]
theorem limitingKernelCont_apply (s t : Ω) : limitingKernelCont c γ k hk X μ hc hγ hX (s, t) =
    equivKernelZeroCont c γ k hk μ hc hγ (s, t) + (γ / c) * ∑ i : Fin p, ∑ j : Fin p,
      gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i s *
        resolvedFixedEffect c γ k hk X μ hc hγ j t := by rfl

/-- Symmetry of `limitingKernelCont`. -/
theorem limitingKernelCont_symm (s t : Ω) :
    limitingKernelCont c γ k hk X μ hc hγ hX (s, t) =
      limitingKernelCont c γ k hk X μ hc hγ hX (t, s) := by
  rw [limitingKernelCont_apply, limitingKernelCont_apply,
    equivKernelZeroCont_symm c γ k hk μ hc hγ s t, Finset.sum_comm]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gramInvMatrix_symm c γ k hk X μ hc hγ hX i j]; ring

/-- Positive semidefiniteness of `limitingKernelCont`. -/
theorem limitingKernelCont_posSemidef :
    Matrix.PosSemidef (fun s t ↦ limitingKernelCont c γ k hk X μ hc hγ hX (s, t)) := by
  set G := gramEquiv c γ k hk X μ hc hγ hX; set e := gramEigenvectorBasis c γ k hk X μ hc hγ
  set lam := gramEigenvalues c γ k hk X μ hc hγ
  let v : Ω → EuclideanSpace ℝ (Fin p) := fun s ↦ ∑ i : Fin p,
    resolvedFixedEffect c γ k hk X μ hc hγ i s • EuclideanSpace.basisFun (Fin p) ℝ i
  let Φ : Ω → EuclideanSpace ℝ (Fin p) := fun s ↦
    WithLp.toLp 2 (fun r : Fin p ↦ Real.sqrt (lam r)⁻¹ * (e.repr (v s)).ofLp r)
  have hΦ : ∀ s t : Ω, ⟪Φ s, Φ t⟫_ℝ = ∑ i : Fin p, ∑ j : Fin p,
      gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i s *
        resolvedFixedEffect c γ k hk X μ hc hγ j t := by
    intro s t
    have h1 : ⟪Φ s, Φ t⟫_ℝ =
        ∑ r : Fin p, (lam r)⁻¹ * ((e.repr (v s)).ofLp r * (e.repr (v t)).ofLp r) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Φ, RCLike.inner_apply, conj_trivial]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt
        (inv_nonneg.mpr (gramEigenvalues_pos c γ k hk X μ hc hγ hX r).le),
        mul_comm ((e.repr (v t)).ofLp r)]
    have h2 : ⟪v s, G.symm (v t)⟫_ℝ =
        ∑ r : Fin p, (lam r)⁻¹ * ((e.repr (v s)).ofLp r * (e.repr (v t)).ofLp r) := by
      have hrepr_t : e.repr (G.symm (v t)) =
          WithLp.toLp 2 (fun r : Fin p ↦ (lam r)⁻¹ * (e.repr (v t)).ofLp r) := by
        have hGt : G.symm (v t) = ∑ r : Fin p, ((lam r)⁻¹ * (e.repr (v t)).ofLp r) • e r := by
          conv_lhs => rw [← e.sum_repr (v t), map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, gramEquiv_symm_eigenvectorBasis, smul_smul, mul_comm]
        rw [hGt, map_sum]; ext r; simp [map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
      rw [← e.repr.inner_map_map (v s) (G.symm (v t)), hrepr_t, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
    exact h1.trans (h2.symm.trans (by
      rw [inner_gramEquiv_symm_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring))
  exact (equivKernelZeroCont_posSemidef c γ k hk μ hc hγ).add
    ((TauCeti.posSemidef_of_inner_eq hΦ).smul (div_pos hγ hc).le)

/-- Continuous integral operator of `limitingKernelCont`. -/
theorem kernelContCLM_limitingKernelCont (h : Lp ℝ 2 μ) :
    kernelContCLM (limitingKernelCont c γ k hk X μ hc hγ hX) μ h =
      kernelContCLM (equivKernelZeroCont c γ k hk μ hc hγ) μ h +
        (γ / c) • shiftedKernelContInvCLM c γ k hk μ hc hγ
          (X ((gramEquiv c γ k hk X μ hc hγ hX).symm ((fixedEffectsLpCLM X μ).adjoint
            ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h)))) := by
  ext s
  set A := shiftedKernelEquiv c γ k hk μ hc hγ; set G := gramEquiv c γ k hk X μ hc hγ hX
  set u := (fixedEffectsLpCLM X μ).adjoint (A.symm h); set w := G.symm u
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have hcur : (limitingKernelCont c γ k hk X μ hc hγ hX).curry s =
      (equivKernelZeroCont c γ k hk μ hc hγ).curry s +
        (γ / c) • ∑ i : Fin p, ∑ j : Fin p,
          (gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i s) •
            resolvedFixedEffect c γ k hk X μ hc hγ j := by
    ext t; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum, mul_assoc]
  have hu_coord (j : Fin p) : (u : EuclideanSpace ℝ (Fin p)) j =
      ⟪(resolvedFixedEffect c γ k hk X μ hc hγ j).toLp 2 μ ℝ, h⟫_ℝ := by
    rw [show (u : EuclideanSpace ℝ (Fin p)) j = ⟪b j, u⟫_ℝ by simp [b, PiLp.inner_apply],
      ContinuousLinearMap.adjoint_inner_right, toLp_resolvedFixedEffect]
    exact ((isSelfAdjoint_shiftedKernelEquiv_symm c γ k hk μ hc hγ).isSymmetric _ _).symm
  have hw_exp : w = ∑ i : Fin p, (∑ j : Fin p,
      gramInvMatrix c γ k hk X μ hc hγ hX i j * (u : EuclideanSpace ℝ (Fin p)) j) • b i := by
    have hu_exp : u = ∑ j : Fin p, (u : EuclideanSpace ℝ (Fin p)) j • b j := by
      conv_lhs => rw [← b.sum_repr u]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [b]
    conv_lhs => rw [← b.sum_repr w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; rw [b.repr_apply_apply]
    conv_lhs => rw [show w = G.symm (∑ j : Fin p, (u : EuclideanSpace ℝ (Fin p)) j • b j) from
      congrArg G.symm hu_exp]
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right, gramInvMatrix_def]; dsimp only [b, G]; ring
  have hXinv : shiftedKernelContInvCLM c γ k hk μ hc hγ (X w) s =
      ∑ i : Fin p, ∑ j : Fin p, gramInvMatrix c γ k hk X μ hc hγ hX i j *
        resolvedFixedEffect c γ k hk X μ hc hγ i s * (u : EuclideanSpace ℝ (Fin p)) j := by
    rw [hw_exp, map_sum, map_sum]
    simp only [map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, b, ← resolvedFixedEffect_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hXinv,
    kernelContCLM_apply_eq_inner, hcur, map_add, map_smul, map_sum, inner_add_left,
    real_inner_smul_left, sum_inner, kernelContCLM_apply_eq_inner]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, real_inner_smul_left, hu_coord j]

/-- The $L^2(\Omega, \mu)$ integral operator of `limitingKernelCont` is `limitingKernelCLM`. -/
theorem kernelLpCLM_limitingKernelCont :
    kernelLpCLM (limitingKernelCont c γ k hk X μ hc hγ hX) μ =
      limitingKernelCLM c γ k hk X μ hc hγ hX := by
  ext1 h
  rw [← toLp_kernelContCLM, kernelContCLM_limitingKernelCont, map_add, map_smul,
    toLp_kernelContCLM, kernelLpCLM_equivKernelZeroCont, toLp_shiftedKernelContInvCLM,
    limitingKernelCLM_eq_add]
  simp only [add_apply, smul_apply, comp_apply, fixedEffectsLpCLM_apply,
    ContinuousLinearEquiv.coe_coe]

/-- `limitingKernelCont` generates an RKHS `H_Rinf` on `Ω` whose associated $L^2(\Omega, \mu)$
integral operator is `limitingKernelCLM`. -/
theorem exists_rkhs_limitingKernelCont :
    ∃ (H_Rinf : Type u) (_ : NormedAddCommGroup H_Rinf) (_ : InnerProductSpace ℝ H_Rinf)
      (_ : CompleteSpace H_Rinf) (_ : RKHS ℝ H_Rinf Ω ℝ),
      ∃ hk_eq : (∀ s t, RKHS.kernel H_Rinf s t 1 =
        limitingKernelCont c γ k hk X μ hc hγ hX (s, t)),
        (rkhsToLpCLM (H_K := H_Rinf) μ hk_eq).comp
          (rkhsToLpCLM (H_K := H_Rinf) μ hk_eq).adjoint =
          limitingKernelCLM c γ k hk X μ hc hγ hX ∧
        kernelLpCLM (limitingKernelCont c γ k hk X μ hc hγ hX) μ =
          limitingKernelCLM c γ k hk X μ hc hγ hX := by
  have hpsd := limitingKernelCont_posSemidef c γ k hk X μ hc hγ hX
  let : RKHS ℝ hpsd.KolmogorovSpace Ω ℝ := hpsd.rkhs
  refine ⟨hpsd.KolmogorovSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    hpsd.rkhs_kernel_one, ?_, kernelLpCLM_limitingKernelCont c γ k hk X μ hc hγ hX⟩
  rw [rkhsToLpCLM_comp_adjoint (H_K := hpsd.KolmogorovSpace) μ hpsd.rkhs_kernel_one,
    kernelLpCLM_limitingKernelCont]

/-- Unscaled finite-rank perturbation `r_0(s, t) + ∑ i, ∑ j, S⁻¹_{i,j} a_i(s) a_j(t)` omitting
the `γ / c` prefactor. -/
def naiveLimitingKernelCont : C(Ω × Ω, ℝ) :=
  ⟨fun q ↦ equivKernelZeroCont c γ k hk μ hc hγ q + ∑ i : Fin p, ∑ j : Fin p,
      gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i q.1 *
        resolvedFixedEffect c γ k hk X μ hc hγ j q.2,
    (equivKernelZeroCont c γ k hk μ hc hγ).continuous.add
      (continuous_finiteRankKernel c γ k hk X μ hc hγ hX)⟩

/-- Unfolding formula for `naiveLimitingKernelCont`. -/
theorem naiveLimitingKernelCont_def : naiveLimitingKernelCont c γ k hk X μ hc hγ hX =
    ⟨fun q ↦ equivKernelZeroCont c γ k hk μ hc hγ q + ∑ i : Fin p, ∑ j : Fin p,
        gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i q.1 *
          resolvedFixedEffect c γ k hk X μ hc hγ j q.2,
      (equivKernelZeroCont c γ k hk μ hc hγ).continuous.add
        (continuous_finiteRankKernel c γ k hk X μ hc hγ hX)⟩ := by rfl

/-- Pointwise evaluation of `naiveLimitingKernelCont`. -/
@[simp, grind =]
theorem naiveLimitingKernelCont_apply (s t : Ω) :
    naiveLimitingKernelCont c γ k hk X μ hc hγ hX (s, t) =
      equivKernelZeroCont c γ k hk μ hc hγ (s, t) + ∑ i : Fin p, ∑ j : Fin p,
        gramInvMatrix c γ k hk X μ hc hγ hX i j * resolvedFixedEffect c γ k hk X μ hc hγ i s *
          resolvedFixedEffect c γ k hk X μ hc hγ j t := by rfl
end LimitingOperatorAndKernel
section PrefactorNecessity

/-- Concrete two-point witness showing that omitting the `γ / c` prefactor
(`naiveLimitingKernelCont`) produces a kernel and $L^2(\Omega, \mu)$ integral operator strictly
distinct from `limitingKernelCont` and `limitingKernelCLM` on `Ω = Fin 2` with
`μ = Measure.count`, `c = 1`, `γ = 2`, strictly positive definite
`k(s, t) = if s = t then 1 else 0`, and `p = 1` with `x₀ = 1`. -/
theorem exists_naiveLimitingKernelCont_ne_limitingKernelCLM :
    let k : C(Fin 2 × Fin 2, ℝ) :=
      ⟨fun q ↦ if q.1 = q.2 then 1 else 0, continuous_of_discreteTopology⟩
    let X : EuclideanSpace ℝ (Fin 1) →L[ℝ] C(Fin 2, ℝ) :=
      fixedEffectsCLM (fun _ : Fin 1 ↦ (1 : C(Fin 2, ℝ)))
    ∃ (hk_pd : Matrix.PosDef (fun s t : Fin 2 ↦ k (s, t))) (hX : Function.Injective X),
      naiveLimitingKernelCont 1 2 k hk_pd.posSemidef X
          (Measure.count : Measure (Fin 2)) one_pos two_pos hX (0, 0) ≠
        limitingKernelCont 1 2 k hk_pd.posSemidef X
          (Measure.count : Measure (Fin 2)) one_pos two_pos hX (0, 0) ∧
      kernelLpCLM (naiveLimitingKernelCont 1 2 k hk_pd.posSemidef X
          (Measure.count : Measure (Fin 2)) one_pos two_pos hX)
          (Measure.count : Measure (Fin 2)) ≠
        limitingKernelCLM 1 2 k hk_pd.posSemidef X
          (Measure.count : Measure (Fin 2)) one_pos two_pos hX := by
  intro k X; let μ : Measure (Fin 2) := Measure.count
  have hk_pd : Matrix.PosDef (fun s t : Fin 2 ↦ k (s, t)) := by
    rw [show (fun s t : Fin 2 ↦ k (s, t)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext s t; simp [k, Matrix.one_apply]]; exact Matrix.PosDef.one
  have hX : Function.Injective X := by
    rw [injective_fixedEffectsCLM_iff, Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrArg (fun f : C(Fin 2, ℝ) ↦ f 0) hg
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_one, Pi.one_apply,
      mul_one, ContinuousMap.coe_zero, Pi.zero_apply] at h0; fin_cases i; exact h0
  let rNaive := naiveLimitingKernelCont 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX
  let rLim := limitingKernelCont 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX
  have eval_kern (K : C(Fin 2 × Fin 2, ℝ)) (g : C(Fin 2, ℝ)) (s : Fin 2) :
      kernelContCLM K μ (g.toLp 2 μ ℝ) s = ∑ t : Fin 2, K (s, t) * g t := by
    rw [kernelContCLM_apply, show (∫ t : Fin 2, K (s, t) * (g.toLp 2 μ ℝ) t ∂μ) =
      ∫ t : Fin 2, K (s, t) * g t ∂μ from integral_congr_ae (by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g] with t ht
        rw [ht]), MeasureTheory.integral_count]
  have h00_ne : rNaive (0, 0) ≠ rLim (0, 0) := by
    have hk_cont (g : C(Fin 2, ℝ)) : kernelContCLM k μ (g.toLp 2 μ ℝ) = g := by
      ext s; rw [eval_kern]; simp [k]
    have hshift :
        (shiftedKernelEquiv 1 2 k hk_pd.posSemidef μ one_pos two_pos).symm
          ((X (EuclideanSpace.basisFun (Fin 1) ℝ 0)).toLp 2 μ ℝ) =
        (3⁻¹ : ℝ) • (X (EuclideanSpace.basisFun (Fin 1) ℝ 0)).toLp 2 μ ℝ := by
      set A := shiftedKernelEquiv 1 2 k hk_pd.posSemidef μ one_pos two_pos
      rw [A.symm_apply_eq, shiftedKernelEquiv_apply, map_smul, ← toLp_kernelContCLM, hk_cont,
        one_smul, smul_smul, ← add_smul]; norm_num
    have ha0 : resolvedFixedEffect 1 2 k hk_pd.posSemidef X μ one_pos two_pos 0 0 = 3⁻¹ := by
      rw [resolvedFixedEffect_apply, hshift, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
        hk_cont, show X (EuclideanSpace.basisFun (Fin 1) ℝ 0) 0 = 1 by
          simp [X, fixedEffectsCLM_apply]]; norm_num
    obtain ⟨m, hm, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_gramEquiv_symm
      1 2 k hk_pd.posSemidef X μ one_pos two_pos hX
    have hS_pos : 0 < gramInvMatrix 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX 0 0 := by
      rw [gramInvMatrix_def, real_inner_comm]
      have h1 := hcoer (EuclideanSpace.basisFun (Fin 1) ℝ 0)
      simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at h1; exact lt_of_lt_of_le hm h1
    intro hne
    have hdiff : ((2 : ℝ) / 1 - 1) *
        (gramInvMatrix 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX 0 0 *
          resolvedFixedEffect 1 2 k hk_pd.posSemidef X μ one_pos two_pos 0 0 *
          resolvedFixedEffect 1 2 k hk_pd.posSemidef X μ one_pos two_pos 0 0) = 0 := by
      dsimp [rNaive, rLim] at hne
      rw [naiveLimitingKernelCont_apply, limitingKernelCont_apply] at hne
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hne; linarith
    rw [ha0] at hdiff; norm_num at hdiff; exact hS_pos.ne' hdiff
  refine ⟨hk_pd, hX, h00_ne, ?_⟩; intro heq
  rw [← kernelLpCLM_limitingKernelCont 1 2 k hk_pd.posSemidef X μ one_pos two_pos hX] at heq
  let δ₀ : C(Fin 2, ℝ) := ⟨fun t ↦ if t = 0 then 1 else 0, continuous_of_discreteTopology⟩
  have h0 : kernelContCLM rNaive μ (δ₀.toLp 2 μ ℝ) 0 =
      kernelContCLM rLim μ (δ₀.toLp 2 μ ℝ) 0 := congrArg (fun f : C(Fin 2, ℝ) ↦ f 0)
    (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) μ (by
      rw [toLp_kernelContCLM, toLp_kernelContCLM]
      exact congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T (δ₀.toLp 2 μ ℝ)) heq))
  simp only [eval_kern, δ₀, ContinuousMap.coe_mk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h0; exact h00_ne h0

end PrefactorNecessity
end
end
end Papers.arxiv_2608_17908
