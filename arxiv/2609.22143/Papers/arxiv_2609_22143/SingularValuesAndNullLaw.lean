module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afjal Chowdhury, James Chen, Alan Edelman,
   "Using Composition Operators to Linearize LLM Semantic Transformations", arXiv:2609.22143
   (v1), https://arxiv.org/abs/2609.22143. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22143.FiniteSections
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Singular Value Bounds, CS Decomposition, and Null Spectral Density

Formalization of Section 3.3 (`sec:svals`, `eq:decomposition_CL`), Remark 2 (`wachter`,
`eq:fdist`), and Appendix B.2–B.3 (`whitened-experiment`, `remark-appendix`) of Afjal Chowdhury,
James Chen, and Alan Edelman, *Using Composition Operators to Linearize LLM Semantic
Transformations* (`arXiv:2609.22143v1`), under standard Lean axioms.

## Source Correspondence

* **Isometry finite sections and CS-style decomposition** (Section 3.3, ,
  ): orthogonal leakage operator `leakageOp` ($K_{21}$), the
  Pythagorean identity $K^T K + K_{21}^T K_{21} = I_M$ (`isometry_section_pythagorean`),
  positive semidefinite bounds $0 \preceq K^T K \preceq I_M$ (`isometry_section_psd_bounds`),
  singular value confinement $\sigma_i(K) \in [0, 1]$ (`isometry_section_singularValues_mem_Icc`),
  orthogonal decomposition of $\mathcal{C}_L(\mathcal{P}_\Psi^* g)$ into captured and leaked
  components (`isometry_section_orthogonal_decomposition`), and the SVD cosine–sine identities
  $\|K v_j\|^2 = \sigma_j^2$ and $\|K_{21} v_j\|^2 = 1 - \sigma_j^2$
  (`isometry_section_svd_cosine_sine`).
* **Non-orthonormal dictionaries and whitening restoration** (Section 3.3 and Appendix B.2,
  ): Gram-weighted Pythagorean identity
  $K^T G_\Phi K + K_{21}^T K_{21} = G_\Psi$ (`general_section_gram_pythagorean`), matrix
  inequality $K^T G_\Phi K \preceq G_\Psi$ (`general_section_gram_inequality`), and restoration
  of the $[0, 1]$ singular value bound under Gram whitening
  $G_\Phi^{1/2} K G_\Psi^{-1/2} =
    \mathcal{P}_{\tilde{\Phi}} \mathcal{C}_L \mathcal{P}_{\tilde{\Psi}}^*$
  (`whitened_generalFiniteSectionMatrix_eq`,
  `singularValues_whitened_generalFiniteSectionMatrix_mem_Icc`).
* **Null singular value density and generalized Wishart ratio law** (Remark 2, ,
  , and Appendix B.3, ): upper support edge
  `nullUpperSupport`, null singular value density `nullSingularValueDensity` ($p(x)$), generalized
  Wishart ratio density `generalizedWishartRatioDensity`, change-of-variables bridge at
  $\alpha = 1$ under $\lambda = x^2 / \beta$ (`generalizedWishartRatioDensity_change_of_variables`),
  and total probability normalization $\int_0^b p(x)\,dx = 1$
  (`nullSingularValueDensity_integral_eq_one`).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2609_22143

/-! ### Part A: Isometry Finite Sections and CS-Style Decomposition (`sec:svals`) -/

section IsometryFiniteSections

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The orthogonal leakage operator `K_{21} : EuclideanSpace ℝ M →L[ℝ] V_Φᗮ` sending a
coefficient vector `g` to the orthogonal projection of `C_L (𝒫_Ψ^* g)` onto the orthogonal
complement `V_Φᗮ` of `V_Φ = span ℝ (Set.range φ)` (Section 3.3, Equation `eq:decomposition_CL`). -/
noncomputable def leakageOp {N M : Type*} [Fintype N] [Fintype M]
    (φ : N → H₁) (ψ : M → H₂) (C_L : H₂ →L[ℝ] H₁) :
    EuclideanSpace ℝ M →L[ℝ] (Submodule.span ℝ (Set.range φ))ᗮ :=
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  (Submodule.span ℝ (Set.range φ))ᗮ.orthogonalProjectionOnto.comp (C_L.comp (synthesisOp ψ))

/-- Definitional unfolding of `leakageOp`. -/
theorem leakageOp_def {N M : Type*} [Fintype N] [Fintype M]
    (φ : N → H₁) (ψ : M → H₂) (C_L : H₂ →L[ℝ] H₁) :
    leakageOp φ ψ C_L =
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
      (Submodule.span ℝ (Set.range φ))ᗮ.orthogonalProjectionOnto.comp
        (C_L.comp (synthesisOp ψ)) := by
  unfold leakageOp
  rfl

/-- Coercion to `H₁` of `leakageOp φ ψ C_L g` equals `(V_Φᗮ).starProjection (C_L (𝒫_Ψ^* g))`. -/
@[simp]
theorem leakageOp_apply {N M : Type*} [Fintype N] [Fintype M]
    (φ : N → H₁) (ψ : M → H₂) (C_L : H₂ →L[ℝ] H₁) (g : EuclideanSpace ℝ M) :
    (leakageOp φ ψ C_L g : H₁) =
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
      (Submodule.span ℝ (Set.range φ))ᗮ.starProjection (C_L (synthesisOp ψ g)) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  rw [leakageOp_def]
  exact Submodule.coe_orthogonalProjectionOnto_apply _ _

private theorem norm_sq_eq_starProjection_add_orthogonal {U : Submodule ℝ H₁}
    [U.HasOrthogonalProjection] (w : H₁) :
    ‖w‖ ^ 2 = ‖U.starProjection w‖ ^ 2 + ‖(Uᗮ : Submodule ℝ H₁).starProjection w‖ ^ 2 := by
  have hsum : U.starProjection w + (Uᗮ : Submodule ℝ H₁).starProjection w = w :=
    U.starProjection_add_starProjection_orthogonal w
  have horth : ⟪U.starProjection w, (Uᗮ : Submodule ℝ H₁).starProjection w⟫_ℝ = 0 :=
    (Uᗮ : Submodule ℝ H₁).starProjection_apply_mem w
      (U.starProjection w) (U.starProjection_apply_mem w)
  have hsq := norm_add_sq_real (U.starProjection w) ((Uᗮ : Submodule ℝ H₁).starProjection w)
  rw [hsum, horth] at hsq
  linarith

private theorem starProjection_comp_synthesisOp_eq_of_orthonormal {N M : Type*}
    [Fintype N] [Fintype M] [DecidableEq M] {φ : N → H₁} (hφ : Orthonormal ℝ φ)
    (ψ : M → H₂) (C_L : H₂ →L[ℝ] H₁) (g : EuclideanSpace ℝ M) :
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
    (Submodule.span ℝ (Set.range φ)).starProjection (C_L (synthesisOp ψ g)) =
      synthesisOp φ ((finiteSectionMatrix φ ψ C_L).toEuclideanLin g) := by
  dsimp only
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hproj := DFunLike.congr_fun
    (synthesisOp_comp_analysisOp_of_orthonormal hφ) (C_L (synthesisOp ψ g))
  simp only [ContinuousLinearMap.comp_apply] at hproj
  have hlin := LinearMap.congr_fun (toEuclideanLin_finiteSectionMatrix φ ψ C_L) g
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
    Function.comp_apply] at hlin
  rw [← hproj, hlin]

/-- Pythagorean identity `‖K g‖² + ‖K_{21} g‖² = ‖g‖²` (`K^T K + K_{21}^T K_{21} = I`)
for the finite section `K = 𝒫_Φ C_L 𝒫_Ψ^*` of an isometry `C_L` in orthonormal dictionaries `φ, ψ`
(Section 3.3, line 285). -/
theorem isometry_section_pythagorean {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {φ : N → H₁} {ψ : M → H₂} (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ)
    {C_L : H₂ →L[ℝ] H₁} (hC : ∀ g, ‖C_L g‖ = ‖g‖) (g : EuclideanSpace ℝ M) :
    ‖(finiteSectionMatrix φ ψ C_L).toEuclideanLin g‖ ^ 2 + ‖leakageOp φ ψ C_L g‖ ^ 2 =
      ‖g‖ ^ 2 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hnorm : ‖C_L (synthesisOp ψ g)‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [hC, norm_synthesisOp_of_orthonormal hψ]
  have hcap := starProjection_comp_synthesisOp_eq_of_orthonormal hφ ψ C_L g
  dsimp only at hcap
  have hpyth := norm_sq_eq_starProjection_add_orthogonal
    (U := Submodule.span ℝ (Set.range φ)) (C_L (synthesisOp ψ g))
  rw [hcap, norm_synthesisOp_of_orthonormal hφ, ← leakageOp_apply,
    Submodule.norm_coe] at hpyth
  linarith

/-- Positive semidefinite matrix bounds `0 ≼ K^T K` and `0 ≼ 1 - K^T K` (`0 ≼ K^T K ≼ I_M`) for
the finite section `K` of an isometry `C_L` in orthonormal dictionaries (Section 3.3, line 285). -/
theorem isometry_section_psd_bounds {N M : Type*} [Fintype N] [Finite M] [DecidableEq M]
    {φ : N → H₁} {ψ : M → H₂} (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ)
    {C_L : H₂ →L[ℝ] H₁} (hC : ∀ g, ‖C_L g‖ = ‖g‖) :
    let K := finiteSectionMatrix φ ψ C_L
    (Kᵀ * K).PosSemidef ∧ (1 - Kᵀ * K).PosSemidef := by
  have : Fintype M := Fintype.ofFinite M
  intro K
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self K
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · set g : EuclideanSpace ℝ M := WithLp.toLp 2 v
      have hquad : star v ⬝ᵥ ((1 - Kᵀ * K) *ᵥ v) =
          ‖g‖ ^ 2 - ‖K.toEuclideanLin g‖ ^ 2 := by
        have h1 : star v ⬝ᵥ (1 *ᵥ v) = ‖g‖ ^ 2 := by
          rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          simp [dotProduct, g, sq]
        have h2 : star v ⬝ᵥ ((Kᵀ * K) *ᵥ v) = ‖K.toEuclideanLin g‖ ^ 2 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, g, sq]
        rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
      rw [hquad]
      have hpyth := isometry_section_pythagorean hφ hψ hC g
      have hleak : 0 ≤ ‖leakageOp φ ψ C_L g‖ ^ 2 := sq_nonneg _
      linarith

/-- Every singular value of the finite section `K = 𝒫_Φ C_L 𝒫_Ψ^*` of an isometry `C_L` with
respect to orthonormal dictionaries `φ, ψ` lies in `[0, 1]` (Section 3.3, line 285). -/
theorem isometry_section_singularValues_mem_Icc {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {φ : N → H₁} {ψ : M → H₂} (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ)
    {C_L : H₂ →L[ℝ] H₁} (hC : ∀ g, ‖C_L g‖ = ‖g‖) (i : ℕ) :
    let K := finiteSectionMatrix φ ψ C_L
    0 ≤ K.toEuclideanLin.singularValues i ∧ K.toEuclideanLin.singularValues i ≤ 1 := by
  intro K
  refine ⟨LinearMap.singularValues_nonneg K.toEuclideanLin i, ?_⟩
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun g ↦ ?_) i
  rw [one_mul]
  have hpyth := isometry_section_pythagorean hφ hψ hC g
  have hsq : ‖K.toEuclideanLin g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    nlinarith [sq_nonneg ‖leakageOp φ ψ C_L g‖]
  nlinarith [norm_nonneg (K.toEuclideanLin g), norm_nonneg g]

/-- Orthogonal decomposition of `C_L (𝒫_Ψ^* g)` into the captured component `𝒫_Φ^* (K g) ∈ V_Φ`
and the leaked component `K_{21} g ∈ V_Φᗮ` (`eq:decomposition_CL`, Section 3.3 line 292), together
with the energy split and vanishing-leakage equivalence `‖K_{21} g‖ = 0 ↔ C_L (𝒫_Ψ^* g) ∈ V_Φ`. -/
theorem isometry_section_orthogonal_decomposition {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {φ : N → H₁} {ψ : M → H₂} (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ)
    {C_L : H₂ →L[ℝ] H₁} (hC : ∀ g, ‖C_L g‖ = ‖g‖) (g : EuclideanSpace ℝ M) :
    let V_Φ := Submodule.span ℝ (Set.range φ)
    let K := finiteSectionMatrix φ ψ C_L
    C_L (synthesisOp ψ g) = synthesisOp φ (K.toEuclideanLin g) + (leakageOp φ ψ C_L g : H₁) ∧
    synthesisOp φ (K.toEuclideanLin g) ∈ V_Φ ∧
    (leakageOp φ ψ C_L g : H₁) ∈ V_Φᗮ ∧
    ⟪synthesisOp φ (K.toEuclideanLin g), (leakageOp φ ψ C_L g : H₁)⟫_ℝ = 0 ∧
    ‖synthesisOp φ (K.toEuclideanLin g)‖ ^ 2 + ‖(leakageOp φ ψ C_L g : H₁)‖ ^ 2 = ‖g‖ ^ 2 ∧
    (‖(leakageOp φ ψ C_L g : H₁)‖ = 0 ↔ C_L (synthesisOp ψ g) ∈ V_Φ) := by
  intro V_Φ K
  have : FiniteDimensional ℝ V_Φ := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hcap_eq : V_Φ.starProjection (C_L (synthesisOp ψ g)) =
      synthesisOp φ (K.toEuclideanLin g) := by
    have h := starProjection_comp_synthesisOp_eq_of_orthonormal hφ ψ C_L g
    dsimp only at h
    exact h
  have hsplit : C_L (synthesisOp ψ g) =
      synthesisOp φ (K.toEuclideanLin g) + (leakageOp φ ψ C_L g : H₁) := by
    rw [← hcap_eq, leakageOp_apply]
    exact (V_Φ.starProjection_add_starProjection_orthogonal (C_L (synthesisOp ψ g))).symm
  have hmem_cap : synthesisOp φ (K.toEuclideanLin g) ∈ V_Φ := by
    rw [← hcap_eq]
    exact V_Φ.starProjection_apply_mem _
  have hmem_leak : (leakageOp φ ψ C_L g : H₁) ∈ V_Φᗮ := (leakageOp φ ψ C_L g).2
  have horth : ⟪synthesisOp φ (K.toEuclideanLin g), (leakageOp φ ψ C_L g : H₁)⟫_ℝ = 0 :=
    hmem_leak _ hmem_cap
  have henergy : ‖synthesisOp φ (K.toEuclideanLin g)‖ ^ 2 + ‖(leakageOp φ ψ C_L g : H₁)‖ ^ 2 =
      ‖g‖ ^ 2 := by
    rw [norm_synthesisOp_of_orthonormal hφ, Submodule.norm_coe]
    exact isometry_section_pythagorean hφ hψ hC g
  refine ⟨hsplit, hmem_cap, hmem_leak, horth, henergy, ?_⟩
  rw [norm_eq_zero, leakageOp_apply, V_Φ.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- SVD cosine–sine identity (Section 3.3, Equations 287–292): along the `j`-th right singular
vector `v_j = K.toEuclideanLin.rightSingularBasis j` with singular value
`σ_j = K.toEuclideanLin.singularValues j`, the captured energy is `‖K v_j‖² = σ_j²` and the
leaked energy is `‖K_{21} v_j‖² = 1 - σ_j²`. -/
theorem isometry_section_svd_cosine_sine {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {φ : N → H₁} {ψ : M → H₂} (hφ : Orthonormal ℝ φ) (hψ : Orthonormal ℝ ψ)
    {C_L : H₂ →L[ℝ] H₁} (hC : ∀ g, ‖C_L g‖ = ‖g‖)
    (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ M))) :
    let K := finiteSectionMatrix φ ψ C_L
    let v_j := K.toEuclideanLin.rightSingularBasis j
    let σ_j := K.toEuclideanLin.singularValues j
    ‖K.toEuclideanLin v_j‖ ^ 2 = σ_j ^ 2 ∧
    ‖leakageOp φ ψ C_L v_j‖ ^ 2 = 1 - σ_j ^ 2 := by
  intro K v_j σ_j
  dsimp only [v_j, σ_j]
  have hcos : ‖K.toEuclideanLin (K.toEuclideanLin.rightSingularBasis j)‖ ^ 2 =
      K.toEuclideanLin.singularValues j ^ 2 := by
    rw [LinearMap.norm_apply_rightSingularBasis]
  have hv_norm : ‖K.toEuclideanLin.rightSingularBasis j‖ = 1 :=
    K.toEuclideanLin.rightSingularBasis.orthonormal.1 j
  have hpyth := isometry_section_pythagorean hφ hψ hC (K.toEuclideanLin.rightSingularBasis j)
  rw [hcos, hv_norm, one_pow] at hpyth
  exact ⟨hcos, by linarith⟩

end IsometryFiniteSections

/-! ### Part B: Non-Orthonormal Dictionaries and Whitening Restoration (Appendix B.2) -/

section NonOrthonormalAndWhitening

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private theorem inner_toEuclideanLin_quad_eq_norm_synthesisOp_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : Type*} [Fintype n]
    [DecidableEq n] (φ : n → H) (c : EuclideanSpace ℝ n) :
    ⟪c, (gramMatrix φ).toEuclideanLin c⟫_ℝ = ‖synthesisOp φ c‖ ^ 2 := by
  have hadj : ⟪synthesisOp φ c, synthesisOp φ c⟫_ℝ =
      ⟪c, (analysisOp φ) (synthesisOp φ c)⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_left (analysisOp φ) (synthesisOp φ c) c
    rwa [adjoint_analysisOp_eq_synthesisOp] at h
  have hlin := LinearMap.congr_fun (analysisOp_comp_synthesisOp φ) c
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply] at hlin
  rw [← real_inner_self_eq_norm_sq, hadj, hlin]

private theorem inner_transpose_mul_mul_toEuclideanLin {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (K : Matrix N M ℝ) (A : Matrix N N ℝ)
    (g : EuclideanSpace ℝ M) :
    ⟪g, (Kᵀ * A * K).toEuclideanLin g⟫_ℝ =
      ⟪K.toEuclideanLin g, A.toEuclideanLin (K.toEuclideanLin g)⟫_ℝ := by
  have hmul : (Kᵀ * A * K).toEuclideanLin g =
      Kᵀ.toEuclideanLin (A.toEuclideanLin (K.toEuclideanLin g)) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul]
  set y : EuclideanSpace ℝ N := A.toEuclideanLin (K.toEuclideanLin g)
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Gram-weighted Pythagorean identity `⟪g, (Kᵀ G_Φ K) g⟫ + ‖K_{21} g‖² = ⟪g, G_Ψ g⟫` for the
general finite section coefficient matrix `K = generalFiniteSectionMatrix φ ψ C_L` of an isometry
`C_L` in linearly independent dictionaries `φ, ψ` (Section 3.3, Equation 299). -/
theorem general_section_gram_pythagorean [CompleteSpace H₁] [CompleteSpace H₂]
    {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {φ : N → H₁} {ψ : M → H₂} (hφ : LinearIndependent ℝ φ) {C_L : H₂ →L[ℝ] H₁}
    (hC : ∀ g, ‖C_L g‖ = ‖g‖) (g : EuclideanSpace ℝ M) :
    let G_Φ := gramMatrix φ
    let G_Ψ := gramMatrix ψ
    let K := generalFiniteSectionMatrix φ ψ C_L
    ⟪g, (Kᵀ * G_Φ * K).toEuclideanLin g⟫_ℝ + ‖leakageOp φ ψ C_L g‖ ^ 2 =
      ⟪g, G_Ψ.toEuclideanLin g⟫_ℝ := by
  intro G_Φ G_Ψ K
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hproj_clm := DFunLike.congr_fun
    (synthesisOp_comp_inv_gram_comp_analysisOp hφ) (C_L (synthesisOp ψ g))
  simp only [ContinuousLinearMap.comp_apply] at hproj_clm
  have hlin := LinearMap.congr_fun (toEuclideanLin_generalFiniteSectionMatrix φ ψ C_L) g
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply] at hlin
  have hclm_lin : Matrix.toEuclideanCLM (n := N) (𝕜 := ℝ) (gramMatrix φ)⁻¹
      (analysisOp φ (C_L (synthesisOp ψ g))) =
      ((gramMatrix φ)⁻¹).toEuclideanLin (analysisOp φ (C_L (synthesisOp ψ g))) := rfl
  rw [hclm_lin] at hproj_clm
  have hcap : (Submodule.span ℝ (Set.range φ)).starProjection (C_L (synthesisOp ψ g)) =
      synthesisOp φ (K.toEuclideanLin g) := by
    rw [← hproj_clm, hlin]
  have hpyth := norm_sq_eq_starProjection_add_orthogonal
    (U := Submodule.span ℝ (Set.range φ)) (C_L (synthesisOp ψ g))
  rw [hC, hcap, ← leakageOp_apply, Submodule.norm_coe,
    ← inner_toEuclideanLin_quad_eq_norm_synthesisOp_sq φ,
    ← inner_toEuclideanLin_quad_eq_norm_synthesisOp_sq ψ,
    ← inner_transpose_mul_mul_toEuclideanLin] at hpyth
  exact hpyth.symm

/-- Matrix inequality `0 ≼ G_Ψ - Kᵀ G_Φ K` (`K^T G_Φ K ≼ G_Ψ`) for the general finite section
coefficient matrix `K = generalFiniteSectionMatrix φ ψ C_L` of an isometry `C_L` in linearly
independent dictionaries `φ, ψ` (Section 3.3, line 297). -/
theorem general_section_gram_inequality [CompleteSpace H₁] [CompleteSpace H₂]
    {N M : Type*} [Fintype N] [DecidableEq N] [Finite M]
    {φ : N → H₁} {ψ : M → H₂} (hφ : LinearIndependent ℝ φ) {C_L : H₂ →L[ℝ] H₁}
    (hC : ∀ g, ‖C_L g‖ = ‖g‖) :
    let G_Φ := gramMatrix φ
    let G_Ψ := gramMatrix ψ
    let K := generalFiniteSectionMatrix φ ψ C_L
    (G_Ψ - Kᵀ * G_Φ * K).PosSemidef := by
  have : Fintype M := Fintype.ofFinite M
  classical
  intro G_Φ G_Ψ K
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · dsimp only [G_Φ, G_Ψ]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_gramMatrix, Matrix.mul_assoc]
  · set g : EuclideanSpace ℝ M := WithLp.toLp 2 v
    have hquad : star v ⬝ᵥ ((G_Ψ - Kᵀ * G_Φ * K) *ᵥ v) =
        ⟪g, G_Ψ.toEuclideanLin g⟫_ℝ - ⟪g, (Kᵀ * G_Φ * K).toEuclideanLin g⟫_ℝ := by
      have hterm : ∀ A : Matrix M M ℝ, star v ⬝ᵥ (A *ᵥ v) = ⟪g, A.toEuclideanLin g⟫_ℝ := by
        intro A
        rw [PiLp.inner_apply]
        simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, g, mul_comm]
      rw [Matrix.sub_mulVec, dotProduct_sub, hterm G_Ψ, hterm (Kᵀ * G_Φ * K)]
    rw [hquad]
    have hpyth := general_section_gram_pythagorean (ψ := ψ) hφ hC g
    have hleak : 0 ≤ ‖leakageOp φ ψ C_L g‖ ^ 2 := sq_nonneg _
    linarith

private theorem transpose_inv_cfc_sqrt_gram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : Type*} [Fintype n] [DecidableEq n] (φ : n → H) :
    ((CFC.sqrt (gramMatrix φ))⁻¹)ᵀ = (CFC.sqrt (gramMatrix φ))⁻¹ := by
  have hherm : (CFC.sqrt (gramMatrix φ)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (gramMatrix φ))).isHermitian
  have htr : (CFC.sqrt (gramMatrix φ))ᵀ = CFC.sqrt (gramMatrix φ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hherm.eq
  rw [Matrix.transpose_nonsing_inv, htr]

/-- Whitening equivalence `G_Φ^{1/2} K G_Ψ^{-1/2} = 𝒫_{Φ̃} C_L 𝒫_{Ψ̃}^*` identifying the
Gram-rescaled general finite section matrix with the orthonormal finite section in the whitened
dictionaries `Φ̃` and `Ψ̃` (Section 3.3 line 301 & Appendix B.2 `whitened-experiment`). -/
theorem whitened_generalFiniteSectionMatrix_eq {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] {φ : N → H₁} {ψ : M → H₂}
    (hφ : LinearIndependent ℝ φ) (C_L : H₂ →L[ℝ] H₁) :
    CFC.sqrt (gramMatrix φ) * generalFiniteSectionMatrix φ ψ C_L *
        (CFC.sqrt (gramMatrix ψ))⁻¹ =
      finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) C_L := by
  set S_Φ := CFC.sqrt (gramMatrix φ)
  set S_Ψ := CFC.sqrt (gramMatrix ψ)
  have hpos : (gramMatrix φ).PosDef := (gramMatrix_posDef_iff_linearIndependent φ).mpr hφ
  have hsq : S_Φ * S_Φ = gramMatrix φ := CFC.sqrt_mul_sqrt_self _ hpos.posSemidef.nonneg
  have hdet : S_Φ.det ≠ 0 := by
    intro h0
    have hG0 : (gramMatrix φ).det = 0 := by
      rw [← hsq, Matrix.det_mul, h0, mul_zero]
    exact hpos.det_pos.ne' hG0
  have hinv_gram : (gramMatrix φ)⁻¹ = S_Φ⁻¹ * S_Φ⁻¹ := by
    rw [← hsq, Matrix.mul_inv_rev]
  have hlhs : S_Φ * generalFiniteSectionMatrix φ ψ C_L * S_Ψ⁻¹ =
      S_Φ⁻¹ * finiteSectionMatrix φ ψ C_L * S_Ψ⁻¹ := by
    rw [generalFiniteSectionMatrix_def, hinv_gram, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
  have hrhs : finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) C_L =
      S_Φ⁻¹ * finiteSectionMatrix φ ψ C_L * S_Ψ⁻¹ := by
    have hBtr : (S_Ψ⁻¹)ᵀ = S_Ψ⁻¹ := transpose_inv_cfc_sqrt_gram ψ
    ext i j
    have h1 : finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) C_L i j =
        ∑ l : M, ∑ k : N, S_Ψ⁻¹ j l * (S_Φ⁻¹ i k * finiteSectionMatrix φ ψ C_L k l) := by
      simp [finiteSectionMatrix_apply, whitenedDictionary_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, Finset.mul_sum, S_Φ, S_Ψ]
    have h2 : (S_Φ⁻¹ * finiteSectionMatrix φ ψ C_L * S_Ψ⁻¹) i j =
        ∑ l : M, ∑ k : N, S_Φ⁻¹ i k * finiteSectionMatrix φ ψ C_L k l * S_Ψ⁻¹ l j := by
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hBij : S_Ψ⁻¹ j l = S_Ψ⁻¹ l j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hBtr l) j
    rw [hBij]
    ring
  rw [hlhs, hrhs]

/-- For linearly independent dictionaries `φ, ψ` and an isometry `C_L`, the Gram-rescaled
general finite section `G_Φ^{1/2} K G_Ψ^{-1/2}` has all singular values in `[0, 1]`
(Section 3.3 line 301 & Appendix B.2 `whitened-experiment`). -/
theorem singularValues_whitened_generalFiniteSectionMatrix_mem_Icc {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {φ : N → H₁} {ψ : M → H₂}
    (hφ : LinearIndependent ℝ φ) (hψ : LinearIndependent ℝ ψ) {C_L : H₂ →L[ℝ] H₁}
    (hC : ∀ g, ‖C_L g‖ = ‖g‖) (i : ℕ) :
    let K_w := CFC.sqrt (gramMatrix φ) * generalFiniteSectionMatrix φ ψ C_L *
      (CFC.sqrt (gramMatrix ψ))⁻¹
    0 ≤ K_w.toEuclideanLin.singularValues i ∧ K_w.toEuclideanLin.singularValues i ≤ 1 := by
  intro K_w
  have hKw : K_w = finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) C_L :=
    whitened_generalFiniteSectionMatrix_eq hφ C_L
  rw [hKw]
  exact isometry_section_singularValues_mem_Icc
    (orthonormal_whitenedDictionary hφ) (orthonormal_whitenedDictionary hψ) hC i

end NonOrthonormalAndWhitening

/-! ### Part C: Null Singular Value Distribution and Remark 2 (`wachter`, `eq:fdist`) -/

section NullSpectralDensity

/-- Upper edge `b = 2 √β / (1 - β)` of the null singular value support `[0, b]` for aspect ratio
`β ∈ (0, 1)` (Remark 2, Equation `eq:fdist`, line 327). -/
noncomputable def nullUpperSupport (β : ℝ) : ℝ :=
  2 * Real.sqrt β / (1 - β)

/-- Definitional unfolding of `nullUpperSupport`. -/
theorem nullUpperSupport_def (β : ℝ) :
    nullUpperSupport β = 2 * Real.sqrt β / (1 - β) := by
  unfold nullUpperSupport
  rfl

/-- Evaluation of `nullUpperSupport`. -/
@[simp]
theorem nullUpperSupport_apply (β : ℝ) :
    nullUpperSupport β = 2 * Real.sqrt β / (1 - β) :=
  nullUpperSupport_def β

/-- The null singular value density `p(x) = √(4β - x²(1 - β)²) / (π (1 + x²) β)` on `[0, b]`
for `N = M` and aspect ratio `β = lim N / n ∈ (0, 1)` (Remark 2, Equation `eq:fdist`, line 327). -/
noncomputable def nullSingularValueDensity (β x : ℝ) : ℝ :=
  Real.sqrt (4 * β - x ^ 2 * (1 - β) ^ 2) / (Real.pi * (1 + x ^ 2) * β)

/-- Definitional unfolding of `nullSingularValueDensity`. -/
theorem nullSingularValueDensity_def (β : ℝ) :
    nullSingularValueDensity β =
      fun x ↦ Real.sqrt (4 * β - x ^ 2 * (1 - β) ^ 2) / (Real.pi * (1 + x ^ 2) * β) := by
  unfold nullSingularValueDensity
  rfl

/-- Pointwise evaluation of `nullSingularValueDensity`. -/
@[simp]
theorem nullSingularValueDensity_apply (β x : ℝ) :
    nullSingularValueDensity β x =
      Real.sqrt (4 * β - x ^ 2 * (1 - β) ^ 2) / (Real.pi * (1 + x ^ 2) * β) := by
  rw [nullSingularValueDensity_def]

/-- The limiting spectral density of `(n / M) W₁⁻¹ W₂` for independent Wishart matrices
`W₁ ~ W_N(n)` and `W₂ ~ W_N(M)` as `N / M → α > 0` and `N / n → β ∈ (0, 1)`
(Remark 2, line 321). -/
noncomputable def generalizedWishartRatioDensity (α β x : ℝ) : ℝ :=
  let h := Real.sqrt (α + β - α * β)
  let lplus := (1 + h) ^ 2 / (1 - β) ^ 2
  let lminus := (1 - h) ^ 2 / (1 - β) ^ 2
  (1 - β) * Real.sqrt ((lplus - x) * (x - lminus)) / (2 * Real.pi * x * (α + β * x))

/-- Definitional unfolding of `generalizedWishartRatioDensity`. -/
theorem generalizedWishartRatioDensity_def (α β : ℝ) :
    generalizedWishartRatioDensity α β = fun x ↦
      let h := Real.sqrt (α + β - α * β)
      let lplus := (1 + h) ^ 2 / (1 - β) ^ 2
      let lminus := (1 - h) ^ 2 / (1 - β) ^ 2
      (1 - β) * Real.sqrt ((lplus - x) * (x - lminus)) / (2 * Real.pi * x * (α + β * x)) := by
  unfold generalizedWishartRatioDensity
  rfl

/-- Pointwise evaluation of `generalizedWishartRatioDensity`. -/
@[simp]
theorem generalizedWishartRatioDensity_apply (α β x : ℝ) :
    generalizedWishartRatioDensity α β x =
      let h := Real.sqrt (α + β - α * β)
      let lplus := (1 + h) ^ 2 / (1 - β) ^ 2
      let lminus := (1 - h) ^ 2 / (1 - β) ^ 2
      (1 - β) * Real.sqrt ((lplus - x) * (x - lminus)) / (2 * Real.pi * x * (α + β * x)) := by
  rw [generalizedWishartRatioDensity_def]

/-- For `0 < β < 1`, the upper edge `nullUpperSupport β` is strictly positive. -/
theorem nullUpperSupport_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < nullUpperSupport β := by
  rw [nullUpperSupport_apply]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hβ0)) (sub_pos.mpr hβ1)

/-- For `0 < β < 1` and `0 ≤ x ≤ nullUpperSupport β`, `nullSingularValueDensity β x ≥ 0`. -/
theorem nullSingularValueDensity_nonneg {β x : ℝ} (hβ0 : 0 < β) (_hβ1 : β < 1)
    (_hx0 : 0 ≤ x) (_hxb : x ≤ nullUpperSupport β) :
    0 ≤ nullSingularValueDensity β x := by
  rw [nullSingularValueDensity_apply]
  have hden : 0 < Real.pi * (1 + x ^ 2) * β := by
    positivity
  exact div_nonneg (Real.sqrt_nonneg _) hden.le

/-- The null singular value density vanishes at the upper support edge `b = nullUpperSupport β`
whenever `β ≠ 1` (Remark 2, Equation `eq:fdist`). -/
theorem nullSingularValueDensity_eq_zero_at_upperSupport {β : ℝ} (hβ1 : β ≠ 1) :
    nullSingularValueDensity β (nullUpperSupport β) = 0 := by
  rw [nullSingularValueDensity_apply, nullUpperSupport_apply]
  have hsub : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have hrad : Real.sqrt (4 * β - (2 * Real.sqrt β / (1 - β)) ^ 2 * (1 - β) ^ 2) = 0 := by
    rcases le_or_gt β 0 with hβ0 | hβ0
    · rw [Real.sqrt_eq_zero_of_nonpos hβ0]
      simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Real.sqrt_eq_zero_of_nonpos (by linarith)
    · have hsq : (2 * Real.sqrt β / (1 - β)) ^ 2 * (1 - β) ^ 2 = 4 * β := by
        calc
          (2 * Real.sqrt β / (1 - β)) ^ 2 * (1 - β) ^ 2
              = 4 * (Real.sqrt β) ^ 2 * ((1 - β) ^ 2 / (1 - β) ^ 2) := by
                simp only [div_pow]
                ring
          _ = 4 * β * 1 := by rw [Real.sq_sqrt hβ0.le, div_self (pow_ne_zero 2 hsub)]
          _ = 4 * β := mul_one _
      rw [hsq, sub_self, Real.sqrt_zero]
  rw [hrad, zero_div]

/-- Change-of-variables bridge between the generalized Wishart ratio density
`generalizedWishartRatioDensity 1 β` at `α = 1` and the null singular value density
`nullSingularValueDensity β` under `λ = x² / β` (Remark 2, lines 321–327). -/
theorem generalizedWishartRatioDensity_change_of_variables {β x : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hx0 : 0 < x) (_hxb : x < nullUpperSupport β) :
    (2 * x / β) * generalizedWishartRatioDensity 1 β (x ^ 2 / β) =
      nullSingularValueDensity β x := by
  rw [generalizedWishartRatioDensity_apply, nullSingularValueDensity_apply]
  dsimp only
  have hsub : 0 < 1 - β := sub_pos.mpr hβ1
  have hh : Real.sqrt (1 + β - 1 * β) = 1 := by
    have : 1 + β - 1 * β = 1 := by ring
    rw [this, Real.sqrt_one]
  rw [hh]
  have hlplus : (1 + (1 : ℝ)) ^ 2 / (1 - β) ^ 2 = 4 / (1 - β) ^ 2 := by ring
  have hlminus : (1 - (1 : ℝ)) ^ 2 / (1 - β) ^ 2 = 0 := by ring
  rw [hlplus, hlminus, sub_zero]
  have hprod : (4 / (1 - β) ^ 2 - x ^ 2 / β) * (x ^ 2 / β) =
      (x / (β * (1 - β))) ^ 2 * (4 * β - x ^ 2 * (1 - β) ^ 2) := by
    field_simp
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma integrand_eq_cos_sq_div {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    let a := nullUpperSupport β
    nullSingularValueDensity β (a * Real.sin θ) * (a * Real.cos θ) =
      (4 / (Real.pi * (1 - β))) * (Real.cos θ ^ 2 / (1 + a ^ 2 * Real.sin θ ^ 2)) := by
  intro a
  rw [nullSingularValueDensity_apply]
  have hsub : 0 < 1 - β := sub_pos.mpr hβ1
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have ha : a = 2 * Real.sqrt β / (1 - β) := nullUpperSupport_apply β
  have ha_sq : a ^ 2 * (1 - β) ^ 2 = 4 * β := by
    rw [ha]
    calc
      (2 * Real.sqrt β / (1 - β)) ^ 2 * (1 - β) ^ 2
          = 4 * (Real.sqrt β) ^ 2 * ((1 - β) ^ 2 / (1 - β) ^ 2) := by
            simp only [div_pow]
            ring
      _ = 4 * β * 1 := by rw [Real.sq_sqrt hβ0.le, div_self (pow_ne_zero 2 hsub.ne')]
      _ = 4 * β := mul_one _
  have hrad : 4 * β - (a * Real.sin θ) ^ 2 * (1 - β) ^ 2 =
      (2 * Real.sqrt β * Real.cos θ) ^ 2 := by
    calc
      4 * β - (a * Real.sin θ) ^ 2 * (1 - β) ^ 2
          = 4 * β - (a ^ 2 * (1 - β) ^ 2) * Real.sin θ ^ 2 := by ring
      _ = 4 * β * (1 - Real.sin θ ^ 2) := by rw [ha_sq]; ring
      _ = 4 * β * Real.cos θ ^ 2 := by rw [Real.cos_sq']
      _ = 4 * (Real.sqrt β) ^ 2 * Real.cos θ ^ 2 := by rw [Real.sq_sqrt hβ0.le]
      _ = (2 * Real.sqrt β * Real.cos θ) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by positivity), ha]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden1 : 1 + (2 * Real.sqrt β / (1 - β) * Real.sin θ) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (2 * Real.sqrt β / (1 - β)) ^ 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
  field_simp
  rw [hsqβ]
  ring

private lemma hasDerivAt_antideriv {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    let s := Real.sqrt (1 + a ^ 2)
    HasDerivAt (fun t ↦ (s * Real.arctan (s * Real.tan t) - t) / a ^ 2)
      (Real.cos θ ^ 2 / (1 + a ^ 2 * Real.sin θ ^ 2)) θ := by
  intro s
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have htan : HasDerivAt (fun t ↦ s * Real.tan t) (s * (1 / Real.cos θ ^ 2)) θ :=
    (Real.hasDerivAt_tan hcos).const_mul s
  have harctan : HasDerivAt (fun t ↦ s * Real.arctan (s * Real.tan t))
      (s * (1 / (1 + (s * Real.tan θ) ^ 2) * (s * (1 / Real.cos θ ^ 2)))) θ :=
    htan.arctan.const_mul s
  have hsub : HasDerivAt (fun t ↦ (s * Real.arctan (s * Real.tan t) - t) / a ^ 2)
      ((s * (1 / (1 + (s * Real.tan θ) ^ 2) * (s * (1 / Real.cos θ ^ 2))) - 1) / a ^ 2) θ :=
    (harctan.sub (hasDerivAt_id θ)).div_const (a ^ 2)
  refine hsub.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  have hden1 : 1 + (s * (Real.sin θ / Real.cos θ)) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + a ^ 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
  field_simp
  rw [hs_sq, Real.cos_sq']
  ring

/-- Total probability normalization `∫ x in 0..b, nullSingularValueDensity β x = 1` on `[0, b]`
for every aspect ratio `β ∈ (0, 1)` (Remark 2, Equation `eq:fdist`, line 327). -/
theorem nullSingularValueDensity_integral_eq_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ x in (0 : ℝ)..(nullUpperSupport β), nullSingularValueDensity β x = 1 := by
  set a := nullUpperSupport β
  have ha_pos : 0 < a := nullUpperSupport_pos hβ0 hβ1
  have hsub : 0 < 1 - β := sub_pos.mpr hβ1
  have hcont_dens : Continuous (nullSingularValueDensity β) := by
    rw [nullSingularValueDensity_def]
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity
  have hsubst : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      nullSingularValueDensity β (a * Real.sin θ) * (a * Real.cos θ)) =
      ∫ x in (0 : ℝ)..a, nullSingularValueDensity β x := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := fun θ ↦ a * Real.sin θ) (f' := fun θ ↦ a * Real.cos θ)
      (g := nullSingularValueDensity β) (a := 0) (b := Real.pi / 2)
      (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul a)
      (by fun_prop) hcont_dens
    simpa [Function.comp_def, Real.sin_zero, Real.sin_pi_div_two] using hcomp
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      nullSingularValueDensity β (a * Real.sin θ) * (a * Real.cos θ)) =
      (4 / (Real.pi * (1 - β))) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 / (1 + a ^ 2 * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    exact integrand_eq_cos_sq_div hβ0 hβ1 hθ.1 hθ.2
  set s := Real.sqrt (1 + a ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set F : ℝ → ℝ := fun θ ↦ (s * Real.arctan (s * Real.tan θ) - θ) / a ^ 2
  have hcont_f : Continuous (fun θ ↦ Real.cos θ ^ 2 / (1 + a ^ 2 * Real.sin θ ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ by positivity
  have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont0 : ContinuousAt F 0 := by
      have hcos0 : Real.cos 0 ≠ 0 := by simp
      exact (hasDerivAt_antideriv ha_pos.ne' hcos0).continuousAt
    have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := hcont0.continuousWithinAt
    simpa [F] using hlim0
  have hFpi : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 (((s - 1) / a ^ 2) * (Real.pi / 2))) := by
    have htan : Tendsto (fun θ ↦ s * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      Filter.Tendsto.const_mul_atTop hs_pos Real.tendsto_tan_pi_div_two
    have harctan : Tendsto (fun θ ↦ Real.arctan (s * Real.tan θ))
        (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan
    have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      continuousWithinAt_id
    have hcomb := ((harctan.const_mul s).sub hid).div_const (a ^ 2)
    have heq_lim : (s * (Real.pi / 2) - Real.pi / 2) / a ^ 2 =
        ((s - 1) / a ^ 2) * (Real.pi / 2) := by ring
    rwa [heq_lim] at hcomb
  have hint_eval : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 / (1 + a ^ 2 * Real.sin θ ^ 2) =
      ((s - 1) / a ^ 2) * (Real.pi / 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by positivity : (0 : ℝ) < Real.pi / 2)
      (fun θ hθ ↦ hasDerivAt_antideriv ha_pos.ne'
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne')
      (hcont_f.intervalIntegrable 0 (Real.pi / 2)) hF0 hFpi
    simpa only [sub_zero] using hftc
  have hs_val : s = (1 + β) / (1 - β) := by
    have h1a : 1 + a ^ 2 = ((1 + β) / (1 - β)) ^ 2 := by
      have ha : a = 2 * Real.sqrt β / (1 - β) := nullUpperSupport_apply β
      rw [ha]
      have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
      field_simp
      rw [hsqβ]
      ring
    rw [show s = Real.sqrt (1 + a ^ 2) from rfl, h1a, Real.sqrt_sq (by positivity)]
  rw [← hsubst, hcongr, hint_eval, hs_val]
  have ha : a = 2 * Real.sqrt β / (1 - β) := nullUpperSupport_apply β
  rw [ha]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
  field_simp
  rw [hsqβ]
  ring

end NullSpectralDensity

end Papers.arxiv_2609_22143
