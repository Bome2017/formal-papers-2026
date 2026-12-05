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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Finite Section Approximations and Whitened Dictionaries

This module formalizes Sections 2.1–2.3 of Afjal Chowdhury, James Chen, and Alan Edelman,
*Using Composition Operators to Linearize LLM Semantic Transformations* (`arXiv:2609.22143v1`),
under standard Lean axioms.

## Source Correspondence

* **Features as observables** (Section 2.1, ): finite dictionaries
  $\Phi = \{\phi_i\}_{i \in n}$ in a real Hilbert space $\mathcal{F}(\mathcal{X})$, their Gram
  matrix `gramMatrix` ($G_\Phi$), and positive definiteness iff linear independence.
* **Analysis, synthesis, and orthogonal projection** (Section 2.2, , ):
  the analysis operator `analysisOp` ($\mathcal{P}_\Phi$), its adjoint `synthesisOp`
  ($\mathcal{P}_\Phi^*$), the identity $\mathcal{P}_\Phi \mathcal{P}_\Phi^* = G_\Phi$, the
  orthonormal projection identities $\mathcal{P}_\Phi \mathcal{P}_\Phi^* = I_n$ and
  $\mathcal{P}_\Phi^* \mathcal{P}_\Phi = \Pi_{V_\Phi}$, and the general non-orthonormal
  projection formula $\mathcal{P}_\Phi^* G_\Phi^{-1} \mathcal{P}_\Phi = \Pi_{V_\Phi}$.
* **Finite section matrices** (Section 2.2, , and Section 3.2): the Galerkin /
  Petrov–Galerkin finite section matrix `finiteSectionMatrix` ($\mathcal{P}_\Phi \mathcal{C}
  \mathcal{P}_\Psi^*$) and the general coefficient matrix `generalFiniteSectionMatrix`
  ($G_\Phi^{-1} \mathcal{P}_\Phi \mathcal{C} \mathcal{P}_\Psi^*$).
* **Whitened dictionaries and Representational Similarity Analysis** (Section 2.3,
  , ): the whitened dictionary `whitenedDictionary`
  ($\tilde{\Phi} = G_\Phi^{-1/2} \Phi$), its orthonormality and span preservation, the analysis
  operator identity $\mathcal{P}_{\tilde{\Phi}} = G_\Phi^{-1/2} \mathcal{P}_\Phi$, the cross-Gram
  matrix `crossGram` ($\Sigma_{xy}$), the whitened cross-covariance identity
  $K = G_\Phi^{-1/2} \Sigma_{xy} G_\Psi^{-1/2}$, and the $[0, 1]$ singular value bounds for
  Canonical Correlation Analysis (CCA).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2609_22143

/-! ### Gram Matrices of Finite Dictionaries -/

section GramMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : Type*}

/-- The Gram matrix `(G_Φ)_{ij} = ⟪φ i, φ j⟫_ℝ` of a dictionary `φ : n → H`. -/
noncomputable def gramMatrix (φ : n → H) : Matrix n n ℝ :=
  Matrix.gram ℝ φ

/-- Definitional unfolding of `gramMatrix` in terms of `Matrix.gram`. -/
theorem gramMatrix_def (φ : n → H) : gramMatrix φ = Matrix.gram ℝ φ := by
  unfold gramMatrix
  rfl

/-- Entrywise formula for `gramMatrix`. -/
@[simp]
theorem gramMatrix_apply (φ : n → H) (i j : n) :
    (gramMatrix φ) i j = ⟪φ i, φ j⟫_ℝ := by
  rw [gramMatrix_def, Matrix.gram_apply]

/-- The Gram matrix of a real dictionary is Hermitian (symmetric). -/
theorem isHermitian_gramMatrix (φ : n → H) : (gramMatrix φ).IsHermitian := by
  rw [gramMatrix_def]
  exact Matrix.isHermitian_gram ℝ φ

/-- The Gram matrix of a real dictionary equals its transpose. -/
theorem transpose_gramMatrix (φ : n → H) : (gramMatrix φ)ᵀ = gramMatrix φ := by
  ext i j
  exact real_inner_comm (φ i) (φ j)

/-- The Gram matrix of a finite dictionary is positive semidefinite. -/
theorem posSemidef_gramMatrix [Finite n] (φ : n → H) : (gramMatrix φ).PosSemidef := by
  rw [gramMatrix_def]
  exact Matrix.posSemidef_gram ℝ φ

/-- The Gram matrix of a finite dictionary is positive definite if and only if the dictionary is
linearly independent over `ℝ`. -/
theorem gramMatrix_posDef_iff_linearIndependent [Finite n] (φ : n → H) :
    (gramMatrix φ).PosDef ↔ LinearIndependent ℝ φ := by
  rw [gramMatrix_def]
  exact Matrix.posDef_gram_iff_linearIndependent

/-- The Gram matrix of a dictionary equals the identity matrix if and only if the dictionary is
orthonormal. -/
theorem gramMatrix_eq_one_iff_orthonormal [DecidableEq n] (φ : n → H) :
    gramMatrix φ = 1 ↔ Orthonormal ℝ φ := by
  rw [gramMatrix_def]
  exact Matrix.gram_eq_one_iff_orthonormal

end GramMatrix

/-! ### Analysis and Synthesis Operators -/

section AnalysisSynthesis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n : Type*} [Fintype n]

/-- The analysis operator `𝒫_Φ : H →L[ℝ] EuclideanSpace ℝ n` of a finite dictionary `φ : n → H`,
sending `f` to the coordinate vector `(⟪φ i, f⟫_ℝ)_{i ∈ n}` (Section 2.2, line 175). -/
noncomputable def analysisOp (φ : n → H) : H →L[ℝ] EuclideanSpace ℝ n := by
  classical
  exact ∑ i : n, InnerProductSpace.rankOne ℝ (EuclideanSpace.single i 1) (φ i)

/-- Definitional expansion of `analysisOp` as a sum of rank-one operators. -/
theorem analysisOp_def [DecidableEq n] (φ : n → H) :
    analysisOp φ = ∑ i : n, InnerProductSpace.rankOne ℝ (EuclideanSpace.single i 1) (φ i) := by
  unfold analysisOp
  congr!

/-- Coordinate evaluation of the analysis operator: `(analysisOp φ f) i = ⟪φ i, f⟫_ℝ`. -/
@[simp]
theorem analysisOp_apply (φ : n → H) (f : H) (i : n) :
    (analysisOp φ f) i = ⟪φ i, f⟫_ℝ := by
  classical
  simp only [analysisOp_def, sum_apply, InnerProductSpace.rankOne_apply]
  change (∑ j : n, ⟪φ j, f⟫_ℝ • EuclideanSpace.single j (1 : ℝ)).ofLp i = ⟪φ i, f⟫_ℝ
  rw [WithLp.ofLp_sum]
  simp [Pi.single_apply]

/-- The synthesis operator `𝒫_Φ^* : EuclideanSpace ℝ n →L[ℝ] H` of a finite dictionary `φ : n → H`,
sending a coefficient vector `c` to `∑ i, c i • φ i` (Section 2.2, line 175). -/
noncomputable def synthesisOp (φ : n → H) : EuclideanSpace ℝ n →L[ℝ] H := by
  classical
  exact ∑ i : n, InnerProductSpace.rankOne ℝ (φ i) (EuclideanSpace.single i 1)

/-- Definitional expansion of `synthesisOp` as a sum of rank-one operators. -/
theorem synthesisOp_def [DecidableEq n] (φ : n → H) :
    synthesisOp φ = ∑ i : n, InnerProductSpace.rankOne ℝ (φ i) (EuclideanSpace.single i 1) := by
  unfold synthesisOp
  congr!

/-- Evaluation of the synthesis operator: `synthesisOp φ c = ∑ i, c i • φ i`. -/
@[simp]
theorem synthesisOp_apply (φ : n → H) (c : EuclideanSpace ℝ n) :
    synthesisOp φ c = ∑ i : n, c i • φ i := by
  classical
  simp [synthesisOp_def, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]

/-- The Hilbert-space adjoint of the analysis operator is the synthesis operator. -/
@[simp]
theorem adjoint_analysisOp_eq_synthesisOp [CompleteSpace H] (φ : n → H) :
    (analysisOp φ).adjoint = synthesisOp φ := by
  classical
  simp [analysisOp_def, synthesisOp_def, map_sum, InnerProductSpace.adjoint_rankOne]

/-- The Hilbert-space adjoint of the synthesis operator is the analysis operator. -/
@[simp]
theorem adjoint_synthesisOp_eq_analysisOp [CompleteSpace H] (φ : n → H) :
    (synthesisOp φ).adjoint = analysisOp φ := by
  rw [← adjoint_analysisOp_eq_synthesisOp, ContinuousLinearMap.adjoint_adjoint]

/-- Composing the analysis operator after the synthesis operator yields the Gram matrix operator
`𝒫_Φ 𝒫_Φ^* = G_Φ` on `EuclideanSpace ℝ n`. -/
theorem analysisOp_comp_synthesisOp [DecidableEq n] (φ : n → H) :
    (analysisOp φ).toLinearMap ∘ₗ (synthesisOp φ).toLinearMap =
      (gramMatrix φ).toEuclideanLin := by
  ext c i
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
    analysisOp_apply, synthesisOp_apply, inner_sum, inner_smul_right,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gramMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For an orthonormal dictionary `φ`, `𝒫_Φ 𝒫_Φ^* = I_n` (Equation `proj`, first identity). -/
theorem analysisOp_comp_synthesisOp_of_orthonormal {φ : n → H}
    (hφ : Orthonormal ℝ φ) :
    (analysisOp φ).comp (synthesisOp φ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  classical
  ext c i
  have hlin : (analysisOp φ).toLinearMap ((synthesisOp φ).toLinearMap c) =
      (gramMatrix φ).toEuclideanLin c :=
    LinearMap.congr_fun (analysisOp_comp_synthesisOp φ) c
  have hgram : gramMatrix φ = 1 := (gramMatrix_eq_one_iff_orthonormal φ).mpr hφ
  simpa [hgram] using congr_arg (fun v : EuclideanSpace ℝ n ↦ v i) hlin

/-- For an orthonormal dictionary `φ`, `𝒫_Φ^* 𝒫_Φ = Π_{V_Φ}` is the orthogonal projection onto
`V_Φ = span ℝ (Set.range φ)` (Equation `proj`, second identity). -/
theorem synthesisOp_comp_analysisOp_of_orthonormal {φ : n → H}
    (hφ : Orthonormal ℝ φ) :
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
    (synthesisOp φ).comp (analysisOp φ) = (Submodule.span ℝ (Set.range φ)).starProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  ext f
  simp only [ContinuousLinearMap.comp_apply, synthesisOp_apply, analysisOp_apply]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [inner_sub_left, sum_inner]
      simp only [inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_eq_single j]
      · simp [hφ.1 j, real_inner_comm]
      · intro i _ hij
        simp [hφ.2 hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- For a linearly independent dictionary `φ`, `𝒫_Φ^* G_Φ^{-1} 𝒫_Φ = Π_{V_Φ}` is the orthogonal
projection onto `V_Φ = span ℝ (Set.range φ)` (Section 2.2, line 175). -/
theorem synthesisOp_comp_inv_gram_comp_analysisOp [DecidableEq n] {φ : n → H}
    (hφ : LinearIndependent ℝ φ) :
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
    (synthesisOp φ).comp
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (gramMatrix φ)⁻¹).comp (analysisOp φ)) =
      (Submodule.span ℝ (Set.range φ)).starProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have hpos : (gramMatrix φ).PosDef := (gramMatrix_posDef_iff_linearIndependent φ).mpr hφ
  have hmul : gramMatrix φ * (gramMatrix φ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit
  ext f
  simp only [ContinuousLinearMap.comp_apply]
  set c : EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (gramMatrix φ)⁻¹ (analysisOp φ f)
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [synthesisOp_apply]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [inner_sub_left, synthesisOp_apply, sum_inner]
      simp only [inner_smul_left, RCLike.conj_to_real]
      have hcoord : ∑ i : n, c i * ⟪φ i, φ j⟫_ℝ =
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (gramMatrix φ * (gramMatrix φ)⁻¹)
            (analysisOp φ f)) j := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          Matrix.toEuclideanCLM_apply_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gramMatrix_apply, real_inner_comm (φ i) (φ j), mul_comm]
      rw [hcoord, hmul, map_one]
      simp [analysisOp_apply, real_inner_comm]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- For an orthonormal dictionary `φ`, the synthesis operator is an isometric embedding of
`EuclideanSpace ℝ n` into `H`. -/
theorem norm_synthesisOp_of_orthonormal {φ : n → H} (hφ : Orthonormal ℝ φ)
    (c : EuclideanSpace ℝ n) :
    ‖synthesisOp φ c‖ = ‖c‖ := by
  have hsq : ‖synthesisOp φ c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hadj : ⟪synthesisOp φ c, synthesisOp φ c⟫_ℝ =
        ⟪c, (analysisOp φ) (synthesisOp φ c)⟫_ℝ := by
      simp only [synthesisOp_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, analysisOp_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcomp := DFunLike.congr_fun (analysisOp_comp_synthesisOp_of_orthonormal hφ) c
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hadj, hcomp]
  nlinarith [norm_nonneg (synthesisOp φ c), norm_nonneg c]

end AnalysisSynthesis

/-! ### Finite Section Matrices -/

section FiniteSectionMatrices

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable {N M : Type*}

/-- The Petrov–Galerkin finite section matrix `K_{ij} = ⟪φ i, C (ψ j)⟫_ℝ` of an operator
`C : H₂ → H₁` with respect to dictionaries `φ : N → H₁` and `ψ : M → H₂` (Equation `fs`). -/
noncomputable def finiteSectionMatrix (φ : N → H₁) (ψ : M → H₂) (C : H₂ → H₁) : Matrix N M ℝ :=
  Matrix.of fun i j ↦ ⟪φ i, C (ψ j)⟫_ℝ

/-- Definitional unfolding of `finiteSectionMatrix`. -/
theorem finiteSectionMatrix_def (φ : N → H₁) (ψ : M → H₂) (C : H₂ → H₁) :
    finiteSectionMatrix φ ψ C = Matrix.of fun i j ↦ ⟪φ i, C (ψ j)⟫_ℝ := by
  unfold finiteSectionMatrix
  rfl

/-- Entrywise formula for `finiteSectionMatrix`. -/
@[simp]
theorem finiteSectionMatrix_apply (φ : N → H₁) (ψ : M → H₂) (C : H₂ → H₁) (i : N) (j : M) :
    (finiteSectionMatrix φ ψ C) i j = ⟪φ i, C (ψ j)⟫_ℝ := by
  rw [finiteSectionMatrix_def, Matrix.of_apply]

/-- The Euclidean linear map of `finiteSectionMatrix φ ψ C` factors as
`𝒫_Φ ∘ C ∘ 𝒫_Ψ^*` when `C : H₂ →L[ℝ] H₁` is a continuous linear operator. -/
theorem toEuclideanLin_finiteSectionMatrix [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [Fintype N] [Fintype M] [DecidableEq M]
    (φ : N → H₁) (ψ : M → H₂) (C : H₂ →L[ℝ] H₁) :
    (finiteSectionMatrix φ ψ C).toEuclideanLin =
      (analysisOp φ).toLinearMap ∘ₗ C.toLinearMap ∘ₗ (synthesisOp ψ).toLinearMap := by
  ext c i
  have hlhs : ((finiteSectionMatrix φ ψ C).toEuclideanLin c) i =
      ∑ j : M, ⟪φ i, C (ψ j)⟫_ℝ * c j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hrhs : (((analysisOp φ).toLinearMap ∘ₗ C.toLinearMap ∘ₗ (synthesisOp ψ).toLinearMap) c) i =
      ∑ j : M, c j * ⟪φ i, C (ψ j)⟫_ℝ := by
    simp [analysisOp_apply, synthesisOp_apply, map_sum, map_smul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The general finite section coefficient matrix `G_Φ^{-1} 𝒫_Φ 𝒞 𝒫_Ψ^*` for a non-orthonormal
target dictionary `φ : N → H₁` (Section 2.2, line 175; Section 3.2, line 256). -/
noncomputable def generalFiniteSectionMatrix [Fintype N] [DecidableEq N]
    (φ : N → H₁) (ψ : M → H₂) (C : H₂ → H₁) : Matrix N M ℝ :=
  (gramMatrix φ)⁻¹ * finiteSectionMatrix φ ψ C

/-- Definitional unfolding of `generalFiniteSectionMatrix`. -/
theorem generalFiniteSectionMatrix_def [Fintype N] [DecidableEq N]
    (φ : N → H₁) (ψ : M → H₂) (C : H₂ → H₁) :
    generalFiniteSectionMatrix φ ψ C = (gramMatrix φ)⁻¹ * finiteSectionMatrix φ ψ C := by
  unfold generalFiniteSectionMatrix
  rfl

/-- When `φ` is orthonormal, `generalFiniteSectionMatrix` reduces to `finiteSectionMatrix`. -/
theorem generalFiniteSectionMatrix_eq_of_orthonormal [Fintype N] [DecidableEq N]
    {φ : N → H₁} (hφ : Orthonormal ℝ φ) (ψ : M → H₂) (C : H₂ → H₁) :
    generalFiniteSectionMatrix φ ψ C = finiteSectionMatrix φ ψ C := by
  rw [generalFiniteSectionMatrix_def, (gramMatrix_eq_one_iff_orthonormal φ).mpr hφ,
    inv_one, Matrix.one_mul]

/-- The Euclidean linear map of `generalFiniteSectionMatrix φ ψ C` factors as
`G_Φ^{-1} ∘ 𝒫_Φ ∘ C ∘ 𝒫_Ψ^*` when `C : H₂ →L[ℝ] H₁` is a continuous linear operator. -/
theorem toEuclideanLin_generalFiniteSectionMatrix [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (φ : N → H₁) (ψ : M → H₂) (C : H₂ →L[ℝ] H₁) :
    (generalFiniteSectionMatrix φ ψ C).toEuclideanLin =
      ((gramMatrix φ)⁻¹).toEuclideanLin ∘ₗ (analysisOp φ).toLinearMap ∘ₗ
        C.toLinearMap ∘ₗ (synthesisOp ψ).toLinearMap := by
  rw [generalFiniteSectionMatrix_def, ← toEuclideanLin_finiteSectionMatrix]
  ext c i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

end FiniteSectionMatrices

/-! ### Whitened Dictionaries and Representational Similarity Analysis -/

section WhiteningAndRSA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The whitened dictionary `Φ̃ = G_Φ^{-1/2} Φ` of a finite dictionary `φ : n → H`, defined
componentwise by `Φ̃_i = ∑ k, (G_Φ^{-1/2})_{ik} • φ_k` (Equation `proj-whitened`, line 196). -/
noncomputable def whitenedDictionary {n : Type*} [Fintype n] [DecidableEq n] (φ : n → H) :
    n → H :=
  fun i ↦ ∑ k : n, (CFC.sqrt (gramMatrix φ))⁻¹ i k • φ k

/-- Definitional unfolding of `whitenedDictionary`. -/
theorem whitenedDictionary_def {n : Type*} [Fintype n] [DecidableEq n] (φ : n → H) :
    whitenedDictionary φ = fun i ↦ ∑ k : n, (CFC.sqrt (gramMatrix φ))⁻¹ i k • φ k := by
  unfold whitenedDictionary
  rfl

/-- Evaluation of `whitenedDictionary` at index `i`. -/
@[simp]
theorem whitenedDictionary_apply {n : Type*} [Fintype n] [DecidableEq n] (φ : n → H) (i : n) :
    whitenedDictionary φ i = ∑ k : n, (CFC.sqrt (gramMatrix φ))⁻¹ i k • φ k := by
  rw [whitenedDictionary_def]

private theorem transpose_inv_cfc_sqrt_gramMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (φ : n → H) :
    ((CFC.sqrt (gramMatrix φ))⁻¹)ᵀ = (CFC.sqrt (gramMatrix φ))⁻¹ := by
  have hherm : (CFC.sqrt (gramMatrix φ)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (gramMatrix φ))).isHermitian
  have htr : (CFC.sqrt (gramMatrix φ))ᵀ = CFC.sqrt (gramMatrix φ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hherm.eq
  rw [Matrix.transpose_nonsing_inv, htr]

/-- The whitened dictionary of a linearly independent dictionary is orthonormal. -/
theorem orthonormal_whitenedDictionary {n : Type*} [Fintype n] [DecidableEq n] {φ : n → H}
    (hφ : LinearIndependent ℝ φ) :
    Orthonormal ℝ (whitenedDictionary φ) := by
  rw [← gramMatrix_eq_one_iff_orthonormal]
  set G := gramMatrix φ
  set S := CFC.sqrt G
  have hpos : G.PosDef := (gramMatrix_posDef_iff_linearIndependent φ).mpr hφ
  have hsq : S * S = G := CFC.sqrt_mul_sqrt_self G hpos.posSemidef.nonneg
  have hdet : S.det ≠ 0 := by
    intro h0
    have hG0 : G.det = 0 := by
      rw [← hsq, Matrix.det_mul, h0, mul_zero]
    exact hpos.det_pos.ne' hG0
  have htr : (S⁻¹)ᵀ = S⁻¹ := transpose_inv_cfc_sqrt_gramMatrix φ
  have hgram : gramMatrix (whitenedDictionary φ) = S⁻¹ * G * (S⁻¹)ᵀ := by
    ext i j
    have hlhs : gramMatrix (whitenedDictionary φ) i j =
        ∑ l : n, ∑ k : n, S⁻¹ j l * (S⁻¹ i k * G k l) := by
      simp [gramMatrix_apply, whitenedDictionary_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, Finset.mul_sum, G, S]
    have hrhs : (S⁻¹ * G * (S⁻¹)ᵀ) i j =
        ∑ l : n, ∑ k : n, S⁻¹ i k * G k l * (S⁻¹)ᵀ l j := by
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [hgram, htr, ← hsq, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hdet.isUnit]

/-- Whitening preserves the linear span of a linearly independent dictionary:
`span ℝ (Set.range (whitenedDictionary φ)) = span ℝ (Set.range φ)`. -/
theorem span_whitenedDictionary_eq {n : Type*} [Fintype n] [DecidableEq n] {φ : n → H}
    (hφ : LinearIndependent ℝ φ) :
    Submodule.span ℝ (Set.range (whitenedDictionary φ)) = Submodule.span ℝ (Set.range φ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [whitenedDictionary_apply]
    exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hpos : (gramMatrix φ).PosDef := (gramMatrix_posDef_iff_linearIndependent φ).mpr hφ
    have hsq : CFC.sqrt (gramMatrix φ) * CFC.sqrt (gramMatrix φ) = gramMatrix φ :=
      CFC.sqrt_mul_sqrt_self (gramMatrix φ) hpos.posSemidef.nonneg
    have hdet : (CFC.sqrt (gramMatrix φ)).det ≠ 0 := by
      intro h0
      have hG0 : (gramMatrix φ).det = 0 := by
        rw [← hsq, Matrix.det_mul, h0, mul_zero]
      exact hpos.det_pos.ne' hG0
    have hmul : CFC.sqrt (gramMatrix φ) * (CFC.sqrt (gramMatrix φ))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet.isUnit
    have hrec : ∑ i : n, CFC.sqrt (gramMatrix φ) j i • whitenedDictionary φ i = φ j := by
      simp only [whitenedDictionary_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinner : ∀ k : n,
          (∑ i : n, CFC.sqrt (gramMatrix φ) j i * (CFC.sqrt (gramMatrix φ))⁻¹ i k) • φ k =
            ((1 : Matrix n n ℝ) j k) • φ k := fun k ↦ by
        rw [← Matrix.mul_apply, hmul]
      simp_rw [← Finset.sum_smul]
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
      simp [Matrix.one_apply]
    rw [← hrec]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The analysis operator of the whitened dictionary satisfies
`𝒫_{Φ̃} = G_Φ^{-1/2} 𝒫_Φ` (Equation `proj-whitened`, second identity). -/
theorem analysisOp_whitenedDictionary {n : Type*} [Fintype n] [DecidableEq n]
    (φ : n → H) :
    analysisOp (whitenedDictionary φ) =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt (gramMatrix φ))⁻¹).comp
        (analysisOp φ) := by
  ext f i
  simp only [analysisOp_apply, whitenedDictionary_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply]

/-- The synthesis operator of the whitened dictionary satisfies
`𝒫_{Φ̃}^* = 𝒫_Φ^* G_Φ^{-1/2}`. -/
theorem synthesisOp_whitenedDictionary [CompleteSpace H] {n : Type*} [Fintype n] [DecidableEq n]
    (φ : n → H) :
    synthesisOp (whitenedDictionary φ) =
      (synthesisOp φ).comp
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt (gramMatrix φ))⁻¹) := by
  rw [← adjoint_analysisOp_eq_synthesisOp, analysisOp_whitenedDictionary,
    ContinuousLinearMap.adjoint_comp, adjoint_analysisOp_eq_synthesisOp,
    Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_inv_cfc_sqrt_gramMatrix]

/-- The cross-Gram (uncentered cross-covariance) matrix `(Σ_{xy})_{ij} = ⟪φ i, ψ j⟫_ℝ` of two
dictionaries `φ : N → H` and `ψ : M → H` in the same Hilbert space `H` (Section 2.3, line 203). -/
noncomputable def crossGram {N M : Type*} (φ : N → H) (ψ : M → H) : Matrix N M ℝ :=
  finiteSectionMatrix φ ψ id

/-- Definitional unfolding of `crossGram`. -/
theorem crossGram_def {N M : Type*} (φ : N → H) (ψ : M → H) :
    crossGram φ ψ = finiteSectionMatrix φ ψ id := by
  unfold crossGram
  rfl

/-- Entrywise formula for `crossGram`. -/
@[simp]
theorem crossGram_apply {N M : Type*} (φ : N → H) (ψ : M → H) (i : N) (j : M) :
    (crossGram φ ψ) i j = ⟪φ i, ψ j⟫_ℝ := by
  rw [crossGram_def, finiteSectionMatrix_apply, id_eq]

/-- The cross-Gram matrix of a dictionary with itself is its Gram matrix. -/
@[simp]
theorem crossGram_self {N : Type*} (φ : N → H) :
    crossGram φ φ = gramMatrix φ := by
  ext i j
  simp

/-- The Petrov–Galerkin finite section of the identity operator with respect to the whitened
dictionaries `Φ̃` and `Ψ̃` equals the whitened cross-covariance matrix
`K = G_Φ^{-1/2} Σ_{xy} G_Ψ^{-1/2}` (Section 2.3, Equations 201 and 212). -/
theorem rsa_cca_section_eq_whitened_cross_covariance {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (φ : N → H) (ψ : M → H) :
    finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) id =
      (CFC.sqrt (gramMatrix φ))⁻¹ * crossGram φ ψ * (CFC.sqrt (gramMatrix ψ))⁻¹ := by
  set A := (CFC.sqrt (gramMatrix φ))⁻¹
  set B := (CFC.sqrt (gramMatrix ψ))⁻¹
  have hBtr : Bᵀ = B := transpose_inv_cfc_sqrt_gramMatrix ψ
  ext i j
  have hlhs : finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) id i j =
      ∑ l : M, ∑ k : N, B j l * (A i k * crossGram φ ψ k l) := by
    simp [finiteSectionMatrix_apply, whitenedDictionary_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Finset.mul_sum, A, B]
  have hrhs : (A * crossGram φ ψ * B) i j =
      ∑ l : M, ∑ k : N, A i k * crossGram φ ψ k l * B l j := by
    simp [Matrix.mul_apply, Finset.sum_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hBij : B j l = B l j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hBtr l) j
  rw [hBij]
  ring

/-- For linearly independent dictionaries `φ` and `ψ`, every singular value of the whitened
cross-covariance finite section `K = 𝒫_{Φ̃} id 𝒫_{Ψ̃}^*` lies in `[0, 1]` (corresponding to the
canonical correlation coefficients `1 ≥ ρ_1 ≥ … ≥ ρ_N ≥ 0` of Section 2.3). -/
theorem singularValues_rsa_cca_section_mem_Icc {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {φ : N → H} {ψ : M → H} (hφ : LinearIndependent ℝ φ) (hψ : LinearIndependent ℝ ψ)
    (i : ℕ) :
    let K := finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ) id
    0 ≤ K.toEuclideanLin.singularValues i ∧ K.toEuclideanLin.singularValues i ≤ 1 := by
  intro K
  refine ⟨LinearMap.singularValues_nonneg K.toEuclideanLin i, ?_⟩
  have hφ_on : Orthonormal ℝ (whitenedDictionary φ) := orthonormal_whitenedDictionary hφ
  have hψ_on : Orthonormal ℝ (whitenedDictionary ψ) := orthonormal_whitenedDictionary hψ
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (whitenedDictionary φ))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) i
  rw [one_mul]
  have hK : K.toEuclideanLin x =
      analysisOp (whitenedDictionary φ) (synthesisOp (whitenedDictionary ψ) x) := by
    have hlin := LinearMap.congr_fun
      (toEuclideanLin_finiteSectionMatrix (whitenedDictionary φ) (whitenedDictionary ψ)
        (ContinuousLinearMap.id ℝ H)) x
    simpa [K] using hlin
  rw [hK]
  have hproj := DFunLike.congr_fun
    (synthesisOp_comp_analysisOp_of_orthonormal hφ_on) (synthesisOp (whitenedDictionary ψ) x)
  simp only [ContinuousLinearMap.comp_apply] at hproj
  have hstep1 : ‖analysisOp (whitenedDictionary φ) (synthesisOp (whitenedDictionary ψ) x)‖ =
      ‖(Submodule.span ℝ (Set.range (whitenedDictionary φ))).starProjection
        (synthesisOp (whitenedDictionary ψ) x)‖ := by
    rw [← norm_synthesisOp_of_orthonormal hφ_on, hproj]
  rw [hstep1]
  exact (Submodule.norm_starProjection_apply_le _ _).trans_eq
    (norm_synthesisOp_of_orthonormal hψ_on x)

end WhiteningAndRSA

end Papers.arxiv_2609_22143
