module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Forouhesh, "Contextual Deconvolution for Variance-Stable Demand Sensing:
Kernel-Modulated Operators in Promotional Retail", arXiv:2607.25664 (v1, 2026),
https://arxiv.org/abs/2607.25664v1. Original paper copyright (c) 2026 Mohammad Forouhesh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Convexity, Schur-Complement Positivity, and Smoothness of Contextual Deconvolution

Formalization of the convexity, Schur-complement positive semidefiniteness, and Hessian spectral
smoothness bounds for the contextual deconvolution objective over `EuclideanSpace ℝ (Fin T)`.

## Main declarations

- **Objectives and block Hessian**:
  `Papers.arxiv_2607_25664.cdSmoothPart`, `Papers.arxiv_2607_25664.cdSmoothPart_def`,
  `Papers.arxiv_2607_25664.cdObjective`, `Papers.arxiv_2607_25664.cdObjective_def`,
  `Papers.arxiv_2607_25664.cdHessian`, `Papers.arxiv_2607_25664.cdHessian_def`,
  `Papers.arxiv_2607_25664.cdHessian_isHermitian`,
  `Papers.arxiv_2607_25664.cdHessian_toBlocks₁₁`,
  `Papers.arxiv_2607_25664.cdHessian_toBlocks₁₂`,
  `Papers.arxiv_2607_25664.cdHessian_toBlocks₂₁`,
  `Papers.arxiv_2607_25664.cdHessian_toBlocks₂₂`.
- **Convexity and Schur-complement positivity**:
  `Papers.arxiv_2607_25664.convexOn_cdSmoothPart`,
  `Papers.arxiv_2607_25664.convexOn_cdObjective`,
  `Papers.arxiv_2607_25664.posDef_smoothPrior`,
  `Papers.arxiv_2607_25664.posSemidef_cdHessian`,
  `Papers.arxiv_2607_25664.posSemidef_schurComplement`,
  `Papers.arxiv_2607_25664.schurComplement_eq_transpose_mul_one_sub_inv_mul`.
- **Smoothness and spectral-norm bounds**:
  `Papers.arxiv_2607_25664.l2_opNorm_le_of_posSemidef_quad_le`,
  `Papers.arxiv_2607_25664.l2_opNorm_cdHessian_le`,
  `Papers.arxiv_2607_25664.cdSmoothPart_quadratic_expansion`.

## Source correspondence

Read against `arXiv:2607.25664v1`:
- `sections/method.tex`, Equation `\eqref{eq:convex_decomp}`:
  `Papers.arxiv_2607_25664.cdSmoothPart`, `Papers.arxiv_2607_25664.cdObjective`.
- `sections/appendix.tex`, Appendix `\ref{app:convexity}` (Proposition and Schur-complement proof):
  `Papers.arxiv_2607_25664.cdHessian`, `Papers.arxiv_2607_25664.cdHessian_isHermitian`,
  `Papers.arxiv_2607_25664.convexOn_cdSmoothPart`,
  `Papers.arxiv_2607_25664.convexOn_cdObjective`,
  `Papers.arxiv_2607_25664.posDef_smoothPrior`,
  `Papers.arxiv_2607_25664.posSemidef_cdHessian`,
  `Papers.arxiv_2607_25664.posSemidef_schurComplement`,
  `Papers.arxiv_2607_25664.schurComplement_eq_transpose_mul_one_sub_inv_mul`.
- `sections/appendix.tex`, Appendix `\ref{app:complexity}` and Appendix `\ref{app:convergence}`:
  `Papers.arxiv_2607_25664.l2_opNorm_le_of_posSemidef_quad_le`,
  `Papers.arxiv_2607_25664.l2_opNorm_cdHessian_le`,
  `Papers.arxiv_2607_25664.cdSmoothPart_quadratic_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25664

open Matrix
open scoped RealInnerProductSpace

/-! ### Decomposition objectives and block Hessian -/

/-- Smooth quadratic part of the contextual deconvolution objective: data fidelity
`‖b - (xBase + A xSpec)‖₂²` plus temporal smoothness penalty `lamSmooth * ‖L xBase‖₂²`. -/
noncomputable def cdSmoothPart {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ)
    (xBase xSpec : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ‖b - (xBase + A.toEuclideanLin xSpec)‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin xBase‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_25664.cdSmoothPart`. -/
theorem cdSmoothPart_def {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ)
    (xBase xSpec : EuclideanSpace ℝ (Fin T)) :
    cdSmoothPart b A L lamSmooth xBase xSpec =
      ‖b - (xBase + A.toEuclideanLin xSpec)‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin xBase‖ ^ 2 :=
  rfl

/-- Full regularized contextual deconvolution objective combining `cdSmoothPart` with the
`ℓ₁` sparsity penalty `lamSparse * ∑ i, |xSpec i|`. -/
noncomputable def cdObjective {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth lamSparse : ℝ) (xBase xSpec : EuclideanSpace ℝ (Fin T)) : ℝ :=
  cdSmoothPart b A L lamSmooth xBase xSpec + lamSparse * ∑ i : Fin T, |xSpec i|

/-- Definitional unfolding of `Papers.arxiv_2607_25664.cdObjective`. -/
theorem cdObjective_def {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth lamSparse : ℝ) (xBase xSpec : EuclideanSpace ℝ (Fin T)) :
    cdObjective b A L lamSmooth lamSparse xBase xSpec =
      cdSmoothPart b A L lamSmooth xBase xSpec + lamSparse * ∑ i : Fin T, |xSpec i| :=
  rfl

/-- Half-Hessian block matrix `H = [I + lamSmooth • Lᵀ L, A; Aᵀ, Aᵀ A]` of `cdSmoothPart` with
respect to `(xBase, xSpec)`. -/
def cdHessian {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth : ℝ) : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ :=
  Matrix.fromBlocks (1 + lamSmooth • (Lᵀ * L)) A Aᵀ (Aᵀ * A)

/-- Definitional unfolding of `Papers.arxiv_2607_25664.cdHessian`. -/
theorem cdHessian_def {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    (lamSmooth : ℝ) :
    cdHessian A L lamSmooth = Matrix.fromBlocks (1 + lamSmooth • (Lᵀ * L)) A Aᵀ (Aᵀ * A) :=
  rfl

/-- The block Hessian `cdHessian A L lamSmooth` is Hermitian (symmetric). -/
theorem cdHessian_isHermitian {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    (cdHessian A L lamSmooth).IsHermitian := by
  rw [cdHessian_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose]
  simp [Matrix.transpose_mul]

/-- Top-left block of `cdHessian A L lamSmooth`. -/
@[simp, grind =]
theorem cdHessian_toBlocks₁₁ {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    (cdHessian A L lamSmooth).toBlocks₁₁ = 1 + lamSmooth • (Lᵀ * L) := by
  rw [cdHessian_def, Matrix.toBlocks_fromBlocks₁₁]

/-- Top-right block of `cdHessian A L lamSmooth`. -/
@[simp, grind =]
theorem cdHessian_toBlocks₁₂ {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    (cdHessian A L lamSmooth).toBlocks₁₂ = A := by
  rw [cdHessian_def, Matrix.toBlocks_fromBlocks₁₂]

/-- Bottom-left block of `cdHessian A L lamSmooth`. -/
@[simp, grind =]
theorem cdHessian_toBlocks₂₁ {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    (cdHessian A L lamSmooth).toBlocks₂₁ = Aᵀ := by
  rw [cdHessian_def, Matrix.toBlocks_fromBlocks₂₁]

/-- Bottom-right block of `cdHessian A L lamSmooth`. -/
@[simp, grind =]
theorem cdHessian_toBlocks₂₂ {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    (cdHessian A L lamSmooth).toBlocks₂₂ = Aᵀ * A := by
  rw [cdHessian_def, Matrix.toBlocks_fromBlocks₂₂]

/-! ### Convexity and Schur-complement positive semidefiniteness -/

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint convexity of the smooth part `cdSmoothPart` in `(xBase, xSpec)` whenever
`0 ≤ lamSmooth`. -/
theorem convexOn_cdSmoothPart {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        cdSmoothPart b A L lamSmooth p.1 p.2) := by
  simp_rw [cdSmoothPart_def]
  let E := EuclideanSpace ℝ (Fin T)
  let F := EuclideanSpace ℝ (Fin m)
  have hSqE : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hTrans : ConvexOn ℝ Set.univ (fun z : E ↦ ‖b - z‖ ^ 2) := by
    have h := hSqE.translate_right (-b)
    have hpre : ((fun z : E ↦ -b + z) ⁻¹' Set.univ) = Set.univ := rfl
    rw [hpre] at h
    exact h.congr fun z _ ↦ by
      dsimp only [Function.comp_apply]
      rw [neg_add_eq_sub, norm_sub_rev]
  let phi : E × E →ₗ[ℝ] E := LinearMap.fst ℝ E E + A.toEuclideanLin.comp (LinearMap.snd ℝ E E)
  have hFid : ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖b - (p.1 + A.toEuclideanLin p.2)‖ ^ 2) := by
    change ConvexOn ℝ Set.univ ((fun z : E ↦ ‖b - z‖ ^ 2) ∘ phi)
    exact hTrans.comp_linearMap phi
  have hSqF : ConvexOn ℝ Set.univ (fun w : F ↦ ‖w‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  let psi : E × E →ₗ[ℝ] F := L.toEuclideanLin.comp (LinearMap.fst ℝ E E)
  have hReg : ConvexOn ℝ Set.univ (fun p : E × E ↦ lamSmooth * ‖L.toEuclideanLin p.1‖ ^ 2) := by
    have hComp : ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖L.toEuclideanLin p.1‖ ^ 2) := by
      change ConvexOn ℝ Set.univ ((fun w : F ↦ ‖w‖ ^ 2) ∘ psi)
      exact hSqF.comp_linearMap psi
    simpa only [smul_eq_mul] using hComp.smul hSmooth
  exact hFid.add hReg

/-- Joint convexity of the full contextual deconvolution objective `cdObjective` in
`(xBase, xSpec)` whenever `0 ≤ lamSmooth` and `0 ≤ lamSparse`. -/
theorem convexOn_cdObjective {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth lamSparse : ℝ} (hSmooth : 0 ≤ lamSmooth) (hSparse : 0 ≤ lamSparse) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) ↦
        cdObjective b A L lamSmooth lamSparse p.1 p.2) := by
  simp_rw [cdObjective_def]
  let E := EuclideanSpace ℝ (Fin T)
  let coord : Fin T → (E × E →ₗ[ℝ] ℝ) := fun i ↦
    (LinearMap.proj i).comp
      ((WithLp.linearEquiv 2 ℝ (Fin T → ℝ)).toLinearMap.comp (LinearMap.snd ℝ E E))
  have hAbs : ∀ i : Fin T, ConvexOn ℝ Set.univ (fun p : E × E ↦ |p.2 i|) := fun i ↦ by
    have h := (convexOn_univ_norm (E := ℝ)).comp_linearMap (coord i)
    exact h.congr fun p _ ↦ by
      dsimp only [Function.comp_apply, coord]
      exact Real.norm_eq_abs (p.2 i)
  have hL1 : ConvexOn ℝ Set.univ (fun p : E × E ↦ ∑ i : Fin T, |p.2 i|) :=
    convexOn_finset_sum Finset.univ (fun i (p : E × E) ↦ |p.2 i|) fun i _ ↦ hAbs i
  have hScaled : ConvexOn ℝ Set.univ (fun p : E × E ↦ lamSparse * ∑ i : Fin T, |p.2 i|) := by
    simpa only [smul_eq_mul] using hL1.smul hSparse
  exact (convexOn_cdSmoothPart b A L hSmooth).add hScaled

/-- Positive definiteness of the upper-left Hessian block `1 + lamSmooth • (Lᵀ * L)` for
`0 ≤ lamSmooth`. -/
theorem posDef_smoothPrior {T m : ℕ} (L : Matrix (Fin m) (Fin T) ℝ)
    {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (1 + lamSmooth • (Lᵀ * L) : Matrix (Fin T) (Fin T) ℝ).PosDef := by
  have hLL : (Lᵀ * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hScaled : (lamSmooth • (Lᵀ * L)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (IsSelfAdjoint.smul (IsSelfAdjoint.all lamSmooth) hLL.1) fun x ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hSmooth (by simpa using hLL.dotProduct_mulVec_nonneg x)
  exact Matrix.PosDef.one.add_posSemidef hScaled

private lemma cdHessian_quad_eq {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) (z : Fin T ⊕ Fin T → ℝ) :
    z ⬝ᵥ cdHessian A L lamSmooth *ᵥ z =
      (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr)) ⬝ᵥ (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr)) +
        lamSmooth * ((L *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (L *ᵥ (z ∘ Sum.inl))) := by
  set u : Fin T → ℝ := z ∘ Sum.inl
  set v : Fin T → ℝ := z ∘ Sum.inr
  rw [cdHessian_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : (1 + lamSmooth • (Lᵀ * L)) *ᵥ u = u + lamSmooth • (Lᵀ *ᵥ (L *ᵥ u)) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec u Lᵀ L]
  have h2 : (Aᵀ * A) *ᵥ v = Aᵀ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v Aᵀ A).symm
  have hAu : v ⬝ᵥ (Aᵀ *ᵥ u) = (A *ᵥ v) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hAAv : v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hLLu : u ⬝ᵥ (Lᵀ *ᵥ (L *ᵥ u)) = (L *ᵥ u) ⬝ᵥ (L *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hAu, hAAv, hLLu, dotProduct_comm (A *ᵥ v) u]
  ring

/-- Positive semidefiniteness of the block Hessian `cdHessian A L lamSmooth` for
`0 ≤ lamSmooth`. -/
theorem posSemidef_cdHessian {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (cdHessian A L lamSmooth).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (cdHessian_isHermitian A L lamSmooth)
    fun z ↦ ?_
  rw [star_trivial, cdHessian_quad_eq]
  have h1 : 0 ≤ (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr)) ⬝ᵥ (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr)) := by
    simpa using dotProduct_self_star_nonneg (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr))
  have h2 : 0 ≤ (L *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (L *ᵥ (z ∘ Sum.inl)) := by
    simpa using dotProduct_self_star_nonneg (L *ᵥ (z ∘ Sum.inl))
  exact add_nonneg h1 (mul_nonneg hSmooth h2)

/-- Positive semidefiniteness of the Schur complement
`Aᵀ * A - Aᵀ * (1 + lamSmooth • (Lᵀ * L))⁻¹ * A` for `0 ≤ lamSmooth`. -/
theorem posSemidef_schurComplement {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    (Aᵀ * A - Aᵀ * (1 + lamSmooth • (Lᵀ * L))⁻¹ * A).PosSemidef := by
  have hPrior : (1 + lamSmooth • (Lᵀ * L) : Matrix (Fin T) (Fin T) ℝ).PosDef :=
    posDef_smoothPrior L hSmooth
  have hHess : (Matrix.fromBlocks (1 + lamSmooth • (Lᵀ * L)) A Aᴴ (Aᵀ * A)).PosSemidef := by
    simpa [cdHessian_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      posSemidef_cdHessian A L hSmooth
  have hP : (1 + lamSmooth • (Lᵀ * L) : Matrix (Fin T) (Fin T) ℝ)⁻¹.IsHermitian :=
    hPrior.inv.1
  have hPAP : (1 + lamSmooth • (Lᵀ * L) : Matrix (Fin T) (Fin T) ℝ)⁻¹ *
      (1 + lamSmooth • (Lᵀ * L)) * (1 + lamSmooth • (Lᵀ * L))⁻¹ =
      (1 + lamSmooth • (Lᵀ * L))⁻¹ := by
    let _ := hPrior.isUnit.invertible
    simp
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hHess.schur_complement₁₁ hP hPAP

/-- Factorization of the Schur complement as `Aᵀ * (1 - (1 + lamSmooth • (Lᵀ * L))⁻¹) * A`. -/
theorem schurComplement_eq_transpose_mul_one_sub_inv_mul {T m : ℕ}
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ) :
    Aᵀ * A - Aᵀ * (1 + lamSmooth • (Lᵀ * L))⁻¹ * A =
      Aᵀ * (1 - (1 + lamSmooth • (Lᵀ * L))⁻¹) * A := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]

/-! ### Smoothness and spectral-norm bounds for ISTA -/

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- A positive-semidefinite real matrix whose quadratic form is bounded by `C * (v ⬝ᵥ v)`
for `0 ≤ C` has `ℓ²` operator norm at most `C`. -/
theorem l2_opNorm_le_of_posSemidef_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ v : n → ℝ, dotProduct v (H *ᵥ v) ≤ C * dotProduct v v) :
    ‖H‖ ≤ C := by
  let U : Matrix n n ℝ := hH.1.eigenvectorUnitary
  have hSpec : H = U * Matrix.diagonal hH.1.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.1.spectral_theorem
  have hOne : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hU_norm : ‖U‖ ≤ 1 := by
    have hmul : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, ← star_eq_conjTranspose]
      simpa [U] using hOne
    nlinarith [norm_nonneg U]
  have hUstar_norm : ‖star U‖ ≤ 1 := by
    rw [star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hU_norm
  have hH_eq : ‖H‖ = ‖U * Matrix.diagonal hH.1.eigenvalues * star U‖ := congrArg norm hSpec
  have hH_norm : ‖H‖ ≤ ‖hH.1.eigenvalues‖ := by
    calc ‖H‖
      _ = ‖U * Matrix.diagonal hH.1.eigenvalues * star U‖ := hH_eq
      _ ≤ ‖U * Matrix.diagonal hH.1.eigenvalues‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖Matrix.diagonal hH.1.eigenvalues‖) * ‖star U‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖Matrix.diagonal hH.1.eigenvalues‖) * 1 := by gcongr
      _ = ‖hH.1.eigenvalues‖ := by simp
  refine hH_norm.trans ((pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_)
  have hi_nonneg : 0 ≤ hH.1.eigenvalues i := hH.eigenvalues_nonneg i
  rw [Real.norm_of_nonneg hi_nonneg]
  let v : n → ℝ := ⇑(hH.1.eigenvectorBasis i)
  have hvv : dotProduct v v = 1 := by
    have hinner : inner ℝ (hH.1.eigenvectorBasis i) (hH.1.eigenvectorBasis i) = 1 := by simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [v] using hinner
  have hHv : H *ᵥ v = hH.1.eigenvalues i • v := hH.1.mulVec_eigenvectorBasis i
  have hquad_i := hquad v
  rw [hHv, dotProduct_smul, smul_eq_mul, hvv, mul_one, mul_one] at hquad_i
  exact hquad_i

/-- Upper bound `‖cdHessian A L lamSmooth‖ ≤ 1 + lamSmooth * ‖L‖ ^ 2 + ‖A‖ ^ 2` on the `ℓ²`
operator norm of the block Hessian for `0 ≤ lamSmooth`. -/
theorem l2_opNorm_cdHessian_le {T m : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (L : Matrix (Fin m) (Fin T) ℝ) {lamSmooth : ℝ} (hSmooth : 0 ≤ lamSmooth) :
    ‖cdHessian A L lamSmooth‖ ≤ 1 + lamSmooth * ‖L‖ ^ 2 + ‖A‖ ^ 2 := by
  refine l2_opNorm_le_of_posSemidef_quad_le (posSemidef_cdHessian A L hSmooth) (by positivity)
    fun z ↦ ?_
  rw [cdHessian_quad_eq]
  let u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (z ∘ Sum.inl)
  let v : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (z ∘ Sum.inr)
  have hdot_sq : ∀ {k : ℕ} (w : Fin k → ℝ), dotProduct w w = ‖WithLp.toLp 2 w‖ ^ 2 := fun w ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hAv : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := Matrix.l2_opNorm_mulVec A v
  have hLu : ‖L.toEuclideanLin u‖ ≤ ‖L‖ * ‖u‖ := Matrix.l2_opNorm_mulVec L u
  have huAv_norm : ‖WithLp.toLp 2 (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr))‖ ≤ ‖u‖ + ‖A‖ * ‖v‖ := by
    have hEq : WithLp.toLp 2 (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr)) = u + A.toEuclideanLin v := rfl
    rw [hEq]
    exact (norm_add_le u (A.toEuclideanLin v)).trans (by gcongr)
  have huAv_sq :
      ‖WithLp.toLp 2 (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr))‖ ^ 2 ≤
        (1 + ‖A‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h1 : ‖WithLp.toLp 2 (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr))‖ ^ 2 ≤
        (‖u‖ + ‖A‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) huAv_norm 2
    have h2 : (‖u‖ + ‖A‖ * ‖v‖) ^ 2 ≤ (1 + ‖A‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖A‖ * ‖u‖ - ‖v‖)]
    exact h1.trans h2
  have hLu_sq : ‖WithLp.toLp 2 (L *ᵥ (z ∘ Sum.inl))‖ ^ 2 ≤ ‖L‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hEq : WithLp.toLp 2 (L *ᵥ (z ∘ Sum.inl)) = L.toEuclideanLin u := rfl
    rw [hEq]
    have h1 : ‖L.toEuclideanLin u‖ ^ 2 ≤ (‖L‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hLu 2
    have h2 : (‖L‖ * ‖u‖) ^ 2 ≤ ‖L‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg ‖L‖, sq_nonneg ‖v‖]
    exact h1.trans h2
  have hzz : dotProduct z z = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [Matrix.dotProduct_block, hdot_sq (z ∘ Sum.inl), hdot_sq (z ∘ Sum.inr)]
  rw [hdot_sq (z ∘ Sum.inl + A *ᵥ (z ∘ Sum.inr)), hdot_sq (L *ᵥ (z ∘ Sum.inl)), hzz]
  have hScaled :
      lamSmooth * ‖WithLp.toLp 2 (L *ᵥ (z ∘ Sum.inl))‖ ^ 2 ≤
        lamSmooth * (‖L‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hLu_sq hSmooth
  linarith

end L2OperatorNorm

/-- Exact second-order Taylor / quadratic expansion of `cdSmoothPart` around `(xBase, xSpec)`
for perturbation `(u, v)`. -/
theorem cdSmoothPart_quadratic_expansion {T m : ℕ} (b : EuclideanSpace ℝ (Fin T))
    (A : Matrix (Fin T) (Fin T) ℝ) (L : Matrix (Fin m) (Fin T) ℝ) (lamSmooth : ℝ)
    (xBase xSpec u v : EuclideanSpace ℝ (Fin T)) :
    cdSmoothPart b A L lamSmooth (xBase + u) (xSpec + v) -
        cdSmoothPart b A L lamSmooth xBase xSpec =
      2 * (⟪xBase + A.toEuclideanLin xSpec - b, u + A.toEuclideanLin v⟫ +
        lamSmooth * ⟪L.toEuclideanLin xBase, L.toEuclideanLin u⟫) +
        (‖u + A.toEuclideanLin v‖ ^ 2 + lamSmooth * ‖L.toEuclideanLin u‖ ^ 2) := by
  simp_rw [cdSmoothPart_def, map_add]
  set r : EuclideanSpace ℝ (Fin T) := xBase + A.toEuclideanLin xSpec - b
  set d : EuclideanSpace ℝ (Fin T) := u + A.toEuclideanLin v
  have h1 : b - (xBase + u + (A.toEuclideanLin xSpec + A.toEuclideanLin v)) = -(r + d) := by
    simp only [r, d]
    abel
  have h2 : b - (xBase + A.toEuclideanLin xSpec) = -r := by
    simp only [r]
    abel
  rw [h1, h2, norm_neg, norm_neg, norm_add_sq_real r d,
    norm_add_sq_real (L.toEuclideanLin xBase) (L.toEuclideanLin u)]
  ring

end Papers.arxiv_2607_25664
