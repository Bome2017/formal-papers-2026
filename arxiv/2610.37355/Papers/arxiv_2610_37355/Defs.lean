module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro G. Gomes, "Simultaneous
   diagonalization via congruence: Nondegenerate families of symmetric matrices",
   arXiv:2610.37355 (v1), https://arxiv.org/abs/2610.37355v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Simultaneous Diagonalization via Congruence

This module defines the coordinate-free and matrix-level objects used in Leandro G. Gomes,
*Simultaneous diagonalization via congruence: Nondegenerate families of symmetric matrices*
(`arXiv:2610.37355v1`), stated on canonical `Mathlib` and `TauCeti` bilinear-form and matrix
carriers.

## Main declarations

* `Papers.arxiv_2610_37355.IsDiagonalizableOp`: existence of a basis of eigenvectors for a linear
  endomorphism on a finite-dimensional real vector space, together with its equivalence to
  `⨆ μ : ℝ, Module.End.eigenspace T μ = ⊤` (`isDiagonalizableOp_iff_iSup_eigenspace_eq_top`) and
  restriction to invariant subspaces (`IsDiagonalizableOp.restrict`).
* `Papers.arxiv_2610_37355.IsSimulDiagonalizableForm`: existence of a basis simultaneously
  orthogonal for an indexed family of bilinear forms.
* `Papers.arxiv_2610_37355.assocOperator`: the linear operator
  `G_{t₀}(t) = γ_{t₀}^# ∘ γ_t^♭` associated to a nondegenerate element `γ_{t₀}` of a family.
* `Papers.arxiv_2610_37355.assocBilin`: the associated bilinear form
  `b_{t₀}(s, t)(u, v) = γ_s(u, G_{t₀}(t) v)`.
* `Papers.arxiv_2610_37355.IsPosDefForm`, `Papers.arxiv_2610_37355.IsNegDefForm`,
  `Papers.arxiv_2610_37355.IsDefiniteForm`: positive, negative, and general definiteness of a
  real symmetric bilinear form.
* `Papers.arxiv_2610_37355.IsDiagonalizableMatrix`,
  `Papers.arxiv_2610_37355.IsSimulCongruentDiag`,
  `Papers.arxiv_2610_37355.matrixAssocOp`, `Papers.arxiv_2610_37355.matrixAssocBilin`:
  matrix diagonalizability, simultaneous diagonalizability via congruence `Qᵀ * Aᵢ * Q`, and the
  matrix operators `Gᵢ = A₀⁻¹ * Aᵢ` and `bᵢⱼ = Aᵢ * A₀⁻¹ * Aⱼ`.

## Source correspondence

* `Diagonalization.tex` (`arXiv:2610.37355v1`):
  * Section 1 (`\ref{Th:SimultaneousDiagonalizationMatrix}`, lines 89–115):
    `IsSimulCongruentDiag`, `IsDiagonalizableMatrix`, `matrixAssocOp`, `matrixAssocBilin`.
  * Section 2 (, lines 143–171, 294):
    `assocOperator`, `assocBilin`, `IsDiagonalizableOp`, `IsSimulDiagonalizableForm`,
    `IsPosDefForm`, `IsNegDefForm`, `IsDefiniteForm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37355

open LinearMap (BilinForm)
open Module Matrix

/-! ### Coordinate-free definitions -/

section CoordinateFreeDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear operator `T : E →ₗ[ℝ] E` on a finite-dimensional real vector space is diagonalizable
if there exists a basis of `E` consisting of eigenvectors of `T`. -/
def IsDiagonalizableOp (T : E →ₗ[ℝ] E) : Prop :=
  ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (d : Fin (finrank ℝ E) → ℝ), ∀ i, T (b i) = d i • b i

theorem isDiagonalizableOp_def (T : E →ₗ[ℝ] E) :
    IsDiagonalizableOp T =
      ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (d : Fin (finrank ℝ E) → ℝ),
        ∀ i, T (b i) = d i • b i :=
  rfl

/-- A family `γ : ι → BilinForm ℝ E` of bilinear forms on a finite-dimensional real vector space
is simultaneously diagonalizable if there exists a single basis of `E` that is orthogonal for
every form in the family. -/
def IsSimulDiagonalizableForm {ι : Type*} (γ : ι → BilinForm ℝ E) : Prop :=
  ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ t : ι, (γ t).iIsOrtho b

theorem isSimulDiagonalizableForm_def {ι : Type*} (γ : ι → BilinForm ℝ E) :
    IsSimulDiagonalizableForm γ =
      ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ t : ι, (γ t).iIsOrtho b :=
  rfl

/-- Simultaneous diagonalizability of a family of bilinear forms is equivalent to the existence of
a basis in which the Gram matrix of every form in the family is diagonal. -/
theorem isSimulDiagonalizableForm_iff_toMatrix_isDiag {ι : Type*} (γ : ι → BilinForm ℝ E) :
    IsSimulDiagonalizableForm γ ↔
      ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ t : ι, ((γ t).toMatrix b).IsDiag := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, fun t ↦ ?_⟩
    rw [(hb t).toMatrix_eq_diagonal]
    exact Matrix.isDiag_diagonal _
  · rintro ⟨b, hb⟩
    refine ⟨b, fun t i j hij ↦ ?_⟩
    have h := hb t hij
    simpa [BilinForm.toMatrix_apply] using h

/-- A real bilinear form `γ` is positive definite if it is symmetric and `γ(v, v) > 0` for all
nonzero vectors `v`. -/
def IsPosDefForm (γ : BilinForm ℝ E) : Prop :=
  γ.IsSymm ∧ ∀ v : E, v ≠ 0 → 0 < γ v v

theorem isPosDefForm_def (γ : BilinForm ℝ E) :
    IsPosDefForm γ = (γ.IsSymm ∧ ∀ v : E, v ≠ 0 → 0 < γ v v) :=
  rfl

@[simp]
theorem isPosDefForm_iff (γ : BilinForm ℝ E) :
    IsPosDefForm γ ↔ γ.IsSymm ∧ γ.toQuadraticMap.PosDef := by
  simp [IsPosDefForm, BilinForm.posDef_toQuadraticMap_iff]

/-- A real bilinear form `γ` is negative definite if `-γ` is positive definite. -/
def IsNegDefForm (γ : BilinForm ℝ E) : Prop :=
  IsPosDefForm (-γ)

theorem isNegDefForm_def (γ : BilinForm ℝ E) :
    IsNegDefForm γ = IsPosDefForm (-γ) :=
  rfl

@[simp]
theorem isNegDefForm_iff (γ : BilinForm ℝ E) :
    IsNegDefForm γ ↔ γ.IsSymm ∧ ∀ v : E, v ≠ 0 → γ v v < 0 := by
  simp [IsNegDefForm, IsPosDefForm]

/-- A real bilinear form `γ` is definite if it is either positive definite or negative definite. -/
def IsDefiniteForm (γ : BilinForm ℝ E) : Prop :=
  IsPosDefForm γ ∨ IsNegDefForm γ

theorem isDefiniteForm_def (γ : BilinForm ℝ E) :
    IsDefiniteForm γ = (IsPosDefForm γ ∨ IsNegDefForm γ) :=
  rfl

end CoordinateFreeDefs

section FiniteDimensionalOps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

open scoped DirectSum in
/-- Assemble finite bases of an independent spanning family of submodules into a finite basis
of the ambient finite-dimensional real vector space. -/
theorem exists_basis_of_iSupIndep_of_iSup_eq_top {κ : Type*} (A : κ → Submodule ℝ E)
    (hi : iSupIndep A) (hs : ⨆ μ : κ, A μ = ⊤)
    (v : ∀ μ : κ, Basis (Fin (finrank ℝ (A μ))) ℝ (A μ)) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      ∀ i : Fin (finrank ℝ E), ∃ (μ : κ) (k : Fin (finrank ℝ (A μ))), b i = (v μ k : E) := by
  classical
  have hfin : Finite {μ : κ // A μ ≠ ⊥} := by
    have hne : ∀ μ : {μ : κ // A μ ≠ ⊥}, ∃ x : E, x ∈ A μ.1 ∧ x ≠ 0 :=
      fun μ ↦ (Submodule.ne_bot_iff _).mp μ.2
    choose w hw_mem hw_ne using hne
    have hli : LinearIndependent ℝ w :=
      (hi.comp Subtype.coe_injective).linearIndependent
        (fun μ : {μ : κ // A μ ≠ ⊥} ↦ A μ.1) hw_mem hw_ne
    exact hli.finite
  have : Fintype {μ : κ // A μ ≠ ⊥} := Fintype.ofFinite _
  have hint : DirectSum.IsInternal (fun μ : {μ : κ // A μ ≠ ⊥} ↦ A μ.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs)
  let e : (⨁ μ : {μ : κ // A μ ≠ ⊥}, A μ.1) ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun μ : {μ : κ // A μ ≠ ⊥} ↦ A μ.1) hint
  by_cases hdim : finrank ℝ E = 0
  · have : IsEmpty (Fin (finrank ℝ E)) := ⟨fun i ↦ Nat.not_lt_zero i.1 (hdim ▸ i.2)⟩
    exact ⟨basisOfFinrankZero hdim, fun i ↦ (IsEmpty.false i).elim⟩
  · have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
    have hcard :
        Fintype.card (Σ μ : {μ : κ // A μ ≠ ⊥}, Fin (finrank ℝ (A μ.1))) = finrank ℝ E := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      rw [← Module.finrank_directSum, e.finrank_eq]
    let equiv : Fin (finrank ℝ E) ≃ Σ μ : {μ : κ // A μ ≠ ⊥}, Fin (finrank ℝ (A μ.1)) :=
      (Fintype.equivFinOfCardEq hcard).symm
    let fam : Fin (finrank ℝ E) → E := fun i ↦ (v (equiv i).1.1 (equiv i).2 : E)
    have hli : LinearIndependent ℝ fam := by
      have hli0 := DFinsupp.linearIndependent_single
        (fun μ : {μ : κ // A μ ≠ ⊥} ↦ (v μ.1 : Fin (finrank ℝ (A μ.1)) → A μ.1))
        (fun μ ↦ (v μ.1).linearIndependent)
      have hli1 : LinearIndependent ℝ
          (fun ix : Σ μ : {μ : κ // A μ ≠ ⊥}, Fin (finrank ℝ (A μ.1)) ↦ (v ix.1.1 ix.2 : E)) := by
        have hmap := hli0.map'
          (DFinsupp.lsum ℕ fun μ : {μ : κ // A μ ≠ ⊥} ↦ (A μ.1).subtype)
          (LinearMap.ker_eq_bot.mpr (hi.comp Subtype.coe_injective).dfinsupp_lsum_injective)
        convert hmap using 1
        ext ix
        simp
      exact hli1.comp equiv equiv.injective
    let b : Basis (Fin (finrank ℝ E)) ℝ E := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    refine ⟨b, fun i ↦ ⟨(equiv i).1.1, (equiv i).2, ?_⟩⟩
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl

/-- An endomorphism on a finite-dimensional real vector space has an eigenbasis if and only if its
eigenspaces span the entire space. -/
theorem isDiagonalizableOp_iff_iSup_eigenspace_eq_top (T : E →ₗ[ℝ] E) :
    IsDiagonalizableOp T ↔ ⨆ μ : ℝ, End.eigenspace T μ = ⊤ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, d, hbd⟩
    refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i ↦ ?_
    exact Submodule.mem_iSup_of_mem (d i) (End.mem_eigenspace_iff.mpr (hbd i))
  · intro htop
    obtain ⟨b, hb⟩ := exists_basis_of_iSupIndep_of_iSup_eq_top (End.eigenspace T)
      (End.eigenspaces_iSupIndep T) htop (fun μ ↦ Module.finBasis ℝ (End.eigenspace T μ))
    choose μ k hbk using hb
    refine ⟨b, μ, fun i ↦ ?_⟩
    rw [hbk i]
    exact End.mem_eigenspace_iff.mp (Module.finBasis ℝ (End.eigenspace T (μ i)) (k i)).2

/-- Restricting a diagonalizable operator to an invariant subspace yields a diagonalizable
operator on that subspace. -/
theorem IsDiagonalizableOp.restrict {T : E →ₗ[ℝ] E} (hT : IsDiagonalizableOp T)
    {W : Submodule ℝ E} (hW : ∀ x ∈ W, T x ∈ W) :
    IsDiagonalizableOp (LinearMap.restrict T hW) := by
  rw [isDiagonalizableOp_iff_iSup_eigenspace_eq_top] at hT ⊢
  have hgen : ⨆ μ : ℝ, End.genEigenspace T μ 1 = ⊤ := by
    simpa [End.eigenspace] using hT
  have hres := End.genEigenspace_restrict_eq_top hW hgen
  simpa [End.eigenspace] using hres

/-- Given a family of bilinear forms `γ : ι → BilinForm ℝ E` and a nondegenerate element `γ t₀`,
`assocOperator γ t₀ h₀ t` is the linear operator `G_{t₀}(t) = γ_{t₀}^# ∘ γ_t^♭ : E →ₗ[ℝ] E`. -/
noncomputable def assocOperator {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (t : ι) : E →ₗ[ℝ] E :=
  (γ t).symmCompOfNondegenerate (γ t₀) h₀

theorem assocOperator_def {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (t : ι) :
    assocOperator γ t₀ h₀ t = (γ t).symmCompOfNondegenerate (γ t₀) h₀ :=
  rfl

/-- Defining identity `γ_{t₀}(G_{t₀}(t) u, v) = γ_t(u, v)` of the associated operator. -/
@[simp]
theorem apply_assocOperator_left {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (t : ι) (u v : E) :
    γ t₀ (assocOperator γ t₀ h₀ t u) v = γ t u v :=
  (γ t).symmCompOfNondegenerate_left_apply h₀ v u

/-- Symmetric partner of the defining identity when `γ_{t₀}` is symmetric:
`γ_{t₀}(u, G_{t₀}(t) v) = γ_t(v, u)`. -/
theorem apply_assocOperator_right {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym : (γ t₀).IsSymm) (t : ι) (u v : E) :
    γ t₀ u (assocOperator γ t₀ h₀ t v) = γ t v u := by
  rw [hsym.eq, apply_assocOperator_left]

/-- At `t = t₀`, the associated operator `G_{t₀}(t₀)` is the identity operator. -/
@[simp]
theorem assocOperator_self {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) :
    assocOperator γ t₀ h₀ t₀ = LinearMap.id := by
  ext u
  refine sub_eq_zero.mp (h₀.1 _ fun v ↦ ?_)
  simp [apply_assocOperator_left]

/-- Given a family `γ : ι → BilinForm ℝ E` and a nondegenerate element `γ t₀`,
`assocBilin γ t₀ h₀ s t` is the bilinear form `b_{t₀}(s, t)(u, v) = γ_s(u, G_{t₀}(t) v)`. -/
noncomputable def assocBilin {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (s t : ι) : BilinForm ℝ E :=
  (γ s).compRight (assocOperator γ t₀ h₀ t)

theorem assocBilin_def {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (s t : ι) :
    assocBilin γ t₀ h₀ s t = (γ s).compRight (assocOperator γ t₀ h₀ t) :=
  rfl

/-- Evaluation formula `b_{t₀}(s, t)(u, v) = γ_s(u, G_{t₀}(t) v)`. -/
@[simp]
theorem assocBilin_apply {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (s t : ι) (u v : E) :
    assocBilin γ t₀ h₀ s t u v = γ s u (assocOperator γ t₀ h₀ t v) :=
  rfl

/-- `b_{t₀}(s, t₀) = γ_s`. -/
@[simp]
theorem assocBilin_right_self {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (s : ι) :
    assocBilin γ t₀ h₀ s t₀ = γ s := by
  ext u v
  simp

/-- When `γ_{t₀}` is symmetric, `b_{t₀}(t₀, t) = γ_t` when `γ_t` is symmetric. -/
theorem assocBilin_left_self_of_isSymm {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) (t : ι) (hsym : (γ t).IsSymm) :
    assocBilin γ t₀ h₀ t₀ t = γ t := by
  ext u v
  rw [assocBilin_apply, apply_assocOperator_right γ t₀ h₀ hsym₀, hsym.eq]

end FiniteDimensionalOps

/-! ### Matrix definitions -/

section MatrixDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `M : Matrix n n ℝ` is diagonalizable if there exists an invertible
matrix `P` such that `P⁻¹ * M * P` is diagonal. -/
def IsDiagonalizableMatrix (M : Matrix n n ℝ) : Prop :=
  ∃ (P : Matrix n n ℝ) (d : n → ℝ), IsUnit P ∧ P⁻¹ * M * P = Matrix.diagonal d

theorem isDiagonalizableMatrix_def (M : Matrix n n ℝ) :
    IsDiagonalizableMatrix M =
      ∃ (P : Matrix n n ℝ) (d : n → ℝ), IsUnit P ∧ P⁻¹ * M * P = Matrix.diagonal d :=
  rfl

/-- A family of real square matrices `A : ι → Matrix n n ℝ` is simultaneously diagonalizable via
congruence if there exists an invertible matrix `Q` such that `Qᵀ * A i * Q` is diagonal for all
`i : ι`. -/
def IsSimulCongruentDiag {ι : Type*} (A : ι → Matrix n n ℝ) : Prop :=
  ∃ Q : Matrix n n ℝ, IsUnit Q ∧ ∀ i : ι, (Qᵀ * A i * Q).IsDiag

theorem isSimulCongruentDiag_def {ι : Type*} (A : ι → Matrix n n ℝ) :
    IsSimulCongruentDiag A =
      ∃ Q : Matrix n n ℝ, IsUnit Q ∧ ∀ i : ι, (Qᵀ * A i * Q).IsDiag :=
  rfl

/-- Given an invertible reference matrix `A₀` and a matrix `Aᵢ`, the matrix operator
`Gᵢ := A₀⁻¹ * Aᵢ`. -/
noncomputable def matrixAssocOp (A₀ Aᵢ : Matrix n n ℝ) : Matrix n n ℝ :=
  A₀⁻¹ * Aᵢ

theorem matrixAssocOp_def (A₀ Aᵢ : Matrix n n ℝ) :
    matrixAssocOp A₀ Aᵢ = A₀⁻¹ * Aᵢ :=
  rfl

/-- Given an invertible reference matrix `A₀` and matrices `Aᵢ, Aⱼ`, the matrix product
`bᵢⱼ := Aᵢ * A₀⁻¹ * Aⱼ`. -/
noncomputable def matrixAssocBilin (A₀ Aᵢ Aⱼ : Matrix n n ℝ) : Matrix n n ℝ :=
  Aᵢ * A₀⁻¹ * Aⱼ

theorem matrixAssocBilin_def (A₀ Aᵢ Aⱼ : Matrix n n ℝ) :
    matrixAssocBilin A₀ Aᵢ Aⱼ = Aᵢ * A₀⁻¹ * Aⱼ :=
  rfl

end MatrixDefs

end Papers.arxiv_2610_37355
