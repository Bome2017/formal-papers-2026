module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2610_15775.HEVIJacobian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Schur-Complement Elimination of Prognostic Variables

Formalization of the generic 2×2 Schur-complement elimination, the node-major to variable-grouped
degree-of-freedom permutations, the 3×3 block decomposition of the elemental HEVI system matrix
`𝒜_e = (γdt)⁻¹ I - J^{(e,e)}`, the LMARS diagonal and wall-corner sparsity properties, and the
analytic elimination of the two diagonal prognostic variables `(ρ, ρθ)` in favor of vertical
momentum `ρw̃`, following Section 4 and Section 4.1 (,
, lines 927–1044) of Artiano, Rueda-Ramírez, Knoth, Ranocha, and Gassner,
*GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
(`arXiv:2610.15775`, `main.tex`).

## Main declarations

- **Generic 2×2 Schur elimination**:
  `schurSystem_solve_iff`, `schurSystem_solve_iff_of_isUnit`.
- **Node-major to variable-grouped permutations (Section 4.1, lines 968–983)**:
  `Papers.arxiv_2610_15775.elemNatToVarPerm`,
  `Papers.arxiv_2610_15775.columnNatToVarPerm`,
  `Papers.arxiv_2610_15775.elemGroupedEquiv`.
- **Element system matrix and 3×3 block decomposition**:
  `Papers.arxiv_2610_15775.elemSystemMatrix`,
  `Papers.arxiv_2610_15775.elemA11` .. `Papers.arxiv_2610_15775.elemA33`,
  `elemSystemMatrix_reindex_eq_fromBlocks3`, `elemA_interior_eq_formula`.
- **Sparsity, diagonal, and LMARS wall-corner properties**:
  `elemA11_isDiag`, `elemA12_isDiag`, `elemA22_isDiag`, `elemA31_isDiag`, `elemA33_isDiag`,
  `elemA12_diag_eq_zero_of_interior_node`, `elemA12_wallBottom_eq_zero`,
  `elemA12_wallTop_eq_zero`, `elemA22_wallBottom_eq`, `elemA22_wallTop_eq`,
  `elemA33_wallBottom_eq`, `elemA33_wallTop_eq`, `gllSkewMatrix_diag_eq_zero`,
  `elemA13_diag_eq_zero_of_interior_node`, `elemA23_diag_eq_zero_of_interior_node`,
  `elemA32_diag_eq_zero_of_interior_node`, `elemA13_diag_eq_zero_of_interior_elem`,
  `elemA23_diag_eq_zero_of_interior_elem`, `elemA32_diag_eq_zero_of_interior_elem`.
- **Analytic 2×2 upper-triangular local Schur elimination**:
  `Papers.arxiv_2610_15775.upperTriLocalSchur`, `upperTriLocalSchur_eq_of_A12_zero`,
  `isUnit_fromBlocks3_upperTri21_iff`, `det_fromBlocks3_upperTri21`,
  `fromBlocks3_upperTri21_solve_iff`, `Papers.arxiv_2610_15775.localSchurComplement`,
  `elemA11_inv`, `elemA22_inv`, `elemA11_isUnit`, `elemA22_isUnit`,
  `elemSystemMatrix_isUnit_iff_localSchur`, `elemSystemMatrix_solve_iff_localSchur`.
- **Non-vacuity witness (`Nz = 3`, `e = 1`, `N = 1`)**:
  `exists_elemSystemMatrix_localSchur_isUnit`.

## Source correspondence

- `main.tex`:
  - Section 4 (, , ,
    lines 927–963): `schurSystem_solve_iff`, `schurSystem_solve_iff_of_isUnit`.
  - Section 4.1 (, , ,
    `Remark \ref{rem:lmars}`, lines 964–1044): `elemNatToVarPerm`, `columnNatToVarPerm`,
    `elemGroupedEquiv`, `elemSystemMatrix`, `elemA11`–`elemA33`,
    `elemSystemMatrix_reindex_eq_fromBlocks3`, `elemA_interior_eq_formula`, sparsity and
    wall-corner lemmas, `upperTriLocalSchur`, `localSchurComplement`,
    `elemSystemMatrix_solve_iff_localSchur`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

open NumericalAnalysis NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2610_15775

/-! ### 1. Generic 2×2 Schur-Complement Elimination -/

section GenericSchur

/-- **Generic 2×2 Schur-complement elimination**: when `A` has an `Invertible` instance, solving
`[A B; C D] *ᵥ [x; y] = [f; g]` is equivalent to solving the Schur-complement system
`(D - C * ⅟A * B) *ᵥ y = g - C *ᵥ (⅟A *ᵥ f)` for `y` and recovering `x = ⅟A *ᵥ (f - B *ᵥ y)`. -/
theorem schurSystem_solve_iff {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [Ring R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible A] (x : m → R) (y : n → R) (f : m → R) (g : n → R) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim f g ↔
      (D - C * ⅟A * B) *ᵥ y = g - C *ᵥ (⅟A *ᵥ f) ∧ x = ⅟A *ᵥ (f - B *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec]
  have hcomp1 : Sum.elim x y ∘ Sum.inl = x := rfl
  have hcomp2 : Sum.elim x y ∘ Sum.inr = y := rfl
  rw [hcomp1, hcomp2]
  have helim_iff :
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) = Sum.elim f g ↔
        A *ᵥ x + B *ᵥ y = f ∧ C *ᵥ x + D *ᵥ y = g := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    · ext i; exact congrFun h (Sum.inl i)
    · ext j; exact congrFun h (Sum.inr j)
  rw [helim_iff]
  have hrow1 : A *ᵥ x + B *ᵥ y = f ↔ x = ⅟A *ᵥ (f - B *ᵥ y) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hAx : A *ᵥ x = f - B *ᵥ y := eq_sub_of_add_eq h
      rw [← hAx, Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
    · rw [h, Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec, sub_add_cancel]
  have hsub_id :
      C *ᵥ (⅟A *ᵥ (f - B *ᵥ y)) + D *ᵥ y =
        (D - C * ⅟A * B) *ᵥ y + C *ᵥ (⅟A *ᵥ f) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mul_assoc]
    abel
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hS, hx⟩ ↦ ?_⟩
  · have hx' := hrow1.mp h1
    refine ⟨?_, hx'⟩
    rw [← h2, hx', hsub_id, add_sub_cancel_right]
  · refine ⟨hrow1.mpr hx, ?_⟩
    rw [hx, hsub_id, hS, sub_add_cancel]

/-- **`IsUnit` version of `schurSystem_solve_iff`**, using the nonsingular inverse `A⁻¹`. -/
theorem schurSystem_solve_iff_of_isUnit {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] {A : Matrix m m R} (hA : IsUnit A)
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (x : m → R) (y : n → R) (f : m → R) (g : n → R) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim f g ↔
      (D - C * A⁻¹ * B) *ᵥ y = g - C *ᵥ (A⁻¹ *ᵥ f) ∧ x = A⁻¹ *ᵥ (f - B *ᵥ y) := by
  cases hA.nonempty_invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using schurSystem_solve_iff A B C D x y f g

end GenericSchur

/-! ### 2. Natural Node-Major to Variable-Grouped Permutations -/

section DOFOrdering

private def varSwap (v : Fin 3) : Fin 3 :=
  match v with
  | 0 => 0
  | 1 => 2
  | 2 => 1

private lemma varSwap_involutive (v : Fin 3) : varSwap (varSwap v) = v := by
  fin_cases v <;> rfl

/-- Elemental degree-of-freedom permutation from natural node-major ordering `(ρ, ρw̃, ρθ)`
on `Fin (N + 1) × Fin 3` to variable-grouped ordering `(ρ, ρθ, ρw̃)` on `Fin 3 × Fin (N + 1)`. -/
def elemNatToVarPerm (N : ℕ) : (Fin (N + 1) × Fin 3) ≃ (Fin 3 × Fin (N + 1)) where
  toFun p := (varSwap p.2, p.1)
  invFun q := (q.2, varSwap q.1)
  left_inv p := Prod.ext rfl (varSwap_involutive p.2)
  right_inv q := Prod.ext (varSwap_involutive q.1) rfl

lemma elemNatToVarPerm_def (N : ℕ) (k : Fin (N + 1)) (v : Fin 3) :
    elemNatToVarPerm N (k, v) = (match v with | 0 => 0 | 1 => 2 | 2 => 1, k) := by rfl

@[simp, grind =] lemma elemNatToVarPerm_apply_zero (N : ℕ) (k : Fin (N + 1)) :
    elemNatToVarPerm N (k, 0) = (0, k) := by rfl

@[simp, grind =] lemma elemNatToVarPerm_apply_one (N : ℕ) (k : Fin (N + 1)) :
    elemNatToVarPerm N (k, 1) = (2, k) := by rfl

@[simp, grind =] lemma elemNatToVarPerm_apply_two (N : ℕ) (k : Fin (N + 1)) :
    elemNatToVarPerm N (k, 2) = (1, k) := by rfl

@[simp, grind =] lemma elemNatToVarPerm_symm_apply_zero (N : ℕ) (k : Fin (N + 1)) :
    (elemNatToVarPerm N).symm (0, k) = (k, 0) := by rfl

@[simp, grind =] lemma elemNatToVarPerm_symm_apply_one (N : ℕ) (k : Fin (N + 1)) :
    (elemNatToVarPerm N).symm (1, k) = (k, 2) := by rfl

@[simp, grind =] lemma elemNatToVarPerm_symm_apply_two (N : ℕ) (k : Fin (N + 1)) :
    (elemNatToVarPerm N).symm (2, k) = (k, 1) := by rfl

/-- Column-wide degree-of-freedom permutation from natural node-major ordering
`Fin Nz × Fin (N + 1) × Fin 3` to variable-grouped ordering `Fin Nz × Fin 3 × Fin (N + 1)`. -/
def columnNatToVarPerm (Nz N : ℕ) :
    (Fin Nz × Fin (N + 1) × Fin 3) ≃ (Fin Nz × Fin 3 × Fin (N + 1)) :=
  Equiv.prodCongr (Equiv.refl (Fin Nz)) (elemNatToVarPerm N)

lemma columnNatToVarPerm_def (Nz N : ℕ) (e : Fin Nz) (k : Fin (N + 1)) (v : Fin 3) :
    columnNatToVarPerm Nz N (e, k, v) = (e, elemNatToVarPerm N (k, v)) := by rfl

@[simp, grind =] lemma columnNatToVarPerm_apply (Nz N : ℕ)
    (e : Fin Nz) (k : Fin (N + 1)) (v : Fin 3) :
    columnNatToVarPerm Nz N (e, k, v) = (e, elemNatToVarPerm N (k, v)) := by rfl

@[simp, grind =] lemma columnNatToVarPerm_symm_apply (Nz N : ℕ)
    (e : Fin Nz) (v : Fin 3) (k : Fin (N + 1)) :
    (columnNatToVarPerm Nz N).symm (e, v, k) = (e, (elemNatToVarPerm N).symm (v, k)) := by rfl

/-- Equivalence partitioning the variable-grouped elemental index set `Fin 3 × Fin (N + 1)`
into the three prognostic-variable blocks `((Fin (N + 1) ⊕ Fin (N + 1)) ⊕ Fin (N + 1))`
corresponding to `(ρ, ρθ, ρw̃)`. -/
def elemGroupedEquiv (N : ℕ) :
    (Fin 3 × Fin (N + 1)) ≃ ((Fin (N + 1) ⊕ Fin (N + 1)) ⊕ Fin (N + 1)) where
  toFun p :=
    match p.1 with
    | 0 => Sum.inl (Sum.inl p.2)
    | 1 => Sum.inl (Sum.inr p.2)
    | 2 => Sum.inr p.2
  invFun s :=
    match s with
    | Sum.inl (Sum.inl k) => (0, k)
    | Sum.inl (Sum.inr k) => (1, k)
    | Sum.inr k => (2, k)
  left_inv p := by
    rcases p with ⟨v, k⟩
    fin_cases v <;> rfl
  right_inv s := by
    rcases s with (k | k) | k <;> rfl

@[simp, grind =] lemma elemGroupedEquiv_apply_zero (N : ℕ) (k : Fin (N + 1)) :
    elemGroupedEquiv N (0, k) = Sum.inl (Sum.inl k) := by rfl

@[simp, grind =] lemma elemGroupedEquiv_apply_one (N : ℕ) (k : Fin (N + 1)) :
    elemGroupedEquiv N (1, k) = Sum.inl (Sum.inr k) := by rfl

@[simp, grind =] lemma elemGroupedEquiv_apply_two (N : ℕ) (k : Fin (N + 1)) :
    elemGroupedEquiv N (2, k) = Sum.inr k := by rfl

@[simp, grind =] lemma elemGroupedEquiv_symm_inl_inl (N : ℕ) (k : Fin (N + 1)) :
    (elemGroupedEquiv N).symm (Sum.inl (Sum.inl k)) = (0, k) := by rfl

@[simp, grind =] lemma elemGroupedEquiv_symm_inl_inr (N : ℕ) (k : Fin (N + 1)) :
    (elemGroupedEquiv N).symm (Sum.inl (Sum.inr k)) = (1, k) := by rfl

@[simp, grind =] lemma elemGroupedEquiv_symm_inr (N : ℕ) (k : Fin (N + 1)) :
    (elemGroupedEquiv N).symm (Sum.inr k) = (2, k) := by rfl

end DOFOrdering

/-! ### 3. Elemental System Matrix and 3×3 Block Decomposition -/

section ElementSystemMatrix

/-- Elemental diagonal block `𝒜_e := (γdt)⁻¹ I - J^{(e,e)}` in variable-grouped ordering
`(ρ, ρθ, ρw̃)`. -/
noncomputable def elemSystemMatrix (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin 3 × Fin (N + 1)) (Fin 3 × Fin (N + 1)) ℝ :=
  γdt⁻¹ • (1 : Matrix (Fin 3 × Fin (N + 1)) (Fin 3 × Fin (N + 1)) ℝ) -
    jacBlockDiag Nz N c₀ Jvol n θ α g e

lemma elemSystemMatrix_def (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e =
      γdt⁻¹ • (1 : Matrix (Fin 3 × Fin (N + 1)) (Fin 3 × Fin (N + 1)) ℝ) -
        jacBlockDiag Nz N c₀ Jvol n θ α g e := by rfl

@[simp, grind =] lemma elemSystemMatrix_apply (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (v v' : Fin 3) (k m : Fin (N + 1)) :
    elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e (v, k) (v', m) =
      (if v = v' ∧ k = m then γdt⁻¹ else 0) -
        jacBlockDiagSub Nz N c₀ Jvol n θ α g e v v' k m := by
  simp [elemSystemMatrix_def, Matrix.one_apply, Prod.ext_iff, jacBlockDiag_apply]

/-- `(1, 1)` block `𝒜_{11} = (γdt)⁻¹ I`. -/
noncomputable def elemA11 (N : ℕ) (γdt : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)

/-- `(1, 2)` block `𝒜_{12} = (1 / (2 c₀)) (ℳ^{(e)})⁻¹ B_{n,12}^{(e)} Λ(α^{(e)})`. -/
noncomputable def elemA12 (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / (2 * c₀)) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
    Matrix.diagonal (bdyNDiag Nz N n e) * Matrix.diagonal (α e))

/-- `(1, 3)` block `𝒜_{13} = (1 / 2) (ℳ^{(e)})⁻¹ (S - B_wall^{(e)}) Λ(n^{(e)})`. -/
noncomputable def elemA13 (Nz N : ℕ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
    (gllSkewMatrix N - wallBoundaryOp Nz N e) * Matrix.diagonal (n e))

/-- `(2, 2)` block `𝒜_{22} = (γdt)⁻¹ I + (1 / (2 c₀)) (ℳ^{(e)})⁻¹ B_{nθ}^{(e)} Λ(α^{(e)})`. -/
noncomputable def elemA22 (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
    (1 / (2 * c₀)) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
      Matrix.diagonal (bdyNThetaDiag Nz N n θ e) * Matrix.diagonal (α e))

/-- `(2, 3)` block `𝒜_{23} = (1 / 2) (ℳ^{(e)})⁻¹ (S - B_wall^{(e)}) Λ(n^{(e)} ∘ θ^{(e)})`. -/
noncomputable def elemA23 (Nz N : ℕ)
    (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
    (gllSkewMatrix N - wallBoundaryOp Nz N e) * Matrix.diagonal (fun m ↦ n e m * θ e m))

/-- `(3, 1)` block `𝒜_{31} = Λ(g̃^{(e)})`. -/
def elemA31 (Nz N : ℕ) (g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (g e)

/-- `(3, 2)` block `𝒜_{32} = (1 / 2) (ℳ^{(e)})⁻¹ (S + B_wall^{(e)}) Λ(n^{(e)} ∘ α^{(e)})`. -/
noncomputable def elemA32 (Nz N : ℕ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
    (gllSkewMatrix N + wallBoundaryOp Nz N e) * Matrix.diagonal (fun m ↦ n e m * α e m))

/-- `(3, 3)` block `𝒜_{33} = (γdt)⁻¹ I + (c₀ / 2) (ℳ^{(e)})⁻¹ B_{n,33}^{(e)}`. -/
noncomputable def elemA33 (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
    (c₀ / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
      Matrix.diagonal (bdyNMomDiag Nz N n e))

lemma elemA11_def (N : ℕ) (γdt : ℝ) :
    elemA11 N γdt = γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by rfl

lemma elemA12_def (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA12 Nz N c₀ Jvol n α e =
      (1 / (2 * c₀)) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        Matrix.diagonal (bdyNDiag Nz N n e) * Matrix.diagonal (α e)) := by rfl

lemma elemA13_def (Nz N : ℕ) (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA13 Nz N Jvol n e =
      (1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        (gllSkewMatrix N - wallBoundaryOp Nz N e) * Matrix.diagonal (n e)) := by rfl

lemma elemA22_def (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA22 Nz N γdt c₀ Jvol n θ α e =
      γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
        (1 / (2 * c₀)) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
          Matrix.diagonal (bdyNThetaDiag Nz N n θ e) * Matrix.diagonal (α e)) := by rfl

lemma elemA23_def (Nz N : ℕ) (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA23 Nz N Jvol n θ e =
      (1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        (gllSkewMatrix N - wallBoundaryOp Nz N e) * Matrix.diagonal (fun m ↦ n e m * θ e m)) := by
  rfl

lemma elemA31_def (Nz N : ℕ) (g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA31 Nz N g e = Matrix.diagonal (g e) := by rfl

lemma elemA32_def (Nz N : ℕ) (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA32 Nz N Jvol n α e =
      (1 / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
        (gllSkewMatrix N + wallBoundaryOp Nz N e) * Matrix.diagonal (fun m ↦ n e m * α e m)) := by
  rfl

lemma elemA33_def (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    elemA33 Nz N γdt c₀ Jvol n e =
      γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
        (c₀ / 2 : ℝ) • ((Matrix.diagonal fun k ↦ (Jvol e k * gllRefWeights N k)⁻¹) *
          Matrix.diagonal (bdyNMomDiag Nz N n e)) := by rfl

/-- **3×3 block decomposition of `elemSystemMatrix`**: reindexing `elemSystemMatrix` by
`elemGroupedEquiv N` produces the `3 × 3` block matrix with `𝒜_{21} = 0`. -/
theorem elemSystemMatrix_reindex_eq_fromBlocks3 (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e).reindex
        (elemGroupedEquiv N) (elemGroupedEquiv N) =
      Matrix.fromBlocks3
        (elemA11 N γdt) (elemA12 Nz N c₀ Jvol n α e) (elemA13 Nz N Jvol n e)
        0 (elemA22 Nz N γdt c₀ Jvol n θ α e) (elemA23 Nz N Jvol n θ e)
        (elemA31 Nz N g e) (elemA32 Nz N Jvol n α e) (elemA33 Nz N γdt c₀ Jvol n e) := by
  ext ((k | k) | k) ((m | m) | m)
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_00, elemA11_def, Matrix.one_apply]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_01, elemA12_def]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_02, elemA13_def]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_10]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_11, elemA22_def, Matrix.one_apply]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_12, elemA23_def]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_20, elemA31_def]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_21, elemA32_def]
  · simp [elemSystemMatrix_apply, jacBlockDiagSub_22, elemA33_def, Matrix.one_apply]

/-- Reindexing the natural node-major elemental system matrix along
`(elemNatToVarPerm N).trans (elemGroupedEquiv N)` brings it into the exact `3 × 3` block form. -/
theorem elemNatSystemMatrix_reindex_eq_fromBlocks3 (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    let natMat := (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e).submatrix
      (elemNatToVarPerm N) (elemNatToVarPerm N)
    natMat.reindex ((elemNatToVarPerm N).trans (elemGroupedEquiv N))
        ((elemNatToVarPerm N).trans (elemGroupedEquiv N)) =
      Matrix.fromBlocks3
        (elemA11 N γdt) (elemA12 Nz N c₀ Jvol n α e) (elemA13 Nz N Jvol n e)
        0 (elemA22 Nz N γdt c₀ Jvol n θ α e) (elemA23 Nz N Jvol n θ e)
        (elemA31 Nz N g e) (elemA32 Nz N Jvol n α e) (elemA33 Nz N γdt c₀ Jvol n e) := by
  rw [← elemSystemMatrix_reindex_eq_fromBlocks3 Nz N γdt c₀ Jvol n θ α g e]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Inverse of the elemental mass matrix `ℳ^{(e)} = diag(J^{(e)}_k ω_k)` when `1 ≤ N` and
`∀ k, Jvol k ≠ 0`. -/
theorem elemMassMatrix_inv_eq {N : ℕ} (hN : 1 ≤ N) {Jvol : Fin (N + 1) → ℝ}
    (hJ : ∀ k, Jvol k ≠ 0) :
    (elemMassMatrix N Jvol)⁻¹ =
      Matrix.diagonal fun k ↦ (Jvol k * gllRefWeights N k)⁻¹ := by
  have hw_pos : ∀ k, 0 < gllRefWeights N k := fun k ↦ (isFSBPOperator_gll hN).weight_pos k
  have hM_ne : ∀ k, Jvol k * gllRefWeights N k ≠ 0 := fun k ↦
    mul_ne_zero (hJ k) (hw_pos k).ne'
  apply Matrix.inv_eq_left_inv
  ext k m
  simp only [Matrix.diagonal_mul, elemMassMatrix_apply, Matrix.one_apply]
  split_ifs with hkm
  · subst hkm; exact inv_mul_cancel₀ (hM_ne k)
  · ring

/-- **Interior-element formula for `𝒜_e`**: for an interior element (`e.1 ≠ 0` and
`e.1 + 1 < Nz`) with `1 ≤ N` and `∀ k, Jvol e k ≠ 0`, `wallBoundaryOp` drops out and all eight
nonzero blocks take their pure skew-symmetric interior form with `(elemMassMatrix N (Jvol e))⁻¹`.
-/
theorem elemA_interior_eq_formula {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz}
    (he0 : e.1 ≠ 0) (heN : e.1 + 1 < Nz) (hJ : ∀ k, Jvol e k ≠ 0) :
    let invM := (elemMassMatrix N (Jvol e))⁻¹
    let S := gllSkewMatrix N
    let Bn := Matrix.diagonal (bdyNDiag Nz N n e)
    let Bnθ := Matrix.diagonal (bdyNThetaDiag Nz N n θ e)
    elemA11 N γdt = γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ∧
      elemA12 Nz N c₀ Jvol n α e = (1 / (2 * c₀)) • (invM * Bn * Matrix.diagonal (α e)) ∧
      elemA13 Nz N Jvol n e = (1 / 2 : ℝ) • (invM * S * Matrix.diagonal (n e)) ∧
      elemA22 Nz N γdt c₀ Jvol n θ α e =
        γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) +
          (1 / (2 * c₀)) • (invM * Bnθ * Matrix.diagonal (α e)) ∧
      elemA23 Nz N Jvol n θ e =
        (1 / 2 : ℝ) • (invM * S * Matrix.diagonal (fun m ↦ n e m * θ e m)) ∧
      elemA31 Nz N g e = Matrix.diagonal (g e) ∧
      elemA32 Nz N Jvol n α e =
        (1 / 2 : ℝ) • (invM * S * Matrix.diagonal (fun m ↦ n e m * α e m)) ∧
      elemA33 Nz N γdt c₀ Jvol n e =
        γdt⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + (c₀ / 2 : ℝ) • (invM * Bn) := by
  have hW : wallBoundaryOp Nz N e = 0 := wallBoundaryOp_interior he0 heN
  have hBm : bdyNMomDiag Nz N n e = bdyNDiag Nz N n e := by
    ext k
    simp [bdyNMomDiag_def, bdyNDiag_def, he0, heN]
  have hM := elemMassMatrix_inv_eq hN hJ
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp only [elemA12_def, hM]
  · simp only [elemA13_def, hM, hW, sub_zero]
  · simp only [elemA22_def, hM]
  · simp only [elemA23_def, hM, hW, sub_zero]
  · simp only [elemA32_def, hM, hW, add_zero]
  · simp only [elemA33_def, hM, hBm]

end ElementSystemMatrix

/-! ### 4. Sparsity, Diagonal, and LMARS Wall-Corner Properties -/

section SparsityAndWallCorners

/-- `𝒜_{11}` is diagonal. -/
theorem elemA11_isDiag (N : ℕ) (γdt : ℝ) : (elemA11 N γdt).IsDiag := by
  rw [elemA11_def]
  exact Matrix.isDiag_smul_one (Fin (N + 1)) γdt⁻¹

/-- `𝒜_{12}` is diagonal. -/
theorem elemA12_isDiag (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    (elemA12 Nz N c₀ Jvol n α e).IsDiag := by
  rw [elemA12_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact (Matrix.isDiag_diagonal _).smul _

/-- `𝒜_{22}` is diagonal. -/
theorem elemA22_isDiag (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    (elemA22 Nz N γdt c₀ Jvol n θ α e).IsDiag := by
  rw [elemA22_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact (Matrix.isDiag_smul_one (Fin (N + 1)) γdt⁻¹).add ((Matrix.isDiag_diagonal _).smul _)

/-- `𝒜_{31}` is diagonal. -/
theorem elemA31_isDiag (Nz N : ℕ) (g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    (elemA31 Nz N g e).IsDiag := by
  rw [elemA31_def]
  exact Matrix.isDiag_diagonal _

/-- `𝒜_{33}` is diagonal. -/
theorem elemA33_isDiag (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    (elemA33 Nz N γdt c₀ Jvol n e).IsDiag := by
  rw [elemA33_def, Matrix.diagonal_mul_diagonal]
  exact (Matrix.isDiag_smul_one (Fin (N + 1)) γdt⁻¹).add ((Matrix.isDiag_diagonal _).smul _)

/-- Diagonal entry formula for `𝒜_{11}`. -/
@[simp, grind =] lemma elemA11_diag (N : ℕ) (γdt : ℝ) (k : Fin (N + 1)) :
    elemA11 N γdt k k = γdt⁻¹ := by
  simp [elemA11_def]

/-- Diagonal entry formula for `𝒜_{12}`. -/
lemma elemA12_diag (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    elemA12 Nz N c₀ Jvol n α e k k =
      (1 / (2 * c₀)) * ((Jvol e k * gllRefWeights N k)⁻¹ * bdyNDiag Nz N n e k * α e k) := by
  simp [elemA12_def]

/-- Diagonal entry formula for `𝒜_{22}`. -/
lemma elemA22_diag (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    elemA22 Nz N γdt c₀ Jvol n θ α e k k =
      γdt⁻¹ +
        (1 / (2 * c₀)) *
          ((Jvol e k * gllRefWeights N k)⁻¹ * bdyNThetaDiag Nz N n θ e k * α e k) := by
  simp [elemA22_def]

/-- Diagonal entry formula for `𝒜_{31}`. -/
@[simp, grind =] lemma elemA31_diag (Nz N : ℕ) (g : Fin Nz → Fin (N + 1) → ℝ)
    (e : Fin Nz) (k : Fin (N + 1)) :
    elemA31 Nz N g e k k = g e k := by
  simp [elemA31_def]

/-- Diagonal entry formula for `𝒜_{33}`. -/
lemma elemA33_diag (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) (k : Fin (N + 1)) :
    elemA33 Nz N γdt c₀ Jvol n e k k =
      γdt⁻¹ + (c₀ / 2 : ℝ) * ((Jvol e k * gllRefWeights N k)⁻¹ * bdyNMomDiag Nz N n e k) := by
  simp [elemA33_def]

/-- At any element-interior LGL node (`k ≠ 0` and `k ≠ Fin.last N`), the diagonal entry of
`𝒜_{12}` vanishes. -/
theorem elemA12_diag_eq_zero_of_interior_node (Nz N : ℕ) (c₀ : ℝ)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    {k : Fin (N + 1)} (hk0 : k ≠ 0) (hkN : k ≠ Fin.last N) :
    elemA12 Nz N c₀ Jvol n α e k k = 0 := by
  rw [elemA12_diag, bdyNDiag_def]
  simp [hk0, hkN]

/-- At the physical bottom wall (`e.1 = 0`, `1 ≤ N`), the `(0, 0)` corner entry of `𝒜_{12}`
vanishes. -/
theorem elemA12_wallBottom_eq_zero {Nz N : ℕ} (hN : 1 ≤ N) (c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : e.1 = 0) :
    elemA12 Nz N c₀ Jvol n α e 0 0 = 0 := by
  rw [elemA12_diag, (wallCorner_bottom hN n θ he).1]
  ring

/-- At the physical top wall (`¬ e.1 + 1 < Nz`, `1 ≤ N`), the `(Fin.last N, Fin.last N)` corner
entry of `𝒜_{12}` vanishes. -/
theorem elemA12_wallTop_eq_zero {Nz N : ℕ} (hN : 1 ≤ N) (c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : ¬ e.1 + 1 < Nz) :
    elemA12 Nz N c₀ Jvol n α e (Fin.last N) (Fin.last N) = 0 := by
  rw [elemA12_diag, (wallCorner_top hN n θ he).1]
  ring

/-- At the physical bottom wall (`e.1 = 0`, `1 ≤ N`), the `(0, 0)` corner entry of `𝒜_{22}`
reduces to `(γdt)⁻¹`. -/
theorem elemA22_wallBottom_eq {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : e.1 = 0) :
    elemA22 Nz N γdt c₀ Jvol n θ α e 0 0 = γdt⁻¹ := by
  rw [elemA22_diag, (wallCorner_bottom hN n θ he).2.1]
  ring

/-- At the physical top wall (`¬ e.1 + 1 < Nz`, `1 ≤ N`), the `(Fin.last N, Fin.last N)` corner
entry of `𝒜_{22}` reduces to `(γdt)⁻¹`. -/
theorem elemA22_wallTop_eq {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : ¬ e.1 + 1 < Nz) :
    elemA22 Nz N γdt c₀ Jvol n θ α e (Fin.last N) (Fin.last N) = γdt⁻¹ := by
  rw [elemA22_diag, (wallCorner_top hN n θ he).2.1]
  ring

/-- At the physical bottom wall (`e.1 = 0`, `1 ≤ N`), the `(0, 0)` corner entry of `𝒜_{33}`
retains the wall-reflection damping `(γdt)⁻¹ + c₀ * n e 0 / (Jvol e 0 * ω₀)`. -/
theorem elemA33_wallBottom_eq {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : e.1 = 0) :
    elemA33 Nz N γdt c₀ Jvol n e 0 0 =
      γdt⁻¹ + c₀ * n e 0 / (Jvol e 0 * gllRefWeights N 0) := by
  rw [elemA33_diag, (wallCorner_bottom hN n θ he).2.2, div_eq_mul_inv]
  ring

/-- At the physical top wall (`¬ e.1 + 1 < Nz`, `1 ≤ N`), the `(Fin.last N, Fin.last N)` corner
entry of `𝒜_{33}` retains the wall-reflection damping
`(γdt)⁻¹ + c₀ * n e (Fin.last N) / (Jvol e (Fin.last N) * ω_N)`. -/
theorem elemA33_wallTop_eq {Nz N : ℕ} (hN : 1 ≤ N) (γdt c₀ : ℝ)
    (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz} (he : ¬ e.1 + 1 < Nz) :
    elemA33 Nz N γdt c₀ Jvol n e (Fin.last N) (Fin.last N) =
      γdt⁻¹ + c₀ * n e (Fin.last N) / (Jvol e (Fin.last N) * gllRefWeights N (Fin.last N)) := by
  rw [elemA33_diag, (wallCorner_top hN n θ he).2.2, div_eq_mul_inv]
  ring

/-- Every diagonal entry of the skew-symmetric LGL operator `gllSkewMatrix N` vanishes for
`1 ≤ N` (`Sᵀ = -S` over `ℝ`). -/
theorem gllSkewMatrix_diag_eq_zero {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    gllSkewMatrix N k k = 0 := by
  have h := congrFun (congrFun (gllSkewMatrix_transpose hN) k) k
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

/-- On any element-interior node (`k ≠ 0` and `k ≠ Fin.last N`), the diagonal entry of `𝒜_{13}`
vanishes (`1 ≤ N`). -/
theorem elemA13_diag_eq_zero_of_interior_node {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    {k : Fin (N + 1)} (hk0 : k ≠ 0) (hkN : k ≠ Fin.last N) :
    elemA13 Nz N Jvol n e k k = 0 := by
  simp only [elemA13_def, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.sub_apply, smul_eq_mul, gllSkewMatrix_diag_eq_zero hN k, wallBoundaryOp_apply,
    ↓reduceIte, hk0, hkN, false_and, ↓reduceIte, add_zero, sub_self, mul_zero, zero_mul]

/-- On any element-interior node (`k ≠ 0` and `k ≠ Fin.last N`), the diagonal entry of `𝒜_{23}`
vanishes (`1 ≤ N`). -/
theorem elemA23_diag_eq_zero_of_interior_node {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    {k : Fin (N + 1)} (hk0 : k ≠ 0) (hkN : k ≠ Fin.last N) :
    elemA23 Nz N Jvol n θ e k k = 0 := by
  simp only [elemA23_def, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.sub_apply, smul_eq_mul, gllSkewMatrix_diag_eq_zero hN k, wallBoundaryOp_apply,
    ↓reduceIte, hk0, hkN, false_and, ↓reduceIte, add_zero, sub_self, mul_zero, zero_mul]

/-- On any element-interior node (`k ≠ 0` and `k ≠ Fin.last N`), the diagonal entry of `𝒜_{32}`
vanishes (`1 ≤ N`). -/
theorem elemA32_diag_eq_zero_of_interior_node {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    {k : Fin (N + 1)} (hk0 : k ≠ 0) (hkN : k ≠ Fin.last N) :
    elemA32 Nz N Jvol n α e k k = 0 := by
  simp only [elemA32_def, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, smul_eq_mul, gllSkewMatrix_diag_eq_zero hN k, wallBoundaryOp_apply,
    ↓reduceIte, hk0, hkN, false_and, ↓reduceIte, add_zero, mul_zero, zero_mul]

/-- For an interior element (`e.1 ≠ 0` and `e.1 + 1 < Nz`, `1 ≤ N`), every diagonal entry of
`𝒜_{13}` vanishes. -/
theorem elemA13_diag_eq_zero_of_interior_elem {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol n : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz}
    (he0 : e.1 ≠ 0) (heN : e.1 + 1 < Nz) (k : Fin (N + 1)) :
    elemA13 Nz N Jvol n e k k = 0 := by
  simp only [elemA13_def, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, gllSkewMatrix_diag_eq_zero hN k, wallBoundaryOp_interior he0 heN,
    sub_zero, mul_zero, zero_mul]

/-- For an interior element (`e.1 ≠ 0` and `e.1 + 1 < Nz`, `1 ≤ N`), every diagonal entry of
`𝒜_{23}` vanishes. -/
theorem elemA23_diag_eq_zero_of_interior_elem {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol n θ : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz}
    (he0 : e.1 ≠ 0) (heN : e.1 + 1 < Nz) (k : Fin (N + 1)) :
    elemA23 Nz N Jvol n θ e k k = 0 := by
  simp only [elemA23_def, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, gllSkewMatrix_diag_eq_zero hN k, wallBoundaryOp_interior he0 heN,
    sub_zero, mul_zero, zero_mul]

/-- For an interior element (`e.1 ≠ 0` and `e.1 + 1 < Nz`, `1 ≤ N`), every diagonal entry of
`𝒜_{32}` vanishes. -/
theorem elemA32_diag_eq_zero_of_interior_elem {Nz N : ℕ} (hN : 1 ≤ N)
    (Jvol n α : Fin Nz → Fin (N + 1) → ℝ) {e : Fin Nz}
    (he0 : e.1 ≠ 0) (heN : e.1 + 1 < Nz) (k : Fin (N + 1)) :
    elemA32 Nz N Jvol n α e k k = 0 := by
  simp only [elemA32_def, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, gllSkewMatrix_diag_eq_zero hN k, wallBoundaryOp_interior he0 heN,
    add_zero, mul_zero, zero_mul]

end SparsityAndWallCorners

/-! ### 5. Analytic 2×2 Upper-Triangular Local Schur Elimination -/

section AnalyticLocalSchur

/-- **Analytic local Schur complement** of a 3×3 block matrix with `A₂₁ = 0` on potentially
distinct index types `m₁, m₂, m₃`:
`S_e = A₃₃ - (A₃₁ * A₁₁⁻¹ * A₁₃ + A₃₂ * A₂₂⁻¹ * A₂₃ - A₃₁ * A₁₁⁻¹ * A₁₂ * A₂₂⁻¹ * A₂₃)`. -/
noncomputable def upperTriLocalSchur {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (A₁₁ : Matrix m₁ m₁ ℝ) (A₁₂ : Matrix m₁ m₂ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ)
    (A₂₂ : Matrix m₂ m₂ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ) :
    Matrix m₃ m₃ ℝ :=
  A₃₃ - (A₃₁ * A₁₁⁻¹ * A₁₃ + A₃₂ * A₂₂⁻¹ * A₂₃ - A₃₁ * A₁₁⁻¹ * A₁₂ * A₂₂⁻¹ * A₂₃)

lemma upperTriLocalSchur_def {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (A₁₁ : Matrix m₁ m₁ ℝ) (A₁₂ : Matrix m₁ m₂ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ)
    (A₂₂ : Matrix m₂ m₂ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ) :
    upperTriLocalSchur A₁₁ A₁₂ A₁₃ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      A₃₃ - (A₃₁ * A₁₁⁻¹ * A₁₃ + A₃₂ * A₂₂⁻¹ * A₂₃ - A₃₁ * A₁₁⁻¹ * A₁₂ * A₂₂⁻¹ * A₂₃) := by
  rfl

/-- When `A₁₂ = 0` (as in two-sided interface condensation), `upperTriLocalSchur` reduces to
`A₃₃ - A₃₁ * A₁₁⁻¹ * A₁₃ - A₃₂ * A₂₂⁻¹ * A₂₃`. -/
theorem upperTriLocalSchur_eq_of_A12_zero {m₁ m₂ m₃ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (A₁₁ : Matrix m₁ m₁ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ)
    (A₂₂ : Matrix m₂ m₂ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ) :
    upperTriLocalSchur A₁₁ 0 A₁₃ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      A₃₃ - A₃₁ * A₁₁⁻¹ * A₁₃ - A₃₂ * A₂₂⁻¹ * A₂₃ := by
  rw [upperTriLocalSchur_def]
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  abel

private lemma fromBlocks3_upperTri21_schur_eq {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {A₁₁ : Matrix m₁ m₁ ℝ} {A₂₂ : Matrix m₂ m₂ ℝ}
    (h₁ : IsUnit A₁₁) (h₂ : IsUnit A₂₂)
    (A₁₂ : Matrix m₁ m₂ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ) :
    A₃₃ - Matrix.fromCols A₃₁ A₃₂ *
        (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)⁻¹ * Matrix.fromRows A₁₃ A₂₃ =
      upperTriLocalSchur A₁₁ A₁₂ A₁₃ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ := by
  rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A₁₁ A₁₂ A₂₂ ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩,
    upperTriLocalSchur_def]
  congr 1
  have hblk :
      Matrix.fromCols A₃₁ A₃₂ *
          Matrix.fromBlocks A₁₁⁻¹ (-(A₁₁⁻¹ * A₁₂ * A₂₂⁻¹)) 0 A₂₂⁻¹ *
          Matrix.fromRows A₁₃ A₂₃ =
        A₃₁ * A₁₁⁻¹ * A₁₃ + A₃₂ * A₂₂⁻¹ * A₂₃ +
          A₃₁ * (-(A₁₁⁻¹ * A₁₂ * A₂₂⁻¹)) * A₂₃ := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.add_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    simp only [add_mul, Finset.sum_add_distrib]
    abel
  rw [hblk, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

/-- A 3×3 block matrix with `A₂₁ = 0` and invertible `A₁₁`, `A₂₂` is a unit if and only if its
analytic local Schur complement `upperTriLocalSchur` is a unit. -/
theorem isUnit_fromBlocks3_upperTri21_iff {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    {A₁₁ : Matrix m₁ m₁ ℝ} {A₂₂ : Matrix m₂ m₂ ℝ}
    (h₁ : IsUnit A₁₁) (h₂ : IsUnit A₂₂)
    (A₁₂ : Matrix m₁ m₂ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ) :
    IsUnit (Matrix.fromBlocks3 A₁₁ A₁₂ A₁₃ 0 A₂₂ A₂₃ A₃₁ A₃₂ A₃₃) ↔
      IsUnit (upperTriLocalSchur A₁₁ A₁₂ A₁₃ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃) := by
  have hL : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨h₁, h₂⟩
  cases hL.nonempty_invertible
  rw [Matrix.fromBlocks3_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv,
    fromBlocks3_upperTri21_schur_eq h₁ h₂ A₁₂ A₁₃ A₂₃ A₃₁ A₃₂ A₃₃]

/-- Determinant formula for a 3×3 block matrix with `A₂₁ = 0` and invertible `A₁₁`, `A₂₂`. -/
theorem det_fromBlocks3_upperTri21 {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq m₃]
    {A₁₁ : Matrix m₁ m₁ ℝ} {A₂₂ : Matrix m₂ m₂ ℝ}
    (h₁ : IsUnit A₁₁) (h₂ : IsUnit A₂₂)
    (A₁₂ : Matrix m₁ m₂ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ) :
    (Matrix.fromBlocks3 A₁₁ A₁₂ A₁₃ 0 A₂₂ A₂₃ A₃₁ A₃₂ A₃₃).det =
      A₁₁.det * A₂₂.det * (upperTriLocalSchur A₁₁ A₁₂ A₁₃ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃).det := by
  have hL : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨h₁, h₂⟩
  cases hL.nonempty_invertible
  rw [Matrix.fromBlocks3_def, Matrix.det_fromBlocks₁₁, Matrix.det_fromBlocks_zero₂₁,
    Matrix.invOf_eq_nonsing_inv,
    fromBlocks3_upperTri21_schur_eq h₁ h₂ A₁₂ A₁₃ A₂₃ A₃₁ A₃₂ A₃₃]

/-- **Analytic 3-block local Schur elimination and back-substitution**: for a 3×3 block system
with `A₂₁ = 0` and invertible `A₁₁`, `A₂₂`, solving `M *ᵥ vec3 x₁ x₂ x₃ = vec3 f₁ f₂ f₃` is
equivalent to solving the reduced Schur system for `x₃` and recovering `x₂` and `x₁` by
explicit upper-triangular back-substitution. -/
theorem fromBlocks3_upperTri21_solve_iff {m₁ m₂ m₃ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype m₃]
    [DecidableEq m₁] [DecidableEq m₂]
    {A₁₁ : Matrix m₁ m₁ ℝ} {A₂₂ : Matrix m₂ m₂ ℝ}
    (h₁ : IsUnit A₁₁) (h₂ : IsUnit A₂₂)
    (A₁₂ : Matrix m₁ m₂ ℝ) (A₁₃ : Matrix m₁ m₃ ℝ) (A₂₃ : Matrix m₂ m₃ ℝ)
    (A₃₁ : Matrix m₃ m₁ ℝ) (A₃₂ : Matrix m₃ m₂ ℝ) (A₃₃ : Matrix m₃ m₃ ℝ)
    (x₁ : m₁ → ℝ) (x₂ : m₂ → ℝ) (x₃ : m₃ → ℝ)
    (f₁ : m₁ → ℝ) (f₂ : m₂ → ℝ) (f₃ : m₃ → ℝ) :
    Matrix.fromBlocks3 A₁₁ A₁₂ A₁₃ 0 A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ Matrix.vec3 x₁ x₂ x₃ =
        Matrix.vec3 f₁ f₂ f₃ ↔
      upperTriLocalSchur A₁₁ A₁₂ A₁₃ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ x₃ =
        f₃ - A₃₁ *ᵥ (A₁₁⁻¹ *ᵥ (f₁ - A₁₂ *ᵥ (A₂₂⁻¹ *ᵥ f₂))) - A₃₂ *ᵥ (A₂₂⁻¹ *ᵥ f₂) ∧
      x₂ = A₂₂⁻¹ *ᵥ (f₂ - A₂₃ *ᵥ x₃) ∧
      x₁ = A₁₁⁻¹ *ᵥ (f₁ - A₁₂ *ᵥ x₂ - A₁₃ *ᵥ x₃) := by
  have hL : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨h₁, h₂⟩
  rw [Matrix.fromBlocks3_def, Matrix.vec3_def, Matrix.vec3_def,
    schurSystem_solve_iff_of_isUnit hL,
    fromBlocks3_upperTri21_schur_eq h₁ h₂ A₁₂ A₁₃ A₂₃ A₃₁ A₃₂ A₃₃]
  have hinvL :
      (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)⁻¹ =
        Matrix.fromBlocks A₁₁⁻¹ (-(A₁₁⁻¹ * A₁₂ * A₂₂⁻¹)) 0 A₂₂⁻¹ :=
    Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A₁₁ A₁₂ A₂₂ ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
  have hCinvf :
      Matrix.fromCols A₃₁ A₃₂ *ᵥ ((Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)⁻¹ *ᵥ Sum.elim f₁ f₂) =
        A₃₁ *ᵥ (A₁₁⁻¹ *ᵥ (f₁ - A₁₂ *ᵥ (A₂₂⁻¹ *ᵥ f₂))) + A₃₂ *ᵥ (A₂₂⁻¹ *ᵥ f₂) := by
    rw [hinvL, Matrix.fromBlocks_mulVec]
    have h1 : Sum.elim f₁ f₂ ∘ Sum.inl = f₁ := rfl
    have h2 : Sum.elim f₁ f₂ ∘ Sum.inr = f₂ := rfl
    rw [h1, h2, Matrix.zero_mulVec, zero_add, Matrix.fromCols_mulVec_sumElim]
    congr 1
    simp only [Matrix.neg_mulVec, ← sub_eq_add_neg, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hback :
      Sum.elim x₁ x₂ =
        (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)⁻¹ *ᵥ
          (Sum.elim f₁ f₂ - Matrix.fromRows A₁₃ A₂₃ *ᵥ x₃) ↔
        x₂ = A₂₂⁻¹ *ᵥ (f₂ - A₂₃ *ᵥ x₃) ∧ x₁ = A₁₁⁻¹ *ᵥ (f₁ - A₁₂ *ᵥ x₂ - A₁₃ *ᵥ x₃) := by
    rw [hinvL, Matrix.fromRows_mulVec]
    have hsub :
        Sum.elim f₁ f₂ - Sum.elim (A₁₃ *ᵥ x₃) (A₂₃ *ᵥ x₃) =
          Sum.elim (f₁ - A₁₃ *ᵥ x₃) (f₂ - A₂₃ *ᵥ x₃) := by
      ext (i | j) <;> rfl
    rw [hsub, Matrix.fromBlocks_mulVec]
    have hl : Sum.elim (f₁ - A₁₃ *ᵥ x₃) (f₂ - A₂₃ *ᵥ x₃) ∘ Sum.inl = f₁ - A₁₃ *ᵥ x₃ := rfl
    have hr : Sum.elim (f₁ - A₁₃ *ᵥ x₃) (f₂ - A₂₃ *ᵥ x₃) ∘ Sum.inr = f₂ - A₂₃ *ᵥ x₃ := rfl
    rw [hl, hr, Matrix.zero_mulVec, zero_add]
    have helim :
        Sum.elim x₁ x₂ =
          Sum.elim
            (A₁₁⁻¹ *ᵥ (f₁ - A₁₃ *ᵥ x₃) + -(A₁₁⁻¹ * A₁₂ * A₂₂⁻¹) *ᵥ (f₂ - A₂₃ *ᵥ x₃))
            (A₂₂⁻¹ *ᵥ (f₂ - A₂₃ *ᵥ x₃)) ↔
          x₁ = A₁₁⁻¹ *ᵥ (f₁ - A₁₃ *ᵥ x₃) + -(A₁₁⁻¹ * A₁₂ * A₂₂⁻¹) *ᵥ (f₂ - A₂₃ *ᵥ x₃) ∧
          x₂ = A₂₂⁻¹ *ᵥ (f₂ - A₂₃ *ᵥ x₃) := by
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx1, hx2⟩ ↦ by rw [hx1, hx2]⟩
      · ext i; exact congrFun h (Sum.inl i)
      · ext j; exact congrFun h (Sum.inr j)
    rw [helim, and_comm]
    refine and_congr_right fun hx2 ↦ ?_
    simp only [hx2, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mul,
      neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg]
    abel
  rw [hCinvf, ← sub_sub, hback]

/-- Local Schur complement `𝒮_e` of the full elemental system matrix `𝒜_e` after analytically
eliminating `ρ` and `ρθ`. -/
noncomputable def localSchurComplement (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  upperTriLocalSchur
    (elemA11 N γdt) (elemA12 Nz N c₀ Jvol n α e) (elemA13 Nz N Jvol n e)
    (elemA22 Nz N γdt c₀ Jvol n θ α e) (elemA23 Nz N Jvol n θ e)
    (elemA31 Nz N g e) (elemA32 Nz N Jvol n α e) (elemA33 Nz N γdt c₀ Jvol n e)

lemma localSchurComplement_def (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz) :
    localSchurComplement Nz N γdt c₀ Jvol n θ α g e =
      upperTriLocalSchur
        (elemA11 N γdt) (elemA12 Nz N c₀ Jvol n α e) (elemA13 Nz N Jvol n e)
        (elemA22 Nz N γdt c₀ Jvol n θ α e) (elemA23 Nz N Jvol n θ e)
        (elemA31 Nz N g e) (elemA32 Nz N Jvol n α e) (elemA33 Nz N γdt c₀ Jvol n e) := by rfl

/-- Explicit inverse `(𝒜_{11})⁻¹ = γdt • I`. -/
theorem elemA11_inv (N : ℕ) (γdt : ℝ) :
    (elemA11 N γdt)⁻¹ = γdt • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
  by_cases hγ : γdt = 0
  · subst hγ
    rw [elemA11_def]
    simp
  · apply Matrix.inv_eq_left_inv
    rw [elemA11_def, smul_mul_smul_comm, mul_inv_cancel₀ hγ, one_smul, Matrix.one_mul]

/-- Explicit inverse `(𝒜_{22})⁻¹` as the diagonal matrix of reciprocal diagonal entries
when every diagonal entry `elemA22 ... k k` is nonzero. -/
theorem elemA22_inv (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (hdiag : ∀ k, elemA22 Nz N γdt c₀ Jvol n θ α e k k ≠ 0) :
    (elemA22 Nz N γdt c₀ Jvol n θ α e)⁻¹ =
      Matrix.diagonal fun k ↦ (elemA22 Nz N γdt c₀ Jvol n θ α e k k)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext k m
  simp only [Matrix.diagonal_mul, Matrix.one_apply]
  by_cases hkm : k = m
  · subst hkm; simp [inv_mul_cancel₀ (hdiag k)]
  · simp [elemA22_isDiag Nz N γdt c₀ Jvol n θ α e hkm, hkm]

/-- `𝒜_{11} = (γdt)⁻¹ I` is invertible whenever `γdt ≠ 0`. -/
theorem elemA11_isUnit (N : ℕ) {γdt : ℝ} (hγ : γdt ≠ 0) :
    IsUnit (elemA11 N γdt) := by
  refine isUnit_iff_exists_inv.mpr ⟨γdt • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ), ?_⟩
  rw [elemA11_def, smul_mul_smul_comm, inv_mul_cancel₀ hγ, one_smul, Matrix.one_mul]

/-- `𝒜_{22}` is invertible whenever every diagonal entry `elemA22 ... k k` is nonzero. -/
theorem elemA22_isUnit (Nz N : ℕ) (γdt c₀ : ℝ)
    (Jvol n θ α : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (hdiag : ∀ k, elemA22 Nz N γdt c₀ Jvol n θ α e k k ≠ 0) :
    IsUnit (elemA22 Nz N γdt c₀ Jvol n θ α e) := by
  have hmat : elemA22 Nz N γdt c₀ Jvol n θ α e =
      Matrix.diagonal fun k ↦ elemA22 Nz N γdt c₀ Jvol n θ α e k k := by
    ext k m
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [elemA22_isDiag Nz N γdt c₀ Jvol n θ α e hkm, Matrix.diagonal_apply_ne _ hkm]
  rw [hmat, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun k ↦ isUnit_iff_ne_zero.mpr (hdiag k)

/-- `elemSystemMatrix` is invertible if and only if `localSchurComplement` is invertible
(under `γdt ≠ 0` and nonzero diagonal entries of `𝒜_{22}`). -/
theorem elemSystemMatrix_isUnit_iff_localSchur (Nz N : ℕ) {γdt : ℝ} (hγ : γdt ≠ 0) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (h22 : ∀ k, elemA22 Nz N γdt c₀ Jvol n θ α e k k ≠ 0) :
    IsUnit (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e) ↔
      IsUnit (localSchurComplement Nz N γdt c₀ Jvol n θ α g e) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (elemGroupedEquiv N),
    ← Matrix.isUnit_iff_isUnit_det, elemSystemMatrix_reindex_eq_fromBlocks3,
    isUnit_fromBlocks3_upperTri21_iff (elemA11_isUnit N hγ)
      (elemA22_isUnit Nz N γdt c₀ Jvol n θ α e h22),
    ← localSchurComplement_def]

/-- **Elemental linear system elimination**: solving `𝒜_e *ᵥ u = f` on `Fin 3 × Fin (N + 1)`
is equivalent to solving the reduced vertical-momentum Schur system `𝒮_e *ᵥ u_{ρw̃} = rhs` and
recovering `u_{ρθ}` and `u_ρ` analytically. -/
theorem elemSystemMatrix_solve_iff_localSchur (Nz N : ℕ) {γdt : ℝ} (hγ : γdt ≠ 0) (c₀ : ℝ)
    (Jvol n θ α g : Fin Nz → Fin (N + 1) → ℝ) (e : Fin Nz)
    (h22 : ∀ k, elemA22 Nz N γdt c₀ Jvol n θ α e k k ≠ 0)
    (u f : (Fin 3 × Fin (N + 1)) → ℝ) :
    elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e *ᵥ u = f ↔
      let A₁₂ := elemA12 Nz N c₀ Jvol n α e
      let A₁₃ := elemA13 Nz N Jvol n e
      let A₂₂ := elemA22 Nz N γdt c₀ Jvol n θ α e
      let A₂₃ := elemA23 Nz N Jvol n θ e
      let A₃₁ := elemA31 Nz N g e
      let A₃₂ := elemA32 Nz N Jvol n α e
      let u₁ : Fin (N + 1) → ℝ := fun k ↦ u (0, k)
      let u₂ : Fin (N + 1) → ℝ := fun k ↦ u (1, k)
      let u₃ : Fin (N + 1) → ℝ := fun k ↦ u (2, k)
      let f₁ : Fin (N + 1) → ℝ := fun k ↦ f (0, k)
      let f₂ : Fin (N + 1) → ℝ := fun k ↦ f (1, k)
      let f₃ : Fin (N + 1) → ℝ := fun k ↦ f (2, k)
      localSchurComplement Nz N γdt c₀ Jvol n θ α g e *ᵥ u₃ =
        f₃ - A₃₁ *ᵥ (γdt • (f₁ - A₁₂ *ᵥ (A₂₂⁻¹ *ᵥ f₂))) - A₃₂ *ᵥ (A₂₂⁻¹ *ᵥ f₂) ∧
      u₂ = A₂₂⁻¹ *ᵥ (f₂ - A₂₃ *ᵥ u₃) ∧
      u₁ = γdt • (f₁ - A₁₂ *ᵥ u₂ - A₁₃ *ᵥ u₃) := by
  let A₁₂ := elemA12 Nz N c₀ Jvol n α e
  let A₁₃ := elemA13 Nz N Jvol n e
  let A₂₂ := elemA22 Nz N γdt c₀ Jvol n θ α e
  let A₂₃ := elemA23 Nz N Jvol n θ e
  let A₃₁ := elemA31 Nz N g e
  let A₃₂ := elemA32 Nz N Jvol n α e
  let u₁ : Fin (N + 1) → ℝ := fun k ↦ u (0, k)
  let u₂ : Fin (N + 1) → ℝ := fun k ↦ u (1, k)
  let u₃ : Fin (N + 1) → ℝ := fun k ↦ u (2, k)
  let f₁ : Fin (N + 1) → ℝ := fun k ↦ f (0, k)
  let f₂ : Fin (N + 1) → ℝ := fun k ↦ f (1, k)
  let f₃ : Fin (N + 1) → ℝ := fun k ↦ f (2, k)
  dsimp only
  let σ := elemGroupedEquiv N
  have hu : u = Matrix.vec3 u₁ u₂ u₃ ∘ σ := by
    ext ⟨v, k⟩
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      simp [σ, u₁, u₂, u₃]
  have hf : f = Matrix.vec3 f₁ f₂ f₃ ∘ σ := by
    ext ⟨v, k⟩
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
      simp [σ, f₁, f₂, f₃]
  have hre :
      elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e *ᵥ (Matrix.vec3 u₁ u₂ u₃ ∘ σ) =
          Matrix.vec3 f₁ f₂ f₃ ∘ σ ↔
        (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e).reindex σ σ *ᵥ Matrix.vec3 u₁ u₂ u₃ =
          Matrix.vec3 f₁ f₂ f₃ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i
      have hi :
          ∑ j : Fin 3 × Fin (N + 1),
              elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e (σ.symm i) j *
                Matrix.vec3 u₁ u₂ u₃ (σ j) =
            Matrix.vec3 f₁ f₂ f₃ i := by
        simpa [Matrix.mulVec, dotProduct, σ.apply_symm_apply] using congrFun h (σ.symm i)
      simpa [Matrix.mulVec, dotProduct, Matrix.reindex_apply] using
        (Equiv.sum_comp σ.symm fun j ↦
          elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e (σ.symm i) j *
            Matrix.vec3 u₁ u₂ u₃ (σ j)).trans hi
    · ext p
      have hp :
          ∑ j : (Fin (N + 1) ⊕ Fin (N + 1)) ⊕ Fin (N + 1),
              (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e).reindex σ σ (σ p) j *
                Matrix.vec3 u₁ u₂ u₃ j =
            Matrix.vec3 f₁ f₂ f₃ (σ p) := congrFun h (σ p)
      have hsum :
          ∑ j : (Fin (N + 1) ⊕ Fin (N + 1)) ⊕ Fin (N + 1),
              (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e).reindex σ σ (σ p) j *
                Matrix.vec3 u₁ u₂ u₃ j =
            ∑ q : Fin 3 × Fin (N + 1),
              elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e p q * Matrix.vec3 u₁ u₂ u₃ (σ q) := by
        simpa [Matrix.reindex_apply, σ.symm_apply_apply] using
          Equiv.sum_comp σ.symm fun q ↦
            (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e).reindex σ σ (σ p) (σ q) *
              Matrix.vec3 u₁ u₂ u₃ (σ q)
      exact hsum.symm.trans hp
  conv_lhs => rw [hu, hf, hre, elemSystemMatrix_reindex_eq_fromBlocks3]
  rw [fromBlocks3_upperTri21_solve_iff (elemA11_isUnit N hγ)
      (elemA22_isUnit Nz N γdt c₀ Jvol n θ α e h22),
    ← localSchurComplement_def, elemA11_inv, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end AnalyticLocalSchur

/-! ### 6. Concrete Non-Vacuity Witness (`Nz = 3`, `e = 1`, `N = 1`) -/

section Witness

private lemma gllRefWeights_one_eq_one (k : Fin 2) : gllRefWeights 1 k = 1 := by
  have hsbp := gll_sbp_identity_one
  have hsum : gllRefWeights 1 0 + gllRefWeights 1 1 = 2 := by
    simpa [Fin.sum_univ_two] using sum_gllRefWeights (N := 1) le_rfl
  have h00 : (stiffnessMatrix (gllRefWeights 1) (gllDiffMatrix 1) +
      (stiffnessMatrix (gllRefWeights 1) (gllDiffMatrix 1))ᵀ) 0 0 =
      sbpBoundaryOp 2 0 0 := congrFun (congrFun hsbp 0) 0
  have h11 : (stiffnessMatrix (gllRefWeights 1) (gllDiffMatrix 1) +
      (stiffnessMatrix (gllRefWeights 1) (gllDiffMatrix 1))ᵀ) 1 1 =
      sbpBoundaryOp 2 1 1 := congrFun (congrFun hsbp 1) 1
  have hrow0 : gllDiffMatrix 1 0 0 + gllDiffMatrix 1 0 1 = 0 := by
    simpa [Fin.sum_univ_two] using sum_gllDiffMatrix_row 1 0
  have hrow1 : gllDiffMatrix 1 1 0 + gllDiffMatrix 1 1 1 = 0 := by
    simpa [Fin.sum_univ_two] using sum_gllDiffMatrix_row 1 1
  have hm0 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) 0
  have hm1 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) 1
  have hlast : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) le_rfl
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X,
    Polynomial.derivative_X, Polynomial.eval_one] at hm0 hm1
  rw [Fin.sum_univ_two, gllRefNodes_zero 1, hlast] at hm0 hm1
  have hd00 : gllDiffMatrix 1 0 0 = -(1 / 2 : ℝ) := by linarith
  have hd11 : gllDiffMatrix 1 1 1 = 1 / 2 := by linarith
  simp only [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 2), ↓reduceIte,
    Fin.val_zero, Fin.val_one, hd00, hd11] at h00 h11
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;> linarith

private lemma gllSkewMatrix_one_00 : gllSkewMatrix 1 0 0 = 0 :=
  gllSkewMatrix_diag_eq_zero (N := 1) le_rfl 0

private lemma gllSkewMatrix_one_11 : gllSkewMatrix 1 1 1 = 0 :=
  gllSkewMatrix_diag_eq_zero (N := 1) le_rfl 1

private lemma gllSkewMatrix_one_01 : gllSkewMatrix 1 0 1 = 1 := by
  have hm0 := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) 0
  have hrow0 : gllDiffMatrix 1 0 0 + gllDiffMatrix 1 0 1 = 0 := by
    simpa [Fin.sum_univ_two] using sum_gllDiffMatrix_row 1 0
  have hlast : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) le_rfl
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_X,
    Polynomial.derivative_X, Polynomial.eval_one] at hm0
  rw [Fin.sum_univ_two, gllRefNodes_zero 1, hlast] at hm0
  have hd01 : gllDiffMatrix 1 0 1 = 1 / 2 := by linarith
  simp only [gllSkewMatrix_apply, sbpSkewMatrix_apply, stiffnessMatrix_apply,
    gllRefWeights_one_eq_one 0, hd01,
    sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 2)]
  norm_num

private lemma gllSkewMatrix_one_10 : gllSkewMatrix 1 1 0 = -1 := by
  have h := congrFun (congrFun (gllSkewMatrix_transpose (P := 1) le_rfl) 1) 0
  rw [Matrix.transpose_apply, Matrix.neg_apply, gllSkewMatrix_one_01] at h
  linarith

/-- **Concrete non-vacuity witness (`Nz = 3`, interior element `e = 1`, `N = 1`)**:
for a 3-element column with `N = 1` (two GLL nodes per element), unit metric/thermodynamic
profiles `Jvol = n = θ = α = g = 1`, `γdt = 1`, and `c₀ = 1`, the skew-symmetric LGL operator
`gllSkewMatrix 1` is nonzero (`S 0 1 = 1`), `elemA11`, `elemA22`, `localSchurComplement`, and
`elemSystemMatrix` are all units, and `localSchurComplement` equals
`!![5 / 3, -1 / 3; 1 / 3, 5 / 3]`. -/
theorem exists_elemSystemMatrix_localSchur_isUnit :
    let Nz := 3
    let N := 1
    let γdt : ℝ := 1
    let c₀ : ℝ := 1
    let Jvol : Fin Nz → Fin (N + 1) → ℝ := fun _ _ ↦ 1
    let n : Fin Nz → Fin (N + 1) → ℝ := fun _ _ ↦ 1
    let θ : Fin Nz → Fin (N + 1) → ℝ := fun _ _ ↦ 1
    let α : Fin Nz → Fin (N + 1) → ℝ := fun _ _ ↦ 1
    let g : Fin Nz → Fin (N + 1) → ℝ := fun _ _ ↦ 1
    let e : Fin Nz := ⟨1, by decide⟩
    gllSkewMatrix N ≠ 0 ∧
      IsUnit (elemA11 N γdt) ∧
      IsUnit (elemA22 Nz N γdt c₀ Jvol n θ α e) ∧
      localSchurComplement Nz N γdt c₀ Jvol n θ α g e =
        !![(5 / 3 : ℝ), -(1 / 3 : ℝ); (1 / 3 : ℝ), (5 / 3 : ℝ)] ∧
      IsUnit (localSchurComplement Nz N γdt c₀ Jvol n θ α g e) ∧
      IsUnit (elemSystemMatrix Nz N γdt c₀ Jvol n θ α g e) := by
  dsimp only
  let Jvol : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  let n : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  let θ : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  let α : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  let g : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
  let e : Fin 3 := ⟨1, by decide⟩
  have hS_ne : gllSkewMatrix 1 ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [gllSkewMatrix_one_01] at h01
    norm_num at h01
  have hS_mat : gllSkewMatrix 1 = !![(0 : ℝ), 1; -1, 0] := by
    ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · exact gllSkewMatrix_one_00
    · exact gllSkewMatrix_one_01
    · exact gllSkewMatrix_one_10
    · exact gllSkewMatrix_one_11
  have h11 : IsUnit (elemA11 1 1) := elemA11_isUnit 1 (by norm_num : (1 : ℝ) ≠ 0)
  have h22_diag : ∀ k : Fin 2, elemA22 3 1 1 1 Jvol n θ α e k k = 3 / 2 := by
    intro k
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp only [elemA22_diag, bdyNThetaDiag_def, twoPointAvg_def, gllRefWeights_one_eq_one,
        Jvol, n, θ, α, e] <;>
      norm_num
  have h22_ne : ∀ k : Fin 2, elemA22 3 1 1 1 Jvol n θ α e k k ≠ 0 := fun k ↦ by
    rw [h22_diag k]
    norm_num
  have h22 : IsUnit (elemA22 3 1 1 1 Jvol n θ α e) :=
    elemA22_isUnit 3 1 1 1 Jvol n θ α e h22_ne
  have hSchur_eq :
      localSchurComplement 3 1 1 1 Jvol n θ α g e =
        !![(5 / 3 : ℝ), -(1 / 3 : ℝ); (1 / 3 : ℝ), (5 / 3 : ℝ)] := by
    rw [localSchurComplement_def, upperTriLocalSchur_def, elemA11_inv,
      elemA22_inv 3 1 1 1 Jvol n θ α e h22_ne,
      elemA12_def, elemA13_def, elemA23_def, elemA31_def, elemA32_def, elemA33_def,
      hS_mat, wallBoundaryOp_interior (by decide : e.1 ≠ 0) (by decide : e.1 + 1 < 3),
      sub_zero, add_zero]
    ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    all_goals
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul,
        h22_diag, bdyNDiag_def, bdyNMomDiag_def, gllRefWeights_one_eq_one,
        Jvol, n, θ, α, g, e]
      simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one]
      norm_num
  have hSchur_unit : IsUnit (localSchurComplement 3 1 1 1 Jvol n θ α g e) := by
    rw [hSchur_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  have hSys_unit : IsUnit (elemSystemMatrix 3 1 1 1 Jvol n θ α g e) :=
    (elemSystemMatrix_isUnit_iff_localSchur 3 1 (by norm_num : (1 : ℝ) ≠ 0) 1
      Jvol n θ α g e h22_ne).mpr hSchur_unit
  exact ⟨hS_ne, h11, h22, hSchur_eq, hSchur_unit, hSys_unit⟩

end Witness

end Papers.arxiv_2610_15775
