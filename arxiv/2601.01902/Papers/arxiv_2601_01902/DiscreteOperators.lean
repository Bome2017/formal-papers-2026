module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Semi-Discrete 1D Maxwell System, Discrete Energy Conservation, and Skew-Symmetric Stencils

Formalization of Section 2 (`sec:stencils`, eqs. (2.4)–(2.7), Proposition 2.1, and Corollary 2.2)
and the skew-adjointness constraint matrix `C w = 0` from Section 3.2 of Victory C. Obieke and
Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy Data
for Maxwell's Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`). Standing grid
conventions such as nonzero grid spacing (`dx ≠ 0`) and non-aliasing stencil width
(`2 * R + 1 ≤ N`) are made explicit on converse characterizations that require them, with sharpness
witnesses at the end of the module.

## Main declarations

* **Grid discretization**: `Papers.arxiv_2601_01902.gridStep`,
  `Papers.arxiv_2601_01902.gridPoint`, positivity and interval membership lemmas
  (`Papers.arxiv_2601_01902.gridStep_pos`, `Papers.arxiv_2601_01902.gridPoint_mem_Ico`).
* **Stencil index geometry**: `Papers.arxiv_2601_01902.StencilIdx`,
  `Papers.arxiv_2601_01902.stencilZero`, `Papers.arxiv_2601_01902.stencilNeg`,
  `Papers.arxiv_2601_01902.stencilOfNat`, `Papers.arxiv_2601_01902.stencilNegNat`,
  `Papers.arxiv_2601_01902.stencilEquivFin`, `Papers.arxiv_2601_01902.card_stencilIdx`,
  `Papers.arxiv_2601_01902.stencilIdxToZMod`, and
  `Papers.arxiv_2601_01902.stencilIdxToZMod_injective`.
* **Periodic convolution operators and matrices (`\eqref{eq:stencil}`)**:
  `Papers.arxiv_2601_01902.convOp`, `Papers.arxiv_2601_01902.zeroExtendStencil`,
  `Papers.arxiv_2601_01902.convMatrix`, `Papers.arxiv_2601_01902.convMatrix_mulVec`,
  `Papers.arxiv_2601_01902.toMatrix'_convOp`, `Papers.arxiv_2601_01902.convMatrix_apply`,
  `Papers.arxiv_2601_01902.convMatrix_apply_of_le`, and
  `Papers.arxiv_2601_01902.convMatrix_eq_transpose_circulant`.
* **Discrete L2 structure, Proposition 2.1, and Corollary 2.2
  (`\eqref{eq:semidiscrete}`–`\eqref{eq:energy}`)**:
  `Papers.arxiv_2601_01902.discreteL2Inner`, `Papers.arxiv_2601_01902.discreteL2NormSq`,
  `Papers.arxiv_2601_01902.discreteEnergy`, `Papers.arxiv_2601_01902.IsSkewAdjointWrt`,
  `Papers.arxiv_2601_01902.isSkewAdjointWrt_iff_transpose_eq_neg`,
  `Papers.arxiv_2601_01902.IsSemiDiscreteMaxwell`,
  `Papers.arxiv_2601_01902.hasDerivAt_discreteEnergy_of_isSemiDiscreteMaxwell`,
  `Papers.arxiv_2601_01902.deriv_discreteEnergy_of_isSemiDiscreteMaxwell`,
  `Papers.arxiv_2601_01902.deriv_discreteEnergy_eq_zero_of_isSkewAdjoint`,
  `Papers.arxiv_2601_01902.discreteEnergy_eq_const_of_isSkewAdjoint`,
  `Papers.arxiv_2601_01902.discreteEnergy_eq_const_of_isSkewStencil`,
  `Papers.arxiv_2601_01902.energy_stability_of_isSkewAdjoint`,
  `Papers.arxiv_2601_01902.energy_stability_of_isSkewStencil`, and
  `Papers.arxiv_2601_01902.discreteL2NormSq_le_initial_of_isSkewStencil`.
* **Skew-symmetric stencil characterization and linear constraints
  (`\eqref{eq:skew}`, Section 3.2)**:
  `Papers.arxiv_2601_01902.IsSkewStencil`,
  `Papers.arxiv_2601_01902.isSkewAdjointWrt_convOp_of_isSkewStencil`,
  `Papers.arxiv_2601_01902.isSkewAdjointWrt_convOp_iff_isSkewStencil`,
  `Papers.arxiv_2601_01902.constraintMatrix`,
  `Papers.arxiv_2601_01902.constraintMatrix_mulVec_zero`,
  `Papers.arxiv_2601_01902.constraintMatrix_mulVec_succ`,
  `Papers.arxiv_2601_01902.constraintMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2601_01902.constraintMatrix_mulVec_eq_zero_iff_isSkewAdjointWrt`,
  `Papers.arxiv_2601_01902.constraintMatrix_mul_transpose`,
  `Papers.arxiv_2601_01902.det_constraintMatrix_mul_transpose`,
  `Papers.arxiv_2601_01902.isUnit_det_constraintMatrix_mul_transpose`, and
  `Papers.arxiv_2601_01902.rank_constraintMatrix`.
* **Non-vacuity and sharpness witnesses**: `Papers.arxiv_2601_01902.centeredDiffStencil`,
  explicit non-vacuity on `N = 4`, `R = 1`, `dx = 1 / 4`, non-skew energy non-conservation, and
  sharpness of `dx ≠ 0` and `2 * R + 1 ≤ N`.

## Source correspondence

* Section 2.2 (`sec:stencils`, `main_inline_references.tex:281-365`):
  * Periodic grid (`x_i = i \Delta x`, `\Delta x = L / N`): `gridStep`, `gridPoint`.
  * Periodic convolution stencil (`\eqref{eq:stencil}`): `convOp`, `convMatrix`,
    `convMatrix_apply_of_le`, `convMatrix_eq_transpose_circulant`.
  * Antisymmetric stencil & skew-adjointness (`\eqref{eq:skew}`): `IsSkewStencil`,
    `transpose_convMatrix_eq_neg_of_isSkewStencil`, `isSkewAdjointWrt_convOp_of_isSkewStencil`,
    `isSkewAdjointWrt_convOp_iff_isSkewStencil`.
  * Semi-discrete Maxwell system (`\eqref{eq:semidiscrete}`): `IsSemiDiscreteMaxwell`.
  * Discrete electromagnetic energy (`\eqref{eq:energy}`): `discreteL2Inner`, `discreteL2NormSq`,
    `discreteEnergy`.
  * Proposition 2.1 (Discrete energy conservation):
    `hasDerivAt_discreteEnergy_of_isSemiDiscreteMaxwell`,
    `deriv_discreteEnergy_eq_zero_of_isSkewAdjoint`, `discreteEnergy_eq_const_of_isSkewAdjoint`,
    `discreteEnergy_eq_const_of_isSkewStencil`.
  * Corollary 2.2 (Energy stability): `energy_stability_of_isSkewAdjoint`,
    `energy_stability_of_isSkewStencil`, `discreteL2NormSq_le_initial_of_isSkewStencil`.
* Section 3.2 (`\eqref{eq:full-qP}`):
  * Skew-adjointness equality constraint matrix `C w = 0`: `constraintMatrix`,
    `constraintMatrix_mulVec_eq_zero_iff`, `constraintMatrix_mulVec_eq_zero_iff_isSkewAdjointWrt`,
    `rank_constraintMatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped Matrix

/-! ### Uniform Grid Discretization -/

section UniformGrid

/-- Uniform grid spacing `\Delta x = L / N` on `[0, L]` with `N` subintervals. -/
noncomputable def gridStep (L : ℝ) (N : ℕ) : ℝ := L / N

/-- Definitional characterization of `Papers.arxiv_2601_01902.gridStep`. -/
theorem gridStep_def (L : ℝ) (N : ℕ) : gridStep L N = L / N := by rfl

/-- Zero domain length yields zero grid step. -/
@[simp, grind =]
theorem gridStep_zero_left (N : ℕ) : gridStep 0 N = 0 := by simp [gridStep_def]

/-- Positivity of `gridStep L N` when `0 < L` and `0 < N`. -/
theorem gridStep_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) : 0 < gridStep L N :=
  div_pos hL (Nat.cast_pos.mpr hN)

/-- Nonnegativity of `gridStep L N` when `0 ≤ L`. -/
theorem gridStep_nonneg {L : ℝ} {N : ℕ} (hL : 0 ≤ L) : 0 ≤ gridStep L N :=
  div_nonneg hL (Nat.cast_nonneg N)

/-- Nonzeroness of `gridStep L N` when `L ≠ 0` and `N ≠ 0`. -/
theorem gridStep_ne_zero {L : ℝ} {N : ℕ} (hL : L ≠ 0) (hN : N ≠ 0) : gridStep L N ≠ 0 :=
  div_ne_zero hL (Nat.cast_ne_zero.mpr hN)

/-- Product of the grid count `N` and `gridStep L N` recovers `L` when `N ≠ 0`. -/
theorem natCast_mul_gridStep {L : ℝ} {N : ℕ} (hN : N ≠ 0) : (N : ℝ) * gridStep L N = L := by
  rw [gridStep_def, mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN)]

/-- Uniform periodic nodal coordinate `x_i = i.val * \Delta x` for `i : ZMod N`. -/
noncomputable def gridPoint (L : ℝ) (N : ℕ) (i : ZMod N) : ℝ := (i.val : ℝ) * gridStep L N

/-- Definitional characterization of `Papers.arxiv_2601_01902.gridPoint`. -/
theorem gridPoint_def (L : ℝ) (N : ℕ) :
    gridPoint L N = fun i ↦ (i.val : ℝ) * gridStep L N := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.gridPoint`. -/
@[simp, grind =]
theorem gridPoint_apply (L : ℝ) (N : ℕ) (i : ZMod N) :
    gridPoint L N i = (i.val : ℝ) * gridStep L N := by rfl

/-- The zeroth periodic grid node lies at `0`. -/
theorem gridPoint_zero (L : ℝ) (N : ℕ) : gridPoint L N 0 = 0 := by
  simp [gridPoint_apply, ZMod.val_zero]

/-- Nonnegativity of periodic grid nodes when `0 ≤ L`. -/
theorem gridPoint_nonneg {L : ℝ} {N : ℕ} (hL : 0 ≤ L) (i : ZMod N) :
    0 ≤ gridPoint L N i :=
  mul_nonneg (Nat.cast_nonneg i.val) (gridStep_nonneg hL)

/-- Every periodic grid node lies strictly below `L` when `0 < L` and `[NeZero N]`. -/
theorem gridPoint_lt {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) (i : ZMod N) :
    gridPoint L N i < L := by
  have hlt : (i.val : ℝ) < N := Nat.cast_lt.mpr (ZMod.val_lt i)
  have hdx : 0 < gridStep L N := gridStep_pos hL (NeZero.pos N)
  calc
    gridPoint L N i = (i.val : ℝ) * gridStep L N := gridPoint_apply L N i
    _ < (N : ℝ) * gridStep L N := mul_lt_mul_of_pos_right hlt hdx
    _ = L := natCast_mul_gridStep (NeZero.ne N)

/-- Every periodic grid node lies in `Set.Ico 0 L` when `0 < L` and `[NeZero N]`. -/
theorem gridPoint_mem_Ico {L : ℝ} {N : ℕ} [NeZero N] (hL : 0 < L) (i : ZMod N) :
    gridPoint L N i ∈ Set.Ico 0 L :=
  ⟨gridPoint_nonneg hL.le i, gridPoint_lt hL i⟩

end UniformGrid

/-! ### Periodic Convolution Stencil Indices -/

section StencilIndices

/-- Symmetric integer stencil index set `{-R, ..., R}` of cardinality `2 * R + 1`. -/
abbrev StencilIdx (R : ℕ) : Type := ↥(Finset.Icc (-(R : ℤ)) (R : ℤ))

/-- Lower bound `-(R : ℤ) ≤ ℓ.1` for a stencil index `ℓ : StencilIdx R`. -/
theorem stencilIdx_lower_le {R : ℕ} (ℓ : StencilIdx R) : -(R : ℤ) ≤ ℓ.1 :=
  (Finset.mem_Icc.mp ℓ.2).1

/-- Upper bound `ℓ.1 ≤ R` for a stencil index `ℓ : StencilIdx R`. -/
theorem stencilIdx_le_upper {R : ℕ} (ℓ : StencilIdx R) : ℓ.1 ≤ R :=
  (Finset.mem_Icc.mp ℓ.2).2

/-- Absolute-value bound `ℓ.1.natAbs ≤ R` for a stencil index `ℓ : StencilIdx R`. -/
theorem stencilIdx_natAbs_le {R : ℕ} (ℓ : StencilIdx R) : ℓ.1.natAbs ≤ R := by
  have h1 := stencilIdx_lower_le ℓ
  have h2 := stencilIdx_le_upper ℓ
  omega

/-- The central stencil index `0 ∈ {-R, ..., R}`. -/
def stencilZero {R : ℕ} : StencilIdx R :=
  ⟨0, Finset.mem_Icc.mpr ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg R), Int.natCast_nonneg R⟩⟩

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilZero`. -/
theorem stencilZero_def (R : ℕ) : ((stencilZero : StencilIdx R) : ℤ) = 0 := by rfl

/-- Integer coercion of `Papers.arxiv_2601_01902.stencilZero`. -/
@[simp, grind =]
theorem coe_stencilZero (R : ℕ) : ((stencilZero : StencilIdx R) : ℤ) = 0 := by rfl

/-- Negation map `ℓ ↦ -ℓ` on symmetric stencil indices `StencilIdx R`. -/
def stencilNeg {R : ℕ} (ℓ : StencilIdx R) : StencilIdx R :=
  ⟨-ℓ.1, Finset.mem_Icc.mpr ⟨neg_le_neg (stencilIdx_le_upper ℓ),
    neg_le.mp (stencilIdx_lower_le ℓ)⟩⟩

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilNeg`. -/
theorem stencilNeg_def {R : ℕ} (ℓ : StencilIdx R) : (stencilNeg ℓ : ℤ) = -(ℓ : ℤ) := by rfl

/-- Integer coercion of `Papers.arxiv_2601_01902.stencilNeg`. -/
@[simp, grind =]
theorem coe_stencilNeg {R : ℕ} (ℓ : StencilIdx R) : (stencilNeg ℓ : ℤ) = -(ℓ : ℤ) := by rfl

/-- `Papers.arxiv_2601_01902.stencilNeg` is an involution on `StencilIdx R`. -/
@[simp, grind =]
theorem stencilNeg_stencilNeg {R : ℕ} (ℓ : StencilIdx R) : stencilNeg (stencilNeg ℓ) = ℓ := by
  ext; simp

/-- `Papers.arxiv_2601_01902.stencilNeg` fixes `Papers.arxiv_2601_01902.stencilZero`. -/
@[simp, grind =]
theorem stencilNeg_stencilZero (R : ℕ) :
    stencilNeg (stencilZero : StencilIdx R) = stencilZero := by
  ext; simp

/-- Injectivity of `Papers.arxiv_2601_01902.stencilNeg`. -/
theorem stencilNeg_injective {R : ℕ} : Function.Injective (stencilNeg (R := R)) := by
  intro a b h
  simpa using congrArg stencilNeg h

/-- `Papers.arxiv_2601_01902.stencilNeg` fixes `ℓ` if and only if `ℓ = stencilZero`. -/
theorem stencilNeg_eq_self_iff {R : ℕ} (ℓ : StencilIdx R) :
    stencilNeg ℓ = ℓ ↔ ℓ = stencilZero := by
  constructor
  · intro h
    ext
    have hv := congrArg (fun x : StencilIdx R ↦ (x : ℤ)) h
    rw [coe_stencilNeg] at hv
    rw [coe_stencilZero]
    omega
  · rintro rfl
    exact stencilNeg_stencilZero R

/-- Equivalence induced by `Papers.arxiv_2601_01902.stencilNeg` on `StencilIdx R`. -/
def stencilNegEquiv (R : ℕ) : StencilIdx R ≃ StencilIdx R where
  toFun := stencilNeg
  invFun := stencilNeg
  left_inv := stencilNeg_stencilNeg
  right_inv := stencilNeg_stencilNeg

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilNegEquiv`. -/
theorem stencilNegEquiv_def (R : ℕ) :
    (stencilNegEquiv R : StencilIdx R → StencilIdx R) = stencilNeg := by rfl

/-- Forward evaluation of `Papers.arxiv_2601_01902.stencilNegEquiv`. -/
@[simp, grind =]
theorem stencilNegEquiv_apply (R : ℕ) (ℓ : StencilIdx R) :
    stencilNegEquiv R ℓ = stencilNeg ℓ := by rfl

/-- Inverse evaluation of `Papers.arxiv_2601_01902.stencilNegEquiv`. -/
@[simp, grind =]
theorem stencilNegEquiv_symm_apply (R : ℕ) (ℓ : StencilIdx R) :
    (stencilNegEquiv R).symm ℓ = stencilNeg ℓ := by rfl

/-- Nonnegative stencil index `+(k : ℤ)` for `k ≤ R`. -/
def stencilOfNat {R : ℕ} (k : ℕ) (hk : k ≤ R) : StencilIdx R :=
  ⟨(k : ℤ), Finset.mem_Icc.mpr
    ⟨le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg R)) (Int.natCast_nonneg k),
      Int.ofNat_le.mpr hk⟩⟩

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilOfNat`. -/
theorem stencilOfNat_def {R : ℕ} (k : ℕ) (hk : k ≤ R) :
    (stencilOfNat k hk : ℤ) = k := by rfl

/-- Integer coercion of `Papers.arxiv_2601_01902.stencilOfNat`. -/
@[simp, grind =]
theorem coe_stencilOfNat {R : ℕ} (k : ℕ) (hk : k ≤ R) :
    (stencilOfNat k hk : ℤ) = k := by rfl

/-- `Papers.arxiv_2601_01902.stencilOfNat` at `0` equals
`Papers.arxiv_2601_01902.stencilZero`. -/
@[simp, grind =]
theorem stencilOfNat_zero (R : ℕ) :
    stencilOfNat 0 (Nat.zero_le R) = stencilZero := by ext; simp

/-- Nonpositive stencil index `-(k : ℤ)` for `k ≤ R`. -/
def stencilNegNat {R : ℕ} (k : ℕ) (hk : k ≤ R) : StencilIdx R :=
  ⟨-(k : ℤ), Finset.mem_Icc.mpr
    ⟨neg_le_neg (Int.ofNat_le.mpr hk),
      le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k)) (Int.natCast_nonneg R)⟩⟩

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilNegNat`. -/
theorem stencilNegNat_def {R : ℕ} (k : ℕ) (hk : k ≤ R) :
    (stencilNegNat k hk : ℤ) = -(k : ℤ) := by rfl

/-- Integer coercion of `Papers.arxiv_2601_01902.stencilNegNat`. -/
@[simp, grind =]
theorem coe_stencilNegNat {R : ℕ} (k : ℕ) (hk : k ≤ R) :
    (stencilNegNat k hk : ℤ) = -(k : ℤ) := by rfl

/-- `Papers.arxiv_2601_01902.stencilNegNat` at `0` equals
`Papers.arxiv_2601_01902.stencilZero`. -/
@[simp, grind =]
theorem stencilNegNat_zero (R : ℕ) :
    stencilNegNat 0 (Nat.zero_le R) = stencilZero := by ext; simp

/-- Negating `Papers.arxiv_2601_01902.stencilOfNat` gives
`Papers.arxiv_2601_01902.stencilNegNat`. -/
@[simp, grind =]
theorem stencilNeg_stencilOfNat {R : ℕ} (k : ℕ) (hk : k ≤ R) :
    stencilNeg (stencilOfNat k hk) = stencilNegNat k hk := by ext; simp

/-- Negating `Papers.arxiv_2601_01902.stencilNegNat` gives
`Papers.arxiv_2601_01902.stencilOfNat`. -/
@[simp, grind =]
theorem stencilNeg_stencilNegNat {R : ℕ} (k : ℕ) (hk : k ≤ R) :
    stencilNeg (stencilNegNat k hk) = stencilOfNat k hk := by ext; simp

/-- Canonical order-preserving equivalence between `Fin (2 * R + 1)` and `StencilIdx R`,
sending `k` to `(k : ℤ) - R`. -/
def stencilEquivFin (R : ℕ) : Fin (2 * R + 1) ≃ StencilIdx R where
  toFun k := ⟨(k : ℤ) - R, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun ℓ :=
    ⟨(ℓ.1 + R).toNat, by
      have h1 := stencilIdx_lower_le ℓ
      have h2 := stencilIdx_le_upper ℓ
      omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv ℓ := by ext; dsimp; have h1 := stencilIdx_lower_le ℓ; omega

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilEquivFin`. -/
theorem stencilEquivFin_def (R : ℕ) (k : Fin (2 * R + 1)) :
    ((stencilEquivFin R k : StencilIdx R) : ℤ) = (k : ℤ) - R := by rfl

/-- Integer coordinate of `Papers.arxiv_2601_01902.stencilEquivFin R k`. -/
@[simp, grind =]
theorem stencilEquivFin_apply (R : ℕ) (k : Fin (2 * R + 1)) :
    ((stencilEquivFin R k : StencilIdx R) : ℤ) = (k : ℤ) - R := by rfl

/-- Natural-number coordinate of `(Papers.arxiv_2601_01902.stencilEquivFin R).symm ℓ`. -/
@[simp, grind =]
theorem stencilEquivFin_symm_apply (R : ℕ) (ℓ : StencilIdx R) :
    (((stencilEquivFin R).symm ℓ : Fin (2 * R + 1)) : ℕ) = (ℓ.1 + R).toNat := by rfl

/-- The stencil index type `StencilIdx R` has cardinality `2 * R + 1`. -/
theorem card_stencilIdx (R : ℕ) : Fintype.card (StencilIdx R) = 2 * R + 1 := by
  rw [Fintype.card_congr (stencilEquivFin R).symm, Fintype.card_fin]

/-- Canonical modulo-`N` embedding of a stencil offset `ℓ : StencilIdx R` into `ZMod N`. -/
def stencilIdxToZMod {R : ℕ} (N : ℕ) (ℓ : StencilIdx R) : ZMod N := (ℓ.1 : ZMod N)

/-- Definitional characterization of `Papers.arxiv_2601_01902.stencilIdxToZMod`. -/
theorem stencilIdxToZMod_def {R : ℕ} (N : ℕ) :
    stencilIdxToZMod (R := R) N = fun ℓ ↦ (ℓ.1 : ZMod N) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.stencilIdxToZMod`. -/
@[simp, grind =]
theorem stencilIdxToZMod_apply {R : ℕ} (N : ℕ) (ℓ : StencilIdx R) :
    stencilIdxToZMod N ℓ = (ℓ.1 : ZMod N) := by rfl

/-- `Papers.arxiv_2601_01902.stencilIdxToZMod` maps `stencilZero` to `0`. -/
theorem stencilIdxToZMod_stencilZero (N R : ℕ) :
    stencilIdxToZMod N (stencilZero : StencilIdx R) = 0 := by simp

/-- `Papers.arxiv_2601_01902.stencilIdxToZMod` intertwines `stencilNeg` with negation in
`ZMod N`. -/
theorem stencilIdxToZMod_stencilNeg {R : ℕ} (N : ℕ) (ℓ : StencilIdx R) :
    stencilIdxToZMod N (stencilNeg ℓ) = -stencilIdxToZMod N ℓ := by simp

/-- Non-aliasing injectivity of `stencilIdxToZMod` when `2 * R + 1 ≤ N`. -/
theorem stencilIdxToZMod_injective {R N : ℕ} (hRN : 2 * R + 1 ≤ N) :
    Function.Injective (stencilIdxToZMod (R := R) N) := by
  intro a b hab
  simp only [stencilIdxToZMod_apply, ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
  obtain ⟨k, hk⟩ := hab
  have ha1 := stencilIdx_lower_le a
  have ha2 := stencilIdx_le_upper a
  have hb1 := stencilIdx_lower_le b
  have hb2 := stencilIdx_le_upper b
  have hzero : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    have hmul : (N : ℤ) ≤ |(N : ℤ) * k| := by
      rw [abs_mul, abs_of_nonneg hN0]
      nlinarith
    have hdiff : |(b.1 - a.1 : ℤ)| ≤ 2 * (R : ℤ) := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    rw [← hk] at hmul
    omega
  rw [hzero, mul_zero] at hk
  ext
  omega

end StencilIndices

/-! ### Periodic Convolution Operators and Toeplitz Matrix Representation -/

section ConvolutionOperators

/-- Periodic discrete convolution operator `(convOp w u)_i = ∑_{ℓ=-R}^R w_ℓ u_{i + ℓ}`
(`\eqref{eq:stencil}`) as an `ℝ`-linear endomorphism of `ZMod N → ℝ`. -/
def convOp {N R : ℕ} (w : StencilIdx R → ℝ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun u i := ∑ ℓ : StencilIdx R, w ℓ * u (i + stencilIdxToZMod N ℓ)
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Definitional characterization of `Papers.arxiv_2601_01902.convOp`. -/
theorem convOp_def {N R : ℕ} (w : StencilIdx R → ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    convOp w u i = ∑ ℓ : StencilIdx R, w ℓ * u (i + stencilIdxToZMod N ℓ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.convOp`. -/
@[simp, grind =]
theorem convOp_apply {N R : ℕ} (w : StencilIdx R → ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    convOp w u i = ∑ ℓ : StencilIdx R, w ℓ * u (i + stencilIdxToZMod N ℓ) := by rfl

/-- The convolution operator of the zero stencil is zero. -/
@[simp, grind =]
theorem convOp_zero (N R : ℕ) : convOp (N := N) (0 : StencilIdx R → ℝ) = 0 := by
  ext u i; simp

/-- Additivity of `Papers.arxiv_2601_01902.convOp` in the stencil weights. -/
theorem convOp_add {N R : ℕ} (w₁ w₂ : StencilIdx R → ℝ) :
    convOp (N := N) (w₁ + w₂) = convOp w₁ + convOp w₂ := by
  ext u i; simp [add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Papers.arxiv_2601_01902.convOp` in the stencil weights. -/
theorem convOp_smul {N R : ℕ} (c : ℝ) (w : StencilIdx R → ℝ) :
    convOp (N := N) (c • w) = c • convOp w := by
  ext u i
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, convOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Canonical zero-extension of a stencil `w : StencilIdx R → ℝ` to `ZMod N`: equals `w ℓ` when
`k = stencilIdxToZMod N ℓ` for a unique `ℓ : StencilIdx R`, and `0` otherwise. -/
def zeroExtendStencil (R N : ℕ) (w : StencilIdx R → ℝ) (k : ZMod N) : ℝ :=
  if h : ∃ ℓ : StencilIdx R,
      stencilIdxToZMod N ℓ = k ∧ ∀ ℓ' : StencilIdx R, stencilIdxToZMod N ℓ' = k → ℓ' = ℓ
  then w (Fintype.choose (fun ℓ : StencilIdx R ↦ stencilIdxToZMod N ℓ = k) h)
  else 0

/-- Definitional characterization of `Papers.arxiv_2601_01902.zeroExtendStencil`. -/
theorem zeroExtendStencil_def (R N : ℕ) (w : StencilIdx R → ℝ) :
    zeroExtendStencil R N w = fun k ↦
      if h : ∃ ℓ : StencilIdx R,
          stencilIdxToZMod N ℓ = k ∧ ∀ ℓ' : StencilIdx R, stencilIdxToZMod N ℓ' = k → ℓ' = ℓ
      then w (Fintype.choose (fun ℓ : StencilIdx R ↦ stencilIdxToZMod N ℓ = k) h)
      else 0 := by rfl

/-- Evaluation of `zeroExtendStencil` on an in-range stencil offset under `2 * R + 1 ≤ N`. -/
theorem zeroExtendStencil_stencilIdxToZMod {R N : ℕ} (hRN : 2 * R + 1 ≤ N)
    (w : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    zeroExtendStencil R N w (stencilIdxToZMod N ℓ) = w ℓ := by
  have hun : ∃ ℓ' : StencilIdx R,
      stencilIdxToZMod N ℓ' = stencilIdxToZMod N ℓ ∧
        ∀ ℓ'' : StencilIdx R, stencilIdxToZMod N ℓ'' = stencilIdxToZMod N ℓ → ℓ'' = ℓ' :=
    ⟨ℓ, rfl, fun ℓ'' h'' ↦ stencilIdxToZMod_injective hRN h''⟩
  rw [zeroExtendStencil_def]
  simp only [hun, ↓reduceDIte]
  congr 1
  exact stencilIdxToZMod_injective hRN
    (Fintype.choose_spec
      (fun ℓ' : StencilIdx R ↦ stencilIdxToZMod N ℓ' = stencilIdxToZMod N ℓ) hun)

/-- `zeroExtendStencil` vanishes at residues outside the image of `stencilIdxToZMod`. -/
theorem zeroExtendStencil_eq_zero_of_not_mem {R N : ℕ} (w : StencilIdx R → ℝ) {k : ZMod N}
    (hk : ∀ ℓ : StencilIdx R, stencilIdxToZMod N ℓ ≠ k) :
    zeroExtendStencil R N w k = 0 := by
  have hnot : ¬ ∃ ℓ : StencilIdx R,
      stencilIdxToZMod N ℓ = k ∧ ∀ ℓ' : StencilIdx R, stencilIdxToZMod N ℓ' = k → ℓ' = ℓ := by
    rintro ⟨ℓ, hℓ, -⟩
    exact hk ℓ hℓ
  rw [zeroExtendStencil_def]
  simp only [hnot, ↓reduceDIte]

/-- Zero-extension of the zero stencil vanishes identically. -/
@[simp, grind =]
theorem zeroExtendStencil_zero (R N : ℕ) (k : ZMod N) :
    zeroExtendStencil R N 0 k = 0 := by
  rw [zeroExtendStencil_def]
  by_cases h : ∃ ℓ : StencilIdx R,
      stencilIdxToZMod N ℓ = k ∧ ∀ ℓ' : StencilIdx R, stencilIdxToZMod N ℓ' = k → ℓ' = ℓ
  · simp only [h, ↓reduceDIte, Pi.zero_apply]
  · simp only [h, ↓reduceDIte]

/-- Explicit `N × N` matrix representation of `convOp w` on `ZMod N`, defined entrywise by summing
`w ℓ` over all `ℓ : StencilIdx R` with `stencilIdxToZMod N ℓ = j - i`. -/
def convMatrix {N R : ℕ} (w : StencilIdx R → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ ∑ ℓ : StencilIdx R, if stencilIdxToZMod N ℓ = j - i then w ℓ else 0

/-- Definitional characterization of `Papers.arxiv_2601_01902.convMatrix`. -/
theorem convMatrix_def {N R : ℕ} (w : StencilIdx R → ℝ) :
    convMatrix (N := N) w =
      Matrix.of fun i j ↦ ∑ ℓ : StencilIdx R, if stencilIdxToZMod N ℓ = j - i then w ℓ else 0 :=
  by rfl

/-- Entrywise formula for `Papers.arxiv_2601_01902.convMatrix`, valid unconditionally for all
`N` and `R`. -/
@[simp, grind =]
theorem convMatrix_apply {N R : ℕ} (w : StencilIdx R → ℝ) (i j : ZMod N) :
    convMatrix w i j = ∑ ℓ : StencilIdx R, if stencilIdxToZMod N ℓ = j - i then w ℓ else 0 := by rfl

/-- Matrix-vector action of `convMatrix w` coincides with `convOp w`. -/
@[simp, grind =]
theorem convMatrix_mulVec {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ) (u : ZMod N → ℝ) :
    convMatrix w *ᵥ u = convOp w u := by
  ext i
  rw [Matrix.mulVec, dotProduct, convOp_apply]
  simp_rw [convMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have heq : ∀ j : ZMod N,
      (stencilIdxToZMod N ℓ = j - i) ↔ (j = i + stencilIdxToZMod N ℓ) := fun j ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦ by rw [h, add_sub_cancel_left]⟩
  have hsub : ∀ j : ZMod N,
      (if stencilIdxToZMod N ℓ = j - i then w ℓ else 0) * u j =
        if j = i + stencilIdxToZMod N ℓ then w ℓ * u j else 0 := by
    intro j
    simp only [heq j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hsub j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The standard matrix of `convOp w` equals `convMatrix w`. -/
@[simp, grind =]
theorem toMatrix'_convOp {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ) :
    LinearMap.toMatrix' (convOp w : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) = convMatrix w := by
  ext i j
  rw [LinearMap.toMatrix'_apply, convOp_apply, convMatrix_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have heq : (i + stencilIdxToZMod N ℓ = j) ↔ (stencilIdxToZMod N ℓ = j - i) :=
    ⟨fun h ↦ by rw [← h, add_sub_cancel_left], fun h ↦ by rw [h, add_sub_cancel]⟩
  simp only [Pi.single_apply, heq]
  split_ifs <;> simp

/-- Toeplitz entry formula: when `2 * R + 1 ≤ N`, the `(i, j)`-entry of `convMatrix w` equals
`zeroExtendStencil R N w (j - i)`. -/
theorem convMatrix_apply_of_le {N R : ℕ} (hRN : 2 * R + 1 ≤ N) (w : StencilIdx R → ℝ)
    (i j : ZMod N) :
    convMatrix w i j = zeroExtendStencil R N w (j - i) := by
  by_cases hex : ∃ ℓ : StencilIdx R, stencilIdxToZMod N ℓ = j - i
  · rcases hex with ⟨ℓ₀, hℓ₀⟩
    have hun :
        ∀ ℓ : StencilIdx R, (stencilIdxToZMod N ℓ = j - i) ↔ (ℓ = ℓ₀) := fun ℓ ↦
      ⟨fun h ↦ stencilIdxToZMod_injective hRN (h.trans hℓ₀.symm), fun h ↦ by rw [h, hℓ₀]⟩
    rw [convMatrix_apply]
    simp_rw [hun, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hℓ₀, zeroExtendStencil_stencilIdxToZMod hRN]
  · push Not at hex
    rw [convMatrix_apply, zeroExtendStencil_eq_zero_of_not_mem w hex]
    exact Finset.sum_eq_zero fun ℓ _ ↦ ite_eq_right_iff.mpr fun h ↦ (hex ℓ h).elim

/-- Direct evaluation of `convMatrix w` at column `i + stencilIdxToZMod N ℓ` under
`2 * R + 1 ≤ N`. -/
theorem convMatrix_apply_add_stencilIdxToZMod_of_le {N R : ℕ} (hRN : 2 * R + 1 ≤ N)
    (w : StencilIdx R → ℝ) (i : ZMod N) (ℓ : StencilIdx R) :
    convMatrix w i (i + stencilIdxToZMod N ℓ) = w ℓ := by
  rw [convMatrix_apply_of_le hRN, add_sub_cancel_left,
    zeroExtendStencil_stencilIdxToZMod hRN]

/-- Canonical-carrier bridge linking `Papers.arxiv_2601_01902.convMatrix` to Mathlib's
`Matrix.circulant`: under `2 * R + 1 ≤ N`, `convMatrix (N := N) w` equals
`(Matrix.circulant (zeroExtendStencil R N w))ᵀ`. -/
theorem convMatrix_eq_transpose_circulant {N R : ℕ} (hN : 2 * R + 1 ≤ N)
    (w : StencilIdx R → ℝ) :
    convMatrix (N := N) w = (Matrix.circulant (zeroExtendStencil R N w))ᵀ := by
  ext i j
  rw [convMatrix_apply_of_le hN, Matrix.transpose_apply, Matrix.circulant_apply]

end ConvolutionOperators

/-! ### Discrete L2 Inner Product, Energy, and Semi-Discrete Energy Identity -/

section EnergyIdentity

/-- Discrete $L^2$ inner product `\langle u, v \rangle = \Delta x \sum_{i=0}^{N-1} u_i v_i`
(`\eqref{eq:energy}`). -/
def discreteL2Inner {N : ℕ} [NeZero N] (dx : ℝ) (u v : ZMod N → ℝ) : ℝ :=
  dx * (u ⬝ᵥ v)

/-- Definitional characterization of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
theorem discreteL2Inner_def {N : ℕ} [NeZero N] (dx : ℝ) (u v : ZMod N → ℝ) :
    discreteL2Inner dx u v = dx * (u ⬝ᵥ v) := by rfl

/-- Symmetry of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
theorem discreteL2Inner_symm {N : ℕ} [NeZero N] (dx : ℝ) (u v : ZMod N → ℝ) :
    discreteL2Inner dx u v = discreteL2Inner dx v u := by
  rw [discreteL2Inner_def, discreteL2Inner_def, dotProduct_comm]

/-- Left-zero vanishing of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
@[simp, grind =]
theorem discreteL2Inner_zero_left {N : ℕ} [NeZero N] (dx : ℝ) (v : ZMod N → ℝ) :
    discreteL2Inner dx 0 v = 0 := by simp [discreteL2Inner_def]

/-- Right-zero vanishing of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
@[simp, grind =]
theorem discreteL2Inner_zero_right {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    discreteL2Inner dx u 0 = 0 := by simp [discreteL2Inner_def]

/-- Left-additivity of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
theorem discreteL2Inner_add_left {N : ℕ} [NeZero N] (dx : ℝ) (u₁ u₂ v : ZMod N → ℝ) :
    discreteL2Inner dx (u₁ + u₂) v = discreteL2Inner dx u₁ v + discreteL2Inner dx u₂ v := by
  simp [discreteL2Inner_def, add_dotProduct, mul_add]

/-- Right-additivity of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
theorem discreteL2Inner_add_right {N : ℕ} [NeZero N] (dx : ℝ) (u v₁ v₂ : ZMod N → ℝ) :
    discreteL2Inner dx u (v₁ + v₂) = discreteL2Inner dx u v₁ + discreteL2Inner dx u v₂ := by
  simp [discreteL2Inner_def, dotProduct_add, mul_add]

/-- Left-homogeneity of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
theorem discreteL2Inner_smul_left {N : ℕ} [NeZero N] (dx c : ℝ) (u v : ZMod N → ℝ) :
    discreteL2Inner dx (c • u) v = c * discreteL2Inner dx u v := by
  simp only [discreteL2Inner_def, smul_dotProduct, smul_eq_mul]; ring

/-- Right-homogeneity of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
theorem discreteL2Inner_smul_right {N : ℕ} [NeZero N] (dx c : ℝ) (u v : ZMod N → ℝ) :
    discreteL2Inner dx u (c • v) = c * discreteL2Inner dx u v := by
  simp only [discreteL2Inner_def, dotProduct_smul, smul_eq_mul]; ring

/-- Left-negation of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
@[simp, grind =]
theorem discreteL2Inner_neg_left {N : ℕ} [NeZero N] (dx : ℝ) (u v : ZMod N → ℝ) :
    discreteL2Inner dx (-u) v = -discreteL2Inner dx u v := by simp [discreteL2Inner_def]

/-- Right-negation of `Papers.arxiv_2601_01902.discreteL2Inner`. -/
@[simp, grind =]
theorem discreteL2Inner_neg_right {N : ℕ} [NeZero N] (dx : ℝ) (u v : ZMod N → ℝ) :
    discreteL2Inner dx u (-v) = -discreteL2Inner dx u v := by simp [discreteL2Inner_def]

/-- Squared discrete $L^2$ norm `‖u‖^2 = \langle u, u \rangle` (`\eqref{eq:energy}`). -/
def discreteL2NormSq {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) : ℝ :=
  discreteL2Inner dx u u

/-- Definitional characterization of `Papers.arxiv_2601_01902.discreteL2NormSq`. -/
theorem discreteL2NormSq_def {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    discreteL2NormSq dx u = discreteL2Inner dx u u := by rfl

/-- Squared discrete $L^2$ norm of the zero vector is `0`. -/
@[simp, grind =]
theorem discreteL2NormSq_zero {N : ℕ} [NeZero N] (dx : ℝ) :
    discreteL2NormSq (N := N) dx 0 = 0 := by simp [discreteL2NormSq_def]

/-- Squared discrete $L^2$ norm is invariant under negation. -/
@[simp, grind =]
theorem discreteL2NormSq_neg {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    discreteL2NormSq dx (-u) = discreteL2NormSq dx u := by simp [discreteL2NormSq_def]

/-- Scaling property of `Papers.arxiv_2601_01902.discreteL2NormSq`. -/
theorem discreteL2NormSq_smul {N : ℕ} [NeZero N] (dx c : ℝ) (u : ZMod N → ℝ) :
    discreteL2NormSq dx (c • u) = c ^ 2 * discreteL2NormSq dx u := by
  rw [discreteL2NormSq_def, discreteL2Inner_smul_left, discreteL2Inner_smul_right,
    ← discreteL2NormSq_def]
  ring

/-- Nonnegativity of `discreteL2NormSq` when `0 ≤ dx`. -/
theorem discreteL2NormSq_nonneg {N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 ≤ dx) (u : ZMod N → ℝ) :
    0 ≤ discreteL2NormSq dx u := by
  rw [discreteL2NormSq_def, discreteL2Inner_def]
  exact mul_nonneg hdx (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i))

/-- Definite zero characterization of `discreteL2NormSq` when `dx ≠ 0`. -/
theorem discreteL2NormSq_eq_zero_iff {N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (u : ZMod N → ℝ) :
    discreteL2NormSq dx u = 0 ↔ u = 0 := by
  rw [discreteL2NormSq_def, discreteL2Inner_def, mul_eq_zero, or_iff_right hdx]
  simp only [dotProduct]
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (ZMod N)), 0 ≤ u j * u j :=
      fun j _ ↦ mul_self_nonneg (u j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

/-- Discrete electromagnetic energy `\mathcal{E} = \frac{1}{2} \|E\|^2 + \frac{1}{2} \|H\|^2`
(`\eqref{eq:energy}`). -/
noncomputable def discreteEnergy {N : ℕ} [NeZero N] (dx : ℝ) (E H : ZMod N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * discreteL2NormSq dx E + (1 / 2 : ℝ) * discreteL2NormSq dx H

/-- Definitional characterization of `Papers.arxiv_2601_01902.discreteEnergy`. -/
theorem discreteEnergy_def {N : ℕ} [NeZero N] (dx : ℝ) (E H : ZMod N → ℝ) :
    discreteEnergy dx E H =
      (1 / 2 : ℝ) * discreteL2NormSq dx E + (1 / 2 : ℝ) * discreteL2NormSq dx H := by rfl

/-- Discrete electromagnetic energy of zero fields vanishes. -/
@[simp, grind =]
theorem discreteEnergy_zero {N : ℕ} [NeZero N] (dx : ℝ) :
    discreteEnergy (N := N) dx 0 0 = 0 := by simp [discreteEnergy_def]

/-- Nonnegativity of discrete electromagnetic energy when `0 ≤ dx`. -/
theorem discreteEnergy_nonneg {N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 ≤ dx)
    (E H : ZMod N → ℝ) :
    0 ≤ discreteEnergy dx E H :=
  add_nonneg (mul_nonneg (by norm_num) (discreteL2NormSq_nonneg hdx E))
    (mul_nonneg (by norm_num) (discreteL2NormSq_nonneg hdx H))

/-- Predicate asserting that `D` is skew-adjoint with respect to `discreteL2Inner dx`
(Section 2.2, `\eqref{eq:skew}`): `\langle D u, v \rangle = -\langle u, D v \rangle`. -/
def IsSkewAdjointWrt {N : ℕ} [NeZero N] (dx : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) : Prop :=
  ∀ u v : ZMod N → ℝ, discreteL2Inner dx (D u) v = -discreteL2Inner dx u (D v)

/-- Definitional characterization of `Papers.arxiv_2601_01902.IsSkewAdjointWrt`. -/
theorem isSkewAdjointWrt_def {N : ℕ} [NeZero N] (dx : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    IsSkewAdjointWrt dx D =
      (∀ u v : ZMod N → ℝ, discreteL2Inner dx (D u) v = -discreteL2Inner dx u (D v)) := by rfl

/-- Unfolding characterization of `Papers.arxiv_2601_01902.IsSkewAdjointWrt`. -/
@[simp, grind =]
theorem isSkewAdjointWrt_iff {N : ℕ} [NeZero N] (dx : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    IsSkewAdjointWrt dx D ↔
      ∀ u v : ZMod N → ℝ, discreteL2Inner dx (D u) v = -discreteL2Inner dx u (D v) := Iff.rfl

/-- Matrix-transpose characterization of skew-adjointness: for `dx ≠ 0`, `D` is skew-adjoint
with respect to `discreteL2Inner dx` if and only if `(toMatrix' D)ᵀ = -toMatrix' D`. -/
theorem isSkewAdjointWrt_iff_transpose_eq_neg {N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    IsSkewAdjointWrt dx D ↔ (LinearMap.toMatrix' D)ᵀ = -LinearMap.toMatrix' D := by
  let M : Matrix (ZMod N) (ZMod N) ℝ := LinearMap.toMatrix' D
  have hDM : ∀ u : ZMod N → ℝ, D u = M *ᵥ u := fun u ↦ (LinearMap.toMatrix'_mulVec D u).symm
  constructor
  · intro hskew
    ext i j
    rw [isSkewAdjointWrt_def] at hskew
    have hij := hskew (Pi.single j 1) (Pi.single i 1)
    simp only [discreteL2Inner_def, hDM] at hij
    have hl : (M *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i 1 = M i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hr : (Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single i 1) = M j i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hl, hr] at hij
    have heq := mul_left_cancel₀ hdx (by linarith : dx * M i j = dx * (-M j i))
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  · intro hT u v
    simp only [discreteL2Inner_def, hDM]
    have hdot : (M *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (M *ᵥ v)) := calc
      (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = u ⬝ᵥ ((-M) *ᵥ v) := by rw [hT]
      _ = -(u ⬝ᵥ (M *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
    rw [hdot, mul_neg]

/-- Predicate expressing that time-dependent vectors `E, H : ℝ → ZMod N → ℝ` solve the
semi-discrete 1D Maxwell system `\eqref{eq:semidiscrete}`:
`E'(t) = D (H t)` and `H'(t) = D (E t)` for all `t : ℝ`. -/
def IsSemiDiscreteMaxwell {N : ℕ}
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt E (D (H t)) t ∧ HasDerivAt H (D (E t)) t

/-- Definitional characterization of `Papers.arxiv_2601_01902.IsSemiDiscreteMaxwell`. -/
theorem isSemiDiscreteMaxwell_def {N : ℕ}
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) :
    IsSemiDiscreteMaxwell D E H =
      (∀ t : ℝ, HasDerivAt E (D (H t)) t ∧ HasDerivAt H (D (E t)) t) := by rfl

/-- Unfolding characterization of `Papers.arxiv_2601_01902.IsSemiDiscreteMaxwell`. -/
@[simp, grind =]
theorem isSemiDiscreteMaxwell_iff {N : ℕ}
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) :
    IsSemiDiscreteMaxwell D E H ↔
      ∀ t : ℝ, HasDerivAt E (D (H t)) t ∧ HasDerivAt H (D (E t)) t := Iff.rfl

private theorem hasDerivAt_half_discreteL2NormSq {N : ℕ} [NeZero N] (dx : ℝ)
    {u : ℝ → ZMod N → ℝ} {u' : ZMod N → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * discreteL2NormSq dx (u s))
      (discreteL2Inner dx u' (u t)) t := by
  have hcoord : ∀ i : ZMod N, HasDerivAt (fun s ↦ u s i) (u' i) t := hasDerivAt_pi.mp hu
  have hsq : ∀ i : ZMod N,
      HasDerivAt (fun s ↦ u s i * u s i) (u' i * u t i + u t i * u' i) t :=
    fun i ↦ (hcoord i).mul (hcoord i)
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : ZMod N, u s i * u s i)
        (∑ i : ZMod N, (u' i * u t i + u t i * u' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hsq i
  have hscale := hsum.const_mul ((1 / 2 : ℝ) * dx)
  have hfun :
      (fun s ↦ (1 / 2 : ℝ) * dx * ∑ i : ZMod N, u s i * u s i) =
        (fun s ↦ (1 / 2 : ℝ) * discreteL2NormSq dx (u s)) := by
    ext s; simp only [discreteL2NormSq_def, discreteL2Inner_def, dotProduct]; ring
  have hderiv :
      (1 / 2 : ℝ) * dx * ∑ i : ZMod N, (u' i * u t i + u t i * u' i) =
        discreteL2Inner dx u' (u t) := by
    rw [Finset.sum_add_distrib, discreteL2Inner_def, dotProduct]
    have hcomm : ∑ x : ZMod N, u t x * u' x = ∑ x : ZMod N, u' x * u t x :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hcomm]; ring
  rw [hfun, hderiv] at hscale
  exact hscale

/-- Derivative identity (Proposition 2.1):
along any solution of `IsSemiDiscreteMaxwell D E H`, the discrete energy has derivative
`\langle D H(t), E(t) \rangle + \langle D E(t), H(t) \rangle`. -/
theorem hasDerivAt_discreteEnergy_of_isSemiDiscreteMaxwell {N : ℕ} [NeZero N] (dx : ℝ)
    {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)} {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell D E H) (t : ℝ) :
    HasDerivAt (fun s ↦ discreteEnergy dx (E s) (H s))
      (discreteL2Inner dx (D (H t)) (E t) + discreteL2Inner dx (D (E t)) (H t)) t := by
  have hE := hasDerivAt_half_discreteL2NormSq dx (hsol t).1
  have hH := hasDerivAt_half_discreteL2NormSq dx (hsol t).2
  simpa [discreteEnergy_def] using hE.fun_add hH

/-- `deriv` form of Proposition 2.1 (`main_inline_references.tex:322-345`). -/
theorem deriv_discreteEnergy_of_isSemiDiscreteMaxwell {N : ℕ} [NeZero N] (dx : ℝ)
    {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)} {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell D E H) (t : ℝ) :
    deriv (fun s ↦ discreteEnergy dx (E s) (H s)) t =
      discreteL2Inner dx (D (H t)) (E t) + discreteL2Inner dx (D (E t)) (H t) :=
  (hasDerivAt_discreteEnergy_of_isSemiDiscreteMaxwell dx hsol t).deriv

/-- Zero energy derivative (Prop. 2.1): if `D` is skew-adjoint with respect
to `discreteL2Inner dx`, then `\frac{d}{dt}\mathcal{E}(t) = 0`. -/
theorem deriv_discreteEnergy_eq_zero_of_isSkewAdjoint {N : ℕ} [NeZero N] {dx : ℝ}
    {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)} (hD : IsSkewAdjointWrt dx D)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteMaxwell D E H) (t : ℝ) :
    deriv (fun s ↦ discreteEnergy dx (E s) (H s)) t = 0 := by
  rw [deriv_discreteEnergy_of_isSemiDiscreteMaxwell dx hsol t, hD (H t) (E t),
    discreteL2Inner_symm dx (H t) (D (E t)), neg_add_cancel]

/-- Exact energy conservation (Prop. 2.1): if `D` is skew-adjoint
with respect to `discreteL2Inner dx`, then `discreteEnergy dx (E t) (H t)` is constant in `t`. -/
theorem discreteEnergy_eq_const_of_isSkewAdjoint {N : ℕ} [NeZero N] {dx : ℝ}
    {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)} (hD : IsSkewAdjointWrt dx D)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteMaxwell D E H) (t t₀ : ℝ) :
    discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_discreteEnergy_of_isSemiDiscreteMaxwell dx hsol s).differentiableAt)
    (fun s ↦ deriv_discreteEnergy_eq_zero_of_isSkewAdjoint hD hsol s)
    t t₀

end EnergyIdentity

/-! ### Skew-Symmetric Stencil Characterization -/

section SkewStencils

/-- Skew-symmetry condition `\eqref{eq:skew}` on a stencil `w : StencilIdx R → ℝ`:
`w_0 = 0` and `w_{-k} = -w_k` for `1 ≤ k ≤ R`. -/
def IsSkewStencil {R : ℕ} (w : StencilIdx R → ℝ) : Prop :=
  w stencilZero = 0 ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hkR : k ≤ R, w (stencilNegNat k hkR) = -w (stencilOfNat k hkR)

/-- Definitional characterization of `Papers.arxiv_2601_01902.IsSkewStencil`. -/
theorem isSkewStencil_def {R : ℕ} (w : StencilIdx R → ℝ) :
    IsSkewStencil w =
      (w stencilZero = 0 ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hkR : k ≤ R,
          w (stencilNegNat k hkR) = -w (stencilOfNat k hkR)) := by rfl

/-- Equivalent characterization of `Papers.arxiv_2601_01902.IsSkewStencil` as oddness under
`stencilNeg` on all stencil indices `ℓ : StencilIdx R`. -/
@[simp, grind =]
theorem isSkewStencil_iff {R : ℕ} (w : StencilIdx R → ℝ) :
    IsSkewStencil w ↔ ∀ ℓ : StencilIdx R, w (stencilNeg ℓ) = -w ℓ := by
  constructor
  · rintro ⟨hw0, hwk⟩ ℓ
    rcases Int.lt_trichotomy ℓ.1 0 with hneg | hzero | hpos
    · have hk1 : 1 ≤ ℓ.1.natAbs := by omega
      have hkR : ℓ.1.natAbs ≤ R := stencilIdx_natAbs_le ℓ
      have hℓeq : ℓ = stencilNegNat ℓ.1.natAbs hkR := by
        ext; simp only [coe_stencilNegNat]; omega
      have hneq : stencilNeg ℓ = stencilOfNat ℓ.1.natAbs hkR := by
        rw [← stencilNeg_stencilNegNat ℓ.1.natAbs hkR]; exact congrArg stencilNeg hℓeq
      have h1 := hwk ℓ.1.natAbs hk1 hkR
      rw [← hℓeq] at h1
      rw [hneq]
      linarith
    · have hℓeq : ℓ = stencilZero := by ext; exact hzero
      rw [hℓeq, stencilNeg_stencilZero, hw0, neg_zero]
    · have hk1 : 1 ≤ ℓ.1.natAbs := by omega
      have hkR : ℓ.1.natAbs ≤ R := stencilIdx_natAbs_le ℓ
      have hℓeq : ℓ = stencilOfNat ℓ.1.natAbs hkR := by
        ext; simp only [coe_stencilOfNat]; omega
      have hneq : stencilNeg ℓ = stencilNegNat ℓ.1.natAbs hkR := by
        rw [← stencilNeg_stencilOfNat ℓ.1.natAbs hkR]; exact congrArg stencilNeg hℓeq
      have h1 := hwk ℓ.1.natAbs hk1 hkR
      rw [← hℓeq] at h1
      rw [hneq, h1]
  · intro hall
    refine ⟨?_, fun k _ hkR ↦ ?_⟩
    · have h0 := hall stencilZero
      rw [stencilNeg_stencilZero] at h0
      linarith
    · simpa [stencilNeg_stencilOfNat] using hall (stencilOfNat k hkR)

/-- The zero stencil is skew-symmetric. -/
theorem isSkewStencil_zero (R : ℕ) : IsSkewStencil (0 : StencilIdx R → ℝ) := by simp

/-- Any skew-symmetric stencil vanishes at `stencilZero`. -/
theorem IsSkewStencil.zero_apply {R : ℕ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) :
    w stencilZero = 0 := hw.1

/-- Any skew-symmetric stencil satisfies `w (stencilNeg ℓ) = -w ℓ`. -/
theorem IsSkewStencil.neg_apply {R : ℕ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    (ℓ : StencilIdx R) : w (stencilNeg ℓ) = -w ℓ :=
  (isSkewStencil_iff w).mp hw ℓ

/-- Unconditional matrix skew-symmetry: if `IsSkewStencil w`, then `(convMatrix w)ᵀ = -convMatrix w`
for all `N` and `R` (with no restriction on `N`, `R`, or `dx`). -/
theorem transpose_convMatrix_eq_neg_of_isSkewStencil {N R : ℕ} {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) :
    (convMatrix (N := N) w)ᵀ = -convMatrix (N := N) w := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, convMatrix_apply, convMatrix_apply,
    ← Finset.sum_neg_distrib]
  refine (Equiv.sum_comp (stencilNegEquiv R)
    (fun ℓ : StencilIdx R ↦ if stencilIdxToZMod N ℓ = i - j then w ℓ else 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [stencilNegEquiv_apply, stencilIdxToZMod_stencilNeg, hw.neg_apply]
  have heq : (-stencilIdxToZMod N ℓ = i - j) ↔ (stencilIdxToZMod N ℓ = j - i) :=
    ⟨fun h ↦ by calc stencilIdxToZMod N ℓ = -(-stencilIdxToZMod N ℓ) := (neg_neg _).symm
      _ = -(i - j) := by rw [h]
      _ = j - i := neg_sub i j, fun h ↦ by rw [h, neg_sub]⟩
  simp only [heq]
  split_ifs <;> simp

/-- Unconditional skew-adjointness direction (Section 2.2, `\eqref{eq:skew}`): if `IsSkewStencil w`,
then `convOp w` is skew-adjoint with respect to `discreteL2Inner dx` for all `[NeZero N]`, `R`,
and `dx : ℝ`. -/
theorem isSkewAdjointWrt_convOp_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) :
    IsSkewAdjointWrt dx (convOp w : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) := by
  intro u v
  simp only [discreteL2Inner_def, ← convMatrix_mulVec]
  have hdot : (convMatrix w *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (convMatrix w *ᵥ v)) := calc
    (convMatrix w *ᵥ u) ⬝ᵥ v = u ⬝ᵥ ((convMatrix w)ᵀ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = u ⬝ᵥ ((-convMatrix w) *ᵥ v) := by rw [transpose_convMatrix_eq_neg_of_isSkewStencil hw]
    _ = -(u ⬝ᵥ (convMatrix w *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hdot, mul_neg]

/-- Matrix skew-symmetry characterization under `2 * R + 1 ≤ N`: `(convMatrix w)ᵀ = -convMatrix w`
if and only if `IsSkewStencil w`. -/
theorem transpose_convMatrix_eq_neg_iff_isSkewStencil {N R : ℕ} (hRN : 2 * R + 1 ≤ N)
    (w : StencilIdx R → ℝ) :
    (convMatrix (N := N) w)ᵀ = -convMatrix (N := N) w ↔ IsSkewStencil w := by
  refine ⟨fun hT ↦ (isSkewStencil_iff w).mpr fun ℓ ↦ ?_,
    transpose_convMatrix_eq_neg_of_isSkewStencil⟩
  have hent := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℝ ↦ M 0 (stencilIdxToZMod N ℓ)) hT
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hent
  rw [convMatrix_apply_of_le hRN, convMatrix_apply_of_le hRN, zero_sub, sub_zero,
    ← stencilIdxToZMod_stencilNeg, zeroExtendStencil_stencilIdxToZMod hRN,
    zeroExtendStencil_stencilIdxToZMod hRN] at hent
  exact hent

/-- Full skew-adjointness equivalence under the non-aliasing condition `2 * R + 1 ≤ N`
and `dx ≠ 0`: `convOp w` is skew-adjoint with respect to `discreteL2Inner dx` if and only if
`IsSkewStencil w`. -/
theorem isSkewAdjointWrt_convOp_iff_isSkewStencil {N R : ℕ} [NeZero N]
    (hRN : 2 * R + 1 ≤ N) {dx : ℝ} (hdx : dx ≠ 0) (w : StencilIdx R → ℝ) :
    IsSkewAdjointWrt dx (convOp w : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) ↔ IsSkewStencil w := by
  rw [isSkewAdjointWrt_iff_transpose_eq_neg hdx, toMatrix'_convOp,
    transpose_convMatrix_eq_neg_iff_isSkewStencil hRN]

/-- Proposition 2.1 (Discrete energy conservation, `main_inline_references.tex:322-345`):
if `w` satisfies the skew-symmetry condition `\eqref{eq:skew}`, then any solution of the
semi-discrete Maxwell system `\eqref{eq:semidiscrete}` conserves the discrete electromagnetic
energy `\eqref{eq:energy}`: `discreteEnergy dx (E t) (H t) = discreteEnergy dx (E 0) (H 0)`. -/
theorem discreteEnergy_eq_const_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp (N := N) w) E H) (t : ℝ) :
    discreteEnergy dx (E t) (H t) = discreteEnergy dx (E 0) (H 0) :=
  discreteEnergy_eq_const_of_isSkewAdjoint
    (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw) hsol t 0

/-- Corollary 2.2 (Energy stability, skew-adjoint operator form): if `D` is skew-adjoint wrt
`discreteL2Inner dx`, then `‖E(t)‖²_{ℓ²_h} + ‖H(t)‖²_{ℓ²_h} = ‖E(0)‖²_{ℓ²_h} + ‖H(0)‖²_{ℓ²_h}`
for all `t`. -/
theorem energy_stability_of_isSkewAdjoint {N : ℕ} [NeZero N] {dx : ℝ}
    {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)} (hD : IsSkewAdjointWrt dx D)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteMaxwell D E H) (t : ℝ) :
    discreteL2NormSq dx (E t) + discreteL2NormSq dx (H t) =
      discreteL2NormSq dx (E 0) + discreteL2NormSq dx (H 0) := by
  have heq := discreteEnergy_eq_const_of_isSkewAdjoint hD hsol t 0
  simp only [discreteEnergy_def] at heq
  linarith

/-- Corollary 2.2 (Energy stability, `main_inline_references.tex:350-359`): if `w` satisfies
`\eqref{eq:skew}`, then any solution of the semi-discrete Maxwell system `\eqref{eq:semidiscrete}`
satisfies `‖E(t)‖²_{ℓ²_h} + ‖H(t)‖²_{ℓ²_h} = ‖E(0)‖²_{ℓ²_h} + ‖H(0)‖²_{ℓ²_h}` for all `t` (in
particular all `t ≥ 0`). -/
theorem energy_stability_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp (N := N) w) E H) (t : ℝ) :
    discreteL2NormSq dx (E t) + discreteL2NormSq dx (H t) =
      discreteL2NormSq dx (E 0) + discreteL2NormSq dx (H 0) :=
  energy_stability_of_isSkewAdjoint (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw) hsol t

/-- Uniform discrete energy-norm bound from Corollary 2.2 (`main_inline_references.tex:350-359`):
when `0 ≤ dx` and `IsSkewStencil w`, both `‖E(t)‖²_{ℓ²_h}` and `‖H(t)‖²_{ℓ²_h}` remain bounded by
`‖E(0)‖²_{ℓ²_h} + ‖H(0)‖²_{ℓ²_h}` for all `t`. -/
theorem discreteL2NormSq_le_initial_of_isSkewStencil {N R : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 ≤ dx)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp (N := N) w) E H) (t : ℝ) :
    discreteL2NormSq dx (E t) ≤ discreteL2NormSq dx (E 0) + discreteL2NormSq dx (H 0) ∧
      discreteL2NormSq dx (H t) ≤ discreteL2NormSq dx (E 0) + discreteL2NormSq dx (H 0) := by
  have heq := energy_stability_of_isSkewStencil dx hw hsol t
  have hE := discreteL2NormSq_nonneg hdx (E t)
  have hH := discreteL2NormSq_nonneg hdx (H t)
  exact ⟨by linarith, by linarith⟩

end SkewStencils

/-! ### Linear Energy-Constraint Matrix -/

section ConstraintMatrix

/-- Linear energy-constraint matrix `C ∈ ℝ^{(R+1) × (2R+1)}` from `\eqref{eq:full-qP}` (`C w = 0`),
defined by `(C w)_0 = w_0` and `(C w)_k = w_{-k} + w_k` for `1 ≤ k ≤ R`. -/
def constraintMatrix (R : ℕ) : Matrix (Fin (R + 1)) (StencilIdx R) ℝ :=
  Matrix.of fun (k : Fin (R + 1)) (ℓ : StencilIdx R) ↦
    if (k : ℕ) = 0 then
      if ℓ.1 = 0 then 1 else 0
    else
      (if ℓ.1 = -(k : ℤ) then 1 else 0) + (if ℓ.1 = (k : ℤ) then 1 else 0)

/-- Definitional characterization of `Papers.arxiv_2601_01902.constraintMatrix`. -/
theorem constraintMatrix_def (R : ℕ) :
    constraintMatrix R =
      Matrix.of fun (k : Fin (R + 1)) (ℓ : StencilIdx R) ↦
        if (k : ℕ) = 0 then
          if ℓ.1 = 0 then 1 else 0
        else
          (if ℓ.1 = -(k : ℤ) then 1 else 0) + (if ℓ.1 = (k : ℤ) then 1 else 0) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2601_01902.constraintMatrix`. -/
@[simp, grind =]
theorem constraintMatrix_apply (R : ℕ) (k : Fin (R + 1)) (ℓ : StencilIdx R) :
    constraintMatrix R k ℓ =
      if (k : ℕ) = 0 then
        if ℓ.1 = 0 then 1 else 0
      else
        (if ℓ.1 = -(k : ℤ) then 1 else 0) + (if ℓ.1 = (k : ℤ) then 1 else 0) := by rfl

/-- Zeroth row of `constraintMatrix R *ᵥ w` evaluates to `w stencilZero`. -/
@[simp, grind =]
theorem constraintMatrix_mulVec_zero (R : ℕ) (w : StencilIdx R → ℝ) :
    (constraintMatrix R *ᵥ w) 0 = w stencilZero := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ ℓ : StencilIdx R,
      constraintMatrix R 0 ℓ * w ℓ = if ℓ = stencilZero then w ℓ else 0 := by
    intro ℓ
    have heq : (ℓ.1 = 0) ↔ (ℓ = stencilZero) := by simp [Subtype.ext_iff]
    simp only [constraintMatrix_apply, Fin.val_zero, ↓reduceIte, heq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ]
  simp

/-- Positive-index rows of `constraintMatrix R *ᵥ w`: `(C *ᵥ w) k.succ = w_{-(k+1)} + w_{k+1}`. -/
@[simp, grind =]
theorem constraintMatrix_mulVec_succ (R : ℕ) (w : StencilIdx R → ℝ) (k : Fin R) :
    (constraintMatrix R *ᵥ w) k.succ =
      w (stencilNegNat ((k : ℕ) + 1) k.isLt) + w (stencilOfNat ((k : ℕ) + 1) k.isLt) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ ℓ : StencilIdx R,
      constraintMatrix R k.succ ℓ * w ℓ =
        (if ℓ = stencilNegNat ((k : ℕ) + 1) k.isLt then w ℓ else 0) +
          (if ℓ = stencilOfNat ((k : ℕ) + 1) k.isLt then w ℓ else 0) := by
    intro ℓ
    have hneg : (ℓ.1 = -(((k : ℕ) + 1 : ℕ) : ℤ)) ↔
        (ℓ = stencilNegNat ((k : ℕ) + 1) k.isLt) := by simp [Subtype.ext_iff]
    have hpos : (ℓ.1 = (((k : ℕ) + 1 : ℕ) : ℤ)) ↔
        (ℓ = stencilOfNat ((k : ℕ) + 1) k.isLt) := by simp [Subtype.ext_iff]
    simp only [constraintMatrix_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, hneg, hpos,
      add_mul]
    congr 1 <;> split_ifs <;> simp
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib]
  simp

/-- Skew equivalence (`\eqref{eq:full-qP}`): `constraintMatrix R *ᵥ w = 0 ↔ IsSkewStencil w`. -/
theorem constraintMatrix_mulVec_eq_zero_iff {R : ℕ} (w : StencilIdx R → ℝ) :
    constraintMatrix R *ᵥ w = 0 ↔ IsSkewStencil w := by
  rw [funext_iff, Fin.forall_fin_succ, isSkewStencil_def]
  simp only [Pi.zero_apply, constraintMatrix_mulVec_zero, constraintMatrix_mulVec_succ]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h k hk1 hkR
    let kf : Fin R := ⟨k - 1, by omega⟩
    have hkf : (kf : ℕ) + 1 = k := by simp [kf]; omega
    have hsucc := h kf
    have hneg : stencilNegNat ((kf : ℕ) + 1) kf.isLt = stencilNegNat k hkR := by ext; simp [hkf]
    have hpos : stencilOfNat ((kf : ℕ) + 1) kf.isLt = stencilOfNat k hkR := by ext; simp [hkf]
    rw [hneg, hpos] at hsucc
    exact add_eq_zero_iff_eq_neg.mp hsucc
  · intro h k
    rw [h ((k : ℕ) + 1) (Nat.succ_pos _) k.isLt, neg_add_cancel]

/-- Full skew-constraint equivalence under `2 * R + 1 ≤ N` and `dx ≠ 0`:
`constraintMatrix R *ᵥ w = 0 ↔ IsSkewAdjointWrt dx (convOp w)`. -/
theorem constraintMatrix_mulVec_eq_zero_iff_isSkewAdjointWrt {N R : ℕ} [NeZero N]
    (hRN : 2 * R + 1 ≤ N) {dx : ℝ} (hdx : dx ≠ 0) (w : StencilIdx R → ℝ) :
    constraintMatrix R *ᵥ w = 0 ↔
      IsSkewAdjointWrt dx (convOp w : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :=
  (constraintMatrix_mulVec_eq_zero_iff w).trans
    (isSkewAdjointWrt_convOp_iff_isSkewStencil hRN hdx w).symm

/-- Gram matrix identity `C * Cᵀ = diag(1, 2, ..., 2)` for `constraintMatrix R`, showing that its
rows are pairwise orthogonal and strictly positive in norm. -/
@[simp, grind =]
theorem constraintMatrix_mul_transpose (R : ℕ) :
    constraintMatrix R * (constraintMatrix R)ᵀ =
      Matrix.diagonal fun k : Fin (R + 1) ↦ if (k : ℕ) = 0 then (1 : ℝ) else 2 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    by_cases hi0 : (i : ℕ) = 0
    · have hterm : ∀ ℓ : StencilIdx R,
          constraintMatrix R i ℓ * constraintMatrix R i ℓ =
            if ℓ = stencilZero then (1 : ℝ) else 0 := by
        intro ℓ
        have heq : (ℓ.1 = 0) ↔ (ℓ = stencilZero) := by simp [Subtype.ext_iff]
        simp only [constraintMatrix_apply, hi0, ↓reduceIte, heq]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ]
      simp [hi0]
    · have hiR : (i : ℕ) ≤ R := Nat.lt_succ_iff.mp i.isLt
      have hterm : ∀ ℓ : StencilIdx R,
          constraintMatrix R i ℓ * constraintMatrix R i ℓ =
            (if ℓ = stencilNegNat (i : ℕ) hiR then (1 : ℝ) else 0) +
              (if ℓ = stencilOfNat (i : ℕ) hiR then 1 else 0) := by
        intro ℓ
        have hneg : (ℓ.1 = -(i : ℤ)) ↔ (ℓ = stencilNegNat (i : ℕ) hiR) := by
          simp [Subtype.ext_iff]
        have hpos : (ℓ.1 = (i : ℤ)) ↔ (ℓ = stencilOfNat (i : ℕ) hiR) := by
          simp [Subtype.ext_iff]
        have hne : stencilNegNat (i : ℕ) hiR ≠ stencilOfNat (i : ℕ) hiR := by
          intro h
          have hv := congrArg (fun x : StencilIdx R ↦ (x : ℤ)) h
          simp only [coe_stencilNegNat, coe_stencilOfNat] at hv
          omega
        simp only [constraintMatrix_apply, hi0, ↓reduceIte, hneg, hpos]
        by_cases hln : ℓ = stencilNegNat (i : ℕ) hiR
        · simp [hln, hne]
        · by_cases hlp : ℓ = stencilOfNat (i : ℕ) hiR
          · simp [hlp, hne.symm]
          · simp [hln, hlp]
      rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hi0, ite_false]
      norm_num
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [constraintMatrix_apply]
    split_ifs <;> simp <;> omega

/-- Explicit determinant `(C * Cᵀ).det = 2 ^ R`, matching the diagonal form `diag(1, 2, ..., 2)`. -/
theorem det_constraintMatrix_mul_transpose (R : ℕ) :
    (constraintMatrix R * (constraintMatrix R)ᵀ).det = (2 : ℝ) ^ R := by
  rw [constraintMatrix_mul_transpose, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- Invertibility of the Gram matrix determinant `(C * Cᵀ).det`, justifying the affine projection
formula `(C Cᵀ)⁻¹`. -/
theorem isUnit_det_constraintMatrix_mul_transpose (R : ℕ) :
    IsUnit (constraintMatrix R * (constraintMatrix R)ᵀ).det := by
  rw [det_constraintMatrix_mul_transpose]
  exact (pow_ne_zero R (two_ne_zero (α := ℝ))).isUnit

/-- Full row rank of the linear constraint matrix: `(constraintMatrix R).rank = R + 1`. -/
@[simp, grind =]
theorem rank_constraintMatrix (R : ℕ) : (constraintMatrix R).rank = R + 1 := by
  rw [← Matrix.rank_self_mul_transpose, constraintMatrix_mul_transpose, Matrix.rank_diagonal]
  have hne : ∀ k : Fin (R + 1), (if (k : ℕ) = 0 then (1 : ℝ) else 2) ≠ 0 := by
    intro k; split_ifs <;> norm_num
  let e : { k : Fin (R + 1) // (if (k : ℕ) = 0 then (1 : ℝ) else 2) ≠ 0 } ≃ Fin (R + 1) :=
    { toFun := Subtype.val
      invFun := fun k ↦ ⟨k, hne k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

end ConstraintMatrix

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Classical second-order centered-difference stencil `w_{-1} = -1/(2 \Delta x)`, `w_0 = 0`,
`w_1 = 1/(2 \Delta x)` on `StencilIdx 1`. -/
noncomputable def centeredDiffStencil (dx : ℝ) : StencilIdx 1 → ℝ :=
  fun ℓ ↦ (ℓ.1 : ℝ) / (2 * dx)

/-- Definitional characterization of `Papers.arxiv_2601_01902.centeredDiffStencil`. -/
theorem centeredDiffStencil_def (dx : ℝ) :
    centeredDiffStencil dx = fun ℓ ↦ (ℓ.1 : ℝ) / (2 * dx) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.centeredDiffStencil`. -/
@[simp, grind =]
theorem centeredDiffStencil_apply (dx : ℝ) (ℓ : StencilIdx 1) :
    centeredDiffStencil dx ℓ = (ℓ.1 : ℝ) / (2 * dx) := by rfl

/-- For every `dx : ℝ`, `centeredDiffStencil dx` satisfies `IsSkewStencil`. -/
theorem isSkewStencil_centeredDiffStencil (dx : ℝ) :
    IsSkewStencil (centeredDiffStencil dx) := by
  rw [isSkewStencil_iff]
  intro ℓ
  simp [centeredDiffStencil_apply, neg_div]

private def cosFourMode (i : ZMod 4) : ℝ :=
  if i = 0 then 1 else if i = 2 then -1 else 0

private def sinFourMode (i : ZMod 4) : ℝ :=
  if i = 1 then 1 else if i = 3 then -1 else 0

private lemma cosFourMode_zero : cosFourMode 0 = 1 := by
  simp only [cosFourMode, ite_true]

private lemma cosFourMode_one : cosFourMode 1 = 0 := by
  simp only [cosFourMode, show (1 : ZMod 4) ≠ 0 by decide,
    show (1 : ZMod 4) ≠ 2 by decide, ite_false]

private lemma cosFourMode_two : cosFourMode 2 = -1 := by
  simp only [cosFourMode, show (2 : ZMod 4) ≠ 0 by decide, ite_false, ite_true]

private lemma cosFourMode_three : cosFourMode 3 = 0 := by
  simp only [cosFourMode, show (3 : ZMod 4) ≠ 0 by decide,
    show (3 : ZMod 4) ≠ 2 by decide, ite_false]

private lemma sinFourMode_zero : sinFourMode 0 = 0 := by
  simp only [sinFourMode, show (0 : ZMod 4) ≠ 1 by decide,
    show (0 : ZMod 4) ≠ 3 by decide, ite_false]

private lemma sinFourMode_one : sinFourMode 1 = 1 := by
  simp only [sinFourMode, ite_true]

private lemma sinFourMode_two : sinFourMode 2 = 0 := by
  simp only [sinFourMode, show (2 : ZMod 4) ≠ 1 by decide,
    show (2 : ZMod 4) ≠ 3 by decide, ite_false]

private lemma sinFourMode_three : sinFourMode 3 = -1 := by
  simp only [sinFourMode, show (3 : ZMod 4) ≠ 1 by decide, ite_false, ite_true]

private lemma zmod4_neg_one : (-1 : ZMod 4) = 3 := by decide
private lemma zmod4_four : (4 : ZMod 4) = 0 := by decide

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma sum_zmod4 (f : ZMod 4 → ℝ) :
    (∑ i : ZMod 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma convOp_centeredDiff_quarter_cos :
    convOp (N := 4) (centeredDiffStencil (1 / 4)) cosFourMode = (-4 : ℝ) • sinFourMode := by
  ext i
  rw [convOp_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three]
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    (simp only [stencilEquivFin_apply, stencilIdxToZMod_apply, centeredDiffStencil_apply,
       Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
  · rw [zmod4_neg_one, cosFourMode_three, cosFourMode_one, sinFourMode_zero]; norm_num
  · rw [cosFourMode_zero, cosFourMode_two, sinFourMode_one]; norm_num
  · rw [cosFourMode_one, cosFourMode_three, sinFourMode_two]; norm_num
  · rw [zmod4_four, cosFourMode_two, cosFourMode_zero, sinFourMode_three]; norm_num

private lemma convOp_centeredDiff_quarter_sin :
    convOp (N := 4) (centeredDiffStencil (1 / 4)) sinFourMode = (4 : ℝ) • cosFourMode := by
  ext i
  rw [convOp_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three]
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    (simp only [stencilEquivFin_apply, stencilIdxToZMod_apply, centeredDiffStencil_apply,
       Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
  · rw [zmod4_neg_one, sinFourMode_three, sinFourMode_one, cosFourMode_zero]; norm_num
  · rw [sinFourMode_zero, sinFourMode_two, cosFourMode_one]; norm_num
  · rw [sinFourMode_one, sinFourMode_three, cosFourMode_two]; norm_num
  · rw [zmod4_four, sinFourMode_zero, sinFourMode_two, cosFourMode_three]; norm_num

private lemma discreteL2NormSq_cosFourMode :
    discreteL2NormSq (N := 4) (1 / 4) cosFourMode = 1 / 2 := by
  rw [discreteL2NormSq_def, discreteL2Inner_def, dotProduct, sum_zmod4,
    cosFourMode_zero, cosFourMode_one, cosFourMode_two, cosFourMode_three]
  norm_num

private lemma discreteL2NormSq_sinFourMode :
    discreteL2NormSq (N := 4) (1 / 4) sinFourMode = 1 / 2 := by
  rw [discreteL2NormSq_def, discreteL2Inner_def, dotProduct, sum_zmod4,
    sinFourMode_zero, sinFourMode_one, sinFourMode_two, sinFourMode_three]
  norm_num

/-- Positive intended-domain non-vacuity witness on `N = 4`, `R = 1`, `dx = 1 / 4` (`L = 1`):
the centered-difference stencil satisfies `IsSkewStencil`, `C *ᵥ w = 0`, `rank C = 2`,
`IsSkewAdjointWrt (1 / 4) (convOp w)`, and admits a non-constant, nonzero time-dependent solution
`(E, H)` to `IsSemiDiscreteMaxwell (convOp w) E H` whose discrete energy is identically `1 / 4`. -/
theorem nonvacuity_witness_four_one :
    let w := centeredDiffStencil (1 / 4)
    let D : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := convOp w
    gridStep 1 4 = 1 / 4 ∧
      gridPoint 1 4 (2 : ZMod 4) = 1 / 2 ∧
      IsSkewStencil w ∧
      constraintMatrix 1 *ᵥ w = 0 ∧
      (constraintMatrix 1).rank = 2 ∧
      IsSkewAdjointWrt (1 / 4) D ∧
      ∃ E H : ℝ → ZMod 4 → ℝ,
        IsSemiDiscreteMaxwell D E H ∧
          (∀ t : ℝ, discreteEnergy (1 / 4) (E t) (H t) = 1 / 4) ∧
          E 0 ≠ 0 ∧
          ∃ t : ℝ, H t ≠ H 0 := by
  let w := centeredDiffStencil (1 / 4)
  let D : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := convOp w
  have hw : IsSkewStencil w := isSkewStencil_centeredDiffStencil (1 / 4)
  have hCw : constraintMatrix 1 *ᵥ w = 0 := (constraintMatrix_mulVec_eq_zero_iff w).mpr hw
  have hD : IsSkewAdjointWrt (1 / 4) D := isSkewAdjointWrt_convOp_of_isSkewStencil (1 / 4) hw
  let E : ℝ → ZMod 4 → ℝ := fun t ↦ Real.cos (4 * t) • cosFourMode
  let H : ℝ → ZMod 4 → ℝ := fun t ↦ (-Real.sin (4 * t)) • sinFourMode
  refine ⟨by norm_num [gridStep_def], ?_, hw, hCw, by simp, hD, E, H, ?_, ?_, ?_, ?_⟩
  · have hval : (2 : ZMod 4).val = 2 := by decide
    rw [gridPoint_apply, hval, gridStep_def]
    norm_num
  · intro t
    have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (4 * s)) (-Real.sin (4 * t) * 4) t :=
      (Real.hasDerivAt_cos (4 * t)).comp t h4
    have hsin : HasDerivAt (fun s : ℝ ↦ -Real.sin (4 * s)) (-(Real.cos (4 * t) * 4)) t :=
      ((Real.hasDerivAt_sin (4 * t)).comp t h4).neg
    have hDE : D (E t) = (-(Real.cos (4 * t) * 4)) • sinFourMode := by
      simp only [E, map_smul, D, w, convOp_centeredDiff_quarter_cos, smul_smul]
      congr 1; ring
    have hDH : D (H t) = (-Real.sin (4 * t) * 4) • cosFourMode := by
      simp only [H, map_smul, D, w, convOp_centeredDiff_quarter_sin, smul_smul]
    exact ⟨hDH ▸ hcos.smul_const cosFourMode, hDE ▸ hsin.smul_const sinFourMode⟩
  · intro t
    rw [discreteEnergy_def, discreteL2NormSq_smul, discreteL2NormSq_smul,
      discreteL2NormSq_cosFourMode, discreteL2NormSq_sinFourMode]
    have htrig := Real.cos_sq_add_sin_sq (4 * t)
    nlinarith
  · intro h0
    have hev := congrFun h0 0
    simp [E, cosFourMode_zero] at hev
  · refine ⟨Real.pi / 8, ?_⟩
    intro hpi
    have hev := congrFun hpi 1
    have harg : (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 := by ring
    simp [H, sinFourMode_one, harg, Real.sin_pi_div_two] at hev

/-- Negative witness on `N = 4`, `R = 1`, `dx = 1 / 4`: the identity stencil (`w_0 = 1`,
`w_{\pm 1} = 0`) is neither skew-symmetric nor skew-adjoint, satisfies `C *ᵥ w ≠ 0`, and admits a
solution to `IsSemiDiscreteMaxwell` with strictly positive energy derivative. -/
theorem non_skew_energy_nonconservation_witness :
    let w : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ = stencilZero then 1 else 0
    let D : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := convOp w
    ¬ IsSkewStencil w ∧
      constraintMatrix 1 *ᵥ w ≠ 0 ∧
      ¬ IsSkewAdjointWrt (1 / 4) D ∧
      ∃ E : ℝ → ZMod 4 → ℝ,
        IsSemiDiscreteMaxwell D E E ∧
          deriv (fun s ↦ discreteEnergy (1 / 4) (E s) (E s)) 0 = 2 := by
  let w : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ = stencilZero then 1 else 0
  let D : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := convOp w
  let E : ℝ → ZMod 4 → ℝ := fun t _ ↦ Real.exp t
  have hnot : ¬ IsSkewStencil w := by
    intro hw
    have h0 := hw.zero_apply
    simp [w] at h0
  have hCne : constraintMatrix 1 *ᵥ w ≠ 0 := mt (constraintMatrix_mulVec_eq_zero_iff w).mp hnot
  have hDne : ¬ IsSkewAdjointWrt (1 / 4) D := by
    have hRN : 2 * 1 + 1 ≤ 4 := by decide
    have hdx : (1 / 4 : ℝ) ≠ 0 := by norm_num
    rwa [isSkewAdjointWrt_convOp_iff_isSkewStencil hRN hdx]
  have hDid : ∀ u : ZMod 4 → ℝ, D u = u := by
    intro u; ext i; simp [D, w, convOp_apply]
  have hsol : IsSemiDiscreteMaxwell D E E := by
    intro t
    have hderiv : HasDerivAt E (E t) t := by
      rw [hasDerivAt_pi]
      intro i
      exact Real.hasDerivAt_exp t
    rw [hDid (E t)]
    exact ⟨hderiv, hderiv⟩
  refine ⟨hnot, hCne, hDne, E, hsol, ?_⟩
  rw [deriv_discreteEnergy_of_isSemiDiscreteMaxwell (1 / 4) hsol 0, hDid (E 0)]
  have hnorm : discreteL2Inner (1 / 4) (E 0) (E 0) = 1 := by
    rw [discreteL2Inner_def, dotProduct]
    change 1 / 4 * ∑ i : Fin 4, E 0 i * E 0 i = 1
    rw [Fin.sum_univ_four]
    simp [E]
    norm_num
  rw [hnorm]
  norm_num

/-- Sharpness of `dx ≠ 0` in `isSkewAdjointWrt_iff_transpose_eq_neg` and
`isSkewAdjointWrt_convOp_iff_isSkewStencil`: at `dx = 0` on `N = 4`, `R = 1`, the constant stencil
`w ≡ 1` gives a `convOp w` that is `IsSkewAdjointWrt 0` even though `¬ IsSkewStencil w` and
`(convMatrix w)ᵀ ≠ -convMatrix w`. -/
theorem dx_zero_sharpness_witness :
    let w : StencilIdx 1 → ℝ := fun _ ↦ 1
    IsSkewAdjointWrt (0 : ℝ) (convOp (N := 4) w : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ)) ∧
      ¬ IsSkewStencil w ∧
      (convMatrix (N := 4) w)ᵀ ≠ -convMatrix (N := 4) w := by
  let w : StencilIdx 1 → ℝ := fun _ ↦ 1
  refine ⟨fun u v ↦ by simp [discreteL2Inner_def], fun hw ↦ by simpa using hw.zero_apply, ?_⟩
  intro hT
  have hent := congrArg (fun M : Matrix (ZMod 4) (ZMod 4) ℝ ↦ M 0 0) hT
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hent
  have hRN : 2 * 1 + 1 ≤ 4 := by decide
  rw [convMatrix_apply_of_le hRN, sub_zero, ← stencilIdxToZMod_stencilZero 4 1,
    zeroExtendStencil_stencilIdxToZMod hRN] at hent
  norm_num [w] at hent

/-- Sharpness of `2 * R + 1 ≤ N` in `convMatrix_apply_of_le`: on `N = 2`, `R = 1`
(where `2 * R + 1 = 3 > 2`), wrap-around aliasing gives `convMatrix w 0 1 = 2` while
`zeroExtendStencil 1 2 w 1 = 0`. -/
theorem wrap_around_toeplitz_sharpness_witness :
    let w : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = 0 then 0 else 1
    convMatrix (N := 2) w 0 1 = 2 ∧ zeroExtendStencil 1 2 w (1 - 0) = 0 := by
  let w : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = 0 then 0 else 1
  refine ⟨?_, ?_⟩
  · rw [convMatrix_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three]
    simp [stencilEquivFin_apply, stencilIdxToZMod_apply]
    norm_num [w]
  · rw [sub_zero]
    have hnot : ¬ ∃ ℓ : StencilIdx 1,
        stencilIdxToZMod 2 ℓ = (1 : ZMod 2) ∧
          ∀ ℓ' : StencilIdx 1, stencilIdxToZMod 2 ℓ' = (1 : ZMod 2) → ℓ' = ℓ := by
      rintro ⟨ℓ, _, hun⟩
      have hpos : stencilIdxToZMod 2 (stencilOfNat 1 le_rfl) = (1 : ZMod 2) := by
        simp [stencilIdxToZMod_apply]
      have hneg : stencilIdxToZMod 2 (stencilNegNat 1 le_rfl) = (1 : ZMod 2) := by
        simp [stencilIdxToZMod_apply]
      have hv := congrArg (fun x : StencilIdx 1 ↦ (x : ℤ)) ((hun _ hpos).trans (hun _ hneg).symm)
      simp at hv
    simp only [zeroExtendStencil_def, hnot, ↓reduceDIte]

/-- Sharpness of `2 * R + 1 ≤ N` in `isSkewAdjointWrt_convOp_iff_isSkewStencil`: on `N = 3`,
`R = 2` (where `2 * R + 1 = 5 > 3`) with `dx = 1 / 3`, the aliased stencil `w = (1, -1, 0, 0, 0)`
induces a skew-adjoint operator `(D u)_i = u_{i+1} - u_{i-1}` even though `¬ IsSkewStencil w`. -/
theorem wrap_around_skew_sharpness_witness :
    let w : StencilIdx 2 → ℝ := fun ℓ ↦ if ℓ.1 = -2 then 1 else if ℓ.1 = -1 then -1 else 0
    IsSkewAdjointWrt (1 / 3 : ℝ) (convOp (N := 3) w : (ZMod 3 → ℝ) →ₗ[ℝ] (ZMod 3 → ℝ)) ∧
      ¬ IsSkewStencil w := by
  let w : StencilIdx 2 → ℝ := fun ℓ ↦ if ℓ.1 = -2 then 1 else if ℓ.1 = -1 then -1 else 0
  let wskew : StencilIdx 1 → ℝ := fun ℓ ↦ (ℓ.1 : ℝ)
  have hwskew : IsSkewStencil wskew := (isSkewStencil_iff wskew).mpr fun ℓ ↦ by simp [wskew]
  have hop : (convOp (N := 3) w : (ZMod 3 → ℝ) →ₗ[ℝ] (ZMod 3 → ℝ)) =
      (convOp (N := 3) wskew : (ZMod 3 → ℝ) →ₗ[ℝ] (ZMod 3 → ℝ)) := by
    apply LinearMap.ext
    intro u
    ext i
    rw [convOp_apply, ← Equiv.sum_comp (stencilEquivFin 2), Fin.sum_univ_five]
    rw [convOp_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three]
    simp only [stencilEquivFin_apply, stencilIdxToZMod_apply, w, wskew]
    have h2 : (-2 : ZMod 3) = (1 : ZMod 3) := by decide
    norm_num
    rw [h2]
    ring
  refine ⟨?_, ?_⟩
  · rw [hop]
    exact isSkewAdjointWrt_convOp_of_isSkewStencil (1 / 3 : ℝ) hwskew
  · intro hw
    have hneg := hw.neg_apply (stencilOfNat 2 le_rfl)
    simp at hneg

end Witnesses

end Papers.arxiv_2601_01902
