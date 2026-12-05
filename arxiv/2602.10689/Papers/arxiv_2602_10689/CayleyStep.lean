module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, Yingxi Miao, Haocheng Yang,
   "An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation",
   arXiv:2602.10689 (v1), https://arxiv.org/abs/2602.10689. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2602_10689.SkewCayley
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Crank–Nicolson Precession Step and Explicit `3 × 3` Rodrigues–Cayley Formula

Formalization in Lean 4 (under standard Lean axioms) of the Crank–Nicolson time-stepping analysis
for linear gyromagnetic precession and its closed-form $3 \times 3$ Rodrigues–Cayley update from
Section 3 of Changjian Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure
Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`,
https://arxiv.org/abs/2602.10689).

## Main declarations

- **3D cross-product skew-symmetric matrix**: `crossRightMatrix`,
  `crossRightMatrix_eq_neg_crossProductMatrix`, `crossRightMatrix_mulVec`,
  `transpose_crossRightMatrix`, `one_sub_half_dt_crossRightMatrix_mulVec`,
  `one_add_half_dt_crossRightMatrix_mulVec_eq_iff`.
- **Crank–Nicolson precession step and explicit $3 \times 3$ Rodrigues–Cayley formula**:
  `IsCrankNicolsonPrecessionStep`, `isCrankNicolsonPrecessionStep_iff_div_dt`,
  `isCrankNicolsonPrecessionStep_iff_matrix_eq`,
  `dotProduct_self_eq_of_isCrankNicolsonPrecessionStep`,
  `norm_toLp_eq_of_isCrankNicolsonPrecessionStep`, `cayleyScaleFactor`, `one_le_cayleyScaleFactor`,
  `cayleyScaleFactor_pos`, `det_one_add_smul_crossRightMatrix`,
  `invOneAddSmulCrossRightMatrix`, `inv_one_add_smul_crossRightMatrix`, `explicitCayleyMatrix`,
  `skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix`, `det_explicitCayleyMatrix`,
  `explicitCayleyMatrix_mem_specialOrthogonalGroup`, `opNorm_explicitCayleyMatrix_eq_one`,
  `isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix`,
  `existsUnique_isCrankNicolsonPrecessionStep`.
- **Section 3 statement discrepancy analysis**: `printedRhsMatrixLine266`,
  `one_sub_half_dt_crossRightMatrix_zero_two`, `inv_one_add_mul_one_sub_half_dt_crossRightMatrix`,
  `printedRhsMatrixLine266_counterexample`, `printedCayleyMatrixLines281`,
  `printedCayleyMatrixLines281_counterexample`,
  `cayleyScaleFactor_ne_det_explicitCayleyMatrix_of_ne_zero`,
  `cayleyScaleFactor_eq_det_explicitCayleyMatrix_iff`,
  `cayleyScaleFactor_ne_det_explicitCayleyMatrix_witness`
  (all in `Papers.«arxiv-2602.10689»`).

## Source correspondence

- `draft1_simulation_v1.tex` (`arXiv:2602.10689v1`), Section 3
  ("Proposed method"), lines 227–287 and 294:
  - Linear precession model `\label{eq-CN}` (lines 227–231) and Crank–Nicolson step
    `\label{eq-CN_1}` with inner-product norm preservation (lines 231–238):
    `IsCrankNicolsonPrecessionStep`, `isCrankNicolsonPrecessionStep_iff_div_dt`,
    `dotProduct_self_eq_of_isCrankNicolsonPrecessionStep`,
    `norm_toLp_eq_of_isCrankNicolsonPrecessionStep`.
  - Explicit $3 \times 3$ linear system (lines 240–254) and skew-symmetric matrix representation
    `m ↦ m ⨯₃ a` (line 294): `crossRightMatrix`, `crossRightMatrix_mulVec`,
    `transpose_crossRightMatrix`, `one_add_half_dt_crossRightMatrix_mulVec_eq_iff`.
  - Closed-form $3 \times 3$ Cayley update and scale factor $S$ (lines 255–287):
    `cayleyScaleFactor`, `invOneAddSmulCrossRightMatrix`, `explicitCayleyMatrix`,
    `det_one_add_smul_crossRightMatrix`,
    `skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix`,
    `isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix`.

## Formalization notes

In `arXiv:2602.10689v1`, Section 3 (lines 266, 281–285, and 287), three algebraic typos appear in
the displayed $3 \times 3$ coordinate formulas while the surrounding matrix formulation
`A = (I + β C)⁻¹ (I - β C)` (`\label{eq:A_def}`) is sound:
1. Line 266 prints the `(1, 3)` (0-indexed `(0, 2)`) entry of `I - β C` as
   `\frac{1}{2} \Delta t a_3` rather than `\frac{1}{2} \Delta t a_2` (`printedRhsMatrixLine266`,
   `printedRhsMatrixLine266_counterexample`, repaired by
   `one_sub_half_dt_crossRightMatrix_zero_two` and
   `inv_one_add_mul_one_sub_half_dt_crossRightMatrix`).
2. Lines 281–285 print the $3 \times 3$ numerator of `A = (I + β C)⁻¹ (I - β C)` with un-doubled
   quadratic off-diagonal terms `β² a_i a_j` and diagonal entries `1 + β² a_i²` rather than
   `2 β² a_i a_j` and `1 + β² (a_i² - a_j² - a_k²)` (`printedCayleyMatrixLines281`,
   `printedCayleyMatrixLines281_counterexample`, repaired by `explicitCayleyMatrix` and
   `skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix`).
3. Line 287 writes `S = \det(A) = 1 + β² (a_1² + a_2² + a_3²)`; in fact `S = \det(I + β C)`
   whereas `\det(A) = 1` (`det_one_add_smul_crossRightMatrix`, `det_explicitCayleyMatrix`,
   `cayleyScaleFactor_ne_det_explicitCayleyMatrix_of_ne_zero`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2602_10689

/-! ### 1. 3D Cross-Product Skew-Symmetric Matrix -/

/-- The `3 × 3` real skew-symmetric matrix representing right cross-product `m ↦ m ⨯₃ a` on
`Fin 3 → ℝ`, defined directly as `-TauCeti.crossProductMatrix ℝ a`. -/
def crossRightMatrix (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -TauCeti.crossProductMatrix ℝ a

theorem crossRightMatrix_def (a : Fin 3 → ℝ) :
    crossRightMatrix a = -TauCeti.crossProductMatrix ℝ a :=
  rfl

theorem crossRightMatrix_eq_neg_crossProductMatrix (a : Fin 3 → ℝ) :
    crossRightMatrix a = -TauCeti.crossProductMatrix ℝ a :=
  rfl

theorem crossRightMatrix_eq_crossProductMatrix_neg (a : Fin 3 → ℝ) :
    crossRightMatrix a = TauCeti.crossProductMatrix ℝ (-a) := by
  rw [crossRightMatrix_def, map_neg]

private lemma crossRightMatrix_entry (a : Fin 3 → ℝ) (i j : Fin 3) :
    crossRightMatrix a i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => a 2 | ⟨0, _⟩, ⟨2, _⟩ => -a 1
      | ⟨1, _⟩, ⟨0, _⟩ => -a 2 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => a 0
      | ⟨2, _⟩, ⟨0, _⟩ => a 1 | ⟨2, _⟩, ⟨1, _⟩ => -a 0 | ⟨2, _⟩, ⟨2, _⟩ => 0 := by
  rw [crossRightMatrix_def, Matrix.neg_apply, TauCeti.crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem crossRightMatrix_zero_zero (a : Fin 3 → ℝ) :
    crossRightMatrix a 0 0 = 0 := crossRightMatrix_entry a 0 0
@[simp, grind =] theorem crossRightMatrix_zero_one (a : Fin 3 → ℝ) :
    crossRightMatrix a 0 1 = a 2 := crossRightMatrix_entry a 0 1
@[simp, grind =] theorem crossRightMatrix_zero_two (a : Fin 3 → ℝ) :
    crossRightMatrix a 0 2 = -a 1 := crossRightMatrix_entry a 0 2
@[simp, grind =] theorem crossRightMatrix_one_zero (a : Fin 3 → ℝ) :
    crossRightMatrix a 1 0 = -a 2 := crossRightMatrix_entry a 1 0
@[simp, grind =] theorem crossRightMatrix_one_one (a : Fin 3 → ℝ) :
    crossRightMatrix a 1 1 = 0 := crossRightMatrix_entry a 1 1
@[simp, grind =] theorem crossRightMatrix_one_two (a : Fin 3 → ℝ) :
    crossRightMatrix a 1 2 = a 0 := crossRightMatrix_entry a 1 2
@[simp, grind =] theorem crossRightMatrix_two_zero (a : Fin 3 → ℝ) :
    crossRightMatrix a 2 0 = a 1 := crossRightMatrix_entry a 2 0
@[simp, grind =] theorem crossRightMatrix_two_one (a : Fin 3 → ℝ) :
    crossRightMatrix a 2 1 = -a 0 := crossRightMatrix_entry a 2 1
@[simp, grind =] theorem crossRightMatrix_two_two (a : Fin 3 → ℝ) :
    crossRightMatrix a 2 2 = 0 := crossRightMatrix_entry a 2 2

@[simp, grind =]
theorem crossRightMatrix_zero : crossRightMatrix 0 = 0 := by
  simp [crossRightMatrix_def]

@[simp]
theorem crossRightMatrix_add (a b : Fin 3 → ℝ) :
    crossRightMatrix (a + b) = crossRightMatrix a + crossRightMatrix b := by
  simp [crossRightMatrix_def, add_comm]

@[simp]
theorem crossRightMatrix_neg (a : Fin 3 → ℝ) :
    crossRightMatrix (-a) = -crossRightMatrix a := by
  simp [crossRightMatrix_def]

@[simp]
theorem crossRightMatrix_smul (c : ℝ) (a : Fin 3 → ℝ) :
    crossRightMatrix (c • a) = c • crossRightMatrix a := by
  simp [crossRightMatrix_def]

/-- Matrix-vector multiplication by `crossRightMatrix a` computes the right cross product
`m ⨯₃ a`. -/
@[simp, grind =]
theorem crossRightMatrix_mulVec (a m : Fin 3 → ℝ) :
    crossRightMatrix a *ᵥ m = m ⨯₃ a := by
  rw [crossRightMatrix_def, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec, cross_anticomm]

/-- For every `a : Fin 3 → ℝ`, `crossRightMatrix a` is skew-symmetric. -/
@[simp]
theorem transpose_crossRightMatrix (a : Fin 3 → ℝ) :
    (crossRightMatrix a)ᵀ = -crossRightMatrix a := by
  rw [crossRightMatrix_def, Matrix.transpose_neg, TauCeti.transpose_crossProductMatrix]

/-- Componentwise expansion of `(1 - (dt / 2) • crossRightMatrix a) *ᵥ mPrev` into the explicit
three-component right-hand side vector of the linear precession Crank–Nicolson system. -/
theorem one_sub_half_dt_crossRightMatrix_mulVec (dt : ℝ) (a mPrev : Fin 3 → ℝ) :
    (1 - (dt / 2) • crossRightMatrix a) *ᵥ mPrev =
      ![mPrev 0 + (dt / 2) * (a 1 * mPrev 2 - a 2 * mPrev 1),
        mPrev 1 + (dt / 2) * (a 2 * mPrev 0 - a 0 * mPrev 2),
        mPrev 2 + (dt / 2) * (a 0 * mPrev 1 - a 1 * mPrev 0)] := by
  ext i
  fin_cases i <;>
    simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, cross_apply] <;> ring

/-- Componentwise equivalence between the matrix equation
`(1 + (dt / 2) • crossRightMatrix a) *ᵥ mNext = (1 - (dt / 2) • crossRightMatrix a) *ᵥ mPrev`
and the explicit `3 × 3` scalar linear system for `mNext` in terms of `mPrev`. -/
theorem one_add_half_dt_crossRightMatrix_mulVec_eq_iff (dt : ℝ) (a mPrev mNext : Fin 3 → ℝ) :
    (1 + (dt / 2) • crossRightMatrix a) *ᵥ mNext =
        (1 - (dt / 2) • crossRightMatrix a) *ᵥ mPrev ↔
      mNext 0 + (dt / 2) * a 2 * mNext 1 - (dt / 2) * a 1 * mNext 2 =
        mPrev 0 + (dt / 2) * (a 1 * mPrev 2 - a 2 * mPrev 1) ∧
      -(dt / 2) * a 2 * mNext 0 + mNext 1 + (dt / 2) * a 0 * mNext 2 =
        mPrev 1 + (dt / 2) * (a 2 * mPrev 0 - a 0 * mPrev 2) ∧
      (dt / 2) * a 1 * mNext 0 - (dt / 2) * a 0 * mNext 1 + mNext 2 =
        mPrev 2 + (dt / 2) * (a 0 * mPrev 1 - a 1 * mPrev 0) := by
  have hall : ∀ P : Fin 3 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [funext_iff, hall]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    crossRightMatrix_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cross_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. Crank–Nicolson Precession Step and Explicit `3 × 3` Rodrigues–Cayley Formula -/

/-- Implicit Crank–Nicolson relation `mNext - mPrev = -(dt / 2) • ((mNext + mPrev) ⨯₃ a)` for one
time step `dt` of the linear precession ODE `m_t = -m × a`. -/
def IsCrankNicolsonPrecessionStep (dt : ℝ) (a mPrev mNext : Fin 3 → ℝ) : Prop :=
  mNext - mPrev = -(dt / 2) • ((mNext + mPrev) ⨯₃ a)

theorem isCrankNicolsonPrecessionStep_def (dt : ℝ) (a mPrev mNext : Fin 3 → ℝ) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      mNext - mPrev = -(dt / 2) • ((mNext + mPrev) ⨯₃ a) :=
  Iff.rfl

@[simp, grind =]
theorem isCrankNicolsonPrecessionStep_iff (dt : ℝ) (a mPrev mNext : Fin 3 → ℝ) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      mNext - mPrev = -(dt / 2) • ((mNext + mPrev) ⨯₃ a) :=
  Iff.rfl

/-- For any nonzero time step `dt ≠ 0`, `IsCrankNicolsonPrecessionStep dt a mPrev mNext` is
equivalent to the divided-difference form
`(1 / dt) • (mNext - mPrev) = -(((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ a)`. -/
theorem isCrankNicolsonPrecessionStep_iff_div_dt {dt : ℝ} (hdt : dt ≠ 0)
    (a mPrev mNext : Fin 3 → ℝ) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      (1 / dt) • (mNext - mPrev) = -(((1 / 2 : ℝ) • (mNext + mPrev)) ⨯₃ a) := by
  rw [isCrankNicolsonPrecessionStep_iff, map_smul, LinearMap.smul_apply]
  constructor
  · intro h; rw [h, smul_smul, ← neg_smul]; congr 1; field_simp
  · intro h
    have hmul := congrArg (dt • ·) h
    simp only [smul_smul, mul_one_div_cancel hdt, one_smul, ← neg_smul] at hmul
    convert hmul using 2; ring

/-- Matrix reformulation of `IsCrankNicolsonPrecessionStep`:
`(1 + (dt / 2) • crossRightMatrix a) *ᵥ mNext = (1 - (dt / 2) • crossRightMatrix a) *ᵥ mPrev`. -/
theorem isCrankNicolsonPrecessionStep_iff_matrix_eq (dt : ℝ) (a mPrev mNext : Fin 3 → ℝ) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      (1 + (dt / 2) • crossRightMatrix a) *ᵥ mNext =
        (1 - (dt / 2) • crossRightMatrix a) *ᵥ mPrev := by
  rw [isCrankNicolsonPrecessionStep_iff, ← crossRightMatrix_mulVec,
    sub_eq_neg_smul_mulVec_add_iff_matrix_eq]

/-- Direct inner-product proof of quadratic norm preservation for the Crank–Nicolson precession
step: pairing both sides of `IsCrankNicolsonPrecessionStep` with `mNext + mPrev` yields
`mNext ⬝ᵥ mNext = mPrev ⬝ᵥ mPrev`. -/
theorem dotProduct_self_eq_of_isCrankNicolsonPrecessionStep {dt : ℝ} {a mPrev mNext : Fin 3 → ℝ}
    (h : IsCrankNicolsonPrecessionStep dt a mPrev mNext) :
    mNext ⬝ᵥ mNext = mPrev ⬝ᵥ mPrev := by
  rw [isCrankNicolsonPrecessionStep_iff, ← crossRightMatrix_mulVec] at h
  exact dotProduct_self_eq_of_sub_eq_neg_smul_mulVec_add (transpose_crossRightMatrix a) h

/-- Direct Euclidean $L^2$ norm preservation for the Crank–Nicolson precession step:
`‖WithLp.toLp 2 mNext‖ = ‖WithLp.toLp 2 mPrev‖`. -/
theorem norm_toLp_eq_of_isCrankNicolsonPrecessionStep {dt : ℝ} {a mPrev mNext : Fin 3 → ℝ}
    (h : IsCrankNicolsonPrecessionStep dt a mPrev mNext) :
    ‖WithLp.toLp 2 mNext‖ = ‖WithLp.toLp 2 mPrev‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hsq (v : Fin 3 → ℝ) : (∑ i, (WithLp.toLp 2 v) i ^ 2) = v ⬝ᵥ v := by
    simp only [sq, dotProduct]
  rw [hsq, hsq]
  exact dotProduct_self_eq_of_isCrankNicolsonPrecessionStep h

/-- The positive scalar denominator `S = 1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)` of the
three-dimensional Rodrigues–Cayley update. -/
def cayleyScaleFactor (β : ℝ) (a : Fin 3 → ℝ) : ℝ :=
  1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)

theorem cayleyScaleFactor_def (β : ℝ) (a : Fin 3 → ℝ) :
    cayleyScaleFactor β a = 1 + β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) :=
  rfl

@[simp, grind =]
theorem cayleyScaleFactor_zero_left (a : Fin 3 → ℝ) : cayleyScaleFactor 0 a = 1 := by
  simp [cayleyScaleFactor]

@[simp, grind =]
theorem cayleyScaleFactor_zero_right (β : ℝ) : cayleyScaleFactor β 0 = 1 := by
  simp [cayleyScaleFactor]

/-- The Cayley scale factor satisfies `1 ≤ cayleyScaleFactor β a` for all `β` and `a`. -/
theorem one_le_cayleyScaleFactor (β : ℝ) (a : Fin 3 → ℝ) : 1 ≤ cayleyScaleFactor β a := by
  rw [cayleyScaleFactor_def]
  have hnonneg : 0 ≤ β ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by positivity
  linarith

/-- The Cayley scale factor is strictly positive for all `β` and `a`. -/
theorem cayleyScaleFactor_pos (β : ℝ) (a : Fin 3 → ℝ) : 0 < cayleyScaleFactor β a :=
  lt_of_lt_of_le zero_lt_one (one_le_cayleyScaleFactor β a)

theorem cayleyScaleFactor_ne_zero (β : ℝ) (a : Fin 3 → ℝ) : cayleyScaleFactor β a ≠ 0 :=
  (cayleyScaleFactor_pos β a).ne'

/-- The determinant of `1 + β • crossRightMatrix a` equals `cayleyScaleFactor β a`. -/
@[simp, grind =]
theorem det_one_add_smul_crossRightMatrix (β : ℝ) (a : Fin 3 → ℝ) :
    (1 + β • crossRightMatrix a).det = cayleyScaleFactor β a := by
  rw [Matrix.det_fin_three, cayleyScaleFactor_def]
  simp
  ring

/-- The determinant of `1 - β • crossRightMatrix a` equals `cayleyScaleFactor β a`. -/
@[simp, grind =]
theorem det_one_sub_smul_crossRightMatrix (β : ℝ) (a : Fin 3 → ℝ) :
    (1 - β • crossRightMatrix a).det = cayleyScaleFactor β a := by
  rw [Matrix.det_fin_three, cayleyScaleFactor_def]
  simp
  ring

/-- Closed-form `3 × 3` inverse `(1 + β • crossRightMatrix a)⁻¹`, given by `(1 / S)` times the
adjugate of `1 + β • crossRightMatrix a` where `S = cayleyScaleFactor β a`. -/
noncomputable def invOneAddSmulCrossRightMatrix (β : ℝ) (a : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / cayleyScaleFactor β a) •
    Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 + β ^ 2 * a 0 ^ 2
      | ⟨0, _⟩, ⟨1, _⟩ => -β * a 2 + β ^ 2 * a 0 * a 1
      | ⟨0, _⟩, ⟨2, _⟩ => β * a 1 + β ^ 2 * a 0 * a 2
      | ⟨1, _⟩, ⟨0, _⟩ => β * a 2 + β ^ 2 * a 0 * a 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1 + β ^ 2 * a 1 ^ 2
      | ⟨1, _⟩, ⟨2, _⟩ => -β * a 0 + β ^ 2 * a 1 * a 2
      | ⟨2, _⟩, ⟨0, _⟩ => -β * a 1 + β ^ 2 * a 0 * a 2
      | ⟨2, _⟩, ⟨1, _⟩ => β * a 0 + β ^ 2 * a 1 * a 2
      | ⟨2, _⟩, ⟨2, _⟩ => 1 + β ^ 2 * a 2 ^ 2

theorem invOneAddSmulCrossRightMatrix_def (β : ℝ) (a : Fin 3 → ℝ) :
    invOneAddSmulCrossRightMatrix β a =
      (1 / cayleyScaleFactor β a) •
        Matrix.of fun i j : Fin 3 ↦
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => 1 + β ^ 2 * a 0 ^ 2
          | ⟨0, _⟩, ⟨1, _⟩ => -β * a 2 + β ^ 2 * a 0 * a 1
          | ⟨0, _⟩, ⟨2, _⟩ => β * a 1 + β ^ 2 * a 0 * a 2
          | ⟨1, _⟩, ⟨0, _⟩ => β * a 2 + β ^ 2 * a 0 * a 1
          | ⟨1, _⟩, ⟨1, _⟩ => 1 + β ^ 2 * a 1 ^ 2
          | ⟨1, _⟩, ⟨2, _⟩ => -β * a 0 + β ^ 2 * a 1 * a 2
          | ⟨2, _⟩, ⟨0, _⟩ => -β * a 1 + β ^ 2 * a 0 * a 2
          | ⟨2, _⟩, ⟨1, _⟩ => β * a 0 + β ^ 2 * a 1 * a 2
          | ⟨2, _⟩, ⟨2, _⟩ => 1 + β ^ 2 * a 2 ^ 2 :=
  rfl

/-- Explicit inverse identity `(1 + β • crossRightMatrix a)⁻¹ = invOneAddSmulCrossRightMatrix β a`
for all `β : ℝ` and `a : Fin 3 → ℝ`. -/
theorem inv_one_add_smul_crossRightMatrix (β : ℝ) (a : Fin 3 → ℝ) :
    (1 + β • crossRightMatrix a)⁻¹ = invOneAddSmulCrossRightMatrix β a := by
  have hS := cayleyScaleFactor_ne_zero β a
  rw [cayleyScaleFactor_def] at hS
  have hmul : (1 + β • crossRightMatrix a) * invOneAddSmulCrossRightMatrix β a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invOneAddSmulCrossRightMatrix_def, cayleyScaleFactor_def, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.one_apply] <;>
      field_simp <;> ring
  exact Matrix.inv_eq_right_inv hmul

/-- Explicit closed-form `3 × 3` Rodrigues–Cayley rotation matrix for `(1 + β • C)⁻¹ * (1 - β • C)`
where `C = crossRightMatrix a` and `S = cayleyScaleFactor β a`. -/
noncomputable def explicitCayleyMatrix (β : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / cayleyScaleFactor β a) •
    Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 + β ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2)
      | ⟨0, _⟩, ⟨1, _⟩ => -2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1
      | ⟨0, _⟩, ⟨2, _⟩ => 2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2
      | ⟨1, _⟩, ⟨0, _⟩ => 2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1 + β ^ 2 * (-a 0 ^ 2 + a 1 ^ 2 - a 2 ^ 2)
      | ⟨1, _⟩, ⟨2, _⟩ => -2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2
      | ⟨2, _⟩, ⟨0, _⟩ => -2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2
      | ⟨2, _⟩, ⟨1, _⟩ => 2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2
      | ⟨2, _⟩, ⟨2, _⟩ => 1 + β ^ 2 * (-a 0 ^ 2 - a 1 ^ 2 + a 2 ^ 2)

theorem explicitCayleyMatrix_def (β : ℝ) (a : Fin 3 → ℝ) :
    explicitCayleyMatrix β a =
      (1 / cayleyScaleFactor β a) •
        Matrix.of fun i j : Fin 3 ↦
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => 1 + β ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2)
          | ⟨0, _⟩, ⟨1, _⟩ => -2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1
          | ⟨0, _⟩, ⟨2, _⟩ => 2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2
          | ⟨1, _⟩, ⟨0, _⟩ => 2 * β * a 2 + 2 * β ^ 2 * a 0 * a 1
          | ⟨1, _⟩, ⟨1, _⟩ => 1 + β ^ 2 * (-a 0 ^ 2 + a 1 ^ 2 - a 2 ^ 2)
          | ⟨1, _⟩, ⟨2, _⟩ => -2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2
          | ⟨2, _⟩, ⟨0, _⟩ => -2 * β * a 1 + 2 * β ^ 2 * a 0 * a 2
          | ⟨2, _⟩, ⟨1, _⟩ => 2 * β * a 0 + 2 * β ^ 2 * a 1 * a 2
          | ⟨2, _⟩, ⟨2, _⟩ => 1 + β ^ 2 * (-a 0 ^ 2 - a 1 ^ 2 + a 2 ^ 2) :=
  rfl

@[simp, grind =]
theorem explicitCayleyMatrix_zero_left (a : Fin 3 → ℝ) : explicitCayleyMatrix 0 a = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [explicitCayleyMatrix_def]

@[simp, grind =]
theorem explicitCayleyMatrix_zero_right (β : ℝ) : explicitCayleyMatrix β 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [explicitCayleyMatrix_def]

/-- Exact equality between the abstract skew-symmetric Cayley transform
`skewCayleyMatrix β (crossRightMatrix a)` and the closed-form `3 × 3` Rodrigues–Cayley matrix
`explicitCayleyMatrix β a`. -/
theorem skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix (β : ℝ) (a : Fin 3 → ℝ) :
    skewCayleyMatrix β (crossRightMatrix a) = explicitCayleyMatrix β a := by
  have hP := isUnit_det_one_add_smul_skew β (transpose_crossRightMatrix a)
  have hS := cayleyScaleFactor_ne_zero β a
  rw [cayleyScaleFactor_def] at hS
  have hmul :
      (1 + β • crossRightMatrix a) * explicitCayleyMatrix β a = 1 - β • crossRightMatrix a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [explicitCayleyMatrix_def, cayleyScaleFactor_def, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.one_apply] <;>
      field_simp <;> ring
  rw [skewCayleyMatrix_def, ← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hP]

/-- For every `β : ℝ` and `a : Fin 3 → ℝ`, `explicitCayleyMatrix β a` has determinant `1`. -/
@[simp, grind =]
theorem det_explicitCayleyMatrix (β : ℝ) (a : Fin 3 → ℝ) :
    (explicitCayleyMatrix β a).det = 1 := by
  rw [← skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix]
  exact det_skewCayleyMatrix β (transpose_crossRightMatrix a)

/-- For every `β : ℝ` and `a : Fin 3 → ℝ`, `explicitCayleyMatrix β a` belongs to the `3 × 3`
orthogonal group `Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem explicitCayleyMatrix_mem_orthogonalGroup (β : ℝ) (a : Fin 3 → ℝ) :
    explicitCayleyMatrix β a ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [← skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix]
  exact skewCayleyMatrix_mem_orthogonalGroup β (transpose_crossRightMatrix a)

/-- For every `β : ℝ` and `a : Fin 3 → ℝ`, `explicitCayleyMatrix β a` belongs to the `3 × 3`
special orthogonal group `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
theorem explicitCayleyMatrix_mem_specialOrthogonalGroup (β : ℝ) (a : Fin 3 → ℝ) :
    explicitCayleyMatrix β a ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨explicitCayleyMatrix_mem_orthogonalGroup β a, det_explicitCayleyMatrix β a⟩

/-- For every `β : ℝ` and `a : Fin 3 → ℝ`, the induced Euclidean operator $2$-norm of
`explicitCayleyMatrix β a` on `EuclideanSpace ℝ (Fin 3)` equals `1`. -/
theorem opNorm_explicitCayleyMatrix_eq_one (β : ℝ) (a : Fin 3 → ℝ) :
    ‖(Matrix.toEuclideanLin (explicitCayleyMatrix β a)).toContinuousLinearMap‖ = 1 := by
  rw [← skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix]
  exact opNorm_skewCayleyMatrix_eq_one β (transpose_crossRightMatrix a)

/-- Unconditional equivalence between the implicit Crank–Nicolson precession step and the explicit
Rodrigues–Cayley update `mNext = explicitCayleyMatrix (dt / 2) a *ᵥ mPrev`. -/
theorem isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix
    (dt : ℝ) (a mPrev mNext : Fin 3 → ℝ) :
    IsCrankNicolsonPrecessionStep dt a mPrev mNext ↔
      mNext = explicitCayleyMatrix (dt / 2) a *ᵥ mPrev := by
  rw [isCrankNicolsonPrecessionStep_iff_matrix_eq,
    one_add_smul_mulVec_eq_one_sub_smul_iff (dt / 2) (transpose_crossRightMatrix a),
    skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix]

/-- Unconditional existence and uniqueness of the Crank–Nicolson precession update `mNext` for
every time step `dt : ℝ`, precession vector `a : Fin 3 → ℝ`, and initial state `mPrev`. -/
theorem existsUnique_isCrankNicolsonPrecessionStep (dt : ℝ) (a mPrev : Fin 3 → ℝ) :
    ∃! mNext, IsCrankNicolsonPrecessionStep dt a mPrev mNext := by
  simp_rw [isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix]
  exact existsUnique_eq

/-! ### 3. Section 3 Statement Discrepancies and Repaired Identities -/

/-- The right-hand `3 × 3` matrix factor as literally printed with `(0, 2)` entry
`(dt / 2) * a 2` rather than `(dt / 2) * a 1`. -/
noncomputable def printedRhsMatrixLine266 (dt : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => -(dt / 2) * a 2
    | ⟨0, _⟩, ⟨2, _⟩ => (dt / 2) * a 2
    | ⟨1, _⟩, ⟨0, _⟩ => (dt / 2) * a 2
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => -(dt / 2) * a 0
    | ⟨2, _⟩, ⟨0, _⟩ => -(dt / 2) * a 1
    | ⟨2, _⟩, ⟨1, _⟩ => (dt / 2) * a 0
    | ⟨2, _⟩, ⟨2, _⟩ => 1

theorem printedRhsMatrixLine266_def (dt : ℝ) (a : Fin 3 → ℝ) :
    printedRhsMatrixLine266 dt a =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => -(dt / 2) * a 2
        | ⟨0, _⟩, ⟨2, _⟩ => (dt / 2) * a 2
        | ⟨1, _⟩, ⟨0, _⟩ => (dt / 2) * a 2
        | ⟨1, _⟩, ⟨1, _⟩ => 1
        | ⟨1, _⟩, ⟨2, _⟩ => -(dt / 2) * a 0
        | ⟨2, _⟩, ⟨0, _⟩ => -(dt / 2) * a 1
        | ⟨2, _⟩, ⟨1, _⟩ => (dt / 2) * a 0
        | ⟨2, _⟩, ⟨2, _⟩ => 1 :=
  rfl

/-- Repaired `(0, 2)` entry of the right-hand matrix factor `1 - (dt / 2) • crossRightMatrix a`,
equal to `(dt / 2) * a 1`, while all other eight entries agree with `printedRhsMatrixLine266`. -/
theorem one_sub_half_dt_crossRightMatrix_zero_two (dt : ℝ) (a : Fin 3 → ℝ) :
    (1 - (dt / 2) • crossRightMatrix a) 0 2 = (dt / 2) * a 1 ∧
      ∀ i j : Fin 3, (i, j) ≠ (0, 2) →
        (1 - (dt / 2) • crossRightMatrix a) i j = printedRhsMatrixLine266 dt a i j := by
  refine ⟨by simp, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (hij rfl) | simp [printedRhsMatrixLine266_def]

/-- Repaired matrix factorization `(1 + (dt / 2) • crossRightMatrix a)⁻¹ *
(1 - (dt / 2) • crossRightMatrix a) = explicitCayleyMatrix (dt / 2) a`. -/
theorem inv_one_add_mul_one_sub_half_dt_crossRightMatrix (dt : ℝ) (a : Fin 3 → ℝ) :
    (1 + (dt / 2) • crossRightMatrix a)⁻¹ * (1 - (dt / 2) • crossRightMatrix a) =
      explicitCayleyMatrix (dt / 2) a := by
  rw [← skewCayleyMatrix_def, skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix]

/-- Concrete witness (`dt = 2 > 0`, `a = ![0, 1, 0]`, unit vector `mPrev = ![0, 0, 1]`) showing
that replacing `1 - (dt / 2) • crossRightMatrix a` by `printedRhsMatrixLine266 dt a` neither
agrees with the Cayley update `explicitCayleyMatrix (dt / 2) a *ᵥ mPrev` nor preserves the unit
Euclidean norm `m ⬝ᵥ m = 1`, nor satisfies `IsCrankNicolsonPrecessionStep`. -/
theorem printedRhsMatrixLine266_counterexample :
    let dt : ℝ := 2
    let a : Fin 3 → ℝ := ![0, 1, 0]
    let mPrev : Fin 3 → ℝ := ![0, 0, 1]
    let mWrong : Fin 3 → ℝ :=
      (1 + (dt / 2) • crossRightMatrix a)⁻¹ *ᵥ (printedRhsMatrixLine266 dt a *ᵥ mPrev)
    0 < dt ∧ mPrev ⬝ᵥ mPrev = 1 ∧ mWrong ≠ explicitCayleyMatrix (dt / 2) a *ᵥ mPrev ∧
      mWrong ⬝ᵥ mWrong ≠ 1 ∧ ¬ IsCrankNicolsonPrecessionStep dt a mPrev mWrong := by
  dsimp only
  have hmWrong : (1 + ((2 : ℝ) / 2) • crossRightMatrix ![0, 1, 0])⁻¹ *ᵥ
      (printedRhsMatrixLine266 2 ![0, 1, 0] *ᵥ ![0, 0, 1]) = ![(1 / 2 : ℝ), 0, 1 / 2] := by
    rw [inv_one_add_smul_crossRightMatrix]
    ext i; fin_cases i <;> norm_num [invOneAddSmulCrossRightMatrix_def,
      printedRhsMatrixLine266_def, cayleyScaleFactor_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have hmTrue : explicitCayleyMatrix ((2 : ℝ) / 2) ![0, 1, 0] *ᵥ ![0, 0, 1] = ![(1 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> norm_num [explicitCayleyMatrix_def, cayleyScaleFactor_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨by norm_num, by simp [dotProduct, Fin.sum_univ_three], ?_, ?_, ?_⟩
  · rw [hmWrong, hmTrue]; intro h; have h0 := congrFun h 0; norm_num at h0
  · rw [hmWrong]; norm_num [dotProduct, Fin.sum_univ_three]
  · rw [isCrankNicolsonPrecessionStep_iff_eq_explicitCayleyMatrix, hmWrong, hmTrue]
    intro h; have h0 := congrFun h 0; norm_num at h0

/-- The `3 × 3` matrix expression with diagonal entries `1 + β ^ 2 * a i ^ 2` and un-doubled
quadratic off-diagonal terms `β ^ 2 * a i * a j` divided by `cayleyScaleFactor β a`. -/
noncomputable def printedCayleyMatrixLines281 (β : ℝ) (a : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / cayleyScaleFactor β a) •
    Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 + β ^ 2 * a 0 ^ 2
      | ⟨0, _⟩, ⟨1, _⟩ => -2 * β * a 2 + β ^ 2 * a 0 * a 1
      | ⟨0, _⟩, ⟨2, _⟩ => 2 * β * a 1 + β ^ 2 * a 0 * a 2
      | ⟨1, _⟩, ⟨0, _⟩ => 2 * β * a 2 + β ^ 2 * a 0 * a 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1 + β ^ 2 * a 1 ^ 2
      | ⟨1, _⟩, ⟨2, _⟩ => -2 * β * a 0 + β ^ 2 * a 1 * a 2
      | ⟨2, _⟩, ⟨0, _⟩ => -2 * β * a 1 + β ^ 2 * a 0 * a 2
      | ⟨2, _⟩, ⟨1, _⟩ => 2 * β * a 0 + β ^ 2 * a 1 * a 2
      | ⟨2, _⟩, ⟨2, _⟩ => 1 + β ^ 2 * a 2 ^ 2

theorem printedCayleyMatrixLines281_def (β : ℝ) (a : Fin 3 → ℝ) :
    printedCayleyMatrixLines281 β a =
      (1 / cayleyScaleFactor β a) •
        Matrix.of fun i j : Fin 3 ↦
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => 1 + β ^ 2 * a 0 ^ 2
          | ⟨0, _⟩, ⟨1, _⟩ => -2 * β * a 2 + β ^ 2 * a 0 * a 1
          | ⟨0, _⟩, ⟨2, _⟩ => 2 * β * a 1 + β ^ 2 * a 0 * a 2
          | ⟨1, _⟩, ⟨0, _⟩ => 2 * β * a 2 + β ^ 2 * a 0 * a 1
          | ⟨1, _⟩, ⟨1, _⟩ => 1 + β ^ 2 * a 1 ^ 2
          | ⟨1, _⟩, ⟨2, _⟩ => -2 * β * a 0 + β ^ 2 * a 1 * a 2
          | ⟨2, _⟩, ⟨0, _⟩ => -2 * β * a 1 + β ^ 2 * a 0 * a 2
          | ⟨2, _⟩, ⟨1, _⟩ => 2 * β * a 0 + β ^ 2 * a 1 * a 2
          | ⟨2, _⟩, ⟨2, _⟩ => 1 + β ^ 2 * a 2 ^ 2 :=
  rfl

/-- Concrete witness (`β = 1`, `a = ![1, 0, 0]`, unit vector `mPrev = ![0, 1, 0]`) showing that
`printedCayleyMatrixLines281 β a` differs from `skewCayleyMatrix β (crossRightMatrix a)`, is not
orthogonal, and does not preserve unit Euclidean length. -/
theorem printedCayleyMatrixLines281_counterexample :
    let β : ℝ := 1
    let a : Fin 3 → ℝ := ![1, 0, 0]
    let mPrev : Fin 3 → ℝ := ![0, 1, 0]
    let mPrinted : Fin 3 → ℝ := printedCayleyMatrixLines281 β a *ᵥ mPrev
    0 < β ∧ mPrev ⬝ᵥ mPrev = 1 ∧
      printedCayleyMatrixLines281 β a ≠ skewCayleyMatrix β (crossRightMatrix a) ∧
      mPrinted ⬝ᵥ mPrinted ≠ 1 ∧
      printedCayleyMatrixLines281 β a ∉ Matrix.orthogonalGroup (Fin 3) ℝ := by
  dsimp only
  have hmPrinted :
      printedCayleyMatrixLines281 1 ![1, 0, 0] *ᵥ ![0, 1, 0] = ![(0 : ℝ), 1 / 2, 1] := by
    ext i; fin_cases i <;> norm_num [printedCayleyMatrixLines281_def, cayleyScaleFactor_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnormSq : (printedCayleyMatrixLines281 1 ![1, 0, 0] *ᵥ ![0, 1, 0]) ⬝ᵥ
      (printedCayleyMatrixLines281 1 ![1, 0, 0] *ᵥ ![0, 1, 0]) = 5 / 4 := by
    rw [hmPrinted]; norm_num [dotProduct, Fin.sum_univ_three]
  refine ⟨by norm_num, by simp [dotProduct, Fin.sum_univ_three], ?_, ?_, ?_⟩
  · intro hEq
    have hpres :=
      dotProduct_skewCayleyMatrix_mulVec_self 1 (transpose_crossRightMatrix ![1, 0, 0]) ![0, 1, 0]
    rw [← hEq, hnormSq] at hpres; norm_num [dotProduct, Fin.sum_univ_three] at hpres
  · rw [hnormSq]; norm_num
  · intro horth
    have h11 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp horth) 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h11
    norm_num [printedCayleyMatrixLines281_def, cayleyScaleFactor_def] at h11

/-- Whenever `β ≠ 0` and `a ≠ 0`, the scale factor `cayleyScaleFactor β a` (`= det (1 + β • C)`)
strictly exceeds `1` and hence is not equal to `(explicitCayleyMatrix β a).det` (`= 1`). -/
theorem cayleyScaleFactor_ne_det_explicitCayleyMatrix_of_ne_zero
    {β : ℝ} {a : Fin 3 → ℝ} (hβ : β ≠ 0) (ha : a ≠ 0) :
    cayleyScaleFactor β a ≠ (explicitCayleyMatrix β a).det := by
  rw [det_explicitCayleyMatrix, cayleyScaleFactor_def]
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have ha2 : 0 < a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    have h2 : a 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    apply ha; ext i; fin_cases i <;> assumption
  linarith [mul_pos hβ2 ha2]

/-- Exact characterization of when `cayleyScaleFactor β a` coincides with
`(explicitCayleyMatrix β a).det`: equality holds if and only if `β = 0` or `a = 0`. -/
theorem cayleyScaleFactor_eq_det_explicitCayleyMatrix_iff (β : ℝ) (a : Fin 3 → ℝ) :
    cayleyScaleFactor β a = (explicitCayleyMatrix β a).det ↔ β = 0 ∨ a = 0 := by
  constructor
  · intro h; by_contra hne; push Not at hne
    exact cayleyScaleFactor_ne_det_explicitCayleyMatrix_of_ne_zero hne.1 hne.2 h
  · rintro (rfl | rfl) <;> simp

/-- Concrete witness (`β = 1 / 2`, `a = ![1, 0, 0]`) separating
`cayleyScaleFactor β a = 5 / 4` (`= (1 + β • crossRightMatrix a).det`) from
`(explicitCayleyMatrix β a).det = 1`. -/
theorem cayleyScaleFactor_ne_det_explicitCayleyMatrix_witness :
    let β : ℝ := 1 / 2
    let a : Fin 3 → ℝ := ![1, 0, 0]
    0 < β ∧ a ≠ 0 ∧ cayleyScaleFactor β a = 5 / 4 ∧ (explicitCayleyMatrix β a).det = 1 ∧
      cayleyScaleFactor β a ≠ (explicitCayleyMatrix β a).det := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, det_explicitCayleyMatrix _ _, ?_⟩
  · intro h; have h0 := congrFun h 0; simp at h0
  · norm_num [cayleyScaleFactor_def]
  · rw [det_explicitCayleyMatrix]; norm_num [cayleyScaleFactor_def]

end Papers.arxiv_2602_10689
end
