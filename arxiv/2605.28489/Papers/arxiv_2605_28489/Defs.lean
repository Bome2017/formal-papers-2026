module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Rupprecht, Sabine Wölk, "Faster
   matrix product state preparation by exploiting symmetry-induced block-sparsity",
   arXiv:2605.28489, https://arxiv.org/abs/2605.28489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Block-Sparse MPS Preparation (`arXiv:2605.28489`)

This module provides the shared definitions and basic API for the Lean 4 formalization of
Felix Rupprecht and Sabine Wölk, *"Faster matrix product state preparation by exploiting
symmetry-induced block-sparsity"* (`arXiv:2605.28489`).

## Main definitions

- `Papers.arxiv_2605_28489.HasOrthonormalCols`: rectangular isometry predicate `Uᴴ * U = 1`.
- `Papers.arxiv_2605_28489.stackRows`, `stackCols`: vertical and horizontal block stacking.
- `Papers.arxiv_2605_28489.IsRectDiagonal`, `rectDiagonal`: rectangular diagonal matrices.
- `Papers.arxiv_2605_28489.IsUpperTriangular`: rectangular upper-triangular matrices.
- `Papers.arxiv_2605_28489.givensMat`, `rotY`, `rotYReal`, `rotZ`, `diagPhase`, `diagSign`:
  2×2 Givens and rotation building blocks and diagonal phase/sign matrices (Section 2).
- `Papers.arxiv_2605_28489.embedTwo`, `alternatingLayer`, `givensLayerMat`, `ryRzLayerMat`,
  `ryLayerMatReal`, `layerProd`: nearest-neighbor alternating gate layers of eq. (3)–(4).
- `Papers.arxiv_2605_28489.MPS`, `IsRightCanonical`, `siteIsometry`: matrix product states,
  right-canonical form, and site isometries `U_i'` of eq. (1).
- `Papers.arxiv_2605_28489.ChargeConservingSite`, `IsBlockSparse`, `blockDiagFromSizes`:
  global abelian symmetry charge conservation (eq. (5)) and induced
  matrix block-sparsity (Section 3).
- `Papers.arxiv_2605_28489.layerToffoliComplex`, `layerToffoliReal`, `totalToffoliComplex`,
  `totalToffoliReal`, `blockDiagToffoliComplex`, `permToffoliCost`, `signFixToffoliCost`:
  analytical Toffoli cost expressions from Sections 2–3.
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix Complex

/-! ### Block stacking and rectangular isometries -/

/-- Stack two matrices `A : Matrix m k α` and `B : Matrix o k α` vertically into
`Matrix (m ⊕ o) k α`. -/
def stackRows {m o k α : Type*} (A : Matrix m k α) (B : Matrix o k α) : Matrix (m ⊕ o) k α :=
  Matrix.of (Sum.elim A B)

/-- Stack two matrices `A : Matrix m k α` and `B : Matrix m l α` horizontally into
`Matrix m (k ⊕ l) α`. -/
def stackCols {m k l α : Type*} (A : Matrix m k α) (B : Matrix m l α) : Matrix m (k ⊕ l) α :=
  Matrix.of fun i ↦ Sum.elim (A i) (B i)

@[simp]
theorem stackRows_inl {m o k α : Type*} (A : Matrix m k α) (B : Matrix o k α) (i : m) (j : k) :
    stackRows A B (Sum.inl i) j = A i j := by
  rfl

@[simp]
theorem stackRows_inr {m o k α : Type*} (A : Matrix m k α) (B : Matrix o k α) (i : o) (j : k) :
    stackRows A B (Sum.inr i) j = B i j := by
  rfl

@[simp]
theorem stackCols_inl {m k l α : Type*} (A : Matrix m k α) (B : Matrix m l α) (i : m) (j : k) :
    stackCols A B i (Sum.inl j) = A i j := by
  simp [stackCols]

@[simp]
theorem stackCols_inr {m k l α : Type*} (A : Matrix m k α) (B : Matrix m l α) (i : m) (j : l) :
    stackCols A B i (Sum.inr j) = B i j := by
  simp [stackCols]

theorem stackRows_map {m o k α β : Type*} (A : Matrix m k α) (B : Matrix o k α) (f : α → β) :
    (stackRows A B).map f = stackRows (A.map f) (B.map f) := by
  ext (_ | _) _ <;> simp

theorem stackCols_map {m k l α β : Type*} (A : Matrix m k α) (B : Matrix m l α) (f : α → β) :
    (stackCols A B).map f = stackCols (A.map f) (B.map f) := by
  ext _ (_ | _) <;> simp

theorem conjTranspose_stackRows_mul_stackRows {m o k α : Type*} [Fintype m] [Fintype o]
    [Semiring α] [StarRing α] (A : Matrix m k α) (B : Matrix o k α) :
    (stackRows A B)ᴴ * stackRows A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply]

theorem fromBlocks_mul_stackRows {m₁ m₂ n₁ n₂ k α : Type*} [Fintype n₁] [Fintype n₂]
    [Semiring α] (A : Matrix m₁ n₁ α) (B : Matrix m₁ n₂ α) (C : Matrix m₂ n₁ α)
    (D : Matrix m₂ n₂ α) (X : Matrix n₁ k α) (Y : Matrix n₂ k α) :
    Matrix.fromBlocks A B C D * stackRows X Y = stackRows (A * X + B * Y) (C * X + D * Y) := by
  ext (_ | _) _ <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem stackRows_mul {m o k l α : Type*} [Fintype k] [Semiring α]
    (A : Matrix m k α) (B : Matrix o k α) (X : Matrix k l α) :
    stackRows A B * X = stackRows (A * X) (B * X) := by
  ext (_ | _) _ <;> simp [Matrix.mul_apply]

/-- A rectangular matrix `A : Matrix m k 𝕜` has orthonormal columns when `Aᴴ * A = 1`. -/
def HasOrthonormalCols {m k 𝕜 : Type*} [Fintype m] [DecidableEq k]
    [Semiring 𝕜] [StarRing 𝕜] (A : Matrix m k 𝕜) : Prop :=
  Aᴴ * A = 1

/-- Unfolding characterization of `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_iff {m k 𝕜 : Type*} [Fintype m] [DecidableEq k]
    [Semiring 𝕜] [StarRing 𝕜] (A : Matrix m k 𝕜) :
    HasOrthonormalCols A ↔ Aᴴ * A = 1 :=
  Iff.rfl

/-- `HasOrthonormalCols` is equivalent to `Orthonormal 𝕜` on the columns of `A` in
`EuclideanSpace 𝕜 m`. -/
theorem hasOrthonormalCols_iff_orthonormal {m k 𝕜 : Type*} [Fintype m] [DecidableEq k]
    [RCLike 𝕜] (A : Matrix m k 𝕜) :
    HasOrthonormalCols A ↔ Orthonormal 𝕜 (fun j : k ↦ WithLp.toLp 2 (fun i : m ↦ A i j)) := by
  rw [HasOrthonormalCols, orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- A matrix with orthonormal columns has at most as many columns as rows (`card k ≤ card m`). -/
theorem card_le_of_hasOrthonormalCols {m k 𝕜 : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    [RCLike 𝕜] {A : Matrix m k 𝕜} (hA : HasOrthonormalCols A) :
    Fintype.card k ≤ Fintype.card m := by
  have horth : Orthonormal 𝕜 (fun j : k ↦ WithLp.toLp 2 (fun i : m ↦ A i j)) :=
    (hasOrthonormalCols_iff_orthonormal A).mp hA
  have hli := horth.linearIndependent
  have hle := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using hle

/-- A square matrix in `Matrix.unitaryGroup n 𝕜` has orthonormal columns. -/
theorem hasOrthonormalCols_of_mem_unitaryGroup {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜] {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) :
    HasOrthonormalCols U := by
  rw [HasOrthonormalCols, ← star_eq_conjTranspose]
  exact (Matrix.mem_unitaryGroup_iff').mp hU

/-- Left multiplication by a unitary matrix preserves `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_mul_left_unitary {m k 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq k] [CommRing 𝕜] [StarRing 𝕜]
    {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜)
    {A : Matrix m k 𝕜} (hA : HasOrthonormalCols A) :
    HasOrthonormalCols (U * A) := by
  have hUU : Uᴴ * U = 1 := hasOrthonormalCols_of_mem_unitaryGroup hU
  rw [HasOrthonormalCols, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  exact hA

/-- Right multiplication by a unitary matrix preserves `HasOrthonormalCols`. -/
theorem hasOrthonormalCols_mul_right_unitary {m k 𝕜 : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix m k 𝕜} (hA : HasOrthonormalCols A)
    {V : Matrix k k 𝕜} (hV : V ∈ Matrix.unitaryGroup k 𝕜) :
    HasOrthonormalCols (A * V) := by
  have hVV : Vᴴ * V = 1 := hasOrthonormalCols_of_mem_unitaryGroup hV
  rw [HasOrthonormalCols, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᴴ A V, hA, Matrix.one_mul]
  exact hVV

/-- Two stacked matrices `A, B : Matrix m k 𝕜` have orthonormal columns iff
`Aᴴ * A + Bᴴ * B = 1`. -/
theorem hasOrthonormalCols_stackRows_iff {m o k 𝕜 : Type*} [Fintype m] [Fintype o]
    [DecidableEq k] [Semiring 𝕜] [StarRing 𝕜] (A : Matrix m k 𝕜) (B : Matrix o k 𝕜) :
    HasOrthonormalCols (stackRows A B) ↔ Aᴴ * A + Bᴴ * B = 1 := by
  rw [HasOrthonormalCols, conjTranspose_stackRows_mul_stackRows]

/-! ### Rectangular diagonal and upper-triangular matrices -/

/-- A rectangular matrix `D : Matrix (Fin m) (Fin k) α` is diagonal if all entries with
`i.val ≠ j.val` vanish. -/
def IsRectDiagonal {m k : ℕ} {α : Type*} [Zero α] (D : Matrix (Fin m) (Fin k) α) : Prop :=
  ∀ (i : Fin m) (j : Fin k), i.val ≠ j.val → D i j = 0

theorem isRectDiagonal_iff {m k : ℕ} {α : Type*} [Zero α] (D : Matrix (Fin m) (Fin k) α) :
    IsRectDiagonal D ↔ ∀ (i : Fin m) (j : Fin k), i.val ≠ j.val → D i j = 0 :=
  Iff.rfl

/-- Construct a rectangular diagonal matrix `m × k` from a vector `d : Fin k → α` (zero outside the
main diagonal `i.val = j.val`). -/
def rectDiagonal {m k : ℕ} {α : Type*} [Zero α] (d : Fin k → α) : Matrix (Fin m) (Fin k) α :=
  Matrix.of fun i j ↦ if i.val = j.val then d j else 0

theorem rectDiagonal_apply {m k : ℕ} {α : Type*} [Zero α] (d : Fin k → α)
    (i : Fin m) (j : Fin k) :
    rectDiagonal (m := m) d i j = if i.val = j.val then d j else 0 := by
  simp [rectDiagonal]

@[simp]
theorem rectDiagonal_apply_eq {m k : ℕ} {α : Type*} [Zero α] (d : Fin k → α)
    {i : Fin m} {j : Fin k} (h : i.val = j.val) :
    rectDiagonal (m := m) d i j = d j := by
  simp [rectDiagonal, h]

@[simp]
theorem rectDiagonal_apply_ne {m k : ℕ} {α : Type*} [Zero α] (d : Fin k → α)
    {i : Fin m} {j : Fin k} (h : i.val ≠ j.val) :
    rectDiagonal (m := m) d i j = 0 := by
  simp [rectDiagonal, h]

theorem isRectDiagonal_rectDiagonal {m k : ℕ} {α : Type*} [Zero α] (d : Fin k → α) :
    IsRectDiagonal (rectDiagonal (m := m) d) :=
  fun _ _ h ↦ rectDiagonal_apply_ne d h

/-- Mapping a rectangular diagonal matrix by a zero-preserving map preserves `IsRectDiagonal`. -/
theorem isRectDiagonal_map {m k : ℕ} {α β : Type*} [Zero α] [Zero β]
    {D : Matrix (Fin m) (Fin k) α} (hD : IsRectDiagonal D) {f : α → β} (hf : f 0 = 0) :
    IsRectDiagonal (D.map f) := by
  intro i j hij
  simp [hD i j hij, hf]

theorem rectDiagonal_map {m k : ℕ} {α β : Type*} [Zero α] [Zero β] (d : Fin k → α)
    (f : α → β) (hf : f 0 = 0) :
    (rectDiagonal (m := m) d).map f = rectDiagonal (m := m) (f ∘ d) := by
  ext i j
  by_cases h : i.val = j.val <;> simp [h, hf]

/-- For `k ≤ m`, `(rectDiagonal d)ᴴ * rectDiagonal e = diagonal (fun j ↦ star (d j) * e j)`. -/
theorem conjTranspose_rectDiagonal_mul_rectDiagonal {m k : ℕ} {α : Type*}
    [Semiring α] [StarRing α] (hkm : k ≤ m) (d e : Fin k → α) :
    (rectDiagonal (m := m) d)ᴴ * rectDiagonal (m := m) e =
      Matrix.diagonal (fun j ↦ star (d j) * e j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let i' : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
    rw [Finset.sum_eq_single i']
    · simp [i']
    · intro b _ hb
      have hne : b.val ≠ i.val := fun h ↦ hb (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ i') h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbi : b.val = i.val
    · have hbj : b.val ≠ j.val := fun h ↦ hij (Fin.ext (hbi.symm.trans h))
      simp [hbj]
    · simp [hbi]

/-- A rectangular matrix `R : Matrix (Fin r) (Fin q) α` is upper triangular if `R i j = 0` for
`j.val < i.val`. -/
def IsUpperTriangular {r q : ℕ} {α : Type*} [Zero α] (R : Matrix (Fin r) (Fin q) α) : Prop :=
  ∀ (i : Fin r) (j : Fin q), j.val < i.val → R i j = 0

theorem isUpperTriangular_iff {r q : ℕ} {α : Type*} [Zero α] (R : Matrix (Fin r) (Fin q) α) :
    IsUpperTriangular R ↔ ∀ (i : Fin r) (j : Fin q), j.val < i.val → R i j = 0 :=
  Iff.rfl

/-! ### Section 2: Givens rotations, `R_z`, `R_y`, and alternating gate layers -/

/-- Complex `2 × 2` Givens rotation matrix `G(θ, φ)` from Section 2 (`main.tex:186-191`):
`[[e^{iφ} cos θ, -sin θ], [e^{iφ} sin θ, cos θ]]`. -/
noncomputable def givensMat (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Complex.exp (Complex.I * φ) * Real.cos θ
    | 0, 1 => -(Real.sin θ : ℂ)
    | 1, 0 => Complex.exp (Complex.I * φ) * Real.sin θ
    | _, _ => (Real.cos θ : ℂ)

@[simp]
theorem givensMat_00 (θ φ : ℝ) : givensMat θ φ 0 0 = Complex.exp (Complex.I * φ) * Real.cos θ := by
  simp [givensMat]

@[simp]
theorem givensMat_01 (θ φ : ℝ) : givensMat θ φ 0 1 = -(Real.sin θ : ℂ) := by
  simp [givensMat]

@[simp]
theorem givensMat_10 (θ φ : ℝ) : givensMat θ φ 1 0 = Complex.exp (Complex.I * φ) * Real.sin θ := by
  simp [givensMat]

@[simp]
theorem givensMat_11 (θ φ : ℝ) : givensMat θ φ 1 1 = (Real.cos θ : ℂ) := by
  simp [givensMat]

/-- Complex `2 × 2` Z-rotation gate `R_z(φ) = diag(e^{-iφ}, e^{iφ})` (`main.tex:232-236`). -/
noncomputable def rotZ (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Complex.exp (-Complex.I * φ)
    | 1, 1 => Complex.exp (Complex.I * φ)
    | _, _ => 0

@[simp]
theorem rotZ_00 (φ : ℝ) : rotZ φ 0 0 = Complex.exp (-Complex.I * φ) := by simp [rotZ]

@[simp]
theorem rotZ_01 (φ : ℝ) : rotZ φ 0 1 = 0 := by simp [rotZ]

@[simp]
theorem rotZ_10 (φ : ℝ) : rotZ φ 1 0 = 0 := by simp [rotZ]

@[simp]
theorem rotZ_11 (φ : ℝ) : rotZ φ 1 1 = Complex.exp (Complex.I * φ) := by simp [rotZ]

/-- Real `2 × 2` Y-rotation gate `R_y(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`
(`main.tex:238-242`). -/
noncomputable def rotYReal (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | _, _ => Real.cos θ

@[simp]
theorem rotYReal_00 (θ : ℝ) : rotYReal θ 0 0 = Real.cos θ := by simp [rotYReal]

@[simp]
theorem rotYReal_01 (θ : ℝ) : rotYReal θ 0 1 = -Real.sin θ := by simp [rotYReal]

@[simp]
theorem rotYReal_10 (θ : ℝ) : rotYReal θ 1 0 = Real.sin θ := by simp [rotYReal]

@[simp]
theorem rotYReal_11 (θ : ℝ) : rotYReal θ 1 1 = Real.cos θ := by simp [rotYReal]

/-- Complex `2 × 2` Y-rotation gate `R_y(θ)` (`main.tex:238-242`), obtained by embedding `rotYReal`
into `ℂ`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (rotYReal θ).map Complex.ofReal

@[simp]
theorem rotY_00 (θ : ℝ) : rotY θ 0 0 = (Real.cos θ : ℂ) := by simp [rotY]

@[simp]
theorem rotY_01 (θ : ℝ) : rotY θ 0 1 = -(Real.sin θ : ℂ) := by simp [rotY]

@[simp]
theorem rotY_10 (θ : ℝ) : rotY θ 1 0 = (Real.sin θ : ℂ) := by simp [rotY]

@[simp]
theorem rotY_11 (θ : ℝ) : rotY θ 1 1 = (Real.cos θ : ℂ) := by simp [rotY]

theorem rotY_eq_map_rotYReal (θ : ℝ) : rotY θ = (rotYReal θ).map Complex.ofReal := by
  rfl

/-- Diagonal phase matrix `diag(e^{i β_0}, ..., e^{i β_{l-1}})`. -/
noncomputable def diagPhase {l : ℕ} (β : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * β i))

theorem diagPhase_eq_diagonal {l : ℕ} (β : Fin l → ℝ) :
    diagPhase β = Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * β i)) := by
  rfl

/-- Sign value `±1` encoded by a `Bool` (`false ↦ 1`, `true ↦ -1`). -/
def signVal {R : Type*} [Ring R] (b : Bool) : R :=
  if b then -1 else 1

@[simp]
theorem signVal_false {R : Type*} [Ring R] : signVal (R := R) false = 1 := by
  simp [signVal]

@[simp]
theorem signVal_true {R : Type*} [Ring R] : signVal (R := R) true = -1 := by
  simp [signVal]

@[simp]
theorem signVal_mul_self {R : Type*} [Ring R] (b : Bool) :
    signVal (R := R) b * signVal (R := R) b = 1 := by
  cases b <;> simp

@[simp]
theorem signVal_xor {R : Type*} [Ring R] (a b : Bool) :
    signVal (R := R) (xor a b) = signVal (R := R) a * signVal (R := R) b := by
  cases a <;> cases b <;> simp

/-- Diagonal sign matrix `diag(±1, ..., ±1)` over any ring `R`. -/
def diagSign {l : ℕ} {R : Type*} [Ring R] (s : Fin l → Bool) : Matrix (Fin l) (Fin l) R :=
  Matrix.diagonal (fun i ↦ signVal (s i))

theorem diagSign_eq_diagonal {l : ℕ} {R : Type*} [Ring R] (s : Fin l → Bool) :
    diagSign (R := R) s = Matrix.diagonal (fun i ↦ signVal (s i)) := by
  rfl

/-- Embed a `2 × 2` matrix `B` into an `l × l` matrix acting on consecutive indices `(k, k + 1)`
and as the identity elsewhere. -/
def embedTwo {l : ℕ} {R : Type*} [Semiring R] (k : ℕ)
    (B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j ↦
    if i.val = k ∧ j.val = k then B 0 0
    else if i.val = k ∧ j.val = k + 1 then B 0 1
    else if i.val = k + 1 ∧ j.val = k then B 1 0
    else if i.val = k + 1 ∧ j.val = k + 1 then B 1 1
    else if i = j then 1
    else 0

theorem embedTwo_apply {l : ℕ} {R : Type*} [Semiring R] (k : ℕ)
    (B : Matrix (Fin 2) (Fin 2) R) (i j : Fin l) :
    embedTwo k B i j =
      if i.val = k ∧ j.val = k then B 0 0
      else if i.val = k ∧ j.val = k + 1 then B 0 1
      else if i.val = k + 1 ∧ j.val = k then B 1 0
      else if i.val = k + 1 ∧ j.val = k + 1 then B 1 1
      else if i = j then 1
      else 0 := by
  simp [embedTwo]

/-- Number of `2 × 2` blocks in an alternating layer of dimension `l` and parity `p : Bool`
(`false` = even-paired `(0,1), (2,3), ...`, `true` = odd-paired `(1,2), (3,4), ...` in eq. (3)):
`l / 2` for `p = false`, `(l - 1) / 2` for `p = true`. -/
def layerBlockCount (l : ℕ) (p : Bool) : ℕ :=
  if p then (l - 1) / 2 else l / 2

@[simp]
theorem layerBlockCount_false (l : ℕ) : layerBlockCount l false = l / 2 := by
  simp [layerBlockCount]

@[simp]
theorem layerBlockCount_true (l : ℕ) : layerBlockCount l true = (l - 1) / 2 := by
  simp [layerBlockCount]

/-- Starting row/column index of block `r` in a layer of parity `p`:
`2 * r` when `p = false`, and `2 * r + 1` when `p = true`. -/
def layerBlockStart (p : Bool) (r : ℕ) : ℕ :=
  if p then 2 * r + 1 else 2 * r

@[simp]
theorem layerBlockStart_false (r : ℕ) : layerBlockStart false r = 2 * r := by
  simp [layerBlockStart]

@[simp]
theorem layerBlockStart_true (r : ℕ) : layerBlockStart true r = 2 * r + 1 := by
  simp [layerBlockStart]

theorem layerBlockStart_add_one_lt {l : ℕ} {p : Bool} {r : ℕ}
    (hr : r < layerBlockCount l p) :
    layerBlockStart p r + 1 < l := by
  cases p <;> simp only [layerBlockCount_false, layerBlockCount_true,
    layerBlockStart_false, layerBlockStart_true] at hr ⊢ <;> omega

/-- A general alternating block layer of dimension `l` and parity `p` whose `r`-th `2 × 2` block is
`blocks r`. Unpaired boundary entries (`0` if `p = true`, `l - 1` if `l` and `p` mismatch) are `1`.
Matches eq. (3) (`\label{eq:form}`, `main.tex:202-226`). -/
def alternatingLayer {l : ℕ} {R : Type*} [Semiring R] (p : Bool)
    (blocks : Fin (layerBlockCount l p) → Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j ↦
    let offset := if p then 1 else 0
    if offset ≤ i.val ∧ offset ≤ j.val then
      let bi := (i.val - offset) / 2
      let bj := (j.val - offset) / 2
      if bi = bj then
        if hlt : bi < layerBlockCount l p then
          blocks ⟨bi, hlt⟩
            ⟨(i.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
            ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        else if i = j then 1 else 0
      else 0
    else if i = j then 1 else 0

theorem alternatingLayer_apply {l : ℕ} {R : Type*} [Semiring R] (p : Bool)
    (blocks : Fin (layerBlockCount l p) → Matrix (Fin 2) (Fin 2) R) (i j : Fin l) :
    alternatingLayer p blocks i j =
      let offset := if p then 1 else 0
      if offset ≤ i.val ∧ offset ≤ j.val then
        let bi := (i.val - offset) / 2
        let bj := (j.val - offset) / 2
        if bi = bj then
          if hlt : bi < layerBlockCount l p then
            blocks ⟨bi, hlt⟩
              ⟨(i.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
              ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
          else if i = j then 1 else 0
        else 0
      else if i = j then 1 else 0 := by
  simp [alternatingLayer]

/-- Parameters for one Givens layer of dimension `l` and parity `p`. -/
@[ext]
structure GivensLayerParams (l : ℕ) (p : Bool) where
  /-- Rotation angles `θ` for each `2 × 2` block. -/
  theta : Fin (layerBlockCount l p) → ℝ
  /-- Phase angles `φ` for each `2 × 2` block. -/
  phi : Fin (layerBlockCount l p) → ℝ

/-- Matrix of a parallel Givens layer `\tilde{L}` (`main.tex:200-226`). -/
noncomputable def givensLayerMat {l : ℕ} {p : Bool}
    (L : GivensLayerParams l p) : Matrix (Fin l) (Fin l) ℂ :=
  alternatingLayer p (fun r ↦ givensMat (L.theta r) (L.phi r))

theorem givensLayerMat_eq {l : ℕ} {p : Bool} (L : GivensLayerParams l p) :
    givensLayerMat L = alternatingLayer p (fun r ↦ givensMat (L.theta r) (L.phi r)) := by
  rfl

/-- Parameters for one `R_y R_z` layer of dimension `l` and parity `p` (`main.tex:251-257`). -/
@[ext]
structure RyRzLayerParams (l : ℕ) (p : Bool) where
  /-- `R_y` rotation angles `θ` for each `2 × 2` block. -/
  theta : Fin (layerBlockCount l p) → ℝ
  /-- `R_z` rotation angles `φ'` for each `2 × 2` block. -/
  phi : Fin (layerBlockCount l p) → ℝ

/-- Matrix of a parallel `R_y R_z` layer `L_j` from eq. (4) (`\label{eq:lay}`, `main.tex:253-257`),
where each `2 × 2` block is `R_y(θ) R_z(φ')`. -/
noncomputable def ryRzLayerMat {l : ℕ} {p : Bool}
    (L : RyRzLayerParams l p) : Matrix (Fin l) (Fin l) ℂ :=
  alternatingLayer p (fun r ↦ rotY (L.theta r) * rotZ (L.phi r))

theorem ryRzLayerMat_eq {l : ℕ} {p : Bool} (L : RyRzLayerParams l p) :
    ryRzLayerMat L = alternatingLayer p (fun r ↦ rotY (L.theta r) * rotZ (L.phi r)) := by
  rfl

/-- Matrix of a real parallel `R_y`-only layer (`main.tex:323-325`). -/
noncomputable def ryLayerMatReal {l : ℕ} (p : Bool)
    (theta : Fin (layerBlockCount l p) → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  alternatingLayer p (fun r ↦ rotYReal (theta r))

theorem ryLayerMatReal_eq {l : ℕ} (p : Bool)
    (theta : Fin (layerBlockCount l p) → ℝ) :
    ryLayerMatReal p theta = alternatingLayer p (fun r ↦ rotYReal (theta r)) := by
  rfl

/-- Product of `s` matrices `Ls (s - 1) * ⋯ * Ls 0` (right-to-left multiplication, matching
`L_s ⋯ L_1` in eq. (4)). -/
def layerProd {l : ℕ} {R : Type*} [Semiring R] :
    (s : ℕ) → (Fin s → Matrix (Fin l) (Fin l) R) → Matrix (Fin l) (Fin l) R
  | 0, _ => 1
  | s + 1, Ls => Ls ⟨s, Nat.lt_succ_self s⟩ * layerProd s (fun r ↦ Ls r.castSucc)

@[simp]
theorem layerProd_zero {l : ℕ} {R : Type*} [Semiring R]
    (Ls : Fin 0 → Matrix (Fin l) (Fin l) R) :
    layerProd 0 Ls = 1 := by
  simp [layerProd]

@[simp]
theorem layerProd_succ {l : ℕ} {R : Type*} [Semiring R] {s : ℕ}
    (Ls : Fin (s + 1) → Matrix (Fin l) (Fin l) R) :
    layerProd (s + 1) Ls = Ls ⟨s, Nat.lt_succ_self s⟩ * layerProd s (fun r ↦ Ls r.castSucc) := by
  simp [layerProd]

/-- Parity of the `r`-th layer (0-indexed) when layer `0` has parity `p0`. -/
def alternatingParity (p0 : Bool) (r : ℕ) : Bool :=
  xor p0 (decide (r % 2 = 1))

@[simp]
theorem alternatingParity_zero (p0 : Bool) :
    alternatingParity p0 0 = p0 := by
  cases p0 <;> simp [alternatingParity]

theorem alternatingParity_false (r : ℕ) :
    alternatingParity false r = decide (r % 2 = 1) := by
  simp [alternatingParity]

theorem alternatingParity_succ (p0 : Bool) (r : ℕ) :
    alternatingParity p0 (r + 1) = !(alternatingParity p0 r) := by
  cases p0 <;> simp only [alternatingParity] <;> by_cases h : r % 2 = 1
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [h, h1]
  · have h1 : (r + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    simp [h, h1]
  · have h1 : (r + 1) % 2 = 1 := by omega
    simp [h, h1]

/-! ### Section 1 & Section 3: Matrix Product States, Right-Canonical Form, and Block-Sparsity -/

/-- A Matrix Product State (MPS) on `n` sites with local physical dimension `D` and bond dimensions
`B : Fin (n + 1) → ℕ` (with `B 0 = 1` and `B n = 1` for open boundary conditions).
Each site tensor `M i d` is a `B i × B (i + 1)` matrix (`main.tex:80-90`). -/
@[ext]
structure MPS (𝕜 : Type*) (n D : ℕ) where
  /-- Bond dimensions `B 0, B 1, ..., B n`. -/
  bondDim : Fin (n + 1) → ℕ
  /-- Left boundary bond dimension is 1 (`B_0 = 1`). -/
  left_boundary : bondDim 0 = 1
  /-- Right boundary bond dimension is 1 (`B_n = 1`). -/
  right_boundary : bondDim (Fin.last n) = 1
  /-- Site matrices `M_i^{d_i}` of shape `B_{i-1} × B_i` (0-indexed: `bondDim i.castSucc ×
  bondDim i.succ`). -/
  tensor : (i : Fin n) → Fin D → Matrix (Fin (bondDim i.castSucc)) (Fin (bondDim i.succ)) 𝕜

/-- Partial matrix product `M_0^{d_0} M_1^{d_1} ⋯ M_{k-1}^{d_{k-1}}` of shape
`B_0 × B_k` for `k ≤ n`. -/
def mpsPrefixProd {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D) :
    (k : ℕ) → (hk : k ≤ n) → (Fin n → Fin D) →
    Matrix (Fin (M.bondDim 0)) (Fin (M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) 𝕜
  | 0, _, _ => (1 : Matrix (Fin (M.bondDim 0)) (Fin (M.bondDim 0)) 𝕜)
  | k + 1, hk, d =>
      let prev : Matrix (Fin (M.bondDim 0)) (Fin (M.bondDim (⟨k, hk⟩ : Fin n).castSucc)) 𝕜 :=
        mpsPrefixProd M k (Nat.le_of_succ_le hk) d
      prev * M.tensor ⟨k, hk⟩ (d ⟨k, hk⟩)

@[simp]
theorem mpsPrefixProd_zero {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D)
    (d : Fin n → Fin D) :
    mpsPrefixProd M 0 (Nat.zero_le n) d =
      (1 : Matrix (Fin (M.bondDim 0)) (Fin (M.bondDim 0)) 𝕜) := by
  simp [mpsPrefixProd]

theorem mpsPrefixProd_succ_apply {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D)
    {k : ℕ} (hk : k + 1 ≤ n) (d : Fin n → Fin D)
    (a : Fin (M.bondDim 0)) (b : Fin (M.bondDim ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    mpsPrefixProd M (k + 1) hk d a b =
      ∑ c : Fin (M.bondDim (⟨k, hk⟩ : Fin n).castSucc),
        mpsPrefixProd M k (Nat.le_of_succ_le hk) d a c *
          M.tensor ⟨k, hk⟩ (d ⟨k, hk⟩) c b := by
  simp [mpsPrefixProd, Matrix.mul_apply]

/-- Amplitude of basis state `|d_1, ..., d_n⟩` in the MPS `|Φ⟩` (`main.tex:81-83`):
the single scalar entry of the `1 × 1` matrix product `M_1^{d_1} ⋯ M_n^{d_n}`. -/
def mpsAmplitude {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D) (d : Fin n → Fin D) : 𝕜 :=
  mpsPrefixProd M n le_rfl d ⟨0, by rw [M.left_boundary]; omega⟩
    ⟨0, by rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
      M.right_boundary]; omega⟩

theorem mpsAmplitude_eq {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D) (d : Fin n → Fin D) :
    mpsAmplitude M d =
      mpsPrefixProd M n le_rfl d ⟨0, by rw [M.left_boundary]; omega⟩
        ⟨0, by rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
          M.right_boundary]; omega⟩ := by
  rfl

/-- Right-canonical condition at site `i` (`main.tex:90`):
`∑_{d : Fin D} M_i^d (M_i^d)ᴴ = I`. -/
def IsRightCanonicalAt {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n D : ℕ}
    (M : MPS 𝕜 n D) (i : Fin n) : Prop :=
  ∑ d : Fin D, M.tensor i d * (M.tensor i d)ᴴ = 1

theorem isRightCanonicalAt_iff {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n D : ℕ}
    (M : MPS 𝕜 n D) (i : Fin n) :
    IsRightCanonicalAt M i ↔ ∑ d : Fin D, M.tensor i d * (M.tensor i d)ᴴ = 1 :=
  Iff.rfl

/-- Right-canonical MPS: every site satisfies `∑_d M_i^d (M_i^d)ᴴ = I` (`main.tex:90`). -/
def IsRightCanonical {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n D : ℕ} (M : MPS 𝕜 n D) : Prop :=
  ∀ i : Fin n, IsRightCanonicalAt M i

theorem isRightCanonical_iff {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] {n D : ℕ} (M : MPS 𝕜 n D) :
    IsRightCanonical M ↔ ∀ i : Fin n, IsRightCanonicalAt M i :=
  Iff.rfl

/-- Site isometry matrix `U_i' = [M_i^1 ⋯ M_i^D]ᵀ` of shape `(D × B_i) × B_{i-1}` from eq. (1)
(`\label{eq:site_unitary}`, `main.tex:93-96`). Row index is `(d, b_out)`, column index is `b_in`,
with entry `(M_i^d)_{b_in, b_out}`. -/
def siteIsometry {𝕜 : Type*} {n D : ℕ} (M : MPS 𝕜 n D) (i : Fin n) :
    Matrix (Fin D × Fin (M.bondDim i.succ)) (Fin (M.bondDim i.castSucc)) 𝕜 :=
  Matrix.of fun p u ↦ M.tensor i p.1 u p.2

theorem siteIsometry_apply {𝕜 : Type*} {n D : ℕ} (M : MPS 𝕜 n D) (i : Fin n)
    (d : Fin D) (v : Fin (M.bondDim i.succ)) (u : Fin (M.bondDim i.castSucc)) :
    siteIsometry M i (d, v) u = M.tensor i d u v := by
  simp [siteIsometry]

/-- Charge conservation rule for a site tensor `M_i` with respect to an additive abelian symmetry
group `Q` (eq. (5), `main.tex:416-420`):
`(M_i^d)_{u, v} = 0` whenever `q_in u + q_site d ≠ q_out v`. -/
def ChargeConservingSite {Q 𝕜 : Type*} [AddCommGroup Q] [Zero 𝕜] {bIn bOut D : ℕ}
    (qIn : Fin bIn → Q) (qSite : Fin D → Q) (qOut : Fin bOut → Q)
    (T : Fin D → Matrix (Fin bIn) (Fin bOut) 𝕜) : Prop :=
  ∀ (d : Fin D) (u : Fin bIn) (v : Fin bOut), qIn u + qSite d ≠ qOut v → T d u v = 0

theorem chargeConservingSite_iff {Q 𝕜 : Type*} [AddCommGroup Q] [Zero 𝕜] {bIn bOut D : ℕ}
    (qIn : Fin bIn → Q) (qSite : Fin D → Q) (qOut : Fin bOut → Q)
    (T : Fin D → Matrix (Fin bIn) (Fin bOut) 𝕜) :
    ChargeConservingSite qIn qSite qOut T ↔
      ∀ (d : Fin D) (u : Fin bIn) (v : Fin bOut), qIn u + qSite d ≠ qOut v → T d u v = 0 :=
  Iff.rfl

/-- Block-sparse matrix structure with respect to row charges `qRow : Row → Q` and column charges
`qCol : Col → Q` (`main.tex:428-436`): `A r c = 0` whenever `qRow r ≠ qCol c`. -/
def IsBlockSparse {Row Col Q 𝕜 : Type*} [Zero 𝕜]
    (qRow : Row → Q) (qCol : Col → Q) (A : Matrix Row Col 𝕜) : Prop :=
  ∀ (r : Row) (c : Col), qRow r ≠ qCol c → A r c = 0

theorem isBlockSparse_iff {Row Col Q 𝕜 : Type*} [Zero 𝕜]
    (qRow : Row → Q) (qCol : Col → Q) (A : Matrix Row Col 𝕜) :
    IsBlockSparse qRow qCol A ↔ ∀ (r : Row) (c : Col), qRow r ≠ qCol c → A r c = 0 :=
  Iff.rfl

/-- Charge-sector block-diagonal matrix: given block sizes `sizes : Fin s → ℕ` summing to `N` and
an equivalence `e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N` ordering blocks contiguously, embed the
block matrices `V : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜` into
`Matrix (Fin N) (Fin N) 𝕜`. -/
def blockDiagFromSizes {s N : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (sizes : Fin s → ℕ) (e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N)
    (V : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  (Matrix.blockDiagonal' V).reindex e e

theorem blockDiagFromSizes_eq {s N : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (sizes : Fin s → ℕ) (e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N)
    (V : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜) :
    blockDiagFromSizes sizes e V = (Matrix.blockDiagonal' V).reindex e e := by
  rfl

/-- Canonical contiguous offset `∑_{r < j} sizes r` of block `j` in a sequence of block sizes. -/
def blockOffset {s : ℕ} (sizes : Fin s → ℕ) (j : Fin s) : ℕ :=
  ∑ r : Fin s with r.val < j.val, sizes r

theorem blockOffset_eq {s : ℕ} (sizes : Fin s → ℕ) (j : Fin s) :
    blockOffset sizes j = ∑ r : Fin s with r.val < j.val, sizes r := by
  rfl

/-! ### Section 2 & Section 3: Analytical Toffoli cost formulas -/

/-- Continuous relaxation of the single-layer QROAM + rotation Toffoli cost in the complex case
(`main.tex:342-346`): `l / (2 Λ) + 2 b Λ`. -/
noncomputable def layerToffoliComplex (l b Λ : ℝ) : ℝ :=
  l / (2 * Λ) + 2 * b * Λ

theorem layerToffoliComplex_eq (l b Λ : ℝ) :
    layerToffoliComplex l b Λ = l / (2 * Λ) + 2 * b * Λ := by
  rfl

/-- Continuous relaxation of the single-layer QROAM + rotation Toffoli cost in the real case
(`main.tex:347`): `l / (2 Λ) + b Λ`. -/
noncomputable def layerToffoliReal (l b Λ : ℝ) : ℝ :=
  l / (2 * Λ) + b * Λ

theorem layerToffoliReal_eq (l b Λ : ℝ) :
    layerToffoliReal l b Λ = l / (2 * Λ) + b * Λ := by
  rfl

/-- Overall Toffoli cost upper bound for unitary synthesis in the complex case (`main.tex:380`):
`(l + 1) (⌈l / (2 Λ)⌉ + 2 b Λ) + b + ⌈l / Λ'⌉ + Λ' + l ⌈log₂ l⌉`. -/
noncomputable def totalToffoliComplex (l b Λ Λ' : ℕ) : ℕ :=
  (l + 1) * (Nat.ceil ((l : ℝ) / (2 * Λ)) + 2 * b * Λ) + b +
    Nat.ceil ((l : ℝ) / Λ') + Λ' + l * Nat.ceil (Real.logb 2 l)

theorem totalToffoliComplex_eq (l b Λ Λ' : ℕ) :
    totalToffoliComplex l b Λ Λ' =
      (l + 1) * (Nat.ceil ((l : ℝ) / (2 * Λ)) + 2 * b * Λ) + b +
        Nat.ceil ((l : ℝ) / Λ') + Λ' + l * Nat.ceil (Real.logb 2 l) := by
  rfl

/-- Overall Toffoli cost upper bound for unitary synthesis in the real case (`main.tex:384`):
`l (⌈l / (2 Λ)⌉ + b Λ) + ⌈l / Λ'⌉ + Λ' + l ⌈log₂ l⌉`. -/
noncomputable def totalToffoliReal (l b Λ Λ' : ℕ) : ℕ :=
  l * (Nat.ceil ((l : ℝ) / (2 * Λ)) + b * Λ) +
    Nat.ceil ((l : ℝ) / Λ') + Λ' + l * Nat.ceil (Real.logb 2 l)

theorem totalToffoliReal_eq (l b Λ Λ' : ℕ) :
    totalToffoliReal l b Λ Λ' =
      l * (Nat.ceil ((l : ℝ) / (2 * Λ)) + b * Λ) +
        Nat.ceil ((l : ℝ) / Λ') + Λ' + l * Nat.ceil (Real.logb 2 l) := by
  rfl

/-- Permutation circuit Toffoli cost `C_P` (`main.tex:481`). -/
noncomputable def permToffoliCost (l Λ'' : ℕ) : ℕ :=
  2 ^ Nat.ceil (Real.logb 2 l) / Λ'' + Nat.ceil (Real.logb 2 l) * (Λ'' - 1)

theorem permToffoliCost_eq (l Λ'' : ℕ) :
    permToffoliCost l Λ'' =
      2 ^ Nat.ceil (Real.logb 2 l) / Λ'' + Nat.ceil (Real.logb 2 l) * (Λ'' - 1) := by
  rfl

/-- Sign-fixup routine Toffoli cost `C_F` (`main.tex:580`). -/
noncomputable def signFixToffoliCost (l Λ' : ℕ) : ℕ :=
  2 ^ Nat.ceil (Real.logb 2 l) / Λ' + Λ'

theorem signFixToffoliCost_eq (l Λ' : ℕ) :
    signFixToffoliCost l Λ' = 2 ^ Nat.ceil (Real.logb 2 l) / Λ' + Λ' := by
  rfl

/-- Block-diagonal unitary synthesis Toffoli cost `C_V` in the complex case (`main.tex:462`). -/
noncomputable def blockDiagToffoliComplex (l b s Λ : ℕ)
    (a Λr : Fin s → ℕ) : ℕ :=
  (∑ r : Fin s,
    (Nat.ceil ((a r : ℝ) / (2 * Λr r)) +
     Nat.ceil (Real.logb 2 ((l : ℝ) / a r)) +
     2 * b * Λr r)) +
  Nat.ceil ((l : ℝ) / Λ) + b * Λ + s * Nat.ceil (Real.logb 2 l)

theorem blockDiagToffoliComplex_eq (l b s Λ : ℕ) (a Λr : Fin s → ℕ) :
    blockDiagToffoliComplex l b s Λ a Λr =
      (∑ r : Fin s,
        (Nat.ceil ((a r : ℝ) / (2 * Λr r)) +
         Nat.ceil (Real.logb 2 ((l : ℝ) / a r)) +
         2 * b * Λr r)) +
      Nat.ceil ((l : ℝ) / Λ) + b * Λ + s * Nat.ceil (Real.logb 2 l) := by
  rfl

/-- Block-diagonal unitary synthesis Toffoli cost `C_V` in the real case (`main.tex:467`). -/
noncomputable def blockDiagToffoliReal (l b s : ℕ)
    (a Λr : Fin s → ℕ) : ℕ :=
  (∑ r : Fin s,
    (Nat.ceil ((a r : ℝ) / (2 * Λr r)) +
     Nat.ceil (Real.logb 2 ((l : ℝ) / a r)) +
     b * Λr r)) +
  s * Nat.ceil (Real.logb 2 l)

theorem blockDiagToffoliReal_eq (l b s : ℕ) (a Λr : Fin s → ℕ) :
    blockDiagToffoliReal l b s a Λr =
      (∑ r : Fin s,
        (Nat.ceil ((a r : ℝ) / (2 * Λr r)) +
         Nat.ceil (Real.logb 2 ((l : ℝ) / a r)) +
         b * Λr r)) +
      s * Nat.ceil (Real.logb 2 l) := by
  rfl

end Papers.arxiv_2605_28489
