module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishan Shao, Liang Tian, Georgiy
   Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen,
   Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen, "The Functional Structure of Post-Compression
   Recovery in Low-Rank LLMs", arXiv:2610.05504 (v1), https://arxiv.org/abs/2610.05504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fixed-Coordinate Recovery and Subspace Preservation

This module formalizes the fixed-coordinate recovery parameterization and column- and row-space
preservation theorems under standard Lean axioms:

1. **Fixed-coordinate class (`Papers.«arxiv-2610.05504».coordinateClass`,
   `Papers.«arxiv-2610.05504».coordinateSubmodule`)**: the matrix subspace
   $\mathcal{F} = \{W_2 C W_1 \mid C \in \mathbb{R}^{k \times k}\}$ spanned by frozen outer
   factors $W_2 \in \mathbb{R}^{d_{\mathrm{out}} \times k}$ and
   $W_1 \in \mathbb{R}^{k \times d_{\mathrm{in}}}$.
2. **Fixed-coordinate recovery operator (`Papers.«arxiv-2610.05504».fixedCoordinateMiddle`,
   `Papers.«arxiv-2610.05504».fixedCoordinateOp`)**: adaptation of an internal low-rank middle
   map $C = I_k + A B$ yielding $\widetilde{W} = W_2 (I_k + A B) W_1$, together with
   `NeuralNetwork.AffineLayer` factorization.
3. **Coordinate preservation (`Papers.«arxiv-2610.05504».coordinate_preservation`)**:
   unconditional membership $\widetilde{W} \in \mathcal{F}$, column- and row-space inclusions
   $\mathrm{col}(\widetilde{W}) \subseteq \mathrm{col}(W_2)$ and
   $\mathrm{row}(\widetilde{W}) \subseteq \mathrm{row}(W_1)$, exact equality when $C$ is
   nonsingular and $W_2, W_1$ have full column and row rank, respectively, and non-vacuity and
   sharpness witnesses on rectangular matrices.

## Main declarations

- `Papers.«arxiv-2610.05504».coordinateClass`, `Papers.«arxiv-2610.05504».coordinateSubmodule`,
  `Papers.«arxiv-2610.05504».fixedCoordinateMiddle`, `Papers.«arxiv-2610.05504».fixedCoordinateOp`.
- `Papers.«arxiv-2610.05504».colSpace`, `Papers.«arxiv-2610.05504».rowSpace`,
  `Papers.«arxiv-2610.05504».coordinate_preservation`,
  `Papers.«arxiv-2610.05504».colSpace_fixedCoordinateOp_eq`,
  `Papers.«arxiv-2610.05504».rowSpace_fixedCoordinateOp_eq`,
  `Papers.«arxiv-2610.05504».rank_fixedCoordinateOp_eq`.
- `Papers.«arxiv-2610.05504».exists_rectangular_coordinate_preservation_witness`,
  `Papers.«arxiv-2610.05504».exists_singular_middle_strict_colSpace_lt`.

## Source correspondence

- `\label{eq:coordinate-class}`, `\label{def:fixed-coordinate}`, `\label{eq:fixed-coordinate}`
  (`arXiv:2610.05504v1`, `text/methodology.tex:332-359`): `coordinateClass`,
  `fixedCoordinateMiddle`, `fixedCoordinateOp`, `affineLayer_fixedCoordinateOp`.
- `\label{prop:coordinate-preservation}` (`arXiv:2610.05504v1`, `text/methodology.tex:361-382`):
  `fixedCoordinateOp_mem_coordinateClass`, `colSpace_fixedCoordinateOp_le`,
  `rowSpace_fixedCoordinateOp_le`, `colSpace_fixedCoordinateOp_eq`,
  `rowSpace_fixedCoordinateOp_eq`, `rank_fixedCoordinateOp_eq`, `coordinate_preservation`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05504

/-! ### Fixed-Coordinate Class and Recovery Operator -/

section CoordinateClass

/-- The fixed-coordinate operator class
$\mathcal{F} = \{W_2 C W_1 \mid C \in \mathbb{R}^{k \times k}\}$ determined by frozen outer
factors $W_2 \in \mathbb{R}^{d_{\mathrm{out}} \times k}$ and
$W_1 \in \mathbb{R}^{k \times d_{\mathrm{in}}}$. -/
def coordinateClass {dOut k dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ) :
    Set (Matrix (Fin dOut) (Fin dIn) ℝ) :=
  {W | ∃ C : Matrix (Fin k) (Fin k) ℝ, W = W₂ * C * W₁}

lemma coordinateClass_def {dOut k dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ) :
    coordinateClass W₂ W₁ = {W | ∃ C : Matrix (Fin k) (Fin k) ℝ, W = W₂ * C * W₁} := by rfl

@[simp, grind =]
lemma mem_coordinateClass_iff {dOut k dIn : ℕ}
    {W₂ : Matrix (Fin dOut) (Fin k) ℝ} {W₁ : Matrix (Fin k) (Fin dIn) ℝ}
    {W : Matrix (Fin dOut) (Fin dIn) ℝ} :
    W ∈ coordinateClass W₂ W₁ ↔ ∃ C : Matrix (Fin k) (Fin k) ℝ, W = W₂ * C * W₁ := by rfl

/-- The compressed endpoint $\widehat{W} = W_2 W_1$ belongs to `coordinateClass W₂ W₁`. -/
theorem compressedEndpoint_mem_coordinateClass {dOut k dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ) :
    W₂ * W₁ ∈ coordinateClass W₂ W₁ :=
  ⟨1, by simp⟩

/-- The zero matrix belongs to `coordinateClass W₂ W₁`. -/
theorem zero_mem_coordinateClass {dOut k dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ) :
    (0 : Matrix (Fin dOut) (Fin dIn) ℝ) ∈ coordinateClass W₂ W₁ :=
  ⟨0, by simp⟩

/-- `coordinateClass W₂ W₁` is closed under addition. -/
theorem add_mem_coordinateClass {dOut k dIn : ℕ}
    {W₂ : Matrix (Fin dOut) (Fin k) ℝ} {W₁ : Matrix (Fin k) (Fin dIn) ℝ}
    {U V : Matrix (Fin dOut) (Fin dIn) ℝ}
    (hU : U ∈ coordinateClass W₂ W₁) (hV : V ∈ coordinateClass W₂ W₁) :
    U + V ∈ coordinateClass W₂ W₁ := by
  rcases hU with ⟨C₁, rfl⟩
  rcases hV with ⟨C₂, rfl⟩
  exact ⟨C₁ + C₂, by simp [Matrix.mul_add, Matrix.add_mul]⟩

/-- `coordinateClass W₂ W₁` is closed under scalar multiplication. -/
theorem smul_mem_coordinateClass {dOut k dIn : ℕ}
    {W₂ : Matrix (Fin dOut) (Fin k) ℝ} {W₁ : Matrix (Fin k) (Fin dIn) ℝ}
    (c : ℝ) {W : Matrix (Fin dOut) (Fin dIn) ℝ} (hW : W ∈ coordinateClass W₂ W₁) :
    c • W ∈ coordinateClass W₂ W₁ := by
  rcases hW with ⟨C, rfl⟩
  exact ⟨c • C, by simp [Matrix.mul_smul, Matrix.smul_mul]⟩

/-- The fixed-coordinate class $\mathcal{F}$ viewed as a real linear subspace of
`Matrix (Fin dOut) (Fin dIn) ℝ`. -/
def coordinateSubmodule {dOut k dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ) :
    Submodule ℝ (Matrix (Fin dOut) (Fin dIn) ℝ) where
  carrier := coordinateClass W₂ W₁
  zero_mem' := zero_mem_coordinateClass W₂ W₁
  add_mem' := add_mem_coordinateClass
  smul_mem' := smul_mem_coordinateClass

@[simp, grind =]
lemma mem_coordinateSubmodule_iff {dOut k dIn : ℕ}
    {W₂ : Matrix (Fin dOut) (Fin k) ℝ} {W₁ : Matrix (Fin k) (Fin dIn) ℝ}
    {W : Matrix (Fin dOut) (Fin dIn) ℝ} :
    W ∈ coordinateSubmodule W₂ W₁ ↔ W ∈ coordinateClass W₂ W₁ := by rfl

/-- Internal middle map $C = I_k + A B$ adapted during fixed-coordinate recovery. -/
def fixedCoordinateMiddle {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  1 + A * B

lemma fixedCoordinateMiddle_def {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateMiddle A B = 1 + A * B := by rfl

@[simp, grind =]
lemma fixedCoordinateMiddle_apply {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) (i j : Fin k) :
    fixedCoordinateMiddle A B i j = (1 : Matrix (Fin k) (Fin k) ℝ) i j + (A * B) i j := by rfl

@[simp, grind =]
lemma fixedCoordinateMiddle_zero_left {k r : ℕ} (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateMiddle (0 : Matrix (Fin k) (Fin r) ℝ) B = 1 := by
  simp [fixedCoordinateMiddle_def]

@[simp, grind =]
lemma fixedCoordinateMiddle_zero_right {k r : ℕ} (A : Matrix (Fin k) (Fin r) ℝ) :
    fixedCoordinateMiddle A (0 : Matrix (Fin r) (Fin k) ℝ) = 1 := by
  simp [fixedCoordinateMiddle_def]

/-- Recovered operator $\widetilde{W} = W_2 (I_k + A B) W_1$ produced by fixed-coordinate
recovery with frozen outer factors $W_2, W_1$ and trainable middle factors $A, B$. -/
def fixedCoordinateOp {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    Matrix (Fin dOut) (Fin dIn) ℝ :=
  W₂ * fixedCoordinateMiddle A B * W₁

lemma fixedCoordinateOp_def {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateOp W₂ W₁ A B = W₂ * fixedCoordinateMiddle A B * W₁ := by rfl

/-- Explicit expansion $\widetilde{W} = W_2 (I_k + A B) W_1$. -/
theorem fixedCoordinateOp_eq {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateOp W₂ W₁ A B = W₂ * (1 + A * B) * W₁ := by rfl

@[simp, grind =]
theorem fixedCoordinateOp_zero_left {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateOp W₂ W₁ 0 B = W₂ * W₁ := by
  simp [fixedCoordinateOp_def]

@[simp, grind =]
theorem fixedCoordinateOp_zero_right {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) :
    fixedCoordinateOp W₂ W₁ A 0 = W₂ * W₁ := by
  simp [fixedCoordinateOp_def]

/-- Realization of `fixedCoordinateOp` as a composition of zero-bias `NeuralNetwork.AffineLayer`
maps. -/
theorem affineLayer_fixedCoordinateOp {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    NeuralNetwork.AffineLayer.mk (fixedCoordinateOp W₂ W₁ A B) 0 =
      (NeuralNetwork.AffineLayer.mk W₂ 0).comp
        ((NeuralNetwork.AffineLayer.mk (fixedCoordinateMiddle A B) 0).comp
          (NeuralNetwork.AffineLayer.mk W₁ 0)) := by
  ext i j
  · simp [fixedCoordinateOp_def, Matrix.mul_assoc]
  · simp

end CoordinateClass

/-! ### Column Spaces, Row Spaces, and Coordinate Preservation -/

section SubspacePreservation

/-- Column space $\mathrm{col}(M) \subseteq \mathbb{R}^m$ of a matrix
$M \in \mathbb{R}^{m \times n}$, realized as `LinearMap.range M.mulVecLin` (the linear span of the
columns `M.col`). -/
def colSpace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range M.mulVecLin

/-- Row space $\mathrm{row}(M) \subseteq \mathbb{R}^n$ of a matrix
$M \in \mathbb{R}^{m \times n}$, realized as `LinearMap.range M.vecMulLinear` (the linear span of
the rows `M.row`). -/
def rowSpace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range M.vecMulLinear

lemma colSpace_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colSpace M = LinearMap.range M.mulVecLin := by rfl

lemma rowSpace_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace M = LinearMap.range M.vecMulLinear := by rfl

/-- `rowSpace M` coincides with the column space of the transpose `Mᵀ`. -/
theorem rowSpace_eq_colSpace_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace M = colSpace Mᵀ := by
  rw [rowSpace_def, colSpace_def, ← Matrix.vecMulLinear_transpose, Matrix.transpose_transpose]

@[simp, grind =]
lemma mem_colSpace_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    y ∈ colSpace M ↔ ∃ x : Fin n → ℝ, M *ᵥ x = y := by rfl

@[simp, grind =]
lemma mem_rowSpace_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ rowSpace M ↔ ∃ y : Fin m → ℝ, y ᵥ* M = x := by rfl

private theorem rank_eq_cols_iff_injective {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank = n ↔ Function.Injective M.mulVecLin := by
  have h := Matrix.rank_eq_card_iff_mulVec_injective M
  rw [Fintype.card_fin] at h
  exact h

private theorem rank_eq_rows_iff_surjective {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank = m ↔ Function.Surjective M.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq ?_, fun h ↦ ?_⟩
  · simpa [Matrix.rank, Module.finrank_fin_fun] using h
  · rw [Matrix.rank, h, finrank_top, Module.finrank_fin_fun]

private theorem colSpace_mul_le {m k n : ℕ}
    (L : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ) :
    colSpace (L * R) ≤ colSpace L := by
  rintro y ⟨x, rfl⟩
  refine ⟨R *ᵥ x, ?_⟩
  simp [Matrix.mulVec_mulVec]

private theorem colSpace_mul_eq_of_surjective {m k n : ℕ}
    (L : Matrix (Fin m) (Fin k) ℝ) {R : Matrix (Fin k) (Fin n) ℝ}
    (hR : Function.Surjective R.mulVecLin) :
    colSpace (L * R) = colSpace L := by
  refine le_antisymm (colSpace_mul_le L R) ?_
  rintro y ⟨u, rfl⟩
  obtain ⟨x, rfl⟩ := hR u
  refine ⟨x, ?_⟩
  simp [Matrix.mulVec_mulVec]

private theorem surjective_mulVecLin_of_isUnit {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : IsUnit C) : Function.Surjective C.mulVecLin := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  intro y
  exact ⟨C⁻¹ *ᵥ y, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCdet,
      Matrix.one_mulVec]⟩

/-- Every operator produced by fixed-coordinate recovery remains in the compression-selected
coordinate class `coordinateClass W₂ W₁`. -/
theorem fixedCoordinateOp_mem_coordinateClass {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateOp W₂ W₁ A B ∈ coordinateClass W₂ W₁ :=
  ⟨fixedCoordinateMiddle A B, rfl⟩

/-- Every matrix in `coordinateClass W₂ W₁` has column space contained in `colSpace W₂`. -/
theorem colSpace_le_of_mem_coordinateClass {dOut k dIn : ℕ}
    {W₂ : Matrix (Fin dOut) (Fin k) ℝ} {W₁ : Matrix (Fin k) (Fin dIn) ℝ}
    {W : Matrix (Fin dOut) (Fin dIn) ℝ} (hW : W ∈ coordinateClass W₂ W₁) :
    colSpace W ≤ colSpace W₂ := by
  rcases hW with ⟨C, rfl⟩
  exact (colSpace_mul_le (W₂ * C) W₁).trans (colSpace_mul_le W₂ C)

/-- Every matrix in `coordinateClass W₂ W₁` has row space contained in `rowSpace W₁`. -/
theorem rowSpace_le_of_mem_coordinateClass {dOut k dIn : ℕ}
    {W₂ : Matrix (Fin dOut) (Fin k) ℝ} {W₁ : Matrix (Fin k) (Fin dIn) ℝ}
    {W : Matrix (Fin dOut) (Fin dIn) ℝ} (hW : W ∈ coordinateClass W₂ W₁) :
    rowSpace W ≤ rowSpace W₁ := by
  rcases hW with ⟨C, rfl⟩
  rw [rowSpace_eq_colSpace_transpose, rowSpace_eq_colSpace_transpose, Matrix.transpose_mul]
  exact colSpace_mul_le W₁ᵀ (W₂ * C)ᵀ

/-- Unconditional column-space inclusion $\mathrm{col}(\widetilde{W}) \subseteq \mathrm{col}(W_2)$
for fixed-coordinate recovery. -/
theorem colSpace_fixedCoordinateOp_le {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    colSpace (fixedCoordinateOp W₂ W₁ A B) ≤ colSpace W₂ :=
  colSpace_le_of_mem_coordinateClass (fixedCoordinateOp_mem_coordinateClass W₂ W₁ A B)

/-- Unconditional row-space inclusion $\mathrm{row}(\widetilde{W}) \subseteq \mathrm{row}(W_1)$
for fixed-coordinate recovery. -/
theorem rowSpace_fixedCoordinateOp_le {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    rowSpace (fixedCoordinateOp W₂ W₁ A B) ≤ rowSpace W₁ :=
  rowSpace_le_of_mem_coordinateClass (fixedCoordinateOp_mem_coordinateClass W₂ W₁ A B)

/-- Column-space equality $\mathrm{col}(\widetilde{W}) = \mathrm{col}(W_2)$ when the internal
middle map $C = I_k + A B$ is nonsingular and $W_1$ has full row rank. -/
theorem colSpace_fixedCoordinateOp_eq {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (hC : IsUnit (fixedCoordinateMiddle A B)) (hW₁ : W₁.rank = k) :
    colSpace (fixedCoordinateOp W₂ W₁ A B) = colSpace W₂ := by
  rw [fixedCoordinateOp_def, Matrix.mul_assoc]
  refine colSpace_mul_eq_of_surjective W₂ ?_
  have hCsurj := surjective_mulVecLin_of_isUnit hC
  have hW₁surj : Function.Surjective W₁.mulVecLin :=
    (rank_eq_rows_iff_surjective W₁).mp hW₁
  simpa [Matrix.mulVecLin_mul] using hCsurj.comp hW₁surj

/-- Row-space equality $\mathrm{row}(\widetilde{W}) = \mathrm{row}(W_1)$ when the internal middle
map $C = I_k + A B$ is nonsingular and $W_2$ has full column rank. -/
theorem rowSpace_fixedCoordinateOp_eq {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (hC : IsUnit (fixedCoordinateMiddle A B)) (hW₂ : W₂.rank = k) :
    rowSpace (fixedCoordinateOp W₂ W₁ A B) = rowSpace W₁ := by
  rw [rowSpace_eq_colSpace_transpose, rowSpace_eq_colSpace_transpose, fixedCoordinateOp_def,
    Matrix.transpose_mul, Matrix.transpose_mul]
  refine colSpace_mul_eq_of_surjective W₁ᵀ ?_
  have hCtdet : IsUnit (fixedCoordinateMiddle A B)ᵀ.det := by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hCtsurj : Function.Surjective (fixedCoordinateMiddle A B)ᵀ.mulVecLin :=
    surjective_mulVecLin_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hCtdet)
  have hW₂t_rank : W₂ᵀ.rank = k := by simpa [Matrix.rank_transpose] using hW₂
  have hW₂tsurj : Function.Surjective W₂ᵀ.mulVecLin :=
    (rank_eq_rows_iff_surjective W₂ᵀ).mp hW₂t_rank
  simpa [Matrix.mulVecLin_mul] using hCtsurj.comp hW₂tsurj

/-- Exact rank preservation $\mathrm{rank}(\widetilde{W}) = k$ when $C = I_k + A B$ is
nonsingular and $W_2, W_1$ have full column and row rank. -/
theorem rank_fixedCoordinateOp_eq {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (hC : IsUnit (fixedCoordinateMiddle A B)) (hW₂ : W₂.rank = k) (hW₁ : W₁.rank = k) :
    (fixedCoordinateOp W₂ W₁ A B).rank = k := by
  have hcol := colSpace_fixedCoordinateOp_eq W₂ W₁ A B hC hW₁
  rw [Matrix.rank, ← colSpace_def, hcol]
  exact hW₂

/-- **Coordinate Preservation**: Any operator $\widetilde{W} = W_2 (I_k + A B) W_1$ produced by
fixed-coordinate recovery satisfies $\widetilde{W} \in \mathcal{F}$,
$\mathrm{col}(\widetilde{W}) \subseteq \mathrm{col}(W_2)$, and
$\mathrm{row}(\widetilde{W}) \subseteq \mathrm{row}(W_1)$; if $I_k + A B$ is nonsingular and
$W_2, W_1$ have full column and row rank, respectively, both containments hold with equality. -/
theorem coordinate_preservation {dOut k r dIn : ℕ}
    (W₂ : Matrix (Fin dOut) (Fin k) ℝ) (W₁ : Matrix (Fin k) (Fin dIn) ℝ)
    (A : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    fixedCoordinateOp W₂ W₁ A B ∈ coordinateClass W₂ W₁ ∧
    colSpace (fixedCoordinateOp W₂ W₁ A B) ≤ colSpace W₂ ∧
    rowSpace (fixedCoordinateOp W₂ W₁ A B) ≤ rowSpace W₁ ∧
    (IsUnit (fixedCoordinateMiddle A B) → W₂.rank = k → W₁.rank = k →
      colSpace (fixedCoordinateOp W₂ W₁ A B) = colSpace W₂ ∧
      rowSpace (fixedCoordinateOp W₂ W₁ A B) = rowSpace W₁) :=
  ⟨fixedCoordinateOp_mem_coordinateClass W₂ W₁ A B,
    colSpace_fixedCoordinateOp_le W₂ W₁ A B,
    rowSpace_fixedCoordinateOp_le W₂ W₁ A B,
    fun hC hW₂ hW₁ ↦
      ⟨colSpace_fixedCoordinateOp_eq W₂ W₁ A B hC hW₁,
        rowSpace_fixedCoordinateOp_eq W₂ W₁ A B hC hW₂⟩⟩

/-- Non-degenerate rectangular witness ($d_{\mathrm{out}} = 3, k = 2, d_{\mathrm{in}} = 4, r = 1$)
showing that the hypotheses of `coordinate_preservation` hold jointly with a nontrivial rank-1
middle update $A B \ne 0$. -/
theorem exists_rectangular_coordinate_preservation_witness :
    ∃ (W₂ : Matrix (Fin 3) (Fin 2) ℝ) (W₁ : Matrix (Fin 2) (Fin 4) ℝ)
      (A : Matrix (Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      A * B ≠ 0 ∧
      IsUnit (fixedCoordinateMiddle A B) ∧
      W₂.rank = 2 ∧ W₁.rank = 2 ∧
      colSpace (fixedCoordinateOp W₂ W₁ A B) = colSpace W₂ ∧
      rowSpace (fixedCoordinateOp W₂ W₁ A B) = rowSpace W₁ := by
  let W₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let W₁ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hAB : A * B ≠ 0 := by
    intro h
    have h00 : (A * B) 0 0 = 0 := by rw [h]; rfl
    simp [A, B, Matrix.mul_apply] at h00
  have hC : IsUnit (fixedCoordinateMiddle A B) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num [fixedCoordinateMiddle, A, B, Matrix.mul_apply]
  have hW₂_inj : Function.Injective W₂.mulVecLin := by
    intro x y hxy
    ext j
    fin_cases j
    · have h0 := congr_fun hxy 0
      simpa [W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congr_fun hxy 1
      simpa [W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hW₁_surj : Function.Surjective W₁.mulVecLin := by
    intro y
    refine ⟨fun j ↦ if hj : j.val < 2 then y ⟨j.val, hj⟩ else 0, ?_⟩
    ext i
    fin_cases i <;> simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hW₂ : W₂.rank = 2 := (rank_eq_cols_iff_injective W₂).mpr hW₂_inj
  have hW₁ : W₁.rank = 2 := (rank_eq_rows_iff_surjective W₁).mpr hW₁_surj
  exact ⟨W₂, W₁, A, B, hAB, hC, hW₂, hW₁,
    colSpace_fixedCoordinateOp_eq W₂ W₁ A B hC hW₁,
    rowSpace_fixedCoordinateOp_eq W₂ W₁ A B hC hW₂⟩

/-- Sharpness of the nonsingularity hypothesis in `coordinate_preservation`: when $I_k + A B$ is
singular, $\mathrm{col}(\widetilde{W})$ can be strictly smaller than $\mathrm{col}(W_2)$ even when
$W_2$ and $W_1$ have full column and row rank. -/
theorem exists_singular_middle_strict_colSpace_lt :
    ∃ (W₂ : Matrix (Fin 3) (Fin 2) ℝ) (W₁ : Matrix (Fin 2) (Fin 4) ℝ)
      (A : Matrix (Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      W₂.rank = 2 ∧ W₁.rank = 2 ∧
      colSpace (fixedCoordinateOp W₂ W₁ A B) < colSpace W₂ := by
  let W₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let W₁ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hW₂_inj : Function.Injective W₂.mulVecLin := by
    intro x y hxy
    ext j
    fin_cases j
    · have h0 := congr_fun hxy 0
      simpa [W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congr_fun hxy 1
      simpa [W₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hW₁_surj : Function.Surjective W₁.mulVecLin := by
    intro y
    refine ⟨fun j ↦ if hj : j.val < 2 then y ⟨j.val, hj⟩ else 0, ?_⟩
    ext i
    fin_cases i <;> simp [W₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨W₂, W₁, A, B, (rank_eq_cols_iff_injective W₂).mpr hW₂_inj,
    (rank_eq_rows_iff_surjective W₁).mpr hW₁_surj,
    lt_of_le_of_ne (colSpace_fixedCoordinateOp_le W₂ W₁ A B) ?_⟩
  intro heq
  let e₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have he₀_in : e₀ ∈ colSpace W₂ := by
    refine ⟨fun j ↦ if j = 0 then 1 else 0, ?_⟩
    ext i
    fin_cases i <;> simp [W₂, e₀, Matrix.mulVec, dotProduct]
  rw [← heq, mem_colSpace_iff] at he₀_in
  obtain ⟨x, hx⟩ := he₀_in
  have hx0 := congr_fun hx 0
  simp [fixedCoordinateOp, fixedCoordinateMiddle, W₂, W₁, A, B, e₀, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx0

end SubspacePreservation

end Papers.arxiv_2610_05504
