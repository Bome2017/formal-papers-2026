module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susana Lopez-Moreno, June-Ho Lee, Taehyeong
   Kim, "Tensor CUR Decomposition under the Linear-Map-Based Tensor-Tensor Multiplication",
   arXiv:2602.09539 (v1), https://arxiv.org/abs/2602.09539v1, DOI:
   https://doi.org/10.1109/LSP.2026.3711540. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear-Map-Based Tensor-Tensor Multiplication, Multirank, and Tensor Norms

This module formalizes the third-order tensor operations, $*_M$-product, multirank, and tensor
spectral and Frobenius norms from *Tensor CUR Decomposition under the Linear-Map-Based
Tensor-Tensor Multiplication* (`arXiv:2602.09539v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2602_09539.Tensor3`, `Papers.arxiv_2602_09539.tensor3EquivModeArray`,
  `Papers.arxiv_2602_09539.tensor3LinearEquivModeArray`,
  `Papers.arxiv_2602_09539.modeThreeProd_eq_modeProd`: third-order tensor carrier via frontal
  slices and equivalence with `Matrix.modeProd (2 : Fin 3) M`.
- `Papers.arxiv_2602_09539.lateralSlices`, `Papers.arxiv_2602_09539.horizontalSlices`,
  `Papers.arxiv_2602_09539.subTensor`, `Papers.arxiv_2602_09539.lateralSlicesFinset`,
  `Papers.arxiv_2602_09539.horizontalSlicesFinset`, `Papers.arxiv_2602_09539.subTensorFinset`:
  spatial slice and subtensor extraction.
- `Papers.arxiv_2602_09539.facewiseProd`, `Papers.arxiv_2602_09539.modeThreeProd`: facewise
  product $\triangle$ and mode-3 product $\times_3$.
- `Papers.arxiv_2602_09539.starMProd`, `Papers.arxiv_2602_09539.starMProd_eq_inv_of_isUnit`,
  `Papers.arxiv_2602_09539.starMProd_eq_surjective_pinv`,
  `Papers.arxiv_2602_09539.starMProd_eq_injective_pinv`,
  `Papers.arxiv_2602_09539.starMProd_assoc_of_mul_pinv`,
  `Papers.arxiv_2602_09539.exists_starMProd_not_assoc_of_injective`: $*_M$-product across the
  invertible, surjective, and injective regimes, associativity when $M M^+ = I$, and a concrete
  $3 \times 2$ injective non-associativity witness.
- `Papers.arxiv_2602_09539.multiRank`, `Papers.arxiv_2602_09539.tensorSpectralNorm`,
  `Papers.arxiv_2602_09539.tensorFrobeniusNormSq`,
  `Papers.arxiv_2602_09539.tensorFrobeniusNorm`: multirank $\mathrm{rank}_m(\mathcal{A})$,
  $*_M$-spectral norm $\|\mathcal{A}\|_{2,*_M}$, and Frobenius norm $\|\mathcal{A}\|_F$.

## Source correspondence

- Section 2 (`Preliminaries`), Subsection 2.1 (`Notation`): `Tensor3`, `lateralSlices`,
  `horizontalSlices`, `subTensor`, `lateralSlicesFinset`, `horizontalSlicesFinset`,
  `subTensorFinset`, `facewiseProd`, `modeThreeProd`.
- Section 2, Subsection 2.2, Definitions 2.1–2.3: `starMProd`, `starMProd_eq_inv_of_isUnit`,
  `starMProd_eq_surjective_pinv`, `starMProd_eq_injective_pinv`, `multiRank`,
  `tensorSpectralNorm`.
- Section 3 (`Table 1`): `modeThreeProd_modeThreeProd_pinv`,
  `modeThreeProd_starMProd_of_mul_pinv`, `starMProd_assoc_of_mul_pinv`,
  `exists_starMProd_not_assoc_of_injective`.
- Section 4 (`Numerical Experiments`, problem formulation): `tensorFrobeniusNormSq`,
  `tensorFrobeniusNorm`, `tensorFrobeniusNorm_modeThreeProd_of_conjTranspose_mul_self`,
  `tensorSpectralNorm_le_tensorFrobeniusNorm_modeThreeProd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_09539

open scoped Matrix

/-! ### 1. Third-Order Tensor Carrier and Multi-Index Array Equivalence -/

section Carrier

/-- A third-order tensor of size `m × n × p` over `R`, represented by its `p` frontal slices
`𝒜 r : Matrix m n R`. -/
abbrev Tensor3 (m n p : Type*) (R : Type*) := p → Matrix m n R

/-- Dependent multi-index `(i, j, r)` in `(d : Fin 3) → Fin (![m, n, p] d)`. -/
def tensor3Idx {m n p : ℕ} (i : Fin m) (j : Fin n) (r : Fin p) :
    (d : Fin 3) → Fin (![m, n, p] d) :=
  Fin.cons (α := fun d : Fin 3 ↦ Fin (![m, n, p] d)) i
    (Fin.cons (α := fun d : Fin 2 ↦ Fin (![n, p] d)) j
      (Fin.cons (α := fun d : Fin 1 ↦ Fin (![p] d)) r finZeroElim))

@[simp, grind =] theorem tensor3Idx_zero {m n p : ℕ} (i : Fin m) (j : Fin n) (r : Fin p) :
    tensor3Idx i j r 0 = i := rfl
@[simp, grind =] theorem tensor3Idx_one {m n p : ℕ} (i : Fin m) (j : Fin n) (r : Fin p) :
    tensor3Idx i j r 1 = j := rfl
@[simp, grind =] theorem tensor3Idx_two {m n p : ℕ} (i : Fin m) (j : Fin n) (r : Fin p) :
    tensor3Idx i j r 2 = r := rfl

theorem tensor3Idx_eta {m n p : ℕ} (idx : (d : Fin 3) → Fin (![m, n, p] d)) :
    tensor3Idx (idx 0) (idx 1) (idx 2) = idx := by funext d; fin_cases d <;> rfl

/-- Canonical equivalence between `Tensor3 (Fin m) (Fin n) (Fin p) R` and three-mode arrays
`((d : Fin 3) → Fin (![m, n, p] d)) → R`. -/
def tensor3EquivModeArray {m n p : ℕ} {R : Type*} :
    Tensor3 (Fin m) (Fin n) (Fin p) R ≃ (((d : Fin 3) → Fin (![m, n, p] d)) → R) where
  toFun 𝒜 idx := 𝒜 (idx 2) (idx 0) (idx 1)
  invFun G r i j := G (tensor3Idx i j r)
  left_inv 𝒜 := by ext r i j; rfl
  right_inv G := by ext idx; exact congrArg G (tensor3Idx_eta idx)

@[simp, grind =] theorem tensor3EquivModeArray_apply {m n p : ℕ} {R : Type*}
    (𝒜 : Tensor3 (Fin m) (Fin n) (Fin p) R) (idx : (d : Fin 3) → Fin (![m, n, p] d)) :
    tensor3EquivModeArray 𝒜 idx = 𝒜 (idx 2) (idx 0) (idx 1) := rfl
@[simp, grind =] theorem tensor3EquivModeArray_symm_apply {m n p : ℕ} {R : Type*}
    (G : ((d : Fin 3) → Fin (![m, n, p] d)) → R) (r : Fin p) (i : Fin m) (j : Fin n) :
    tensor3EquivModeArray.symm G r i j = G (tensor3Idx i j r) := rfl

/-- Canonical `R`-linear equivalence between `Tensor3 (Fin m) (Fin n) (Fin p) R` and three-mode
coordinate arrays `((d : Fin 3) → Fin (![m, n, p] d)) → R`. -/
def tensor3LinearEquivModeArray {m n p : ℕ} (R : Type*) [Semiring R] :
    Tensor3 (Fin m) (Fin n) (Fin p) R ≃ₗ[R] (((d : Fin 3) → Fin (![m, n, p] d)) → R) :=
  { tensor3EquivModeArray with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem tensor3LinearEquivModeArray_apply {m n p : ℕ} {R : Type*} [Semiring R]
    (𝒜 : Tensor3 (Fin m) (Fin n) (Fin p) R) (idx : (d : Fin 3) → Fin (![m, n, p] d)) :
    tensor3LinearEquivModeArray R 𝒜 idx = 𝒜 (idx 2) (idx 0) (idx 1) := rfl
@[simp, grind =] theorem tensor3LinearEquivModeArray_symm_apply {m n p : ℕ} {R : Type*} [Semiring R]
    (G : ((d : Fin 3) → Fin (![m, n, p] d)) → R) (r : Fin p) (i : Fin m) (j : Fin n) :
    (tensor3LinearEquivModeArray R).symm G r i j = G (tensor3Idx i j r) := rfl

end Carrier

/-! ### 2. Spatial Slice Extraction -/

section Slicing

variable {m n p ι κ R : Type*}

/-- Lateral slice extraction `𝒜(:, J, :)` selecting columns indexed by `J : κ → n`. -/
def lateralSlices (𝒜 : Tensor3 m n p R) (J : κ → n) : Tensor3 m κ p R :=
  fun r ↦ (𝒜 r).submatrix id J
theorem lateralSlices_def (𝒜 : Tensor3 m n p R) (J : κ → n) :
    lateralSlices 𝒜 J = fun r ↦ (𝒜 r).submatrix id J := rfl
theorem lateralSlices_slice (𝒜 : Tensor3 m n p R) (J : κ → n) (r : p) :
    lateralSlices 𝒜 J r = (𝒜 r).submatrix id J := rfl
@[simp, grind =] theorem lateralSlices_apply (𝒜 : Tensor3 m n p R) (J : κ → n)
    (r : p) (i : m) (j : κ) : lateralSlices 𝒜 J r i j = 𝒜 r i (J j) := rfl

/-- Horizontal slice extraction `𝒜(I, :, :)` selecting rows indexed by `I : ι → m`. -/
def horizontalSlices (𝒜 : Tensor3 m n p R) (I : ι → m) : Tensor3 ι n p R :=
  fun r ↦ (𝒜 r).submatrix I id
theorem horizontalSlices_def (𝒜 : Tensor3 m n p R) (I : ι → m) :
    horizontalSlices 𝒜 I = fun r ↦ (𝒜 r).submatrix I id := rfl
theorem horizontalSlices_slice (𝒜 : Tensor3 m n p R) (I : ι → m) (r : p) :
    horizontalSlices 𝒜 I r = (𝒜 r).submatrix I id := rfl
@[simp, grind =] theorem horizontalSlices_apply (𝒜 : Tensor3 m n p R) (I : ι → m)
    (r : p) (i : ι) (j : n) : horizontalSlices 𝒜 I r i j = 𝒜 r (I i) j := rfl

/-- Subtensor extraction `𝒜(I, J, :)` selecting rows `I : ι → m` and columns `J : κ → n`. -/
def subTensor (𝒜 : Tensor3 m n p R) (I : ι → m) (J : κ → n) : Tensor3 ι κ p R :=
  fun r ↦ (𝒜 r).submatrix I J
theorem subTensor_def (𝒜 : Tensor3 m n p R) (I : ι → m) (J : κ → n) :
    subTensor 𝒜 I J = fun r ↦ (𝒜 r).submatrix I J := rfl
theorem subTensor_slice (𝒜 : Tensor3 m n p R) (I : ι → m) (J : κ → n) (r : p) :
    subTensor 𝒜 I J r = (𝒜 r).submatrix I J := rfl
@[simp, grind =] theorem subTensor_apply (𝒜 : Tensor3 m n p R) (I : ι → m) (J : κ → n)
    (r : p) (i : ι) (j : κ) : subTensor 𝒜 I J r i j = 𝒜 r (I i) (J j) := rfl

/-- `Finset`-indexed lateral slice extraction via `Subtype.val`. -/
def lateralSlicesFinset (𝒜 : Tensor3 m n p R) (J : Finset n) : Tensor3 m J p R :=
  lateralSlices 𝒜 Subtype.val
/-- `Finset`-indexed horizontal slice extraction via `Subtype.val`. -/
def horizontalSlicesFinset (𝒜 : Tensor3 m n p R) (I : Finset m) : Tensor3 I n p R :=
  horizontalSlices 𝒜 Subtype.val
/-- `Finset`-indexed subtensor extraction via `Subtype.val`. -/
def subTensorFinset (𝒜 : Tensor3 m n p R) (I : Finset m) (J : Finset n) : Tensor3 I J p R :=
  subTensor 𝒜 Subtype.val Subtype.val

theorem lateralSlicesFinset_def (𝒜 : Tensor3 m n p R) (J : Finset n) :
    lateralSlicesFinset 𝒜 J = lateralSlices 𝒜 Subtype.val := rfl
@[simp, grind =] theorem lateralSlicesFinset_apply (𝒜 : Tensor3 m n p R) (J : Finset n)
    (r : p) (i : m) (j : J) : lateralSlicesFinset 𝒜 J r i j = 𝒜 r i j.1 := rfl
theorem horizontalSlicesFinset_def (𝒜 : Tensor3 m n p R) (I : Finset m) :
    horizontalSlicesFinset 𝒜 I = horizontalSlices 𝒜 Subtype.val := rfl
@[simp, grind =] theorem horizontalSlicesFinset_apply (𝒜 : Tensor3 m n p R) (I : Finset m)
    (r : p) (i : I) (j : n) : horizontalSlicesFinset 𝒜 I r i j = 𝒜 r i.1 j := rfl
theorem subTensorFinset_def (𝒜 : Tensor3 m n p R) (I : Finset m) (J : Finset n) :
    subTensorFinset 𝒜 I J = subTensor 𝒜 Subtype.val Subtype.val := rfl
@[simp, grind =] theorem subTensorFinset_apply (𝒜 : Tensor3 m n p R) (I : Finset m)
    (J : Finset n) (r : p) (i : I) (j : J) : subTensorFinset 𝒜 I J r i j = 𝒜 r i.1 j.1 := rfl

@[simp, grind =] theorem lateralSlices_zero [Zero R] (J : κ → n) :
    lateralSlices (0 : Tensor3 m n p R) J = 0 := rfl
@[simp, grind =] theorem horizontalSlices_zero [Zero R] (I : ι → m) :
    horizontalSlices (0 : Tensor3 m n p R) I = 0 := rfl
@[simp, grind =] theorem subTensor_zero [Zero R] (I : ι → m) (J : κ → n) :
    subTensor (0 : Tensor3 m n p R) I J = 0 := rfl

theorem lateralSlices_add [Add R] (𝒜 ℬ : Tensor3 m n p R) (J : κ → n) :
    lateralSlices (𝒜 + ℬ) J = lateralSlices 𝒜 J + lateralSlices ℬ J := rfl
theorem horizontalSlices_add [Add R] (𝒜 ℬ : Tensor3 m n p R) (I : ι → m) :
    horizontalSlices (𝒜 + ℬ) I = horizontalSlices 𝒜 I + horizontalSlices ℬ I := rfl
theorem subTensor_add [Add R] (𝒜 ℬ : Tensor3 m n p R) (I : ι → m) (J : κ → n) :
    subTensor (𝒜 + ℬ) I J = subTensor 𝒜 I J + subTensor ℬ I J := rfl

theorem lateralSlices_smul {α : Type*} [SMul α R] (c : α) (𝒜 : Tensor3 m n p R) (J : κ → n) :
    lateralSlices (c • 𝒜) J = c • lateralSlices 𝒜 J := rfl
theorem horizontalSlices_smul {α : Type*} [SMul α R] (c : α) (𝒜 : Tensor3 m n p R) (I : ι → m) :
    horizontalSlices (c • 𝒜) I = c • horizontalSlices 𝒜 I := rfl
theorem subTensor_smul {α : Type*} [SMul α R] (c : α) (𝒜 : Tensor3 m n p R)
    (I : ι → m) (J : κ → n) : subTensor (c • 𝒜) I J = c • subTensor 𝒜 I J := rfl

@[simp, grind =] theorem lateralSlices_id (𝒜 : Tensor3 m n p R) : lateralSlices 𝒜 id = 𝒜 := rfl
@[simp, grind =] theorem horizontalSlices_id (𝒜 : Tensor3 m n p R) :
    horizontalSlices 𝒜 id = 𝒜 := rfl
@[simp, grind =] theorem subTensor_id_id (𝒜 : Tensor3 m n p R) : subTensor 𝒜 id id = 𝒜 := rfl
@[simp, grind =] theorem subTensor_id_left (𝒜 : Tensor3 m n p R) (J : κ → n) :
    subTensor 𝒜 id J = lateralSlices 𝒜 J := rfl
@[simp, grind =] theorem subTensor_id_right (𝒜 : Tensor3 m n p R) (I : ι → m) :
    subTensor 𝒜 I id = horizontalSlices 𝒜 I := rfl
theorem subTensor_eq_horizontalSlices_lateralSlices (𝒜 : Tensor3 m n p R)
    (I : ι → m) (J : κ → n) : subTensor 𝒜 I J = horizontalSlices (lateralSlices 𝒜 J) I := rfl
theorem subTensor_eq_lateralSlices_horizontalSlices (𝒜 : Tensor3 m n p R)
    (I : ι → m) (J : κ → n) : subTensor 𝒜 I J = lateralSlices (horizontalSlices 𝒜 I) J := rfl
theorem lateralSlices_lateralSlices {κ₁ κ₂ : Type*} (𝒜 : Tensor3 m n p R)
    (J₁ : κ₁ → n) (J₂ : κ₂ → κ₁) :
    lateralSlices (lateralSlices 𝒜 J₁) J₂ = lateralSlices 𝒜 (J₁ ∘ J₂) := rfl
theorem horizontalSlices_horizontalSlices {ι₁ ι₂ : Type*} (𝒜 : Tensor3 m n p R)
    (I₁ : ι₁ → m) (I₂ : ι₂ → ι₁) :
    horizontalSlices (horizontalSlices 𝒜 I₁) I₂ = horizontalSlices 𝒜 (I₁ ∘ I₂) := rfl
theorem subTensor_subTensor {ι₁ ι₂ κ₁ κ₂ : Type*} (𝒜 : Tensor3 m n p R)
    (I₁ : ι₁ → m) (J₁ : κ₁ → n) (I₂ : ι₂ → ι₁) (J₂ : κ₂ → κ₁) :
    subTensor (subTensor 𝒜 I₁ J₁) I₂ J₂ = subTensor 𝒜 (I₁ ∘ I₂) (J₁ ∘ J₂) := rfl
theorem subTensorFinset_eq_horizontalSlicesFinset_lateralSlicesFinset (𝒜 : Tensor3 m n p R)
    (I : Finset m) (J : Finset n) :
    subTensorFinset 𝒜 I J = horizontalSlicesFinset (lateralSlicesFinset 𝒜 J) I := rfl
theorem subTensorFinset_eq_lateralSlicesFinset_horizontalSlicesFinset (𝒜 : Tensor3 m n p R)
    (I : Finset m) (J : Finset n) :
    subTensorFinset 𝒜 I J = lateralSlicesFinset (horizontalSlicesFinset 𝒜 I) J := rfl

end Slicing

/-! ### 3. Facewise Product `△` and Mode-3 Product `×₃` -/

section FacewiseAndModeThree

/-- Facewise matrix product `𝒜 △ ℬ`, multiplying corresponding frontal slices `(𝒜 r) * (ℬ r)`. -/
def facewiseProd {m n s p R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) : Tensor3 m s p R := fun r ↦ 𝒜 r * ℬ r

theorem facewiseProd_def {m n s p R : Type*} [Fintype n] [Mul R] [AddCommMonoid R]
    (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) : facewiseProd 𝒜 ℬ = fun r ↦ 𝒜 r * ℬ r := rfl
@[simp, grind =] theorem facewiseProd_apply {m n s p R : Type*} [Fintype n] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) (r : p) :
    facewiseProd 𝒜 ℬ r = 𝒜 r * ℬ r := rfl
@[simp, grind =] theorem facewiseProd_zero_left {m n s p R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] (ℬ : Tensor3 n s p R) :
    facewiseProd (0 : Tensor3 m n p R) ℬ = 0 := by ext r; simp
@[simp, grind =] theorem facewiseProd_zero_right {m n s p R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] (𝒜 : Tensor3 m n p R) :
    facewiseProd 𝒜 (0 : Tensor3 n s p R) = 0 := by ext r; simp

theorem facewiseProd_add_left {m n s p R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (𝒜₁ 𝒜₂ : Tensor3 m n p R) (ℬ : Tensor3 n s p R) :
    facewiseProd (𝒜₁ + 𝒜₂) ℬ = facewiseProd 𝒜₁ ℬ + facewiseProd 𝒜₂ ℬ := by
  ext r; simp [Matrix.add_mul]
theorem facewiseProd_add_right {m n s p R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor3 m n p R) (ℬ₁ ℬ₂ : Tensor3 n s p R) :
    facewiseProd 𝒜 (ℬ₁ + ℬ₂) = facewiseProd 𝒜 ℬ₁ + facewiseProd 𝒜 ℬ₂ := by
  ext r; simp [Matrix.mul_add]
theorem facewiseProd_sub_left {m n s p R : Type*} [Fintype n] [NonUnitalNonAssocRing R]
    (𝒜₁ 𝒜₂ : Tensor3 m n p R) (ℬ : Tensor3 n s p R) :
    facewiseProd (𝒜₁ - 𝒜₂) ℬ = facewiseProd 𝒜₁ ℬ - facewiseProd 𝒜₂ ℬ := by
  ext r; simp [Matrix.sub_mul]
theorem facewiseProd_sub_right {m n s p R : Type*} [Fintype n] [NonUnitalNonAssocRing R]
    (𝒜 : Tensor3 m n p R) (ℬ₁ ℬ₂ : Tensor3 n s p R) :
    facewiseProd 𝒜 (ℬ₁ - ℬ₂) = facewiseProd 𝒜 ℬ₁ - facewiseProd 𝒜 ℬ₂ := by
  ext r; simp [Matrix.mul_sub]
theorem facewiseProd_smul_left {m n s p α R : Type*} [Fintype n] [Monoid α]
    [NonUnitalNonAssocSemiring R] [DistribMulAction α R] [IsScalarTower α R R]
    (c : α) (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) :
    facewiseProd (c • 𝒜) ℬ = c • facewiseProd 𝒜 ℬ := by ext r; simp [Matrix.smul_mul]
theorem facewiseProd_smul_right {m n s p α R : Type*} [Fintype n] [Monoid α]
    [NonUnitalNonAssocSemiring R] [DistribMulAction α R] [SMulCommClass α R R]
    (c : α) (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) :
    facewiseProd 𝒜 (c • ℬ) = c • facewiseProd 𝒜 ℬ := by ext r; simp [Matrix.mul_smul]
theorem facewiseProd_assoc {m n s t p R : Type*} [Fintype n] [Fintype s] [NonUnitalSemiring R]
    (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) (𝒞 : Tensor3 s t p R) :
    facewiseProd (facewiseProd 𝒜 ℬ) 𝒞 = facewiseProd 𝒜 (facewiseProd ℬ 𝒞) := by
  ext r; simp [Matrix.mul_assoc]
theorem horizontalSlices_facewiseProd {m n s p ι R : Type*} [Fintype n] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) (I : ι → m) :
    horizontalSlices (facewiseProd 𝒜 ℬ) I = facewiseProd (horizontalSlices 𝒜 I) ℬ := by
  ext r i j; simp [Matrix.mul_apply]
theorem lateralSlices_facewiseProd {m n s p κ R : Type*} [Fintype n] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (ℬ : Tensor3 n s p R) (J : κ → s) :
    lateralSlices (facewiseProd 𝒜 ℬ) J = facewiseProd 𝒜 (lateralSlices ℬ J) := by
  ext r i j; simp [Matrix.mul_apply]

/-- Mode-3 matrix-tensor product `𝒜 ×₃ M`, whose `k`-th frontal slice is `∑ l, M k l • 𝒜 l`. -/
def modeThreeProd {m n p q R : Type*} [Fintype p] [Mul R] [AddCommMonoid R]
    (𝒜 : Tensor3 m n p R) (M : Matrix q p R) : Tensor3 m n q R := fun k ↦ ∑ l : p, M k l • 𝒜 l

theorem modeThreeProd_def {m n p q R : Type*} [Fintype p] [Mul R] [AddCommMonoid R]
    (𝒜 : Tensor3 m n p R) (M : Matrix q p R) :
    modeThreeProd 𝒜 M = fun k ↦ ∑ l : p, M k l • 𝒜 l := rfl
@[simp, grind =] theorem modeThreeProd_apply {m n p q R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (M : Matrix q p R) (k : q) :
    modeThreeProd 𝒜 M k = ∑ l : p, M k l • 𝒜 l := rfl
theorem modeThreeProd_entry {m n p q R : Type*} [Fintype p] [Mul R] [AddCommMonoid R]
    (𝒜 : Tensor3 m n p R) (M : Matrix q p R) (k : q) (i : m) (j : n) :
    modeThreeProd 𝒜 M k i j = ∑ l : p, M k l * 𝒜 l i j := by simp [Matrix.sum_apply]
@[simp, grind =] theorem modeThreeProd_zero_left {m n p q R : Type*} [Fintype p]
    [NonUnitalNonAssocSemiring R] (M : Matrix q p R) :
    modeThreeProd (0 : Tensor3 m n p R) M = 0 := by ext k i j; simp [modeThreeProd_entry]
@[simp, grind =] theorem modeThreeProd_zero_right {m n p q R : Type*} [Fintype p]
    [NonUnitalNonAssocSemiring R] (𝒜 : Tensor3 m n p R) :
    modeThreeProd 𝒜 (0 : Matrix q p R) = 0 := by ext k i j; simp [modeThreeProd_entry]

/-- Contracting along the identity matrix leaves a third-order tensor unchanged (`𝒜 ×₃ 1 = 𝒜`). -/
@[simp, grind =] theorem modeThreeProd_one {m n p R : Type*} [Fintype p] [DecidableEq p]
    [Semiring R] (𝒜 : Tensor3 m n p R) : modeThreeProd 𝒜 (1 : Matrix p p R) = 𝒜 := by
  ext k i j; rw [modeThreeProd_entry, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem modeThreeProd_add_left {m n p q R : Type*} [Fintype p] [NonUnitalNonAssocSemiring R]
    (𝒜₁ 𝒜₂ : Tensor3 m n p R) (M : Matrix q p R) :
    modeThreeProd (𝒜₁ + 𝒜₂) M = modeThreeProd 𝒜₁ M + modeThreeProd 𝒜₂ M := by
  ext k i j
  simp only [modeThreeProd_entry, Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem modeThreeProd_add_right {m n p q R : Type*} [Fintype p] [NonUnitalNonAssocSemiring R]
    (𝒜 : Tensor3 m n p R) (M₁ M₂ : Matrix q p R) :
    modeThreeProd 𝒜 (M₁ + M₂) = modeThreeProd 𝒜 M₁ + modeThreeProd 𝒜 M₂ := by
  ext k i j
  simp only [modeThreeProd_entry, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
theorem modeThreeProd_neg_left {m n p q R : Type*} [Fintype p] [NonUnitalNonAssocRing R]
    (𝒜 : Tensor3 m n p R) (M : Matrix q p R) :
    modeThreeProd (-𝒜) M = -modeThreeProd 𝒜 M := by
  ext k i j
  simp only [modeThreeProd_entry, Pi.neg_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
theorem modeThreeProd_sub_left {m n p q R : Type*} [Fintype p] [NonUnitalNonAssocRing R]
    (𝒜₁ 𝒜₂ : Tensor3 m n p R) (M : Matrix q p R) :
    modeThreeProd (𝒜₁ - 𝒜₂) M = modeThreeProd 𝒜₁ M - modeThreeProd 𝒜₂ M := by
  ext k i j
  simp only [modeThreeProd_entry, Pi.sub_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem modeThreeProd_smul_left {m n p q R : Type*} [Fintype p] [CommSemiring R]
    (c : R) (𝒜 : Tensor3 m n p R) (M : Matrix q p R) :
    modeThreeProd (c • 𝒜) M = c • modeThreeProd 𝒜 M := by
  ext k i j
  simp only [modeThreeProd_entry, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring
theorem modeThreeProd_smul_right {m n p q R : Type*} [Fintype p] [Semiring R]
    (c : R) (𝒜 : Tensor3 m n p R) (M : Matrix q p R) :
    modeThreeProd 𝒜 (c • M) = c • modeThreeProd 𝒜 M := by
  ext k i j
  simp only [modeThreeProd_entry, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ mul_assoc c (M k l) (𝒜 l i j)

/-- Associativity of sequential mode-3 products: `(𝒜 ×₃ M₁) ×₃ M₂ = 𝒜 ×₃ (M₂ * M₁)`. -/
theorem modeThreeProd_modeThreeProd {m n p q₁ q₂ R : Type*} [Fintype p] [Fintype q₁] [Semiring R]
    (𝒜 : Tensor3 m n p R) (M₁ : Matrix q₁ p R) (M₂ : Matrix q₂ q₁ R) :
    modeThreeProd (modeThreeProd 𝒜 M₁) M₂ = modeThreeProd 𝒜 (M₂ * M₁) := by
  ext k i j
  simp only [modeThreeProd_entry, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ (mul_assoc _ _ _).symm

theorem modeThreeProd_lateralSlices {m n p q κ R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (J : κ → n) (M : Matrix q p R) :
    modeThreeProd (lateralSlices 𝒜 J) M = lateralSlices (modeThreeProd 𝒜 M) J := by
  ext k i j; simp [modeThreeProd_entry]
theorem modeThreeProd_horizontalSlices {m n p q ι R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (I : ι → m) (M : Matrix q p R) :
    modeThreeProd (horizontalSlices 𝒜 I) M = horizontalSlices (modeThreeProd 𝒜 M) I := by
  ext k i j; simp [modeThreeProd_entry]
theorem modeThreeProd_subTensor {m n p q ι κ R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (I : ι → m) (J : κ → n) (M : Matrix q p R) :
    modeThreeProd (subTensor 𝒜 I J) M = subTensor (modeThreeProd 𝒜 M) I J := by
  ext k i j; simp [modeThreeProd_entry]
theorem modeThreeProd_lateralSlicesFinset {m n p q R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (J : Finset n) (M : Matrix q p R) :
    modeThreeProd (lateralSlicesFinset 𝒜 J) M = lateralSlicesFinset (modeThreeProd 𝒜 M) J :=
  modeThreeProd_lateralSlices 𝒜 Subtype.val M
theorem modeThreeProd_horizontalSlicesFinset {m n p q R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (I : Finset m) (M : Matrix q p R) :
    modeThreeProd (horizontalSlicesFinset 𝒜 I) M =
      horizontalSlicesFinset (modeThreeProd 𝒜 M) I :=
  modeThreeProd_horizontalSlices 𝒜 Subtype.val M
theorem modeThreeProd_subTensorFinset {m n p q R : Type*} [Fintype p] [Mul R]
    [AddCommMonoid R] (𝒜 : Tensor3 m n p R) (I : Finset m) (J : Finset n) (M : Matrix q p R) :
    modeThreeProd (subTensorFinset 𝒜 I J) M = subTensorFinset (modeThreeProd 𝒜 M) I J :=
  modeThreeProd_subTensor 𝒜 Subtype.val Subtype.val M

/-- Updating the third mode dimension of `![m, n, p]` to `q` yields `![m, n, q]`. -/
theorem update_vecCons_two (m n p q : ℕ) :
    Function.update (![m, n, p]) (2 : Fin 3) q = ![m, n, q] := by funext d; fin_cases d <;> rfl

/-- Identification of `modeThreeProd 𝒜 M` with `Matrix.modeProd (2 : Fin 3) M` on multi-index
coordinate arrays via `tensor3EquivModeArray`. -/
theorem modeThreeProd_eq_modeProd {m n p q : ℕ} {R : Type*} [CommSemiring R]
    (𝒜 : Tensor3 (Fin m) (Fin n) (Fin p) R) (M : Matrix (Fin q) (Fin p) R) :
    tensor3EquivModeArray (modeThreeProd 𝒜 M) =
      Matrix.castDimTensor (update_vecCons_two m n p q)
        (Matrix.modeProd (2 : Fin 3) M (tensor3EquivModeArray 𝒜)) := by
  ext idx
  let M' : Matrix (Fin q) (Fin (![m, n, p] 2)) R := M
  let idx' : (d : Fin 3) → Fin (Function.update (![m, n, p]) (2 : Fin 3) q d) :=
    fun d ↦ Fin.cast (congr_fun (update_vecCons_two m n p q).symm d) (idx d)
  have h1 : tensor3EquivModeArray (modeThreeProd 𝒜 M) idx =
      ∑ j : Fin (![m, n, p] 2), M' (idx 2) j * 𝒜 j (idx 0) (idx 1) :=
    modeThreeProd_entry 𝒜 M (idx 2) (idx 0) (idx 1)
  have h2 : Matrix.castDimTensor (update_vecCons_two m n p q)
      (Matrix.modeProd (2 : Fin 3) M (tensor3EquivModeArray 𝒜)) idx =
      ∑ j : Fin (![m, n, p] 2),
        M' (Fin.cast (Function.update_self (2 : Fin 3) q ![m, n, p]) (idx' 2)) j *
          tensor3EquivModeArray 𝒜 (Matrix.updateModeIndex (2 : Fin 3) idx' j) :=
    (Matrix.castDimTensor_apply _ _ _).trans
      (Matrix.modeProd_apply (2 : Fin 3) M' (tensor3EquivModeArray 𝒜) idx')
  have hsum : (∑ j : Fin (![m, n, p] 2), M' (idx 2) j * 𝒜 j (idx 0) (idx 1)) =
      ∑ j : Fin (![m, n, p] 2),
        M' (Fin.cast (Function.update_self (2 : Fin 3) q ![m, n, p]) (idx' 2)) j *
          tensor3EquivModeArray 𝒜 (Matrix.updateModeIndex (2 : Fin 3) idx' j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : tensor3EquivModeArray 𝒜 (Matrix.updateModeIndex (2 : Fin 3) idx' j) =
        𝒜 j (idx 0) (idx 1) := by
      rw [tensor3EquivModeArray_apply, Matrix.updateModeIndex_same,
        Matrix.updateModeIndex_ne (by decide), Matrix.updateModeIndex_ne (by decide)]
      rfl
    rw [hcol]; rfl
  exact h1.trans (hsum.trans h2.symm)

end FacewiseAndModeThree

/-! ### 4. Linear-Map-Based Tensor-Tensor Multiplication `*_M` -/

section StarMProd

open scoped ComplexOrder

variable {m n s t p q 𝕜 : Type*} [RCLike 𝕜]

/-- Linear-map-based tensor-tensor multiplication `𝒜 *_M ℬ = ((𝒜 ×₃ M) △ (ℬ ×₃ M)) ×₃ M⁺`,
using the Moore–Penrose pseudoinverse `M.pinv` of `M : Matrix q p 𝕜`. -/
noncomputable def starMProd [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) : Tensor3 m s p 𝕜 :=
  modeThreeProd (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M)) M.pinv

theorem starMProd_def [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 ℬ =
      modeThreeProd (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M)) M.pinv := rfl
@[simp, grind =] theorem starMProd_apply [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) (r : p) :
    starMProd M 𝒜 ℬ r = ∑ k : q, M.pinv r k • (modeThreeProd 𝒜 M k * modeThreeProd ℬ M k) := rfl
@[simp, grind =] theorem starMProd_zero_left [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (ℬ : Tensor3 n s p 𝕜) : starMProd M (0 : Tensor3 m n p 𝕜) ℬ = 0 := by
  simp [starMProd_def]
@[simp, grind =] theorem starMProd_zero_right [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) : starMProd M 𝒜 (0 : Tensor3 n s p 𝕜) = 0 := by
  simp [starMProd_def]

theorem starMProd_add_left [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜)
    (𝒜₁ 𝒜₂ : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    starMProd M (𝒜₁ + 𝒜₂) ℬ = starMProd M 𝒜₁ ℬ + starMProd M 𝒜₂ ℬ := by
  simp only [starMProd_def, modeThreeProd_add_left, facewiseProd_add_left]
theorem starMProd_add_right [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (ℬ₁ ℬ₂ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 (ℬ₁ + ℬ₂) = starMProd M 𝒜 ℬ₁ + starMProd M 𝒜 ℬ₂ := by
  simp only [starMProd_def, modeThreeProd_add_left, facewiseProd_add_right]
theorem starMProd_sub_left [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜)
    (𝒜₁ 𝒜₂ : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    starMProd M (𝒜₁ - 𝒜₂) ℬ = starMProd M 𝒜₁ ℬ - starMProd M 𝒜₂ ℬ := by
  simp only [starMProd_def, modeThreeProd_sub_left, facewiseProd_sub_left]
theorem starMProd_sub_right [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (ℬ₁ ℬ₂ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 (ℬ₁ - ℬ₂) = starMProd M 𝒜 ℬ₁ - starMProd M 𝒜 ℬ₂ := by
  simp only [starMProd_def, modeThreeProd_sub_left, facewiseProd_sub_right]
theorem starMProd_smul_left [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜) (c : 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    starMProd M (c • 𝒜) ℬ = c • starMProd M 𝒜 ℬ := by
  simp only [starMProd_def, modeThreeProd_smul_left, facewiseProd_smul_left]
theorem starMProd_smul_right [Fintype n] [Fintype p] [Fintype q] (M : Matrix q p 𝕜) (c : 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 (c • ℬ) = c • starMProd M 𝒜 ℬ := by
  simp only [starMProd_def, modeThreeProd_smul_left, facewiseProd_smul_right]

theorem mul_pinv_of_isUnit [Fintype p] [DecidableEq p] {M : Matrix p p 𝕜} (hM : IsUnit M) :
    M * M.pinv = 1 := by
  rw [Matrix.IsUnit.pinv_eq_inv hM,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
theorem pinv_mul_of_isUnit [Fintype p] [DecidableEq p] {M : Matrix p p 𝕜} (hM : IsUnit M) :
    M.pinv * M = 1 := by
  rw [Matrix.IsUnit.pinv_eq_inv hM,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
theorem mul_pinv_of_vecMul_injective [Fintype p] [Fintype q] [DecidableEq q] {M : Matrix q p 𝕜}
    (hM : Function.Injective M.vecMul) : M * M.pinv = 1 := by
  rw [Matrix.pinv_eq_of_vecMul_injective hM, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (M * Mᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mpr hM))
theorem pinv_mul_of_mulVec_injective [Fintype p] [Fintype q] [DecidableEq p] {M : Matrix q p 𝕜}
    (hM : Function.Injective M.mulVec) : M.pinv * M = 1 := by
  rw [Matrix.pinv_eq_of_mulVec_injective hM, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Mᴴ * M) ((Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM))

/-- Invertible case of the $*_M$-product: `𝒜 *_M ℬ = ((𝒜 ×₃ M) △ (ℬ ×₃ M)) ×₃ M⁻¹`. -/
theorem starMProd_eq_inv_of_isUnit [Fintype n] [Fintype p] [DecidableEq p] {M : Matrix p p 𝕜}
    (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 ℬ =
      modeThreeProd (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M)) M⁻¹ := by
  rw [starMProd_def, Matrix.IsUnit.pinv_eq_inv hM]

/-- Surjective (full-row-rank) case of the $*_M$-product, using `M⁺ = Mᴴ (M Mᴴ)⁻¹`. -/
theorem starMProd_eq_surjective_pinv [Fintype n] [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix q p 𝕜) (hM : Function.Injective M.vecMul) (𝒜 : Tensor3 m n p 𝕜)
    (ℬ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 ℬ =
      modeThreeProd (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M)) (Mᴴ * (M * Mᴴ)⁻¹) := by
  rw [starMProd_def, Matrix.pinv_eq_of_vecMul_injective hM]

/-- Injective (full-column-rank) case of the $*_M$-product, using `M⁺ = (Mᴴ M)⁻¹ Mᴴ`. -/
theorem starMProd_eq_injective_pinv [Fintype n] [Fintype p] [Fintype q] [DecidableEq p]
    (M : Matrix q p 𝕜) (hM : Function.Injective M.mulVec) (𝒜 : Tensor3 m n p 𝕜)
    (ℬ : Tensor3 n s p 𝕜) :
    starMProd M 𝒜 ℬ =
      modeThreeProd (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M)) ((Mᴴ * M)⁻¹ * Mᴴ) := by
  rw [starMProd_def, Matrix.pinv_eq_of_mulVec_injective hM]

theorem modeThreeProd_modeThreeProd_pinv [Fintype p] [Fintype q] (𝒜 : Tensor3 m n p 𝕜)
    (M : Matrix q p 𝕜) :
    modeThreeProd (modeThreeProd 𝒜 M) M.pinv = modeThreeProd 𝒜 (M.pinv * M) :=
  modeThreeProd_modeThreeProd 𝒜 M M.pinv
theorem modeThreeProd_modeThreeProd_pinv_of_pinv_mul [Fintype p] [Fintype q] [DecidableEq p]
    (𝒜 : Tensor3 m n p 𝕜) {M : Matrix q p 𝕜} (hM : M.pinv * M = 1) :
    modeThreeProd (modeThreeProd 𝒜 M) M.pinv = 𝒜 := by
  rw [modeThreeProd_modeThreeProd_pinv, hM, modeThreeProd_one]
theorem modeThreeProd_starMProd_of_mul_pinv [Fintype n] [Fintype p] [Fintype q] [DecidableEq q]
    {M : Matrix q p 𝕜} (hM : M * M.pinv = 1) (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    modeThreeProd (starMProd M 𝒜 ℬ) M = facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M) := by
  rw [starMProd_def, modeThreeProd_modeThreeProd, hM, modeThreeProd_one]

/-- Associativity of the $*_M$-product whenever `M M⁺ = 1` (invertible and surjective regimes). -/
theorem starMProd_assoc_of_mul_pinv [Fintype n] [Fintype s] [Fintype p] [Fintype q] [DecidableEq q]
    {M : Matrix q p 𝕜} (hM : M * M.pinv = 1) (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜)
    (𝒞 : Tensor3 s t p 𝕜) :
    starMProd M (starMProd M 𝒜 ℬ) 𝒞 = starMProd M 𝒜 (starMProd M ℬ 𝒞) := by
  rw [starMProd_def, modeThreeProd_starMProd_of_mul_pinv hM, facewiseProd_assoc,
    ← modeThreeProd_starMProd_of_mul_pinv hM, ← starMProd_def]
theorem starMProd_assoc_of_isUnit [Fintype n] [Fintype s] [Fintype p] [DecidableEq p]
    {M : Matrix p p 𝕜} (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜)
    (𝒞 : Tensor3 s t p 𝕜) :
    starMProd M (starMProd M 𝒜 ℬ) 𝒞 = starMProd M 𝒜 (starMProd M ℬ 𝒞) :=
  starMProd_assoc_of_mul_pinv (mul_pinv_of_isUnit hM) 𝒜 ℬ 𝒞
theorem starMProd_assoc_of_vecMul_injective [Fintype n] [Fintype s] [Fintype p] [Fintype q]
    {M : Matrix q p 𝕜} (hM : Function.Injective M.vecMul) (𝒜 : Tensor3 m n p 𝕜)
    (ℬ : Tensor3 n s p 𝕜) (𝒞 : Tensor3 s t p 𝕜) :
    starMProd M (starMProd M 𝒜 ℬ) 𝒞 = starMProd M 𝒜 (starMProd M ℬ 𝒞) := by
  classical
  exact starMProd_assoc_of_mul_pinv (mul_pinv_of_vecMul_injective hM) 𝒜 ℬ 𝒞

private noncomputable def injWitnessM : Matrix (Fin 3) (Fin 2) 𝕜 :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
private noncomputable def injWitnessG : Matrix (Fin 2) (Fin 3) 𝕜 :=
  Matrix.of ![![(2 : 𝕜) / 3, -(1 : 𝕜) / 3, (1 : 𝕜) / 3],
    ![-(1 : 𝕜) / 3, (2 : 𝕜) / 3, (1 : 𝕜) / 3]]
private lemma injWitnessG_mul_M : (injWitnessG (𝕜 := 𝕜)) * (injWitnessM (𝕜 := 𝕜)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [injWitnessG, injWitnessM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
private lemma injWitnessM_mul_G_isHermitian :
    ((injWitnessM (𝕜 := 𝕜)) * (injWitnessG (𝕜 := 𝕜))).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [injWitnessG, injWitnessM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private lemma injWitnessM_pinv : (injWitnessM (𝕜 := 𝕜)).pinv = injWitnessG (𝕜 := 𝕜) := by
  symm; refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, injWitnessM_mul_G_isHermitian, ?_⟩
  · rw [Matrix.mul_assoc, injWitnessG_mul_M, Matrix.mul_one]
  · rw [injWitnessG_mul_M, Matrix.one_mul]
  · rw [injWitnessG_mul_M]; exact Matrix.isHermitian_one
private lemma injWitnessM_mulVec_injective :
    Function.Injective (injWitnessM (𝕜 := 𝕜)).mulVec := by
  intro x y hxy
  have h01 :
      ((injWitnessG (𝕜 := 𝕜)) * (injWitnessM (𝕜 := 𝕜))) *ᵥ x =
        ((injWitnessG (𝕜 := 𝕜)) * (injWitnessM (𝕜 := 𝕜))) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa only [injWitnessG_mul_M, Matrix.one_mulVec] using h01

/-- Concrete `3 × 2` full-column-rank (injective) witness showing that `starMProd` is not
associative in general in the injective regime. -/
theorem exists_starMProd_not_assoc_of_injective :
    ∃ (M : Matrix (Fin 3) (Fin 2) 𝕜) (𝒜 ℬ 𝒞 : Tensor3 (Fin 1) (Fin 1) (Fin 2) 𝕜),
      Function.Injective M.mulVec ∧
        starMProd M (starMProd M 𝒜 ℬ) 𝒞 ≠ starMProd M 𝒜 (starMProd M ℬ 𝒞) := by
  let M : Matrix (Fin 3) (Fin 2) 𝕜 := injWitnessM
  let 𝒜 : Tensor3 (Fin 1) (Fin 1) (Fin 2) 𝕜 :=
    fun r ↦ if r = 0 then Matrix.of ![![1]] else Matrix.of ![![0]]
  let ℬ : Tensor3 (Fin 1) (Fin 1) (Fin 2) 𝕜 :=
    fun r ↦ if r = 0 then Matrix.of ![![0]] else Matrix.of ![![1]]
  have h1 : starMProd M (starMProd M 𝒜 ℬ) ℬ 0 0 0 = (1 : 𝕜) / 9 := by
    rw [starMProd_def, starMProd_def]
    change modeThreeProd (facewiseProd (modeThreeProd (modeThreeProd
      (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd ℬ M)) (injWitnessM (𝕜 := 𝕜)).pinv) M)
      (modeThreeProd ℬ M)) (injWitnessM (𝕜 := 𝕜)).pinv 0 0 0 = (1 : 𝕜) / 9
    rw [injWitnessM_pinv]
    simp [M, Fin.sum_univ_two, Fin.sum_univ_three, modeThreeProd_entry,
      𝒜, ℬ, injWitnessM, injWitnessG]
    norm_num
  have h2 : starMProd M 𝒜 (starMProd M ℬ ℬ) 0 0 0 = (1 : 𝕜) / 3 := by
    rw [starMProd_def, starMProd_def]
    change modeThreeProd (facewiseProd (modeThreeProd 𝒜 M) (modeThreeProd (modeThreeProd
      (facewiseProd (modeThreeProd ℬ M) (modeThreeProd ℬ M)) (injWitnessM (𝕜 := 𝕜)).pinv) M))
      (injWitnessM (𝕜 := 𝕜)).pinv 0 0 0 = (1 : 𝕜) / 3
    rw [injWitnessM_pinv]
    simp [M, Fin.sum_univ_two, Fin.sum_univ_three, modeThreeProd_entry,
      𝒜, ℬ, injWitnessM, injWitnessG]
    norm_num
  refine ⟨M, 𝒜, ℬ, ℬ, injWitnessM_mulVec_injective, fun heq ↦ ?_⟩
  have h00 := congr_fun (congr_fun (congr_fun heq 0) 0) 0; rw [h1, h2] at h00; norm_num at h00

end StarMProd

/-! ### 5. Multirank, Tensor Spectral Norm, and Tensor Frobenius Norm -/

section MultirankAndNorms

variable {m n s p q 𝕜 : Type*} [RCLike 𝕜]

/-- Multirank `rank_m(𝒜)` of `𝒜` with respect to `M`, recording `(𝒜 ×₃ M) k |>.rank`. -/
noncomputable def multiRank [Fintype n] [Fintype p] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    q → ℕ := fun k ↦ (modeThreeProd 𝒜 M k).rank

theorem multiRank_def [Fintype n] [Fintype p] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    multiRank M 𝒜 = fun k ↦ (modeThreeProd 𝒜 M k).rank := rfl
@[simp, grind =] theorem multiRank_apply [Fintype n] [Fintype p] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) (k : q) : multiRank M 𝒜 k = (modeThreeProd 𝒜 M k).rank := rfl
@[simp, grind =] theorem multiRank_zero [Fintype n] [Fintype p] (M : Matrix q p 𝕜) :
    multiRank M (0 : Tensor3 m n p 𝕜) = 0 := by ext k; simp
theorem multiRank_add_le [Fintype n] [Fintype p] (M : Matrix q p 𝕜) (𝒜 ℬ : Tensor3 m n p 𝕜) :
    multiRank M (𝒜 + ℬ) ≤ multiRank M 𝒜 + multiRank M ℬ := by
  intro k; simp only [multiRank_apply, modeThreeProd_add_left, Pi.add_apply]
  exact Matrix.rank_add_le _ _
theorem multiRank_subTensor_le {ι κ : Type*} [Fintype n] [Fintype p] [Fintype κ]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : ι → m) (J : κ → n) :
    multiRank M (subTensor 𝒜 I J) ≤ multiRank M 𝒜 := by
  intro k; simp only [multiRank_apply, modeThreeProd_subTensor, subTensor_slice]
  exact Matrix.rank_submatrix_le (modeThreeProd 𝒜 M k) I J

private lemma matrix_eq_zero_of_rank_eq_zero [Fintype n] {A : Matrix m n 𝕜} (hr : A.rank = 0) :
    A = 0 := by
  classical
  ext i j
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hvec : A *ᵥ Pi.single j 1 = 0 := by
    simpa [hbot] using LinearMap.mem_range_self A.mulVecLin (Pi.single j 1)
  simpa using congr_fun hvec i

open scoped ComplexOrder in
theorem multiRank_eq_zero_iff_of_mulVec_injective [Fintype n] [Fintype p] [Finite q]
    {M : Matrix q p 𝕜} (hM : Function.Injective M.mulVec) (𝒜 : Tensor3 m n p 𝕜) :
    multiRank M 𝒜 = 0 ↔ 𝒜 = 0 := by
  classical
  let _ := Fintype.ofFinite q
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ multiRank_zero M⟩
  have hhat : modeThreeProd 𝒜 M = 0 :=
    funext fun k ↦ matrix_eq_zero_of_rank_eq_zero (congr_fun h k)
  rw [← modeThreeProd_modeThreeProd_pinv_of_pinv_mul 𝒜 (pinv_mul_of_mulVec_injective hM),
    hhat, modeThreeProd_zero_left]

theorem multiRank_eq_zero_iff_of_isUnit [Fintype n] [Fintype p] [DecidableEq p] {M : Matrix p p 𝕜}
    (hM : IsUnit M) (𝒜 : Tensor3 m n p 𝕜) : multiRank M 𝒜 = 0 ↔ 𝒜 = 0 :=
  multiRank_eq_zero_iff_of_mulVec_injective (Matrix.mulVec_injective_of_isUnit hM) 𝒜

open scoped Matrix.Norms.L2Operator

/-- Tensor spectral norm `‖𝒜‖_{2,*_M} = max_k ‖(𝒜 ×₃ M) k‖₂` with respect to `M`. -/
noncomputable def tensorSpectralNorm [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) : ℝ :=
  Finset.univ.fold max 0 (fun k : q ↦ ‖modeThreeProd 𝒜 M k‖)

theorem tensorSpectralNorm_def [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M 𝒜 = Finset.univ.fold max 0 (fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) := rfl
theorem tensorSpectralNorm_nonneg [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) : 0 ≤ tensorSpectralNorm M 𝒜 :=
  ((Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ))
    (f := fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) (c := tensorSpectralNorm M 𝒜)).mp le_rfl).1
theorem l2_opNorm_modeThreeProd_le [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (k : q) :
    ‖modeThreeProd 𝒜 M k‖ ≤ tensorSpectralNorm M 𝒜 :=
  ((Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ))
    (f := fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) (c := tensorSpectralNorm M 𝒜)).mp le_rfl).2
    k (Finset.mem_univ k)
theorem tensorSpectralNorm_le_iff [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    tensorSpectralNorm M 𝒜 ≤ c ↔ ∀ k : q, ‖modeThreeProd 𝒜 M k‖ ≤ c := by
  rw [tensorSpectralNorm_def, Finset.fold_max_le]; simp [hc]

theorem tensorSpectralNorm_eq_sup' [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    [Nonempty q] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M 𝒜 =
      Finset.univ.sup' Finset.univ_nonempty (fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) := by
  obtain ⟨k₀⟩ := ‹Nonempty q›
  have hnonneg :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) :=
    (norm_nonneg _).trans
      (Finset.le_sup' (f := fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) (Finset.mem_univ k₀))
  refine le_antisymm ?_ ?_
  · exact (tensorSpectralNorm_le_iff M 𝒜 hnonneg).mpr fun k ↦
      Finset.le_sup' (f := fun k : q ↦ ‖modeThreeProd 𝒜 M k‖) (Finset.mem_univ k)
  · exact Finset.sup'_le _ _ fun k _ ↦ l2_opNorm_modeThreeProd_le M 𝒜 k

@[simp, grind =] theorem tensorSpectralNorm_zero [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (M : Matrix q p 𝕜) : tensorSpectralNorm M (0 : Tensor3 m n p 𝕜) = 0 :=
  le_antisymm ((tensorSpectralNorm_le_iff M _ le_rfl).mpr fun k ↦ by simp)
    (tensorSpectralNorm_nonneg M 0)
@[simp, grind =] theorem tensorSpectralNorm_neg [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M (-𝒜) = tensorSpectralNorm M 𝒜 := by
  simp only [tensorSpectralNorm_def, modeThreeProd_neg_left, Pi.neg_apply, norm_neg]

theorem tensorSpectralNorm_smul [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (c : 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M (c • 𝒜) = ‖c‖ * tensorSpectralNorm M 𝒜 := by
  refine le_antisymm ?_ ?_
  · refine (tensorSpectralNorm_le_iff M (c • 𝒜)
      (mul_nonneg (norm_nonneg c) (tensorSpectralNorm_nonneg M 𝒜))).mpr fun k ↦ ?_
    rw [modeThreeProd_smul_left, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_modeThreeProd_le M 𝒜 k) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; rw [zero_smul, tensorSpectralNorm_zero, norm_zero, zero_mul]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine (le_inv_mul_iff₀ hpos).mp ((tensorSpectralNorm_le_iff M 𝒜
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (tensorSpectralNorm_nonneg M (c • 𝒜)))).mpr
        fun k ↦ ?_)
      have hk := l2_opNorm_modeThreeProd_le M (c • 𝒜) k
      rw [modeThreeProd_smul_left, Pi.smul_apply, norm_smul] at hk
      exact (le_inv_mul_iff₀ hpos).mpr hk

theorem tensorSpectralNorm_add_le [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (𝒜 ℬ : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M (𝒜 + ℬ) ≤ tensorSpectralNorm M 𝒜 + tensorSpectralNorm M ℬ := by
  refine (tensorSpectralNorm_le_iff M (𝒜 + ℬ)
    (add_nonneg (tensorSpectralNorm_nonneg M 𝒜) (tensorSpectralNorm_nonneg M ℬ))).mpr fun k ↦ ?_
  rw [modeThreeProd_add_left, Pi.add_apply]
  exact (norm_add_le _ _).trans
    (add_le_add (l2_opNorm_modeThreeProd_le M 𝒜 k) (l2_opNorm_modeThreeProd_le M ℬ k))
theorem tensorSpectralNorm_sub_le [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq n]
    (M : Matrix q p 𝕜) (𝒜 ℬ : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M (𝒜 - ℬ) ≤ tensorSpectralNorm M 𝒜 + tensorSpectralNorm M ℬ := by
  rw [sub_eq_add_neg, ← tensorSpectralNorm_neg M ℬ]; exact tensorSpectralNorm_add_le M 𝒜 (-ℬ)

open scoped ComplexOrder in
theorem tensorSpectralNorm_eq_zero_iff_of_mulVec_injective [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq n] {M : Matrix q p 𝕜} (hM : Function.Injective M.mulVec)
    (𝒜 : Tensor3 m n p 𝕜) : tensorSpectralNorm M 𝒜 = 0 ↔ 𝒜 = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tensorSpectralNorm_zero M⟩
  have hhat : modeThreeProd 𝒜 M = 0 :=
    funext fun k ↦ norm_le_zero_iff.mp (h ▸ l2_opNorm_modeThreeProd_le M 𝒜 k)
  rw [← modeThreeProd_modeThreeProd_pinv_of_pinv_mul 𝒜 (pinv_mul_of_mulVec_injective hM),
    hhat, modeThreeProd_zero_left]

open scoped ComplexOrder in
/-- Submultiplicativity `‖𝒜 *_M ℬ‖_{2,*_M} ≤ ‖𝒜‖_{2,*_M} * ‖ℬ‖_{2,*_M}` whenever `M M⁺ = 1`. -/
theorem tensorSpectralNorm_starMProd_le_of_mul_pinv [Fintype m] [Fintype n] [Fintype s] [Fintype p]
    [Fintype q] [DecidableEq n] [DecidableEq s] [DecidableEq q] {M : Matrix q p 𝕜}
    (hM : M * M.pinv = 1) (𝒜 : Tensor3 m n p 𝕜) (ℬ : Tensor3 n s p 𝕜) :
    tensorSpectralNorm M (starMProd M 𝒜 ℬ) ≤
      tensorSpectralNorm M 𝒜 * tensorSpectralNorm M ℬ := by
  refine (tensorSpectralNorm_le_iff M (starMProd M 𝒜 ℬ)
    (mul_nonneg (tensorSpectralNorm_nonneg M 𝒜) (tensorSpectralNorm_nonneg M ℬ))).mpr fun k ↦ ?_
  rw [modeThreeProd_starMProd_of_mul_pinv hM, facewiseProd_apply]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_modeThreeProd_le M 𝒜 k) (l2_opNorm_modeThreeProd_le M ℬ k)
      (norm_nonneg _) (tensorSpectralNorm_nonneg M 𝒜))

/-- Extracting a submatrix along injective row and column index maps does not increase the
`ℓ²` operator norm. -/
theorem l2_opNorm_submatrix_le {ι κ : Type*} [Fintype m] [Fintype n] [Fintype ι] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (A : Matrix m n 𝕜) {I : ι → m} {J : κ → n}
    (hI : Function.Injective I) (hJ : Function.Injective J) : ‖A.submatrix I J‖ ≤ ‖A‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Function.extend J x.ofLp 0)
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    have hsub : ∑ b : n, ‖y.ofLp b‖ ^ 2 = ∑ b ∈ Finset.univ.image J, ‖y.ofLp b‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
      have hnb : ¬ ∃ j : κ, J j = b := by simpa [Finset.mem_image] using hb
      simp [y, Function.extend_apply' _ _ _ hnb]
    rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hJ h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [y, Function.Injective.extend_apply hJ]
  have hmul : ∀ i : ι, ((A.submatrix I J) *ᵥ x.ofLp) i = (A *ᵥ y.ofLp) (I i) := by
    intro i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsub : ∑ b : n, A (I i) b * y.ofLp b =
        ∑ b ∈ Finset.univ.image J, A (I i) b * y.ofLp b := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
      have hnb : ¬ ∃ j : κ, J j = b := by simpa [Finset.mem_image] using hb
      simp [y, Function.extend_apply' _ _ _ hnb]
    rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hJ h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [y, Function.Injective.extend_apply hJ]
  have htx : ‖((Matrix.toEuclideanLin (𝕜 := 𝕜) (m := ι) (n := κ)).trans
      LinearMap.toContinuousLinearMap) (A.submatrix I J) x‖ ≤
      ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ y.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap']
    change (∑ i : ι, ‖((A.submatrix I J) *ᵥ x.ofLp) i‖ ^ 2) ≤ ∑ a : m, ‖(A *ᵥ y.ofLp) a‖ ^ 2
    have himg : ∑ i : ι, ‖((A.submatrix I J) *ᵥ x.ofLp) i‖ ^ 2 =
        ∑ a ∈ Finset.univ.image I, ‖(A *ᵥ y.ofLp) a‖ ^ 2 := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hI h)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hmul i]
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact htx.trans ((A.l2_opNorm_mulVec y).trans_eq (by rw [hy_norm]))

theorem tensorSpectralNorm_subTensor_le {ι κ : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [Fintype ι] [Fintype κ] [DecidableEq n] [DecidableEq κ] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) {I : ι → m} {J : κ → n}
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    tensorSpectralNorm M (subTensor 𝒜 I J) ≤ tensorSpectralNorm M 𝒜 := by
  refine (tensorSpectralNorm_le_iff M _ (tensorSpectralNorm_nonneg M 𝒜)).mpr fun k ↦ ?_
  rw [modeThreeProd_subTensor, subTensor_slice]
  exact (l2_opNorm_submatrix_le _ hI hJ).trans (l2_opNorm_modeThreeProd_le M 𝒜 k)
theorem tensorSpectralNorm_lateralSlices_le {κ : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [Fintype κ] [DecidableEq n] [DecidableEq κ] (M : Matrix q p 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) {J : κ → n} (hJ : Function.Injective J) :
    tensorSpectralNorm M (lateralSlices 𝒜 J) ≤ tensorSpectralNorm M 𝒜 :=
  tensorSpectralNorm_subTensor_le M 𝒜 Function.injective_id hJ
theorem tensorSpectralNorm_horizontalSlices_le {ι : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [Fintype ι] [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜)
    {I : ι → m} (hI : Function.Injective I) :
    tensorSpectralNorm M (horizontalSlices 𝒜 I) ≤ tensorSpectralNorm M 𝒜 :=
  tensorSpectralNorm_subTensor_le M 𝒜 hI Function.injective_id
theorem tensorSpectralNorm_subTensorFinset_le [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) (J : Finset n) :
    tensorSpectralNorm M (subTensorFinset 𝒜 I J) ≤ tensorSpectralNorm M 𝒜 :=
  tensorSpectralNorm_subTensor_le M 𝒜 Subtype.val_injective Subtype.val_injective
theorem tensorSpectralNorm_lateralSlicesFinset_le [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (J : Finset n) :
    tensorSpectralNorm M (lateralSlicesFinset 𝒜 J) ≤ tensorSpectralNorm M 𝒜 :=
  tensorSpectralNorm_lateralSlices_le M 𝒜 Subtype.val_injective
theorem tensorSpectralNorm_horizontalSlicesFinset_le [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) (I : Finset m) :
    tensorSpectralNorm M (horizontalSlicesFinset 𝒜 I) ≤ tensorSpectralNorm M 𝒜 :=
  tensorSpectralNorm_horizontalSlices_le M 𝒜 Subtype.val_injective

/-- Squared Frobenius norm `‖𝒜‖_F² = ∑ r, ∑ i, ∑ j, ‖𝒜 r i j‖²` of a third-order tensor. -/
def tensorFrobeniusNormSq [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) : ℝ :=
  ∑ r : p, ∑ i : m, ∑ j : n, ‖𝒜 r i j‖ ^ 2
/-- Tensor Frobenius norm `‖𝒜‖_F = √(∑ r, ∑ i, ∑ j, ‖𝒜 r i j‖²)`. -/
noncomputable def tensorFrobeniusNorm [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) :
    ℝ := Real.sqrt (∑ r : p, ∑ i : m, ∑ j : n, ‖𝒜 r i j‖ ^ 2)

theorem tensorFrobeniusNormSq_def [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) :
    tensorFrobeniusNormSq 𝒜 = ∑ r : p, ∑ i : m, ∑ j : n, ‖𝒜 r i j‖ ^ 2 := rfl
theorem tensorFrobeniusNorm_def [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) :
    tensorFrobeniusNorm 𝒜 = Real.sqrt (∑ r : p, ∑ i : m, ∑ j : n, ‖𝒜 r i j‖ ^ 2) := rfl
theorem tensorFrobeniusNormSq_nonneg [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) :
    0 ≤ tensorFrobeniusNormSq 𝒜 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem tensorFrobeniusNorm_nonneg [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) :
    0 ≤ tensorFrobeniusNorm 𝒜 := Real.sqrt_nonneg _
@[simp, grind =] theorem tensorFrobeniusNorm_zero [Fintype m] [Fintype n] [Fintype p] :
    tensorFrobeniusNorm (0 : Tensor3 m n p 𝕜) = 0 := by simp [tensorFrobeniusNorm_def]
@[simp, grind =] theorem tensorFrobeniusNorm_neg [Fintype m] [Fintype n] [Fintype p]
    (𝒜 : Tensor3 m n p 𝕜) : tensorFrobeniusNorm (-𝒜) = tensorFrobeniusNorm 𝒜 := by
  simp [tensorFrobeniusNorm_def]

@[simp, grind =] theorem tensorFrobeniusNorm_eq_zero [Fintype m] [Fintype n] [Fintype p]
    (𝒜 : Tensor3 m n p 𝕜) : tensorFrobeniusNorm 𝒜 = 0 ↔ 𝒜 = 0 := by
  rw [tensorFrobeniusNorm_def, ← tensorFrobeniusNormSq_def,
    Real.sqrt_eq_zero (tensorFrobeniusNormSq_nonneg 𝒜), tensorFrobeniusNormSq_def]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    sq_nonneg _), sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ funext fun r ↦ Matrix.ext fun i j ↦
    h r (Finset.mem_univ r) i (Finset.mem_univ i) j (Finset.mem_univ j), fun h r i j ↦ by simp [h]⟩

private noncomputable def toLp3 (𝒜 : Tensor3 m n p 𝕜) :
    WithLp 2 (p → WithLp 2 (m → WithLp 2 (n → 𝕜))) :=
  WithLp.toLp 2 fun r ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ 𝒜 r i j
private lemma norm_toLp3 [Fintype m] [Fintype n] [Fintype p] (𝒜 : Tensor3 m n p 𝕜) :
    ‖toLp3 𝒜‖ = tensorFrobeniusNorm 𝒜 := by
  rw [tensorFrobeniusNorm_def]
  simp only [toLp3, PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

theorem tensorFrobeniusNorm_smul [Fintype m] [Fintype n] [Fintype p] (c : 𝕜)
    (𝒜 : Tensor3 m n p 𝕜) : tensorFrobeniusNorm (c • 𝒜) = ‖c‖ * tensorFrobeniusNorm 𝒜 := by
  rw [← norm_toLp3, ← norm_toLp3]; exact norm_smul c (toLp3 𝒜)
theorem tensorFrobeniusNorm_add_le [Fintype m] [Fintype n] [Fintype p] (𝒜 ℬ : Tensor3 m n p 𝕜) :
    tensorFrobeniusNorm (𝒜 + ℬ) ≤ tensorFrobeniusNorm 𝒜 + tensorFrobeniusNorm ℬ := by
  rw [← norm_toLp3, ← norm_toLp3, ← norm_toLp3]; exact norm_add_le (toLp3 𝒜) (toLp3 ℬ)
theorem tensorFrobeniusNorm_sub_le [Fintype m] [Fintype n] [Fintype p] (𝒜 ℬ : Tensor3 m n p 𝕜) :
    tensorFrobeniusNorm (𝒜 - ℬ) ≤ tensorFrobeniusNorm 𝒜 + tensorFrobeniusNorm ℬ := by
  rw [sub_eq_add_neg, ← tensorFrobeniusNorm_neg ℬ]; exact tensorFrobeniusNorm_add_le 𝒜 (-ℬ)

/-- Unitary / orthonormal-column invariance of `tensorFrobeniusNorm`: if `Mᴴ * M = 1`, then
`‖𝒜 ×₃ M‖_F = ‖𝒜‖_F`. -/
theorem tensorFrobeniusNorm_modeThreeProd_of_conjTranspose_mul_self [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq p] (𝒜 : Tensor3 m n p 𝕜) {M : Matrix q p 𝕜}
    (hM : Mᴴ * M = 1) : tensorFrobeniusNorm (modeThreeProd 𝒜 M) = tensorFrobeniusNorm 𝒜 := by
  have hvec : ∀ v : p → 𝕜, ∑ k : q, ‖(M *ᵥ v) k‖ ^ 2 = ∑ l : p, ‖v l‖ ^ 2 := by
    intro v
    have hdot : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM,
        Matrix.vecMul_one]
    have hre := congrArg RCLike.re hdot
    simpa only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum,
      ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
  rw [tensorFrobeniusNorm_def, tensorFrobeniusNorm_def]
  congr 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [modeThreeProd_entry, Matrix.mulVec, dotProduct] using hvec (fun l ↦ 𝒜 l i j)

/-- The `ℓ²` operator norm of any matrix is bounded by its Frobenius norm. -/
theorem l2_opNorm_le_sqrt_sum_sq [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜) :
    ‖B‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  change (∑ i : m, ‖(B *ᵥ x.ofLp) i‖ ^ 2) ≤
    (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖(B *ᵥ x.ofLp) i‖ ≤ ∑ j : n, ‖B i j‖ * ‖x.ofLp j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖B i j‖) (fun j ↦ ‖x.ofLp j‖))

/-- The $*_M$-spectral norm is bounded above by the Frobenius norm of `𝒜 ×₃ M`:
`‖𝒜‖_{2,*_M} ≤ ‖𝒜 ×₃ M‖_F`. -/
theorem tensorSpectralNorm_le_tensorFrobeniusNorm_modeThreeProd [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [DecidableEq n] (M : Matrix q p 𝕜) (𝒜 : Tensor3 m n p 𝕜) :
    tensorSpectralNorm M 𝒜 ≤ tensorFrobeniusNorm (modeThreeProd 𝒜 M) := by
  refine (tensorSpectralNorm_le_iff M 𝒜 (tensorFrobeniusNorm_nonneg _)).mpr fun k ↦ ?_
  have hle : ∑ i : m, ∑ j : n, ‖modeThreeProd 𝒜 M k i j‖ ^ 2 ≤
      ∑ r : q, ∑ i : m, ∑ j : n, ‖modeThreeProd 𝒜 M r i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun r : q ↦ ∑ i : m, ∑ j : n, ‖modeThreeProd 𝒜 M r i j‖ ^ 2)
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
  exact (l2_opNorm_le_sqrt_sum_sq _).trans (Real.sqrt_le_sqrt hle)

/-- When `Mᴴ * M = 1`, `‖𝒜‖_{2,*_M} ≤ ‖𝒜‖_F`. -/
theorem tensorSpectralNorm_le_tensorFrobeniusNorm_of_conjTranspose_mul_self [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq p] {M : Matrix q p 𝕜} (hM : Mᴴ * M = 1)
    (𝒜 : Tensor3 m n p 𝕜) : tensorSpectralNorm M 𝒜 ≤ tensorFrobeniusNorm 𝒜 :=
  (tensorSpectralNorm_le_tensorFrobeniusNorm_modeThreeProd M 𝒜).trans_eq
    (tensorFrobeniusNorm_modeThreeProd_of_conjTranspose_mul_self 𝒜 hM)

end MultirankAndNorms

end Papers.arxiv_2602_09539
