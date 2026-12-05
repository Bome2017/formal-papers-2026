module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Vector Autoregressive Models, Star Variables, and Structural Forms

This module formalizes the Global Vector Autoregressive (GVAR) model, its columnwise stacked
vector representation using `Matrix.blockDiagRect`, star-variable weight constructions, and the
structural and reduced-form GVAR systems, proved under standard Lean axioms. (Triangular GVAR
specifications, nilpotency, guaranteed invertibility, and entrywise lower-triangular bridges are
formalized in `Papers.arxiv_2602_12710.TriangularGVAR`.)

For a matrix time series $(Y_t)_{t \in \mathbb{Z}}$ with $Y_t \in R^{M \times N}$ ($M$ variables
observed across $N$ regions), columnwise vectorization `Matrix.vec` produces stacked vectors
$y_t \in R^{N \times M}$ indexed first by region and second by variable. Regional parameter
families therefore assemble into rectangular block-diagonal matrices `Matrix.blockDiagRect` on
$(N \times M) \times (N \times S)$ aligned directly with `Matrix.vec` and Kronecker link matrices
$W = \tilde{W} \otimes \tilde{I}_M$.

## Main declarations

* `Papers.arxiv_2602_12710.SatisfiesRegionalGVAR`,
  `Papers.arxiv_2602_12710.SatisfiesStackedGVAR`, and
  `Papers.arxiv_2602_12710.satisfiesRegionalGVAR_iff_stacked`: region-by-region and stacked
  vector GVAR dynamics over $\mathbb{Z}$ (using `Matrix.blockDiagRect`) and their equivalence on
  column-vectorized processes.
* `Papers.arxiv_2602_12710.IsZeroSelfWeightVar`, `Papers.arxiv_2602_12710.starVarSpecific`,
  `Papers.arxiv_2602_12710.equalNeighborWeight`, `Papers.arxiv_2602_12710.IsZeroDiagWeight`,
  `Papers.arxiv_2602_12710.tildeW`, `Papers.arxiv_2602_12710.gvarLinkMatrix`,
  `Papers.arxiv_2602_12710.starVarHom`, and
  `Papers.arxiv_2602_12710.vec_starVarHom_eq_gvarLinkMatrix_mulVec`: star-variable constructions,
  Kronecker link matrix, and stacked star-variable identity
  $\mathrm{vec}(Y_t^*) = (\tilde{W} \otimes \tilde{I}_M)\,\mathrm{vec}(Y_t)$.
* `Papers.arxiv_2602_12710.structuralG0`, `Papers.arxiv_2602_12710.structuralLagMatrix`,
  `Papers.arxiv_2602_12710.reducedFormLagMatrix`,
  `Papers.arxiv_2602_12710.satisfiesStackedGVAR_eq_lags_iff_structural`,
  `Papers.arxiv_2602_12710.structuralGVAR_iff_reducedForm`, and
  `Papers.arxiv_2602_12710.satisfiesStackedGVAR_eq_lags_iff_reducedForm`: structural
  contemporaneous matrix $\mathcal{G}_0 = I_{MN} - \mathcal{B}_{0,\varobslash} W$, structural and
  reduced-form lag matrices, and equivalence of stacked, structural, and reduced-form GVAR
  equations.

## Source correspondence

* Kidik and Bauer, `arXiv:2602.12710v1`, Section 2 (`main.tex`, lines 223–284).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2602_12710

/-! ### Regional Block-Diagonal Matrices -/

section RegBlockDiag

variable {ι α n m s R : Type*}

/-- Entries of `Matrix.blockDiagRect D` in the same regional block `(i, i)`. -/
@[grind =]
theorem blockDiagRect_apply_same [DecidableEq n] [Zero R] (D : n → Matrix m s R)
    (i : n) (v : m) (w : s) :
    Matrix.blockDiagRect D (i, v) (i, w) = D i v w := by
  rw [Matrix.blockDiagRect_apply, ite_eq_left rfl]

/-- Off-diagonal regional blocks `(i, j)` with `i ≠ j` of `Matrix.blockDiagRect D` vanish. -/
@[grind =]
theorem blockDiagRect_apply_of_ne [DecidableEq n] [Zero R] (D : n → Matrix m s R)
    {i j : n} (v : m) (w : s) (h : i ≠ j) :
    Matrix.blockDiagRect D (i, v) (j, w) = 0 := by
  rw [Matrix.blockDiagRect_apply, ite_eq_right h]

/-- `Matrix.blockDiagRect` agrees with `Matrix.blockDiagonal` up to `Equiv.prodComm` reindexing. -/
theorem blockDiagRect_eq_reindex_blockDiagonal [DecidableEq n] [Zero R] (D : n → Matrix m s R) :
    Matrix.blockDiagRect D =
      (Matrix.blockDiagonal D).reindex (Equiv.prodComm m n) (Equiv.prodComm s n) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  simp [Matrix.blockDiagRect_apply, Matrix.blockDiagonal_apply]

/-- `Matrix.blockDiagRect` of the Pi-zero regional matrix family is zero. -/
@[simp, grind =]
theorem blockDiagRect_pi_zero [DecidableEq n] [Zero R] :
    Matrix.blockDiagRect (0 : n → Matrix m s R) = 0 :=
  Matrix.blockDiagRect_zero

/-- `Matrix.blockDiagRect` of the Pi-one regional matrix family is the identity matrix. -/
@[simp, grind =]
theorem blockDiagRect_pi_one [DecidableEq n] [DecidableEq m] [Zero R] [One R] :
    Matrix.blockDiagRect (1 : n → Matrix m m R) = 1 :=
  Matrix.blockDiagRect_one

/-- `Matrix.blockDiagRect` preserves Pi addition of regional matrix families. -/
@[simp, grind =]
theorem blockDiagRect_pi_add [DecidableEq n] [AddZeroClass R] (D₁ D₂ : n → Matrix m s R) :
    Matrix.blockDiagRect (D₁ + D₂) = Matrix.blockDiagRect D₁ + Matrix.blockDiagRect D₂ :=
  Matrix.blockDiagRect_add D₁ D₂

/-- `Matrix.blockDiagRect` preserves Pi negation of regional matrix families. -/
@[simp, grind =]
theorem blockDiagRect_pi_neg [DecidableEq n] [NegZeroClass R] (D : n → Matrix m s R) :
    Matrix.blockDiagRect (-D) = -Matrix.blockDiagRect D :=
  Matrix.blockDiagRect_neg D

/-- `Matrix.blockDiagRect` preserves Pi subtraction of regional matrix families. -/
@[simp, grind =]
theorem blockDiagRect_pi_sub [DecidableEq n] [SubNegZeroMonoid R] (D₁ D₂ : n → Matrix m s R) :
    Matrix.blockDiagRect (D₁ - D₂) = Matrix.blockDiagRect D₁ - Matrix.blockDiagRect D₂ :=
  Matrix.blockDiagRect_sub D₁ D₂

/-- `Matrix.blockDiagRect` commutes with Pi scalar multiplication. -/
@[simp, grind =]
theorem blockDiagRect_pi_smul [DecidableEq n] [Zero R] [SMulZeroClass α R]
    (c : α) (D : n → Matrix m s R) :
    Matrix.blockDiagRect (c • D) = c • Matrix.blockDiagRect D :=
  Matrix.blockDiagRect_smul c D

/-- `Matrix.blockDiagRect` commutes with finite sums of regional matrix families. -/
@[simp, grind =]
theorem blockDiagRect_sum [DecidableEq n] [AddCommMonoid R]
    (S : Finset ι) (D : ι → n → Matrix m s R) :
    Matrix.blockDiagRect (∑ k ∈ S, D k) = ∑ k ∈ S, Matrix.blockDiagRect (D k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- Natural powers of a square regional block-diagonal matrix act blockwise. -/
@[simp, grind =]
theorem blockDiagRect_pow [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Semiring R]
    (D : n → Matrix m m R) (k : ℕ) :
    Matrix.blockDiagRect D ^ k = Matrix.blockDiagRect (fun i ↦ D i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- Multiplying `Matrix.blockDiagRect D` by `X.vec` applies `D i` to the `i`-th column of `X`. -/
@[simp, grind =]
theorem blockDiagRect_mulVec_vec [Fintype n] [DecidableEq n] [Fintype s]
    [NonUnitalNonAssocSemiring R] (D : n → Matrix m s R) (X : Matrix s n R) :
    Matrix.blockDiagRect D *ᵥ X.vec = (Matrix.of fun v i ↦ (D i *ᵥ fun w ↦ X w i) v).vec := by
  ext ⟨i, v⟩; rw [Matrix.blockDiagRect_mulVec]; rfl

/-- `(1 : Matrix n n R) ⊗ₖ A` is the regional block-diagonal matrix with constant block `A`. -/
theorem one_kronecker_eq_blockDiagRect_const [DecidableEq n] [MulZeroOneClass R]
    (A : Matrix m s R) :
    (1 : Matrix n n R) ⊗ₖ A = Matrix.blockDiagRect (fun _ : n ↦ A) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Determinant of `Matrix.blockDiagRect D` as the product of regional determinants. -/
@[simp, grind =]
theorem det_blockDiagRect [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]
    (D : n → Matrix m m R) :
    (Matrix.blockDiagRect D).det = ∏ i : n, (D i).det := by
  rw [blockDiagRect_eq_reindex_blockDiagonal, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- `Matrix.blockDiagRect D` over a commutative ring is a unit iff every regional block is. -/
@[simp, grind =]
theorem isUnit_blockDiagRect_iff [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing R] (D : n → Matrix m m R) :
    IsUnit (Matrix.blockDiagRect D) ↔ ∀ i : n, IsUnit (D i) := by
  simp only [Matrix.isUnit_iff_isUnit_det, det_blockDiagRect]
  refine ⟨fun h i ↦ isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem (fun k ↦ (D k).det) (Finset.mem_univ i)) h, fun h ↦ ?_⟩
  have hprod : ∀ S : Finset n, (∀ i ∈ S, IsUnit (D i).det) → IsUnit (∏ i ∈ S, (D i).det) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        exact (hS a (Finset.mem_insert_self a S)).mul
          (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
  exact hprod Finset.univ fun i _ ↦ h i

/-- Inverse of `Matrix.blockDiagRect D` whose regional blocks are all units. -/
@[simp, grind =]
theorem inv_blockDiagRect [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]
    (D : n → Matrix m m R) (h : ∀ i : n, IsUnit (D i)) :
    (Matrix.blockDiagRect D)⁻¹ = Matrix.blockDiagRect (fun i ↦ (D i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.blockDiagRect_mul]
  have hmul : (fun i ↦ D i * (D i)⁻¹) = (1 : n → Matrix m m R) := by
    ext i v w
    have hdet : IsUnit (D i).det := (Matrix.isUnit_iff_isUnit_det (D i)).mp (h i)
    rw [Matrix.mul_nonsing_inv (D i) hdet, Pi.one_apply]
  rw [hmul, blockDiagRect_pi_one]

end RegBlockDiag

/-! ### Regional GVAR vs Stacked GVAR -/

section RegionalVsStacked

variable {n m s R : Type*} {p q : ℕ} [Fintype m] [Fintype s] [Semiring R]

/-- Region-by-region Global VAR equation across times $t \in \mathbb{Z}$ and regions $i$. -/
def SatisfiesRegionalGVAR (A : Fin p → n → Matrix m m R) (B : Fin (q + 1) → n → Matrix m s R)
    (Y : ℤ → Matrix m n R) (Ystar : ℤ → Matrix s n R) (U : ℤ → Matrix m n R) : Prop :=
  ∀ (t : ℤ) (i : n),
    (fun v ↦ Y t v i) =
      (∑ j : Fin p, A j i *ᵥ fun v ↦ Y (t - ((j : ℕ) + 1 : ℤ)) v i) +
        (∑ l : Fin (q + 1), B l i *ᵥ fun w ↦ Ystar (t - (l : ℕ)) w i) +
        fun v ↦ U t v i

/-- Definitional unfolding of `SatisfiesRegionalGVAR`. -/
theorem satisfiesRegionalGVAR_def (A : Fin p → n → Matrix m m R)
    (B : Fin (q + 1) → n → Matrix m s R) (Y : ℤ → Matrix m n R) (Ystar : ℤ → Matrix s n R)
    (U : ℤ → Matrix m n R) :
    SatisfiesRegionalGVAR A B Y Ystar U =
      ∀ (t : ℤ) (i : n),
        (fun v ↦ Y t v i) =
          (∑ j : Fin p, A j i *ᵥ fun v ↦ Y (t - ((j : ℕ) + 1 : ℤ)) v i) +
            (∑ l : Fin (q + 1), B l i *ᵥ fun w ↦ Ystar (t - (l : ℕ)) w i) +
            fun v ↦ U t v i := rfl

/-- Logical characterization of `SatisfiesRegionalGVAR`. -/
@[simp, grind =]
theorem satisfiesRegionalGVAR_iff (A : Fin p → n → Matrix m m R)
    (B : Fin (q + 1) → n → Matrix m s R) (Y : ℤ → Matrix m n R) (Ystar : ℤ → Matrix s n R)
    (U : ℤ → Matrix m n R) :
    SatisfiesRegionalGVAR A B Y Ystar U ↔
      ∀ (t : ℤ) (i : n),
        (fun v ↦ Y t v i) =
          (∑ j : Fin p, A j i *ᵥ fun v ↦ Y (t - ((j : ℕ) + 1 : ℤ)) v i) +
            (∑ l : Fin (q + 1), B l i *ᵥ fun w ↦ Ystar (t - (l : ℕ)) w i) +
            fun v ↦ U t v i := Iff.rfl

/-- Stacked Global VAR equation on `(n × m)`-indexed vectors using `Matrix.blockDiagRect` blocks.
-/
def SatisfiesStackedGVAR [Fintype n] [DecidableEq n] (A : Fin p → n → Matrix m m R)
    (B : Fin (q + 1) → n → Matrix m s R) (y : ℤ → n × m → R) (ystar : ℤ → n × s → R)
    (u : ℤ → n × m → R) : Prop :=
  ∀ t : ℤ,
    y t =
      (∑ j : Fin p, Matrix.blockDiagRect (A j) *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
        (∑ l : Fin (q + 1), Matrix.blockDiagRect (B l) *ᵥ ystar (t - (l : ℕ))) + u t

/-- Definitional unfolding of `SatisfiesStackedGVAR`. -/
theorem satisfiesStackedGVAR_def [Fintype n] [DecidableEq n] (A : Fin p → n → Matrix m m R)
    (B : Fin (q + 1) → n → Matrix m s R) (y : ℤ → n × m → R) (ystar : ℤ → n × s → R)
    (u : ℤ → n × m → R) :
    SatisfiesStackedGVAR A B y ystar u =
      ∀ t : ℤ,
        y t =
          (∑ j : Fin p, Matrix.blockDiagRect (A j) *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
            (∑ l : Fin (q + 1), Matrix.blockDiagRect (B l) *ᵥ ystar (t - (l : ℕ))) + u t := rfl

/-- Logical characterization of `SatisfiesStackedGVAR`. -/
@[simp, grind =]
theorem satisfiesStackedGVAR_iff [Fintype n] [DecidableEq n] (A : Fin p → n → Matrix m m R)
    (B : Fin (q + 1) → n → Matrix m s R) (y : ℤ → n × m → R) (ystar : ℤ → n × s → R)
    (u : ℤ → n × m → R) :
    SatisfiesStackedGVAR A B y ystar u ↔
      ∀ t : ℤ,
        y t =
          (∑ j : Fin p, Matrix.blockDiagRect (A j) *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
            (∑ l : Fin (q + 1), Matrix.blockDiagRect (B l) *ᵥ ystar (t - (l : ℕ))) + u t := Iff.rfl

/-- Equivalence between the region-by-region GVAR system and the stacked GVAR system obtained via
columnwise vectorization `Matrix.vec`. -/
theorem satisfiesRegionalGVAR_iff_stacked [Fintype n] [DecidableEq n]
    (A : Fin p → n → Matrix m m R) (B : Fin (q + 1) → n → Matrix m s R)
    (Y : ℤ → Matrix m n R) (Ystar : ℤ → Matrix s n R) (U : ℤ → Matrix m n R) :
    SatisfiesRegionalGVAR A B Y Ystar U ↔
      SatisfiesStackedGVAR A B (fun t ↦ (Y t).vec) (fun t ↦ (Ystar t).vec)
        (fun t ↦ (U t).vec) := by
  rw [satisfiesRegionalGVAR_iff, satisfiesStackedGVAR_iff]
  refine forall_congr' fun t ↦ ?_
  simp only [funext_iff, Prod.forall, Pi.add_apply, Finset.sum_apply, blockDiagRect_mulVec_vec,
    Matrix.vec_of, Function.uncurry_apply_pair, flip, Matrix.vec]

end RegionalVsStacked

/-! ### Star Variables and Weight Matrices -/

section StarVariables

variable {m s n R : Type*}

/-- Zero self-weight condition $w_{v,i,i} = 0$ for variable-specific regional weights. -/
def IsZeroSelfWeightVar [Zero R] (w : m → n → n → R) : Prop :=
  ∀ (v : m) (i : n), w v i i = 0

/-- Definitional unfolding of `IsZeroSelfWeightVar`. -/
theorem isZeroSelfWeightVar_def [Zero R] (w : m → n → n → R) :
    IsZeroSelfWeightVar w = ∀ (v : m) (i : n), w v i i = 0 := rfl

/-- Logical characterization of `IsZeroSelfWeightVar`. -/
@[simp, grind =]
theorem isZeroSelfWeightVar_iff [Zero R] (w : m → n → n → R) :
    IsZeroSelfWeightVar w ↔ ∀ (v : m) (i : n), w v i i = 0 := Iff.rfl

/-- Variable-specific star variables $Y_{t,v,i}^* = \sum_{j \neq i} w_{v,i,j} Y_{t,v,j}$. -/
def starVarSpecific [Fintype n] [DecidableEq n] [Semiring R]
    (w : m → n → n → R) (Y : ℤ → Matrix m n R) (t : ℤ) : Matrix m n R :=
  Matrix.of fun v i ↦ ∑ j ∈ Finset.univ.erase i, w v i j * Y t v j

/-- Definitional unfolding of `starVarSpecific`. -/
theorem starVarSpecific_def [Fintype n] [DecidableEq n] [Semiring R]
    (w : m → n → n → R) (Y : ℤ → Matrix m n R) (t : ℤ) :
    starVarSpecific w Y t =
      Matrix.of fun v i ↦ ∑ j ∈ Finset.univ.erase i, w v i j * Y t v j := rfl

/-- Entrywise evaluation of `starVarSpecific`. -/
@[simp, grind =]
theorem starVarSpecific_apply [Fintype n] [DecidableEq n] [Semiring R]
    (w : m → n → n → R) (Y : ℤ → Matrix m n R) (t : ℤ) (v : m) (i : n) :
    starVarSpecific w Y t v i = ∑ j ∈ Finset.univ.erase i, w v i j * Y t v j := rfl

/-- Under zero self-weights, summing over `j ≠ i` agrees with summing over all regions `j : n`. -/
theorem starVarSpecific_apply_eq_sum [Fintype n] [DecidableEq n] [Semiring R]
    {w : m → n → n → R} (hw : IsZeroSelfWeightVar w) (Y : ℤ → Matrix m n R)
    (t : ℤ) (v : m) (i : n) :
    starVarSpecific w Y t v i = ∑ j : n, w v i j * Y t v j := by
  rw [starVarSpecific_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw v i, zero_mul,
    zero_add]

/-- Under zero self-weights over a commutative semiring, `starVarSpecific` equals the dot product
$Y_{t,v,:} W_{v,i}$ of the `v`-th row of `Y t` with the weight vector `w v i`. -/
theorem starVarSpecific_apply_eq_dotProduct [Fintype n] [DecidableEq n] [CommSemiring R]
    {w : m → n → n → R} (hw : IsZeroSelfWeightVar w) (Y : ℤ → Matrix m n R)
    (t : ℤ) (v : m) (i : n) :
    starVarSpecific w Y t v i = (fun j ↦ Y t v j) ⬝ᵥ w v i := by
  rw [starVarSpecific_apply_eq_sum hw, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Equal-neighbor regional weights assigning $0$ on the diagonal and $1 / (N - 1)$ off-diagonal. -/
noncomputable def equalNeighborWeight (N : ℕ) : Fin N → Fin N → ℝ :=
  fun i j ↦ if i = j then 0 else (1 : ℝ) / ((N : ℝ) - 1)

/-- Definitional unfolding of `equalNeighborWeight`. -/
theorem equalNeighborWeight_def (N : ℕ) :
    equalNeighborWeight N = fun i j ↦ if i = j then 0 else (1 : ℝ) / ((N : ℝ) - 1) := rfl

/-- Evaluation of `equalNeighborWeight`. -/
@[grind =]
theorem equalNeighborWeight_apply (N : ℕ) (i j : Fin N) :
    equalNeighborWeight N i j = if i = j then 0 else (1 : ℝ) / ((N : ℝ) - 1) := rfl

/-- Diagonal entries of `equalNeighborWeight N` vanish. -/
@[simp, grind =]
theorem equalNeighborWeight_self (N : ℕ) (i : Fin N) :
    equalNeighborWeight N i i = 0 := ite_eq_left rfl

/-- Off-diagonal entries of `equalNeighborWeight N` equal $1 / (N - 1)$. -/
@[simp, grind =]
theorem equalNeighborWeight_of_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    equalNeighborWeight N i j = (1 : ℝ) / ((N : ℝ) - 1) := ite_eq_right h

/-- Equal-neighbor weights are nonnegative for every $N$ and all regions $i, j$. -/
theorem equalNeighborWeight_nonneg {N : ℕ} (i j : Fin N) :
    0 ≤ equalNeighborWeight N i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [equalNeighborWeight_of_ne hij]
    have hN : 1 < N := by
      have hi := i.isLt
      have hj := j.isLt
      have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      omega
    have hN' : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
    exact div_nonneg zero_le_one (by linarith)

/-- For $1 < N$, each row of `equalNeighborWeight N` sums to $1$. -/
theorem sum_equalNeighborWeight {N : ℕ} (hN : 1 < N) (i : Fin N) :
    ∑ j : Fin N, equalNeighborWeight N i j = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), equalNeighborWeight_self, zero_add]
  have hcongr :
      ∑ j ∈ Finset.univ.erase i, equalNeighborWeight N i j =
        ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) / ((N : ℝ) - 1) :=
    Finset.sum_congr rfl fun j hj ↦ equalNeighborWeight_of_ne (Finset.ne_of_mem_erase hj).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN.le, Nat.cast_one]
  have hN' : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  exact mul_one_div_cancel (by linarith)

/-- Weighting a regional vector `x` by `equalNeighborWeight N` averages over `j ≠ i`. -/
theorem sum_erase_equalNeighborWeight_mul (N : ℕ) (i : Fin N) (x : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, equalNeighborWeight N i j * x j =
      (∑ j ∈ Finset.univ.erase i, x j) / ((N : ℝ) - 1) := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [equalNeighborWeight_of_ne (Finset.ne_of_mem_erase hj).symm]
  ring

/-- Zero-diagonal condition $\omega_{i,i} = 0$ for homogeneous regional weights. -/
def IsZeroDiagWeight [Zero R] (ω : n → n → R) : Prop :=
  ∀ i : n, ω i i = 0

/-- Definitional unfolding of `IsZeroDiagWeight`. -/
theorem isZeroDiagWeight_def [Zero R] (ω : n → n → R) :
    IsZeroDiagWeight ω = ∀ i : n, ω i i = 0 := rfl

/-- Logical characterization of `IsZeroDiagWeight`. -/
@[simp, grind =]
theorem isZeroDiagWeight_iff [Zero R] (ω : n → n → R) :
    IsZeroDiagWeight ω ↔ ∀ i : n, ω i i = 0 := Iff.rfl

/-- Equal-neighbor weights have zero diagonal. -/
theorem isZeroDiagWeight_equalNeighborWeight (N : ℕ) :
    IsZeroDiagWeight (equalNeighborWeight N) := equalNeighborWeight_self N

/-- Repeating a zero-diagonal regional weight across variables yields zero self-weights. -/
theorem IsZeroDiagWeight.isZeroSelfWeightVar [Zero R] {ω : n → n → R}
    (hω : IsZeroDiagWeight ω) : IsZeroSelfWeightVar (fun _ : m ↦ ω) := fun _ i ↦ hω i

/-- Regional weight matrix $\tilde{W} = [W_1, \dots, W_N]' \in R^{N \times N}$. -/
def tildeW (ω : n → n → R) : Matrix n n R := Matrix.of ω

/-- Definitional unfolding of `tildeW`. -/
theorem tildeW_def (ω : n → n → R) : tildeW ω = Matrix.of ω := rfl

/-- Entrywise evaluation of `tildeW`. -/
@[simp, grind =]
theorem tildeW_apply (ω : n → n → R) (i j : n) : tildeW ω i j = ω i j := rfl

/-- Global VAR Kronecker link matrix $W = \tilde{W} \otimes \tilde{I}_M$. -/
def gvarLinkMatrix [Mul R] (ω : n → n → R) (tildeI : Matrix s m R) : Matrix (n × s) (n × m) R :=
  tildeW ω ⊗ₖ tildeI

/-- Definitional unfolding of `gvarLinkMatrix`. -/
theorem gvarLinkMatrix_def [Mul R] (ω : n → n → R) (tildeI : Matrix s m R) :
    gvarLinkMatrix ω tildeI = tildeW ω ⊗ₖ tildeI := rfl

/-- Entrywise evaluation of `gvarLinkMatrix`. -/
@[simp, grind =]
theorem gvarLinkMatrix_apply [Mul R] (ω : n → n → R) (tildeI : Matrix s m R)
    (r : n × s) (c : n × m) :
    gvarLinkMatrix ω tildeI r c = ω r.1 c.1 * tildeI r.2 c.2 := rfl

/-- Specialization of `gvarLinkMatrix` when $\tilde{I}_M = I_M$. -/
theorem gvarLinkMatrix_one [DecidableEq m] [MulZeroOneClass R] (ω : n → n → R) :
    gvarLinkMatrix ω (1 : Matrix m m R) = tildeW ω ⊗ₖ (1 : Matrix m m R) := rfl

/-- Every `(i, j)` regional block of `gvarLinkMatrix ω 1` equals $\omega_{i,j} I_M$. -/
theorem gvarLinkMatrix_one_block [DecidableEq m] [MulZeroOneClass R] (ω : n → n → R) (i j : n) :
    Matrix.of (fun v w : m ↦ gvarLinkMatrix ω (1 : Matrix m m R) (i, v) (j, w)) =
      ω i j • (1 : Matrix m m R) := by
  ext v w; simp [Matrix.smul_apply]

/-- Under zero-diagonal weights, every diagonal regional block `(i, i)` of `gvarLinkMatrix ω 1`
is the zero matrix. -/
theorem gvarLinkMatrix_one_diag_block_eq_zero [DecidableEq m] [MulZeroOneClass R]
    {ω : n → n → R} (hω : IsZeroDiagWeight ω) (i : n) :
    Matrix.of (fun v w : m ↦ gvarLinkMatrix ω (1 : Matrix m m R) (i, v) (i, w)) = 0 := by
  ext v w; simp [hω i]

/-- Star-variable matrix process $Y_t^* = \tilde{I}_M Y_t \tilde{W}' \in R^{S \times N}$ associated
with homogeneous regional weights $\omega$ and variable selector $\tilde{I}_M$. -/
def starVarHom [Fintype m] [Fintype n] [Semiring R]
    (ω : n → n → R) (tildeI : Matrix s m R) (Y : ℤ → Matrix m n R) (t : ℤ) : Matrix s n R :=
  tildeI * Y t * (tildeW ω)ᵀ

/-- Definitional unfolding of `starVarHom`. -/
theorem starVarHom_def [Fintype m] [Fintype n] [Semiring R]
    (ω : n → n → R) (tildeI : Matrix s m R) (Y : ℤ → Matrix m n R) (t : ℤ) :
    starVarHom ω tildeI Y t = tildeI * Y t * (tildeW ω)ᵀ := rfl

/-- Entrywise formula for `starVarHom`. -/
@[simp, grind =]
theorem starVarHom_apply [Fintype m] [Fintype n] [Semiring R]
    (ω : n → n → R) (tildeI : Matrix s m R) (Y : ℤ → Matrix m n R) (t : ℤ) (w : s) (i : n) :
    starVarHom ω tildeI Y t w i = ∑ j : n, (tildeI * Y t) w j * ω i j := by
  simp [starVarHom, Matrix.mul_apply]

/-- When $\tilde{I}_M = I_M$, the $i$-th regional column of `starVarHom ω 1 Y t` equals
$Y_t W_i$. -/
theorem starVarHom_one_col [Fintype m] [DecidableEq m] [Fintype n] [Semiring R]
    (ω : n → n → R) (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    (fun v ↦ starVarHom ω (1 : Matrix m m R) Y t v i) = Y t *ᵥ ω i := by
  ext v; simp [Matrix.mulVec, dotProduct]

/-- Under zero-diagonal weights over a commutative semiring, `starVarHom ω 1 Y` coincides with
`starVarSpecific` for the variable-independent weight family `fun _ ↦ ω`. -/
theorem starVarHom_one_eq_starVarSpecific [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommSemiring R] {ω : n → n → R} (hω : IsZeroDiagWeight ω) (Y : ℤ → Matrix m n R) :
    starVarHom ω (1 : Matrix m m R) Y = starVarSpecific (fun _ ↦ ω) Y := by
  ext t v i
  rw [congrFun (starVarHom_one_col ω Y t i) v,
    starVarSpecific_apply_eq_dotProduct hω.isZeroSelfWeightVar]
  rfl

/-- Stacked star-variable theorem: columnwise vectorization of $Y_t^* = \tilde{I}_M Y_t \tilde{W}'$
satisfies $\mathrm{vec}(Y_t^*) = (\tilde{W} \otimes \tilde{I}_M)\,\mathrm{vec}(Y_t)$. -/
@[simp, grind =]
theorem vec_starVarHom_eq_gvarLinkMatrix_mulVec [Fintype m] [Fintype n] [CommSemiring R]
    (ω : n → n → R) (tildeI : Matrix s m R) (Y : ℤ → Matrix m n R) (t : ℤ) :
    (starVarHom ω tildeI Y t).vec = gvarLinkMatrix ω tildeI *ᵥ (Y t).vec := by
  rw [starVarHom, gvarLinkMatrix, Matrix.kronecker_mulVec_vec]

end StarVariables

/-! ### Structural and Reduced-Form GVAR -/

section StructuralAndReducedForm

variable {n m s R : Type*} {p : ℕ} [Fintype n] [DecidableEq n] [Fintype s]

/-- Structural contemporaneous GVAR matrix
$\mathcal{G}_0 = I_{MN} - \mathcal{B}_{0,\varobslash} W$. -/
def structuralG0 [DecidableEq m] [Ring R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R) : Matrix (n × m) (n × m) R :=
  1 - Matrix.blockDiagRect B₀ * W

/-- Definitional unfolding of `structuralG0`. -/
theorem structuralG0_def [DecidableEq m] [Ring R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R) :
    structuralG0 B₀ W = 1 - Matrix.blockDiagRect B₀ * W := rfl

/-- Entrywise formula for `structuralG0`. -/
@[grind =]
theorem structuralG0_apply [DecidableEq m] [Ring R]
    (B₀ : n → Matrix m s R) (W : Matrix (n × s) (n × m) R) (r c : n × m) :
    structuralG0 B₀ W r c =
      (1 : Matrix (n × m) (n × m) R) r c - (Matrix.blockDiagRect B₀ * W) r c := rfl

/-- Structural lag coefficient matrix
$\mathcal{A}_{j,\varobslash} + \mathcal{B}_{j,\varobslash} W$. -/
def structuralLagMatrix [Semiring R] (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) : Matrix (n × m) (n × m) R :=
  Matrix.blockDiagRect A_j + Matrix.blockDiagRect B_j * W

/-- Definitional unfolding of `structuralLagMatrix`. -/
theorem structuralLagMatrix_def [Semiring R] (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) :
    structuralLagMatrix A_j B_j W = Matrix.blockDiagRect A_j + Matrix.blockDiagRect B_j * W := rfl

/-- Entrywise formula for `structuralLagMatrix`. -/
@[grind =]
theorem structuralLagMatrix_apply [Semiring R] (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) (r c : n × m) :
    structuralLagMatrix A_j B_j W r c =
      Matrix.blockDiagRect A_j r c + (Matrix.blockDiagRect B_j * W) r c := rfl

/-- Block-entry formula for $\mathcal{B}_{j,\varobslash}(\tilde{W} \otimes \tilde{I}_M)$: its
`(i, k)` regional block is $\omega_{i,k} B_j^{(i)} \tilde{I}_M$. -/
@[simp, grind =]
theorem blockDiagRect_mul_gvarLinkMatrix_apply [CommSemiring R] (B_j : n → Matrix m s R)
    (ω : n → n → R) (tildeI : Matrix s m R) (i k : n) (v w : m) :
    (Matrix.blockDiagRect B_j * gvarLinkMatrix ω tildeI) (i, v) (k, w) =
      ω i k * (B_j i * tildeI) v w := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [blockDiagRect_apply_same, gvarLinkMatrix_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · exact fun r _ hri ↦ Finset.sum_eq_zero fun u _ ↦ by simp [Matrix.blockDiagRect_apply, hri.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Reduced-form VAR lag matrix
$\mathcal{G}_0^{-1}(\mathcal{A}_{j,\varobslash} + \mathcal{B}_{j,\varobslash} W)$. -/
noncomputable def reducedFormLagMatrix [Fintype m] [DecidableEq m] [CommRing R]
    (B₀ : n → Matrix m s R) (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) : Matrix (n × m) (n × m) R :=
  (structuralG0 B₀ W)⁻¹ * structuralLagMatrix A_j B_j W

/-- Definitional unfolding of `reducedFormLagMatrix`. -/
theorem reducedFormLagMatrix_def [Fintype m] [DecidableEq m] [CommRing R]
    (B₀ : n → Matrix m s R) (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) :
    reducedFormLagMatrix B₀ A_j B_j W =
      (structuralG0 B₀ W)⁻¹ * structuralLagMatrix A_j B_j W := rfl

/-- Structural-form equivalence: when $q = p$ and $y_t^* = W y_t$, `SatisfiesStackedGVAR` holds iff
$\mathcal{G}_0 y_t = \sum_{j=1}^p (\mathcal{A}_{j,\varobslash} + \mathcal{B}_{j,\varobslash} W)
y_{t-j} + u_t$. -/
theorem satisfiesStackedGVAR_eq_lags_iff_structural [Fintype m] [DecidableEq m] [Ring R]
    (A : Fin p → n → Matrix m m R) (B : Fin (p + 1) → n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) (y : ℤ → n × m → R) (u : ℤ → n × m → R) :
    SatisfiesStackedGVAR A B y (fun t ↦ W *ᵥ y t) u ↔
      ∀ t : ℤ,
        structuralG0 (B 0) W *ᵥ y t =
          (∑ j : Fin p, structuralLagMatrix (A j) (B j.succ) W *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
            u t := by
  rw [satisfiesStackedGVAR_iff]
  refine forall_congr' fun t ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    Matrix.mulVec_mulVec, structuralG0, Matrix.sub_mulVec, Matrix.one_mulVec,
    structuralLagMatrix, Matrix.add_mulVec, Finset.sum_add_distrib]
  set sA := ∑ j : Fin p, Matrix.blockDiagRect (A j) *ᵥ y (t - ((j : ℕ) + 1 : ℤ))
  set sB := ∑ j : Fin p, (Matrix.blockDiagRect (B j.succ) * W) *ᵥ y (t - ((j : ℕ) + 1 : ℤ))
  set b0 := (Matrix.blockDiagRect (B 0) * W) *ᵥ y t
  constructor <;> intro h
  · exact (congrArg (· - b0) h).trans (by abel)
  · exact (by abel : y t = (y t - b0) + b0).trans ((congrArg (· + b0) h).trans (by abel))

private theorem mulVec_sum {ι α β : Type*} [Fintype β] [NonUnitalNonAssocSemiring R]
    (M : Matrix α β R) (S : Finset ι) (f : ι → β → R) :
    M *ᵥ (∑ i ∈ S, f i) = ∑ i ∈ S, M *ᵥ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, Matrix.mulVec_add, ih]

/-- Reduced-form equivalence: over a commutative ring, when $\mathcal{G}_0$ is invertible, the
structural GVAR equation holds iff $y_t$ satisfies the reduced-form VAR equation. -/
theorem structuralGVAR_iff_reducedForm [Fintype m] [DecidableEq m] [CommRing R]
    (A : Fin p → n → Matrix m m R) (B : Fin (p + 1) → n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) (y : ℤ → n × m → R) (u : ℤ → n × m → R)
    (hG0 : IsUnit (structuralG0 (B 0) W)) :
    (∀ t : ℤ,
      structuralG0 (B 0) W *ᵥ y t =
        (∑ j : Fin p, structuralLagMatrix (A j) (B j.succ) W *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
          u t) ↔
      ∀ t : ℤ,
        y t =
          (∑ j : Fin p,
            reducedFormLagMatrix (B 0) (A j) (B j.succ) W *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
            (structuralG0 (B 0) W)⁻¹ *ᵥ u t := by
  have hdet : IsUnit (structuralG0 (B 0) W).det := (Matrix.isUnit_iff_isUnit_det _).mp hG0
  refine forall_congr' fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg ((structuralG0 (B 0) W)⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_add, mulVec_sum] at hmul
    simpa only [Matrix.mulVec_mulVec, reducedFormLagMatrix] using hmul
  · have hmul := congrArg (structuralG0 (B 0) W *ᵥ ·) h
    rw [Matrix.mulVec_add, mulVec_sum, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hmul
    refine hmul.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_mulVec, reducedFormLagMatrix, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Direct equivalence between `SatisfiesStackedGVAR` (with $q = p$ and $y_t^* = W y_t$) and the
reduced-form VAR equation when $\mathcal{G}_0$ is invertible. -/
theorem satisfiesStackedGVAR_eq_lags_iff_reducedForm [Fintype m] [DecidableEq m] [CommRing R]
    (A : Fin p → n → Matrix m m R) (B : Fin (p + 1) → n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) (y : ℤ → n × m → R) (u : ℤ → n × m → R)
    (hG0 : IsUnit (structuralG0 (B 0) W)) :
    SatisfiesStackedGVAR A B y (fun t ↦ W *ᵥ y t) u ↔
      ∀ t : ℤ,
        y t =
          (∑ j : Fin p,
            reducedFormLagMatrix (B 0) (A j) (B j.succ) W *ᵥ y (t - ((j : ℕ) + 1 : ℤ))) +
            (structuralG0 (B 0) W)⁻¹ *ᵥ u t :=
  (satisfiesStackedGVAR_eq_lags_iff_structural A B W y u).trans
    (structuralGVAR_iff_reducedForm A B W y u hG0)

end StructuralAndReducedForm

end Papers.arxiv_2602_12710
