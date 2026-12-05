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

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2602_12710.GlobalVAR
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular Global VAR Specifications, Nilpotency, and Invertibility

This module formalizes triangular regional weight orders `IsTriangularWeight`, block
lower-triangularity (`IsBlockLowerTriangular`, `IsStrictlyBlockLowerTriangular`, and
`IsUnitBlockLowerTriangular`), nilpotency of $\mathcal{B}_{0,\varobslash} W$, guaranteed
invertibility, determinant $1$, and truncated Neumann series inversion of $\mathcal{G}_0$,
lexicographic and `finProdFinEquiv` entrywise lower-triangular bridges, a non-triangular singular
counterexample, and a non-degenerate $N = M = 2$ triangular GVAR witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_12710.IsTriangularWeight`,
  `Papers.arxiv_2602_12710.IsBlockLowerTriangular`,
  `Papers.arxiv_2602_12710.IsStrictlyBlockLowerTriangular`,
  `Papers.arxiv_2602_12710.IsUnitBlockLowerTriangular`: triangular regional weight and
  blockwise lower-triangular matrix predicates.
* `Papers.arxiv_2602_12710.isUnit_structuralG0_of_isTriangularWeight`,
  `Papers.arxiv_2602_12710.det_structuralG0_of_isTriangularWeight`,
  `Papers.arxiv_2602_12710.inv_structuralG0_of_isTriangularWeight`,
  `Papers.arxiv_2602_12710.isUnitBlockLowerTriangular_structuralG0`,
  `Papers.arxiv_2602_12710.isUnitBlockLowerTriangular_structuralG0_inv`,
  `Papers.arxiv_2602_12710.isBlockLowerTriangular_reducedFormLagMatrix`: nilpotency, guaranteed
  invertibility, determinant $1$, truncated Neumann series inverse, and block lower-triangular
  closure for all structural and reduced-form GVAR matrices.
* `Papers.arxiv_2602_12710.finProdFinEquivOrderIso`,
  `IsUnitBlockLowerTriangular.isLowerTriangular_reindex_finProdFinEquiv`,
  `IsUnitBlockLowerTriangular.isLowerTriangular_and_diag_pos_reindex_finProdFinEquiv`:
  entrywise lower-triangular and positive-diagonal Cholesky factor bridges.
* `Papers.arxiv_2602_12710.exists_not_isUnit_structuralG0_nonTriangular`,
  `Papers.arxiv_2602_12710.exists_nontrivial_triangular_gvar_model`: non-triangular singular
  counterexample and joint non-degenerate triangular GVAR witness.

## Source correspondence

* Kidik and Bauer, `arXiv:2602.12710v1`, Section 2 (`main.tex`, lines 285–307), plus
  unit-diagonal block lower-triangular and Cholesky factor properties referenced in Section 3
  (line 383) and Section 4 (lines 468–478).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2602_12710

/-! ### Triangular GVAR Specification, Nilpotency, and Guaranteed Invertibility -/

section TriangularGVAR

variable {ι α n m s R : Type*}

/-- Triangular regional weight condition $\omega_{i,j} = 0$ for $i \le j$: region $i$ receives
spillover weights only from strictly earlier regions $j < i$. -/
def IsTriangularWeight [Preorder n] [Zero R] (ω : n → n → R) : Prop :=
  ∀ i j : n, i ≤ j → ω i j = 0

/-- Definitional unfolding of `IsTriangularWeight`. -/
theorem isTriangularWeight_def [Preorder n] [Zero R] (ω : n → n → R) :
    IsTriangularWeight ω = ∀ i j : n, i ≤ j → ω i j = 0 := rfl

/-- Logical characterization of `IsTriangularWeight`. -/
@[simp, grind =]
theorem isTriangularWeight_iff [Preorder n] [Zero R] (ω : n → n → R) :
    IsTriangularWeight ω ↔ ∀ i j : n, i ≤ j → ω i j = 0 := Iff.rfl

/-- Every triangular regional weight function has zero diagonal weights. -/
theorem IsTriangularWeight.isZeroDiagWeight [Preorder n] [Zero R] {ω : n → n → R}
    (hω : IsTriangularWeight ω) : IsZeroDiagWeight ω := fun i ↦ hω i i le_rfl

/-- Block lower-triangularity on `n × m` with respect to the regional order on `n`: all blocks
`(i, j)` with `i < j` vanish. -/
def IsBlockLowerTriangular [LT n] [Zero R] (C : Matrix (n × m) (n × m) R) : Prop :=
  ∀ (i j : n) (v₁ v₂ : m), i < j → C (i, v₁) (j, v₂) = 0

/-- Definitional unfolding of `IsBlockLowerTriangular`. -/
theorem isBlockLowerTriangular_def [LT n] [Zero R] (C : Matrix (n × m) (n × m) R) :
    IsBlockLowerTriangular C = ∀ (i j : n) (v₁ v₂ : m), i < j → C (i, v₁) (j, v₂) = 0 := rfl

/-- Logical characterization of `IsBlockLowerTriangular`. -/
theorem isBlockLowerTriangular_iff [LT n] [Zero R] (C : Matrix (n × m) (n × m) R) :
    IsBlockLowerTriangular C ↔ ∀ (i j : n) (v₁ v₂ : m), i < j → C (i, v₁) (j, v₂) = 0 := Iff.rfl

/-- Strict block lower-triangularity on `n × m`: all blocks `(i, j)` with `i ≤ j` vanish. -/
def IsStrictlyBlockLowerTriangular [LE n] [Zero R] (C : Matrix (n × m) (n × m) R) : Prop :=
  ∀ (i j : n) (v₁ v₂ : m), i ≤ j → C (i, v₁) (j, v₂) = 0

/-- Definitional unfolding of `IsStrictlyBlockLowerTriangular`. -/
theorem isStrictlyBlockLowerTriangular_def [LE n] [Zero R] (C : Matrix (n × m) (n × m) R) :
    IsStrictlyBlockLowerTriangular C = ∀ (i j : n) (v₁ v₂ : m), i ≤ j → C (i, v₁) (j, v₂) = 0 :=
  rfl

/-- Logical characterization of `IsStrictlyBlockLowerTriangular`. -/
theorem isStrictlyBlockLowerTriangular_iff [LE n] [Zero R] (C : Matrix (n × m) (n × m) R) :
    IsStrictlyBlockLowerTriangular C ↔ ∀ (i j : n) (v₁ v₂ : m), i ≤ j → C (i, v₁) (j, v₂) = 0 :=
  Iff.rfl

/-- Every strictly block lower-triangular matrix is block lower-triangular. -/
theorem IsStrictlyBlockLowerTriangular.isBlockLowerTriangular [Preorder n] [Zero R]
    {C : Matrix (n × m) (n × m) R} (hC : IsStrictlyBlockLowerTriangular C) :
    IsBlockLowerTriangular C := fun i j v₁ v₂ hij ↦ hC i j v₁ v₂ hij.le

/-- Unit-diagonal block lower-triangularity on `n × m`: block lower-triangular with every `(i, i)`
diagonal block equal to the $m \times m$ identity matrix. -/
def IsUnitBlockLowerTriangular [LT n] [DecidableEq m] [Zero R] [One R]
    (C : Matrix (n × m) (n × m) R) : Prop :=
  IsBlockLowerTriangular C ∧ ∀ (i : n) (v₁ v₂ : m), C (i, v₁) (i, v₂) = (1 : Matrix m m R) v₁ v₂

/-- Definitional unfolding of `IsUnitBlockLowerTriangular`. -/
theorem isUnitBlockLowerTriangular_def [LT n] [DecidableEq m] [Zero R] [One R]
    (C : Matrix (n × m) (n × m) R) :
    IsUnitBlockLowerTriangular C =
      (IsBlockLowerTriangular C ∧
        ∀ (i : n) (v₁ v₂ : m), C (i, v₁) (i, v₂) = (1 : Matrix m m R) v₁ v₂) := rfl

/-- Logical characterization of `IsUnitBlockLowerTriangular`. -/
theorem isUnitBlockLowerTriangular_iff [LT n] [DecidableEq m] [Zero R] [One R]
    (C : Matrix (n × m) (n × m) R) :
    IsUnitBlockLowerTriangular C ↔
      IsBlockLowerTriangular C ∧
        ∀ (i : n) (v₁ v₂ : m), C (i, v₁) (i, v₂) = (1 : Matrix m m R) v₁ v₂ := Iff.rfl

/-- A unit-diagonal block lower-triangular matrix is block lower-triangular. -/
theorem IsUnitBlockLowerTriangular.isBlockLowerTriangular [LT n] [DecidableEq m] [Zero R] [One R]
    {C : Matrix (n × m) (n × m) R} (hC : IsUnitBlockLowerTriangular C) :
    IsBlockLowerTriangular C := hC.1

/-- Diagonal entries of a unit-diagonal block lower-triangular matrix equal `1`. -/
theorem IsUnitBlockLowerTriangular.apply_diag [LT n] [DecidableEq m] [Zero R] [One R]
    {C : Matrix (n × m) (n × m) R} (hC : IsUnitBlockLowerTriangular C) (i : n) (v : m) :
    C (i, v) (i, v) = 1 := by rw [hC.2 i v v, Matrix.one_apply_eq]

/-- Off-diagonal entries within a regional diagonal block `(i, i)` of a unit-diagonal block
lower-triangular matrix vanish. -/
theorem IsUnitBlockLowerTriangular.apply_same_of_ne [LT n] [DecidableEq m] [Zero R] [One R]
    {C : Matrix (n × m) (n × m) R} (hC : IsUnitBlockLowerTriangular C)
    (i : n) {v₁ v₂ : m} (hv : v₁ ≠ v₂) :
    C (i, v₁) (i, v₂) = 0 := by rw [hC.2 i v₁ v₂, Matrix.one_apply_ne hv]

/-- The zero matrix is block lower-triangular. -/
@[simp]
theorem isBlockLowerTriangular_zero [LT n] [Zero R] :
    IsBlockLowerTriangular (0 : Matrix (n × m) (n × m) R) := fun _ _ _ _ _ ↦ rfl

/-- The identity matrix is unit-diagonal block lower-triangular. -/
@[simp]
theorem isUnitBlockLowerTriangular_one [Preorder n] [DecidableEq n] [DecidableEq m]
    [Zero R] [One R] :
    IsUnitBlockLowerTriangular (1 : Matrix (n × m) (n × m) R) := by
  refine ⟨fun i j v₁ v₂ hij ↦ Matrix.one_apply_ne fun h ↦ hij.ne (congrArg Prod.fst h),
    fun i v₁ v₂ ↦ ?_⟩
  rcases eq_or_ne v₁ v₂ with rfl | hv
  · simp
  · rw [Matrix.one_apply_ne (fun h ↦ hv (Prod.mk.inj h).2), Matrix.one_apply_ne hv]

/-- The identity matrix is block lower-triangular. -/
@[simp]
theorem isBlockLowerTriangular_one [Preorder n] [DecidableEq n] [DecidableEq m] [Zero R] [One R] :
    IsBlockLowerTriangular (1 : Matrix (n × m) (n × m) R) := isUnitBlockLowerTriangular_one.1

/-- Every regional block-diagonal matrix `Matrix.blockDiagRect D` is block lower-triangular. -/
@[simp]
theorem isBlockLowerTriangular_blockDiagRect [Preorder n] [DecidableEq n] [Zero R]
    (D : n → Matrix m m R) :
    IsBlockLowerTriangular (Matrix.blockDiagRect D) :=
  fun _ _ v₁ v₂ hij ↦ blockDiagRect_apply_of_ne D v₁ v₂ hij.ne

/-- Block lower-triangular matrices are closed under addition. -/
theorem IsBlockLowerTriangular.add [LT n] [AddZeroClass R]
    {C₁ C₂ : Matrix (n × m) (n × m) R} (h₁ : IsBlockLowerTriangular C₁)
    (h₂ : IsBlockLowerTriangular C₂) :
    IsBlockLowerTriangular (C₁ + C₂) :=
  fun i j v₁ v₂ hij ↦ by simp [h₁ i j v₁ v₂ hij, h₂ i j v₁ v₂ hij]

/-- Block lower-triangular matrices are closed under negation. -/
theorem IsBlockLowerTriangular.neg [LT n] [NegZeroClass R]
    {C : Matrix (n × m) (n × m) R} (h : IsBlockLowerTriangular C) :
    IsBlockLowerTriangular (-C) := fun i j v₁ v₂ hij ↦ by simp [h i j v₁ v₂ hij]

/-- Block lower-triangular matrices are closed under subtraction. -/
theorem IsBlockLowerTriangular.sub [LT n] [SubNegZeroMonoid R]
    {C₁ C₂ : Matrix (n × m) (n × m) R} (h₁ : IsBlockLowerTriangular C₁)
    (h₂ : IsBlockLowerTriangular C₂) :
    IsBlockLowerTriangular (C₁ - C₂) :=
  fun i j v₁ v₂ hij ↦ by simp [h₁ i j v₁ v₂ hij, h₂ i j v₁ v₂ hij]

/-- Block lower-triangular matrices are closed under scalar multiplication. -/
theorem IsBlockLowerTriangular.smul [LT n] [Zero R] [SMulZeroClass α R]
    (c : α) {C : Matrix (n × m) (n × m) R} (h : IsBlockLowerTriangular C) :
    IsBlockLowerTriangular (c • C) := fun i j v₁ v₂ hij ↦ by simp [h i j v₁ v₂ hij]

/-- Block lower-triangular matrices are closed under finite sums. -/
theorem isBlockLowerTriangular_sum [LT n] [AddCommMonoid R]
    (S : Finset ι) {C : ι → Matrix (n × m) (n × m) R}
    (h : ∀ k ∈ S, IsBlockLowerTriangular (C k)) :
    IsBlockLowerTriangular (∑ k ∈ S, C k) := fun i j v₁ v₂ hij ↦ by
  rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun k hk ↦ h k hk i j v₁ v₂ hij

/-- Block lower-triangular matrices are closed under matrix multiplication. -/
theorem IsBlockLowerTriangular.mul [Fintype n] [LinearOrder n] [Fintype m]
    [NonUnitalNonAssocSemiring R] {C₁ C₂ : Matrix (n × m) (n × m) R}
    (h₁ : IsBlockLowerTriangular C₁) (h₂ : IsBlockLowerTriangular C₂) :
    IsBlockLowerTriangular (C₁ * C₂) := by
  intro i j v₁ v₂ hij
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hik : i < k
  · rw [h₁ i k v₁ w hik, zero_mul]
  · rw [h₂ k j w v₂ (lt_of_le_of_lt (not_lt.mp hik) hij), mul_zero]

/-- On each regional diagonal block `(i, i)`, a product of block lower-triangular matrices
multiplies the `(i, i)` blocks directly. -/
theorem mul_apply_same_of_isBlockLowerTriangular [Fintype n] [LinearOrder n] [Fintype m]
    [NonUnitalNonAssocSemiring R] {C₁ C₂ : Matrix (n × m) (n × m) R}
    (h₁ : IsBlockLowerTriangular C₁) (h₂ : IsBlockLowerTriangular C₂) (i : n) (v₁ v₂ : m) :
    (C₁ * C₂) (i, v₁) (i, v₂) = ∑ w : m, C₁ (i, v₁) (i, w) * C₂ (i, w) (i, v₂) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · intro k _ hki
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [h₂ k i w v₂ hlt, mul_zero]
    · rw [h₁ i k v₁ w hgt, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Block lower-triangular matrices are closed under natural powers. -/
theorem IsBlockLowerTriangular.pow [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m]
    [Semiring R] {C : Matrix (n × m) (n × m) R} (h : IsBlockLowerTriangular C) (k : ℕ) :
    IsBlockLowerTriangular (C ^ k) := by
  induction k with
  | zero => exact isBlockLowerTriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- Unit-diagonal block lower-triangular matrices are closed under multiplication. -/
theorem IsUnitBlockLowerTriangular.mul [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] {C₁ C₂ : Matrix (n × m) (n × m) R}
    (h₁ : IsUnitBlockLowerTriangular C₁) (h₂ : IsUnitBlockLowerTriangular C₂) :
    IsUnitBlockLowerTriangular (C₁ * C₂) := by
  refine ⟨h₁.1.mul h₂.1, fun i v₁ v₂ ↦ ?_⟩
  rw [mul_apply_same_of_isBlockLowerTriangular h₁.1 h₂.1]
  simp_rw [h₁.2, h₂.2, ← Matrix.mul_apply, Matrix.one_mul]

private theorem pow_apply_eq_zero_of_isStrictlyBlockLowerTriangular
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Semiring R]
    {L : Matrix (n × m) (n × m) R} (hL : IsStrictlyBlockLowerTriangular L)
    (e : n ≃o Fin (Fintype.card n)) :
    ∀ (k : ℕ) (i j : n) (v₁ v₂ : m), (e i).1 < (e j).1 + k → (L ^ k) (i, v₁) (j, v₂) = 0 := by
  intro k
  induction k with
  | zero =>
      intro i j v₁ v₂ hlt
      rw [pow_zero, Matrix.one_apply_ne]
      intro heq
      have hij : i = j := congrArg Prod.fst heq
      subst hij; omega
  | succ k ih =>
      intro i j v₁ v₂ hlt
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hrj : (e r).1 ≤ (e j).1
      · rw [hL r j w v₂ (e.le_iff_le.mp (Fin.le_def.mpr hrj)), mul_zero]
      · rw [ih i r v₁ w (by omega), zero_mul]

/-- Every strictly block lower-triangular matrix on `n × m` is nilpotent at exponent
`Fintype.card n`. -/
theorem IsStrictlyBlockLowerTriangular.pow_card_eq_zero
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Semiring R]
    {L : Matrix (n × m) (n × m) R} (hL : IsStrictlyBlockLowerTriangular L) :
    L ^ Fintype.card n = 0 := by
  let e : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  ext ⟨i, v₁⟩ ⟨j, v₂⟩
  exact pow_apply_eq_zero_of_isStrictlyBlockLowerTriangular hL e _ _ _ _ _
    (by have := (e i).isLt; omega)

private theorem one_sub_mul_geom_sum [Ring α] (M : α) (K : ℕ) :
    (1 - M) * (∑ k ∈ Finset.range K, M ^ k) = 1 - M ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel

private theorem geom_sum_mul_one_sub [Ring α] (M : α) (K : ℕ) :
    (∑ k ∈ Finset.range K, M ^ k) * (1 - M) = 1 - M ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel

/-- Truncated Neumann series in a strictly block lower-triangular matrix is unit-diagonal block
lower-triangular. -/
theorem IsStrictlyBlockLowerTriangular.isUnitBlockLowerTriangular_geom_sum
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Semiring R]
    {L : Matrix (n × m) (n × m) R} (hL : IsStrictlyBlockLowerTriangular L) :
    IsUnitBlockLowerTriangular (∑ k ∈ Finset.range (Fintype.card n), L ^ k) := by
  refine ⟨isBlockLowerTriangular_sum _ fun k _ ↦ hL.isBlockLowerTriangular.pow k, fun i v₁ v₂ ↦ ?_⟩
  have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single 0]
  · rw [pow_zero]; exact isUnitBlockLowerTriangular_one.2 i v₁ v₂
  · intro k _ hk0
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [pow_succ, mul_apply_same_of_isBlockLowerTriangular
      (hL.isBlockLowerTriangular.pow k') hL.isBlockLowerTriangular]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [hL i i w v₂ le_rfl, mul_zero]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr hpos) h0

/-- Under triangular regional weights, `gvarLinkMatrix ω tildeI` is strictly block
lower-triangular. -/
theorem isStrictlyBlockLowerTriangular_gvarLinkMatrix [Preorder n] [MulZeroClass R]
    {ω : n → n → R} (hω : IsTriangularWeight ω) (tildeI : Matrix m m R) :
    IsStrictlyBlockLowerTriangular (gvarLinkMatrix ω tildeI) :=
  fun i j _ _ hij ↦ by simp [hω i j hij]

/-- Under triangular regional weights, `gvarLinkMatrix ω 1` is block lower-triangular. -/
theorem isBlockLowerTriangular_gvarLinkMatrix_one [Preorder n] [DecidableEq m] [MulZeroOneClass R]
    {ω : n → n → R} (hω : IsTriangularWeight ω) :
    IsBlockLowerTriangular (gvarLinkMatrix ω (1 : Matrix m m R)) :=
  (isStrictlyBlockLowerTriangular_gvarLinkMatrix hω 1).isBlockLowerTriangular

/-- Under triangular regional weights, $\mathcal{B}_{0,\varobslash}(\tilde{W} \otimes \tilde{I}_M)$
is strictly block lower-triangular. -/
theorem isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix
    [Fintype n] [Preorder n] [DecidableEq n] [Fintype s] [Semiring R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    IsStrictlyBlockLowerTriangular (Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI) := by
  intro i j v₁ v₂ hij
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  rcases eq_or_ne i r with rfl | hir
  · simp [hω i j hij]
  · simp [hir]

/-- Under triangular regional weights, $\mathcal{B}_{0,\varobslash}(\tilde{W} \otimes \tilde{I}_M)$
is nilpotent at exponent `Fintype.card n`. -/
theorem pow_card_blockDiagRect_mul_gvarLinkMatrix_eq_zero
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [Semiring R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    (Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI) ^ Fintype.card n = 0 :=
  (isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix B₀ hω tildeI).pow_card_eq_zero

/-- Under triangular regional weights, $\mathcal{G}_0 = I_{MN} - \mathcal{B}_{0,\varobslash} W$
is unit-diagonal block lower-triangular. -/
theorem isUnitBlockLowerTriangular_structuralG0
    [Fintype n] [LinearOrder n] [DecidableEq m] [Fintype s] [Ring R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    IsUnitBlockLowerTriangular (structuralG0 B₀ (gvarLinkMatrix ω tildeI)) := by
  have hstrict := isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix B₀ hω tildeI
  refine ⟨isBlockLowerTriangular_one.sub hstrict.isBlockLowerTriangular, fun i v₁ v₂ ↦ ?_⟩
  rw [structuralG0_apply, hstrict i i v₁ v₂ le_rfl, sub_zero]
  exact isUnitBlockLowerTriangular_one.2 i v₁ v₂

/-- Under triangular regional weights, $\mathcal{G}_0$ is block lower-triangular. -/
theorem isBlockLowerTriangular_structuralG0
    [Fintype n] [LinearOrder n] [DecidableEq m] [Fintype s] [Ring R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    IsBlockLowerTriangular (structuralG0 B₀ (gvarLinkMatrix ω tildeI)) :=
  (isUnitBlockLowerTriangular_structuralG0 B₀ hω tildeI).1

/-- Guaranteed invertibility of $\mathcal{G}_0$ under triangular regional weights. -/
theorem isUnit_structuralG0_of_isTriangularWeight
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [Ring R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    IsUnit (structuralG0 B₀ (gvarLinkMatrix ω tildeI)) := by
  let M := Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI
  let S := ∑ k ∈ Finset.range (Fintype.card n), M ^ k
  have hnil : M ^ Fintype.card n = 0 :=
    pow_card_blockDiagRect_mul_gvarLinkMatrix_eq_zero B₀ hω tildeI
  have h1 : structuralG0 B₀ (gvarLinkMatrix ω tildeI) * S = 1 := by
    change (1 - M) * S = 1; rw [one_sub_mul_geom_sum, hnil, sub_zero]
  have h2 : S * structuralG0 B₀ (gvarLinkMatrix ω tildeI) = 1 := by
    change S * (1 - M) = 1; rw [geom_sum_mul_one_sub, hnil, sub_zero]
  exact ⟨⟨structuralG0 B₀ (gvarLinkMatrix ω tildeI), S, h1, h2⟩, rfl⟩

/-- Truncated Neumann series formula for $\mathcal{G}_0^{-1}$ under triangular regional weights. -/
theorem inv_structuralG0_of_isTriangularWeight
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    (structuralG0 B₀ (gvarLinkMatrix ω tildeI))⁻¹ =
      ∑ k ∈ Finset.range (Fintype.card n),
        (Matrix.blockDiagRect B₀ * gvarLinkMatrix ω tildeI) ^ k := by
  apply Matrix.inv_eq_right_inv
  rw [structuralG0_def, one_sub_mul_geom_sum,
    pow_card_blockDiagRect_mul_gvarLinkMatrix_eq_zero B₀ hω tildeI, sub_zero]

/-- Under triangular regional weights, $\mathcal{G}_0^{-1}$ is unit-diagonal block
lower-triangular. -/
theorem isUnitBlockLowerTriangular_structuralG0_inv
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    IsUnitBlockLowerTriangular (structuralG0 B₀ (gvarLinkMatrix ω tildeI))⁻¹ := by
  rw [inv_structuralG0_of_isTriangularWeight B₀ hω tildeI]
  exact (isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix
    B₀ hω tildeI).isUnitBlockLowerTriangular_geom_sum

/-- Under triangular regional weights, $\mathcal{G}_0^{-1}$ is block lower-triangular. -/
theorem isBlockLowerTriangular_structuralG0_inv
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    IsBlockLowerTriangular (structuralG0 B₀ (gvarLinkMatrix ω tildeI))⁻¹ :=
  (isUnitBlockLowerTriangular_structuralG0_inv B₀ hω tildeI).1

/-- Under triangular regional weights, every structural lag matrix is block lower-triangular. -/
theorem isBlockLowerTriangular_structuralLagMatrix
    [Fintype n] [Preorder n] [DecidableEq n] [Fintype s] [Semiring R]
    (A_j : n → Matrix m m R) (B_j : n → Matrix m s R) {ω : n → n → R}
    (hω : IsTriangularWeight ω) (tildeI : Matrix s m R) :
    IsBlockLowerTriangular (structuralLagMatrix A_j B_j (gvarLinkMatrix ω tildeI)) :=
  (isBlockLowerTriangular_blockDiagRect A_j).add
    (isStrictlyBlockLowerTriangular_blockDiagRect_mul_gvarLinkMatrix
      B_j hω tildeI).isBlockLowerTriangular

/-- Under triangular regional weights, every reduced-form lag matrix is block lower-triangular. -/
theorem isBlockLowerTriangular_reducedFormLagMatrix
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    {ω : n → n → R} (hω : IsTriangularWeight ω) (tildeI : Matrix s m R) :
    IsBlockLowerTriangular (reducedFormLagMatrix B₀ A_j B_j (gvarLinkMatrix ω tildeI)) :=
  (isBlockLowerTriangular_structuralG0_inv B₀ hω tildeI).mul
    (isBlockLowerTriangular_structuralLagMatrix A_j B_j hω tildeI)

/-! ### Entrywise Lower-Triangular Bridges and Determinants -/

/-- Reindexing a unit-diagonal block lower-triangular matrix to `n ×ₗ m` yields an entrywise
lower-triangular matrix. -/
theorem IsUnitBlockLowerTriangular.isLowerTriangular_reindex_toLex
    [PartialOrder n] [PartialOrder m] [DecidableEq m] [Zero R] [One R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    (G.reindex toLex toLex).IsLowerTriangular := by
  rintro ⟨i, v₁⟩ ⟨j, v₂⟩ hxy
  change G (i, v₁) (j, v₂) = 0
  rcases Prod.Lex.toLex_lt_toLex.mp hxy with hij | ⟨rfl, hv⟩
  · exact hG.1 i j v₁ v₂ hij
  · exact hG.apply_same_of_ne i hv.ne

/-- Every diagonal entry of a unit-diagonal block lower-triangular matrix on `n ×ₗ m` equals `1`. -/
@[simp]
theorem IsUnitBlockLowerTriangular.reindex_toLex_apply_diag [LT n] [DecidableEq m] [Zero R] [One R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) (x : n ×ₗ m) :
    G.reindex toLex toLex x x = 1 := hG.apply_diag (ofLex x).1 (ofLex x).2

/-- Every unit-diagonal block lower-triangular matrix over a commutative ring has determinant `1`.
-/
theorem IsUnitBlockLowerTriangular.det_eq_one
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [CommRing R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G) :
    G.det = 1 := by
  let _ : LinearOrder m := Equiv.linearOrder (Fintype.equivFin m)
  rw [← Matrix.det_reindex_self toLex G,
    Matrix.det_of_isLowerTriangular _ hG.isLowerTriangular_reindex_toLex]
  exact Finset.prod_eq_one fun x _ ↦ hG.reindex_toLex_apply_diag x

/-- Under triangular regional weights, $\det(\mathcal{G}_0) = 1$. -/
theorem det_structuralG0_of_isTriangularWeight
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) {ω : n → n → R} (hω : IsTriangularWeight ω)
    (tildeI : Matrix s m R) :
    (structuralG0 B₀ (gvarLinkMatrix ω tildeI)).det = 1 :=
  (isUnitBlockLowerTriangular_structuralG0 B₀ hω tildeI).det_eq_one

/-- Reindexing `Matrix.blockDiagRect D` to `n ×ₗ m` yields an entrywise lower-triangular matrix
whenever every regional block `D i` is lower-triangular. -/
theorem isLowerTriangular_blockDiagRect_reindex_toLex
    [PartialOrder n] [DecidableEq n] [PartialOrder m] [Zero R]
    {D : n → Matrix m m R} (hD : ∀ i : n, (D i).IsLowerTriangular) :
    ((Matrix.blockDiagRect D).reindex toLex toLex).IsLowerTriangular := by
  rintro ⟨i, v₁⟩ ⟨j, v₂⟩ hxy
  change Matrix.blockDiagRect D (i, v₁) (j, v₂) = 0
  rcases Prod.Lex.toLex_lt_toLex.mp hxy with hij | ⟨rfl, hv⟩
  · exact blockDiagRect_apply_of_ne D v₁ v₂ hij.ne
  · simpa using hD i hv

/-- If `G` is unit-diagonal block lower-triangular and each `D i` is lower-triangular, then
`G * Matrix.blockDiagRect D` reindexed to `n ×ₗ m` is entrywise lower-triangular. -/
theorem IsUnitBlockLowerTriangular.isLowerTriangular_mul_blockDiagRect_reindex_toLex
    [Fintype n] [LinearOrder n] [Fintype m] [LinearOrder m] [NonAssocSemiring R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G)
    {D : n → Matrix m m R} (hD : ∀ i : n, (D i).IsLowerTriangular) :
    ((G * Matrix.blockDiagRect D).reindex toLex toLex).IsLowerTriangular := by
  have hmul :
      (G * Matrix.blockDiagRect D).reindex toLex toLex =
        G.reindex toLex toLex * (Matrix.blockDiagRect D).reindex toLex toLex := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp ofLex fun j ↦ G (ofLex x) j * Matrix.blockDiagRect D j (ofLex y)).symm
  rw [hmul]
  exact hG.isLowerTriangular_reindex_toLex.mul (isLowerTriangular_blockDiagRect_reindex_toLex hD)

/-- On every regional diagonal block `(i, i)`, multiplying a unit-diagonal block lower-triangular
matrix `G` on the right by `Matrix.blockDiagRect D` recovers `D i` exactly. -/
@[simp, grind =]
theorem IsUnitBlockLowerTriangular.mul_blockDiagRect_apply_same
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G)
    (D : n → Matrix m m R) (i : n) (v₁ v₂ : m) :
    (G * Matrix.blockDiagRect D) (i, v₁) (i, v₂) = D i v₁ v₂ := by
  rw [mul_apply_same_of_isBlockLowerTriangular hG.1 (isBlockLowerTriangular_blockDiagRect D)]
  simp_rw [hG.2, blockDiagRect_apply_same, ← Matrix.mul_apply, Matrix.one_mul]

/-- If `G` is unit-diagonal block lower-triangular and every regional block `D i` has positive
diagonal, then `G * Matrix.blockDiagRect D` reindexed to `n ×ₗ m` has strictly positive diagonal. -/
theorem IsUnitBlockLowerTriangular.diag_pos_mul_blockDiagRect_reindex_toLex
    [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m] [NonAssocSemiring R] [LT R]
    {G : Matrix (n × m) (n × m) R} (hG : IsUnitBlockLowerTriangular G)
    {D : n → Matrix m m R} (hDpos : ∀ (i : n) (v : m), 0 < D i v v) (x : n ×ₗ m) :
    0 < ((G * Matrix.blockDiagRect D).reindex toLex toLex) x x := by
  rcases x with ⟨i, v⟩
  change 0 < (G * Matrix.blockDiagRect D) (i, v) (i, v)
  rw [hG.mul_blockDiagRect_apply_same D i v v]
  exact hDpos i v

/-- `finProdFinEquiv : Fin N × Fin M ≃ Fin (N * M)` preserves and reflects the lexicographic order
on `Fin N × Fin M` (regions first, variables second). -/
theorem finProdFinEquiv_lt_iff {N M : ℕ} (x y : Fin N × Fin M) :
    finProdFinEquiv x < finProdFinEquiv y ↔ toLex x < toLex y := by
  rcases x with ⟨i₁, v₁⟩
  rcases y with ⟨i₂, v₂⟩
  rw [Prod.Lex.toLex_lt_toLex, Fin.lt_def]
  change (v₁.1 + M * i₁.1 < v₂.1 + M * i₂.1) ↔ i₁ < i₂ ∨ i₁ = i₂ ∧ v₁ < v₂
  have hv₁ : v₁.1 < M := v₁.isLt
  have hv₂ : v₂.1 < M := v₂.isLt
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · have hmul : M * (i₁.1 + 1) ≤ M * i₂.1 := Nat.mul_le_mul_left M (Fin.lt_def.mp hi)
    have hmul' : M * i₁.1 + M ≤ M * i₂.1 := by simpa [Nat.mul_add] using hmul
    exact iff_of_true (by omega) (Or.inl hi)
  · simp only [lt_irrefl, true_and, false_or, Fin.lt_def]; omega
  · have hmul : M * (i₂.1 + 1) ≤ M * i₁.1 := Nat.mul_le_mul_left M (Fin.lt_def.mp hi)
    have hmul' : M * i₂.1 + M ≤ M * i₁.1 := by simpa [Nat.mul_add] using hmul
    have hnot : ¬ (i₁ < i₂ ∨ i₁ = i₂ ∧ v₁ < v₂) := by
      rintro (hlt | ⟨rfl, _⟩)
      · exact lt_asymm hi hlt
      · exact lt_irrefl _ hi
    exact iff_of_false (by omega) hnot

/-- Order isomorphism `(Fin N ×ₗ Fin M) ≃o Fin (N * M)` induced by `finProdFinEquiv`. -/
def finProdFinEquivOrderIso (N M : ℕ) : (Fin N ×ₗ Fin M) ≃o Fin (N * M) where
  toEquiv := ofLex.trans finProdFinEquiv
  map_rel_iff' {x y} := by
    simp only [Equiv.trans_apply, le_iff_lt_or_eq, finProdFinEquiv_lt_iff,
      EmbeddingLike.apply_eq_iff_eq]
    rfl

/-- Reindexing a unit-diagonal block lower-triangular matrix on `Fin N × Fin M` along
`finProdFinEquiv` yields an entrywise lower-triangular matrix on `Fin (N * M)` with unit
diagonal. -/
theorem IsUnitBlockLowerTriangular.isLowerTriangular_reindex_finProdFinEquiv {N M : ℕ}
    [Zero R] [One R] {G : Matrix (Fin N × Fin M) (Fin N × Fin M) R}
    (hG : IsUnitBlockLowerTriangular G) :
    (G.reindex finProdFinEquiv finProdFinEquiv).IsLowerTriangular ∧
      ∀ k : Fin (N * M), G.reindex finProdFinEquiv finProdFinEquiv k k = 1 := by
  refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
  · have hlex : toLex (finProdFinEquiv.symm k₁) < toLex (finProdFinEquiv.symm k₂) := by
      rwa [← finProdFinEquiv_lt_iff, finProdFinEquiv.apply_symm_apply,
        finProdFinEquiv.apply_symm_apply]
    exact hG.isLowerTriangular_reindex_toLex hlex
  · obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective k
    simpa using hG.apply_diag i v

/-- If `G` is unit-diagonal block lower-triangular on `Fin N × Fin M` and each `D i` is
lower-triangular with positive diagonal, then `G * Matrix.blockDiagRect D` reindexed via
`finProdFinEquiv` to `Fin (N * M)` is entrywise lower-triangular with positive diagonal. -/
theorem IsUnitBlockLowerTriangular.isLowerTriangular_and_diag_pos_reindex_finProdFinEquiv
    {N M : ℕ} [NonAssocSemiring R] [LT R]
    {G : Matrix (Fin N × Fin M) (Fin N × Fin M) R} (hG : IsUnitBlockLowerTriangular G)
    {D : Fin N → Matrix (Fin M) (Fin M) R}
    (hD : ∀ i : Fin N, (D i).IsLowerTriangular)
    (hDpos : ∀ (i : Fin N) (v : Fin M), 0 < D i v v) :
    ((G * Matrix.blockDiagRect D).reindex finProdFinEquiv finProdFinEquiv).IsLowerTriangular ∧
      ∀ k : Fin (N * M),
        0 < ((G * Matrix.blockDiagRect D).reindex finProdFinEquiv finProdFinEquiv) k k := by
  refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
  · have hlex : toLex (finProdFinEquiv.symm k₁) < toLex (finProdFinEquiv.symm k₂) := by
      rwa [← finProdFinEquiv_lt_iff, finProdFinEquiv.apply_symm_apply,
        finProdFinEquiv.apply_symm_apply]
    exact (hG.isLowerTriangular_mul_blockDiagRect_reindex_toLex hD) hlex
  · obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective k
    simpa using hG.diag_pos_mul_blockDiagRect_reindex_toLex hDpos (toLex (i, v))

end TriangularGVAR

/-! ### Non-Triangular Singular Counterexample and Joint Intended-Domain Witness -/

/-- For two regions with equal-neighbor weights ($\omega_{0,1} = \omega_{1,0} = 1$,
$\omega_{0,0} = \omega_{1,1} = 0$) and unit contemporaneous spillover blocks $B_0^{(i)} = I_1$, the
structural matrix $\mathcal{G}_0$ has determinant zero. -/
theorem det_structuralG0_equalNeighborWeight_two_eq_zero :
    (structuralG0 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (gvarLinkMatrix (equalNeighborWeight 2) (1 : Matrix (Fin 1) (Fin 1) ℝ))).det = 0 := by
  let e : Fin 2 × Fin 1 ≃ Fin 2 := Equiv.prodUnique (Fin 2) (Fin 1)
  let G₀ := structuralG0 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (gvarLinkMatrix (equalNeighborWeight 2) (1 : Matrix (Fin 1) (Fin 1) ℝ))
  change G₀.det = 0
  rw [← Matrix.det_reindex_self e G₀, Matrix.det_fin_two]
  have h00 : G₀.reindex e e 0 0 = 1 := by
    change G₀ (0, 0) (0, 0) = 1; simp [G₀, structuralG0_apply]
  have h01 : G₀.reindex e e 0 1 = -1 := by
    change G₀ (0, 0) (1, 0) = -1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp [G₀, structuralG0_apply, hne]; norm_num
  have h10 : G₀.reindex e e 1 0 = -1 := by
    change G₀ (1, 0) (0, 0) = -1
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp [G₀, structuralG0_apply, hne]; norm_num
  have h11 : G₀.reindex e e 1 1 = 1 := by
    change G₀ (1, 0) (1, 0) = 1; simp [G₀, structuralG0_apply]
  rw [h00, h01, h10, h11]; ring

/-- Non-triangular counterexample: there exist nonnegative, row-normalized, zero-diagonal regional
weights $\omega : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2 \to \mathbb{R}$ and regional matrices
$B_0 : \mathrm{Fin}\,2 \to \mathrm{Matrix}\,(\mathrm{Fin}\,1)\,(\mathrm{Fin}\,1)\,\mathbb{R}$ for
which $\det(\mathcal{G}_0) = 0$ and $\mathcal{G}_0$ is not invertible. -/
theorem exists_not_isUnit_structuralG0_nonTriangular :
    ∃ (ω : Fin 2 → Fin 2 → ℝ) (B₀ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      IsZeroDiagWeight ω ∧
        (∀ i j, 0 ≤ ω i j) ∧
        (∀ i, ∑ j : Fin 2, ω i j = 1) ∧
        (structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 1) (Fin 1) ℝ))).det = 0 ∧
        ¬ IsUnit (structuralG0 B₀ (gvarLinkMatrix ω (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  refine ⟨equalNeighborWeight 2, fun _ ↦ 1, isZeroDiagWeight_equalNeighborWeight 2,
    equalNeighborWeight_nonneg, sum_equalNeighborWeight (by decide),
    det_structuralG0_equalNeighborWeight_two_eq_zero, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, det_structuralG0_equalNeighborWeight_two_eq_zero]
  exact not_isUnit_zero

/-- Non-degenerate two-region, two-variable triangular GVAR witness simultaneously inhabiting the
regional GVAR, stacked GVAR, structural GVAR, and reduced-form GVAR equations with nontrivial
contemporaneous spillover $\mathcal{G}_0 \neq I_4$. -/
theorem exists_nontrivial_triangular_gvar_model :
    ∃ (A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (ω : Fin 2 → Fin 2 → ℝ)
      (Y U : ℤ → Matrix (Fin 2) (Fin 2) ℝ),
      IsTriangularWeight ω ∧
        gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧
        structuralG0 (B 0) (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 1 ∧
        IsUnit (structuralG0 (B 0) (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
        Y 0 ≠ 0 ∧
        SatisfiesRegionalGVAR A B Y (starVarHom ω 1 Y) U ∧
        SatisfiesStackedGVAR A B (fun t ↦ (Y t).vec)
          (fun t ↦ gvarLinkMatrix ω 1 *ᵥ (Y t).vec) (fun t ↦ (U t).vec) := by
  let ω : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j < i then 1 else 0
  let A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ (1 / 2 : ℝ) • 1
  let B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let Y : ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let U : ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun v i ↦
      Y t v i -
        (((∑ j : Fin 1, A j i *ᵥ fun v' ↦ Y (t - ((j : ℕ) + 1 : ℤ)) v' i) +
          ∑ l : Fin 2, B l i *ᵥ fun w ↦ starVarHom ω 1 Y (t - (l : ℕ)) w i) v)
  have hω : IsTriangularWeight ω := fun i j hij ↦ by simp [ω, not_lt.mpr hij]
  have hW : gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have hentry := congrFun (congrFun h0 (1, 0)) (0, 0)
    have hlt : (0 : Fin 2) < 1 := by decide
    simp [ω, hlt] at hentry
  have hG0ne : structuralG0 (B 0) (gvarLinkMatrix ω (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 1 := by
    intro h1
    have hentry := congrFun (congrFun h1 (1, 0)) (0, 0)
    have hlt : (0 : Fin 2) < 1 := by decide
    have hne : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
    simp [B, ω, structuralG0_apply, hlt, Matrix.one_apply_ne hne] at hentry
  have hY0 : Y 0 ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; simp [Y] at this
  have hreg : SatisfiesRegionalGVAR A B Y (starVarHom ω 1 Y) U := by
    rw [satisfiesRegionalGVAR_iff]
    intro t i; ext v; simp only [U, Pi.add_apply, Matrix.of_apply]; ring
  have hstack :
      SatisfiesStackedGVAR A B (fun t ↦ (Y t).vec)
        (fun t ↦ gvarLinkMatrix ω 1 *ᵥ (Y t).vec) (fun t ↦ (U t).vec) := by
    simpa only [vec_starVarHom_eq_gvarLinkMatrix_mulVec] using
      (satisfiesRegionalGVAR_iff_stacked A B Y (starVarHom ω 1 Y) U).mp hreg
  exact ⟨A, B, ω, Y, U, hω, hW, hG0ne,
    isUnit_structuralG0_of_isTriangularWeight (B 0) hω 1, hY0, hreg, hstack⟩

end Papers.arxiv_2602_12710
