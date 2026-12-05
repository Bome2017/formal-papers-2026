module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Complementarity.QMatrix
public import PaperLib.Optimization.Conic.SemidefiniteCone

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Framework, Notation, and Preliminaries for Semidefinite Linear Complementarity

This module formalizes the complementarity, conic, operator-theoretic, spectral, and
Moore–Penrose preliminaries for the semidefinite linear complementarity problem associated with
multiplicative maps on the space of real symmetric matrices (`Matrix.SymmFrobenius n`):

1. **Standard linear complementarity feasibility and $Q_0$-matrices**: feasible vectors
   `Papers.arxiv_2609_37197.IsLCPFeasiblePt`, problem feasibility
   `Papers.arxiv_2609_37197.IsLCPFeasible`, zero solutions for nonnegative vectors
   `Papers.arxiv_2609_37197.isLCPSolution_zero_of_nonneg`, the $Q_0$-matrix class
   `Papers.arxiv_2609_37197.IsQ0Matrix`, inclusion of $Q$-matrices in $Q_0$-matrices, reduction
   to non-nonnegative vectors `Papers.arxiv_2609_37197.isQ0Matrix_iff_of_not_nonneg`, and
   separation of `Papers.arxiv_2609_37197.IsQ0Matrix` from `Matrix.IsQMatrix` via the zero matrix.
2. **Semidefinite linear complementarity problem ($\mathrm{SDLCP}$)**: feasible points
   `Papers.arxiv_2609_37197.IsSDLCPFeasiblePt`, feasibility
   `Papers.arxiv_2609_37197.IsSDLCPFeasible`, complementary solutions
   `Papers.arxiv_2609_37197.IsSDLCPSolution`, solvability
   `Papers.arxiv_2609_37197.IsSDLCPSolvable`, the operator $Q$-property
   `Papers.arxiv_2609_37197.HasQProperty` and $Q_0$-property
   `Papers.arxiv_2609_37197.HasQ0Property`, product and range-kernel characterizations of
   complementary slackness, and reduction of `Papers.arxiv_2609_37197.HasQ0Property` to
   non-positive semidefinite data `Papers.arxiv_2609_37197.hasQ0Property_iff_of_not_posSemidef`.
3. **Multiplicative maps, positive operators, and spectral / Moore–Penrose helpers**: the
   congruence operator `Papers.arxiv_2609_37197.multiplicativeMap` ($M_A(X) = A X A^\top$),
   rank-one outer-product action and operator-rank characterization, positive operators
   `Papers.arxiv_2609_37197.IsPositiveOperator`, positivity and nonsingularity under the
   $Q$-property for $M_A$, spectral formulas for the Moore–Penrose pseudoinverse `Matrix.pinv`,
   orthogonal range-kernel duality for symmetric matrices, $2 \times 2$ positive semidefinite
   Gram determinants, and rank-one outer-product factorizations.

## Main declarations

All paper-specific declarations are placed in `namespace Papers.arxiv_2609_37197`:

- **LCP feasibility and $Q_0$-matrices**:
  `IsLCPFeasiblePt`, `isLCPFeasiblePt_def`, `isLCPFeasiblePt_iff`,
  `IsLCPSolution.isLCPFeasiblePt`, `IsLCPFeasible`, `isLCPFeasible_def`, `isLCPFeasible_iff`,
  `IsLCPSolution.isLCPFeasible`, `isLCPSolution_zero_of_nonneg`, `IsQ0Matrix`, `isQ0Matrix_def`,
  `isQ0Matrix_iff`, `IsQMatrix.isQ0Matrix`, `isQ0Matrix_iff_of_not_nonneg`, `isQ0Matrix_zero`,
  `exists_isQ0Matrix_and_not_isQMatrix`.
- **Semidefinite LCP and $Q$ / $Q_0$ properties**:
  `mul_eq_zero_iff_range_mulVecLin_le_ker`, `IsSDLCPFeasiblePt`, `isSDLCPFeasiblePt_def`,
  `isSDLCPFeasiblePt_iff`, `IsSDLCPFeasiblePt.posSemidef_left`,
  `IsSDLCPFeasiblePt.posSemidef_add`, `isSDLCPFeasiblePt_iff_mem_psdCone`, `IsSDLCPFeasible`,
  `isSDLCPFeasible_def`, `isSDLCPFeasible_iff`, `IsSDLCPSolution`, `isSDLCPSolution_def`,
  `isSDLCPSolution_iff`, `IsSDLCPSolution.isSDLCPFeasiblePt`,
  `IsSDLCPSolution.isSDLCPFeasible`, `IsSDLCPSolution.posSemidef_left`,
  `IsSDLCPSolution.posSemidef_add`, `IsSDLCPSolution.inner_eq_zero`,
  `IsSDLCPSolution.trace_mul_eq_zero`, `IsSDLCPSolution.mul_eq_zero`,
  `IsSDLCPSolution.comm_mul_eq_zero`, `IsSDLCPSolution.range_le_ker`, `IsSDLCPSolvable`,
  `isSDLCPSolvable_def`, `isSDLCPSolvable_iff`, `IsSDLCPSolvable.isSDLCPFeasible`,
  `HasQProperty`, `hasQProperty_def`, `hasQProperty_iff`, `HasQ0Property`, `hasQ0Property_def`,
  `hasQ0Property_iff`, `inner_eq_zero_iff_range_le_ker_of_posSemidef`,
  `isSDLCPSolution_iff_mul_eq_zero`, `isSDLCPSolution_iff_comm_mul_eq_zero`,
  `isSDLCPSolution_iff_range_le_ker`, `HasQProperty.hasQ0Property`,
  `isSDLCPSolution_zero_of_posSemidef`, `isSDLCPSolvable_of_posSemidef`,
  `hasQ0Property_iff_of_not_posSemidef`.
- **Multiplicative maps, positive operators, and spectral / Moore–Penrose / rank-one helpers**:
  `rank_mul_transpose_self`, `rank_vecMulVec_of_ne_zero`, `exists_vecMulVec_of_rank_eq_one`,
  `multiplicativeMap`, `multiplicativeMap_def`, `toMatrix_multiplicativeMap`,
  `multiplicativeMap_zero`, `multiplicativeMap_neg`, `multiplicativeMap_smul`,
  `multiplicativeMap_one`, `multiplicativeMap_mul`, `toMatrix_multiplicativeMap_vecMulVec`,
  `multiplicativeMap_vecMulVec`, `finrank_range_multiplicativeMap_eq_one_iff_rank_eq_one`,
  `IsPositiveOperator`, `isPositiveOperator_def`, `isPositiveOperator_iff`,
  `isPositiveOperator_multiplicativeMap`, `bijective_mulVec_of_hasQProperty_multiplicativeMap`,
  `isUnit_of_hasQProperty_multiplicativeMap`, `multiplicativeMap_positive_and_isUnit`,
  `not_hasQProperty_multiplicativeMap_of_not_isUnit`,
  `not_hasQProperty_multiplicativeMap_of_rank_eq_one`, `pinv_diagonal`,
  `pinv_orthogonal_conj_diagonal`, `IsHermitian.pinv_eq`, `IsSymm.pinv`,
  `mulVec_pinv_mulVec_of_mem_range`, `IsSymm.dotProduct_pinv_mulVec_of_mulVec_eq`,
  `IsSymm.dotProduct_eq_zero_of_mem_range_of_mem_ker`,
  `IsSymm.mem_range_mulVecLin_iff_forall_ker`, `PosSemidef.det_gram_two_nonneg`.

## Source correspondence

- `arXiv:2609.37197v1`, Section 2 ("Framework, Notation and Preliminaries"):
  - Subsection 2.1 ("The linear complementarity problem"):
    `IsLCPFeasiblePt`, `IsLCPFeasible`, `isLCPSolution_zero_of_nonneg`, `IsQ0Matrix`,
    `IsQMatrix.isQ0Matrix`, `isQ0Matrix_iff_of_not_nonneg`, `isQ0Matrix_zero`,
    `exists_isQ0Matrix_and_not_isQMatrix`.
  - Subsection 2.2 ("The semidefinite linear complementarity problem"), Definitions 2.1–2.2 and
    Observations 1–3: `mul_eq_zero_iff_range_mulVecLin_le_ker`, `IsSDLCPFeasiblePt`,
    `IsSDLCPFeasible`, `IsSDLCPSolution`, `IsSDLCPSolvable`, `HasQProperty`, `HasQ0Property`,
    `inner_eq_zero_iff_range_le_ker_of_posSemidef`, `isSDLCPSolution_iff_mul_eq_zero`,
    `isSDLCPSolution_iff_comm_mul_eq_zero`, `isSDLCPSolution_iff_range_le_ker`,
    `HasQProperty.hasQ0Property`, `isSDLCPSolution_zero_of_posSemidef`,
    `isSDLCPSolvable_of_posSemidef`, `hasQ0Property_iff_of_not_posSemidef`.
  - Subsection 2.3 ("The multiplicative map"), Definition 2.3 and `\label{prop:MA_pos}`:
    `multiplicativeMap`, `multiplicativeMap_vecMulVec`,
    `finrank_range_multiplicativeMap_eq_one_iff_rank_eq_one`, `rank_mul_transpose_self`,
    `IsPositiveOperator`, `isPositiveOperator_multiplicativeMap`,
    `bijective_mulVec_of_hasQProperty_multiplicativeMap`,
    `isUnit_of_hasQProperty_multiplicativeMap`, `multiplicativeMap_positive_and_isUnit`,
    `not_hasQProperty_multiplicativeMap_of_not_isUnit`,
    `not_hasQProperty_multiplicativeMap_of_rank_eq_one`, `pinv_diagonal`,
    `pinv_orthogonal_conj_diagonal`, `IsHermitian.pinv_eq`, `IsSymm.pinv`,
    `mulVec_pinv_mulVec_of_mem_range`, `IsSymm.dotProduct_pinv_mulVec_of_mulVec_eq`,
    `IsSymm.dotProduct_eq_zero_of_mem_range_of_mem_ker`,
    `IsSymm.mem_range_mulVecLin_iff_forall_ker`, `PosSemidef.det_gram_two_nonneg`,
    `rank_vecMulVec_of_ne_zero`, `exists_vecMulVec_of_rank_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37197

open Matrix Complementarity

/-! ### Standard LCP feasibility and $Q_0$-matrices -/

section LCPFeasibility

variable {ι : Type*} [Fintype ι]

/-- A vector `x : ι → ℝ` is *feasible* for the linear complementarity problem $\mathrm{LCP}(M, q)$
if both `x` and `M *ᵥ x + q` are entrywise nonnegative. -/
def IsLCPFeasiblePt (M : Matrix ι ι ℝ) (q x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (M *ᵥ x + q) i
/-- Definitional expansion of `IsLCPFeasiblePt`. -/
theorem isLCPFeasiblePt_def (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    IsLCPFeasiblePt M q x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (M *ᵥ x + q) i := Iff.rfl
/-- Characterization of `IsLCPFeasiblePt` by coordinatewise nonnegativity of `x` and
`M *ᵥ x + q`. -/
@[simp, grind =] theorem isLCPFeasiblePt_iff {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    IsLCPFeasiblePt M q x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (M *ᵥ x + q) i := Iff.rfl
/-- Every solution to $\mathrm{LCP}(M, q)$ is a feasible point. -/
theorem IsLCPSolution.isLCPFeasiblePt {M : Matrix ι ι ℝ} {q x : ι → ℝ}
    (hx : Complementarity.IsLCPSolution M q x) : IsLCPFeasiblePt M q x := by
  rw [Complementarity.isLCPSolution_iff] at hx
  exact ⟨hx.1, hx.2.1⟩

/-- The linear complementarity problem $\mathrm{LCP}(M, q)$ is *feasible* if it admits at least one
feasible vector `x : ι → ℝ`. -/
def IsLCPFeasible (M : Matrix ι ι ℝ) (q : ι → ℝ) : Prop :=
  ∃ x : ι → ℝ, IsLCPFeasiblePt M q x
/-- Definitional expansion of `IsLCPFeasible`. -/
theorem isLCPFeasible_def (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    IsLCPFeasible M q ↔ ∃ x : ι → ℝ, IsLCPFeasiblePt M q x := Iff.rfl
/-- Characterization of `IsLCPFeasible` as existence of a feasible vector. -/
@[simp, grind =] theorem isLCPFeasible_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} :
    IsLCPFeasible M q ↔ ∃ x : ι → ℝ, IsLCPFeasiblePt M q x := Iff.rfl
/-- Existence of a solution `x` to $\mathrm{LCP}(M, q)$ implies feasibility of
$\mathrm{LCP}(M, q)$. -/
theorem IsLCPSolution.isLCPFeasible {M : Matrix ι ι ℝ} {q x : ι → ℝ}
    (hx : Complementarity.IsLCPSolution M q x) : IsLCPFeasible M q :=
  ⟨x, IsLCPSolution.isLCPFeasiblePt hx⟩

/-- Whenever `q` is entrywise nonnegative, the zero vector `0` solves $\mathrm{LCP}(M, q)$. -/
theorem isLCPSolution_zero_of_nonneg (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    Complementarity.IsLCPSolution M q 0 := by
  rw [Complementarity.isLCPSolution_iff]
  simp [hq]

end LCPFeasibility

section Q0Matrix

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `M : Matrix ι ι ℝ` is a **$Q_0$-matrix** if every feasible instance of
$\mathrm{LCP}(M, q)$ admits at least one complementary solution. -/
def IsQ0Matrix (M : Matrix ι ι ℝ) : Prop :=
  ∀ q : ι → ℝ, IsLCPFeasible M q →
    ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x
/-- Definitional expansion of `IsQ0Matrix`. -/
theorem isQ0Matrix_def (M : Matrix ι ι ℝ) :
    IsQ0Matrix M ↔ ∀ q : ι → ℝ, IsLCPFeasible M q →
      ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x := Iff.rfl
/-- Characterization of `IsQ0Matrix` as feasibility-implies-solvability across all
`q : ι → ℝ`. -/
@[simp, grind =] theorem isQ0Matrix_iff {M : Matrix ι ι ℝ} :
    IsQ0Matrix M ↔ ∀ q : ι → ℝ, IsLCPFeasible M q →
      ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x := Iff.rfl
/-- Every $Q$-matrix is a $Q_0$-matrix. -/
theorem IsQMatrix.isQ0Matrix {M : Matrix ι ι ℝ} (hM : M.IsQMatrix) : IsQ0Matrix M :=
  fun q _ ↦ hM.exists_isLCPSolution q

/-- Because $\mathrm{LCP}(M, q)$ is solved by `0` whenever `q` is nonnegative, `M` is a
$Q_0$-matrix if and only if every feasible instance with `q` not entrywise nonnegative admits a
solution. -/
theorem isQ0Matrix_iff_of_not_nonneg {M : Matrix ι ι ℝ} :
    IsQ0Matrix M ↔ ∀ q : ι → ℝ, ¬ (∀ i, 0 ≤ q i) →
      IsLCPFeasible M q → ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x := by
  refine ⟨fun h q _ hfeas ↦ h q hfeas, fun h q hfeas ↦ ?_⟩
  by_cases hq : ∀ i, 0 ≤ q i
  · exact ⟨0, isLCPSolution_zero_of_nonneg M hq⟩
  · exact h q hq hfeas

/-- The zero matrix `(0 : Matrix ι ι ℝ)` is a $Q_0$-matrix on every finite index type. -/
theorem isQ0Matrix_zero : IsQ0Matrix (0 : Matrix ι ι ℝ) := by
  intro q ⟨x, hx⟩
  rw [isLCPFeasiblePt_iff] at hx
  have hq : ∀ i, 0 ≤ q i := fun i ↦ by simpa using hx.2 i
  exact ⟨0, isLCPSolution_zero_of_nonneg 0 hq⟩

/-- On any nonempty finite index type, there exists a $Q_0$-matrix (namely `0`) that is not a
$Q$-matrix. -/
theorem exists_isQ0Matrix_and_not_isQMatrix [Nonempty ι] :
    ∃ M : Matrix ι ι ℝ, IsQ0Matrix M ∧ ¬ M.IsQMatrix :=
  ⟨0, isQ0Matrix_zero, Matrix.not_isQMatrix_zero⟩

end Q0Matrix

/-! ### Matrix product range-kernel characterization -/

section RangeKer

/-- Over a commutative ring, the matrix product `X * W` vanishes if and only if the column space
`LinearMap.range W.mulVecLin` is contained in the null space `LinearMap.ker X.mulVecLin`. -/
theorem mul_eq_zero_iff_range_mulVecLin_le_ker {l m k R : Type*} [CommRing R]
    [Fintype m] [Fintype k] {X : Matrix l m R} {W : Matrix m k R} :
    X * W = 0 ↔ LinearMap.range W.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    simp [LinearMap.mem_ker, mulVec_mulVec, h]
  · classical
    ext i j
    have hj : X.mulVecLin (W.mulVecLin (Pi.single j 1)) = 0 := h ⟨Pi.single j 1, rfl⟩
    have hji : ((X * W) *ᵥ Pi.single j 1) i = 0 := by
      simpa only [mulVecLin_apply, mulVec_mulVec, Pi.zero_apply] using congrFun hj i
    simpa [mulVec, dotProduct, Pi.single_apply] using hji

end RangeKer

/-! ### Semidefinite linear complementarity problem and $Q$ / $Q_0$ operator properties -/

section SDLCPFeasibility

variable {n : Type*}

/-- A symmetric matrix `X : Matrix.SymmFrobenius n` is *feasible* for the semidefinite linear
complementarity problem $\mathrm{SDLCP}(L, Q)$ if both `X` and `L X + Q` are positive semidefinite.
-/
def IsSDLCPFeasiblePt (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q X : Matrix.SymmFrobenius n) : Prop :=
  X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef
/-- Definitional expansion of `IsSDLCPFeasiblePt`. -/
theorem isSDLCPFeasiblePt_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q X : Matrix.SymmFrobenius n) :
    IsSDLCPFeasiblePt L Q X ↔ X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef := Iff.rfl
/-- Characterization of `IsSDLCPFeasiblePt` by positive semidefiniteness of `X`
and `L X + Q`. -/
@[simp, grind =] theorem isSDLCPFeasiblePt_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} {Q X : Matrix.SymmFrobenius n} :
    IsSDLCPFeasiblePt L Q X ↔ X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef := Iff.rfl
/-- First conic inequality `X.toMatrix.PosSemidef` of a feasible point for
$\mathrm{SDLCP}(L, Q)$. -/
theorem IsSDLCPFeasiblePt.posSemidef_left
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPFeasiblePt L Q X) : X.toMatrix.PosSemidef := h.1
/-- Second conic inequality `(L X + Q).toMatrix.PosSemidef` of a feasible point for
$\mathrm{SDLCP}(L, Q)$. -/
theorem IsSDLCPFeasiblePt.posSemidef_add
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPFeasiblePt L Q X) :
    (L X + Q).toMatrix.PosSemidef := h.2

/-- The semidefinite linear complementarity problem $\mathrm{SDLCP}(L, Q)$ is *feasible* if there
exists a symmetric matrix `X` with `X` and `L X + Q` positive semidefinite. -/
def IsSDLCPFeasible (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q : Matrix.SymmFrobenius n) : Prop :=
  ∃ X : Matrix.SymmFrobenius n, IsSDLCPFeasiblePt L Q X
/-- Definitional expansion of `IsSDLCPFeasible`. -/
theorem isSDLCPFeasible_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q : Matrix.SymmFrobenius n) :
    IsSDLCPFeasible L Q ↔ ∃ X : Matrix.SymmFrobenius n, IsSDLCPFeasiblePt L Q X := Iff.rfl
/-- Characterization of `IsSDLCPFeasible` as existence of a feasible symmetric
matrix. -/
@[simp, grind =] theorem isSDLCPFeasible_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} {Q : Matrix.SymmFrobenius n} :
    IsSDLCPFeasible L Q ↔ ∃ X : Matrix.SymmFrobenius n, IsSDLCPFeasiblePt L Q X := Iff.rfl

end SDLCPFeasibility

section SDLCP

variable {n : Type*} [Fintype n]

/-- Reformulation of `IsSDLCPFeasiblePt` as membership in `ProperCone.psdCone n`. -/
theorem isSDLCPFeasiblePt_iff_mem_psdCone
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} :
    IsSDLCPFeasiblePt L Q X ↔ X ∈ ProperCone.psdCone n ∧ L X + Q ∈ ProperCone.psdCone n := by
  simp only [isSDLCPFeasiblePt_iff, ProperCone.mem_psdCone_iff]

/-- A symmetric matrix `X : Matrix.SymmFrobenius n` is a *complementary solution* to
$\mathrm{SDLCP}(L, Q)$ if `X` and `L X + Q` are positive semidefinite and orthogonal with respect
to the Frobenius trace inner product (`inner ℝ X (L X + Q) = 0`). -/
def IsSDLCPSolution (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q X : Matrix.SymmFrobenius n) : Prop :=
  X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef ∧ inner ℝ X (L X + Q) = 0
/-- Definitional expansion of `IsSDLCPSolution`. -/
theorem isSDLCPSolution_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q X : Matrix.SymmFrobenius n) :
    IsSDLCPSolution L Q X ↔
      X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef ∧ inner ℝ X (L X + Q) = 0 := Iff.rfl
/-- Logical equivalence unfolding `IsSDLCPSolution`. -/
@[simp, grind =] theorem isSDLCPSolution_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} {Q X : Matrix.SymmFrobenius n} :
    IsSDLCPSolution L Q X ↔
      X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef ∧ inner ℝ X (L X + Q) = 0 := Iff.rfl
/-- Every complementary solution to $\mathrm{SDLCP}(L, Q)$ is a feasible point. -/
theorem IsSDLCPSolution.isSDLCPFeasiblePt
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    IsSDLCPFeasiblePt L Q X := ⟨h.1, h.2.1⟩
/-- Every complementary solution to $\mathrm{SDLCP}(L, Q)$ witnesses feasibility of
$\mathrm{SDLCP}(L, Q)$. -/
theorem IsSDLCPSolution.isSDLCPFeasible
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    IsSDLCPFeasible L Q := ⟨X, h.isSDLCPFeasiblePt⟩
/-- Positive semidefiniteness of `X` for an $\mathrm{SDLCP}(L, Q)$ solution. -/
theorem IsSDLCPSolution.posSemidef_left
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) : X.toMatrix.PosSemidef := h.1
/-- Positive semidefiniteness of `L X + Q` for an $\mathrm{SDLCP}(L, Q)$ solution. -/
theorem IsSDLCPSolution.posSemidef_add
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    (L X + Q).toMatrix.PosSemidef := h.2.1
/-- Complementary slackness `inner ℝ X (L X + Q) = 0` for an $\mathrm{SDLCP}(L, Q)$ solution. -/
theorem IsSDLCPSolution.inner_eq_zero
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) : inner ℝ X (L X + Q) = 0 := h.2.2
/-- Trace form `(X.toMatrix * (L X + Q).toMatrix).trace = 0` of complementary slackness for an
$\mathrm{SDLCP}(L, Q)$ solution. -/
theorem IsSDLCPSolution.trace_mul_eq_zero
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    (X.toMatrix * (L X + Q).toMatrix).trace = 0 := by
  rw [← Matrix.SymmFrobenius.inner_eq_trace_mul]
  exact h.inner_eq_zero
/-- Matrix product vanishing `X.toMatrix * (L X + Q).toMatrix = 0` for an $\mathrm{SDLCP}(L, Q)$
solution. -/
theorem IsSDLCPSolution.mul_eq_zero
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    X.toMatrix * (L X + Q).toMatrix = 0 :=
  (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
    (ProperCone.mem_psdCone_iff.mpr h.posSemidef_left)
    (ProperCone.mem_psdCone_iff.mpr h.posSemidef_add)).mp h.inner_eq_zero
/-- Reversed matrix product vanishing `(L X + Q).toMatrix * X.toMatrix = 0` for an
$\mathrm{SDLCP}(L, Q)$ solution. -/
theorem IsSDLCPSolution.comm_mul_eq_zero
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    (L X + Q).toMatrix * X.toMatrix = 0 :=
  (ProperCone.inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone
    (ProperCone.mem_psdCone_iff.mpr h.posSemidef_left)
    (ProperCone.mem_psdCone_iff.mpr h.posSemidef_add)).mp h.inner_eq_zero
/-- Range-kernel inclusion $\mathcal{R}(L(X) + Q) \subseteq \mathcal{N}(X)$ for an
$\mathrm{SDLCP}(L, Q)$ solution. -/
theorem IsSDLCPSolution.range_le_ker
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} (h : IsSDLCPSolution L Q X) :
    LinearMap.range (L X + Q).toMatrix.mulVecLin ≤ LinearMap.ker X.toMatrix.mulVecLin :=
  mul_eq_zero_iff_range_mulVecLin_le_ker.mp h.mul_eq_zero

/-- The semidefinite linear complementarity problem $\mathrm{SDLCP}(L, Q)$ is *solvable* if it
admits at least one complementary solution `X : Matrix.SymmFrobenius n`. -/
def IsSDLCPSolvable (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q : Matrix.SymmFrobenius n) : Prop :=
  ∃ X : Matrix.SymmFrobenius n, IsSDLCPSolution L Q X
/-- Definitional expansion of `IsSDLCPSolvable`. -/
theorem isSDLCPSolvable_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n)
    (Q : Matrix.SymmFrobenius n) :
    IsSDLCPSolvable L Q ↔ ∃ X : Matrix.SymmFrobenius n, IsSDLCPSolution L Q X := Iff.rfl
/-- Characterization of `IsSDLCPSolvable` as existence of a complementary
solution. -/
@[simp, grind =] theorem isSDLCPSolvable_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} {Q : Matrix.SymmFrobenius n} :
    IsSDLCPSolvable L Q ↔ ∃ X : Matrix.SymmFrobenius n, IsSDLCPSolution L Q X := Iff.rfl
/-- Every solvable instance $\mathrm{SDLCP}(L, Q)$ is feasible. -/
theorem IsSDLCPSolvable.isSDLCPFeasible
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q : Matrix.SymmFrobenius n} (h : IsSDLCPSolvable L Q) : IsSDLCPFeasible L Q :=
  let ⟨_, hX⟩ := h; hX.isSDLCPFeasible

/-- A linear operator `L` on `Matrix.SymmFrobenius n` has the **$Q$-property** if
$\mathrm{SDLCP}(L, Q)$ is solvable for every `Q : Matrix.SymmFrobenius n`. -/
def HasQProperty (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) : Prop :=
  ∀ Q : Matrix.SymmFrobenius n, IsSDLCPSolvable L Q
/-- Definitional expansion of `HasQProperty`. -/
theorem hasQProperty_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) :
    HasQProperty L ↔ ∀ Q : Matrix.SymmFrobenius n, IsSDLCPSolvable L Q := Iff.rfl
/-- Characterization of `HasQProperty` as universal solvability of
$\mathrm{SDLCP}(L, Q)$. -/
@[simp, grind =] theorem hasQProperty_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} :
    HasQProperty L ↔ ∀ Q : Matrix.SymmFrobenius n, IsSDLCPSolvable L Q := Iff.rfl

/-- A linear operator `L` on `Matrix.SymmFrobenius n` has the **$Q_0$-property** if for every
`Q : Matrix.SymmFrobenius n`, feasibility of $\mathrm{SDLCP}(L, Q)$ implies solvability of
$\mathrm{SDLCP}(L, Q)$. -/
def HasQ0Property (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) : Prop :=
  ∀ Q : Matrix.SymmFrobenius n, IsSDLCPFeasible L Q → IsSDLCPSolvable L Q
/-- Definitional expansion of `HasQ0Property`. -/
theorem hasQ0Property_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) :
    HasQ0Property L ↔ ∀ Q : Matrix.SymmFrobenius n, IsSDLCPFeasible L Q → IsSDLCPSolvable L Q :=
  Iff.rfl
/-- Characterization of `HasQ0Property` as feasibility-implies-solvability for
$\mathrm{SDLCP}(L, Q)$. -/
@[simp, grind =] theorem hasQ0Property_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} :
    HasQ0Property L ↔ ∀ Q : Matrix.SymmFrobenius n, IsSDLCPFeasible L Q → IsSDLCPSolvable L Q :=
  Iff.rfl

/-- For positive semidefinite symmetric matrices `X` and `W`, Frobenius inner-product orthogonality
`inner ℝ X W = 0` holds if and only if $\mathcal{R}(W) \subseteq \mathcal{N}(X)$. -/
theorem inner_eq_zero_iff_range_le_ker_of_posSemidef {X W : Matrix.SymmFrobenius n}
    (hX : X.toMatrix.PosSemidef) (hW : W.toMatrix.PosSemidef) :
    inner ℝ X W = 0 ↔
      LinearMap.range W.toMatrix.mulVecLin ≤ LinearMap.ker X.toMatrix.mulVecLin := by
  rw [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
    (ProperCone.mem_psdCone_iff.mpr hX) (ProperCone.mem_psdCone_iff.mpr hW),
    mul_eq_zero_iff_range_mulVecLin_le_ker]

/-- Matrix-product characterization of `IsSDLCPSolution`: `X` solves
$\mathrm{SDLCP}(L, Q)$ iff `X` and `L X + Q` are positive semidefinite and
`X.toMatrix * (L X + Q).toMatrix = 0`. -/
theorem isSDLCPSolution_iff_mul_eq_zero
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} :
    IsSDLCPSolution L Q X ↔
      X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef ∧
        X.toMatrix * (L X + Q).toMatrix = 0 := by
  refine ⟨fun h ↦ ⟨h.posSemidef_left, h.posSemidef_add, h.mul_eq_zero⟩,
    fun ⟨hX, hW, hmul⟩ ↦ ⟨hX, hW, ?_⟩⟩
  rwa [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
    (ProperCone.mem_psdCone_iff.mpr hX) (ProperCone.mem_psdCone_iff.mpr hW)]

/-- Commuted matrix-product characterization of `IsSDLCPSolution`: `X` solves
$\mathrm{SDLCP}(L, Q)$ iff `X` and `L X + Q` are positive semidefinite and
`(L X + Q).toMatrix * X.toMatrix = 0`. -/
theorem isSDLCPSolution_iff_comm_mul_eq_zero
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} :
    IsSDLCPSolution L Q X ↔
      X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef ∧
        (L X + Q).toMatrix * X.toMatrix = 0 := by
  rw [isSDLCPSolution_iff_mul_eq_zero, X.toMatrix_mul_eq_zero_comm (L X + Q)]

/-- Range-kernel characterization of `IsSDLCPSolution`: `X` solves
$\mathrm{SDLCP}(L, Q)$ iff `X` and `L X + Q` are positive semidefinite and
$\mathcal{R}(L(X) + Q) \subseteq \mathcal{N}(X)$. -/
theorem isSDLCPSolution_iff_range_le_ker
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n}
    {Q X : Matrix.SymmFrobenius n} :
    IsSDLCPSolution L Q X ↔
      X.toMatrix.PosSemidef ∧ (L X + Q).toMatrix.PosSemidef ∧
        LinearMap.range (L X + Q).toMatrix.mulVecLin ≤ LinearMap.ker X.toMatrix.mulVecLin := by
  rw [isSDLCPSolution_iff_mul_eq_zero, mul_eq_zero_iff_range_mulVecLin_le_ker]

/-- Every linear operator on `Matrix.SymmFrobenius n` with the $Q$-property also has the
$Q_0$-property. -/
theorem HasQProperty.hasQ0Property
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} (hL : HasQProperty L) :
    HasQ0Property L :=
  fun Q _ ↦ hL Q

/-- Whenever `Q` is positive semidefinite, `X = 0` solves $\mathrm{SDLCP}(L, Q)$. -/
theorem isSDLCPSolution_zero_of_posSemidef
    (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) {Q : Matrix.SymmFrobenius n}
    (hQ : Q.toMatrix.PosSemidef) : IsSDLCPSolution L Q 0 := by
  simp [isSDLCPSolution_iff, Matrix.PosSemidef.zero, hQ]

/-- Whenever `Q` is positive semidefinite, $\mathrm{SDLCP}(L, Q)$ is solvable. -/
theorem isSDLCPSolvable_of_posSemidef
    (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) {Q : Matrix.SymmFrobenius n}
    (hQ : Q.toMatrix.PosSemidef) : IsSDLCPSolvable L Q :=
  ⟨0, isSDLCPSolution_zero_of_posSemidef L hQ⟩

/-- Because `X = 0` solves $\mathrm{SDLCP}(L, Q)$ whenever `Q` is positive semidefinite, `L` has
the $Q_0$-property if and only if feasibility implies solvability for all `Q` that are not positive
semidefinite. -/
theorem hasQ0Property_iff_of_not_posSemidef
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} :
    HasQ0Property L ↔ ∀ Q : Matrix.SymmFrobenius n, ¬ Q.toMatrix.PosSemidef →
      IsSDLCPFeasible L Q → IsSDLCPSolvable L Q := by
  refine ⟨fun h Q _ hfeas ↦ h Q hfeas, fun h Q hfeas ↦ ?_⟩
  by_cases hQ : Q.toMatrix.PosSemidef
  · exact isSDLCPSolvable_of_posSemidef L hQ
  · exact h Q hQ hfeas

end SDLCP

/-! ### Rank-one outer products, multiplicative maps, and positive operators -/

section RankHelpers

/-- For any finite real rectangular matrix `A`, the Gram matrix `A * Aᵀ` has the same rank as
`A`. -/
theorem rank_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).rank = A.rank := by
  have h : A * Aᵀ = Aᵀᴴ * Aᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [h, rank_conjTranspose_mul_self, rank_transpose]

/-- The outer product `vecMulVec x y` of two nonzero real vectors has rank `1`. -/
theorem rank_vecMulVec_of_ne_zero {m n : Type*} [Fintype n]
    {x : m → ℝ} {y : n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (vecMulVec x y).rank = 1 := by
  have hmul : ∀ z : n → ℝ, vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := fun z ↦ by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrange : LinearMap.range (vecMulVec x y).mulVecLin = Submodule.span ℝ {x} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      rw [mulVecLin_apply, hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have hyy : y ⬝ᵥ y ≠ 0 := fun h0 ↦ hy (dotProduct_self_eq_zero.mp h0)
      refine ⟨(y ⬝ᵥ y)⁻¹ • y, ?_⟩
      rw [mulVecLin_apply, hmul, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hyy, one_smul]
  rw [Matrix.rank, hrange, finrank_span_singleton hx]

/-- Every rank-one real matrix `A : Matrix m n ℝ` factors as an outer product `vecMulVec x y` of
two nonzero vectors `x` and `y`. -/
theorem exists_vecMulVec_of_rank_eq_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (hA : A.rank = 1) :
    ∃ x : m → ℝ, ∃ y : n → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ A = vecMulVec x y := by
  obtain ⟨L, R₀, hLR⟩ := A.exists_eq_mul_of_rank_le hA.le
  let x : m → ℝ := fun i ↦ L i 0
  let y : n → ℝ := fun j ↦ R₀ 0 j
  have hxy : A = vecMulVec x y := by
    rw [hLR]
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, x, y]
  have hx : x ≠ 0 := fun hx0 ↦ by
    have h0 : A = 0 := by ext i j; simp [hxy, hx0]
    simp [h0] at hA
  have hy : y ≠ 0 := fun hy0 ↦ by
    have h0 : A = 0 := by ext i j; simp [hxy, hy0]
    simp [h0] at hA
  exact ⟨x, y, hx, hy, hxy⟩

end RankHelpers

section MultiplicativeMap

open Matrix.SymmFrobenius

variable {n : Type*} [Fintype n]

/-- The **multiplicative map** $M_A : \mathbb{S}^n \to \mathbb{S}^n$ associated with
`A : Matrix n n ℝ`, sending `X` to $A X A^\top$. -/
def multiplicativeMap (A : Matrix n n ℝ) : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n where
  toFun X := ofIsSymm (A * X.toMatrix * Aᵀ) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc])
  map_add' X Y := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext i j; simp
/-- Definitional formula for `multiplicativeMap` via `ofIsSymm`. -/
theorem multiplicativeMap_def (A : Matrix n n ℝ) (X : SymmFrobenius n) :
    multiplicativeMap A X =
      ofIsSymm (A * X.toMatrix * Aᵀ) (by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          X.transpose_toMatrix, Matrix.mul_assoc]) := rfl
/-- Underlying matrix of `multiplicativeMap A X` equals `A * X.toMatrix * Aᵀ`. -/
@[simp, grind =] theorem toMatrix_multiplicativeMap (A : Matrix n n ℝ) (X : SymmFrobenius n) :
    (multiplicativeMap A X).toMatrix = A * X.toMatrix * Aᵀ := rfl
/-- The multiplicative map of the zero matrix is the zero linear map. -/
@[simp] theorem multiplicativeMap_zero : multiplicativeMap (0 : Matrix n n ℝ) = 0 := by
  ext X i j; simp
/-- Negating `A` leaves the multiplicative map $M_A$ unchanged: $M_{-A} = M_A$. -/
@[simp] theorem multiplicativeMap_neg (A : Matrix n n ℝ) :
    multiplicativeMap (-A) = multiplicativeMap A := by
  ext X i j; simp
/-- Scaling `A` by `c : ℝ` scales the multiplicative map $M_A$ by `c ^ 2`. -/
theorem multiplicativeMap_smul (c : ℝ) (A : Matrix n n ℝ) :
    multiplicativeMap (c • A) = (c ^ 2) • multiplicativeMap A := by
  ext X i j
  simp only [toMatrix_multiplicativeMap, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, LinearMap.smul_apply, map_smul]
/-- The multiplicative map associated with the identity matrix is the identity linear map. -/
@[simp] theorem multiplicativeMap_one [DecidableEq n] :
    multiplicativeMap (1 : Matrix n n ℝ) = LinearMap.id := by
  ext X i j; simp
/-- Multiplicative maps compose covariantly: $M_{A B} = M_A \circ M_B$. -/
theorem multiplicativeMap_mul (A B : Matrix n n ℝ) :
    multiplicativeMap (A * B) = (multiplicativeMap A).comp (multiplicativeMap B) := by
  ext X i j; simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Underlying matrix formula for a rank-one multiplicative map $M_{x y^\top}(X) =
(y^\top X y) x x^\top$. -/
theorem toMatrix_multiplicativeMap_vecMulVec (x y : n → ℝ) (X : SymmFrobenius n) :
    (multiplicativeMap (Matrix.vecMulVec x y) X).toMatrix =
      (y ⬝ᵥ (X.toMatrix *ᵥ y)) • Matrix.vecMulVec x x := by
  let M : Matrix n n ℝ := X.toMatrix
  ext i j
  change ((Matrix.vecMulVec x y * M) * (Matrix.vecMulVec x y)ᵀ) i j =
    ((y ⬝ᵥ (M *ᵥ y)) • Matrix.vecMulVec x x) i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Action of a rank-one multiplicative map $M_{x y^\top}$ in `Matrix.SymmFrobenius n`:
$M_{x y^\top}(X) = (y^\top X y) \, x x^\top$. -/
theorem multiplicativeMap_vecMulVec (x y : n → ℝ) (X : SymmFrobenius n) :
    multiplicativeMap (Matrix.vecMulVec x y) X =
      (y ⬝ᵥ (X.toMatrix *ᵥ y)) • outerSelf (WithLp.toLp 2 x) := by
  apply toMatrix_injective
  rw [toMatrix_multiplicativeMap_vecMulVec, map_smul, toMatrix_outerSelf, WithLp.ofLp_toLp]

/-- The multiplicative operator `multiplicativeMap A` on `Matrix.SymmFrobenius n` has
one-dimensional range if and only if `A` has rank `1`. -/
theorem finrank_range_multiplicativeMap_eq_one_iff_rank_eq_one {A : Matrix n n ℝ} :
    Module.finrank ℝ (LinearMap.range (multiplicativeMap A)) = 1 ↔ A.rank = 1 := by
  constructor
  · intro hfin
    classical
    have hAne : A ≠ 0 := fun h0 ↦ by
      rw [h0, multiplicativeMap_zero, LinearMap.range_zero, finrank_bot] at hfin
      exact zero_ne_one hfin
    have hex : ∃ v : n → ℝ, A *ᵥ v ≠ 0 := by
      by_contra! hall
      exact hAne (Matrix.ext fun i j ↦ by
        have hji := congrFun (hall (Pi.single j 1)) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hji)
    obtain ⟨v, hv⟩ := hex
    let Y : SymmFrobenius n := multiplicativeMap A (outerSelf (WithLp.toLp 2 v))
    have hY_mat : Y.toMatrix = Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) := by
      ext i j
      simp only [Y, toMatrix_multiplicativeMap, toMatrix_outerSelf_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hY_ne : Y ≠ 0 := fun h0 ↦ by
      have hmat0 : Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) = 0 := by
        rw [← hY_mat, h0, map_zero]
      have hrank1 := rank_vecMulVec_of_ne_zero hv hv
      simp [hmat0] at hrank1
    have hspan_le : Submodule.span ℝ {Y} ≤ LinearMap.range (multiplicativeMap A) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨outerSelf (WithLp.toLp 2 v), rfl⟩)
    have hspan_eq : Submodule.span ℝ {Y} = LinearMap.range (multiplicativeMap A) :=
      Submodule.eq_of_le_of_finrank_eq hspan_le ((finrank_span_singleton hY_ne).trans hfin.symm)
    let IS : SymmFrobenius n := ofIsSymm (1 : Matrix n n ℝ) Matrix.isSymm_one
    have hmem : multiplicativeMap A IS ∈ Submodule.span ℝ {Y} := by
      rw [hspan_eq]
      exact ⟨IS, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hAAt : A * Aᵀ = c • Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) := by
      have hmat := congrArg toMatrix hc.symm
      simpa only [IS, toMatrix_multiplicativeMap, toMatrix_ofIsSymm, Matrix.mul_one, map_smul,
        hY_mat] using hmat
    have hsmul_le : (c • Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v)).rank ≤
        (Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v)).rank := by
      refine Submodule.finrank_mono ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨c • w, by simp⟩
    have hrank_le : A.rank ≤ 1 := by
      rw [← rank_mul_transpose_self A, hAAt]
      exact hsmul_le.trans_eq (rank_vecMulVec_of_ne_zero hv hv)
    have hrank_pos : 0 < A.rank := by
      by_contra h0
      have hr0 : A.rank = 0 := Nat.eq_zero_of_not_pos h0
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
      exact hv (by simpa using DFunLike.congr_fun hr0 v)
    omega
  · intro hA
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_vecMulVec_of_rank_eq_one hA
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hu : outerSelf u ≠ 0 :=
      outerSelf_eq_zero_iff.not.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hyy : y ⬝ᵥ y ≠ 0 := fun h0 ↦ hy (dotProduct_self_eq_zero.mp h0)
    have hrange : LinearMap.range (multiplicativeMap (Matrix.vecMulVec x y)) =
        Submodule.span ℝ {outerSelf u} := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨X, rfl⟩
        rw [multiplicativeMap_vecMulVec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        let Y : SymmFrobenius n := ((y ⬝ᵥ y) ^ 2)⁻¹ • outerSelf (WithLp.toLp 2 y)
        refine ⟨Y, ?_⟩
        have hquad : y ⬝ᵥ (Y.toMatrix *ᵥ y) = 1 := by
          have hmv : (outerSelf (WithLp.toLp 2 y)).toMatrix *ᵥ y = (y ⬝ᵥ y) • y := by
            ext i
            simp only [toMatrix_outerSelf_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
              smul_eq_mul]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          simp only [Y, map_smul, Matrix.smul_mulVec, hmv, smul_smul, dotProduct_smul, smul_eq_mul]
          rw [mul_assoc, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hyy)]
        rw [multiplicativeMap_vecMulVec, hquad, one_smul]
    rw [hrange, finrank_span_singleton hu]

end MultiplicativeMap

section PositiveOperatorDefs

variable {n : Type*}

/-- A linear operator `L` on `Matrix.SymmFrobenius n` is a **positive operator** with respect to
the positive semidefinite cone if `L` maps positive semidefinite matrices to positive semidefinite
matrices. -/
def IsPositiveOperator (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) : Prop :=
  ∀ X : Matrix.SymmFrobenius n, X.toMatrix.PosSemidef → (L X).toMatrix.PosSemidef
/-- Definitional expansion of `IsPositiveOperator`. -/
theorem isPositiveOperator_def (L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n) :
    IsPositiveOperator L ↔
      ∀ X : Matrix.SymmFrobenius n, X.toMatrix.PosSemidef → (L X).toMatrix.PosSemidef := Iff.rfl
/-- Characterization of `IsPositiveOperator` by cone invariance
$X \succeq 0 \implies L(X) \succeq 0$. -/
@[simp, grind =] theorem isPositiveOperator_iff
    {L : Matrix.SymmFrobenius n →ₗ[ℝ] Matrix.SymmFrobenius n} :
    IsPositiveOperator L ↔
      ∀ X : Matrix.SymmFrobenius n, X.toMatrix.PosSemidef → (L X).toMatrix.PosSemidef := Iff.rfl

end PositiveOperatorDefs

section PositiveOperators

variable {n : Type*} [Fintype n]

/-- Every multiplicative map $M_A(X) = A X A^\top$ is a positive operator on
`Matrix.SymmFrobenius n`. -/
theorem isPositiveOperator_multiplicativeMap (A : Matrix n n ℝ) :
    IsPositiveOperator (multiplicativeMap A) := by
  intro X hX
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (multiplicativeMap A X).isHermitian_toMatrix fun v ↦ ?_
  rw [toMatrix_multiplicativeMap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hquad : star v ⬝ᵥ (A *ᵥ (X.toMatrix *ᵥ (Aᵀ *ᵥ v))) =
      star (Aᵀ *ᵥ v) ⬝ᵥ (X.toMatrix *ᵥ (Aᵀ *ᵥ v)) := by
    rw [star_trivial, star_trivial, Matrix.dotProduct_mulVec v A, ← Matrix.mulVec_transpose]
  rw [hquad]
  exact hX.dotProduct_mulVec_nonneg (Aᵀ *ᵥ v)

/-- If the multiplicative map $M_A$ possesses the $Q$-property on `Matrix.SymmFrobenius n`, then
matrix-vector multiplication `A.mulVec` is bijective. -/
theorem bijective_mulVec_of_hasQProperty_multiplicativeMap {A : Matrix n n ℝ}
    (hQ : HasQProperty (multiplicativeMap A)) :
    Function.Bijective A.mulVec := by
  have hinj_tr : Function.Injective Aᵀ.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    let Q : Matrix.SymmFrobenius n := -Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)
    obtain ⟨X, hsol⟩ := hQ Q
    have hW := hsol.posSemidef_add.dotProduct_mulVec_nonneg x
    have hMAx : (multiplicativeMap A X).toMatrix *ᵥ x = 0 := by
      rw [toMatrix_multiplicativeMap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hQx : (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)).toMatrix *ᵥ x =
        (x ⬝ᵥ x) • x := by
      ext i
      simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [Q, star_trivial, map_add, map_neg, Matrix.add_mulVec, Matrix.neg_mulVec, hMAx,
      zero_add, hQx, dotProduct_neg, dotProduct_smul, smul_eq_mul, ← sq] at hW
    have hxx0 : x ⬝ᵥ x = 0 := sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp hW) (sq_nonneg _))
    exact dotProduct_self_eq_zero.mp hxx0
  have hrank : A.rank = Fintype.card n := by
    rw [← A.rank_transpose]
    exact Aᵀ.rank_eq_card_iff_mulVec_injective.mpr hinj_tr
  have hinj : Function.Injective A.mulVec :=
    A.rank_eq_card_iff_mulVec_injective.mp hrank
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp (A.coe_mulVecLin ▸ hinj)⟩

/-- If the multiplicative map $M_A$ possesses the $Q$-property, then `A` is nonsingular
(`IsUnit A`). -/
theorem isUnit_of_hasQProperty_multiplicativeMap [DecidableEq n] {A : Matrix n n ℝ}
    (hQ : HasQProperty (multiplicativeMap A)) :
    IsUnit A :=
  A.mulVec_injective_iff_isUnit.mp (bijective_mulVec_of_hasQProperty_multiplicativeMap hQ).injective

/-- Combined statement for the multiplicative map $M_A$: $M_A$ is a positive operator on the
positive semidefinite cone, and if $M_A$ has the $Q$-property then `A` is nonsingular. -/
theorem multiplicativeMap_positive_and_isUnit [DecidableEq n] (A : Matrix n n ℝ) :
    IsPositiveOperator (multiplicativeMap A) ∧
      (HasQProperty (multiplicativeMap A) → IsUnit A) :=
  ⟨isPositiveOperator_multiplicativeMap A, isUnit_of_hasQProperty_multiplicativeMap⟩

/-- For any singular matrix `A` (`¬ IsUnit A`), the multiplicative map $M_A$ does not have the
$Q$-property. -/
theorem not_hasQProperty_multiplicativeMap_of_not_isUnit [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ¬ IsUnit A) :
    ¬ HasQProperty (multiplicativeMap A) :=
  fun hQ ↦ hA (isUnit_of_hasQProperty_multiplicativeMap hQ)

/-- In dimension `2 ≤ Fintype.card n`, the multiplicative map $M_A$ of any rank-one matrix `A`
fails to have the $Q$-property. -/
theorem not_hasQProperty_multiplicativeMap_of_rank_eq_one {A : Matrix n n ℝ}
    (hA : A.rank = 1) (hn : 2 ≤ Fintype.card n) :
    ¬ HasQProperty (multiplicativeMap A) := by
  intro hQ
  have hcard : A.rank = Fintype.card n :=
    A.rank_eq_card_iff_mulVec_injective.mpr
      (bijective_mulVec_of_hasQProperty_multiplicativeMap hQ).injective
  omega

end PositiveOperators

/-! ### Moore–Penrose pseudoinverse, symmetric range-kernel duality, and $2 \times 2$ Gram bounds -/

section SpectralMoorePenrose

private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Moore–Penrose pseudoinverse of a real diagonal matrix `diagonal d` is the entrywise
pseudoinverse `diagonal (fun i ↦ (d i)⁻¹)` (with `0⁻¹ = 0` in `ℝ`). -/
theorem pinv_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    (diagonal d).pinv = diagonal (fun i ↦ (d i)⁻¹) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  have hd1 : diagonal d * diagonal (fun i ↦ (d i)⁻¹) * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h0 : d i = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ h0, one_mul]
  have hd2 : diagonal (fun i ↦ (d i)⁻¹) * diagonal d * diagonal (fun i ↦ (d i)⁻¹) =
      diagonal (fun i ↦ (d i)⁻¹) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h0 : d i = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0, one_mul]
  have hherm1 : (diagonal d * diagonal (fun i ↦ (d i)⁻¹)).IsHermitian := by
    rw [diagonal_mul_diagonal, isHermitian_iff_isSymm]
    exact isSymm_diagonal _
  have hherm2 : (diagonal (fun i ↦ (d i)⁻¹) * diagonal d).IsHermitian := by
    rw [diagonal_mul_diagonal, isHermitian_iff_isSymm]
    exact isSymm_diagonal _
  exact ⟨hd1, hd2, hherm1, hherm2⟩

/-- For an orthogonal matrix `U ∈ Matrix.orthogonalGroup n ℝ` and diagonal entries `d : n → ℝ`, the
Moore–Penrose pseudoinverse of `U * diagonal d * Uᵀ` is
`U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ`. -/
theorem pinv_orthogonal_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ Matrix.orthogonalGroup n ℝ) (d : n → ℝ) :
    (U * diagonal d * Uᵀ).pinv = U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
  rw [mem_orthogonalGroup_iff] at hU
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  let D := diagonal d
  let D' := diagonal (fun i ↦ (d i)⁻¹)
  have hMP_D : IsMoorePenroseInverse D D' :=
    pinv_eq_iff_isMoorePenroseInverse.mp (pinv_diagonal d)
  rw [isMoorePenroseInverse_iff] at hMP_D
  rcases hMP_D with ⟨hD1, hD2, hDH1, hDH2⟩
  have hAG : (U * D * Uᵀ) * (U * D' * Uᵀ) = U * (D * D') * Uᵀ := by
    calc (U * D * Uᵀ) * (U * D' * Uᵀ)
      _ = U * (D * ((Uᵀ * U) * (D' * Uᵀ))) := by simp only [Matrix.mul_assoc]
      _ = U * (D * D') * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  have hGA : (U * D' * Uᵀ) * (U * D * Uᵀ) = U * (D' * D) * Uᵀ := by
    calc (U * D' * Uᵀ) * (U * D * Uᵀ)
      _ = U * (D' * ((Uᵀ * U) * (D * Uᵀ))) := by simp only [Matrix.mul_assoc]
      _ = U * (D' * D) * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * D * Uᵀ) * (U * D' * Uᵀ) * (U * D * Uᵀ)
      _ = (U * (D * D') * Uᵀ) * (U * D * Uᵀ) := by rw [hAG]
      _ = U * ((D * D') * ((Uᵀ * U) * (D * Uᵀ))) := by simp only [Matrix.mul_assoc]
      _ = U * ((D * D' * D) * Uᵀ) := by
          rw [hUtU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = U * D * Uᵀ := by rw [hD1, ← Matrix.mul_assoc]
  · calc (U * D' * Uᵀ) * (U * D * Uᵀ) * (U * D' * Uᵀ)
      _ = (U * (D' * D) * Uᵀ) * (U * D' * Uᵀ) := by rw [hGA]
      _ = U * ((D' * D) * ((Uᵀ * U) * (D' * Uᵀ))) := by simp only [Matrix.mul_assoc]
      _ = U * ((D' * D * D') * Uᵀ) := by
          rw [hUtU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = U * D' * Uᵀ := by rw [hD2, ← Matrix.mul_assoc]
  · rw [hAG, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_mul_conjTranspose U hDH1
  · rw [hGA, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_mul_conjTranspose U hDH2

/-- Spectral formula for the Moore–Penrose pseudoinverse of a real symmetric (`IsHermitian`)
matrix `A`: `A.pinv = U * diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ` where
`U = hA.eigenvectorUnitary`. -/
theorem IsHermitian.pinv_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.pinv = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal hA.eigenvalues * (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have hU : (hA.eigenvectorUnitary : Matrix n n ℝ) ∈ Matrix.orthogonalGroup n ℝ := by
    simp [Matrix.orthogonalGroup]
  conv_lhs => rw [hspec]
  exact pinv_orthogonal_conj_diagonal hU hA.eigenvalues

/-- The Moore–Penrose pseudoinverse of a symmetric real matrix is symmetric. -/
theorem IsSymm.pinv {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.pinv.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial, ← pinv_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- For every vector `u` in the column space `LinearMap.range A.mulVecLin` of a real rectangular
matrix `A`, `A *ᵥ (A.pinv *ᵥ u) = u`. -/
theorem mulVec_pinv_mulVec_of_mem_range {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {u : m → ℝ} (hu : u ∈ LinearMap.range A.mulVecLin) :
    A *ᵥ (A.pinv *ᵥ u) = u := by
  obtain ⟨x, rfl⟩ := hu
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]

/-- For a symmetric real matrix `A`, if `A *ᵥ x = u`, then the quadratic form `u ⬝ᵥ (A.pinv *ᵥ u)`
equals `u ⬝ᵥ x`, independent of the choice of preimage `x`. -/
theorem IsSymm.dotProduct_pinv_mulVec_of_mulVec_eq {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {x u : n → ℝ} (hx : A *ᵥ x = u) :
    u ⬝ᵥ (A.pinv *ᵥ u) = u ⬝ᵥ x := by
  have hu : u ∈ LinearMap.range A.mulVecLin := ⟨x, hx⟩
  calc u ⬝ᵥ (A.pinv *ᵥ u)
    _ = (A *ᵥ x) ⬝ᵥ (A.pinv *ᵥ u) := by rw [hx]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (A.pinv *ᵥ u)) := mulVec_dotProduct_eq_dotProduct_transpose_mulVec A x _
    _ = x ⬝ᵥ (A *ᵥ (A.pinv *ᵥ u)) := by rw [hA.eq]
    _ = x ⬝ᵥ u := by rw [mulVec_pinv_mulVec_of_mem_range hu]
    _ = u ⬝ᵥ x := dotProduct_comm x u

/-- For a symmetric real matrix `A`, every vector `y` in the column space
`LinearMap.range A.mulVecLin` is orthogonal (`y ⬝ᵥ z = 0`) to every vector `z` in the null space
`LinearMap.ker A.mulVecLin`. -/
theorem IsSymm.dotProduct_eq_zero_of_mem_range_of_mem_ker {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {y z : n → ℝ}
    (hy : y ∈ LinearMap.range A.mulVecLin) (hz : z ∈ LinearMap.ker A.mulVecLin) :
    y ⬝ᵥ z = 0 := by
  obtain ⟨w, rfl⟩ := hy
  rw [LinearMap.mem_ker, mulVecLin_apply] at hz
  rw [mulVecLin_apply, mulVec_dotProduct_eq_dotProduct_transpose_mulVec, hA.eq, hz,
    dotProduct_zero]

/-- Orthogonal range-kernel duality for a symmetric real matrix `A`: a vector `u` belongs to
$\mathcal{R}(A)$ if and only if `u` is orthogonal to every `z` in $\mathcal{N}(A)$. -/
theorem IsSymm.mem_range_mulVecLin_iff_forall_ker {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {u : n → ℝ} :
    u ∈ LinearMap.range A.mulVecLin ↔ ∀ z : n → ℝ, A *ᵥ z = 0 → u ⬝ᵥ z = 0 := by
  refine ⟨fun hu z hz ↦ IsSymm.dotProduct_eq_zero_of_mem_range_of_mem_ker hA hu hz, fun h ↦ ?_⟩
  have hcompl : IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range A.mulVecLin) := by
    have hc := A.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
    rwa [conjTranspose_eq_transpose_of_trivial, hA.eq] at hc
  have htop : u ∈ LinearMap.ker A.mulVecLin ⊔ LinearMap.range A.mulVecLin := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp htop
  have hzy0 : (z + y) ⬝ᵥ z = 0 := h z hz
  rw [add_dotProduct, IsSymm.dotProduct_eq_zero_of_mem_range_of_mem_ker hA hy hz, add_zero] at hzy0
  have hz0 : z = 0 := dotProduct_self_eq_zero.mp hzy0
  simpa [hz0] using hy

/-- Nonnegativity of the $2 \times 2$ Gram determinant $(u^\top W u)(v^\top W v) - (u^\top W v)^2$
associated with any positive semidefinite real matrix `W` and vectors `u, v : n → ℝ`. -/
theorem PosSemidef.det_gram_two_nonneg {n : Type*} [Fintype n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) (u v : n → ℝ) :
    0 ≤ (u ⬝ᵥ (W *ᵥ u)) * (v ⬝ᵥ (W *ᵥ v)) - (u ⬝ᵥ (W *ᵥ v)) ^ 2 := by
  have hsymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
  have hvu : v ⬝ᵥ (W *ᵥ u) = u ⬝ᵥ (W *ᵥ v) := by
    calc v ⬝ᵥ (W *ᵥ u)
      _ = (W *ᵥ u) ⬝ᵥ v := dotProduct_comm _ _
      _ = u ⬝ᵥ (Wᵀ *ᵥ v) := mulVec_dotProduct_eq_dotProduct_transpose_mulVec W u v
      _ = u ⬝ᵥ (W *ᵥ v) := by rw [hsymm.eq]
  let a := u ⬝ᵥ (W *ᵥ u)
  let b := v ⬝ᵥ (W *ᵥ v)
  let c := u ⬝ᵥ (W *ᵥ v)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * c + t ^ 2 * b := fun t ↦ by
    have ht := hW.dotProduct_mulVec_nonneg (u + t • v)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hvu] at ht
    linarith [show a = u ⬝ᵥ (W *ᵥ u) from rfl, show b = v ⬝ᵥ (W *ᵥ v) from rfl,
      show c = u ⬝ᵥ (W *ᵥ v) from rfl, show t * (t * b) = t ^ 2 * b by ring]
  have hb_nn : 0 ≤ b := by simpa [star_trivial] using hW.dotProduct_mulVec_nonneg v
  rcases hb_nn.eq_or_lt with hb0 | hb_pos
  · have hc0 : c = 0 := by
      by_contra hc_ne
      have hbad := hquad ((-a - 1) / (2 * c))
      have hcancel : 2 * ((-a - 1) / (2 * c)) * c = -a - 1 := by
        field_simp [hc_ne]
      rw [← hb0, mul_zero, add_zero, hcancel] at hbad
      linarith
    simp [b, c, ← hb0, hc0]
  · have hopt := hquad (-c / b)
    have hrew : a + 2 * (-c / b) * c + (-c / b) ^ 2 * b = (a * b - c ^ 2) / b := by
      field_simp [hb_pos.ne']
      ring
    rw [hrew] at hopt
    exact ((div_nonneg_iff.mp hopt).resolve_right fun h ↦ absurd h.2 (not_le_of_gt hb_pos)).1

end SpectralMoorePenrose

end Papers.arxiv_2609_37197
