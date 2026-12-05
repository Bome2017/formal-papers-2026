module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Positivity

/-!
# Problem Classes, Fixed-Step First-Order Methods, and Performance Estimation Programs

Core definitions and foundational properties for the minimax design and uniqueness theory of
fixed-step first-order methods on smooth convex optimization problems (`arXiv:2609.07671`):

1. **Matrix and vector primitives**: `HasNonposOffDiag`, `IsRowColSumNonneg`, `symMatrix`,
   `onesVec`, `stdBasis`, and the top-left scalar border block `scalarTopLeftBlock`.
2. **Smooth convex problem classes (`probClassDist`, `probClassSubopt`)**: `1`-smooth convex
   functions `f : EuclideanSpace ℝ (Fin d) → ℝ` attaining a global minimum `xStar` with either
   `(1 / 2) * ‖x₀ - xStar‖ ^ 2 ≤ 1` or `f x₀ - f xStar ≤ 1`.
3. **Fixed-step first-order methods (`fixedStepMethods`, `fixedStepIter`) and minimax rates**:
   unit lower triangular step matrices `W`, causal gradient trajectories, worst-case performance
   functionals `worstCaseDistToSubopt`, `worstCaseSuboptToGrad`, `worstCaseDistToGrad`, and the
   three minimax design values `minimaxDistToSubopt`, `minimaxSuboptToGrad`, `minimaxDistToGrad`.
4. **Performance Estimation Problem (PEP) primal and dual programs**: affine interpolation slacks
   `pepSlack` on `(F, G)` and the primal and compact-dual PEP formulations for all three
   performance criteria under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.HasNonposOffDiag`, `Papers.arxiv_2609_07671.IsRowColSumNonneg`,
  `Papers.arxiv_2609_07671.symMatrix`, `Papers.arxiv_2609_07671.onesVec`,
  `Papers.arxiv_2609_07671.stdBasis`, `Papers.arxiv_2609_07671.scalarTopLeftBlock`.
* `Papers.arxiv_2609_07671.IsSmoothConvex`, `Papers.arxiv_2609_07671.IsOneSmoothConvex`,
  `Papers.arxiv_2609_07671.probClassDist`, `Papers.arxiv_2609_07671.probClassSubopt`.
* `Papers.arxiv_2609_07671.fixedStepMethods`, `Papers.arxiv_2609_07671.fixedStepIterScaled`,
  `Papers.arxiv_2609_07671.fixedStepIter`,
  `Papers.arxiv_2609_07671.worstCaseDistToSubopt`,
  `Papers.arxiv_2609_07671.worstCaseSuboptToGrad`,
  `Papers.arxiv_2609_07671.worstCaseDistToGrad`,
  `Papers.arxiv_2609_07671.minimaxDistToSubopt`,
  `Papers.arxiv_2609_07671.minimaxSuboptToGrad`,
  `Papers.arxiv_2609_07671.minimaxDistToGrad`.
* `Papers.arxiv_2609_07671.pepSlack`,
  `Papers.arxiv_2609_07671.IsDistPrimalPEPFeasible`,
  `Papers.arxiv_2609_07671.IsDistDualPEPFeasible`,
  `Papers.arxiv_2609_07671.distPrimalPEPVal`, `Papers.arxiv_2609_07671.distDualPEPVal`,
  `Papers.arxiv_2609_07671.IsGradPrimalPEPFeasible`,
  `Papers.arxiv_2609_07671.IsGradDualPEPFeasible`,
  `Papers.arxiv_2609_07671.gradPrimalPEPVal`, `Papers.arxiv_2609_07671.gradDualPEPVal`,
  `Papers.arxiv_2609_07671.IsLemniPrimalPEPFeasible`,
  `Papers.arxiv_2609_07671.IsLemniDualPEPFeasible`,
  `Papers.arxiv_2609_07671.lemniPrimalPEPVal`, `Papers.arxiv_2609_07671.lemniDualPEPVal`.

## Source correspondence

Formalizes foundational definitions from `arXiv:2609.07671`:
* `contents/introduction.tex`: `probClassDist`, `probClassSubopt`, `fixedStepMethods`,
  `fixedStepIterScaled`, `fixedStepIter`, `worstCaseDistToSubopt`, `worstCaseSuboptToGrad`,
  `worstCaseDistToGrad`, `minimaxDistToSubopt`, `minimaxSuboptToGrad`, `minimaxDistToGrad`.
* `contents/preliminaries.tex`,
  `contents/ogmg.tex`, and
  `contents/lemniscate.tex`:
  `pepSlack` and the primal and compact-dual PEP formulations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set

/-! ### 1. Matrix predicates, symmetrization, standard vectors, and border blocks -/

section MatrixDefs

variable {ι : Type*}

/-- A square real matrix has nonpositive off-diagonal entries. -/
def HasNonposOffDiag (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j ≤ 0

theorem hasNonposOffDiag_def (A : Matrix ι ι ℝ) :
    HasNonposOffDiag A ↔ ∀ i j, i ≠ j → A i j ≤ 0 := by rfl

@[simp]
theorem hasNonposOffDiag_iff {A : Matrix ι ι ℝ} :
    HasNonposOffDiag A ↔ ∀ i j, i ≠ j → A i j ≤ 0 := by rfl

/-- A square real matrix on a finite index type has nonnegative row sums and column sums. -/
def IsRowColSumNonneg [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ i, 0 ≤ ∑ j, A i j) ∧ (∀ j, 0 ≤ ∑ i, A i j)

theorem isRowColSumNonneg_def [Fintype ι] (A : Matrix ι ι ℝ) :
    IsRowColSumNonneg A ↔ (∀ i, 0 ≤ ∑ j, A i j) ∧ (∀ j, 0 ≤ ∑ i, A i j) := by rfl

@[simp]
theorem isRowColSumNonneg_iff [Fintype ι] {A : Matrix ι ι ℝ} :
    IsRowColSumNonneg A ↔ (∀ i, 0 ≤ ∑ j, A i j) ∧ (∀ j, 0 ≤ ∑ i, A i j) := by rfl

/-- Symmetric part `\frac{1}{2}(A + A^\top)` of a square real matrix. -/
noncomputable def symMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

theorem symMatrix_def (A : Matrix ι ι ℝ) :
    symMatrix A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

@[simp]
theorem symMatrix_apply (A : Matrix ι ι ℝ) (i j : ι) :
    symMatrix A i j = (A i j + A j i) / 2 := by
  change (1 / 2 : ℝ) * (A i j + A j i) = (A i j + A j i) / 2
  ring

/-- The symmetric part `symMatrix A` is symmetric. -/
theorem symMatrix_isSymm (A : Matrix ι ι ℝ) : (symMatrix A).IsSymm := by
  ext i j
  simp only [transpose_apply, symMatrix_apply]
  ring

@[simp]
theorem symMatrix_transpose (A : Matrix ι ι ℝ) : symMatrix Aᵀ = symMatrix A := by
  ext i j
  simp only [symMatrix_apply, transpose_apply]
  ring

/-- The all-ones real vector indexed by `ι`. -/
def onesVec (ι : Type*) : ι → ℝ :=
  fun _ ↦ 1

theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

@[simp]
theorem onesVec_apply (i : ι) : onesVec ι i = 1 := by rfl

/-- The `i`-th standard basis vector in `ι → ℝ`. -/
def stdBasis [DecidableEq ι] (i : ι) : ι → ℝ :=
  Pi.single i 1

theorem stdBasis_def [DecidableEq ι] (i : ι) : stdBasis i = Pi.single i 1 := by rfl

@[simp]
theorem stdBasis_apply_same [DecidableEq ι] (i : ι) : stdBasis i i = 1 := by
  simp [stdBasis]

@[simp]
theorem stdBasis_apply_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) : stdBasis i j = 0 := by
  simp [stdBasis, Pi.single_eq_of_ne h]

/-- Entrywise formula for the `i`-th standard basis vector. -/
theorem stdBasis_apply [DecidableEq ι] (i j : ι) :
    stdBasis i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Multiplying a matrix by `onesVec ι` produces its vector of row sums. -/
theorem mulVec_onesVec [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    A.mulVec (onesVec ι) i = ∑ j, A i j := by
  simp [mulVec, dotProduct]

/-- Multiplying the transpose of a matrix by `onesVec ι` produces its vector of column sums. -/
theorem transpose_mulVec_onesVec [Fintype ι] (A : Matrix ι ι ℝ) (j : ι) :
    Aᵀ.mulVec (onesVec ι) j = ∑ i, A i j := by
  simp [mulVec, dotProduct]

@[simp]
theorem dotProduct_stdBasis_left [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    dotProduct (stdBasis i) x = x i := by
  rw [stdBasis_def]
  exact single_one_dotProduct i x

@[simp]
theorem dotProduct_stdBasis_right [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    dotProduct x (stdBasis i) = x i := by
  rw [stdBasis_def]
  exact dotProduct_single_one x i

/-- The quadratic form of `Aᵀ` agrees with the quadratic form of `A`. -/
theorem dotProduct_transpose_mulVec [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    dotProduct x (Aᵀ.mulVec x) = dotProduct x (A.mulVec x) := by
  calc
    dotProduct x (Aᵀ.mulVec x) = dotProduct (x ᵥ* Aᵀ) x := dotProduct_mulVec x Aᵀ x
    _ = dotProduct (A.mulVec x) x := by rw [vecMul_transpose]
    _ = dotProduct x (A.mulVec x) := dotProduct_comm _ _

/-- The quadratic form of `symMatrix A` agrees with the quadratic form of `A`. -/
theorem dotProduct_symMatrix_mulVec [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    dotProduct x ((symMatrix A).mulVec x) = dotProduct x (A.mulVec x) := by
  have h1 : (symMatrix A).mulVec x = (1 / 2 : ℝ) • (A.mulVec x + Aᵀ.mulVec x) := by
    ext i
    simp only [mulVec, dotProduct, symMatrix_apply, Pi.smul_apply, Pi.add_apply,
      transpose_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, dotProduct_smul, dotProduct_add, dotProduct_transpose_mulVec]
  simp only [smul_eq_mul]
  ring

/-- Transposition preserves nonpositive off-diagonal entries. -/
theorem HasNonposOffDiag.transpose {A : Matrix ι ι ℝ} (hA : HasNonposOffDiag A) :
    HasNonposOffDiag Aᵀ :=
  fun i j hij ↦ hA j i hij.symm

/-- Symmetrization preserves nonpositive off-diagonal entries. -/
theorem HasNonposOffDiag.symMatrix {A : Matrix ι ι ℝ} (hA : HasNonposOffDiag A) :
    HasNonposOffDiag (symMatrix A) := by
  intro i j hij
  rw [symMatrix_apply]
  linarith [hA i j hij, hA j i hij.symm]

/-- Transposition preserves nonnegative row and column sums. -/
theorem IsRowColSumNonneg.transpose [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsRowColSumNonneg A) : IsRowColSumNonneg Aᵀ :=
  ⟨hA.2, hA.1⟩

/-- Symmetrization preserves nonnegative row and column sums. -/
theorem IsRowColSumNonneg.symMatrix [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsRowColSumNonneg A) : IsRowColSumNonneg (Papers.arxiv_2609_07671.symMatrix A) := by
  have hrow : ∀ i, 0 ≤ ∑ j, Papers.arxiv_2609_07671.symMatrix A i j := by
    intro i
    simp only [symMatrix_apply, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith [hA.1 i, hA.2 i]
  refine ⟨hrow, fun j ↦ ?_⟩
  simpa only [(symMatrix_isSymm A).apply] using hrow j

/-- Nonpositive off-diagonal entries and nonnegative row sums imply nonnegative diagonal entries. -/
theorem diag_nonneg_of_hasNonposOffDiag [Fintype ι] {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) (i : ι) : 0 ≤ A i i := by
  classical
  have hsplit : ∑ j, A i j = A i i + ∑ j ∈ Finset.univ.erase i, A i j := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, A i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ hOff i j (Finset.ne_of_mem_erase hj).symm
  linarith [hSum.1 i]

/-- Every principal submatrix of a matrix with nonpositive off-diagonal entries has nonpositive
off-diagonal entries. -/
theorem hasNonposOffDiag_submatrix_principal {κ : Type*} {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) {f : κ → ι} (hf : Function.Injective f) :
    HasNonposOffDiag (A.submatrix f f) :=
  fun _ _ hij ↦ hOff _ _ (fun h ↦ hij (hf h))

/-- Every principal submatrix of a matrix with nonpositive off-diagonal entries and nonnegative
row and column sums retains nonnegative row and column sums. -/
theorem isRowColSumNonneg_submatrix_principal {κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {f : κ → ι} (hf : Function.Injective f) :
    IsRowColSumNonneg (A.submatrix f f) := by
  classical
  have hrow : ∀ {B : Matrix ι ι ℝ}, HasNonposOffDiag B → (∀ i, 0 ≤ ∑ j, B i j) →
      ∀ i : κ, 0 ≤ ∑ j : κ, B (f i) (f j) := by
    intro B hBOff hBRow i
    let S : Finset ι := Finset.univ.image f
    have himg : ∑ j : κ, B (f i) (f j) = ∑ k ∈ S, B (f i) k := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hf h)]
    have hsplit : ∑ k : ι, B (f i) k = (∑ k ∈ S, B (f i) k) + ∑ k ∈ Sᶜ, B (f i) k := by
      rw [Finset.sum_add_sum_compl]
    have hcompl : ∑ k ∈ Sᶜ, B (f i) k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ hBOff (f i) k ?_
      intro hEq
      have hmem : k ∈ S := hEq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      exact (Finset.mem_compl.mp hk) hmem
    linarith [hBRow (f i)]
  exact ⟨hrow hOff hSum.1, hrow hOff.transpose hSum.2⟩

/-- Symmetric `2 × 2` block matrix `[[s, bᵀ], [b, D]]` on `Unit ⊕ m`. -/
def scalarTopLeftBlock {m : Type*} (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ) :
    Matrix (Unit ⊕ m) (Unit ⊕ m) ℝ :=
  fromBlocks (of fun _ _ ↦ s) (replicateRow Unit b) (replicateCol Unit b) D

theorem scalarTopLeftBlock_def {m : Type*} (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ) :
    scalarTopLeftBlock s b D =
      fromBlocks (of fun _ _ ↦ s) (replicateRow Unit b) (replicateCol Unit b) D := by rfl

@[simp]
theorem scalarTopLeftBlock_inl_inl {m : Type*} (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ) :
    scalarTopLeftBlock s b D (.inl ()) (.inl ()) = s := by rfl

@[simp]
theorem scalarTopLeftBlock_inl_inr {m : Type*} (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ) (j : m) :
    scalarTopLeftBlock s b D (.inl ()) (.inr j) = b j := by rfl

@[simp]
theorem scalarTopLeftBlock_inr_inl {m : Type*} (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ) (i : m) :
    scalarTopLeftBlock s b D (.inr i) (.inl ()) = b i := by rfl

@[simp]
theorem scalarTopLeftBlock_inr_inr {m : Type*} (s : ℝ) (b : m → ℝ) (D : Matrix m m ℝ)
    (i j : m) : scalarTopLeftBlock s b D (.inr i) (.inr j) = D i j := by rfl

/-- `scalarTopLeftBlock s b D` is symmetric if and only if `D` is symmetric. -/
@[simp]
theorem isSymm_scalarTopLeftBlock_iff {m : Type*} {s : ℝ} {b : m → ℝ} {D : Matrix m m ℝ} :
    (scalarTopLeftBlock s b D).IsSymm ↔ D.IsSymm := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h (.inr i)) (.inr j), fun h ↦ ?_⟩
  ext x y; rcases x with ⟨⟨⟩⟩ | i <;> rcases y with ⟨⟨⟩⟩ | j <;>
    first | rfl | exact congrFun (congrFun h i) j

end MatrixDefs

/-! ### 2. Smooth convex problem classes and fixed-step first-order methods -/

section ProblemClassesAndMethods

/-- A real-valued function `f` on a real Hilbert space `E` is `L`-smooth and convex if it is
convex on `univ` and has an `L`-Lipschitz continuous gradient. -/
def IsSmoothConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)

theorem isSmoothConvex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (f : E → ℝ) :
    IsSmoothConvex L f = (ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := by rfl

@[simp]
theorem isSmoothConvex_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {f : E → ℝ} :
    IsSmoothConvex L f ↔
      ConvexOn ℝ univ f ∧ 0 ≤ L ∧ Differentiable ℝ f ∧
        ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [IsSmoothConvex,
    PaperLib.Optimization.hasLipschitzGrad_gradient_iff]

/-- A real-valued function `f` on a real Hilbert space `E` is `1`-smooth and convex. -/
def IsOneSmoothConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) : Prop :=
  IsSmoothConvex 1 f

theorem isOneSmoothConvex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) : IsOneSmoothConvex f = IsSmoothConvex 1 f := by rfl

@[simp]
theorem isOneSmoothConvex_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} :
    IsOneSmoothConvex f ↔
      ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧ LipschitzWith 1 (gradient f) := by
  rw [IsOneSmoothConvex, isSmoothConvex_iff]
  refine ⟨fun ⟨hc, _, hd, hl⟩ ↦ ⟨hc, hd, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    fun ⟨hc, hd, hl⟩ ↦ ⟨hc, zero_le_one, hd, fun x y ↦ ?_⟩⟩
  · simpa only [dist_eq_norm, NNReal.coe_one] using hl x y
  · simpa only [dist_eq_norm, NNReal.coe_one] using hl.dist_le_mul x y

/-- Problem class `\mathtt{P}_{\mathtt{dist}}(d)` of `1`-smooth convex instances `(f, x₀)` on
`EuclideanSpace ℝ (Fin d)` attaining a global minimum at some `xStar` with
`(1 / 2) * ‖x₀ - xStar‖ ^ 2 ≤ 1`. -/
def probClassDist (d : ℕ) : Set ((EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d)) :=
  {p | IsOneSmoothConvex p.1 ∧
    ∃ xStar : EuclideanSpace ℝ (Fin d),
      IsMinOn p.1 univ xStar ∧ (1 / 2 : ℝ) * ‖p.2 - xStar‖ ^ 2 ≤ 1}

theorem probClassDist_def (d : ℕ) :
    probClassDist d = {p | IsOneSmoothConvex p.1 ∧ ∃ xStar : EuclideanSpace ℝ (Fin d),
      IsMinOn p.1 univ xStar ∧ (1 / 2 : ℝ) * ‖p.2 - xStar‖ ^ 2 ≤ 1} := by rfl

@[simp]
theorem mem_probClassDist_iff {d : ℕ}
    {p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d)} :
    p ∈ probClassDist d ↔ IsOneSmoothConvex p.1 ∧
      ∃ xStar : EuclideanSpace ℝ (Fin d),
        IsMinOn p.1 univ xStar ∧ (1 / 2 : ℝ) * ‖p.2 - xStar‖ ^ 2 ≤ 1 := by rfl

/-- Problem class `\mathtt{P}_{\mathtt{subopt}}(d)` of `1`-smooth convex instances `(f, x₀)` on
`EuclideanSpace ℝ (Fin d)` attaining a global minimum at some `xStar` with `f x₀ - f xStar ≤ 1`. -/
def probClassSubopt (d : ℕ) : Set ((EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d)) :=
  {p | IsOneSmoothConvex p.1 ∧
    ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn p.1 univ xStar ∧ p.1 p.2 - p.1 xStar ≤ 1}

theorem probClassSubopt_def (d : ℕ) :
    probClassSubopt d = {p | IsOneSmoothConvex p.1 ∧ ∃ xStar : EuclideanSpace ℝ (Fin d),
      IsMinOn p.1 univ xStar ∧ p.1 p.2 - p.1 xStar ≤ 1} := by rfl

@[simp]
theorem mem_probClassSubopt_iff {d : ℕ}
    {p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d)} :
    p ∈ probClassSubopt d ↔ IsOneSmoothConvex p.1 ∧
      ∃ xStar : EuclideanSpace ℝ (Fin d),
        IsMinOn p.1 univ xStar ∧ p.1 p.2 - p.1 xStar ≤ 1 := by rfl

/-- When `xStar` is a global minimizer of `f` on `univ`, `sInf (range f) = f xStar`. -/
theorem sInf_range_eq_of_isMinOn {α : Type*} {f : α → ℝ} {xStar : α} (h : IsMinOn f univ xStar) :
    sInf (range f) = f xStar := by
  refine le_antisymm (csInf_le ⟨f xStar, ?_⟩ ⟨xStar, rfl⟩)
    (le_csInf ⟨f xStar, xStar, rfl⟩ ?_)
  · rintro _ ⟨y, rfl⟩; exact h (mem_univ y)
  · rintro _ ⟨y, rfl⟩; exact h (mem_univ y)

/-- Set `\mathtt{A}_{\mathtt{fixed}}(N)` of `N`-step fixed-step first-order methods, identified
with unit lower triangular `(N + 1) × (N + 1)` real matrices `W`. -/
def fixedStepMethods (N : ℕ) : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  {W | W.IsUnitLowerTriangular}

theorem fixedStepMethods_def (N : ℕ) :
    fixedStepMethods N = {W | W.IsUnitLowerTriangular} := by rfl

@[simp]
theorem mem_fixedStepMethods_iff {N : ℕ} {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} :
    W ∈ fixedStepMethods N ↔ W.IsUnitLowerTriangular := by rfl

/-- `fixedStepMethods N` is nonempty (for example, the identity matrix `1` belongs to it). -/
theorem nonempty_fixedStepMethods (N : ℕ) : (fixedStepMethods N).Nonempty :=
  ⟨1, isUnitLowerTriangular_one⟩

/-- Iterate sequence `x_0, …, x_N` generated by fixed-step matrix `W` with smoothness scale `L`
on function `f` from initialization `x₀`:
`x_n = x₀ - L⁻¹ • ∑_{i < n} W_{n, i} • gradient f (x_i)`. -/
noncomputable def fixedStepIterScaled {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) : Fin (N + 1) → E
  | ⟨n, hn⟩ =>
    x₀ - L⁻¹ • ∑ i : Fin n,
      W ⟨n, hn⟩ ⟨i.1, i.2.trans hn⟩ •
        gradient f (fixedStepIterScaled L W f x₀ ⟨i.1, i.2.trans hn⟩)
termination_by n => n.1

/-- Unfolding equation `x_n = x₀ - L⁻¹ • ∑_{i < n} W_{n, i} • gradient f (x_i)` for
`fixedStepIterScaled`. -/
theorem fixedStepIterScaled_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) (n : Fin (N + 1)) :
    fixedStepIterScaled L W f x₀ n =
      x₀ - L⁻¹ • ∑ i ∈ Finset.Iio n, W n i • gradient f (fixedStepIterScaled L W f x₀ i) := by
  rcases n with ⟨n, hn⟩
  rw [fixedStepIterScaled]
  congr 2
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ (⟨i.1, i.2.trans hn⟩ : Fin (N + 1))) ?_ ?_ ?_ ?_
  · intro i _; simp [Fin.lt_def, i.2]
  · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
  · intro j hj
    exact ⟨⟨j.1, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

@[simp]
theorem fixedStepIterScaled_zero {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : ℝ)
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) :
    fixedStepIterScaled L W f x₀ 0 = x₀ := by
  rw [fixedStepIterScaled_eq]
  have hIio : (Finset.Iio (0 : Fin (N + 1))) = ∅ := by ext i; simp
  rw [hIio, Finset.sum_empty, smul_zero, sub_zero]

/-- Normalized (`L = 1`) iterate trajectory `x_n = x₀ - ∑_{i < n} W_{n, i} • gradient f (x_i)`. -/
noncomputable def fixedStepIter {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) : Fin (N + 1) → E :=
  fixedStepIterScaled 1 W f x₀

theorem fixedStepIter_def {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) :
    fixedStepIter W f x₀ = fixedStepIterScaled 1 W f x₀ := by rfl

/-- Unfolding equation `x_n = x₀ - ∑_{i < n} W_{n, i} • gradient f (x_i)` for `fixedStepIter`. -/
theorem fixedStepIter_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) (n : Fin (N + 1)) :
    fixedStepIter W f x₀ n =
      x₀ - ∑ i ∈ Finset.Iio n, W n i • gradient f (fixedStepIter W f x₀ i) := by
  rw [fixedStepIter_def, fixedStepIterScaled_eq, inv_one, one_smul]

@[simp]
theorem fixedStepIter_zero {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f : E → ℝ) (x₀ : E) :
    fixedStepIter W f x₀ 0 = x₀ :=
  fixedStepIterScaled_zero 1 W f x₀

/-- Unit-diagonal gradient descent step identity
`x_n - gradient f (x_n) = x₀ - ∑_{i ≤ n} W_{n, i} • gradient f (x_i)` for unit lower triangular
`W`. -/
theorem fixedStepIter_sub_grad {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (f : E → ℝ) (x₀ : E) (n : Fin (N + 1)) :
    fixedStepIter W f x₀ n - gradient f (fixedStepIter W f x₀ n) =
      x₀ - ∑ i ∈ Finset.Iic n, W n i • gradient f (fixedStepIter W f x₀ i) := by
  have hIic : Finset.Iic n = insert n (Finset.Iio n) := by
    ext i; simp [le_iff_eq_or_lt]
  rw [hIic, Finset.sum_insert Finset.notMem_Iio_self, hW.apply_diag n, one_smul,
    fixedStepIter_eq]
  abel

/-- Worst-case final function-value suboptimality `f(x_N) - f_⋆` of method `W` over
`probClassDist d`. -/
noncomputable def worstCaseDistToSubopt (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sSup ((fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
    p.1 (fixedStepIter W p.1 p.2 (Fin.last N)) - sInf (range p.1)) '' probClassDist d)

theorem worstCaseDistToSubopt_def (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseDistToSubopt d W =
      sSup ((fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        p.1 (fixedStepIter W p.1 p.2 (Fin.last N)) - sInf (range p.1)) '' probClassDist d) := by
  rfl

/-- Worst-case final half squared gradient norm `(1 / 2) * ‖∇f(x_N)‖ ^ 2` of method `W` over
`probClassSubopt d`. -/
noncomputable def worstCaseSuboptToGrad (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sSup ((fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
    (1 / 2 : ℝ) * ‖gradient p.1 (fixedStepIter W p.1 p.2 (Fin.last N))‖ ^ 2) '' probClassSubopt d)

theorem worstCaseSuboptToGrad_def (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseSuboptToGrad d W =
      sSup ((fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ‖gradient p.1 (fixedStepIter W p.1 p.2 (Fin.last N))‖ ^ 2) ''
          probClassSubopt d) := by
  rfl

/-- Worst-case final half squared gradient norm `(1 / 2) * ‖∇f(x_N)‖ ^ 2` of method `W` over
`probClassDist d`. -/
noncomputable def worstCaseDistToGrad (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sSup ((fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
    (1 / 2 : ℝ) * ‖gradient p.1 (fixedStepIter W p.1 p.2 (Fin.last N))‖ ^ 2) '' probClassDist d)

theorem worstCaseDistToGrad_def (d : ℕ) {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    worstCaseDistToGrad d W =
      sSup ((fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ‖gradient p.1 (fixedStepIter W p.1 p.2 (Fin.last N))‖ ^ 2) ''
          probClassDist d) := by
  rfl

/-- Minimax optimal distance-to-suboptimality design rate `r_{D → F}` (`eq:disttosubopt-design`). -/
noncomputable def minimaxDistToSubopt (N d : ℕ) : ℝ :=
  sInf (worstCaseDistToSubopt d '' fixedStepMethods N)

theorem minimaxDistToSubopt_def (N d : ℕ) :
    minimaxDistToSubopt N d = sInf (worstCaseDistToSubopt d '' fixedStepMethods N) := by rfl

/-- Minimax optimal suboptimality-to-gradient design rate `r_{F → G}` (`eq:subopttograd-design`). -/
noncomputable def minimaxSuboptToGrad (N d : ℕ) : ℝ :=
  sInf (worstCaseSuboptToGrad d '' fixedStepMethods N)

theorem minimaxSuboptToGrad_def (N d : ℕ) :
    minimaxSuboptToGrad N d = sInf (worstCaseSuboptToGrad d '' fixedStepMethods N) := by rfl

/-- Minimax optimal distance-to-gradient design rate `r_{D → G}` (`eq:disttograd-design`). -/
noncomputable def minimaxDistToGrad (N d : ℕ) : ℝ :=
  sInf (worstCaseDistToGrad d '' fixedStepMethods N)

theorem minimaxDistToGrad_def (N d : ℕ) :
    minimaxDistToGrad N d = sInf (worstCaseDistToGrad d '' fixedStepMethods N) := by rfl

end ProblemClassesAndMethods

/-! ### 3. Performance Estimation Problem (PEP) primal and dual formulations -/

section PEPFormulations

/-- Function-value coordinate `f_i - f_⋆` on the extended index set `Option (Fin (N + 1))`
(`none` represents `⋆` with value `0`, and `some i` has value `F i`). -/
def pepFunVal {N : ℕ} (F : Fin (N + 1) → ℝ) : Option (Fin (N + 1)) → ℝ
  | none => 0
  | some i => F i

@[simp] theorem pepFunVal_none {N : ℕ} (F : Fin (N + 1) → ℝ) : pepFunVal F none = 0 := by rfl
@[simp] theorem pepFunVal_some {N : ℕ} (F : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    pepFunVal F (some i) = F i := by rfl

/-- Coordinate vector of `g_idx` in the Gram basis `[x₀ - x_⋆, g₀, …, g_N]` indexed by
`Unit ⊕ Fin (N + 1)`. -/
def pepGradCoord {N : ℕ} : Option (Fin (N + 1)) → Unit ⊕ Fin (N + 1) → ℝ
  | none => 0
  | some i => stdBasis (.inr i)

@[simp] theorem pepGradCoord_none {N : ℕ} :
    (pepGradCoord none : Unit ⊕ Fin (N + 1) → ℝ) = 0 := by rfl

@[simp] theorem pepGradCoord_some {N : ℕ} (i : Fin (N + 1)) :
    pepGradCoord (some i) = stdBasis (.inr i) := by rfl

/-- Coordinate vector of `x_idx - x_⋆ = (x₀ - x_⋆) - ∑_{k < idx} W_{idx, k} g_k` in the Gram
basis `[x₀ - x_⋆, g₀, …, g_N]` indexed by `Unit ⊕ Fin (N + 1)`. -/
def pepIterCoord {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Option (Fin (N + 1)) → Unit ⊕ Fin (N + 1) → ℝ
  | none => 0
  | some i => fun
    | .inl () => 1
    | .inr k => if k < i then -W i k else 0

@[simp] theorem pepIterCoord_none {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    pepIterCoord W none = 0 := by rfl

@[simp] theorem pepIterCoord_some_inl {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (i : Fin (N + 1)) : pepIterCoord W (some i) (.inl ()) = 1 := by rfl

@[simp] theorem pepIterCoord_some_inr {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (i k : Fin (N + 1)) :
    pepIterCoord W (some i) (.inr k) = if k < i then -W i k else 0 := by rfl

/-- Affine smooth-convexity interpolation slack `\mathcal{Q}_{i, j}(F, G; W)` (`L = 1`) for
`i, j : Option (Fin (N + 1))`. -/
noncomputable def pepSlack {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ)
    (i j : Option (Fin (N + 1))) : ℝ :=
  pepFunVal F i - pepFunVal F j -
    dotProduct (pepGradCoord j) (G.mulVec (pepIterCoord W i - pepIterCoord W j)) -
    (1 / 2 : ℝ) * dotProduct (pepGradCoord i - pepGradCoord j)
      (G.mulVec (pepGradCoord i - pepGradCoord j))

theorem pepSlack_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ)
    (i j : Option (Fin (N + 1))) :
    pepSlack W F G i j =
      pepFunVal F i - pepFunVal F j -
        dotProduct (pepGradCoord j) (G.mulVec (pepIterCoord W i - pepIterCoord W j)) -
        (1 / 2 : ℝ) * dotProduct (pepGradCoord i - pepGradCoord j)
          (G.mulVec (pepGradCoord i - pepGradCoord j)) := by rfl

@[simp]
theorem pepSlack_self {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ)
    (i : Option (Fin (N + 1))) :
    pepSlack W F G i i = 0 := by
  simp [pepSlack_def]

/-- Initial squared-distance normalization `\mathcal{D}(G) = 1 - (1 / 2) * ‖x₀ - x_⋆‖ ^ 2`. -/
noncomputable def pepDistNorm {N : ℕ}
    (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * G (.inl ()) (.inl ())

@[simp]
theorem pepDistNorm_apply {N : ℕ}
    (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) :
    pepDistNorm G = 1 - (1 / 2 : ℝ) * G (.inl ()) (.inl ()) := by rfl

/-- Initial function-suboptimality normalization `\mathcal{F}(F) = 1 - (f₀ - f_⋆)`. -/
def pepSuboptNorm {N : ℕ} (F : Fin (N + 1) → ℝ) : ℝ :=
  1 - F 0

@[simp]
theorem pepSuboptNorm_apply {N : ℕ} (F : Fin (N + 1) → ℝ) :
    pepSuboptNorm F = 1 - F 0 := by rfl

/-- Feasibility of `(F, G)` in the primal distance-to-suboptimality PEP (`eq:PEP-SDP`). -/
def IsDistPrimalPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) : Prop :=
  (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) ∧
  0 ≤ pepDistNorm G ∧
  G.PosSemidef

theorem isDistPrimalPEPFeasible_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) :
    IsDistPrimalPEPFeasible W F G ↔
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) ∧
      0 ≤ pepDistNorm G ∧ G.PosSemidef := by rfl

/-- Primal optimal value of the distance-to-suboptimality PEP (`eq:PEP-SDP`). -/
noncomputable def distPrimalPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sSup ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
    p.1 (Fin.last N)) '' {p | IsDistPrimalPEPFeasible W p.1 p.2})

theorem distPrimalPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    distPrimalPEPVal W =
      sSup ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
        p.1 (Fin.last N)) '' {p | IsDistPrimalPEPFeasible W p.1 p.2}) := by rfl

/-- Feasibility of `(Λ, r)` in the compact dual distance-to-suboptimality PEP
(`eq:PEP-SDP-dual-clean`). -/
def IsDistDualPEPFeasible {N : ℕ} (W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ Λ i j) ∧
  (∀ i : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
  (∀ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ -stdBasis (Fin.last N) i) ∧
  (scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
    (-symMatrix (Λᵀ * W) -
      (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef

theorem isDistDualPEPFeasible_def {N : ℕ} (W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    IsDistDualPEPFeasible W Λ r ↔
      (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ Λ i j) ∧
      (∀ i : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (∀ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ -stdBasis (Fin.last N) i) ∧
      (scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef := by
  rfl

/-- Dual optimal value of the compact distance-to-suboptimality PEP (`eq:PEP-SDP-dual-clean`). -/
noncomputable def distDualPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Λ, IsDistDualPEPFeasible W Λ r}

theorem distDualPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    distDualPEPVal W = sInf {r : ℝ | ∃ Λ, IsDistDualPEPFeasible W Λ r} := by rfl

/-- Feasibility of `(F, G)` in the primal suboptimality-to-gradient PEP (`eq:ogmg-PEP-SDP`). -/
def IsGradPrimalPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) : Prop :=
  (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) ∧
  0 ≤ pepSuboptNorm F ∧
  G.PosSemidef

theorem isGradPrimalPEPFeasible_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) :
    IsGradPrimalPEPFeasible W F G ↔
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) ∧
      0 ≤ pepSuboptNorm F ∧ G.PosSemidef := by rfl

/-- Primal optimal value of the suboptimality-to-gradient PEP (`eq:ogmg-PEP-SDP`). -/
noncomputable def gradPrimalPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sSup ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
    (1 / 2 : ℝ) * p.2 (.inr (Fin.last N)) (.inr (Fin.last N))) ''
      {p | IsGradPrimalPEPFeasible W p.1 p.2})

theorem gradPrimalPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    gradPrimalPEPVal W =
      sSup ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
        (1 / 2 : ℝ) * p.2 (.inr (Fin.last N)) (.inr (Fin.last N))) ''
          {p | IsGradPrimalPEPFeasible W p.1 p.2}) := by rfl

/-- Feasibility of `(Λ, r)` in the compact dual suboptimality-to-gradient PEP
(`eq:ogmg-PEP-SDP-dual-clean`). -/
def IsGradDualPEPFeasible {N : ℕ} (W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ Λ i j) ∧
  (∀ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
  Λᵀ.mulVec (onesVec (Fin (N + 1))) = -r • stdBasis 0 ∧
  (-symMatrix (Λᵀ * W) - (r / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
    (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))).PosSemidef

theorem isGradDualPEPFeasible_def {N : ℕ} (W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    IsGradDualPEPFeasible W Λ r ↔
      (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ Λ i j) ∧
      (∀ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      Λᵀ.mulVec (onesVec (Fin (N + 1))) = -r • stdBasis 0 ∧
      (-symMatrix (Λᵀ * W) - (r / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))).PosSemidef := by
  rfl

/-- Dual optimal value of the compact suboptimality-to-gradient PEP
(`eq:ogmg-PEP-SDP-dual-clean`). -/
noncomputable def gradDualPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Λ, IsGradDualPEPFeasible W Λ r}

theorem gradDualPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    gradDualPEPVal W = sInf {r : ℝ | ∃ Λ, IsGradDualPEPFeasible W Λ r} := by rfl

/-- Feasibility of `(F, G)` in the primal distance-to-gradient PEP (`eq:lemni-PEP-SDP`). -/
def IsLemniPrimalPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) : Prop :=
  IsDistPrimalPEPFeasible W F G

theorem isLemniPrimalPEPFeasible_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) :
    IsLemniPrimalPEPFeasible W F G ↔
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) ∧
      0 ≤ pepDistNorm G ∧ G.PosSemidef := by rfl

/-- Primal optimal value of the distance-to-gradient PEP (`eq:lemni-PEP-SDP`). -/
noncomputable def lemniPrimalPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sSup ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
    (1 / 2 : ℝ) * p.2 (.inr (Fin.last N)) (.inr (Fin.last N))) ''
      {p | IsLemniPrimalPEPFeasible W p.1 p.2})

theorem lemniPrimalPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    lemniPrimalPEPVal W =
      sSup ((fun p : (Fin (N + 1) → ℝ) × Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ ↦
        (1 / 2 : ℝ) * p.2 (.inr (Fin.last N)) (.inr (Fin.last N))) ''
          {p | IsLemniPrimalPEPFeasible W p.1 p.2}) := by rfl

/-- Feasibility of `(Λ, r)` in the compact dual distance-to-gradient PEP
(`eq:lemni-PEP-SDP-dual-clean`). -/
def IsLemniDualPEPFeasible {N : ℕ} (W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ Λ i j) ∧
  (∀ i : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
  (∀ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
  (scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
    (-symMatrix (Λᵀ * W) -
      (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef

theorem isLemniDualPEPFeasible_def {N : ℕ} (W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (r : ℝ) :
    IsLemniDualPEPFeasible W Λ r ↔
      (∀ i j : Fin (N + 1), i ≠ j → 0 ≤ Λ i j) ∧
      (∀ i : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (∀ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (scalarTopLeftBlock (r / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosSemidef := by
  rfl

/-- Dual optimal value of the compact distance-to-gradient PEP (`eq:lemni-PEP-SDP-dual-clean`). -/
noncomputable def lemniDualPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Λ, IsLemniDualPEPFeasible W Λ r}

theorem lemniDualPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    lemniDualPEPVal W = sInf {r : ℝ | ∃ Λ, IsLemniDualPEPFeasible W Λ r} := by rfl

end PEPFormulations

end Papers.arxiv_2609_07671
