module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Yang, "Maximal rank of $4\times
   4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$", arXiv:2609.05648 (v1),
   https://arxiv.org/abs/2609.05648v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Tensor Rank, Mode Products, Conciseness, and Isomorphism

Foundational definitions and algebraic properties of `D`-dimensional and `3`-dimensional tensors
over a commutative semiring, ring, or field, corresponding to Section 1.1 and Section 2 of Jason
Yang, "Maximal rank of $4\times 4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$"
(`arXiv:2609.05648v1`).

## Main declarations

* `Papers.arxiv_2609_05648.Tensor`, `Papers.arxiv_2609_05648.outerVec`,
  `Papers.arxiv_2609_05648.cpd`, `Papers.arxiv_2609_05648.tensorRank`,
  `Papers.arxiv_2609_05648.tensorOuter`, `Papers.arxiv_2609_05648.modeMatrixProd`,
  `Papers.arxiv_2609_05648.modeVecContract`, `Papers.arxiv_2609_05648.axisRank`,
  `Papers.arxiv_2609_05648.IsConcise`, `Papers.arxiv_2609_05648.Isomorphic`: `D`-dimensional
  tensors, rank, mode products, conciseness, and isomorphism.
* `Papers.arxiv_2609_05648.Tensor3`, `Papers.arxiv_2609_05648.outer3`,
  `Papers.arxiv_2609_05648.cpd3`, `Papers.arxiv_2609_05648.rank3`,
  `Papers.arxiv_2609_05648.tensor3Equiv`, `Papers.arxiv_2609_05648.mulMode0`,
  `Papers.arxiv_2609_05648.mulMode1`, `Papers.arxiv_2609_05648.mulMode2`,
  `Papers.arxiv_2609_05648.contractMode0`, `Papers.arxiv_2609_05648.contractMode1`,
  `Papers.arxiv_2609_05648.contractMode2`: 3D tensor carrier, rank, and mode operations.
* `Papers.arxiv_2609_05648.axisRank0`, `Papers.arxiv_2609_05648.axisRank1`,
  `Papers.arxiv_2609_05648.axisRank2`, `Papers.arxiv_2609_05648.IsConcise3`,
  `Papers.arxiv_2609_05648.prefix3`, `Papers.arxiv_2609_05648.cat0`,
  `Papers.arxiv_2609_05648.Isomorphic3`, `Papers.arxiv_2609_05648.Isomorphic2`: 3D axis ranks,
  conciseness, prefix slicing, slice concatenation, and 3D/2D isomorphism.

## Source correspondence

* Section 1.1 (lines 76–114): `Tensor`, `outerVec`, `cpd`, `HasRankAtMost`, `tensorRank`,
  `tensorOuter`, `modeMatrixProd`, `modeVecContract`, `axisSlice`, `axisRank`, `IsAxisConcise`,
  `IsConcise`, `Tensor3`, `outer3`, `cpd3`, `rank3`, `mulMode0`, `mulMode1`, `mulMode2`,
  `contractMode0`, `contractMode1`, `contractMode2`, `prefix3`.
* Section 2 (lines 116–167): `Isomorphic`, `Isomorphic3`, `Isomorphic2`, `cat0`,
  `tensorRank_eq_of_isomorphic`, `rank3_eq_of_isomorphic3`.
-/
@[expose] public section
namespace Papers.arxiv_2609_05648

open Matrix BigOperators

/-! ### General `D`-dimensional tensors -/
/-- A `D`-dimensional tensor (multidimensional array) of shape `n : Fin D → ℕ` over `F`. -/
abbrev Tensor (D : ℕ) (n : Fin D → ℕ) (F : Type*) : Type _ := ((d : Fin D) → Fin (n d)) → F
section TensorD
variable {D E : ℕ} {F : Type*}
/-- The outer product of a tuple of vectors `a : (d : Fin D) → Fin (n d) → F`. -/
def outerVec {n : Fin D → ℕ} [CommSemiring F] (a : (d : Fin D) → Fin (n d) → F) : Tensor D n F :=
    fun i ↦ ∏ d, a d (i d)
/-- Definitional expansion of `outerVec`. -/
theorem outerVec_def {n : Fin D → ℕ} [CommSemiring F] (a : (d : Fin D) → Fin (n d) → F) : outerVec a
    = fun i ↦ ∏ d, a d (i d) := rfl
/-- Evaluation of `outerVec` at a multi-index `i`. -/
@[simp] theorem outerVec_apply {n : Fin D → ℕ} [CommSemiring F] (a : (d : Fin D) → Fin (n d) → F)
    (i) : outerVec a i = ∏ d, a d (i d) := rfl
/-- Canonical polyadic decomposition `[[A_0, ..., A_{D-1}]]` from factor matrices `A`. -/
def cpd {n : Fin D → ℕ} [CommSemiring F] {R : ℕ} (A : (d : Fin D) → Matrix (Fin (n d)) (Fin R) F) :
    Tensor D n F := fun i ↦ ∑ r, ∏ d, A d (i d) r
/-- Definitional expansion of `cpd`. -/
theorem cpd_def {n : Fin D → ℕ} [CommSemiring F] {R : ℕ} (A : (d : Fin D) → Matrix (Fin (n d)) (Fin
    R) F) : cpd A = fun i ↦ ∑ r, ∏ d, A d (i d) r := rfl
/-- Evaluation of `cpd` at a multi-index `i`. -/
@[simp] theorem cpd_apply {n : Fin D → ℕ} [CommSemiring F] {R : ℕ} (A : (d : Fin D) → Matrix (Fin (n
    d)) (Fin R) F) (i) : cpd A i = ∑ r, ∏ d, A d (i d) r := rfl
/-- A factor-matrix decomposition equals the sum of the outer products of its columns. -/
theorem cpd_eq_sum_outerVec {n : Fin D → ℕ} [CommSemiring F] {R : ℕ} (A : (d : Fin D) → Matrix (Fin
    (n d)) (Fin R) F) : cpd A = ∑ r, outerVec (fun d i ↦ A d i r) := by
    ext i; simp [cpd, outerVec, Finset.sum_apply]
/-- A tensor `T` has rank at most `R` if it admits a width-`R` factor-matrix decomposition. -/
def HasRankAtMost {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) (R : ℕ) : Prop := ∃ A : (d :
    Fin D) → Matrix (Fin (n d)) (Fin R) F, T = cpd A
/-- Definitional expansion of `HasRankAtMost`. -/
theorem hasRankAtMost_def {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) (R : ℕ) :
    HasRankAtMost T R ↔ ∃ A : (d : Fin D) → Matrix (Fin (n d)) (Fin R) F, T = cpd A := Iff.rfl
/-- Equivalence between width-`R` factor-matrix decompositions and sums of `R` outer products. -/
theorem hasRankAtMost_iff_exists_sum_outerVec {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) (R
    : ℕ) : HasRankAtMost T R ↔ ∃ a : Fin R → (d : Fin D) → Fin (n d) → F, T = ∑ r, outerVec (a r) :=
    by
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨fun r d i ↦ A d i r, hA.trans (cpd_eq_sum_outerVec A)⟩, ?_⟩
  rintro ⟨a, rfl⟩; exact ⟨fun d ↦ Matrix.of fun i r ↦ a r d i,
    (cpd_eq_sum_outerVec (fun d ↦ Matrix.of fun i r ↦ a r d i)).symm⟩
/-- The zero tensor has rank at most `0`. -/
theorem HasRankAtMost.zero {n : Fin D → ℕ} [CommSemiring F] : HasRankAtMost (0 : Tensor D n F) 0 :=
    ⟨fun _ _ r ↦ Fin.elim0 r, by ext i; simp [cpd]⟩
/-- A single vector outer product has rank at most `1`. -/
theorem HasRankAtMost.outerVec {n : Fin D → ℕ} [CommSemiring F] (a : (d : Fin D) → Fin (n d) → F) :
    HasRankAtMost (outerVec a) 1 := (hasRankAtMost_iff_exists_sum_outerVec _ _).mpr ⟨fun _ ↦ a, by
    ext i; simp⟩
/-- Rank bounds add under tensor addition. -/
theorem HasRankAtMost.add {n : Fin D → ℕ} [CommSemiring F] {T₁ T₂ : Tensor D n F} {R₁ R₂ : ℕ} (h₁ :
    HasRankAtMost T₁ R₁) (h₂ : HasRankAtMost T₂ R₂) : HasRankAtMost (T₁ + T₂) (R₁ + R₂) := by
  rw [hasRankAtMost_iff_exists_sum_outerVec] at h₁ h₂ ⊢
  rcases h₁ with ⟨a₁, rfl⟩; rcases h₂ with ⟨a₂, rfl⟩
  exact ⟨Fin.addCases a₁ a₂, by rw [Fin.sum_univ_add]; simp⟩
/-- Monotonicity of `HasRankAtMost` in the rank bound `R` when `D > 0`. -/
theorem HasRankAtMost.mono [NeZero D] {n : Fin D → ℕ} [CommSemiring F] {T : Tensor D n F} {R R' : ℕ}
    (h : HasRankAtMost T R) (hle : R ≤ R') : HasRankAtMost T R' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hzero : HasRankAtMost (0 : Tensor D n F) k := by
    rw [hasRankAtMost_iff_exists_sum_outerVec]; refine ⟨fun _ _ _ ↦ 0, ?_⟩
    ext i; simp only [Pi.zero_apply, Finset.sum_apply, outerVec_apply]
    exact (Finset.sum_eq_zero fun _ _ ↦ Finset.prod_eq_zero (Finset.mem_univ (0 : Fin D)) rfl).symm
  simpa using h.add hzero
/-- Every `D`-dimensional tensor (`D > 0`) has finite rank at most $\prod_d n_d$. -/
theorem exists_hasRankAtMost [NeZero D] {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) : ∃ R,
    HasRankAtMost T R := by
  classical
  let Idx := (d : Fin D) → Fin (n d)
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨Fintype.card Idx, (hasRankAtMost_iff_exists_sum_outerVec _ _).mpr ?_⟩
  refine ⟨fun r d k ↦ if k = e r d then (if d = 0 then T (e r) else 1) else 0, ?_⟩
  ext i; rw [Finset.sum_apply]
  have hterm : ∀ r : Fin (Fintype.card Idx),
      outerVec (fun d k ↦ if k = e r d then (if d = 0 then T (e r) else 1) else 0) i =
        if i = e r then T (e r) else 0 := by
    intro r; by_cases h : i = e r
    · subst h; simp [outerVec]
    · simp only [h, ↓reduceIte, outerVec_apply]; obtain ⟨d, hd⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd])
  simp_rw [hterm]; rw [e.sum_comp (fun j : Idx ↦ if i = j then T j else 0)]; simp
/-- The rank $\mathrm{rk}(T)$ of a `D`-dimensional tensor `T`. -/
noncomputable def tensorRank {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) : ℕ := sInf {R |
    HasRankAtMost T R}
/-- Definitional expansion of `tensorRank`. -/
theorem tensorRank_def {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) : tensorRank T = sInf {R
    | HasRankAtMost T R} := rfl
/-- Any tensor `T` (`D > 0`) admits a decomposition of width `tensorRank T`. -/
theorem hasRankAtMost_tensorRank [NeZero D] {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) :
    HasRankAtMost T (tensorRank T) := Nat.sInf_mem (s := {R | HasRankAtMost T R})
    (exists_hasRankAtMost T)
/-- For `D > 0`, the rank of `T` is at most `R` if and only if `HasRankAtMost T R`. -/
theorem tensorRank_le_iff [NeZero D] {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) (R : ℕ) :
    tensorRank T ≤ R ↔ HasRankAtMost T R := ⟨fun h ↦ (hasRankAtMost_tensorRank T).mono h, fun h ↦
    Nat.sInf_le h⟩
/-- The rank of the zero tensor is `0`. -/
@[simp] theorem tensorRank_zero {n : Fin D → ℕ} [CommSemiring F] : tensorRank (0 : Tensor D n F) = 0
    := Nat.eq_zero_of_le_zero (Nat.sInf_le HasRankAtMost.zero)
/-- A tensor has rank `0` if and only if it is the zero tensor (`D > 0`). -/
theorem tensorRank_eq_zero_iff [NeZero D] {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) :
    tensorRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tensorRank_le_iff]
  exact ⟨by rintro ⟨A, rfl⟩; ext i; simp [cpd], by rintro rfl; exact HasRankAtMost.zero⟩
/-- Any vector outer product has tensor rank at most `1`. -/
theorem tensorRank_outerVec_le_one {n : Fin D → ℕ} [CommSemiring F] (a : (d : Fin D) → Fin (n d) →
    F) : tensorRank (outerVec a) ≤ 1 := Nat.sInf_le (HasRankAtMost.outerVec a)
/-- Tensor rank is subadditive under tensor addition (`D > 0`). -/
theorem tensorRank_add_le [NeZero D] {n : Fin D → ℕ} [CommSemiring F] (T₁ T₂ : Tensor D n F) :
    tensorRank (T₁ + T₂) ≤ tensorRank T₁ + tensorRank T₂ := (tensorRank_le_iff _ _).mpr
    ((hasRankAtMost_tensorRank T₁).add (hasRankAtMost_tensorRank T₂))
/-! ### Tensor outer product, mode matrix product, and mode vector contraction -/
/-- The outer product `A × B` of a `D`-dimensional tensor `A` and an `E`-dimensional tensor `B`. -/
def tensorOuter {n : Fin D → ℕ} {m : Fin E → ℕ} [CommSemiring F] (A : Tensor D n F) (B : Tensor E m
    F) : Tensor (D + E) (Fin.append n m) F :=
  fun i ↦ A (fun d ↦ Fin.cast (Fin.append_left n m d) (i (Fin.castAdd E d))) *
    B (fun e ↦ Fin.cast (Fin.append_right n m e) (i (Fin.natAdd D e)))
/-- Definitional expansion of `tensorOuter`. -/
theorem tensorOuter_def {n : Fin D → ℕ} {m : Fin E → ℕ} [CommSemiring F] (A : Tensor D n F) (B :
    Tensor E m F) : tensorOuter A B = fun i ↦ A (fun d ↦ Fin.cast (Fin.append_left n m d) (i
    (Fin.castAdd E d))) * B (fun e ↦ Fin.cast (Fin.append_right n m e) (i (Fin.natAdd D e))) := rfl
/-- Evaluation of `tensorOuter` at a multi-index `i`. -/
@[simp] theorem tensorOuter_apply {n : Fin D → ℕ} {m : Fin E → ℕ} [CommSemiring F] (A : Tensor D n
    F) (B : Tensor E m F) (i) : tensorOuter A B i = A (fun d ↦ Fin.cast (Fin.append_left n m d) (i
    (Fin.castAdd E d))) * B (fun e ↦ Fin.cast (Fin.append_right n m e) (i (Fin.natAdd D e))) := rfl
/-- Replace the `d`-th coordinate of `i : (x : Fin D) → Fin (Function.update n d n' x)`. -/
def replaceIdx {n : Fin D → ℕ} (d : Fin D) {n' : ℕ} (i : (x : Fin D) → Fin (Function.update n d n'
    x)) (j : Fin (n d)) : (x : Fin D) → Fin (n x) :=
  fun x ↦ if h : x = d then Fin.cast (congrArg n h.symm) j
    else Fin.cast (Function.update_of_ne h n' n) (i x)
/-- Evaluating `replaceIdx d i j` at axis `d` returns `j`. -/
@[simp] theorem replaceIdx_self {n : Fin D → ℕ} (d : Fin D) {n' : ℕ} (i : (x : Fin D) → Fin
    (Function.update n d n' x)) (j : Fin (n d)) : replaceIdx d i j d = j := by simp [replaceIdx]
/-- Evaluating `replaceIdx d i j` at `x ≠ d` returns the cast of `i x`. -/
theorem replaceIdx_of_ne {n : Fin D → ℕ} (d : Fin D) {n' : ℕ} (i) (j) {x : Fin D} (h : x ≠ d) :
    replaceIdx d i j x = Fin.cast (Function.update_of_ne h n' n) (i x) := by simp [replaceIdx, h]
/-- Matrix product `M ×_d T` of a matrix `M` with a `D`-dimensional tensor `T` along axis `d`. -/
def modeMatrixProd {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' : ℕ} (M : Matrix (Fin n') (Fin
    (n d)) F) (T : Tensor D n F) : Tensor D (Function.update n d n') F :=
  fun i ↦ ∑ j,
    M (Fin.cast (Function.update_self d n' n) (i d)) j * T (replaceIdx d i j)
/-- Definitional expansion of `modeMatrixProd`. -/
theorem modeMatrixProd_def {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' : ℕ} (M : Matrix (Fin
    n') (Fin (n d)) F) (T : Tensor D n F) : modeMatrixProd d M T = fun i ↦ ∑ j, M (Fin.cast
    (Function.update_self d n' n) (i d)) j * T (replaceIdx d i j) := rfl
/-- Evaluation of `modeMatrixProd` at a multi-index `i`. -/
@[simp] theorem modeMatrixProd_apply {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' : ℕ} (M :
    Matrix (Fin n') (Fin (n d)) F) (T : Tensor D n F) (i) : modeMatrixProd d M T i = ∑ j, M
    (Fin.cast (Function.update_self d n' n) (i d)) j * T (replaceIdx d i j) := rfl
/-- Mode matrix product preserves the zero tensor. -/
@[simp] theorem modeMatrixProd_zero {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' : ℕ} (M :
    Matrix (Fin n') (Fin (n d)) F) : modeMatrixProd d M (0 : Tensor D n F) = 0 := by
    ext i; simp
/-- Mode matrix product distributes over tensor addition. -/
theorem modeMatrixProd_add {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' : ℕ} (M : Matrix (Fin
    n') (Fin (n d)) F) (T₁ T₂ : Tensor D n F) : modeMatrixProd d M (T₁ + T₂) = modeMatrixProd d M T₁
    + modeMatrixProd d M T₂ := by ext i; simp [mul_add, Finset.sum_add_distrib]
/-- Mode matrix product commutes with scalar multiplication. -/
theorem modeMatrixProd_smul {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' : ℕ} (M : Matrix (Fin
    n') (Fin (n d)) F) (c : F) (T : Tensor D n F) : modeMatrixProd d M (c • T) = c • modeMatrixProd
    d M T := by ext i; simp [Finset.mul_sum, mul_left_comm]
/-- Composition of two mode matrix products along the same axis `d`. -/
theorem modeMatrixProd_modeMatrixProd_apply {n : Fin D → ℕ} [CommSemiring F] (d : Fin D) {n' n'' :
    ℕ} (M₁ : Matrix (Fin n'') (Fin n') F) (M₂ : Matrix (Fin n') (Fin (n d)) F) (T : Tensor D n F) (i
    : (x : Fin D) → Fin (Function.update n d n'' x)) : modeMatrixProd d (M₁.submatrix id (Fin.cast
    (Function.update_self d n' n))) (modeMatrixProd d M₂ T) (fun x ↦ Fin.cast (by simp) (i x)) =
    modeMatrixProd d (M₁ * M₂) T i := by
  let i' : (x : Fin D) → Fin (Function.update (Function.update n d n') d n'' x) :=
    fun x ↦ Fin.cast (by simp) (i x)
  change modeMatrixProd d (M₁.submatrix id (Fin.cast (Function.update_self d n' n)))
    (modeMatrixProd d M₂ T) i' = modeMatrixProd d (M₁ * M₂) T i
  simp only [modeMatrixProd_apply, submatrix_apply, id_eq, Matrix.mul_apply]
  have hrep : ∀ (k : Fin (Function.update n d n' d)) (j : Fin (n d)),
      replaceIdx d (replaceIdx d i' k) j = replaceIdx d i j := by
    intro k j; ext x; by_cases hx : x = d
    · subst hx; simp
    · simp [replaceIdx_of_ne _ _ _ hx, i']
  simp_rw [hrep, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let e : Fin (Function.update n d n' d) ≃ Fin n' :=
    (Fin.castOrderIso (Function.update_self d n' n)).toEquiv
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have hi : Fin.cast (Function.update_self d n'' (Function.update n d n')) (i' d) =
      Fin.cast (Function.update_self d n'' n) (i d) := by ext; simp [i']
  have hk : Fin.cast (Function.update_self d n' n) (replaceIdx d i' k d) = e k := by ext; simp [e]
  rw [hi, hk]; rfl
/-- Commutativity of mode matrix products along distinct axes `d₁ ≠ d₂`. -/
theorem modeMatrixProd_comm_apply {n : Fin D → ℕ} [CommSemiring F] {d₁ d₂ : Fin D} (hne : d₁ ≠ d₂)
    {n₁' n₂' : ℕ} (M₁ : Matrix (Fin n₁') (Fin (n d₁)) F) (M₂ : Matrix (Fin n₂') (Fin (n d₂)) F) (T :
    Tensor D n F) (i : (x : Fin D) → Fin (Function.update (Function.update n d₂ n₂') d₁ n₁' x)) :
    modeMatrixProd d₁ (M₁.submatrix id (Fin.cast (Function.update_of_ne hne n₂' n))) (modeMatrixProd
    d₂ M₂ T) i = modeMatrixProd d₂ (M₂.submatrix id (Fin.cast (Function.update_of_ne hne.symm n₁'
    n))) (modeMatrixProd d₁ M₁ T) (fun x ↦ Fin.cast (congrFun (Function.update_comm hne n₁' n₂'
    n).symm x) (i x)) := by
  let i' : (x : Fin D) → Fin (Function.update (Function.update n d₁ n₁') d₂ n₂' x) :=
    fun x ↦ Fin.cast (congrFun (Function.update_comm hne n₁' n₂' n).symm x) (i x)
  change modeMatrixProd d₁ (M₁.submatrix id (Fin.cast (Function.update_of_ne hne n₂' n)))
      (modeMatrixProd d₂ M₂ T) i =
    modeMatrixProd d₂ (M₂.submatrix id (Fin.cast (Function.update_of_ne hne.symm n₁' n)))
      (modeMatrixProd d₁ M₁ T) i'
  simp only [modeMatrixProd_apply, submatrix_apply, id_eq, Finset.mul_sum]
  let e₁ : Fin (Function.update n d₂ n₂' d₁) ≃ Fin (n d₁) :=
    (Fin.castOrderIso (Function.update_of_ne hne n₂' n)).toEquiv
  let e₂ : Fin (Function.update n d₁ n₁' d₂) ≃ Fin (n d₂) :=
    (Fin.castOrderIso (Function.update_of_ne hne.symm n₁' n)).toEquiv
  rw [Finset.sum_comm]
  refine (Fintype.sum_equiv e₂ _ _ fun j₂ ↦ ?_).symm
  refine Fintype.sum_equiv e₁.symm _ _ fun j₁ ↦ ?_
  have hrep : replaceIdx d₂ (replaceIdx d₁ i (e₁.symm j₁)) (e₂ j₂) =
      replaceIdx d₁ (replaceIdx d₂ i' j₂) j₁ := by
    ext x; by_cases hx₁ : x = d₁
    · subst hx₁; simp [replaceIdx, hne, e₁]
    · by_cases hx₂ : x = d₂
      · subst hx₂; simp [replaceIdx, hne.symm, e₂]
      · simp [replaceIdx, hx₁, hx₂, i']
  have hi₂ : Fin.cast (Function.update_self d₂ n₂' n) (replaceIdx d₁ i (e₁.symm j₁) d₂) =
      Fin.cast (Function.update_self d₂ n₂' (Function.update n d₁ n₁')) (i' d₂) := by
    ext; simp [replaceIdx_of_ne _ _ _ hne.symm, i']
  have hi₁ : Fin.cast (Function.update_self d₁ n₁' (Function.update n d₂ n₂')) (i d₁) =
      Fin.cast (Function.update_self d₁ n₁' n) (replaceIdx d₂ i' j₂ d₁) := by
    ext; simp [replaceIdx_of_ne _ _ _ hne, i']
  have he₁ : Fin.cast (Function.update_of_ne hne n₂' n) (e₁.symm j₁) = j₁ := by ext; simp [e₁]
  have he₂ : Fin.cast (Function.update_of_ne hne.symm n₁' n) j₂ = e₂ j₂ := rfl
  rw [hrep, hi₂, hi₁, he₁, he₂]; ring
/-- Contraction of a `(D + 1)`-dimensional tensor `T` with a row vector `v` along axis `d`. -/
def modeVecContract {n : Fin (D + 1) → ℕ} [CommSemiring F] (d : Fin (D + 1)) (v : Fin (n d) → F) (T
    : Tensor (D + 1) n F) : Tensor D (d.removeNth n) F := fun i ↦ ∑ j, v j * T (d.insertNth j i)
/-- Alias for `modeVecContract`. -/
abbrev modeVecProd {n : Fin (D + 1) → ℕ} [CommSemiring F] (d : Fin (D + 1)) (v : Fin (n d) → F) (T :
    Tensor (D + 1) n F) : Tensor D (d.removeNth n) F := modeVecContract d v T
/-- Definitional expansion of `modeVecContract`. -/
theorem modeVecContract_def {n : Fin (D + 1) → ℕ} [CommSemiring F] (d : Fin (D + 1)) (v : Fin (n d)
    → F) (T : Tensor (D + 1) n F) : modeVecContract d v T = fun i ↦ ∑ j, v j * T (d.insertNth j i)
    := rfl
/-- Evaluation of `modeVecContract` at a multi-index `i`. -/
@[simp] theorem modeVecContract_apply {n : Fin (D + 1) → ℕ} [CommSemiring F] (d : Fin (D + 1)) (v :
    Fin (n d) → F) (T : Tensor (D + 1) n F) (i) : modeVecContract d v T i = ∑ j, v j * T
    (d.insertNth j i) := rfl
/-! ### Axis-$d$ slices, spans, ranks, and conciseness -/
/-- The `j`-th slice of a `D`-dimensional tensor `T` along axis `d`. -/
def axisSlice {n : Fin D → ℕ} (d : Fin D) (T : Tensor D n F) (j : Fin (n d)) : ((d' : {x : Fin D //
    x ≠ d}) → Fin (n d'.1)) → F := fun i ↦ T (fun x ↦ if h : x = d then Fin.cast (congrArg n h.symm)
    j else i ⟨x, h⟩)
/-- Definitional expansion of `axisSlice`. -/
theorem axisSlice_def {n : Fin D → ℕ} (d : Fin D) (T : Tensor D n F) (j) : axisSlice d T j = fun i ↦
    T (fun x ↦ if h : x = d then Fin.cast (congrArg n h.symm) j else i ⟨x, h⟩) := rfl
/-- Evaluation of `axisSlice` at a complementary multi-index `i`. -/
@[simp] theorem axisSlice_apply {n : Fin D → ℕ} (d : Fin D) (T : Tensor D n F) (j) (i) : axisSlice d
    T j i = T (fun x ↦ if h : x = d then Fin.cast (congrArg n h.symm) j else i ⟨x, h⟩) := rfl
/-- The linear span of the axis-`d` slices of `T`. -/
def axisSpan {n : Fin D → ℕ} [Semiring F] (d : Fin D) (T : Tensor D n F) : Submodule F (((d' : {x :
    Fin D // x ≠ d}) → Fin (n d'.1)) → F) := Submodule.span F (Set.range (axisSlice d T))
/-- The axis-`d` rank of `T`, defined as the dimension of the linear span of its axis-`d` slices. -/
noncomputable def axisRank {n : Fin D → ℕ} [DivisionRing F] (d : Fin D) (T : Tensor D n F) :=
    Module.finrank F (axisSpan d T)
/-- A tensor `T` is axis-`d` concise if its axis-`d` rank equals the axis length `n d`. -/
def IsAxisConcise {n : Fin D → ℕ} [DivisionRing F] (d : Fin D) (T : Tensor D n F) : Prop := axisRank
    d T = n d
/-- A tensor `T` is concise if it is axis-`d` concise for all axes `d : Fin D`. -/
def IsConcise {n : Fin D → ℕ} [DivisionRing F] (T : Tensor D n F) : Prop := ∀ d : Fin D,
    IsAxisConcise d T
private theorem finrank_span_range_le {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {m : ℕ} (f : Fin m → V) : Module.finrank F (Submodule.span F (Set.range f)) ≤ m := by
  rw [← Fintype.range_linearCombination F f]
  exact (LinearMap.finrank_range_le (Fintype.linearCombination F f)).trans_eq
    (Module.finrank_fin_fun F)
private theorem finrank_span_range_eq_iff_linearIndependent {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] {m : ℕ} (f : Fin m → V) : Module.finrank F (Submodule.span F
    (Set.range f)) = m ↔ LinearIndependent F f := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, eq_comm]; rfl
private theorem finrank_span_le_of_sum_smul {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module
    F V] {a R : ℕ} (s : Fin a → V) (c : Fin a → Fin R → F) (w : Fin R → V) (h : ∀ i, s i = ∑ r : Fin
    R, c i r • w r) : Module.finrank F (Submodule.span F (Set.range s)) ≤ Module.finrank F
    (Submodule.span F (Set.range w)) := by
  have hspan : Submodule.span F (Set.range s) ≤ Submodule.span F (Set.range w) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [h i]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have : Module.Finite F (Submodule.span F (Set.range w)) :=
    Module.Finite.span_of_finite F (Set.finite_range w)
  exact Submodule.finrank_mono hspan
/-- The axis-`d` rank of `T` is at most the axis dimension `n d`. -/
theorem axisRank_le_dim {n : Fin D → ℕ} [DivisionRing F] (d : Fin D) (T : Tensor D n F) : axisRank d
    T ≤ n d := finrank_span_range_le (axisSlice d T)
/-- A tensor `T` is axis-`d` concise if and only if its axis-`d` slices are linearly independent. -/
theorem isAxisConcise_iff_linearIndependent_axisSlice {n : Fin D → ℕ} [DivisionRing F] (d : Fin D)
    (T : Tensor D n F) : IsAxisConcise d T ↔ LinearIndependent F (axisSlice d T) :=
    finrank_span_range_eq_iff_linearIndependent (axisSlice d T)
/-- Over a field, the axis-`d` rank of a tensor is bounded above by its tensor rank. -/
theorem axisRank_le_tensorRank {n : Fin D → ℕ} [Field F] (d : Fin D) (T : Tensor D n F) : axisRank d
    T ≤ tensorRank T := by
  have : NeZero D := ⟨d.pos.ne'⟩
  obtain ⟨a, ha⟩ := (hasRankAtMost_iff_exists_sum_outerVec T (tensorRank T)).mp
    (hasRankAtMost_tensorRank T)
  let w : Fin (tensorRank T) → ((d' : {x : Fin D // x ≠ d}) → Fin (n d'.1)) → F :=
    fun r i ↦ ∏ d' : {x : Fin D // x ≠ d}, a r d'.1 (i d')
  refine (finrank_span_le_of_sum_smul (axisSlice d T) (fun j r ↦ a r d j) w fun j ↦ ?_).trans
    (finrank_span_range_le w)
  ext i
  simp only [axisSlice_apply, ha, Finset.sum_apply, outerVec_apply, Pi.smul_apply, smul_eq_mul, w]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
  congr 1; · simp
  · symm
    refine Finset.prod_bij (fun (d' : {x : Fin D // x ≠ d}) _ ↦ d'.1)
      (fun d' _ ↦ Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun d' _ ↦ by simp [d'.2])
/-! ### General `D`-dimensional tensor isomorphism -/
/-- Simultaneous action of a tuple of square matrices `Q` along all `D` axes of a tensor `T`. -/
def modeTupleProd {n : Fin D → ℕ} [CommSemiring F] (Q : (d : Fin D) → Matrix (Fin (n d)) (Fin (n d))
    F) (T : Tensor D n F) : Tensor D n F := fun i ↦ ∑ j : (d : Fin D) → Fin (n d), (∏ d, Q d (i d)
    (j d)) * T j
/-- Two `D`-dimensional tensors `T, T'` are isomorphic (`T ~ T'`) under `∏_d GL(n_d, F)`. -/
def Isomorphic {n : Fin D → ℕ} [CommRing F] (T T' : Tensor D n F) : Prop :=
  ∃ Q : (d : Fin D) → GL (Fin (n d)) F,
    (fun i ↦ ∑ j : (d : Fin D) → Fin (n d), (∏ d, (Q d).1 (i d) (j d)) * T j) = T'
/-- Action of identity matrices leaves a `D`-dimensional tensor fixed. -/
@[simp] theorem modeTupleProd_one {n : Fin D → ℕ} [CommSemiring F] (T : Tensor D n F) :
    modeTupleProd (fun _ ↦ 1) T = T := by
  ext i; simp only [modeTupleProd]
  have hprod : ∀ j : (d : Fin D) → Fin (n d),
      (∏ d : Fin D, (1 : Matrix (Fin (n d)) (Fin (n d)) F) (i d) (j d)) =
        if i = j then 1 else 0 := by
    intro j; by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte]; obtain ⟨d, hd⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd])
  simp_rw [hprod]; simp
/-- Simultaneous action of matrix tuples composes via componentwise matrix multiplication. -/
theorem modeTupleProd_modeTupleProd {n : Fin D → ℕ} [CommSemiring F] (P Q : (d : Fin D) → Matrix
    (Fin (n d)) (Fin (n d)) F) (T : Tensor D n F) : modeTupleProd P (modeTupleProd Q T) =
    modeTupleProd (fun d ↦ P d * Q d) T := by
  ext i; simp only [modeTupleProd, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdist : (∏ d : Fin D, ∑ j, P d (i d) j * Q d j (k d)) =
      ∑ j : (d : Fin D) → Fin (n d), ∏ d : Fin D, (P d (i d) (j d) * Q d (j d) (k d)) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun d (j : Fin (n d)) ↦ P d (i d) j * Q d j (k d)))
  rw [hdist, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.prod_mul_distrib, mul_assoc]
/-- Simultaneous matrix action on `cpd A` multiplies each factor matrix on the left. -/
theorem modeTupleProd_cpd {n : Fin D → ℕ} [CommSemiring F] {R : ℕ} (Q : (d : Fin D) → Matrix (Fin (n
    d)) (Fin (n d)) F) (A : (d : Fin D) → Matrix (Fin (n d)) (Fin R) F) : modeTupleProd Q (cpd A) =
    cpd (fun d ↦ Q d * A d) := by
  ext i; simp only [modeTupleProd, cpd_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdist : (∏ d : Fin D, ∑ j, Q d (i d) j * A d j r) =
      ∑ j : (d : Fin D) → Fin (n d), ∏ d : Fin D, (Q d (i d) (j d) * A d (j d) r) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun d (j : Fin (n d)) ↦ Q d (i d) j * A d j r))
  rw [hdist]; exact Finset.sum_congr rfl fun j _ ↦ Finset.prod_mul_distrib.symm
/-- Tensor isomorphism is reflexive. -/
theorem Isomorphic.refl {n : Fin D → ℕ} [CommRing F] (T : Tensor D n F) : Isomorphic T T := ⟨fun _ ↦
    1, modeTupleProd_one T⟩
/-- Tensor isomorphism is symmetric. -/
theorem Isomorphic.symm {n : Fin D → ℕ} [CommRing F] {T T' : Tensor D n F} (h : Isomorphic T T') :
    Isomorphic T' T := by
  rcases h with ⟨Q, rfl⟩; refine ⟨fun d ↦ (Q d)⁻¹, ?_⟩
  change modeTupleProd (fun d ↦ ((Q d)⁻¹).1) (modeTupleProd (fun d ↦ (Q d).1) T) = T
  rw [modeTupleProd_modeTupleProd]
  have hinv : (fun d ↦ ((Q d)⁻¹).1 * (Q d).1) = fun _ ↦ 1 := funext fun d ↦ Units.inv_mul (Q d)
  rw [hinv, modeTupleProd_one]
/-- Tensor isomorphism is transitive. -/
theorem Isomorphic.trans {n : Fin D → ℕ} [CommRing F] {T₁ T₂ T₃ : Tensor D n F} (h₁₂ : Isomorphic T₁
    T₂) (h₂₃ : Isomorphic T₂ T₃) : Isomorphic T₁ T₃ := by
  rcases h₁₂ with ⟨Q₁, rfl⟩; rcases h₂₃ with ⟨Q₂, rfl⟩
  exact ⟨fun d ↦ Q₂ d * Q₁ d,
    (modeTupleProd_modeTupleProd (fun d ↦ (Q₂ d).1) (fun d ↦ (Q₁ d).1) T₁).symm⟩
/-- Isomorphic `D`-dimensional tensors have equal rank. -/
theorem tensorRank_eq_of_isomorphic {n : Fin D → ℕ} [CommRing F] {T T' : Tensor D n F} (h :
    Isomorphic T T') : tensorRank T = tensorRank T' := by
  have imp : ∀ {S S' : Tensor D n F}, Isomorphic S S' → ∀ R,
      HasRankAtMost S R → HasRankAtMost S' R := by
    rintro S S' ⟨Q, rfl⟩ R ⟨A, rfl⟩
    exact ⟨fun d ↦ (Q d).1 * A d, modeTupleProd_cpd (fun d ↦ (Q d).1) A⟩
  have hiff : ∀ R, HasRankAtMost T R ↔ HasRankAtMost T' R := fun R ↦ ⟨imp h R, imp h.symm R⟩
  simp_rw [tensorRank, hiff]
/-- Prefix slice of a `D`-dimensional tensor `T` along axis `d`, keeping the first `p` indices. -/
def prefixTensor {n : Fin D → ℕ} (d : Fin D) (p : ℕ) (hp : p ≤ n d) (T : Tensor D n F) : Tensor D
    (Function.update n d p) F := fun i ↦ T (replaceIdx d i (Fin.castLE hp (Fin.cast
    (Function.update_self d p n) (i d))))
end TensorD
section Tensor3
variable {k k' k'' m m' m'' n n' n'' : ℕ} {F : Type*}
/-! ### Ergonomic 3D Tensor Carrier `Tensor3 k m n F` -/
/-- A 3-dimensional tensor of shape `k × m × n` over `F` as a family of `k` matrix slices. -/
abbrev Tensor3 (k m n : ℕ) (F : Type*) : Type _ := Fin k → Matrix (Fin m) (Fin n) F
/-- The outer product `a × b × c` of three vectors as a 3D tensor. -/
def outer3 [CommSemiring F] (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) : Tensor3 k m n F := fun
    i j l ↦ a i * b j * c l
/-- Definitional expansion of `outer3`. -/
theorem outer3_def [CommSemiring F] (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) : outer3 a b c =
    fun i j l ↦ a i * b j * c l := rfl
/-- Evaluation of `outer3` at indices `(i, j, l)`. -/
@[simp] theorem outer3_apply [CommSemiring F] (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) (i)
    (j) (l) : outer3 a b c i j l = a i * b j * c l := rfl
/-- Canonical polyadic decomposition `[[A₀, A₁, A₂]]` of a 3D tensor from width-`R` matrices. -/
def cpd3 {R : ℕ} [CommSemiring F] (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix (Fin m) (Fin R) F)
    (A₂ : Matrix (Fin n) (Fin R) F) : Tensor3 k m n F := fun i j l ↦ ∑ r, A₀ i r * A₁ j r * A₂ l r
/-- Definitional expansion of `cpd3`. -/
theorem cpd3_def {R : ℕ} [CommSemiring F] (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix (Fin m) (Fin
    R) F) (A₂ : Matrix (Fin n) (Fin R) F) : cpd3 A₀ A₁ A₂ = fun i j l ↦ ∑ r, A₀ i r * A₁ j r * A₂ l
    r := rfl
/-- Evaluation of `cpd3` at indices `(i, j, l)`. -/
@[simp] theorem cpd3_apply {R : ℕ} [CommSemiring F] (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix
    (Fin m) (Fin R) F) (A₂ : Matrix (Fin n) (Fin R) F) (i) (j) (l) : cpd3 A₀ A₁ A₂ i j l = ∑ r, A₀ i
    r * A₁ j r * A₂ l r := rfl
/-- A 3D factor-matrix decomposition equals the sum of the outer products of its columns. -/
theorem cpd3_eq_sum_outer3 {R : ℕ} [CommSemiring F] (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix
    (Fin m) (Fin R) F) (A₂ : Matrix (Fin n) (Fin R) F) : cpd3 A₀ A₁ A₂ = ∑ r, outer3 (fun i ↦ A₀ i
    r) (fun j ↦ A₁ j r) (fun l ↦ A₂ l r) := by ext i j l; simp [cpd3, outer3, Matrix.sum_apply]
/-- A 3D tensor `T` has rank at most `R` if it admits a width-`R` decomposition `[[A₀, A₁, A₂]]`. -/
def HasRank3AtMost [CommSemiring F] (T : Tensor3 k m n F) (R : ℕ) : Prop :=
  ∃ (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix (Fin m) (Fin R) F)
    (A₂ : Matrix (Fin n) (Fin R) F), T = cpd3 A₀ A₁ A₂
/-- Definitional expansion of `HasRank3AtMost`. -/
theorem hasRank3AtMost_def [CommSemiring F] (T : Tensor3 k m n F) (R : ℕ) : HasRank3AtMost T R ↔ ∃
    (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix (Fin m) (Fin R) F) (A₂ : Matrix (Fin n) (Fin R) F),
    T = cpd3 A₀ A₁ A₂ := Iff.rfl
/-- Equivalence between 3D factor-matrix decompositions and sums of `R` outer products. -/
theorem hasRank3AtMost_iff_exists_sum_outer3 [CommSemiring F] (T : Tensor3 k m n F) (R : ℕ) :
    HasRank3AtMost T R ↔ ∃ (a : Fin R → Fin k → F) (b : Fin R → Fin m → F) (c : Fin R → Fin n → F),
    T = ∑ r, outer3 (a r) (b r) (c r) := by
  constructor
  · rintro ⟨A₀, A₁, A₂, rfl⟩
    exact ⟨fun r i ↦ A₀ i r, fun r j ↦ A₁ j r, fun r l ↦ A₂ l r, cpd3_eq_sum_outer3 A₀ A₁ A₂⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨Matrix.of fun i r ↦ a r i, Matrix.of fun j r ↦ b r j, Matrix.of fun l r ↦ c r l,
      (cpd3_eq_sum_outer3 (Matrix.of fun i r ↦ a r i)
        (Matrix.of fun j r ↦ b r j) (Matrix.of fun l r ↦ c r l)).symm⟩
/-- The rank $\mathrm{rk}(T)$ of a 3D tensor `T`. -/
noncomputable def rank3 [CommSemiring F] (T : Tensor3 k m n F) : ℕ := sInf {R | HasRank3AtMost T R}
/-- Definitional expansion of `rank3`. -/
theorem rank3_def [CommSemiring F] (T : Tensor3 k m n F) : rank3 T = sInf {R | HasRank3AtMost T R}
    := rfl
/-- Construct a 3D multi-index `(d : Fin 3) → Fin (![k, m, n] d)` from `(i, j, l)`. -/
def idx3 (i : Fin k) (j : Fin m) (l : Fin n) (d : Fin 3) : Fin (![k, m, n] d) := if h0 : d = 0 then
    h0 ▸ i else if h1 : d = 1 then h1 ▸ j else (show d = 2 by omega) ▸ l
private def vec3 (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) (d : Fin 3) : Fin (![k, m, n] d) →
    F := if h0 : d = 0 then h0 ▸ a else if h1 : d = 1 then h1 ▸ b else (show d = 2 by omega) ▸ c
private theorem idx3_eta (x : (d : Fin 3) → Fin (![k, m, n] d)) : idx3 (x 0) (x 1) (x 2) = x := by
    funext d; fin_cases d <;> rfl
/-- Linear equivalence between `Tensor3 k m n F` and `Tensor 3 ![k, m, n] F`. -/
def tensor3Equiv (k m n : ℕ) (F : Type*) [Semiring F] : Tensor3 k m n F ≃ₗ[F] Tensor 3 ![k, m, n] F
    where
  toFun T x := T (x 0) (x 1) (x 2)
  invFun T' i j l := T' (idx3 i j l)
  left_inv T := by ext i j l; rfl
  right_inv T' := by ext x; exact congrArg T' (idx3_eta x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Evaluation of `tensor3Equiv` at a 3D multi-index `x`. -/
@[simp] theorem tensor3Equiv_apply [Semiring F] (T : Tensor3 k m n F) (x) : tensor3Equiv k m n F T x
    = T (x 0) (x 1) (x 2) := rfl
private theorem tensor3Equiv_outer3 [CommSemiring F] (a : Fin k → F) (b : Fin m → F) (c : Fin n → F)
    : tensor3Equiv k m n F (outer3 a b c) = outerVec (vec3 a b c) := by ext x; exact
    (Fin.prod_univ_three (fun d ↦ vec3 a b c d (x d))).symm
/-- `HasRank3AtMost` agrees with `HasRankAtMost` under `tensor3Equiv`. -/
theorem hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv [CommSemiring F] (T : Tensor3 k m n F) (R : ℕ)
    : HasRank3AtMost T R ↔ HasRankAtMost (tensor3Equiv k m n F T) R := by
  rw [hasRank3AtMost_iff_exists_sum_outer3, hasRankAtMost_iff_exists_sum_outerVec]
  constructor
  · rintro ⟨a, b, c, rfl⟩; refine ⟨fun r ↦ vec3 (a r) (b r) (c r), ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ tensor3Equiv_outer3 (a r) (b r) (c r)
  · rintro ⟨a, h⟩; refine ⟨fun r ↦ a r 0, fun r ↦ a r 1, fun r ↦ a r 2, ?_⟩
    apply (tensor3Equiv k m n F).injective; rw [h, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext x; exact Fin.prod_univ_three (fun d ↦ a r d (x d))
/-- The 3D rank `rank3 T` coincides with `tensorRank (tensor3Equiv k m n F T)`. -/
theorem rank3_eq_tensorRank [CommSemiring F] (T : Tensor3 k m n F) : rank3 T = tensorRank
    (tensor3Equiv k m n F T) := by simp_rw [rank3, tensorRank,
    hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv]
/-- The zero 3D tensor has rank at most `0`. -/
theorem HasRank3AtMost.zero [CommSemiring F] : HasRank3AtMost (0 : Tensor3 k m n F) 0 := by
  rw [hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv, map_zero]; exact HasRankAtMost.zero
/-- A single 3D outer product has rank at most `1`. -/
theorem HasRank3AtMost.outer3 [CommSemiring F] (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) :
    HasRank3AtMost (outer3 a b c) 1 := by
  rw [hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv, tensor3Equiv_outer3]
  exact HasRankAtMost.outerVec _
/-- 3D rank bounds add under tensor addition. -/
theorem HasRank3AtMost.add [CommSemiring F] {T₁ T₂ : Tensor3 k m n F} {R₁ R₂ : ℕ} (h₁ :
    HasRank3AtMost T₁ R₁) (h₂ : HasRank3AtMost T₂ R₂) : HasRank3AtMost (T₁ + T₂) (R₁ + R₂) := by
  rw [hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv] at h₁ h₂ ⊢; rw [map_add]; exact h₁.add h₂
/-- Monotonicity of `HasRank3AtMost` in `R`. -/
theorem HasRank3AtMost.mono [CommSemiring F] {T : Tensor3 k m n F} {R R' : ℕ} (h : HasRank3AtMost T
    R) (hle : R ≤ R') : HasRank3AtMost T R' := by
  rw [hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv] at h ⊢; exact h.mono hle
/-- Every 3D tensor has finite rank. -/
theorem exists_hasRank3AtMost [CommSemiring F] (T : Tensor3 k m n F) : ∃ R, HasRank3AtMost T R := by
  simp_rw [hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv]
  exact exists_hasRankAtMost (tensor3Equiv k m n F T)
/-- Any 3D tensor `T` admits a decomposition of width `rank3 T`. -/
theorem hasRank3AtMost_rank3 [CommSemiring F] (T : Tensor3 k m n F) : HasRank3AtMost T (rank3 T) :=
    by
  rw [rank3_eq_tensorRank, hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv]
  exact hasRankAtMost_tensorRank (tensor3Equiv k m n F T)
/-- `rank3 T ≤ R` if and only if `HasRank3AtMost T R`. -/
theorem rank3_le_iff [CommSemiring F] (T : Tensor3 k m n F) (R : ℕ) : rank3 T ≤ R ↔ HasRank3AtMost T
    R := by rw [rank3_eq_tensorRank, hasRank3AtMost_iff_hasRankAtMost_tensor3Equiv,
    tensorRank_le_iff]
/-- The rank of the zero 3D tensor is `0`. -/
@[simp] theorem rank3_zero [CommSemiring F] : rank3 (0 : Tensor3 k m n F) = 0 := by rw
    [rank3_eq_tensorRank, map_zero, tensorRank_zero]
/-- A 3D tensor has rank `0` if and only if it is the zero tensor. -/
theorem rank3_eq_zero_iff [CommSemiring F] (T : Tensor3 k m n F) : rank3 T = 0 ↔ T = 0 := by rw
    [rank3_eq_tensorRank, tensorRank_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
/-- Any 3D vector outer product has rank at most `1`. -/
theorem rank3_outer3_le_one [CommSemiring F] (a : Fin k → F) (b : Fin m → F) (c : Fin n → F) : rank3
    (outer3 a b c) ≤ 1 := (rank3_le_iff _ _).mpr (HasRank3AtMost.outer3 a b c)
/-- 3D tensor rank is subadditive under tensor addition. -/
theorem rank3_add_le [CommSemiring F] (T₁ T₂ : Tensor3 k m n F) : rank3 (T₁ + T₂) ≤ rank3 T₁ + rank3
    T₂ := (rank3_le_iff _ _).mpr ((hasRank3AtMost_rank3 T₁).add (hasRank3AtMost_rank3 T₂))
/-! ### Mode matrix products on `Tensor3` -/
/-- Matrix product `M ×_0 T` along axis 0 of a 3D tensor `T`. -/
def mulMode0 [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) : Tensor3 k' m n
    F := fun i' j l ↦ ∑ i, M i' i * T i j l
/-- Matrix product `M ×_1 T` along axis 1 of a 3D tensor `T`. -/
def mulMode1 [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n F) : Tensor3 k m' n
    F := fun i j' l ↦ ∑ j, M j' j * T i j l
/-- Matrix product `M ×_2 T` along axis 2 of a 3D tensor `T`. -/
def mulMode2 [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n F) : Tensor3 k m n'
    F := fun i j l' ↦ ∑ l, M l' l * T i j l
/-- Definitional expansion of `mulMode0`. -/
theorem mulMode0_def [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) :
    mulMode0 M T = fun i' j l ↦ ∑ i, M i' i * T i j l := rfl
/-- Definitional expansion of `mulMode1`. -/
theorem mulMode1_def [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n F) :
    mulMode1 M T = fun i j' l ↦ ∑ j, M j' j * T i j l := rfl
/-- Definitional expansion of `mulMode2`. -/
theorem mulMode2_def [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n F) :
    mulMode2 M T = fun i j l' ↦ ∑ l, M l' l * T i j l := rfl
/-- Entrywise evaluation of `mulMode0`. -/
@[simp] theorem mulMode0_apply [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n
    F) (i') (j) (l) : mulMode0 M T i' j l = ∑ i, M i' i * T i j l := rfl
/-- Entrywise evaluation of `mulMode1`. -/
@[simp] theorem mulMode1_apply [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n
    F) (i) (j') (l) : mulMode1 M T i j' l = ∑ j, M j' j * T i j l := rfl
/-- Entrywise evaluation of `mulMode2`. -/
@[simp] theorem mulMode2_apply [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n
    F) (i) (j) (l') : mulMode2 M T i j l' = ∑ l, M l' l * T i j l := rfl
/-- Axis-0 slice of `mulMode0 M T` as a linear combination of the axis-0 slices of `T`. -/
theorem mulMode0_slice [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) (i') :
    mulMode0 M T i' = ∑ i, M i' i • T i := by ext j l; simp [mulMode0,
    Matrix.sum_apply]
/-- Axis-0 slice of `mulMode1 P T` is `P * T i`. -/
@[simp] theorem mulMode1_slice [CommSemiring F] (P : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n
    F) (i) : mulMode1 P T i = P * T i := by ext j' l; simp [mulMode1, Matrix.mul_apply]
/-- Axis-0 slice of `mulMode2 Q T` is `T i * Qᵀ`. -/
@[simp] theorem mulMode2_slice [CommSemiring F] (Q : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n
    F) (i) : mulMode2 Q T i = T i * Qᵀ := by ext j l'; simp [mulMode2, Matrix.mul_apply,
    mul_comm]
/-- Axis-0 slice of `mulMode1 P (mulMode2 Q T)` is `P * T i * Qᵀ`. -/
theorem mulMode1_mulMode2_slice [CommSemiring F] (P : Matrix (Fin m') (Fin m) F) (Q : Matrix
    (Fin n') (Fin n) F) (T : Tensor3 k m n F) (i) : (mulMode1 P (mulMode2 Q T)) i = P * T i * Qᵀ :=
    by rw [mulMode1_slice, mulMode2_slice, Matrix.mul_assoc]
/-- `mulMode0` preserves `0`. -/
@[simp] theorem mulMode0_zero [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) : mulMode0 M (0 :
    Tensor3 k m n F) = 0 := by ext i' j l; simp
/-- `mulMode1` preserves `0`. -/
@[simp] theorem mulMode1_zero [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) : mulMode1 M (0 :
    Tensor3 k m n F) = 0 := by funext i; simp
/-- `mulMode2` preserves `0`. -/
@[simp] theorem mulMode2_zero [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) : mulMode2 M (0 :
    Tensor3 k m n F) = 0 := by funext i; simp
/-- `mulMode0` distributes over addition. -/
theorem mulMode0_add [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (T₁ T₂ : Tensor3 k m n F) :
    mulMode0 M (T₁ + T₂) = mulMode0 M T₁ + mulMode0 M T₂ := by ext i' j l; simp [mul_add,
    Finset.sum_add_distrib]
/-- `mulMode1` distributes over addition. -/
theorem mulMode1_add [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (T₁ T₂ : Tensor3 k m n F) :
    mulMode1 M (T₁ + T₂) = mulMode1 M T₁ + mulMode1 M T₂ := by funext i; simp [Matrix.mul_add]
/-- `mulMode2` distributes over addition. -/
theorem mulMode2_add [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (T₁ T₂ : Tensor3 k m n F) :
    mulMode2 M (T₁ + T₂) = mulMode2 M T₁ + mulMode2 M T₂ := by funext i; simp [Matrix.add_mul]
/-- `mulMode0` commutes with scalar multiplication. -/
theorem mulMode0_smul [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (c : F) (T : Tensor3 k m n F)
    : mulMode0 M (c • T) = c • mulMode0 M T := by ext i' j l; simp [Finset.mul_sum, mul_left_comm]
/-- `mulMode1` commutes with scalar multiplication. -/
theorem mulMode1_smul [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (c : F) (T : Tensor3 k m n F)
    : mulMode1 M (c • T) = c • mulMode1 M T := by funext i; simp
/-- `mulMode2` commutes with scalar multiplication. -/
theorem mulMode2_smul [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (c : F) (T : Tensor3 k m n F)
    : mulMode2 M (c • T) = c • mulMode2 M T := by funext i; simp
/-- Associativity of `mulMode0` with matrix multiplication. -/
theorem mulMode0_mulMode0 [CommSemiring F] (M₁ : Matrix (Fin k'') (Fin k') F) (M₂ : Matrix (Fin k')
    (Fin k) F) (T : Tensor3 k m n F) : mulMode0 M₁ (mulMode0 M₂ T) = mulMode0 (M₁ * M₂) T := by
  ext i'' j l
  simp only [mulMode0_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
/-- Associativity of `mulMode1` with matrix multiplication. -/
theorem mulMode1_mulMode1 [CommSemiring F] (M₁ : Matrix (Fin m'') (Fin m') F) (M₂ : Matrix (Fin m')
    (Fin m) F) (T : Tensor3 k m n F) : mulMode1 M₁ (mulMode1 M₂ T) = mulMode1 (M₁ * M₂) T := by
    funext i; simp [Matrix.mul_assoc]
/-- Associativity of `mulMode2` with matrix multiplication. -/
theorem mulMode2_mulMode2 [CommSemiring F] (M₁ : Matrix (Fin n'') (Fin n') F) (M₂ : Matrix (Fin n')
    (Fin n) F) (T : Tensor3 k m n F) : mulMode2 M₁ (mulMode2 M₂ T) = mulMode2 (M₁ * M₂) T := by
    funext i; simp [Matrix.mul_assoc]
/-- Identity matrix action on axis 0. -/
@[simp] theorem mulMode0_one [CommSemiring F] (T : Tensor3 k m n F) : mulMode0 1 T = T := by
  ext i j l; simp [Matrix.one_apply]
/-- Identity matrix action on axis 1. -/
@[simp] theorem mulMode1_one [CommSemiring F] (T : Tensor3 k m n F) : mulMode1 1 T = T := by
  funext i; simp
/-- Identity matrix action on axis 2. -/
@[simp] theorem mulMode2_one [CommSemiring F] (T : Tensor3 k m n F) : mulMode2 1 T = T := by
  funext i; simp
/-- Commutativity between `mulMode0` and `mulMode1`. -/
theorem mulMode0_mulMode1 [CommSemiring F] (M₀ : Matrix (Fin k') (Fin k) F) (M₁ : Matrix (Fin m')
    (Fin m) F) (T : Tensor3 k m n F) : mulMode0 M₀ (mulMode1 M₁ T) = mulMode1 M₁ (mulMode0 M₀ T) :=
    by
  ext i' j' l; simp only [mulMode0_apply, mulMode1_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Commutativity between `mulMode0` and `mulMode2`. -/
theorem mulMode0_mulMode2 [CommSemiring F] (M₀ : Matrix (Fin k') (Fin k) F) (M₂ : Matrix (Fin n')
    (Fin n) F) (T : Tensor3 k m n F) : mulMode0 M₀ (mulMode2 M₂ T) = mulMode2 M₂ (mulMode0 M₀ T) :=
    by
  ext i' j l'; simp only [mulMode0_apply, mulMode2_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Commutativity between `mulMode1` and `mulMode2`. -/
theorem mulMode1_mulMode2 [CommSemiring F] (M₁ : Matrix (Fin m') (Fin m) F) (M₂ : Matrix (Fin n')
    (Fin n) F) (T : Tensor3 k m n F) : mulMode1 M₁ (mulMode2 M₂ T) = mulMode2 M₂ (mulMode1 M₁ T) :=
    by funext i; simp [Matrix.mul_assoc]
/-- Action of `mulMode0` on `outer3`. -/
theorem mulMode0_outer3 [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (a : Fin k → F) (b : Fin m
    → F) (c : Fin n → F) : mulMode0 M (outer3 a b c) = outer3 (M.mulVec a) b c := by
  ext i' j l; simp only [mulMode0_apply, outer3_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `mulMode1` on `outer3`. -/
theorem mulMode1_outer3 [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (a : Fin k → F) (b : Fin m
    → F) (c : Fin n → F) : mulMode1 M (outer3 a b c) = outer3 a (M.mulVec b) c := by
  ext i j' l; simp only [mulMode1, outer3, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `mulMode2` on `outer3`. -/
theorem mulMode2_outer3 [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (a : Fin k → F) (b : Fin m
    → F) (c : Fin n → F) : mulMode2 M (outer3 a b c) = outer3 a b (M.mulVec c) := by
  ext i j l'; simp only [mulMode2_apply, outer3_apply, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `mulMode0` on `cpd3`. -/
theorem mulMode0_cpd3 {R : ℕ} [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (A₀) (A₁ : Matrix
    (Fin m) (Fin R) F) (A₂ : Matrix (Fin n) (Fin R) F) : mulMode0 M (cpd3 A₀ A₁ A₂) = cpd3 (M * A₀)
    A₁ A₂ := by
  ext i' j l; simp only [mulMode0, cpd3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `mulMode1` on `cpd3`. -/
theorem mulMode1_cpd3 {R : ℕ} [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (A₀ : Matrix (Fin k)
    (Fin R) F) (A₁) (A₂ : Matrix (Fin n) (Fin R) F) : mulMode1 M (cpd3 A₀ A₁ A₂) = cpd3 A₀ (M * A₁)
    A₂ := by
  ext i j' l; simp only [mulMode1, cpd3, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `mulMode2` on `cpd3`. -/
theorem mulMode2_cpd3 {R : ℕ} [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (A₀ : Matrix (Fin k)
    (Fin R) F) (A₁ : Matrix (Fin m) (Fin R) F) (A₂) : mulMode2 M (cpd3 A₀ A₁ A₂) = cpd3 A₀ A₁ (M *
    A₂) := by
  ext i j l'; simp only [mulMode2_apply, cpd3_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem le_rank3_of_cpd3 [CommSemiring F] (f : Tensor3 k m n F → ℕ) (T : Tensor3 k m n F) (h
    : ∀ {R} (A₀ : Matrix (Fin k) (Fin R) F) (A₁ : Matrix (Fin m) (Fin R) F) (A₂ : Matrix (Fin n)
    (Fin R) F), f (cpd3 A₀ A₁ A₂) ≤ R) : f T ≤ rank3 T := by
  have h' : ∀ {R}, HasRank3AtMost T R → f T ≤ R := by rintro R ⟨A₀, A₁, A₂, rfl⟩; exact h A₀ A₁ A₂
  exact h' (hasRank3AtMost_rank3 T)
/-- Mode-0 matrix multiplication does not increase 3D tensor rank. -/
theorem rank3_mulMode0_le [CommSemiring F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) :
    rank3 (mulMode0 M T) ≤ rank3 T := le_rank3_of_cpd3 (fun S ↦ rank3 (mulMode0 M S)) T
  fun A₀ A₁ A₂ ↦ (rank3_le_iff _ _).mpr ⟨M * A₀, A₁, A₂, mulMode0_cpd3 M A₀ A₁ A₂⟩
/-- Mode-1 matrix multiplication does not increase 3D tensor rank. -/
theorem rank3_mulMode1_le [CommSemiring F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n F) :
    rank3 (mulMode1 M T) ≤ rank3 T := le_rank3_of_cpd3 (fun S ↦ rank3 (mulMode1 M S)) T
  fun A₀ A₁ A₂ ↦ (rank3_le_iff _ _).mpr ⟨A₀, M * A₁, A₂, mulMode1_cpd3 M A₀ A₁ A₂⟩
/-- Mode-2 matrix multiplication does not increase 3D tensor rank. -/
theorem rank3_mulMode2_le [CommSemiring F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n F) :
    rank3 (mulMode2 M T) ≤ rank3 T := le_rank3_of_cpd3 (fun S ↦ rank3 (mulMode2 M S)) T
  fun A₀ A₁ A₂ ↦ (rank3_le_iff _ _).mpr ⟨A₀, A₁, M * A₂, mulMode2_cpd3 M A₀ A₁ A₂⟩
/-- Mode-0 multiplication by an invertible matrix preserves 3D tensor rank. -/
@[simp] theorem rank3_mulMode0_eq [CommRing F] (Q : GL (Fin k) F) (T : Tensor3 k m n F) : rank3
    (mulMode0 Q.1 T) = rank3 T := le_antisymm (rank3_mulMode0_le Q.1 T)
  (by simpa [mulMode0_mulMode0, Units.inv_mul] using rank3_mulMode0_le (Q⁻¹).1 (mulMode0 Q.1 T))
/-- Mode-1 multiplication by an invertible matrix preserves 3D tensor rank. -/
@[simp] theorem rank3_mulMode1_eq [CommRing F] (Q : GL (Fin m) F) (T : Tensor3 k m n F) : rank3
    (mulMode1 Q.1 T) = rank3 T := le_antisymm (rank3_mulMode1_le Q.1 T)
  (by simpa [mulMode1_mulMode1, Units.inv_mul] using rank3_mulMode1_le (Q⁻¹).1 (mulMode1 Q.1 T))
/-- Mode-2 multiplication by an invertible matrix preserves 3D tensor rank. -/
@[simp] theorem rank3_mulMode2_eq [CommRing F] (Q : GL (Fin n) F) (T : Tensor3 k m n F) : rank3
    (mulMode2 Q.1 T) = rank3 T := le_antisymm (rank3_mulMode2_le Q.1 T)
  (by simpa [mulMode2_mulMode2, Units.inv_mul] using rank3_mulMode2_le (Q⁻¹).1 (mulMode2 Q.1 T))
/-! ### Mode vector contractions on `Tensor3` -/
/-- Contraction `v ×_0 T` of a 3D tensor `T` with a vector `v` along axis 0. -/
def contractMode0 [CommSemiring F] (v : Fin k → F) (T : Tensor3 k m n F) : Matrix (Fin m) (Fin n) F
    := ∑ i, v i • T i
/-- Contraction `v ×_1 T` of a 3D tensor `T` with a vector `v` along axis 1. -/
def contractMode1 [CommSemiring F] (v : Fin m → F) (T : Tensor3 k m n F) : Matrix (Fin k) (Fin n) F
    := fun i l ↦ ∑ j, v j * T i j l
/-- Contraction `v ×_2 T` of a 3D tensor `T` with a vector `v` along axis 2. -/
def contractMode2 [CommSemiring F] (v : Fin n → F) (T : Tensor3 k m n F) : Matrix (Fin k) (Fin m) F
    := fun i j ↦ ∑ l, v l * T i j l
/-- Entrywise evaluation of `contractMode0`. -/
@[simp] theorem contractMode0_apply [CommSemiring F] (v : Fin k → F) (T : Tensor3 k m n F) (j) (l) :
    contractMode0 v T j l = ∑ i, v i * T i j l := by simp [contractMode0,
    Matrix.sum_apply]
/-- Entrywise evaluation of `contractMode1`. -/
@[simp] theorem contractMode1_apply [CommSemiring F] (v : Fin m → F) (T : Tensor3 k m n F) (i) (l) :
    contractMode1 v T i l = ∑ j, v j * T i j l := rfl
/-- Entrywise evaluation of `contractMode2`. -/
@[simp] theorem contractMode2_apply [CommSemiring F] (v : Fin n → F) (T : Tensor3 k m n F) (i) (j) :
    contractMode2 v T i j = ∑ l, v l * T i j l := rfl
/-- Action of `contractMode0` on `outer3`. -/
theorem contractMode0_outer3 [CommSemiring F] (v a : Fin k → F) (b : Fin m → F) (c : Fin n → F) :
    contractMode0 v (outer3 a b c) = fun j l ↦ (v ⬝ᵥ a) * b j * c l := by
  ext j l; simp only [contractMode0_apply, outer3_apply, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `contractMode1` on `outer3`. -/
theorem contractMode1_outer3 [CommSemiring F] (v : Fin m → F) (a : Fin k → F) (b : Fin m → F) (c :
    Fin n → F) : contractMode1 v (outer3 a b c) = fun i l ↦ a i * (v ⬝ᵥ b) * c l := by
  ext i l; simp only [contractMode1_apply, outer3_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `contractMode2` on `outer3`. -/
theorem contractMode2_outer3 [CommSemiring F] (v : Fin n → F) (a : Fin k → F) (b : Fin m → F) (c :
    Fin n → F) : contractMode2 v (outer3 a b c) = fun i j ↦ a i * b j * (v ⬝ᵥ c) := by
  ext i j; simp only [contractMode2_apply, outer3_apply, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `contractMode0` on `cpd3`. -/
theorem contractMode0_cpd3 {R : ℕ} [CommSemiring F] (v : Fin k → F) (A₀) (A₁ : Matrix (Fin m) (Fin
    R) F) (A₂ : Matrix (Fin n) (Fin R) F) : contractMode0 v (cpd3 A₀ A₁ A₂) = fun j l ↦ ∑ r, (∑ i, v
    i * A₀ i r) * A₁ j r * A₂ l r := by
  ext j l; simp only [contractMode0_apply, cpd3_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `contractMode1` on `cpd3`. -/
theorem contractMode1_cpd3 {R : ℕ} [CommSemiring F] (v : Fin m → F) (A₀ : Matrix (Fin k) (Fin R) F)
    (A₁) (A₂ : Matrix (Fin n) (Fin R) F) : contractMode1 v (cpd3 A₀ A₁ A₂) = fun i l ↦ ∑ r, A₀ i r *
    (∑ j, v j * A₁ j r) * A₂ l r := by
  ext i l; simp only [contractMode1_apply, cpd3_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Action of `contractMode2` on `cpd3`. -/
theorem contractMode2_cpd3 {R : ℕ} [CommSemiring F] (v : Fin n → F) (A₀ : Matrix (Fin k) (Fin R) F)
    (A₁ : Matrix (Fin m) (Fin R) F) (A₂) : contractMode2 v (cpd3 A₀ A₁ A₂) = fun i j ↦ ∑ r, A₀ i r *
    A₁ j r * (∑ l, v l * A₂ l r) := by
  ext i j; simp only [contractMode2_apply, cpd3_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The matrix rank of any mode-0 vector contraction `v ×_0 T` is at most `rank3 T`. -/
theorem matrix_rank_contractMode0_le_rank3 [Field F] (v : Fin k → F) (T : Tensor3 k m n F) :
    (contractMode0 v T).rank ≤ rank3 T :=
  le_rank3_of_cpd3 (fun S ↦ (contractMode0 v S).rank) T fun {R} A₀ A₁ A₂ ↦ by
    let B : Matrix (Fin m) (Fin R) F := fun j r ↦ (∑ i : Fin k, v i * A₀ i r) * A₁ j r
    have hfac : contractMode0 v (cpd3 A₀ A₁ A₂) = B * A₂ᵀ := by rw [contractMode0_cpd3]; rfl
    rw [hfac]; exact (rank_mul_le_left B A₂ᵀ).trans (rank_le_width B)
/-- The matrix rank of any mode-1 vector contraction `v ×_1 T` is at most `rank3 T`. -/
theorem matrix_rank_contractMode1_le_rank3 [Field F] (v : Fin m → F) (T : Tensor3 k m n F) :
    (contractMode1 v T).rank ≤ rank3 T :=
  le_rank3_of_cpd3 (fun S ↦ (contractMode1 v S).rank) T fun {R} A₀ A₁ A₂ ↦ by
    let B : Matrix (Fin k) (Fin R) F := fun i r ↦ A₀ i r * (∑ j : Fin m, v j * A₁ j r)
    have hfac : contractMode1 v (cpd3 A₀ A₁ A₂) = B * A₂ᵀ := by rw [contractMode1_cpd3]; rfl
    rw [hfac]; exact (rank_mul_le_left B A₂ᵀ).trans (rank_le_width B)
/-- The matrix rank of any mode-2 vector contraction `v ×_2 T` is at most `rank3 T`. -/
theorem matrix_rank_contractMode2_le_rank3 [Field F] (v : Fin n → F) (T : Tensor3 k m n F) :
    (contractMode2 v T).rank ≤ rank3 T :=
  le_rank3_of_cpd3 (fun S ↦ (contractMode2 v S).rank) T fun {R} A₀ A₁ A₂ ↦ by
    let B : Matrix (Fin k) (Fin R) F := fun i r ↦ A₀ i r * (∑ l : Fin n, v l * A₂ l r)
    have hfac : contractMode2 v (cpd3 A₀ A₁ A₂) = B * A₁ᵀ := by
      rw [contractMode2_cpd3]; ext i j
      change (∑ r, A₀ i r * A₁ j r * ∑ l, v l * A₂ l r) = ∑ r, B i r * A₁ j r
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [B]; ring
    rw [hfac]; exact (rank_mul_le_left B A₁ᵀ).trans (rank_le_width B)
/-! ### Axis slices, spans, ranks, and conciseness on `Tensor3` -/
/-- The `i`-th slice of a 3D tensor `T` along axis 0. -/
def slice0 (T : Tensor3 k m n F) (i : Fin k) : Matrix (Fin m) (Fin n) F := T i
/-- The `j`-th slice of a 3D tensor `T` along axis 1. -/
def slice1 (T : Tensor3 k m n F) (j : Fin m) : Matrix (Fin k) (Fin n) F := fun i l ↦ T i j l
/-- The `l`-th slice of a 3D tensor `T` along axis 2. -/
def slice2 (T : Tensor3 k m n F) (l : Fin n) : Matrix (Fin k) (Fin m) F := fun i j ↦ T i j l
/-- Evaluation of `slice0`. -/
@[simp] theorem slice0_apply (T : Tensor3 k m n F) (i) (j) (l) : slice0 T i j l = T i j l := rfl
/-- Evaluation of `slice1`. -/
@[simp] theorem slice1_apply (T : Tensor3 k m n F) (j) (i) (l) : slice1 T j i l = T i j l := rfl
/-- Evaluation of `slice2`. -/
@[simp] theorem slice2_apply (T : Tensor3 k m n F) (l) (i) (j) : slice2 T l i j = T i j l := rfl
/-- The linear span of the axis-0 slices of a 3D tensor `T`. -/
def axisSpan0 [Semiring F] (T : Tensor3 k m n F) : Submodule F (Matrix (Fin m) (Fin n) F) :=
    Submodule.span F (Set.range (slice0 T))
/-- The linear span of the axis-1 slices of a 3D tensor `T`. -/
def axisSpan1 [Semiring F] (T : Tensor3 k m n F) : Submodule F (Matrix (Fin k) (Fin n) F) :=
    Submodule.span F (Set.range (slice1 T))
/-- The linear span of the axis-2 slices of a 3D tensor `T`. -/
def axisSpan2 [Semiring F] (T : Tensor3 k m n F) : Submodule F (Matrix (Fin k) (Fin m) F) :=
    Submodule.span F (Set.range (slice2 T))
/-- The axis-0 rank of a 3D tensor `T`. -/
noncomputable def axisRank0 [DivisionRing F] (T : Tensor3 k m n F) := Module.finrank F (axisSpan0 T)
/-- The axis-1 rank of a 3D tensor `T`. -/
noncomputable def axisRank1 [DivisionRing F] (T : Tensor3 k m n F) := Module.finrank F (axisSpan1 T)
/-- The axis-2 rank of a 3D tensor `T`. -/
noncomputable def axisRank2 [DivisionRing F] (T : Tensor3 k m n F) := Module.finrank F (axisSpan2 T)
/-- A 3D tensor `T` of shape `k × m × n` is axis-0 concise if `axisRank0 T = k`. -/
def IsAxis0Concise [DivisionRing F] (T : Tensor3 k m n F) : Prop := axisRank0 T = k
/-- A 3D tensor `T` of shape `k × m × n` is axis-1 concise if `axisRank1 T = m`. -/
def IsAxis1Concise [DivisionRing F] (T : Tensor3 k m n F) : Prop := axisRank1 T = m
/-- A 3D tensor `T` of shape `k × m × n` is axis-2 concise if `axisRank2 T = n`. -/
def IsAxis2Concise [DivisionRing F] (T : Tensor3 k m n F) : Prop := axisRank2 T = n
/-- A 3D tensor `T` is concise if it is concise along all three axes. -/
def IsConcise3 [DivisionRing F] (T : Tensor3 k m n F) : Prop := IsAxis0Concise T ∧ IsAxis1Concise T
    ∧ IsAxis2Concise T
/-- The axis-0 rank of a `k × m × n` tensor is at most `k`. -/
theorem axisRank0_le_left [DivisionRing F] (T : Tensor3 k m n F) : axisRank0 T ≤ k :=
    finrank_span_range_le (slice0 T)
/-- The axis-1 rank of a `k × m × n` tensor is at most `m`. -/
theorem axisRank1_le_middle [DivisionRing F] (T : Tensor3 k m n F) : axisRank1 T ≤ m :=
    finrank_span_range_le (slice1 T)
/-- The axis-2 rank of a `k × m × n` tensor is at most `n`. -/
theorem axisRank2_le_right [DivisionRing F] (T : Tensor3 k m n F) : axisRank2 T ≤ n :=
    finrank_span_range_le (slice2 T)
/-- A 3D tensor `T` is axis-0 concise if and only if its axis-0 slices are linearly independent. -/
theorem isAxis0Concise_iff_linearIndependent [DivisionRing F] (T : Tensor3 k m n F) : IsAxis0Concise
    T ↔ LinearIndependent F T := finrank_span_range_eq_iff_linearIndependent (slice0 T)
/-- A 3D tensor `T` is axis-1 concise if and only if its axis-1 slices are linearly independent. -/
theorem isAxis1Concise_iff_linearIndependent [DivisionRing F] (T : Tensor3 k m n F) : IsAxis1Concise
    T ↔ LinearIndependent F (slice1 T) := finrank_span_range_eq_iff_linearIndependent (slice1 T)
/-- A 3D tensor `T` is axis-2 concise if and only if its axis-2 slices are linearly independent. -/
theorem isAxis2Concise_iff_linearIndependent [DivisionRing F] (T : Tensor3 k m n F) : IsAxis2Concise
    T ↔ LinearIndependent F (slice2 T) := finrank_span_range_eq_iff_linearIndependent (slice2 T)
private theorem matrix_sum_smul_apply {a b R : ℕ} {F : Type*} [Semiring F] (c : Fin R → F) (w : Fin
    R → Matrix (Fin a) (Fin b) F) (i : Fin a) (j : Fin b) : (∑ r : Fin R, c r • w r) i j = ∑ r : Fin
    R, c r * w r i j := by rw [Matrix.sum_apply]; rfl
/-- The axis-0 rank of a 3D tensor is at most its tensor rank. -/
theorem axisRank0_le_rank3 [Field F] (T : Tensor3 k m n F) : axisRank0 T ≤ rank3 T :=
  le_rank3_of_cpd3 axisRank0 T fun {R} A₀ A₁ A₂ ↦ by
    let w : Fin R → Matrix (Fin m) (Fin n) F := fun r j l ↦ A₁ j r * A₂ l r
    refine (finrank_span_le_of_sum_smul (slice0 (cpd3 A₀ A₁ A₂)) A₀ w fun i ↦ ?_).trans
      (finrank_span_range_le w)
    ext j l; rw [matrix_sum_smul_apply]; simp [w, mul_assoc]
/-- The axis-1 rank of a 3D tensor is at most its tensor rank. -/
theorem axisRank1_le_rank3 [Field F] (T : Tensor3 k m n F) : axisRank1 T ≤ rank3 T :=
  le_rank3_of_cpd3 axisRank1 T fun {R} A₀ A₁ A₂ ↦ by
    let w : Fin R → Matrix (Fin k) (Fin n) F := fun r i l ↦ A₀ i r * A₂ l r
    refine (finrank_span_le_of_sum_smul (slice1 (cpd3 A₀ A₁ A₂)) A₁ w fun j ↦ ?_).trans
      (finrank_span_range_le w)
    ext i l; rw [matrix_sum_smul_apply]; simp only [slice1_apply, cpd3_apply, w]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The axis-2 rank of a 3D tensor is at most its tensor rank. -/
theorem axisRank2_le_rank3 [Field F] (T : Tensor3 k m n F) : axisRank2 T ≤ rank3 T :=
  le_rank3_of_cpd3 axisRank2 T fun {R} A₀ A₁ A₂ ↦ by
    let w : Fin R → Matrix (Fin k) (Fin m) F := fun r i j ↦ A₀ i r * A₁ j r
    refine (finrank_span_le_of_sum_smul (slice2 (cpd3 A₀ A₁ A₂)) A₂ w fun l ↦ ?_).trans
      (finrank_span_range_le w)
    ext i j; rw [matrix_sum_smul_apply]; simp only [slice2_apply, cpd3_apply, w]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem finrank_span_range_comp_le {F V W ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] [Finite ι] (L : V →ₗ[F] W) (s : ι → V) (s' : ι → W)
    (h : ∀ i, s' i = L (s i)) : Module.finrank F (Submodule.span F (Set.range s')) ≤ Module.finrank
    F (Submodule.span F (Set.range s)) := by
  have : Module.Finite F (Submodule.span F (Set.range s)) :=
    Module.Finite.span_of_finite F (Set.finite_range s)
  rw [(funext h : s' = L ∘ s), Set.range_comp L s, ← LinearMap.map_span]
  exact Submodule.finrank_map_le L (Submodule.span F (Set.range s))
private def matMulLeftLin {a b c : ℕ} {F : Type*} [CommSemiring F] (M : Matrix (Fin a) (Fin b) F) :
    Matrix (Fin b) (Fin c) F →ₗ[F] Matrix (Fin a) (Fin c) F where
  toFun X := M * X
  map_add' := Matrix.mul_add M
  map_smul' _ _ := by simp [Matrix.mul_smul]
private def matMulRightLin {a b c : ℕ} {F : Type*} [CommSemiring F] (M : Matrix (Fin b) (Fin c) F) :
    Matrix (Fin a) (Fin b) F →ₗ[F] Matrix (Fin a) (Fin c) F where
  toFun X := X * M
  map_add' X Y := Matrix.add_mul X Y M
  map_smul' _ _ := by simp [Matrix.smul_mul]
/-- Mode-0 matrix multiplication does not increase `axisRank0`. -/
theorem axisRank0_mulMode0_le [Field F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) :
    axisRank0 (mulMode0 M T) ≤ axisRank0 T := finrank_span_le_of_sum_smul (slice0 (mulMode0 M T)) M
    (slice0 T) (mulMode0_slice M T)
/-- Mode-1 matrix multiplication does not increase `axisRank0`. -/
theorem axisRank0_mulMode1_le [Field F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n F) :
    axisRank0 (mulMode1 M T) ≤ axisRank0 T := finrank_span_range_comp_le (matMulLeftLin M) (slice0
    T) _ fun _ ↦ rfl
/-- Mode-2 matrix multiplication does not increase `axisRank0`. -/
theorem axisRank0_mulMode2_le [Field F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n F) :
    axisRank0 (mulMode2 M T) ≤ axisRank0 T := finrank_span_range_comp_le (matMulRightLin Mᵀ) (slice0
    T) _ (mulMode2_slice M T)
/-- Mode-0 matrix multiplication does not increase `axisRank1`. -/
theorem axisRank1_mulMode0_le [Field F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) :
    axisRank1 (mulMode0 M T) ≤ axisRank1 T :=
  finrank_span_range_comp_le (matMulLeftLin M) (slice1 T) _ fun _ ↦ by
    ext _ _; simp [slice1, matMulLeftLin, Matrix.mul_apply]
/-- Mode-1 matrix multiplication does not increase `axisRank1`. -/
theorem axisRank1_mulMode1_le [Field F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n F) :
    axisRank1 (mulMode1 M T) ≤ axisRank1 T :=
  finrank_span_le_of_sum_smul (slice1 (mulMode1 M T)) M (slice1 T) fun _ ↦ by
    ext _ _; simp [slice1, Matrix.sum_apply]
/-- Mode-2 matrix multiplication does not increase `axisRank1`. -/
theorem axisRank1_mulMode2_le [Field F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n F) :
    axisRank1 (mulMode2 M T) ≤ axisRank1 T :=
  finrank_span_range_comp_le (matMulRightLin Mᵀ) (slice1 T) _ fun _ ↦ by
    ext _ _; simp [slice1, matMulRightLin, Matrix.mul_apply, mul_comm]
/-- Mode-0 matrix multiplication does not increase `axisRank2`. -/
theorem axisRank2_mulMode0_le [Field F] (M : Matrix (Fin k') (Fin k) F) (T : Tensor3 k m n F) :
    axisRank2 (mulMode0 M T) ≤ axisRank2 T :=
  finrank_span_range_comp_le (matMulLeftLin M) (slice2 T) _ fun _ ↦ by
    ext _ _; simp [slice2, matMulLeftLin, Matrix.mul_apply]
/-- Mode-1 matrix multiplication does not increase `axisRank2`. -/
theorem axisRank2_mulMode1_le [Field F] (M : Matrix (Fin m') (Fin m) F) (T : Tensor3 k m n F) :
    axisRank2 (mulMode1 M T) ≤ axisRank2 T :=
  finrank_span_range_comp_le (matMulRightLin Mᵀ) (slice2 T) _ fun _ ↦ by
    ext _ _; simp [slice2, matMulRightLin, Matrix.mul_apply, mul_comm]
/-- Mode-2 matrix multiplication does not increase `axisRank2`. -/
theorem axisRank2_mulMode2_le [Field F] (M : Matrix (Fin n') (Fin n) F) (T : Tensor3 k m n F) :
    axisRank2 (mulMode2 M T) ≤ axisRank2 T :=
  finrank_span_le_of_sum_smul (slice2 (mulMode2 M T)) M (slice2 T) fun _ ↦ by
    ext _ _; simp [slice2, Matrix.sum_apply]
/-- `axisRank0` is invariant under invertible mode-0 action. -/
@[simp] theorem axisRank0_mulMode0_eq [Field F] (Q : GL (Fin k) F) (T : Tensor3 k m n F) : axisRank0
    (mulMode0 Q.1 T) = axisRank0 T := le_antisymm (axisRank0_mulMode0_le Q.1 T)
  (by simpa [mulMode0_mulMode0, Units.inv_mul] using axisRank0_mulMode0_le (Q⁻¹).1 (mulMode0 Q.1 T))
/-- `axisRank0` is invariant under invertible mode-1 action. -/
@[simp] theorem axisRank0_mulMode1_eq [Field F] (Q : GL (Fin m) F) (T : Tensor3 k m n F) : axisRank0
    (mulMode1 Q.1 T) = axisRank0 T := le_antisymm (axisRank0_mulMode1_le Q.1 T)
  (by simpa [mulMode1_mulMode1, Units.inv_mul] using axisRank0_mulMode1_le (Q⁻¹).1 (mulMode1 Q.1 T))
/-- `axisRank0` is invariant under invertible mode-2 action. -/
@[simp] theorem axisRank0_mulMode2_eq [Field F] (Q : GL (Fin n) F) (T : Tensor3 k m n F) : axisRank0
    (mulMode2 Q.1 T) = axisRank0 T := le_antisymm (axisRank0_mulMode2_le Q.1 T)
  (by simpa [mulMode2_mulMode2, Units.inv_mul] using axisRank0_mulMode2_le (Q⁻¹).1 (mulMode2 Q.1 T))
/-- `axisRank1` is invariant under invertible mode-0 action. -/
@[simp] theorem axisRank1_mulMode0_eq [Field F] (Q : GL (Fin k) F) (T : Tensor3 k m n F) : axisRank1
    (mulMode0 Q.1 T) = axisRank1 T := le_antisymm (axisRank1_mulMode0_le Q.1 T)
  (by simpa [mulMode0_mulMode0, Units.inv_mul] using axisRank1_mulMode0_le (Q⁻¹).1 (mulMode0 Q.1 T))
/-- `axisRank1` is invariant under invertible mode-1 action. -/
@[simp] theorem axisRank1_mulMode1_eq [Field F] (Q : GL (Fin m) F) (T : Tensor3 k m n F) : axisRank1
    (mulMode1 Q.1 T) = axisRank1 T := le_antisymm (axisRank1_mulMode1_le Q.1 T)
  (by simpa [mulMode1_mulMode1, Units.inv_mul] using axisRank1_mulMode1_le (Q⁻¹).1 (mulMode1 Q.1 T))
/-- `axisRank1` is invariant under invertible mode-2 action. -/
@[simp] theorem axisRank1_mulMode2_eq [Field F] (Q : GL (Fin n) F) (T : Tensor3 k m n F) : axisRank1
    (mulMode2 Q.1 T) = axisRank1 T := le_antisymm (axisRank1_mulMode2_le Q.1 T)
  (by simpa [mulMode2_mulMode2, Units.inv_mul] using axisRank1_mulMode2_le (Q⁻¹).1 (mulMode2 Q.1 T))
/-- `axisRank2` is invariant under invertible mode-0 action. -/
@[simp] theorem axisRank2_mulMode0_eq [Field F] (Q : GL (Fin k) F) (T : Tensor3 k m n F) : axisRank2
    (mulMode0 Q.1 T) = axisRank2 T := le_antisymm (axisRank2_mulMode0_le Q.1 T)
  (by simpa [mulMode0_mulMode0, Units.inv_mul] using axisRank2_mulMode0_le (Q⁻¹).1 (mulMode0 Q.1 T))
/-- `axisRank2` is invariant under invertible mode-1 action. -/
@[simp] theorem axisRank2_mulMode1_eq [Field F] (Q : GL (Fin m) F) (T : Tensor3 k m n F) : axisRank2
    (mulMode1 Q.1 T) = axisRank2 T := le_antisymm (axisRank2_mulMode1_le Q.1 T)
  (by simpa [mulMode1_mulMode1, Units.inv_mul] using axisRank2_mulMode1_le (Q⁻¹).1 (mulMode1 Q.1 T))
/-- `axisRank2` is invariant under invertible mode-2 action. -/
@[simp] theorem axisRank2_mulMode2_eq [Field F] (Q : GL (Fin n) F) (T : Tensor3 k m n F) : axisRank2
    (mulMode2 Q.1 T) = axisRank2 T := le_antisymm (axisRank2_mulMode2_le Q.1 T)
  (by simpa [mulMode2_mulMode2, Units.inv_mul] using axisRank2_mulMode2_le (Q⁻¹).1 (mulMode2 Q.1 T))
/-! ### Prefix slicing and axis-0 concatenation on `Tensor3` -/
/-- Axis-0 prefix slice $T_{:p, \dots}$ keeping the first `p` slices (`p ≤ k`). -/
def prefix3 (p : ℕ) (hp : p ≤ k) (T : Tensor3 k m n F) : Tensor3 p m n F := fun i ↦ T (i.castLE hp)
/-- Axis-0 concatenation $\mathrm{cat}_0(S, M)$ appending a slice `M` at the end of `S`. -/
def cat0 (S : Tensor3 k m n F) (M : Matrix (Fin m) (Fin n) F) : Tensor3 (k + 1) m n F := Fin.snoc S
    M
/-- Evaluation of `prefix3` at slice index `i : Fin p`. -/
@[simp] theorem prefix3_apply (p : ℕ) (hp : p ≤ k) (T : Tensor3 k m n F) (i) : prefix3 p hp T i = T
    (i.castLE hp) := rfl
/-- Taking the full prefix `p = k` returns `T`. -/
@[simp] theorem prefix3_self (T : Tensor3 k m n F) : prefix3 k le_rfl T = T := rfl
/-- Any 0-length prefix slice equals `0`. -/
@[simp] theorem prefix3_zero [Zero F] (T : Tensor3 k m n F) : prefix3 0 (Nat.zero_le k) T = 0 := by
    ext i; exact Fin.elim0 i
/-- Evaluating `cat0 S M` at `i.castSucc` returns `S i`. -/
@[simp] theorem cat0_castSucc (S : Tensor3 k m n F) (M : Matrix (Fin m) (Fin n) F) (i) : cat0 S M
    i.castSucc = S i := by simp [cat0]
/-- Evaluating `cat0 S M` at `Fin.last k` returns `M`. -/
@[simp] theorem cat0_last (S : Tensor3 k m n F) (M : Matrix (Fin m) (Fin n) F) : cat0 S M (.last k)
    = M := by simp [cat0]
/-- Taking the `k`-slice prefix of `cat0 S M` recovers `S`. -/
@[simp] theorem prefix3_cat0_self (S : Tensor3 k m n F) (M : Matrix (Fin m) (Fin n) F) : prefix3 k
    (Nat.le_succ k) (cat0 S M) = S := by
  ext i j l; change cat0 S M i.castSucc j l = S i j l; rw [cat0_castSucc]
/-- Taking an axis-0 prefix slice does not increase 3D tensor rank. -/
theorem rank3_prefix3_le [CommSemiring F] (p : ℕ) (hp : p ≤ k) (T : Tensor3 k m n F) : rank3
    (prefix3 p hp T) ≤ rank3 T := le_rank3_of_cpd3 (fun S ↦ rank3 (prefix3 p hp S)) T
  fun A₀ A₁ A₂ ↦ (rank3_le_iff _ _).mpr ⟨A₀.submatrix (Fin.castLE hp) id, A₁, A₂, rfl⟩
/-! ### 3D and 2D Isomorphism -/
/-- Two 3D tensors `T, T'` of shape `k × m × n` are isomorphic (`T ~ T'`) under `GL` actions. -/
def Isomorphic3 [CommRing F] (T T' : Tensor3 k m n F) : Prop :=
  ∃ (Q₀ : GL (Fin k) F) (Q₁ : GL (Fin m) F) (Q₂ : GL (Fin n) F),
    mulMode0 Q₀.1 (mulMode1 Q₁.1 (mulMode2 Q₂.1 T)) = T'
/-- Two matrices `M, M' ∈ F^{m × n}` are isomorphic if `Q₀ * M * Q₁ᵀ = M'`. -/
def Isomorphic2 [CommRing F] (M M' : Matrix (Fin m) (Fin n) F) : Prop := ∃ (Q₀ : GL (Fin m) F) (Q₁ :
    GL (Fin n) F), Q₀.1 * M * Q₁.1ᵀ = M'
private theorem mulMode012_comp [CommSemiring F] (P₀ Q₀ : Matrix (Fin k) (Fin k) F) (P₁ Q₁ : Matrix
    (Fin m) (Fin m) F) (P₂ Q₂ : Matrix (Fin n) (Fin n) F) (T : Tensor3 k m n F) : mulMode0 P₀
    (mulMode1 P₁ (mulMode2 P₂ (mulMode0 Q₀ (mulMode1 Q₁ (mulMode2 Q₂ T))))) = mulMode0 (P₀ * Q₀)
    (mulMode1 (P₁ * Q₁) (mulMode2 (P₂ * Q₂) T)) := by
  rw [← mulMode0_mulMode2 Q₀ P₂, ← mulMode0_mulMode1 Q₀ P₁, mulMode0_mulMode0,
    ← mulMode1_mulMode2 Q₁ P₂, mulMode1_mulMode1, mulMode2_mulMode2]
/-- 3D tensor isomorphism is reflexive. -/
theorem Isomorphic3.refl [CommRing F] (T : Tensor3 k m n F) : Isomorphic3 T T := ⟨1, 1, 1, by simp⟩
/-- 3D tensor isomorphism is symmetric. -/
theorem Isomorphic3.symm [CommRing F] {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') : Isomorphic3
    T' T := by
  rcases h with ⟨Q₀, Q₁, Q₂, rfl⟩; refine ⟨Q₀⁻¹, Q₁⁻¹, Q₂⁻¹, ?_⟩
  rw [mulMode012_comp, Units.inv_mul, Units.inv_mul, Units.inv_mul,
    mulMode2_one, mulMode1_one, mulMode0_one]
/-- 3D tensor isomorphism is transitive. -/
theorem Isomorphic3.trans [CommRing F] {T₁ T₂ T₃ : Tensor3 k m n F} (h₁₂ : Isomorphic3 T₁ T₂) (h₂₃ :
    Isomorphic3 T₂ T₃) : Isomorphic3 T₁ T₃ := by
  rcases h₁₂ with ⟨Q₀, Q₁, Q₂, rfl⟩; rcases h₂₃ with ⟨P₀, P₁, P₂, rfl⟩
  exact ⟨P₀ * Q₀, P₁ * Q₁, P₂ * Q₂, (mulMode012_comp P₀.1 Q₀.1 P₁.1 Q₁.1 P₂.1 Q₂.1 T₁).symm⟩
/-- 2D matrix isomorphism is reflexive. -/
theorem Isomorphic2.refl [CommRing F] (M : Matrix (Fin m) (Fin n) F) : Isomorphic2 M M := ⟨1, 1, by
    simp⟩
/-- 2D matrix isomorphism is symmetric. -/
theorem Isomorphic2.symm [CommRing F] {M M' : Matrix (Fin m) (Fin n) F} (h : Isomorphic2 M M') :
    Isomorphic2 M' M := by
  rcases h with ⟨Q₀, Q₁, rfl⟩; refine ⟨Q₀⁻¹, Q₁⁻¹, ?_⟩
  have h0 : (Q₀⁻¹).1 * (Q₀.1 * M * Q₁.1ᵀ) = M * Q₁.1ᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [h0, Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
    Matrix.mul_one]
/-- 2D matrix isomorphism is transitive. -/
theorem Isomorphic2.trans [CommRing F] {M₁ M₂ M₃ : Matrix (Fin m) (Fin n) F} (h₁₂ : Isomorphic2 M₁
    M₂) (h₂₃ : Isomorphic2 M₂ M₃) : Isomorphic2 M₁ M₃ := by
  rcases h₁₂ with ⟨Q₀, Q₁, rfl⟩; rcases h₂₃ with ⟨P₀, P₁, rfl⟩; refine ⟨P₀ * Q₀, P₁ * Q₁, ?_⟩
  change (P₀.1 * Q₀.1) * M₁ * (P₁.1 * Q₁.1)ᵀ = P₀.1 * (Q₀.1 * M₁ * Q₁.1ᵀ) * P₁.1ᵀ
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
/-- Isomorphic 3D tensors have equal tensor rank. -/
theorem rank3_eq_of_isomorphic3 [CommRing F] {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') : rank3
    T = rank3 T' := by rcases h with ⟨Q₀, Q₁, Q₂, rfl⟩; simp
/-- Isomorphic 3D tensors have equal axis-0 rank. -/
theorem axisRank0_eq_of_isomorphic3 [Field F] {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') :
    axisRank0 T = axisRank0 T' := by rcases h with ⟨Q₀, Q₁, Q₂, rfl⟩; simp
/-- Isomorphic 3D tensors have equal axis-1 rank. -/
theorem axisRank1_eq_of_isomorphic3 [Field F] {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') :
    axisRank1 T = axisRank1 T' := by rcases h with ⟨Q₀, Q₁, Q₂, rfl⟩; simp
/-- Isomorphic 3D tensors have equal axis-2 rank. -/
theorem axisRank2_eq_of_isomorphic3 [Field F] {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') :
    axisRank2 T = axisRank2 T' := by rcases h with ⟨Q₀, Q₁, Q₂, rfl⟩; simp
/-- Isomorphic matrices have equal matrix rank. -/
theorem matrix_rank_eq_of_isomorphic2 [CommRing F] {M M' : Matrix (Fin m) (Fin n) F} (h :
    Isomorphic2 M M') : M.rank = M'.rank := by
  rcases h with ⟨Q₀, Q₁, rfl⟩
  have h₁ : IsUnit Q₁.1ᵀ.det := by
    rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp Q₁.isUnit
  have h₀ : IsUnit Q₀.1.det := (isUnit_iff_isUnit_det _).mp Q₀.isUnit
  rw [rank_mul_eq_left_of_isUnit_det Q₁.1ᵀ (Q₀.1 * M) h₁,
    rank_mul_eq_right_of_isUnit_det Q₀.1 M h₀]
end Tensor3
end Papers.arxiv_2609_05648
