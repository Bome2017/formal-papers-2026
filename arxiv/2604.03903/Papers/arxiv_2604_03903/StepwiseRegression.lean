module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Alfarano, Eshika Saxena, Emily
   Wenger, François Charton, Kristin Lauter, "Improving ML Attacks on LWE with Data Repetition
   and Stepwise Regression", arXiv:2604.03903, https://arxiv.org/abs/2604.03903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Stepwise and Dual Stepwise Regression (Algorithm 1)

Formalization of Algorithm 1 (*Linear Secret Backward Reduction*, `main.tex:963-1008`) and Section 5
(`main.tex:258-266`) of Alfarano–Saxena–Wenger–Charton–Lauter (`arXiv:2604.03903`), built on
canonical Moore–Penrose least-squares machinery from
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`.

## Main definitions

* `Papers.arxiv_2604_03903.activeSubmatrix` and `olsCoef`: active-column submatrix
  `a_cool[:, active]` and canonical Moore–Penrose least-squares solution `X.pinv *ᵥ y`
  (`main.tex:984-986`).
* `Papers.arxiv_2604_03903.IsWeakestFeature` and `weakestFeature`: minimum-magnitude feature
  characterization and deterministic tie-breaking selector (`main.tex:987-990`).
* `Papers.arxiv_2604_03903.StepwiseState`, `activeDualTarget`, `allColDualTarget`,
  `stepwiseBackwardReduction`, `stepwiseBackwardReductionAllCol`: state and exact while-loop
  formalization of Algorithm 1 (`main.tex:967-1008`).
* `Papers.arxiv_2604_03903.dualScheduleStep` and `dualScheduleIsDual`: exact `(ones, zeros)`
  primal/dual alternation schedule (`main.tex:264-265, 979`).

## Main results

* `olsCoef_isLeastSquares` and `olsCoef_eq_of_mulVec_eq`: least-squares optimality and exact
  recovery `X.pinv *ᵥ (X *ᵥ c) = c` for full-column-rank submatrices.
* `isWeakestFeature_normalized_iff`: dividing `coef` by `max |coef|` preserves the exact set of
  weakest features whenever `coef ≠ 0` (`main.tex:987-990`).
* `stepwiseBackwardReduction_hammingWeight`: Algorithm 1 always terminates and outputs a guess of
  exact Hamming weight `h_cool`.
* `dualSchedule_direct_phase`, `dualSchedule_alternating_phase`, and
  `dualSchedule_example_ten_five`: exact proof of the `zeros - ones + 1` direct phase followed by
  strict dual/direct alternation (`main.tex:264-265`).
* `stepwiseBackwardReduction_recovers_exact` and
  `stepwiseBackwardReduction_recovers_modular_no_wrap`: both direct (`use_dual_algo = false`) and
  active-column dual (`use_dual_algo = true`) stepwise regression recover any binary secret `s`
  exactly on any full-column-rank matrix `A` in the noiseless regime.
* `allCol_dual_stepwise_counterexample`: concrete `4 × 4` unitriangular noiseless counterexample
  (`det A = 1`, `s = (0, 0, 1, 1)`) showing that the literal all-column dual residual
  `a_cool 1 - b_primal` (`main.tex:982`) misclassifies `s 1 = 0` as `1`, whereas active-column
  `stepwiseBackwardReduction` recovers `s` exactly.
-/

public section

namespace Papers.arxiv_2604_03903

open Matrix
open scoped BigOperators

/-! ### Active submatrix, OLS regression, and weakest-feature selection (`main.tex:984-990`) -/

/-- Binary `{0, 1}` real indicator vector of a Boolean secret `s : Fin cool → Bool`. -/
def boolToRealVec {cool : ℕ} (s : Fin cool → Bool) : Fin cool → ℝ :=
  fun j ↦ if s j then 1 else 0

/-- Hamming weight of a Boolean secret `s : Fin cool → Bool`. -/
def boolHammingWeight {cool : ℕ} (s : Fin cool → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin cool ↦ s j = true).card

/-- Column restriction `X = A[:, S]` of `A : Matrix (Fin m) (Fin cool) ℝ` to active columns `S`
(`main.tex:984`). -/
def activeSubmatrix {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (S : Finset (Fin cool)) : Matrix (Fin m) S ℝ :=
  A.submatrix id Subtype.val

/-- Sum over subtype `S` written as a sum over `j ∈ S` for functions depending on `j.1`. -/
private lemma sum_subtype_eq_sum_mem {cool : ℕ} (S : Finset (Fin cool)) (f : Fin cool → ℝ) :
    (∑ j : S, f j.1) = ∑ j ∈ S, f j :=
  Finset.sum_coe_sort S f

/-- If `A` has full column rank (`Function.Injective A.mulVec`), then every active column
submatrix `activeSubmatrix A S` also has full column rank. -/
theorem activeSubmatrix_mulVec_injective {m cool : ℕ} {A : Matrix (Fin m) (Fin cool) ℝ}
    (hA : Function.Injective A.mulVec) (S : Finset (Fin cool)) :
    Function.Injective (activeSubmatrix A S).mulVec := by
  classical
  intro v₁ v₂ hmul
  let extVec : (S → ℝ) → (Fin cool → ℝ) := fun v j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 0
  have hext : ∀ v : S → ℝ, A *ᵥ extVec v = activeSubmatrix A S *ᵥ v := by
    intro v
    ext i
    simp only [mulVec, dotProduct, activeSubmatrix, Matrix.submatrix_apply, id_eq, extVec]
    have hfilter :
        ∑ j : Fin cool, A i j * (if hj : j ∈ S then v ⟨j, hj⟩ else 0) =
          ∑ j ∈ S, A i j * (if hj : j ∈ S then v ⟨j, hj⟩ else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro j _ hjS
      simp [hjS]
    rw [hfilter, ← Finset.sum_attach S]
    change ∑ j ∈ S.attach, A i j.1 * (if hj : j.1 ∈ S then v ⟨j.1, hj⟩ else 0) =
      ∑ j ∈ Finset.univ, A i j.1 * v j
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]
  have heq : extVec v₁ = extVec v₂ := hA (by rw [hext, hext, hmul])
  ext ⟨j, hj⟩
  have hcoord := congrFun heq j
  simpa [extVec, hj] using hcoord

/-- Canonical Moore–Penrose least-squares coefficient vector `coef = X.pinv *ᵥ y` solving
`argmin_c ‖y - X c‖₂²` (`main.tex:986`), via `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`. -/
noncomputable def olsCoef {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (S : Finset (Fin cool)) (y : Fin m → ℝ) : S → ℝ :=
  (activeSubmatrix A S).pinv *ᵥ y

/-- Pythagorean least-squares identity for `olsCoef A S y`:
`‖y - X c‖₂² = ‖y - X (olsCoef A S y)‖₂² + ‖X (olsCoef A S y - c)‖₂²`. -/
private lemma olsCoef_pythagorean {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (S : Finset (Fin cool)) (y : Fin m → ℝ) (c : S → ℝ) :
    ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ c)‖ ^ 2 =
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ olsCoef A S y)‖ ^ 2 +
        ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
            (activeSubmatrix A S *ᵥ (olsCoef A S y - c))‖ ^ 2 := by
  let X := activeSubmatrix A S
  let r : Fin m → ℝ := y - X *ᵥ olsCoef A S y
  let d : S → ℝ := olsCoef A S y - c
  have hnorm : ∀ v : Fin m → ℝ,
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖ ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hdecomp : y - X *ᵥ c = r + X *ᵥ d := by
    ext i
    simp only [r, d, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  have horth : r ⬝ᵥ (X *ᵥ d) = 0 := by
    have hnormEq : Xᴴ *ᵥ r = 0 := by
      change Xᴴ *ᵥ (y - X *ᵥ (X.pinv *ᵥ y)) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.conjTranspose_mul_self_mul_pinv, sub_self]
    have htr : Xᴴ = Xᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [htr] at hnormEq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hnormEq, zero_dotProduct]
  rw [hdecomp, hnorm, hnorm, hnorm, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (X *ᵥ d) r, horth]
  ring

/-- `olsCoef A S y` minimizes the Euclidean residual norm `‖y - X c‖₂` over all `c : S → ℝ`
(`main.tex:986`), proved directly from `Matrix.conjTranspose_mul_self_mul_pinv`. -/
theorem olsCoef_isLeastSquares {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (S : Finset (Fin cool)) (y : Fin m → ℝ) (c : S → ℝ) :
    ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ olsCoef A S y)‖ ≤
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ c)‖ := by
  have hpyth := olsCoef_pythagorean A S y c
  have h1 : 0 ≤ ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
      (y - activeSubmatrix A S *ᵥ olsCoef A S y)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ c)‖ :=
    norm_nonneg _
  have h3 : 0 ≤ ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
      (activeSubmatrix A S *ᵥ (olsCoef A S y - c))‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Exact noiseless OLS recovery: if `activeSubmatrix A S` has full column rank, then
`olsCoef A S (activeSubmatrix A S *ᵥ c) = c` for every `c : S → ℝ`. -/
theorem olsCoef_eq_of_mulVec_eq {m cool : ℕ} {A : Matrix (Fin m) (Fin cool) ℝ}
    {S : Finset (Fin cool)} (hX : Function.Injective (activeSubmatrix A S).mulVec)
    (c : S → ℝ) :
    olsCoef A S (activeSubmatrix A S *ᵥ c) = c := by
  unfold olsCoef
  apply hX
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- Uniqueness of the least-squares minimizer under full column rank. -/
theorem olsCoef_unique_minimizer {m cool : ℕ} {A : Matrix (Fin m) (Fin cool) ℝ}
    {S : Finset (Fin cool)} (hX : Function.Injective (activeSubmatrix A S).mulVec)
    (y : Fin m → ℝ) (c : S → ℝ) :
    (∀ z : S → ℝ,
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ c)‖ ≤
        ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ z)‖) ↔
      c = olsCoef A S y := by
  constructor
  · intro hmin
    have hle := hmin (olsCoef A S y)
    have hpyth := olsCoef_pythagorean A S y c
    have h1 : 0 ≤ ‖(WithLp.equiv 2 (Fin m → ℝ)).symm (y - activeSubmatrix A S *ᵥ c)‖ :=
      norm_nonneg _
    have h2 : 0 ≤ ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
        (y - activeSubmatrix A S *ᵥ olsCoef A S y)‖ := norm_nonneg _
    have hsq0 : ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
        (activeSubmatrix A S *ᵥ (olsCoef A S y - c))‖ ^ 2 = 0 := by nlinarith
    have hnorm0 : ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
        (activeSubmatrix A S *ᵥ (olsCoef A S y - c))‖ = 0 := sq_eq_zero_iff.mp hsq0
    have hzeroE : (WithLp.equiv 2 (Fin m → ℝ)).symm
        (activeSubmatrix A S *ᵥ (olsCoef A S y - c)) = 0 := norm_eq_zero.mp hnorm0
    have hzero : activeSubmatrix A S *ᵥ (olsCoef A S y - c) = 0 :=
      congrArg (WithLp.equiv 2 (Fin m → ℝ)) hzeroE
    rw [Matrix.mulVec_sub, sub_eq_zero] at hzero
    exact (hX hzero).symm
  · intro hc z
    rw [hc]
    exact olsCoef_isLeastSquares A S y z

/-- An active index `j : S` is a weakest feature of `coef : S → ℝ` iff `|coef j| ≤ |coef k|`
for every `k : S` (`main.tex:990`). -/
def IsWeakestFeature {cool : ℕ} {S : Finset (Fin cool)} (coef : S → ℝ) (j : S) : Prop :=
  ∀ k : S, |coef j| ≤ |coef k|

/-- Maximum-magnitude normalization `coef / max_k |coef_k|` (`main.tex:987`) preserves the exact set
of weakest features whenever `coef` is nonzero (`M > 0`). -/
theorem isWeakestFeature_normalized_iff {cool : ℕ} {S : Finset (Fin cool)} (hS : S.Nonempty)
    {coef : S → ℝ} (hne : ∃ k : S, coef k ≠ 0) (j : S) :
    let M : ℝ := S.attach.sup' (Finset.attach_nonempty_iff.mpr hS) fun k ↦ |coef k|
    IsWeakestFeature (fun k ↦ coef k / M) j ↔ IsWeakestFeature coef j := by
  intro M
  rcases hne with ⟨k₀, hk₀⟩
  have hMpos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hk₀)
    (Finset.le_sup' (fun k : S ↦ |coef k|) (Finset.mem_attach S k₀))
  constructor <;> intro h k
  · have hk := h k
    rw [abs_div, abs_div, abs_of_pos hMpos] at hk
    exact (div_le_div_iff_of_pos_right hMpos).mp hk
  · rw [abs_div, abs_div, abs_of_pos hMpos]
    exact (div_le_div_iff_of_pos_right hMpos).mpr (h k)

/-- Set of active indices attaining the minimal coefficient magnitude. -/
private noncomputable def weakestFeatureSet {cool : ℕ} (S : Finset (Fin cool)) (hS : S.Nonempty)
    (coef : S → ℝ) : Finset (Fin cool) :=
  let _ := Classical.decEq ℝ
  let minVal : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun j ↦ |coef j|
  S.filter fun j ↦ ∃ hj : j ∈ S, |coef ⟨j, hj⟩| = minVal

private lemma weakestFeatureSet_nonempty {cool : ℕ} (S : Finset (Fin cool)) (hS : S.Nonempty)
    (coef : S → ℝ) : (weakestFeatureSet S hS coef).Nonempty := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hS) fun j : S ↦ |coef j|
  exact ⟨j₀.1, Finset.mem_filter.mpr ⟨j₀.2, j₀.2, hj₀.symm⟩⟩

/-- Deterministic weakest-feature selector (`main.tex:990-991`): returns the global index `j ∈ S`
with smallest `Fin` value among all minimizers of `|coef j|`. -/
noncomputable def weakestFeature {cool : ℕ} (S : Finset (Fin cool)) (hS : S.Nonempty)
    (coef : S → ℝ) : Fin cool :=
  (weakestFeatureSet S hS coef).min' (weakestFeatureSet_nonempty S hS coef)

/-- `weakestFeature S hS coef` belongs to the active set `S`. -/
lemma weakestFeature_mem {cool : ℕ} (S : Finset (Fin cool)) (hS : S.Nonempty) (coef : S → ℝ) :
    weakestFeature S hS coef ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (weakestFeatureSet_nonempty S hS coef))).1

/-- `weakestFeature S hS coef` achieves the global minimum of `|coef ·|` on `S`. -/
lemma isWeakestFeature_weakestFeature {cool : ℕ} (S : Finset (Fin cool)) (hS : S.Nonempty)
    (coef : S → ℝ) :
    IsWeakestFeature coef ⟨weakestFeature S hS coef, weakestFeature_mem S hS coef⟩ := by
  intro k
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ (weakestFeatureSet_nonempty S hS coef))
  rcases hmem.2 with ⟨_, heq⟩
  calc
    |coef ⟨weakestFeature S hS coef, weakestFeature_mem S hS coef⟩|
        = S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun j ↦ |coef j| := heq
    _ ≤ |coef k| := Finset.inf'_le (fun j : S ↦ |coef j|) (Finset.mem_attach S k)

/-- Tie-breaking characterization: `weakestFeature S hS coef ≤ k` for every `k : S` achieving
minimal `|coef k|`. -/
lemma weakestFeature_le_of_isWeakest {cool : ℕ} (S : Finset (Fin cool)) (hS : S.Nonempty)
    (coef : S → ℝ) {k : S} (hk : IsWeakestFeature coef k) :
    weakestFeature S hS coef ≤ k.1 := by
  refine Finset.min'_le (weakestFeatureSet S hS coef) k.1 ?_
  refine Finset.mem_filter.mpr ⟨k.2, k.2, ?_⟩
  apply le_antisymm
  · obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hS) fun j : S ↦ |coef j|
    rw [hj₀]
    exact hk j₀
  · exact Finset.inf'_le (fun j : S ↦ |coef j|) (Finset.mem_attach S k)

/-! ### Algorithm 1 state, transitions, invariants, and schedule (`main.tex:967-1008`) -/

/-- State of Algorithm 1 (*Linear Secret Backward Reduction*, `main.tex:967-1008`). -/
@[ext]
structure StepwiseState (m cool : ℕ) where
  /-- Current binary secret guess `g` (`false = 0`, `true = 1`). -/
  guess : Fin cool → Bool
  /-- Remaining active (undecided) cool-bit indices. -/
  active : Finset (Fin cool)
  /-- Primal residual vector `b_primal` (`main.tex:965, 974`). -/
  bPrimal : Fin m → ℝ
  /-- Remaining undiscovered `1`-bits (`ones`). -/
  ones : ℕ
  /-- Remaining undiscovered `0`-bits (`zeros`). -/
  zeros : ℕ

/-- Initial state of Algorithm 1 (`main.tex:972-976`). -/
def initStepwiseState {m : ℕ} (cool : ℕ) (bCool : Fin m → ℝ) (hCool : ℕ) :
    StepwiseState m cool where
  guess := fun _ ↦ false
  active := Finset.univ
  bPrimal := bCool
  ones := hCool
  zeros := cool - hCool

/-- Mode switch `use_dual := (ones > zeros) ∧ use_dual_algo` (`main.tex:979`). -/
def useDualStep {m cool : ℕ} (useDualAlgo : Bool) (st : StepwiseState m cool) : Bool :=
  decide (st.zeros < st.ones) && useDualAlgo

/-- Active-column dual residual `X * 1 - b_primal = (∑ j ∈ active, A · j) - b_primal`, matching
Section 5 (`main.tex:264`: "flip all the remaining cool bits"). -/
def activeDualTarget {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (st : StepwiseState m cool) : Fin m → ℝ :=
  fun i ↦ (∑ j ∈ st.active, A i j) - st.bPrimal i

/-- Literal all-column dual residual `A * 1 - b_primal` from Algorithm 1 line 982
(`main.tex:982`, correcting the dimension-mismatched transpose `a_cool^T 1` to `a_cool 1`). -/
def allColDualTarget {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (st : StepwiseState m cool) : Fin m → ℝ :=
  A *ᵥ (fun _ ↦ 1) - st.bPrimal

/-- One iteration of Algorithm 1's `while` loop parameterized by the dual-target formula
(`main.tex:979-1001`). -/
noncomputable def stepwiseStepWith {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (useDualAlgo : Bool)
    (st : StepwiseState m cool) : StepwiseState m cool :=
  if hS : st.active.Nonempty then
    let useDual := useDualStep useDualAlgo st
    let b := if useDual then dualTarget A st else st.bPrimal
    let coef := olsCoef A st.active b
    let jStar := weakestFeature st.active hS coef
    let active' := st.active.erase jStar
    if useDual then
      { guess := Function.update st.guess jStar true
        active := active'
        bPrimal := fun i ↦ st.bPrimal i - A i jStar
        ones := st.ones - 1
        zeros := st.zeros }
    else
      { guess := st.guess
        active := active'
        bPrimal := st.bPrimal
        ones := st.ones
        zeros := st.zeros - 1 }
  else
    st

/-- `while`-loop continuation condition of Algorithm 1 (`main.tex:978`). -/
def shouldContinue {m cool : ℕ} (useDualAlgo : Bool) (hCool : ℕ)
    (st : StepwiseState m cool) : Bool :=
  (useDualAlgo && decide (0 < st.active.card)) ||
    (!useDualAlgo && decide (hCool < st.active.card))

/-- When `st.active.Nonempty`, one step strictly decreases `st.active.card` by `1`. -/
lemma stepwiseStepWith_active_card {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (useDualAlgo : Bool)
    {st : StepwiseState m cool} (hS : st.active.Nonempty) :
    (stepwiseStepWith dualTarget A useDualAlgo st).active.card = st.active.card - 1 := by
  unfold stepwiseStepWith
  simp only [hS, ↓reduceDIte]
  split_ifs <;>
    exact Finset.card_erase_of_mem (weakestFeature_mem st.active hS _)

/-- If `shouldContinue` holds, then `st.active` is nonempty. -/
private lemma active_nonempty_of_shouldContinue {m cool : ℕ} {useDualAlgo : Bool} {hCool : ℕ}
    {st : StepwiseState m cool} (hcont : shouldContinue useDualAlgo hCool st = true) :
    st.active.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  simp [shouldContinue, hempty] at hcont

/-- If `shouldContinue` holds, one step strictly decreases `st.active.card`. -/
private lemma stepwiseStepWith_active_card_lt {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (useDualAlgo : Bool)
    {st : StepwiseState m cool} (hcont : shouldContinue useDualAlgo hCool st = true) :
    (stepwiseStepWith dualTarget A useDualAlgo st).active.card < st.active.card := by
  have hS := active_nonempty_of_shouldContinue hcont
  rw [stepwiseStepWith_active_card dualTarget A useDualAlgo hS]
  exact Nat.sub_lt (Finset.Nonempty.card_pos hS) Nat.one_pos

/-- Well-founded `while` loop of Algorithm 1 (`main.tex:978-1002`), terminating via
`st.active.card`. -/
noncomputable def stepwiseLoopWith {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (useDualAlgo : Bool)
    (st : StepwiseState m cool) : StepwiseState m cool :=
  if hcont : shouldContinue useDualAlgo hCool st then
    have _ := stepwiseStepWith_active_card_lt dualTarget A hCool useDualAlgo hcont
    stepwiseLoopWith dualTarget A hCool useDualAlgo (stepwiseStepWith dualTarget A useDualAlgo st)
  else
    st
termination_by st.active.card

/-- Post-loop finalization of Algorithm 1 (`main.tex:1003-1006`): when `use_dual_algo = false`,
all remaining active coordinates are set to `1`. -/
def finalizeGuess {m cool : ℕ} (useDualAlgo : Bool) (st : StepwiseState m cool) :
    Fin cool → Bool :=
  if !useDualAlgo then
    fun j ↦ st.guess j || decide (j ∈ st.active)
  else
    st.guess

/-- Algorithm 1 (*Linear Secret Backward Reduction*, `main.tex:967-1008`) using the active-column
dual residual `activeDualTarget` matching Section 5 (`main.tex:264`). -/
noncomputable def stepwiseBackwardReduction {m cool : ℕ}
    (A : Matrix (Fin m) (Fin cool) ℝ) (bCool : Fin m → ℝ) (hCool : ℕ)
    (useDualAlgo : Bool) : Fin cool → Bool :=
  finalizeGuess useDualAlgo
    (stepwiseLoopWith activeDualTarget A hCool useDualAlgo (initStepwiseState cool bCool hCool))

/-- Literal all-column variant of Algorithm 1 using `allColDualTarget` (`main.tex:982`). -/
noncomputable def stepwiseBackwardReductionAllCol {m cool : ℕ}
    (A : Matrix (Fin m) (Fin cool) ℝ) (bCool : Fin m → ℝ) (hCool : ℕ)
    (useDualAlgo : Bool) : Fin cool → Bool :=
  finalizeGuess useDualAlgo
    (stepwiseLoopWith allColDualTarget A hCool useDualAlgo (initStepwiseState cool bCool hCool))

/-- Structural loop invariant maintained at every iteration of Algorithm 1. -/
def StepwiseInvariant {m cool : ℕ} (hCool : ℕ) (st : StepwiseState m cool) : Prop :=
  st.ones + st.zeros = st.active.card ∧
    (∀ j ∈ st.active, st.guess j = false) ∧
    boolHammingWeight st.guess + st.ones = hCool

private lemma stepwiseInvariant_init {m cool : ℕ} (bCool : Fin m → ℝ) {hCool : ℕ}
    (hh : hCool ≤ cool) :
    StepwiseInvariant hCool (initStepwiseState cool bCool hCool) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [initStepwiseState]; omega
  · intro j _; rfl
  · simp [initStepwiseState, boolHammingWeight]

private lemma stepwiseInvariant_step {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (useDualAlgo : Bool)
    {st : StepwiseState m cool} (hinv : StepwiseInvariant hCool st)
    (hcont : shouldContinue useDualAlgo hCool st = true) :
    StepwiseInvariant hCool (stepwiseStepWith dualTarget A useDualAlgo st) := by
  have hS : st.active.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    simp [shouldContinue, hempty] at hcont
  rcases hinv with ⟨hsum, hdisj, hwt⟩
  unfold stepwiseStepWith
  simp only [hS, ↓reduceDIte]
  set b := if useDualStep useDualAlgo st then dualTarget A st else st.bPrimal
  set jStar := weakestFeature st.active hS (olsCoef A st.active b)
  have hjmem : jStar ∈ st.active := weakestFeature_mem st.active hS _
  have hcard_erase : (st.active.erase jStar).card = st.active.card - 1 :=
    Finset.card_erase_of_mem hjmem
  by_cases hdual : useDualStep useDualAlgo st = true
  · simp only [hdual, ↓reduceIte]
    have hlt : st.zeros < st.ones := by
      simp only [useDualStep, Bool.and_eq_true, decide_eq_true_eq] at hdual
      exact hdual.1
    refine ⟨?_, ?_, ?_⟩
    · simp only [hcard_erase]; omega
    · intro j hj
      dsimp only at hj ⊢
      have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hne]
      exact hdisj j (Finset.mem_erase.mp hj).2
    · have hjfalse : st.guess jStar = false := hdisj jStar hjmem
      have hflt :
          (Finset.univ.filter fun j : Fin cool ↦ Function.update st.guess jStar true j = true) =
            insert jStar (Finset.univ.filter fun j : Fin cool ↦ st.guess j = true) := by
        ext j
        by_cases hjj : j = jStar
        · subst hjj; simp
        · simp [hjj]
      have hnotmem : jStar ∉ Finset.univ.filter fun j : Fin cool ↦ st.guess j = true := by
        simp [hjfalse]
      have hwt' : boolHammingWeight (Function.update st.guess jStar true) =
          boolHammingWeight st.guess + 1 := by
        unfold boolHammingWeight
        rw [hflt, Finset.card_insert_of_notMem hnotmem]
      dsimp only
      rw [hwt']
      omega
  · simp only [hdual, Bool.false_eq_true, ↓reduceIte]
    have hzpos : 0 < st.zeros := by
      by_cases hu : useDualAlgo = true
      · simp only [useDualStep, hu, Bool.and_true, decide_eq_true_eq, not_lt] at hdual
        have hpos_card : 0 < st.active.card := Finset.Nonempty.card_pos hS
        omega
      · simp only [shouldContinue, hu, Bool.false_and, Bool.false_or, Bool.not_false,
          Bool.true_and, decide_eq_true_eq] at hcont
        omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [hcard_erase]; omega
    · intro j hj
      exact hdisj j (Finset.mem_erase.mp hj).2
    · exact hwt

private lemma stepwiseLoopWith_invariants {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (useDualAlgo : Bool)
    (st : StepwiseState m cool) (hinv : StepwiseInvariant hCool st) :
    let fin := stepwiseLoopWith dualTarget A hCool useDualAlgo st
    StepwiseInvariant hCool fin ∧ shouldContinue useDualAlgo hCool fin = false := by
  unfold stepwiseLoopWith
  by_cases hcont : shouldContinue useDualAlgo hCool st = true
  · simp only [hcont, ↓reduceDIte]
    exact stepwiseLoopWith_invariants dualTarget A hCool useDualAlgo _
      (stepwiseInvariant_step dualTarget A hCool useDualAlgo hinv hcont)
  · simp only [hcont, Bool.false_eq_true, ↓reduceDIte]
    exact ⟨hinv, trivial⟩
termination_by st.active.card
decreasing_by exact stepwiseStepWith_active_card_lt dualTarget A hCool useDualAlgo hcont

private lemma stepwiseLoopWith_ones_of_direct {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (st : StepwiseState m cool) :
    (stepwiseLoopWith dualTarget A hCool false st).ones = st.ones := by
  unfold stepwiseLoopWith
  by_cases hc : shouldContinue false hCool st = true
  · simp only [hc, ↓reduceDIte]
    have hS := active_nonempty_of_shouldContinue hc
    have hstep_ones : (stepwiseStepWith dualTarget A false st).ones = st.ones := by
      unfold stepwiseStepWith
      simp [hS, useDualStep]
    rw [stepwiseLoopWith_ones_of_direct dualTarget A hCool _, hstep_ones]
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte]
termination_by st.active.card
decreasing_by exact stepwiseStepWith_active_card_lt dualTarget A hCool false hc

private lemma stepwiseLoopWith_guess_of_direct {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (st : StepwiseState m cool) :
    (stepwiseLoopWith dualTarget A hCool false st).guess = st.guess := by
  unfold stepwiseLoopWith
  by_cases hc : shouldContinue false hCool st = true
  · simp only [hc, ↓reduceDIte]
    have hS := active_nonempty_of_shouldContinue hc
    have hstep_guess : (stepwiseStepWith dualTarget A false st).guess = st.guess := by
      unfold stepwiseStepWith
      simp [hS, useDualStep]
    rw [stepwiseLoopWith_guess_of_direct dualTarget A hCool _, hstep_guess]
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte]
termination_by st.active.card
decreasing_by exact stepwiseStepWith_active_card_lt dualTarget A hCool false hc

private lemma stepwiseLoopWith_guess_mono {m cool : ℕ}
    (dualTarget : Matrix (Fin m) (Fin cool) ℝ → StepwiseState m cool → Fin m → ℝ)
    (A : Matrix (Fin m) (Fin cool) ℝ) (hCool : ℕ) (useDualAlgo : Bool)
    (j : Fin cool) (st : StepwiseState m cool) (hg : st.guess j = true) :
    (stepwiseLoopWith dualTarget A hCool useDualAlgo st).guess j = true := by
  unfold stepwiseLoopWith
  by_cases hc : shouldContinue useDualAlgo hCool st = true
  · simp only [hc, ↓reduceDIte]
    have hS := active_nonempty_of_shouldContinue hc
    refine stepwiseLoopWith_guess_mono dualTarget A hCool useDualAlgo j _ ?_
    unfold stepwiseStepWith
    simp only [hS, ↓reduceDIte]
    split_ifs with hd
    · dsimp only
      rw [Function.update_apply]
      split_ifs <;> simp [hg]
    · exact hg
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte]
    exact hg
termination_by st.active.card
decreasing_by exact stepwiseStepWith_active_card_lt dualTarget A hCool useDualAlgo hc

/-- Exact output Hamming weight theorem (`main.tex:967-1008`): for any matrix `A`, residual
`bCool`, `hCool ≤ cool`, and either direct or dual mode, Algorithm 1 terminates and outputs a
binary guess of exact Hamming weight `hCool`. -/
theorem stepwiseBackwardReduction_hammingWeight {m cool : ℕ}
    (A : Matrix (Fin m) (Fin cool) ℝ) (bCool : Fin m → ℝ) {hCool : ℕ} (hh : hCool ≤ cool)
    (useDualAlgo : Bool) :
    boolHammingWeight (stepwiseBackwardReduction A bCool hCool useDualAlgo) = hCool := by
  unfold stepwiseBackwardReduction finalizeGuess
  have ⟨⟨hsum, hdisj, hwt⟩, hstop⟩ := stepwiseLoopWith_invariants activeDualTarget A hCool
    useDualAlgo (initStepwiseState cool bCool hCool) (stepwiseInvariant_init bCool hh)
  set fin := stepwiseLoopWith activeDualTarget A hCool useDualAlgo
    (initStepwiseState cool bCool hCool)
  cases useDualAlgo with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [shouldContinue, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
      decide_eq_false_iff_not, not_lt, Nat.le_zero] at hstop
    omega
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    simp only [shouldContinue, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
      decide_eq_false_iff_not, not_lt] at hstop
    have hdisj_sets :
        Disjoint (Finset.univ.filter fun j : Fin cool ↦ fin.guess j = true) fin.active := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : fin.guess j = true := (Finset.mem_filter.mp hj1).2
      have h2 : fin.guess j = false := hdisj j hj2
      simp [h1] at h2
    have hunion :
        (Finset.univ.filter fun j : Fin cool ↦ (fin.guess j || decide (j ∈ fin.active)) = true) =
          (Finset.univ.filter fun j : Fin cool ↦ fin.guess j = true) ∪ fin.active := by
      ext j
      simp [Bool.or_eq_true]
    have hfin_ones : fin.ones = hCool :=
      stepwiseLoopWith_ones_of_direct activeDualTarget A hCool (initStepwiseState cool bCool hCool)
    have hcard_eq : fin.active.card = fin.ones := by omega
    unfold boolHammingWeight at hwt ⊢
    rw [hunion, Finset.card_union_of_disjoint hdisj_sets, hcard_eq]
    omega

/-! ### Direct-then-alternating schedule (`main.tex:264-265, 979`) -/

/-- Pure `(ones, zeros)` counter step of dual stepwise regression (`main.tex:979-1001`). -/
def dualScheduleStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < p.1 then (p.1 - 1, p.2) else (p.1, p.2 - 1)

/-- Whether step `t` of dual stepwise regression from `(ones, zeros)` is a dual step. -/
def dualScheduleIsDual (ones zeros t : ℕ) : Bool :=
  let p := dualScheduleStep^[t] (ones, zeros)
  decide (p.2 < p.1)

/-- Direct phase (`main.tex:264-265`): when `ones ≤ zeros`, the first `zeros - ones + 1` steps
(`t ≤ zeros - ones`) are all direct (`dualScheduleIsDual = false`), decrementing `zeros` by `t`. -/
theorem dualSchedule_direct_phase {ones zeros t : ℕ} (hle : ones ≤ zeros)
    (ht : t ≤ zeros - ones) :
    dualScheduleStep^[t] (ones, zeros) = (ones, zeros - t) ∧
      dualScheduleIsDual ones zeros t = false := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_⟩
    unfold dualScheduleIsDual
    rw [Function.iterate_zero, id_eq, decide_eq_false_iff_not]
    omega
  | succ k ih =>
    have hk : k ≤ zeros - ones := Nat.le_of_succ_le ht
    have ⟨hiter, _⟩ := ih hk
    have hstep : dualScheduleStep^[k + 1] (ones, zeros) = (ones, zeros - (k + 1)) := by
      rw [Function.iterate_succ_apply', hiter]
      unfold dualScheduleStep
      have hnotlt : ¬ (zeros - k < ones) := by omega
      simp only [hnotlt, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    refine ⟨hstep, ?_⟩
    unfold dualScheduleIsDual
    rw [hstep]
    simp only [decide_eq_false_iff_not, not_lt]
    omega

/-- After `zeros - ones + 1` direct steps (when `0 < ones ≤ zeros`), the counters stand at
`(ones, ones - 1)`. -/
lemma dualSchedule_after_direct_phase {ones zeros : ℕ} (hpos : 0 < ones) (hle : ones ≤ zeros) :
    dualScheduleStep^[zeros - ones + 1] (ones, zeros) = (ones, ones - 1) := by
  rw [Function.iterate_succ_apply', (dualSchedule_direct_phase hle le_rfl).1]
  unfold dualScheduleStep
  have hnotlt : ¬ (zeros - (zeros - ones) < ones) := by omega
  simp only [hnotlt, ↓reduceIte]
  exact Prod.ext rfl (by omega)

/-- Alternating phase (`main.tex:264-265`): starting from `(m + 1, m)`, dual stepwise regression
strictly alternates dual (even steps `2k`) and direct (odd steps `2k + 1`) for `2m + 1` steps. -/
theorem dualSchedule_alternating_phase (m : ℕ) :
    ∀ k ≤ m,
      dualScheduleStep^[2 * k] (m + 1, m) = (m + 1 - k, m - k) ∧
        dualScheduleIsDual (m + 1) m (2 * k) = true ∧
      (k < m →
        dualScheduleStep^[2 * k + 1] (m + 1, m) = (m - k, m - k) ∧
          dualScheduleIsDual (m + 1) m (2 * k + 1) = false) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, by simp [dualScheduleIsDual], fun _ ↦ ?_⟩
    have h1 : dualScheduleStep^[1] (m + 1, m) = (m, m) := by
      simp [dualScheduleStep]
    refine ⟨h1, ?_⟩
    unfold dualScheduleIsDual
    rw [h1]
    simp
  | succ k ih =>
    intro hkm
    have hklt : k < m := Nat.lt_of_succ_le hkm
    have ⟨_, _, hodd⟩ := ih hklt.le
    have ⟨h2k1, _⟩ := hodd hklt
    have heven : dualScheduleStep^[2 * (k + 1)] (m + 1, m) = (m + 1 - (k + 1), m - (k + 1)) := by
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply', h2k1]
      unfold dualScheduleStep
      have hnotlt : ¬ (m - k < m - k) := lt_irrefl _
      simp only [hnotlt, ↓reduceIte]
      exact Prod.ext (by omega) (by omega)
    refine ⟨heven, ?_, fun hlt ↦ ?_⟩
    · unfold dualScheduleIsDual
      rw [heven]
      simp only [decide_eq_true_eq]
      omega
    · have hnext :
          dualScheduleStep^[2 * (k + 1) + 1] (m + 1, m) = (m - (k + 1), m - (k + 1)) := by
        rw [Function.iterate_succ_apply', heven]
        unfold dualScheduleStep
        have hlt' : m - (k + 1) < m + 1 - (k + 1) := by omega
        simp only [hlt', ↓reduceIte]
        exact Prod.ext (by omega) rfl
      refine ⟨hnext, ?_⟩
      unfold dualScheduleIsDual
      rw [hnext]
      simp

/-- Paper's explicit schedule example (`main.tex:265`): with `10` cool zeros and `5` cool ones,
dual stepwise regression runs `6` consecutive direct steps (`t = 0..5`) and then alternates
dual and direct on steps `6..14`. -/
theorem dualSchedule_example_ten_five :
    (∀ t < 6, dualScheduleIsDual 5 10 t = false) ∧
      (∀ k < 9, dualScheduleIsDual 5 10 (6 + k) = decide (k % 2 = 0)) := by
  constructor
  · intro t ht
    exact (dualSchedule_direct_phase (ones := 5) (zeros := 10) (by omega) (by omega)).2
  · intro k hk
    have h6 : dualScheduleStep^[6] (5, 10) = (5, 4) :=
      dualSchedule_after_direct_phase (ones := 5) (zeros := 10) (by omega) (by omega)
    have hshift : dualScheduleStep^[6 + k] (5, 10) = dualScheduleStep^[k] (5, 4) := by
      rw [add_comm, Function.iterate_add_apply, h6]
    have halt := dualSchedule_alternating_phase 4
    unfold dualScheduleIsDual
    rw [hshift]
    by_cases hev : k % 2 = 0
    · have hk2 : k = 2 * (k / 2) := by omega
      rw [hk2]
      have ⟨_, htrue, _⟩ := halt (k / 2) (by omega)
      simpa [dualScheduleIsDual, hev] using htrue
    · have hk2 : k = 2 * (k / 2) + 1 := by omega
      rw [hk2]
      have ⟨_, _, hodd⟩ := halt (k / 2) (by omega)
      have ⟨_, hfalse⟩ := hodd (by omega)
      simpa [dualScheduleIsDual, hev] using hfalse

/-! ### Exact noiseless secret recovery (`main.tex:258-266, 967-1008`) -/

/-- Exact noiseless residual and secret-tracking invariant for `stepwiseBackwardReduction`. -/
def ExactRecoveryInvariant {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (s : Fin cool → Bool) (st : StepwiseState m cool) : Prop :=
  (∀ j : Fin cool, j ∉ st.active → st.guess j = s j) ∧
    (∀ j ∈ st.active, st.guess j = false) ∧
    st.ones = (st.active.filter fun j ↦ s j = true).card ∧
    st.zeros = (st.active.filter fun j ↦ s j = false).card ∧
    st.bPrimal = fun i ↦ ∑ j ∈ st.active, A i j * boolToRealVec s j

private lemma card_filter_true_add_false {cool : ℕ} (S : Finset (Fin cool))
    (s : Fin cool → Bool) :
    (S.filter fun j ↦ s j = true).card + (S.filter fun j ↦ s j = false).card = S.card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun j : Fin cool ↦ s j = true)
  have hneg : (S.filter fun j : Fin cool ↦ ¬ s j = true) =
      S.filter fun j : Fin cool ↦ s j = false := by
    ext j; simp
  rwa [hneg] at h

private lemma exactRecoveryInvariant_init {m cool : ℕ} (A : Matrix (Fin m) (Fin cool) ℝ)
    (s : Fin cool → Bool) :
    ExactRecoveryInvariant A s
      (initStepwiseState cool (A *ᵥ boolToRealVec s) (boolHammingWeight s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact absurd (Finset.mem_univ j) hj
  · intro j _; rfl
  · rfl
  · dsimp [initStepwiseState, boolHammingWeight]
    have hpart := card_filter_true_add_false (Finset.univ : Finset (Fin cool)) s
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  · ext i
    simp [initStepwiseState, mulVec, dotProduct]

private lemma exactRecoveryInvariant_step {m cool : ℕ} {A : Matrix (Fin m) (Fin cool) ℝ}
    (hA : Function.Injective A.mulVec) (s : Fin cool → Bool) (useDualAlgo : Bool)
    {st : StepwiseState m cool} (hinv : ExactRecoveryInvariant A s st)
    (hcont : shouldContinue useDualAlgo (boolHammingWeight s) st = true) :
    ExactRecoveryInvariant A s (stepwiseStepWith activeDualTarget A useDualAlgo st) := by
  have hS : st.active.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    simp [shouldContinue, hempty] at hcont
  rcases hinv with ⟨hagree, hdisj, hones, hzeros, hb⟩
  have hXinj : Function.Injective (activeSubmatrix A st.active).mulVec :=
    activeSubmatrix_mulVec_injective hA st.active
  unfold stepwiseStepWith
  simp only [hS, ↓reduceDIte]
  by_cases hdual : useDualStep useDualAlgo st = true
  · simp only [hdual, ↓reduceIte]
    have hlt : st.zeros < st.ones := by
      simp only [useDualStep, Bool.and_eq_true, decide_eq_true_eq] at hdual
      exact hdual.1
    have hones_pos : 0 < (st.active.filter fun j ↦ s j = true).card := by omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp hones_pos
    rcases Finset.mem_filter.mp hj₁ with ⟨hj₁S, hj₁true⟩
    let cDual : st.active → ℝ := fun j ↦ 1 - boolToRealVec s j.1
    have hbDual : activeDualTarget A st = activeSubmatrix A st.active *ᵥ cDual := by
      ext i
      simp only [activeDualTarget, hb, mulVec, dotProduct, activeSubmatrix, Matrix.submatrix_apply,
        id_eq, cDual]
      rw [sum_subtype_eq_sum_mem st.active (fun j ↦ A i j * (1 - boolToRealVec s j)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    set coef := olsCoef A st.active (activeDualTarget A st)
    have hcoef : coef = cDual := by
      dsimp only [coef]
      rw [hbDual]
      exact olsCoef_eq_of_mulVec_eq hXinj cDual
    set jStar := weakestFeature st.active hS coef
    have hjmem : jStar ∈ st.active := weakestFeature_mem st.active hS coef
    have hweak := isWeakestFeature_weakestFeature st.active hS coef
    have hjStar_true : s jStar = true := by
      have hle := hweak ⟨j₁, hj₁S⟩
      rw [congrFun hcoef ⟨jStar, hjmem⟩, congrFun hcoef ⟨j₁, hj₁S⟩] at hle
      simp only [cDual, boolToRealVec, hj₁true, ↓reduceIte, sub_self, abs_zero] at hle
      have h0 : 1 - (if s jStar = true then (1 : ℝ) else 0) = 0 := abs_nonpos_iff.mp hle
      cases hval : s jStar
      · simp [hval] at h0
      · rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only at hj ⊢
      by_cases hjj : j = jStar
      · subst hjj; simp [hjStar_true]
      · rw [Function.update_of_ne hjj]
        exact hagree j fun hmem ↦ hj (Finset.mem_erase.mpr ⟨hjj, hmem⟩)
    · intro j hj
      dsimp only at hj ⊢
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      exact hdisj j (Finset.mem_erase.mp hj).2
    · dsimp only
      have hflt : ((st.active.erase jStar).filter fun j ↦ s j = true) =
          (st.active.filter fun j ↦ s j = true).erase jStar := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hjmem, hjStar_true⟩), hones]
    · dsimp only
      have hflt : ((st.active.erase jStar).filter fun j ↦ s j = false) =
          st.active.filter fun j ↦ s j = false := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hjS⟩, hsf⟩; exact ⟨hjS, hsf⟩
        · rintro ⟨hjS, hsf⟩
          refine ⟨⟨?_, hjS⟩, hsf⟩
          rintro rfl
          simp [hjStar_true] at hsf
      rw [hflt, hzeros]
    · ext i
      dsimp only
      rw [hb]
      have hsplit := Finset.add_sum_erase st.active (fun j ↦ A i j * boolToRealVec s j) hjmem
      have hterm : A i jStar * boolToRealVec s jStar = A i jStar := by
        simp [boolToRealVec, hjStar_true]
      linarith
  · simp only [hdual, Bool.false_eq_true, ↓reduceIte]
    have hzpos : 0 < (st.active.filter fun j ↦ s j = false).card := by
      have hcard_split := card_filter_true_add_false st.active s
      by_cases hu : useDualAlgo = true
      · simp only [useDualStep, hu, Bool.and_true, decide_eq_true_eq, not_lt] at hdual
        have hpos_card : 0 < st.active.card := Finset.Nonempty.card_pos hS
        omega
      · simp only [shouldContinue, hu, Bool.false_and, Bool.false_or, Bool.not_false,
          Bool.true_and, decide_eq_true_eq] at hcont
        have hle_wt : (st.active.filter fun j ↦ s j = true).card ≤ boolHammingWeight s :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hzpos
    rcases Finset.mem_filter.mp hj₀ with ⟨hj₀S, hj₀false⟩
    let cPrimal : st.active → ℝ := fun j ↦ boolToRealVec s j.1
    have hbPrimal : st.bPrimal = activeSubmatrix A st.active *ᵥ cPrimal := by
      ext i
      simp only [hb, mulVec, dotProduct, activeSubmatrix, Matrix.submatrix_apply, id_eq, cPrimal]
      rw [sum_subtype_eq_sum_mem st.active (fun j ↦ A i j * boolToRealVec s j)]
    set coef := olsCoef A st.active st.bPrimal
    have hcoef : coef = cPrimal := by
      dsimp only [coef]
      rw [hbPrimal]
      exact olsCoef_eq_of_mulVec_eq hXinj cPrimal
    set jStar := weakestFeature st.active hS coef
    have hjmem : jStar ∈ st.active := weakestFeature_mem st.active hS coef
    have hweak := isWeakestFeature_weakestFeature st.active hS coef
    have hjStar_false : s jStar = false := by
      have hle := hweak ⟨j₀, hj₀S⟩
      rw [congrFun hcoef ⟨jStar, hjmem⟩, congrFun hcoef ⟨j₀, hj₀S⟩] at hle
      simp only [cPrimal, boolToRealVec, hj₀false, Bool.false_eq_true, ↓reduceIte, abs_zero] at hle
      have h0 : (if s jStar = true then (1 : ℝ) else 0) = 0 := abs_nonpos_iff.mp hle
      cases hval : s jStar
      · rfl
      · simp [hval] at h0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only at hj ⊢
      by_cases hjj : j = jStar
      · subst hjj
        rw [hdisj jStar hjmem, hjStar_false]
      · exact hagree j fun hmem ↦ hj (Finset.mem_erase.mpr ⟨hjj, hmem⟩)
    · intro j hj
      exact hdisj j (Finset.mem_erase.mp hj).2
    · dsimp only
      have hflt : ((st.active.erase jStar).filter fun j ↦ s j = true) =
          st.active.filter fun j ↦ s j = true := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hjS⟩, hst⟩; exact ⟨hjS, hst⟩
        · rintro ⟨hjS, hst⟩
          refine ⟨⟨?_, hjS⟩, hst⟩
          rintro rfl
          simp [hjStar_false] at hst
      rw [hflt, hones]
    · dsimp only
      have hflt : ((st.active.erase jStar).filter fun j ↦ s j = false) =
          (st.active.filter fun j ↦ s j = false).erase jStar := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hjmem, hjStar_false⟩), hzeros]
    · ext i
      dsimp only
      rw [hb]
      have hsplit := Finset.add_sum_erase st.active (fun j ↦ A i j * boolToRealVec s j) hjmem
      have hterm : A i jStar * boolToRealVec s jStar = 0 := by
        simp [boolToRealVec, hjStar_false]
      linarith

private lemma exactRecoveryInvariant_loop {m cool : ℕ} {A : Matrix (Fin m) (Fin cool) ℝ}
    (hA : Function.Injective A.mulVec) (s : Fin cool → Bool) (useDualAlgo : Bool)
    (st : StepwiseState m cool) (hinv : ExactRecoveryInvariant A s st) :
    let fin := stepwiseLoopWith activeDualTarget A (boolHammingWeight s) useDualAlgo st
    ExactRecoveryInvariant A s fin ∧
      shouldContinue useDualAlgo (boolHammingWeight s) fin = false := by
  unfold stepwiseLoopWith
  by_cases hcont : shouldContinue useDualAlgo (boolHammingWeight s) st = true
  · simp only [hcont, ↓reduceDIte]
    exact exactRecoveryInvariant_loop hA s useDualAlgo _
      (exactRecoveryInvariant_step hA s useDualAlgo hinv hcont)
  · simp only [hcont, Bool.false_eq_true, ↓reduceDIte]
    exact ⟨hinv, trivial⟩
termination_by st.active.card
decreasing_by
  exact stepwiseStepWith_active_card_lt activeDualTarget A (boolHammingWeight s) useDualAlgo hcont

/-- **Exact Noiseless Recovery Theorem for Algorithm 1** (`main.tex:258-266, 967-1008`):
if `A : Matrix (Fin m) (Fin cool) ℝ` has full column rank (`Function.Injective A.mulVec`) and
`bCool = A *ᵥ boolToRealVec s`, then BOTH direct (`useDualAlgo = false`) and active-column dual
(`useDualAlgo = true`) stepwise regression recover the exact secret `s`. -/
theorem stepwiseBackwardReduction_recovers_exact {m cool : ℕ} {A : Matrix (Fin m) (Fin cool) ℝ}
    (hA : Function.Injective A.mulVec) (s : Fin cool → Bool) (useDualAlgo : Bool) :
    stepwiseBackwardReduction A (A *ᵥ boolToRealVec s) (boolHammingWeight s) useDualAlgo = s := by
  unfold stepwiseBackwardReduction finalizeGuess
  have ⟨⟨hagree, _, _, _, _⟩, hstop⟩ := exactRecoveryInvariant_loop hA s useDualAlgo
    (initStepwiseState cool (A *ᵥ boolToRealVec s) (boolHammingWeight s))
    (exactRecoveryInvariant_init A s)
  set fin := stepwiseLoopWith activeDualTarget A (boolHammingWeight s) useDualAlgo
    (initStepwiseState cool (A *ᵥ boolToRealVec s) (boolHammingWeight s))
  cases useDualAlgo with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [shouldContinue, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
      decide_eq_false_iff_not, not_lt, Nat.le_zero, Finset.card_eq_zero] at hstop
    ext j
    exact hagree j (by simp [hstop])
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    simp only [shouldContinue, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
      decide_eq_false_iff_not, not_lt] at hstop
    have hfg : ∀ j, fin.guess j = false := fun j ↦ by
      have h := stepwiseLoopWith_guess_of_direct activeDualTarget A (boolHammingWeight s)
        (initStepwiseState cool (A *ᵥ boolToRealVec s) (boolHammingWeight s))
      exact congrFun h j
    have hsub : (Finset.univ.filter fun j : Fin cool ↦ s j = true) ⊆ fin.active := by
      intro j hj
      by_contra hnot
      have h1 : s j = true := (Finset.mem_filter.mp hj).2
      have h2 : fin.guess j = s j := hagree j hnot
      rw [hfg j, h1] at h2
      cases h2
    have heq_set : (Finset.univ.filter fun j : Fin cool ↦ s j = true) = fin.active :=
      Finset.eq_of_subset_of_card_le hsub hstop
    ext j
    rw [hfg j, Bool.false_or]
    by_cases hj : j ∈ fin.active
    · rw [decide_eq_true hj]
      rw [← heq_set] at hj
      exact (Finset.mem_filter.mp hj).2.symm
    · rw [decide_eq_false hj]
      exact (hagree j hj).symm.trans (hfg j) |> Eq.symm

/-- Centered integer lift from `ZMod q` to `ℤ` in `(-q/2, q/2]` (`main.tex:853`). -/
def centeredLift {q : ℕ} (x : ZMod q) : ℤ :=
  if 2 * x.val ≤ q then (x.val : ℤ) else (x.val : ℤ) - (q : ℤ)

/-- When an integer `z` satisfies `-q < 2 * z ≤ q` (no modular wraparound),
`centeredLift (z : ZMod q) = z`. -/
theorem centeredLift_intCast_eq {q : ℕ} (hq : 0 < q) {z : ℤ}
    (hlo : -(q : ℤ) < 2 * z) (hhi : 2 * z ≤ (q : ℤ)) :
    centeredLift (z : ZMod q) = z := by
  have : NeZero q := ⟨hq.ne'⟩
  unfold centeredLift
  by_cases hz : 0 ≤ z
  · have hlt : z < (q : ℤ) := by omega
    have hval : ((z : ZMod q).val : ℤ) = z := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hz hlt]
    have hcond : 2 * (z : ZMod q).val ≤ q := by omega
    simp only [hcond, ↓reduceIte, hval]
  · have hpos : 0 ≤ z + (q : ℤ) := by omega
    have hlt : z + (q : ℤ) < (q : ℤ) := by omega
    have hval : ((z : ZMod q).val : ℤ) = z + (q : ℤ) := by
      rw [ZMod.val_intCast]
      have hmod : z % (q : ℤ) = (z + (q : ℤ)) % (q : ℤ) := by
        rw [Int.add_emod_right]
      rw [hmod, Int.emod_eq_of_lt hpos hlt]
    have hcond : ¬ 2 * (z : ZMod q).val ≤ q := by omega
    simp only [hcond, ↓reduceIte, hval]
    ring

/-- Modular no-wraparound corollary: if centered modular LWE samples `(A_int, b_mod)` over `ZMod q`
satisfy `-q < 2 * (A_int *ᵥ s_int) i ≤ q` (no wraparound mod `q`) and `A_int` has full column rank
over `ℝ`, then `stepwiseBackwardReduction` recovers `s` exactly from `centeredLift ∘ b_mod`. -/
theorem stepwiseBackwardReduction_recovers_modular_no_wrap {m cool q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin cool) ℤ) (s : Fin cool → Bool) (useDualAlgo : Bool)
    (hA : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec)
    (hnowrap : ∀ i : Fin m,
      -(q : ℤ) < 2 * (A *ᵥ fun j ↦ if s j then (1 : ℤ) else 0) i ∧
      2 * (A *ᵥ fun j ↦ if s j then (1 : ℤ) else 0) i ≤ (q : ℤ)) :
    let bMod : Fin m → ZMod q :=
      (A.map (Int.cast : ℤ → ZMod q)) *ᵥ (fun j ↦ if s j then (1 : ZMod q) else 0)
    stepwiseBackwardReduction (A.map (Int.cast : ℤ → ℝ))
      (fun i ↦ (centeredLift (bMod i) : ℝ)) (boolHammingWeight s) useDualAlgo = s := by
  intro bMod
  have hbEq : (fun i ↦ (centeredLift (bMod i) : ℝ)) =
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ boolToRealVec s := by
    ext i
    have hmod_eq : bMod i = (((A *ᵥ fun j ↦ if s j then (1 : ℤ) else 0) i : ℤ) : ZMod q) := by
      simp only [bMod, mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases s j <;> simp
    rw [hmod_eq, centeredLift_intCast_eq hq (hnowrap i).1 (hnowrap i).2]
    simp only [mulVec, dotProduct, Matrix.map_apply, boolToRealVec, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases s j <;> simp
  rw [hbEq]
  exact stepwiseBackwardReduction_recovers_exact hA s useDualAlgo

/-! ### Counterexample to literal all-column Line 982 & non-vacuity witness (`main.tex:982`) -/

/-- Concrete `4 × 4` lower-unitriangular matrix (`det = 1`) witnessing both non-vacuity of
`stepwiseBackwardReduction_recovers_exact` and failure of the literal all-column dual residual
in Algorithm 1 line 982 (`main.tex:982`). -/
def counterexampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![-1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]

/-- Binary secret `s = (0, 0, 1, 1)` of Hamming weight `2` for the `4 × 4` counterexample. -/
def counterexampleSecret : Fin 4 → Bool :=
  ![false, false, true, true]

/-- `counterexampleMatrix` has full column rank
(`Function.Injective counterexampleMatrix.mulVec`). -/
theorem counterexampleMatrix_mulVec_injective :
    Function.Injective counterexampleMatrix.mulVec := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [counterexampleMatrix, mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  ext i
  fin_cases i <;> dsimp <;> linarith

/-- **Counterexample to literal all-column Algorithm 1 line 982 (`main.tex:982`) & non-vacuity
witness**: on the noiseless invertible `4 × 4` system `(counterexampleMatrix, counterexampleSecret)`
(`det = 1`, `h_cool = 2`), active-column `stepwiseBackwardReduction` recovers `counterexampleSecret`
exactly, whereas the literal all-column dual target `A *ᵥ 1 - b_primal` (`main.tex:982`) selects
coordinate `1` (`s 1 = false`) as a `1`-bit at Step 2 and outputs `g 1 = true ≠ false = s 1`. -/
theorem allCol_dual_stepwise_counterexample :
    Function.Injective counterexampleMatrix.mulVec ∧
      boolHammingWeight counterexampleSecret = 2 ∧
      stepwiseBackwardReduction counterexampleMatrix
        (counterexampleMatrix *ᵥ boolToRealVec counterexampleSecret) 2 true =
        counterexampleSecret ∧
      stepwiseBackwardReductionAllCol counterexampleMatrix
        (counterexampleMatrix *ᵥ boolToRealVec counterexampleSecret) 2 true 1 = true ∧
      counterexampleSecret 1 = false ∧
      stepwiseBackwardReductionAllCol counterexampleMatrix
        (counterexampleMatrix *ᵥ boolToRealVec counterexampleSecret) 2 true ≠
        counterexampleSecret := by
  have hA := counterexampleMatrix_mulVec_injective
  have hwt : boolHammingWeight counterexampleSecret = 2 := by decide
  have hrec : stepwiseBackwardReduction counterexampleMatrix
      (counterexampleMatrix *ᵥ boolToRealVec counterexampleSecret) 2 true =
      counterexampleSecret := by
    rw [← hwt]
    exact stepwiseBackwardReduction_recovers_exact hA counterexampleSecret true
  -- Trace Steps 1 and 2 of the literal all-column algorithm.
  set b0 := counterexampleMatrix *ᵥ boolToRealVec counterexampleSecret
  set st0 : StepwiseState 4 4 := initStepwiseState 4 b0 2
  have hcont0 : shouldContinue true 2 st0 = true := by decide
  have hS0 : st0.active.Nonempty := Finset.univ_nonempty
  have hdual0 : useDualStep true st0 = false := by decide
  have hb0_sub : b0 = activeSubmatrix counterexampleMatrix st0.active *ᵥ
      (fun j : st0.active ↦ boolToRealVec counterexampleSecret j.1) := by
    ext i
    simp only [b0, mulVec, dotProduct, activeSubmatrix, Matrix.submatrix_apply, id_eq, st0,
      initStepwiseState]
    symm
    exact sum_subtype_eq_sum_mem (Finset.univ : Finset (Fin 4))
      (fun j ↦ counterexampleMatrix i j * boolToRealVec counterexampleSecret j)
  have hcoef0 : olsCoef counterexampleMatrix st0.active b0 =
      fun j : st0.active ↦ boolToRealVec counterexampleSecret j.1 := by
    rw [hb0_sub]
    exact olsCoef_eq_of_mulVec_eq (activeSubmatrix_mulVec_injective hA st0.active) _
  have hj0 : weakestFeature st0.active hS0
      (olsCoef counterexampleMatrix st0.active st0.bPrimal) = 0 := by
    apply le_antisymm
    · have h0weak : IsWeakestFeature (olsCoef counterexampleMatrix st0.active st0.bPrimal)
          ⟨0, Finset.mem_univ 0⟩ := by
        intro k
        change |olsCoef counterexampleMatrix st0.active b0 ⟨0, Finset.mem_univ 0⟩| ≤
          |olsCoef counterexampleMatrix st0.active b0 k|
        rw [hcoef0]
        simp [boolToRealVec, counterexampleSecret]
      exact weakestFeature_le_of_isWeakest st0.active hS0 _ h0weak
    · exact Fin.zero_le _
  set st1 := stepwiseStepWith allColDualTarget counterexampleMatrix true st0
  have hst1_eq : st1 =
      { guess := fun _ ↦ false
        active := (Finset.univ : Finset (Fin 4)).erase 0
        bPrimal := b0
        ones := 2
        zeros := 1 } := by
    simp only [st1, stepwiseStepWith, hS0, ↓reduceDIte, hdual0, Bool.false_eq_true, ↓reduceIte]
    rw [hj0]
    rfl
  have hcont1 : shouldContinue true 2 st1 = true := by
    rw [hst1_eq]; decide
  have hS1 : st1.active.Nonempty := by
    rw [hst1_eq]; exact ⟨1, by decide⟩
  have hdual1 : useDualStep true st1 = true := by
    rw [hst1_eq]; decide
  have hbDual1_val : allColDualTarget counterexampleMatrix st1 = ![1, 0, 1, 1] := by
    ext i
    rw [hst1_eq]
    fin_cases i <;>
      simp [allColDualTarget, b0, counterexampleMatrix, boolToRealVec, counterexampleSecret,
        dotProduct, Fin.sum_univ_four]
  have hcoef1_val : olsCoef counterexampleMatrix st1.active
      (allColDualTarget counterexampleMatrix st1) =
      fun j : st1.active ↦ if j.1 = 1 then 0 else 1 := by
    have hX1 := activeSubmatrix_mulVec_injective hA st1.active
    let c1 : st1.active → ℝ := fun j ↦ if j.1 = 1 then 0 else 1
    have hmin : ∀ z : st1.active → ℝ,
        ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
            (allColDualTarget counterexampleMatrix st1 -
              activeSubmatrix counterexampleMatrix st1.active *ᵥ c1)‖ ≤
          ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
            (allColDualTarget counterexampleMatrix st1 -
              activeSubmatrix counterexampleMatrix st1.active *ᵥ z)‖ := by
      intro z
      have hsq :
          ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (allColDualTarget counterexampleMatrix st1 -
                activeSubmatrix counterexampleMatrix st1.active *ᵥ c1)‖ ^ 2 ≤
            ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (allColDualTarget counterexampleMatrix st1 -
                activeSubmatrix counterexampleMatrix st1.active *ᵥ z)‖ ^ 2 := by
        have hnorm4 : ∀ v : Fin 4 → ℝ,
            ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm v‖ ^ 2 =
              v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
          intro v
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
          rfl
        have hsum_eval : ∀ v : st1.active → ℝ,
            (activeSubmatrix counterexampleMatrix st1.active *ᵥ v) 0 = 0 ∧
            (activeSubmatrix counterexampleMatrix st1.active *ᵥ v) 1 =
              v ⟨1, by rw [hst1_eq]; decide⟩ ∧
            (activeSubmatrix counterexampleMatrix st1.active *ᵥ v) 2 =
              v ⟨2, by rw [hst1_eq]; decide⟩ ∧
            (activeSubmatrix counterexampleMatrix st1.active *ᵥ v) 3 =
              v ⟨3, by rw [hst1_eq]; decide⟩ := by
          intro v
          have hmem : ∀ i : Fin 4,
              (activeSubmatrix counterexampleMatrix st1.active *ᵥ v) i =
                counterexampleMatrix i 1 * v ⟨1, by rw [hst1_eq]; decide⟩ +
                counterexampleMatrix i 2 * v ⟨2, by rw [hst1_eq]; decide⟩ +
                counterexampleMatrix i 3 * v ⟨3, by rw [hst1_eq]; decide⟩ := by
            intro i
            simp only [mulVec, dotProduct, activeSubmatrix, Matrix.submatrix_apply, id_eq]
            have hS1_list : st1.active.attach =
                {⟨1, by rw [hst1_eq]; decide⟩, ⟨2, by rw [hst1_eq]; decide⟩,
                  ⟨3, by rw [hst1_eq]; decide⟩} := by
              ext ⟨x, hx⟩
              rw [hst1_eq] at hx
              simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
                Subtype.mk.injEq, true_iff]
              fin_cases x
              · simp at hx
              · left; rfl
              · right; left; rfl
              · right; right; rfl
            change ∑ j ∈ Finset.univ, counterexampleMatrix i j.1 * v j = _
            rw [Finset.univ_eq_attach, hS1_list]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
            ring
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hmem 0]; simp [counterexampleMatrix]
          · rw [hmem 1]; simp [counterexampleMatrix]
          · rw [hmem 2]; simp [counterexampleMatrix]
          · rw [hmem 3]; simp [counterexampleMatrix]
        have hc1_eval := hsum_eval c1
        have hz_eval := hsum_eval z
        rw [hnorm4, hnorm4]
        simp only [Pi.sub_apply, hbDual1_val, hc1_eval, hz_eval, c1,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
        nlinarith [sq_nonneg (z ⟨1, by rw [hst1_eq]; decide⟩),
          sq_nonneg (1 - z ⟨2, by rw [hst1_eq]; decide⟩),
          sq_nonneg (1 - z ⟨3, by rw [hst1_eq]; decide⟩)]
      have hn1 : 0 ≤ ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (allColDualTarget counterexampleMatrix st1 -
            activeSubmatrix counterexampleMatrix st1.active *ᵥ c1)‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (allColDualTarget counterexampleMatrix st1 -
            activeSubmatrix counterexampleMatrix st1.active *ᵥ z)‖ := norm_nonneg _
      nlinarith
    exact ((olsCoef_unique_minimizer hX1 _ c1).mp hmin).symm
  have hj1 : weakestFeature st1.active hS1
      (olsCoef counterexampleMatrix st1.active
        (allColDualTarget counterexampleMatrix st1)) = 1 := by
    have hweak := isWeakestFeature_weakestFeature st1.active hS1
      (olsCoef counterexampleMatrix st1.active (allColDualTarget counterexampleMatrix st1))
    have hle := hweak ⟨1, by rw [hst1_eq]; decide⟩
    rw [congrFun hcoef1_val _, congrFun hcoef1_val ⟨1, by rw [hst1_eq]; decide⟩] at hle
    simp only [↓reduceIte, abs_zero] at hle
    by_contra hne
    simp only [hne, ↓reduceIte] at hle
    norm_num at hle
  set st2 := stepwiseStepWith allColDualTarget counterexampleMatrix true st1
  have hst2_g1 : st2.guess 1 = true := by
    simp only [st2, stepwiseStepWith, hS1, ↓reduceDIte, hdual1, ↓reduceIte, hj1,
      Function.update_self]
  have hall_g1 : stepwiseBackwardReductionAllCol counterexampleMatrix b0 2 true 1 = true := by
    unfold stepwiseBackwardReductionAllCol finalizeGuess
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hunroll0 :
        stepwiseLoopWith allColDualTarget counterexampleMatrix 2 true st0 =
          stepwiseLoopWith allColDualTarget counterexampleMatrix 2 true st1 := by
      conv_lhs => unfold stepwiseLoopWith
      simp only [hcont0, ↓reduceDIte]
      rfl
    have hunroll1 :
        stepwiseLoopWith allColDualTarget counterexampleMatrix 2 true st1 =
          stepwiseLoopWith allColDualTarget counterexampleMatrix 2 true st2 := by
      conv_lhs => unfold stepwiseLoopWith
      simp only [hcont1, ↓reduceDIte]
      rfl
    rw [hunroll0, hunroll1]
    exact stepwiseLoopWith_guess_mono allColDualTarget counterexampleMatrix 2 true 1 st2 hst2_g1
  have hs1 : counterexampleSecret 1 = false := rfl
  refine ⟨hA, hwt, hrec, hall_g1, hs1, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  rw [hall_g1, hs1] at h1
  cases h1

end Papers.arxiv_2604_03903
