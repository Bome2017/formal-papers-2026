module

/- Source paper attribution (adapted work):
   Adapted from: Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard,
   "Blind error estimation for CUR approximation", arXiv:2609.23810 (2026),
   https://arxiv.org/abs/2609.23810. Copyright (c) 2026 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.GameTheory.ZeroSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Worst-Case Adaptive Column-Query Lower Bound for Blind CUR Error Estimation

This module formalizes the worst-case query-complexity lower bound for blind CUR Frobenius-error
estimation from Section 4.1 (`Worst-case`) of Lazzarino, Pearce, and Pritchard:

1. **Yao's minimax principle**:
   - `Matrix.BlindCUR.yao_minimax_eq`: exact minimax equality between the infimum worst-case
     expected cost over mixed algorithms and the supremum minimum distributional cost over input
     distributions for any finite nonempty algorithm and input classes.
   - `Matrix.BlindCUR.yao_minimax_exists_det_measure`, `Matrix.BlindCUR.yao_minimax_le_measure`,
     and `Matrix.BlindCUR.yao_minimax_set_le`: measure-theoretic deterministic-seed extraction and
     expected-success upper-bound transfer on arbitrary probability spaces `(Ω, μ)`.
2. **Adversarial block-matrix family and CUR residual structure**:
   - `Matrix.BlindCUR.worstCaseMatrix`: the `(mBar + 1) × (nBar + d)` block family `A^(0)` and
     `A^(j)` built via `Matrix.fromBlocks`, together with the trailing column index set
     `Matrix.BlindCUR.targetColSet`.
   - `Matrix.BlindCUR.pinvCurApprox_worstCaseMatrix`: proves that for any row and column selectors
     supported on the leading `mBar × nBar` block, all matrices in the family share identical CUR
     skeletons and their exact `Matrix.pinvCurApprox` residuals inherit the same block structure.
   - `Matrix.BlindCUR.frobenius_norm_sq_worstCaseMatrix_none` and
     `Matrix.BlindCUR.frobenius_norm_sq_worstCaseMatrix_some`: exact squared Frobenius-norm
     identities `‖F_L‖^2` and `‖F_L‖^2 + h^2`.
3. **Adaptive column-query lower bound**:
   - `QueryComplexity.DTree.queriedSet`, `QueryComplexity.DTree.card_queriedSet_le_cost`, and
     `QueryComplexity.DTree.eval_eq_of_eqOn_queriedSet`: set of queried indices of a deterministic
     decision tree and path-indistinguishability on inputs agreeing on the queried set.
   - `Matrix.BlindCUR.isDeltaApprox` and `Matrix.BlindCUR.disjoint_deltaApprox_intervals`:
     multiplicative `δ`-approximation predicate and disjointness of the two target intervals when
     `h^2 > (δ^2 - 1) * ε_L^2`.
   - `Matrix.BlindCUR.worstCase_adaptive_column_query_lower_bound`,
     `Matrix.BlindCUR.worstCase_pinvCurApprox_lower_bound`,
     `Matrix.BlindCUR.worstCase_linear_query_lb`, and
     `Matrix.BlindCUR.exists_worstCase_joint_witness`: impossibility of `(q : ℝ) < (2 * π - 1) * d`
     queries, linear `Ω(d)` query lower bound, and a concrete joint intended-domain witness.

## Main declarations

- `QueryComplexity.DTree.queriedSet`, `QueryComplexity.DTree.card_queriedSet_le_cost`,
  `QueryComplexity.DTree.eval_eq_of_eqOn_queriedSet`
- `Matrix.BlindCUR.yao_minimax_eq`, `Matrix.BlindCUR.yao_minimax_exists_det_measure`,
  `Matrix.BlindCUR.yao_minimax_le_measure`, `Matrix.BlindCUR.yao_minimax_set_le`
- `Matrix.BlindCUR.worstCaseMatrix`, `Matrix.BlindCUR.targetColSet`,
  `Matrix.BlindCUR.pinvCurApprox_worstCaseMatrix`,
  `Matrix.BlindCUR.frobenius_norm_sq_worstCaseMatrix_none`,
  `Matrix.BlindCUR.frobenius_norm_sq_worstCaseMatrix_some`
- `Matrix.BlindCUR.isDeltaApprox`, `Matrix.BlindCUR.disjoint_deltaApprox_intervals`,
  `Matrix.BlindCUR.worstCase_residual_oracle_lower_bound`,
  `Matrix.BlindCUR.worstCase_adaptive_column_query_lower_bound`,
  `Matrix.BlindCUR.worstCase_pinvCurApprox_lower_bound`,
  `Matrix.BlindCUR.worstCase_linear_query_lb`,
  `Matrix.BlindCUR.worstCase_pinvCurApprox_linear_query_lb`,
  `Matrix.BlindCUR.exists_worstCase_joint_witness`

## Source correspondence

Anchored to `sections/blindcur_analysis_revision.tex` (`Worst-case` paragraph, lines 207–445):

- Lemma (`Yao's minimax principle`): `Matrix.BlindCUR.yao_minimax_eq`,
  `Matrix.BlindCUR.yao_minimax_exists_det_measure`, `Matrix.BlindCUR.yao_minimax_le_measure`,
  `Matrix.BlindCUR.yao_minimax_set_le`.
- Theorem (Worst-case adaptive column-query lower bound): `Matrix.BlindCUR.worstCaseMatrix`,
  `Matrix.BlindCUR.targetColSet`, `Matrix.BlindCUR.pinvCurApprox_worstCaseMatrix`,
  `Matrix.BlindCUR.frobenius_norm_sq_worstCaseMatrix_none`,
  `Matrix.BlindCUR.frobenius_norm_sq_worstCaseMatrix_some`,
  `QueryComplexity.DTree.queriedSet`, `QueryComplexity.DTree.card_queriedSet_le_cost`,
  `QueryComplexity.DTree.eval_eq_of_eqOn_queriedSet`, `Matrix.BlindCUR.isDeltaApprox`,
  `Matrix.BlindCUR.disjoint_deltaApprox_intervals`,
  `Matrix.BlindCUR.worstCase_residual_oracle_lower_bound`,
  `Matrix.BlindCUR.worstCase_adaptive_column_query_lower_bound`,
  `Matrix.BlindCUR.worstCase_pinvCurApprox_lower_bound`,
  `Matrix.BlindCUR.worstCase_linear_query_lb`,
  `Matrix.BlindCUR.worstCase_pinvCurApprox_linear_query_lb`,
  `Matrix.BlindCUR.exists_worstCase_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace QueryComplexity

section DTreeQueriedSet

variable {I A O : Type*} [DecidableEq I]

/-- Finite set of oracle indices queried by a deterministic decision tree `T` along the execution
path on oracle `x`. -/
def DTree.queriedSet : DTree I A O → (I → A) → Finset I
  | .leaf _, _ => ∅
  | .node i k, x => insert i ((k (x i)).queriedSet x)

/-- Definitional unfolding of `QueryComplexity.DTree.queriedSet`. -/
lemma DTree.queriedSet_def (tree : DTree I A O) (x : I → A) :
    tree.queriedSet x =
      match tree with
      | .leaf _ => ∅
      | .node i k => insert i ((k (x i)).queriedSet x) := by
  cases tree <;> rfl

/-- A leaf decision tree queries no indices. -/
@[simp, grind =]
lemma DTree.queriedSet_leaf (o : O) (x : I → A) :
    (DTree.leaf o : DTree I A O).queriedSet x = ∅ :=
  rfl

/-- An internal decision tree node queries its root index together with the indices queried along
the branch selected by `x i`. -/
@[simp, grind =]
lemma DTree.queriedSet_node (i : I) (k : A → DTree I A O) (x : I → A) :
    (DTree.node i k).queriedSet x = insert i ((k (x i)).queriedSet x) :=
  rfl

/-- The number of distinct indices queried by `T` on input `x` is at most its path query cost. -/
theorem DTree.card_queriedSet_le_cost (tree : DTree I A O) (x : I → A) :
    (tree.queriedSet x).card ≤ tree.cost x := by
  induction tree with
  | leaf o => simp [DTree.cost_leaf]
  | node i k ih =>
      rw [DTree.queriedSet_node, DTree.cost_node]
      exact (Finset.card_insert_le i ((k (x i)).queriedSet x)).trans
        (Nat.add_le_add_right (ih (x i)) 1 |>.trans_eq (Nat.add_comm _ 1))

/-- If two input oracles `x` and `y` agree on all indices queried by `T` along `x`, then `T`
evaluates to the same output on `x` and `y`. -/
theorem DTree.eval_eq_of_eqOn_queriedSet (tree : DTree I A O) {x y : I → A}
    (h : ∀ i ∈ tree.queriedSet x, x i = y i) :
    tree.eval x = tree.eval y := by
  induction tree with
  | leaf o => simp [DTree.eval_leaf]
  | node i k ih =>
      rw [DTree.queriedSet_node] at h
      have hxi : x i = y i := h i (Finset.mem_insert_self i _)
      have hsub : ∀ j ∈ (k (x i)).queriedSet x, x j = y j :=
        fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      rw [DTree.eval_node, DTree.eval_node, ← hxi]
      exact ih (x i) hsub

end DTreeQueriedSet

end QueryComplexity

namespace Matrix.BlindCUR

open scoped Matrix.Norms.Frobenius

/-! ### 1. Yao's minimax principle -/

section YaoMinimax

/-- **Yao's minimax principle** for finite nonempty deterministic algorithm classes `Alg` and finite
nonempty input classes `Mat`: the infimum over mixed algorithms of the worst-case expected cost
equals the supremum over input distributions of the minimum distributional cost. -/
theorem yao_minimax_eq {Alg Mat : Type*} [Fintype Alg] [Nonempty Alg]
    [Fintype Mat] [Nonempty Mat] (c : Alg → Mat → ℝ) :
    sInf ((fun p : Convexity.StdSimplex ℝ Alg ↦
      QueryComplexity.worstCaseExpectedCost c p.weights) '' Set.univ) =
    sSup ((fun μ : Convexity.StdSimplex ℝ Mat ↦
      QueryComplexity.minDistCost c μ.weights) '' Set.univ) := by
  have hmax :
      GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff c) =
        sSup ((fun μ : Convexity.StdSimplex ℝ Mat ↦
          QueryComplexity.minDistCost c μ.weights) '' Set.univ) := by
    rw [GameTheory.maximinValue_def]
    congr 1
    ext v
    have hpt : ∀ μ : Convexity.StdSimplex ℝ Mat,
        sInf ((fun p ↦ GameTheory.matrixBilinearPayoff c p μ) '' Set.univ) =
          QueryComplexity.minDistCost c μ.weights := by
      intro μ
      rw [GameTheory.sInf_matrixBilinearPayoff_eq_inf', QueryComplexity.minDistCost_def]
      congr 1
      ext i
      rw [QueryComplexity.distCost_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp only [Set.mem_image, Set.mem_univ, true_and, hpt]
  have hmin :
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff c) =
        sInf ((fun p : Convexity.StdSimplex ℝ Alg ↦
          QueryComplexity.worstCaseExpectedCost c p.weights) '' Set.univ) := by
    rw [GameTheory.minimaxValue_def]
    congr 1
    ext v
    have hpt : ∀ p : Convexity.StdSimplex ℝ Alg,
        sSup ((fun μ ↦ GameTheory.matrixBilinearPayoff c p μ) '' Set.univ) =
          QueryComplexity.worstCaseExpectedCost c p.weights := by
      intro p
      rw [GameTheory.sSup_matrixBilinearPayoff_eq_sup', QueryComplexity.worstCaseExpectedCost_def,
        QueryComplexity.expectedCost_def]
    simp only [Set.mem_image, Set.mem_univ, true_and, hpt]
  rw [← hmin, ← hmax]
  exact (GameTheory.vonNeumann_minimax c).symm

/-- **Deterministic-seed extraction** for Yao's minimax principle on an arbitrary probability space
`(Ω, μ)`: if every input `k` in a finite nonempty family `Mat` has expected success at least `π`
under `μ`, then for any probability vector `d` on `Mat` there exists an outcome `ω ∈ Ω` whose
`d`-weighted success is at least `π`. -/
theorem yao_minimax_exists_det_measure {Ω Mat : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    [Fintype Mat] {d : Mat → ℝ} (hd : QueryComplexity.IsProbVec d)
    (succ : Ω → Mat → ℝ) (h_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ succ ω k) μ)
    {π : ℝ} (h_lb : ∀ k : Mat, π ≤ ∫ ω, succ ω k ∂μ) :
    ∃ ω : Ω, π ≤ ∑ k, d k * succ ω k := by
  let F : Ω → ℝ := fun ω ↦ ∑ k, d k * succ ω k
  have hF_int : MeasureTheory.Integrable F μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (h_int k).const_mul (d k)
  have hF_eq : ∫ ω, F ω ∂μ = ∑ k, d k * ∫ ω, succ ω k ∂μ := by
    simp only [F]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (h_int k).const_mul (d k)]
    exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul (d k) (fun ω ↦ succ ω k)
  have hπ_le : π ≤ ∫ ω, F ω ∂μ := by
    rw [hF_eq]
    calc π = (∑ k, d k) * π := by rw [hd.sum_eq_one, one_mul]
      _ = ∑ k, d k * π := Finset.sum_mul Finset.univ d π
      _ ≤ ∑ k, d k * ∫ ω, succ ω k ∂μ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (h_lb k) (hd.nonneg k)
  by_contra! hlt
  let g : Ω → ℝ := fun ω ↦ π - F ω
  have hg_nonneg : 0 ≤ g := fun ω ↦ (sub_pos.mpr (hlt ω)).le
  have hg_int : MeasureTheory.Integrable g μ :=
    (MeasureTheory.integrable_const π).sub hF_int
  have hg_supp : Function.support g = Set.univ := by
    ext ω
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true, g]
    exact (sub_pos.mpr (hlt ω)).ne'
  have hg_pos : 0 < ∫ ω, g ω ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg hg_int, hg_supp,
      MeasureTheory.measure_univ]
    simp
  have hg_eval : ∫ ω, g ω ∂μ = π - ∫ ω, F ω ∂μ := by
    simp only [g]
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const π) hF_int,
      MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul]
  linarith

/-- **Yao's minimax upper-bound transfer** on an arbitrary probability space `(Ω, μ)`: if every
deterministic realization `ω` achieves `d`-weighted success at most `B`, then the worst-case
expected success across `Mat` cannot exceed `B` (so if `∀ k, π ≤ ∫ ω, succ ω k ∂μ`, then
`π ≤ B`). -/
theorem yao_minimax_le_measure {Ω Mat : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    [Fintype Mat] {d : Mat → ℝ} (hd : QueryComplexity.IsProbVec d)
    (succ : Ω → Mat → ℝ) (h_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ succ ω k) μ)
    {B π : ℝ} (h_ub : ∀ ω, ∑ k, d k * succ ω k ≤ B)
    (h_lb : ∀ k : Mat, π ≤ ∫ ω, succ ω k ∂μ) :
    π ≤ B := by
  obtain ⟨ω, hω⟩ := yao_minimax_exists_det_measure μ hd succ h_int h_lb
  exact hω.trans (h_ub ω)

/-- Specialization of `Matrix.BlindCUR.yao_minimax_le_measure` to measurable event indicators
`E : Mat → Set Ω`, using `μ.real (E k)` directly. -/
theorem yao_minimax_set_le {Ω Mat : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    [Fintype Mat] {d : Mat → ℝ} (hd : QueryComplexity.IsProbVec d)
    (E : Mat → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    {B π : ℝ} (h_ub : ∀ ω, ∑ k, d k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω ≤ B)
    (h_lb : ∀ k : Mat, π ≤ μ.real (E k)) :
    π ≤ B := by
  let succ : Ω → Mat → ℝ := fun ω k ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have h_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ succ ω k) μ := fun k ↦
    (MeasureTheory.integrableOn_const : MeasureTheory.IntegrableOn (fun _ ↦ (1 : ℝ)) (E k) μ)
      |>.integrable_indicator (hE k)
  have h_lb' : ∀ k : Mat, π ≤ ∫ ω, succ ω k ∂μ := fun k ↦ by
    simp only [succ]
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (hE k), smul_eq_mul, mul_one]
    exact h_lb k
  exact yao_minimax_le_measure μ hd succ h_int h_ub h_lb'

end YaoMinimax

/-! ### 2. Adversarial block-matrix family and CUR residual structure -/

section WorstCaseFamily

/-- Adversarial `(mBar + 1) × (nBar + d)` block-matrix family:
- `none`: `Matrix.fromBlocks L 0 0 0` (`A^(0)`),
- `some j`: `Matrix.fromBlocks L 0 0 (Matrix.of fun _ t ↦ if t = j then h else 0)` (`A^(j)`). -/
def worstCaseMatrix {mBar nBar d : ℕ} (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) :
    Option (Fin d) → Matrix (Fin (mBar + 1)) (Fin (nBar + d)) ℝ
  | none =>
      (Matrix.fromBlocks L (0 : Matrix (Fin mBar) (Fin d) ℝ)
        (0 : Matrix (Fin 1) (Fin nBar) ℝ) 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
  | some j =>
      (Matrix.fromBlocks L (0 : Matrix (Fin mBar) (Fin d) ℝ)
        (0 : Matrix (Fin 1) (Fin nBar) ℝ)
        (Matrix.of fun (_ : Fin 1) (t : Fin d) ↦ if t = j then h else 0)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `worstCaseMatrix` at `none`. -/
theorem worstCaseMatrix_none_def {mBar nBar d : ℕ} (L : Matrix (Fin mBar) (Fin nBar) ℝ)
    (h : ℝ) :
    worstCaseMatrix L h (none : Option (Fin d)) =
      (Matrix.fromBlocks L (0 : Matrix (Fin mBar) (Fin d) ℝ)
        (0 : Matrix (Fin 1) (Fin nBar) ℝ) 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

/-- Definitional unfolding of `worstCaseMatrix` at `some j`. -/
theorem worstCaseMatrix_some_def {mBar nBar d : ℕ} (L : Matrix (Fin mBar) (Fin nBar) ℝ)
    (h : ℝ) (j : Fin d) :
    worstCaseMatrix L h (some j) =
      (Matrix.fromBlocks L (0 : Matrix (Fin mBar) (Fin d) ℝ)
        (0 : Matrix (Fin 1) (Fin nBar) ℝ)
        (Matrix.of fun (_ : Fin 1) (t : Fin d) ↦ if t = j then h else 0)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

/-- Top-left block evaluation of `worstCaseMatrix L h k`. -/
@[simp, grind =]
theorem worstCaseMatrix_apply_castAdd_castAdd {mBar nBar d : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (k : Option (Fin d))
    (i : Fin mBar) (j : Fin nBar) :
    worstCaseMatrix L h k (Fin.castAdd 1 i) (Fin.castAdd d j) = L i j := by
  cases k <;> simp [worstCaseMatrix_none_def, worstCaseMatrix_some_def]

/-- Top-right block evaluation of `worstCaseMatrix L h k`. -/
@[simp, grind =]
theorem worstCaseMatrix_apply_castAdd_natAdd {mBar nBar d : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (k : Option (Fin d))
    (i : Fin mBar) (t : Fin d) :
    worstCaseMatrix L h k (Fin.castAdd 1 i) (Fin.natAdd nBar t) = 0 := by
  cases k <;> simp [worstCaseMatrix_none_def, worstCaseMatrix_some_def]

/-- Bottom-left block evaluation of `worstCaseMatrix L h k`. -/
@[simp, grind =]
theorem worstCaseMatrix_apply_natAdd_castAdd {mBar nBar d : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (k : Option (Fin d))
    (z : Fin 1) (j : Fin nBar) :
    worstCaseMatrix L h k (Fin.natAdd mBar z) (Fin.castAdd d j) = 0 := by
  cases k <;> simp [worstCaseMatrix_none_def, worstCaseMatrix_some_def]

/-- Bottom-right block evaluation of `worstCaseMatrix L h none`. -/
@[simp, grind =]
theorem worstCaseMatrix_none_apply_natAdd_natAdd {mBar nBar d : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (z : Fin 1) (t : Fin d) :
    worstCaseMatrix L h (none : Option (Fin d)) (Fin.natAdd mBar z) (Fin.natAdd nBar t) = 0 := by
  simp [worstCaseMatrix_none_def]

/-- Bottom-right block evaluation of `worstCaseMatrix L h (some j)`. -/
@[simp, grind =]
theorem worstCaseMatrix_some_apply_natAdd_natAdd {mBar nBar d : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (j : Fin d) (z : Fin 1) (t : Fin d) :
    worstCaseMatrix L h (some j) (Fin.natAdd mBar z) (Fin.natAdd nBar t) =
      if t = j then h else 0 := by
  simp [worstCaseMatrix_some_def]

/-- Column `ℓ` of `worstCaseMatrix L h (some j)` equals column `ℓ` of `worstCaseMatrix L h none`
whenever `ℓ ≠ Fin.natAdd nBar j`. -/
theorem worstCaseMatrix_col_eq_of_ne {mBar nBar d : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (j : Fin d)
    {ℓ : Fin (nBar + d)} (hℓ : ℓ ≠ Fin.natAdd nBar j) :
    (fun i ↦ worstCaseMatrix L h (some j) i ℓ) =
      (fun i ↦ worstCaseMatrix L h none i ℓ) := by
  ext i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun z ↦ ?_) i <;>
    · revert hℓ
      refine Fin.addCases (fun ℓ₀ _ ↦ ?_) (fun t hℓ ↦ ?_) ℓ
      · simp
      · have htj : t ≠ j := fun hteq ↦ hℓ (congrArg (Fin.natAdd nBar) hteq)
        simp [htj]

/-- The set `𝒯` of `d` trailing column indices `nBar + j` where the hidden perturbation `h`
may appear. -/
def targetColSet (nBar d : ℕ) : Finset (Fin (nBar + d)) :=
  Finset.univ.image (Fin.natAdd nBar)

/-- Definitional equality for `targetColSet`. -/
theorem targetColSet_def (nBar d : ℕ) :
    targetColSet nBar d = Finset.univ.image (Fin.natAdd nBar) :=
  rfl

/-- Membership characterization for `targetColSet`. -/
@[simp, grind =]
theorem mem_targetColSet_iff (nBar d : ℕ) (ℓ : Fin (nBar + d)) :
    ℓ ∈ targetColSet nBar d ↔ ∃ j : Fin d, Fin.natAdd nBar j = ℓ := by
  simp [targetColSet_def]

/-- Every shifted column index `Fin.natAdd nBar j` lies in `targetColSet nBar d`. -/
theorem natAdd_mem_targetColSet (nBar : ℕ) {d : ℕ} (j : Fin d) :
    Fin.natAdd nBar j ∈ targetColSet nBar d :=
  (mem_targetColSet_iff nBar d _).mpr ⟨j, rfl⟩

/-- The cardinality of `targetColSet nBar d` equals `d`. -/
@[simp, grind =]
theorem card_targetColSet (nBar d : ℕ) : (targetColSet nBar d).card = d := by
  rw [targetColSet_def, Finset.card_image_of_injective Finset.univ (Fin.natAdd_injective d nBar),
    Finset.card_univ, Fintype.card_fin]

/-- For any column selector `J₀` into the first `nBar` columns lifted to `J`, all matrices in
`worstCaseMatrix L h` share the same selected columns. -/
theorem worstCaseMatrix_submatrix_col_eq {mBar nBar d r : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ)
    (J₀ : Fin r ↪ Fin nBar) (k : Option (Fin d)) :
    (worstCaseMatrix L h k).submatrix id (J₀.trans (Fin.castAddEmb d)) =
      (worstCaseMatrix L h none).submatrix id (J₀.trans (Fin.castAddEmb d)) := by
  ext i b
  refine Fin.addCases (fun i₀ ↦ ?_) (fun z ↦ ?_) i <;> simp

/-- For any row selector `I₀` into the first `mBar` rows lifted to `I`, all matrices in
`worstCaseMatrix L h` share the same selected rows. -/
theorem worstCaseMatrix_submatrix_row_eq {mBar nBar d s : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ)
    (I₀ : Fin s ↪ Fin mBar) (k : Option (Fin d)) :
    (worstCaseMatrix L h k).submatrix (I₀.trans (Fin.castAddEmb 1)) id =
      (worstCaseMatrix L h none).submatrix (I₀.trans (Fin.castAddEmb 1)) id := by
  ext a j
  refine Fin.addCases (fun j₀ ↦ ?_) (fun t ↦ ?_) j <;> simp

/-- For any selectors `I₀`, `J₀` on the leading `mBar × nBar` block lifted to `I`, `J`, the
sampled intersection submatrix of `worstCaseMatrix L h k` equals `L.submatrix I₀ J₀`. -/
theorem worstCaseMatrix_submatrix_inter_eq {mBar nBar d s r : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ)
    (I₀ : Fin s ↪ Fin mBar) (J₀ : Fin r ↪ Fin nBar) (k : Option (Fin d)) :
    (worstCaseMatrix L h k).submatrix
        (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d)) =
      L.submatrix I₀ J₀ := by
  ext a b
  simp

/-- Exact block residual formula for `Matrix.pinvCurApprox` on `worstCaseMatrix L h k`: lifting any
row selector `I₀ : Fin s ↪ Fin mBar` and column selector `J₀ : Fin r ↪ Fin nBar` to the leading
`mBar × nBar` block yields
`worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox I J =
  worstCaseMatrix (L - L.pinvCurApprox I₀ J₀) h k`. -/
theorem pinvCurApprox_worstCaseMatrix_sub {mBar nBar d s r : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ)
    (I₀ : Fin s ↪ Fin mBar) (J₀ : Fin r ↪ Fin nBar) (k : Option (Fin d)) :
    worstCaseMatrix L h k -
        (worstCaseMatrix L h k).pinvCurApprox
          (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d)) =
      worstCaseMatrix (L - L.pinvCurApprox I₀ J₀) h k := by
  let I := I₀.trans (Fin.castAddEmb 1)
  let J := J₀.trans (Fin.castAddEmb d)
  have hIJ : (worstCaseMatrix L h k).submatrix I J = L.submatrix I₀ J₀ :=
    worstCaseMatrix_submatrix_inter_eq L h I₀ J₀ k
  have hcur_eq : (worstCaseMatrix L h k).pinvCurApprox I J =
      worstCaseMatrix (L.pinvCurApprox I₀ J₀) h none := by
    rw [Matrix.pinvCurApprox_def, hIJ]
    ext i j
    refine Fin.addCases (fun i₀ ↦ ?_) (fun z ↦ ?_) i <;>
      refine Fin.addCases (fun j₀ ↦ ?_) (fun t ↦ ?_) j
    · simp [Matrix.mul_apply, Matrix.pinvCurApprox_def, I, J]
    · simp [Matrix.mul_apply, I]
    · simp [Matrix.mul_apply, J]
    · simp [Matrix.mul_apply, I, J]
  rw [hcur_eq]
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun z ↦ ?_) i <;>
    refine Fin.addCases (fun j₀ ↦ ?_) (fun t ↦ ?_) j
  · simp
  · simp
  · simp
  · cases k <;> simp

/-- Combined skeleton-invariance and exact residual block structure for `Matrix.pinvCurApprox` on
`worstCaseMatrix L h k`. -/
theorem pinvCurApprox_worstCaseMatrix {mBar nBar d s r : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ)
    (I₀ : Fin s ↪ Fin mBar) (J₀ : Fin r ↪ Fin nBar) (k : Option (Fin d)) :
    let I := I₀.trans (Fin.castAddEmb 1)
    let J := J₀.trans (Fin.castAddEmb d)
    (worstCaseMatrix L h k).submatrix id J = (worstCaseMatrix L h none).submatrix id J ∧
    (worstCaseMatrix L h k).submatrix I id = (worstCaseMatrix L h none).submatrix I id ∧
    (worstCaseMatrix L h k).submatrix I J = L.submatrix I₀ J₀ ∧
    worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox I J =
      worstCaseMatrix (L - L.pinvCurApprox I₀ J₀) h k :=
  ⟨worstCaseMatrix_submatrix_col_eq L h J₀ k,
    worstCaseMatrix_submatrix_row_eq L h I₀ k,
    worstCaseMatrix_submatrix_inter_eq L h I₀ J₀ k,
    pinvCurApprox_worstCaseMatrix_sub L h I₀ J₀ k⟩

private lemma frobenius_norm_sq_eq_sum_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j * A i j := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Squared Frobenius norm of the baseline residual matrix `worstCaseMatrix F_L h none`. -/
theorem frobenius_norm_sq_worstCaseMatrix_none {mBar nBar d : ℕ}
    (F_L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) :
    ‖worstCaseMatrix F_L h (none : Option (Fin d))‖ ^ 2 = ‖F_L‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_mul, frobenius_norm_sq_eq_sum_mul]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _
    (fun a ↦ ∑ b, worstCaseMatrix F_L h (none : Option (Fin d)) (finSumFinEquiv a) b *
      worstCaseMatrix F_L h (none : Option (Fin d)) (finSumFinEquiv a) b)
    (fun i ↦ by simp)]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hleft :
      ∑ i : Fin mBar, ∑ b : Fin (nBar + d),
        worstCaseMatrix F_L h (none : Option (Fin d)) (Fin.castAdd 1 i) b *
          worstCaseMatrix F_L h (none : Option (Fin d)) (Fin.castAdd 1 i) b =
      ∑ i : Fin mBar, ∑ j : Fin nBar, F_L i j * F_L i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun b ↦ worstCaseMatrix F_L h (none : Option (Fin d)) (Fin.castAdd 1 i)
        (finSumFinEquiv b) *
        worstCaseMatrix F_L h (none : Option (Fin d)) (Fin.castAdd 1 i)
          (finSumFinEquiv b))
      (fun j ↦ by simp)]
    simp [Fintype.sum_sum_type]
  have hright :
      ∑ z : Fin 1, ∑ b : Fin (nBar + d),
        worstCaseMatrix F_L h (none : Option (Fin d)) (Fin.natAdd mBar z) b *
          worstCaseMatrix F_L h (none : Option (Fin d)) (Fin.natAdd mBar z) b = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    refine Fin.addCases (fun j₀ ↦ ?_) (fun t ↦ ?_) b <;> simp
  rw [hleft, hright, add_zero]

/-- Squared Frobenius norm of the perturbed residual matrix `worstCaseMatrix F_L h (some j)`. -/
theorem frobenius_norm_sq_worstCaseMatrix_some {mBar nBar d : ℕ}
    (F_L : Matrix (Fin mBar) (Fin nBar) ℝ) (h : ℝ) (j : Fin d) :
    ‖worstCaseMatrix F_L h (some j)‖ ^ 2 = ‖F_L‖ ^ 2 + h ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_mul, frobenius_norm_sq_eq_sum_mul]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _
    (fun a ↦ ∑ b, worstCaseMatrix F_L h (some j) (finSumFinEquiv a) b *
      worstCaseMatrix F_L h (some j) (finSumFinEquiv a) b)
    (fun i ↦ by simp)]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hleft :
      ∑ i : Fin mBar, ∑ b : Fin (nBar + d),
        worstCaseMatrix F_L h (some j) (Fin.castAdd 1 i) b *
          worstCaseMatrix F_L h (some j) (Fin.castAdd 1 i) b =
      ∑ i : Fin mBar, ∑ j' : Fin nBar, F_L i j' * F_L i j' := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun b ↦ worstCaseMatrix F_L h (some j) (Fin.castAdd 1 i) (finSumFinEquiv b) *
        worstCaseMatrix F_L h (some j) (Fin.castAdd 1 i) (finSumFinEquiv b))
      (fun j' ↦ by simp)]
    simp [Fintype.sum_sum_type]
  have hright :
      ∑ z : Fin 1, ∑ b : Fin (nBar + d),
        worstCaseMatrix F_L h (some j) (Fin.natAdd mBar z) b *
          worstCaseMatrix F_L h (some j) (Fin.natAdd mBar z) b = h ^ 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun b ↦ worstCaseMatrix F_L h (some j) (Fin.natAdd mBar 0) (finSumFinEquiv b) *
        worstCaseMatrix F_L h (some j) (Fin.natAdd mBar 0) (finSumFinEquiv b))
      (fun b ↦ by simp)]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      worstCaseMatrix_apply_natAdd_castAdd, mul_zero, Finset.sum_const_zero, zero_add,
      worstCaseMatrix_some_apply_natAdd_natAdd]
    have hsum :
        (∑ t : Fin d, (if t = j then h else 0) * (if t = j then h else 0)) = h * h := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ htj
        simp [htj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum, sq]
  rw [hleft, hright]

end WorstCaseFamily

/-! ### 3. Adaptive column-query lower bound -/

section WorstCaseLowerBound

/-- Multiplicative `δ`-approximation predicate: `est` is a `δ`-approximation of `target` when
`target / δ ≤ est ≤ δ * target`. -/
def isDeltaApprox (δ target est : ℝ) : Prop :=
  target / δ ≤ est ∧ est ≤ δ * target

/-- Definitional unfolding of `isDeltaApprox`. -/
theorem isDeltaApprox_def (δ target est : ℝ) :
    isDeltaApprox δ target est = (target / δ ≤ est ∧ est ≤ δ * target) :=
  rfl

/-- Characterization of `isDeltaApprox δ target est`. -/
@[simp, grind =]
theorem isDeltaApprox_iff (δ target est : ℝ) :
    isDeltaApprox δ target est ↔ target / δ ≤ est ∧ est ≤ δ * target :=
  Iff.rfl

/-- Under `δ > 1` and `h ^ 2 > (δ ^ 2 - 1) * ε_L ^ 2`, the `δ`-approximation intervals
`[ε_L ^ 2 / δ, δ * ε_L ^ 2]` and `[(ε_L ^ 2 + h ^ 2) / δ, δ * (ε_L ^ 2 + h ^ 2)]` are disjoint. -/
theorem disjoint_deltaApprox_intervals {δ ε_L h est : ℝ}
    (hδ : 1 < δ) (hgap : (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2) :
    ¬ (isDeltaApprox δ (ε_L ^ 2) est ∧ isDeltaApprox δ (ε_L ^ 2 + h ^ 2) est) := by
  rintro ⟨⟨_, h_ub⟩, ⟨h_lb, _⟩⟩
  have hδpos : 0 < δ := zero_lt_one.trans hδ
  have hlt : δ * ε_L ^ 2 < (ε_L ^ 2 + h ^ 2) / δ := by
    rw [lt_div_iff₀ hδpos]
    nlinarith [sq_nonneg ε_L, sq_nonneg h]
  linarith

/-- Hard distribution `𝒟` on `Option (Fin d)` assigning weight `1 / 2` to `none` (`A^(0)`) and
weight `1 / (2 * d)` to each `some j` (`A^(j)`). -/
private noncomputable def worstCaseDist (d : ℕ) : Option (Fin d) → ℝ
  | none => 1 / 2
  | some _ => 1 / (2 * (d : ℝ))

private lemma isProbVec_worstCaseDist {d : ℕ} (hd : 0 < d) :
    QueryComplexity.IsProbVec (worstCaseDist d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun k ↦ ?_, ?_⟩
  · cases k
    · norm_num [worstCaseDist]
    · simp only [worstCaseDist]
      positivity
  · rw [Fintype.sum_option]
    simp only [worstCaseDist, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
    norm_num

private lemma worstCase_det_avg_succ_le {mBar nBar d q : ℕ}
    (F_L : Matrix (Fin mBar) (Fin nBar) ℝ) {h δ ε_L : ℝ}
    (hδ : 1 < δ) (hFL : ‖F_L‖ = ε_L) (hgap : (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2)
    (hd : 0 < d)
    (colOracle : Option (Fin d) → Fin (nBar + d) → (Fin (mBar + 1) → ℝ))
    (h_oracle : ∀ j ℓ, ℓ ≠ Fin.natAdd nBar j → colOracle (some j) ℓ = colOracle none ℓ)
    (T : QueryComplexity.DTree (Fin (nBar + d)) (Fin (mBar + 1) → ℝ) ℝ)
    (hcost : ∀ k, T.cost (colOracle k) ≤ q)
    (ind : Option (Fin d) → ℝ)
    (hind_le_one : ∀ k, ind k ≤ 1)
    (hind_succ : ∀ k, ind k ≠ 0 →
      isDeltaApprox δ (‖worstCaseMatrix F_L h k‖ ^ 2) (T.eval (colOracle k))) :
    ∑ k : Option (Fin d), worstCaseDist d k * ind k ≤
      1 / 2 + (q : ℝ) / (2 * (d : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let Jq : Finset (Fin (nBar + d)) := T.queriedSet (colOracle none)
  let S : Finset (Fin d) := Finset.univ.filter (fun j ↦ Fin.natAdd nBar j ∈ Jq)
  have hS_le_Jq : S.card ≤ Jq.card := by
    refine Finset.card_le_card_of_injOn (Fin.natAdd nBar) ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact Fin.natAdd_injective d nBar heq
  have hS_le_q : (S.card : ℝ) ≤ q := by
    have hcard : S.card ≤ q := hS_le_Jq.trans
      ((T.card_queriedSet_le_cost (colOracle none)).trans (hcost none))
    exact Nat.cast_le.mpr hcard
  rw [Fintype.sum_option]
  simp only [worstCaseDist]
  by_cases h0 : ind none = 0
  · have hsum_j :
        ∑ j : Fin d, (1 / (2 * (d : ℝ))) * ind (some j) ≤ 1 / 2 := by
      calc ∑ j : Fin d, (1 / (2 * (d : ℝ))) * ind (some j)
          ≤ ∑ _j : Fin d, (1 / (2 * (d : ℝ))) * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hind_le_one (some j)) (by positivity)
        _ = (d : ℝ) * (1 / (2 * (d : ℝ))) := by simp
        _ = 1 / 2 := by field_simp [hd_pos.ne']
    have hq_nonneg : 0 ≤ (q : ℝ) / (2 * (d : ℝ)) := by positivity
    rw [h0, mul_zero, zero_add]
    linarith
  · have h0_approx : isDeltaApprox δ (‖worstCaseMatrix F_L h (none : Option (Fin d))‖ ^ 2)
        (T.eval (colOracle none)) :=
      hind_succ none h0
    have h_disj : ∀ j : Fin d, j ∉ S → ind (some j) = 0 := by
      intro j hjS
      by_contra hj_ne
      have hj_approx := hind_succ (some j) hj_ne
      have hj_not_Jq : Fin.natAdd nBar j ∉ Jq := by
        simpa [S] using hjS
      have h_eqOn : ∀ ℓ ∈ Jq, colOracle none ℓ = colOracle (some j) ℓ := by
        intro ℓ hℓ
        have hne : ℓ ≠ Fin.natAdd nBar j := fun heq ↦ hj_not_Jq (heq ▸ hℓ)
        exact (h_oracle j ℓ hne).symm
      have heval : T.eval (colOracle none) = T.eval (colOracle (some j)) :=
        T.eval_eq_of_eqOn_queriedSet h_eqOn
      rw [← heval] at hj_approx
      have h0' : isDeltaApprox δ (ε_L ^ 2) (T.eval (colOracle none)) := by
        rwa [frobenius_norm_sq_worstCaseMatrix_none, hFL] at h0_approx
      have hj' : isDeltaApprox δ (ε_L ^ 2 + h ^ 2) (T.eval (colOracle none)) := by
        rwa [frobenius_norm_sq_worstCaseMatrix_some, hFL] at hj_approx
      exact disjoint_deltaApprox_intervals hδ hgap ⟨h0', hj'⟩
    have hsum_j :
        ∑ j : Fin d, (1 / (2 * (d : ℝ))) * ind (some j) ≤ (q : ℝ) / (2 * (d : ℝ)) := by
      calc ∑ j : Fin d, (1 / (2 * (d : ℝ))) * ind (some j)
          ≤ ∑ j : Fin d, (1 / (2 * (d : ℝ))) * (if j ∈ S then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hjS : j ∈ S
            · simp only [hjS, ↓reduceIte]
              exact hind_le_one (some j)
            · simp [hjS, h_disj j hjS]
        _ = (1 / (2 * (d : ℝ))) * ∑ j : Fin d, (if j ∈ S then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = (S.card : ℝ) / (2 * (d : ℝ)) := by
            simp [div_eq_mul_inv, mul_comm]
        _ ≤ (q : ℝ) / (2 * (d : ℝ)) :=
            div_le_div_of_nonneg_right hS_le_q (by positivity)
    have h0_le : (1 / 2 : ℝ) * ind none ≤ 1 / 2 := by
      linarith [hind_le_one none]
    linarith

/-- Core worst-case adaptive column-query impossibility theorem for the residual block family
`worstCaseMatrix F_L h k` against any prior-identical column-query oracle `colOracle`. -/
theorem worstCase_residual_oracle_lower_bound {mBar nBar d q : ℕ}
    (F_L : Matrix (Fin mBar) (Fin nBar) ℝ) {h δ ε_L π : ℝ} :
    0 < h → 1 < δ → ‖F_L‖ = ε_L → (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 →
    π ∈ Set.Ioo (1 / 2 : ℝ) 1 →
    (q : ℝ) < (2 * π - 1) * (targetColSet nBar d).card →
    ∀ (colOracle : Option (Fin d) → Fin (nBar + d) → (Fin (mBar + 1) → ℝ)),
      (∀ j ℓ, ℓ ≠ Fin.natAdd nBar j → colOracle (some j) ℓ = colOracle none ℓ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (alg : Ω → QueryComplexity.DTree (Fin (nBar + d)) (Fin (mBar + 1) → ℝ) ℝ),
        (∀ ω k, (alg ω).cost (colOracle k) ≤ q) →
        (∀ k, MeasurableSet
          {ω | isDeltaApprox δ (‖worstCaseMatrix F_L h k‖ ^ 2) ((alg ω).eval (colOracle k))}) →
        ¬ ∀ k, π ≤ μ.real
          {ω | isDeltaApprox δ (‖worstCaseMatrix F_L h k‖ ^ 2) ((alg ω).eval (colOracle k))} := by
  intro _ hδ hFL hgap hπ hq_lt colOracle h_oracle _ _ μ _ alg hcost hmeas hsucc
  have h2π : 0 < 2 * π - 1 := by linarith [hπ.1]
  rw [card_targetColSet] at hq_lt
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    simp only [Nat.cast_zero, mul_zero] at hq_lt
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let E : Option (Fin d) → Set _ :=
    fun k ↦ {ω | isDeltaApprox δ (‖worstCaseMatrix F_L h k‖ ^ 2) ((alg ω).eval (colOracle k))}
  have h_ub : ∀ ω, ∑ k, worstCaseDist d k * (E k).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      1 / 2 + (q : ℝ) / (2 * (d : ℝ)) := by
    intro ω
    classical
    refine worstCase_det_avg_succ_le F_L hδ hFL hgap hd colOracle h_oracle (alg ω) (hcost ω)
      (fun k ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω) ?_ ?_
    · intro k
      rw [Set.indicator_apply]
      split_ifs <;> norm_num
    · intro k hk
      by_contra hmem
      exact hk (Set.indicator_of_notMem hmem _)
  have hπ_le : π ≤ 1 / 2 + (q : ℝ) / (2 * (d : ℝ)) :=
    yao_minimax_set_le μ (isProbVec_worstCaseDist hd) E hmeas h_ub hsucc
  have hq_ge : (2 * π - 1) * (d : ℝ) ≤ q := by
    have hmul : (π - 1 / 2) * (2 * (d : ℝ)) ≤ (q : ℝ) := by
      have hdiv : π - 1 / 2 ≤ (q : ℝ) / (2 * (d : ℝ)) := by linarith
      exact (le_div_iff₀ (by positivity)).mp hdiv
    linarith
  linarith

/-- **Worst-case adaptive column-query lower bound**: for the adversarial family
`A^(k) = worstCaseMatrix L h k` with `L.rank = 1`, `‖L‖ = 1`, and CUR approximations `A_CUR k`
having residuals `worstCaseMatrix L h k - A_CUR k = worstCaseMatrix F_L h k` with `‖F_L‖ = ε_L`
and `h ^ 2 > (δ ^ 2 - 1) * ε_L ^ 2`, no randomized adaptive algorithm inspecting at most
`q < (2 * π - 1) * |𝒯|` columns via a prior-identical column oracle `colOracle` can output a
`δ`-approximation of `‖A^(k) - A_CUR k‖ ^ 2` with probability at least `π ∈ (1/2, 1)` on every
input `k`. -/
theorem worstCase_adaptive_column_query_lower_bound {mBar nBar d q : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) {h δ ε_L π : ℝ}
    (A_CUR : Option (Fin d) → Matrix (Fin (mBar + 1)) (Fin (nBar + d)) ℝ)
    (F_L : Matrix (Fin mBar) (Fin nBar) ℝ) :
    L.rank = 1 → ‖L‖ = 1 →
    (∀ k, worstCaseMatrix L h k - A_CUR k = worstCaseMatrix F_L h k) →
    0 < h → 1 < δ → ‖F_L‖ = ε_L → (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 →
    π ∈ Set.Ioo (1 / 2 : ℝ) 1 →
    (q : ℝ) < (2 * π - 1) * (targetColSet nBar d).card →
    ∀ (colOracle : Option (Fin d) → Fin (nBar + d) → (Fin (mBar + 1) → ℝ)),
      (∀ j ℓ, ℓ ≠ Fin.natAdd nBar j → colOracle (some j) ℓ = colOracle none ℓ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (alg : Ω → QueryComplexity.DTree (Fin (nBar + d)) (Fin (mBar + 1) → ℝ) ℝ),
        (∀ ω k, (alg ω).cost (colOracle k) ≤ q) →
        (∀ k, MeasurableSet
          {ω | isDeltaApprox δ (‖worstCaseMatrix L h k - A_CUR k‖ ^ 2)
            ((alg ω).eval (colOracle k))}) →
        ¬ ∀ k, π ≤ μ.real
          {ω | isDeltaApprox δ (‖worstCaseMatrix L h k - A_CUR k‖ ^ 2)
            ((alg ω).eval (colOracle k))} := by
  intro _ _ h_res hh hδ hFL hgap hπ hq_lt colOracle h_oracle _ _ μ _ alg hcost hmeas
  simp_rw [h_res] at hmeas ⊢
  exact worstCase_residual_oracle_lower_bound F_L hh hδ hFL hgap hπ hq_lt
    colOracle h_oracle μ alg hcost hmeas

/-- Specialization of `Matrix.BlindCUR.worstCase_adaptive_column_query_lower_bound` directly to
`Matrix.pinvCurApprox` with selectors `I₀`, `J₀` on the leading `mBar × nBar` block (lifted via
`Fin.castAddEmb`), querying columns via any prior-identical column oracle (in particular, the
columns of `worstCaseMatrix L h k` or its CUR residual). -/
theorem worstCase_pinvCurApprox_lower_bound {mBar nBar d q s r : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ)
    (I₀ : Fin s ↪ Fin mBar) (J₀ : Fin r ↪ Fin nBar) {h δ ε_L π : ℝ} :
    L.rank = 1 → ‖L‖ = 1 →
    0 < h → 1 < δ → ‖L - L.pinvCurApprox I₀ J₀‖ = ε_L → (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 →
    π ∈ Set.Ioo (1 / 2 : ℝ) 1 →
    (q : ℝ) < (2 * π - 1) * (targetColSet nBar d).card →
    ∀ (colOracle : Option (Fin d) → Fin (nBar + d) → (Fin (mBar + 1) → ℝ)),
      (∀ j ℓ, ℓ ≠ Fin.natAdd nBar j → colOracle (some j) ℓ = colOracle none ℓ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (alg : Ω → QueryComplexity.DTree (Fin (nBar + d)) (Fin (mBar + 1) → ℝ) ℝ),
        (∀ ω k, (alg ω).cost (colOracle k) ≤ q) →
        (∀ k, MeasurableSet
          {ω | isDeltaApprox δ
            (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
              (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d))‖ ^ 2)
            ((alg ω).eval (colOracle k))}) →
        ¬ ∀ k, π ≤ μ.real
          {ω | isDeltaApprox δ
            (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
              (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d))‖ ^ 2)
            ((alg ω).eval (colOracle k))} := by
  intro hL_rank hL_norm hh hδ hFL hgap hπ hq_lt colOracle h_oracle _ _ μ _ alg hcost hmeas
  exact worstCase_adaptive_column_query_lower_bound L
    (fun k ↦ (worstCaseMatrix L h k).pinvCurApprox
      (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d)))
    (L - L.pinvCurApprox I₀ J₀)
    hL_rank hL_norm (pinvCurApprox_worstCaseMatrix_sub L h I₀ J₀)
    hh hδ hFL hgap hπ hq_lt colOracle h_oracle μ alg hcost hmeas

/-- Linear lower bound `q ≥ (2 * π - 1) * d` for any randomized adaptive column-query algorithm
achieving `δ`-approximation probability at least `π ∈ (1/2, 1)` on every input in the adversarial
family. -/
theorem worstCase_linear_query_lb {mBar nBar d q : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ) {h δ ε_L π : ℝ}
    (A_CUR : Option (Fin d) → Matrix (Fin (mBar + 1)) (Fin (nBar + d)) ℝ)
    (F_L : Matrix (Fin mBar) (Fin nBar) ℝ) :
    L.rank = 1 → ‖L‖ = 1 →
    (∀ k, worstCaseMatrix L h k - A_CUR k = worstCaseMatrix F_L h k) →
    0 < h → 1 < δ → ‖F_L‖ = ε_L → (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 →
    π ∈ Set.Ioo (1 / 2 : ℝ) 1 →
    ∀ (colOracle : Option (Fin d) → Fin (nBar + d) → (Fin (mBar + 1) → ℝ)),
      (∀ j ℓ, ℓ ≠ Fin.natAdd nBar j → colOracle (some j) ℓ = colOracle none ℓ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (alg : Ω → QueryComplexity.DTree (Fin (nBar + d)) (Fin (mBar + 1) → ℝ) ℝ),
        (∀ ω k, (alg ω).cost (colOracle k) ≤ q) →
        (∀ k, MeasurableSet
          {ω | isDeltaApprox δ (‖worstCaseMatrix L h k - A_CUR k‖ ^ 2)
            ((alg ω).eval (colOracle k))}) →
        (∀ k, π ≤ μ.real
          {ω | isDeltaApprox δ (‖worstCaseMatrix L h k - A_CUR k‖ ^ 2)
            ((alg ω).eval (colOracle k))}) →
        (2 * π - 1) * (d : ℝ) ≤ q := by
  intro hL_rank hL_norm h_res hh hδ hFL hgap hπ colOracle h_oracle _ _ μ _ alg hcost hmeas hsucc
  by_contra! hlt
  have hlt' : (q : ℝ) < (2 * π - 1) * (targetColSet nBar d).card := by
    simpa only [card_targetColSet] using hlt
  exact worstCase_adaptive_column_query_lower_bound L A_CUR F_L hL_rank hL_norm h_res
    hh hδ hFL hgap hπ hlt' colOracle h_oracle μ alg hcost hmeas hsucc

/-- Linear lower bound `q ≥ (2 * π - 1) * d` specialized to `Matrix.pinvCurApprox`. -/
theorem worstCase_pinvCurApprox_linear_query_lb {mBar nBar d q s r : ℕ}
    (L : Matrix (Fin mBar) (Fin nBar) ℝ)
    (I₀ : Fin s ↪ Fin mBar) (J₀ : Fin r ↪ Fin nBar) {h δ ε_L π : ℝ} :
    L.rank = 1 → ‖L‖ = 1 →
    0 < h → 1 < δ → ‖L - L.pinvCurApprox I₀ J₀‖ = ε_L → (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 →
    π ∈ Set.Ioo (1 / 2 : ℝ) 1 →
    ∀ (colOracle : Option (Fin d) → Fin (nBar + d) → (Fin (mBar + 1) → ℝ)),
      (∀ j ℓ, ℓ ≠ Fin.natAdd nBar j → colOracle (some j) ℓ = colOracle none ℓ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (alg : Ω → QueryComplexity.DTree (Fin (nBar + d)) (Fin (mBar + 1) → ℝ) ℝ),
        (∀ ω k, (alg ω).cost (colOracle k) ≤ q) →
        (∀ k, MeasurableSet
          {ω | isDeltaApprox δ
            (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
              (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d))‖ ^ 2)
            ((alg ω).eval (colOracle k))}) →
        (∀ k, π ≤ μ.real
          {ω | isDeltaApprox δ
            (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
              (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d))‖ ^ 2)
            ((alg ω).eval (colOracle k))}) →
        (2 * π - 1) * (d : ℝ) ≤ q := by
  intro hL_rank hL_norm hh hδ hFL hgap hπ colOracle h_oracle _ _ μ _ alg hcost hmeas hsucc
  exact worstCase_linear_query_lb L
    (fun k ↦ (worstCaseMatrix L h k).pinvCurApprox
      (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb d)))
    (L - L.pinvCurApprox I₀ J₀)
    hL_rank hL_norm (pinvCurApprox_worstCaseMatrix_sub L h I₀ J₀)
    hh hδ hFL hgap hπ colOracle h_oracle μ alg hcost hmeas hsucc

end WorstCaseLowerBound

/-! ### 4. Joint intended-domain non-vacuity witness -/

section JointWitness

/-- Concrete intended-domain non-vacuity witness verifying every hypothesis of
`Matrix.BlindCUR.worstCase_pinvCurApprox_lower_bound` simultaneously for `mBar = 2`, `nBar = 2`,
`d = 3`, `q = 1`, `L = ![![3 / 5, 4 / 5], ![0, 0]]`, `I₀ = ![1]`, `J₀ = ![1]`, `h = 2`, `δ = 2`,
`ε_L = 1`, `π = 3 / 4`, and a 1-query column-inspecting algorithm on `worstCaseMatrix L h k`. -/
theorem exists_worstCase_joint_witness :
    ∃ (L : Matrix (Fin 2) (Fin 2) ℝ) (I₀ : Fin 1 ↪ Fin 2) (J₀ : Fin 1 ↪ Fin 2)
      (h δ ε_L π : ℝ) (colOracle : Option (Fin 3) → Fin (2 + 3) → (Fin (2 + 1) → ℝ))
      (μ : MeasureTheory.Measure Unit)
      (alg : Unit → QueryComplexity.DTree (Fin (2 + 3)) (Fin (2 + 1) → ℝ) ℝ),
      L.rank = 1 ∧ ‖L‖ = 1 ∧ 0 < h ∧ 1 < δ ∧
      ‖L - L.pinvCurApprox I₀ J₀‖ = ε_L ∧ (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 ∧
      π ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ ((1 : ℕ) : ℝ) < (2 * π - 1) * (targetColSet 2 3).card ∧
      (∀ j ℓ, ℓ ≠ Fin.natAdd 2 j → colOracle (some j) ℓ = colOracle none ℓ) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ ω k, (alg ω).cost (colOracle k) ≤ 1) ∧
      (∀ k, MeasurableSet
        {ω | isDeltaApprox δ
          (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
            (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb 3))‖ ^ 2)
          ((alg ω).eval (colOracle k))}) ∧
      ¬ ∀ k, π ≤ μ.real
        {ω | isDeltaApprox δ
          (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
            (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb 3))‖ ^ 2)
          ((alg ω).eval (colOracle k))} := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, 4 / 5], ![0, 0]]
  let I₀ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
  let J₀ : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
  let h : ℝ := 2
  let δ : ℝ := 2
  let ε_L : ℝ := 1
  let π : ℝ := 3 / 4
  let colOracle : Option (Fin 3) → Fin (2 + 3) → (Fin (2 + 1) → ℝ) :=
    fun k ℓ i ↦ worstCaseMatrix L h k i ℓ
  let μ : MeasureTheory.Measure Unit := MeasureTheory.Measure.dirac ()
  let alg : Unit → QueryComplexity.DTree (Fin (2 + 3)) (Fin (2 + 1) → ℝ) ℝ :=
    fun _ ↦ QueryComplexity.DTree.node (Fin.natAdd 2 0)
      (fun col ↦ QueryComplexity.DTree.leaf (col 2 ^ 2))
  have hL_rank : L.rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank_le_iff_exists_eq_mul]
      refine ⟨Matrix.of ![![1], ![0]], Matrix.of ![![3 / 5, 4 / 5]], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply]
    · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩,
        ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
      rw [Matrix.det_unique]
      change L 0 0 ≠ 0
      simp [L]
  have hL_norm : ‖L‖ = 1 := by
    have hsq : ‖L‖ ^ 2 = 1 ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_mul]
      simp [L, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg L]
  have hcur0 : L.pinvCurApprox I₀ J₀ = 0 := by
    ext i j
    rw [Matrix.pinvCurApprox_unique_apply]
    change L i 1 * L 1 j / L 1 1 = 0
    fin_cases i <;> fin_cases j <;> simp [L]
  have hFL : ‖L - L.pinvCurApprox I₀ J₀‖ = ε_L := by
    rw [hcur0, sub_zero, hL_norm]
  have hh : 0 < h := by norm_num [h]
  have hδ : 1 < δ := by norm_num [δ]
  have hgap : (δ ^ 2 - 1) * ε_L ^ 2 < h ^ 2 := by norm_num [δ, ε_L, h]
  have hπ : π ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num [π], by norm_num [π]⟩
  have hq_lt : ((1 : ℕ) : ℝ) < (2 * π - 1) * (targetColSet 2 3).card := by
    rw [card_targetColSet]
    norm_num [π]
  have h_oracle : ∀ j ℓ, ℓ ≠ Fin.natAdd 2 j → colOracle (some j) ℓ = colOracle none ℓ :=
    fun j ℓ hℓ ↦ worstCaseMatrix_col_eq_of_ne L h j hℓ
  have hμ : MeasureTheory.IsProbabilityMeasure μ := MeasureTheory.Measure.dirac.isProbabilityMeasure
  have hcost : ∀ ω k, (alg ω).cost (colOracle k) ≤ 1 := fun ω k ↦ by
    simp [alg, QueryComplexity.DTree.cost_node, QueryComplexity.DTree.cost_leaf]
  have hmeas : ∀ k, MeasurableSet
      {ω | isDeltaApprox δ
        (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
          (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb 3))‖ ^ 2)
        ((alg ω).eval (colOracle k))} := fun k ↦ .of_discrete
  have h_not : ¬ ∀ k, π ≤ μ.real
      {ω | isDeltaApprox δ
        (‖worstCaseMatrix L h k - (worstCaseMatrix L h k).pinvCurApprox
          (I₀.trans (Fin.castAddEmb 1)) (J₀.trans (Fin.castAddEmb 3))‖ ^ 2)
        ((alg ω).eval (colOracle k))} :=
    worstCase_pinvCurApprox_lower_bound (q := 1) L I₀ J₀ hL_rank hL_norm hh hδ hFL hgap hπ
      hq_lt colOracle h_oracle μ alg hcost hmeas
  exact ⟨L, I₀, J₀, h, δ, ε_L, π, colOracle, μ, alg, hL_rank, hL_norm, hh, hδ, hFL, hgap,
    hπ, hq_lt, h_oracle, hμ, hcost, hmeas, h_not⟩

end JointWitness

end Matrix.BlindCUR

end
