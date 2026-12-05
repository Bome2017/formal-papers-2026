module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Connectivity Maintenance and Points Spreading

This module defines the linear (`ℝ`) and cyclic (`AddCircle L`) domains, gap functions, min-sum
and min-max movement costs, feasibility predicates, optimal values, cyclic movement arcs, and the
Real-RAM operation query model (`Cslib.FreeM RealRAMOp`) for `arXiv:2608.22219`
("Linear-Time Transformations Between Connectivity Maintenance and Points Spreading on Linear
and Cyclic Domains" by Nicolás Honorato-Droguett).

## Main definitions

* `Objective`: the min-sum (`cost₁`) and min-max (`cost∞`) movement objectives.
* `lineGap`, `lineCost`, `IsLineConnFeasible`, `IsLineSpreadFeasible`, `optLineConn`,
  `optLineSpread`: uniform linear domain problem formulation (Section 2).
* `pairThreshold`, `IsIndLineConnFeasible`, `IsIndLineSpreadFeasible`, `optIndLineConn`,
  `optIndLineSpread`: individual-threshold order-preserving linear formulation (Section 5).
* `cwArc`, `cyclicGap`, `IsCyclicLift`, `IsOrderedCyclicLift`, `IsCyclicConnFeasible`,
  `IsCyclicSpreadFeasible`, `cyclicCost`, `optCyclicConn`, `optCyclicSpread`: cyclic domain
  problem formulation on `AddCircle L` (Section 2).
* `IsShortestDisp`, `arcCrosses`: cyclic movement arcs and crossing (Section 3, Claim 1).
* `RealRAMOp`, `RealRAMOp.honest`: Real-RAM operation query interface over `Cslib.FreeM`.

## Main results

* `min_cwArc_eq_dist`: the paper's cyclic distance `min (cwArc L hL p q) (cwArc L hL q p)`
  coincides with Mathlib's `NormedAddCommGroup` metric `dist p q` on `AddCircle L`.
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-! ### Objectives -/

/-- Movement-cost objective: either min-sum (`cost₁`) or min-max (`cost∞`). -/
inductive Objective : Type where
  /-- Minimize total movement `∑ i, d(p_i, q_i)`. -/
  | minSum
  /-- Minimize maximum movement `max_i d(p_i, q_i)`. -/
  | minMax
  deriving DecidableEq, Repr

/-! ### Linear Domain Definitions -/

/-- The `i`-th gap `X (i + 1) - X i` of an `n`-tuple `X : Fin n → ℝ` on the line,
for `i : Fin (n - 1)`. -/
def lineGap {n : ℕ} (X : Fin n → ℝ) (i : Fin (n - 1)) : ℝ :=
  X ⟨i.1 + 1, by omega⟩ - X ⟨i.1, by omega⟩

/-- Equation lemma for `lineGap`. -/
theorem lineGap_eq {n : ℕ} (X : Fin n → ℝ) (i : Fin (n - 1)) :
    lineGap X i = X ⟨i.1 + 1, by omega⟩ - X ⟨i.1, by omega⟩ := by rfl

/-- Every consecutive gap of a monotone tuple on the line is nonnegative. -/
theorem lineGap_nonneg_of_monotone {n : ℕ} {X : Fin n → ℝ} (hX : Monotone X)
    (i : Fin (n - 1)) : 0 ≤ lineGap X i := by
  rw [lineGap_eq]
  have hle : (⟨i.1, by omega⟩ : Fin n) ≤ ⟨i.1 + 1, by omega⟩ := by
    simp only [Fin.mk_le_mk]
    omega
  linarith [hX hle]

/-- Min-sum movement cost `cost₁(P, Q) = ∑ i, |q_i - p_i|` on the line. -/
def lineCostOne {n : ℕ} (P Q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, dist (P i) (Q i)

/-- Min-max movement cost `cost∞(P, Q) = max_i |q_i - p_i|` on the line (`0` if `n = 0`). -/
def lineCostInf {n : ℕ} (P Q : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i ↦ dist (P i) (Q i))
  else 0

/-- Movement cost on the line for objective `obj`. -/
def lineCost {n : ℕ} (obj : Objective) (P Q : Fin n → ℝ) : ℝ :=
  match obj with
  | .minSum => lineCostOne P Q
  | .minMax => lineCostInf P Q

/-- Min-sum specialization of `lineCost`. -/
@[simp]
theorem lineCost_minSum {n : ℕ} (P Q : Fin n → ℝ) :
    lineCost .minSum P Q = lineCostOne P Q := by rfl

/-- Min-max specialization of `lineCost`. -/
@[simp]
theorem lineCost_minMax {n : ℕ} (P Q : Fin n → ℝ) :
    lineCost .minMax P Q = lineCostInf P Q := by rfl

/-- Sum-of-distances formula for `lineCostOne`. -/
theorem lineCostOne_eq_sum_dist {n : ℕ} (P Q : Fin n → ℝ) :
    lineCostOne P Q = ∑ i : Fin n, dist (P i) (Q i) := by rfl

/-- Sum-of-absolute-differences formula for `lineCostOne`. -/
theorem lineCostOne_eq_sum_abs {n : ℕ} (P Q : Fin n → ℝ) :
    lineCostOne P Q = ∑ i : Fin n, |P i - Q i| := by
  simp only [lineCostOne, Real.dist_eq]

/-- `lineCostOne` is nonnegative. -/
theorem lineCostOne_nonneg {n : ℕ} (P Q : Fin n → ℝ) : 0 ≤ lineCostOne P Q :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- `lineCostInf` is nonnegative. -/
theorem lineCostInf_nonneg {n : ℕ} (P Q : Fin n → ℝ) : 0 ≤ lineCostInf P Q := by
  unfold lineCostInf
  split_ifs with h
  · exact le_trans dist_nonneg
      (Finset.le_sup' (f := fun i ↦ dist (P i) (Q i)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- `lineCost` is nonnegative for either objective. -/
theorem lineCost_nonneg {n : ℕ} (obj : Objective) (P Q : Fin n → ℝ) :
    0 ≤ lineCost obj P Q := by
  cases obj
  · exact lineCostOne_nonneg P Q
  · exact lineCostInf_nonneg P Q

/-- Formula for `lineCostInf` when `0 < n`. -/
theorem lineCostInf_eq_sup' {n : ℕ} (hn : 0 < n) (P Q : Fin n → ℝ) :
    lineCostInf P Q =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ dist (P i) (Q i)) := by
  unfold lineCostInf
  split_ifs
  rfl

/-- `lineCostInf` vanishes when `n = 0`. -/
theorem lineCostInf_of_not_pos {n : ℕ} (hn : ¬ 0 < n) (P Q : Fin n → ℝ) :
    lineCostInf P Q = 0 := by
  unfold lineCostInf
  split_ifs
  rfl

/-- Each coordinate movement distance is bounded above by `lineCostInf`. -/
theorem dist_le_lineCostInf {n : ℕ} (P Q : Fin n → ℝ) (i : Fin n) :
    dist (P i) (Q i) ≤ lineCostInf P Q := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  unfold lineCostInf
  split_ifs
  exact Finset.le_sup' (f := fun j ↦ dist (P j) (Q j)) (Finset.mem_univ i)

/-- Characterization of upper bounds on `lineCostInf` for nonempty point sets. -/
theorem lineCostInf_le_iff {n : ℕ} (hn : 0 < n) (P Q : Fin n → ℝ) {c : ℝ} :
    lineCostInf P Q ≤ c ↔ ∀ i : Fin n, dist (P i) (Q i) ≤ c := by
  unfold lineCostInf
  split_ifs
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Equality of pointwise movement distances implies equality of `lineCost`. -/
theorem lineCost_eq_of_dist_eq {n : ℕ} (obj : Objective) {P Q P' Q' : Fin n → ℝ}
    (h : ∀ i, dist (P i) (Q i) = dist (P' i) (Q' i)) :
    lineCost obj P Q = lineCost obj P' Q' := by
  cases obj
  · simp only [lineCost, lineCostOne, h]
  · simp only [lineCost, lineCostInf]
    split_ifs
    · congr 1
      ext i
      exact h i
    · rfl

/-- Scaling every coordinate distance by `c ≥ 0` scales `lineCost` by `c`. -/
theorem lineCost_scale {n : ℕ} (obj : Objective) {c : ℝ} (hc : 0 ≤ c)
    {P Q P' Q' : Fin n → ℝ} (h : ∀ i, dist (P i) (Q i) = c * dist (P' i) (Q' i)) :
    lineCost obj P Q = c * lineCost obj P' Q' := by
  cases obj
  · simp only [lineCost, lineCostOne, h, ← Finset.mul_sum]
  · by_cases hn : 0 < n
    · apply le_antisymm
      · rw [lineCost_minMax, lineCostInf_le_iff hn]
        intro i
        rw [h i]
        exact mul_le_mul_of_nonneg_left (dist_le_lineCostInf P' Q' i) hc
      · by_cases hc0 : c = 0
        · rw [hc0, zero_mul]
          exact lineCost_nonneg .minMax P Q
        · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          rw [← le_div_iff₀' hcpos, lineCost_minMax, lineCostInf_le_iff hn]
          intro i
          rw [le_div_iff₀' hcpos, ← h i]
          exact dist_le_lineCostInf P Q i
    · simp only [lineCost_minMax, lineCostInf]
      split_ifs
      simp only [mul_zero]

/-- Pointwise dominance `d(p_i, q_i) ≤ c * d(p'_i, q'_i)` implies `lineCost ≤ c * lineCost`. -/
theorem lineCost_le_mul_of_dist_le {n : ℕ} (obj : Objective) {c : ℝ} (hc : 0 ≤ c)
    {P Q P' Q' : Fin n → ℝ} (h : ∀ i, dist (P i) (Q i) ≤ c * dist (P' i) (Q' i)) :
    lineCost obj P Q ≤ c * lineCost obj P' Q' := by
  cases obj
  · simp only [lineCost, lineCostOne, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h i
  · by_cases hn : 0 < n
    · rw [lineCost_minMax, lineCostInf_le_iff hn]
      intro i
      exact le_trans (h i) (mul_le_mul_of_nonneg_left (dist_le_lineCostInf P' Q' i) hc)
    · simp only [lineCost_minMax, lineCostInf]
      split_ifs
      simp only [mul_zero, le_rfl]

/-- Order-preserving feasibility for linear Connectivity-Maintenance with threshold `r`:
`Q` is monotone and every consecutive gap is at most `r`. -/
def IsOrderedLineConnFeasible {n : ℕ} (r : ℝ) (Q : Fin n → ℝ) : Prop :=
  Monotone Q ∧ ∀ i : Fin (n - 1), lineGap Q i ≤ r

/-- Characterization of `IsOrderedLineConnFeasible`. -/
theorem isOrderedLineConnFeasible_iff {n : ℕ} {r : ℝ} {Q : Fin n → ℝ} :
    IsOrderedLineConnFeasible r Q ↔ Monotone Q ∧ ∀ i : Fin (n - 1), lineGap Q i ≤ r := by rfl

/-- Order-preserving feasibility for linear Points-Spreading with threshold `r`:
`Q` is monotone and every consecutive gap is at least `r`. -/
def IsOrderedLineSpreadFeasible {n : ℕ} (r : ℝ) (Q : Fin n → ℝ) : Prop :=
  Monotone Q ∧ ∀ i : Fin (n - 1), r ≤ lineGap Q i

/-- Characterization of `IsOrderedLineSpreadFeasible`. -/
theorem isOrderedLineSpreadFeasible_iff {n : ℕ} {r : ℝ} {Q : Fin n → ℝ} :
    IsOrderedLineSpreadFeasible r Q ↔ Monotone Q ∧ ∀ i : Fin (n - 1), r ≤ lineGap Q i := by rfl

/-- General feasibility for linear Connectivity-Maintenance with threshold `r`:
every gap between consecutive points in the final sorted order is at most `r`. -/
def IsLineConnFeasible {n : ℕ} (r : ℝ) (Q : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsOrderedLineConnFeasible r (Q ∘ σ)

/-- Characterization of `IsLineConnFeasible`. -/
theorem isLineConnFeasible_iff {n : ℕ} {r : ℝ} {Q : Fin n → ℝ} :
    IsLineConnFeasible r Q ↔ ∃ σ : Equiv.Perm (Fin n), IsOrderedLineConnFeasible r (Q ∘ σ) := by
  rfl

/-- General feasibility for linear Points-Spreading with threshold `r`:
every gap between consecutive points in the final sorted order is at least `r`. -/
def IsLineSpreadFeasible {n : ℕ} (r : ℝ) (Q : Fin n → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsOrderedLineSpreadFeasible r (Q ∘ σ)

/-- Characterization of `IsLineSpreadFeasible`. -/
theorem isLineSpreadFeasible_iff {n : ℕ} {r : ℝ} {Q : Fin n → ℝ} :
    IsLineSpreadFeasible r Q ↔
      ∃ σ : Equiv.Perm (Fin n), IsOrderedLineSpreadFeasible r (Q ∘ σ) := by rfl

/-- An order-preserving linear Connectivity-Maintenance solution is feasible in general. -/
theorem IsOrderedLineConnFeasible.to_feasible {n : ℕ} {r : ℝ} {Q : Fin n → ℝ}
    (hQ : IsOrderedLineConnFeasible r Q) : IsLineConnFeasible r Q :=
  ⟨Equiv.refl _, hQ⟩

/-- An order-preserving linear Points-Spreading solution is feasible in general. -/
theorem IsOrderedLineSpreadFeasible.to_feasible {n : ℕ} {r : ℝ} {Q : Fin n → ℝ}
    (hQ : IsOrderedLineSpreadFeasible r Q) : IsLineSpreadFeasible r Q :=
  ⟨Equiv.refl _, hQ⟩

/-- Optimal cost `OPT_conn(P)` for linear Connectivity-Maintenance with threshold `r`. -/
noncomputable def optLineConn {n : ℕ} (obj : Objective) (P : Fin n → ℝ) (r : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsLineConnFeasible r Q ∧ c = lineCost obj P Q }

/-- Optimal cost `OPT_spread(P)` for linear Points-Spreading with threshold `r`. -/
noncomputable def optLineSpread {n : ℕ} (obj : Objective) (P : Fin n → ℝ) (r : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsLineSpreadFeasible r Q ∧ c = lineCost obj P Q }

/-- Formula for `optLineConn` as an infimum over feasible costs. -/
theorem optLineConn_eq_sInf {n : ℕ} (obj : Objective) (P : Fin n → ℝ) (r : ℝ) :
    optLineConn obj P r =
      sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsLineConnFeasible r Q ∧ c = lineCost obj P Q } := by rfl

/-- Formula for `optLineSpread` as an infimum over feasible costs. -/
theorem optLineSpread_eq_sInf {n : ℕ} (obj : Objective) (P : Fin n → ℝ) (r : ℝ) :
    optLineSpread obj P r =
      sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsLineSpreadFeasible r Q ∧ c = lineCost obj P Q } := by rfl

/-- Every feasible solution upper-bounds `optLineConn`. -/
theorem optLineConn_le {n : ℕ} (obj : Objective) {P Q : Fin n → ℝ} {r : ℝ}
    (hQ : IsLineConnFeasible r Q) : optLineConn obj P r ≤ lineCost obj P Q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q', _, rfl⟩
    exact lineCost_nonneg obj P Q'
  · exact ⟨Q, hQ, rfl⟩

/-- A lower bound valid on all feasible solutions lower-bounds `optLineConn`. -/
theorem le_optLineConn {n : ℕ} (obj : Objective) {P : Fin n → ℝ} {r c : ℝ}
    (hne : ∃ Q : Fin n → ℝ, IsLineConnFeasible r Q)
    (hc : ∀ Q : Fin n → ℝ, IsLineConnFeasible r Q → c ≤ lineCost obj P Q) :
    c ≤ optLineConn obj P r := by
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := hne
    exact ⟨lineCost obj P Q, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hc Q hQ

/-- Every feasible solution upper-bounds `optLineSpread`. -/
theorem optLineSpread_le {n : ℕ} (obj : Objective) {P Q : Fin n → ℝ} {r : ℝ}
    (hQ : IsLineSpreadFeasible r Q) : optLineSpread obj P r ≤ lineCost obj P Q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q', _, rfl⟩
    exact lineCost_nonneg obj P Q'
  · exact ⟨Q, hQ, rfl⟩

/-- A lower bound valid on all feasible solutions lower-bounds `optLineSpread`. -/
theorem le_optLineSpread {n : ℕ} (obj : Objective) {P : Fin n → ℝ} {r c : ℝ}
    (hne : ∃ Q : Fin n → ℝ, IsLineSpreadFeasible r Q)
    (hc : ∀ Q : Fin n → ℝ, IsLineSpreadFeasible r Q → c ≤ lineCost obj P Q) :
    c ≤ optLineSpread obj P r := by
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := hne
    exact ⟨lineCost obj P Q, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hc Q hQ

/-! ### Individual-Threshold Linear Domain Definitions (Section 5) -/

/-- Pairwise threshold `r_{i,j} = (r_i + r_j) / 2` for individual thresholds `r : Fin n → ℝ`. -/
noncomputable def pairThreshold {n : ℕ} (r : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (r i + r j) / 2

/-- Consecutive threshold `r_{i, i+1} = (r_i + r_{i+1}) / 2` for `i : Fin (n - 1)`. -/
noncomputable def consecThreshold {n : ℕ} (r : Fin n → ℝ) (i : Fin (n - 1)) : ℝ :=
  pairThreshold r ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Equation lemma for `pairThreshold`. -/
theorem pairThreshold_eq {n : ℕ} (r : Fin n → ℝ) (i j : Fin n) :
    pairThreshold r i j = (r i + r j) / 2 := by rfl

/-- Equation lemma for `consecThreshold`. -/
theorem consecThreshold_eq {n : ℕ} (r : Fin n → ℝ) (i : Fin (n - 1)) :
    consecThreshold r i = (r ⟨i.1, by omega⟩ + r ⟨i.1 + 1, by omega⟩) / 2 := by rfl

/-- Uniform individual thresholds evaluate to the common threshold `r`. -/
theorem consecThreshold_const {n : ℕ} (r : ℝ) (i : Fin (n - 1)) :
    consecThreshold (fun _ : Fin n ↦ r) i = r := by
  rw [consecThreshold_eq]
  ring

/-- Consecutive thresholds are positive when all individual thresholds are positive. -/
theorem consecThreshold_pos {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (i : Fin (n - 1)) :
    0 < consecThreshold r i := by
  rw [consecThreshold_eq]
  linarith [hr ⟨i.1, by omega⟩, hr ⟨i.1 + 1, by omega⟩]

/-- Feasibility for the adapted order-preserving linear Connectivity-Maintenance problem
with individual thresholds `r : Fin n → ℝ` (Section 5). -/
def IsIndLineConnFeasible {n : ℕ} (r : Fin n → ℝ) (Q : Fin n → ℝ) : Prop :=
  Monotone Q ∧ ∀ i : Fin (n - 1), lineGap Q i ≤ consecThreshold r i

/-- Characterization of `IsIndLineConnFeasible`. -/
theorem isIndLineConnFeasible_iff {n : ℕ} {r : Fin n → ℝ} {Q : Fin n → ℝ} :
    IsIndLineConnFeasible r Q ↔
      Monotone Q ∧ ∀ i : Fin (n - 1), lineGap Q i ≤ consecThreshold r i := by rfl

/-- Feasibility for the adapted order-preserving linear Points-Spreading problem
with individual thresholds `r : Fin n → ℝ` (Section 5). -/
def IsIndLineSpreadFeasible {n : ℕ} (r : Fin n → ℝ) (Q : Fin n → ℝ) : Prop :=
  Monotone Q ∧ ∀ i : Fin (n - 1), consecThreshold r i ≤ lineGap Q i

/-- Characterization of `IsIndLineSpreadFeasible`. -/
theorem isIndLineSpreadFeasible_iff {n : ℕ} {r : Fin n → ℝ} {Q : Fin n → ℝ} :
    IsIndLineSpreadFeasible r Q ↔
      Monotone Q ∧ ∀ i : Fin (n - 1), consecThreshold r i ≤ lineGap Q i := by rfl

/-- Optimal cost `OPT_conn(P)` for individual-threshold order-preserving linear
Connectivity-Maintenance. -/
noncomputable def optIndLineConn {n : ℕ} (obj : Objective) (P r : Fin n → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsIndLineConnFeasible r Q ∧ c = lineCost obj P Q }

/-- Optimal cost `OPT_spread(P)` for individual-threshold order-preserving linear
Points-Spreading. -/
noncomputable def optIndLineSpread {n : ℕ} (obj : Objective) (P r : Fin n → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q ∧ c = lineCost obj P Q }

/-- Formula for `optIndLineConn` as an infimum over feasible costs. -/
theorem optIndLineConn_eq_sInf {n : ℕ} (obj : Objective) (P r : Fin n → ℝ) :
    optIndLineConn obj P r =
      sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsIndLineConnFeasible r Q ∧ c = lineCost obj P Q } := by rfl

/-- Formula for `optIndLineSpread` as an infimum over feasible costs. -/
theorem optIndLineSpread_eq_sInf {n : ℕ} (obj : Objective) (P r : Fin n → ℝ) :
    optIndLineSpread obj P r =
      sInf { c : ℝ | ∃ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q ∧ c = lineCost obj P Q } := by
  rfl

/-- Every feasible solution upper-bounds `optIndLineConn`. -/
theorem optIndLineConn_le {n : ℕ} (obj : Objective) {P Q r : Fin n → ℝ}
    (hQ : IsIndLineConnFeasible r Q) : optIndLineConn obj P r ≤ lineCost obj P Q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q', _, rfl⟩
    exact lineCost_nonneg obj P Q'
  · exact ⟨Q, hQ, rfl⟩

/-- A lower bound valid on all feasible solutions lower-bounds `optIndLineConn`. -/
theorem le_optIndLineConn {n : ℕ} (obj : Objective) {P r : Fin n → ℝ} {c : ℝ}
    (hne : ∃ Q : Fin n → ℝ, IsIndLineConnFeasible r Q)
    (hc : ∀ Q : Fin n → ℝ, IsIndLineConnFeasible r Q → c ≤ lineCost obj P Q) :
    c ≤ optIndLineConn obj P r := by
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := hne
    exact ⟨lineCost obj P Q, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hc Q hQ

/-- Every feasible solution upper-bounds `optIndLineSpread`. -/
theorem optIndLineSpread_le {n : ℕ} (obj : Objective) {P Q r : Fin n → ℝ}
    (hQ : IsIndLineSpreadFeasible r Q) : optIndLineSpread obj P r ≤ lineCost obj P Q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q', _, rfl⟩
    exact lineCost_nonneg obj P Q'
  · exact ⟨Q, hQ, rfl⟩

/-- A lower bound valid on all feasible solutions lower-bounds `optIndLineSpread`. -/
theorem le_optIndLineSpread {n : ℕ} (obj : Objective) {P r : Fin n → ℝ} {c : ℝ}
    (hne : ∃ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q)
    (hc : ∀ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q → c ≤ lineCost obj P Q) :
    c ≤ optIndLineSpread obj P r := by
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := hne
    exact ⟨lineCost obj P Q, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hc Q hQ

/-! ### Cyclic Domain Definitions on `AddCircle L` -/

/-- Length `c(p, q) ∈ [0, L)` of the clockwise arc from `p` to `q` on `AddCircle L`. -/
noncomputable def cwArc (L : ℝ) (hL : 0 < L) (p q : AddCircle L) : ℝ :=
  (QuotientAddGroup.equivIcoMod hL 0 (q - p)).1

/-- `cwArc L hL p q` lies in `[0, L)`. -/
theorem cwArc_mem_Ico {L : ℝ} (hL : 0 < L) (p q : AddCircle L) :
    cwArc L hL p q ∈ Set.Ico 0 L := by
  unfold cwArc
  simpa only [zero_add] using (QuotientAddGroup.equivIcoMod hL 0 (q - p)).2

/-- `cwArc` is nonnegative. -/
theorem cwArc_nonneg {L : ℝ} (hL : 0 < L) (p q : AddCircle L) :
    0 ≤ cwArc L hL p q :=
  (cwArc_mem_Ico hL p q).1

/-- `cwArc` is strictly less than the cycle length `L`. -/
theorem cwArc_lt {L : ℝ} (hL : 0 < L) (p q : AddCircle L) :
    cwArc L hL p q < L :=
  (cwArc_mem_Ico hL p q).2

/-- Coercing `cwArc L hL p q` back into `AddCircle L` recovers `q - p`. -/
theorem coe_cwArc {L : ℝ} (hL : 0 < L) (p q : AddCircle L) :
    (cwArc L hL p q : AddCircle L) = q - p := by
  unfold cwArc
  exact (QuotientAddGroup.equivIcoMod hL 0).left_inv (q - p)

/-- Adding `t ∈ [0, L)` clockwise to `p` produces clockwise arc length `t`. -/
theorem cwArc_coe_of_mem_Ico {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : t ∈ Set.Ico 0 L)
    (p : AddCircle L) : cwArc L hL p (p + (t : AddCircle L)) = t := by
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + L) := by simpa only [zero_add] using ht
  have hsub : p + (t : AddCircle L) - p = (t : AddCircle L) := add_sub_cancel_left p _
  unfold cwArc
  rw [hsub]
  have hinv := (QuotientAddGroup.equivIcoMod hL 0).right_inv ⟨t, ht'⟩
  exact congrArg Subtype.val hinv

/-- The clockwise arc length from any point to itself is `0`. -/
theorem cwArc_self {L : ℝ} (hL : 0 < L) (p : AddCircle L) : cwArc L hL p p = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 L := ⟨le_rfl, hL⟩
  simpa only [AddCircle.coe_zero, add_zero] using cwArc_coe_of_mem_Ico hL h0 p

/-- For distinct points `p ≠ q` on `AddCircle L`, the clockwise and counterclockwise arc lengths
sum to `L`. -/
theorem cwArc_add_symm {L : ℝ} (hL : 0 < L) {p q : AddCircle L} (hpq : p ≠ q) :
    cwArc L hL p q + cwArc L hL q p = L := by
  set t := cwArc L hL p q with ht_def
  have ht_mem : t ∈ Set.Ico 0 L := cwArc_mem_Ico hL p q
  have ht_pos : 0 < t := by
    by_contra hle
    have ht0 : t = 0 := le_antisymm (not_lt.mp hle) ht_mem.1
    have hq : q - p = 0 := by rw [← coe_cwArc hL p q, ← ht_def, ht0, AddCircle.coe_zero]
    exact hpq (sub_eq_zero.mp hq).symm
  have hlt : L - t ∈ Set.Ico 0 L := ⟨by linarith [ht_mem.2], by linarith⟩
  have hqp : p = q + ((L - t : ℝ) : AddCircle L) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, ht_def, coe_cwArc hL p q]
    abel
  have hsymm : cwArc L hL q p = L - t := by
    conv_lhs => rw [hqp]
    exact cwArc_coe_of_mem_Ico hL hlt q
  linarith

/-- The paper's cyclic metric `min {c(p, q), c(q, p)}` coincides identically with Mathlib's
`NormedAddCommGroup` distance `dist p q` on `AddCircle L`. -/
theorem min_cwArc_eq_dist {L : ℝ} (hL : 0 < L) (p q : AddCircle L) :
    min (cwArc L hL p q) (cwArc L hL q p) = dist p q := by
  by_cases hpq : p = q
  · subst hpq
    simp only [cwArc_self, min_self, dist_self]
  · set t := cwArc L hL p q with ht_def
    have ht_mem : t ∈ Set.Ico 0 L := cwArc_mem_Ico hL p q
    have hsymm : cwArc L hL q p = L - t := by linarith [cwArc_add_symm hL hpq]
    have hdist : dist p q = ‖(t : AddCircle L)‖ := by
      rw [dist_comm, dist_eq_norm, ht_def, coe_cwArc hL p q]
    rw [hsymm, hdist]
    by_cases hhalf : t ≤ L / 2
    · rw [min_eq_left (by linarith)]
      have habs : |t| ≤ |L| / 2 := by
        rw [abs_of_nonneg ht_mem.1, abs_of_pos hL]
        exact hhalf
      rw [(AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr habs, abs_of_nonneg ht_mem.1]
    · push Not at hhalf
      rw [min_eq_right (by linarith)]
      have hcoe : (t : AddCircle L) = ((t - L : ℝ) : AddCircle L) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      rw [hcoe]
      have habs : |t - L| ≤ |L| / 2 := by
        rw [abs_of_neg (by linarith [ht_mem.2]), abs_of_pos hL]
        linarith
      rw [(AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr habs,
        abs_of_neg (by linarith [ht_mem.2])]
      ring

/-- The `i`-th cyclic gap of a lifted `n`-tuple `X : Fin n → ℝ` on a cycle of length `L`:
`X (i + 1) - X i` for `i + 1 < n`, and `X 0 + L - X (n - 1)` for `i = n - 1`. -/
def cyclicGap {n : ℕ} (L : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then
    X ⟨i.1 + 1, h⟩ - X i
  else
    X ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2⟩ + L - X i

/-- Formula for non-wrapping cyclic gaps (`i + 1 < n`). -/
theorem cyclicGap_lt {n : ℕ} (L : ℝ) (X : Fin n → ℝ) (i : Fin n) (h : i.1 + 1 < n) :
    cyclicGap L X i = X ⟨i.1 + 1, h⟩ - X i := by
  unfold cyclicGap
  split_ifs
  rfl

/-- Formula for the wrap-around cyclic gap (`i + 1 = n`). -/
theorem cyclicGap_last {n : ℕ} (L : ℝ) (X : Fin n → ℝ) (i : Fin n) (h : ¬ i.1 + 1 < n) :
    cyclicGap L X i = X ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2⟩ + L - X i := by
  unfold cyclicGap
  split_ifs
  rfl

/-- `X : Fin n → ℝ` is a sorted lift of a permutation of `Q : Fin n → AddCircle L` within
a single revolution of length `L`. -/
def IsCyclicLift {n : ℕ} (L : ℝ) (Q : Fin n → AddCircle L) (X : Fin n → ℝ) : Prop :=
  Monotone X ∧
  (∀ h : 0 < n, X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ X ⟨0, h⟩ + L) ∧
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (X i : AddCircle L) = Q (σ i)

/-- Characterization of `IsCyclicLift`. -/
theorem isCyclicLift_iff {n : ℕ} {L : ℝ} {Q : Fin n → AddCircle L} {X : Fin n → ℝ} :
    IsCyclicLift L Q X ↔
      Monotone X ∧
      (∀ h : 0 < n, X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ X ⟨0, h⟩ + L) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (X i : AddCircle L) = Q (σ i) := by rfl

/-- `X : Fin n → ℝ` is a sorted lift of `Q : Fin n → AddCircle L` preserving the cyclic index
order of `Q` (agreeing with a cyclic shift `i ↦ Q ((i + k) mod n)`). -/
def IsOrderedCyclicLift {n : ℕ} (L : ℝ) (Q : Fin n → AddCircle L) (X : Fin n → ℝ) : Prop :=
  Monotone X ∧
  (∀ h : 0 < n, X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ X ⟨0, h⟩ + L) ∧
  ∃ k : ℕ, ∀ i : Fin n,
    (X i : AddCircle L) = Q ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Characterization of `IsOrderedCyclicLift`. -/
theorem isOrderedCyclicLift_iff {n : ℕ} {L : ℝ} {Q : Fin n → AddCircle L} {X : Fin n → ℝ} :
    IsOrderedCyclicLift L Q X ↔
      Monotone X ∧
      (∀ h : 0 < n, X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ≤ X ⟨0, h⟩ + L) ∧
      ∃ k : ℕ, ∀ i : Fin n,
        (X i : AddCircle L) =
          Q ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩ := by rfl

/-- Cyclic Connectivity-Maintenance feasibility on `AddCircle L` with threshold `r`:
every cyclic gap between consecutive points in the final cyclic order is at most `r`. -/
def IsCyclicConnFeasible {n : ℕ} (L r : ℝ) (Q : Fin n → AddCircle L) : Prop :=
  ∃ X : Fin n → ℝ, IsCyclicLift L Q X ∧ ∀ i : Fin n, cyclicGap L X i ≤ r

/-- Characterization of `IsCyclicConnFeasible`. -/
theorem isCyclicConnFeasible_iff {n : ℕ} {L r : ℝ} {Q : Fin n → AddCircle L} :
    IsCyclicConnFeasible L r Q ↔
      ∃ X : Fin n → ℝ, IsCyclicLift L Q X ∧ ∀ i : Fin n, cyclicGap L X i ≤ r := by rfl

/-- Cyclic Points-Spreading feasibility on `AddCircle L` with threshold `r`:
every cyclic gap between consecutive points in the final cyclic order is at least `r`. -/
def IsCyclicSpreadFeasible {n : ℕ} (L r : ℝ) (Q : Fin n → AddCircle L) : Prop :=
  ∃ X : Fin n → ℝ, IsCyclicLift L Q X ∧ ∀ i : Fin n, r ≤ cyclicGap L X i

/-- Characterization of `IsCyclicSpreadFeasible`. -/
theorem isCyclicSpreadFeasible_iff {n : ℕ} {L r : ℝ} {Q : Fin n → AddCircle L} :
    IsCyclicSpreadFeasible L r Q ↔
      ∃ X : Fin n → ℝ, IsCyclicLift L Q X ∧ ∀ i : Fin n, r ≤ cyclicGap L X i := by rfl

/-- Min-sum movement cost `cost₁(P, Q) = ∑ i, d(p_i, q_i)` on `AddCircle L`. -/
noncomputable def cyclicCostOne {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) : ℝ :=
  ∑ i : Fin n, dist (P i) (Q i)

/-- Min-max movement cost `cost∞(P, Q) = max_i d(p_i, q_i)` on `AddCircle L` (`0` if `n = 0`). -/
noncomputable def cyclicCostInf {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i ↦ dist (P i) (Q i))
  else 0

/-- Movement cost on `AddCircle L` for objective `obj`. -/
noncomputable def cyclicCost {n : ℕ} (L : ℝ) (obj : Objective)
    (P Q : Fin n → AddCircle L) : ℝ :=
  match obj with
  | .minSum => cyclicCostOne L P Q
  | .minMax => cyclicCostInf L P Q

/-- Min-sum specialization of `cyclicCost`. -/
@[simp]
theorem cyclicCost_minSum {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) :
    cyclicCost L .minSum P Q = cyclicCostOne L P Q := by rfl

/-- Min-max specialization of `cyclicCost`. -/
@[simp]
theorem cyclicCost_minMax {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) :
    cyclicCost L .minMax P Q = cyclicCostInf L P Q := by rfl

/-- Sum-of-distances formula for `cyclicCostOne`. -/
theorem cyclicCostOne_eq_sum_dist {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) :
    cyclicCostOne L P Q = ∑ i : Fin n, dist (P i) (Q i) := by rfl

/-- `cyclicCostOne` is nonnegative. -/
theorem cyclicCostOne_nonneg {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) :
    0 ≤ cyclicCostOne L P Q :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- `cyclicCostInf` is nonnegative. -/
theorem cyclicCostInf_nonneg {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) :
    0 ≤ cyclicCostInf L P Q := by
  unfold cyclicCostInf
  split_ifs with h
  · exact le_trans dist_nonneg
      (Finset.le_sup' (f := fun i ↦ dist (P i) (Q i)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- `cyclicCost` is nonnegative for either objective. -/
theorem cyclicCost_nonneg {n : ℕ} (L : ℝ) (obj : Objective) (P Q : Fin n → AddCircle L) :
    0 ≤ cyclicCost L obj P Q := by
  cases obj
  · exact cyclicCostOne_nonneg L P Q
  · exact cyclicCostInf_nonneg L P Q

/-- Formula for `cyclicCostInf` when `0 < n`. -/
theorem cyclicCostInf_eq_sup' {n : ℕ} (hn : 0 < n) (L : ℝ) (P Q : Fin n → AddCircle L) :
    cyclicCostInf L P Q =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ dist (P i) (Q i)) := by
  unfold cyclicCostInf
  split_ifs
  rfl

/-- `cyclicCostInf` vanishes when `n = 0`. -/
theorem cyclicCostInf_of_not_pos {n : ℕ} (hn : ¬ 0 < n) (L : ℝ) (P Q : Fin n → AddCircle L) :
    cyclicCostInf L P Q = 0 := by
  unfold cyclicCostInf
  split_ifs
  rfl

/-- Each coordinate movement distance is bounded above by `cyclicCostInf`. -/
theorem dist_le_cyclicCostInf {n : ℕ} (L : ℝ) (P Q : Fin n → AddCircle L) (i : Fin n) :
    dist (P i) (Q i) ≤ cyclicCostInf L P Q := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  unfold cyclicCostInf
  split_ifs
  exact Finset.le_sup' (f := fun j ↦ dist (P j) (Q j)) (Finset.mem_univ i)

/-- Characterization of upper bounds on `cyclicCostInf` for nonempty point sets. -/
theorem cyclicCostInf_le_iff {n : ℕ} (hn : 0 < n) (L : ℝ) (P Q : Fin n → AddCircle L) {c : ℝ} :
    cyclicCostInf L P Q ≤ c ↔ ∀ i : Fin n, dist (P i) (Q i) ≤ c := by
  unfold cyclicCostInf
  split_ifs
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Pointwise cyclic distance bound implies scaled `cyclicCost` bound. -/
theorem cyclicCost_le_mul_of_dist_le {n : ℕ} {L L' : ℝ} (obj : Objective) {c : ℝ} (hc : 0 ≤ c)
    {P Q : Fin n → AddCircle L} {P' Q' : Fin n → AddCircle L'}
    (h : ∀ i, dist (P i) (Q i) ≤ c * dist (P' i) (Q' i)) :
    cyclicCost L obj P Q ≤ c * cyclicCost L' obj P' Q' := by
  cases obj
  · simp only [cyclicCost, cyclicCostOne, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h i
  · by_cases hn : 0 < n
    · rw [cyclicCost_minMax, cyclicCostInf_le_iff hn]
      intro i
      exact le_trans (h i) (mul_le_mul_of_nonneg_left (dist_le_cyclicCostInf L' P' Q' i) hc)
    · simp only [cyclicCost_minMax, cyclicCostInf]
      split_ifs
      simp only [mul_zero, le_rfl]

/-- Pointwise cyclic distance scaling implies scaled `cyclicCost` equality. -/
theorem cyclicCost_eq_mul_of_dist_eq {n : ℕ} {L L' : ℝ} (obj : Objective) {c : ℝ} (hc : 0 ≤ c)
    {P Q : Fin n → AddCircle L} {P' Q' : Fin n → AddCircle L'}
    (h : ∀ i, dist (P i) (Q i) = c * dist (P' i) (Q' i)) :
    cyclicCost L obj P Q = c * cyclicCost L' obj P' Q' := by
  cases obj
  · simp only [cyclicCost, cyclicCostOne, h, ← Finset.mul_sum]
  · by_cases hn : 0 < n
    · apply le_antisymm
      · exact cyclicCost_le_mul_of_dist_le .minMax hc fun i ↦ (h i).le
      · by_cases hc0 : c = 0
        · rw [hc0, zero_mul]
          exact cyclicCost_nonneg L .minMax P Q
        · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          rw [← le_div_iff₀' hcpos, cyclicCost_minMax, cyclicCostInf_le_iff hn]
          intro i
          rw [le_div_iff₀' hcpos, ← h i]
          exact dist_le_cyclicCostInf L P Q i
    · simp only [cyclicCost_minMax, cyclicCostInf]
      split_ifs
      simp only [mul_zero]

/-- Optimal cost `OPT_conn(P)` for cyclic Connectivity-Maintenance on `AddCircle L`. -/
noncomputable def optCyclicConn {n : ℕ} (L : ℝ) (obj : Objective)
    (P : Fin n → AddCircle L) (r : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ Q : Fin n → AddCircle L, IsCyclicConnFeasible L r Q ∧ c = cyclicCost L obj P Q }

/-- Optimal cost `OPT_spread(P)` for cyclic Points-Spreading on `AddCircle L`. -/
noncomputable def optCyclicSpread {n : ℕ} (L : ℝ) (obj : Objective)
    (P : Fin n → AddCircle L) (r : ℝ) : ℝ :=
  sInf { c : ℝ |
    ∃ Q : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q ∧ c = cyclicCost L obj P Q }

/-- Formula for `optCyclicConn` as an infimum over feasible costs. -/
theorem optCyclicConn_eq_sInf {n : ℕ} (L : ℝ) (obj : Objective)
    (P : Fin n → AddCircle L) (r : ℝ) :
    optCyclicConn L obj P r =
      sInf { c : ℝ |
        ∃ Q : Fin n → AddCircle L, IsCyclicConnFeasible L r Q ∧ c = cyclicCost L obj P Q } := by
  rfl

/-- Formula for `optCyclicSpread` as an infimum over feasible costs. -/
theorem optCyclicSpread_eq_sInf {n : ℕ} (L : ℝ) (obj : Objective)
    (P : Fin n → AddCircle L) (r : ℝ) :
    optCyclicSpread L obj P r =
      sInf { c : ℝ |
        ∃ Q : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q ∧ c = cyclicCost L obj P Q } := by
  rfl

/-- Every feasible solution upper-bounds `optCyclicConn`. -/
theorem optCyclicConn_le {n : ℕ} (L : ℝ) (obj : Objective) {P Q : Fin n → AddCircle L} {r : ℝ}
    (hQ : IsCyclicConnFeasible L r Q) : optCyclicConn L obj P r ≤ cyclicCost L obj P Q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q', _, rfl⟩
    exact cyclicCost_nonneg L obj P Q'
  · exact ⟨Q, hQ, rfl⟩

/-- A lower bound valid on all feasible solutions lower-bounds `optCyclicConn`. -/
theorem le_optCyclicConn {n : ℕ} (L : ℝ) (obj : Objective) {P : Fin n → AddCircle L} {r c : ℝ}
    (hne : ∃ Q : Fin n → AddCircle L, IsCyclicConnFeasible L r Q)
    (hc : ∀ Q : Fin n → AddCircle L, IsCyclicConnFeasible L r Q → c ≤ cyclicCost L obj P Q) :
    c ≤ optCyclicConn L obj P r := by
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := hne
    exact ⟨cyclicCost L obj P Q, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hc Q hQ

/-- Every feasible solution upper-bounds `optCyclicSpread`. -/
theorem optCyclicSpread_le {n : ℕ} (L : ℝ) (obj : Objective) {P Q : Fin n → AddCircle L} {r : ℝ}
    (hQ : IsCyclicSpreadFeasible L r Q) : optCyclicSpread L obj P r ≤ cyclicCost L obj P Q := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q', _, rfl⟩
    exact cyclicCost_nonneg L obj P Q'
  · exact ⟨Q, hQ, rfl⟩

/-- A lower bound valid on all feasible solutions lower-bounds `optCyclicSpread`. -/
theorem le_optCyclicSpread {n : ℕ} (L : ℝ) (obj : Objective) {P : Fin n → AddCircle L} {r c : ℝ}
    (hne : ∃ Q : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q)
    (hc : ∀ Q : Fin n → AddCircle L, IsCyclicSpreadFeasible L r Q → c ≤ cyclicCost L obj P Q) :
    c ≤ optCyclicSpread L obj P r := by
  apply le_csInf
  · obtain ⟨Q, hQ⟩ := hne
    exact ⟨cyclicCost L obj P Q, Q, hQ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hc Q hQ

/-- A signed shortest displacement `d ∈ [-L/2, L/2]` representing a chosen shortest movement
arc from `p` to `q` on `AddCircle L` (`q = p + d`). -/
def IsShortestDisp (L : ℝ) (p q : AddCircle L) (d : ℝ) : Prop :=
  |d| ≤ L / 2 ∧ p + (d : AddCircle L) = q

/-- Characterization of `IsShortestDisp`. -/
theorem isShortestDisp_iff {L : ℝ} {p q : AddCircle L} {d : ℝ} :
    IsShortestDisp L p q d ↔ |d| ≤ L / 2 ∧ p + (d : AddCircle L) = q := by rfl

/-- The open movement arc from `p` with signed displacement `d` crosses `x ∈ AddCircle L`:
`x` lies strictly in the interior of the clockwise arc `(p, p + d)` when `d > 0`, or strictly
in the interior of the counterclockwise arc `(p + d, p)` when `d < 0`. -/
def arcCrosses (L : ℝ) (p : AddCircle L) (d : ℝ) (x : AddCircle L) : Prop :=
  (0 < d ∧ ∃ t : ℝ, 0 < t ∧ t < d ∧ x = p + (t : AddCircle L)) ∨
  (d < 0 ∧ ∃ t : ℝ, d < t ∧ t < 0 ∧ x = p + (t : AddCircle L))

/-- Characterization of `arcCrosses`. -/
theorem arcCrosses_iff {L : ℝ} {p x : AddCircle L} {d : ℝ} :
    arcCrosses L p d x ↔
      (0 < d ∧ ∃ t : ℝ, 0 < t ∧ t < d ∧ x = p + (t : AddCircle L)) ∨
      (d < 0 ∧ ∃ t : ℝ, d < t ∧ t < 0 ∧ x = p + (t : AddCircle L)) := by rfl

/-! ### Real-RAM Operation Cost Model via `Cslib.FreeM` -/

/-- Primitive unit-cost operations of a Real-RAM algorithm on real coordinates (`ℝ`):
field arithmetic, order comparisons, and constant-time control/data-structure steps.
Interpreted over `Cslib.FreeM` so every operation is structurally counted by
`Cslib.FreeM.countQueries`. -/
inductive RealRAMOp : Type → Type where
  /-- Real addition `a + b`. -/
  | add (a b : ℝ) : RealRAMOp ℝ
  /-- Real subtraction `a - b`. -/
  | sub (a b : ℝ) : RealRAMOp ℝ
  /-- Real multiplication `a * b`. -/
  | mul (a b : ℝ) : RealRAMOp ℝ
  /-- Real division `a / b`. -/
  | div (a b : ℝ) : RealRAMOp ℝ
  /-- Real order comparison `a ≤ b`. -/
  | le (a b : ℝ) : RealRAMOp Bool
  /-- Constant-time structural/control-flow step. -/
  | step : RealRAMOp PUnit

namespace RealRAMOp

/-- Honest Real-RAM oracle interpreting `RealRAMOp` via exact operations on `ℝ`. -/
@[expose] noncomputable def honest : {ι : Type} → RealRAMOp ι → ι
  | _, .add a b => a + b
  | _, .sub a b => a - b
  | _, .mul a b => a * b
  | _, .div a b => a / b
  | _, .le a b => @ite _ (a ≤ b) (Classical.propDecidable _) true false
  | _, .step => PUnit.unit

/-- Lift real addition into `FreeM RealRAMOp`. -/
abbrev doAdd (a b : ℝ) : FreeM RealRAMOp ℝ := FreeM.lift (.add a b)

/-- Lift real subtraction into `FreeM RealRAMOp`. -/
abbrev doSub (a b : ℝ) : FreeM RealRAMOp ℝ := FreeM.lift (.sub a b)

/-- Lift real multiplication into `FreeM RealRAMOp`. -/
abbrev doMul (a b : ℝ) : FreeM RealRAMOp ℝ := FreeM.lift (.mul a b)

/-- Lift real division into `FreeM RealRAMOp`. -/
abbrev doDiv (a b : ℝ) : FreeM RealRAMOp ℝ := FreeM.lift (.div a b)

/-- Lift real comparison `a ≤ b` into `FreeM RealRAMOp`. -/
abbrev doLe (a b : ℝ) : FreeM RealRAMOp Bool := FreeM.lift (.le a b)

/-- Charge one unit-cost structural/control step in `FreeM RealRAMOp`. -/
abbrev doStep : FreeM RealRAMOp PUnit := FreeM.lift .step

/-- Lift real `max a b` using one comparison into `FreeM RealRAMOp`. -/
def doMax (a b : ℝ) : FreeM RealRAMOp ℝ := do
  let h ← doLe a b
  pure (if h then b else a)

/-- Lift real `min a b` using one comparison into `FreeM RealRAMOp`. -/
def doMin (a b : ℝ) : FreeM RealRAMOp ℝ := do
  let h ← doLe a b
  pure (if h then a else b)

/-- Honest evaluation of `add`. -/
@[simp]
theorem honest_add (a b : ℝ) : honest (.add a b) = a + b := by rfl

/-- Honest evaluation of `sub`. -/
@[simp]
theorem honest_sub (a b : ℝ) : honest (.sub a b) = a - b := by rfl

/-- Honest evaluation of `mul`. -/
@[simp]
theorem honest_mul (a b : ℝ) : honest (.mul a b) = a * b := by rfl

/-- Honest evaluation of `div`. -/
@[simp]
theorem honest_div (a b : ℝ) : honest (.div a b) = a / b := by rfl

/-- Honest evaluation of `step`. -/
@[simp]
theorem honest_step : honest .step = PUnit.unit := by rfl

/-- Evaluation of `doAdd` under the honest oracle. -/
theorem eval_doAdd (a b : ℝ) : (doAdd a b).eval honest = a + b := by rfl

/-- Evaluation of `doSub` under the honest oracle. -/
theorem eval_doSub (a b : ℝ) : (doSub a b).eval honest = a - b := by rfl

/-- Evaluation of `doMul` under the honest oracle. -/
theorem eval_doMul (a b : ℝ) : (doMul a b).eval honest = a * b := by rfl

/-- Evaluation of `doDiv` under the honest oracle. -/
theorem eval_doDiv (a b : ℝ) : (doDiv a b).eval honest = a / b := by rfl

/-- Evaluation of `doStep` under the honest oracle. -/
theorem eval_doStep : doStep.eval honest = PUnit.unit := by rfl

/-- Evaluation of `doLe` equals `true` iff `a ≤ b`. -/
theorem eval_doLe_eq_true (a b : ℝ) : (doLe a b).eval honest = true ↔ a ≤ b := by
  change (@ite _ (a ≤ b) (Classical.propDecidable _) true false = true) ↔ a ≤ b
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Evaluation of `doMax` under the honest oracle. -/
@[simp]
theorem eval_doMax (a b : ℝ) : (doMax a b).eval honest = max a b := by
  unfold doMax
  rw [FreeM.eval_bind, FreeM.eval_pure]
  by_cases h : a ≤ b
  · have ht : (doLe a b).eval honest = true := (eval_doLe_eq_true a b).mpr h
    rw [ht]
    simp [max_eq_right h]
  · have hf : (doLe a b).eval honest = false := by
      cases hval : (doLe a b).eval honest
      · rfl
      · exact absurd ((eval_doLe_eq_true a b).mp hval) h
    rw [hf]
    simp [max_eq_left (le_of_not_ge h)]

/-- Evaluation of `doMin` under the honest oracle. -/
@[simp]
theorem eval_doMin (a b : ℝ) : (doMin a b).eval honest = min a b := by
  unfold doMin
  rw [FreeM.eval_bind, FreeM.eval_pure]
  by_cases h : a ≤ b
  · have ht : (doLe a b).eval honest = true := (eval_doLe_eq_true a b).mpr h
    rw [ht]
    simp [min_eq_left h]
  · have hf : (doLe a b).eval honest = false := by
      cases hval : (doLe a b).eval honest
      · rfl
      · exact absurd ((eval_doLe_eq_true a b).mp hval) h
    rw [hf]
    simp [min_eq_right (le_of_not_ge h)]

/-- Operation count of `doAdd` is `1`. -/
theorem count_doAdd (a b : ℝ) : (doAdd a b).countQueries honest = 1 :=
  FreeM.countQueries_lift ..

/-- Operation count of `doSub` is `1`. -/
theorem count_doSub (a b : ℝ) : (doSub a b).countQueries honest = 1 :=
  FreeM.countQueries_lift ..

/-- Operation count of `doMul` is `1`. -/
theorem count_doMul (a b : ℝ) : (doMul a b).countQueries honest = 1 :=
  FreeM.countQueries_lift ..

/-- Operation count of `doDiv` is `1`. -/
theorem count_doDiv (a b : ℝ) : (doDiv a b).countQueries honest = 1 :=
  FreeM.countQueries_lift ..

/-- Operation count of `doMax` is `1`. -/
@[simp]
theorem count_doMax (a b : ℝ) : (doMax a b).countQueries honest = 1 := by
  unfold doMax
  simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure, add_zero]

/-- Operation count of `doMin` is `1`. -/
@[simp]
theorem count_doMin (a b : ℝ) : (doMin a b).countQueries honest = 1 := by
  unfold doMin
  simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure, add_zero]

end RealRAMOp

end Papers.arxiv_2608_22219
