module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Data.Finset.Sort
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Optimization.Benders.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Discrete Ordered Median Problem, `p`-Median Polytope, and Staircase Model

This module formalizes the foundational definitions, combinatorial structures, and mixed-integer
linear programming equivalence for the Discrete Ordered Median Problem (DOMP) from Section 3 of
Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto Torrejon, *Revisiting transportation
problems under Monge costs with applications to the Discrete Ordered Median Problem*
(`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.orderedMedianFun`, `Papers.arxiv_2602_15151.IsOrderedMedianFun`:
  ordered median functions weighted by `lam : Fin n → ℝ` against `TauCeti.orderStatistic`.
- `Papers.arxiv_2602_15151.allocCost`, `Papers.arxiv_2602_15151.dompCombObj`,
  `Papers.arxiv_2602_15151.dompOptVal`, `Papers.arxiv_2602_15151.exists_dompComb_optimal`:
  closest-facility customer allocation costs, combinatorial DOMP objective, optimal value, and
  finite minimizer attainment for `1 ≤ p ≤ n`.
- `Papers.arxiv_2602_15151.vecDiff`, `Papers.arxiv_2602_15151.sum_Iic_vecDiff`: backward
  coordinate differences `Δ_k^x` with boundary convention `x_0 = 0` and telescoping prefix sums.
- `Papers.arxiv_2602_15151.pMedianPolytope`, `Papers.arxiv_2602_15151.pMedianIntSet`,
  `Papers.arxiv_2602_15151.openedFacilities`, `Papers.arxiv_2602_15151.assignedFacility`,
  `Papers.arxiv_2602_15151.sum_cost_mul_eq_allocCost`,
  `Papers.arxiv_2602_15151.canonicalAssign_mem_pMedianIntSet`: the `p`-median polytope `X`,
  integer lattice points `X_I`, closest-facility cost recovery, and subset realization.
- `Papers.arxiv_2602_15151.posCostFinset`, `Papers.arxiv_2602_15151.numPosCosts`,
  `Papers.arxiv_2602_15151.costLevelFinset`, `Papers.arxiv_2602_15151.costLevel`,
  `Papers.arxiv_2602_15151.costLevelDemand`: sorted distinct nonnegative cost levels
  `0 = c_{(0)} < c_{(1)} < ⋯ < c_{(g)}` and level-wise client assignment counts.
- `Papers.arxiv_2602_15151.DompSFeasible`, `Papers.arxiv_2602_15151.dompSObj`,
  `Papers.arxiv_2602_15151.dompSObj_eq_dompCombObj`,
  `Papers.arxiv_2602_15151.sInf_dompS_eq_dompOptVal`,
  `Papers.arxiv_2602_15151.exists_dompS_optimal`: the Labbe et al. staircase MILP `(DOMP_s)` and
  its exact equivalence with combinatorial DOMP under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 354–415`):
Definition 3.1 (`lines 360–364`), Equation `\eqref{DOMP_definition}` (`lines 365–368`),
difference notation `Δ_k^x` (`line 386`), `p`-median polytope `X` and integer set `X_I`
(`lines 389–398`), sorted cost levels `c_{(0)}, …, c_{(g)}` (`line 400`), and staircase model
`\eqref{DOMP_s}` (`lines 402–412`). All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_15151

open scoped Finset

/-! ### 1. Ordered median functions -/

/-- The sequence of order statistics `k ↦ TauCeti.orderStatistic k x` is monotone in `k`. -/
theorem orderStatistic_monotone {n : ℕ} (x : Fin n → ℝ) :
    Monotone (fun k : Fin n ↦ TauCeti.orderStatistic k x) := fun _ _ hij ↦ by
  dsimp only; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

/-- Coordinatewise dominance `x ≤ y` implies coordinatewise dominance of all order statistics. -/
theorem orderStatistic_mono {n : ℕ} {x y : Fin n → ℝ} (hxy : ∀ i, x i ≤ y i) (k : Fin n) :
    TauCeti.orderStatistic k x ≤ TauCeti.orderStatistic k y := by
  rw [TauCeti.orderStatistic_le_iff]
  have hky := (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  refine lt_of_lt_of_le hky (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

/-- If `x : Fin n → ℝ` is already monotone, its `k`-th order statistic equals `x k`. -/
theorem orderStatistic_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (k : Fin n) :
    TauCeti.orderStatistic k x = x k := by
  rw [TauCeti.orderStatistic_def]
  have hτ : Monotone (x ∘ Equiv.refl (Fin n)) := hx
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hτ) k

/-- The ordered median function `f_λ(x) = ∑_{i=1}^n λ_i x_{(i)}` for weight vector `lam`. -/
noncomputable def orderedMedianFun {n : ℕ} (lam x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, lam i * TauCeti.orderStatistic i x

/-- Unapplied definitional equation for `orderedMedianFun`. -/
lemma orderedMedianFun_def {n : ℕ} (lam : Fin n → ℝ) :
    orderedMedianFun lam = fun x ↦ ∑ i : Fin n, lam i * TauCeti.orderStatistic i x := by rfl

/-- Pointwise evaluation of `orderedMedianFun`. -/
@[simp, grind =]
lemma orderedMedianFun_apply {n : ℕ} (lam x : Fin n → ℝ) :
    orderedMedianFun lam x = ∑ i : Fin n, lam i * TauCeti.orderStatistic i x := by rfl

/-- `orderedMedianFun` is invariant under coordinate permutations of its input vector `x`. -/
theorem orderedMedianFun_comp_perm {n : ℕ} (lam x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderedMedianFun lam (x ∘ σ) = orderedMedianFun lam x := by
  simp [TauCeti.orderStatistic_comp_perm]

/-- On a monotone vector `x`, `orderedMedianFun lam x` reduces to `∑ i, lam i * x i`. -/
theorem orderedMedianFun_of_monotone {n : ℕ} (lam : Fin n → ℝ) {x : Fin n → ℝ} (hx : Monotone x) :
    orderedMedianFun lam x = ∑ i : Fin n, lam i * x i := by
  simp only [orderedMedianFun_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [orderStatistic_of_monotone hx i]

/-- Predicate characterizing ordered median functions `f : (Fin n → ℝ) → ℝ`. -/
def IsOrderedMedianFun {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ lam : Fin n → ℝ, ∀ x, f x = orderedMedianFun lam x

/-- Definitional equation for `IsOrderedMedianFun`. -/
lemma isOrderedMedianFun_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsOrderedMedianFun f = (∃ lam : Fin n → ℝ, ∀ x, f x = orderedMedianFun lam x) := by rfl

/-- Logical characterization of `IsOrderedMedianFun`. -/
@[simp, grind =]
lemma isOrderedMedianFun_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsOrderedMedianFun f ↔ ∃ lam : Fin n → ℝ, ∀ x, f x = orderedMedianFun lam x := by rfl

/-- Every `orderedMedianFun lam` satisfies `IsOrderedMedianFun`. -/
theorem isOrderedMedianFun_orderedMedianFun {n : ℕ} (lam : Fin n → ℝ) :
    IsOrderedMedianFun (orderedMedianFun lam) := ⟨lam, fun _ ↦ rfl⟩

/-! ### 2. Combinatorial Discrete Ordered Median Problem -/

/-- Closest-facility allocation cost `c_i(Y) = min_{j ∈ Y} c_{ij}` for client `i`. -/
def allocCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n))
    (hY : Y.Nonempty) (i : Fin n) : ℝ := Y.inf' hY (fun j ↦ c i j)

/-- Unapplied definitional equation for `allocCost`. -/
lemma allocCost_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n))
    (hY : Y.Nonempty) : allocCost c Y hY = fun i ↦ Y.inf' hY (fun j ↦ c i j) := by rfl

/-- Pointwise evaluation of `allocCost`. -/
@[simp, grind =]
lemma allocCost_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n))
    (hY : Y.Nonempty) (i : Fin n) : allocCost c Y hY i = Y.inf' hY (fun j ↦ c i j) := by rfl

/-- The allocation cost for client `i` is at most the cost to any open facility `j ∈ Y`. -/
theorem allocCost_le {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) (i : Fin n) {j : Fin n} (hj : j ∈ Y) :
    allocCost c Y hY i ≤ c i j := Finset.inf'_le (fun k ↦ c i k) hj

/-- A scalar `b` bounds `allocCost c Y hY i` below iff `b ≤ c i j` for all `j ∈ Y`. -/
theorem le_allocCost_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) (i : Fin n) (b : ℝ) :
    b ≤ allocCost c Y hY i ↔ ∀ j ∈ Y, b ≤ c i j := by simp [allocCost]

/-- For every client `i`, some open facility `j ∈ Y` attains `allocCost c Y hY i`. -/
theorem exists_mem_allocCost_eq {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) (i : Fin n) : ∃ j ∈ Y, c i j = allocCost c Y hY i := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hY (fun k ↦ c i k)
  exact ⟨j, hj, hjeq.symm⟩

/-- Combinatorial DOMP objective `f_λ(c(Y))` evaluated at a nonempty open-facility subset `Y`. -/
noncomputable def dompCombObj {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) : ℝ := orderedMedianFun lam (allocCost c Y hY)

/-- Definitional equation for `dompCombObj`. -/
lemma dompCombObj_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) :
    dompCombObj c lam Y hY = orderedMedianFun lam (allocCost c Y hY) := by rfl

/-- Simplification rule for `dompCombObj`. -/
@[simp, grind =]
lemma dompCombObj_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) :
    dompCombObj c lam Y hY = orderedMedianFun lam (allocCost c Y hY) := by rfl

/-- Optimal objective value of combinatorial DOMP over nonempty facility subsets of size `p`. -/
noncomputable def dompOptVal {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (p : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ (Y : Finset (Fin n)) (hY : Y.Nonempty), Y.card = p ∧ z = dompCombObj c lam Y hY}

/-- Definitional equation for `dompOptVal`. -/
lemma dompOptVal_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (p : ℕ) :
    dompOptVal c lam p = sInf {z : ℝ |
      ∃ (Y : Finset (Fin n)) (hY : Y.Nonempty), Y.card = p ∧ z = dompCombObj c lam Y hY} := by rfl

private lemma dompCombValSet_eq_image {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (p : ℕ) :
    {z : ℝ | ∃ (Y : Finset (Fin n)) (hY : Y.Nonempty), Y.card = p ∧ z = dompCombObj c lam Y hY} =
      (fun Y : {Y : Finset (Fin n) // Y.Nonempty} ↦ dompCombObj c lam Y.1 Y.2) ''
        {Y : {Y : Finset (Fin n) // Y.Nonempty} | Y.1.card = p} := by
  ext z
  exact ⟨fun ⟨Y, hY, hc, hz⟩ ↦ ⟨⟨Y, hY⟩, hc, hz.symm⟩,
    fun ⟨⟨Y, hY⟩, hc, hz⟩ ↦ ⟨Y, hY, hc, hz.symm⟩⟩

private lemma finite_dompCombValSet {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (p : ℕ) : {z : ℝ | ∃ (Y : Finset (Fin n)) (hY : Y.Nonempty),
      Y.card = p ∧ z = dompCombObj c lam Y hY}.Finite := by
  rw [dompCombValSet_eq_image]; exact (Set.toFinite _).image _

/-- Every nonempty facility subset `Y` of size `p` yields an upper bound on `dompOptVal c lam p`. -/
theorem dompOptVal_le {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) {p : ℕ}
    (Y : Finset (Fin n)) (hY : Y.Nonempty) (hcard : Y.card = p) :
    dompOptVal c lam p ≤ dompCombObj c lam Y hY := by
  rw [dompOptVal_def]; exact csInf_le (finite_dompCombValSet c lam p).bddBelow ⟨Y, hY, hcard, rfl⟩

/-- When `1 ≤ p ≤ n`, a uniform lower bound across all `p`-facility subsets bounds `dompOptVal`. -/
theorem le_dompOptVal {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ n) {b : ℝ}
    (hb : ∀ (Y : Finset (Fin n)) (hY : Y.Nonempty), Y.card = p → b ≤ dompCombObj c lam Y hY) :
    b ≤ dompOptVal c lam p := by
  obtain ⟨Y₀, hY₀⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset (Fin n)))).mpr
    (by simpa using hpn)
  have hcard₀ : Y₀.card = p := (Finset.mem_powersetCard.mp hY₀).2
  have hne₀ : Y₀.Nonempty := Finset.card_pos.mp (by omega)
  rw [dompOptVal_def]
  refine le_csInf ⟨dompCombObj c lam Y₀ hne₀, Y₀, hne₀, hcard₀, rfl⟩ ?_
  rintro _ ⟨Y, hY, hcard, rfl⟩; exact hb Y hY hcard

/-- For `1 ≤ p ≤ n`, combinatorial DOMP attains `dompOptVal c lam p` at some `p`-facility set. -/
theorem exists_dompComb_optimal {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    ∃ (Y : Finset (Fin n)) (hY : Y.Nonempty),
      Y.card = p ∧ dompCombObj c lam Y hY = dompOptVal c lam p ∧
      ∀ (Y' : Finset (Fin n)) (hY' : Y'.Nonempty),
        Y'.card = p → dompCombObj c lam Y hY ≤ dompCombObj c lam Y' hY' := by
  let S : Set {Y : Finset (Fin n) // Y.Nonempty} := {Y | Y.1.card = p}
  let f : {Y : Finset (Fin n) // Y.Nonempty} → ℝ := fun Y ↦ dompCombObj c lam Y.1 Y.2
  obtain ⟨Y₀, hY₀⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset (Fin n)))).mpr
    (by simpa using hpn)
  have hcard₀ : Y₀.card = p := (Finset.mem_powersetCard.mp hY₀).2
  have hS_ne : S.Nonempty := ⟨⟨Y₀, Finset.card_pos.mp (by omega)⟩, hcard₀⟩
  obtain ⟨⟨Y, hY⟩, hYS, hMin⟩ := Set.exists_min_image S f (Set.toFinite S) hS_ne
  have hsInf : dompOptVal c lam p = f ⟨Y, hY⟩ := by
    rw [dompOptVal_def, dompCombValSet_eq_image]
    exact Optimization.sInf_eq_value_of_isMinOn (fun z hz ↦ hMin z hz) hYS
  exact ⟨Y, hY, hYS, hsInf.symm, fun Y' hY' hcard' ↦ hMin ⟨Y', hY'⟩ hcard'⟩

/-! ### 3. Coordinate backward differences -/

/-- Backward coordinate difference `Δ_k^x = x_k - x_{k-1}` with boundary convention `x_{-1} = 0`. -/
def vecDiff {d : ℕ} (x : Fin d → ℝ) (k : Fin d) : ℝ :=
  if _ : k.val = 0 then x k else x k - x ⟨k.val - 1, by omega⟩

/-- Unapplied definitional equation for `vecDiff`. -/
lemma vecDiff_def {d : ℕ} (x : Fin d → ℝ) :
    vecDiff x = fun k ↦ if _ : k.val = 0 then x k else x k - x ⟨k.val - 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `vecDiff`. -/
lemma vecDiff_apply {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    vecDiff x k = if _ : k.val = 0 then x k else x k - x ⟨k.val - 1, by omega⟩ := by rfl

/-- At index `0`, `vecDiff` equals `x ⟨0, hd⟩`. -/
@[simp]
theorem vecDiff_zero {d : ℕ} (x : Fin d → ℝ) (hd : 0 < d) :
    vecDiff x ⟨0, hd⟩ = x ⟨0, hd⟩ := by simp [vecDiff]

/-- At successor index `m + 1`, `vecDiff` equals `x ⟨m + 1, hm⟩ - x ⟨m, _⟩`. -/
@[simp]
theorem vecDiff_succ {d : ℕ} (x : Fin d → ℝ) (m : ℕ) (hm : m + 1 < d) :
    vecDiff x ⟨m + 1, hm⟩ = x ⟨m + 1, hm⟩ - x ⟨m, by omega⟩ := by simp [vecDiff]

/-- Prefix sums of `vecDiff x` over `Finset.Iic l` telescope back to `x l`. -/
theorem sum_Iic_vecDiff {d : ℕ} (x : Fin d → ℝ) (l : Fin d) :
    ∑ k ∈ Finset.Iic l, vecDiff x k = x l := by
  rcases l with ⟨m, hm⟩
  induction m with
  | zero =>
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin d) = {⟨0, hm⟩} := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    rw [hIic, Finset.sum_singleton, vecDiff_zero]
  | succ m ih =>
    let l' : Fin d := ⟨m, by omega⟩
    let l₁ : Fin d := ⟨m + 1, hm⟩
    have hnotMem : l₁ ∉ Finset.Iic l' := by simp [l₁, l', Fin.le_def]
    have hIic : Finset.Iic l₁ = insert l₁ (Finset.Iic l') := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, l₁, l']; omega
    change ∑ k ∈ Finset.Iic l₁, vecDiff x k = x l₁
    rw [hIic, Finset.sum_insert hnotMem, ih (by omega)]; simp only [l₁, vecDiff_succ]; ring

/-! ### 4. The `p`-median polytope and its integer lattice points -/

/-- The `p`-median polytope `X ⊆ ℝ^{n×n} × ℝ^n` with closest-assignment inequalities. -/
def pMedianPolytope {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :=
  {xy | (∀ i j, 0 ≤ xy.1 i j ∧ xy.1 i j ≤ 1) ∧ (∀ j, 0 ≤ xy.2 j ∧ xy.2 j ≤ 1) ∧
    (∑ j, xy.2 j = (p : ℝ)) ∧ (∀ i, ∑ j, xy.1 i j = 1) ∧ (∀ i j, xy.1 i j ≤ xy.2 j) ∧
    (∀ i m, (∑ j with c i m < c i j, xy.1 i j) + xy.2 m ≤ 1)}

/-- Definitional equation for `pMedianPolytope`. -/
lemma pMedianPolytope_def {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) :
    pMedianPolytope p c = {xy |
      (∀ i j, 0 ≤ xy.1 i j ∧ xy.1 i j ≤ 1) ∧ (∀ j, 0 ≤ xy.2 j ∧ xy.2 j ≤ 1) ∧
      (∑ j, xy.2 j = (p : ℝ)) ∧ (∀ i, ∑ j, xy.1 i j = 1) ∧ (∀ i j, xy.1 i j ≤ xy.2 j) ∧
      (∀ i m, (∑ j with c i m < c i j, xy.1 i j) + xy.2 m ≤ 1)} := by rfl

/-- Membership characterization for `pMedianPolytope`. -/
@[simp, grind =]
lemma mem_pMedianPolytope_iff {n : ℕ} {p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {xy : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)} :
    xy ∈ pMedianPolytope p c ↔
      (∀ i j, 0 ≤ xy.1 i j ∧ xy.1 i j ≤ 1) ∧ (∀ j, 0 ≤ xy.2 j ∧ xy.2 j ≤ 1) ∧
      (∑ j, xy.2 j = (p : ℝ)) ∧ (∀ i, ∑ j, xy.1 i j = 1) ∧ (∀ i j, xy.1 i j ≤ xy.2 j) ∧
      (∀ i m, (∑ j with c i m < c i j, xy.1 i j) + xy.2 m ≤ 1) := by rfl

/-- The integer feasible set `X_I = X ∩ ℤ^{(n×n) × n}` of the `p`-median polytope. -/
def pMedianIntSet {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) :=
  {xy ∈ pMedianPolytope p c |
    Function.uncurry xy.1 ∈ intPoints (Fin n × Fin n) ∧ xy.2 ∈ intPoints (Fin n)}

/-- Definitional equation for `pMedianIntSet`. -/
lemma pMedianIntSet_def {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) :
    pMedianIntSet p c = {xy ∈ pMedianPolytope p c |
      Function.uncurry xy.1 ∈ intPoints (Fin n × Fin n) ∧ xy.2 ∈ intPoints (Fin n)} := by rfl

/-- Membership characterization for `pMedianIntSet`. -/
@[simp, grind =]
lemma mem_pMedianIntSet_iff {n : ℕ} {p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {xy : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)} :
    xy ∈ pMedianIntSet p c ↔ xy ∈ pMedianPolytope p c ∧
      Function.uncurry xy.1 ∈ intPoints (Fin n × Fin n) ∧ xy.2 ∈ intPoints (Fin n) := by rfl

private lemma real_eq_zero_or_one_of_int {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hz : ∃ z : ℤ, (z : ℝ) = r) : r = 0 ∨ r = 1 := by
  rcases hz with ⟨z, rfl⟩
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
  have hz1 : z ≤ 1 := by exact_mod_cast h1
  have hzo : z = 0 ∨ z = 1 := by omega
  rcases hzo with rfl | rfl <;> simp

private lemma eq_ite_of_zero_or_one {α : Type*} {v : α → ℝ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) (j : α) : v j = if v j = 1 then 1 else 0 := by
  rcases hv j with h | h <;> simp [h]

private lemma sum_eq_card_filter_one {m : ℕ} {v : Fin m → ℝ} (hv : ∀ j, v j = 0 ∨ v j = 1) :
    ∑ j : Fin m, v j = (#{j : Fin m | v j = 1} : ℝ) := by
  rw [Finset.sum_congr rfl fun j _ ↦ eq_ite_of_zero_or_one hv j]; simp

private lemma existsUnique_eq_one_of_sum_eq_one {m : ℕ} {v : Fin m → ℝ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) (hsum : ∑ j : Fin m, v j = 1) : ∃! j : Fin m, v j = 1 := by
  have hcardR : (#{j : Fin m | v j = 1} : ℝ) = ((1 : ℕ) : ℝ) := by
    rw [← sum_eq_card_filter_one hv, hsum, Nat.cast_one]
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (Nat.cast_injective hcardR)
  refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
  · have hmem : j₀ ∈ ({j : Fin m | v j = 1} : Finset (Fin m)) := by simp [hj₀]
    simpa using hmem
  · have hmem : j ∈ ({k : Fin m | v k = 1} : Finset (Fin m)) := by simpa using hj
    rw [hj₀] at hmem; exact Finset.mem_singleton.mp hmem

/-- Every assignment entry `x i j` of `(x, y) ∈ pMedianIntSet p c` is `0` or `1`. -/
theorem pMedianIntSet_entry_zero_or_one {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (i j : Fin n) : x i j = 0 ∨ x i j = 1 :=
  real_eq_zero_or_one_of_int (hxy.1.1 i j).1 (hxy.1.1 i j).2 (mem_intPoints_iff.mp hxy.2.1 (i, j))

/-- Every facility variable `y j` of `(x, y) ∈ pMedianIntSet p c` is `0` or `1`. -/
theorem pMedianIntSet_open_zero_or_one {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (j : Fin n) : y j = 0 ∨ y j = 1 :=
  real_eq_zero_or_one_of_int (hxy.1.2.1 j).1 (hxy.1.2.1 j).2 (mem_intPoints_iff.mp hxy.2.2 j)

/-- The finite set of open facilities `{j | y j = 1}` encoded by facility vector `y`. -/
noncomputable def openedFacilities {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ y j = 1)

/-- Definitional equation for `openedFacilities`. -/
lemma openedFacilities_def {n : ℕ} (y : Fin n → ℝ) :
    openedFacilities y = Finset.univ.filter (fun j ↦ y j = 1) := by rfl

/-- Membership in `openedFacilities y` holds iff `y j = 1`. -/
@[simp, grind =]
lemma mem_openedFacilities_iff {n : ℕ} {y : Fin n → ℝ} {j : Fin n} :
    j ∈ openedFacilities y ↔ y j = 1 := by simp [openedFacilities]

/-- For `(x, y) ∈ pMedianIntSet p c`, exactly `p` facilities are opened. -/
theorem card_openedFacilities_eq {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) : (openedFacilities y).card = p := by
  apply Nat.cast_injective (R := ℝ)
  rw [openedFacilities_def, ← sum_eq_card_filter_one (pMedianIntSet_open_zero_or_one hxy),
    hxy.1.2.2.1]

/-- When `1 ≤ p`, `openedFacilities y` is nonempty for every `(x, y) ∈ pMedianIntSet p c`. -/
theorem openedFacilities_nonempty {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) : (openedFacilities y).Nonempty := by
  rw [← Finset.card_pos, card_openedFacilities_eq hxy]; omega

/-- For `(x, y) ∈ pMedianIntSet p c`, each client `i` has a unique facility `j` with `x i j = 1`. -/
theorem existsUnique_assigned_facility {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (i : Fin n) : ∃! j : Fin n, x i j = 1 :=
  existsUnique_eq_one_of_sum_eq_one (pMedianIntSet_entry_zero_or_one hxy i) (hxy.1.2.2.2.1 i)

/-- The unique facility serving client `i` under integer feasible solution `(x, y)`. -/
noncomputable def assignedFacility {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (i : Fin n) : Fin n :=
  (existsUnique_assigned_facility hxy i).choose

/-- Client `i` is assigned with weight `1` to `assignedFacility hxy i`. -/
theorem assignedFacility_spec {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (i : Fin n) : x i (assignedFacility hxy i) = 1 :=
  (existsUnique_assigned_facility hxy i).choose_spec.1

/-- `x i j = 1` if and only if `j = assignedFacility hxy i`. -/
theorem eq_assignedFacility_iff {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (i j : Fin n) : x i j = 1 ↔ j = assignedFacility hxy i :=
  ⟨(existsUnique_assigned_facility hxy i).choose_spec.2 j, fun h ↦ h ▸ assignedFacility_spec hxy i⟩

/-- Every entry `x i j` of `(x, y) ∈ pMedianIntSet p c` is the Kronecker indicator of
`assignedFacility hxy i`. -/
theorem entry_eq_ite_assignedFacility {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (i j : Fin n) :
    x i j = if j = assignedFacility hxy i then 1 else 0 := by
  rw [eq_ite_of_zero_or_one (pMedianIntSet_entry_zero_or_one hxy i) j]
  simp [eq_assignedFacility_iff hxy i j]

/-- The facility serving client `i` belongs to `openedFacilities y`. -/
theorem assignedFacility_mem_openedFacilities {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (i : Fin n) :
    assignedFacility hxy i ∈ openedFacilities y := by
  rw [mem_openedFacilities_iff]
  have hle := hxy.1.2.2.2.2.1 i (assignedFacility hxy i)
  have h1 := (hxy.1.2.1 (assignedFacility hxy i)).2
  have hspec := assignedFacility_spec hxy i
  linarith

/-- Under the closest-assignment inequalities of `pMedianIntSet`, the facility serving client `i`
attains the minimum allocation cost over `openedFacilities y`. -/
theorem cost_assignedFacility_eq_allocCost {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (i : Fin n) :
    c i (assignedFacility hxy i) =
      allocCost c (openedFacilities y) (openedFacilities_nonempty hxy hp) i := by
  apply le_antisymm
  · rw [le_allocCost_iff]; intro m hm; rw [mem_openedFacilities_iff] at hm
    by_contra hlt; push Not at hlt
    have hclose := hxy.1.2.2.2.2.2 i m
    have hjmem : assignedFacility hxy i ∈ ({j : Fin n | c i m < c i j} : Finset (Fin n)) := by
      simpa using hlt
    have hge := Finset.single_le_sum (fun j _ ↦ (hxy.1.1 i j).1) hjmem
    have hspec := assignedFacility_spec hxy i
    linarith
  · exact allocCost_le c (openedFacilities_nonempty hxy hp) i
      (assignedFacility_mem_openedFacilities hxy i)

/-- For `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`), `∑ j, c i j * x i j` equals `allocCost`. -/
theorem sum_cost_mul_eq_allocCost {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (i : Fin n) :
    ∑ j : Fin n, c i j * x i j =
      allocCost c (openedFacilities y) (openedFacilities_nonempty hxy hp) i := by
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [entry_eq_ite_assignedFacility hxy i j]]
  simp [cost_assignedFacility_eq_allocCost hxy hp i]

/-- Characteristic vector `1_Y : Fin n → ℝ` of a facility subset `Y`. -/
noncomputable def indicatorVec {n : ℕ} (Y : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ if j ∈ Y then 1 else 0

/-- Unapplied definitional equation for `indicatorVec`. -/
lemma indicatorVec_def {n : ℕ} (Y : Finset (Fin n)) :
    indicatorVec Y = fun j ↦ if j ∈ Y then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `indicatorVec`. -/
@[simp, grind =]
lemma indicatorVec_apply {n : ℕ} (Y : Finset (Fin n)) (j : Fin n) :
    indicatorVec Y j = if j ∈ Y then 1 else 0 := by rfl

/-- Recovering `openedFacilities` from `indicatorVec Y` yields `Y`. -/
@[simp]
theorem openedFacilities_indicatorVec {n : ℕ} (Y : Finset (Fin n)) :
    openedFacilities (indicatorVec Y) = Y := by ext j; simp

/-- Canonical closest-facility assignment matrix assigning each client `i` to a chosen facility in
`Y` attaining `allocCost c Y hY i`. -/
noncomputable def canonicalAssign {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n))
    (hY : Y.Nonempty) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if j = (exists_mem_allocCost_eq c hY i).choose then 1 else 0

/-- Definitional equation for `canonicalAssign`. -/
lemma canonicalAssign_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n))
    (hY : Y.Nonempty) : canonicalAssign c Y hY =
      fun i j ↦ if j = (exists_mem_allocCost_eq c hY i).choose then 1 else 0 := by rfl

/-- Entrywise evaluation of `canonicalAssign`. -/
lemma canonicalAssign_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n))
    (hY : Y.Nonempty) (i j : Fin n) : canonicalAssign c Y hY i j =
      if j = (exists_mem_allocCost_eq c hY i).choose then 1 else 0 := by rfl

/-- Every nonempty facility subset `Y` of cardinality `p` is realized in `pMedianIntSet p c`. -/
theorem canonicalAssign_mem_pMedianIntSet {n p : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {Y : Finset (Fin n)} (hY : Y.Nonempty) (hcard : Y.card = p) :
    (canonicalAssign c Y hY, indicatorVec Y) ∈ pMedianIntSet p c := by
  rw [mem_pMedianIntSet_iff, mem_pMedianPolytope_iff]; dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; rw [canonicalAssign_apply]; split_ifs <;> norm_num
  · intro j; rw [indicatorVec_apply]; split_ifs <;> norm_num
  · simp [indicatorVec_apply, hcard]
  · intro i; simp [canonicalAssign_apply]
  · intro i j; rw [canonicalAssign_apply, indicatorVec_apply]
    split_ifs with hj hjY
    · norm_num
    · exact absurd (hj ▸ (exists_mem_allocCost_eq c hY i).choose_spec.1) hjY
    · norm_num
    · norm_num
  · intro i m
    have hj₀ := (exists_mem_allocCost_eq c hY i).choose_spec
    by_cases hm : m ∈ Y
    · have hle : c i (exists_mem_allocCost_eq c hY i).choose ≤ c i m :=
        hj₀.2.trans_le (allocCost_le c hY i hm)
      have hsum0 : (∑ j with c i m < c i j, canonicalAssign c Y hY i j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [canonicalAssign_apply]
        exact ite_eq_right_iff.mpr fun hjeq ↦ absurd (by rwa [hjeq] at hj) (not_lt.mpr hle)
      rw [hsum0, indicatorVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]; norm_num
    · have hsub : (∑ j with c i m < c i j, canonicalAssign c Y hY i j) ≤
          ∑ j : Fin n, canonicalAssign c Y hY i j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
          rw [canonicalAssign_apply]; split_ifs <;> norm_num
      have hsum1 : ∑ j : Fin n, canonicalAssign c Y hY i j = 1 := by simp [canonicalAssign_apply]
      have hind0 : indicatorVec Y m = 0 := by simp [hm]
      linarith
  · rw [mem_intPoints_iff]; rintro ⟨i, j⟩
    change ∃ z : ℤ, (z : ℝ) = canonicalAssign c Y hY i j; rw [canonicalAssign_apply]
    split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]
  · rw [mem_intPoints_iff]; intro j; rw [indicatorVec_apply]
    split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]

/-- For `(canonicalAssign c Y hY, indicatorVec Y)`, the assigned facility achieves `allocCost`. -/
theorem assignedFacility_canonicalAssign_cost {n p : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {Y : Finset (Fin n)} (hY : Y.Nonempty) (hcard : Y.card = p) (i : Fin n) :
    c i (assignedFacility (canonicalAssign_mem_pMedianIntSet c hY hcard) i) =
      allocCost c Y hY i := by
  have hp : 1 ≤ p := by have := Finset.card_pos.mpr hY; omega
  rw [cost_assignedFacility_eq_allocCost (canonicalAssign_mem_pMedianIntSet c hY hcard) hp i]
  congr 1; exact openedFacilities_indicatorVec Y

/-- The integer feasible set `pMedianIntSet p c` is always finite. -/
theorem finite_pMedianIntSet {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) :
    (pMedianIntSet p c).Finite := by
  let B01 : Set ℝ := ({0, 1} : Set ℝ)
  have hB01 : B01.Finite := (Set.finite_singleton 1).insert 0
  refine ((Set.Finite.pi fun _ : Fin n ↦ Set.Finite.pi fun _ : Fin n ↦ hB01).prod
    (Set.Finite.pi fun _ : Fin n ↦ hB01)).subset fun ⟨x, y⟩ hxy ↦ ⟨fun i _ j _ ↦ ?_, fun j _ ↦ ?_⟩
  · simpa [B01] using pMedianIntSet_entry_zero_or_one hxy i j
  · simpa [B01] using pMedianIntSet_open_zero_or_one hxy j

/-- When `1 ≤ p ≤ n`, `pMedianIntSet p c` is nonempty. -/
theorem nonempty_pMedianIntSet {n p : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) : (pMedianIntSet p c).Nonempty := by
  obtain ⟨Y, hY⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset (Fin n)))).mpr
    (by simpa using hpn)
  have hcard : Y.card = p := (Finset.mem_powersetCard.mp hY).2
  exact ⟨_, canonicalAssign_mem_pMedianIntSet c (Finset.card_pos.mp (by omega)) hcard⟩

/-! ### 5. Sorted distinct cost levels and the staircase model `(DOMP_s)` -/

/-- The finite set of distinct strictly positive entries of cost matrix `c`. -/
noncomputable def posCostFinset {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) : Finset ℝ :=
  (Finset.univ.image (Function.uncurry c)).filter (0 < ·)

/-- Definitional equation for `posCostFinset`. -/
lemma posCostFinset_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    posCostFinset c = (Finset.univ.image (Function.uncurry c)).filter (0 < ·) := by rfl

/-- Membership characterization for `posCostFinset`. -/
@[simp, grind =]
lemma mem_posCostFinset_iff {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {v : ℝ} :
    v ∈ posCostFinset c ↔ (∃ i j : Fin n, c i j = v) ∧ 0 < v := by
  simp [posCostFinset, Prod.exists, Function.uncurry]

/-- Number `g` of distinct strictly positive entries in cost matrix `c`. -/
noncomputable def numPosCosts {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (posCostFinset c).card

/-- Definitional equation for `numPosCosts`. -/
lemma numPosCosts_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    numPosCosts c = (posCostFinset c).card := by rfl

/-- Augmented cost-level set `{0} ∪ posCostFinset c` of size `g + 1`. -/
noncomputable def costLevelFinset {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) : Finset ℝ :=
  insert 0 (posCostFinset c)

/-- Definitional equation for `costLevelFinset`. -/
lemma costLevelFinset_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    costLevelFinset c = insert 0 (posCostFinset c) := by rfl

/-- Membership characterization for `costLevelFinset`. -/
@[simp, grind =]
lemma mem_costLevelFinset_iff {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {v : ℝ} :
    v ∈ costLevelFinset c ↔ v = 0 ∨ ((∃ i j : Fin n, c i j = v) ∧ 0 < v) := by
  simp [costLevelFinset]

/-- The augmented cost-level set has cardinality `numPosCosts c + 1`. -/
theorem card_costLevelFinset {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    (costLevelFinset c).card = numPosCosts c + 1 := by
  rw [costLevelFinset_def, Finset.card_insert_of_notMem (by simp), numPosCosts_def]

/-- Increasing order embedding enumerating `0 = c_{(0)} < c_{(1)} < ⋯ < c_{(g)}`. -/
noncomputable def costLevel {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    Fin (numPosCosts c + 1) ↪o ℝ :=
  (costLevelFinset c).orderEmbOfFin (card_costLevelFinset c)

/-- Definitional equation for `costLevel`. -/
lemma costLevel_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    costLevel c = (costLevelFinset c).orderEmbOfFin (card_costLevelFinset c) := by rfl

/-- `costLevel c` is strictly monotone. -/
theorem costLevel_strictMono {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    StrictMono (costLevel c) := (costLevel c).strictMono

/-- `costLevel c` is monotone. -/
theorem costLevel_mono {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    Monotone (costLevel c) := (costLevel c).monotone

/-- The initial cost level `c_{(0)}` equals `0`. -/
@[simp]
theorem costLevel_zero {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) : costLevel c 0 = 0 := by
  have hz : 0 < numPosCosts c + 1 := Nat.succ_pos _
  have h0 : costLevel c ⟨0, hz⟩ =
      (costLevelFinset c).min' (Finset.card_pos.mp (card_costLevelFinset c ▸ hz)) := by
    rw [costLevel_def]; exact Finset.orderEmbOfFin_zero (card_costLevelFinset c) hz
  change costLevel c ⟨0, hz⟩ = 0; rw [h0]
  refine le_antisymm (Finset.min'_le _ 0 (by simp)) (Finset.le_min' _ _ _ fun v hv ↦ ?_)
  rcases mem_costLevelFinset_iff.mp hv with rfl | ⟨_, hvpos⟩
  · exact le_rfl
  · exact hvpos.le

/-- Every cost level `costLevel c h` is nonnegative. -/
theorem costLevel_nonneg {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (h : Fin (numPosCosts c + 1)) :
    0 ≤ costLevel c h := by rw [← costLevel_zero c]; exact costLevel_mono c (Fin.zero_le h)

/-- Every positive index `h` (`0 < h.val`) has strictly positive cost level `0 < costLevel c h`. -/
theorem costLevel_pos_of_pos {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {h : Fin (numPosCosts c + 1)} (hh : 0 < h.val) : 0 < costLevel c h := by
  rw [← costLevel_zero c]; exact costLevel_strictMono c hh

/-- For nonnegative `c`, every entry `c i j` appears at a unique index of `costLevel c`. -/
theorem existsUnique_costLevel_eq {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (i j : Fin n) :
    ∃! h : Fin (numPosCosts c + 1), costLevel c h = c i j := by
  have hmem : c i j ∈ costLevelFinset c := by
    rw [mem_costLevelFinset_iff]
    rcases (hc i j).eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr ⟨⟨i, j, rfl⟩, hlt⟩
  have hrange : c i j ∈ Set.range (costLevel c) := by
    rw [costLevel_def, Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨h, hh⟩ := hrange
  exact ⟨h, hh, fun h' hh' ↦ (costLevel c).injective (hh'.trans hh.symm)⟩

/-- For nonnegative `c` on a nonempty index set, `c_{(g)} = max_{i,j} c_{ij}`. -/
theorem costLevel_last_eq_max {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty) :
    costLevel c (Fin.last (numPosCosts c)) = Finset.univ.sup' hne (Function.uncurry c) := by
  have hz : 0 < numPosCosts c + 1 := Nat.succ_pos _
  have hlast : costLevel c (Fin.last (numPosCosts c)) =
      (costLevelFinset c).max' (Finset.card_pos.mp (card_costLevelFinset c ▸ hz)) := by
    rw [costLevel_def]; exact Finset.orderEmbOfFin_last (card_costLevelFinset c) hz
  rw [hlast]; apply le_antisymm
  · refine Finset.max'_le _ _ _ fun v hv ↦ ?_
    rcases mem_costLevelFinset_iff.mp hv with rfl | ⟨⟨i, j, rfl⟩, _⟩
    · obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hne
      exact (hc i₀ j₀).trans (Finset.le_sup' (f := Function.uncurry c) hij₀)
    · exact Finset.le_sup' (f := Function.uncurry c) (Finset.mem_univ (i, j))
  · refine Finset.sup'_le hne (Function.uncurry c) fun ⟨i, j⟩ _ ↦ ?_
    obtain ⟨h, hh, _⟩ := existsUnique_costLevel_eq hc i j
    have hmem : c i j ∈ costLevelFinset c := by
      rw [← hh, costLevel_def]
      exact Finset.orderEmbOfFin_mem (costLevelFinset c) (card_costLevelFinset c) h
    exact Finset.le_max' _ _ hmem

/-- Total assignment weight `∑_{c_{ij} = c_{(h)}} x_{ij}` at cost level `h`. -/
noncomputable def costLevelDemand {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (h : Fin (numPosCosts c + 1)) : ℝ :=
  ∑ ij : Fin n × Fin n with c ij.1 ij.2 = costLevel c h, x ij.1 ij.2

/-- Unapplied definitional equation for `costLevelDemand`. -/
lemma costLevelDemand_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    costLevelDemand c x =
      fun h ↦ ∑ ij : Fin n × Fin n with c ij.1 ij.2 = costLevel c h, x ij.1 ij.2 := by rfl

/-- Pointwise evaluation of `costLevelDemand`. -/
@[simp, grind =]
lemma costLevelDemand_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (h : Fin (numPosCosts c + 1)) :
    costLevelDemand c x h =
      ∑ ij : Fin n × Fin n with c ij.1 ij.2 = costLevel c h, x ij.1 ij.2 := by rfl

/-- For `(x, y) ∈ pMedianIntSet p c`, `costLevelDemand c x h` counts clients at cost `h`. -/
theorem costLevelDemand_eq_card_assigned {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (h : Fin (numPosCosts c + 1)) :
    costLevelDemand c x h =
      (#{i : Fin n | c i (assignedFacility hxy i) = costLevel c h} : ℝ) := by
  rw [costLevelDemand_apply, Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n, (∑ j : Fin n, if c i j = costLevel c h then x i j else 0) =
      if c i (assignedFacility hxy i) = costLevel c h then (1 : ℝ) else 0 := fun i ↦ by
    have hcongr : ∀ j : Fin n, (if c i j = costLevel c h then x i j else 0) =
        if j = assignedFacility hxy i then
          (if c i j = costLevel c h then (1 : ℝ) else 0) else 0 := fun j ↦ by
      rw [entry_eq_ite_assignedFacility hxy i j]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ ↦ hcongr j]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]; simp

/-- For `(x, y) ∈ pMedianIntSet p c`, `costLevelDemand c x h` is a natural-number cast. -/
theorem exists_nat_costLevelDemand_eq {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hxy : (x, y) ∈ pMedianIntSet p c) (h : Fin (numPosCosts c + 1)) :
    ∃ k : ℕ, costLevelDemand c x h = (k : ℝ) :=
  ⟨#{i : Fin n | c i (assignedFacility hxy i) = costLevel c h},
    costLevelDemand_eq_card_assigned hxy h⟩

/-- For nonnegative `c`, summing `costLevelDemand c x h` over `h` recovers `∑_{i,j} x_{ij}`. -/
theorem sum_costLevelDemand_eq_sum_entries {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (x : Matrix (Fin n) (Fin n) ℝ) :
    ∑ h : Fin (numPosCosts c + 1), costLevelDemand c x h = ∑ i : Fin n, ∑ j : Fin n, x i j := by
  simp only [costLevelDemand_apply, Finset.sum_filter]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨h₀, hh₀, huniq⟩ := existsUnique_costLevel_eq hc i j
  have hite : ∀ h : Fin (numPosCosts c + 1),
      (if c i j = costLevel c h then x i j else 0) = if h = h₀ then x i j else 0 := fun h ↦ by
    by_cases hh : h = h₀
    · subst hh; simp [hh₀]
    · simp [hh, show c i j ≠ costLevel c h from fun heq ↦ hh (huniq h heq.symm)]
  rw [Finset.sum_congr rfl fun h _ ↦ hite h]; simp

/-- For `(x, y) ∈ pMedianIntSet p c` and nonnegative `c`, the level demands sum to `n`. -/
theorem sum_costLevelDemand_eq {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hxy : (x, y) ∈ pMedianIntSet p c) :
    ∑ h : Fin (numPosCosts c + 1), costLevelDemand c x h = (n : ℝ) := by
  rw [sum_costLevelDemand_eq_sum_entries hc x]; simp [hxy.1.2.2.2.1]

/-- Feasibility predicate for the staircase MILP `(DOMP_s)`. -/
def DompSFeasible {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ l : Fin n, ∑ h, w l h = 1) ∧ (∀ h, ∑ l, w l h = costLevelDemand c x h) ∧
  (∀ (l : Fin n) (hl : l.val + 1 < n) (h : Fin (numPosCosts c + 1)),
    0 < h.val → (∑ h' with h' < h, w ⟨l.val + 1, hl⟩ h') + (∑ h' with h ≤ h', w l h') ≤ 1) ∧
  (∀ l h, w l h = 0 ∨ w l h = 1) ∧ (x, y) ∈ pMedianIntSet p c

/-- Definitional equation for `DompSFeasible`. -/
lemma dompSFeasible_def {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    DompSFeasible p c w x y =
      ((∀ l : Fin n, ∑ h, w l h = 1) ∧ (∀ h, ∑ l, w l h = costLevelDemand c x h) ∧
      (∀ (l : Fin n) (hl : l.val + 1 < n) (h : Fin (numPosCosts c + 1)),
        0 < h.val → (∑ h' with h' < h, w ⟨l.val + 1, hl⟩ h') + (∑ h' with h ≤ h', w l h') ≤ 1) ∧
      (∀ l h, w l h = 0 ∨ w l h = 1) ∧ (x, y) ∈ pMedianIntSet p c) := by rfl

/-- Logical characterization of `DompSFeasible`. -/
@[simp, grind =]
lemma dompSFeasible_iff {n : ℕ} {p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    DompSFeasible p c w x y ↔
      (∀ l : Fin n, ∑ h, w l h = 1) ∧ (∀ h, ∑ l, w l h = costLevelDemand c x h) ∧
      (∀ (l : Fin n) (hl : l.val + 1 < n) (h : Fin (numPosCosts c + 1)),
        0 < h.val → (∑ h' with h' < h, w ⟨l.val + 1, hl⟩ h') + (∑ h' with h ≤ h', w l h') ≤ 1) ∧
      (∀ l h, w l h = 0 ∨ w l h = 1) ∧ (x, y) ∈ pMedianIntSet p c := by rfl

/-- Projection extracting `(x, y) ∈ pMedianIntSet p c` from `DompSFeasible`. -/
theorem DompSFeasible.mem_pMedianIntSet {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} (hfeas : DompSFeasible p c w x y) :
    (x, y) ∈ pMedianIntSet p c := hfeas.2.2.2.2

/-- Objective function `∑_{h=0}^g ∑_{l=1}^n λ_l c_{(h)} w_{lh}` of `(DOMP_s)`. -/
noncomputable def dompSObj {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ) : ℝ :=
  ∑ h : Fin (numPosCosts c + 1), ∑ l : Fin n, lam l * costLevel c h * w l h

/-- Definitional equation for `dompSObj`. -/
lemma dompSObj_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ) : dompSObj c lam w =
      ∑ h : Fin (numPosCosts c + 1), ∑ l : Fin n, lam l * costLevel c h * w l h := by rfl

/-- Simplification rule for `dompSObj`. -/
@[simp, grind =]
lemma dompSObj_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ) : dompSObj c lam w =
      ∑ h : Fin (numPosCosts c + 1), ∑ l : Fin n, lam l * costLevel c h * w l h := by rfl

private lemma fin_monotone_of_le_succ {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (hf : ∀ (l : Fin n) (hl : l.val + 1 < n), f l ≤ f ⟨l.val + 1, hl⟩) : Monotone f := by
  intro a ⟨m, hm⟩ hab
  induction m with
  | zero => have ha : a = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hab); rw [ha]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (show a.val ≤ m + 1 from hab) with heq | hlt
    · have ha : a = ⟨m + 1, hm⟩ := Fin.ext heq; rw [ha]
    · exact (ih (by omega) (Nat.lt_succ_iff.mp hlt)).trans (hf ⟨m, by omega⟩ hm)

private lemma card_filter_comp_eq_sum {n K : ℕ} (u : Fin n → Fin K)
    (P : Fin K → Prop) [DecidablePred P] :
    #{l : Fin n | P (u l)} = ∑ h : Fin K with P h, #{l : Fin n | u l = h} := by
  simp only [Finset.card_filter]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma eq_orderStatistic_of_monotone_card_le {n : ℕ} {u a : Fin n → ℝ}
    (hu : Monotone u) (hcard : ∀ t : ℝ, #{l : Fin n | u l ≤ t} = #{i : Fin n | a i ≤ t})
    (l : Fin n) : u l = TauCeti.orderStatistic l a := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hu, hcard t, TauCeti.orderStatistic_le_iff]

/-- Every feasible solution `(w, x, y)` of `(DOMP_s)` evaluates to `dompCombObj` of
`openedFacilities y`. -/
theorem dompSObj_eq_dompCombObj {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ)
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hfeas : DompSFeasible p c w x y) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) :
    dompSObj c lam w = dompCombObj c lam (openedFacilities y)
      (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp) := by
  obtain ⟨hrow, hcol, hsort, hbin, hxy⟩ := hfeas
  have hex : ∀ l : Fin n, ∃! h : Fin (numPosCosts c + 1), w l h = 1 :=
    fun l ↦ existsUnique_eq_one_of_sum_eq_one (hbin l) (hrow l)
  let hPos : Fin n → Fin (numPosCosts c + 1) := fun l ↦ (hex l).choose
  have hhPos_spec : ∀ l, w l (hPos l) = 1 := fun l ↦ (hex l).choose_spec.1
  have hhPos_ite : ∀ l h, w l h = if h = hPos l then 1 else 0 := fun l h ↦ by
    rw [eq_ite_of_zero_or_one (hbin l) h]
    simp [show (w l h = 1 ↔ h = hPos l) from
      ⟨(hex l).choose_spec.2 h, fun heq ↦ heq ▸ hhPos_spec l⟩]
  have hw_nonneg : ∀ l h, 0 ≤ w l h := fun l h ↦ by rcases hbin l h with h0 | h1 <;> linarith
  have hhPos_mono : Monotone hPos := by
    refine fin_monotone_of_le_succ fun l hl ↦ ?_
    by_contra hlt; push Not at hlt
    have hhpos : 0 < (hPos l).val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hlt)
    have hineq := hsort l hl (hPos l) hhpos
    have h1 : 1 ≤ ∑ h' with h' < hPos l, w ⟨l.val + 1, hl⟩ h' := by
      have hmem : hPos ⟨l.val + 1, hl⟩ ∈ ({h' | h' < hPos l} : Finset _) := by simpa using hlt
      exact (hhPos_spec _).symm.trans_le (Finset.single_le_sum (fun h' _ ↦ hw_nonneg _ h') hmem)
    have h2 : 1 ≤ ∑ h' with hPos l ≤ h', w l h' :=
      (hhPos_spec l).symm.trans_le (Finset.single_le_sum (fun h' _ ↦ hw_nonneg l h') (by simp))
    linarith
  let hY := openedFacilities_nonempty hxy hp
  let a : Fin n → ℝ := allocCost c (openedFacilities y) hY
  have ha_eq : ∀ i, a i = c i (assignedFacility hxy i) :=
    fun i ↦ (cost_assignedFacility_eq_allocCost hxy hp i).symm
  let hCli : Fin n → Fin (numPosCosts c + 1) :=
    fun i ↦ (existsUnique_costLevel_eq hc i (assignedFacility hxy i)).choose
  have hhCli_spec : ∀ i, costLevel c (hCli i) = a i := fun i ↦ by
    rw [ha_eq i]; exact (existsUnique_costLevel_eq hc i (assignedFacility hxy i)).choose_spec.1
  have hmult : ∀ h : Fin (numPosCosts c + 1),
      #{l : Fin n | hPos l = h} = #{i : Fin n | hCli i = h} := fun h ↦ by
    apply Nat.cast_injective (R := ℝ)
    have hlhs : (#{l : Fin n | hPos l = h} : ℝ) = ∑ l : Fin n, w l h := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hhPos_ite l h]; split_ifs <;> simp_all [eq_comm]
    have hrhs : costLevelDemand c x h = (#{i : Fin n | hCli i = h} : ℝ) := by
      rw [costLevelDemand_eq_card_assigned hxy h]; congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← ha_eq i, ← hhCli_spec i]
      exact (costLevel c).injective.eq_iff
    rw [hlhs, hcol h, hrhs]
  have hsublevel : ∀ t : ℝ,
      #{l : Fin n | costLevel c (hPos l) ≤ t} = #{i : Fin n | a i ≤ t} := fun t ↦ by
    have hrw : #{i : Fin n | a i ≤ t} = #{i : Fin n | costLevel c (hCli i) ≤ t} := by
      congr 1; ext i; simp [hhCli_spec i]
    rw [hrw, card_filter_comp_eq_sum hPos (fun h ↦ costLevel c h ≤ t),
      card_filter_comp_eq_sum hCli (fun h ↦ costLevel c h ≤ t)]
    exact Finset.sum_congr rfl fun h _ ↦ hmult h
  have hval : ∀ l : Fin n, costLevel c (hPos l) = TauCeti.orderStatistic l a :=
    eq_orderStatistic_of_monotone_card_le ((costLevel_mono c).comp hhPos_mono) hsublevel
  rw [dompSObj_apply, Finset.sum_comm, dompCombObj_apply, orderedMedianFun_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_congr rfl fun h _ ↦ show lam l * costLevel c h * w l h =
    if h = hPos l then lam l * costLevel c h else 0 by rw [hhPos_ite l h]; split_ifs <;> ring]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hval l]

/-- Canonical binary staircase matrix placing `1` at `(l, h)` when the `l`-th sorted allocation
cost of `Y` equals `costLevel c h`. -/
noncomputable def canonicalStaircaseWeight {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ :=
  fun l h ↦ if TauCeti.orderStatistic l (allocCost c Y hY) = costLevel c h then 1 else 0

/-- Definitional equation for `canonicalStaircaseWeight`. -/
lemma canonicalStaircaseWeight_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) : canonicalStaircaseWeight c Y hY =
      fun l h ↦ if TauCeti.orderStatistic l (allocCost c Y hY) = costLevel c h then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `canonicalStaircaseWeight`. -/
@[simp, grind =]
lemma canonicalStaircaseWeight_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (Y : Finset (Fin n)) (hY : Y.Nonempty) (l : Fin n) (h : Fin (numPosCosts c + 1)) :
    canonicalStaircaseWeight c Y hY l h =
      if TauCeti.orderStatistic l (allocCost c Y hY) = costLevel c h then 1 else 0 := by rfl

private lemma existsUnique_costLevel_orderStatistic {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {Y : Finset (Fin n)} (hY : Y.Nonempty) (l : Fin n) :
    ∃! h : Fin (numPosCosts c + 1),
      costLevel c h = TauCeti.orderStatistic l (allocCost c Y hY) := by
  let i₀ := Tuple.sort (allocCost c Y hY) l
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_allocCost_eq c hY i₀
  rw [TauCeti.orderStatistic_def]
  change ∃! h, costLevel c h = allocCost c Y hY i₀
  rw [← hj₀]; exact existsUnique_costLevel_eq hc i₀ j₀

/-- Evaluating `dompSObj` at `canonicalStaircaseWeight c Y hY` recovers `dompCombObj c lam Y hY`. -/
theorem dompSObj_canonicalStaircaseWeight {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) {Y : Finset (Fin n)} (hY : Y.Nonempty) :
    dompSObj c lam (canonicalStaircaseWeight c Y hY) = dompCombObj c lam Y hY := by
  rw [dompSObj_apply, Finset.sum_comm, dompCombObj_apply, orderedMedianFun_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  obtain ⟨h₀, hh₀, huniq⟩ := existsUnique_costLevel_orderStatistic hc hY l
  have hcongr : ∀ h : Fin (numPosCosts c + 1),
      lam l * costLevel c h * canonicalStaircaseWeight c Y hY l h =
        if h = h₀ then lam l * costLevel c h else 0 := fun h ↦ by
    rw [canonicalStaircaseWeight_apply]
    by_cases hh : h = h₀
    · subst hh; simp [hh₀]
    · simp [hh, show TauCeti.orderStatistic l (allocCost c Y hY) ≠ costLevel c h from
        fun heq ↦ hh (huniq h heq.symm)]
  rw [Finset.sum_congr rfl fun h _ ↦ hcongr h]; simp [hh₀]

/-- Every `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`) extends via `canonicalStaircaseWeight`
to a feasible solution of `(DOMP_s)`. -/
theorem dompSFeasible_canonicalStaircaseWeight {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) :
    DompSFeasible p c
      (canonicalStaircaseWeight c (openedFacilities y) (openedFacilities_nonempty hxy hp)) x y := by
  let hY := openedFacilities_nonempty hxy hp
  have hrow : ∀ l : Fin n,
      ∑ h, canonicalStaircaseWeight c (openedFacilities y) hY l h = 1 := fun l ↦ by
    obtain ⟨h₀, hh₀, huniq⟩ := existsUnique_costLevel_orderStatistic hc hY l
    have hcongr : ∀ h : Fin (numPosCosts c + 1),
        canonicalStaircaseWeight c (openedFacilities y) hY l h =
          if h = h₀ then 1 else 0 := fun h ↦ by
      rw [canonicalStaircaseWeight_apply]
      by_cases hh : h = h₀
      · subst hh; simp [hh₀]
      · simp [hh, show TauCeti.orderStatistic l (allocCost c (openedFacilities y) hY) ≠
          costLevel c h from fun heq ↦ hh (huniq h heq.symm)]
    rw [Finset.sum_congr rfl fun h _ ↦ hcongr h]; simp
  refine ⟨hrow, ?_, ?_, ?_, hxy⟩
  · intro h; rw [costLevelDemand_eq_card_assigned hxy h]
    have hperm : ∑ l : Fin n, canonicalStaircaseWeight c (openedFacilities y) hY l h =
        ∑ i : Fin n,
          (if allocCost c (openedFacilities y) hY i = costLevel c h then (1 : ℝ) else 0) := by
      simp only [canonicalStaircaseWeight_apply, TauCeti.orderStatistic_def]
      exact Equiv.sum_comp (Tuple.sort (allocCost c (openedFacilities y) hY))
        (fun i ↦ if allocCost c (openedFacilities y) hY i = costLevel c h then (1 : ℝ) else 0)
    rw [hperm, Finset.sum_congr rfl fun i _ ↦ show
      (if allocCost c (openedFacilities y) hY i = costLevel c h then (1 : ℝ) else 0) =
      if c i (assignedFacility hxy i) = costLevel c h then 1 else 0 by
      rw [cost_assignedFacility_eq_allocCost hxy hp i]]; simp
  · intro l hl h _
    let a := allocCost c (openedFacilities y) hY
    have hmono : TauCeti.orderStatistic l a ≤ TauCeti.orderStatistic ⟨l.val + 1, hl⟩ a :=
      orderStatistic_monotone a (Fin.le_def.mpr (Nat.le_succ l.val))
    have hnonneg : ∀ l' h', 0 ≤ canonicalStaircaseWeight c (openedFacilities y) hY l' h' :=
      fun l' h' ↦ by rw [canonicalStaircaseWeight_apply]; split_ifs <;> norm_num
    rcases lt_or_ge (TauCeti.orderStatistic l a) (costLevel c h) with hlt | hge
    · have hzero :
          (∑ h' with h ≤ h', canonicalStaircaseWeight c (openedFacilities y) hY l h') = 0 := by
        refine Finset.sum_eq_zero fun h' hh' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
        rw [canonicalStaircaseWeight_apply]
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (hlt.trans_le (costLevel_mono c hh')).ne
      have hle1 := (Finset.sum_le_univ_sum_of_nonneg (s := {h' | h' < h})
        (hnonneg ⟨l.val + 1, hl⟩)).trans_eq (hrow ⟨l.val + 1, hl⟩)
      linarith
    · have hzero : (∑ h' with h' < h,
          canonicalStaircaseWeight c (openedFacilities y) hY ⟨l.val + 1, hl⟩ h') = 0 := by
        refine Finset.sum_eq_zero fun h' hh' ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh'
        rw [canonicalStaircaseWeight_apply]
        exact ite_eq_right_iff.mpr fun heq ↦
          absurd heq.symm ((costLevel_strictMono c hh').trans_le (hge.trans hmono)).ne
      have hle1 := (Finset.sum_le_univ_sum_of_nonneg (s := {h' | h ≤ h'})
        (hnonneg l)).trans_eq (hrow l)
      linarith
  · intro l h; rw [canonicalStaircaseWeight_apply]; split_ifs <;> simp

/-- Every nonempty facility subset `Y` of size `p` (`c ≥ 0`) induces a feasible `(DOMP_s)`
solution achieving `dompCombObj c lam Y hY`. -/
theorem exists_dompSFeasible_of_finset {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) (hcard : Y.card = p) :
    ∃ w x y, DompSFeasible p c w x y ∧ dompSObj c lam w = dompCombObj c lam Y hY := by
  have hp : 1 ≤ p := by have := Finset.card_pos.mpr hY; omega
  let hmem := canonicalAssign_mem_pMedianIntSet c hY hcard
  have hop := openedFacilities_indicatorVec Y
  let w := canonicalStaircaseWeight c (openedFacilities (indicatorVec Y))
    (openedFacilities_nonempty hmem hp)
  refine ⟨w, canonicalAssign c Y hY, indicatorVec Y,
    dompSFeasible_canonicalStaircaseWeight hmem hp hc, ?_⟩
  rw [dompSObj_canonicalStaircaseWeight hc lam]; simp [dompCombObj_apply, allocCost_def, hop]

/-- For `1 ≤ p` and `c ≥ 0`, the infimum of `(DOMP_s)` equals `dompOptVal c lam p`. -/
theorem sInf_dompS_eq_dompOptVal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ)
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) :
    sInf {z : ℝ | ∃ w x y, DompSFeasible p c w x y ∧ z = dompSObj c lam w} =
      dompOptVal c lam p := by
  rw [dompOptVal_def]; congr 1; ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨w, x, y, hfeas, rfl⟩
    exact ⟨openedFacilities y, openedFacilities_nonempty hfeas.mem_pMedianIntSet hp,
      card_openedFacilities_eq hfeas.mem_pMedianIntSet, dompSObj_eq_dompCombObj lam hfeas hp hc⟩
  · rintro ⟨Y, hY, hcard, rfl⟩
    obtain ⟨w, x, y, hfeas, hobj⟩ := exists_dompSFeasible_of_finset hc lam hY hcard
    exact ⟨w, x, y, hfeas, hobj.symm⟩

/-- For `1 ≤ p ≤ n` and `c ≥ 0`, `(DOMP_s)` attains its optimal value `dompOptVal c lam p`. -/
theorem exists_dompS_optimal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hc : ∀ i j, 0 ≤ c i j) :
    ∃ w x y, DompSFeasible p c w x y ∧ dompSObj c lam w = dompOptVal c lam p ∧
      ∀ w' x' y', DompSFeasible p c w' x' y' → dompSObj c lam w ≤ dompSObj c lam w' := by
  obtain ⟨Y, hY, hcard, hopt, hmin⟩ := exists_dompComb_optimal c lam hp1 hpn
  obtain ⟨w, x, y, hfeas, hobj⟩ := exists_dompSFeasible_of_finset hc lam hY hcard
  refine ⟨w, x, y, hfeas, hobj.trans hopt, fun w' x' y' hfeas' ↦ ?_⟩
  rw [hobj, dompSObj_eq_dompCombObj lam hfeas' hp1 hc]
  exact hmin (openedFacilities y') (openedFacilities_nonempty hfeas'.mem_pMedianIntSet hp1)
    (card_openedFacilities_eq hfeas'.mem_pMedianIntSet)

end Papers.arxiv_2602_15151
