module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.ElementaryCells
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of the Interval Ordering Problem (Section 5.2)

This module formalizes Section 5.2 of Pawlowski and Froese (arXiv:2604.24237), reusing
`Cslib.Complexity.Partition` and `Cslib.Complexity.Partition_npHard` from `CslibFrontier`:

* **Problem 2 (`pr:partition`)**: `PartitionProblem` (re-exporting `Cslib.Complexity.Partition`).
* **Theorem 6 (`thm:general-reduction`)**: `f`-Interval Ordering is NP-hard whenever `f` has three
  linear pieces with slopes `c₁ < c₂ < c₃` on `[0, 2ε]`, `[x₀ - ε, x₀]`, and `[x₀, x₀ + ε]`
  (`ε > 0`, `x₀ > 2ε`).
* **Corollary 2 (`cor:general-reduction`)**: `f`-Interval Ordering is NP-hard for continuous
  strictly increasing and continuous strictly decreasing 3-piece piecewise linear cost functions.
* **Corollary 3 (`cor:sub-superadditive-hardness`)**: `f`-Interval Ordering is NP-hard for
  subadditive and for superadditive cost functions.

## Main definitions

* `Papers.arxiv_2604_24237.PartitionProblem`: Problem 2 (`pr:partition`), aliasing
  `Cslib.Complexity.Partition`.
* `Papers.arxiv_2604_24237.RatIntervalOrderingInstance`, `encRatIntervalOrdering`,
  `RatIntervalOrderingProblem`: rational encoding of Problem 1 (`pr:f-interval-ordering`).
* `Papers.arxiv_2604_24237.toRatIntervalOrderingShift`: polynomial-time Karp reduction from
  `Partition` to `RatIntervalOrderingProblem`.
* `Papers.arxiv_2604_24237.hardIncCost`, `hardDecCost`: 3-piece continuous strictly monotone
  cost functions for Corollary 2.
* `Papers.arxiv_2604_24237.hardBaseCost`, `hardSubaddCost`, `hardSuperaddCost`: base,
  subadditive, and superadditive cost functions for Corollary 3.

## Main results

* `partitionProblem_npHard` (Problem 2, `pr:partition`).
* `general_reduction_real_iff`, `general_reduction_npHard` (Theorem 6, `thm:general-reduction`).
* `hardIncCost_continuous_strictMono_npHard`, `hardDecCost_continuous_strictAnti_npHard`
  (Corollary 2, `cor:general-reduction`).
* `hardSubaddCost_subadditive_npHard`, `hardSuperaddCost_superadditive_npHard`
  (Corollary 3, `cor:sub-superadditive-hardness`).
-/

public section

namespace Papers.arxiv_2604_24237

open scoped BigOperators
open Turing.MultiTapeTM Cslib.Complexity

/-! ### Problem 2 (`pr:partition`) and rational encoding of Problem 1 -/

/-- **Problem 2 (`pr:partition`)**: `Partition`, directly reusing `Cslib.Complexity.Partition`. -/
abbrev PartitionProblem : Set (List ℕ) := Cslib.Complexity.Partition

/-- `Partition` is NP-hard (re-exported from `CslibFrontier`). -/
theorem partitionProblem_npHard :
    NPHard (encList encNat) PartitionProblem :=
  Cslib.Complexity.Partition_npHard

/-- A rational-endpoint instance of `f`-Interval Ordering (Problem 1, `pr:f-interval-ordering`). -/
@[ext] structure RatIntervalOrderingInstance where
  /-- Rational endpoint pairs `(a, b)` representing half-open intervals `[a, b)`. -/
  intervals : List (ℚ × ℚ)
  /-- Rational cost threshold `W`. -/
  bound : ℚ

/-- Validity predicate: every rational pair `(a, b)` has `a < b`. -/
def RatIntervalOrderingInstance.isValid (x : RatIntervalOrderingInstance) : Prop :=
  ∀ p ∈ x.intervals, p.1 < p.2

/-- Convert a rational instance's interval list to its finite set of `RealInterval`s. -/
noncomputable def RatIntervalOrderingInstance.toFinset (x : RatIntervalOrderingInstance) :
    Finset RealInterval := by
  classical
  exact (x.intervals.filterMap fun p =>
    if h : p.1 < p.2 then some ⟨(p.1 : ℝ), (p.2 : ℝ), Rat.cast_lt.mpr h⟩ else none).toFinset

/-- Binary Turing-machine encoding of `RatIntervalOrderingInstance`. -/
@[expose] def encRatIntervalOrdering : RatIntervalOrderingInstance ↪ List Bool where
  toFun x := encPair (encList (encPair encRat encRat)) encRat (x.intervals, x.bound)
  inj' a b h := by
    have h' := (encPair (encList (encPair encRat encRat)) encRat).injective h
    exact RatIntervalOrderingInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- Decision language for `f`-Interval Ordering on rational-endpoint instances. -/
def RatIntervalOrderingProblem (f : ℝ → ℝ) : Set RatIntervalOrderingInstance :=
  { x | x.isValid ∧ IntervalOrderingYes f x.toFinset x.bound }

/-! ### Core mathematical equivalence of Theorem 6 (`thm:general-reduction`) -/

/-- The `k`-th subinterval `[2ε · S_k / S, 2ε · (S_k + x_k) / S)` for positive list `xs` at
index `k < xs.length` (`S = xs.sum`, `S_k = (xs.take k).sum`). -/
noncomputable def redSubInterval (ε : ℝ) (hε : 0 < ε) (xs : List ℕ)
    (hpos : ∀ x ∈ xs, 0 < x) (k : Fin xs.length) : RealInterval where
  startPt := 2 * ε * ((xs.take k.val).sum : ℝ) / (xs.sum : ℝ)
  endPt := 2 * ε * (((xs.take k.val).sum + xs[k.val] : ℕ) : ℝ) / (xs.sum : ℝ)
  lt := by
    have hxk : 0 < xs[k.val] := hpos _ (List.getElem_mem k.isLt)
    have hS : 0 < xs.sum :=
      lt_of_lt_of_le hxk (List.le_sum_of_mem (List.getElem_mem k.isLt))
    have hSR : (0 : ℝ) < (xs.sum : ℝ) := by exact_mod_cast hS
    have hxkR : (0 : ℝ) < (xs[k.val] : ℝ) := by exact_mod_cast hxk
    rw [Nat.cast_add, div_lt_div_iff_of_pos_right hSR]
    nlinarith

/-- The top interval `[0, x₀ + ε)` in the Theorem 6 reduction. -/
noncomputable def redTopInterval (ε x₀ : ℝ) (hε : 0 < ε) (hx₀ : 2 * ε < x₀) :
    RealInterval where
  startPt := 0
  endPt := x₀ + ε
  lt := by linarith

private theorem redSubInterval_length (ε : ℝ) (hε : 0 < ε) (xs : List ℕ)
    (hpos : ∀ x ∈ xs, 0 < x) (k : Fin xs.length) :
    (redSubInterval ε hε xs hpos k).length = 2 * ε * (xs[k.val] : ℝ) / (xs.sum : ℝ) := by
  rw [RealInterval.length_eq]; dsimp only [redSubInterval]
  rw [Nat.cast_add]
  ring

private theorem sum_take_lt_of_lt {xs : List ℕ}
    {i j : Fin xs.length} (hij : i < j) :
    (xs.take i.val).sum + xs[i.val] ≤ (xs.take j.val).sum := by
  have htake_succ : xs.take (i.val + 1) = xs.take i.val ++ [xs[i.val]] :=
    List.take_succ_eq_append_getElem i.isLt
  have hsum_succ : (xs.take (i.val + 1)).sum = (xs.take i.val).sum + xs[i.val] := by
    rw [htake_succ, List.sum_append, List.sum_singleton]
  rw [← hsum_succ]
  have hle : i.val + 1 ≤ j.val := Fin.lt_def.mp hij
  have hsplit : xs.take j.val = xs.take (i.val + 1) ++ (xs.take j.val).drop (i.val + 1) := by
    have h1 := (List.take_append_drop (i.val + 1) (xs.take j.val)).symm
    rw [List.take_take, Nat.min_eq_left hle] at h1
    exact h1
  rw [hsplit, List.sum_append]
  omega

private theorem redSubInterval_inj (ε : ℝ) (hε : 0 < ε) (xs : List ℕ)
    (hpos : ∀ x ∈ xs, 0 < x) : Function.Injective (redSubInterval ε hε xs hpos) := by
  intro i j hij
  by_contra hne
  have hs : (redSubInterval ε hε xs hpos i).startPt =
      (redSubInterval ε hε xs hpos j).startPt := congrArg RealInterval.startPt hij
  dsimp only [redSubInterval] at hs
  have hS : (0 : ℝ) < (xs.sum : ℝ) := by
    have hxk : 0 < xs[i.val] := hpos _ (List.getElem_mem i.isLt)
    exact_mod_cast lt_of_lt_of_le hxk (List.le_sum_of_mem (List.getElem_mem i.isLt))
  have hsum_eq : ((xs.take i.val).sum : ℝ) = ((xs.take j.val).sum : ℝ) := by
    have hmul : 2 * ε * ((xs.take i.val).sum : ℝ) = 2 * ε * ((xs.take j.val).sum : ℝ) := by
      have := congrArg (· * (xs.sum : ℝ)) hs
      rwa [div_mul_cancel₀ _ (ne_of_gt hS), div_mul_cancel₀ _ (ne_of_gt hS)] at this
    nlinarith
  have hsum_nat : (xs.take i.val).sum = (xs.take j.val).sum := by exact_mod_cast hsum_eq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := sum_take_lt_of_lt hlt
    have hxk : 0 < xs[i.val] := hpos _ (List.getElem_mem i.isLt)
    omega
  · have h1 := sum_take_lt_of_lt hgt
    have hxk : 0 < xs[j.val] := hpos _ (List.getElem_mem j.isLt)
    omega

private theorem redSubInterval_disjoint (ε : ℝ) (hε : 0 < ε) (xs : List ℕ)
    (hpos : ∀ x ∈ xs, 0 < x) {i j : Fin xs.length} (hij : i ≠ j) :
    Disjoint (redSubInterval ε hε xs hpos i).toSet (redSubInterval ε hε xs hpos j).toSet := by
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  have hS : (0 : ℝ) < (xs.sum : ℝ) := by
    have hxk : 0 < xs[i.val] := hpos _ (List.getElem_mem i.isLt)
    exact_mod_cast lt_of_lt_of_le hxk (List.le_sum_of_mem (List.getElem_mem i.isLt))
  change (redSubInterval ε hε xs hpos i).startPt ≤ x ∧
    x < (redSubInterval ε hε xs hpos i).endPt at hxi
  change (redSubInterval ε hε xs hpos j).startPt ≤ x ∧
    x < (redSubInterval ε hε xs hpos j).endPt at hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (redSubInterval ε hε xs hpos i).endPt ≤
        (redSubInterval ε hε xs hpos j).startPt := by
      dsimp only [redSubInterval]
      rw [div_le_div_iff_of_pos_right hS]
      have h1 : (((xs.take i.val).sum + xs[i.val] : ℕ) : ℝ) ≤ ((xs.take j.val).sum : ℝ) := by
        exact_mod_cast sum_take_lt_of_lt hlt
      nlinarith
    linarith
  · have hle : (redSubInterval ε hε xs hpos j).endPt ≤
        (redSubInterval ε hε xs hpos i).startPt := by
      dsimp only [redSubInterval]
      rw [div_le_div_iff_of_pos_right hS]
      have h1 : (((xs.take j.val).sum + xs[j.val] : ℕ) : ℝ) ≤ ((xs.take i.val).sum : ℝ) := by
        exact_mod_cast sum_take_lt_of_lt hgt
      nlinarith
    linarith

private theorem redSubInterval_subset_top (ε x₀ : ℝ) (hε : 0 < ε) (hx₀ : 2 * ε < x₀)
    (xs : List ℕ) (hpos : ∀ x ∈ xs, 0 < x) (k : Fin xs.length) :
    (redSubInterval ε hε xs hpos k).toSet ⊆ (redTopInterval ε x₀ hε hx₀).toSet := by
  intro x hx
  have hS : (0 : ℝ) < (xs.sum : ℝ) := by
    have hxk : 0 < xs[k.val] := hpos _ (List.getElem_mem k.isLt)
    exact_mod_cast lt_of_lt_of_le hxk (List.le_sum_of_mem (List.getElem_mem k.isLt))
  have hle_sum : (xs.take k.val).sum + xs[k.val] ≤ xs.sum := by
    have h1 : xs.take (k.val + 1) = xs.take k.val ++ [xs[k.val]] :=
      List.take_succ_eq_append_getElem k.isLt
    have h2 : xs = xs.take (k.val + 1) ++ xs.drop (k.val + 1) :=
      (List.take_append_drop (k.val + 1) xs).symm
    conv_rhs => rw [h2, h1]
    simp only [List.sum_append, List.sum_singleton]
    omega
  have hend_le : (redSubInterval ε hε xs hpos k).endPt ≤ 2 * ε := by
    dsimp only [redSubInterval]
    rw [div_le_iff₀ hS]
    have hleR : (((xs.take k.val).sum + xs[k.val] : ℕ) : ℝ) ≤ (xs.sum : ℝ) := by
      exact_mod_cast hle_sum
    nlinarith
  have hstart_nn : 0 ≤ (redSubInterval ε hε xs hpos k).startPt := by
    dsimp only [redSubInterval]
    exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (le_of_lt hS)
  change (redSubInterval ε hε xs hpos k).startPt ≤ x ∧
    x < (redSubInterval ε hε xs hpos k).endPt at hx
  change 0 ≤ x ∧ x < x₀ + ε
  exact ⟨le_trans hstart_nn hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩

private theorem redTop_not_mem_subs (ε x₀ : ℝ) (hε : 0 < ε) (hx₀ : 2 * ε < x₀)
    (xs : List ℕ) (hpos : ∀ x ∈ xs, 0 < x) :
    ∀ k : Fin xs.length, redSubInterval ε hε xs hpos k ≠ redTopInterval ε x₀ hε hx₀ := by
  intro k heq
  have hS : (0 : ℝ) < (xs.sum : ℝ) := by
    have hxk : 0 < xs[k.val] := hpos _ (List.getElem_mem k.isLt)
    exact_mod_cast lt_of_lt_of_le hxk (List.le_sum_of_mem (List.getElem_mem k.isLt))
  have hle_sum : (xs.take k.val).sum + xs[k.val] ≤ xs.sum := by
    have h1 : xs.take (k.val + 1) = xs.take k.val ++ [xs[k.val]] :=
      List.take_succ_eq_append_getElem k.isLt
    have h2 : xs = xs.take (k.val + 1) ++ xs.drop (k.val + 1) :=
      (List.take_append_drop (k.val + 1) xs).symm
    conv_rhs => rw [h2, h1]
    simp only [List.sum_append, List.sum_singleton]
    omega
  have hend_le : (redSubInterval ε hε xs hpos k).endPt ≤ 2 * ε := by
    dsimp only [redSubInterval]
    rw [div_le_iff₀ hS]
    have hleR : (((xs.take k.val).sum + xs[k.val] : ℕ) : ℝ) ≤ (xs.sum : ℝ) := by
      exact_mod_cast hle_sum
    nlinarith
  have hend_eq : (redSubInterval ε hε xs hpos k).endPt = x₀ + ε :=
    congrArg RealInterval.endPt heq
  linarith

private theorem intervalSetLength_coveredArea_disjoint_red {ℐ S : Finset RealInterval}
    (hS : S ⊆ ℐ) (hdisj : ∀ I ∈ S, ∀ J ∈ S, I ≠ J → Disjoint I.toSet J.toSet) :
    intervalSetLength (coveredArea S) = ∑ I ∈ S, I.length := by
  classical
  let g := gridOf ℐ
  have hmask_disj : ∀ I ∈ S, ∀ J ∈ S, I ≠ J →
      Disjoint (intervalMask ℐ I) (intervalMask ℐ J) := by
    intro I hI J hJ hne
    rw [Finset.disjoint_left]
    intro k hkI hkJ
    have hxI : (g.cellInterval k).startPt ∈ I.toSet := by
      rw [← setOfMask_intervalMask_of_mem (hS hI)]
      exact g.mem_setOfMask.mpr ⟨k, hkI, RealInterval.startPt_mem _⟩
    have hxJ : (g.cellInterval k).startPt ∈ J.toSet := by
      rw [← setOfMask_intervalMask_of_mem (hS hJ)]
      exact g.mem_setOfMask.mpr ⟨k, hkJ, RealInterval.startPt_mem _⟩
    exact Set.disjoint_left.mp (hdisj I hI J hJ hne) hxI hxJ
  have hcov_eq : g.setOfMask (coveredMask ℐ S) = g.setOfMask (S.biUnion (intervalMask ℐ)) := by
    rw [setOfMask_coveredMask hS, g.setOfMask_biUnion]
    ext x
    simp only [mem_coveredArea, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨I, hI, hx⟩; exact ⟨I, hI, (setOfMask_intervalMask_of_mem (hS hI)).symm ▸ hx⟩
    · rintro ⟨I, hI, hx⟩; exact ⟨I, hI, setOfMask_intervalMask_of_mem (hS hI) ▸ hx⟩
  rw [← setOfMask_coveredMask hS, hcov_eq, g.intervalSetLength_setOfMask,
    EndpointGrid.maskLength_eq, Finset.sum_biUnion hmask_disj]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← EndpointGrid.maskLength_eq, ← g.intervalSetLength_setOfMask,
    setOfMask_intervalMask_of_mem (hS hI), intervalSetLength_singleton]

/-- Exact real-valued equivalence of **Theorem 6 (`thm:general-reduction`)**:
for any cost function `f` satisfying the three-piece slope hypotheses (`c₁ < c₂ < c₃`) and any
non-empty list `xs` of positive integers, `xs ∈ Partition` if and only if the reduction instance
`{I_0, I_1, ..., I_n}` has an ordering of cost at most `f(ε) + f(x₀)`. -/
theorem general_reduction_real_iff {f : ℝ → ℝ} {ε x₀ c₁ c₂ c₃ h h' : ℝ}
    (hε : 0 < ε) (hx₀ : 2 * ε < x₀) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hf_low : ∀ x, 0 ≤ x → x ≤ 2 * ε → f x = c₂ * x)
    (hf_mid : ∀ x, x₀ - ε ≤ x → x ≤ x₀ → f x = c₁ * x + h)
    (hf_hi : ∀ x, x₀ ≤ x → x ≤ x₀ + ε → f x = c₃ * x + h')
    {xs : List ℕ} (hne : xs ≠ []) (hpos : ∀ x ∈ xs, 0 < x) :
    let ℐ : Finset RealInterval := by
      classical
      exact insert (redTopInterval ε x₀ hε hx₀)
        (Finset.univ.image (redSubInterval ε hε xs hpos))
    xs ∈ PartitionProblem ↔ IntervalOrderingYes f ℐ (f ε + f x₀) := by
  classical
  set I0 := redTopInterval ε x₀ hε hx₀
  set sub := redSubInterval ε hε xs hpos
  set ℐ : Finset RealInterval := insert I0 (Finset.univ.image sub)
  have hS_pos : 0 < xs.sum := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have ha : 0 < a := hpos a List.mem_cons_self
    simp only [List.sum_cons]; omega
  have hSR_pos : (0 : ℝ) < (xs.sum : ℝ) := by exact_mod_cast hS_pos
  have hf0 : f 0 = 0 := by simpa using hf_low 0 (le_refl _) (by linarith)
  have hfε : f ε = c₂ * ε := hf_low ε (le_of_lt hε) (by linarith)
  have hfx₀_mid : f x₀ = c₁ * x₀ + h := hf_mid x₀ (by linarith) (le_refl _)
  have hfx₀_hi : f x₀ = c₃ * x₀ + h' := hf_hi x₀ (le_refl _) (by linarith)
  have hI0_not_sub : I0 ∉ Finset.univ.image sub := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact redTop_not_mem_subs ε x₀ hε hx₀ xs hpos
  have hcard_ℐ : ℐ.card = xs.length + 1 := by
    rw [Finset.card_insert_of_notMem hI0_not_sub,
      Finset.card_image_of_injective _ (redSubInterval_inj ε hε xs hpos),
      Finset.card_univ, Fintype.card_fin]
  -- Cost of any ordering `σ` depends only on the subset `K ⊆ Fin xs.length` of subintervals
  -- placed before `I0`!
  have hcost_formula : ∀ (σ : Ordering ℐ),
      let k0 := σ.symm ⟨I0, Finset.mem_insert_self _ _⟩
      let beforeIdx : Finset (Fin xs.length) :=
        Finset.univ.filter fun i => sub i ∈ beforeSet σ k0
      let L_bef : ℝ := ∑ i ∈ beforeIdx, (sub i).length
      0 ≤ L_bef ∧ L_bef ≤ 2 * ε ∧
      seqCost f σ = c₂ * L_bef + f (x₀ + ε - L_bef) := by
    intro σ
    set k0 := σ.symm ⟨I0, Finset.mem_insert_self _ _⟩
    set beforeIdx : Finset (Fin xs.length) :=
      Finset.univ.filter fun i => sub i ∈ beforeSet σ k0
    set L_bef : ℝ := ∑ i ∈ beforeIdx, (sub i).length
    have hL_nn : 0 ≤ L_bef := Finset.sum_nonneg fun i _ => le_of_lt (sub i).length_pos
    have hL_le : L_bef ≤ 2 * ε := by
      have hsum_eq : L_bef = 2 * ε * (∑ i ∈ beforeIdx, (xs[i.val] : ℝ)) / (xs.sum : ℝ) := by
        dsimp only [L_bef]
        calc ∑ i ∈ beforeIdx, (sub i).length
            = ∑ i ∈ beforeIdx, (2 * ε * (xs[i.val] : ℝ) / (xs.sum : ℝ)) :=
              Finset.sum_congr rfl fun i _ => redSubInterval_length ε hε xs hpos i
          _ = (∑ i ∈ beforeIdx, 2 * ε * (xs[i.val] : ℝ)) / (xs.sum : ℝ) :=
              (Finset.sum_div _ _ _).symm
          _ = 2 * ε * (∑ i ∈ beforeIdx, (xs[i.val] : ℝ)) / (xs.sum : ℝ) := by
              rw [← Finset.mul_sum]
      rw [hsum_eq, div_le_iff₀ hSR_pos]
      have hsub_sum : ∑ i ∈ beforeIdx, xs[i.val] ≤ xs.sum := by
        have htot : ∑ i : Fin xs.length, xs[i.val] = xs.sum := by
          rw [Fin.sum_univ_def, ← List.ofFn_eq_map, List.ofFn_getElem]
        calc ∑ i ∈ beforeIdx, xs[i.val]
            ≤ ∑ i : Fin xs.length, xs[i.val] :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Nat.zero_le _)
          _ = xs.sum := htot
      have hsub_sumR : ∑ i ∈ beforeIdx, (xs[i.val] : ℝ) ≤ (xs.sum : ℝ) := by
        have : ((∑ i ∈ beforeIdx, xs[i.val] : ℕ) : ℝ) ≤ (xs.sum : ℝ) := by exact_mod_cast hsub_sum
        rwa [Nat.cast_sum] at this
      nlinarith
    refine ⟨hL_nn, hL_le, ?_⟩
    -- Compute `beforeSet σ k0 = beforeIdx.image sub`
    have hbef_eq : beforeSet σ k0 = beforeIdx.image sub := by
      ext J
      constructor
      · intro hJ
        have hJ_in : J ∈ ℐ := beforeSet_subset σ k0 hJ
        rcases Finset.mem_insert.mp hJ_in with rfl | hJ_sub
        · obtain ⟨j, hjk, hjeq⟩ := (mem_beforeSet σ k0).mp hJ
          have hj_k0 : j = k0 := σ.injective (Subtype.ext (by simpa [k0] using hjeq))
          exact absurd hj_k0 (ne_of_lt hjk)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ_sub
          exact Finset.mem_image_of_mem sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
      · intro hJ
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hJ
        exact (Finset.mem_filter.mp hi).2
    -- Length of `exposedPart σ k0` is `x₀ + ε - L_bef`
    have hlen_k0 : intervalSetLength (exposedPart σ k0) = x₀ + ε - L_bef := by
      have hσk0 : (σ k0 : RealInterval) = I0 := by simp [k0]
      have hsub_P : beforeIdx.image sub ⊆ ℐ := by
        intro J hJ; rw [← hbef_eq] at hJ; exact beforeSet_subset σ k0 hJ
      have hsub_area : coveredArea (beforeIdx.image sub) ⊆ I0.toSet := by
        intro x hx
        obtain ⟨J, hJ, hxJ⟩ := mem_coveredArea.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
        exact redSubInterval_subset_top ε x₀ hε hx₀ xs hpos i hxJ
      have hadd : intervalSetLength (I0.toSet \ coveredArea (beforeIdx.image sub)) +
          intervalSetLength (I0.toSet ∩ coveredArea (beforeIdx.image sub)) =
          intervalSetLength I0.toSet := by
        have h := (gridOf ℐ).intervalSetLength_setOfMask_sdiff_add_inter
          (intervalMask ℐ I0) (coveredMask ℐ (beforeIdx.image sub))
        rwa [setOfMask_intervalMask_of_mem (Finset.mem_insert_self _ _),
          setOfMask_coveredMask hsub_P] at h
      have hinter : I0.toSet ∩ coveredArea (beforeIdx.image sub) =
          coveredArea (beforeIdx.image sub) := Set.inter_eq_right.mpr hsub_area
      rw [hinter, intervalSetLength_singleton] at hadd
      have hcov_len : intervalSetLength (coveredArea (beforeIdx.image sub)) = L_bef := by
        rw [intervalSetLength_coveredArea_disjoint_red hsub_P]
        · rw [Finset.sum_image (fun a _ b _ h => redSubInterval_inj ε hε xs hpos h)]
        · intro I hI J hJ hne
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hI
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
          exact redSubInterval_disjoint ε hε xs hpos (fun h => hne (congrArg sub h))
      have hI0_len : I0.length = x₀ + ε := by
        rw [RealInterval.length_eq]; dsimp only [I0, redTopInterval]; ring
      rw [exposedPart_eq, hσk0, hbef_eq]
      linarith
    -- For every `k ≠ k0`: if `k < k0`, `σ k = sub i` is disjoint from `beforeSet σ k`, else empty!
    rw [seqCost_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hlen_k0]
    have hsum_rest : ∑ k ∈ Finset.univ.erase k0, f (intervalSetLength (exposedPart σ k)) =
        c₂ * L_bef := by
      -- Split `erase k0` into `k < k0` and `k0 < k`
      let befK := (Finset.univ.erase k0).filter (fun k => k < k0)
      let aftK := (Finset.univ.erase k0).filter (fun k => ¬ k < k0)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k0) (fun k => k < k0)]
      have haft_zero : ∑ k ∈ aftK, f (intervalSetLength (exposedPart σ k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        obtain ⟨hk_er, hk_notlt⟩ := Finset.mem_filter.mp hk
        have hkne : k ≠ k0 := Finset.ne_of_mem_erase hk_er
        have hk0_lt : k0 < k := lt_of_le_of_ne (not_lt.mp hk_notlt) hkne.symm
        have hI0_bef : I0 ∈ beforeSet σ k := (mem_beforeSet σ k).mpr ⟨k0, hk0_lt, by simp [k0]⟩
        have hsub_I0 : (σ k : RealInterval).toSet ⊆ I0.toSet := by
          rcases Finset.mem_insert.mp (σ k).2 with heq | hsub
          · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using heq))) hkne
          · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hsub
            rw [← heq]
            exact redSubInterval_subset_top ε x₀ hε hx₀ xs hpos i
        have hemp : exposedPart σ k = ∅ := by
          rw [exposedPart_eq, Set.sdiff_eq_empty]
          intro x hx
          exact mem_coveredArea.mpr ⟨I0, hI0_bef, hsub_I0 hx⟩
        rw [hemp, intervalSetLength_empty, hf0]
      have hbef_sum : ∑ k ∈ befK, f (intervalSetLength (exposedPart σ k)) = c₂ * L_bef := by
        have hbij : ∑ k ∈ befK, f (intervalSetLength (exposedPart σ k)) =
            ∑ i ∈ beforeIdx, c₂ * (sub i).length := by
          refine Finset.sum_bij (fun k hk => ?_) ?_ ?_ ?_ ?_
          · have hk_lt : k < k0 := (Finset.mem_filter.mp hk).2
            have hmem_sub : (σ k : RealInterval) ∈ Finset.univ.image sub := by
              rcases Finset.mem_insert.mp (σ k).2 with heq | hsub
              · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using heq))) (ne_of_lt hk_lt)
              · exact hsub
            exact (Finset.mem_image.mp hmem_sub).choose
          · intro k hk
            have hk_lt : k < k0 := (Finset.mem_filter.mp hk).2
            have hmem_sub : (σ k : RealInterval) ∈ Finset.univ.image sub := by
              rcases Finset.mem_insert.mp (σ k).2 with heq | hsub
              · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using heq))) (ne_of_lt hk_lt)
              · exact hsub
            have hspec : sub (Finset.mem_image.mp hmem_sub).choose = (σ k : RealInterval) :=
              (Finset.mem_image.mp hmem_sub).choose_spec.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hspec]
            exact (mem_beforeSet σ k0).mpr ⟨k, hk_lt, rfl⟩
          · intro a ha b hb heq
            have ha_lt : a < k0 := (Finset.mem_filter.mp ha).2
            have hb_lt : b < k0 := (Finset.mem_filter.mp hb).2
            have ha_sub : (σ a : RealInterval) ∈ Finset.univ.image sub := by
              rcases Finset.mem_insert.mp (σ a).2 with h | h
              · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using h))) (ne_of_lt ha_lt)
              · exact h
            have hb_sub : (σ b : RealInterval) ∈ Finset.univ.image sub := by
              rcases Finset.mem_insert.mp (σ b).2 with h | h
              · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using h))) (ne_of_lt hb_lt)
              · exact h
            have h1 := (Finset.mem_image.mp ha_sub).choose_spec.2
            have h2 := (Finset.mem_image.mp hb_sub).choose_spec.2
            exact σ.injective (Subtype.ext (by rw [← h1, heq, h2]))
          · intro i hi
            have hi_bef : sub i ∈ beforeSet σ k0 := (Finset.mem_filter.mp hi).2
            obtain ⟨k, hkk0, hkeq⟩ := (mem_beforeSet σ k0).mp hi_bef
            refine ⟨k, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨ne_of_lt hkk0, Finset.mem_univ _⟩,
              hkk0⟩, ?_⟩
            have hk_sub : (σ k : RealInterval) ∈ Finset.univ.image sub := by
              rw [hkeq]; exact Finset.mem_image_of_mem sub (Finset.mem_univ _)
            exact redSubInterval_inj ε hε xs hpos
              ((Finset.mem_image.mp hk_sub).choose_spec.2.trans hkeq)
          · intro k hk
            have hk_lt : k < k0 := (Finset.mem_filter.mp hk).2
            have hk_sub : (σ k : RealInterval) ∈ Finset.univ.image sub := by
              rcases Finset.mem_insert.mp (σ k).2 with h | h
              · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using h))) (ne_of_lt hk_lt)
              · exact h
            set i := (Finset.mem_image.mp hk_sub).choose
            have hi_eq : sub i = (σ k : RealInterval) := (Finset.mem_image.mp hk_sub).choose_spec.2
            have hdisj_bef : Disjoint (σ k : RealInterval).toSet (coveredArea (beforeSet σ k)) := by
              refine Set.disjoint_left.mpr fun x hxK hxC => ?_
              obtain ⟨J, hJ_bef, hxJ⟩ := mem_coveredArea.mp hxC
              obtain ⟨j, hjk, rfl⟩ := (mem_beforeSet σ k).mp hJ_bef
              have hj_lt : j < k0 := lt_trans hjk hk_lt
              have hj_sub : (σ j : RealInterval) ∈ Finset.univ.image sub := by
                rcases Finset.mem_insert.mp (σ j).2 with h | h
                · exact absurd (σ.injective (Subtype.ext (by simpa [k0] using h))) (ne_of_lt hj_lt)
                · exact h
              obtain ⟨i', _, hi'_eq⟩ := Finset.mem_image.mp hj_sub
              have hne_i : i' ≠ i := fun h =>
                ne_of_lt hjk (σ.injective (Subtype.ext (by rw [← hi'_eq, h, hi_eq])))
              rw [← hi_eq] at hxK; rw [← hi'_eq] at hxJ
              exact Set.disjoint_left.mp (redSubInterval_disjoint ε hε xs hpos hne_i) hxJ hxK
            have hexp_eq : exposedPart σ k = (sub i).toSet := by
              rw [exposedPart_eq, hdisj_bef.sdiff_eq_left, ← hi_eq]
            rw [hexp_eq, intervalSetLength_singleton]
            have hlen_le_2ε : (sub i).length ≤ 2 * ε := by
              have hi_mem : i ∈ beforeIdx := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hi_eq ▸ (mem_beforeSet σ k0).mpr ⟨k, hk_lt, rfl⟩⟩
              exact le_trans (Finset.single_le_sum (fun j _ => le_of_lt (sub j).length_pos) hi_mem)
                hL_le
            exact hf_low (sub i).length (le_of_lt (sub i).length_pos) hlen_le_2ε
        rw [hbij, ← Finset.mul_sum]
      change (∑ k ∈ befK, _) + (∑ k ∈ aftK, _) = c₂ * L_bef
      rw [hbef_sum, haft_zero, add_zero]
    rw [hsum_rest]
    ring
  -- Now prove both directions of `↔`!
  constructor
  · -- Forward: `xs ∈ Partition` → build ordering with `L_bef = ε`, cost `= f ε + f x₀`
    intro hPart
    rw [Cslib.Complexity.mem_Partition_iff_sublist] at hPart
    obtain ⟨s, hs_sub, hs_sum⟩ := hPart
    -- Lift sublist `s <+ xs` to an index subset `idxS : Finset (Fin xs.length)` with same sum
    have hidx_ex : ∃ idxS : Finset (Fin xs.length), ∑ i ∈ idxS, xs[i.val] = s.sum := by
      have hgen : ∀ (a b : List ℕ), a.Sublist b →
          ∃ S : Finset (Fin b.length), ∑ i ∈ S, b[i.val] = a.sum := by
        intro a b hab
        induction hab with
        | slnil => exact ⟨∅, by simp⟩
        | @cons l₁ l₂ x _ ih =>
          obtain ⟨S, hS⟩ := ih
          refine ⟨S.image Fin.succ, ?_⟩
          rw [← hS]
          refine (Finset.sum_bij (fun j _ => (j.succ : Fin (x :: l₂).length))
            (fun j hj => Finset.mem_image_of_mem _ hj)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun i hi => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
              exact ⟨j, hj, rfl⟩)
            (fun _ _ => rfl)).symm
        | @cons_cons l₁ l₂ x _ ih =>
          obtain ⟨S, hS⟩ := ih
          refine ⟨insert 0 (S.image Fin.succ), ?_⟩
          have h0 : (0 : Fin (x :: l₂).length) ∉ S.image Fin.succ := by simp
          have hins := Finset.sum_insert
            (f := fun i : Fin (x :: l₂).length => (x :: l₂)[i.val]) h0
          rw [hins, List.sum_cons]
          congr 1
          rw [← hS]
          exact (Finset.sum_bij (fun j _ => (j.succ : Fin (x :: l₂).length))
            (fun j hj => Finset.mem_image_of_mem _ hj)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun i hi => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
              exact ⟨j, hj, rfl⟩)
            (fun _ _ => rfl)).symm
      exact hgen s xs hs_sub
    obtain ⟨idxS, hidxS_sum⟩ := hidx_ex
    -- Construct ordering placing `idxS` first, then `I0`, then `univ \ idxS`
    let listBefore := ((List.finRange xs.length).filter (fun i => decide (i ∈ idxS))).map sub
    let listAfter := ((List.finRange xs.length).filter (fun i => decide (i ∉ idxS))).map sub
    let L : List RealInterval := listBefore ++ [I0] ++ listAfter
    have hLb_nd : listBefore.Nodup :=
      ((List.nodup_finRange xs.length).filter _).map (redSubInterval_inj ε hε xs hpos)
    have hLa_nd : listAfter.Nodup :=
      ((List.nodup_finRange xs.length).filter _).map (redSubInterval_inj ε hε xs hpos)
    have hL_nd : L.Nodup := by
      dsimp only [L]
      rw [List.append_assoc, List.nodup_append]
      refine ⟨hLb_nd, List.nodup_cons.mpr ⟨?_, hLa_nd⟩, ?_⟩
      · intro hmem
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
        exact redTop_not_mem_subs ε x₀ hε hx₀ xs hpos i hi
      · intro a ha b hb heq; subst heq
        obtain ⟨i, hi_f, rfl⟩ := List.mem_map.mp ha
        have hiS : i ∈ idxS := of_decide_eq_true (List.mem_filter.mp hi_f).2
        rcases List.mem_cons.mp hb with htop | hafter
        · exact redTop_not_mem_subs ε x₀ hε hx₀ xs hpos i htop
        · obtain ⟨j, hj_f, hj⟩ := List.mem_map.mp hafter
          have hjnot : j ∉ idxS := of_decide_eq_true (List.mem_filter.mp hj_f).2
          exact hjnot (redSubInterval_inj ε hε xs hpos hj ▸ hiS)
    have hL_mem : ∀ I, I ∈ L ↔ I ∈ ℐ := by
      intro I
      simp only [L, listBefore, listAfter, ℐ, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, List.mem_singleton, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, decide_eq_true_eq]
      constructor
      · rintro ((⟨i, _, rfl⟩ | rfl) | ⟨i, _, rfl⟩)
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inl (Or.inr rfl)
        · by_cases hi : i ∈ idxS
          · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨i, hi, rfl⟩
    have hL_toFinset : L.toFinset = ℐ := by ext I; simp [hL_mem]
    have hL_len : L.length = ℐ.card := by rw [← hL_toFinset, List.toFinset_card_of_nodup hL_nd]
    let σ : Ordering ℐ := Equiv.ofBijective
      (fun k : Fin ℐ.card => ⟨L[k.val]'(hL_len.symm ▸ k.isLt), (hL_mem _).mp (List.getElem_mem _)⟩)
      ⟨fun a b hab => by
         have hinj := List.nodup_iff_injective_getElem.mp hL_nd
         have hfin : (⟨a.val, hL_len.symm ▸ a.isLt⟩ : Fin L.length) =
             ⟨b.val, hL_len.symm ▸ b.isLt⟩ := hinj (congrArg Subtype.val hab)
         exact Fin.ext (congrArg (fun x : Fin L.length => x.val) hfin),
       fun x => by
         obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hL_mem x.1).mpr x.2)
         exact ⟨⟨i, hL_len ▸ hi⟩, Subtype.ext hget⟩⟩
    have hk0_pos : (σ.symm ⟨I0, Finset.mem_insert_self _ _⟩).val = listBefore.length := by
      have hidx : listBefore.length < ℐ.card := by
        have : listBefore.length < L.length := by simp [L]
        omega
      have hval : σ ⟨listBefore.length, hidx⟩ = ⟨I0, Finset.mem_insert_self _ _⟩ := by
        apply Subtype.ext
        change L[listBefore.length]'(hL_len.symm ▸ hidx) = I0
        have hsplit : L = listBefore ++ (I0 :: listAfter) := by simp [L, List.append_assoc]
        simp only [hsplit]
        rw [List.getElem_append_right (le_refl _)]
        simp
      have heq : σ.symm ⟨I0, Finset.mem_insert_self _ _⟩ = ⟨listBefore.length, hidx⟩ := by
        rw [← hval, Equiv.symm_apply_apply]
      exact congrArg Fin.val heq
    have hbef_idx_eq : Finset.univ.filter
        (fun i : Fin xs.length => sub i ∈ beforeSet σ (σ.symm ⟨I0, Finset.mem_insert_self _ _⟩)) =
        idxS := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_beforeSet]
      constructor
      · rintro ⟨k, hkk0, hkeq⟩
        have hk_lt : k.val < listBefore.length := by rw [← hk0_pos]; exact Fin.lt_def.mp hkk0
        have hget : (σ k : RealInterval) = listBefore[k.val]'hk_lt := by
          change L[k.val]'(hL_len.symm ▸ k.isLt) = _
          have hsplit : L = listBefore ++ (I0 :: listAfter) := by simp [L, List.append_assoc]
          simp only [hsplit]
          exact List.getElem_append_left hk_lt
        have hmem_lb : sub i ∈ listBefore := by
          rw [← hkeq, hget]; exact List.getElem_mem hk_lt
        simp only [listBefore, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hmem_lb
        obtain ⟨j, hjS, hjeq⟩ := hmem_lb
        exact (redSubInterval_inj ε hε xs hpos hjeq) ▸ hjS
      · intro hiS
        have hmem_lb : sub i ∈ listBefore := List.mem_map.mpr
          ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hiS⟩, rfl⟩
        obtain ⟨p, hp, hgetp⟩ := List.getElem_of_mem hmem_lb
        have hp_c : p < ℐ.card := by
          have : listBefore.length < L.length := by simp [L]
          omega
        refine ⟨⟨p, hp_c⟩, Fin.lt_def.mpr (by rw [hk0_pos]; exact hp), ?_⟩
        change L[p]'(hL_len.symm ▸ hp_c) = sub i
        have hsplit : L = listBefore ++ (I0 :: listAfter) := by simp [L, List.append_assoc]
        simp only [hsplit]
        rw [List.getElem_append_left hp]
        exact hgetp
    obtain ⟨_, _, hcost_σ⟩ := hcost_formula σ
    rw [hbef_idx_eq] at hcost_σ
    have hL_eq_ε : ∑ i ∈ idxS, (sub i).length = ε := by
      have hsumR : ∑ i ∈ idxS, (xs[i.val] : ℝ) = (xs.sum : ℝ) / 2 := by
        have h2 : 2 * ∑ i ∈ idxS, xs[i.val] = xs.sum := by omega
        have h2R : 2 * ((∑ i ∈ idxS, xs[i.val] : ℕ) : ℝ) = (xs.sum : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_sum] at h2R
        linarith
      calc ∑ i ∈ idxS, (sub i).length
          = ∑ i ∈ idxS, (2 * ε * (xs[i.val] : ℝ) / (xs.sum : ℝ)) :=
            Finset.sum_congr rfl fun i _ => redSubInterval_length ε hε xs hpos i
        _ = (∑ i ∈ idxS, 2 * ε * (xs[i.val] : ℝ)) / (xs.sum : ℝ) := (Finset.sum_div _ _ _).symm
        _ = 2 * ε * (∑ i ∈ idxS, (xs[i.val] : ℝ)) / (xs.sum : ℝ) := by rw [← Finset.mul_sum]
        _ = 2 * ε * ((xs.sum : ℝ) / 2) / (xs.sum : ℝ) := by rw [hsumR]
        _ = ε := by field_simp [ne_of_gt hSR_pos]
    rw [hL_eq_ε] at hcost_σ
    refine (intervalOrderingYes_iff f ℐ (f ε + f x₀)).mpr ⟨σ, ?_⟩
    have hx₀_simp : x₀ + ε - ε = x₀ := by ring
    rw [hcost_σ, hx₀_simp, hfε]
  · -- Backward: ordering `σ` of cost `≤ f ε + f x₀` forces `L_bef = ε`, hence `xs ∈ Partition`!
    intro hYes
    obtain ⟨σ, hcost_le⟩ := (intervalOrderingYes_iff f ℐ (f ε + f x₀)).mp hYes
    obtain ⟨hL_nn, hL_le, hcost_σ⟩ := hcost_formula σ
    set beforeIdx := Finset.univ.filter
      (fun i : Fin xs.length => sub i ∈ beforeSet σ (σ.symm ⟨I0, Finset.mem_insert_self _ _⟩))
    set L_bef := ∑ i ∈ beforeIdx, (sub i).length
    have hL_eq_ε : L_bef = ε := by
      rcases lt_trichotomy L_bef ε with hlt | heq | hgt
      · -- `L_bef < ε`, so `x₀ + ε - L_bef ∈ (x₀, x₀ + ε]`
        have hfx := hf_hi (x₀ + ε - L_bef) (by linarith) (by linarith)
        have hgt_W : f ε + f x₀ < c₂ * L_bef + f (x₀ + ε - L_bef) := by
          rw [hfε, hfx, hfx₀_hi]
          nlinarith
        linarith
      · exact heq
      · -- `ε < L_bef`, so `x₀ + ε - L_bef ∈ [x₀ - ε, x₀)`
        have hfx := hf_mid (x₀ + ε - L_bef) (by linarith) (by linarith)
        have hgt_W : f ε + f x₀ < c₂ * L_bef + f (x₀ + ε - L_bef) := by
          rw [hfε, hfx, hfx₀_mid]
          nlinarith
        linarith
    have hsum_nat : 2 * ∑ i ∈ beforeIdx, xs[i.val] = xs.sum := by
      have hL_expr : L_bef = 2 * ε * (∑ i ∈ beforeIdx, (xs[i.val] : ℝ)) / (xs.sum : ℝ) := by
        calc L_bef
            = ∑ i ∈ beforeIdx, (2 * ε * (xs[i.val] : ℝ) / (xs.sum : ℝ)) :=
              Finset.sum_congr rfl fun i _ => redSubInterval_length ε hε xs hpos i
          _ = (∑ i ∈ beforeIdx, 2 * ε * (xs[i.val] : ℝ)) / (xs.sum : ℝ) :=
              (Finset.sum_div _ _ _).symm
          _ = 2 * ε * (∑ i ∈ beforeIdx, (xs[i.val] : ℝ)) / (xs.sum : ℝ) := by
              rw [← Finset.mul_sum]
      rw [hL_eq_ε] at hL_expr
      have hmul : ε * (xs.sum : ℝ) = 2 * ε * (∑ i ∈ beforeIdx, (xs[i.val] : ℝ)) := by
        have := congrArg (· * (xs.sum : ℝ)) hL_expr
        rwa [div_mul_cancel₀ _ (ne_of_gt hSR_pos)] at this
      have h2R : (2 : ℝ) * (∑ i ∈ beforeIdx, (xs[i.val] : ℝ)) = (xs.sum : ℝ) := by nlinarith
      have hcast : ((2 * ∑ i ∈ beforeIdx, xs[i.val] : ℕ) : ℝ) = (xs.sum : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
        exact h2R
      exact_mod_cast hcast
    rw [Cslib.Complexity.mem_Partition_iff_sublist]
    -- Convert `beforeIdx` to a sublist of `xs` with the same sum
    have hsublist_ex : ∀ (b : List ℕ) (S : Finset (Fin b.length)),
        ∃ a : List ℕ, a.Sublist b ∧ a.sum = ∑ i ∈ S, b[i.val] := by
      intro b
      induction b with
      | nil =>
        intro S
        refine ⟨[], List.Sublist.slnil, ?_⟩
        have hS : S = ∅ := by ext i; exact Fin.elim0 i
        simp [hS]
      | cons x t ih =>
        intro S
        let S' : Finset (Fin t.length) := Finset.univ.filter fun j => j.succ ∈ S
        obtain ⟨a, ha_sub, ha_sum⟩ := ih S'
        have hsplit : ∑ i ∈ S, (x :: t)[i.val] =
            (if (0 : Fin (t.length + 1)) ∈ S then x else 0) + ∑ j ∈ S', t[j.val] := by
          have h1 : ∑ i ∈ S, (x :: t)[i.val] =
              ∑ i : Fin (t.length + 1), if i ∈ S then (x :: t)[i.val] else 0 := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter]
            rfl
          rw [h1, Fin.sum_univ_succ]
          congr 1
          rw [← Finset.sum_filter]
          rfl
        by_cases h0 : (0 : Fin (t.length + 1)) ∈ S
        · refine ⟨x :: a, ha_sub.cons_cons x, ?_⟩
          simp only [List.sum_cons, ha_sum, hsplit, h0, ↓reduceIte]
        · refine ⟨a, ha_sub.cons x, ?_⟩
          simp only [ha_sum, hsplit, h0, ↓reduceIte, zero_add]
    obtain ⟨s, hs_sub, hs_sum⟩ := hsublist_ex xs beforeIdx
    exact ⟨s, hs_sub, by omega⟩

/-! ### Polynomial-time Karp reduction and `NPHard` for Theorem 6 -/

private theorem sum_filter_pos (l : List ℕ) :
    (l.filter (fun n => decide (0 < n))).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases a with
    | zero => simp [ih]
    | succ k => simp [ih]

/-- Filtering out zeros preserves membership in `Cslib.Complexity.Partition`. -/
private theorem mem_partition_filter_pos (l : List ℕ) :
    l.filter (fun n => decide (0 < n)) ∈ PartitionProblem ↔ l ∈ PartitionProblem := by
  rw [Cslib.Complexity.mem_Partition_iff_sublist, Cslib.Complexity.mem_Partition_iff_sublist,
    sum_filter_pos l]
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans List.filter_sublist, hsum⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter (fun n => decide (0 < n)), hs.filter _, ?_⟩
    rw [sum_filter_pos s]
    exact hsum

/-- Polynomial-time Karp reduction from `Partition` to `RatIntervalOrderingProblem` for cost
function `f + c` (`c = 0` for Theorem 6 and Corollary 2; `c = 2, -1` for Corollary 3). -/
@[expose] def toRatIntervalOrderingShift (ε x₀ W₀ c : ℚ) (l : List ℕ) :
    RatIntervalOrderingInstance :=
  let lpos := l.filter (fun n => decide (0 < n))
  if lpos.isEmpty then
    ⟨[(0, x₀ + ε), (0, ε), (ε, 2 * ε)], W₀ + 3 * c⟩
  else
    let S : ℚ := (lpos.sum : ℚ)
    let subs : List (ℚ × ℚ) := lpos.zipIdx.map fun p =>
      let pref := (lpos.take p.2).sum
      let next := pref + p.1
      ((2 * ε) * (pref : ℚ) / S, (2 * ε) * (next : ℚ) / S)
    ⟨(0, x₀ + ε) :: subs, W₀ + ((lpos.length : ℚ) + 1) * c⟩

/-- The Karp reduction `toRatIntervalOrderingShift` is polynomial-time computable on a multi-tape
Turing machine. -/
theorem computableInPolyTime_toRatIntervalOrderingShift (ε x₀ W₀ c : ℚ) :
    ComputableInPolyTime (toRatIntervalOrderingShift ε x₀ W₀ c)
      (encList encNat) encRatIntervalOrdering := by
  -- Helper: `l ↦ l.filter (fun n => decide (0 < n))` is polytime
  have hfilter : ComputableInPolyTime (fun l : List ℕ => l.filter (fun n => decide (0 < n)))
      (encList encNat) (encList encNat) :=
    ComputableInPolyTime.filter ComputableInPolyTime.binary_pos
  -- Build polytime map for the non-empty branch: `lpos ↦ ((0, x₀ + ε) :: subs, bound)`
  have hmk_pair : ComputableInPolyTime
      (fun lpos : List ℕ =>
        let S : ℚ := (lpos.sum : ℚ)
        let subs : List (ℚ × ℚ) := lpos.zipIdx.map fun p =>
          let pref := (lpos.take p.2).sum
          let next := pref + p.1
          ((2 * ε) * (pref : ℚ) / S, (2 * ε) * (next : ℚ) / S)
        ((0, x₀ + ε) :: subs, W₀ + ((lpos.length : ℚ) + 1) * c))
      (encList encNat) (encPair (encList (encPair encRat encRat)) encRat) := by
    have hS : ComputableInPolyTime (fun lpos : List ℕ => (lpos.sum : ℚ))
        (encList encNat) encRat :=
      ComputableInPolyTime.rat_natCast.comp' ComputableInPolyTime.binary_sum
    have hstep : ComputableInPolyTime
        (fun q : List ℕ × (ℕ × ℕ) =>
          let lpos := q.1
          let x := q.2.1
          let idx := q.2.2
          let S : ℚ := (lpos.sum : ℚ)
          let pref := (lpos.take idx).sum
          let next := pref + x
          ((2 * ε) * (pref : ℚ) / S, (2 * ε) * (next : ℚ) / S))
        (encPair (encList encNat) (encPair encNat encUnary)) (encPair encRat encRat) := by
      have htake : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.1.take q.2.2)
          (encPair (encList encNat) (encPair encNat encUnary)) (encList encNat) :=
        ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
      have hpref_nat : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => (q.1.take q.2.2).sum)
          (encPair (encList encNat) (encPair encNat encUnary)) encNat :=
        ComputableInPolyTime.binary_sum.comp' htake
      have hnext_nat : ComputableInPolyTime
          (fun q : List ℕ × (ℕ × ℕ) => (q.1.take q.2.2).sum + q.2.1)
          (encPair (encList encNat) (encPair encNat encUnary)) encNat :=
        ComputableInPolyTime.binary_add' hpref_nat (by fun_prop)
      have hpref_q : ComputableInPolyTime
          (fun q : List ℕ × (ℕ × ℕ) => (((q.1.take q.2.2).sum : ℕ) : ℚ))
          (encPair (encList encNat) (encPair encNat encUnary)) encRat :=
        ComputableInPolyTime.rat_natCast.comp' hpref_nat
      have hnext_q : ComputableInPolyTime
          (fun q : List ℕ × (ℕ × ℕ) => ((((q.1.take q.2.2).sum + q.2.1) : ℕ) : ℚ))
          (encPair (encList encNat) (encPair encNat encUnary)) encRat :=
        ComputableInPolyTime.rat_natCast.comp' hnext_nat
      have hSq : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => (q.1.sum : ℚ))
          (encPair (encList encNat) (encPair encNat encUnary)) encRat :=
        hS.comp' (by fun_prop)
      have hc2ε : ComputableInPolyTime (fun _ : List ℕ × (ℕ × ℕ) => (2 * ε : ℚ))
          (encPair (encList encNat) (encPair encNat encUnary)) encRat :=
        ComputableInPolyTime.const _
      have hl : ComputableInPolyTime
          (fun q : List ℕ × (ℕ × ℕ) => (2 * ε) * (((q.1.take q.2.2).sum : ℕ) : ℚ) / (q.1.sum : ℚ))
          (encPair (encList encNat) (encPair encNat encUnary)) encRat :=
        ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hc2ε hpref_q) hSq
      have hr : ComputableInPolyTime
          (fun q : List ℕ × (ℕ × ℕ) =>
            (2 * ε) * ((((q.1.take q.2.2).sum + q.2.1) : ℕ) : ℚ) / (q.1.sum : ℚ))
          (encPair (encList encNat) (encPair encNat encUnary)) encRat :=
        ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hc2ε hnext_q) hSq
      exact ComputableInPolyTime.prod hl hr
    have hsubs : ComputableInPolyTime
        (fun lpos : List ℕ => lpos.zipIdx.map fun p =>
          let pref := (lpos.take p.2).sum
          let next := pref + p.1
          ((2 * ε) * (pref : ℚ) / (lpos.sum : ℚ), (2 * ε) * (next : ℚ) / (lpos.sum : ℚ)))
        (encList encNat) (encList (encPair encRat encRat)) :=
      ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
        (ComputableInPolyTime.zipIdx encNat)
    have hcons : ComputableInPolyTime
        (fun lpos : List ℕ =>
          (0, x₀ + ε) :: lpos.zipIdx.map fun p =>
            let pref := (lpos.take p.2).sum
            let next := pref + p.1
            ((2 * ε) * (pref : ℚ) / (lpos.sum : ℚ), (2 * ε) * (next : ℚ) / (lpos.sum : ℚ)))
        (encList encNat) (encList (encPair encRat encRat)) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.const (0, x₀ + ε)) hsubs
    have hlen_bin : ComputableInPolyTime (fun lpos : List ℕ => lpos.length)
        (encList encNat) encNat :=
      ComputableInPolyTime.length_list_binary encNat
    have hlen_q : ComputableInPolyTime (fun lpos : List ℕ => (lpos.length : ℚ))
        (encList encNat) encRat :=
      ComputableInPolyTime.rat_natCast.comp' hlen_bin
    have hbound : ComputableInPolyTime
        (fun lpos : List ℕ => W₀ + ((lpos.length : ℚ) + 1) * c)
        (encList encNat) encRat :=
      ComputableInPolyTime.rat_add' (ComputableInPolyTime.const W₀)
        (ComputableInPolyTime.rat_mul'
          (ComputableInPolyTime.rat_add' hlen_q (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const c))
    exact ComputableInPolyTime.prod hcons hbound
  have hbranch : ComputableInPolyTime
      (fun lpos : List ℕ =>
        if lpos.isEmpty then
          ([(0, x₀ + ε), (0, ε), (ε, 2 * ε)], W₀ + 3 * c)
        else
          let S : ℚ := (lpos.sum : ℚ)
          let subs : List (ℚ × ℚ) := lpos.zipIdx.map fun p =>
            let pref := (lpos.take p.2).sum
            let next := pref + p.1
            ((2 * ε) * (pref : ℚ) / S, (2 * ε) * (next : ℚ) / S)
          ((0, x₀ + ε) :: subs, W₀ + ((lpos.length : ℚ) + 1) * c))
      (encList encNat) (encPair (encList (encPair encRat encRat)) encRat) :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.listIsEmpty' encNat)
      (ComputableInPolyTime.const _) hmk_pair
  have hwrap : ComputableInPolyTime
      (fun p : List (ℚ × ℚ) × ℚ => RatIntervalOrderingInstance.mk p.1 p.2)
      (encPair (encList (encPair encRat encRat)) encRat) encRatIntervalOrdering :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  have hcomp := hwrap.comp' (hbranch.comp' hfilter)
  exact ComputableInPolyTime.of_enc_eq hcomp fun l => by
    unfold toRatIntervalOrderingShift
    dsimp only
    split_ifs <;> rfl

/-- Shifting a cost function by a constant `c` shifts every ordering's cost by `|ℐ| · c`. -/
theorem seqCost_add_const (f : ℝ → ℝ) (c : ℝ) {ℐ : Finset RealInterval} (σ : Ordering ℐ) :
    seqCost (fun x => f x + c) σ = seqCost f σ + (ℐ.card : ℝ) * c := by
  rw [seqCost_eq, seqCost_eq, Finset.sum_add_distrib]
  simp

/-- Shifting a cost function by a constant `c` shifts `IntervalOrderingYes` by `|ℐ| · c`. -/
theorem intervalOrderingYes_add_const (f : ℝ → ℝ) (c : ℝ) (ℐ : Finset RealInterval) (W : ℝ) :
    IntervalOrderingYes (fun x => f x + c) ℐ (W + (ℐ.card : ℝ) * c) ↔
      IntervalOrderingYes f ℐ W := by
  rw [intervalOrderingYes_iff, intervalOrderingYes_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [seqCost_add_const] at hσ
    exact ⟨σ, by linarith⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [seqCost_add_const]
    linarith

/-- General NP-hardness theorem for `f + c` (`c : ℚ`, including `c = 0` for Theorem 6 and
Corollary 2, and `c = 2, -1` for Corollary 3). -/
theorem general_reduction_shift_npHard {f : ℝ → ℝ} {ε x₀ W₀ c : ℚ} {c₁ c₂ c₃ h h' : ℝ}
    (hε : (0 : ℚ) < ε) (hx₀ : 2 * ε < x₀) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hf_low : ∀ x, 0 ≤ x → x ≤ 2 * (ε : ℝ) → f x = c₂ * x)
    (hf_mid : ∀ x, (x₀ : ℝ) - (ε : ℝ) ≤ x → x ≤ (x₀ : ℝ) → f x = c₁ * x + h)
    (hf_hi : ∀ x, (x₀ : ℝ) ≤ x → x ≤ (x₀ : ℝ) + (ε : ℝ) → f x = c₃ * x + h')
    (hW₀ : (W₀ : ℝ) = f (ε : ℝ) + f (x₀ : ℝ)) :
    NPHard encRatIntervalOrdering (RatIntervalOrderingProblem (fun x => f x + (c : ℝ))) := by
  classical
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hx₀R : 2 * (ε : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀
  have hf0 : f 0 = 0 := by simpa using hf_low 0 (le_refl _) (by linarith)
  have hfε : f (ε : ℝ) = c₂ * (ε : ℝ) := hf_low (ε : ℝ) (le_of_lt hεR) (by linarith)
  refine partitionProblem_npHard.trans
    ⟨toRatIntervalOrderingShift ε x₀ W₀ c,
     computableInPolyTime_toRatIntervalOrderingShift ε x₀ W₀ c, fun l => ?_⟩
  rw [← mem_partition_filter_pos l]
  set lpos := l.filter (fun n => decide (0 < n))
  have hlpos_pos : ∀ x ∈ lpos, 0 < x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hshift : toRatIntervalOrderingShift ε x₀ W₀ c l =
      if lpos.isEmpty then ⟨[(0, x₀ + ε), (0, ε), (ε, 2 * ε)], W₀ + 3 * c⟩
      else
        let S : ℚ := (lpos.sum : ℚ)
        let subs : List (ℚ × ℚ) := lpos.zipIdx.map fun p =>
          let pref := (lpos.take p.2).sum
          let next := pref + p.1
          ((2 * ε) * (pref : ℚ) / S, (2 * ε) * (next : ℚ) / S)
        ⟨(0, x₀ + ε) :: subs, W₀ + ((lpos.length : ℚ) + 1) * c⟩ := rfl
  change lpos ∈ PartitionProblem ↔
    (toRatIntervalOrderingShift ε x₀ W₀ c l).isValid ∧
      IntervalOrderingYes (fun x => f x + (c : ℝ))
        (toRatIntervalOrderingShift ε x₀ W₀ c l).toFinset
        (toRatIntervalOrderingShift ε x₀ W₀ c l).bound
  rw [hshift]
  by_cases hemp : lpos.isEmpty
  · have hnil : lpos = [] := List.isEmpty_iff.mp hemp
    have hpart_yes : lpos ∈ PartitionProblem := by
      rw [hnil, PartitionProblem, Cslib.Complexity.mem_Partition_iff_sublist]
      exact ⟨[], List.Sublist.slnil, by simp⟩
    simp only [hemp, ↓reduceIte]
    set inst : RatIntervalOrderingInstance := ⟨[(0, x₀ + ε), (0, ε), (ε, 2 * ε)], W₀ + 3 * c⟩
    have hval : inst.isValid := by
      intro p hp
      simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> linarith
    refine ⟨fun _ => ⟨hval, ?_⟩, fun _ => hpart_yes⟩
    -- Build the 3-element `RealInterval` set `{I0, J1, J2}` and witness the ordering `(J1, I0, J2)`
    let I0 : RealInterval := ⟨0, (x₀ : ℝ) + (ε : ℝ), by linarith⟩
    let J1 : RealInterval := ⟨0, (ε : ℝ), hεR⟩
    let J2 : RealInterval := ⟨(ε : ℝ), 2 * (ε : ℝ), by linarith⟩
    have hfin_eq : inst.toFinset = ({I0, J1, J2} : Finset RealInterval) := by
      ext I
      simp only [RatIntervalOrderingInstance.toFinset, inst, List.mem_toFinset, List.mem_filterMap,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      have h1 : (0 : ℚ) < x₀ + ε := by linarith
      have h2 : (0 : ℚ) < ε := hε
      have h3 : ε < 2 * ε := by linarith
      constructor
      · rintro ⟨p, rfl | rfl | rfl, hp⟩
        · simp only [h1, ↓reduceDIte, Option.some.injEq] at hp
          exact Or.inl (hp.symm.trans (by ext <;> simp [I0]))
        · simp only [h2, ↓reduceDIte, Option.some.injEq] at hp
          exact Or.inr (Or.inl (hp.symm.trans (by ext <;> simp [J1])))
        · simp only [h3, ↓reduceDIte, Option.some.injEq] at hp
          exact Or.inr (Or.inr (hp.symm.trans (by ext <;> simp [J2])))
      · rintro (rfl | rfl | rfl)
        · refine ⟨(0, x₀ + ε), Or.inl rfl, ?_⟩
          simp only [h1, ↓reduceDIte, Option.some.injEq]; ext <;> simp [I0]
        · refine ⟨(0, ε), Or.inr (Or.inl rfl), ?_⟩
          simp only [h2, ↓reduceDIte, Option.some.injEq]; ext <;> simp [J1]
        · refine ⟨(ε, 2 * ε), Or.inr (Or.inr rfl), ?_⟩
          simp only [h3, ↓reduceDIte, Option.some.injEq]; ext <;> simp [J2]
    have hne1 : I0 ≠ J1 := fun h => by
      have := congrArg RealInterval.endPt h; dsimp only [I0, J1] at this; linarith
    have hne2 : I0 ≠ J2 := fun h => by
      have := congrArg RealInterval.startPt h; dsimp only [I0, J2] at this; linarith
    have hne3 : J1 ≠ J2 := fun h => by
      have := congrArg RealInterval.startPt h; dsimp only [J1, J2] at this; linarith
    have hcard3 : ({I0, J1, J2} : Finset RealInterval).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    have hbound_eq : ((W₀ + 3 * c : ℚ) : ℝ) =
        (W₀ : ℝ) + (({I0, J1, J2} : Finset RealInterval).card : ℝ) * (c : ℝ) := by
      rw [hcard3]; push_cast; ring
    rw [hfin_eq, show (inst.bound : ℝ) = ((W₀ + 3 * c : ℚ) : ℝ) from rfl, hbound_eq,
      intervalOrderingYes_add_const, hW₀, intervalOrderingYes_iff]
    -- Ordering `σ` = `(J1, I0, J2)`
    let L3 : List RealInterval := [J1, I0, J2]
    have hL3_nd : L3.Nodup := by simp [L3, hne1.symm, hne2, hne3]
    have hL3_mem : ∀ I, I ∈ L3 ↔ I ∈ ({I0, J1, J2} : Finset RealInterval) := by
      intro I; simp only [L3, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    have hL3_len : L3.length = 3 := rfl
    let σ : Ordering ({I0, J1, J2} : Finset RealInterval) := Equiv.ofBijective
      (fun k : Fin ({I0, J1, J2} : Finset RealInterval).card =>
        ⟨L3[k.val]'(by have := k.isLt; omega), (hL3_mem _).mp (List.getElem_mem _)⟩)
      ⟨fun a b hab => by
         have hinj := List.nodup_iff_injective_getElem.mp hL3_nd
         have ha : a.val < L3.length := by have := a.isLt; omega
         have hb : b.val < L3.length := by have := b.isLt; omega
         have hfin : (⟨a.val, ha⟩ : Fin L3.length) = ⟨b.val, hb⟩ :=
           hinj (congrArg Subtype.val hab)
         exact Fin.ext (congrArg (fun x : Fin L3.length => x.val) hfin),
       fun x => by
         obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hL3_mem x.1).mpr x.2)
         have hi3 : i < ({I0, J1, J2} : Finset RealInterval).card := by omega
         exact ⟨⟨i, hi3⟩, Subtype.ext hget⟩⟩
    refine ⟨σ, ?_⟩
    rw [seqCost_eq]
    have hsum3 : ∑ k : Fin ({I0, J1, J2} : Finset RealInterval).card,
        f (intervalSetLength (exposedPart σ k)) =
        f (intervalSetLength (exposedPart σ ⟨0, by omega⟩)) +
        f (intervalSetLength (exposedPart σ ⟨1, by omega⟩)) +
        f (intervalSetLength (exposedPart σ ⟨2, by omega⟩)) := by
      have hbij : ∑ k : Fin ({I0, J1, J2} : Finset RealInterval).card,
          f (intervalSetLength (exposedPart σ k)) =
          ∑ i : Fin 3, f (intervalSetLength (exposedPart σ ⟨i.val, by omega⟩)) :=
        Finset.sum_bij (fun k _ => (⟨k.val, by have := k.isLt; omega⟩ : Fin 3))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin 3 => x.val) h))
          (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun k _ => by congr 2)
      rw [hbij, Fin.sum_univ_three]
      rfl
    rw [hsum3]
    have he0 : exposedPart σ ⟨0, by omega⟩ = J1.toSet := by
      rw [exposedPart_eq]
      have hbef0 : beforeSet σ ⟨0, by omega⟩ = ∅ := by
        ext I; rw [mem_beforeSet]; simp only [Finset.notMem_empty, iff_false, not_exists]
        rintro j ⟨hlt, _⟩; have := Fin.lt_def.mp hlt; simp only at this; omega
      rw [hbef0, coveredArea_empty, Set.sdiff_empty]; rfl
    have he1 : exposedPart σ ⟨1, by omega⟩ =
        (⟨(ε : ℝ), (x₀ : ℝ) + (ε : ℝ), by linarith⟩ : RealInterval).toSet := by
      rw [exposedPart_eq]
      have hbef1 : beforeSet σ ⟨1, by omega⟩ = {J1} := by
        ext I; rw [mem_beforeSet, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hlt, rfl⟩
          have hj0 : j.val = 0 := by have := Fin.lt_def.mp hlt; simp only at this; omega
          have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this]; rfl
        · rintro rfl
          exact ⟨⟨0, by omega⟩, Fin.lt_def.mpr (by simp), rfl⟩
      rw [hbef1, coveredArea_singleton]
      ext x
      change (0 ≤ x ∧ x < (x₀ : ℝ) + (ε : ℝ)) ∧ ¬(0 ≤ x ∧ x < (ε : ℝ)) ↔
        (ε : ℝ) ≤ x ∧ x < (x₀ : ℝ) + (ε : ℝ)
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        exact ⟨by by_contra hlt; push Not at hlt; exact hnot ⟨h1, hlt⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨le_trans (le_of_lt hεR) h1, h2⟩, fun h => not_lt.mpr h1 h.2⟩
    have he2 : exposedPart σ ⟨2, by omega⟩ = ∅ := by
      rw [exposedPart_eq, Set.sdiff_eq_empty]
      intro x hx
      have hI0_bef : I0 ∈ beforeSet σ ⟨2, by omega⟩ :=
        (mem_beforeSet σ ⟨2, by omega⟩).mpr ⟨⟨1, by omega⟩, Fin.lt_def.mpr (by simp), rfl⟩
      change (ε : ℝ) ≤ x ∧ x < 2 * (ε : ℝ) at hx
      exact mem_coveredArea.mpr ⟨I0, hI0_bef, ⟨le_trans (le_of_lt hεR) hx.1, by linarith⟩⟩
    rw [he0, he1, he2, intervalSetLength_singleton, intervalSetLength_singleton,
      intervalSetLength_empty, hf0]
    have hlenJ1 : J1.length = (ε : ℝ) := by rw [RealInterval.length_eq]; dsimp only [J1]; ring
    have hlenMid :
        (⟨(ε : ℝ), (x₀ : ℝ) + (ε : ℝ), by linarith⟩ : RealInterval).length = (x₀ : ℝ) := by
      rw [RealInterval.length_eq]; ring
    rw [hlenJ1, hlenMid]
    linarith
  · -- Non-empty `lpos`!
    have hne : lpos ≠ [] := by
      intro h; rw [h] at hemp; simp at hemp
    have hemp_f : lpos.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
    have hS_pos : 0 < lpos.sum := by
      obtain ⟨a, t, hlpos_eq⟩ := List.exists_cons_of_ne_nil hne
      have ha : 0 < a := hlpos_pos a (hlpos_eq ▸ List.mem_cons_self)
      rw [hlpos_eq, List.sum_cons]; omega
    have hSQ_pos : (0 : ℚ) < (lpos.sum : ℚ) := by exact_mod_cast hS_pos
    set inst : RatIntervalOrderingInstance :=
      ⟨(0, x₀ + ε) :: lpos.zipIdx.map fun p =>
          let pref := (lpos.take p.2).sum
          let next := pref + p.1
          ((2 * ε) * (pref : ℚ) / (lpos.sum : ℚ), (2 * ε) * (next : ℚ) / (lpos.sum : ℚ)),
        W₀ + ((lpos.length : ℚ) + 1) * c⟩
    have hval : inst.isValid := by
      intro p hp
      simp only [inst, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨⟨x, idx⟩, hmem, rfl⟩
      · linarith
      · have hx_mem : x ∈ lpos := by
          have hz := List.mem_zipIdx hmem
          have hidx : idx < lpos.length := by omega
          have hget : lpos[idx]'hidx = x := by simpa using hz.2.2.symm
          exact hget ▸ List.getElem_mem hidx
        have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hlpos_pos x hx_mem
        rw [Nat.cast_add, div_lt_div_iff_of_pos_right hSQ_pos]
        nlinarith
    have hfin_eq : inst.toFinset =
        insert (redTopInterval (ε : ℝ) (x₀ : ℝ) hεR hx₀R)
          (Finset.univ.image (redSubInterval (ε : ℝ) hεR lpos hlpos_pos)) := by
      ext I
      simp only [RatIntervalOrderingInstance.toFinset, List.mem_toFinset, List.mem_filterMap,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, hp, hsome⟩
        have hpv : p.1 < p.2 := hval p hp
        simp only [hpv, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        simp only [inst, List.mem_cons, List.mem_map] at hp
        rcases hp with h0 | ⟨⟨x, idx⟩, hmem, heq⟩
        · left
          ext
          · simp [h0, redTopInterval]
          · simp [h0, redTopInterval]
        · right
          have hz := List.mem_zipIdx hmem
          have hidx : idx < lpos.length := by omega
          have hget : lpos[idx]'hidx = x := by simpa using hz.2.2.symm
          refine ⟨⟨idx, hidx⟩, ?_⟩
          ext
          · dsimp only [redSubInterval]
            rw [← heq]
            simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
          · dsimp only [redSubInterval]
            rw [← heq, hget]
            simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      · rintro (rfl | ⟨k, rfl⟩)
        · refine ⟨(0, x₀ + ε), by simp [inst], ?_⟩
          have h0 : (0 : ℚ) < x₀ + ε := by linarith
          simp only [h0, ↓reduceDIte, Option.some.injEq]
          ext <;> simp [redTopInterval]
        · let p : ℚ × ℚ :=
            ((2 * ε) * ((lpos.take k.val).sum : ℚ) / (lpos.sum : ℚ),
             (2 * ε) * (((lpos.take k.val).sum + lpos[k.val] : ℕ) : ℚ) / (lpos.sum : ℚ))
          have hp_mem : p ∈ inst.intervals := by
            simp only [inst, List.mem_cons, List.mem_map]
            right
            refine ⟨(lpos[k.val], k.val), ?_, rfl⟩
            have hlt : k.val < lpos.zipIdx.length := by simp [k.isLt]
            have hget : lpos.zipIdx[k.val]'hlt = (lpos[k.val], k.val) := by
              simp [List.getElem_zipIdx]
            exact hget ▸ List.getElem_mem hlt
          have hpv : p.1 < p.2 := hval p hp_mem
          refine ⟨p, hp_mem, ?_⟩
          simp only [hpv, ↓reduceDIte, Option.some.injEq]
          ext
          · dsimp only [p, redSubInterval]
            simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
          · dsimp only [p, redSubInterval]
            simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    have hcard_fin : inst.toFinset.card = lpos.length + 1 := by
      rw [hfin_eq, Finset.card_insert_of_notMem (by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            exact redTop_not_mem_subs (ε : ℝ) (x₀ : ℝ) hεR hx₀R lpos hlpos_pos),
        Finset.card_image_of_injective _ (redSubInterval_inj (ε : ℝ) hεR lpos hlpos_pos),
        Finset.card_univ, Fintype.card_fin]
    have hbound_eq : (inst.bound : ℝ) = (W₀ : ℝ) + (inst.toFinset.card : ℝ) * (c : ℝ) := by
      dsimp only [inst]
      rw [hcard_fin]
      push_cast
      ring
    refine ⟨fun hP => ⟨hval, ?_⟩, fun ⟨_, hYes⟩ => ?_⟩
    · change IntervalOrderingYes (fun x => f x + (c : ℝ)) inst.toFinset inst.bound
      rw [hbound_eq, intervalOrderingYes_add_const, hfin_eq, hW₀]
      exact (general_reduction_real_iff hεR hx₀R hc12 hc23 hf_low hf_mid hf_hi hne hlpos_pos).mp hP
    · change IntervalOrderingYes (fun x => f x + (c : ℝ)) inst.toFinset inst.bound at hYes
      rw [hbound_eq, intervalOrderingYes_add_const, hfin_eq, hW₀] at hYes
      exact (general_reduction_real_iff hεR hx₀R hc12 hc23 hf_low hf_mid hf_hi hne hlpos_pos).mpr
        hYes

/-- **Theorem 6 (`thm:general-reduction`)**: `f`-Interval Ordering is NP-hard whenever `f` has
three linear pieces with slopes `c₁ < c₂ < c₃` on `[0, 2ε]`, `[x₀ - ε, x₀]`, and `[x₀, x₀ + ε]`
(with rational `ε > 0`, `x₀ > 2ε`, and rational threshold `W₀ = f ε + f x₀`). -/
theorem general_reduction_npHard {f : ℝ → ℝ} {ε x₀ W₀ : ℚ} {c₁ c₂ c₃ h h' : ℝ}
    (hε : (0 : ℚ) < ε) (hx₀ : 2 * ε < x₀) (hc12 : c₁ < c₂) (hc23 : c₂ < c₃)
    (hf_low : ∀ x, 0 ≤ x → x ≤ 2 * (ε : ℝ) → f x = c₂ * x)
    (hf_mid : ∀ x, (x₀ : ℝ) - (ε : ℝ) ≤ x → x ≤ (x₀ : ℝ) → f x = c₁ * x + h)
    (hf_hi : ∀ x, (x₀ : ℝ) ≤ x → x ≤ (x₀ : ℝ) + (ε : ℝ) → f x = c₃ * x + h')
    (hW₀ : (W₀ : ℝ) = f (ε : ℝ) + f (x₀ : ℝ)) :
    NPHard encRatIntervalOrdering (RatIntervalOrderingProblem f) := by
  have hshift := general_reduction_shift_npHard (c := 0) hε hx₀ hc12 hc23
    hf_low hf_mid hf_hi hW₀
  simpa using hshift

/-! ### Corollary 2 (`cor:general-reduction`): Continuous strictly monotone 3-piece costs -/

/-- Continuous strictly increasing 3-piece piecewise linear cost function witnessing Corollary 2. -/
noncomputable def hardIncCost (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 * x else if x ≤ 2 then x + 1 else 3 * x - 3

/-- Continuous strictly decreasing 3-piece piecewise linear cost function witnessing Corollary 2. -/
noncomputable def hardDecCost (x : ℝ) : ℝ :=
  if x ≤ 1 then -2 * x else if x ≤ 2 then -3 * x + 1 else -x - 3

/-- **Corollary 2 (`cor:general-reduction`, strictly increasing)**: `hardIncCost` is continuous,
strictly increasing, and `hardIncCost`-Interval Ordering is NP-hard. -/
theorem hardIncCost_continuous_strictMono_npHard :
    Continuous hardIncCost ∧ StrictMono hardIncCost ∧
      NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardIncCost) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Express as `max` / `min` of continuous functions on `ℝ`:
    -- Wait: `hardIncCost x = if x ≤ 1 then 2x else if x ≤ 2 then x + 1 else 3x - 3`
    have hcont : Continuous
        (fun x : ℝ => if x ≤ 1 then 2 * x else if x ≤ 2 then x + 1 else 3 * x - 3) := by
      refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) (by fun_prop) (fun x hx => by
        have h1 : x ≤ 2 := by linarith
        simp only [h1, ↓reduceIte]; linarith)
      exact Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (fun x hx => by linarith)
    exact hcont
  · intro a b hab
    unfold hardIncCost
    split_ifs <;> linarith
  · refine general_reduction_npHard (ε := 1 / 2) (x₀ := 2) (W₀ := 4)
      (c₁ := 1) (c₂ := 2) (c₃ := 3) (h := 1) (h' := -3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro x _ hx; unfold hardIncCost; have h1 : x ≤ 1 := by norm_num at hx; linarith
      simp [h1]
    · intro x hx1 hx2; unfold hardIncCost
      have h1 : ¬ x ≤ 1 := by norm_num at hx1; linarith
      have h2 : x ≤ 2 := by norm_num at hx2; linarith
      simp [h1, h2]
    · intro x hx1 _; unfold hardIncCost
      have h1 : ¬ x ≤ 1 := by norm_num at hx1; linarith
      by_cases h2 : x ≤ 2
      · have heq : x = 2 := by norm_num at hx1; linarith
        simp [heq]; norm_num
      · simp [h1, h2]; ring
    · unfold hardIncCost; norm_num

/-- **Corollary 2 (`cor:general-reduction`, strictly decreasing)**: `hardDecCost` is continuous,
strictly decreasing, and `hardDecCost`-Interval Ordering is NP-hard. -/
theorem hardDecCost_continuous_strictAnti_npHard :
    Continuous hardDecCost ∧ StrictAnti hardDecCost ∧
      NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardDecCost) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous
        (fun x : ℝ => if x ≤ 1 then -2 * x else if x ≤ 2 then -3 * x + 1 else -x - 3) := by
      refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) (by fun_prop) (fun x hx => by
        have h1 : x ≤ 2 := by linarith
        simp only [h1, ↓reduceIte]; linarith)
      exact Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (fun x hx => by linarith)
    exact hcont
  · intro a b hab
    unfold hardDecCost
    split_ifs <;> linarith
  · refine general_reduction_npHard (ε := 1 / 2) (x₀ := 2) (W₀ := -6)
      (c₁ := -3) (c₂ := -2) (c₃ := -1) (h := 1) (h' := -3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro x _ hx; unfold hardDecCost; have h1 : x ≤ 1 := by norm_num at hx; linarith
      simp [h1]
    · intro x hx1 hx2; unfold hardDecCost
      have h1 : ¬ x ≤ 1 := by norm_num at hx1; linarith
      have h2 : x ≤ 2 := by norm_num at hx2; linarith
      simp [h1, h2]
    · intro x hx1 _; unfold hardDecCost
      have h1 : ¬ x ≤ 1 := by norm_num at hx1; linarith
      by_cases h2 : x ≤ 2
      · have heq : x = 2 := by norm_num at hx1; linarith
        simp [heq]; norm_num
      · simp [h1, h2]; ring
    · unfold hardDecCost; norm_num

/-! ### Corollary 3 (`cor:sub-superadditive-hardness`): Subadditive and superadditive costs -/

/-- Base cost function `f(x) = min(0, |x - 2| - 1)` from Section 5.2. -/
noncomputable def hardBaseCost (x : ℝ) : ℝ :=
  min 0 (|x - 2| - 1)

/-- Subadditive cost function `f + 2` from Corollary 3 (`cor:sub-superadditive-hardness`). -/
noncomputable def hardSubaddCost (x : ℝ) : ℝ :=
  hardBaseCost x + 2

/-- Superadditive cost function `f - 1` from Corollary 3 (`cor:sub-superadditive-hardness`). -/
noncomputable def hardSuperaddCost (x : ℝ) : ℝ :=
  hardBaseCost x - 1

private theorem hardBaseCost_bounds (x : ℝ) : -1 ≤ hardBaseCost x ∧ hardBaseCost x ≤ 0 := by
  unfold hardBaseCost
  exact ⟨le_min (by norm_num) (by linarith [abs_nonneg (x - 2)]), min_le_left _ _⟩

private theorem hardBaseCost_hypotheses :
    (∀ x, 0 ≤ x → x ≤ 2 * ((1 / 2 : ℚ) : ℝ) → hardBaseCost x = 0 * x) ∧
    (∀ x, ((2 : ℚ) : ℝ) - ((1 / 2 : ℚ) : ℝ) ≤ x → x ≤ ((2 : ℚ) : ℝ) →
      hardBaseCost x = (-1) * x + 1) ∧
    (∀ x, ((2 : ℚ) : ℝ) ≤ x → x ≤ ((2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) →
      hardBaseCost x = 1 * x + (-3)) ∧
    ((-1 : ℚ) : ℝ) = hardBaseCost ((1 / 2 : ℚ) : ℝ) + hardBaseCost ((2 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ hx
    unfold hardBaseCost
    have hx1 : x ≤ 1 := by norm_num at hx; linarith
    rw [abs_of_nonpos (by linarith : x - 2 ≤ 0)]
    rw [min_eq_left (by linarith)]; ring
  · intro x hx1 hx2
    unfold hardBaseCost
    norm_num at hx1 hx2
    rw [abs_of_nonpos (by linarith : x - 2 ≤ 0)]
    rw [min_eq_right (by linarith)]; ring
  · intro x hx1 hx2
    unfold hardBaseCost
    norm_num at hx1 hx2
    rw [abs_of_nonneg (by linarith : 0 ≤ x - 2)]
    rw [min_eq_right (by linarith)]; ring
  · unfold hardBaseCost; norm_num

/-- **Corollary 3 (`cor:sub-superadditive-hardness`, subadditive)**: `hardSubaddCost` is
subadditive on `[0, ∞)` and `hardSubaddCost`-Interval Ordering is NP-hard. -/
theorem hardSubaddCost_subadditive_npHard :
    SubadditiveOnNonneg hardSubaddCost ∧
      NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardSubaddCost) := by
  refine ⟨?_, ?_⟩
  · refine (subadditiveOnNonneg_iff hardSubaddCost).mpr fun x y _ _ => ?_
    unfold hardSubaddCost
    have hx := hardBaseCost_bounds x
    have hy := hardBaseCost_bounds y
    have hxy := hardBaseCost_bounds (x + y)
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hardBaseCost_hypotheses
    have hnp := general_reduction_shift_npHard (f := hardBaseCost) (ε := 1 / 2) (x₀ := 2)
      (W₀ := -1) (c := 2) (c₁ := -1) (c₂ := 0) (c₃ := 1) (h := 1) (h' := -3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4
    have hfun : (fun x => hardBaseCost x + ((2 : ℚ) : ℝ)) = hardSubaddCost := by
      ext x; unfold hardSubaddCost; norm_num
    rwa [hfun] at hnp

/-- **Corollary 3 (`cor:sub-superadditive-hardness`, superadditive)**: `hardSuperaddCost` is
superadditive on `[0, ∞)` and `hardSuperaddCost`-Interval Ordering is NP-hard. -/
theorem hardSuperaddCost_superadditive_npHard :
    SuperadditiveOnNonneg hardSuperaddCost ∧
      NPHard encRatIntervalOrdering (RatIntervalOrderingProblem hardSuperaddCost) := by
  refine ⟨?_, ?_⟩
  · refine (superadditiveOnNonneg_iff hardSuperaddCost).mpr fun x y _ _ => ?_
    unfold hardSuperaddCost
    have hx := hardBaseCost_bounds x
    have hy := hardBaseCost_bounds y
    have hxy := hardBaseCost_bounds (x + y)
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hardBaseCost_hypotheses
    have hnp := general_reduction_shift_npHard (f := hardBaseCost) (ε := 1 / 2) (x₀ := 2)
      (W₀ := -1) (c := -1) (c₁ := -1) (c₂ := 0) (c₃ := 1) (h := 1) (h' := -3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4
    have hfun : (fun x => hardBaseCost x + ((-1 : ℚ) : ℝ)) = hardSuperaddCost := by
      ext x; unfold hardSuperaddCost; norm_num; ring
    rwa [hfun] at hnp

end Papers.arxiv_2604_24237
