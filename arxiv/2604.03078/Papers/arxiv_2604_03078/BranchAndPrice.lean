module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vítor Gomes Chagas, Alberto Locatelli,
   Flávio Keidi Miyazawa, Manuel Iori, "The Quadratic Bin Packing Problem: Exact Formulations
   and Algorithm", arXiv:2604.03078 (v1), https://arxiv.org/abs/2604.03078v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2604_03078.AssignmentFormulations
public import Papers.arxiv_2604_03078.RepresentativeSetPartitioning

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ryan–Foster Branch-and-Price Subproblems, Gap Bounds, and Unified Formulation Equivalence

Formalization under standard Lean axioms of the Ryan–Foster branching rules for the
Branch-and-Price ($\mathrm{B\&P}$) algorithm solving the Set-Partitioning Formulation
($\mathrm{F_{SP}}$) of the Quadratic Bin Packing Problem ($\mathrm{QBPP}$), including the
pair-co-occurrence integrality theorem, integer node termination, the $0$-branch conflict-graph
column-filtering and Big-$M$ penalty subproblem, the $1$-branch item-merging reduction with its
exact $+d_{ij}$ objective shift, optimality percentage gap bounds across $\sigma = +$ and
$\sigma = -$, unified equivalence of all eleven linear and set-partitioning formulations with
$\mathrm{F_{QP}}$, and a non-degenerate four-item mixed-sign benchmark on `Fin 4`.

## Main declarations

- **Ryan–Foster pair co-occurrence and integer termination**: `pairCooccurrence`,
  `exists_fractional_pair_of_not_binary`, `ryan_foster_binary_iff`, `extendColumns`,
  `isFSPFeasible_extendColumns`, `isFSPOptimal_extendColumns_of_le_fspOptVal`,
  `isFSPOptimal_extendColumns_nonemptyPatterns`.
- **$0$-branch conflict-graph subproblem**: `IsConflictFreePattern`, `conflictFreePatterns`,
  `zeroBranchCols`, `addConflictEdge`, `conflictFreePatterns_addConflictEdge`,
  `patternCost_add_conflictDissim_eq`, `patternCost_add_conflictDissim_le_iff`.
- **$1$-branch item-merging reduction and $+d_{ij}$ shift**: `MergedItem`, `mergedWeight`,
  `mergedDissim`, `mergePattern`, `unmergePattern`, `mergePatternEquiv`,
  `sum_mergedWeight_mergePattern`, `mergePattern_mem_feasiblePatterns_iff`,
  `patternCost_mergePattern`, `oneBranchPatterns`, `mergePatternFlow`, `unmergePatternFlow`,
  `sum_oneBranchPatterns_patternCost_eq`, `isFSPFeasible_mergePatternFlow`,
  `isFSPFeasible_unmergePatternFlow`, `fspObj_unmergePatternFlow`,
  `ryan_foster_branching_dichotomy`, `fspFeasibleObjSet_eq_zeroBranch_union_merged`.
- **Optimality gap, unified 11-model equivalence, and `Fin 4` benchmark**: `percentGap`,
  `percentGap_mem_Icc_of_nonneg_lb`, `gt_hundred_percentGap_iff_neg_lb`,
  `percentGap_sigma_plus_mem_Icc`, `exists_sigma_minus_percentGap_gt_hundred`,
  `qbpp_all_formulations_optVal_eq`, `fin4_standing_hypotheses`, `fin4_all_optVal_eq_five`,
  `fin4FracLam_fractional_pair`.

## Source correspondence

Corresponds to `arXiv:2604.03078v1`: Section 3 (`\label{sec:branch-and-price}`, lines 381–389),
Section 3.2 (`\label{sec:branching_rules}`, lines 537–557), Section 4.1
(`\label{sec:algorithms_tested}`, lines 565–577) alongside Sections 1–2, and Section 4.3
(`\label{sec:overall_results}`, lines 603–606, 714–716).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_03078

/-! ### Ryan–Foster pair co-occurrence and integer termination -/

section RyanFosterPair
variable {ι : Type*} [DecidableEq ι]

/-- Co-occurrence flow `∑_{P ∈ cols : i ∈ P ∧ j ∈ P} lam P` of items `i` and `j` across `cols`. -/
def pairCooccurrence (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) (i j : ι) : ℝ :=
  ∑ P ∈ cols.filter (fun P ↦ i ∈ P ∧ j ∈ P), lam P

/-- Definitional unfolding of `pairCooccurrence`. -/
theorem pairCooccurrence_def (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) (i j : ι) :
    pairCooccurrence cols lam i j = ∑ P ∈ cols.filter (fun P ↦ i ∈ P ∧ j ∈ P), lam P := rfl

/-- Symmetry of `pairCooccurrence` in the item pair `(i, j)`. -/
theorem pairCooccurrence_comm (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) (i j : ι) :
    pairCooccurrence cols lam i j = pairCooccurrence cols lam j i := by
  rw [pairCooccurrence_def, pairCooccurrence_def]; congr 1; ext P; simp [and_comm]

/-- Diagonal co-occurrence `pairCooccurrence cols lam i i` equals the total flow covering `i`. -/
@[simp, grind =]
theorem pairCooccurrence_self (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) (i : ι) :
    pairCooccurrence cols lam i i = ∑ P ∈ cols.filter (i ∈ ·), lam P := by
  rw [pairCooccurrence_def]; congr 1; ext P; simp

/-- Nonnegativity of `pairCooccurrence` when column variables `lam` are nonnegative on `cols`. -/
theorem pairCooccurrence_nonneg {cols : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hnonneg : ∀ P ∈ cols, 0 ≤ lam P) (i j : ι) : 0 ≤ pairCooccurrence cols lam i j :=
  Finset.sum_nonneg fun P hP ↦ hnonneg P (Finset.mem_filter.mp hP).1

/-- Under item partitioning and `0 ≤ lam P`, every pair co-occurrence is at most `1`. -/
theorem pairCooccurrence_le_one {cols : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hpart : ∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1)
    (hnonneg : ∀ P ∈ cols, 0 ≤ lam P) (i j : ι) : pairCooccurrence cols lam i j ≤ 1 := by
  rw [pairCooccurrence_def, ← hpart i]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP ↦ ?_)
    fun P hP _ ↦ hnonneg P (Finset.mem_filter.mp hP).1
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2.1⟩

private theorem fractional_pair_of_sep {cols : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hpart : ∀ u : ι, ∑ P ∈ cols.filter (u ∈ ·), lam P = 1) (hnonneg : ∀ P ∈ cols, 0 ≤ lam P)
    {Pa Pb : Finset ι} {i j : ι} (hPa : Pa ∈ cols) (hPb : Pb ∈ cols)
    (hiPa : i ∈ Pa) (hiPb : i ∈ Pb) (hpos_a : 0 < lam Pa) (hpos_b : 0 < lam Pb)
    (hjPa : j ∈ Pa) (hjPb : j ∉ Pb) :
    i ≠ j ∧ 0 < pairCooccurrence cols lam i j ∧ pairCooccurrence cols lam i j < 1 := by
  have hlow : lam Pa ≤ pairCooccurrence cols lam i j := by
    rw [pairCooccurrence_def]
    exact Finset.single_le_sum (fun P hP ↦ hnonneg P (Finset.mem_filter.mp hP).1)
      (Finset.mem_filter.mpr ⟨hPa, hiPa, hjPa⟩)
  have hPb_filt : Pb ∈ cols.filter (i ∈ ·) := Finset.mem_filter.mpr ⟨hPb, hiPb⟩
  have hsub : cols.filter (fun P ↦ i ∈ P ∧ j ∈ P) ⊆ (cols.filter (i ∈ ·)).erase Pb := fun P hP ↦ by
    obtain ⟨hPc, hiP, hjP⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_erase.mpr ⟨fun hPPb ↦ hjPb (hPPb ▸ hjP), Finset.mem_filter.mpr ⟨hPc, hiP⟩⟩
  have hhigh : pairCooccurrence cols lam i j ≤ ∑ P ∈ (cols.filter (i ∈ ·)).erase Pb, lam P := by
    rw [pairCooccurrence_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun P hP _ ↦
      hnonneg P (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).1
  have herase := Finset.add_sum_erase (cols.filter (i ∈ ·)) lam hPb_filt
  rw [hpart i] at herase
  exact ⟨fun heq ↦ hjPb (heq ▸ hiPb), lt_of_lt_of_le hpos_a hlow, by linarith⟩

/-- Ryan–Foster fractional pair theorem: if a nonnegative partitioning vector `lam` on nonempty
columns `cols` has a non-binary entry, then there exist distinct items `i ≠ j` whose pair
co-occurrence flow lies strictly between `0` and `1`. -/
theorem exists_fractional_pair_of_not_binary {cols : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hne : ∀ P ∈ cols, P.Nonempty) (hpart : ∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1)
    (hnonneg : ∀ P ∈ cols, 0 ≤ lam P) (hfrac : ∃ P ∈ cols, ¬ Optimization.IsBinary (lam P)) :
    ∃ i j : ι, i ≠ j ∧ 0 < pairCooccurrence cols lam i j ∧ pairCooccurrence cols lam i j < 1 := by
  rcases hfrac with ⟨P₀, hP₀, hnb₀⟩
  obtain ⟨i, hiP₀⟩ := hne P₀ hP₀
  have hP₀_filt : P₀ ∈ cols.filter (i ∈ ·) := Finset.mem_filter.mpr ⟨hP₀, hiP₀⟩
  have hpos₀ : 0 < lam P₀ := lt_of_le_of_ne (hnonneg P₀ hP₀)
    (fun h0 ↦ hnb₀ ((Optimization.isBinary_iff _).mpr (Or.inl h0.symm)))
  have hle1₀ : lam P₀ ≤ 1 := by
    rw [← hpart i]
    exact Finset.single_le_sum (fun P hP ↦ hnonneg P (Finset.mem_filter.mp hP).1) hP₀_filt
  have hlt1₀ : lam P₀ < 1 := lt_of_le_of_ne hle1₀
    (fun h1 ↦ hnb₀ ((Optimization.isBinary_iff _).mpr (Or.inr h1)))
  have herase := Finset.add_sum_erase (cols.filter (i ∈ ·)) lam hP₀_filt
  rw [hpart i] at herase
  obtain ⟨P₁, hP₁_er, hpos₁⟩ : ∃ P₁ ∈ (cols.filter (i ∈ ·)).erase P₀, 0 < lam P₁ := by
    by_contra hall; push Not at hall
    have hz : ∑ P ∈ (cols.filter (i ∈ ·)).erase P₀, lam P = 0 := Finset.sum_eq_zero fun P hP ↦
      le_antisymm (hall P hP) (hnonneg P (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).1)
    linarith
  obtain ⟨hP₁_ne, hP₁_filt⟩ := Finset.mem_erase.mp hP₁_er
  obtain ⟨hP₁, hiP₁⟩ := Finset.mem_filter.mp hP₁_filt
  by_cases hsub : P₀ ⊆ P₁
  · obtain ⟨j, hjP₁, hjP₀⟩ := Finset.not_subset.mp
      (fun hsub' ↦ hP₁_ne (Finset.Subset.antisymm hsub' hsub))
    exact ⟨i, j, fractional_pair_of_sep hpart hnonneg hP₁ hP₀ hiP₁ hiP₀ hpos₁ hpos₀ hjP₁ hjP₀⟩
  · obtain ⟨j, hjP₀, hjP₁⟩ := Finset.not_subset.mp hsub
    exact ⟨i, j, fractional_pair_of_sep hpart hnonneg hP₀ hP₁ hiP₀ hiP₁ hpos₀ hpos₁ hjP₀ hjP₁⟩

/-- Ryan–Foster integrality characterization: a nonnegative partitioning vector `lam` on nonempty
columns `cols` is binary on `cols` if and only if every distinct item pair `i ≠ j` has binary
co-occurrence flow. -/
theorem ryan_foster_binary_iff {cols : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hne : ∀ P ∈ cols, P.Nonempty) (hpart : ∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1)
    (hnonneg : ∀ P ∈ cols, 0 ≤ lam P) :
    (∀ P ∈ cols, Optimization.IsBinary (lam P)) ↔
      ∀ i j : ι, i ≠ j → Optimization.IsBinary (pairCooccurrence cols lam i j) := by
  refine ⟨fun hbin i j _ ↦ ?_, fun hpair ↦ ?_⟩
  · have hex : ∃ P₀ ∈ cols.filter (i ∈ ·), lam P₀ = 1 := by
      by_contra hno; push Not at hno
      have hz : ∑ P ∈ cols.filter (i ∈ ·), lam P = 0 := Finset.sum_eq_zero fun P hP ↦
        (hbin P (Finset.mem_filter.mp hP).1).eq_zero_of_ne_one (hno P hP)
      linarith [hpart i]
    rcases hex with ⟨P₀, hP₀_filt, hlam₀⟩
    obtain ⟨hP₀c, hiP₀⟩ := Finset.mem_filter.mp hP₀_filt
    have hother : ∀ P ∈ cols.filter (i ∈ ·), P ≠ P₀ → lam P = 0 := fun P hP hneP ↦ by
      have hle : lam P₀ + lam P ≤ ∑ Q ∈ cols.filter (i ∈ ·), lam Q := by
        rw [← Finset.sum_pair hneP.symm]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ ↦ ?_)
          fun Q hQ _ ↦ hnonneg Q (Finset.mem_filter.mp hQ).1
        rcases Finset.mem_insert.mp hQ with rfl | hQ' <;>
          [exact hP₀_filt; exact Finset.mem_singleton.mp hQ' ▸ hP]
      linarith [hpart i, hnonneg P (Finset.mem_filter.mp hP).1]
    by_cases hjP₀ : j ∈ P₀
    · refine (Optimization.isBinary_iff _).mpr (Or.inr ?_)
      rw [pairCooccurrence_def, Finset.sum_eq_single P₀]
      · exact hlam₀
      · exact fun P hP hneP ↦ hother P (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2.1⟩) hneP
      · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨hP₀c, hiP₀, hjP₀⟩)).elim
    · refine (Optimization.isBinary_iff _).mpr (Or.inl ?_)
      rw [pairCooccurrence_def]; refine Finset.sum_eq_zero fun P hP ↦ ?_
      obtain ⟨hPc, hiP, hjP⟩ := Finset.mem_filter.mp hP
      exact hother P (Finset.mem_filter.mpr ⟨hPc, hiP⟩) fun hPP₀ ↦ hjP₀ (hPP₀ ▸ hjP)
  · by_contra hnot; push Not at hnot
    obtain ⟨i, j, hij, hgt0, hlt1⟩ := exists_fractional_pair_of_not_binary hne hpart hnonneg hnot
    rcases (Optimization.isBinary_iff _).mp (hpair i j hij) with h0 | h1 <;> linarith

/-- Zero-extension of a Restricted Master Problem vector `lam` outside `cols`. -/
def extendColumns (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) (P : Finset ι) : ℝ :=
  if P ∈ cols then lam P else 0

/-- Definitional unfolding of `extendColumns`. -/
theorem extendColumns_def (cols : Finset (Finset ι)) (lam : Finset ι → ℝ) (P : Finset ι) :
    extendColumns cols lam P = if P ∈ cols then lam P else 0 := rfl

/-- On columns `P ∈ cols`, `extendColumns cols lam P` evaluates to `lam P`. -/
@[simp, grind =]
theorem extendColumns_of_mem {cols : Finset (Finset ι)} (lam : Finset ι → ℝ) {P : Finset ι}
    (hP : P ∈ cols) : extendColumns cols lam P = lam P :=
  ite_eq_left_iff.mpr fun hn ↦ (hn hP).elim

/-- Outside `cols`, `extendColumns cols lam P` evaluates to `0`. -/
@[simp, grind =]
theorem extendColumns_of_notMem {cols : Finset (Finset ι)} (lam : Finset ι → ℝ) {P : Finset ι}
    (hP : P ∉ cols) : extendColumns cols lam P = 0 :=
  ite_eq_right_iff.mpr fun hm ↦ (hP hm).elim

/-- Any binary partitioning solution `lam` on `cols ⊆ feasiblePatterns w W` zero-extends to an
$\mathrm{F_{SP}}$-feasible solution `extendColumns cols lam`. -/
theorem isFSPFeasible_extendColumns [Fintype ι] {w : ι → ℝ} {W : ℝ} {cols : Finset (Finset ι)}
    {lam : Finset ι → ℝ} (hsub : cols ⊆ feasiblePatterns w W)
    (hpart : ∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1)
    (hbin : ∀ P ∈ cols, Optimization.IsBinary (lam P)) :
    IsFSPFeasible w W (extendColumns cols lam) := by
  rw [isFSPFeasible_iff]
  refine ⟨fun i ↦ ?_, fun P _ ↦ ?_⟩
  · rw [← Finset.sum_subset (Finset.filter_subset_filter (i ∈ ·) hsub)]
    · rw [← hpart i]
      exact Finset.sum_congr rfl fun P hP ↦ extendColumns_of_mem lam (Finset.mem_filter.mp hP).1
    · exact fun P hP hnot ↦ extendColumns_of_notMem lam fun hc ↦
        hnot (Finset.mem_filter.mpr ⟨hc, (Finset.mem_filter.mp hP).2⟩)
  · by_cases hP : P ∈ cols <;> [rw [extendColumns_of_mem lam hP];
      rw [extendColumns_of_notMem lam hP]]
    · exact hbin P hP
    · exact Optimization.isBinary_zero

end RyanFosterPair

section IntegerTermination
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- On `cols ⊆ feasiblePatterns w W`, `fspObj` of `extendColumns cols lam` equals the Restricted
Master Problem objective over `cols`. -/
theorem fspObj_extendColumns (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ)
    {cols : Finset (Finset ι)} (lam : Finset ι → ℝ) (hsub : cols ⊆ feasiblePatterns w W) :
    fspObj α w W d (extendColumns cols lam) = ∑ P ∈ cols, patternCost α d P * lam P := by
  rw [fspObj_def, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun P hP ↦ by rw [extendColumns_of_mem lam hP]
  · intro P _ hnot; rw [extendColumns_of_notMem lam hnot, mul_zero]

/-- Integer node termination when the Restricted Master Problem objective is at most `fspOptVal`:
`extendColumns cols lam` is globally $\mathrm{F_{SP}}$-optimal and attains `fspOptVal`. -/
theorem isFSPOptimal_extendColumns_of_le_fspOptVal {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    {cols : Finset (Finset ι)} {lam : Finset ι → ℝ} (hsub : cols ⊆ feasiblePatterns w W)
    (hpart : ∀ i : ι, ∑ P ∈ cols.filter (i ∈ ·), lam P = 1)
    (hbin : ∀ P ∈ cols, Optimization.IsBinary (lam P))
    (hlb : ∑ P ∈ cols, patternCost α d P * lam P ≤ fspOptVal α w W d) :
    IsFSPOptimal α w W d (extendColumns cols lam) ∧
      fspObj α w W d (extendColumns cols lam) = fspOptVal α w W d := by
  have hfeas := isFSPFeasible_extendColumns hsub hpart hbin
  have hge : fspOptVal α w W d ≤ fspObj α w W d (extendColumns cols lam) := by
    rw [fspOptVal_def]
    exact csInf_le (bddBelow_fspFeasibleObjSet α w W d)
      ((mem_fspFeasibleObjSet_iff α w W d _).mpr ⟨extendColumns cols lam, hfeas, rfl⟩)
  have heq : fspObj α w W d (extendColumns cols lam) = fspOptVal α w W d :=
    le_antisymm ((fspObj_extendColumns α d lam hsub).trans_le hlb) hge
  refine ⟨⟨hfeas, fun lam' hlam' ↦ ?_⟩, heq⟩
  rw [heq, fspOptVal_def]
  exact csInf_le (bddBelow_fspFeasibleObjSet α w W d)
    ((mem_fspFeasibleObjSet_iff α w W d _).mpr ⟨lam', hlam', rfl⟩)

/-- Under `0 ≤ α`, any binary partitioning minimizer `lam` on `nonemptyPatterns w W` zero-extends
to a globally $\mathrm{F_{SP}}$-optimal solution attaining `fspOptVal α w W d`. -/
theorem isFSPOptimal_extendColumns_nonemptyPatterns {α : ℝ} {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    {lam : Finset ι → ℝ} (hα : 0 ≤ α)
    (hpart : ∀ i : ι, ∑ P ∈ (nonemptyPatterns w W).filter (i ∈ ·), lam P = 1)
    (hbin : ∀ P ∈ nonemptyPatterns w W, Optimization.IsBinary (lam P))
    (hmin : ∀ lam' : Finset ι → ℝ,
      (∀ i : ι, ∑ P ∈ (nonemptyPatterns w W).filter (i ∈ ·), lam' P = 1) →
      (∀ P ∈ nonemptyPatterns w W, Optimization.IsBinary (lam' P)) →
      ∑ P ∈ nonemptyPatterns w W, patternCost α d P * lam P ≤
        ∑ P ∈ nonemptyPatterns w W, patternCost α d P * lam' P) :
    IsFSPOptimal α w W d (extendColumns (nonemptyPatterns w W) lam) ∧
      ∑ P ∈ nonemptyPatterns w W, patternCost α d P * lam P = fspOptVal α w W d := by
  have hsub := nonemptyPatterns_subset_feasiblePatterns w W
  have hfeas := isFSPFeasible_extendColumns hsub hpart hbin
  have hopt : IsFSPOptimal α w W d (extendColumns (nonemptyPatterns w W) lam) := by
    refine ⟨hfeas, fun lam' hlam' ↦ ?_⟩
    obtain ⟨hpart', hbin'⟩ := (isFSPFeasible_iff w W lam').mp hlam'
    have hfilt : ∀ i : ι, (nonemptyPatterns w W).filter (i ∈ ·) =
        (feasiblePatterns w W).filter (i ∈ ·) := fun i ↦ by
      ext P; simp only [Finset.mem_filter, mem_nonemptyPatterns_iff, mem_feasiblePatterns_iff]
      exact ⟨fun ⟨⟨_, hw⟩, hi⟩ ↦ ⟨hw, hi⟩, fun ⟨hw, hi⟩ ↦ ⟨⟨⟨i, hi⟩, hw⟩, hi⟩⟩
    rw [fspObj_extendColumns α d lam hsub, fspObj_def]
    refine (hmin lam' (fun i ↦ by rw [hfilt i]; exact hpart' i)
      (fun P hP ↦ hbin' P (hsub hP))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun P hPf hPnot ↦ ?_)
    have hemp : P = ∅ := by_contra fun hne ↦ hPnot (mem_nonemptyPatterns_iff.mpr
      ⟨Finset.nonempty_iff_ne_empty.mpr hne, mem_feasiblePatterns_iff.mp hPf⟩)
    rw [hemp, patternCost_empty]
    exact mul_nonneg hα (hbin' ∅ (hemp ▸ hPf)).nonneg
  refine ⟨hopt, ?_⟩
  rw [← fspObj_extendColumns α d lam hsub, fspOptVal_def]
  exact le_antisymm
    (le_csInf ⟨_, extendColumns (nonemptyPatterns w W) lam, hfeas, rfl⟩
      fun _ ⟨lam', hlam', hv⟩ ↦ hv ▸ hopt.2 lam' hlam')
    (csInf_le (bddBelow_fspFeasibleObjSet α w W d)
      ((mem_fspFeasibleObjSet_iff α w W d _).mpr
        ⟨extendColumns (nonemptyPatterns w W) lam, hfeas, rfl⟩))

end IntegerTermination

/-! ### $0$-branch conflict-graph subproblem -/

section ZeroBranchConflictGraph

/-- A pattern `P` is conflict-free wrt `Gc` if no two items in `P` are adjacent in `Gc`. -/
def IsConflictFreePattern {ι : Type*} (Gc : SimpleGraph ι) (P : Finset ι) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, ¬ Gc.Adj i j

/-- Definitional unfolding of `IsConflictFreePattern`. -/
theorem isConflictFreePattern_def {ι : Type*} (Gc : SimpleGraph ι) (P : Finset ι) :
    IsConflictFreePattern Gc P = (∀ i ∈ P, ∀ j ∈ P, ¬ Gc.Adj i j) := rfl

/-- Equivalence characterization of `IsConflictFreePattern`. -/
@[simp, grind =]
theorem isConflictFreePattern_iff {ι : Type*} (Gc : SimpleGraph ι) (P : Finset ι) :
    IsConflictFreePattern Gc P ↔ ∀ i ∈ P, ∀ j ∈ P, ¬ Gc.Adj i j := Iff.rfl

/-- Under the empty root conflict graph `⊥`, every pattern is conflict-free. -/
theorem isConflictFreePattern_bot {ι : Type*} (P : Finset ι) :
    IsConflictFreePattern (⊥ : SimpleGraph ι) P := fun _ _ _ _ hadj ↦ hadj

/-- The empty pattern is conflict-free for any conflict graph `Gc`. -/
theorem isConflictFreePattern_empty {ι : Type*} (Gc : SimpleGraph ι) :
    IsConflictFreePattern Gc ∅ := fun _ hi ↦ (Finset.notMem_empty _ hi).elim

/-- Every single-item pattern `{i}` is conflict-free because `SimpleGraph` is loopless. -/
theorem isConflictFreePattern_singleton {ι : Type*} (Gc : SimpleGraph ι) (i : ι) :
    IsConflictFreePattern Gc {i} := fun _ hu _ hv hadj ↦
  Gc.ne_of_adj (by rwa [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj) rfl

/-- Conflict-freeness of patterns is downward closed under subset inclusion. -/
theorem IsConflictFreePattern.subset {ι : Type*} {Gc : SimpleGraph ι} {P Q : Finset ι}
    (hQ : IsConflictFreePattern Gc Q) (hsub : P ⊆ Q) : IsConflictFreePattern Gc P :=
  fun i hi j hj ↦ hQ i (hsub hi) j (hsub hj)

/-- Finite set of feasible patterns that are conflict-free with respect to `Gc`. -/
noncomputable def conflictFreePatterns {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ℝ) (Gc : SimpleGraph ι) : Finset (Finset ι) := by
  classical exact (feasiblePatterns w W).filter (IsConflictFreePattern Gc)

/-- Membership characterization for `conflictFreePatterns`. -/
@[simp, grind =]
theorem mem_conflictFreePatterns_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ℝ}
    {Gc : SimpleGraph ι} {P : Finset ι} :
    P ∈ conflictFreePatterns w W Gc ↔ P ∈ feasiblePatterns w W ∧ IsConflictFreePattern Gc P := by
  classical simp [conflictFreePatterns]

/-- At the root conflict graph `⊥`, `conflictFreePatterns` equals `feasiblePatterns`. -/
@[simp, grind =]
theorem conflictFreePatterns_bot {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ℝ) :
    conflictFreePatterns w W (⊥ : SimpleGraph ι) = feasiblePatterns w W := by ext P; simp

/-- Column inheritance on the $0$-branch: retains from `cols` patterns not containing `{i, j}`. -/
def zeroBranchCols {ι : Type*} [DecidableEq ι] (cols : Finset (Finset ι)) (i j : ι) :
    Finset (Finset ι) := cols.filter (fun P ↦ ¬ (i ∈ P ∧ j ∈ P))

/-- Definitional unfolding of `zeroBranchCols`. -/
theorem zeroBranchCols_def {ι : Type*} [DecidableEq ι] (cols : Finset (Finset ι)) (i j : ι) :
    zeroBranchCols cols i j = cols.filter (fun P ↦ ¬ (i ∈ P ∧ j ∈ P)) := rfl

/-- Membership characterization for `zeroBranchCols`. -/
@[simp, grind =]
theorem mem_zeroBranchCols_iff {ι : Type*} [DecidableEq ι] {cols : Finset (Finset ι)}
    {i j : ι} {P : Finset ι} :
    P ∈ zeroBranchCols cols i j ↔ P ∈ cols ∧ ¬ (i ∈ P ∧ j ∈ P) := Finset.mem_filter

/-- Conflict-graph update on the $0$-branch adding the undirected edge `s(i, j)`. -/
def addConflictEdge {ι : Type*} (Gc : SimpleGraph ι) (i j : ι) : SimpleGraph ι :=
  Gc ⊔ SimpleGraph.fromEdgeSet {s(i, j)}

/-- Definitional unfolding of `addConflictEdge`. -/
theorem addConflictEdge_def {ι : Type*} (Gc : SimpleGraph ι) (i j : ι) :
    addConflictEdge Gc i j = Gc ⊔ SimpleGraph.fromEdgeSet {s(i, j)} := rfl

/-- Adjacency characterization for `addConflictEdge Gc i j`. -/
@[simp, grind =]
theorem addConflictEdge_adj_iff {ι : Type*} (Gc : SimpleGraph ι) (i j u v : ι) :
    (addConflictEdge Gc i j).Adj u v ↔
      Gc.Adj u v ∨ (((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧ u ≠ v) := by
  rw [addConflictEdge_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]

/-- For `i ≠ j`, `P` is conflict-free under `addConflictEdge Gc i j` iff `P` is conflict-free
under `Gc` and does not contain both `i` and `j`. -/
theorem isConflictFreePattern_addConflictEdge_iff {ι : Type*} (Gc : SimpleGraph ι)
    {i j : ι} (hij : i ≠ j) (P : Finset ι) :
    IsConflictFreePattern (addConflictEdge Gc i j) P ↔
      IsConflictFreePattern Gc P ∧ ¬ (i ∈ P ∧ j ∈ P) := by
  refine ⟨fun h ↦ ⟨fun u hu v hv hadj ↦ h u hu v hv
      ((addConflictEdge_adj_iff Gc i j u v).mpr (Or.inl hadj)),
    fun ⟨hiP, hjP⟩ ↦ h i hiP j hjP
      ((addConflictEdge_adj_iff Gc i j i j).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hij⟩))⟩, ?_⟩
  rintro ⟨hcf, hnij⟩ u hu v hv hadj
  rcases (addConflictEdge_adj_iff Gc i j u v).mp hadj with hGc | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩
  · exact hcf u hu v hv hGc
  · exact hnij ⟨hu, hv⟩
  · exact hnij ⟨hv, hu⟩

/-- Updating `Gc` by `addConflictEdge Gc i j` (`i ≠ j`) restricts `conflictFreePatterns` to
`zeroBranchCols`. -/
theorem conflictFreePatterns_addConflictEdge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (W : ℝ) (Gc : SimpleGraph ι) {i j : ι} (hij : i ≠ j) :
    conflictFreePatterns w W (addConflictEdge Gc i j) =
      zeroBranchCols (conflictFreePatterns w W Gc) i j := by
  ext P
  rw [mem_conflictFreePatterns_iff, mem_zeroBranchCols_iff, mem_conflictFreePatterns_iff,
    isConflictFreePattern_addConflictEdge_iff Gc hij P, and_assoc]

/-- Adding `conflictDissim Gc M` leaves `patternCost` unchanged on every conflict-free pattern. -/
theorem patternCost_add_conflictDissim_eq {ι : Type*} [LinearOrder ι] (α : ℝ) (d : ι → ι → ℝ)
    (Gc : SimpleGraph ι) (M : ℝ) {P : Finset ι} (hcf : IsConflictFreePattern Gc P) :
    patternCost α (fun u v ↦ d u v + conflictDissim Gc M u v) P = patternCost α d P := by
  rw [patternCost_def, patternCost_def]; congr 1
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  rw [conflictDissim_of_not_adj (hcf u hu v (Finset.mem_filter.mp hv).1), add_zero]

/-- When `0 ≤ M` and `B - patternCost α d P < M`, a pattern `P` achieves penalized cost `≤ B` iff
`P` is conflict-free and `patternCost α d P ≤ B`. -/
theorem patternCost_add_conflictDissim_le_iff {ι : Type*} [LinearOrder ι] {α M B : ℝ}
    {d : ι → ι → ℝ} (Gc : SimpleGraph ι) {P : Finset ι}
    (hM0 : 0 ≤ M) (hM : B - patternCost α d P < M) :
    patternCost α (fun u v ↦ d u v + conflictDissim Gc M u v) P ≤ B ↔
      IsConflictFreePattern Gc P ∧ patternCost α d P ≤ B := by
  have hexpand : patternCost α (fun u v ↦ d u v + conflictDissim Gc M u v) P =
      patternCost α d P + ∑ u ∈ P, ∑ v ∈ P.filter (u < ·), conflictDissim Gc M u v := by
    rw [patternCost_def, patternCost_def, add_assoc]; congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_add_distrib
  have hterm_nn : ∀ u v : ι, 0 ≤ conflictDissim Gc M u v := fun u v ↦ by
    classical
    by_cases h : Gc.Adj u v <;> [rw [conflictDissim_of_adj h]; rw [conflictDissim_of_not_adj h]]
    exact hM0
  refine ⟨fun hle ↦ ?_, fun ⟨hcf, hle⟩ ↦ by rwa [patternCost_add_conflictDissim_eq α d Gc M hcf]⟩
  have hcf : IsConflictFreePattern Gc P := by
    intro u₀ hu₀ v₀ hv₀ hadj
    obtain ⟨a, ha, b, hb, hab, hadj_ab⟩ : ∃ a ∈ P, ∃ b ∈ P, a < b ∧ Gc.Adj a b := by
      rcases lt_trichotomy u₀ v₀ with hlt | rfl | hgt
      · exact ⟨u₀, hu₀, v₀, hv₀, hlt, hadj⟩
      · exact (Gc.ne_of_adj hadj rfl).elim
      · exact ⟨v₀, hv₀, u₀, hu₀, hgt, hadj.symm⟩
    have hin : M ≤ ∑ v ∈ P.filter (a < ·), conflictDissim Gc M a v := by
      have hs := Finset.single_le_sum (fun v _ ↦ hterm_nn a v) (Finset.mem_filter.mpr ⟨hb, hab⟩)
      rwa [conflictDissim_of_adj hadj_ab] at hs
    have hout : M ≤ ∑ u ∈ P, ∑ v ∈ P.filter (u < ·), conflictDissim Gc M u v :=
      hin.trans (Finset.single_le_sum
        (f := fun u ↦ ∑ v ∈ P.filter (u < ·), conflictDissim Gc M u v)
        (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm_nn u v) ha)
    linarith [hexpand]
  rw [patternCost_add_conflictDissim_eq α d Gc M hcf] at hle
  exact ⟨hcf, hle⟩

end ZeroBranchConflictGraph

/-! ### $1$-branch item-merging reduction and $+d_{ij}$ objective shift -/

section MergedItemCarrier

/-- Item index type of the $1$-branch subproblem merging `i` and `j` into `Sum.inrₗ ()` alongside
unmerged items `Sum.inlₗ u` (`u ≠ i ∧ u ≠ j`), ordered with `Sum.inlₗ u < Sum.inrₗ ()`. -/
abbrev MergedItem (ι : Type*) (i j : ι) : Type _ := {u : ι // u ≠ i ∧ u ≠ j} ⊕ₗ Unit

/-- Merging two distinct items `i ≠ j` reduces the item count by `1`. -/
theorem card_mergedItem_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    Fintype.card (MergedItem ι i j) + 1 = Fintype.card ι := by
  change Fintype.card ({u : ι // u ≠ i ∧ u ≠ j} ⊕ Unit) + 1 = Fintype.card ι
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype]
  have hcomp : Finset.univ.filter (fun u : ι ↦ ¬ (u ≠ i ∧ u ≠ j)) = {i, j} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset ι) (fun u : ι ↦ u ≠ i ∧ u ≠ j) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcomp, Finset.card_pair hij,
    Finset.card_univ] at hpart
  omega

/-- Item weights on `MergedItem ι i j`: `w u` on unmerged items and `w i + w j` on `Sum.inrₗ ()`. -/
def mergedWeight {ι : Type*} (w : ι → ℝ) (i j : ι) (x : MergedItem ι i j) : ℝ :=
  match ofLex x with | .inl u => w u.1 | .inr () => w i + w j

/-- Definitional unfolding of `mergedWeight`. -/
theorem mergedWeight_def {ι : Type*} (w : ι → ℝ) (i j : ι) (x : MergedItem ι i j) :
    mergedWeight w i j x = match ofLex x with | .inl u => w u.1 | .inr () => w i + w j := rfl

/-- Evaluation of `mergedWeight` on an unmerged item `Sum.inlₗ u`. -/
@[simp, grind =]
theorem mergedWeight_inl {ι : Type*} (w : ι → ℝ) (i j : ι) (u : {u : ι // u ≠ i ∧ u ≠ j}) :
    mergedWeight w i j (Sum.inlₗ u) = w u.1 := rfl

/-- Evaluation of `mergedWeight` on the merged super-item `Sum.inrₗ ()`. -/
@[simp, grind =]
theorem mergedWeight_inr {ι : Type*} (w : ι → ℝ) (i j : ι) :
    mergedWeight w i j (Sum.inrₗ ()) = w i + w j := rfl

/-- Positivity of item weights is preserved by `mergedWeight`. -/
theorem mergedWeight_pos {ι : Type*} {w : ι → ℝ} (hw : ∀ u : ι, 0 < w u) (i j : ι)
    (x : MergedItem ι i j) : 0 < mergedWeight w i j x := by
  rcases x with u | ⟨⟩ <;> [exact hw u.1; exact add_pos (hw i) (hw j)]

/-- Pairwise dissimilarities on `MergedItem ι i j`, summing dissimilarities to `i` and `j` for
interactions with the merged super-item `Sum.inrₗ ()`. -/
def mergedDissim {ι : Type*} (d : ι → ι → ℝ) (i j : ι) (x y : MergedItem ι i j) : ℝ :=
  match ofLex x, ofLex y with
  | .inl u, .inl v => d u.1 v.1
  | .inl u, .inr () => d u.1 i + d u.1 j
  | .inr (), .inl v => d i v.1 + d j v.1
  | .inr (), .inr () => 0

/-- Definitional unfolding of `mergedDissim`. -/
theorem mergedDissim_def {ι : Type*} (d : ι → ι → ℝ) (i j : ι) (x y : MergedItem ι i j) :
    mergedDissim d i j x y = match ofLex x, ofLex y with
      | .inl u, .inl v => d u.1 v.1
      | .inl u, .inr () => d u.1 i + d u.1 j
      | .inr (), .inl v => d i v.1 + d j v.1
      | .inr (), .inr () => 0 := rfl

/-- Evaluation of `mergedDissim` between two unmerged items. -/
@[simp, grind =]
theorem mergedDissim_inl_inl {ι : Type*} (d : ι → ι → ℝ) (i j : ι)
    (u v : {u : ι // u ≠ i ∧ u ≠ j}) :
    mergedDissim d i j (Sum.inlₗ u) (Sum.inlₗ v) = d u.1 v.1 := rfl

/-- Evaluation of `mergedDissim` between an unmerged item and `Sum.inrₗ ()`. -/
@[simp, grind =]
theorem mergedDissim_inl_inr {ι : Type*} (d : ι → ι → ℝ) (i j : ι)
    (u : {u : ι // u ≠ i ∧ u ≠ j}) :
    mergedDissim d i j (Sum.inlₗ u) (Sum.inrₗ ()) = d u.1 i + d u.1 j := rfl

/-- Evaluation of `mergedDissim` between `Sum.inrₗ ()` and an unmerged item. -/
@[simp, grind =]
theorem mergedDissim_inr_inl {ι : Type*} (d : ι → ι → ℝ) (i j : ι)
    (v : {u : ι // u ≠ i ∧ u ≠ j}) :
    mergedDissim d i j (Sum.inrₗ ()) (Sum.inlₗ v) = d i v.1 + d j v.1 := rfl

/-- Self-dissimilarity of `Sum.inrₗ ()` is `0`. -/
@[simp, grind =]
theorem mergedDissim_inr_inr {ι : Type*} (d : ι → ι → ℝ) (i j : ι) :
    mergedDissim d i j (Sum.inrₗ ()) (Sum.inrₗ ()) = 0 := rfl

/-- Symmetry of `d` implies symmetry of `mergedDissim d i j`. -/
theorem mergedDissim_symm {ι : Type*} {d : ι → ι → ℝ} (hd : ∀ a b : ι, d a b = d b a) (i j : ι)
    (x y : MergedItem ι i j) : mergedDissim d i j x y = mergedDissim d i j y x := by
  rcases toLex.surjective x with ⟨u | ⟨⟩, rfl⟩ <;> rcases toLex.surjective y with ⟨v | ⟨⟩, rfl⟩
  · exact hd u.1 v.1
  · change d u.1 i + d u.1 j = d i u.1 + d j u.1; rw [hd u.1 i, hd u.1 j]
  · change d i v.1 + d j v.1 = d v.1 i + d v.1 j; rw [hd i v.1, hd j v.1]
  · rfl

end MergedItemCarrier

section PatternMergingBijection
variable {ι : Type*} [DecidableEq ι]

/-- Maps `P : Finset ι` to `Finset (MergedItem ι i j)`, including `Sum.inrₗ ()` iff `i, j ∈ P`. -/
def mergePattern (i j : ι) (P : Finset ι) : Finset (MergedItem ι i j) :=
  (((Equiv.finsetSubtypeComm (fun u : ι ↦ u ≠ i ∧ u ≠ j)).symm
      ⟨P.filter (fun u ↦ u ≠ i ∧ u ≠ j), fun _ hu ↦ (Finset.mem_filter.mp hu).2⟩).disjSum
    (if i ∈ P ∧ j ∈ P then {()} else ∅)).map toLex.toEmbedding

private def unmergedSubFinset (i j : ι) (P : Finset ι) : Finset {u : ι // u ≠ i ∧ u ≠ j} :=
  (Equiv.finsetSubtypeComm (fun u : ι ↦ u ≠ i ∧ u ≠ j)).symm
    ⟨P.filter (fun u ↦ u ≠ i ∧ u ≠ j), fun _ hu ↦ (Finset.mem_filter.mp hu).2⟩

private theorem mergePattern_eq_unmergedSubFinset (i j : ι) (P : Finset ι) :
    mergePattern i j P =
      ((unmergedSubFinset i j P).disjSum (if i ∈ P ∧ j ∈ P then {()} else ∅)).map
        toLex.toEmbedding := rfl

@[simp]
private theorem mem_unmergedSubFinset_iff {i j : ι} {P : Finset ι}
    (u : {u : ι // u ≠ i ∧ u ≠ j}) : u ∈ unmergedSubFinset i j P ↔ u.1 ∈ P := by
  have h := Finset.ext_iff.mp
    (congrArg Subtype.val ((Equiv.finsetSubtypeComm (fun a : ι ↦ a ≠ i ∧ a ≠ j)).apply_symm_apply
      ⟨P.filter (fun a ↦ a ≠ i ∧ a ≠ j), fun _ hu ↦ (Finset.mem_filter.mp hu).2⟩)) u.1
  simpa [unmergedSubFinset, u.2.1, u.2.2] using h

private theorem map_unmergedSubFinset (i j : ι) (P : Finset ι) :
    (unmergedSubFinset i j P).map (Function.Embedding.subtype _) =
      P.filter (fun u ↦ u ≠ i ∧ u ≠ j) :=
  congrArg Subtype.val ((Equiv.finsetSubtypeComm (fun a : ι ↦ a ≠ i ∧ a ≠ j)).apply_symm_apply
    ⟨P.filter (fun a ↦ a ≠ i ∧ a ≠ j), fun _ hu ↦ (Finset.mem_filter.mp hu).2⟩)

/-- Membership of `Sum.inlₗ u` in `mergePattern i j P`. -/
@[simp, grind =]
theorem inl_mem_mergePattern_iff {i j : ι} {P : Finset ι} (u : {u : ι // u ≠ i ∧ u ≠ j}) :
    Sum.inlₗ u ∈ mergePattern i j P ↔ u.1 ∈ P := by
  rw [mergePattern_eq_unmergedSubFinset]; simp

/-- Membership of `Sum.inrₗ ()` in `mergePattern i j P`. -/
@[simp, grind =]
theorem inr_mem_mergePattern_iff {i j : ι} {P : Finset ι} :
    Sum.inrₗ () ∈ mergePattern i j P ↔ i ∈ P ∧ j ∈ P := by
  rw [mergePattern_eq_unmergedSubFinset]; split_ifs with h <;> simp [h]

/-- Expands `Q : Finset (MergedItem ι i j)` back to `Finset ι`, replacing `Sum.inrₗ ()` by
`{i, j}`. -/
def unmergePattern (i j : ι) (Q : Finset (MergedItem ι i j)) : Finset ι :=
  let base := (Q.map ofLex.toEmbedding).toLeft.map (Function.Embedding.subtype _)
  if Sum.inrₗ () ∈ Q then insert i (insert j base) else base

/-- Membership characterization for `unmergePattern`. -/
@[simp, grind =]
theorem mem_unmergePattern_iff {i j : ι} {Q : Finset (MergedItem ι i j)} {u : ι} :
    u ∈ unmergePattern i j Q ↔
      if h : u ≠ i ∧ u ≠ j then Sum.inlₗ ⟨u, h⟩ ∈ Q else Sum.inrₗ () ∈ Q := by
  let base := (Q.map ofLex.toEmbedding).toLeft.map (Function.Embedding.subtype _)
  have hbase_ne : ∀ {v : ι} (hv : v ≠ i ∧ v ≠ j), v ∈ base ↔ Sum.inlₗ ⟨v, hv⟩ ∈ Q := fun hv ↦ by
    simp only [base, Finset.mem_map, Finset.mem_toLeft, Function.Embedding.coe_subtype]
    refine ⟨fun ⟨w, ⟨x, hxQ, hx⟩, hwv⟩ ↦ ?_, fun hmem ↦ ⟨⟨_, hv⟩, ⟨_, hmem, rfl⟩, rfl⟩⟩
    have hw_eq : w = ⟨_, hv⟩ := Subtype.ext hwv
    rw [hw_eq] at hx; have hx' : x = Sum.inlₗ ⟨_, hv⟩ := ofLex.injective hx; rwa [← hx']
  have hi_not_base : i ∉ base := by
    simp only [base, Finset.mem_map, Function.Embedding.coe_subtype]
    rintro ⟨w, -, hw⟩; exact w.2.1 hw
  have hj_not_base : j ∉ base := by
    simp only [base, Finset.mem_map, Function.Embedding.coe_subtype]
    rintro ⟨w, -, hw⟩; exact w.2.2 hw
  change u ∈ (if Sum.inrₗ () ∈ Q then insert i (insert j base) else base) ↔ _
  by_cases hinr : Sum.inrₗ () ∈ Q
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hinr).elim]; split_ifs with hu
    · simp only [Finset.mem_insert, hu.1, hu.2, false_or, hbase_ne hu]
    · have hor : u = i ∨ u = j := by tauto
      rcases hor with rfl | rfl <;> simp [hinr]
  · rw [ite_eq_right_iff.mpr fun hm ↦ (hinr hm).elim]; split_ifs with hu
    · exact hbase_ne hu
    · have hor : u = i ∨ u = j := by tauto
      rcases hor with rfl | rfl <;> simp [hi_not_base, hj_not_base, hinr]

/-- Membership of an unmerged item `u` (`u ≠ i ∧ u ≠ j`) in `unmergePattern i j Q`. -/
theorem mem_unmergePattern_of_ne {i j : ι} {Q : Finset (MergedItem ι i j)} {u : ι}
    (hu : u ≠ i ∧ u ≠ j) : u ∈ unmergePattern i j Q ↔ Sum.inlₗ ⟨u, hu⟩ ∈ Q := by
  rw [mem_unmergePattern_iff]; split_ifs; rfl

/-- Item `i` belongs to `unmergePattern i j Q` iff `Sum.inrₗ () ∈ Q`. -/
theorem left_mem_unmergePattern_iff (i j : ι) (Q : Finset (MergedItem ι i j)) :
    i ∈ unmergePattern i j Q ↔ Sum.inrₗ () ∈ Q := by simp

/-- Item `j` belongs to `unmergePattern i j Q` iff `Sum.inrₗ () ∈ Q`. -/
theorem right_mem_unmergePattern_iff (i j : ι) (Q : Finset (MergedItem ι i j)) :
    j ∈ unmergePattern i j Q ↔ Sum.inrₗ () ∈ Q := by simp

/-- Every expanded pattern `unmergePattern i j Q` contains `i` iff it contains `j`. -/
theorem left_mem_unmergePattern_iff_right_mem (i j : ι) (Q : Finset (MergedItem ι i j)) :
    i ∈ unmergePattern i j Q ↔ j ∈ unmergePattern i j Q := by
  rw [left_mem_unmergePattern_iff, right_mem_unmergePattern_iff]

/-- `mergePattern i j` is a right inverse to `unmergePattern i j`. -/
@[simp, grind =]
theorem mergePattern_unmergePattern (i j : ι) (Q : Finset (MergedItem ι i j)) :
    mergePattern i j (unmergePattern i j Q) = Q := by
  ext x; rcases toLex.surjective x with ⟨a, rfl⟩; rcases a with u | ⟨⟩
  · change Sum.inlₗ u ∈ _ ↔ Sum.inlₗ u ∈ Q
    rw [inl_mem_mergePattern_iff, mem_unmergePattern_of_ne u.2]
  · change Sum.inrₗ () ∈ _ ↔ Sum.inrₗ () ∈ Q
    rw [inr_mem_mergePattern_iff, left_mem_unmergePattern_iff, right_mem_unmergePattern_iff,
      and_self]

/-- `unmergePattern i j` is a left inverse to `mergePattern i j` on `{P // i ∈ P ↔ j ∈ P}`. -/
theorem unmergePattern_mergePattern {i j : ι} {P : Finset ι} (hP : i ∈ P ↔ j ∈ P) :
    unmergePattern i j (mergePattern i j P) = P := by
  ext u; rw [mem_unmergePattern_iff]; split_ifs with hu
  · exact inl_mem_mergePattern_iff ⟨u, hu⟩
  · rw [inr_mem_mergePattern_iff]
    have hor : u = i ∨ u = j := by tauto
    rcases hor with rfl | rfl <;> tauto

/-- Bijection between `{P : Finset ι // i ∈ P ↔ j ∈ P}` and `Finset (MergedItem ι i j)`. -/
def mergePatternEquiv (i j : ι) :
    {P : Finset ι // i ∈ P ↔ j ∈ P} ≃ Finset (MergedItem ι i j) where
  toFun P := mergePattern i j P.1
  invFun Q := ⟨unmergePattern i j Q, left_mem_unmergePattern_iff_right_mem i j Q⟩
  left_inv P := Subtype.ext (unmergePattern_mergePattern P.2)
  right_inv Q := mergePattern_unmergePattern i j Q

/-- Forward evaluation of `mergePatternEquiv`. -/
@[simp, grind =]
theorem mergePatternEquiv_apply (i j : ι) (P : {P : Finset ι // i ∈ P ↔ j ∈ P}) :
    mergePatternEquiv i j P = mergePattern i j P.1 := rfl

/-- Inverse evaluation of `mergePatternEquiv`. -/
@[simp, grind =]
theorem mergePatternEquiv_symm_apply_coe (i j : ι) (Q : Finset (MergedItem ι i j)) :
    ((mergePatternEquiv i j).symm Q : Finset ι) = unmergePattern i j Q := rfl

/-- For `i ≠ j` and `i ∈ P ↔ j ∈ P`, `mergePattern i j` preserves total pattern weight. -/
theorem sum_mergedWeight_mergePattern (w : ι → ℝ) {i j : ι} (hij : i ≠ j) {P : Finset ι}
    (hP : i ∈ P ↔ j ∈ P) :
    ∑ x ∈ mergePattern i j P, mergedWeight w i j x = ∑ u ∈ P, w u := by
  rw [mergePattern_eq_unmergedSubFinset, Finset.sum_map, ← Finset.map_inl_disjUnion_map_inr,
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  have hleft : (∑ u ∈ unmergedSubFinset i j P,
      mergedWeight w i j (toLex.toEmbedding (Function.Embedding.inl u))) =
      ∑ u ∈ P.filter (fun u ↦ u ≠ i ∧ u ≠ j), w u := by
    rw [← map_unmergedSubFinset i j P, Finset.sum_map]; rfl
  have hright : (∑ b ∈ (if i ∈ P ∧ j ∈ P then ({()} : Finset Unit) else ∅),
      mergedWeight w i j (toLex.toEmbedding (Function.Embedding.inr b))) =
      ∑ u ∈ P.filter (fun u ↦ ¬ (u ≠ i ∧ u ≠ j)), w u := by
    by_cases hi : i ∈ P
    · have hj : j ∈ P := hP.mp hi
      have hpair : P.filter (fun u ↦ ¬ (u ≠ i ∧ u ≠ j)) = {i, j} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, hnot⟩ ↦ by tauto, fun h ↦ by rcases h with rfl | rfl <;> simp [hi, hj]⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hi, hj⟩).elim, Finset.sum_singleton, hpair,
        Finset.sum_pair hij]; rfl
    · have hj : j ∉ P := fun hj ↦ hi (hP.mpr hj)
      have hemp : P.filter (fun u ↦ ¬ (u ≠ i ∧ u ≠ j)) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu hnot; have hor : u = i ∨ u = j := by tauto
        rcases hor with rfl | rfl <;> [exact hi hu; exact hj hu]
      rw [ite_eq_right_iff.mpr fun hb ↦ (hi hb.1).elim, Finset.sum_empty, hemp, Finset.sum_empty]
  rw [hleft, hright, Finset.sum_filter_add_sum_filter_not]

/-- For `i ≠ j`, `unmergePattern i j` preserves total pattern weight on every `Q`. -/
theorem sum_mergedWeight_unmergePattern (w : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (Q : Finset (MergedItem ι i j)) :
    ∑ u ∈ unmergePattern i j Q, w u = ∑ x ∈ Q, mergedWeight w i j x := by
  have h := sum_mergedWeight_mergePattern w hij (left_mem_unmergePattern_iff_right_mem i j Q)
  rwa [mergePattern_unmergePattern, eq_comm] at h

/-- For `i ≠ j` and `i ∈ P ↔ j ∈ P`, `mergePattern i j P` is feasible iff `P` is feasible. -/
theorem mergePattern_mem_feasiblePatterns_iff [Fintype ι] (w : ι → ℝ) (W : ℝ) {i j : ι}
    (hij : i ≠ j) {P : Finset ι} (hP : i ∈ P ↔ j ∈ P) :
    mergePattern i j P ∈ feasiblePatterns (mergedWeight w i j) W ↔ P ∈ feasiblePatterns w W := by
  rw [mem_feasiblePatterns_iff, mem_feasiblePatterns_iff, sum_mergedWeight_mergePattern w hij hP]

/-- For `i ≠ j`, `Q` is feasible under `mergedWeight` iff `unmergePattern i j Q` is feasible. -/
theorem mem_feasiblePatterns_mergedWeight_iff [Fintype ι] (w : ι → ℝ) (W : ℝ) {i j : ι}
    (hij : i ≠ j) (Q : Finset (MergedItem ι i j)) :
    Q ∈ feasiblePatterns (mergedWeight w i j) W ↔ unmergePattern i j Q ∈ feasiblePatterns w W := by
  rw [← mergePattern_mem_feasiblePatterns_iff w W hij
    (left_mem_unmergePattern_iff_right_mem i j Q), mergePattern_unmergePattern]

end PatternMergingBijection

section PatternCostShift
variable {ι : Type*} [LinearOrder ι]

private theorem sum_pairs_insert {d : ι → ι → ℝ} (hd : ∀ a b : ι, d a b = d b a)
    {S : Finset ι} {a : ι} (ha : a ∉ S) :
    ∑ x ∈ insert a S, ∑ y ∈ (insert a S).filter (x < ·), d x y =
      (∑ x ∈ S, ∑ y ∈ S.filter (x < ·), d x y) + ∑ u ∈ S, d u a := by
  rw [Finset.sum_insert ha]
  have hfilt_a : (insert a S).filter (a < ·) = S.filter (a < ·) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy.resolve_left (ne_of_gt hlt), hlt⟩, fun ⟨hy, hlt⟩ ↦ ⟨Or.inr hy, hlt⟩⟩
  have hhead : ∑ y ∈ (insert a S).filter (a < ·), d a y = ∑ u ∈ S.filter (a < ·), d u a := by
    rw [hfilt_a]; exact Finset.sum_congr rfl fun u _ ↦ hd a u
  have hbody : ∑ x ∈ S, ∑ y ∈ (insert a S).filter (x < ·), d x y =
      (∑ x ∈ S, ∑ y ∈ S.filter (x < ·), d x y) + ∑ x ∈ S.filter (· < a), d x a := by
    have hpt : ∀ x ∈ S, ∑ y ∈ (insert a S).filter (x < ·), d x y =
        (∑ y ∈ S.filter (x < ·), d x y) + if x < a then d x a else 0 := fun x _ ↦ by
      by_cases hxa : x < a
      · have hfa : (insert a S).filter (x < ·) = insert a (S.filter (x < ·)) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hy, hlt⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hy, hlt⟩]
          · rintro (rfl | ⟨hy, hlt⟩) <;> [exact ⟨Or.inl rfl, hxa⟩; exact ⟨Or.inr hy, hlt⟩]
        have hanot : a ∉ S.filter (x < ·) := fun hm ↦ ha (Finset.mem_filter.mp hm).1
        rw [hfa, Finset.sum_insert hanot, ite_eq_left_iff.mpr fun hn ↦ (hn hxa).elim, add_comm]
      · have hfa : (insert a S).filter (x < ·) = S.filter (x < ·) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy.resolve_left fun hya ↦ hxa (hya ▸ hlt), hlt⟩,
            fun ⟨hy, hlt⟩ ↦ ⟨Or.inr hy, hlt⟩⟩
        rw [hfa, ite_eq_right_iff.mpr fun hm ↦ (hxa hm).elim, add_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hgt_eq : S.filter (a < ·) = S.filter (fun u ↦ ¬ u < a) := by
    ext u; simp only [Finset.mem_filter, and_congr_right_iff]
    intro hu; have hne : u ≠ a := fun h ↦ ha (h ▸ hu)
    exact ⟨not_lt_of_gt, fun hn ↦ lt_of_le_of_ne (not_lt.mp hn) hne.symm⟩
  rw [hhead, hbody, hgt_eq]
  linarith [Finset.sum_filter_add_sum_filter_not S (· < a) (fun u ↦ d u a)]

private theorem sum_pairs_unmergedSubFinset {i j : ι} (d : ι → ι → ℝ) (P : Finset ι) :
    (∑ u ∈ unmergedSubFinset i j P,
      ∑ v ∈ (unmergedSubFinset i j P).filter (u < ·), d u.1 v.1) =
      ∑ a ∈ P.filter (fun a ↦ a ≠ i ∧ a ≠ j),
        ∑ b ∈ (P.filter (fun a ↦ a ≠ i ∧ a ≠ j)).filter (a < ·), d a b := by
  refine Finset.sum_bij (fun u _ ↦ u.1)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨(mem_unmergedSubFinset_iff u).mp hu, u.2⟩)
    (fun _ _ _ _ ↦ Subtype.ext)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
      (mem_unmergedSubFinset_iff _).mpr (Finset.mem_filter.mp ha).1, rfl⟩)
    fun u _ ↦ Finset.sum_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(mem_unmergedSubFinset_iff v).mp (Finset.mem_filter.mp hv).1, v.2⟩,
        (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ ↦ Subtype.ext)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2⟩,
        Finset.mem_filter.mpr ⟨(mem_unmergedSubFinset_iff _).mpr
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1,
          (Finset.mem_filter.mp hb).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)

omit [LinearOrder ι] in
private def inlLexEmb (i j : ι) : {u : ι // u ≠ i ∧ u ≠ j} ↪ MergedItem ι i j :=
  Function.Embedding.inl.trans toLex.toEmbedding

omit [LinearOrder ι] in
@[simp]
private theorem inlLexEmb_apply {i j : ι} (u : {u : ι // u ≠ i ∧ u ≠ j}) :
    inlLexEmb i j u = Sum.inlₗ u := rfl

/-- When `i ∉ P` and `i ∈ P ↔ j ∈ P`, `mergePattern i j P` has the exact same `patternCost`. -/
theorem patternCost_mergePattern_of_notMem (α : ℝ) (d : ι → ι → ℝ) {i j : ι}
    {P : Finset ι} (hP : i ∈ P ↔ j ∈ P) (hi : i ∉ P) :
    patternCost α d P = patternCost α (mergedDissim d i j) (mergePattern i j P) := by
  have hj : j ∉ P := fun hj ↦ hi (hP.mpr hj)
  let S := unmergedSubFinset i j P
  have hQ : mergePattern i j P = S.map (inlLexEmb i j) := by
    ext x; rcases toLex.surjective x with ⟨u | ⟨⟩, rfl⟩
    · change Sum.inlₗ u ∈ _ ↔ Sum.inlₗ u ∈ S.map (inlLexEmb i j)
      simp [S]
    · change Sum.inrₗ () ∈ _ ↔ Sum.inrₗ () ∈ S.map (inlLexEmb i j)
      simp [hi]
  have hR : P.filter (fun a ↦ a ≠ i ∧ a ≠ j) = P :=
    Finset.filter_eq_self.mpr fun a ha ↦ ⟨fun h ↦ hi (h ▸ ha), fun h ↦ hj (h ▸ ha)⟩
  rw [patternCost_def, patternCost_def, hQ, Finset.sum_map]; congr 1
  have hinner : ∀ u ∈ S,
      ∑ y ∈ (S.map (inlLexEmb i j)).filter (inlLexEmb i j u < ·),
        mergedDissim d i j (inlLexEmb i j u) y =
      ∑ v ∈ S.filter (u < ·), d u.1 v.1 := fun u _ ↦ by
    have hf : (S.map (inlLexEmb i j)).filter (inlLexEmb i j u < ·) =
        (S.filter (u < ·)).map (inlLexEmb i j) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨v, hvS, rfl⟩, hlt⟩
        exact ⟨v, ⟨hvS, Sum.Lex.inl_lt_inl_iff.mp hlt⟩, rfl⟩
      · rintro ⟨v, ⟨hvS, hlt⟩, rfl⟩
        exact ⟨⟨v, hvS, rfl⟩, Sum.Lex.inl_lt_inl_iff.mpr hlt⟩
    rw [hf, Finset.sum_map]; rfl
  rw [Finset.sum_congr rfl hinner, sum_pairs_unmergedSubFinset d P, hR]

/-- Under `i < j` and symmetric `d`, for any pattern `P` containing both `i` and `j`,
`patternCost α d P = patternCost α (mergedDissim d i j) (mergePattern i j P) + d i j`. -/
theorem patternCost_mergePattern_of_mem (α : ℝ) {d : ι → ι → ℝ}
    (hd : ∀ a b : ι, d a b = d b a) {i j : ι} (hij : i < j) {P : Finset ι}
    (hP : i ∈ P ↔ j ∈ P) (hi : i ∈ P) :
    patternCost α d P = patternCost α (mergedDissim d i j) (mergePattern i j P) + d i j := by
  have hj : j ∈ P := hP.mp hi
  let S := unmergedSubFinset i j P
  let R : Finset ι := P.filter (fun a ↦ a ≠ i ∧ a ≠ j)
  have hQ : mergePattern i j P = insert (Sum.inrₗ ()) (S.map (inlLexEmb i j)) := by
    ext x; rcases toLex.surjective x with ⟨u | ⟨⟩, rfl⟩
    · change Sum.inlₗ u ∈ _ ↔ Sum.inlₗ u ∈ _; simp [S]
    · change Sum.inrₗ () ∈ _ ↔ Sum.inrₗ () ∈ _; simp [hi, hj]
  have hinr_not : (Sum.inrₗ () : MergedItem ι i j) ∉ S.map (inlLexEmb i j) := by simp
  have hQ_quad : ∑ x ∈ mergePattern i j P,
      ∑ y ∈ (mergePattern i j P).filter (x < ·), mergedDissim d i j x y =
      (∑ a ∈ R, ∑ b ∈ R.filter (a < ·), d a b) + ∑ a ∈ R, (d a i + d a j) := by
    rw [hQ, Finset.sum_insert hinr_not]
    have hinr_emp : (insert (Sum.inrₗ ()) (S.map (inlLexEmb i j))).filter
        ((Sum.inrₗ () : MergedItem ι i j) < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hmap
      · exact lt_irrefl _
      · obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hmap
        exact Sum.Lex.not_inr_lt_inl
    rw [hinr_emp, Finset.sum_empty, zero_add, Finset.sum_map]
    have hpt : ∀ u ∈ S,
        ∑ y ∈ (insert (Sum.inrₗ ()) (S.map (inlLexEmb i j))).filter (inlLexEmb i j u < ·),
          mergedDissim d i j (inlLexEmb i j u) y =
        (∑ v ∈ S.filter (u < ·), d u.1 v.1) + (d u.1 i + d u.1 j) := fun u _ ↦ by
      have hf : (insert (Sum.inrₗ ()) (S.map (inlLexEmb i j))).filter (inlLexEmb i j u < ·) =
          insert (Sum.inrₗ ()) ((S.filter (u < ·)).map (inlLexEmb i j)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | ⟨v, hvS, rfl⟩, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v, ⟨hvS, Sum.Lex.inl_lt_inl_iff.mp hlt⟩, rfl⟩
        · rintro (rfl | ⟨v, ⟨hvS, hlt⟩, rfl⟩)
          · exact ⟨Or.inl rfl, Sum.Lex.inl_lt_inr u ()⟩
          · exact ⟨Or.inr ⟨v, hvS, rfl⟩, Sum.Lex.inl_lt_inl_iff.mpr hlt⟩
      have hnot : (Sum.inrₗ () : MergedItem ι i j) ∉
          (S.filter (u < ·)).map (inlLexEmb i j) := by simp
      rw [hf, Finset.sum_insert hnot, Finset.sum_map]; simp [add_comm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_pairs_unmergedSubFinset d P]
    congr 1; change ∑ u ∈ S, (d u.1 i + d u.1 j) = ∑ a ∈ R, (d a i + d a j)
    refine Finset.sum_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨(mem_unmergedSubFinset_iff u).mp hu, u.2⟩)
      (fun _ _ _ _ ↦ Subtype.ext)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
        (mem_unmergedSubFinset_iff _).mpr (Finset.mem_filter.mp ha).1, rfl⟩)
      (fun _ _ ↦ rfl)
  have hP_ins : P = insert i (insert j R) := by
    ext a; simp only [R, Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun ha ↦ ?_, fun h ↦ by rcases h with rfl | rfl | ⟨ha, -⟩ <;> assumption⟩
    by_cases hai : a = i
    · exact Or.inl hai
    · by_cases haj : a = j
      · exact Or.inr (Or.inl haj)
      · exact Or.inr (Or.inr ⟨ha, hai, haj⟩)
  have hj_not_R : j ∉ R := fun hm ↦ (Finset.mem_filter.mp hm).2.2 rfl
  have hi_not_jR : i ∉ insert j R := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨ne_of_lt hij, fun hm ↦ (Finset.mem_filter.mp hm).2.1 rfl⟩
  have hP_quad : ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), d a b =
      (∑ a ∈ R, ∑ b ∈ R.filter (a < ·), d a b) + (∑ a ∈ R, (d a i + d a j)) + d i j := by
    conv_lhs => rw [hP_ins]
    rw [sum_pairs_insert hd hi_not_jR, sum_pairs_insert hd hj_not_R, Finset.sum_insert hj_not_R,
      hd j i, Finset.sum_add_distrib]; ring
  rw [patternCost_def, patternCost_def, hP_quad, hQ_quad]; ring

/-- Unified pattern cost shift on `{P // i ∈ P ↔ j ∈ P}` under `i < j` and symmetric `d`. -/
theorem patternCost_mergePattern (α : ℝ) {d : ι → ι → ℝ} (hd : ∀ a b : ι, d a b = d b a)
    {i j : ι} (hij : i < j) {P : Finset ι} (hP : i ∈ P ↔ j ∈ P) :
    patternCost α d P =
      patternCost α (mergedDissim d i j) (mergePattern i j P) + if i ∈ P then d i j else 0 := by
  by_cases hi : i ∈ P
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hi).elim]
    exact patternCost_mergePattern_of_mem α hd hij hP hi
  · rw [ite_eq_right_iff.mpr fun hm ↦ (hi hm).elim, add_zero]
    exact patternCost_mergePattern_of_notMem α d hP hi

end PatternCostShift

section OneBranchObjectiveShift
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Feasible patterns on the $1$-branch (`i ∈ P ↔ j ∈ P`). -/
noncomputable def oneBranchPatterns (w : ι → ℝ) (W : ℝ) (i j : ι) : Finset (Finset ι) :=
  (feasiblePatterns w W).filter (fun P ↦ i ∈ P ↔ j ∈ P)

/-- Definitional unfolding of `oneBranchPatterns`. -/
theorem oneBranchPatterns_def (w : ι → ℝ) (W : ℝ) (i j : ι) :
    oneBranchPatterns w W i j = (feasiblePatterns w W).filter (fun P ↦ i ∈ P ↔ j ∈ P) := rfl

/-- Membership characterization for `oneBranchPatterns`. -/
@[simp, grind =]
theorem mem_oneBranchPatterns_iff {w : ι → ℝ} {W : ℝ} {i j : ι} {P : Finset ι} :
    P ∈ oneBranchPatterns w W i j ↔ P ∈ feasiblePatterns w W ∧ (i ∈ P ↔ j ∈ P) := Finset.mem_filter

/-- Transports `lam` on `oneBranchPatterns w W i j` to a pattern vector on `MergedItem ι i j`. -/
noncomputable def mergePatternFlow (w : ι → ℝ) (W : ℝ) (i j : ι) (lam : Finset ι → ℝ)
    (Q : Finset (MergedItem ι i j)) : ℝ :=
  if unmergePattern i j Q ∈ oneBranchPatterns w W i j then lam (unmergePattern i j Q) else 0

/-- Definitional unfolding of `mergePatternFlow`. -/
theorem mergePatternFlow_def (w : ι → ℝ) (W : ℝ) (i j : ι) (lam : Finset ι → ℝ)
    (Q : Finset (MergedItem ι i j)) : mergePatternFlow w W i j lam Q =
      if unmergePattern i j Q ∈ oneBranchPatterns w W i j then lam (unmergePattern i j Q)
      else 0 := rfl

omit [Fintype ι] in
/-- Inverse transport mapping `lamM` on `MergedItem ι i j` back to `Finset ι`. -/
def unmergePatternFlow (i j : ι) (lamM : Finset (MergedItem ι i j) → ℝ) (P : Finset ι) : ℝ :=
  if i ∈ P ↔ j ∈ P then lamM (mergePattern i j P) else 0

omit [Fintype ι] in
/-- Definitional unfolding of `unmergePatternFlow`. -/
theorem unmergePatternFlow_def (i j : ι) (lamM : Finset (MergedItem ι i j) → ℝ) (P : Finset ι) :
    unmergePatternFlow i j lamM P = if i ∈ P ↔ j ∈ P then lamM (mergePattern i j P) else 0 := rfl

private theorem unmergePattern_mem_oneBranchPatterns_iff {w : ι → ℝ} {W : ℝ} {i j : ι}
    (hij : i ≠ j) (Q : Finset (MergedItem ι i j)) :
    unmergePattern i j Q ∈ oneBranchPatterns w W i j ↔
      Q ∈ feasiblePatterns (mergedWeight w i j) W := by
  rw [mem_oneBranchPatterns_iff, ← mem_feasiblePatterns_mergedWeight_iff w W hij Q,
    and_iff_left (left_mem_unmergePattern_iff_right_mem i j Q)]

private theorem sum_oneBranch_eq_sum_merged {w : ι → ℝ} {W : ℝ} {i j : ι} (hij : i ≠ j)
    (lamM : Finset (MergedItem ι i j) → ℝ) (u : ι) (x : MergedItem ι i j)
    (hux : ∀ P : Finset ι, (i ∈ P ↔ j ∈ P) → (u ∈ P ↔ x ∈ mergePattern i j P)) :
    ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·), lamM (mergePattern i j P) =
      ∑ Q ∈ (feasiblePatterns (mergedWeight w i j) W).filter (x ∈ ·), lamM Q := by
  refine Finset.sum_bij (fun P _ ↦ mergePattern i j P) (fun P hP ↦ ?_)
    (fun P₁ hP₁ P₂ hP₂ heq ↦ by
      have h1 := (mem_oneBranchPatterns_iff.mp (Finset.mem_filter.mp hP₁).1).2
      have h2 := (mem_oneBranchPatterns_iff.mp (Finset.mem_filter.mp hP₂).1).2
      rw [← unmergePattern_mergePattern h1, ← unmergePattern_mergePattern h2, heq])
    (fun Q hQ ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hP1, huP⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPf, hPiff⟩ := mem_oneBranchPatterns_iff.mp hP1
    exact Finset.mem_filter.mpr
      ⟨(mergePattern_mem_feasiblePatterns_iff w W hij hPiff).mpr hPf, (hux P hPiff).mp huP⟩
  · obtain ⟨hQf, hxQ⟩ := Finset.mem_filter.mp hQ
    refine ⟨unmergePattern i j Q, Finset.mem_filter.mpr
      ⟨(unmergePattern_mem_oneBranchPatterns_iff hij Q).mpr hQf, ?_⟩,
      mergePattern_unmergePattern i j Q⟩
    rwa [hux _ (left_mem_unmergePattern_iff_right_mem i j Q), mergePattern_unmergePattern]

/-- Item-partitioning transport from `oneBranchPatterns w W i j` to `MergedItem ι i j`. -/
theorem sum_mergePatternFlow_eq_one {w : ι → ℝ} {W : ℝ} {i j : ι} (hij : i ≠ j)
    {lam : Finset ι → ℝ}
    (hpart : ∀ u : ι, ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·), lam P = 1)
    (x : MergedItem ι i j) :
    ∑ Q ∈ (feasiblePatterns (mergedWeight w i j) W).filter (x ∈ ·),
      mergePatternFlow w W i j lam Q = 1 := by
  have hcongr : ∀ u : ι, ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·),
      mergePatternFlow w W i j lam (mergePattern i j P) = 1 := fun u ↦ by
    rw [← hpart u]; refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨hP1, -⟩ := Finset.mem_filter.mp hP
    rw [mergePatternFlow_def, unmergePattern_mergePattern (mem_oneBranchPatterns_iff.mp hP1).2,
      ite_eq_left_iff.mpr fun hn ↦ (hn hP1).elim]
  rcases toLex.surjective x with ⟨a, rfl⟩; rcases a with u | ⟨⟩
  · rw [← sum_oneBranch_eq_sum_merged hij _ u.1 (Sum.inlₗ u)
      (fun P _ ↦ (inl_mem_mergePattern_iff u).symm), hcongr]
  · rw [← sum_oneBranch_eq_sum_merged hij _ i (Sum.inrₗ ())
      (fun P hPiff ↦ by rw [inr_mem_mergePattern_iff]; tauto), hcongr]

/-- Exact $+d_{ij}$ objective shift theorem on `oneBranchPatterns w W i j` (valid for both
fractional Master Problem solutions and binary $\mathrm{F_{SP}}$ solutions). -/
theorem sum_oneBranchPatterns_patternCost_eq (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    (hd : ∀ a b : ι, d a b = d b a) {i j : ι} (hij : i < j) {lam : Finset ι → ℝ}
    (hpart : ∀ u : ι, ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·), lam P = 1) :
    ∑ P ∈ oneBranchPatterns w W i j, patternCost α d P * lam P =
      fspObj α (mergedWeight w i j) W (mergedDissim d i j) (mergePatternFlow w W i j lam) +
        d i j := by
  have hsplit : ∑ P ∈ oneBranchPatterns w W i j, patternCost α d P * lam P =
      (∑ P ∈ oneBranchPatterns w W i j,
        patternCost α (mergedDissim d i j) (mergePattern i j P) * lam P) +
      ∑ P ∈ oneBranchPatterns w W i j, (if i ∈ P then d i j else 0) * lam P := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun P hP ↦ by
      rw [patternCost_mergePattern α hd hij (mem_oneBranchPatterns_iff.mp hP).2, add_mul]
  have hfirst : (∑ P ∈ oneBranchPatterns w W i j,
      patternCost α (mergedDissim d i j) (mergePattern i j P) * lam P) =
      fspObj α (mergedWeight w i j) W (mergedDissim d i j) (mergePatternFlow w W i j lam) := by
    rw [fspObj_def]
    refine Finset.sum_bij (fun P _ ↦ mergePattern i j P)
      (fun P hP ↦ (mergePattern_mem_feasiblePatterns_iff w W (ne_of_lt hij)
        (mem_oneBranchPatterns_iff.mp hP).2).mpr (mem_oneBranchPatterns_iff.mp hP).1)
      (fun P₁ hP₁ P₂ hP₂ heq ↦ by
        rw [← unmergePattern_mergePattern (mem_oneBranchPatterns_iff.mp hP₁).2,
          ← unmergePattern_mergePattern (mem_oneBranchPatterns_iff.mp hP₂).2, heq])
      (fun Q hQ ↦ ⟨unmergePattern i j Q,
        (unmergePattern_mem_oneBranchPatterns_iff (ne_of_lt hij) Q).mpr hQ,
        mergePattern_unmergePattern i j Q⟩)
      fun P hP ↦ by rw [mergePatternFlow_def,
        unmergePattern_mergePattern (mem_oneBranchPatterns_iff.mp hP).2,
        ite_eq_left_iff.mpr fun hn ↦ (hn hP).elim]
  have hsecond : (∑ P ∈ oneBranchPatterns w W i j, (if i ∈ P then d i j else 0) * lam P) =
      d i j := by
    simp_rw [fun P : Finset ι ↦ (by split_ifs <;> ring :
      (if i ∈ P then d i j else 0) * lam P = if i ∈ P then d i j * lam P else 0)]
    rw [← Finset.sum_filter, ← Finset.mul_sum, hpart i, mul_one]
  rw [hsplit, hfirst, hsecond]

/-- Binary $1$-branch solutions map via `mergePatternFlow` to $\mathrm{F_{SP}}$-feasible solutions
on `MergedItem ι i j`. -/
theorem isFSPFeasible_mergePatternFlow {w : ι → ℝ} {W : ℝ} {i j : ι} (hij : i ≠ j)
    {lam : Finset ι → ℝ}
    (hpart : ∀ u : ι, ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·), lam P = 1)
    (hbin : ∀ P ∈ oneBranchPatterns w W i j, Optimization.IsBinary (lam P)) :
    IsFSPFeasible (mergedWeight w i j) W (mergePatternFlow w W i j lam) := by
  rw [isFSPFeasible_iff]; refine ⟨sum_mergePatternFlow_eq_one hij hpart, fun Q _ ↦ ?_⟩
  rw [mergePatternFlow_def]; split_ifs with hmem <;>
    [exact hbin _ hmem; exact Optimization.isBinary_zero]

/-- Every $\mathrm{F_{SP}}$-feasible `lamM` on `MergedItem ι i j` lifts via `unmergePatternFlow`
to an $\mathrm{F_{SP}}$-feasible $1$-branch solution on `ι`. -/
theorem isFSPFeasible_unmergePatternFlow {w : ι → ℝ} {W : ℝ} {i j : ι} (hij : i ≠ j)
    {lamM : Finset (MergedItem ι i j) → ℝ} (hM : IsFSPFeasible (mergedWeight w i j) W lamM) :
    IsFSPFeasible w W (unmergePatternFlow i j lamM) ∧
      ∀ P ∈ feasiblePatterns w W, unmergePatternFlow i j lamM P = 1 → (i ∈ P ↔ j ∈ P) := by
  obtain ⟨hpartM, hbinM⟩ := (isFSPFeasible_iff (mergedWeight w i j) W lamM).mp hM
  refine ⟨(isFSPFeasible_iff w W _).mpr ⟨fun u ↦ ?_, fun P hP ↦ ?_⟩, fun P _ h1 ↦ ?_⟩
  · have hsplit : ∑ P ∈ (feasiblePatterns w W).filter (u ∈ ·), unmergePatternFlow i j lamM P =
        ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·), lamM (mergePattern i j P) := by
      rw [← Finset.sum_subset (Finset.filter_subset_filter (u ∈ ·)
        fun P hP ↦ (mem_oneBranchPatterns_iff.mp hP).1)]
      · exact Finset.sum_congr rfl fun P hP ↦ by rw [unmergePatternFlow_def,
          ite_eq_left_iff.mpr fun hn ↦
            (hn (mem_oneBranchPatterns_iff.mp (Finset.mem_filter.mp hP).1).2).elim]
      · intro P hP hnot; obtain ⟨hPf, huP⟩ := Finset.mem_filter.mp hP
        rw [unmergePatternFlow_def, ite_eq_right_iff.mpr fun hm ↦
          (hnot (Finset.mem_filter.mpr ⟨mem_oneBranchPatterns_iff.mpr ⟨hPf, hm⟩, huP⟩)).elim]
    rw [hsplit]; by_cases hu : u ≠ i ∧ u ≠ j
    · rw [sum_oneBranch_eq_sum_merged hij lamM u (Sum.inlₗ ⟨u, hu⟩)
        (fun P _ ↦ (inl_mem_mergePattern_iff ⟨u, hu⟩).symm), hpartM]
    · rw [sum_oneBranch_eq_sum_merged hij lamM u (Sum.inrₗ ()) (fun P hPiff ↦ by
        rw [inr_mem_mergePattern_iff]; have hor : u = i ∨ u = j := by tauto
        rcases hor with rfl | rfl <;> tauto), hpartM]
  · rw [unmergePatternFlow_def]; split_ifs with hiff <;>
      [exact hbinM _ ((mergePattern_mem_feasiblePatterns_iff w W hij hiff).mpr hP);
       exact Optimization.isBinary_zero]
  · rw [unmergePatternFlow_def] at h1
    by_contra hn; rw [ite_eq_right_iff.mpr fun hm ↦ (hn hm).elim] at h1; norm_num at h1

private theorem oneBranch_part_and_obj (α : ℝ) {w : ι → ℝ} {W : ℝ} (d : ι → ι → ℝ) {i j : ι}
    {lam : Finset ι → ℝ} (hlam : IsFSPFeasible w W lam)
    (h1 : ∀ P ∈ feasiblePatterns w W, lam P = 1 → (i ∈ P ↔ j ∈ P)) :
    (∀ u : ι, ∑ P ∈ (oneBranchPatterns w W i j).filter (u ∈ ·), lam P = 1) ∧
      fspObj α w W d lam = ∑ P ∈ oneBranchPatterns w W i j, patternCost α d P * lam P := by
  obtain ⟨hpart, hbin⟩ := (isFSPFeasible_iff w W lam).mp hlam
  have hzero : ∀ P ∈ feasiblePatterns w W, P ∉ oneBranchPatterns w W i j → lam P = 0 :=
    fun P hPf hnot ↦ (hbin P hPf).eq_zero_of_ne_one fun h1P ↦
      hnot (mem_oneBranchPatterns_iff.mpr ⟨hPf, h1 P hPf h1P⟩)
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [← hpart u]; refine Finset.sum_subset (Finset.filter_subset_filter (u ∈ ·)
      fun P hP ↦ (mem_oneBranchPatterns_iff.mp hP).1) fun P hP hnot ↦ ?_
    exact hzero P (Finset.mem_filter.mp hP).1 fun hm ↦
      hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hP).2⟩)
  · rw [fspObj_def]; refine (Finset.sum_subset (fun P hP ↦ (mem_oneBranchPatterns_iff.mp hP).1)
      fun P hPf hnot ↦ ?_).symm
    rw [hzero P hPf hnot, mul_zero]

/-- Exact $+d_{ij}$ objective shift for lifted integer solutions `unmergePatternFlow i j lamM`. -/
theorem fspObj_unmergePatternFlow (α : ℝ) {w : ι → ℝ} {W : ℝ} {d : ι → ι → ℝ}
    (hd : ∀ a b : ι, d a b = d b a) {i j : ι} (hij : i < j)
    {lamM : Finset (MergedItem ι i j) → ℝ} (hM : IsFSPFeasible (mergedWeight w i j) W lamM) :
    fspObj α w W d (unmergePatternFlow i j lamM) =
      fspObj α (mergedWeight w i j) W (mergedDissim d i j) lamM + d i j := by
  obtain ⟨hfeas, hsupp⟩ := isFSPFeasible_unmergePatternFlow (ne_of_lt hij) hM
  obtain ⟨hpart1, hobj_sub⟩ := oneBranch_part_and_obj α d hfeas hsupp
  rw [hobj_sub, sum_oneBranchPatterns_patternCost_eq α hd hij hpart1]
  congr 1; rw [fspObj_def, fspObj_def]; refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  have hmem := (unmergePattern_mem_oneBranchPatterns_iff (ne_of_lt hij) Q).mpr hQ
  rw [mergePatternFlow_def, ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim, unmergePatternFlow_def,
    ite_eq_left_iff.mpr fun hn ↦ (hn (left_mem_unmergePattern_iff_right_mem i j Q)).elim,
    mergePattern_unmergePattern]

end OneBranchObjectiveShift

section BranchingDichotomy

/-- Ryan–Foster branching dichotomy on integer solutions: for any $\mathrm{F_{SP}}$-feasible
`lam` and any `(i, j)`, either no selected pattern contains both `i` and `j` ($0$-branch) or every
selected pattern contains `i` iff it contains `j` ($1$-branch). -/
theorem ryan_foster_branching_dichotomy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} {W : ℝ} {lam : Finset ι → ℝ} (h : IsFSPFeasible w W lam) (i j : ι) :
    (∀ P ∈ feasiblePatterns w W, lam P = 1 → ¬ (i ∈ P ∧ j ∈ P)) ∨
      (∀ P ∈ feasiblePatterns w W, lam P = 1 → (i ∈ P ↔ j ∈ P)) := by
  obtain ⟨Pi, ⟨_, hiPi, _⟩, huniqi⟩ := h.existsUnique_pattern i
  obtain ⟨Pj, ⟨_, hjPj, _⟩, huniqj⟩ := h.existsUnique_pattern j
  by_cases heq : Pi = Pj
  · refine Or.inr fun P hPf hlamP ↦ ⟨fun hiP ↦ ?_, fun hjP ↦ ?_⟩
    · rw [huniqi P ⟨hPf, hiP, hlamP⟩, heq]; exact hjPj
    · rw [huniqj P ⟨hPf, hjP, hlamP⟩, ← heq]; exact hiPi
  · refine Or.inl fun P hPf hlamP ⟨hiP, hjP⟩ ↦ heq ?_
    rw [← huniqi P ⟨hPf, hiP, hlamP⟩, ← huniqj P ⟨hPf, hjP, hlamP⟩]

/-- Mutual exclusivity of the $0$-branch and $1$-branch conditions on any $\mathrm{F_{SP}}$-feasible
solution `lam`. -/
theorem ryan_foster_branches_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} {W : ℝ} {lam : Finset ι → ℝ} (h : IsFSPFeasible w W lam) (i j : ι) :
    ¬ ((∀ P ∈ feasiblePatterns w W, lam P = 1 → ¬ (i ∈ P ∧ j ∈ P)) ∧
        (∀ P ∈ feasiblePatterns w W, lam P = 1 → (i ∈ P ↔ j ∈ P))) := by
  rintro ⟨h0, h1⟩; obtain ⟨Pi, ⟨hPif, hiPi, hlami⟩, -⟩ := h.existsUnique_pattern i
  exact h0 Pi hPif hlami ⟨hiPi, (h1 Pi hPif hlami).mp hiPi⟩

/-- Objective values of $\mathrm{F_{SP}}$-feasible solutions lying in the $0$-branch for
`(i, j)`. -/
def zeroBranchFeasibleObjSet {ι : Type*} [Fintype ι] [LinearOrder ι]
    (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (i j : ι) : Set ℝ :=
  {v : ℝ | ∃ lam, IsFSPFeasible w W lam ∧
    (∀ P ∈ feasiblePatterns w W, lam P = 1 → ¬ (i ∈ P ∧ j ∈ P)) ∧ fspObj α w W d lam = v}

/-- Membership characterization for `zeroBranchFeasibleObjSet`. -/
@[simp, grind =]
theorem mem_zeroBranchFeasibleObjSet_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ) (i j : ι) (v : ℝ) :
    v ∈ zeroBranchFeasibleObjSet α w W d i j ↔ ∃ lam, IsFSPFeasible w W lam ∧
      (∀ P ∈ feasiblePatterns w W, lam P = 1 → ¬ (i ∈ P ∧ j ∈ P)) ∧
      fspObj α w W d lam = v := Iff.rfl

/-- Exact Branch-and-Price decomposition of `fspFeasibleObjSet` into the $0$-branch objective set
and the $+d_{ij}$-shifted `fspFeasibleObjSet` on `MergedItem ι i j`. -/
theorem fspFeasibleObjSet_eq_zeroBranch_union_merged {ι : Type*} [Fintype ι] [LinearOrder ι]
    (α : ℝ) (w : ι → ℝ) (W : ℝ) {d : ι → ι → ℝ} (hd : ∀ a b : ι, d a b = d b a)
    {i j : ι} (hij : i < j) :
    fspFeasibleObjSet α w W d = zeroBranchFeasibleObjSet α w W d i j ∪
      ((· + d i j) '' fspFeasibleObjSet α (mergedWeight w i j) W (mergedDissim d i j)) := by
  ext v; simp only [mem_fspFeasibleObjSet_iff, Set.mem_union, mem_zeroBranchFeasibleObjSet_iff,
    Set.mem_image]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    rcases ryan_foster_branching_dichotomy hlam i j with h0 | h1
    · exact Or.inl ⟨lam, hlam, h0, rfl⟩
    · obtain ⟨hpart1, hobj_sub⟩ := oneBranch_part_and_obj α d hlam h1
      obtain ⟨_, hbin⟩ := (isFSPFeasible_iff w W lam).mp hlam
      have hfeasM := isFSPFeasible_mergePatternFlow (ne_of_lt hij) hpart1
        (fun P hP ↦ hbin P (mem_oneBranchPatterns_iff.mp hP).1)
      refine Or.inr ⟨fspObj α (mergedWeight w i j) W (mergedDissim d i j)
        (mergePatternFlow w W i j lam), ⟨mergePatternFlow w W i j lam, by convert hfeasM, rfl⟩, ?_⟩
      rw [hobj_sub, sum_oneBranchPatterns_patternCost_eq α hd hij hpart1]
  · rintro (⟨lam, hlam, -, rfl⟩ | ⟨_, ⟨lamM, hM, rfl⟩, rfl⟩)
    · exact ⟨lam, hlam, rfl⟩
    · have hM' : IsFSPFeasible (mergedWeight w i j) W lamM := by convert hM
      exact ⟨unmergePatternFlow i j lamM,
        (isFSPFeasible_unmergePatternFlow (ne_of_lt hij) hM').1,
        fspObj_unmergePatternFlow α hd hij hM'⟩

end BranchingDichotomy

/-! ### Optimality percentage gap bounds and unified 11-model equivalence -/

section OptimalityGap

/-- Percentage optimality gap `100 * (ub - lb) / |ub|`. -/
noncomputable def percentGap (ub lb : ℝ) : ℝ := 100 * (ub - lb) / |ub|

/-- Definitional unfolding of `percentGap`. -/
theorem percentGap_def (ub lb : ℝ) : percentGap ub lb = 100 * (ub - lb) / |ub| := rfl

/-- When `ub = lb`, `percentGap ub ub` vanishes. -/
@[simp, grind =]
theorem percentGap_self (ub : ℝ) : percentGap ub ub = 0 := by simp [percentGap_def]

/-- Whenever `lb ≤ ub`, `percentGap ub lb` is nonnegative. -/
theorem percentGap_nonneg {ub lb : ℝ} (hle : lb ≤ ub) : 0 ≤ percentGap ub lb :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (abs_nonneg ub)

/-- When `0 ≤ lb`, `lb ≤ ub`, and `0 < ub`, `percentGap ub lb` lies in `[0, 100]`. -/
theorem percentGap_mem_Icc_of_nonneg_lb {ub lb : ℝ} (hlb : 0 ≤ lb) (hle : lb ≤ ub)
    (hub : 0 < ub) : 0 ≤ percentGap ub lb ∧ percentGap ub lb ≤ 100 := by
  refine ⟨percentGap_nonneg hle, ?_⟩
  rw [percentGap_def, abs_of_pos hub, div_le_iff₀ hub]; linarith

/-- For `0 < ub`, `percentGap ub lb` strictly exceeds `100` iff `lb < 0`. -/
theorem gt_hundred_percentGap_iff_neg_lb {ub lb : ℝ} (hub : 0 < ub) :
    100 < percentGap ub lb ↔ lb < 0 := by
  rw [percentGap_def, abs_of_pos hub, lt_div_iff₀ hub]; constructor <;> intro h <;> linarith

/-- On nonnegative-dissimilarity instances (`0 ≤ α` and `0 ≤ d i j` for `i < j`), the Master
Problem objective of any nonnegative vector `lam` on `cols` yields `percentGap ub lb ∈ [0, 100]`. -/
theorem percentGap_sigma_plus_mem_Icc {ι : Type*} [LinearOrder ι]
    {α ub : ℝ} {d : ι → ι → ℝ} {cols : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hα : 0 ≤ α) (hd : ∀ i j : ι, i < j → 0 ≤ d i j) (hnonneg : ∀ P ∈ cols, 0 ≤ lam P)
    (hle : ∑ P ∈ cols, patternCost α d P * lam P ≤ ub) (hub : 0 < ub) :
    0 ≤ percentGap ub (∑ P ∈ cols, patternCost α d P * lam P) ∧
      percentGap ub (∑ P ∈ cols, patternCost α d P * lam P) ≤ 100 :=
  percentGap_mem_Icc_of_nonneg_lb
    (Finset.sum_nonneg fun P hP ↦ mul_nonneg (patternCost_nonneg P hα hd) (hnonneg P hP)) hle hub

/-- Concrete negative-bound witness (`lb < 0 < ub`) with `percentGap 10 (-5) = 150 > 100`. -/
theorem exists_sigma_minus_percentGap_gt_hundred :
    ∃ ub lb : ℝ, lb < 0 ∧ 0 < ub ∧ percentGap ub lb = 150 ∧ 100 < percentGap ub lb := by
  refine ⟨10, -5, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num [percentGap_def]

end OptimalityGap

section UnifiedEquivalence
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Grand unified equivalence of all eleven linear and set-partitioning formulations of the
Quadratic Bin Packing Problem with $\mathrm{F_{QP}}$ under `0 < w i`, `0 ≤ α`, and symmetric `d`. -/
theorem qbpp_all_formulations_optVal_eq (α : ℝ) (w : ι → ℝ) (W : ℝ) (d : ι → ι → ℝ)
    (hw : ∀ i : ι, 0 < w i) (hα : 0 ≤ α) (hd : ∀ i j : ι, d i j = d j i) :
    ffgwOptVal α w W d = fqpOptVal α w W d ∧ ffgwReducedOptVal α w W d = fqpOptVal α w W d ∧
    ffgwSBOptVal α w W d = fqpOptVal α w W d ∧ fefgwOptVal α w W d = fqpOptVal α w W d ∧
    f2aOptVal α w W d = fqpOptVal α w W d ∧ f2aReducedOptVal α w W d = fqpOptVal α w W d ∧
    f2aSBOptVal α w W d = fqpOptVal α w W d ∧ fe2aOptVal α w W d = fqpOptVal α w W d ∧
    frOptVal α w W d = fqpOptVal α w W d ∧ ferOptVal α w W d = fqpOptVal α w W d ∧
    fspOptVal α w W d = fqpOptVal α w W d :=
  ⟨ffgwOptVal_eq_fqpOptVal α w W d, ffgwReducedOptVal_eq_fqpOptVal α w W d,
   ffgwSBOptVal_eq_fqpOptVal α w W d hw hα, fefgwOptVal_eq_fqpOptVal α w W d hw hα hd,
   f2aOptVal_eq_fqpOptVal α w W d, f2aReducedOptVal_eq_fqpOptVal α w W d,
   f2aSBOptVal_eq_fqpOptVal α w W d hw hα, fe2aOptVal_eq_fqpOptVal α w W d hw hα,
   frOptVal_eq_fqpOptVal α w W d hw hα, ferOptVal_eq_fqpOptVal α w W d hw hα,
   fspOptVal_eq_fqpOptVal α w W d hw hα⟩

end UnifiedEquivalence

/-! ### Non-degenerate four-item mixed-sign benchmark on `Fin 4` -/

section BenchmarkFin4

/-- Four-item positive weights `(3, 2, 2, 2)` on `Fin 4`. -/
def fin4Weight (i : Fin 4) : ℝ := if i = 0 then 3 else 2

/-- Bin capacity `W = 5` on `Fin 4` (every item fits, while total weight is `9 > 5`). -/
def fin4Cap : ℝ := 5

/-- Positive bin usage cost `α = 4` on `Fin 4`. -/
def fin4Alpha : ℝ := 4

/-- Symmetric mixed-sign dissimilarity matrix on `Fin 4`. -/
def fin4Dissim (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -2
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -1
  else if (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ j = 0) then 3
  else if (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ j = 1) then 2 else 0

/-- Optimal symmetry-broken assignment packing `{0, 1}` in bin `0` and `{2, 3}` in bin `2`. -/
def fin4Assign (i k : Fin 4) : ℝ :=
  if ((i = 0 ∨ i = 1) ∧ k = 0) ∨ ((i = 2 ∨ i = 3) ∧ k = 2) then 1 else 0

/-- Fractional set-partitioning vector assigning `1 / 2` to `{0, 1}`, `{0, 2}`, `{1, 2}` and `1`
to `{3}`. -/
noncomputable def fin4FracLam (P : Finset (Fin 4)) : ℝ :=
  if P = {0, 1} ∨ P = {0, 2} ∨ P = {1, 2} then 1 / 2 else if P = {3} then 1 else 0

private theorem sum_fin4 (f : Fin 4 → ℝ) : ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [(by decide : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3}), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private theorem sum_gt_fin4 (f : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·), f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  rw [sum_fin4, (by decide : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3}),
    (by decide : Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3}),
    (by decide : Finset.univ.filter ((2 : Fin 4) < ·) = {3}),
    (by decide : Finset.univ.filter ((3 : Fin 4) < ·) = ∅),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty]
  ring

/-- Standing domain hypotheses on the `Fin 4` mixed-sign benchmark. -/
theorem fin4_standing_hypotheses :
    (∀ i : Fin 4, 0 < fin4Weight i) ∧ (∀ i : Fin 4, fin4Weight i ≤ fin4Cap) ∧
    fin4Cap < ∑ i : Fin 4, fin4Weight i ∧ 0 < fin4Alpha ∧
    (∀ i j : Fin 4, fin4Dissim i j = fin4Dissim j i) ∧
    fin4Dissim 0 1 < 0 ∧ 0 < fin4Dissim 0 2 :=
  ⟨fun i ↦ by fin_cases i <;> norm_num [fin4Weight],
   fun i ↦ by fin_cases i <;> norm_num [fin4Weight, fin4Cap],
   by rw [sum_fin4]; norm_num [fin4Weight, fin4Cap], by norm_num [fin4Alpha],
   fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [fin4Dissim],
   by norm_num [fin4Dissim], by norm_num [fin4Dissim]⟩

/-- `fin4Assign` is symmetry-broken $\mathrm{F_{QP}}$-feasible with objective value `5`. -/
theorem isFQPSymmFeasible_fin4Assign_and_obj :
    IsFQPSymmFeasible fin4Weight fin4Cap fin4Assign ∧
      fqpObj fin4Alpha fin4Dissim fin4Assign (fun k ↦ fin4Assign k k) = 5 := by
  refine ⟨(isFQPSymmFeasible_iff _ _ _).mpr
    ⟨fun i ↦ by rw [sum_fin4]; fin_cases i <;> norm_num [fin4Assign],
     fun k ↦ by rw [sum_fin4]; fin_cases k <;> norm_num [fin4Weight, fin4Cap, fin4Assign],
     fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [fin4Assign, Optimization.isBinary_iff],
     (isSymmetryBroken_iff _).mpr
       ⟨fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [fin4Assign],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;>
          norm_num [fin4Assign]⟩⟩, ?_⟩
  rw [fqpObj_eq_sum_pairs, sum_fin4, sum_gt_fin4]
  simp only [sum_fin4]; norm_num [fin4Alpha, fin4Dissim, fin4Assign]

private theorem five_le_fqpObj_of_fin4_isFQPFeasible {x : Fin 4 → Fin 4 → ℝ} {y : Fin 4 → ℝ}
    (h : IsFQPFeasible fin4Weight fin4Cap x y) : 5 ≤ fqpObj fin4Alpha fin4Dissim x y := by
  have htot : 9 ≤ 5 * (y 0 + y 1 + y 2 + y 3) := by
    have hsum_cap := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) ↦
      h.capacity_le k
    rw [Finset.sum_comm] at hsum_cap
    have hlhs : (∑ i : Fin 4, ∑ k : Fin 4, fin4Weight i * x i k) = 9 := by
      have hrow : ∀ i : Fin 4, ∑ k : Fin 4, fin4Weight i * x i k = fin4Weight i := fun i ↦ by
        rw [← Finset.mul_sum, h.sum_assign_eq_one i, mul_one]
      rw [Finset.sum_congr rfl fun i _ ↦ hrow i, sum_fin4]; norm_num [fin4Weight]
    rw [hlhs, ← Finset.mul_sum, sum_fin4] at hsum_cap
    norm_num [fin4Cap] at hsum_cap; exact hsum_cap
  have hy_two : 2 ≤ y 0 + y 1 + y 2 + y 3 := by
    rcases (Optimization.isBinary_iff _).mp (h.bin_isBinary 0) with hy0 | hy0 <;>
      rcases (Optimization.isBinary_iff _).mp (h.bin_isBinary 1) with hy1 | hy1 <;>
      rcases (Optimization.isBinary_iff _).mp (h.bin_isBinary 2) with hy2 | hy2 <;>
      rcases (Optimization.isBinary_iff _).mp (h.bin_isBinary 3) with hy3 | hy3 <;> linarith
  have hp : ∀ i j : Fin 4, 0 ≤ ∑ k : Fin 4, x i k * x j k ∧ ∑ k : Fin 4, x i k * x j k ≤ 1 :=
    fun i j ↦ ⟨Finset.sum_nonneg fun k _ ↦
        mul_nonneg (h.assign_isBinary i k).nonneg (h.assign_isBinary j k).nonneg,
      (Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (h.assign_isBinary i k).nonneg
        (h.assign_isBinary j k).le_one).trans_eq (h.sum_assign_eq_one i)⟩
  obtain ⟨_, hu01⟩ := hp 0 1; obtain ⟨hl02, _⟩ := hp 0 2; obtain ⟨hl03, _⟩ := hp 0 3
  obtain ⟨hl12, _⟩ := hp 1 2; obtain ⟨hl13, _⟩ := hp 1 3; obtain ⟨_, hu23⟩ := hp 2 3
  rw [fqpObj_eq_sum_pairs, sum_fin4, sum_gt_fin4]; norm_num [fin4Alpha, fin4Dissim]; linarith

/-- On the four-item mixed-sign benchmark, `fqpOptVal` and all eleven reformulations equal `5`. -/
theorem fin4_all_optVal_eq_five :
    fqpOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    ffgwOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    ffgwReducedOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    ffgwSBOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    fefgwOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    f2aOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    f2aReducedOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    f2aSBOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    fe2aOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    frOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    ferOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 ∧
    fspOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 := by
  obtain ⟨hw, _, _, hα_pos, hd, _, _⟩ := fin4_standing_hypotheses
  obtain ⟨hsymm, hobj5⟩ := isFQPSymmFeasible_fin4Assign_and_obj
  have hfqp : fqpOptVal fin4Alpha fin4Weight fin4Cap fin4Dissim = 5 := by
    rw [fqpOptVal_def]
    refine le_antisymm
      (csInf_le (bddBelow_fqpFeasibleObjSet _ _ _ _) ((mem_fqpFeasibleObjSet_iff _ _ _ _ _).mpr
        ⟨fin4Assign, fun k ↦ fin4Assign k k, hsymm.isFQPFeasible, hobj5⟩))
      (le_csInf ⟨5, (mem_fqpFeasibleObjSet_iff _ _ _ _ _).mpr
        ⟨fin4Assign, fun k ↦ fin4Assign k k, hsymm.isFQPFeasible, hobj5⟩⟩ fun _ hmem ↦ by
          obtain ⟨x, y, hxy, rfl⟩ := (mem_fqpFeasibleObjSet_iff _ _ _ _ _).mp hmem
          exact five_le_fqpObj_of_fin4_isFQPFeasible hxy)
  rcases qbpp_all_formulations_optVal_eq fin4Alpha fin4Weight fin4Cap fin4Dissim
    hw (le_of_lt hα_pos) hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨hfqp, h1.trans hfqp, h2.trans hfqp, h3.trans hfqp, h4.trans hfqp, h5.trans hfqp,
    h6.trans hfqp, h7.trans hfqp, h8.trans hfqp, h9.trans hfqp, h10.trans hfqp, h11.trans hfqp⟩

/-- `fin4FracLam` is a nonnegative partitioning Master Problem vector on
`nonemptyPatterns fin4Weight fin4Cap` with fractional pair co-occurrence `1 / 2` on `(0, 1)`. -/
theorem fin4FracLam_fractional_pair :
    (∀ P ∈ nonemptyPatterns fin4Weight fin4Cap, P.Nonempty) ∧
    (∀ i : Fin 4, ∑ P ∈ (nonemptyPatterns fin4Weight fin4Cap).filter (i ∈ ·), fin4FracLam P = 1) ∧
    (∀ P ∈ nonemptyPatterns fin4Weight fin4Cap, 0 ≤ fin4FracLam P) ∧
    pairCooccurrence (nonemptyPatterns fin4Weight fin4Cap) fin4FracLam 0 1 = 1 / 2 ∧
    0 < pairCooccurrence (nonemptyPatterns fin4Weight fin4Cap) fin4FracLam 0 1 ∧
    pairCooccurrence (nonemptyPatterns fin4Weight fin4Cap) fin4FracLam 0 1 < 1 := by
  let A : Finset (Finset (Fin 4)) := {({0, 1} : Finset (Fin 4)), {0, 2}, {1, 2}, {3}}
  have hsupp_sub : A ⊆ nonemptyPatterns fin4Weight fin4Cap := by
    intro P hP; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> rw [mem_nonemptyPatterns_iff]
    · rw [Finset.sum_pair (by decide)]; exact ⟨⟨0, by simp⟩, by norm_num [fin4Weight, fin4Cap]⟩
    · rw [Finset.sum_pair (by decide)]; exact ⟨⟨0, by simp⟩, by norm_num [fin4Weight, fin4Cap]⟩
    · rw [Finset.sum_pair (by decide)]; exact ⟨⟨1, by simp⟩, by norm_num [fin4Weight, fin4Cap]⟩
    · rw [Finset.sum_singleton]; exact ⟨⟨3, by simp⟩, by norm_num [fin4Weight, fin4Cap]⟩
  have hzero : ∀ P ∉ A, fin4FracLam P = 0 := fun P hnot ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; simp [fin4FracLam, hnot]
  have hv01 : fin4FracLam {0, 1} = 1 / 2 := by simp [fin4FracLam]
  have hv02 : fin4FracLam {0, 2} = 1 / 2 := by simp [fin4FracLam]
  have hv12 : fin4FracLam {1, 2} = 1 / 2 := by simp [fin4FracLam]
  have hv3 : fin4FracLam {3} = 1 := by
    rw [fin4FracLam, ite_eq_right_iff.mpr (by decide)]; simp
  have hpart : ∀ i : Fin 4,
      ∑ P ∈ (nonemptyPatterns fin4Weight fin4Cap).filter (i ∈ ·), fin4FracLam P = 1 := fun i ↦ by
    rw [← Finset.sum_subset (Finset.filter_subset_filter (i ∈ ·) hsupp_sub)]
    · rw [Finset.sum_filter]
      have hA_sum : ∀ g : Finset (Fin 4) → ℝ,
          ∑ P ∈ A, g P = g {0, 1} + g {0, 2} + g {1, 2} + g {3} := fun g ↦ by
        dsimp only [A]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]; ring
      rw [hA_sum, hv01, hv02, hv12, hv3]; fin_cases i
      · rw [ite_eq_left_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
          ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]; norm_num
      · rw [ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
          ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]; norm_num
      · rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
          ite_eq_left_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]; norm_num
      · rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
          ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide)]; norm_num
    · exact fun P hP hnot ↦
        hzero P fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hP).2⟩)
  have hnonneg : ∀ P ∈ nonemptyPatterns fin4Weight fin4Cap, 0 ≤ fin4FracLam P := fun P _ ↦ by
    unfold fin4FracLam; split_ifs <;> norm_num
  have hco : pairCooccurrence (nonemptyPatterns fin4Weight fin4Cap) fin4FracLam 0 1 = 1 / 2 := by
    rw [pairCooccurrence_def, Finset.sum_eq_single ({0, 1} : Finset (Fin 4))]
    · exact hv01
    · intro P hP hne; obtain ⟨_, h0P, h1P⟩ := Finset.mem_filter.mp hP
      have hn02 : P ≠ {0, 2} := fun h ↦ by subst h; revert h1P; decide
      have hn12 : P ≠ {1, 2} := fun h ↦ by subst h; revert h0P; decide
      have hn3 : P ≠ {3} := fun h ↦ by subst h; revert h0P; decide
      exact hzero P (by simp [A, hne, hn02, hn12, hn3])
    · exact fun hnot ↦
        (hnot (Finset.mem_filter.mpr ⟨hsupp_sub (by simp [A]), by decide, by decide⟩)).elim
  exact ⟨fun P hP ↦ (mem_nonemptyPatterns_iff.mp hP).1, hpart, hnonneg, hco,
    by linarith, by linarith⟩

end BenchmarkFin4

end Papers.arxiv_2604_03078
