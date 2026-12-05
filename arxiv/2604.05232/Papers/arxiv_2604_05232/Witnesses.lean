module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Thiago A. de Queiroz,
   Rafael C. S. Schouery, "Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A
   new state-of-the-art solver", arXiv:2604.05232, https://arxiv.org/abs/2604.05232. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2604_05232.CoreDPAndBounds
public import Papers.arxiv_2604_05232.DivisibilityAndMultiplicity
public import Papers.arxiv_2604_05232.DominanceItemSkipping
public import Papers.arxiv_2604_05232.FixingByDominance
public import Papers.arxiv_2604_05232.SurrogateRelaxation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses and Formalization-Note Counterexamples

This module provides:
1. Unconditional, non-degenerate joint-hypothesis non-vacuity witnesses on concrete multi-item
   BKP instances (`n ≥ 3`) exercising every major theorem family of the paper:
   * Core-based DP soundness/completeness and binary decomposition (`Remark 2`).
   * Linear relaxation and Dembo–Hammer weak upper bound (`Sections 3.1–3.2`).
   * Divisibility bounds chain (`Lemma 1`, `Theorem 2`, unlabeled `Corollary`, `Theorem 4`),
     strictly demonstrating GCD-driven fixing of `u_h = 0`.
   * Multiplicity reduction (`Theorem 5`, `Corollary 6`).
   * Surrogate relaxation with cardinality constraints (`Section 3.4` and `Appendix D`).
   * Fixing-by-dominance (`Lemma 7`, `Theorem 8`, `Lemma 9`, `Lemma 10`, `Lemma 11`).
2. Compiling counterexample theorems on standard Lean axioms documenting the source-paper
   formalization notes in `README.md`:
   * `paperDet2_counterexample`: refutes eq. (6) (`main.tex:240-246`) under the printed
     determinant typo `det(a₁, a₂, a₃, a₄) = a₁ a₃ - a₂ a₄`, while verifying the corrected
     `det2 a₁ a₂ a₃ a₄ = a₁ a₄ - a₂ a₃`.
   * `dominance_right_literal_counterexample`: refutes the literal prose *"no improved solution
     can be obtained from including one or more copies of `i'`"* in Lemma 9 (`main.tex:408`) when
     elimination occurs via dominance rather than LP/capacity pruning.
   * `dominance_left_literal_counterexample`: refutes the literal prose *"no improved solution
     can be obtained from removing one or more copies of `i'`"* in Lemma 10 (`main.tex:416`) when
     elimination occurs via dominance rather than LP/capacity pruning.
-/

public section

namespace Papers.arxiv_2604_05232

open BKPInstance

/-! ### Part 1: Concrete Non-Degenerate BKP Instances -/

/-- A 4-item sorted BKP instance (`W = 10`, `b = 2`) where GCD divisibility strictly fixes
`u₀ = 0`: `(w, p, d) = (3, 18, 1), (5, 25, 1), (4, 16, 1), (6, 18, 1)` with efficiencies
`6 > 5 > 4 > 3`. -/
@[expose]
def divWitnessInst : BKPInstance 4 where
  weight := ![3, 5, 4, 6]
  profit := ![18, 25, 16, 18]
  avail := ![1, 1, 1, 1]
  capacity := 10
  weight_pos := fun i ↦ by fin_cases i <;> decide

/-- A 3-item BKP instance (`W = 12`) supporting both `k = 2` (Theorem 5) and `k = 3` (Corollary 6)
multiplicity reduction: `(w, p, d) = (2, 7, 3), (4, 14, 2), (6, 21, 1)`. -/
@[expose]
def mrWitnessInst : BKPInstance 3 where
  weight := ![2, 4, 6]
  profit := ![7, 14, 21]
  avail := ![3, 2, 1]
  capacity := 12
  weight_pos := fun i ↦ by fin_cases i <;> decide

/-- A 4-item sorted BKP instance (`W = 10`, `b = 2`) witnessing fixing-by-dominance (Lemmas 7, 9,
10, 11 and Theorem 8): `(w, p, d) = (2, 18, 2), (3, 18, 2), (3, 15, 5), (6, 24, 2)` with
efficiencies `9 > 6 > 5 > 4`. -/
@[expose]
def domWitnessInst : BKPInstance 4 where
  weight := ![2, 3, 3, 6]
  profit := ![18, 18, 15, 24]
  avail := ![2, 2, 5, 2]
  capacity := 10
  weight_pos := fun i ↦ by fin_cases i <;> decide

/-- A 3-item sorted BKP instance (`W = 5`, `b = 1`, `z = 24`) exhibiting the `main.tex:240`
determinant typo: `(w, p, d) = (2, 12, 1), (5, 25, 1), (3, 9, 1)` with efficiencies `6 > 5 > 3`. -/
@[expose]
def detCounterInst : BKPInstance 3 where
  weight := ![2, 5, 3]
  profit := ![12, 25, 9]
  avail := ![1, 1, 1]
  capacity := 5
  weight_pos := fun i ↦ by fin_cases i <;> decide

/-- A 4-item sorted BKP instance (`W = 2`, `b = 1`, `z = 29`) exhibiting the Lemma 9 literal-prose
counterexample: `(w, p, d) = (1, 20, 1), (1, 10, 2), (1, 10, 1), (2, 14, 1)`. -/
@[expose]
def domRightCounterInst : BKPInstance 4 where
  weight := ![1, 1, 1, 2]
  profit := ![20, 10, 10, 14]
  avail := ![1, 2, 1, 1]
  capacity := 2
  weight_pos := fun i ↦ by fin_cases i <;> decide

/-- A 4-item sorted BKP instance (`W = 5`, `b = 2`, `z = 28`) exhibiting the Lemma 10 literal-prose
counterexample: `(w, p, d) = (2, 14, 1), (2, 14, 1), (3, 15, 1), (3, 12, 1)`. -/
@[expose]
def domLeftCounterInst : BKPInstance 4 where
  weight := ![2, 2, 3, 3]
  profit := ![14, 14, 15, 12]
  avail := ![1, 1, 1, 1]
  capacity := 5
  weight_pos := fun i ↦ by fin_cases i <;> decide

/-! ### Part 2: Non-Vacuity Witnesses for Main Theorem Families -/

/-- Exact value of `binaryDecomposition 5` deduced from its public length/element/sum API. -/
private theorem binaryDecomposition_five : binaryDecomposition 5 = [1, 2, 2] := by
  have hlen : (binaryDecomposition 5).length = 3 := by
    rw [binaryDecomposition_length]
    have hlog : Nat.clog 2 6 = 3 := by decide
    exact hlog
  have hlog5 : Nat.log 2 (5 + 1) = 2 := by decide
  have h0 : (binaryDecomposition 5)[0]'(by omega) = 1 :=
    binaryDecomposition_getElem_of_lt_log (by omega) (by omega)
  have h1 : (binaryDecomposition 5)[1]'(by omega) = 2 :=
    binaryDecomposition_getElem_of_lt_log (by omega) (by omega)
  have hsum : (binaryDecomposition 5).sum = 5 := binaryDecomposition_sum 5
  match hL : binaryDecomposition 5 with
  | [a, b, c] =>
    simp only [hL, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons,
      List.sum_nil] at h0 h1 hsum
    have hc : c = 2 := by omega
    rw [h0, h1, hc]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp [hL] at hlen

/-- Exact value of `binaryDecomposition 10` deduced from its public length/element/sum API. -/
private theorem binaryDecomposition_ten : binaryDecomposition 10 = [1, 2, 4, 3] := by
  have hlen : (binaryDecomposition 10).length = 4 := by
    rw [binaryDecomposition_length]
    have hlog : Nat.clog 2 11 = 4 := by decide
    exact hlog
  have hlog10 : Nat.log 2 (10 + 1) = 3 := by decide
  have h0 : (binaryDecomposition 10)[0]'(by omega) = 1 :=
    binaryDecomposition_getElem_of_lt_log (by omega) (by omega)
  have h1 : (binaryDecomposition 10)[1]'(by omega) = 2 :=
    binaryDecomposition_getElem_of_lt_log (by omega) (by omega)
  have h2 : (binaryDecomposition 10)[2]'(by omega) = 4 :=
    binaryDecomposition_getElem_of_lt_log (by omega) (by omega)
  have hsum : (binaryDecomposition 10).sum = 10 := binaryDecomposition_sum 10
  match hL : binaryDecomposition 10 with
  | [a, b, c, d] =>
    simp only [hL, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons,
      List.sum_nil] at h0 h1 h2 hsum
    have hd : d = 3 := by omega
    rw [h0, h1, h2, hd]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [hL] at hlen

/-- Non-vacuity witness for core-based DP (`coreDP_complete`, `coreDP_sound`), binary
decomposition (`Remark 2`), linear relaxation (`lpBreakSol_isFracFeasible`), and Dembo–Hammer
weak upper bound fixing (`weakUpperBoundUnfixed_validUnfixed`). -/
theorem witness_coreDP_and_bounds :
    divWitnessInst.IsSortedByEfficiency ∧
    divWitnessInst.IsBreakItem 2 ∧
    divWitnessInst.IsFracFeasible (divWitnessInst.lpBreakSol 2) ∧
    divWitnessInst.ValidUnfixed 2 43 (divWitnessInst.weakUpperBoundUnfixed 2 43) ∧
    (∀ x, divWitnessInst.IsFeasible x →
      ((divWitnessInst.totalProfit x : ℤ) : WithBot ℤ) ≤
        coreDP divWitnessInst 2 (Equiv.refl (Fin 4)) 4 divWitnessInst.capacity) ∧
    binaryDecomposition 10 = [1, 2, 4, 3] ∧
    (binaryDecomposition 10).sum = 10 := by
  have hsort : divWitnessInst.IsSortedByEfficiency := by
    intro i j hij
    rw [divWitnessInst.efficiency_le_iff]
    fin_cases i <;> fin_cases j <;> simp_all [divWitnessInst] <;> norm_num
  have hbreak : divWitnessInst.IsBreakItem 2 := by
    refine ⟨?_, ?_⟩
    · rw [divWitnessInst.breakWeight_eq_sum, leftItems_eq_filter]
      decide
    · rw [divWitnessInst.breakWeight_eq_sum, leftItems_eq_filter]
      decide
  refine ⟨hsort, hbreak, lpBreakSol_isFracFeasible hbreak,
    weakUpperBoundUnfixed_validUnfixed hsort 2 43, fun x hx ↦ ?_,
    binaryDecomposition_ten, binaryDecomposition_sum 10⟩
  exact coreDP_complete divWitnessInst 2 hbreak.1 (Equiv.refl (Fin 4)) hx

/-- Non-vacuity witness for the complete Section 4.3 divisibility pipeline (`Lemma 1`, `Theorem 2`,
unlabeled `Corollary`, and `Theorem 4`) on `divWitnessInst` (`z = 43`, `u = ![1, 1, 1, 1]`):
both left items `{0, 1}` satisfy `WB(i, 1) ≥ 44 > WB(i, 2)`, GCD tightening strictly drops capacity
from `10` to `9` (`modifiedCapacity = 9 < 10`), `enhancedDivUpperBound = 41 < 44`, and item `0`
is fixed (`u₀ = 0`) without loss of optimality. -/
theorem witness_divisibility_chain :
    let u := divWitnessInst.avail
    divWitnessInst.IsFeasible ![1, 1, 0, 0] ∧
    divWitnessInst.totalProfit ![1, 1, 0, 0] = 43 ∧
    leftOneItems (2 : Fin 4) u = {0, 1} ∧
    divWitnessInst.modifiedCapacity 2 u 0 = 9 ∧
    divWitnessInst.enhancedDivUpperBound 2 u 0 2 < ((43 + 1 : ℕ) : ℝ) ∧
    divWitnessInst.ValidUnfixed 2 43 (fixItem u 0) := by
  dsimp only
  have hsort : divWitnessInst.IsSortedByEfficiency := by
    intro i j hij
    rw [divWitnessInst.efficiency_le_iff]
    fin_cases i <;> fin_cases j <;> simp_all [divWitnessInst] <;> norm_num
  have hfeas : divWitnessInst.IsFeasible ![1, 1, 0, 0] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
    rw [divWitnessInst.totalWeight_eq_sum]
    decide
  have hprof : divWitnessInst.totalProfit ![1, 1, 0, 0] = 43 := by
    rw [divWitnessInst.totalProfit_eq_sum]
    decide
  have hL1 : leftOneItems (2 : Fin 4) divWitnessInst.avail = {0, 1} := by
    ext i
    rw [mem_leftOneItems]
    fin_cases i <;> simp [divWitnessInst]
  have hbw : divWitnessInst.breakWeight 2 = 8 := by
    rw [divWitnessInst.breakWeight_eq_sum, leftItems_eq_filter]
    decide
  have hbp : divWitnessInst.breakProfit 2 = 43 := by
    rw [divWitnessInst.breakProfit_eq_sum, leftItems_eq_filter]
    decide
  have heff2 : divWitnessInst.efficiency 2 = 4 := by
    rw [divWitnessInst.efficiency_eq_div]
    norm_num [divWitnessInst]
  have hwb : ∀ i ∈ leftOneItems (2 : Fin 4) divWitnessInst.avail,
      ((43 + 1 : ℕ) : ℝ) ≤ divWitnessInst.weakUpperBound 2 i 1 ∧
      divWitnessInst.weakUpperBound 2 i 2 < ((43 + 1 : ℕ) : ℝ) := by
    intro i hi
    rw [hL1] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [divWitnessInst.weakUpperBound_eq, divWitnessInst.weakUpperBound_eq,
        divWitnessInst.modProfit_of_lt (by decide : (0 : Fin 4) < 2),
        divWitnessInst.modWeight_of_lt (by decide : (0 : Fin 4) < 2),
        hbw, hbp, heff2]
      norm_num [divWitnessInst]
    · rw [divWitnessInst.weakUpperBound_eq, divWitnessInst.weakUpperBound_eq,
        divWitnessInst.modProfit_of_lt (by decide : (1 : Fin 4) < 2),
        divWitnessInst.modWeight_of_lt (by decide : (1 : Fin 4) < 2),
        hbw, hbp, heff2]
      norm_num [divWitnessInst]
  have hu : divWitnessInst.ValidUnfixed 2 43 divWitnessInst.avail :=
    divWitnessInst.validUnfixed_avail 2 43
  have hcard : ∀ x, divWitnessInst.IsImproved 43 x →
      (leftOneItems (2 : Fin 4) divWitnessInst.avail).card - 1 ≤
        ∑ i ∈ leftOneItems (2 : Fin 4) divWitnessInst.avail,
          (x i - (divWitnessInst.avail i - 1)) :=
    fun _ hx ↦ theorem_I2_pairwise_card_bound hsort hu hwb hx
  have hmodCap : divWitnessInst.modifiedCapacity 2 divWitnessInst.avail 0 = 9 := by
    decide
  have hub : divWitnessInst.enhancedDivUpperBound 2 divWitnessInst.avail 0 2 <
      ((43 + 1 : ℕ) : ℝ) := by
    have hflp : (divWitnessInst.decAvailInstance 0).fixedLeftProfit 2
        (fixLeftOneUnfixed 2 divWitnessInst.avail) = 25 := by decide
    have hflw : (divWitnessInst.decAvailInstance 0).fixedLeftWeight 2
        (fixLeftOneUnfixed 2 divWitnessInst.avail) = 5 := by decide
    change ((divWitnessInst.decAvailInstance 0).fixedLeftProfit 2
        (fixLeftOneUnfixed 2 divWitnessInst.avail) : ℝ) +
      ((divWitnessInst.modifiedCapacity 2 divWitnessInst.avail 0 : ℝ) -
        ((divWitnessInst.decAvailInstance 0).fixedLeftWeight 2
          (fixLeftOneUnfixed 2 divWitnessInst.avail) : ℝ)) *
        divWitnessInst.efficiency 2 < ((43 + 1 : ℕ) : ℝ)
    rw [hflp, hflw, hmodCap, heff2]
    norm_num
  have hg : ∀ i ∈ residualItems (fixLeftOneUnfixed (2 : Fin 4) divWitnessInst.avail),
      divWitnessInst.efficiency i ≤ divWitnessInst.efficiency 2 := by
    intro i hi
    rw [divWitnessInst.efficiency_le_iff]
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · norm_num [divWitnessInst]
    · norm_num [divWitnessInst]
  have h0_mem : (0 : Fin 4) ∈ leftOneItems (2 : Fin 4) divWitnessInst.avail := by
    rw [hL1]; decide
  exact ⟨hfeas, hprof, hL1, hmodCap, hub,
    corollary_enhanced_div_fix hu h0_mem hcard hg hub⟩

/-- Non-vacuity witness for multiplicity reduction (`Theorem 5` with `k = 2` and `Corollary 6`
with `k = 3`) on `mrWitnessInst`. -/
theorem witness_multiplicity_reduction :
    (∀ P : ℕ, (∃ x, mrWitnessInst.IsFeasible x ∧ mrWitnessInst.totalProfit x = P) ↔
      ∃ x', mrWitnessInst.IsMRReducedFeasible 0 1 2 x' ∧
        mrWitnessInst.mrReducedProfit 1 x' = P) ∧
    (∀ P : ℕ, (∃ x, mrWitnessInst.IsFeasible x ∧ mrWitnessInst.totalProfit x = P) ↔
      ∃ x', mrWitnessInst.IsMRReducedFeasible 0 2 3 x' ∧
        mrWitnessInst.mrReducedProfit 2 x' = P) ∧
    mrWitnessInst.IsFeasible ![1, 1, 1] ∧
    mrWitnessInst.totalProfit ![1, 1, 1] = 42 := by
  have h2 := theorem_mr (inst := mrWitnessInst) (i := 0) (i' := 1)
    (by decide) (by decide) (by decide) (by decide)
  have h3 := corollary_mr_generalized (inst := mrWitnessInst) (i := 0) (i' := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfeas : mrWitnessInst.IsFeasible ![1, 1, 1] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
    rw [mrWitnessInst.totalWeight_eq_sum]
    decide
  have hprof : mrWitnessInst.totalProfit ![1, 1, 1] = 42 := by
    rw [mrWitnessInst.totalProfit_eq_sum]
    decide
  refine ⟨fun P ↦ ⟨?_, ?_⟩, fun P ↦ ⟨?_, ?_⟩, hfeas, hprof⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hf, _, hp⟩ := h2.1 x hx
    exact ⟨mrForward 0 1 2 x, hf, hp⟩
  · rintro ⟨xr, hxr, rfl⟩
    obtain ⟨hf, _, hp⟩ := h2.2 xr hxr
    exact ⟨mrWitnessInst.mrBackward 0 1 2 xr (by decide), hf, hp⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hf, _, hp⟩ := h3.1 x hx
    exact ⟨mrForward 0 2 3 x, hf, hp⟩
  · rintro ⟨xr, hxr, rfl⟩
    obtain ⟨hf, _, hp⟩ := h3.2 xr hxr
    exact ⟨mrWitnessInst.mrBackward 0 2 3 xr (by decide), hf, hp⟩

/-- Non-vacuity witness for surrogate relaxation with cardinality constraints (`Section 3.4` and
`Appendix D`: `surrogate_max_valid_relaxation`, `surrogate_split_bound`). -/
theorem witness_surrogate_relaxation :
    divWitnessInst.IsSurrogateFeasible 2 (1 : ℝ) ![1, 1, 0, 0] ∧
    (∀ x, divWitnessInst.IsFeasible x → totalCard x ≤ 2 →
      divWitnessInst.IsSurrogateFeasible 2 (1 : ℝ) x) := by
  have hfeas : divWitnessInst.IsFeasible ![1, 1, 0, 0] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
    rw [divWitnessInst.totalWeight_eq_sum]
    decide
  have hcard : totalCard ![1, 1, 0, 0] ≤ 2 := by
    decide
  exact ⟨surrogate_max_valid_relaxation (μ := 1) (by norm_num) hfeas hcard,
    fun _ hx hc ↦ surrogate_max_valid_relaxation (μ := 1) (by norm_num) hx hc⟩

/-- Concrete witness of `surrogate_split_bound` on `divWitnessInst` (`Γ = 2.5`, `⌊Γ⌋ = 2`,
`⌈Γ⌉ = 3`). -/
theorem witness_surrogate_split_bound :
    ∀ x, divWitnessInst.IsFeasible x →
      (∀ y, divWitnessInst.IsFeasible y → (totalCard y : ℤ) ≤ 2 →
        (divWitnessInst.totalProfit y : ℝ) ≤ 43) →
      (∀ y, divWitnessInst.IsFeasible y → 3 ≤ (totalCard y : ℤ) →
        (divWitnessInst.totalProfit y : ℝ) ≤ 46) →
      (divWitnessInst.totalProfit x : ℝ) ≤ max (43 : ℝ) (46 : ℝ) := by
  intro x hx hK hL
  have hfl : ⌊(5 / 2 : ℝ)⌋ = 2 := Int.floor_eq_iff.mpr (by norm_num)
  have hcl : ⌈(5 / 2 : ℝ)⌉ = 3 := Int.ceil_eq_iff.mpr (by norm_num)
  exact surrogate_split_bound (5 / 2 : ℝ) 43 46
    (by rw [hfl]; exact hK) (by rw [hcl]; exact hL) hx

/-- Non-vacuity witness for Lemma 7 (`lemma_first_iter`) and Lemma 9 (`lemma_dominance_right`) on
`domWitnessInst` (`b = 2, i = 2, i' = 3`). -/
theorem witness_fixing_right_and_dominance :
    let spec : PruningSpec :=
      { capacity := 10, maxWeight := 12, incumbent := 65, eL := some 6, eR := 5,
        eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
    let S : Set DPState := {⟨62, 10⟩, ⟨50, 7⟩}
    (∀ c, 1 ≤ c → c ≤ 5 → ∀ s ∈ S, spec.isEliminated S (s.addCopies domWitnessInst 2 2 c)) ∧
    (∀ k' ≥ 1, ∀ s ∈ S, spec.isEliminated S (s.addCopies domWitnessInst 2 3 k')) := by
  dsimp only
  let spec : PruningSpec :=
    { capacity := 10, maxWeight := 12, incumbent := 65, eL := some 6, eR := 5,
      eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
  let S : Set DPState := {⟨62, 10⟩, ⟨50, 7⟩}
  have heff2 : domWitnessInst.efficiency 2 = 5 := by
    rw [domWitnessInst.efficiency_eq_div]; norm_num [domWitnessInst]
  have heff3 : domWitnessInst.efficiency 3 = 4 := by
    rw [domWitnessInst.efficiency_eq_div]; norm_num [domWitnessInst]
  have hno2 : ∀ s ∈ S, spec.isEliminated S (s.addCopies domWitnessInst 2 2 1) := by
    intro s hs
    rw [spec.isEliminated_iff]
    right
    rw [spec.isPruned_iff]
    rcases hs with rfl | rfl
    · right; left
      simp only [DPState.addCopies_weight,
        domWitnessInst.modWeight_of_ge (by decide : (2 : Fin 4) ≤ 2)]
      norm_num [domWitnessInst, spec]
    · right; right
      have hw : (DPState.addCopies domWitnessInst 2 2 1 ⟨50, 7⟩).weight = 10 := by
        simp only [DPState.addCopies_weight,
          domWitnessInst.modWeight_of_ge (by decide : (2 : Fin 4) ≤ 2)]
        norm_num [domWitnessInst]
      have hp : (DPState.addCopies domWitnessInst 2 2 1 ⟨50, 7⟩).profit = 65 := by
        simp only [DPState.addCopies_profit,
          domWitnessInst.modProfit_of_ge (by decide : (2 : Fin 4) ≤ 2)]
        norm_num [domWitnessInst]
      rw [stateLPBoundOpt_of_le spec.eL spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_lt_coe.mpr (by norm_num [spec])
  have hfirst := lemma_first_iter domWitnessInst 2 2 (spec := spec) (S := S) 5
    (by simp only [show ¬ (2 : Fin 4) < 2 by decide, ↓reduceIte, heff2, spec]; norm_num)
    (fun t ht ↦ by rcases ht with rfl | rfl <;> simp [spec])
    hno2
  have hdomR := lemma_dominance_right domWitnessInst (b := 2) (i := 2) (i' := 3)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [heff3]; norm_num [spec]) (by rw [heff2])
    (fun e he ↦ by cases he; rw [heff2]; norm_num)
    (fun t ht ↦ by rcases ht with rfl | rfl <;> norm_num)
    hno2
  exact ⟨hfirst, hdomR⟩

/-- Non-vacuity witness for Theorem 8 (`theorem_k_iter`) on `domWitnessInst` (`b = 2, i = 2,
ui = 5`), where `binaryDecomposition 5 = [1, 2, 2]`: iteration `0` generates a genuinely new state
`⟨75, 13⟩`, iteration `k = 1` generates no new state, and Theorem 8 skips the remainder bucket
`k' = 2` (`S₃ ⊆ S₁`). -/
theorem witness_theorem_k_iter :
    let spec : PruningSpec :=
      { capacity := 10, maxWeight := 13, incumbent := 56, eL := some 6, eR := 5,
        eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
    let specs : ℕ → PruningSpec := fun _ ↦ spec
    let S₀ : Finset DPState := {⟨60, 10⟩}
    binaryDecomposition 5 = [1, 2, 2] ∧
    spec.isNewState (S₀ : Set DPState) ((⟨60, 10⟩ : DPState).addCopies domWitnessInst 2 2 1) ∧
    (∀ s ∈ binaryIterStates domWitnessInst 2 2 5 specs S₀ 2,
      (specs 2).isEliminated (binaryIterStates domWitnessInst 2 2 5 specs S₀ 2 : Set DPState)
        (s.addCopies domWitnessInst 2 2 2)) ∧
    binaryIterStates domWitnessInst 2 2 5 specs S₀ 3 ⊆
      binaryIterStates domWitnessInst 2 2 5 specs S₀ 1 := by
  dsimp only
  let spec : PruningSpec :=
    { capacity := 10, maxWeight := 13, incumbent := 56, eL := some 6, eR := 5,
      eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
  let specs : ℕ → PruningSpec := fun _ ↦ spec
  let S₀ : Finset DPState := {⟨60, 10⟩}
  have hbd : binaryDecomposition 5 = [1, 2, 2] := binaryDecomposition_five
  have hlen : (binaryDecomposition 5).length = 3 := by rw [hbd]; rfl
  have heff2 : domWitnessInst.efficiency 2 = 5 := by
    rw [domWitnessInst.efficiency_eq_div]; norm_num [domWitnessInst]
  have hnew0 : spec.isNewState (S₀ : Set DPState)
      ((⟨60, 10⟩ : DPState).addCopies domWitnessInst 2 2 1) := by
    rw [spec.isNewState_iff]
    have hw : ((⟨60, 10⟩ : DPState).addCopies domWitnessInst 2 2 1).weight = 13 := by
      simp only [DPState.addCopies_weight,
        domWitnessInst.modWeight_of_ge (by decide : (2 : Fin 4) ≤ 2)]
      norm_num [domWitnessInst]
    have hp : ((⟨60, 10⟩ : DPState).addCopies domWitnessInst 2 2 1).profit = 75 := by
      simp only [DPState.addCopies_profit,
        domWitnessInst.modProfit_of_ge (by decide : (2 : Fin 4) ≤ 2)]
      norm_num [domWitnessInst]
    refine ⟨?_, ?_⟩
    · intro t ht hdom
      have hteq : t = ⟨60, 10⟩ := by simpa [S₀] using ht
      subst hteq
      have h1 := hdom.1
      rw [hp] at h1
      dsimp at h1
      omega
    · rw [spec.not_isPruned_iff]
      refine ⟨by rw [hw]; omega, by rw [hw]; norm_num [spec], ?_⟩
      change ((spec.incumbent + 1 : ℕ) : WithBot ℝ) ≤
        stateLPBoundOpt spec.capacity (some 6) spec.eR _
      rw [stateLPBoundOpt_some_of_gt 6 spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_le_coe.mpr (by norm_num [spec])
  have hS1_sub : ∀ s ∈ binaryIterStates domWitnessInst 2 2 5 specs S₀ 1,
      s = ⟨60, 10⟩ ∨ s = ⟨75, 13⟩ := by
    intro s hs
    rw [binaryIterStates_succ_of_lt (hr := by omega), binaryIterStates_zero] at hs
    have hmem := (PruningSpec.mem_dpExtend_imp hs).2
    rcases hmem with h0 | ⟨t, ht, rfl⟩
    · left; simpa [S₀] using h0
    · right
      have hteq : t = ⟨60, 10⟩ := by simpa [S₀] using ht
      subst hteq
      have hm0 : (binaryDecomposition 5)[0]'(by omega) = 1 := by simp [hbd]
      ext
      · simp [hm0, domWitnessInst]
      · simp [hm0, domWitnessInst]
  have hno1 : ∀ s ∈ binaryIterStates domWitnessInst 2 2 5 specs S₀ 1,
      (specs 1).isEliminated (binaryIterStates domWitnessInst 2 2 5 specs S₀ 1 : Set DPState)
        (s.addCopies domWitnessInst 2 2 ((binaryDecomposition 5)[1]'(by omega))) := by
    intro s hs
    have hm1 : (binaryDecomposition 5)[1]'(by omega) = 2 := by simp [hbd]
    rw [hm1, PruningSpec.isEliminated_iff]
    right
    rw [PruningSpec.isPruned_iff]
    right; left
    rcases hS1_sub s hs with rfl | rfl <;>
      simp [DPState.addCopies_weight, domWitnessInst, specs, spec]
  have hk := theorem_k_iter domWitnessInst 2 2 5 specs S₀
    (fun _ _ ↦ ⟨rfl, le_rfl, le_rfl, le_rfl, fun e he ↦ ⟨e, he, le_rfl⟩⟩)
    (fun _ _ ↦ by
      simp only [show ¬ (2 : Fin 4) < 2 by decide, ↓reduceIte, heff2, specs, spec]
      norm_num)
    (fun s₀ hs₀ ↦ by
      have hteq : s₀ = ⟨60, 10⟩ := by simpa [S₀] using hs₀
      subst hteq
      simp)
    (k := 1) (by omega) hno1 2 (by decide) (by omega)
  have hm2 : (binaryDecomposition 5)[2]'(by omega) = 2 := by simp [hbd]
  rw [hm2] at hk
  exact ⟨hbd, hnew0, hk.1, hk.2⟩

/-- Non-vacuity witness for Lemma 10 (`lemma_dominance_left`) on `domWitnessInst` (`b = 2`, left
items `i' = 0 < i = 1 < b`). -/
theorem witness_dominance_left :
    let spec : PruningSpec :=
      { capacity := 10, maxWeight := 10, incumbent := 46, eL := some 6, eR := 5,
        eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
    let S : Set DPState := {⟨38, 8⟩, ⟨28, 6⟩}
    ∀ k', 1 ≤ k' → k' ≤ 2 → ∀ s ∈ S,
      spec.isEliminated S (s.addCopies domWitnessInst 2 0 k') := by
  dsimp only
  let spec : PruningSpec :=
    { capacity := 10, maxWeight := 10, incumbent := 46, eL := some 6, eR := 5,
      eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
  let S : Set DPState := {⟨38, 8⟩, ⟨28, 6⟩}
  have heff0 : domWitnessInst.efficiency 0 = 9 := by
    rw [domWitnessInst.efficiency_eq_div]; norm_num [domWitnessInst]
  have hno1 : ∀ s ∈ S, spec.isEliminated S (s.addCopies domWitnessInst 2 1 1) := by
    intro s hs
    rw [spec.isEliminated_iff]
    right
    rw [spec.isPruned_iff]
    right; right
    rcases hs with rfl | rfl
    · have hw : (DPState.addCopies domWitnessInst 2 1 1 ⟨38, 8⟩).weight = 5 := by
        simp only [DPState.addCopies_weight,
          domWitnessInst.modWeight_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domWitnessInst]
      have hp : (DPState.addCopies domWitnessInst 2 1 1 ⟨38, 8⟩).profit = 20 := by
        simp only [DPState.addCopies_profit,
          domWitnessInst.modProfit_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domWitnessInst]
      rw [stateLPBoundOpt_of_le spec.eL spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_lt_coe.mpr (by norm_num [spec])
    · have hw : (DPState.addCopies domWitnessInst 2 1 1 ⟨28, 6⟩).weight = 3 := by
        simp only [DPState.addCopies_weight,
          domWitnessInst.modWeight_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domWitnessInst]
      have hp : (DPState.addCopies domWitnessInst 2 1 1 ⟨28, 6⟩).profit = 10 := by
        simp only [DPState.addCopies_profit,
          domWitnessInst.modProfit_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domWitnessInst]
      rw [stateLPBoundOpt_of_le spec.eL spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_lt_coe.mpr (by norm_num [spec])
  exact lemma_dominance_left domWitnessInst (b := 2) (i := 1) (i' := 0)
    (by decide) (by decide) (by decide) (by decide) (spec := spec) (S := S) (e := 6) 2
    rfl (by rw [heff0]; norm_num)
    (fun t ht ↦ by rcases ht with rfl | rfl <;> norm_num [domWitnessInst, spec])
    hno1

/-- Non-vacuity witness for Lemma 11 (`lemma_dominance_right_2`) on `domWitnessInst` (`b = 2,
i = 2, i' = 3`), where `s = ⟨28, 4⟩` is the minimum-weight extendable state in `S` and `i' = 3`
genuinely generates a new state `⟨52, 10⟩`. -/
theorem witness_dominance_right_2 :
    let spec : PruningSpec :=
      { capacity := 10, maxWeight := 10, incumbent := 40, eL := some 6, eR := 5,
        eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
    let S : Set DPState := {⟨28, 4⟩, ⟨48, 8⟩}
    spec.isNewState S ((⟨28, 4⟩ : DPState).addCopies domWitnessInst 2 3 1) ∧
    (⟨28, 4⟩ : DPState).weight + (domWitnessInst.weight 3 : ℤ) -
      (((domWitnessInst.weight 3 / domWitnessInst.weight 2) - 1 : ℕ) : ℤ) *
        (domWitnessInst.weight 2 : ℤ) ≤ (spec.maxWeight : ℤ) := by
  dsimp only
  let spec : PruningSpec :=
    { capacity := 10, maxWeight := 10, incumbent := 40, eL := some 6, eR := 5,
      eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
  let S : Set DPState := {⟨28, 4⟩, ⟨48, 8⟩}
  have heff2 : domWitnessInst.efficiency 2 = 5 := by
    rw [domWitnessInst.efficiency_eq_div]; norm_num [domWitnessInst]
  have heff3 : domWitnessInst.efficiency 3 = 4 := by
    rw [domWitnessInst.efficiency_eq_div]; norm_num [domWitnessInst]
  have hnew3 : spec.isNewState S ((⟨28, 4⟩ : DPState).addCopies domWitnessInst 2 3 1) := by
    rw [spec.isNewState_iff]
    have hw : ((⟨28, 4⟩ : DPState).addCopies domWitnessInst 2 3 1).weight = 10 := by
      simp only [DPState.addCopies_weight,
        domWitnessInst.modWeight_of_ge (by decide : (2 : Fin 4) ≤ 3)]
      norm_num [domWitnessInst]
    have hp : ((⟨28, 4⟩ : DPState).addCopies domWitnessInst 2 3 1).profit = 52 := by
      simp only [DPState.addCopies_profit,
        domWitnessInst.modProfit_of_ge (by decide : (2 : Fin 4) ≤ 3)]
      norm_num [domWitnessInst]
    refine ⟨?_, ?_⟩
    · intro t ht hdom
      rcases ht with rfl | rfl <;> (have h1 := hdom.1; rw [hp] at h1; dsimp at h1; omega)
    · rw [spec.not_isPruned_iff]
      refine ⟨by rw [hw]; omega, by rw [hw]; norm_num [spec], ?_⟩
      rw [stateLPBoundOpt_of_le spec.eL spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_le_coe.mpr (by norm_num [spec])
  have hbound := lemma_dominance_right_2 domWitnessInst (b := 2) (i := 2) (i' := 3)
    (by decide) (by decide) (by decide) (by decide)
    (spec := spec) (S := S)
    (by rw [heff3]; norm_num [spec]) (by rw [heff2])
    (fun e he ↦ by cases he; rw [heff2]; norm_num)
    (fun t ht ↦ by rcases ht with rfl | rfl <;> norm_num)
    (s := ⟨28, 4⟩) (fun t ht _ ↦ by rcases ht with rfl | rfl <;> norm_num)
    ⟨⟨28, 4⟩, Or.inl rfl, hnew3⟩
  exact ⟨hnew3, hbound⟩

/-! ### Part 3: Compiling Counterexamples for Formalization Notes -/

/-- Counterexample for the determinant typo at `main.tex:240` (`arXiv:2604.05232`), which prints
`det(a₁, a₂, a₃, a₄) = a₁ a₃ - a₂ a₄` (`paperDet2`) instead of `a₁ a₄ - a₂ a₃` (`det2`):
on the sorted 3-item instance `detCounterInst` (`W = 5`, `b = 1`, `z = 24`), `x = ![0, 1, 0]` is
an improved feasible solution removing item `0` (`x 0 = 0 < d 0 = 1`), the corrected eq. (6) using
`det2` yields `u₀ = 1` (`ValidUnfixed`), whereas literal eq. (6) using `paperDet2` computes a
negative quotient `⌊310 / (-290)⌋ = -2` (clamped to `u₀ = 0`), violating `ValidUnfixed`. -/
theorem paperDet2_counterexample :
    detCounterInst.IsSortedByEfficiency ∧
    detCounterInst.IsBreakItem 1 ∧
    detCounterInst.IsImproved 24 ![0, 1, 0] ∧
    (![0, 1, 0] : Fin 3 → ℕ) 0 < detCounterInst.avail 0 ∧
    detCounterInst.weakUpperBoundUnfixed 1 24 0 = 1 ∧
    paperDet2 ((24 + 1 : ℤ) - (detCounterInst.breakProfit 1 : ℤ))
        ((detCounterInst.capacity : ℤ) - (detCounterInst.breakWeight 1 : ℤ))
        (detCounterInst.profit 1) (detCounterInst.weight 1) /
      (-paperDet2 (detCounterInst.profit 0) (detCounterInst.weight 0)
        (detCounterInst.profit 1) (detCounterInst.weight 1)) < 0 := by
  have hsort : detCounterInst.IsSortedByEfficiency := by
    intro i j hij
    rw [detCounterInst.efficiency_le_iff]
    fin_cases i <;> fin_cases j <;> simp_all [detCounterInst] <;> norm_num
  have hbreak : detCounterInst.IsBreakItem 1 := by
    refine ⟨?_, ?_⟩
    · rw [detCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
    · rw [detCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
  have himp : detCounterInst.IsImproved 24 ![0, 1, 0] := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> decide, ?_⟩, ?_⟩
    · rw [detCounterInst.totalWeight_eq_sum]; decide
    · rw [detCounterInst.totalProfit_eq_sum]; decide
  have hbw : detCounterInst.breakWeight 1 = 2 := by
    rw [detCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
  have hbp : detCounterInst.breakProfit 1 = 12 := by
    rw [detCounterInst.breakProfit_eq_sum, leftItems_eq_filter]; decide
  have hu0 : detCounterInst.weakUpperBoundUnfixed 1 24 0 = 1 := by
    have hvalid := weakUpperBoundUnfixed_validUnfixed (b := 1) (z := 24) hsort
    have hle1 : detCounterInst.weakUpperBoundUnfixed 1 24 0 ≤ 1 := hvalid.1 0
    have hge1 : detCounterInst.avail 0 - detCounterInst.weakUpperBoundUnfixed 1 24 0 ≤
        (![0, 1, 0] : Fin 3 → ℕ) 0 := (hvalid.2 ![0, 1, 0] himp).1 0 (by decide)
    have hav0 : detCounterInst.avail 0 = 1 := rfl
    have hx0 : (![0, 1, 0] : Fin 3 → ℕ) 0 = 0 := rfl
    omega
  have hpaper_neg :
      paperDet2 ((24 + 1 : ℤ) - (detCounterInst.breakProfit 1 : ℤ))
          ((detCounterInst.capacity : ℤ) - (detCounterInst.breakWeight 1 : ℤ))
          (detCounterInst.profit 1) (detCounterInst.weight 1) /
        (-paperDet2 (detCounterInst.profit 0) (detCounterInst.weight 0)
          (detCounterInst.profit 1) (detCounterInst.weight 1)) < 0 := by
    rw [hbp, hbw, paperDet2_eq, paperDet2_eq]
    norm_num [detCounterInst]
  exact ⟨hsort, hbreak, himp, by decide, hu0, hpaper_neg⟩

/-- Counterexample for the literal wording *"no improved solution can be obtained from including
one or more copies of `i'`"* in Lemma 9 (`lm::dominance_right`, `main.tex:408`, `arXiv:2604.05232`):
on the sorted 4-item instance `domRightCounterInst` (`W = 2`, `b = 1`, `z = 29`) with state set
`S = {⟨20, 1⟩, ⟨30, 2⟩}`, all hypotheses of Lemma 9 hold for `i = 1, i' = 2` (every 1-copy
extension of `S` by `i` is eliminated—by dominance or `maxWeight`—so skipping `i'` leaves
`S_{j'} = S_{j'-1}` and preserves optimality), yet `x = ![1, 0, 1, 0]` is an improved feasible
solution that includes `1` copy of `i' = 2`. -/
theorem dominance_right_literal_counterexample :
    let spec : PruningSpec :=
      { capacity := 2, maxWeight := 2, incumbent := 29, eL := some 20, eR := 10,
        eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
    let S : Set DPState := {⟨20, 1⟩, ⟨30, 2⟩}
    domRightCounterInst.IsSortedByEfficiency ∧
    domRightCounterInst.IsBreakItem 1 ∧
    domRightCounterInst.weight 1 ≤ domRightCounterInst.weight 2 ∧
    domRightCounterInst.profit 2 ≤
      domRightCounterInst.profit 1 * (domRightCounterInst.weight 2 / domRightCounterInst.weight 1) ∧
    (∀ s ∈ S, spec.isEliminated S (s.addCopies domRightCounterInst 1 1 1)) ∧
    (∀ k' ≥ 1, ∀ s ∈ S, spec.isEliminated S (s.addCopies domRightCounterInst 1 2 k')) ∧
    ∃ x : Fin 4 → ℕ, domRightCounterInst.IsImproved 29 x ∧ 1 ≤ x 2 := by
  dsimp only
  let spec : PruningSpec :=
    { capacity := 2, maxWeight := 2, incumbent := 29, eL := some 20, eR := 10,
      eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
  let S : Set DPState := {⟨20, 1⟩, ⟨30, 2⟩}
  have hsort : domRightCounterInst.IsSortedByEfficiency := by
    intro i j hij
    rw [domRightCounterInst.efficiency_le_iff]
    fin_cases i <;> fin_cases j <;> simp_all [domRightCounterInst] <;> norm_num
  have hbreak : domRightCounterInst.IsBreakItem 1 := by
    refine ⟨?_, ?_⟩
    · rw [domRightCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
    · rw [domRightCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
  have heff1 : domRightCounterInst.efficiency 1 = 10 := by
    rw [domRightCounterInst.efficiency_eq_div]; norm_num [domRightCounterInst]
  have heff2 : domRightCounterInst.efficiency 2 = 10 := by
    rw [domRightCounterInst.efficiency_eq_div]; norm_num [domRightCounterInst]
  have hno1 : ∀ s ∈ S, spec.isEliminated S (s.addCopies domRightCounterInst 1 1 1) := by
    intro s hs
    rw [spec.isEliminated_iff]
    rcases hs with rfl | rfl
    · left
      refine ⟨⟨30, 2⟩, Or.inr rfl, ?_⟩
      constructor
      · simp [DPState.addCopies_profit, domRightCounterInst]
      · simp [DPState.addCopies_weight, domRightCounterInst]
    · right
      rw [spec.isPruned_iff]
      right; left
      simp [DPState.addCopies_weight, domRightCounterInst, spec]
  have hdomR := lemma_dominance_right domRightCounterInst (b := 1) (i := 1) (i' := 2)
    (by decide) (by decide) (by decide) (by decide)
    (spec := spec) (S := S)
    (by rw [heff2]) (by rw [heff1])
    (fun e he ↦ by cases he; rw [heff1]; norm_num)
    (fun t ht ↦ by rcases ht with rfl | rfl <;> norm_num)
    hno1
  have himp : domRightCounterInst.IsImproved 29 ![1, 0, 1, 0] := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> decide, ?_⟩, ?_⟩
    · rw [domRightCounterInst.totalWeight_eq_sum]; decide
    · rw [domRightCounterInst.totalProfit_eq_sum]; decide
  exact ⟨hsort, hbreak, by decide, by decide, hno1, hdomR, ⟨![1, 0, 1, 0], himp, by decide⟩⟩

/-- Counterexample for the literal wording *"no improved solution can be obtained from removing
one or more copies of `i'`"* in Lemma 10 (`lm::dominance_left`, `main.tex:416`, `arXiv:2604.05232`):
on the sorted 4-item instance `domLeftCounterInst` (`W = 5`, `b = 2`, `z = 28`) with state set
`S = {⟨28, 4⟩, ⟨43, 7⟩, ⟨29, 5⟩}` (arising after processing `b = 2` and one left item), all
hypotheses of Lemma 10 hold for `i' = 0 < i = 1 < b = 2` (every 1-copy removal of `i` from `S` is
eliminated—by dominance or LP pruning—so skipping `i'` leaves `S_{j'} = S_{j'-1}`), yet
`x = ![0, 1, 1, 0]` is an improved feasible solution that removes `1` copy of `i' = 0`. -/
theorem dominance_left_literal_counterexample :
    let spec : PruningSpec :=
      { capacity := 5, maxWeight := 7, incumbent := 28, eL := some 7, eR := 4,
        eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
    let S : Set DPState := {⟨28, 4⟩, ⟨43, 7⟩, ⟨29, 5⟩}
    domLeftCounterInst.IsSortedByEfficiency ∧
    domLeftCounterInst.IsBreakItem 2 ∧
    domLeftCounterInst.weight 0 ≤ domLeftCounterInst.weight 1 ∧
    domLeftCounterInst.profit 1 ≤ domLeftCounterInst.profit 0 ∧
    (∀ s ∈ S, spec.isEliminated S (s.addCopies domLeftCounterInst 2 1 1)) ∧
    (∀ s ∈ S, spec.isEliminated S (s.addCopies domLeftCounterInst 2 0 1)) ∧
    ∃ x : Fin 4 → ℕ, domLeftCounterInst.IsImproved 28 x ∧ x 0 < domLeftCounterInst.avail 0 := by
  dsimp only
  let spec : PruningSpec :=
    { capacity := 5, maxWeight := 7, incumbent := 28, eL := some 7, eR := 4,
      eR_nonneg := by norm_num, eR_le_eL := fun e he ↦ by cases he; norm_num }
  let S : Set DPState := {⟨28, 4⟩, ⟨43, 7⟩, ⟨29, 5⟩}
  have hsort : domLeftCounterInst.IsSortedByEfficiency := by
    intro i j hij
    rw [domLeftCounterInst.efficiency_le_iff]
    fin_cases i <;> fin_cases j <;> simp_all [domLeftCounterInst] <;> norm_num
  have hbreak : domLeftCounterInst.IsBreakItem 2 := by
    refine ⟨?_, ?_⟩
    · rw [domLeftCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
    · rw [domLeftCounterInst.breakWeight_eq_sum, leftItems_eq_filter]; decide
  have heff0 : domLeftCounterInst.efficiency 0 = 7 := by
    rw [domLeftCounterInst.efficiency_eq_div]; norm_num [domLeftCounterInst]
  have hno1 : ∀ s ∈ S, spec.isEliminated S (s.addCopies domLeftCounterInst 2 1 1) := by
    intro s hs
    rw [spec.isEliminated_iff]
    rcases hs with rfl | rfl | rfl
    · right
      rw [spec.isPruned_iff]
      right; right
      have hw : (DPState.addCopies domLeftCounterInst 2 1 1 ⟨28, 4⟩).weight = 2 := by
        simp only [DPState.addCopies_weight,
          domLeftCounterInst.modWeight_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domLeftCounterInst]
      have hp : (DPState.addCopies domLeftCounterInst 2 1 1 ⟨28, 4⟩).profit = 14 := by
        simp only [DPState.addCopies_profit,
          domLeftCounterInst.modProfit_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domLeftCounterInst]
      rw [stateLPBoundOpt_of_le spec.eL spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_lt_coe.mpr (by norm_num [spec])
    · left
      refine ⟨⟨29, 5⟩, Or.inr (Or.inr rfl), ?_⟩
      constructor
      · simp [DPState.addCopies_profit, domLeftCounterInst]
      · simp [DPState.addCopies_weight, domLeftCounterInst]
    · right
      rw [spec.isPruned_iff]
      right; right
      have hw : (DPState.addCopies domLeftCounterInst 2 1 1 ⟨29, 5⟩).weight = 3 := by
        simp only [DPState.addCopies_weight,
          domLeftCounterInst.modWeight_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domLeftCounterInst]
      have hp : (DPState.addCopies domLeftCounterInst 2 1 1 ⟨29, 5⟩).profit = 15 := by
        simp only [DPState.addCopies_profit,
          domLeftCounterInst.modProfit_of_lt (by decide : (1 : Fin 4) < 2)]
        norm_num [domLeftCounterInst]
      rw [stateLPBoundOpt_of_le spec.eL spec.eR (by rw [hw]; norm_num [spec]), hw, hp]
      exact WithBot.coe_lt_coe.mpr (by norm_num [spec])
  have hdomL := lemma_dominance_left domLeftCounterInst (b := 2) (i := 1) (i' := 0)
    (by decide) (by decide) (by decide) (by decide) (spec := spec) (S := S) (e := 7) 1
    rfl (by rw [heff0])
    (fun t ht ↦ by rcases ht with rfl | rfl | rfl <;> norm_num [domLeftCounterInst, spec])
    hno1 1 le_rfl le_rfl
  have himp : domLeftCounterInst.IsImproved 28 ![0, 1, 1, 0] := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> decide, ?_⟩, ?_⟩
    · rw [domLeftCounterInst.totalWeight_eq_sum]; decide
    · rw [domLeftCounterInst.totalProfit_eq_sum]; decide
  exact ⟨hsort, hbreak, by decide, by decide, hno1, hdomL, ⟨![0, 1, 1, 0], himp, by decide⟩⟩

end Papers.arxiv_2604_05232
