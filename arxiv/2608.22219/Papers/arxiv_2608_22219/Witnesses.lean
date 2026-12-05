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

public import Papers.arxiv_2608_22219.Algorithms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

This module verifies non-degenerate intended-domain witnesses satisfying the joint hypotheses of
all main results of `arXiv:2608.22219`, including exact numerical checks of the paper's worked
examples from Figure 1 (cyclic domain, `n = 4, |C| = 24, r = 6`) and Figure 4 (linear domain,
`n = 4, r = 8, M = 3`), as well as a genuinely non-uniform individual-threshold linear instance.

## Main results

* `fig1_cyclic_transform_eq`, `fig1_cyclic_witness`: exact verification of Figure 1 and joint
  instantiation of Claim 1, Theorem 1, and Corollary 1.
* `cyclic_spread_to_conn_witness`: non-degenerate instantiation of Theorem 1 in the
  Spreading → Connectivity direction (`|C| > n * r`).
* `fig4_linear_transform_eq`, `fig4_linear_witness`: exact verification of Figure 4 and joint
  instantiation of Lemma 1, Theorem 2, and Corollary 2.
* `ind_linear_witness`: non-uniform individual-threshold instantiation of Equation (1) and
  Theorem 3.
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-! ### Figure 1: Cyclic Domain Worked Example (`n = 4, |C| = 24, r = 6`) -/

/-- Initial 4-point cyclic lift `P = (0, 2, 8, 10)` from Figure 1 of `arXiv:2608.22219`. -/
def fig1P : Fin 4 → ℝ := ![0, 2, 8, 10]

/-- Exact verification of Figure 1: `|C'| = 24` and `P' = (0, 7, 13, 20)`. -/
theorem fig1_cyclic_transform_eq :
    cyclicLength' 4 24 6 = 24 ∧
    cyclicTransform 24 6 fig1P = ![0, 7, 13, 20] := by
  constructor
  · rw [cyclicLength'_eq]
    norm_num
  · ext i
    fin_cases i <;> simp [cyclicTransform_eq, fig1P] <;> norm_num

/-- Non-degenerate joint witness on Figure 1 (`n = 4, |C| = 24, r = 6`) instantiating
Claim 1, Theorem 1 (both objectives), and Corollary 1 (`O(n log n)` min-sum solver). -/
theorem fig1_cyclic_witness :
    (∀ obj : Objective,
      optCyclicConn 24 obj (fun i ↦ (fig1P i : AddCircle (24 : ℝ))) 6 =
        (24 / 6 : ℝ) * optCyclicSpread 24 obj
          (fun i ↦ ((![0, 7, 13, 20] : Fin 4 → ℝ) i : AddCircle (24 : ℝ))) 6) ∧
    (∃ Q : Fin 4 → AddCircle (24 : ℝ), ∃ d : Fin 4 → ℝ, ∃ x : AddCircle (24 : ℝ),
      IsCyclicConnFeasible 24 6 Q ∧
      cyclicCost 24 .minSum (fun i ↦ (fig1P i : AddCircle (24 : ℝ))) Q =
        optCyclicConn 24 .minSum (fun i ↦ (fig1P i : AddCircle (24 : ℝ))) 6 ∧
      (∀ i, IsShortestDisp 24 (fig1P i : AddCircle (24 : ℝ)) (Q i) (d i)) ∧
      (∀ i, ¬ arcCrosses 24 (fig1P i : AddCircle (24 : ℝ)) (d i) x)) ∧
    (let Q := (cyclicMinSumConnectivityM (by omega) 24 6 fig1P).eval RealRAMOp.honest
     IsCyclicConnFeasible 24 6 (fun i ↦ (Q i : AddCircle (24 : ℝ))) ∧
     cyclicCostOne 24 (fun i ↦ (fig1P i : AddCircle (24 : ℝ)))
       (fun i ↦ (Q i : AddCircle (24 : ℝ))) =
       optCyclicConn 24 .minSum (fun i ↦ (fig1P i : AddCircle (24 : ℝ))) 6) := by
  have hP_mono : Monotone fig1P := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fig1P] at hab ⊢ <;> norm_num
  have hP_wrap : fig1P ⟨3, by omega⟩ ≤ fig1P ⟨0, by omega⟩ + 24 := by
    simp [fig1P]; norm_num
  have hL : (0 : ℝ) < 24 := by norm_num
  have hr : (0 : ℝ) < 6 := by norm_num
  have hlen' : (24 : ℝ) ≤ (4 : ℕ) * 6 := by norm_num
  obtain ⟨hL', hP'⟩ := fig1_cyclic_transform_eq
  refine ⟨?_, ?_, ?_⟩
  · intro obj
    have hthm := thm_conn_edg_cyclic_conn_to_spread (n := 4) (by omega) hL hr hlen' obj
      hP_mono hP_wrap
    rwa [hL', hP'] at hthm
  · exact claim_not_crossing_origin_conn (n := 4) (by omega) hL hlen' .minSum
      (fun i ↦ (fig1P i : AddCircle (24 : ℝ)))
  · have hcor := cor_cyclic_min_sum_connectivity_nlogn (n := 4) (by omega) hL hr hlen'
      hP_mono hP_wrap
    exact ⟨hcor.1, hcor.2.1⟩

/-- Non-degenerate joint witness for Theorem 1 (Spreading → Connectivity direction) and Claim 1
(Spreading) on a 4-point cycle with `|C| = 30 > 4 * 6 = 24`. -/
theorem cyclic_spread_to_conn_witness :
    let P : Fin 4 → ℝ := ![0, 4, 12, 20]
    (∀ obj : Objective,
      optCyclicSpread 30 obj (fun i ↦ (P i : AddCircle (30 : ℝ))) 6 =
        (30 / 6 : ℝ) * optCyclicConn (cyclicLength' 4 30 6) obj
          (fun i ↦ (cyclicTransform 30 6 P i : AddCircle (cyclicLength' 4 30 6))) 6) ∧
    (∃ Q : Fin 4 → AddCircle (30 : ℝ), ∃ d : Fin 4 → ℝ, ∃ x : AddCircle (30 : ℝ),
      IsCyclicSpreadFeasible 30 6 Q ∧
      cyclicCost 30 .minMax (fun i ↦ (P i : AddCircle (30 : ℝ))) Q =
        optCyclicSpread 30 .minMax (fun i ↦ (P i : AddCircle (30 : ℝ))) 6 ∧
      (∀ i, IsShortestDisp 30 (P i : AddCircle (30 : ℝ)) (Q i) (d i)) ∧
      (∀ i, ¬ arcCrosses 30 (P i : AddCircle (30 : ℝ)) (d i) x)) := by
  dsimp only
  let P : Fin 4 → ℝ := ![0, 4, 12, 20]
  have hP_mono : Monotone P := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢ <;> norm_num
  have hP_wrap : P ⟨3, by omega⟩ ≤ P ⟨0, by omega⟩ + 30 := by simp [P]; norm_num
  have hL : (0 : ℝ) < 30 := by norm_num
  have hr : (0 : ℝ) < 6 := by norm_num
  have hlen : ((4 : ℕ) : ℝ) * 6 ≤ 30 := by norm_num
  refine ⟨fun obj ↦ thm_conn_edg_cyclic_spread_to_conn (by omega) hL hr hlen obj hP_mono hP_wrap,
    claim_not_crossing_origin_spread (by omega) hL hlen .minMax
      (fun i ↦ (P i : AddCircle (30 : ℝ)))⟩

/-! ### Figure 4: Linear Domain Worked Example (`n = 4, r = 8, M = 3`) -/

/-- Initial 4-point linear instance `P = (0, 2, 18, 20)` from Figure 4 of `arXiv:2608.22219`. -/
def fig4P : Fin 4 → ℝ := ![0, 2, 18, 20]

/-- Exact verification of Figure 4: `M = 3` and `P' = (0, 11, 15, 26)`. -/
theorem fig4_linear_transform_eq :
    lineScaleM fig4P 8 = 3 ∧
    lineTransform 3 8 fig4P = ![0, 11, 15, 26] := by
  constructor
  · rw [lineScaleM_eq]
    simp only [Nat.reduceSub, Nat.ofNat_pos, ↓reduceDIte]
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin 3 ↦ lineGap fig4P i / 8) = 2 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro i _
        fin_cases i <;> simp [lineGap_eq, fig4P] <;> norm_num
      · have h1 : lineGap fig4P ⟨1, by omega⟩ / 8 = 2 := by
          simp [lineGap_eq, fig4P]; norm_num
        rw [← h1]
        exact Finset.le_sup' (f := fun i : Fin 3 ↦ lineGap fig4P i / 8) (Finset.mem_univ _)
    rw [hsup]
    norm_num
  · ext i
    fin_cases i <;> simp [lineTransform_eq, fig4P] <;> norm_num

/-- Non-degenerate joint witness on Figure 4 (`n = 4, r = 8, M = 3`) instantiating
Lemma 1, Theorem 2 (both directions and both objectives), and Corollary 2 (`O(n log n)` solver). -/
theorem fig4_linear_witness :
    (∀ obj : Objective,
      optLineConn obj fig4P 8 = 2 * optLineSpread obj (![0, 11, 15, 26] : Fin 4 → ℝ) 8 ∧
      optLineSpread obj fig4P 8 = 2 * optLineConn obj (![0, 11, 15, 26] : Fin 4 → ℝ) 8) ∧
    (∃ Q : Fin 4 → ℝ, IsOrderedLineSpreadFeasible 8 Q ∧
      lineCost .minMax fig4P Q = optLineSpread .minMax fig4P 8 ∧
      ∀ i : Fin 3, 8 ≤ lineGap Q i ∧ lineGap Q i ≤ 16) ∧
    (let Q := (linearMinSumConnectivityM fig4P 8).eval RealRAMOp.honest
     IsOrderedLineConnFeasible 8 Q ∧
     lineCostOne fig4P Q = optLineConn .minSum fig4P 8) := by
  have hP_mono : Monotone fig4P := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fig4P] at hab ⊢ <;> norm_num
  have hr : (0 : ℝ) < 8 := by norm_num
  obtain ⟨hM, hP'⟩ := fig4_linear_transform_eq
  refine ⟨?_, ?_, ?_⟩
  · intro obj
    obtain ⟨_, h1, h2⟩ := thm_conn_edg_line obj hP_mono hr
    rw [hM, hP'] at h1 h2
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨Q, hQ_feas, hQ_opt, hQ_gaps⟩ := lem_bounded_gap_line .minMax hP_mono hr
    refine ⟨Q, hQ_feas, hQ_opt, fun i ↦ ?_⟩
    have hi := hQ_gaps i
    rw [hM] at hi
    norm_num at hi
    exact hi
  · have hcor := cor_linear_min_sum_connectivity_nlogn hP_mono hr
    exact ⟨hcor.1, hcor.2.2.1⟩

/-! ### Non-Uniform Individual-Threshold Linear Witness (Section 5) -/

/-- Non-uniform 3-point individual-threshold witness (`P = (0, 1, 10)`, `r = (2, 4, 6)`)
instantiating Equation (1) and Theorem 3 for both objectives. -/
theorem ind_linear_witness :
    let P : Fin 3 → ℝ := ![0, 1, 10]
    let r : Fin 3 → ℝ := ![2, 4, 6]
    indLineScaleM P r = 14 / 5 ∧
    (∀ obj : Objective,
      optIndLineConn obj P r =
        (9 / 5 : ℝ) * optIndLineSpread obj (indLineTransform (14 / 5) r P) r ∧
      optIndLineSpread obj P r =
        (9 / 5 : ℝ) * optIndLineConn obj (indLineTransform (14 / 5) r P) r) ∧
    (∃ Q : Fin 3 → ℝ, IsIndLineSpreadFeasible r Q ∧
      lineCost .minSum P Q = optIndLineSpread .minSum P r ∧
      ∀ i : Fin 2, consecThreshold r i ≤ lineGap Q i ∧
        lineGap Q i ≤ (9 / 5 : ℝ) * consecThreshold r i) := by
  dsimp only
  let P : Fin 3 → ℝ := ![0, 1, 10]
  let r : Fin 3 → ℝ := ![2, 4, 6]
  have hP_mono : Monotone P := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢
  have hr : ∀ i : Fin 3, 0 < r i := by
    intro i; fin_cases i <;> simp [r]
  have hM : indLineScaleM P r = 14 / 5 := by
    rw [indLineScaleM_eq]
    simp only [Nat.reduceSub, Nat.ofNat_pos, ↓reduceDIte]
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin 2 ↦ lineGap P i / consecThreshold r i) = 9 / 5 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro i _
        fin_cases i <;> simp [lineGap_eq, consecThreshold_eq, P, r] <;> norm_num
      · have h1 : lineGap P ⟨1, by omega⟩ / consecThreshold r ⟨1, by omega⟩ = 9 / 5 := by
          simp [lineGap_eq, consecThreshold_eq, P, r]; norm_num
        rw [← h1]
        exact Finset.le_sup' (f := fun i : Fin 2 ↦ lineGap P i / consecThreshold r i)
          (Finset.mem_univ _)
    rw [hsup]
    norm_num
  refine ⟨hM, ?_, ?_⟩
  · intro obj
    obtain ⟨_, h1, h2⟩ := thm_conn_edg_line_individual obj hP_mono hr
    rw [hM] at h1 h2
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨Q, hQ_feas, hQ_opt, hQ_gaps⟩ := lem_bounded_gap_line_individual .minSum (P := P) hr
    refine ⟨Q, hQ_feas, hQ_opt, fun i ↦ ?_⟩
    have hi := hQ_gaps i
    rw [hM] at hi
    norm_num at hi
    exact hi

end Papers.arxiv_2608_22219
