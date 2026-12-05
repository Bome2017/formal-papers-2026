module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_11203.WalkCut

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Randomized Lower Bound via Yao's Principle (Theorem 3, Section 4)

This module formalizes **Theorem 3 (`thm:lowerbound`)** of `arXiv:2607.11203`: every randomized
algorithm for online graph exploration on cycles (`RandCycleAlg`) has competitive ratio at least
`1 + √2 / (8 + 3√2)`.

The proof applies Yao's principle to the three 4-cycles `Γ₁ = (1, 0, x, 1)`, `Γ₂ = (1, x, 0, 1)`,
and `Γ₃ = (1, x, x, 1)` (Figure 4, `fig:lower-bound`) with `x = 2 + 2√2` and sampling weights
`(p, p, 1 - 2p)` where `p = 2 / (8 + 3√2)`.

## Main results

* `Papers.arxiv_2607_11203.randomized_lower_bound`
* `Papers.arxiv_2607_11203.randomized_lower_bound_isCompetitive`
-/

public section

namespace Papers.arxiv_2607_11203

universe u

open scoped ENNReal

/-- Parameter `x = 2 + 2√2` in the Yao distribution of Theorem `thm:lowerbound`. -/
private noncomputable def yaoX : ℝ := 2 + 2 * Real.sqrt 2

private theorem yaoX_gt_two : 2 < yaoX := by
  unfold yaoX
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem yaoX_nonneg : 0 ≤ yaoX := by linarith [yaoX_gt_two]

/-- Probability `p = 2 / (8 + 3√2)` assigned to `Γ₁` and `Γ₂` in Theorem `thm:lowerbound`. -/
private noncomputable def yaoP : ℝ := 2 / (8 + 3 * Real.sqrt 2)

private theorem yaoP_pos : 0 < yaoP := by
  unfold yaoP
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private theorem yaoP_two_lt_one : 2 * yaoP < 1 := by
  unfold yaoP
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd : 0 < 8 + 3 * Real.sqrt 2 := by positivity
  rw [mul_div_assoc', div_lt_one hd]
  linarith

/-- Cycle `Γ₁ = (1, 0, x, 1)` from Figure 4 (`fig:lower-bound`) of `arXiv:2607.11203`. -/
private noncomputable abbrev yaoCycle1 : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := 4) (by omega)
    (fun i : Fin 4 ↦ match i.val with | 0 => 1 | 1 => 0 | 2 => yaoX | _ => 1)
    (fun i ↦ by fin_cases i <;> simp [yaoX_nonneg])

/-- Cycle `Γ₂ = (1, x, 0, 1)` from Figure 4 (`fig:lower-bound`) of `arXiv:2607.11203`. -/
private noncomputable abbrev yaoCycle2 : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := 4) (by omega)
    (fun i : Fin 4 ↦ match i.val with | 0 => 1 | 1 => yaoX | 2 => 0 | _ => 1)
    (fun i ↦ by fin_cases i <;> simp [yaoX_nonneg])

/-- Cycle `Γ₃ = (1, x, x, 1)` from Figure 4 (`fig:lower-bound`) of `arXiv:2607.11203`. -/
private noncomputable abbrev yaoCycle3 : WeightedCycle :=
  WeightedCycle.ofEdgeWeights (n := 4) (by omega)
    (fun i : Fin 4 ↦ match i.val with | 0 => 1 | 1 => yaoX | 2 => yaoX | _ => 1)
    (fun i ↦ by fin_cases i <;> simp [yaoX_nonneg])

private theorem yaoCycle1_start : yaoCycle1.start = ⟨0, by decide⟩ := rfl
private theorem yaoCycle2_start : yaoCycle2.start = ⟨0, by decide⟩ := rfl
private theorem yaoCycle3_start : yaoCycle3.start = ⟨0, by decide⟩ := rfl

private theorem sum_fin_four {Γ : WeightedCycle} (hn : Γ.numVertices = 4)
    (f : Fin Γ.numVertices → ℝ) :
    ∑ i : Fin Γ.numVertices, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  have heq : (Finset.univ : Finset (Fin Γ.numVertices)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    have := i.isLt; omega
  rw [heq]
  simp [Finset.sum_insert, Fin.ext_iff]
  ring

private theorem yaoCycle1_weights :
    yaoCycle1.edgeWeight ⟨0, by decide⟩ = 1 ∧
    yaoCycle1.edgeWeight ⟨1, by decide⟩ = 0 ∧
    yaoCycle1.edgeWeight ⟨2, by decide⟩ = yaoX ∧
    yaoCycle1.edgeWeight ⟨3, by decide⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact WeightedCycle.edgeWeight_ofEdgeWeights (n := 4) (by omega) _ _ _

private theorem yaoCycle2_weights :
    yaoCycle2.edgeWeight ⟨0, by decide⟩ = 1 ∧
    yaoCycle2.edgeWeight ⟨1, by decide⟩ = yaoX ∧
    yaoCycle2.edgeWeight ⟨2, by decide⟩ = 0 ∧
    yaoCycle2.edgeWeight ⟨3, by decide⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact WeightedCycle.edgeWeight_ofEdgeWeights (n := 4) (by omega) _ _ _

private theorem yaoCycle3_weights :
    yaoCycle3.edgeWeight ⟨0, by decide⟩ = 1 ∧
    yaoCycle3.edgeWeight ⟨1, by decide⟩ = yaoX ∧
    yaoCycle3.edgeWeight ⟨2, by decide⟩ = yaoX ∧
    yaoCycle3.edgeWeight ⟨3, by decide⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact WeightedCycle.edgeWeight_ofEdgeWeights (n := 4) (by omega) _ _ _

private theorem opt_yaoCycle1 : yaoCycle1.opt = 4 := by
  have htot : yaoCycle1.totalWeight = 2 + yaoX := by
    rw [yaoCycle1, WeightedCycle.totalWeight_ofEdgeWeights]
    simp [Fin.sum_univ_four]; ring
  have hmax : yaoCycle1.maxEdgeWeight = yaoX := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i; fin_cases i
      · rw [yaoCycle1_weights.1]; linarith [yaoX_gt_two]
      · rw [yaoCycle1_weights.2.1]; linarith [yaoX_gt_two]
      · rw [yaoCycle1_weights.2.2.1]
      · rw [yaoCycle1_weights.2.2.2]; linarith [yaoX_gt_two]
    · have := yaoCycle1.edgeWeight_le_maxEdgeWeight ⟨2, by decide⟩
      rw [yaoCycle1_weights.2.2.1] at this; exact this
  rw [yaoCycle1.opt_eq_min, htot, hmax]
  have hx := yaoX_gt_two
  rw [min_eq_right (by linarith)]; ring

private theorem opt_yaoCycle2 : yaoCycle2.opt = 4 := by
  have htot : yaoCycle2.totalWeight = 2 + yaoX := by
    rw [yaoCycle2, WeightedCycle.totalWeight_ofEdgeWeights]
    simp [Fin.sum_univ_four]; ring
  have hmax : yaoCycle2.maxEdgeWeight = yaoX := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i; fin_cases i
      · rw [yaoCycle2_weights.1]; linarith [yaoX_gt_two]
      · rw [yaoCycle2_weights.2.1]
      · rw [yaoCycle2_weights.2.2.1]; linarith [yaoX_gt_two]
      · rw [yaoCycle2_weights.2.2.2]; linarith [yaoX_gt_two]
    · have := yaoCycle2.edgeWeight_le_maxEdgeWeight ⟨1, by decide⟩
      rw [yaoCycle2_weights.2.1] at this; exact this
  rw [yaoCycle2.opt_eq_min, htot, hmax]
  have hx := yaoX_gt_two
  rw [min_eq_right (by linarith)]; ring

private theorem opt_yaoCycle3 : yaoCycle3.opt = 2 + 2 * yaoX := by
  have htot : yaoCycle3.totalWeight = 2 + 2 * yaoX := by
    rw [yaoCycle3, WeightedCycle.totalWeight_ofEdgeWeights]
    simp [Fin.sum_univ_four]; ring
  have hmax : yaoCycle3.maxEdgeWeight = yaoX := by
    apply le_antisymm
    · rw [WeightedCycle.maxEdgeWeight_le_iff]
      intro i; fin_cases i
      · rw [yaoCycle3_weights.1]; linarith [yaoX_gt_two]
      · rw [yaoCycle3_weights.2.1]
      · rw [yaoCycle3_weights.2.2.1]
      · rw [yaoCycle3_weights.2.2.2]; linarith [yaoX_gt_two]
    · have := yaoCycle3.edgeWeight_le_maxEdgeWeight ⟨1, by decide⟩
      rw [yaoCycle3_weights.2.1] at this; exact this
  rw [yaoCycle3.opt_eq_min, htot, hmax]
  rw [min_eq_left (by linarith)]

private theorem cut_zero_ge_two_four {Γ : WeightedCycle} (hn : Γ.numVertices = 4)
    (hs : Γ.start = ⟨0, by omega⟩) (det : DetCycleAlg) :
    2 ≤ walkEdgeCount Γ (det.walk Γ) ⟨0, by omega⟩ +
      walkEdgeCount Γ (det.walk Γ) ⟨3, by omega⟩ := by
  let P : Fin Γ.numVertices → Bool := fun v ↦ decide (v.val ≠ 0)
  have h0 : P Γ.start = false := by simp [P, hs]
  have h1 : P ⟨1, by omega⟩ = true := by simp [P]
  have hsupp : ⟨1, by omega⟩ ∈ (det.walk Γ).support :=
    (WeightedCycle.isSpanningClosedWalk_iff Γ).mp (det.isSpanningClosedWalk_walk Γ) ⟨1, by omega⟩
  have hge := walkCutCrossings_ge_two_of_mem_support P (det.walk Γ) h0 h0 hsupp h1
  rw [walkCutCrossings_eq_sum] at hge
  have hfilt : Finset.univ.filter
      (fun i : Fin Γ.numVertices ↦ (P (Γ.start + i) != P (Γ.start + i + 1)) = true) =
      ({⟨0, by omega⟩, ⟨3, by omega⟩} : Finset (Fin Γ.numVertices)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, P, hs]
    have hi := i.isLt
    have hsi : (⟨0, by omega⟩ + i : Fin Γ.numVertices).val = i.val := by
      change (0 + i.val) % Γ.numVertices = i.val; simp [Nat.mod_eq_of_lt hi]
    have hsi1 : (⟨0, by omega⟩ + i + 1 : Fin Γ.numVertices).val =
        (i.val + 1) % Γ.numVertices := by
      change ((0 + i.val) % Γ.numVertices + 1 % Γ.numVertices) % Γ.numVertices = _
      simp [Nat.add_mod]
    simp only [hsi, hsi1, Fin.ext_iff, hn]
    have hi4 : i.val < 4 := by omega
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h <;>
      simp [h]
  rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hge
  exact hge

private theorem cut_two_ge_two_four {Γ : WeightedCycle} (hn : Γ.numVertices = 4)
    (hs : Γ.start = ⟨0, by omega⟩) (det : DetCycleAlg) :
    2 ≤ walkEdgeCount Γ (det.walk Γ) ⟨1, by omega⟩ +
      walkEdgeCount Γ (det.walk Γ) ⟨2, by omega⟩ := by
  let P : Fin Γ.numVertices → Bool := fun v ↦ decide (v.val = 2)
  have h0 : P Γ.start = false := by simp [P, hs]
  have h2 : P ⟨2, by omega⟩ = true := by simp [P]
  have hsupp : ⟨2, by omega⟩ ∈ (det.walk Γ).support :=
    (WeightedCycle.isSpanningClosedWalk_iff Γ).mp (det.isSpanningClosedWalk_walk Γ) ⟨2, by omega⟩
  have hge := walkCutCrossings_ge_two_of_mem_support P (det.walk Γ) h0 h0 hsupp h2
  rw [walkCutCrossings_eq_sum] at hge
  have hfilt : Finset.univ.filter
      (fun i : Fin Γ.numVertices ↦ (P (Γ.start + i) != P (Γ.start + i + 1)) = true) =
      ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin Γ.numVertices)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, P, hs]
    have hi := i.isLt
    have hsi : (⟨0, by omega⟩ + i : Fin Γ.numVertices).val = i.val := by
      change (0 + i.val) % Γ.numVertices = i.val; simp [Nat.mod_eq_of_lt hi]
    have hsi1 : (⟨0, by omega⟩ + i + 1 : Fin Γ.numVertices).val =
        (i.val + 1) % Γ.numVertices := by
      change ((0 + i.val) % Γ.numVertices + 1 % Γ.numVertices) % Γ.numVertices = _
      simp [Nat.add_mod]
    simp only [hsi, hsi1, Fin.ext_iff, hn]
    have hi4 : i.val < 4 := by omega
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h <;>
      simp [h]
  rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hge
  exact hge

private theorem yao_case_stepMinus (det : DetCycleAlg)
    (hact0 : det.actionAt yaoCycle1 0 = .stepMinus) :
    2 + yaoX ≤ det.cost yaoCycle1 ∨ 4 + 2 * yaoX ≤ det.cost yaoCycle3 := by
  have hstep0_dec : det.decide (ExecState.localView yaoCycle1 (ExecState.init yaoCycle1))
      (ExecState.init yaoCycle1).pastMoves = .stepMinus := by
    rw [DetCycleAlg.actionAt_eq, ExecState.run_zero, ExecState.init_halted] at hact0
    simpa using hact0
  have hrun1 : ExecState.run det.decide yaoCycle1 1 =
      { cur := ⟨3, by decide⟩, plusExp := 0, minusExp := 1,
        pastMoves := [.minus], halted := false } := by
    rw [ExecState.run_succ, ExecState.run_zero,
      ExecState.step_of_stepMinus _ _ (ExecState.init_halted _) hstep0_dec]
    refine ExecState.ext ?_ (by simp) ?_ (by simp) (by simp)
    · simp only [ExecState.init_cur]; decide
    · simp only [ExecState.init_plusExp, ExecState.init_minusExp, ExecState.init_cur]; decide
  have hex : ∃ k : ℕ, 2 ≤ (ExecState.run det.decide yaoCycle1 k).plusExp +
      (ExecState.run det.decide yaoCycle1 k).minusExp := by
    refine ⟨det.stopTime yaoCycle1, ?_⟩
    have hv := (det.finalState_valid yaoCycle1).1
    rw [DetCycleAlg.finalState_eq] at hv
    change 4 ≤ _ at hv; omega
  let kStar := Nat.find hex
  have hkStar_ge2 : 2 ≤ (ExecState.run det.decide yaoCycle1 kStar).plusExp +
      (ExecState.run det.decide yaoCycle1 kStar).minusExp := Nat.find_spec hex
  have hkStar_pos : 2 ≤ kStar := by
    by_contra hlt; push Not at hlt
    interval_cases kStar
    · simp at hkStar_ge2
    · rw [hrun1] at hkStar_ge2; simp at hkStar_ge2
  let k0 := kStar - 1
  have hk0_eq : kStar = k0 + 1 := by omega
  have hle_k0 : ∀ j ≤ k0, (ExecState.run det.decide yaoCycle1 j).plusExp +
      (ExecState.run det.decide yaoCycle1 j).minusExp ≤ 1 := by
    intro j hj
    have hnot : ¬ 2 ≤ (ExecState.run det.decide yaoCycle1 j).plusExp +
        (ExecState.run det.decide yaoCycle1 j).minusExp := Nat.find_min hex (by omega)
    omega
  have hbounds : ∀ j ≤ k0, (ExecState.run det.decide yaoCycle1 j).plusExp = 0 ∧
      (ExecState.run det.decide yaoCycle1 j).minusExp ≤ 1 := by
    intro j hj
    have hsum := hle_k0 j hj
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hmono := plusExp_mono_run det.decide yaoCycle1 (j := 1) (k := j) (by omega)
      rw [hrun1] at hmono; dsimp only at hmono; omega
  have hk0_vals : (ExecState.run det.decide yaoCycle1 k0).plusExp = 0 ∧
      (ExecState.run det.decide yaoCycle1 k0).minusExp = 1 := by
    have hsum := hle_k0 k0 le_rfl
    have hmono := plusExp_mono_run det.decide yaoCycle1 (j := 1) (k := k0) (by omega)
    rw [hrun1] at hmono; dsimp only at hmono; omega
  have hsame : ∀ j ≤ kStar,
      SameExec (ExecState.run det.decide yaoCycle1 j) (ExecState.run det.decide yaoCycle3 j) := by
    intro j hj
    refine sameExec_run_of_agree det.decide (Γ₁ := yaoCycle1) (Γ₂ := yaoCycle3) (r := 0) (l := 1)
      rfl (by decide) ?_ ?_ j ?_
    · intro idx hidx
      have hi : idx = 0 := by omega
      subst hi; exact yaoCycle1_weights.1.trans yaoCycle3_weights.1.symm
    · intro idx hidx
      interval_cases idx
      · exact yaoCycle1_weights.2.2.2.trans yaoCycle3_weights.2.2.2.symm
      · exact yaoCycle1_weights.2.2.1.trans yaoCycle3_weights.2.2.1.symm
    · intro m hm
      exact ⟨le_of_eq (hbounds m (by omega)).1, (hbounds m (by omega)).2⟩
  have hkStar_le1 : kStar ≤ det.stopTime yaoCycle1 := by
    refine le_stopTime_of_lt_numVertices det yaoCycle1 fun j hj ↦ ?_
    have := hle_k0 j (by omega); change _ < 4; omega
  have hkStar_le3 : kStar ≤ det.stopTime yaoCycle3 := by
    refine le_stopTime_of_lt_numVertices det yaoCycle3 fun j hj ↦ ?_
    have hs := (sameExec_iff _ _).mp (hsame j (by omega))
    have := hle_k0 j (by omega)
    change _ < 4; omega
  have hhf : (ExecState.run det.decide yaoCycle1 k0).halted = false :=
    halted_false_of_lt_numVertices det yaoCycle1 (by change _ < 4; omega)
  have hstep_eq : ExecState.run det.decide yaoCycle1 kStar =
      ExecState.step det.decide yaoCycle1 (ExecState.run det.decide yaoCycle1 k0) := by
    rw [hk0_eq, ExecState.run_succ]
  cases hact : det.decide (ExecState.localView yaoCycle1 (ExecState.run det.decide yaoCycle1 k0))
      (ExecState.run det.decide yaoCycle1 k0).pastMoves with
  | stop =>
    rw [hstep_eq, ExecState.step_of_stop _ _ hhf hact] at hkStar_ge2
    dsimp only at hkStar_ge2; omega
  | stepMinus =>
    left
    rw [hstep_eq, ExecState.step_of_stepMinus _ _ hhf hact] at hkStar_ge2
    dsimp only at hkStar_ge2
    have hcur3 : (ExecState.run det.decide yaoCycle1 k0).cur = ⟨3, by decide⟩ := by
      split_ifs at hkStar_ge2 with hc
      · rw [hc.2, hk0_vals.2]; decide
      · omega
    have hpm : (ExecState.run det.decide yaoCycle1 kStar).pastMoves =
        .minus :: (ExecState.run det.decide yaoCycle1 k0).pastMoves := by
      rw [hstep_eq, ExecState.step_of_stepMinus _ _ hhf hact]
    have hend : ExecState.endVert yaoCycle1 (ExecState.run det.decide yaoCycle1 k0).pastMoves =
        ⟨3, by decide⟩ :=
      (ExecState.cur_eq_endVert_run det.decide yaoCycle1 k0).symm.trans hcur3
    have hc2_pre : 1 ≤ walkEdgeCount yaoCycle1
        (ExecState.walkOfMoves yaoCycle1 (ExecState.run det.decide yaoCycle1 kStar).pastMoves)
        ⟨2, by decide⟩ := by
      rw [hpm, walkEdgeCount_walkOfMoves_cons_minus]
      have hce : s(ExecState.endVert yaoCycle1 (ExecState.run det.decide yaoCycle1 k0).pastMoves,
          ExecState.endVert yaoCycle1 (ExecState.run det.decide yaoCycle1 k0).pastMoves - 1) =
          yaoCycle1.cycleEdge ⟨2, by decide⟩ := by
        rw [hend, yaoCycle1.cycleEdge_eq, Sym2.eq_swap]; decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
    obtain ⟨suf, hsuf, _⟩ := det_walk_split det yaoCycle1 hkStar_le1
    have hc2 : 1 ≤ walkEdgeCount yaoCycle1 (det.walk yaoCycle1) ⟨2, by decide⟩ := by
      rw [hsuf]; omega
    have hc03 := cut_zero_ge_two_four (Γ := yaoCycle1) rfl rfl det
    rw [det_cost_eq_sum_walkEdgeCount, sum_fin_four (Γ := yaoCycle1) rfl,
      yaoCycle1_weights.1, yaoCycle1_weights.2.1, yaoCycle1_weights.2.2.1, yaoCycle1_weights.2.2.2]
    have h03r : (2 : ℝ) ≤ (walkEdgeCount yaoCycle1 (det.walk yaoCycle1) ⟨0, by decide⟩ : ℝ) +
        (walkEdgeCount yaoCycle1 (det.walk yaoCycle1) ⟨3, by decide⟩ : ℝ) := by exact_mod_cast hc03
    have hc2r : (1 : ℝ) ≤ (walkEdgeCount yaoCycle1 (det.walk yaoCycle1) ⟨2, by decide⟩ : ℝ) := by
      exact_mod_cast hc2
    nlinarith [yaoX_gt_two]
  | stepPlus =>
    right
    rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact] at hkStar_ge2
    dsimp only at hkStar_ge2
    have hcur0 : (ExecState.run det.decide yaoCycle1 k0).cur = ⟨0, by decide⟩ := by
      split_ifs at hkStar_ge2 with hc
      · rw [hc.2, hk0_vals.1]; decide
      · omega
    have hstay : ∀ j ≤ k0,
        ((ExecState.run det.decide yaoCycle3 j).cur = ⟨0, by decide⟩ ∨
          (ExecState.run det.decide yaoCycle3 j).cur = ⟨3, by decide⟩) ∧
        walkEdgeCount yaoCycle3
          (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 j).pastMoves)
          ⟨2, by decide⟩ = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨Or.inl (by rw [ExecState.run_zero, ExecState.init_cur]; rfl),
          by rw [walkEdgeCount_eq, ExecState.run_zero, ExecState.init_pastMoves,
            ExecState.edges_walkOfMoves_nil]; simp⟩
      | succ j ih =>
        intro hjk
        obtain ⟨hcurj, hc2j⟩ := ih (by omega)
        have hbj := hbounds j (by omega)
        have hbj1 := hbounds (j + 1) hjk
        have hsj := (sameExec_iff _ _).mp (hsame j (by omega))
        have hsj1 := (sameExec_iff _ _).mp (hsame (j + 1) (by omega))
        have hhf3 : (ExecState.run det.decide yaoCycle3 j).halted = false :=
          halted_false_of_lt_numVertices det yaoCycle3 (by change _ < 4; omega)
        have hr3 : (ExecState.run det.decide yaoCycle3 j).plusExp = 0 := hsj.2.1 ▸ hbj.1
        have hl3 : (ExecState.run det.decide yaoCycle3 j).minusExp ≤ 1 := hsj.2.2.1 ▸ hbj.2
        have hr3' : (ExecState.run det.decide yaoCycle3 (j + 1)).plusExp = 0 := hsj1.2.1 ▸ hbj1.1
        have hl3' : (ExecState.run det.decide yaoCycle3 (j + 1)).minusExp ≤ 1 :=
          hsj1.2.2.1 ▸ hbj1.2
        cases ha : det.decide (ExecState.localView yaoCycle3 (ExecState.run det.decide yaoCycle3 j))
            (ExecState.run det.decide yaoCycle3 j).pastMoves with
        | stop =>
          rw [ExecState.run_succ, ExecState.step_of_stop _ _ hhf3 ha]
          exact ⟨hcurj, hc2j⟩
        | stepPlus =>
          have hstep3 : ExecState.run det.decide yaoCycle3 (j + 1) =
              ExecState.step det.decide yaoCycle3 (ExecState.run det.decide yaoCycle3 j) :=
            ExecState.run_succ _ _ _
          rw [hstep3, ExecState.step_of_stepPlus _ _ hhf3 ha] at hr3' ⊢
          dsimp only at hr3' ⊢
          rcases hcurj with h0 | h3
          · exfalso
            have hcond : (ExecState.run det.decide yaoCycle3 j).plusExp +
                (ExecState.run det.decide yaoCycle3 j).minusExp + 1 < yaoCycle3.numVertices ∧
                (ExecState.run det.decide yaoCycle3 j).cur =
                  yaoCycle3.start +
                    Fin.ofNat yaoCycle3.numVertices
                      (ExecState.run det.decide yaoCycle3 j).plusExp := by
              refine ⟨by change _ < 4; omega, ?_⟩; rw [h0, hr3]; decide
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hr3'; omega
          · refine ⟨Or.inl (by rw [h3]; decide), ?_⟩
            rw [walkEdgeCount_walkOfMoves_cons_plus, hc2j]
            have hne : s(ExecState.endVert yaoCycle3
                (ExecState.run det.decide yaoCycle3 j).pastMoves,
                ExecState.endVert yaoCycle3
                  (ExecState.run det.decide yaoCycle3 j).pastMoves + 1) ≠
                yaoCycle3.cycleEdge ⟨2, by decide⟩ := by
              rw [← ExecState.cur_eq_endVert_run det.decide yaoCycle3 j, h3,
                yaoCycle3.cycleEdge_eq]; decide
            simp [hne]
        | stepMinus =>
          have hstep3 : ExecState.run det.decide yaoCycle3 (j + 1) =
              ExecState.step det.decide yaoCycle3 (ExecState.run det.decide yaoCycle3 j) :=
            ExecState.run_succ _ _ _
          rw [hstep3, ExecState.step_of_stepMinus _ _ hhf3 ha] at hl3' ⊢
          dsimp only at hl3' ⊢
          rcases hcurj with h0 | h3
          · refine ⟨Or.inr (by rw [h0]; decide), ?_⟩
            rw [walkEdgeCount_walkOfMoves_cons_minus, hc2j]
            have hne : s(ExecState.endVert yaoCycle3
                (ExecState.run det.decide yaoCycle3 j).pastMoves,
                ExecState.endVert yaoCycle3
                  (ExecState.run det.decide yaoCycle3 j).pastMoves - 1) ≠
                yaoCycle3.cycleEdge ⟨2, by decide⟩ := by
              rw [← ExecState.cur_eq_endVert_run det.decide yaoCycle3 j, h0,
                yaoCycle3.cycleEdge_eq]; decide
            simp [hne]
          · exfalso
            have hl3_eq1 : (ExecState.run det.decide yaoCycle3 j).minusExp = 1 := by
              have hmono := plusExp_mono_run det.decide yaoCycle1 (j := 1) (k := j) (by
                by_contra hj0; have hj0' : j = 0 := by omega
                subst hj0'; rw [ExecState.run_zero, ExecState.init_cur, yaoCycle3_start] at h3
                exact absurd h3 (by decide))
              rw [hrun1] at hmono; dsimp only at hmono; have := hsj.2.2.1; omega
            have hcond : (ExecState.run det.decide yaoCycle3 j).plusExp +
                (ExecState.run det.decide yaoCycle3 j).minusExp + 1 < yaoCycle3.numVertices ∧
                (ExecState.run det.decide yaoCycle3 j).cur =
                  yaoCycle3.start -
                    Fin.ofNat yaoCycle3.numVertices
                      (ExecState.run det.decide yaoCycle3 j).minusExp := by
              refine ⟨by change _ < 4; omega, ?_⟩; rw [h3, hl3_eq1]; decide
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hl3_eq1] at hl3'; omega
    have hcur3_k0 : (ExecState.run det.decide yaoCycle3 k0).cur = ⟨0, by decide⟩ := by
      have hs0 := ((sameExec_iff _ _).mp (hsame k0 (by omega))).1
      rw [hcur0, yaoCycle1_start, yaoCycle3_start] at hs0
      apply Fin.ext; simpa using hs0.symm
    have hcur3_1 : (ExecState.run det.decide yaoCycle3 1).cur = ⟨3, by decide⟩ := by
      have hs1 := ((sameExec_iff _ _).mp (hsame 1 (by omega))).1
      rw [hrun1, yaoCycle1_start, yaoCycle3_start] at hs1
      apply Fin.ext; simpa using hs1.symm
    have h3_in_pre0 : (⟨3, by decide⟩ : Fin yaoCycle3.numVertices) ∈
        (ExecState.walkOfMoves yaoCycle3
          (ExecState.run det.decide yaoCycle3 k0).pastMoves).support := by
      obtain ⟨suf0, hsuf0⟩ := pastMoves_run_exists_append det.decide yaoCycle3 (k := 1) (m := k0)
        (by omega)
      rw [hsuf0, mem_support_walkOfMoves_append]
      left
      rw [← hcur3_1, ExecState.cur_eq_endVert_run det.decide yaoCycle3 1]
      exact SimpleGraph.Walk.end_mem_support _
    have hend3_k0 : ExecState.endVert yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves =
        ⟨0, by decide⟩ :=
      (ExecState.cur_eq_endVert_run det.decide yaoCycle3 k0).symm.trans hcur3_k0
    have hc3_pre0 : 2 ≤ walkEdgeCount yaoCycle3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves)
        ⟨3, by decide⟩ := by
      let P3 : Fin yaoCycle3.numVertices → Bool := fun v ↦ decide (v.val = 3)
      have hge := walkCutCrossings_ge_two_of_mem_support P3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves)
        (by decide) (by rw [hend3_k0]; decide) h3_in_pre0 (by decide)
      rw [walkCutCrossings_eq_sum] at hge
      have hfilt : Finset.univ.filter
          (fun i : Fin yaoCycle3.numVertices ↦
            (P3 (yaoCycle3.start + i) != P3 (yaoCycle3.start + i + 1)) = true) =
          ({⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin yaoCycle3.numVertices)) := by
        change Finset.univ.filter
          (fun i : Fin 4 ↦ (decide ((0 + i).val = 3) != decide ((0 + i + 1).val = 3)) = true) =
          ({⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4))
        decide
      rw [hfilt, Finset.sum_pair (by decide), (hstay k0 le_rfl).2] at hge
      omega
    have hpm3 : (ExecState.run det.decide yaoCycle3 kStar).pastMoves =
        .plus :: (ExecState.run det.decide yaoCycle3 k0).pastMoves := by
      have hpm1 : (ExecState.run det.decide yaoCycle1 kStar).pastMoves =
          .plus :: (ExecState.run det.decide yaoCycle1 k0).pastMoves := by
        rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact]
      rw [← ((sameExec_iff _ _).mp (hsame kStar le_rfl)).2.2.2.1,
        ← ((sameExec_iff _ _).mp (hsame k0 (by omega))).2.2.2.1, hpm1]
    have hcur3_kStar : (ExecState.run det.decide yaoCycle3 kStar).cur = ⟨1, by decide⟩ := by
      rw [ExecState.cur_eq_endVert_run det.decide yaoCycle3 kStar, hpm3,
        ExecState.endVert_cons_plus, hend3_k0]
      decide
    have hc0_pre : 1 ≤ walkEdgeCount yaoCycle3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 kStar).pastMoves)
        ⟨0, by decide⟩ := by
      rw [hpm3, walkEdgeCount_walkOfMoves_cons_plus]
      have hce : s(ExecState.endVert yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves,
          ExecState.endVert yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves + 1) =
          yaoCycle3.cycleEdge ⟨0, by decide⟩ := by
        rw [hend3_k0, yaoCycle3.cycleEdge_eq]; decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
    have hc3_pre : 2 ≤ walkEdgeCount yaoCycle3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 kStar).pastMoves)
        ⟨3, by decide⟩ := by
      rw [hpm3, walkEdgeCount_walkOfMoves_cons_plus]; omega
    obtain ⟨suf, hsuf, _⟩ := det_walk_split det yaoCycle3 hkStar_le3
    have hsuf_03 : 1 ≤ walkEdgeCount yaoCycle3 suf ⟨0, by decide⟩ +
        walkEdgeCount yaoCycle3 suf ⟨3, by decide⟩ := by
      let P0 : Fin yaoCycle3.numVertices → Bool := fun v ↦ decide (v.val ≠ 0)
      have hpar := walkCutCrossings_parity P0 suf
      have hP1 : P0 (ExecState.run det.decide yaoCycle3 kStar).cur = true := by
        rw [hcur3_kStar]; decide
      have hP0 : P0 yaoCycle3.start = false := by rw [yaoCycle3_start]; decide
      rw [hP1, hP0] at hpar
      have h1 : walkCutCrossings P0 suf % 2 = 1 := by simpa using hpar
      rw [walkCutCrossings_eq_sum] at h1
      have hfilt : Finset.univ.filter
          (fun i : Fin yaoCycle3.numVertices ↦
            (P0 (yaoCycle3.start + i) != P0 (yaoCycle3.start + i + 1)) = true) =
          ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin yaoCycle3.numVertices)) := by
        change Finset.univ.filter
          (fun i : Fin 4 ↦ (decide ((0 + i).val ≠ 0) != decide ((0 + i + 1).val ≠ 0)) = true) =
          ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4))
        decide
      rw [hfilt, Finset.sum_pair (by decide)] at h1
      omega
    have hc03 : 4 ≤ walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨0, by decide⟩ +
        walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨3, by decide⟩ := by
      rw [hsuf, hsuf]; omega
    have hc12 := cut_two_ge_two_four (Γ := yaoCycle3) rfl rfl det
    rw [det_cost_eq_sum_walkEdgeCount, sum_fin_four (Γ := yaoCycle3) rfl,
      yaoCycle3_weights.1, yaoCycle3_weights.2.1, yaoCycle3_weights.2.2.1, yaoCycle3_weights.2.2.2]
    have h03r : (4 : ℝ) ≤ (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨0, by decide⟩ : ℝ) +
        (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨3, by decide⟩ : ℝ) := by exact_mod_cast hc03
    have h12r : (2 : ℝ) ≤ (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨1, by decide⟩ : ℝ) +
        (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨2, by decide⟩ : ℝ) := by exact_mod_cast hc12
    nlinarith [yaoX_gt_two]

private theorem yao_case_stepPlus (det : DetCycleAlg)
    (hact0 : det.actionAt yaoCycle2 0 = .stepPlus) :
    2 + yaoX ≤ det.cost yaoCycle2 ∨ 4 + 2 * yaoX ≤ det.cost yaoCycle3 := by
  have hstep0_dec : det.decide (ExecState.localView yaoCycle2 (ExecState.init yaoCycle2))
      (ExecState.init yaoCycle2).pastMoves = .stepPlus := by
    rw [DetCycleAlg.actionAt_eq, ExecState.run_zero, ExecState.init_halted] at hact0
    simpa using hact0
  have hrun1 : ExecState.run det.decide yaoCycle2 1 =
      { cur := ⟨1, by decide⟩, plusExp := 1, minusExp := 0,
        pastMoves := [.plus], halted := false } := by
    rw [ExecState.run_succ, ExecState.run_zero,
      ExecState.step_of_stepPlus _ _ (ExecState.init_halted _) hstep0_dec]
    refine ExecState.ext ?_ ?_ (by simp) (by simp) (by simp)
    · simp only [ExecState.init_cur]; decide
    · simp only [ExecState.init_plusExp, ExecState.init_minusExp, ExecState.init_cur]; decide
  have hex : ∃ k : ℕ, 2 ≤ (ExecState.run det.decide yaoCycle2 k).plusExp +
      (ExecState.run det.decide yaoCycle2 k).minusExp := by
    refine ⟨det.stopTime yaoCycle2, ?_⟩
    have hv := (det.finalState_valid yaoCycle2).1
    rw [DetCycleAlg.finalState_eq] at hv
    change 4 ≤ _ at hv; omega
  let kStar := Nat.find hex
  have hkStar_ge2 : 2 ≤ (ExecState.run det.decide yaoCycle2 kStar).plusExp +
      (ExecState.run det.decide yaoCycle2 kStar).minusExp := Nat.find_spec hex
  have hkStar_pos : 2 ≤ kStar := by
    by_contra hlt; push Not at hlt
    interval_cases kStar
    · simp at hkStar_ge2
    · rw [hrun1] at hkStar_ge2; simp at hkStar_ge2
  let k0 := kStar - 1
  have hk0_eq : kStar = k0 + 1 := by omega
  have hle_k0 : ∀ j ≤ k0, (ExecState.run det.decide yaoCycle2 j).plusExp +
      (ExecState.run det.decide yaoCycle2 j).minusExp ≤ 1 := by
    intro j hj
    have hnot : ¬ 2 ≤ (ExecState.run det.decide yaoCycle2 j).plusExp +
        (ExecState.run det.decide yaoCycle2 j).minusExp := Nat.find_min hex (by omega)
    omega
  have hbounds : ∀ j ≤ k0, (ExecState.run det.decide yaoCycle2 j).plusExp ≤ 1 ∧
      (ExecState.run det.decide yaoCycle2 j).minusExp = 0 := by
    intro j hj
    have hsum := hle_k0 j hj
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hmono := plusExp_mono_run det.decide yaoCycle2 (j := 1) (k := j) (by omega)
      rw [hrun1] at hmono; dsimp only at hmono; omega
  have hk0_vals : (ExecState.run det.decide yaoCycle2 k0).plusExp = 1 ∧
      (ExecState.run det.decide yaoCycle2 k0).minusExp = 0 := by
    have hsum := hle_k0 k0 le_rfl
    have hmono := plusExp_mono_run det.decide yaoCycle2 (j := 1) (k := k0) (by omega)
    rw [hrun1] at hmono; dsimp only at hmono; omega
  have hsame : ∀ j ≤ kStar,
      SameExec (ExecState.run det.decide yaoCycle2 j) (ExecState.run det.decide yaoCycle3 j) := by
    intro j hj
    refine sameExec_run_of_agree det.decide (Γ₁ := yaoCycle2) (Γ₂ := yaoCycle3) (r := 1) (l := 0)
      rfl (by decide) ?_ ?_ j ?_
    · intro idx hidx
      interval_cases idx
      · exact yaoCycle2_weights.1.trans yaoCycle3_weights.1.symm
      · exact yaoCycle2_weights.2.1.trans yaoCycle3_weights.2.1.symm
    · intro idx hidx
      have hi : idx = 0 := by omega
      subst hi; exact yaoCycle2_weights.2.2.2.trans yaoCycle3_weights.2.2.2.symm
    · intro m hm
      exact ⟨(hbounds m (by omega)).1, le_of_eq (hbounds m (by omega)).2⟩
  have hkStar_le2 : kStar ≤ det.stopTime yaoCycle2 := by
    refine le_stopTime_of_lt_numVertices det yaoCycle2 fun j hj ↦ ?_
    have := hle_k0 j (by omega); change _ < 4; omega
  have hkStar_le3 : kStar ≤ det.stopTime yaoCycle3 := by
    refine le_stopTime_of_lt_numVertices det yaoCycle3 fun j hj ↦ ?_
    have hs := (sameExec_iff _ _).mp (hsame j (by omega))
    have := hle_k0 j (by omega)
    change _ < 4; omega
  have hhf : (ExecState.run det.decide yaoCycle2 k0).halted = false :=
    halted_false_of_lt_numVertices det yaoCycle2 (by change _ < 4; omega)
  have hstep_eq : ExecState.run det.decide yaoCycle2 kStar =
      ExecState.step det.decide yaoCycle2 (ExecState.run det.decide yaoCycle2 k0) := by
    rw [hk0_eq, ExecState.run_succ]
  cases hact : det.decide (ExecState.localView yaoCycle2 (ExecState.run det.decide yaoCycle2 k0))
      (ExecState.run det.decide yaoCycle2 k0).pastMoves with
  | stop =>
    rw [hstep_eq, ExecState.step_of_stop _ _ hhf hact] at hkStar_ge2
    dsimp only at hkStar_ge2; omega
  | stepPlus =>
    left
    rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact] at hkStar_ge2
    dsimp only at hkStar_ge2
    have hcur1 : (ExecState.run det.decide yaoCycle2 k0).cur = ⟨1, by decide⟩ := by
      split_ifs at hkStar_ge2 with hc
      · rw [hc.2, hk0_vals.1]; decide
      · omega
    have hpm : (ExecState.run det.decide yaoCycle2 kStar).pastMoves =
        .plus :: (ExecState.run det.decide yaoCycle2 k0).pastMoves := by
      rw [hstep_eq, ExecState.step_of_stepPlus _ _ hhf hact]
    have hend : ExecState.endVert yaoCycle2 (ExecState.run det.decide yaoCycle2 k0).pastMoves =
        ⟨1, by decide⟩ :=
      (ExecState.cur_eq_endVert_run det.decide yaoCycle2 k0).symm.trans hcur1
    have hc1_pre : 1 ≤ walkEdgeCount yaoCycle2
        (ExecState.walkOfMoves yaoCycle2 (ExecState.run det.decide yaoCycle2 kStar).pastMoves)
        ⟨1, by decide⟩ := by
      rw [hpm, walkEdgeCount_walkOfMoves_cons_plus]
      have hce : s(ExecState.endVert yaoCycle2 (ExecState.run det.decide yaoCycle2 k0).pastMoves,
          ExecState.endVert yaoCycle2 (ExecState.run det.decide yaoCycle2 k0).pastMoves + 1) =
          yaoCycle2.cycleEdge ⟨1, by decide⟩ := by
        rw [hend, yaoCycle2.cycleEdge_eq]; decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
    obtain ⟨suf, hsuf, _⟩ := det_walk_split det yaoCycle2 hkStar_le2
    have hc1 : 1 ≤ walkEdgeCount yaoCycle2 (det.walk yaoCycle2) ⟨1, by decide⟩ := by
      rw [hsuf]; omega
    have hc03 := cut_zero_ge_two_four (Γ := yaoCycle2) rfl rfl det
    rw [det_cost_eq_sum_walkEdgeCount, sum_fin_four (Γ := yaoCycle2) rfl,
      yaoCycle2_weights.1, yaoCycle2_weights.2.1, yaoCycle2_weights.2.2.1, yaoCycle2_weights.2.2.2]
    have h03r : (2 : ℝ) ≤ (walkEdgeCount yaoCycle2 (det.walk yaoCycle2) ⟨0, by decide⟩ : ℝ) +
        (walkEdgeCount yaoCycle2 (det.walk yaoCycle2) ⟨3, by decide⟩ : ℝ) := by exact_mod_cast hc03
    have hc1r : (1 : ℝ) ≤ (walkEdgeCount yaoCycle2 (det.walk yaoCycle2) ⟨1, by decide⟩ : ℝ) := by
      exact_mod_cast hc1
    nlinarith [yaoX_gt_two]
  | stepMinus =>
    right
    rw [hstep_eq, ExecState.step_of_stepMinus _ _ hhf hact] at hkStar_ge2
    dsimp only at hkStar_ge2
    have hcur0 : (ExecState.run det.decide yaoCycle2 k0).cur = ⟨0, by decide⟩ := by
      split_ifs at hkStar_ge2 with hc
      · rw [hc.2, hk0_vals.2]; decide
      · omega
    have hstay : ∀ j ≤ k0,
        ((ExecState.run det.decide yaoCycle3 j).cur = ⟨0, by decide⟩ ∨
          (ExecState.run det.decide yaoCycle3 j).cur = ⟨1, by decide⟩) ∧
        walkEdgeCount yaoCycle3
          (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 j).pastMoves)
          ⟨1, by decide⟩ = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨Or.inl (by rw [ExecState.run_zero, ExecState.init_cur]; rfl),
          by rw [walkEdgeCount_eq, ExecState.run_zero, ExecState.init_pastMoves,
            ExecState.edges_walkOfMoves_nil]; simp⟩
      | succ j ih =>
        intro hjk
        obtain ⟨hcurj, hc1j⟩ := ih (by omega)
        have hbj := hbounds j (by omega)
        have hbj1 := hbounds (j + 1) hjk
        have hsj := (sameExec_iff _ _).mp (hsame j (by omega))
        have hsj1 := (sameExec_iff _ _).mp (hsame (j + 1) (by omega))
        have hhf3 : (ExecState.run det.decide yaoCycle3 j).halted = false :=
          halted_false_of_lt_numVertices det yaoCycle3 (by change _ < 4; omega)
        have hr3 : (ExecState.run det.decide yaoCycle3 j).plusExp ≤ 1 := hsj.2.1 ▸ hbj.1
        have hl3 : (ExecState.run det.decide yaoCycle3 j).minusExp = 0 := hsj.2.2.1 ▸ hbj.2
        have hr3' : (ExecState.run det.decide yaoCycle3 (j + 1)).plusExp ≤ 1 := hsj1.2.1 ▸ hbj1.1
        have hl3' : (ExecState.run det.decide yaoCycle3 (j + 1)).minusExp = 0 :=
          hsj1.2.2.1 ▸ hbj1.2
        cases ha : det.decide (ExecState.localView yaoCycle3 (ExecState.run det.decide yaoCycle3 j))
            (ExecState.run det.decide yaoCycle3 j).pastMoves with
        | stop =>
          rw [ExecState.run_succ, ExecState.step_of_stop _ _ hhf3 ha]
          exact ⟨hcurj, hc1j⟩
        | stepMinus =>
          have hstep3 : ExecState.run det.decide yaoCycle3 (j + 1) =
              ExecState.step det.decide yaoCycle3 (ExecState.run det.decide yaoCycle3 j) :=
            ExecState.run_succ _ _ _
          rw [hstep3, ExecState.step_of_stepMinus _ _ hhf3 ha] at hl3' ⊢
          dsimp only at hl3' ⊢
          rcases hcurj with h0 | h1
          · exfalso
            have hcond : (ExecState.run det.decide yaoCycle3 j).plusExp +
                (ExecState.run det.decide yaoCycle3 j).minusExp + 1 < yaoCycle3.numVertices ∧
                (ExecState.run det.decide yaoCycle3 j).cur =
                  yaoCycle3.start -
                    Fin.ofNat yaoCycle3.numVertices
                      (ExecState.run det.decide yaoCycle3 j).minusExp := by
              refine ⟨by change _ < 4; omega, ?_⟩; rw [h0, hl3]; decide
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hl3'; omega
          · refine ⟨Or.inl (by rw [h1]; decide), ?_⟩
            rw [walkEdgeCount_walkOfMoves_cons_minus, hc1j]
            have hne : s(ExecState.endVert yaoCycle3
                (ExecState.run det.decide yaoCycle3 j).pastMoves,
                ExecState.endVert yaoCycle3
                  (ExecState.run det.decide yaoCycle3 j).pastMoves - 1) ≠
                yaoCycle3.cycleEdge ⟨1, by decide⟩ := by
              rw [← ExecState.cur_eq_endVert_run det.decide yaoCycle3 j, h1,
                yaoCycle3.cycleEdge_eq]; decide
            simp [hne]
        | stepPlus =>
          have hstep3 : ExecState.run det.decide yaoCycle3 (j + 1) =
              ExecState.step det.decide yaoCycle3 (ExecState.run det.decide yaoCycle3 j) :=
            ExecState.run_succ _ _ _
          rw [hstep3, ExecState.step_of_stepPlus _ _ hhf3 ha] at hr3' ⊢
          dsimp only at hr3' ⊢
          rcases hcurj with h0 | h1
          · refine ⟨Or.inr (by rw [h0]; decide), ?_⟩
            rw [walkEdgeCount_walkOfMoves_cons_plus, hc1j]
            have hne : s(ExecState.endVert yaoCycle3
                (ExecState.run det.decide yaoCycle3 j).pastMoves,
                ExecState.endVert yaoCycle3
                  (ExecState.run det.decide yaoCycle3 j).pastMoves + 1) ≠
                yaoCycle3.cycleEdge ⟨1, by decide⟩ := by
              rw [← ExecState.cur_eq_endVert_run det.decide yaoCycle3 j, h0,
                yaoCycle3.cycleEdge_eq]; decide
            simp [hne]
          · exfalso
            have hr3_eq1 : (ExecState.run det.decide yaoCycle3 j).plusExp = 1 := by
              have hmono := plusExp_mono_run det.decide yaoCycle2 (j := 1) (k := j) (by
                by_contra hj0; have hj0' : j = 0 := by omega
                subst hj0'; rw [ExecState.run_zero, ExecState.init_cur, yaoCycle3_start] at h1
                exact absurd h1 (by decide))
              rw [hrun1] at hmono; dsimp only at hmono; have := hsj.2.1; omega
            have hcond : (ExecState.run det.decide yaoCycle3 j).plusExp +
                (ExecState.run det.decide yaoCycle3 j).minusExp + 1 < yaoCycle3.numVertices ∧
                (ExecState.run det.decide yaoCycle3 j).cur =
                  yaoCycle3.start +
                    Fin.ofNat yaoCycle3.numVertices
                      (ExecState.run det.decide yaoCycle3 j).plusExp := by
              refine ⟨by change _ < 4; omega, ?_⟩; rw [h1, hr3_eq1]; decide
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hr3_eq1] at hr3'; omega
    have hcur3_k0 : (ExecState.run det.decide yaoCycle3 k0).cur = ⟨0, by decide⟩ := by
      have hs0 := ((sameExec_iff _ _).mp (hsame k0 (by omega))).1
      rw [hcur0, yaoCycle2_start, yaoCycle3_start] at hs0
      apply Fin.ext; simpa using hs0.symm
    have hcur3_1 : (ExecState.run det.decide yaoCycle3 1).cur = ⟨1, by decide⟩ := by
      have hs1 := ((sameExec_iff _ _).mp (hsame 1 (by omega))).1
      rw [hrun1, yaoCycle2_start, yaoCycle3_start] at hs1
      apply Fin.ext; simpa using hs1.symm
    have h1_in_pre0 : (⟨1, by decide⟩ : Fin yaoCycle3.numVertices) ∈
        (ExecState.walkOfMoves yaoCycle3
          (ExecState.run det.decide yaoCycle3 k0).pastMoves).support := by
      obtain ⟨suf0, hsuf0⟩ := pastMoves_run_exists_append det.decide yaoCycle3 (k := 1) (m := k0)
        (by omega)
      rw [hsuf0, mem_support_walkOfMoves_append]
      left
      rw [← hcur3_1, ExecState.cur_eq_endVert_run det.decide yaoCycle3 1]
      exact SimpleGraph.Walk.end_mem_support _
    have hend3_k0 : ExecState.endVert yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves =
        ⟨0, by decide⟩ :=
      (ExecState.cur_eq_endVert_run det.decide yaoCycle3 k0).symm.trans hcur3_k0
    have hc0_pre0 : 2 ≤ walkEdgeCount yaoCycle3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves)
        ⟨0, by decide⟩ := by
      let P1 : Fin yaoCycle3.numVertices → Bool := fun v ↦ decide (v.val = 1)
      have hge := walkCutCrossings_ge_two_of_mem_support P1
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves)
        (by decide) (by rw [hend3_k0]; decide) h1_in_pre0 (by decide)
      rw [walkCutCrossings_eq_sum] at hge
      have hfilt : Finset.univ.filter
          (fun i : Fin yaoCycle3.numVertices ↦
            (P1 (yaoCycle3.start + i) != P1 (yaoCycle3.start + i + 1)) = true) =
          ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin yaoCycle3.numVertices)) := by
        change Finset.univ.filter
          (fun i : Fin 4 ↦ (decide ((0 + i).val = 1) != decide ((0 + i + 1).val = 1)) = true) =
          ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 4))
        decide
      rw [hfilt, Finset.sum_pair (by decide), (hstay k0 le_rfl).2] at hge
      omega
    have hpm3 : (ExecState.run det.decide yaoCycle3 kStar).pastMoves =
        .minus :: (ExecState.run det.decide yaoCycle3 k0).pastMoves := by
      have hpm2 : (ExecState.run det.decide yaoCycle2 kStar).pastMoves =
          .minus :: (ExecState.run det.decide yaoCycle2 k0).pastMoves := by
        rw [hstep_eq, ExecState.step_of_stepMinus _ _ hhf hact]
      rw [← ((sameExec_iff _ _).mp (hsame kStar le_rfl)).2.2.2.1,
        ← ((sameExec_iff _ _).mp (hsame k0 (by omega))).2.2.2.1, hpm2]
    have hcur3_kStar : (ExecState.run det.decide yaoCycle3 kStar).cur = ⟨3, by decide⟩ := by
      rw [ExecState.cur_eq_endVert_run det.decide yaoCycle3 kStar, hpm3,
        ExecState.endVert_cons_minus, hend3_k0]
      decide
    have hc3_pre : 1 ≤ walkEdgeCount yaoCycle3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 kStar).pastMoves)
        ⟨3, by decide⟩ := by
      rw [hpm3, walkEdgeCount_walkOfMoves_cons_minus]
      have hce : s(ExecState.endVert yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves,
          ExecState.endVert yaoCycle3 (ExecState.run det.decide yaoCycle3 k0).pastMoves - 1) =
          yaoCycle3.cycleEdge ⟨3, by decide⟩ := by
        rw [hend3_k0, yaoCycle3.cycleEdge_eq, Sym2.eq_swap]; decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hce h]; omega
    have hc0_pre : 2 ≤ walkEdgeCount yaoCycle3
        (ExecState.walkOfMoves yaoCycle3 (ExecState.run det.decide yaoCycle3 kStar).pastMoves)
        ⟨0, by decide⟩ := by
      rw [hpm3, walkEdgeCount_walkOfMoves_cons_minus]; omega
    obtain ⟨suf, hsuf, _⟩ := det_walk_split det yaoCycle3 hkStar_le3
    have hsuf_03 : 1 ≤ walkEdgeCount yaoCycle3 suf ⟨0, by decide⟩ +
        walkEdgeCount yaoCycle3 suf ⟨3, by decide⟩ := by
      let P0 : Fin yaoCycle3.numVertices → Bool := fun v ↦ decide (v.val ≠ 0)
      have hpar := walkCutCrossings_parity P0 suf
      have hP3 : P0 (ExecState.run det.decide yaoCycle3 kStar).cur = true := by
        rw [hcur3_kStar]; decide
      have hP0 : P0 yaoCycle3.start = false := by rw [yaoCycle3_start]; decide
      rw [hP3, hP0] at hpar
      have h1 : walkCutCrossings P0 suf % 2 = 1 := by simpa using hpar
      rw [walkCutCrossings_eq_sum] at h1
      have hfilt : Finset.univ.filter
          (fun i : Fin yaoCycle3.numVertices ↦
            (P0 (yaoCycle3.start + i) != P0 (yaoCycle3.start + i + 1)) = true) =
          ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin yaoCycle3.numVertices)) := by
        change Finset.univ.filter
          (fun i : Fin 4 ↦ (decide ((0 + i).val ≠ 0) != decide ((0 + i + 1).val ≠ 0)) = true) =
          ({⟨0, by decide⟩, ⟨3, by decide⟩} : Finset (Fin 4))
        decide
      rw [hfilt, Finset.sum_pair (by decide)] at h1
      omega
    have hc03 : 4 ≤ walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨0, by decide⟩ +
        walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨3, by decide⟩ := by
      rw [hsuf, hsuf]; omega
    have hc12 := cut_two_ge_two_four (Γ := yaoCycle3) rfl rfl det
    rw [det_cost_eq_sum_walkEdgeCount, sum_fin_four (Γ := yaoCycle3) rfl,
      yaoCycle3_weights.1, yaoCycle3_weights.2.1, yaoCycle3_weights.2.2.1, yaoCycle3_weights.2.2.2]
    have h03r : (4 : ℝ) ≤ (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨0, by decide⟩ : ℝ) +
        (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨3, by decide⟩ : ℝ) := by exact_mod_cast hc03
    have h12r : (2 : ℝ) ≤ (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨1, by decide⟩ : ℝ) +
        (walkEdgeCount yaoCycle3 (det.walk yaoCycle3) ⟨2, by decide⟩ : ℝ) := by exact_mod_cast hc12
    nlinarith [yaoX_gt_two]

private theorem yao_det_avg_ge (det : DetCycleAlg) :
    1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2) ≤
      yaoP / 4 * det.cost yaoCycle1 + yaoP / 4 * det.cost yaoCycle2 +
        (1 - 2 * yaoP) / (2 + 2 * yaoX) * det.cost yaoCycle3 := by
  have hc1 : 4 ≤ det.cost yaoCycle1 := opt_yaoCycle1 ▸ det.opt_le_cost yaoCycle1
  have hc2 : 4 ≤ det.cost yaoCycle2 := opt_yaoCycle2 ▸ det.opt_le_cost yaoCycle2
  have hc3 : 2 + 2 * yaoX ≤ det.cost yaoCycle3 := opt_yaoCycle3 ▸ det.opt_le_cost yaoCycle3
  have hp0 : 0 < yaoP := yaoP_pos
  have h1m2p : 0 < 1 - 2 * yaoP := by linarith [yaoP_two_lt_one]
  have hx0 : 0 < 2 + 2 * yaoX := by linarith [yaoX_gt_two]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 8 + 3 * Real.sqrt 2 ≠ 0 := by positivity
  have hdenx : 2 + 2 * yaoX ≠ 0 := ne_of_gt hx0
  have hid1 : yaoP / 4 * (2 + yaoX) + yaoP / 4 * 4 +
      (1 - 2 * yaoP) / (2 + 2 * yaoX) * (2 + 2 * yaoX) =
      1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2) := by
    unfold yaoP yaoX
    have hden' : 2 + 2 * (2 + 2 * Real.sqrt 2) ≠ 0 := by positivity
    field_simp [hden, hden']
    ring
  have hid2 : yaoP / 4 * 4 + yaoP / 4 * 4 +
      (1 - 2 * yaoP) / (2 + 2 * yaoX) * (4 + 2 * yaoX) =
      1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2) := by
    unfold yaoP yaoX
    have hden' : 2 + 2 * (2 + 2 * Real.sqrt 2) ≠ 0 := by positivity
    field_simp [hden, hden']
    nlinarith [hsq2]
  have hview12 : ExecState.localView yaoCycle1 (ExecState.init yaoCycle1) =
      ExecState.localView yaoCycle2 (ExecState.init yaoCycle2) := by
    refine localView_eq_of_sameExec (Γ₁ := yaoCycle1) (Γ₂ := yaoCycle2) rfl
      (sameExec_init yaoCycle1 yaoCycle2)
      (by simp only [ExecState.init_plusExp, ExecState.init_minusExp]; decide) ?_ ?_
    · intro j hj
      simp only [ExecState.init_plusExp, Nat.le_zero] at hj
      subst hj
      exact yaoCycle1_weights.1.trans yaoCycle2_weights.1.symm
    · intro j hj
      simp only [ExecState.init_minusExp, Nat.le_zero] at hj
      subst hj
      exact yaoCycle1_weights.2.2.2.trans yaoCycle2_weights.2.2.2.symm
  have hact12 : det.actionAt yaoCycle1 0 = det.actionAt yaoCycle2 0 := by
    simp [DetCycleAlg.actionAt_eq, hview12]
  have hne := actionAt_zero_ne_stop det yaoCycle1
  cases h0 : det.actionAt yaoCycle1 0 with
  | stop => exact absurd h0 hne
  | stepMinus =>
    rcases yao_case_stepMinus det h0 with h1 | h3
    · have h1' : yaoP / 4 * (2 + yaoX) ≤ yaoP / 4 * det.cost yaoCycle1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h2' : yaoP / 4 * 4 ≤ yaoP / 4 * det.cost yaoCycle2 :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h3' : (1 - 2 * yaoP) / (2 + 2 * yaoX) * (2 + 2 * yaoX) ≤
          (1 - 2 * yaoP) / (2 + 2 * yaoX) * det.cost yaoCycle3 :=
        mul_le_mul_of_nonneg_left hc3 (by positivity)
      linarith
    · have h1' : yaoP / 4 * 4 ≤ yaoP / 4 * det.cost yaoCycle1 :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      have h2' : yaoP / 4 * 4 ≤ yaoP / 4 * det.cost yaoCycle2 :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h3' : (1 - 2 * yaoP) / (2 + 2 * yaoX) * (4 + 2 * yaoX) ≤
          (1 - 2 * yaoP) / (2 + 2 * yaoX) * det.cost yaoCycle3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
  | stepPlus =>
    rw [hact12] at h0
    rcases yao_case_stepPlus det h0 with h2 | h3
    · have h1' : yaoP / 4 * 4 ≤ yaoP / 4 * det.cost yaoCycle1 :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      have h2' : yaoP / 4 * (2 + yaoX) ≤ yaoP / 4 * det.cost yaoCycle2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h3' : (1 - 2 * yaoP) / (2 + 2 * yaoX) * (2 + 2 * yaoX) ≤
          (1 - 2 * yaoP) / (2 + 2 * yaoX) * det.cost yaoCycle3 :=
        mul_le_mul_of_nonneg_left hc3 (by positivity)
      linarith
    · have h1' : yaoP / 4 * 4 ≤ yaoP / 4 * det.cost yaoCycle1 :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      have h2' : yaoP / 4 * 4 ≤ yaoP / 4 * det.cost yaoCycle2 :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h3' : (1 - 2 * yaoP) / (2 + 2 * yaoX) * (4 + 2 * yaoX) ≤
          (1 - 2 * yaoP) / (2 + 2 * yaoX) * det.cost yaoCycle3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith

/-- **Theorem 3 (`thm:lowerbound`)** (Section 1 & Section 4 of `arXiv:2607.11203`): every
randomized algorithm for online graph exploration on cycles has competitive ratio at least
`1 + √2 / (8 + 3√2)`. -/
theorem randomized_lower_bound (alg : RandCycleAlg.{u}) :
    ENNReal.ofReal (1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2)) ≤ alg.competitiveRatio := by
  let _ := alg.instMeasurableSpace
  let _ := alg.instIsProbabilityMeasure
  rw [RandCycleAlg.competitiveRatio_eq_sInf]
  apply le_sInf
  intro ρ hρ
  have hp0 : 0 ≤ yaoP / 4 := by have := yaoP_pos; positivity
  have hq0 : 0 ≤ (1 - 2 * yaoP) / (2 + 2 * yaoX) := by
    have := yaoP_two_lt_one; have := yaoX_gt_two; positivity
  have hm1 : Measurable (fun ω ↦ ENNReal.ofReal ((alg.det ω).cost yaoCycle1)) :=
    ENNReal.measurable_ofReal.comp (alg.measurable_cost yaoCycle1)
  have hm2 : Measurable (fun ω ↦ ENNReal.ofReal ((alg.det ω).cost yaoCycle2)) :=
    ENNReal.measurable_ofReal.comp (alg.measurable_cost yaoCycle2)
  have hm3 : Measurable (fun ω ↦ ENNReal.ofReal ((alg.det ω).cost yaoCycle3)) :=
    ENNReal.measurable_ofReal.comp (alg.measurable_cost yaoCycle3)
  have h1 := hρ yaoCycle1
  have h2 := hρ yaoCycle2
  have h3 := hρ yaoCycle3
  rw [opt_yaoCycle1] at h1
  rw [opt_yaoCycle2] at h2
  rw [opt_yaoCycle3] at h3
  have hmul_sum :
      ENNReal.ofReal (yaoP / 4) * (ρ * ENNReal.ofReal 4) +
      ENNReal.ofReal (yaoP / 4) * (ρ * ENNReal.ofReal 4) +
      ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) * (ρ * ENNReal.ofReal (2 + 2 * yaoX)) =
      ρ := by
    have h4ne : (4 : ℝ) ≠ 0 := by norm_num
    have hxne : 2 + 2 * yaoX ≠ 0 := by linarith [yaoX_gt_two]
    have ha : ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal 4 = ENNReal.ofReal yaoP := by
      rw [← ENNReal.ofReal_mul hp0]; congr 1; field_simp [h4ne]
    have hb : ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) * ENNReal.ofReal (2 + 2 * yaoX) =
        ENNReal.ofReal (1 - 2 * yaoP) := by
      rw [← ENNReal.ofReal_mul hq0]; congr 1; exact div_mul_cancel₀ _ hxne
    have hsum1 :
        ENNReal.ofReal yaoP + ENNReal.ofReal yaoP + ENNReal.ofReal (1 - 2 * yaoP) = 1 := by
      have hp' : 0 ≤ yaoP := le_of_lt yaoP_pos
      have h1m : 0 ≤ 1 - 2 * yaoP := by linarith [yaoP_two_lt_one]
      rw [← ENNReal.ofReal_add hp' hp', ← ENNReal.ofReal_add (by linarith) h1m]
      have : yaoP + yaoP + (1 - 2 * yaoP) = 1 := by ring
      rw [this, ENNReal.ofReal_one]
    calc ENNReal.ofReal (yaoP / 4) * (ρ * ENNReal.ofReal 4) +
          ENNReal.ofReal (yaoP / 4) * (ρ * ENNReal.ofReal 4) +
          ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) * (ρ * ENNReal.ofReal (2 + 2 * yaoX))
        = ρ * (ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal 4 +
            ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal 4 +
            ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) *
              ENNReal.ofReal (2 + 2 * yaoX)) := by ring
      _ = ρ * (ENNReal.ofReal yaoP + ENNReal.ofReal yaoP + ENNReal.ofReal (1 - 2 * yaoP)) := by
          rw [ha, hb]
      _ = ρ := by rw [hsum1, mul_one]
  calc ENNReal.ofReal (1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2))
      = ∫⁻ _ : alg.Ω, ENNReal.ofReal (1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2)) ∂alg.measure := by
        simp [MeasureTheory.lintegral_const]
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle1) +
          ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle2) +
          ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) *
            ENNReal.ofReal ((alg.det ω).cost yaoCycle3)) ∂alg.measure := by
        refine MeasureTheory.lintegral_mono fun ω ↦ ?_
        have havg := yao_det_avg_ge (alg.det ω)
        have hnn1 : 0 ≤ yaoP / 4 * (alg.det ω).cost yaoCycle1 :=
          mul_nonneg hp0 ((alg.det ω).cost_nonneg _)
        have hnn2 : 0 ≤ yaoP / 4 * (alg.det ω).cost yaoCycle2 :=
          mul_nonneg hp0 ((alg.det ω).cost_nonneg _)
        have hnn3 : 0 ≤ (1 - 2 * yaoP) / (2 + 2 * yaoX) * (alg.det ω).cost yaoCycle3 :=
          mul_nonneg hq0 ((alg.det ω).cost_nonneg _)
        calc ENNReal.ofReal (1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2))
            ≤ ENNReal.ofReal (yaoP / 4 * (alg.det ω).cost yaoCycle1 +
                yaoP / 4 * (alg.det ω).cost yaoCycle2 +
                (1 - 2 * yaoP) / (2 + 2 * yaoX) * (alg.det ω).cost yaoCycle3) :=
              ENNReal.ofReal_le_ofReal havg
          _ = ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle1) +
              ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle2) +
              ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) *
                ENNReal.ofReal ((alg.det ω).cost yaoCycle3) := by
              rw [ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
                ENNReal.ofReal_add hnn1 hnn2,
                ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul hq0]
    _ = ENNReal.ofReal (yaoP / 4) * alg.expectedCost yaoCycle1 +
        ENNReal.ofReal (yaoP / 4) * alg.expectedCost yaoCycle2 +
        ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) * alg.expectedCost yaoCycle3 := by
        have hm1c : Measurable
            (fun ω ↦ ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle1)) :=
          hm1.const_mul _
        have hm2c : Measurable
            (fun ω ↦ ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle2)) :=
          hm2.const_mul _
        have hm12c : Measurable (fun ω ↦
            ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle1) +
              ENNReal.ofReal (yaoP / 4) * ENNReal.ofReal ((alg.det ω).cost yaoCycle2)) :=
          hm1c.add hm2c
        rw [MeasureTheory.lintegral_add_left hm12c, MeasureTheory.lintegral_add_left hm1c,
          MeasureTheory.lintegral_const_mul _ hm1,
          MeasureTheory.lintegral_const_mul _ hm2,
          MeasureTheory.lintegral_const_mul _ hm3]
        simp [RandCycleAlg.expectedCost_eq_lintegral]
    _ ≤ ENNReal.ofReal (yaoP / 4) * (ρ * ENNReal.ofReal 4) +
        ENNReal.ofReal (yaoP / 4) * (ρ * ENNReal.ofReal 4) +
        ENNReal.ofReal ((1 - 2 * yaoP) / (2 + 2 * yaoX)) *
          (ρ * ENNReal.ofReal (2 + 2 * yaoX)) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h1 zero_le)
            (mul_le_mul_of_nonneg_left h2 zero_le))
          (mul_le_mul_of_nonneg_left h3 zero_le)
    _ = ρ := hmul_sum

/-- Real-valued corollary of Theorem 3 (`thm:lowerbound`): any finite competitive ratio `ρ` of a
randomized algorithm satisfies `1 + √2 / (8 + 3√2) ≤ ρ`. -/
theorem randomized_lower_bound_isCompetitive {alg : RandCycleAlg.{u}} {ρ : ℝ}
    (hcomp : alg.IsCompetitive ρ) :
    1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2) ≤ ρ :=
  RandCycleAlg.le_of_competitiveRatio_ge
    (le_trans zero_le_one (RandCycleAlg.one_le_of_isCompetitive hcomp))
    (randomized_lower_bound alg) hcomp

end Papers.arxiv_2607_11203
