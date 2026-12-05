module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09847.AdderTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Formalization Note Witness: Section 2.4.2 Concurrent Uncomputation Schedule

This module constructs a compiling counterexample witnessing the pebbling conflict in Section 2.4.2
(`subsec:efficient_uncompute`, `main.tex:972-985`) of Sun and Borissov (`arXiv:2604.09847`).

Section 2.4.2 proposes uncomputing level `d - 2` concurrently with computing level `d` beginning at
`d = 3`, asserting that all intermediate partial sums are reset to `|0⟩` once the procedure
finishes. For `n = 8` (three tree levels `d = 1, 2, 3`), uncomputing level `1` concurrently with
computing level `3` (equivalent in unitary action on the intermediate registers to executing level
`3` followed by `L₁†`) resets `α^{(1, 0)}` to `|0⟩` *before* `L₂†` runs. Because `L₂†` requires
`α^{(1, 0)}` as its control input to uncompute `α^{(2, 0)}`, the level-`2` output register
`nodeReg 8 2 0` is left nonzero on the valid `n = 8`, `x = 1`, `y = 1` input state.

The repaired full uncomputation schedule in `AdderTree.lean` (`parallelAdderTree`) runs forward
levels `1, …, ⌈log₂ n⌉` followed by reverse uncomputation of intermediate levels
`⌈log₂ n⌉ - 1, …, 1`, restoring every intermediate and scratch qubit to `|0⟩` while preserving the
`O(log² n)` depth, `O(log² n)` `T`-depth, exact Table 2 Toffoli/gate counts, and `< 2n²` ancilla
budget.

## Main definitions

* `Papers.arxiv_2604_09847.concurrentUncomputeSchedule_n8`: the `n = 8` Section 2.4.2 schedule
  `L₁ ; L₂ ; L₃ ; L₁† ; L₂†`.
* `Papers.arxiv_2604_09847.concurrentUncomputeInitState_n8`: valid `n = 8`, `x = 1`, `y = 1`
  partial-product basis state.

## Main results

* `Papers.arxiv_2604_09847.concurrentUncomputeInitState_n8_spec`: non-vacuity witness showing
  that `concurrentUncomputeInitState_n8` satisfies every standing precondition of the adder tree.
* `Papers.arxiv_2604_09847.concurrentUncompute_fails_n8`: proves that after running
  `concurrentUncomputeSchedule_n8` on `concurrentUncomputeInitState_n8`, bit `0` of
  `nodeReg 8 2 0` remains `true` and `readReg final (nodeReg 8 2 0) ≠ 0`.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

/-- The `n = 8` concurrent-uncomputation schedule of Section 2.4.2 (`main.tex:972-985`):
forward levels `1, 2, 3`, uncomputing level `1` at `d = 3` (before level `2` is uncomputed), and
then attempting to uncompute level `2`. Because `L₃` and `L₁†` act on disjoint intermediate/output
registers and leave the shared scratch workspace clean, running `L₃ ; L₁†` produces the exact same
state on all non-scratch registers as running `L₃ ‖ L₁†` on separate scratch blocks. -/
def concurrentUncomputeSchedule_n8 : LayeredCircuit :=
  adderTreeLevelCircuit 8 1 ++
  adderTreeLevelCircuit 8 2 ++
  adderTreeLevelCircuit 8 3 ++
  (adderTreeLevelCircuit 8 1).rev ++
  (adderTreeLevelCircuit 8 2).rev

/-- Valid `n = 8`, `x = 1`, `y = 1` initial state at the entry to `parallel_adder_tree`:
`α^{(0, 0)} = 1` (wire `2 * 8 + 2 * 8 ^ 2 = 144` set to `true`), `α^{(0, r)} = 0` for `1 ≤ r < 8`,
and all output and Pool C ancilla wires `[16, 144)` clean (`false`). -/
def concurrentUncomputeInitState_n8 : Fin (totalWires 8) → Bool :=
  fun i => decide (i.val = 144)

private theorem clog_two_eight : Nat.clog 2 8 = 3 := by decide

theorem concurrentUncomputeSchedule_n8_valid :
    LayeredCircuit.Valid (totalWires 8) concurrentUncomputeSchedule_n8 := by
  have hc := clog_two_eight
  refine LayeredCircuit.Valid.append
    (LayeredCircuit.Valid.append
      (LayeredCircuit.Valid.append
        (LayeredCircuit.Valid.append
          (adderTreeLevelCircuit_valid (n := 8) (d := 1) (by omega) (by omega) (by omega))
          (adderTreeLevelCircuit_valid (n := 8) (d := 2) (by omega) (by omega) (by omega)))
        (adderTreeLevelCircuit_valid (n := 8) (d := 3) (by omega) (by omega) (by omega)))
      (adderTreeLevelCircuit_valid (n := 8) (d := 1) (by omega) (by omega) (by omega)).rev)
    (adderTreeLevelCircuit_valid (n := 8) (d := 2) (by omega) (by omega) (by omega)).rev

/-- Non-vacuity witness: `concurrentUncomputeInitState_n8` satisfies every standing precondition
of `parallelAdderTree_exec` for `n = 8`, `x = 1`, `y = 1`. -/
theorem concurrentUncomputeInitState_n8_spec :
    (∀ r < 8, readReg concurrentUncomputeInitState_n8 (partialProdReg 8 r) = partialProd 1 1 r) ∧
    (∀ w, 2 * 8 ≤ w → w < 2 * 8 + 2 * 8 ^ 2 →
      readBit concurrentUncomputeInitState_n8 w = false) := by
  refine ⟨fun r hr => ?_, fun w _ hw2 => ?_⟩
  · have hlt_pp : partialProd 1 1 r < 2 ^ (partialProdReg 8 r).length := by
      rw [partialProdReg_eq, length_regRange]
      exact partialProd_lt (n := 8) (by norm_num) r
    refine readReg_eq_of_testBit _ _ _ hlt_pp fun k hk => ?_
    rw [partialProdReg_eq, length_regRange] at hk
    simp only [partialProdReg_eq, getElem_regRange]
    rw [readBit_of_lt _ (by rw [totalWires_eq]; omega)]
    rw [partialProd_testBit]
    simp only [concurrentUncomputeInitState_n8]
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have ht : (1 : ℕ).testBit k = false := Nat.testBit_lt_two_pow (by
          have : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega)
        rw [ht, Bool.and_false, decide_eq_false_iff_not]; omega
    · have ht : (1 : ℕ).testBit r = false := Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      rw [ht, Bool.false_and, decide_eq_false_iff_not]; omega
  · rw [readBit_of_lt _ (by rw [totalWires_eq]; omega)]
    simp only [concurrentUncomputeInitState_n8, decide_eq_false_iff_not]
    omega

private theorem mem_wires_rev_local {C : LayeredCircuit} {w : ℕ} :
    w ∈ LayeredCircuit.wires C.rev ↔ w ∈ LayeredCircuit.wires C := by
  induction C with
  | nil =>
    have hnil : LayeredCircuit.rev [] = [] := by
      have : (LayeredCircuit.rev []).length = 0 := by
        rw [← LayeredCircuit.depth_eq_length, LayeredCircuit.depth_rev]; simp
      exact List.eq_nil_of_length_eq_zero this
    rw [hnil]
  | cons L Cs ih =>
    rw [LayeredCircuit.rev_cons, LayeredCircuit.wires_append, LayeredCircuit.wires_cons,
      List.mem_append, List.mem_append, ih]
    simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.mem_append,
      List.not_mem_nil, or_false, RevLayer.mem_wires_iff, List.mem_reverse]
    exact or_comm

private theorem exec_agree_on_wires_local {W : ℕ} (C : LayeredCircuit) (u v : Fin W → Bool)
    (h : ∀ w ∈ LayeredCircuit.wires C, readBit u w = readBit v w) :
    ∀ w ∈ LayeredCircuit.wires C,
      readBit (LayeredCircuit.exec C u) w = readBit (LayeredCircuit.exec C v) w := by
  have hall : ∀ (ls : List ℕ) (u v : Fin W → Bool),
      (∀ c ∈ ls, readBit u c = readBit v c) →
      ls.all (readBit u) = ls.all (readBit v) := by
    intro ls u v hls
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp [hls a (List.mem_cons_self ..), ih fun c hc => hls c (List.mem_cons_of_mem _ hc)]
  have hgate : ∀ (g : RevGate) (u v : Fin W → Bool),
      (∀ w ∈ g.wires, readBit u w = readBit v w) →
      ∀ w ∈ g.wires, readBit (g.step u) w = readBit (g.step v) w := by
    intro g u v huv w hw
    rw [RevGate.readBit_step, RevGate.readBit_step, huv w hw]
    congr 2
    exact hall g.controls u v fun c hc =>
      huv c (by rw [RevGate.wires_eq]; exact List.mem_cons_of_mem _ hc)
  have hlist : ∀ (gs : List RevGate) (u v : Fin W → Bool),
      (∀ w ∈ RevLayer.wires gs, readBit u w = readBit v w) →
      ∀ w ∈ RevLayer.wires gs,
        readBit (LayeredCircuit.exec [gs] u) w = readBit (LayeredCircuit.exec [gs] v) w := by
    intro gs
    induction gs with
    | nil => intro u v _ w hw; simp at hw
    | cons g gs ih =>
      intro u v huv w hw
      rw [LayeredCircuit.exec_singleton_cons, LayeredCircuit.exec_singleton_cons]
      have hstep_eq : ∀ w' ∈ RevLayer.wires (g :: gs),
          readBit (g.step u) w' = readBit (g.step v) w' := by
        intro w' hw'
        by_cases hwg : w' ∈ g.wires
        · exact hgate g u v (fun z hz =>
            huv z (by rw [RevLayer.wires_cons]; exact List.mem_append_left _ hz)) w' hwg
        · have hne : w' ≠ g.target := fun he =>
            hwg (by rw [RevGate.wires_eq, he]; exact List.mem_cons_self ..)
          rw [RevGate.readBit_step, RevGate.readBit_step]
          simp only [hne, false_and, decide_false, Bool.false_and, Bool.xor_false]
          exact huv w' hw'
      by_cases hgs : w ∈ RevLayer.wires gs
      · exact ih (g.step u) (g.step v) (fun w' hw' =>
          hstep_eq w' (by rw [RevLayer.wires_cons]; exact List.mem_append_right _ hw')) w hgs
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hgs),
          LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hgs)]
        exact hstep_eq w hw
  revert u v
  induction C with
  | nil => intro u v _ w hw; simp [LayeredCircuit.wires_nil] at hw
  | cons L' Cs ih =>
    intro u v huv w hw
    rw [LayeredCircuit.exec_cons L' Cs u, LayeredCircuit.exec_cons L' Cs v]
    have hL_eq : ∀ w' ∈ LayeredCircuit.wires (L' :: Cs),
        readBit (LayeredCircuit.exec [L'] u) w' = readBit (LayeredCircuit.exec [L'] v) w' := by
      intro w' hw'
      by_cases hwL : w' ∈ RevLayer.wires L'
      · exact hlist L' u v (fun z hz =>
          huv z (by rw [LayeredCircuit.wires_cons]; exact List.mem_append_left _ hz)) w' hwL
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hwL),
          LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hwL)]
        exact huv w' hw'
    by_cases hCs : w ∈ LayeredCircuit.wires Cs
    · exact ih _ _ (fun w' hw' =>
        hL_eq w' (by rw [LayeredCircuit.wires_cons]; exact List.mem_append_right _ hw')) w hCs
    · rw [LayeredCircuit.readBit_exec_of_notMem_wires hCs,
        LayeredCircuit.readBit_exec_of_notMem_wires hCs]
      exact hL_eq w hw

/-- **Disproof of Section 2.4.2 concurrent uncomputation (`main.tex:972-985`)**: executing
`concurrentUncomputeSchedule_n8` on the valid `n = 8`, `x = 1`, `y = 1` state
`concurrentUncomputeInitState_n8` leaves bit `0` of the intermediate level-`2` register
`nodeReg 8 2 0` equal to `true` (and hence `readReg final (nodeReg 8 2 0) ≠ 0`), because
uncomputing level `1` at `d = 3` clears `nodeReg 8 1 0` before `L₂†` uses it to uncompute
`nodeReg 8 2 0`. -/
theorem concurrentUncompute_fails_n8 :
    let final := LayeredCircuit.exec concurrentUncomputeSchedule_n8 concurrentUncomputeInitState_n8
    readBit final ((nodeReg 8 2 0).getD 0 0) = true ∧
    readReg final (nodeReg 8 2 0) ≠ 0 := by
  have hc := clog_two_eight
  have htc0 : treeNodeCount 8 0 = 8 := treeNodeCount_zero 8
  have htc1 : treeNodeCount 8 1 = 4 := by rw [treeNodeCount_eq (by omega)]; norm_num
  have htc2 : treeNodeCount 8 2 = 2 := by rw [treeNodeCount_eq (by omega)]; norm_num
  have htc3 : treeNodeCount 8 3 = 1 := by rw [treeNodeCount_eq (by omega)]; norm_num
  have hac1 : levelAdderCount 8 1 = 4 := by rw [levelAdderCount_eq_half, htc0]
  have hac2 : levelAdderCount 8 2 = 2 := by rw [levelAdderCount_eq_half, htc1]
  have hac3 : levelAdderCount 8 3 = 1 := by rw [levelAdderCount_eq_half, htc2]
  obtain ⟨hleaves, hclean⟩ := concurrentUncomputeInitState_n8_spec
  set s0 := concurrentUncomputeInitState_n8
  set L1 := adderTreeLevelCircuit 8 1
  set L2 := adderTreeLevelCircuit 8 2
  set L3 := adderTreeLevelCircuit 8 3
  set s1 := LayeredCircuit.exec L1 s0
  set s2 := LayeredCircuit.exec L2 s1
  set s3 := LayeredCircuit.exec L3 s2
  set s4 := LayeredCircuit.exec L1.rev s3
  set s5 := LayeredCircuit.exec L2.rev s4
  have hfin_eq : LayeredCircuit.exec concurrentUncomputeSchedule_n8 s0 = s5 := by
    simp only [concurrentUncomputeSchedule_n8, LayeredCircuit.exec_append, L1, L2, L3,
      s1, s2, s3, s4, s5]
  have hbase_le : ∀ d ≤ 3, levelOutBase 8 d ≤ scratchBase 8 := fun d hd => by
    rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
  have hscr_le : scratchBase 8 ≤ 2 * 8 + 2 * 8 ^ 2 := by
    have := scratch_end_le (n := 8) (by omega); omega
  have hscr_ge : 4 * 8 ≤ scratchBase 8 := scratchBase_ge_four_mul 8
  have h4_le_b : ∀ d, 4 * 8 ≤ levelOutBase 8 d := levelOutBase_ge_four_mul 8
  -- Level 1 execution
  have hprev0 : ∀ j < treeNodeCount 8 0,
      readReg s0 (nodeReg 8 0 j) =
        rangePartialSum 1 1 (treeNodeStart 0 j) (treeNodeSize 8 0 j) := by
    intro j hj
    have hj8 : j < 8 := by omega
    rw [nodeReg_zero, hleaves j hj8, treeNodeStart_eq, Nat.pow_zero, Nat.mul_one,
      treeNodeSize_zero hj8]
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [partialProd_testBit, rangePartialSum_eq_mul_slice]
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero]
    cases (1 : ℕ).testBit j <;> simp
  obtain ⟨hs1_val, hs1_out⟩ := adderTreeLevelCircuit_exec (n := 8) (d := 1) (xVal := 1) (yVal := 1)
    (by omega) (by omega) (by omega) (by norm_num) s0 hprev0
    (fun r hr w hw => by
      have hb := nodeReg_new_bounds (n := 8) (d := 1) (by omega) (by omega) (by omega) hr w hw
      have hne : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
      simp only [hne, ↓reduceIte] at hb
      have hle := nodeOutOffset_le (n := 8) (d := 1) (r := r + 1) (by omega)
      have hnext := levelOutBase_succ (n := 8) (d := 1) (by omega)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext
      have h1 := hbase_le 2 (by omega)
      have h2 := h4_le_b 1
      exact hclean w (by omega) (by omega))
    (fun w hw1 hw2 => hclean w (by omega) hw2)
  -- Level 2 execution
  obtain ⟨hs2_val, hs2_out⟩ := adderTreeLevelCircuit_exec (n := 8) (d := 2) (xVal := 1) (yVal := 1)
    (by omega) (by omega) (by omega) (by norm_num) s1 hs1_val
    (fun r hr w hw => by
      have hb := nodeReg_new_bounds (n := 8) (d := 2) (by omega) (by omega) (by omega) hr w hw
      have hne : (2 : ℕ) ≠ Nat.clog 2 8 := by omega
      simp only [hne, ↓reduceIte] at hb
      have hle := nodeOutOffset_le (n := 8) (d := 2) (r := r + 1) (by omega)
      have hnext := levelOutBase_succ (n := 8) (d := 2) (by omega)
      rw [show (2 : ℕ) + 1 = 3 by rfl] at hnext
      have h1 := hbase_le 3 (by omega)
      have h2 := h4_le_b 2
      have hnot1 : ∀ j < levelAdderCount 8 1, w ∉ nodeReg 8 1 j := by
        intro j hj hmem
        have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (by omega) (by omega) (by omega)
          hj w hmem
        have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne1, ↓reduceIte] at hb1
        have hle1 := nodeOutOffset_le (n := 8) (d := 1) (r := j + 1) (by omega)
        have hnext1 := levelOutBase_succ (n := 8) (d := 1) (by omega)
        rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext1
        omega
      rw [hs1_out w hnot1]
      exact hclean w (by omega) (by omega))
    (fun w hw1 hw2 => by
      have hnot1 : ∀ j < levelAdderCount 8 1, w ∉ nodeReg 8 1 j := by
        intro j hj hmem
        have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (by omega) (by omega) (by omega)
          hj w hmem
        have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne1, ↓reduceIte] at hb1
        have hle1 := nodeOutOffset_le (n := 8) (d := 1) (r := j + 1) (by omega)
        have hnext1 := levelOutBase_succ (n := 8) (d := 1) (by omega)
        rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext1
        have h1 := hbase_le 2 (by omega)
        omega
      rw [hs1_out w hnot1]
      exact hclean w (by omega) hw2)
  -- Level 3 execution
  obtain ⟨_, hs3_out⟩ := adderTreeLevelCircuit_exec (n := 8) (d := 3) (xVal := 1) (yVal := 1)
    (by omega) (by omega) (by omega) (by norm_num) s2 hs2_val
    (fun r hr w hw => by
      have hr0 : r = 0 := by omega
      subst hr0
      have hreg : nodeReg 8 3 0 = outputReg 8 := by
        simpa [hc] using nodeReg_root (n := 8) (by omega)
      rw [hreg, outputReg_eq, mem_regRange] at hw
      have hnot2 : ∀ j < levelAdderCount 8 2, w ∉ nodeReg 8 2 j := fun j hj hmem => by
        have hb2 := nodeReg_new_bounds (n := 8) (d := 2) (by omega) (by omega) (by omega)
          hj w hmem
        have hne2 : (2 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne2, ↓reduceIte] at hb2
        have h2 := h4_le_b 2
        omega
      have hnot1 : ∀ j < levelAdderCount 8 1, w ∉ nodeReg 8 1 j := fun j hj hmem => by
        have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (by omega) (by omega) (by omega)
          hj w hmem
        have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne1, ↓reduceIte] at hb1
        have h1 := h4_le_b 1
        omega
      rw [hs2_out w hnot2, hs1_out w hnot1]
      exact hclean w hw.1 (by omega))
    (fun w hw1 hw2 => by
      have hnot2 : ∀ j < levelAdderCount 8 2, w ∉ nodeReg 8 2 j := fun j hj hmem => by
        have hb2 := nodeReg_new_bounds (n := 8) (d := 2) (by omega) (by omega) (by omega)
          hj w hmem
        have hne2 : (2 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne2, ↓reduceIte] at hb2
        have hle2 := nodeOutOffset_le (n := 8) (d := 2) (r := j + 1) (by omega)
        have hnext2 := levelOutBase_succ (n := 8) (d := 2) (by omega)
        rw [show (2 : ℕ) + 1 = 3 by rfl] at hnext2
        have h1 := hbase_le 3 (by omega)
        omega
      have hnot1 : ∀ j < levelAdderCount 8 1, w ∉ nodeReg 8 1 j := fun j hj hmem => by
        have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (by omega) (by omega) (by omega)
          hj w hmem
        have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne1, ↓reduceIte] at hb1
        have hle1 := nodeOutOffset_le (n := 8) (d := 1) (r := j + 1) (by omega)
        have hnext1 := levelOutBase_succ (n := 8) (d := 1) (by omega)
        rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext1
        have h1 := hbase_le 2 (by omega)
        omega
      rw [hs2_out w hnot2, hs1_out w hnot1]
      exact hclean w (by omega) hw2)
  -- Level-1 wires are untouched by Level 2 outputs and Level 3 outputs
  have hL1_not_L2out : ∀ w ∈ LayeredCircuit.wires L1,
      ∀ j < levelAdderCount 8 2, w ∉ nodeReg 8 2 j := by
    intro w hw j hj hmem
    -- Every wire of L1 lies in some adderWireBlock 8 1 r (< levelOutBase 8 2 or ≥ scratchBase 8)
    have hb2 := nodeReg_new_bounds (n := 8) (d := 2) (by omega) (by omega) (by omega) hj w hmem
    have hne2 : (2 : ℕ) ≠ Nat.clog 2 8 := by omega
    simp only [hne2, ↓reduceIte] at hb2
    have hle2 := nodeOutOffset_le (n := 8) (d := 2) (r := j + 1) (by omega)
    have hnext2 := levelOutBase_succ (n := 8) (d := 2) (by omega)
    rw [show (2 : ℕ) + 1 = 3 by rfl] at hnext2
    have h3 := hbase_le 3 (by omega)
    obtain ⟨r, hr, hwb⟩ := adderTreeLevelCircuit_wires_mem_block (n := 8) (d := 1)
      (by omega) (by omega) (by omega) w hw
    rw [adderWireBlock_eq] at hwb
    simp only [List.mem_append, List.mem_singleton] at hwb
    have hmono0 : levelOutBase 8 (0 + 1) ≤ levelOutBase 8 2 := levelOutBase_mono (by omega)
    rcases hwb with (((h1 | h2) | h3) | rfl) | h5
    · rcases nodeReg_mem_bounds (n := 8) (d := 0) (by omega) (by omega) (by omega) w h1 with
        ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases nodeReg_mem_bounds (n := 8) (d := 0) (by omega) (by omega) (by omega) w h2 with
        ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (by omega) (by omega) (by omega) hr w h3
      have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
      simp only [hne1, ↓reduceIte] at hb1
      have hle1 := nodeOutOffset_le (n := 8) (d := 1) (r := r + 1) (by omega)
      have hnext1 := levelOutBase_succ (n := 8) (d := 1) (by omega)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext1
      omega
    · rw [adderCarry_eq] at hb2; omega
    · rw [adderAnc_eq, mem_regRange] at h5; omega
  have hL1_not_L3out : ∀ w ∈ LayeredCircuit.wires L1,
      ∀ j < levelAdderCount 8 3, w ∉ nodeReg 8 3 j := by
    intro w hw j hj hmem
    have hj0 : j = 0 := by omega
    subst hj0
    have hreg : nodeReg 8 3 0 = outputReg 8 := by simpa [hc] using nodeReg_root (n := 8) (by omega)
    rw [hreg, outputReg_eq, mem_regRange] at hmem
    have hge := (adderTreeLevelCircuit_wires_subset (n := 8) (d := 1) (by omega) (by omega)
      (by omega) w hw).1
    have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
    simp only [hne1, ↓reduceIte] at hge
    omega
  have hs3_eq_s1 : ∀ w ∈ LayeredCircuit.wires L1.rev, readBit s3 w = readBit s1 w := by
    intro w hw
    have hw1 : w ∈ LayeredCircuit.wires L1 := mem_wires_rev_local.mp hw
    rw [hs3_out w (hL1_not_L3out w hw1), hs2_out w (hL1_not_L2out w hw1)]
  -- Concrete head wires u0 = (nodeReg 8 1 0)[0] and w0 = (nodeReg 8 2 0)[0]
  set u0 := (nodeReg 8 1 0).getD 0 0
  set w0 := (nodeReg 8 2 0).getD 0 0
  have hlen_u : (nodeReg 8 1 0).length = 10 := by
    rw [nodeReg_length (n := 8) (d := 1) (r := 0) (by omega) (by omega) (by omega)]
    have hsz : treeNodeSize 8 1 0 = 2 := by
      have h := treeNodeSize_left (n := 8) (d := 2) (r := 0) (by omega) (by omega)
      simpa using h
    rw [hsz, regLen_of_ne_one (by omega)]
  have hlen_w : (nodeReg 8 2 0).length = 12 := by
    rw [nodeReg_length (n := 8) (d := 2) (r := 0) (by omega) (by omega) (by omega)]
    have hsz : treeNodeSize 8 2 0 = 4 := by
      have h := treeNodeSize_left (n := 8) (d := 3) (r := 0) (by omega) (by omega)
      simpa using h
    rw [hsz, regLen_of_ne_one (by omega)]
  have hu0_mem : u0 ∈ nodeReg 8 1 0 := by
    have h0 : 0 < (nodeReg 8 1 0).length := by omega
    have heq : u0 = (nodeReg 8 1 0)[0]'h0 := by
      simp [u0, List.getD_eq_getElem?_getD, h0]
    rw [heq]; exact List.getElem_mem h0
  have hw0_mem : w0 ∈ nodeReg 8 2 0 := by
    have h0 : 0 < (nodeReg 8 2 0).length := by omega
    have heq : w0 = (nodeReg 8 2 0)[0]'h0 := by
      simp [w0, List.getD_eq_getElem?_getD, h0]
    rw [heq]; exact List.getElem_mem h0
  -- After L1.rev, u0 is reset to false
  have hs4_u0 : readBit s4 u0 = false := by
    have hs0_u0 : readBit s0 u0 = false := by
      have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (r := 0) (by omega) (by omega) (by omega)
        (by omega) u0 hu0_mem
      have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
      simp only [hne1, ↓reduceIte] at hb1
      have hle1 := nodeOutOffset_le (n := 8) (d := 1) (r := 0 + 1) (by omega)
      have hnext1 := levelOutBase_succ (n := 8) (d := 1) (by omega)
      rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext1
      have h1 := hbase_le 2 (by omega)
      have h2 := h4_le_b 1
      exact hclean u0 (by omega) (by omega)
    by_cases hmem : u0 ∈ LayeredCircuit.wires L1.rev
    · rw [exec_agree_on_wires_local L1.rev s3 s1 hs3_eq_s1 u0 hmem,
        (adderTreeLevelCircuit_valid (n := 8) (d := 1) (by omega) (by omega)
          (by omega)).exec_rev_exec, hs0_u0]
    · have hnot1 : u0 ∉ LayeredCircuit.wires L1 := fun h => hmem (mem_wires_rev_local.mpr h)
      have hnot2 : ∀ j < levelAdderCount 8 2, u0 ∉ nodeReg 8 2 j := fun j hj h => by
        have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (r := 0) (by omega) (by omega) (by omega)
          (by omega) u0 hu0_mem
        have hb2 := nodeReg_new_bounds (n := 8) (d := 2) (by omega) (by omega) (by omega)
          hj u0 h
        have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
        have hne2 : (2 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne1, ↓reduceIte] at hb1
        simp only [hne2, ↓reduceIte] at hb2
        have hle1 := nodeOutOffset_le (n := 8) (d := 1) (r := 0 + 1) (by omega)
        have hnext1 := levelOutBase_succ (n := 8) (d := 1) (by omega)
        rw [show (1 : ℕ) + 1 = 2 by rfl] at hnext1
        omega
      have hnot3 : ∀ j < levelAdderCount 8 3, u0 ∉ nodeReg 8 3 j := fun j hj h => by
        have hj0 : j = 0 := by omega
        subst hj0
        have hreg : nodeReg 8 3 0 = outputReg 8 := by
          simpa [hc] using nodeReg_root (n := 8) (by omega)
        rw [hreg, outputReg_eq, mem_regRange] at h
        have hb1 := nodeReg_new_bounds (n := 8) (d := 1) (r := 0) (by omega) (by omega) (by omega)
          (by omega) u0 hu0_mem
        have hne1 : (1 : ℕ) ≠ Nat.clog 2 8 := by omega
        simp only [hne1, ↓reduceIte] at hb1
        have h2 := h4_le_b 1
        omega
      rw [LayeredCircuit.readBit_exec_of_notMem_wires hmem s3, hs3_out u0 hnot3, hs2_out u0 hnot2,
        LayeredCircuit.readBit_exec_of_notMem_wires hnot1 s0, hs0_u0]
  -- After L1.rev, w0 is still true (untouched by L3 and L1.rev)
  have hs4_w0 : readBit s4 w0 = true := by
    have hw0_not_L1 : w0 ∉ LayeredCircuit.wires L1.rev := fun h =>
      hL1_not_L2out w0 (mem_wires_rev_local.mp h) 0 (by omega) hw0_mem
    have hw0_not_L3 : ∀ j < levelAdderCount 8 3, w0 ∉ nodeReg 8 3 j := fun j hj h => by
      have hj0 : j = 0 := by omega
      subst hj0
      have hreg : nodeReg 8 3 0 = outputReg 8 := by
        simpa [hc] using nodeReg_root (n := 8) (by omega)
      rw [hreg, outputReg_eq, mem_regRange] at h
      have hb2 := nodeReg_new_bounds (n := 8) (d := 2) (r := 0) (by omega) (by omega) (by omega)
        (by omega) w0 hw0_mem
      have hne2 : (2 : ℕ) ≠ Nat.clog 2 8 := by omega
      simp only [hne2, ↓reduceIte] at hb2
      have h2 := h4_le_b 2
      omega
    rw [LayeredCircuit.readBit_exec_of_notMem_wires hw0_not_L1 s3, hs3_out w0 hw0_not_L3]
    have hval2 := hs2_val 0 (by omega)
    have hrps : rangePartialSum 1 1 (treeNodeStart 2 0) (treeNodeSize 8 2 0) = 1 := by
      have hsz : treeNodeSize 8 2 0 = 4 := by
        have h := treeNodeSize_left (n := 8) (d := 3) (r := 0) (by omega) (by omega)
        simpa using h
      rw [hsz, treeNodeStart_eq, Nat.zero_mul, rangePartialSum_eq_mul_slice, mul_one]
      decide
    rw [hrps] at hval2
    have htb := congrArg (fun m => m.testBit 0) hval2
    rw [testBit_readReg] at htb
    have h0 : 0 < (nodeReg 8 2 0).length := by omega
    simp only [h0, ↓reduceDIte] at htb
    have heq : w0 = (nodeReg 8 2 0)[0]'h0 := by simp [w0, List.getD_eq_getElem?_getD, h0]
    rw [heq]
    simpa using htb
  -- Now invert L2 via Valid.exec_exec_rev and adderTreeLevelCircuit_exec_eq_foldl
  have hL2_s5 : LayeredCircuit.exec L2 s5 = s4 :=
    (adderTreeLevelCircuit_valid (n := 8) (d := 2) (by omega) (by omega)
      (by omega)).exec_exec_rev s4
  have hfold := adderTreeLevelCircuit_exec_eq_foldl (n := 8) (d := 2) (by omega) (by omega)
    (by omega) s5
  rw [hL2_s5, hac2] at hfold
  have hrange2 : List.range 2 = [0, 1] := by decide
  rw [hrange2] at hfold
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hfold
  set C0 := modifiedAdderCircuit 8
    (treeNodeSize 8 1 0) (treeNodeSize 8 1 1)
    (nodeReg 8 1 0) (nodeReg 8 1 1) (nodeReg 8 2 0) (adderCarry 8 0) (adderAnc 8 0)
  set C1 := modifiedAdderCircuit 8
    (treeNodeSize 8 1 2) (treeNodeSize 8 1 3)
    (nodeReg 8 1 2) (nodeReg 8 1 3) (nodeReg 8 2 1) (adderCarry 8 1) (adderAnc 8 1)
  have hC1_wires : ∀ w ∈ LayeredCircuit.wires C1, w ∈ adderWireBlock 8 2 1 := by
    intro w hw
    rw [show C1 = modifiedAdderStage12 8 (treeNodeSize 8 1 2) (treeNodeSize 8 1 3)
        (nodeReg 8 1 2) (nodeReg 8 1 3) (nodeReg 8 2 1) (adderCarry 8 1) (adderAnc 8 1) ++
      modifiedAdderStage3 8 (treeNodeSize 8 1 2) (treeNodeSize 8 1 3)
        (nodeReg 8 1 3) (nodeReg 8 2 1) (adderCarry 8 1) (adderAnc 8 1) from
      modifiedAdderCircuit_eq .., LayeredCircuit.wires_append, List.mem_append] at hw
    have hL1 : treeNodeSize 8 1 2 = 2 := by
      simpa using treeNodeSize_left (n := 8) (d := 2) (r := 1) (by omega) (by omega)
    have ⟨hR1, hRle⟩ := treeNodeSize_right_bounds (n := 8) (d := 2) (r := 1) (by omega) (by omega)
    have hR1' : 1 ≤ treeNodeSize 8 1 3 := by simpa using hR1
    have hRle' : treeNodeSize 8 1 3 ≤ 2 := by simpa using hRle
    have hlenL := nodeReg_length (n := 8) (d := 1) (r := 2) (by omega) (by omega) (by omega)
    have hlenR := nodeReg_length (n := 8) (d := 1) (r := 3) (by omega) (by omega) (by omega)
    have hlenO : (nodeReg 8 2 1).length = 8 + treeNodeSize 8 1 2 + treeNodeSize 8 1 3 := by
      rw [nodeReg_length (n := 8) (d := 2) (r := 1) (by omega) (by omega) (by omega)]
      have hadd := treeNodeSize_add (n := 8) (d := 2) (r := 1) (by omega) (by omega) (by omega)
      have hadd' : treeNodeSize 8 1 2 + treeNodeSize 8 1 3 = treeNodeSize 8 2 1 := by
        simpa using hadd
      rw [← hadd', regLen_of_ne_one (by omega)]; omega
    have hanc : draperAncCount 8 ≤ (adderAnc 8 1).length := by
      have := draperAncCount_le 8; rw [adderAnc_eq, length_regRange]; omega
    rw [adderWireBlock_eq]
    rcases hw with h1 | h2
    · exact modifiedAdderStage12_wires_subset (by omega) (by omega) hR1' (fun _ => by omega)
        hlenL hlenR hlenO hanc w h1
    · exact modifiedAdderStage3_wires_subset (by omega) hR1' (fun _ => by omega) (by omega)
        hlenR hlenO hanc w h2
  have hu0_not_C1 : u0 ∉ LayeredCircuit.wires C1 := fun h =>
    adderWireBlock_disjoint (n := 8) (d := 2) (r₁ := 0) (r₂ := 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) u0
      (by rw [adderWireBlock_eq]; simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl hu0_mem))))
      (hC1_wires u0 h)
  have hw0_not_C1 : w0 ∉ LayeredCircuit.wires C1 := fun h =>
    adderWireBlock_disjoint (n := 8) (d := 2) (r₁ := 0) (r₂ := 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) w0
      (by rw [adderWireBlock_eq]; simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inr hw0_mem)))
      (hC1_wires w0 h)
  have hL0_sz : treeNodeSize 8 1 0 = 2 := by
    simpa using treeNodeSize_left (n := 8) (d := 2) (r := 0) (by omega) (by omega)
  have ⟨hR0_1, hR0_le⟩ := treeNodeSize_right_bounds (n := 8) (d := 2) (r := 0) (by omega) (by omega)
  have hR0_1' : 1 ≤ treeNodeSize 8 1 1 := by simpa using hR0_1
  have hR0_le' : treeNodeSize 8 1 1 ≤ 2 := by simpa using hR0_le
  have hlenO0 : (nodeReg 8 2 0).length = 8 + treeNodeSize 8 1 0 + treeNodeSize 8 1 1 := by
    rw [nodeReg_length (n := 8) (d := 2) (r := 0) (by omega) (by omega) (by omega)]
    have hadd := treeNodeSize_add (n := 8) (d := 2) (r := 0) (by omega) (by omega) (by omega)
    have hadd' : treeNodeSize 8 1 0 + treeNodeSize 8 1 1 = treeNodeSize 8 2 0 := by
      simpa using hadd
    rw [← hadd', regLen_of_ne_one (by omega)]; omega
  have hanc0 : draperAncCount 8 ≤ (adderAnc 8 0).length := by
    have := draperAncCount_le 8; rw [adderAnc_eq, length_regRange]; omega
  have hnd0 := adderWireBlock_eq 8 2 0 ▸
    adderWireBlock_nodup (n := 8) (d := 2) (r := 0) (by omega) (by omega) (by omega) (by omega)
  have hlt0 := adderWireBlock_eq 8 2 0 ▸
    adderWireBlock_lt (n := 8) (d := 2) (r := 0) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hC0_u, hC0_w⟩ := modifiedAdderCircuit_exec_head (by omega) (by omega) hR0_1' (by omega)
    (nodeReg_length (n := 8) (d := 1) (r := 0) (by omega) (by omega) (by omega))
    (nodeReg_length (n := 8) (d := 1) (r := 1) (by omega) (by omega) (by omega))
    hlenO0 hanc0 hnd0 hlt0 s5
  have hs4_u_eq : readBit s4 u0 = readBit s5 u0 := by
    rw [hfold, LayeredCircuit.readBit_exec_of_notMem_wires hu0_not_C1, hC0_u]
  have hs4_w_eq : readBit s4 w0 = (readBit s5 w0 ^^ readBit s5 u0) := by
    rw [hfold, LayeredCircuit.readBit_exec_of_notMem_wires hw0_not_C1, hC0_w]
  have hs5_u0 : readBit s5 u0 = false := by rw [← hs4_u_eq, hs4_u0]
  have hs5_w0 : readBit s5 w0 = true := by
    rw [hs5_u0, Bool.xor_false] at hs4_w_eq
    rw [← hs4_w_eq, hs4_w0]
  rw [hfin_eq]
  refine ⟨hs5_w0, fun hzero => ?_⟩
  have htb := congrArg (fun m => m.testBit 0) hzero
  rw [testBit_readReg] at htb
  have h0 : 0 < (nodeReg 8 2 0).length := by omega
  simp only [h0, ↓reduceDIte, Nat.zero_testBit] at htb
  have heq : w0 = (nodeReg 8 2 0)[0]'h0 := by simp [w0, List.getD_eq_getElem?_getD, h0]
  rw [← heq, hs5_w0] at htb
  exact Bool.noConfusion htb

end Papers.arxiv_2604_09847
