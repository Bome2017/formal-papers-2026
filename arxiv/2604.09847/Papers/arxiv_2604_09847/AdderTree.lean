module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Polylogarithmic-Depth Quantum Multiplier" (arXiv metadata: "A Logarithmic-Depth Quantum
   Multiplier"), arXiv:2604.09847v1, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09847.AdderTreeLayout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Parallel Adder Tree (`parallel_adder_tree`)

This module constructs the `parallel_adder_tree` circuit of Section 2.4 of Sun and Borissov
(`arXiv:2604.09847`) on top of the static wire layout in `AdderTreeLayout` and proves validity,
exact basis-state correctness, and Table 3 / Section 2.4.4 resource bounds.

To avoid the concurrent-uncomputation pebbling conflict in Section 2.4.2, `parallelAdderTree`
executes forward levels `d = 1, …, ⌈log₂ n⌉` (`parallelAdderTreeForward`) followed by exact
reverse uncomputation of intermediate levels `d = ⌈log₂ n⌉ - 1, …, 1`
(`(parallelAdderTreeInterm n).rev`).

## Main definitions

* `Papers.arxiv_2604_09847.adderTreeLevelCircuit`: parallel level-`d` adder bank.
* `Papers.arxiv_2604_09847.parallelAdderTreeForward`,
  `Papers.arxiv_2604_09847.parallelAdderTree`: forward pass and full uncomputed adder tree.

## Main results

* `Papers.arxiv_2604_09847.parallelAdderTree_valid`,
  `Papers.arxiv_2604_09847.parallelAdderTree_exec`: validity and exact correctness computing
  `x * y` into `outputReg n` while leaving all other registers restored/unchanged.
* `Papers.arxiv_2604_09847.parallelAdderTreeForward_depth_le`,
  `Papers.arxiv_2604_09847.parallelAdderTreeForward_toffoliDepth_le`,
  `Papers.arxiv_2604_09847.parallelAdderTree_depth_le`,
  `Papers.arxiv_2604_09847.parallelAdderTree_toffoliDepth_le`,
  `Papers.arxiv_2604_09847.parallelAdderTree_toffoliCount_le`,
  `Papers.arxiv_2604_09847.parallelAdderTree_gateCount_le`: exact Table 3 / Section 2.4.4
  resource bounds.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

/-! ### Parallel adder tree circuits -/

/-- Stages 1–2 (`suffix_copying` || `overlapping_sum`) for node `(d, r)`. -/
def adderTreeNodeStage12 (n d r : ℕ) : LayeredCircuit :=
  modifiedAdderStage12 n
    (treeNodeSize n (d - 1) (2 * r)) (treeNodeSize n (d - 1) (2 * r + 1))
    (nodeReg n (d - 1) (2 * r)) (nodeReg n (d - 1) (2 * r + 1))
    (nodeReg n d r) (adderCarry n r) (adderAnc n r)

/-- Stage 3 (`carry_propagation` + carry uncomputation) for node `(d, r)`. -/
def adderTreeNodeStage3 (n d r : ℕ) : LayeredCircuit :=
  modifiedAdderStage3 n
    (treeNodeSize n (d - 1) (2 * r)) (treeNodeSize n (d - 1) (2 * r + 1))
    (nodeReg n (d - 1) (2 * r + 1)) (nodeReg n d r) (adderCarry n r) (adderAnc n r)

/-- Parallel level-`d` adder bank (`1 ≤ d ≤ Nat.clog 2 n`): all Stage 1||2 blocks in parallel,
followed by all Stage 3 blocks in parallel. -/
def adderTreeLevelCircuit (n d : ℕ) : LayeredCircuit :=
  LayeredCircuit.parMany ((List.range (levelAdderCount n d)).map (adderTreeNodeStage12 n d)) ++
  LayeredCircuit.parMany ((List.range (levelAdderCount n d)).map (adderTreeNodeStage3 n d))

/-- Intermediate forward levels `d = 1, …, Nat.clog 2 n - 1` of the adder tree. -/
def parallelAdderTreeInterm (n : ℕ) : LayeredCircuit :=
  ((List.range' 1 (Nat.clog 2 n - 1)).map (adderTreeLevelCircuit n)).flatten

/-- Forward pass of `parallel_adder_tree` (levels `1, …, Nat.clog 2 n`, or a single CNOT for
`n = 1`). -/
def parallelAdderTreeForward (n : ℕ) : LayeredCircuit :=
  if n ≤ 1 then [[RevGate.cnot 4 2]]
  else parallelAdderTreeInterm n ++ adderTreeLevelCircuit n (Nat.clog 2 n)

/-- Full uncomputed `parallel_adder_tree`: forward levels `1, …, Nat.clog 2 n` followed by exact
reverse uncomputation of intermediate levels `Nat.clog 2 n - 1, …, 1`. -/
def parallelAdderTree (n : ℕ) : LayeredCircuit :=
  if n ≤ 1 then [[RevGate.cnot 4 2]]
  else parallelAdderTreeForward n ++ (parallelAdderTreeInterm n).rev

private theorem node_params {n d r : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ Nat.clog 2 n)
    (hr : r < levelAdderCount n d) :
    let sL := treeNodeSize n (d - 1) (2 * r)
    let sR := treeNodeSize n (d - 1) (2 * r + 1)
    1 ≤ sL ∧ 1 ≤ sR ∧ (sL = 1 → sR = 1) ∧ sR ≤ n ∧
    (nodeReg n (d - 1) (2 * r)).length = regLen n sL ∧
    (nodeReg n (d - 1) (2 * r + 1)).length = regLen n sR ∧
    (nodeReg n d r).length = n + sL + sR ∧
    draperAncCount n ≤ (adderAnc n r).length := by
  have h2r : 2 * r < treeNodeCount n (d - 1) := by rw [levelAdderCount_eq_half] at hr; omega
  have h2r1 : 2 * r + 1 < treeNodeCount n (d - 1) := by rw [levelAdderCount_eq_half] at hr; omega
  have ha_le : levelAdderCount n d ≤ treeNodeCount n d :=
    levelAdderCount_le_treeNodeCount (by omega) hd1
  have hL := treeNodeSize_left (by omega) hr
  have ⟨hR1, hRle⟩ := treeNodeSize_right_bounds (by omega) hr
  have hadd := treeNodeSize_add (by omega) hd1 hr
  have hpos := Nat.two_pow_pos (d - 1)
  have hlenO : (nodeReg n d r).length = n + treeNodeSize n (d - 1) (2 * r) +
      treeNodeSize n (d - 1) (2 * r + 1) := by
    rw [nodeReg_length hn hd (lt_of_lt_of_le hr ha_le), ← hadd]
    rw [regLen_of_ne_one (by omega)]; omega
  have hanc_le : draperAncCount n ≤ (adderAnc n r).length := by
    have := draperAncCount_le n
    rw [adderAnc_eq, length_regRange]; omega
  have hsRn : treeNodeSize n (d - 1) (2 * r + 1) ≤ n := by
    exact treeNodeSize_le_self n (d - 1) (2 * r + 1)
  exact ⟨by omega, hR1, fun h => by omega, hsRn,
    nodeReg_length hn (by omega) h2r, nodeReg_length hn (by omega) h2r1, hlenO, hanc_le⟩

private theorem adderTreeNode_wires_subset {n d r : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (hr : r < levelAdderCount n d) :
    (∀ w ∈ LayeredCircuit.wires (adderTreeNodeStage12 n d r), w ∈ adderWireBlock n d r) ∧
    (∀ w ∈ LayeredCircuit.wires (adderTreeNodeStage3 n d r), w ∈ adderWireBlock n d r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := node_params hn hd1 hd hr
  unfold adderTreeNodeStage12 adderTreeNodeStage3
  rw [adderWireBlock_eq]
  exact ⟨modifiedAdderStage12_wires_subset hn h1 h2 h3 h5 h6 h7 h8,
    modifiedAdderStage3_wires_subset hn h2 h3 h4 h6 h7 h8⟩

theorem adderTreeLevelCircuit_wires_mem_block {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) :
    ∀ w ∈ LayeredCircuit.wires (adderTreeLevelCircuit n d),
      ∃ r < levelAdderCount n d, w ∈ adderWireBlock n d r := by
  intro w hw
  unfold adderTreeLevelCircuit at hw
  rw [LayeredCircuit.wires_append, List.mem_append] at hw
  rcases hw with hw1 | hw2
  · obtain ⟨C, hC, hwC⟩ := LayeredCircuit.wires_parMany_subset _ w hw1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hC
    exact ⟨r, List.mem_range.mp hr, (adderTreeNode_wires_subset hn hd1 hd
      (List.mem_range.mp hr)).1 w hwC⟩
  · obtain ⟨C, hC, hwC⟩ := LayeredCircuit.wires_parMany_subset _ w hw2
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hC
    exact ⟨r, List.mem_range.mp hr, (adderTreeNode_wires_subset hn hd1 hd
      (List.mem_range.mp hr)).2 w hwC⟩

theorem adderTreeLevelCircuit_wires_subset {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) :
    ∀ w ∈ LayeredCircuit.wires (adderTreeLevelCircuit n d),
      (if d = Nat.clog 2 n then 2 * n else 4 * n) ≤ w ∧ w < totalWires n := by
  intro w hw
  obtain ⟨r, hr, hwb⟩ := adderTreeLevelCircuit_wires_mem_block hn hd1 hd w hw
  refine ⟨?_, adderWireBlock_lt hn hd1 hd hr w hwb⟩
  have h2r : 2 * r < treeNodeCount n (d - 1) := by rw [levelAdderCount_eq_half] at hr; omega
  have h2r1 : 2 * r + 1 < treeNodeCount n (d - 1) := by rw [levelAdderCount_eq_half] at hr; omega
  have hbase_ge : 4 * n ≤ levelOutBase n d := levelOutBase_ge_four_mul n d
  have hscr_ge : 4 * n ≤ scratchBase n := scratchBase_ge_four_mul n
  rw [adderWireBlock_eq] at hwb
  simp only [List.mem_append, List.mem_singleton] at hwb
  rcases hwb with (((h1 | h2) | h3) | rfl) | h5
  · rcases nodeReg_mem_bounds hn (by omega) h2r w h1 with ⟨hge, _⟩ | ⟨hge, _⟩ <;>
      split_ifs <;> nlinarith
  · rcases nodeReg_mem_bounds hn (by omega) h2r1 w h2 with ⟨hge, _⟩ | ⟨hge, _⟩ <;>
      split_ifs <;> nlinarith
  · have hout := nodeReg_new_bounds hn hd1 hd hr w h3
    split_ifs at hout ⊢ <;> omega
  · rw [adderCarry_eq]; split_ifs <;> omega
  · rw [adderAnc_eq, mem_regRange] at h5; split_ifs <;> omega

theorem adderTreeLevelCircuit_valid {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) :
    LayeredCircuit.Valid (totalWires n) (adderTreeLevelCircuit n d) := by
  have hpw (f : ℕ → LayeredCircuit)
      (hsub : ∀ r < levelAdderCount n d, ∀ w ∈ LayeredCircuit.wires (f r),
        w ∈ adderWireBlock n d r) :
      ((List.range (levelAdderCount n d)).map f).Pairwise
        fun C₁ C₂ => ∀ w ∈ LayeredCircuit.wires C₁, w ∉ LayeredCircuit.wires C₂ := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro r₁ r₂ hr₁ hr₂ hne w hw1 hw2
    exact adderWireBlock_disjoint hn hd1 hd (List.mem_range.mp hr₁) (List.mem_range.mp hr₂) hne
      w (hsub r₁ (List.mem_range.mp hr₁) w hw1) (hsub r₂ (List.mem_range.mp hr₂) w hw2)
  unfold adderTreeLevelCircuit
  refine LayeredCircuit.Valid.append ?_ ?_
  · refine LayeredCircuit.parMany_valid (fun C hC => ?_) (hpw _ fun r hr =>
      (adderTreeNode_wires_subset hn hd1 hd hr).1)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hC
    have hr' := List.mem_range.mp hr
    obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := node_params hn hd1 hd hr'
    have hnd := adderWireBlock_eq n d r ▸ adderWireBlock_nodup hn hd1 hd hr'
    have hlt := adderWireBlock_eq n d r ▸ adderWireBlock_lt hn hd1 hd hr'
    exact modifiedAdderStage12_valid hn h1 h2 h3 h5 h6 h7 h8 hnd hlt
  · refine LayeredCircuit.parMany_valid (fun C hC => ?_) (hpw _ fun r hr =>
      (adderTreeNode_wires_subset hn hd1 hd hr).2)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hC
    have hr' := List.mem_range.mp hr
    obtain ⟨_, h2, h3, h4, _, h6, h7, h8⟩ := node_params hn hd1 hd hr'
    have hnd := adderWireBlock_eq n d r ▸ adderWireBlock_nodup hn hd1 hd hr'
    have hlt := adderWireBlock_eq n d r ▸ adderWireBlock_lt hn hd1 hd hr'
    exact modifiedAdderStage3_valid (L := nodeReg n (d - 1) (2 * r)) hn h2 h3 h4 h6 h7 h8 hnd hlt

private theorem valid_flatten {W : ℕ} {Cs : List LayeredCircuit}
    (h : ∀ C ∈ Cs, LayeredCircuit.Valid W C) : LayeredCircuit.Valid W Cs.flatten := by
  induction Cs with
  | nil => exact LayeredCircuit.Valid.nil W
  | cons C Cs ih =>
    rw [List.flatten_cons]
    exact LayeredCircuit.Valid.append (h C (List.mem_cons_self ..))
      (ih fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))

theorem parallelAdderTreeInterm_valid {n : ℕ} (hn : 2 ≤ n) :
    LayeredCircuit.Valid (totalWires n) (parallelAdderTreeInterm n) := by
  refine valid_flatten fun C hC => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hC
  rw [List.mem_range'_1] at hd
  exact adderTreeLevelCircuit_valid hn hd.1 (by omega)

theorem parallelAdderTreeForward_valid {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.Valid (totalWires n) (parallelAdderTreeForward n) := by
  unfold parallelAdderTreeForward
  split_ifs with h1
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [LayeredCircuit.valid_iff]
    intro L' hL'
    rw [List.mem_singleton.mp hL', RevLayer.valid_iff]
    refine ⟨by simp [RevLayer.wires_cons, RevLayer.wires_nil, RevGate.wires_cnot], ?_⟩
    intro w hw
    simp only [RevLayer.wires_cons, RevLayer.wires_nil, List.append_nil, RevGate.wires_cnot,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [totalWires_eq]
    rcases hw with rfl | rfl <;> omega
  · have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    exact LayeredCircuit.Valid.append (parallelAdderTreeInterm_valid hn2)
      (adderTreeLevelCircuit_valid hn2 hk1 le_rfl)

theorem parallelAdderTree_valid {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.Valid (totalWires n) (parallelAdderTree n) := by
  unfold parallelAdderTree
  split_ifs with h1
  · simpa [parallelAdderTreeForward, h1] using parallelAdderTreeForward_valid hn
  · exact LayeredCircuit.Valid.append (parallelAdderTreeForward_valid hn)
      (parallelAdderTreeInterm_valid (by omega)).rev

theorem parallelAdderTreeInterm_wires_ge {n : ℕ} (hn : 2 ≤ n) :
    ∀ w ∈ LayeredCircuit.wires (parallelAdderTreeInterm n), 4 * n ≤ w ∧ w < totalWires n := by
  intro w hw
  have hflat : ∀ (Cs : List LayeredCircuit),
      w ∈ LayeredCircuit.wires Cs.flatten → ∃ C ∈ Cs, w ∈ LayeredCircuit.wires C := by
    intro Cs
    induction Cs with
    | nil => intro h; simp [LayeredCircuit.wires_nil] at h
    | cons C Cs ih =>
      intro h
      rw [List.flatten_cons, LayeredCircuit.wires_append, List.mem_append] at h
      rcases h with hC | hCs
      · exact ⟨C, List.mem_cons_self .., hC⟩
      · obtain ⟨C', hC', hw'⟩ := ih hCs; exact ⟨C', List.mem_cons_of_mem _ hC', hw'⟩
  obtain ⟨C, hC, hwC⟩ := hflat _ hw
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hC
  rw [List.mem_range'_1] at hd
  have hsub := adderTreeLevelCircuit_wires_subset hn hd.1 (by omega) w hwC
  have hne : d ≠ Nat.clog 2 n := by omega
  simpa [hne] using hsub

private theorem mem_wires_rev {C : LayeredCircuit} {w : ℕ} :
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

theorem parallelAdderTree_wires_ge {n : ℕ} (hn : 1 ≤ n) :
    ∀ w ∈ LayeredCircuit.wires (parallelAdderTree n), 2 * n ≤ w ∧ w < totalWires n := by
  intro w hw
  unfold parallelAdderTree at hw
  split_ifs at hw with h1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil,
      RevLayer.wires_cons, RevLayer.wires_nil, RevGate.wires_cnot, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rw [totalWires_eq]; rcases hw with rfl | rfl <;> omega
  · have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    unfold parallelAdderTreeForward at hw
    simp only [h1, ↓reduceIte, LayeredCircuit.wires_append, List.mem_append] at hw
    rcases hw with (hi | hr) | hrev
    · have := parallelAdderTreeInterm_wires_ge hn2 w hi; omega
    · have := adderTreeLevelCircuit_wires_subset hn2 hk1 le_rfl w hr; simp at this; omega
    · rw [mem_wires_rev] at hrev
      have := parallelAdderTreeInterm_wires_ge hn2 w hrev; omega

/-! ### Functional correctness of `parallelAdderTree` -/

private theorem exec_foldl_stage12_stage3 {W : ℕ} {As Bs : List LayeredCircuit}
    (hlen : As.length = Bs.length)
    (hdisj : ∀ i j (hi : i < As.length) (hj : j < As.length), i ≠ j →
      ∀ w ∈ LayeredCircuit.wires As[i] ++ LayeredCircuit.wires (Bs[i]'(hlen ▸ hi)),
        w ∉ LayeredCircuit.wires As[j] ++ LayeredCircuit.wires (Bs[j]'(hlen ▸ hj)))
    (x : Fin W → Bool) :
    Bs.foldl (fun y C => LayeredCircuit.exec C y)
      (As.foldl (fun y C => LayeredCircuit.exec C y) x) =
    (List.zipWith (· ++ ·) As Bs).foldl (fun y C => LayeredCircuit.exec C y) x := by
  induction As generalizing Bs x with
  | nil => cases Bs <;> simp at hlen ⊢
  | cons A As ih =>
    cases Bs with
    | nil => simp at hlen
    | cons B Bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.foldl_cons, List.zipWith_cons_cons]
      have hcomm : ∀ (Cs : List LayeredCircuit) (z : Fin W → Bool),
          (∀ C ∈ Cs, ∀ w ∈ LayeredCircuit.wires C, w ∉ LayeredCircuit.wires B) →
          LayeredCircuit.exec B (Cs.foldl (fun y C => LayeredCircuit.exec C y) z) =
          Cs.foldl (fun y C => LayeredCircuit.exec C y) (LayeredCircuit.exec B z) := by
        intro Cs z hC
        induction Cs generalizing z with
        | nil => rfl
        | cons C Cs ihC =>
          simp only [List.foldl_cons]
          rw [ihC _ (fun C' hC' => hC C' (List.mem_cons_of_mem _ hC')),
            LayeredCircuit.exec_comm_of_disjoint (fun w hw1 hw2 =>
              hC C (List.mem_cons_self ..) w hw2 hw1)]
      have hB_disj : ∀ C ∈ As, ∀ w ∈ LayeredCircuit.wires C, w ∉ LayeredCircuit.wires B := by
        intro C hC w hwC hwB
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
        have hd := hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega) w
          (List.mem_append_right _ hwB)
        exact hd (List.mem_append_left _ hwC)
      rw [hcomm As (LayeredCircuit.exec A x) hB_disj, ← LayeredCircuit.exec_append A B x]
      refine ih hlen (fun i j hi hj hne w hw1 hw2 => ?_) (LayeredCircuit.exec (A ++ B) x)
      exact hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) w hw1 hw2

/-- Sequentialization of a parallel level-`d` adder bank into its disjoint per-node modified
adders (used for both forward verification and the concurrent-uncomputation witness). -/
theorem adderTreeLevelCircuit_exec_eq_foldl {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (s : Fin (totalWires n) → Bool) :
    LayeredCircuit.exec (adderTreeLevelCircuit n d) s =
      ((List.range (levelAdderCount n d)).map fun r =>
        modifiedAdderCircuit n
          (treeNodeSize n (d - 1) (2 * r)) (treeNodeSize n (d - 1) (2 * r + 1))
          (nodeReg n (d - 1) (2 * r)) (nodeReg n (d - 1) (2 * r + 1))
          (nodeReg n d r) (adderCarry n r) (adderAnc n r)).foldl
        (fun y C => LayeredCircuit.exec C y) s := by
  set a := levelAdderCount n d
  set As := (List.range a).map (adderTreeNodeStage12 n d)
  set Bs := (List.range a).map (adderTreeNodeStage3 n d)
  have hpw (f : ℕ → LayeredCircuit)
      (hsub : ∀ r < a, ∀ w ∈ LayeredCircuit.wires (f r), w ∈ adderWireBlock n d r) :
      ((List.range a).map f).Pairwise
        fun C₁ C₂ => ∀ w ∈ LayeredCircuit.wires C₁, w ∉ LayeredCircuit.wires C₂ := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro r₁ r₂ hr₁ hr₂ hne w hw1 hw2
    exact adderWireBlock_disjoint hn hd1 hd (List.mem_range.mp hr₁) (List.mem_range.mp hr₂) hne
      w (hsub r₁ (List.mem_range.mp hr₁) w hw1) (hsub r₂ (List.mem_range.mp hr₂) w hw2)
  unfold adderTreeLevelCircuit
  rw [LayeredCircuit.exec_append,
    LayeredCircuit.exec_parMany_eq_foldl (hpw _ fun r hr =>
      (adderTreeNode_wires_subset hn hd1 hd hr).1),
    LayeredCircuit.exec_parMany_eq_foldl (hpw _ fun r hr =>
      (adderTreeNode_wires_subset hn hd1 hd hr).2)]
  rw [exec_foldl_stage12_stage3 (As := As) (Bs := Bs) (by simp [As, Bs])]
  · congr 1
    refine List.ext_getElem (by simp [As, Bs]) fun i hi1 hi2 => ?_
    simp only [As, Bs, List.getElem_zipWith, List.getElem_map, List.getElem_range,
      adderTreeNodeStage12, adderTreeNodeStage3, modifiedAdderCircuit_eq]
  · intro i j hi hj hne w hw1 hw2
    have hilt : i < a := by simpa [As] using hi
    have hjlt : j < a := by simpa [As] using hj
    have hw1' : w ∈ adderWireBlock n d i := by
      simp only [As, Bs, List.getElem_map, List.getElem_range, List.mem_append] at hw1
      rcases hw1 with h1 | h2
      · exact (adderTreeNode_wires_subset hn hd1 hd hilt).1 w h1
      · exact (adderTreeNode_wires_subset hn hd1 hd hilt).2 w h2
    have hw2' : w ∈ adderWireBlock n d j := by
      simp only [As, Bs, List.getElem_map, List.getElem_range, List.mem_append] at hw2
      rcases hw2 with h1 | h2
      · exact (adderTreeNode_wires_subset hn hd1 hd hjlt).1 w h1
      · exact (adderTreeNode_wires_subset hn hd1 hd hjlt).2 w h2
    exact adderWireBlock_disjoint hn hd1 hd hilt hjlt hne w hw1' hw2'

/-- Correctness of a single level `d` (`1 ≤ d ≤ Nat.clog 2 n`) of the parallel adder tree. -/
theorem adderTreeLevelCircuit_exec {n d xVal yVal : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (hx : xVal < 2 ^ n)
    (s : Fin (totalWires n) → Bool)
    (hprev : ∀ j, j < treeNodeCount n (d - 1) →
      readReg s (nodeReg n (d - 1) j) =
        rangePartialSum xVal yVal (treeNodeStart (d - 1) j) (treeNodeSize n (d - 1) j))
    (hzeroOut : ∀ r, r < levelAdderCount n d → ∀ w ∈ nodeReg n d r, readBit s w = false)
    (hzeroScr : ∀ w, scratchBase n ≤ w → w < 2 * n + 2 * n ^ 2 → readBit s w = false) :
    let y := LayeredCircuit.exec (adderTreeLevelCircuit n d) s
    (∀ r, r < treeNodeCount n d →
      readReg y (nodeReg n d r) =
        rangePartialSum xVal yVal (treeNodeStart d r) (treeNodeSize n d r)) ∧
    (∀ w, (∀ r, r < levelAdderCount n d → w ∉ nodeReg n d r) → readBit y w = readBit s w) := by
  have hexec_eq := adderTreeLevelCircuit_exec_eq_foldl hn hd1 hd s
  let addC (r : ℕ) : LayeredCircuit := modifiedAdderCircuit n
    (treeNodeSize n (d - 1) (2 * r)) (treeNodeSize n (d - 1) (2 * r + 1))
    (nodeReg n (d - 1) (2 * r)) (nodeReg n (d - 1) (2 * r + 1))
    (nodeReg n d r) (adderCarry n r) (adderAnc n r)
  have hfold_inv : ∀ m ≤ levelAdderCount n d,
      let ym := ((List.range m).map addC).foldl (fun y C => LayeredCircuit.exec C y) s
      (∀ r < m, readReg ym (nodeReg n d r) =
        rangePartialSum xVal yVal (treeNodeStart d r) (treeNodeSize n d r)) ∧
      (∀ w, (∀ r < m, w ∉ nodeReg n d r) → readBit ym w = readBit s w) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ h => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨ih_done, ih_out⟩ := ih (by omega)
      set ym := ((List.range m).map addC).foldl (fun y C => LayeredCircuit.exec C y) s
      have hstep : ((List.range (m + 1)).map addC).foldl (fun y C => LayeredCircuit.exec C y) s =
          LayeredCircuit.exec (addC m) ym := by
        rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton,
          List.foldl_cons, List.foldl_nil]
      rw [hstep]
      have hm_lt : m < levelAdderCount n d := by omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := node_params hn hd1 hd hm_lt
      have hnotPrev : ∀ w ∈ adderWireBlock n d m, ∀ r < m, w ∉ nodeReg n d r := by
        intro w hw r hr hmem
        exact adderWireBlock_disjoint hn hd1 hd (r₁ := m) (r₂ := r) hm_lt
          (show r < levelAdderCount n d by omega) (by omega) w hw
          (by rw [adderWireBlock_eq]; simp only [List.mem_append]
              exact Or.inl (Or.inl (Or.inr hmem)))
      have hL_eq : readReg ym (nodeReg n (d - 1) (2 * m)) =
          readReg s (nodeReg n (d - 1) (2 * m)) :=
        readReg_congr fun w hw => ih_out w (hnotPrev w (by
          rw [adderWireBlock_eq]; simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl hw)))))
      have hR_eq : readReg ym (nodeReg n (d - 1) (2 * m + 1)) =
          readReg s (nodeReg n (d - 1) (2 * m + 1)) :=
        readReg_congr fun w hw => ih_out w (hnotPrev w (by
          rw [adderWireBlock_eq]; simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr hw)))))
      have h2m : 2 * m < treeNodeCount n (d - 1) := by
        rw [levelAdderCount_eq_half] at hm_lt; omega
      have h2m1 : 2 * m + 1 < treeNodeCount n (d - 1) := by
        rw [levelAdderCount_eq_half] at hm_lt; omega
      have hsum_val :
          readReg ym (nodeReg n (d - 1) (2 * m)) +
            2 ^ treeNodeSize n (d - 1) (2 * m) * readReg ym (nodeReg n (d - 1) (2 * m + 1)) =
          rangePartialSum xVal yVal (treeNodeStart d m) (treeNodeSize n d m) := by
        rw [hL_eq, hR_eq, hprev _ h2m, hprev _ h2m1]
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
        have hstL : treeNodeStart (d - 1) (2 * m) = treeNodeStart d m := by
          simp only [treeNodeStart_eq]; rw [hpow]; ring
        have hstR : treeNodeStart (d - 1) (2 * m + 1) =
            treeNodeStart d m + treeNodeSize n (d - 1) (2 * m) := by
          rw [treeNodeSize_left (by omega) hm_lt]; simp only [treeNodeStart_eq]; rw [hpow]; ring
        rw [hstL, hstR, ← rangePartialSum_add, treeNodeSize_add (by omega) hd1 hm_lt]
      have hsum_lt :
          readReg ym (nodeReg n (d - 1) (2 * m)) +
            2 ^ treeNodeSize n (d - 1) (2 * m) * readReg ym (nodeReg n (d - 1) (2 * m + 1)) <
          2 ^ (n + treeNodeSize n (d - 1) (2 * m) + treeNodeSize n (d - 1) (2 * m + 1)) := by
        rw [hsum_val, show n + treeNodeSize n (d - 1) (2 * m) + treeNodeSize n (d - 1) (2 * m + 1) =
          n + treeNodeSize n d m by rw [← treeNodeSize_add (by omega) hd1 hm_lt]; omega]
        exact rangePartialSum_lt hx yVal _ _
      have hm_half : m < n / 2 := lt_of_lt_of_le hm_lt (levelAdderCount_le_half (by omega))
      have hscr_lt : scratchBase n + (m + 1) * n ≤ 2 * n + 2 * n ^ 2 := by
        have := scratch_end_le hn
        have : (m + 1) * n ≤ (n / 2) * n := Nat.mul_le_mul_right n hm_half
        omega
      have hend : scratchBase n + m * n + 1 + (n - 1) = scratchBase n + (m + 1) * n := by
        rw [add_mul, one_mul]; omega
      have hnd_m := adderWireBlock_eq n d m ▸ adderWireBlock_nodup hn hd1 hd hm_lt
      have hlt_m := adderWireBlock_eq n d m ▸ adderWireBlock_lt hn hd1 hd hm_lt
      obtain ⟨hO_val, hO_out⟩ := modifiedAdderCircuit_exec hn h1 h2 h3 h4 h5 h6 h7 h8
        hnd_m hlt_m ym
        (fun w hw => by
          rw [ih_out w (hnotPrev w (by
            rw [adderWireBlock_eq]; simp only [List.mem_append]
            exact Or.inl (Or.inl (Or.inr hw))))]
          exact hzeroOut m hm_lt w hw)
        (by
          rw [ih_out _ (hnotPrev _ (by
            rw [adderWireBlock_eq]; simp only [List.mem_append]
            exact Or.inl (Or.inr (List.mem_singleton_self _))))]
          exact hzeroScr _ (by rw [adderCarry_eq]; omega)
            (by rw [adderCarry_eq]; rw [add_mul, one_mul] at hscr_lt; omega))
        (fun w hw => by
          rw [ih_out w (hnotPrev w (by
            rw [adderWireBlock_eq]; simp only [List.mem_append]; exact Or.inr hw))]
          rw [adderAnc_eq, mem_regRange] at hw
          exact hzeroScr w (by omega) (by omega))
        hsum_lt
      refine ⟨fun r hr => ?_, fun w hw => ?_⟩
      · by_cases hrm : r = m
        · subst hrm; rw [hO_val, hsum_val]
        · have hdisjO : ∀ w ∈ nodeReg n d r, w ∉ nodeReg n d m := fun w hw1 hw2 =>
            adderWireBlock_disjoint hn hd1 hd (r₁ := r) (r₂ := m)
              (show r < levelAdderCount n d by omega) hm_lt hrm w
              (by rw [adderWireBlock_eq]; simp only [List.mem_append]
                  exact Or.inl (Or.inl (Or.inr hw1)))
              (by rw [adderWireBlock_eq]; simp only [List.mem_append]
                  exact Or.inl (Or.inl (Or.inr hw2)))
          rw [readReg_congr fun w hw => hO_out w (hdisjO w hw), ih_done r (by omega)]
      · rw [hO_out w (hw m (by omega)), ih_out w (fun r hr => hw r (by omega))]
  obtain ⟨hdone, hout⟩ := hfold_inv (levelAdderCount n d) le_rfl
  rw [hexec_eq]
  refine ⟨fun r hr => ?_, hout⟩
  by_cases hcomb : r < levelAdderCount n d
  · exact hdone r hcomb
  · -- Pass-through node (only possible when d < Nat.clog 2 n)
    have hdk : d ≠ Nat.clog 2 n := by
      intro h; subst h; rw [treeNodeCount_clog (by omega)] at hr
      have : r = 0 := by omega
      subst this; exact hcomb (by rw [levelAdderCount_clog hn]; omega)
    have hreg_eq : nodeReg n d r = nodeReg n (d - 1) (2 * r) := nodeReg_pass hd1 hdk hcomb
    have h2r : 2 * r < treeNodeCount n (d - 1) := by
      have hlt := (lt_treeNodeCount_iff (by omega)).mp hr
      rw [lt_treeNodeCount_iff (by omega)]
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
      rw [hpow] at hlt; linarith
    have hdisj : ∀ w ∈ nodeReg n (d - 1) (2 * r),
        ∀ j < levelAdderCount n d, w ∉ nodeReg n d j := by
      intro w hw j hj hmem
      have hchild := nodeReg_mem_bounds hn (by omega) h2r w hw
      have hd_eq : d - 1 + 1 = d := by omega
      rw [hd_eq] at hchild
      have hnew := nodeReg_new_bounds hn hd1 hd hj w hmem
      simp only [hdk, ↓reduceIte] at hnew
      have hle := nodeOutOffset_le (n := n) (d := d) (r := j + 1) (by omega)
      have hnext := levelOutBase_succ (n := n) (d := d) hd1
      have hnext_le : levelOutBase n (d + 1) ≤ scratchBase n := by
        rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
      have hscr_le : scratchBase n ≤ 2 * n + 2 * n ^ 2 := by have := scratch_end_le hn; omega
      rcases hchild with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [hreg_eq, readReg_congr fun w hw => hout w (hdisj w hw), hprev _ h2r,
      treeNodeSize_pass (by omega) hd1 hcomb]
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    congr 1; simp only [treeNodeStart_eq]; rw [hpow]; ring

private theorem exec_flatten_append {W : ℕ} (Cs₁ Cs₂ : List LayeredCircuit) (x : Fin W → Bool) :
    LayeredCircuit.exec (Cs₁ ++ Cs₂).flatten x =
      LayeredCircuit.exec Cs₂.flatten (LayeredCircuit.exec Cs₁.flatten x) := by
  rw [List.flatten_append, LayeredCircuit.exec_append]

private theorem exec_agree_on_wires {W : ℕ} (C : LayeredCircuit) (u v : Fin W → Bool)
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

/-- **Correctness of `parallelAdderTree`**: given partial products
`α^{(0, r)} = partialProd xVal yVal r`
in Pool A and clean output + Pool C `[2n, 2n + 2n^2)`, executing `parallelAdderTree n` writes
`xVal * yVal` into `outputReg n` (`[2n, 4n)`) and leaves EVERY wire outside `outputReg n`
unchanged (restoring Pool C to `false` and preserving Pool A, `x`, and `y`). -/
theorem parallelAdderTree_exec {n xVal yVal : ℕ} (hn : 1 ≤ n)
    (hx : xVal < 2 ^ n) (hy : yVal < 2 ^ n)
    (s : Fin (totalWires n) → Bool)
    (hleaves : ∀ r < n, readReg s (partialProdReg n r) = partialProd xVal yVal r)
    (hclean : ∀ w, 2 * n ≤ w → w < 2 * n + 2 * n ^ 2 → readBit s w = false) :
    let y := LayeredCircuit.exec (parallelAdderTree n) s
    readReg y (outputReg n) = xVal * yVal ∧
    (∀ w, w ∉ outputReg n → readBit y w = readBit s w) := by
  by_cases hn1 : n ≤ 1
  · have heq1 : n = 1 := by omega
    subst heq1
    have hpat : parallelAdderTree 1 = [[RevGate.cnot 4 2]] := by simp [parallelAdderTree]
    rw [hpat]
    have hLv : RevLayer.Valid (totalWires 1) [RevGate.cnot 4 2] :=
      (parallelAdderTree_valid (n := 1) le_rfl).mem (by rw [hpat]; simp)
    have hr := LayeredCircuit.readBit_exec_singleton_of_mem hLv (List.mem_singleton_self _) s
    simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
      Bool.and_true] at hr
    have h2 : readBit s 2 = false := hclean 2 (by omega) (by omega)
    have h3 : readBit s 3 = false := hclean 3 (by omega) (by omega)
    have h4 : (if readBit s 4 = true then 1 else 0) = xVal * yVal := by
      have hl := hleaves 0 (by omega)
      rw [partialProdReg_eq] at hl
      simp only [regRange_succ, regRange_zero, readReg_cons, readReg_nil,
        Nat.mul_zero, add_zero] at hl
      have hpp : partialProd xVal yVal 0 = xVal * yVal := by
        have hx2 : xVal < 2 := by simpa using hx
        have hy2 : yVal < 2 := by simpa using hy
        refine Nat.eq_of_testBit_eq fun b => ?_
        rw [partialProd_testBit]
        interval_cases xVal <;> interval_cases yVal <;> simp
      rw [hpp] at hl
      exact hl
    refine ⟨?_, ?_⟩
    · rw [outputReg_eq]
      simp only [regRange_succ, regRange_zero, readReg_cons,
        readReg_nil, Nat.mul_zero, add_zero]
      rw [hr, h2, Bool.false_xor,
        LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simp), h3]
      simpa using h4
    · intro w hw
      have hne : w ≠ 2 := fun h => hw (by subst h; rw [outputReg_eq, mem_regRange]; omega)
      exact LayeredCircuit.readBit_exec_singleton_of_forall_ne (by simpa using hne.symm) s
  · have hn2 : 2 ≤ n := by omega
    set k := Nat.clog 2 n
    have hk1 : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
    have hinv : ∀ m ≤ k - 1,
        let ym := LayeredCircuit.exec (((List.range' 1 m).map (adderTreeLevelCircuit n)).flatten) s
        (∀ j, j < treeNodeCount n m →
          readReg ym (nodeReg n m j) =
            rangePartialSum xVal yVal (treeNodeStart m j) (treeNodeSize n m j)) ∧
        (∀ w, (w < 4 * n ∨ levelOutBase n (m + 1) ≤ w) → readBit ym w = readBit s w) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨fun j hj => ?_, fun _ _ => by simp⟩
        have hjn : j < n := by simpa [treeNodeCount_zero] using hj
        simp only [List.range'_zero, List.map_nil, List.flatten_nil, LayeredCircuit.exec_nil,
          nodeReg_zero, hleaves j hjn, treeNodeStart_eq, Nat.pow_zero, Nat.mul_one,
          treeNodeSize_zero hjn]
        refine Nat.eq_of_testBit_eq fun b => ?_
        rw [partialProd_testBit, rangePartialSum_eq_mul_slice]
        simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero]
        cases yVal.testBit j <;> simp
      | succ m ih =>
        obtain ⟨ih_prev, ih_out⟩ := ih (by omega)
        set ym := LayeredCircuit.exec (((List.range' 1 m).map (adderTreeLevelCircuit n)).flatten) s
        have hstep : LayeredCircuit.exec
              (((List.range' 1 (m + 1)).map (adderTreeLevelCircuit n)).flatten) s =
            LayeredCircuit.exec (adderTreeLevelCircuit n (m + 1)) ym := by
          rw [List.range'_concat, one_mul, List.map_append, exec_flatten_append, List.map_singleton,
            List.flatten_singleton, show 1 + m = m + 1 by omega]
        rw [hstep]
        have hbase_le : levelOutBase n (m + 1) ≤ scratchBase n := by
          rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
        obtain ⟨hcur, hout⟩ := adderTreeLevelCircuit_exec (d := m + 1) hn2 (by omega) (by omega) hx
          ym (by simpa using ih_prev)
          (fun r hr w hw => by
            have hb := nodeReg_new_bounds hn2 (by omega) (by omega) hr w hw
            have hne : m + 1 ≠ Nat.clog 2 n := by omega
            simp only [hne, ↓reduceIte] at hb
            have hle := nodeOutOffset_le (n := n) (d := m + 1) (r := r + 1) (by omega)
            have hnext := levelOutBase_succ (n := n) (d := m + 1) (by omega)
            have hnext_le : levelOutBase n (m + 1 + 1) ≤ scratchBase n := by
              rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
            have hscr_le : scratchBase n ≤ 2 * n + 2 * n ^ 2 := by have := scratch_end_le hn2; omega
            have h4n : 4 * n ≤ levelOutBase n (m + 1) := levelOutBase_ge_four_mul n (m + 1)
            rw [ih_out w (Or.inr (by omega))]
            exact hclean w (by omega) (by omega))
          (fun w hw1 hw2 => by
            rw [ih_out w (Or.inr (by omega))]
            have h4n : 4 * n ≤ scratchBase n := scratchBase_ge_four_mul n
            exact hclean w (by omega) hw2)
        refine ⟨hcur, fun w hw => ?_⟩
        have hnotNew : ∀ r < levelAdderCount n (m + 1), w ∉ nodeReg n (m + 1) r := by
          intro r hr hmem
          have hb := nodeReg_new_bounds hn2 (by omega) (by omega) hr w hmem
          have hne : m + 1 ≠ Nat.clog 2 n := by omega
          simp only [hne, ↓reduceIte] at hb
          have hle := nodeOutOffset_le (n := n) (d := m + 1) (r := r + 1) (by omega)
          have hnext := levelOutBase_succ (n := n) (d := m + 1) (by omega)
          have h4n : 4 * n ≤ levelOutBase n (m + 1) := levelOutBase_ge_four_mul n (m + 1)
          rcases hw with hlt4 | hge <;> omega
        rw [hout w hnotNew]
        rcases hw with hlt4 | hge
        · exact ih_out w (Or.inl hlt4)
        · have hmono := levelOutBase_mono (n := n) (show m + 1 ≤ m + 1 + 1 by omega)
          exact ih_out w (Or.inr (by omega))
    obtain ⟨hsI_prev, hsI_out⟩ := hinv (k - 1) le_rfl
    set sI := LayeredCircuit.exec (parallelAdderTreeInterm n) s
    change ∀ w, (w < 4 * n ∨ levelOutBase n (k - 1 + 1) ≤ w) → readBit sI w = readBit s w at hsI_out
    set sF := LayeredCircuit.exec (adderTreeLevelCircuit n k) sI
    have hpat_eq : LayeredCircuit.exec (parallelAdderTree n) s =
        LayeredCircuit.exec (parallelAdderTreeInterm n).rev sF := by
      unfold parallelAdderTree parallelAdderTreeForward
      simp only [hn1, ↓reduceIte, LayeredCircuit.exec_append]
      rfl
    have hbase_k : levelOutBase n (k - 1 + 1) = scratchBase n := by
      rw [show k - 1 + 1 = k by omega, levelOutBase_clog]
    obtain ⟨hsF_root, hsF_out⟩ := adderTreeLevelCircuit_exec (d := k) hn2 hk1 le_rfl hx sI
      hsI_prev
      (fun r hr w hw => by
        have hr0 : r = 0 := by rw [levelAdderCount_clog hn2] at hr; omega
        subst hr0
        have hreg : nodeReg n k 0 = outputReg n := nodeReg_root hn2
        rw [hreg, outputReg_eq, mem_regRange] at hw
        rw [hsI_out w (Or.inl (by omega))]
        exact hclean w hw.1 (by nlinarith))
      (fun w hw1 hw2 => by
        rw [hsI_out w (Or.inr (by rw [hbase_k]; exact hw1))]
        have h4n : 4 * n ≤ scratchBase n := scratchBase_ge_four_mul n
        exact hclean w (by omega) hw2)
    have hroot_reg : nodeReg n k 0 = outputReg n := nodeReg_root hn2
    have hroot_val : readReg sF (outputReg n) = xVal * yVal := by
      have h0 := hsF_root 0 (by rw [treeNodeCount_clog (by omega)]; omega)
      rw [hroot_reg] at h0
      have hsz : treeNodeSize n k 0 = n := treeNodeSize_root n
      rw [h0, hsz, treeNodeStart_eq, Nat.zero_mul, rangePartialSum_full_eq_mul hy]
    have hsF_eq_sI : ∀ w, w ∉ outputReg n → readBit sF w = readBit sI w := fun w hw =>
      hsF_out w fun r hr => by
        have hr0 : r = 0 := by rw [levelAdderCount_clog hn2] at hr; omega
        subst hr0; rwa [hroot_reg]
    have hrev_not_out : ∀ w ∈ outputReg n,
        w ∉ LayeredCircuit.wires (parallelAdderTreeInterm n).rev := by
      intro w hw hmem
      rw [mem_wires_rev] at hmem
      have hge := (parallelAdderTreeInterm_wires_ge hn2 w hmem).1
      rw [outputReg_eq, mem_regRange] at hw
      omega
    have hagree : ∀ w ∈ LayeredCircuit.wires (parallelAdderTreeInterm n).rev,
        readBit sF w = readBit sI w := by
      intro w hw
      apply hsF_eq_sI w
      intro hout; exact hrev_not_out w hout hw
    rw [hpat_eq]
    refine ⟨?_, ?_⟩
    · rw [readReg_congr fun w hw =>
        LayeredCircuit.readBit_exec_of_notMem_wires (hrev_not_out w hw) sF]
      exact hroot_val
    · intro w hw
      by_cases hmem : w ∈ LayeredCircuit.wires (parallelAdderTreeInterm n).rev
      · rw [exec_agree_on_wires _ sF sI hagree w hmem,
          (parallelAdderTreeInterm_valid hn2).exec_rev_exec]
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires hmem, hsF_eq_sI w hw]
        have hmem' : w ∉ LayeredCircuit.wires (parallelAdderTreeInterm n) := fun h =>
          hmem (mem_wires_rev.mpr h)
        exact LayeredCircuit.readBit_exec_of_notMem_wires hmem' s

/-! ### Exact Table 3 / Section 2.4.4 resource bounds for `parallelAdderTree` -/

theorem adderTreeLevelCircuit_depth_le {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    LayeredCircuit.depth (adderTreeLevelCircuit n d) ≤
      2 * Nat.clog 2 n + 2 * d + 9 := by
  unfold adderTreeLevelCircuit
  rw [LayeredCircuit.depth_append]
  have hlog_le : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have h1 : LayeredCircuit.depth (LayeredCircuit.parMany
      ((List.range (levelAdderCount n d)).map (adderTreeNodeStage12 n d))) ≤
      2 * Nat.clog 2 n + 6 := by
    refine LayeredCircuit.depth_parMany_le fun C hC => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hC
    have := modifiedAdderStage12_depth_le (sL := treeNodeSize n (d - 1) (2 * r))
      (sR := treeNodeSize n (d - 1) (2 * r + 1)) hn
      (nodeReg n (d - 1) (2 * r)) (nodeReg n (d - 1) (2 * r + 1)) (nodeReg n d r)
      (adderCarry n r) (adderAnc n r)
    exact le_trans this (by omega)
  have h2 : LayeredCircuit.depth (LayeredCircuit.parMany
      ((List.range (levelAdderCount n d)).map (adderTreeNodeStage3 n d))) ≤
      2 * d + 3 := by
    refine LayeredCircuit.depth_parMany_le fun C hC => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hC
    have hr' := List.mem_range.mp hr
    have hL := treeNodeSize_left (by omega) hr'
    have ⟨hR1, hRle⟩ := treeNodeSize_right_bounds (by omega) hr'
    have h3 := modifiedAdderStage3_depth_le (n := n) (sL := treeNodeSize n (d - 1) (2 * r))
      hR1 (nodeReg n (d - 1) (2 * r + 1)) (nodeReg n d r) (adderCarry n r) (adderAnc n r)
    refine le_trans h3 ?_
    split_ifs with hL1 hR1'
    · omega
    · omega
    · have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1' : d = 1 := by omega
        subst hd1'; exact hL1 (by simpa using hL)
      have hlogR : Nat.log 2 (treeNodeSize n (d - 1) (2 * r + 1) - 1) ≤ d - 2 := by
        have hlt : treeNodeSize n (d - 1) (2 * r + 1) - 1 < 2 ^ (d - 1) := by omega
        have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
        omega
      omega
  omega

theorem adderTreeLevelCircuit_toffoliDepth_le {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    LayeredCircuit.toffoliDepth (adderTreeLevelCircuit n d) ≤
      2 * Nat.clog 2 n + 2 * d + 3 := by
  unfold adderTreeLevelCircuit
  rw [LayeredCircuit.toffoliDepth_append]
  have hlog_le : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have h1 : LayeredCircuit.toffoliDepth (LayeredCircuit.parMany
      ((List.range (levelAdderCount n d)).map (adderTreeNodeStage12 n d))) ≤
      2 * Nat.clog 2 n + 4 := by
    refine LayeredCircuit.toffoliDepth_parMany_le fun C hC i hi hge => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hC
    exact modifiedAdderStage12_hasToffoli_eq_false hn _ _ _ _ _ hi (by omega)
  have h2 : LayeredCircuit.toffoliDepth (LayeredCircuit.parMany
      ((List.range (levelAdderCount n d)).map (adderTreeNodeStage3 n d))) ≤
      2 * d - 1 := by
    refine LayeredCircuit.toffoliDepth_parMany_le fun C hC i hi hge => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hC
    have hr' := List.mem_range.mp hr
    have hL := treeNodeSize_left (by omega) hr'
    have ⟨hR1, hRle⟩ := treeNodeSize_right_bounds (by omega) hr'
    refine modifiedAdderStage3_hasToffoli_eq_false (n := n)
      (sL := treeNodeSize n (d - 1) (2 * r)) hR1 _ _ _ _ hi ?_
    split_ifs with hL1 hR1' hR2
    · omega
    · omega
    · omega
    · have hd3 : 3 ≤ d := by
        by_contra hlt
        have hd_cases : d = 1 ∨ d = 2 := by omega
        rcases hd_cases with rfl | rfl
        · exact hL1 (by simpa using hL)
        · have hsub : (2 : ℕ) - 1 = 1 := rfl
          rw [hsub] at hR1 hRle hR1' hR2; rw [pow_one] at hRle; omega
      have hlogR : Nat.log 2 (treeNodeSize n (d - 1) (2 * r + 1) - 1) ≤ d - 2 := by
        have hlt : treeNodeSize n (d - 1) (2 * r + 1) - 1 < 2 ^ (d - 1) := by omega
        have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
        omega
      omega
  omega

private theorem cost_flatten {cost : LayeredCircuit → ℕ}
    (happend : ∀ A B, cost (A ++ B) = cost A + cost B) (hnil : cost [] = 0) :
    ∀ Cs : List LayeredCircuit, cost Cs.flatten = (Cs.map cost).sum
  | [] => by simp [hnil]
  | C :: Cs => by simp [List.flatten_cons, happend, cost_flatten happend hnil Cs]

private theorem sum_linear_range1_le {f : ℕ → ℕ} {a b : ℕ}
    (h : ∀ d, 1 ≤ d → f d ≤ a + 2 * d + b) (m : ℕ) :
    ((List.range' 1 m).map f).sum ≤ m * (a + b) + m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, one_mul, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hstep := h (1 + m) (by omega)
    nlinarith

private theorem adderTree_depth_like_le {cost : LayeredCircuit → ℕ}
    (happend : ∀ A B, cost (A ++ B) = cost A + cost B) (hnil : cost [] = 0)
    (hrev : ∀ A, cost A.rev = cost A) {b c : ℕ} (hb : 1 ≤ b)
    (hlevel : ∀ {n d}, 2 ≤ n → 1 ≤ d → cost (adderTreeLevelCircuit n d) ≤
      2 * Nat.clog 2 n + 2 * d + b)
    (hsmall : cost [[RevGate.cnot 4 2]] ≤ c) (n : ℕ) :
    cost (parallelAdderTreeForward n) ≤ 3 * (Nat.clog 2 n) ^ 2 + (b + 1) * Nat.clog 2 n + c ∧
    cost (parallelAdderTree n) ≤ 6 * (Nat.clog 2 n) ^ 2 + (2 * b - 2) * Nat.clog 2 n + c := by
  unfold parallelAdderTree parallelAdderTreeForward
  split_ifs with h1
  · exact ⟨by omega, by omega⟩
  · have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    simp only [happend, hrev, parallelAdderTreeInterm, cost_flatten happend hnil, List.map_map]
    have hI := sum_linear_range1_le (f := cost ∘ adderTreeLevelCircuit n)
      (fun d hd => hlevel hn2 hd) (Nat.clog 2 n - 1)
    have hR := hlevel hn2 hk1
    zify [hk1, show 2 ≤ 2 * b by omega] at hI hR ⊢
    constructor <;> nlinarith

/-- Forward depth of `parallelAdderTreeForward`: `≤ 3k^2 + 13k + 18` (`k = Nat.clog 2 n`),
matching the Table 3 / Section 2.4.4 forward depth bound. -/
theorem parallelAdderTreeForward_depth_le (n : ℕ) :
    LayeredCircuit.depth (parallelAdderTreeForward n) ≤
      3 * (Nat.clog 2 n) ^ 2 + 13 * Nat.clog 2 n + 18 := by
  have h := (adderTree_depth_like_le LayeredCircuit.depth_append (by simp) LayeredCircuit.depth_rev
    (b := 9) (c := 1) (by omega) (fun hn hd => adderTreeLevelCircuit_depth_le hn hd)
    (by simp [LayeredCircuit.depth_eq_length]) n).1
  omega

/-- Forward Toffoli depth of `parallelAdderTreeForward`: `≤ 3k^2 + 7k + 12` (`k = Nat.clog 2 n`),
matching the Table 3 / Section 2.4.4 forward Toffoli-depth bound. -/
theorem parallelAdderTreeForward_toffoliDepth_le (n : ℕ) :
    LayeredCircuit.toffoliDepth (parallelAdderTreeForward n) ≤
      3 * (Nat.clog 2 n) ^ 2 + 7 * Nat.clog 2 n + 12 := by
  have h := (adderTree_depth_like_le LayeredCircuit.toffoliDepth_append (by simp)
    LayeredCircuit.toffoliDepth_rev (b := 3) (c := 0) (by omega)
    (fun hn hd => adderTreeLevelCircuit_toffoliDepth_le hn hd)
    (by simp [LayeredCircuit.toffoliDepth_cons, RevLayer.hasToffoli_eq_any]) n).1
  omega

/-- Full circuit depth of the repaired `parallelAdderTree` (forward + reverse uncomputation):
`≤ 6 * (Nat.clog 2 n) ^ 2 + 16 * Nat.clog 2 n + 1`. -/
theorem parallelAdderTree_depth_le (n : ℕ) :
    LayeredCircuit.depth (parallelAdderTree n) ≤
      6 * (Nat.clog 2 n) ^ 2 + 16 * Nat.clog 2 n + 1 :=
  (adderTree_depth_like_le LayeredCircuit.depth_append (by simp) LayeredCircuit.depth_rev
    (b := 9) (c := 1) (by omega) (fun hn hd => adderTreeLevelCircuit_depth_le hn hd)
    (by simp [LayeredCircuit.depth_eq_length]) n).2

/-- Full Toffoli depth of the repaired `parallelAdderTree` (forward + reverse uncomputation):
`≤ 6 * (Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n`. -/
theorem parallelAdderTree_toffoliDepth_le (n : ℕ) :
    LayeredCircuit.toffoliDepth (parallelAdderTree n) ≤
      6 * (Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n :=
  (adderTree_depth_like_le LayeredCircuit.toffoliDepth_append (by simp)
    LayeredCircuit.toffoliDepth_rev (b := 3) (c := 0) (by omega)
    (fun hn hd => adderTreeLevelCircuit_toffoliDepth_le hn hd)
    (by simp [LayeredCircuit.toffoliDepth_cons, RevLayer.hasToffoli_eq_any]) n).2

private theorem adderTreeLevelCircuit_toffoliCount_le {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    LayeredCircuit.toffoliCount (adderTreeLevelCircuit n d) ≤
      levelAdderCount n d * (5 * n - 3 * Nat.log 2 n - 4) + 2 * n := by
  unfold adderTreeLevelCircuit
  rw [LayeredCircuit.toffoliCount_append, LayeredCircuit.toffoliCount_parMany,
    LayeredCircuit.toffoliCount_parMany, List.map_map, List.map_map]
  have hsum : ∀ m ≤ levelAdderCount n d,
      ((List.range m).map (LayeredCircuit.toffoliCount ∘ adderTreeNodeStage12 n d)).sum +
      ((List.range m).map (LayeredCircuit.toffoliCount ∘ adderTreeNodeStage3 n d)).sum ≤
        m * (5 * n - 3 * Nat.log 2 n - 4) +
        4 * ((List.range m).map fun r => treeNodeSize n (d - 1) (2 * r + 1)).sum := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton]
      have h1 := ih (by omega)
      have hR1 := (treeNodeSize_right_bounds (by omega)
        (show m < levelAdderCount n d by omega)).1
      have htc := modifiedAdderCircuit_toffoliCount_le (sL := treeNodeSize n (d - 1) (2 * m))
        (sR := treeNodeSize n (d - 1) (2 * m + 1)) hn hR1
        (nodeReg n (d - 1) (2 * m)) (nodeReg n (d - 1) (2 * m + 1)) (nodeReg n d m)
        (adderCarry n m) (adderAnc n m)
      rw [modifiedAdderCircuit_eq, LayeredCircuit.toffoliCount_append] at htc
      simp only [Function.comp_apply, adderTreeNodeStage12, adderTreeNodeStage3] at htc ⊢
      linarith
  have h1 := hsum _ le_rfl
  have h2 := sum_right_sizes_le (by omega : 1 ≤ n) hd1
  omega

private theorem adderTreeLevelCircuit_gateCount_le {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    LayeredCircuit.gateCount (adderTreeLevelCircuit n d) ≤
      levelAdderCount n d * (8 * n - 3 * Nat.log 2 n - 5) + 3 * n := by
  unfold adderTreeLevelCircuit
  rw [LayeredCircuit.gateCount_append, LayeredCircuit.gateCount_parMany,
    LayeredCircuit.gateCount_parMany, List.map_map, List.map_map]
  have hsum : ∀ m ≤ levelAdderCount n d,
      ((List.range m).map (LayeredCircuit.gateCount ∘ adderTreeNodeStage12 n d)).sum +
      ((List.range m).map (LayeredCircuit.gateCount ∘ adderTreeNodeStage3 n d)).sum ≤
        m * (8 * n - 3 * Nat.log 2 n - 5) +
        ((List.range m).map (treeNodeSize n d)).sum +
        4 * ((List.range m).map fun r => treeNodeSize n (d - 1) (2 * r + 1)).sum := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton,
        List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton]
      have h1 := ih (by omega)
      have hm_lt : m < levelAdderCount n d := by omega
      have hL := treeNodeSize_left (by omega) hm_lt
      have hR1 := (treeNodeSize_right_bounds (by omega) hm_lt).1
      have hadd := treeNodeSize_add (by omega) hd1 hm_lt
      have hpos := Nat.two_pow_pos (d - 1)
      have hgc := modifiedAdderCircuit_gateCount_le (sL := treeNodeSize n (d - 1) (2 * m))
        (sR := treeNodeSize n (d - 1) (2 * m + 1)) hn (by omega) hR1
        (nodeReg n (d - 1) (2 * m)) (nodeReg n (d - 1) (2 * m + 1)) (nodeReg n d m)
        (adderCarry n m) (adderAnc n m)
      rw [modifiedAdderCircuit_eq, LayeredCircuit.gateCount_append] at hgc
      simp only [Function.comp_apply, adderTreeNodeStage12, adderTreeNodeStage3] at hgc ⊢
      linarith
  have ha_le := levelAdderCount_le_treeNodeCount (by omega : 1 ≤ n) hd1
  have h1 := hsum _ le_rfl
  have h2 := sum_treeNodeSize_le (by omega : 1 ≤ n) ha_le
  have h3 := sum_right_sizes_le (by omega : 1 ≤ n) hd1
  omega

/-- Exact Table 3 / Section 2.4.4 Toffoli-count bound for `parallelAdderTree`:
`≤ 10 * n ^ 2 - n * Nat.clog 2 n` for all `n ≥ 1`. -/
theorem parallelAdderTree_toffoliCount_le {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.toffoliCount (parallelAdderTree n) ≤
      10 * n ^ 2 - n * Nat.clog 2 n := by
  unfold parallelAdderTree
  split_ifs with h1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [LayeredCircuit.toffoliCount_cons, RevLayer.toffoliCount_cons]
  · have hn2 : 2 ≤ n := by omega
    set k := Nat.clog 2 n
    set L := Nat.log 2 n
    have hk1 : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
    have hL_ge : k - 1 ≤ L := by
      have hlt : 2 ^ (k - 1) < n := by
        simpa [k] using Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
      exact Nat.le_log_of_pow_le (by omega) (le_of_lt hlt)
    have hL_lt : L < n :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
    have hk_le_n : k ≤ n := by omega
    unfold parallelAdderTreeForward
    simp only [h1, ↓reduceIte, LayeredCircuit.toffoliCount_append, LayeredCircuit.toffoliCount_rev]
    rw [parallelAdderTreeInterm,
      cost_flatten LayeredCircuit.toffoliCount_append (by simp), List.map_map]
    have hsum : ∀ m,
        ((List.range' 1 m).map (LayeredCircuit.toffoliCount ∘ adderTreeLevelCircuit n)).sum ≤
          ((List.range' 1 m).map (levelAdderCount n)).sum * (5 * n - 3 * L - 4) + m * (2 * n) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range'_concat, one_mul, List.map_append, List.sum_append, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, List.map_singleton,
          List.sum_singleton]
        have hlv := adderTreeLevelCircuit_toffoliCount_le (d := 1 + m) hn2 (by omega)
        simp only [Function.comp_apply]
        nlinarith
    have hI := hsum (k - 1)
    rw [sum_levelAdderCount (by omega), treeNodeCount_clog_pred hn2] at hI
    have hR := adderTreeLevelCircuit_toffoliCount_le (d := k) hn2 hk1
    rw [levelAdderCount_clog hn2, one_mul] at hR
    have hsub_le : 5 * n - 3 * L - 4 ≤ 5 * n - (3 * k + 1) := by omega
    have hcomb1 : 2 * ((n - 2) * (5 * n - 3 * L - 4)) + (5 * n - 3 * L - 4) ≤
        (2 * n - 3) * (5 * n - (3 * k + 1)) := by
      have h2n3 : 2 * (n - 2) + 1 = 2 * n - 3 := by omega
      calc 2 * ((n - 2) * (5 * n - 3 * L - 4)) + (5 * n - 3 * L - 4)
          = (2 * (n - 2) + 1) * (5 * n - 3 * L - 4) := by ring
        _ = (2 * n - 3) * (5 * n - 3 * L - 4) := by rw [h2n3]
        _ ≤ (2 * n - 3) * (5 * n - (3 * k + 1)) := Nat.mul_le_mul_left _ hsub_le
    have hcomb2 : 2 * ((k - 1) * (2 * n)) + 2 * n = (2 * k - 1) * (2 * n) := by
      have h2k1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
      calc 2 * ((k - 1) * (2 * n)) + 2 * n = (2 * (k - 1) + 1) * (2 * n) := by ring
        _ = (2 * k - 1) * (2 * n) := by rw [h2k1]
    have htot :
        ((List.range' 1 (k - 1)).map (LayeredCircuit.toffoliCount ∘ adderTreeLevelCircuit n)).sum +
        LayeredCircuit.toffoliCount (adderTreeLevelCircuit n k) +
        ((List.range' 1 (k - 1)).map (LayeredCircuit.toffoliCount ∘ adderTreeLevelCircuit n)).sum ≤
        (2 * n - 3) * (5 * n - (3 * k + 1)) + (2 * k - 1) * (2 * n) := by
      omega
    have hnk_le : n * k ≤ 10 * n ^ 2 := by nlinarith
    zify [show 3 * k + 1 ≤ 5 * n by omega, show 3 ≤ 2 * n by omega,
      show 1 ≤ 2 * k by omega, hnk_le] at htot ⊢
    nlinarith

/-- Exact Table 3 / Section 2.4.4 gate-count bound for `parallelAdderTree`:
`≤ 16 * n ^ 2 + 2 * n * Nat.clog 2 n` for all `n ≥ 1`. -/
theorem parallelAdderTree_gateCount_le {n : ℕ} (hn : 1 ≤ n) :
    LayeredCircuit.gateCount (parallelAdderTree n) ≤
      16 * n ^ 2 + 2 * n * Nat.clog 2 n := by
  unfold parallelAdderTree
  split_ifs with h1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [LayeredCircuit.gateCount_cons]
  · have hn2 : 2 ≤ n := by omega
    set k := Nat.clog 2 n
    set L := Nat.log 2 n
    have hk1 : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
    have hL_ge : k - 1 ≤ L := by
      have hlt : 2 ^ (k - 1) < n := by
        simpa [k] using Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
      exact Nat.le_log_of_pow_le (by omega) (le_of_lt hlt)
    have hL_lt : L < n :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
    have hk_le_n : k ≤ n := by omega
    unfold parallelAdderTreeForward
    simp only [h1, ↓reduceIte, LayeredCircuit.gateCount_append, LayeredCircuit.gateCount_rev]
    rw [parallelAdderTreeInterm,
      cost_flatten LayeredCircuit.gateCount_append (by simp), List.map_map]
    have hsum : ∀ m,
        ((List.range' 1 m).map (LayeredCircuit.gateCount ∘ adderTreeLevelCircuit n)).sum ≤
          ((List.range' 1 m).map (levelAdderCount n)).sum * (8 * n - 3 * L - 5) + m * (3 * n) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range'_concat, one_mul, List.map_append, List.sum_append, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, List.map_singleton,
          List.sum_singleton]
        have hlv := adderTreeLevelCircuit_gateCount_le (d := 1 + m) hn2 (by omega)
        simp only [Function.comp_apply]
        nlinarith
    have hI := hsum (k - 1)
    rw [sum_levelAdderCount (by omega), treeNodeCount_clog_pred hn2] at hI
    have hR := adderTreeLevelCircuit_gateCount_le (d := k) hn2 hk1
    rw [levelAdderCount_clog hn2, one_mul] at hR
    have hsub_le : 8 * n - 3 * L - 5 ≤ 8 * n - (3 * k + 2) := by omega
    have hcomb1 : 2 * ((n - 2) * (8 * n - 3 * L - 5)) + (8 * n - 3 * L - 5) ≤
        (2 * n - 3) * (8 * n - (3 * k + 2)) := by
      have h2n3 : 2 * (n - 2) + 1 = 2 * n - 3 := by omega
      calc 2 * ((n - 2) * (8 * n - 3 * L - 5)) + (8 * n - 3 * L - 5)
          = (2 * (n - 2) + 1) * (8 * n - 3 * L - 5) := by ring
        _ = (2 * n - 3) * (8 * n - 3 * L - 5) := by rw [h2n3]
        _ ≤ (2 * n - 3) * (8 * n - (3 * k + 2)) := Nat.mul_le_mul_left _ hsub_le
    have hcomb2 : 2 * ((k - 1) * (3 * n)) + 3 * n = (2 * k - 1) * (3 * n) := by
      have h2k1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
      calc 2 * ((k - 1) * (3 * n)) + 3 * n = (2 * (k - 1) + 1) * (3 * n) := by ring
        _ = (2 * k - 1) * (3 * n) := by rw [h2k1]
    have htot :
        ((List.range' 1 (k - 1)).map (LayeredCircuit.gateCount ∘ adderTreeLevelCircuit n)).sum +
        LayeredCircuit.gateCount (adderTreeLevelCircuit n k) +
        ((List.range' 1 (k - 1)).map (LayeredCircuit.gateCount ∘ adderTreeLevelCircuit n)).sum ≤
        (2 * n - 3) * (8 * n - (3 * k + 2)) + (2 * k - 1) * (3 * n) := by
      omega
    zify [show 3 * k + 2 ≤ 8 * n by omega, show 3 ≤ 2 * n by omega,
      show 1 ≤ 2 * k by omega] at htot ⊢
    nlinarith

end Papers.arxiv_2604_09847
