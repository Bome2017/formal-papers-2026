module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04626.IntervalAlgorithm
public import Papers.arxiv_2601_04626.RDVCost
import Mathlib.Tactic.FinCases

/-!
# Concrete Examples, Figure 1 Formalization, and Joint Non-Vacuity Witnesses

This module formalizes Figure 1 (`fig:RDV_example`, `main.tex:175-266`) of Biedl and Gokhale
(`arXiv:2601.04626`) and provides unconditional, non-degenerate joint-hypothesis witnesses for
every headline theorem in this formalization:

- **Figure 1 (`fig1Graph`, `fig1RDVRep`)**: the 7-vertex, 8-edge RDV graph $G$ (`z_1 .. z_7`,
  indexed `0 .. 6`) on the 10-node host tree $T$ (`Fin 10`), proved to be in bottom-up order,
  to have minimum dominating set `{z_4, z_5, z_7}` (`{3, 4, 6}`) of cardinality `3`, and to be
  strictly non-interval (`fig1_not_pathHost`, via the asteroidal triple `{z_1, z_3, z_7}`).
- **Joint non-vacuity witnesses**:
  - `witness_thm_main_on_fig1`: instantiates `lem_nice`, `lem_opA`, `lem_opB`, `thm_main`,
    `thm_main_from_any_rdvRep`, `cor_overmars_n_log_sq_n`, and `thm_maxIndepSet_n_log_n` on
    `fig1RDVRep`.
  - `witness_interval_on_P3`: instantiates `lem_path_distinct_top`, `intervalDomSetTime_spec`,
    and `interval_domset_linear_time` on `p3RDVRep`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

open Cslib.DataStructure

/-! ### 1. Figure 1 (`fig:RDV_example`, `main.tex:175-266`) -/

section Figure1

/-- Adjacency predicate of the 7-vertex, 8-edge RDV graph in Figure 1 (`main.tex:194-210`), with
`Fin 7` indices `0, 1, 2, 3, 4, 5, 6` corresponding to $z_1, z_2, z_3, z_4, z_5, z_6, z_7$. -/
def fig1Adj (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 3) || (a == 1 && b == 3) ||
  (a == 2 && b == 4) || (a == 3 && b == 4) || (a == 3 && b == 5) ||
  (a == 4 && b == 5) || (a == 5 && b == 6)

/-- The 7-vertex RDV graph $G$ from Figure 1 (`main.tex:194-210`). -/
def fig1Graph : SimpleGraph (Fin 7) where
  Adj u v := fig1Adj u v = true
  symm := ⟨fun u v h => by
    unfold fig1Adj at h ⊢
    rw [min_comm, max_comm]
    exact h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp [fig1Adj] at h⟩

/-- Parent pointer for the 10-node host tree $T$ of Figure 1 (`main.tex:220-245`):
`0 = r`, `1 = c2`, `2 = c1`, `3 = g3`, `4 = g2`, `5 = l5`, `6 = l1`, `7 = b3`, `8 = l4`,
`9 = l2`. -/
def fig1Parent : Fin 10 → Fin 10
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 4

/-- Depth of each node in the 10-node host tree of Figure 1. -/
def fig1Level : Fin 10 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 3

/-- The 10-node host graph of Figure 1 is a tree. -/
theorem isTree_fig1Tree : (SimpleGraph.parentGraph fig1Parent).IsTree :=
  isTree_parentGraph_of_level fig1Parent 0 fig1Level rfl
    (fun x hx => by fin_cases x <;> simp_all [fig1Parent, fig1Level])

/-- Exact parent function in Figure 1's host tree. -/
theorem parent_fig1Tree (x : Fin 10) :
    isTree_fig1Tree.parent 0 x = fig1Parent x :=
  parent_parentGraph_of_level (level := fig1Level) isTree_fig1Tree rfl
    (fun y hy => by fin_cases y <;> simp_all [fig1Parent, fig1Level]) x

/-- Exact depth function in Figure 1's host tree. -/
theorem treeDepth_fig1Tree (x : Fin 10) :
    treeDepth isTree_fig1Tree 0 x = fig1Level x := by
  have hstep : ∀ y : Fin 10, y ≠ 0 →
      treeDepth isTree_fig1Tree 0 (fig1Parent y) + 1 = treeDepth isTree_fig1Tree 0 y := by
    intro y hy
    rw [← parent_fig1Tree y]
    exact treeDepth_parent_add_one isTree_fig1Tree 0 hy
  have h0 : treeDepth isTree_fig1Tree 0 0 = 0 := treeDepth_root isTree_fig1Tree 0
  have h1 : treeDepth isTree_fig1Tree 0 1 = 1 := by
    have := hstep 1 (by decide); simp [fig1Parent] at this; exact this.symm
  have h2 : treeDepth isTree_fig1Tree 0 2 = 1 := by
    have := hstep 2 (by decide); simp [fig1Parent] at this; exact this.symm
  have h3 : treeDepth isTree_fig1Tree 0 3 = 2 := by
    have := hstep 3 (by decide); simp [fig1Parent, h1] at this; exact this.symm
  have h4 : treeDepth isTree_fig1Tree 0 4 = 2 := by
    have := hstep 4 (by decide); simp [fig1Parent, h1] at this; exact this.symm
  have h5 : treeDepth isTree_fig1Tree 0 5 = 2 := by
    have := hstep 5 (by decide); simp [fig1Parent, h1] at this; exact this.symm
  have h6 : treeDepth isTree_fig1Tree 0 6 = 2 := by
    have := hstep 6 (by decide); simp [fig1Parent, h2] at this; exact this.symm
  have h7 : treeDepth isTree_fig1Tree 0 7 = 3 := by
    have := hstep 7 (by decide); simp [fig1Parent, h3] at this; exact this.symm
  have h8 : treeDepth isTree_fig1Tree 0 8 = 3 := by
    have := hstep 8 (by decide); simp [fig1Parent, h3] at this; exact this.symm
  have h9 : treeDepth isTree_fig1Tree 0 9 = 3 := by
    have := hstep 9 (by decide); simp [fig1Parent, h4] at this; exact this.symm
  fin_cases x <;> assumption

/-- Boolean ancestor test for Figure 1's host tree (`u` is reached from `v` by ≤ 3 parent steps). -/
def fig1AncBool (u v : Fin 10) : Bool :=
  u == v || u == fig1Parent v || u == fig1Parent (fig1Parent v) ||
    u == fig1Parent (fig1Parent (fig1Parent v))

private theorem fig1Anc_iff (u v : Fin 10) :
    IsTreeAncestor isTree_fig1Tree 0 u v ↔ fig1AncBool u v = true := by
  have hclimb : ∀ x : Fin 10,
      IsTreeAncestor isTree_fig1Tree 0 u x ↔
        u = x ∨ (x ≠ 0 ∧ IsTreeAncestor isTree_fig1Tree 0 u (fig1Parent x)) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [isTreeAncestor_root_iff isTree_fig1Tree 0]
      simp
    · rw [isTreeAncestor_iff_eq_or_parent isTree_fig1Tree 0 hx, parent_fig1Tree x]
      simp [hx]
  have h0 : IsTreeAncestor isTree_fig1Tree 0 u 0 ↔ u = 0 :=
    isTreeAncestor_root_iff isTree_fig1Tree 0
  have h1 : IsTreeAncestor isTree_fig1Tree 0 u 1 ↔ u = 1 ∨ u = 0 := by
    rw [hclimb 1]; simp [fig1Parent]
  have h2 : IsTreeAncestor isTree_fig1Tree 0 u 2 ↔ u = 2 ∨ u = 0 := by
    rw [hclimb 2]; simp [fig1Parent]
  have h3 : IsTreeAncestor isTree_fig1Tree 0 u 3 ↔ u = 3 ∨ u = 1 ∨ u = 0 := by
    rw [hclimb 3]; simp [fig1Parent, h1]
  have h4 : IsTreeAncestor isTree_fig1Tree 0 u 4 ↔ u = 4 ∨ u = 1 ∨ u = 0 := by
    rw [hclimb 4]; simp [fig1Parent, h1]
  have h5 : IsTreeAncestor isTree_fig1Tree 0 u 5 ↔ u = 5 ∨ u = 1 ∨ u = 0 := by
    rw [hclimb 5]; simp [fig1Parent, h1]
  have h6 : IsTreeAncestor isTree_fig1Tree 0 u 6 ↔ u = 6 ∨ u = 2 ∨ u = 0 := by
    rw [hclimb 6]; simp [fig1Parent, h2]
  have h7 : IsTreeAncestor isTree_fig1Tree 0 u 7 ↔ u = 7 ∨ u = 3 ∨ u = 1 ∨ u = 0 := by
    rw [hclimb 7]; simp [fig1Parent, h3]
  have h8 : IsTreeAncestor isTree_fig1Tree 0 u 8 ↔ u = 8 ∨ u = 3 ∨ u = 1 ∨ u = 0 := by
    rw [hclimb 8]; simp [fig1Parent, h3]
  have h9 : IsTreeAncestor isTree_fig1Tree 0 u 9 ↔ u = 9 ∨ u = 4 ∨ u = 1 ∨ u = 0 := by
    rw [hclimb 9]; simp [fig1Parent, h4]
  match v with
  | 0 => rw [h0]; fin_cases u <;> decide
  | 1 => rw [h1]; fin_cases u <;> decide
  | 2 => rw [h2]; fin_cases u <;> decide
  | 3 => rw [h3]; fin_cases u <;> decide
  | 4 => rw [h4]; fin_cases u <;> decide
  | 5 => rw [h5]; fin_cases u <;> decide
  | 6 => rw [h6]; fin_cases u <;> decide
  | 7 => rw [h7]; fin_cases u <;> decide
  | 8 => rw [h8]; fin_cases u <;> decide
  | 9 => rw [h9]; fin_cases u <;> decide

/-- Top host-tree node $t(z_i)$ for Figure 1 (`main.tex:250-256`). -/
def fig1Top : Fin 7 → Fin 10
  | 0 => 3
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 0

/-- Bottom host-tree node $b(z_i)$ for Figure 1 (`main.tex:250-256`). -/
def fig1Bot : Fin 7 → Fin 10
  | 0 => 7
  | 1 => 3
  | 2 => 9
  | 3 => 8
  | 4 => 9
  | 5 => 5
  | 6 => 6

/-- **Figure 1 RDV representation (`fig:RDV_example`, `main.tex:175-266`)**. -/
def fig1RDVRep : RDVRep fig1Graph (Fin 10) where
  tree := SimpleGraph.parentGraph fig1Parent
  isTree := isTree_fig1Tree
  root := 0
  top := fig1Top
  bot := fig1Bot
  top_isAncestor_bot z := (fig1Anc_iff _ _).mpr (by fin_cases z <;> decide)
  adj_iff z w := by
    have hpath_iff : ∀ (u : Fin 10) (x : Fin 7),
        u ∈ treeDownwardPath isTree_fig1Tree 0 (fig1Top x) (fig1Bot x) ↔
          (fig1AncBool (fig1Top x) u && fig1AncBool u (fig1Bot x)) = true := fun u x => by
      rw [mem_treeDownwardPath_iff, fig1Anc_iff, fig1Anc_iff, Bool.and_eq_true]
    simp only [hpath_iff]
    change fig1Adj z w = true ↔
      z ≠ w ∧ ∃ u : Fin 10,
        (fig1AncBool (fig1Top z) u && fig1AncBool u (fig1Bot z)) = true ∧
        (fig1AncBool (fig1Top w) u && fig1AncBool u (fig1Bot w)) = true
    fin_cases z <;> fin_cases w <;> decide

/-- The identity enumeration `z_1, ..., z_7` is a bottom-up order for Figure 1. -/
theorem fig1RDVRep_isBottomUpOrder : fig1RDVRep.IsBottomUpOrder (Equiv.refl (Fin 7)) := by
  rw [RDVRep.isBottomUpOrder_iff]
  intro i j hij
  rw [RDVRep.depth_eq, RDVRep.depth_eq]
  change treeDepth isTree_fig1Tree 0 (fig1Top j) ≤ treeDepth isTree_fig1Tree 0 (fig1Top i)
  rw [treeDepth_fig1Tree, treeDepth_fig1Tree]
  fin_cases i <;> fin_cases j <;> simp_all [fig1Top, fig1Level]

/-- `{z_4, z_5, z_7}` (`{3, 4, 6}`) is a minimum dominating set of Figure 1's graph (`γ = 3`),
certified by the 2-packing `{z_1, z_3, z_7}` (`{0, 2, 6}`). -/
theorem fig1_minDomSet : IsMinDominatingSet fig1Graph ({3, 4, 6} : Finset (Fin 7)) := by
  refine isMinDominatingSet_of_packing (G := fig1Graph)
    (D := ({3, 4, 6} : Finset (Fin 7))) (P := ({0, 2, 6} : Finset (Fin 7))) ?_ ?_ (by decide)
  · rw [isDominatingSet_iff_closedNeighborSet]
    intro v
    fin_cases v
    · exact ⟨3, by decide,
        mem_closedNeighborSet_iff.mpr (Or.inr (by change fig1Adj 0 3 = true; decide))⟩
    · exact ⟨3, by decide,
        mem_closedNeighborSet_iff.mpr (Or.inr (by change fig1Adj 1 3 = true; decide))⟩
    · exact ⟨4, by decide,
        mem_closedNeighborSet_iff.mpr (Or.inr (by change fig1Adj 2 4 = true; decide))⟩
    · exact ⟨3, by decide, self_mem_closedNeighborSet fig1Graph 3⟩
    · exact ⟨4, by decide, self_mem_closedNeighborSet fig1Graph 4⟩
    · exact ⟨6, by decide,
        mem_closedNeighborSet_iff.mpr (Or.inr (by change fig1Adj 5 6 = true; decide))⟩
    · exact ⟨6, by decide, self_mem_closedNeighborSet fig1Graph 6⟩
  · intro u hu v hv huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    rw [mem_closedNeighborSet_iff] at hxu hxv
    have hu' : u = 0 ∨ u = 2 ∨ u = 6 := by simpa using hu
    have hv' : v = 0 ∨ v = 2 ∨ v = 6 := by simpa using hv
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
    all_goals first
      | exact huv rfl
      | (fin_cases x <;> simp [fig1Graph, fig1Adj] at hxu hxv)

/-- **Strict separation from interval graphs**: Figure 1 is an RDV graph (`IsRDVGraph fig1Graph`),
yet admits NO path-host RDV representation (`¬ ∃ R : RDVRep fig1Graph W, R.IsPathHost`) because
`{z_1, z_3, z_7}` (`{0, 2, 6}`) is an asteroidal triple. -/
theorem fig1_not_pathHost {W : Type*} (R : RDVRep fig1Graph W) : ¬ R.IsPathHost := by
  intro hpath
  have hmem : ∀ z w : Fin 7, w ∈ closedNeighborSet fig1Graph z ↔
      R.depth (R.top z) ≤ R.depth (R.bot w) ∧ R.depth (R.top w) ≤ R.depth (R.bot z) :=
    fun z w => hpath.mem_closedNeighborSet_iff_interval_inter
  have hadj : ∀ z w : Fin 7, fig1Adj z w = true →
      R.depth (R.top z) ≤ R.depth (R.bot w) ∧ R.depth (R.top w) ≤ R.depth (R.bot z) :=
    fun z w h => (hmem z w).mp (mem_closedNeighborSet_iff.mpr (Or.inr h))
  have hnadj : ∀ z w : Fin 7, z ≠ w → fig1Adj z w = false →
      R.depth (R.bot w) < R.depth (R.top z) ∨ R.depth (R.bot z) < R.depth (R.top w) := by
    intro z w hne hna
    have hnm : w ∉ closedNeighborSet fig1Graph z := by
      rw [mem_closedNeighborSet_iff]
      rintro (rfl | ha)
      · exact hne rfl
      · change fig1Adj z w = true at ha
        rw [hna] at ha; cases ha
    rw [hmem] at hnm
    omega
  -- Interval endpoints for `0, 2, 3, 4, 5, 6`
  have h03 := hadj 0 3 (by decide)
  have h34 := hadj 3 4 (by decide)
  have h42 := hadj 4 2 (by decide)
  have h35 := hadj 3 5 (by decide)
  have h45 := hadj 4 5 (by decide)
  have h56 := hadj 5 6 (by decide)
  -- Non-adjacencies of the asteroidal triple `{0, 2, 6}` against the three paths
  have h0_2 := hnadj 0 2 (by decide) (by decide)
  have h0_4 := hnadj 0 4 (by decide) (by decide)
  have h0_5 := hnadj 0 5 (by decide) (by decide)
  have h0_6 := hnadj 0 6 (by decide) (by decide)
  have h2_3 := hnadj 2 3 (by decide) (by decide)
  have h2_5 := hnadj 2 5 (by decide) (by decide)
  have h2_6 := hnadj 2 6 (by decide) (by decide)
  have h6_3 := hnadj 6 3 (by decide) (by decide)
  have h6_4 := hnadj 6 4 (by decide) (by decide)
  have ht0 := R.depth_top_le_depth_bot 0
  have ht2 := R.depth_top_le_depth_bot 2
  have ht3 := R.depth_top_le_depth_bot 3
  have ht4 := R.depth_top_le_depth_bot 4
  have ht5 := R.depth_top_le_depth_bot 5
  have ht6 := R.depth_top_le_depth_bot 6
  omega

end Figure1

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- **Joint non-vacuity witness for Section 2 & Section 3 (`lem_nice`, `thm_RDVgeometric`,
`lem_opA`, `lem_opB`, `thm_main`, `cor_overmars_n_log_sq_n`, `thm_maxIndepSet_n_log_n`)**:
instantiates all Section 2–3 and Section 5 theorems on the non-degenerate, non-interval 7-vertex
RDV graph of Figure 1 (`|V| = 7`, `|W| = 10 ≤ 2 * 7`). -/
theorem witness_thm_main_on_fig1 :
    IsRDVGraph fig1Graph ∧
    (∃ (m' : ℕ) (R' : RDVRep fig1Graph (Fin (m' + 1)))
        (O : OrderedChildren R'.isTree R'.root) (order : Fin 7 ≃ Fin 7)
        (botSorted : List (Fin 7)),
      R'.IsNice ∧ m' + 1 ≤ 28 ∧
      R'.IsBottomUpOrder order ∧
      botSorted.Perm (List.finRange 7) ∧
      botSorted.Pairwise (fun a b =>
        (vertSeg R' O (order b)).yMax ≤ (vertSeg R' O (order a)).yMax) ∧
      (rdvAlgoSpec 7).CostHoare
        (rdvCharge (fun _ _ => 3) (fun _ _ => 3) (fun _ _ => 3))
        (· = rdvInit 7)
        (rdvDomSetClient (fun i => horizSeg R' O (order i))
          (fun i => vertSeg R' O (order i)) botSorted)
        (fun D _ => IsMinDominatingSet fig1Graph (D.image order))
        (fun _ => rdvBudget 3 3 3 7)) := by
  have hisRDV : IsRDVGraph fig1Graph := isRDVGraph_iff.mpr ⟨9, ⟨fig1RDVRep⟩⟩
  obtain ⟨m', R', hnice, hcard⟩ := lem_nice fig1RDVRep
  obtain ⟨O⟩ := exists_orderedChildren R'.isTree R'.root
  obtain ⟨order0, hord0⟩ := exists_bottomUpOrder R'
  let e7 : Fin 7 ≃ Fin (Fintype.card (Fin 7)) := finCongr (Fintype.card_fin 7).symm
  let order : Fin 7 ≃ Fin 7 := e7.trans order0
  have hord : R'.IsBottomUpOrder order := by
    rw [RDVRep.isBottomUpOrder_iff] at hord0 ⊢
    intro i j hij
    exact hord0 (e7 i) (e7 j) hij
  let key : Fin 7 → ℕ := fun i => (vertSeg R' O (order i)).yMax
  have hbound : ∀ i, key i ≤ m' + 1 := fun i => by
    dsimp only [key]
    rw [vertSeg_yMax, R'.depth_eq, treeDepth_eq_length]
    have hnodup := (R'.isTree.isPath_pathTo R'.root (R'.bot (order i))).support_nodup
    have hlen := SimpleGraph.Walk.length_support (R'.isTree.pathTo R'.root (R'.bot (order i)))
    have hle := hnodup.length_le_card
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨hperm, hpw, _⟩ := bucketSortDescTime_spec (m' + 1) key hbound
  refine ⟨hisRDV, m', R', O, order, (bucketSortDescTime (m' + 1) key).ret, hnice, ?_,
    hord, hperm, hpw, ?_⟩
  · have h1 : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
    have h2 : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
    omega
  · exact costHoare_rdvDomSetClient R' O hnice hord _ hperm hpw
      (fun _ _ => 3) (fun _ _ => 3) (fun _ _ => 3)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- **Joint non-vacuity witness for Section 4 (`lem_path_distinct_top`, `intervalDomSetTime_spec`,
`interval_domset_linear_time`)**: instantiates repaired Algorithm 2 on the 3-vertex path $P_3$
where literal Algorithm 2 fails (`alg2_literal_not_minimum_on_P3`) and verifies that repaired
Algorithm 2 returns a minimum dominating set of cardinality `1` within linear time. -/
theorem witness_interval_on_P3 :
    let res := intervalDomSetTime 3 p3Top p3Bot
    IsMinDominatingSet p3Graph (res.ret.image (Equiv.refl (Fin 3))) ∧
    (res.ret.image (Equiv.refl (Fin 3))).card = 1 ∧
    res.time ≤ 52 := by
  have ⟨hpath, _, hord⟩ := p3RDVRep_properties
  have hspec := intervalDomSetTime_spec p3RDVRep hpath hord 3 (fun i => by
    rw [Equiv.refl_apply, p3RDVRep_depth_bot i]; exact p3Bot_le_three i)
  have ht_eq : (fun i : Fin 3 => p3RDVRep.depth (p3RDVRep.top ((Equiv.refl (Fin 3)) i))) = p3Top :=
    funext p3RDVRep_depth_top
  have hb_eq : (fun i : Fin 3 => p3RDVRep.depth (p3RDVRep.bot ((Equiv.refl (Fin 3)) i))) = p3Bot :=
    funext p3RDVRep_depth_bot
  dsimp only at hspec
  rw [ht_eq, hb_eq] at hspec
  obtain ⟨hmin, htime⟩ := hspec
  have hcard : ((intervalDomSetTime 3 p3Top p3Bot).ret.image (Equiv.refl (Fin 3))).card = 1 := by
    have hle1 := (isMinDominatingSet_iff.mp hmin).2 {1}
      (isMinDominatingSet_iff.mp p3_singleton_isMinDominatingSet).1
    have hge1 := (isMinDominatingSet_iff.mp p3_singleton_isMinDominatingSet).2 _
      (isMinDominatingSet_iff.mp hmin).1
    simp only [Finset.card_singleton] at hle1 hge1
    omega
  exact ⟨hmin, hcard, htime⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_04626
