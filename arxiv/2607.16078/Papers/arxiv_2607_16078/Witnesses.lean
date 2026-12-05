module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.VisibilityFPT
public import Papers.arxiv_2607_16078.PseudopolyFPT
public import Papers.arxiv_2607_16078.NPHardness
public import Papers.arxiv_2607_16078.Cycles
public import Papers.arxiv_2607_16078.TreeLPTime

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module provides unconditional, concrete, non-degenerate witnesses verifying that the
hypotheses of all headline theorems in the formalization of Dominik Scheder and Johannes Tantow,
*Solving Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`) are jointly
satisfiable on genuine multi-vertex graphs with non-empty priceable and fixed-price vertex sets and
positive weights:

* **LCA tree witness (`witnessPath4`)**: a 4-vertex path `pathGraph 4` with `P = {0, 2}` and fixed
  weights `w 1 = 3`, `w 3 = 5`, witnessing `IsLCATree`, `solveLCATreeGeneral_spec`,
  `solvePseudopoly_correct`, and `StackelbergVCLCA` membership (both YES and NO targets).
* **Visibility-3 non-LCA tree witness (`witnessStar3`)**: the 4-vertex star `K_{1,3}` with fixed
  center `0` of weight `5` and priceable leaves `{1, 2, 3}`, proving `visibilityNum = 3`,
  `¬ ∃ r, IsLCATree`, and strict separation of `witnessStar3Inst 5` in
  `StackelbergVCTree \ StackelbergVCLCA` together with a NO target
  `witnessStar3Inst 6 ∉ StackelbergVCTree`.
* **Cut-vertex split witness (`witnessPath5Split`)**: splitting `pathGraph 5` at priceable cut
  vertex `2` into `{0, 1, 2}` and `{2, 3, 4}`, instantiating `IsSplitAt` and
  `optRev_split_at_priceable`.
* **Even-cycle witness (`witnessCycle4`)**: `cycleGraph 4` with `P = {0, 2}`, instantiating
  `isBipartite_cycleGraph_even` and `optRev_evenCycle_eq_max_paths`.
* **Single-commitment `NP`-hardness witness (`witness_single_commit_yes_no`)**: concrete 11-vertex
  Figure 8 tree instances in and outside `StackelbergVCSingleCommit`, plus the strict separation
  `figure8_uncommitted_strictly_better` on `a = ![4, 4]`.

## Main results

* `Papers.arxiv_2607_16078.witness_lca_and_pseudopoly`.
* `Papers.arxiv_2607_16078.witness_visibility_three_non_lca`.
* `Papers.arxiv_2607_16078.witness_tree_instances_yes_no`.
* `Papers.arxiv_2607_16078.witness_split_at_priceable`.
* `Papers.arxiv_2607_16078.witness_even_cycle`.
* `Papers.arxiv_2607_16078.witness_single_commit_yes_no`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph Cslib.Complexity

/-! ### 1. Concrete LCA Tree Witness (`pathGraph 4`) -/

section Path4Witness

/-- Priceable vertices `{0, 2}` on `pathGraph 4`. -/
@[expose] def witnessPath4P : Finset (Fin 4) := {0, 2}

/-- Integer vertex weights on `pathGraph 4`: fixed vertices `1` and `3` have weights `3` and `5`. -/
@[expose] def witnessPath4W : Fin 4 → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 0
  | 3 => 5

/-- Explicit rooted tree structure on `pathGraph 4` rooted at `0`. -/
@[expose] def witnessPath4Tree : RootedTree (Fin 4) :=
  .node 0 [.node 1 [.node 2 [.node 3 []]]]

private lemma witnessPath4Tree_isRootingOf : witnessPath4Tree.IsRootingOf (pathGraph 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessPath4Tree, RootedTree.verts_node]
  · intro v
    fin_cases v <;> simp [witnessPath4Tree, RootedTree.verts_node]
  · intro x y
    dsimp only [witnessPath4Tree]
    simp only [RootedTree.adjRel_node_iff, RootedTree.root_node, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_left, false_and, exists_false, or_assoc, pathGraph_adj]
    fin_cases x <;> fin_cases y <;> decide

private lemma witnessPath4P_isIndepSet :
    (pathGraph 4).IsIndepSet (witnessPath4P : Set (Fin 4)) := by
  intro u hu v hv _
  fin_cases u <;> fin_cases v <;> simp_all [witnessPath4P, pathGraph_adj]

private lemma witnessPath4_optRev :
    optRev (pathGraph 4) witnessPath4P (fun v => (witnessPath4W v : ℝ≥0)) Commitment.empty =
      WithBot.some (8 : ℝ≥0∞) := by
  have h8 : pseudoDPVal edgeRev witnessPath4P witnessPath4W witnessPath4Tree = some 8 := by
    simp only [pseudoDPVal_eq_max, pseudoDPRec_node, witnessPath4Tree, RootedTree.root_node,
      List.foldl_cons, List.foldl_nil]
    decide
  rw [← pseudoDPVal_eq_optRev witnessPath4Tree_isRootingOf witnessPath4P
    witnessPath4P_isIndepSet witnessPath4W, h8]
  simp [optNatToWithBot_some]

/-- **Joint-hypothesis witness for Theorems `LCAResult` and `PseudopolyResult`**: on `pathGraph 4`
with `P = {0, 2}` and weights `w 1 = 3, w 3 = 5`, the tree is an LCA tree of visibility `≤ 2`,
optimal revenue is `8`, `solvePseudopoly` returns `some 8`, and `solveLCATreeGeneral` computes both
optimal revenue `8` and a feasible optimal pricing in linear time. -/
theorem witness_lca_and_pseudopoly :
    (pathGraph 4).IsTree ∧
    (pathGraph 4).IsIndepSet (witnessPath4P : Set (Fin 4)) ∧
    IsLCATree (pathGraph 4) witnessPath4P 0 ∧
    visibilityNum (pathGraph 4) witnessPath4P ≤ 2 ∧
    optRev (pathGraph 4) witnessPath4P (fun v => (witnessPath4W v : ℝ≥0)) Commitment.empty =
      WithBot.some (8 : ℝ≥0∞) ∧
    (solvePseudopoly witnessPath4P witnessPath4W 5 witnessPath4Tree).ret = some 8 ∧
    ∃ (val : ℝ≥0) (ls : List (Fin 4 × ℝ≥0∞)),
      (solveLCATreeGeneral witnessPath4P (fun v => (witnessPath4W v : ℝ≥0)) witnessPath4Tree).ret =
        some (val, ls) ∧
      val = 8 ∧
      IsFeasiblePricing (pathGraph 4) witnessPath4P (fun v => (witnessPath4W v : ℝ≥0))
        Commitment.empty (priceLookup ls) ∧
      revenue witnessPath4P (priceLookup ls) = 8 := by
  have hTree : (pathGraph 4).IsTree := witnessPath4Tree_isRootingOf.isTree
  have hLCA : IsLCATree (pathGraph 4) witnessPath4P 0 :=
    isLCATree_pathGraph (by omega) (by decide)
  have hVis : visibilityNum (pathGraph 4) witnessPath4P ≤ 2 :=
    visibilityNum_pathGraph_le_two 4 witnessPath4P
  have hWle : ∀ v ∈ witnessPath4Tree.verts, witnessPath4W v ≤ 5 := by
    intro v _; fin_cases v <;> decide
  have hOpt := witnessPath4_optRev
  have hCorr := solvePseudopoly_correct witnessPath4Tree_isRootingOf witnessPath4P
    witnessPath4P_isIndepSet witnessPath4W 5 hWle
  rw [hOpt] at hCorr
  have hRet8 : (solvePseudopoly witnessPath4P witnessPath4W 5 witnessPath4Tree).ret = some 8 := by
    cases hR : (solvePseudopoly witnessPath4P witnessPath4W 5 witnessPath4Tree).ret with
    | none =>
      rw [hR, optNatToWithBot_none] at hCorr
      exact absurd hCorr (by simp)
    | some k =>
      rw [hR, optNatToWithBot_some] at hCorr
      have hNat : k = 8 := by
        have h1 : (k : ℝ≥0∞) = (8 : ℝ≥0∞) := by simpa using WithBot.coe_injective hCorr
        exact Nat.cast_injective h1
      rw [hNat]
  have hLCARoot : IsLCATree (pathGraph 4) witnessPath4P witnessPath4Tree.root := by
    simpa [witnessPath4Tree, RootedTree.root_node] using hLCA
  have hGen := solveLCATreeGeneral_spec witnessPath4Tree_isRootingOf hLCARoot
    (fun v => (witnessPath4W v : ℝ≥0))
  refine ⟨hTree, witnessPath4P_isIndepSet, hLCA, hVis, hOpt, hRet8, ?_⟩
  cases hRes : (solveLCATreeGeneral witnessPath4P (fun v => (witnessPath4W v : ℝ≥0))
      witnessPath4Tree).ret with
  | top =>
    have hTop := hGen.2
    rw [hRes, hOpt] at hTop
    exact absurd (WithBot.coe_injective hTop) (by simp)
  | coe pair =>
    have hPair := hGen.2
    rw [hRes] at hPair
    rcases hPair with ⟨hValEq, hFeas, hRev⟩
    rw [hOpt] at hValEq
    have h8 : pair.1 = 8 := by
      have hCoe : (pair.1 : ℝ≥0∞) = ((8 : ℝ≥0) : ℝ≥0∞) := by
        simpa using WithBot.coe_injective hValEq
      exact ENNReal.coe_injective hCoe
    exact ⟨pair.1, pair.2, rfl, h8, hFeas, h8 ▸ hRev⟩

end Path4Witness

/-! ### 2. Concrete Visibility-3 Non-LCA Tree Witness (`K_{1,3}`) -/

section Star3Witness

/-- Adjacency relation of the 4-vertex star `K_{1,3}` centered at `0`. -/
@[expose] def star3Adj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)

private instance : DecidableRel star3Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- The 4-vertex star graph `K_{1,3}` centered at `0`. -/
def star3Graph : SimpleGraph (Fin 4) where
  Adj := star3Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

private instance : DecidableRel star3Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (star3Adj u v))

/-- Priceable leaves `{1, 2, 3}` of `star3Graph`. -/
@[expose] def star3P : Finset (Fin 4) := {1, 2, 3}

/-- Weights on `star3Graph`: center `0` has weight `5`, leaves have weight `0`. -/
@[expose] def star3W : Fin 4 → ℕ
  | 0 => 5
  | _ => 0

/-- Rooted tree representation of `star3Graph` rooted at `0`. -/
@[expose] def star3Tree : RootedTree (Fin 4) :=
  .node 0 [.node 1 [], .node 2 [], .node 3 []]

private lemma star3Tree_isRootingOf : star3Tree.IsRootingOf star3Graph := by
  refine ⟨?_, ?_, ?_⟩
  · simp [star3Tree, RootedTree.verts_node]
  · intro v
    fin_cases v <;> simp [star3Tree, RootedTree.verts_node]
  · intro x y
    dsimp only [star3Tree]
    simp only [RootedTree.adjRel_node_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, RootedTree.root_node, false_and, exists_false, or_false]
    fin_cases x <;> fin_cases y <;> decide

private lemma star3P_isIndepSet : star3Graph.IsIndepSet (star3P : Set (Fin 4)) := by
  intro u hu v hv _
  fin_cases u <;> fin_cases v <;> simp_all [star3P, star3Graph, star3Adj]

private lemma star3_optRev :
    optRev star3Graph star3P (fun v => (star3W v : ℝ≥0)) Commitment.empty =
      WithBot.some (5 : ℝ≥0∞) := by
  have h5 : pseudoDPVal edgeRev star3P star3W star3Tree = some 5 := by
    simp only [pseudoDPVal_eq_max, pseudoDPRec_node, star3Tree, RootedTree.root_node,
      List.foldl_cons, List.foldl_nil]
    decide
  rw [← pseudoDPVal_eq_optRev star3Tree_isRootingOf star3P star3P_isIndepSet star3W, h5]
  simp [optNatToWithBot_some]

/-- **Strict separation witness for Corollary `FPTResult`**: the star `K_{1,3}` with fixed center
`0` and priceable leaves `{1, 2, 3}` is a tree with independent priceable set, exact visibility
number `3`, and admits no LCA-tree rooting. -/
theorem witness_visibility_three_non_lca :
    star3Graph.IsTree ∧
    star3Graph.IsIndepSet (star3P : Set (Fin 4)) ∧
    visibilityNum star3Graph star3P = 3 ∧
    ¬ ∃ r : Fin 4, IsLCATree star3Graph star3P r := by
  have hTree : star3Graph.IsTree := star3Tree_isRootingOf.isTree
  have hVis0 : visiblePriceable star3Graph star3P 0 = star3P := by
    ext v
    rw [mem_visiblePriceable]
    constructor
    · exact fun h => h.1
    · intro hv
      refine ⟨hv, canSee_of_adj star3P ?_⟩
      left
      refine ⟨rfl, ?_⟩
      intro hv0
      subst hv0
      simp [star3P] at hv
  have hCard3 : (visiblePriceable star3Graph star3P 0).card = 3 := by
    rw [hVis0]; decide
  have hGe3 : 3 ≤ visibilityNum star3Graph star3P := by
    have hle := card_visiblePriceable_le_visibilityNum star3Graph star3P (u := 0) (by decide)
    omega
  have hLe3 : visibilityNum star3Graph star3P ≤ 3 := by
    rw [visibilityNum_le_iff]
    intro u _
    have hsub : visiblePriceable star3Graph star3P u ⊆ star3P := fun v hv =>
      (mem_visiblePriceable.mp hv).1
    exact (Finset.card_le_card hsub).trans (by decide)
  have hEq3 : visibilityNum star3Graph star3P = 3 := le_antisymm hLe3 hGe3
  have hNotLCA : ¬ ∃ r : Fin 4, IsLCATree star3Graph star3P r := by
    rintro ⟨r, hLCA⟩
    have hLe2 : visibilityNum star3Graph star3P ≤ 2 :=
      (isLCATree_iff_visibilityNum_le_two hTree hLCA.root_mem).mp hLCA
    omega
  exact ⟨hTree, star3P_isIndepSet, hEq3, hNotLCA⟩

end Star3Witness

/-! ### 3. Concrete Binary-Encoded `StackelbergVCTree` and `StackelbergVCLCA` Witnesses -/

section BinaryTreeWitnesses

/-- Binary-encoded `StackelbergVCTreeInstance` for `pathGraph 4` (`P = {0, 2}`, `w 1 = 3`,
`w 3 = 5`, optimum `8`). -/
def witnessPath4Inst (target : ℕ) : StackelbergVCTreeInstance :=
  { graph := { vertices := [0, 1, 2, 3], edges := [(0, 1), (1, 2), (2, 3)] }
    priceable := [0, 2]
    weights := [(1, 3), (3, 5)]
    target := target }

/-- Binary-encoded `StackelbergVCTreeInstance` for the visibility-3 star `K_{1,3}` (`P = {1, 2, 3}`,
`w 0 = 5`, optimum `5`). -/
def witnessStar3Inst (target : ℕ) : StackelbergVCTreeInstance :=
  { graph := { vertices := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (0, 3)] }
    priceable := [1, 2, 3]
    weights := [(0, 5)]
    target := target }

/-- Graph isomorphism preserves `CanSee`. -/
private lemma canSee_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {PV : Finset V} {PW : Finset W} (hP : ∀ v, v ∈ PV ↔ e v ∈ PW) {u v : V}
    (h : CanSee G PV u v) : CanSee H PW (e u) (e v) := by
  rw [canSee_iff] at h ⊢
  obtain ⟨p, hpPath, hp⟩ := h
  refine ⟨p.map e.toHom, hpPath.map e.injective, ?_⟩
  intro x hx hx1 hx2
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact fun hxP => hp y hy (fun h1 => hx1 (congrArg e h1)) (fun h2 => hx2 (congrArg e h2))
    ((hP y).mpr hxP)

/-- Graph isomorphism preserves `visibilityNum`. -/
private lemma iso_visibilityNum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {PV : Finset V} {PW : Finset W} (hP : ∀ v, v ∈ PV ↔ e v ∈ PW) :
    visibilityNum G PV = visibilityNum H PW := by
  classical
  have hPsymm : ∀ w, w ∈ PW ↔ e.symm w ∈ PV := fun w => by
    have := hP (e.symm w)
    rw [e.apply_symm_apply] at this
    exact this.symm
  have hCan : ∀ u v : V, CanSee G PV u v ↔ CanSee H PW (e u) (e v) := fun u v =>
    ⟨canSee_map e hP, fun h => by
      have h' := canSee_map e.symm hPsymm h
      simpa only [RelIso.symm_apply_apply] using h'⟩
  have hCard : ∀ u : V, (visiblePriceable G PV u).card = (visiblePriceable H PW (e u)).card := by
    intro u
    refine Finset.card_nbij (fun v => e v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, mem_visiblePriceable] at hv ⊢
      exact ⟨(hP v).mp hv.1, (hCan u v).mp hv.2⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro w hw
      rw [Finset.mem_coe, mem_visiblePriceable] at hw
      refine ⟨e.symm w, Finset.mem_coe.mpr (mem_visiblePriceable.mpr ⟨?_, ?_⟩),
        e.apply_symm_apply w⟩
      · exact (hP _).mpr (by simpa using hw.1)
      · exact (hCan u (e.symm w)).mpr (by simpa using hw.2)
  apply le_antisymm
  · rw [visibilityNum_le_iff]
    intro u hu
    rw [hCard u]
    exact card_visiblePriceable_le_visibilityNum H PW (fun h => hu ((hP u).mpr h))
  · rw [visibilityNum_le_iff]
    intro w hw
    have hu : e.symm w ∉ PV := fun h => hw (by simpa using (hP (e.symm w)).mp h)
    have hEq := hCard (e.symm w)
    rw [e.apply_symm_apply] at hEq
    rw [← hEq]
    exact card_visiblePriceable_le_visibilityNum G PV hu

/-- Canonical bijection `{v // v ∈ [0, 1, 2, 3]} ≃ Fin 4`. -/
private def equivFin4 : {v : ℕ // v ∈ ([0, 1, 2, 3] : List ℕ)} ≃ Fin 4 where
  toFun := fun ⟨v, hv⟩ => ⟨v, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega⟩
  invFun := fun i => ⟨i.val, by fin_cases i <;> decide⟩
  left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
  right_inv := fun _ => Fin.ext rfl

private def witnessPath4Inst_iso (target : ℕ) :
    (witnessPath4Inst target).graph.induced ≃g pathGraph 4 where
  toEquiv := equivFin4
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    dsimp only [witnessPath4Inst] at ha hb
    change (pathGraph 4).Adj (equivFin4 ⟨a, ha⟩) (equivFin4 ⟨b, hb⟩) ↔
      a ≠ b ∧ ((a, b) ∈ [(0, 1), (1, 2), (2, 3)] ∨ (b, a) ∈ [(0, 1), (1, 2), (2, 3)])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [equivFin4, pathGraph_adj]

private def witnessStar3Inst_iso (target : ℕ) :
    (witnessStar3Inst target).graph.induced ≃g star3Graph where
  toEquiv := equivFin4
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    dsimp only [witnessStar3Inst] at ha hb
    change star3Graph.Adj (equivFin4 ⟨a, ha⟩) (equivFin4 ⟨b, hb⟩) ↔
      a ≠ b ∧ ((a, b) ∈ [(0, 1), (0, 2), (0, 3)] ∨ (b, a) ∈ [(0, 1), (0, 2), (0, 3)])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [equivFin4, star3Graph, star3Adj]

private lemma witnessPath4Inst_mem_toPriceable (target : ℕ)
    (x : {v // v ∈ (witnessPath4Inst target).graph.vertices}) :
    x ∈ (witnessPath4Inst target).toPriceable ↔ witnessPath4Inst_iso target x ∈ witnessPath4P := by
  have hval : (witnessPath4Inst_iso target x).val = x.1 := rfl
  rw [StackelbergVCTreeInstance.mem_toPriceable]
  simp only [witnessPath4P, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hval]
  rcases x with ⟨v, hv⟩
  dsimp only [witnessPath4Inst] at hv ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl <;> decide

private lemma witnessStar3Inst_mem_toPriceable (target : ℕ)
    (x : {v // v ∈ (witnessStar3Inst target).graph.vertices}) :
    x ∈ (witnessStar3Inst target).toPriceable ↔ witnessStar3Inst_iso target x ∈ star3P := by
  have hval : (witnessStar3Inst_iso target x).val = x.1 := rfl
  rw [StackelbergVCTreeInstance.mem_toPriceable]
  simp only [star3P, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hval]
  rcases x with ⟨v, hv⟩
  dsimp only [witnessStar3Inst] at hv ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl <;> decide

private lemma witnessPath4Inst_optRev (target : ℕ) :
    optRev (witnessPath4Inst target).graph.induced (witnessPath4Inst target).toPriceable
      (witnessPath4Inst target).toWeight Commitment.empty = WithBot.some (8 : ℝ≥0∞) := by
  let hiso := witnessPath4Inst_iso target
  rw [← witnessPath4_optRev]
  refine iso_optRev_eq hiso.toEquiv (fun u v => (hiso.map_rel_iff' (a := u) (b := v)).symm)
    (witnessPath4Inst_mem_toPriceable target) (fun ⟨v, hv⟩ => ?_)
    (fun _ => by simp) (fun _ => by simp)
  rw [StackelbergVCTreeInstance.toWeight_apply]
  dsimp only [witnessPath4Inst] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [weightLookup_eq_zero_of_not_mem (by simp [witnessPath4Inst])]
    rfl
  · rw [weightLookup_eq_of_find? (w := 3) (by rfl)]
    rfl
  · rw [weightLookup_eq_zero_of_not_mem (by simp [witnessPath4Inst])]
    rfl
  · rw [weightLookup_eq_of_find? (w := 5) (by rfl)]
    rfl

private lemma witnessStar3Inst_optRev (target : ℕ) :
    optRev (witnessStar3Inst target).graph.induced (witnessStar3Inst target).toPriceable
      (witnessStar3Inst target).toWeight Commitment.empty = WithBot.some (5 : ℝ≥0∞) := by
  let hiso := witnessStar3Inst_iso target
  rw [← star3_optRev]
  refine iso_optRev_eq hiso.toEquiv (fun u v => (hiso.map_rel_iff' (a := u) (b := v)).symm)
    (witnessStar3Inst_mem_toPriceable target) (fun ⟨v, hv⟩ => ?_)
    (fun _ => by simp) (fun _ => by simp)
  rw [StackelbergVCTreeInstance.toWeight_apply]
  dsimp only [witnessStar3Inst] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [weightLookup_eq_of_find? (w := 5) (by rfl)]
    rfl
  · rw [weightLookup_eq_zero_of_not_mem (by simp [witnessStar3Inst])]
    rfl
  · rw [weightLookup_eq_zero_of_not_mem (by simp [witnessStar3Inst])]
    rfl
  · rw [weightLookup_eq_zero_of_not_mem (by simp [witnessStar3Inst])]
    rfl

/-- **YES/NO and strict-separation witnesses for `StackelbergVCTree` and `StackelbergVCLCA`**:
1. `witnessPath4Inst` has visibility `≤ 2` and maximum fixed weight `5`; it is a YES instance of
   `StackelbergVCLCA` at target `8` and a NO instance of `StackelbergVCTree` at target `9`.
2. `witnessStar3Inst` has visibility `3` and maximum fixed weight `5`; it is a YES instance of
   `StackelbergVCTree` at target `5`, strictly outside `StackelbergVCLCA`, and a NO instance at
   target `6`. -/
theorem witness_tree_instances_yes_no :
    treeVisibility (witnessPath4Inst 8) ≤ 2 ∧
    maxFixedWeight (witnessPath4Inst 8) = 5 ∧
    witnessPath4Inst 8 ∈ StackelbergVCLCA ∧
    witnessPath4Inst 9 ∉ StackelbergVCTree ∧
    treeVisibility (witnessStar3Inst 5) = 3 ∧
    maxFixedWeight (witnessStar3Inst 5) = 5 ∧
    witnessStar3Inst 5 ∈ StackelbergVCTree ∧
    witnessStar3Inst 5 ∉ StackelbergVCLCA ∧
    witnessStar3Inst 6 ∉ StackelbergVCTree := by
  have hVisP : treeVisibility (witnessPath4Inst 8) ≤ 2 := by
    rw [treeVisibility_eq,
      iso_visibilityNum_eq (witnessPath4Inst_iso 8) (witnessPath4Inst_mem_toPriceable 8)]
    exact visibilityNum_pathGraph_le_two 4 witnessPath4P
  have hMaxP : maxFixedWeight (witnessPath4Inst 8) = 5 := by
    rw [maxFixedWeight_eq]
    have hfilt : (witnessPath4Inst 8).graph.vertices.filter
        (fun v => !((witnessPath4Inst 8).priceable.contains v)) = [1, 3] := by decide
    rw [hfilt]
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [witnessPath4Inst]
    rw [weightLookup_eq_of_find? (w := 3) (by rfl), weightLookup_eq_of_find? (w := 5) (by rfl)]
    decide
  have hTreeP : ∀ t, (witnessPath4Inst t).graph.induced.IsTree := fun t =>
    (witnessPath4Inst_iso t).isTree_iff.mpr witnessPath4Tree_isRootingOf.isTree
  have hYesP : witnessPath4Inst 8 ∈ StackelbergVCTree := by
    rw [mem_StackelbergVCTree_iff, witnessPath4Inst_optRev]
    exact ⟨hTreeP 8, le_rfl⟩
  have hNoP : witnessPath4Inst 9 ∉ StackelbergVCTree := by
    rw [mem_StackelbergVCTree_iff, witnessPath4Inst_optRev]
    rintro ⟨_, hle⟩
    have h9 : (9 : ℕ) ≤ 8 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)
    omega
  have hVisS : treeVisibility (witnessStar3Inst 5) = 3 := by
    rw [treeVisibility_eq,
      iso_visibilityNum_eq (witnessStar3Inst_iso 5) (witnessStar3Inst_mem_toPriceable 5)]
    exact witness_visibility_three_non_lca.2.2.1
  have hMaxS : maxFixedWeight (witnessStar3Inst 5) = 5 := by
    rw [maxFixedWeight_eq]
    have hfilt : (witnessStar3Inst 5).graph.vertices.filter
        (fun v => !((witnessStar3Inst 5).priceable.contains v)) = [0] := by decide
    rw [hfilt]
    simp only [List.foldl_cons, List.foldl_nil]
    dsimp only [witnessStar3Inst]
    rw [weightLookup_eq_of_find? (w := 5) (by rfl)]
    decide
  have hTreeS : ∀ t, (witnessStar3Inst t).graph.induced.IsTree := fun t =>
    (witnessStar3Inst_iso t).isTree_iff.mpr star3Tree_isRootingOf.isTree
  have hYesS : witnessStar3Inst 5 ∈ StackelbergVCTree := by
    rw [mem_StackelbergVCTree_iff, witnessStar3Inst_optRev]
    exact ⟨hTreeS 5, le_rfl⟩
  have hNotLCAS : witnessStar3Inst 5 ∉ StackelbergVCLCA := by
    rw [mem_StackelbergVCLCA_iff, hVisS]
    omega
  have hNoS : witnessStar3Inst 6 ∉ StackelbergVCTree := by
    rw [mem_StackelbergVCTree_iff, witnessStar3Inst_optRev]
    rintro ⟨_, hle⟩
    have h6 : (6 : ℕ) ≤ 5 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)
    omega
  exact ⟨hVisP, hMaxP, mem_StackelbergVCLCA_iff.mpr ⟨hYesP, hVisP⟩, hNoP,
    hVisS, hMaxS, hYesS, hNotLCAS, hNoS⟩

end BinaryTreeWitnesses

/-! ### 4. Cut-Vertex Split Witness (`pathGraph 5`) -/

section SplitWitness

/-- Two-part split of `pathGraph 5` at vertex `2`: `{0, 1, 2}` and `{2, 3, 4}`. -/
def witnessPath5Parts : Bool → Finset (Fin 5)
  | false => {0, 1, 2}
  | true => {2, 3, 4}

/-- **Joint-hypothesis witness for Section 2.3 (`IsSplitAt` and `optRev_split_at_priceable`)**:
`pathGraph 5` splits at priceable cut vertex `2` into `{0, 1, 2}` and `{2, 3, 4}`, yielding the
exact additive revenue decomposition under `Commitment.singletonYes 2`. -/
theorem witness_split_at_priceable (w : Fin 5 → ℝ≥0) :
    (pathGraph 5).IsBipartite ∧
    IsSplitAt (pathGraph 5) 2 witnessPath5Parts ∧
    optRev (pathGraph 5) ({0, 2, 4} : Finset (Fin 5)) w (Commitment.singletonYes 2) =
      ∑ i : Bool, optRev (inducedSubgraph (pathGraph 5) (witnessPath5Parts i))
        (restrictFinset (witnessPath5Parts i) ({0, 2, 4} : Finset (Fin 5)))
        (fun x => w x.1)
        ((Commitment.singletonYes (2 : Fin 5)).restrictSub (witnessPath5Parts i)) := by
  have hBip : (pathGraph 5).IsBipartite := by
    refine ⟨fun v => if v.val % 2 = 0 then (0 : Fin 2) else 1, ?_⟩
    intro u v huv
    rw [pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hSplit : IsSplitAt (pathGraph 5) 2 witnessPath5Parts :=
    { nonempty := ⟨false⟩
      mem_parts := fun i => by cases i <;> decide
      cover_verts := fun v => by
        fin_cases v <;> first | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩
      inter_eq := fun {i j} hij v hvi hvj => by
        cases i <;> cases j
        · exact absurd rfl hij
        · fin_cases v <;> simp_all [witnessPath5Parts]
        · fin_cases v <;> simp_all [witnessPath5Parts]
        · exact absurd rfl hij
      cover_edges := fun {a b} hab => by
        rw [pathGraph_adj] at hab
        fin_cases a <;> fin_cases b <;>
          first
          | exact ⟨false, by decide, by decide⟩
          | exact ⟨true, by decide, by decide⟩
          | simp_all }
  exact ⟨hBip, hSplit,
    optRev_split_at_priceable hBip hSplit {0, 2, 4} w (Commitment.singletonYes 2)
      (by decide) (Commitment.hasAt_singletonYes 2)⟩

end SplitWitness

/-! ### 5. Even-Cycle Witness (`cycleGraph 4`) -/

section CycleWitness

/-- **Joint-hypothesis witness for Section 4 (`optRev_evenCycle_eq_max_paths`)**: `cycleGraph 4`
is bipartite and reduces to the maximum of two committed `pathGraph 5` instances at priceable
vertex `0`. -/
theorem witness_even_cycle (w : Fin 4 → ℝ≥0) :
    (cycleGraph 4).IsBipartite ∧
    let hn0 : 0 < 2 * 2 := by omega
    let f := cycleUnroll hn0 (0 : Fin 4)
    let P' : Finset (Fin 5) := Finset.univ.filter (fun i => f i ∈ ({0, 2} : Finset (Fin 4)))
    let w' : Fin 5 → ℝ≥0 := fun i => w (f i)
    optRev (cycleGraph 4) ({0, 2} : Finset (Fin 4)) w Commitment.empty =
      max (optRev (pathGraph 5) P' w' (Commitment.commitAll {0, Fin.last 4}))
          (optRev (pathGraph 5) P' w' ⟨∅, {0, Fin.last 4}, by simp⟩) :=
  ⟨isBipartite_cycleGraph_even (m := 2) (by omega),
    optRev_evenCycle_eq_max_paths (m := 2) (by omega) {0, 2} w (by decide)⟩

end CycleWitness

/-! ### 6. Single-Commitment `NP`-Hardness & Figure 8 Witnesses -/

section CommitWitness

/-- **YES/NO and Figure 8 separation witnesses for Theorem `NPCommitment`**:
1. `partitionToStackelberg [1, 1]` is an 11-vertex YES instance of `StackelbergVCSingleCommit`.
2. `partitionToStackelberg [1, 2]` is an 11-vertex NO instance of `StackelbergVCSingleCommit`.
3. On `a = ![4, 4]`, the Figure 8 gadget tree has uncommitted optimal revenue at least `8`,
   strictly larger than its committed revenue `(3/4) * ∑ a = 6`. -/
theorem witness_single_commit_yes_no :
    partitionToStackelberg [1, 1] ∈ StackelbergVCSingleCommit ∧
    partitionToStackelberg [1, 2] ∉ StackelbergVCSingleCommit ∧
    (figure8Graph 2).IsTree ∧
    WithBot.some ((8 : ℝ≥0) : ℝ≥0∞) ≤
      optRev (figure8Graph 2) (figure8P 2) (figure8W (![4, 4] : Fin 2 → ℝ≥0) 4)
        Commitment.empty := by
  have hYes : partitionToStackelberg [1, 1] ∈ StackelbergVCSingleCommit := by
    rw [partitionToStackelberg_mem_iff]
    exact ⟨([1] : Multiset ℕ), ([1] : Multiset ℕ), rfl, rfl⟩
  have hNo : partitionToStackelberg [1, 2] ∉ StackelbergVCSingleCommit := by
    rw [partitionToStackelberg_mem_iff]
    rintro ⟨A, B, hAB, hsum⟩
    have hTot : (A + B).sum = 3 := by rw [hAB]; rfl
    rw [Multiset.sum_add, hsum] at hTot
    omega
  have hSum : (∑ i : Fin 2, (![4, 4] : Fin 2 → ℝ≥0) i) = 8 := by
    simp [Fin.sum_univ_two]; norm_num
  have hUncomm := figure8_uncommitted_strictly_better (![4, 4] : Fin 2 → ℝ≥0)
  dsimp only at hUncomm
  rw [hSum] at hUncomm
  have hHalf : (8 : ℝ≥0) / 2 = 4 := by norm_num
  rw [hHalf] at hUncomm
  exact ⟨hYes, hNo, figure8Graph_isTree 2, hUncomm.1⟩

end CommitWitness

end Papers.arxiv_2607_16078
