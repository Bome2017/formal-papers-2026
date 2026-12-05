module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Václav Blažej, Jadwiga
   Czyżewska, Michał Pilipczuk, Evangelos Protopapas, "A coarse block-cut tree theorem",
   arXiv:2607.07111v1, https://arxiv.org/abs/2607.07111. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07111.CoarseNodeIndexing

/-!
# Linear-Time Coarse Graph and Block-Bag Builder

This module implements and verifies the unified `O(k)` materialized `Vector` builder for the
coarse block-cut tree and block bags in Phase 4 of the algorithm from Section 3 of *A coarse
block-cut tree theorem* (`arXiv:2607.07111v1`), under standard Lean axioms:

- `CoarseGraphPrep`, `buildCoarseGraphPrep`, `assembleCoarseGraphData`, and
  `buildCoarseGraphAndBlockBags`: construct coarse node descriptors, index maps, adjacency lists,
  and block bags in one pass (`coarseGraphData_eq`) in at most `75 * k` instrumented steps
  (`buildCoarseGraphAndBlockBags_steps_le`).

## Source correspondence

Corresponds to `notes.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 1. Materialized Stage-1/Stage-2 Builder and `O(k)` Complexity Bound -/

section CoarseGraphBuilder

/-- Stage-1 intermediate tables of `buildCoarseGraphAndBlockBags` before building final coarse
node adjacency lists and block bags. -/
structure CoarseGraphPrep (k : ℕ) where
  /-- Connected-component representative vector for non-compact blocks. -/
  compVec : Vector (Option (Fin k)) k
  /-- Filtered compact block indices and instrumented step count. -/
  cRes : List (Fin k) × ℕ
  /-- Filtered wide-component representative indices and instrumented step count. -/
  wRes : List (Fin k) × ℕ
  /-- Filtered compact–compact tree edge pairs and instrumented step count. -/
  eRes : List (Fin k × Fin k) × ℕ
  /-- Ordered list of coarse node descriptors. -/
  nodes : List (CoarseNodeDesc k)
  /-- Instrumented step count through construction of `nodes`. -/
  nodesSteps : ℕ
  /-- Materialized `Vector` of coarse node descriptors and step count. -/
  nVecRes : Vector (CoarseNodeDesc k) nodes.length × ℕ
  /-- Compact-block inverse index map and step count. -/
  cMapRes : Vector (Option ℕ) k × ℕ
  /-- Wide-component inverse index map and step count. -/
  wMapRes : Vector (Option ℕ) k × ℕ
  /-- Bucket grouping of non-compact blocks per wide-component representative and step count. -/
  compMembersRes : Vector (List (Fin k)) k × ℕ
  /-- Incident compact–compact edge node indices per compact block and step count. -/
  cEdgeAdjRes : Vector (List ℕ) k × ℕ
  /-- Incident wide-component node indices per compact block and step count. -/
  cWideAdjRes : Vector (List ℕ) k × ℕ
  /-- Incident compact neighbors per wide component and step count. -/
  wNbrsRes : Vector (List (Fin k)) k × ℕ
  /-- Incident compact node indices per wide component and step count. -/
  wAdjRes : Vector (List ℕ) k × ℕ

/-- Builds the Stage-1 materialized tables of `buildCoarseGraphAndBlockBags`. -/
def buildCoarseGraphPrep {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) : CoarseGraphPrep k :=
  let wideRes := computeWideComps treeAdj isCompact 0
  let compVec := wideRes.1
  let cRes := filterSteps (fun b : Fin k ↦ isCompact b) (List.finRange k) wideRes.2
  let wRes := filterSteps (fun c : Fin k ↦ decide (compVec[c.1] = some c)) (List.finRange k) cRes.2
  let eRes := edgePairNodesListSteps treeAdj isCompact wRes.2
  let cMapD := mapSteps CoarseNodeDesc.compact cRes.1 eRes.2
  let wMapD := mapSteps CoarseNodeDesc.wideComp wRes.1 cMapD.2
  let eMapD := mapSteps (fun p : Fin k × Fin k ↦ CoarseNodeDesc.edge p.1 p.2) eRes.1 wMapD.2
  let app1 := appendSteps cMapD.1 wMapD.1 eMapD.2
  let app2 := appendSteps app1.1 eMapD.1 app1.2
  let nList := app2.1
  let nVecRes := listToVectorSteps nList app2.2
  let cMapRes := indexMapVec cRes.1 0 nVecRes.2
  let wMapRes := indexMapVec wRes.1 cRes.1.length cMapRes.2
  let compMembersRes := groupByKeyVec (fun w : Fin k ↦ compVec[w.1]) (List.finRange k) wMapRes.2
  let cEdgeAdjRes := addEdgeAdjVec eRes.1 (cRes.1.length + wRes.1.length) compMembersRes.2
  let cWideAdjRes := tabulateVec (fun b : Fin k ↦
    filterMapSteps (fun w : Fin k ↦
      if !isCompact w then (compVec[w.1]).bind (fun c ↦ wMapRes.1[c.1]) else none)
      (treeAdj.adj b) 0) cEdgeAdjRes.2
  let wNbrsRes := tabulateVec (fun c : Fin k ↦
    flatMapSteps (fun w : Fin k ↦ (treeAdj.adj w).filter isCompact) compMembersRes.1[c.1] 0)
    cWideAdjRes.2
  let wAdjRes := tabulateVec (fun c : Fin k ↦
    filterMapSteps (fun b : Fin k ↦ cMapRes.1[b.1]) wNbrsRes.1[c.1] 0) wNbrsRes.2
  { compVec, cRes, wRes, eRes, nodes := nList, nodesSteps := app2.2, nVecRes, cMapRes, wMapRes,
    compMembersRes, cEdgeAdjRes, cWideAdjRes, wNbrsRes, wAdjRes }

/-- Stage-2 assembly of `CoarseGraphData k` from precomputed `CoarseGraphPrep k` tables. -/
def assembleCoarseGraphData {k : ℕ} (p : CoarseGraphPrep k) : CoarseGraphData k :=
  let cTreeRes := tabulateVec (fun x : Fin p.nodes.length ↦
    match p.nVecRes.1[x.1] with
    | .compact b =>
      let app := appendSteps p.cEdgeAdjRes.1[b.1] p.cWideAdjRes.1[b.1] 0
      toFinListSteps p.nodes.length app.1 app.2
    | .wideComp c => toFinListSteps p.nodes.length p.wAdjRes.1[c.1] 0
    | .edge b₁ b₂ =>
      let l₁ := match p.cMapRes.1[b₁.1] with | some i => [i] | none => []
      let l₂ := match p.cMapRes.1[b₂.1] with | some i => [i] | none => []
      toFinListSteps p.nodes.length (l₁ ++ l₂) 0) p.wAdjRes.2
  let bBagsRes := tabulateVec (fun x : Fin p.nodes.length ↦
    match p.nVecRes.1[x.1] with
    | .compact b => ([b], 0)
    | .wideComp c =>
      let app := appendSteps p.compMembersRes.1[c.1] p.wNbrsRes.1[c.1] 0
      (app.1, app.2)
    | .edge b₁ b₂ => ([b₁, b₂], 0)) cTreeRes.2
  { nodes := p.nodes
    treeAdj := ⟨fun x ↦ cTreeRes.1[x.1]⟩
    blockBags := bBagsRes.1
    steps := bBagsRes.2 }

/-- Unified `O(k)` instrumented builder computing `computeWideComps`, node descriptors
(`nVec : Vector`), index maps (`cMapVec`, `wMapVec`), shared `compMembersVec` buckets,
adjacency lists (`cTreeVec`), and block bags (`bBagsVec`) without duplicate work or `List` random
indexing. -/
def buildCoarseGraphAndBlockBags {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool) :
    CoarseGraphData k :=
  assembleCoarseGraphData (buildCoarseGraphPrep treeAdj isCompact)


private lemma buildCoarseGraphPrep_eq {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) :
    let p := buildCoarseGraphPrep treeAdj isCompact
    let comp : Fin k → Option (Fin k) := fun w ↦ p.compVec[w.1]
    p.compVec = (computeWideComps treeAdj isCompact 0).1 ∧
    p.cRes.1 = compactNodesList isCompact ∧
    p.wRes.1 = wideRepNodesList comp ∧
    p.eRes.1 = edgePairNodesList treeAdj isCompact ∧
    p.nodes = coarseNodeList treeAdj isCompact comp ∧
    (∀ i : Fin p.nodes.length, p.nVecRes.1[i.1] = p.nodes[i.1]) ∧
    (∀ b : Fin k, p.cMapRes.1[b.1] = indexMapAux (compactNodesList isCompact) 0
      (fun _ ↦ none) b) ∧
    (∀ c : Fin k, p.wMapRes.1[c.1] = indexMapAux (wideRepNodesList comp)
      (compactNodesList isCompact).length (fun _ ↦ none) c) ∧
    (∀ c : Fin k, p.compMembersRes.1[c.1] = groupByKeyAux comp (List.finRange k)
      (fun _ ↦ []) c) ∧
    (∀ b : Fin k, p.cEdgeAdjRes.1[b.1] = addEdgeAdjAux
      (edgePairNodesList treeAdj isCompact)
      ((compactNodesList isCompact).length + (wideRepNodesList comp).length) (fun _ ↦ []) b) ∧
    (∀ b : Fin k, p.cWideAdjRes.1[b.1] = (treeAdj.adj b).filterMap (fun w ↦
      if !isCompact w then (comp w).bind (indexMapAux (wideRepNodesList comp)
        (compactNodesList isCompact).length (fun _ ↦ none)) else none)) ∧
    (∀ c : Fin k, p.wNbrsRes.1[c.1] = (groupByKeyAux comp (List.finRange k)
      (fun _ ↦ []) c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact) ∧
    (∀ c : Fin k, p.wAdjRes.1[c.1] = ((groupByKeyAux comp (List.finRange k)
      (fun _ ↦ []) c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact).filterMap
      (indexMapAux (compactNodesList isCompact) 0 (fun _ ↦ none))) := by
  intro p comp
  have hcompVec : p.compVec = (computeWideComps treeAdj isCompact 0).1 := rfl
  have hc : p.cRes.1 = compactNodesList isCompact := (filterSteps_spec _ _ _).1
  have hw : p.wRes.1 = wideRepNodesList comp := (filterSteps_spec _ _ _).1
  have he : p.eRes.1 = edgePairNodesList treeAdj isCompact :=
    (edgePairNodesListSteps_spec treeAdj isCompact _).1
  have hn : p.nodes = coarseNodeList treeAdj isCompact comp := by
    dsimp only [p, buildCoarseGraphPrep]
    rw [(appendSteps_spec _ _ _).1, (appendSteps_spec _ _ _).1, (mapSteps_spec _ _ _).1,
      (mapSteps_spec _ _ _).1, (mapSteps_spec _ _ _).1, (filterSteps_spec _ _ _).1,
      (filterSteps_spec _ _ _).1, (edgePairNodesListSteps_spec _ _ _).1, coarseNodeList_def]
    rfl
  have hnVec : ∀ i : Fin p.nodes.length, p.nVecRes.1[i.1] = p.nodes[i.1] := fun i ↦
    (listToVectorSteps_spec p.nodes p.nodesSteps).1 i
  have hcMap : ∀ b : Fin k, p.cMapRes.1[b.1] = indexMapAux (compactNodesList isCompact) 0
      (fun _ ↦ none) b := fun b ↦ by
    dsimp only [p, buildCoarseGraphPrep]
    rw [(indexMapVec_spec _ _ _).1 b, (filterSteps_spec _ _ _).1]; rfl
  have hwMap : ∀ c : Fin k, p.wMapRes.1[c.1] = indexMapAux (wideRepNodesList comp)
      (compactNodesList isCompact).length (fun _ ↦ none) c := fun c ↦ by
    dsimp only [p, buildCoarseGraphPrep]
    rw [(indexMapVec_spec _ _ _).1 c, (filterSteps_spec _ _ _).1, (filterSteps_spec _ _ _).1]
    rfl
  have hcm : ∀ c : Fin k, p.compMembersRes.1[c.1] = groupByKeyAux comp (List.finRange k)
      (fun _ ↦ []) c := fun c ↦ (groupByKeyVec_spec _ _ _).1 c
  have hcEdge : ∀ b : Fin k, p.cEdgeAdjRes.1[b.1] = addEdgeAdjAux
      (edgePairNodesList treeAdj isCompact)
      ((compactNodesList isCompact).length + (wideRepNodesList comp).length) (fun _ ↦ []) b :=
    fun b ↦ by
      dsimp only [p, buildCoarseGraphPrep]
      rw [(addEdgeAdjVec_spec _ _ _).1 b, (edgePairNodesListSteps_spec _ _ _).1,
        (filterSteps_spec _ _ _).1, (filterSteps_spec _ _ _).1]
      rfl
  have hcWide : ∀ b : Fin k, p.cWideAdjRes.1[b.1] = (treeAdj.adj b).filterMap (fun w ↦
      if !isCompact w then (comp w).bind (indexMapAux (wideRepNodesList comp)
        (compactNodesList isCompact).length (fun _ ↦ none)) else none) := fun b ↦ by
    dsimp only [p, buildCoarseGraphPrep]; rw [tabulateVec_get, (filterMapSteps_spec _ _ 0).1]
    congr 1; funext w; change (if (!isCompact w) = true then p.compVec[w.1].bind
      (fun c ↦ p.wMapRes.1[c.1]) else none) = _
    cases !isCompact w <;> simp [comp, hwMap]
  have hwNbrs : ∀ c : Fin k, p.wNbrsRes.1[c.1] = (groupByKeyAux comp (List.finRange k)
      (fun _ ↦ []) c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact := fun c ↦ by
    dsimp only [p, buildCoarseGraphPrep]
    change (tabulateVec _ _).1[c.1] = _
    rw [tabulateVec_get, (flatMapSteps_spec _ _ 0).1]
    change List.flatMap _ p.compMembersRes.1[c.1] = _
    rw [hcm c]
  have hwAdj : ∀ c : Fin k, p.wAdjRes.1[c.1] = ((groupByKeyAux comp (List.finRange k)
      (fun _ ↦ []) c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact).filterMap
      (indexMapAux (compactNodesList isCompact) 0 (fun _ ↦ none)) := fun c ↦ by
    dsimp only [p, buildCoarseGraphPrep]
    change (tabulateVec _ _).1[c.1] = _
    rw [tabulateVec_get, (filterMapSteps_spec _ _ 0).1]
    change List.filterMap (fun b ↦ p.cMapRes.1[b.1]) p.wNbrsRes.1[c.1] = _
    rw [hwNbrs c]
    congr 1; funext b; exact hcMap b
  exact ⟨hcompVec, hc, hw, he, hn, hnVec, hcMap, hwMap, hcm, hcEdge, hcWide, hwNbrs, hwAdj⟩

private lemma toFinList_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (js : List ℕ) :
    toFinList m₁ js = (toFinList m₂ js).map (Fin.cast h.symm) := by
  subst h; simp

/-- Equational specification relating `buildCoarseGraphAndBlockBags` to `coarseNodeList`,
`coarseTreeAdjList`, and `coarseBlockBags`. -/
lemma coarseGraphData_eq {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool) :
    let g := buildCoarseGraphAndBlockBags treeAdj isCompact
    let comp : Fin k → Option (Fin k) := fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1]
    ∃ hn : g.nodes = coarseNodeList treeAdj isCompact comp,
      (∀ x : Fin g.nodes.length, g.treeAdj.adj x =
        ((coarseTreeAdjList treeAdj isCompact comp).adj
          (x.cast (congrArg List.length hn))).map (Fin.cast (congrArg List.length hn).symm)) ∧
      (∀ x : Fin g.nodes.length, g.blockBags[x.1] =
        coarseBlockBags treeAdj isCompact comp (x.cast (congrArg List.length hn))) := by
  dsimp only [buildCoarseGraphAndBlockBags, assembleCoarseGraphData]
  set p := buildCoarseGraphPrep treeAdj isCompact
  obtain ⟨hcompVec, _, _, _, hn, hnVec, hcMap, _, hcm, hcEdge, hcWide, hwNbrs, hwAdj⟩ :=
    buildCoarseGraphPrep_eq treeAdj isCompact
  have hcomp_def : (fun w : Fin k ↦ p.compVec[w.1]) =
      fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1] := funext fun w ↦ by rw [hcompVec]
  rw [← hcomp_def]
  refine ⟨hn, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hget_x : p.nVecRes.1[x.1] =
        (coarseNodeList treeAdj isCompact (fun w ↦ p.compVec[w.1]))[
          x.cast (congrArg List.length hn)] := by
      rw [hnVec x]; change p.nodes[x.1] = _; exact List.getElem_of_eq hn x.isLt
    change (tabulateVec _ _).1[x.1] = _
    rw [tabulateVec_get, coarseTreeAdjList_adj_def]; dsimp only
    rw [hget_x]
    cases (coarseNodeList treeAdj isCompact (fun w ↦ p.compVec[w.1]))[
        x.cast (congrArg List.length hn)] with
    | compact b =>
      rw [(toFinListSteps_spec _ _ _).1, (appendSteps_spec _ _ 0).1, hcEdge b, hcWide b]
      exact toFinList_cast (congrArg List.length hn) _
    | wideComp c =>
      rw [(toFinListSteps_spec _ _ 0).1, hwAdj c]
      exact toFinList_cast (congrArg List.length hn) _
    | edge b₁ b₂ =>
      rw [(toFinListSteps_spec _ _ 0).1, hcMap b₁, hcMap b₂]
      exact toFinList_cast (congrArg List.length hn) _
  · have hget_x : p.nVecRes.1[x.1] =
        (coarseNodeList treeAdj isCompact (fun w ↦ p.compVec[w.1]))[
          x.cast (congrArg List.length hn)] := by
      rw [hnVec x]; change p.nodes[x.1] = _; exact List.getElem_of_eq hn x.isLt
    change (tabulateVec _ _).1[x.1] = _
    rw [tabulateVec_get, coarseBlockBags_def]; dsimp only
    rw [hget_x]
    cases (coarseNodeList treeAdj isCompact (fun w ↦ p.compVec[w.1]))[
        x.cast (congrArg List.length hn)] with
    | compact b => rfl
    | wideComp c => rw [(appendSteps_spec _ _ 0).1, hcm c, hwNbrs c]
    | edge b₁ b₂ => rfl

private lemma buildCoarseNodes_steps {k : ℕ} (cL wL : List (Fin k)) (eL : List (Fin k × Fin k))
    (s : ℕ) :
    let cMapD := mapSteps CoarseNodeDesc.compact cL s
    let wMapD := mapSteps CoarseNodeDesc.wideComp wL cMapD.2
    let eMapD := mapSteps (fun p : Fin k × Fin k ↦ CoarseNodeDesc.edge p.1 p.2) eL wMapD.2
    let app1 := appendSteps cMapD.1 wMapD.1 eMapD.2
    (appendSteps app1.1 eMapD.1 app1.2).2 =
      s + 3 * cL.length + 2 * wL.length + eL.length := by
  dsimp only
  rw [(appendSteps_spec _ _ _).2, (appendSteps_spec _ _ _).2,
    (appendSteps_spec _ _ _).1, (mapSteps_spec _ _ _).2,
    (mapSteps_spec _ _ _).2, (mapSteps_spec _ _ _).2,
    (mapSteps_spec _ _ _).1, (mapSteps_spec _ _ _).1]
  simp only [List.length_append, List.length_map]
  omega

private lemma tabulateVec_filterMapSteps_steps {k : ℕ} {α β : Type*}
    (f : Fin k → α → Option β) (xs : Fin k → List α) (s : ℕ) :
    (tabulateVec (fun i : Fin k ↦ filterMapSteps (f i) (xs i) 0) s).2 =
      s + k + ∑ i : Fin k, (xs i).length := by
  rw [tabulateVec_steps]
  have hpt : ∀ i : Fin k, 1 + (filterMapSteps (f i) (xs i) 0).2 = 1 + (xs i).length :=
    fun i ↦ by rw [(filterMapSteps_spec _ _ 0).2, zero_add]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]; omega

private lemma tabulateVec_flatMapSteps_steps {k : ℕ} {α β : Type*}
    (f : Fin k → α → List β) (xs : Fin k → List α) (s : ℕ) :
    let res := tabulateVec (fun i : Fin k ↦ flatMapSteps (f i) (xs i) 0) s
    res.2 = s + k + ∑ i : Fin k, (xs i).length + ∑ i : Fin k, (res.1[i.1]).length := by
  dsimp only; rw [tabulateVec_steps]
  have hpt : ∀ i : Fin k, 1 + (flatMapSteps (f i) (xs i) 0).2 = 1 + (xs i).length +
      ((tabulateVec (fun j : Fin k ↦ flatMapSteps (f j) (xs j) 0) s).1[i.1]).length :=
    fun i ↦ by
      rw [(flatMapSteps_spec _ _ 0).2, zero_add, tabulateVec_get, (flatMapSteps_spec _ _ 0).1]
      omega
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]; omega

private lemma buildCoarseGraphPrep_step_eqs {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) :
    let p := buildCoarseGraphPrep treeAdj isCompact
    p.cRes.2 = (computeWideComps treeAdj isCompact 0).2 + k ∧
    p.wRes.2 = p.cRes.2 + k ∧
    p.eRes.2 ≤ p.wRes.2 + k + ∑ b : Fin k, (treeAdj.adj b).length ∧
    p.nodesSteps = p.eRes.2 + 3 * p.cRes.1.length + 2 * p.wRes.1.length + p.eRes.1.length ∧
    p.nVecRes.2 = p.nodesSteps + p.nodes.length ∧
    p.cMapRes.2 = p.nVecRes.2 + k + p.cRes.1.length ∧
    p.wMapRes.2 = p.cMapRes.2 + k + p.wRes.1.length ∧
    p.compMembersRes.2 = p.wMapRes.2 + 2 * k ∧
    p.cEdgeAdjRes.2 = p.compMembersRes.2 + k + p.eRes.1.length ∧
    p.cWideAdjRes.2 = p.cEdgeAdjRes.2 + k + ∑ b : Fin k, (treeAdj.adj b).length ∧
    p.wNbrsRes.2 = p.cWideAdjRes.2 + k + ∑ c : Fin k, (p.compMembersRes.1[c.1]).length +
      ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length ∧
    p.wAdjRes.2 = p.wNbrsRes.2 + k + ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length := by
  dsimp only [buildCoarseGraphPrep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(filterSteps_spec _ _ _).2, List.length_finRange]
  · rw [(filterSteps_spec _ _ _).2, List.length_finRange]
  · exact (edgePairNodesListSteps_spec treeAdj isCompact _).2
  · exact buildCoarseNodes_steps _ _ _ _
  · exact (listToVectorSteps_spec _ _).2
  · exact (indexMapVec_spec _ _ _).2
  · exact (indexMapVec_spec _ _ _).2
  · rw [(groupByKeyVec_spec _ _ _).2, List.length_finRange]; omega
  · exact (addEdgeAdjVec_spec _ _ _).2
  · exact tabulateVec_filterMapSteps_steps _ _ _
  · exact tabulateVec_flatMapSteps_steps (fun _ w ↦ (treeAdj.adj w).filter isCompact) _ _
  · exact tabulateVec_filterMapSteps_steps _ _ _

private lemma addEdgeAdjAux_sum_length {k : ℕ} :
    ∀ (es : List (Fin k × Fin k)) (pos : ℕ) (adj : Fin k → List ℕ),
      ∑ b : Fin k, (addEdgeAdjAux es pos adj b).length =
        (∑ b : Fin k, (adj b).length) + 2 * es.length
  | [], _, adj => by simp [addEdgeAdjAux]
  | (b₁, b₂) :: tl, pos, adj => by
    dsimp only [addEdgeAdjAux]
    rw [addEdgeAdjAux_sum_length tl (pos + 1)]
    have h1 : ∀ (adj0 : Fin k → List ℕ) (b₀ : Fin k),
        ∑ b : Fin k, ((Function.update adj0 b₀ (pos :: adj0 b₀)) b).length =
          (∑ b : Fin k, (adj0 b).length) + 1 := fun adj0 b₀ ↦ by
      have hpt : ∀ b : Fin k, (Function.update adj0 b₀ (pos :: adj0 b₀) b).length =
          (adj0 b).length + (if b = b₀ then 1 else 0) := fun b ↦ by
        by_cases hb : b = b₀ <;> [subst hb; skip] <;> simp [*]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [h1 _ b₂, h1 _ b₁]; simp only [List.length_cons]; omega

private lemma buildCoarseGraphPrep_steps_le {k : ℕ} {treeAdj : AdjListGraph k}
    {T : SimpleGraph (Fin k)} (hT_rep : treeAdj.Represents T) (hT : T.IsTree)
    (isCompact : Fin k → Bool) :
    let p := buildCoarseGraphPrep treeAdj isCompact
    p.nodes.length ≤ 3 * k ∧
    p.cRes.1.Nodup ∧ p.wRes.1.Nodup ∧ p.eRes.1.length ≤ 2 * k ∧
    ∑ b : Fin k, (p.cEdgeAdjRes.1[b.1]).length = 2 * p.eRes.1.length ∧
    ∑ b : Fin k, (p.cWideAdjRes.1[b.1]).length ≤ 2 * k ∧
    ∑ c : Fin k, (p.wAdjRes.1[c.1]).length ≤ 2 * k ∧
    ∑ c : Fin k, (p.compMembersRes.1[c.1]).length ≤ k ∧
    p.wAdjRes.2 ≤ 42 * k := by
  obtain ⟨_, hc_eq, hw_eq, he_eq, hn_eq, _, _, _, hcm, hcEdge, hcWide, hwNbrs, hwAdj⟩ :=
    buildCoarseGraphPrep_eq treeAdj isCompact
  obtain ⟨hs_c, hs_w, hs_e, hs_nodes, hs_nVec, hs_cMap, hs_wMap, hs_cm, hs_cEdge, hs_cWide,
    hs_wNbrs, hs_wAdj⟩ := buildCoarseGraphPrep_step_eqs treeAdj isCompact
  set p := buildCoarseGraphPrep treeAdj isCompact
  set comp : Fin k → Option (Fin k) := fun w ↦ p.compVec[w.1]
  have hspec := computeWideComps_spec hT_rep isCompact 0
  have hadj_sum : ∑ b : Fin k, (treeAdj.adj b).length = 2 * (k - 1) :=
    hT_rep.sum_adj_length_of_isTree hT
  have hadj_le : ∑ b : Fin k, (treeAdj.adj b).length ≤ 2 * k := by omega
  have hwide_le : (computeWideComps treeAdj isCompact 0).2 ≤ 5 * k :=
    by have := computeWideComps_steps_le_of_isTree hT_rep hT isCompact 0; omega
  have hcw_le : p.cRes.1.length + p.wRes.1.length ≤ k := by
    rw [hc_eq, hw_eq]
    have hc_nd : (compactNodesList isCompact).Nodup := (List.nodup_finRange k).filter _
    have hw_nd : (wideRepNodesList comp).Nodup := (List.nodup_finRange k).filter _
    have hdisj : Disjoint (compactNodesList isCompact).toFinset (wideRepNodesList comp).toFinset :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [List.mem_toFinset, mem_compactNodesList_iff, mem_wideRepNodesList_iff] at hz1 hz2
        have := (hspec.1 z).mp (Option.isSome_iff_exists.mpr ⟨z, hz2⟩)
        rw [hz1] at this; simp at this
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [List.toFinset_card_of_nodup hc_nd, List.toFinset_card_of_nodup hw_nd] at hcard
    have huniv : ((compactNodesList isCompact).toFinset ∪ (wideRepNodesList comp).toFinset).card ≤
        k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    omega
  have he_len : p.eRes.1.length ≤ 2 * k := by
    rw [he_eq]; exact (edgePairNodesList_length_le treeAdj isCompact).trans hadj_le
  have hn_len : p.nodes.length ≤ 3 * k := by
    have hnodes_len : p.nodes.length =
        p.cRes.1.length + p.wRes.1.length + p.eRes.1.length := by
      rw [hn_eq, coarseNodeList_def, hc_eq, hw_eq, he_eq]
      simp only [List.length_append, List.length_map]
    omega
  have hm1 := groupByKeyAux_sum_map comp (fun _ ↦ 1) (List.finRange k) (fun _ ↦ [])
  have hm2 := groupByKeyAux_sum_map comp (fun w ↦ (treeAdj.adj w).length)
    (List.finRange k) (fun _ ↦ [])
  simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_one,
    List.map_nil, List.sum_nil, Finset.sum_const_zero, zero_add] at hm1 hm2
  have hcm_len_sum : ∑ c : Fin k, (p.compMembersRes.1[c.1]).length ≤ k := by
    have hpt : ∀ c : Fin k, (p.compMembersRes.1[c.1]).length =
        (groupByKeyAux comp (List.finRange k) (fun _ ↦ []) c).length := fun c ↦ by rw [hcm c]
    simp_rw [hpt]; exact hm1
  have hwnbr_sum : ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length ≤
      ∑ w : Fin k, (treeAdj.adj w).length := by
    calc ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length
        ≤ ∑ c : Fin k, ((groupByKeyAux comp (List.finRange k) (fun _ ↦ []) c).map
            fun w ↦ (treeAdj.adj w).length).sum := Finset.sum_le_sum fun c _ ↦ by
          rw [hwNbrs c, List.length_flatMap]
          exact List.sum_le_sum fun _ _ ↦ List.length_filter_le _ _
      _ ≤ ((List.finRange k).map fun w ↦ (treeAdj.adj w).length).sum := hm2
      _ = ∑ w : Fin k, (treeAdj.adj w).length :=
          (Fin.sum_univ_def (fun w : Fin k ↦ (treeAdj.adj w).length)).symm
  have hwnbr_le : ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length ≤ 2 * k := hwnbr_sum.trans hadj_le
  have hcEdge_sum : ∑ b : Fin k, (p.cEdgeAdjRes.1[b.1]).length = 2 * p.eRes.1.length := by
    have hpt : ∀ b : Fin k, (p.cEdgeAdjRes.1[b.1]).length =
        (addEdgeAdjAux (edgePairNodesList treeAdj isCompact)
          ((compactNodesList isCompact).length + (wideRepNodesList comp).length)
          (fun _ ↦ []) b).length := fun b ↦ congrArg List.length (hcEdge b)
    simp_rw [hpt, addEdgeAdjAux_sum_length, he_eq]
    simp
  have hcWide_sum : ∑ b : Fin k, (p.cWideAdjRes.1[b.1]).length ≤ 2 * k := by
    calc ∑ b : Fin k, (p.cWideAdjRes.1[b.1]).length
        ≤ ∑ b : Fin k, (treeAdj.adj b).length := Finset.sum_le_sum fun b _ ↦ by
          rw [hcWide b]; exact List.length_filterMap_le _ _
      _ ≤ 2 * k := hadj_le
  have hwAdj_sum : ∑ c : Fin k, (p.wAdjRes.1[c.1]).length ≤ 2 * k := by
    calc ∑ c : Fin k, (p.wAdjRes.1[c.1]).length
        ≤ ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length := Finset.sum_le_sum fun c _ ↦ by
          rw [hwAdj c, ← hwNbrs c]; exact List.length_filterMap_le _ _
      _ ≤ ∑ w : Fin k, (treeAdj.adj w).length := hwnbr_sum
      _ ≤ 2 * k := hadj_le
  have hwAdj_steps : p.wAdjRes.2 ≤ 42 * k := by
    have h_w : p.wRes.2 ≤ 7 * k := by
      calc p.wRes.2 = (computeWideComps treeAdj isCompact 0).2 + k + k := by rw [hs_w, hs_c]
        _ ≤ 5 * k + k + k := Nat.add_le_add_right (Nat.add_le_add_right hwide_le k) k
        _ = 7 * k := by ring
    have h_e : p.eRes.2 ≤ 10 * k :=
      hs_e.trans ((Nat.add_le_add (Nat.add_le_add_right h_w k) hadj_le).trans_eq (by ring))
    have h_nb : 3 * p.cRes.1.length + 2 * p.wRes.1.length + p.eRes.1.length ≤ 5 * k := by
      have h23 : 2 * p.wRes.1.length ≤ 3 * p.wRes.1.length := Nat.mul_le_mul_right _ (by decide)
      have h3cw : 3 * p.cRes.1.length + 2 * p.wRes.1.length ≤ 3 * k := by
        calc 3 * p.cRes.1.length + 2 * p.wRes.1.length
            ≤ 3 * (p.cRes.1.length + p.wRes.1.length) :=
              (Nat.add_le_add_left h23 _).trans_eq (by ring)
          _ ≤ 3 * k := Nat.mul_le_mul_left 3 hcw_le
      exact (Nat.add_le_add h3cw he_len).trans_eq (by ring)
    have h_nVec : p.nVecRes.2 ≤ 18 * k := by
      calc p.nVecRes.2
          = p.eRes.2 + (3 * p.cRes.1.length + 2 * p.wRes.1.length + p.eRes.1.length) +
              p.nodes.length := by rw [hs_nVec, hs_nodes]; ring
        _ ≤ 10 * k + 5 * k + 3 * k := Nat.add_le_add (Nat.add_le_add h_e h_nb) hn_len
        _ = 18 * k := by ring
    have h_wMap : p.wMapRes.2 ≤ 21 * k := by
      calc p.wMapRes.2
          = p.nVecRes.2 + 2 * k + (p.cRes.1.length + p.wRes.1.length) := by
            rw [hs_wMap, hs_cMap]; ring
        _ ≤ 18 * k + 2 * k + k := Nat.add_le_add (Nat.add_le_add_right h_nVec _) hcw_le
        _ = 21 * k := by ring
    have h_cWide : p.cWideAdjRes.2 ≤ 29 * k := by
      calc p.cWideAdjRes.2
          = p.wMapRes.2 + 4 * k + p.eRes.1.length + ∑ b : Fin k, (treeAdj.adj b).length := by
            rw [hs_cWide, hs_cEdge, hs_cm]; ring
        _ ≤ 21 * k + 4 * k + 2 * k + 2 * k :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right h_wMap _) he_len) hadj_le
        _ = 29 * k := by ring
    calc p.wAdjRes.2
        = p.cWideAdjRes.2 + 2 * k + ∑ c : Fin k, (p.compMembersRes.1[c.1]).length +
            2 * ∑ c : Fin k, (p.wNbrsRes.1[c.1]).length := by rw [hs_wAdj, hs_wNbrs]; ring
      _ ≤ 29 * k + 2 * k + k + 2 * (2 * k) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right h_cWide _) hcm_len_sum)
            (Nat.mul_le_mul_left 2 hwnbr_le)
      _ = 36 * k := by ring
      _ ≤ 42 * k := Nat.mul_le_mul_right k (by decide)
  exact ⟨hn_len, hc_eq ▸ (List.nodup_finRange k).filter _,
    hw_eq ▸ (List.nodup_finRange k).filter _, he_len, hcEdge_sum, hcWide_sum, hwAdj_sum,
    hcm_len_sum, hwAdj_steps⟩

/-- Exact instrumented linear `O(k)` step bound for `buildCoarseGraphAndBlockBags` when
`treeAdj` represents a tree on `Fin k`. -/
lemma buildCoarseGraphAndBlockBags_steps_le {k : ℕ} {treeAdj : AdjListGraph k}
    {T : SimpleGraph (Fin k)} (hT_rep : treeAdj.Represents T) (hT : T.IsTree)
    (isCompact : Fin k → Bool) :
    (buildCoarseGraphAndBlockBags treeAdj isCompact).steps ≤ 75 * k := by
  obtain ⟨_, hc_eq, hw_eq, he_eq, hn_eq, hnVec, _, _, _, _, _, _, _⟩ :=
    buildCoarseGraphPrep_eq treeAdj isCompact
  obtain ⟨hn_len, hc_nodup, hw_nodup, he_len, hcEdge_sum, hcWide_sum, hwAdj_sum, hcm_len_sum,
      hwAdj_steps⟩ :=
    buildCoarseGraphPrep_steps_le hT_rep hT isCompact
  dsimp only [buildCoarseGraphAndBlockBags, assembleCoarseGraphData]
  set p := buildCoarseGraphPrep treeAdj isCompact
  let costFn : CoarseNodeDesc k → ℕ
    | .compact b => 2 * (p.cEdgeAdjRes.1[b.1]).length + (p.cWideAdjRes.1[b.1]).length
    | .wideComp c => (p.wAdjRes.1[c.1]).length
    | .edge _ _ => 2
  have hsum_desc : ∀ (f : CoarseNodeDesc k → ℕ),
      ∑ x : Fin p.nodes.length, f p.nVecRes.1[x.1] = (p.nodes.map f).sum := fun f ↦ by
    rw [Fin.sum_univ_def]; congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      exact congrArg f (hnVec ⟨i, by simpa using hi⟩)
  have hnodes_split : ∀ (f : CoarseNodeDesc k → ℕ),
      (p.nodes.map f).sum =
        (p.cRes.1.map fun b ↦ f (.compact b)).sum +
        (p.wRes.1.map fun c ↦ f (.wideComp c)).sum +
        (p.eRes.1.map fun q ↦ f (.edge q.1 q.2)).sum := fun f ↦ by
    rw [hn_eq, coarseNodeList_def, hc_eq, hw_eq, he_eq]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, add_assoc]
  set cTreeRes := tabulateVec (fun x : Fin p.nodes.length ↦
    match p.nVecRes.1[x.1] with
    | .compact b =>
      let app := appendSteps p.cEdgeAdjRes.1[b.1] p.cWideAdjRes.1[b.1] 0
      toFinListSteps p.nodes.length app.1 app.2
    | .wideComp c => toFinListSteps p.nodes.length p.wAdjRes.1[c.1] 0
    | .edge b₁ b₂ =>
      let l₁ := match p.cMapRes.1[b₁.1] with | some i => [i] | none => []
      let l₂ := match p.cMapRes.1[b₂.1] with | some i => [i] | none => []
      toFinListSteps p.nodes.length (l₁ ++ l₂) 0) p.wAdjRes.2
  have hcTree_steps : cTreeRes.2 ≤ p.wAdjRes.2 + 27 * k := by
    dsimp only [cTreeRes]; rw [tabulateVec_steps]
    have hpt_le : ∀ x : Fin p.nodes.length,
        1 + (match p.nVecRes.1[x.1] with
          | .compact b =>
            let app := appendSteps p.cEdgeAdjRes.1[b.1] p.cWideAdjRes.1[b.1] 0
            toFinListSteps p.nodes.length app.1 app.2
          | .wideComp c => toFinListSteps p.nodes.length p.wAdjRes.1[c.1] 0
          | .edge b₁ b₂ =>
            let l₁ := match p.cMapRes.1[b₁.1] with | some i => [i] | none => []
            let l₂ := match p.cMapRes.1[b₂.1] with | some i => [i] | none => []
            toFinListSteps p.nodes.length (l₁ ++ l₂) 0).2 ≤
        1 + costFn p.nVecRes.1[x.1] := fun x ↦ by
      cases hnode : p.nVecRes.1[x.1] with
      | compact b =>
        dsimp only [costFn]; rw [(toFinListSteps_spec _ _ _).2, (appendSteps_spec _ _ 0).1,
          (appendSteps_spec _ _ 0).2, List.length_append, zero_add]; omega
      | wideComp c =>
        dsimp only [costFn]; rw [(toFinListSteps_spec _ _ 0).2, zero_add]
      | edge b₁ b₂ =>
        dsimp only [costFn]; rw [(toFinListSteps_spec _ _ 0).2, List.length_append, zero_add]
        have hl₁ : (match p.cMapRes.1[b₁.1] with | some i => [i] | none => []).length ≤ 1 := by
          cases p.cMapRes.1[b₁.1] <;> simp
        have hl₂ : (match p.cMapRes.1[b₂.1] with | some i => [i] | none => []).length ≤ 1 := by
          cases p.cMapRes.1[b₂.1] <;> simp
        omega
    have hc_sum_le : (p.cRes.1.map fun b ↦ costFn (.compact b)).sum ≤
        ∑ b : Fin k, costFn (.compact b) := by
      calc (p.cRes.1.map fun b ↦ costFn (.compact b)).sum
          = ∑ b ∈ p.cRes.1.toFinset, costFn (.compact b) := by
              rw [Finset.sum_eq_multiset_sum, List.toFinset_val, hc_nodup.dedup,
                Multiset.map_coe, Multiset.sum_coe]
        _ ≤ ∑ b : Fin k, costFn (.compact b) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hc_tot : ∑ b : Fin k, costFn (.compact b) ≤ 10 * k := by
      have hsub : ∑ b : Fin k, costFn (.compact b) =
          2 * ∑ b : Fin k, (p.cEdgeAdjRes.1[b.1]).length +
          ∑ b : Fin k, (p.cWideAdjRes.1[b.1]).length := by
        simp only [costFn, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsub, hcEdge_sum]; omega
    have hw_sum_le : (p.wRes.1.map fun c ↦ costFn (.wideComp c)).sum ≤ 2 * k := by
      calc (p.wRes.1.map fun c ↦ costFn (.wideComp c)).sum
          = ∑ c ∈ p.wRes.1.toFinset, costFn (.wideComp c) := by
              rw [Finset.sum_eq_multiset_sum, List.toFinset_val, hw_nodup.dedup,
                Multiset.map_coe, Multiset.sum_coe]
        _ ≤ ∑ c : Fin k, costFn (.wideComp c) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ 2 * k := hwAdj_sum
    have he_sum_le : (p.eRes.1.map fun q ↦ costFn (.edge q.1 q.2)).sum = 2 * p.eRes.1.length := by
      simp only [costFn, List.map_const', List.sum_replicate, smul_eq_mul]; ring
    have hc_le_10k : (p.cRes.1.map fun b ↦ costFn (.compact b)).sum ≤ 10 * k :=
      hc_sum_le.trans hc_tot
    have hsum_all : ∑ x : Fin p.nodes.length, (1 + costFn p.nVecRes.1[x.1]) ≤ 27 * k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, hsum_desc costFn, hnodes_split costFn, he_sum_le]
      omega
    exact Nat.add_le_add_left ((Finset.sum_le_sum fun x _ ↦ hpt_le x).trans hsum_all) p.wAdjRes.2
  let bagFn : CoarseNodeDesc k → ℕ
    | .compact _ => 0
    | .wideComp c => (p.compMembersRes.1[c.1]).length
    | .edge _ _ => 0
  have hbBags_steps : (tabulateVec (fun x : Fin p.nodes.length ↦
      match p.nVecRes.1[x.1] with
      | .compact b => ([b], 0)
      | .wideComp c =>
        let app := appendSteps p.compMembersRes.1[c.1] p.wNbrsRes.1[c.1] 0
        (app.1, app.2)
      | .edge b₁ b₂ => ([b₁, b₂], 0)) cTreeRes.2).2 ≤ cTreeRes.2 + 6 * k := by
    rw [tabulateVec_steps]
    have hpt_le : ∀ x : Fin p.nodes.length,
        1 + (match p.nVecRes.1[x.1] with
          | .compact b => ([b], 0)
          | .wideComp c =>
            let app := appendSteps p.compMembersRes.1[c.1] p.wNbrsRes.1[c.1] 0
            (app.1, app.2)
          | .edge b₁ b₂ => ([b₁, b₂], 0)).2 = 1 + bagFn p.nVecRes.1[x.1] := fun x ↦ by
      cases p.nVecRes.1[x.1] with
      | compact _ => rfl
      | wideComp c => dsimp only [bagFn]; rw [(appendSteps_spec _ _ 0).2, zero_add]
      | edge _ _ => rfl
    have hw_sum_le : (p.wRes.1.map fun c ↦ bagFn (.wideComp c)).sum ≤ k := by
      calc (p.wRes.1.map fun c ↦ bagFn (.wideComp c)).sum
          = ∑ c ∈ p.wRes.1.toFinset, bagFn (.wideComp c) := by
              rw [Finset.sum_eq_multiset_sum, List.toFinset_val, hw_nodup.dedup,
                Multiset.map_coe, Multiset.sum_coe]
        _ ≤ ∑ c : Fin k, (p.compMembersRes.1[c.1]).length :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ k := hcm_len_sum
    have hc0 : (p.cRes.1.map fun b ↦ bagFn (.compact b)).sum = 0 := by
      simp [bagFn, List.map_const']
    have he0 : (p.eRes.1.map fun q ↦ bagFn (.edge q.1 q.2)).sum = 0 := by
      simp [bagFn, List.map_const']
    have hsum_all : ∑ x : Fin p.nodes.length, (1 + (match p.nVecRes.1[x.1] with
          | .compact b => ([b], 0)
          | .wideComp c =>
            let app := appendSteps p.compMembersRes.1[c.1] p.wNbrsRes.1[c.1] 0
            (app.1, app.2)
          | .edge b₁ b₂ => ([b₁, b₂], 0)).2) ≤ 6 * k := by
      rw [Finset.sum_congr rfl fun x _ ↦ hpt_le x, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hsum_desc bagFn,
        hnodes_split bagFn]
      omega
    exact Nat.add_le_add_left hsum_all cTreeRes.2
  change (tabulateVec (fun x : Fin p.nodes.length ↦
      match p.nVecRes.1[x.1] with
      | .compact b => ([b], 0)
      | .wideComp c =>
        let app := appendSteps p.compMembersRes.1[c.1] p.wNbrsRes.1[c.1] 0
        (app.1, app.2)
      | .edge b₁ b₂ => ([b₁, b₂], 0)) cTreeRes.2).2 ≤ 75 * k
  omega


end CoarseGraphBuilder

end Papers.arxiv_2607_07111
