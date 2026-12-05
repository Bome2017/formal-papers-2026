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

public import Papers.arxiv_2607_07111.CoarseBlockCut
public import Papers.arxiv_2607_07111.CoarseGraphBuilder

import Mathlib.Tactic.FinCases

/-!
# Linear-Time Coarse Tree Builder and Full $O(n(n+m))$ Algorithm

This module completes the algorithmic formalization of *A coarse block-cut tree theorem*
(`arXiv:2607.07111v1`) by verifying the Phase 4 coarse decomposition builder (`buildCoarseDecomp`)
on top of `Papers.arxiv_2607_07111.CoarseGraphBuilder` and combining Phases 1–4 under standard
Lean axioms:

1. **Phase 4 tree-decomposition builder (`ComputableTreeDecomp`, `buildCoarseDecomp`,
   `coarseBlockCutDecompAlgo`, `coarseBlockCutAlgo`, `buildCoarseDecomp_spec`)**: proves that
   `buildCoarseDecomp` produces a tree adjacency list representing
   `(coarseBlockCutTree G r d').comap eNode.symm` and vertex bags matching
   `coarseBlockCutBag G r d'` in at most `75 * n` instrumented tree-and-block-bag steps and
   `O(n^2)` instrumented vertex-bag expansion steps.
2. **End-to-end algorithmic theorems (`obs_algo`, `thm_block_cut_tree_algo`)**: proves validity
   of the computed `d`-coarse block-cut tree decomposition (`coarseBlockCutDecompAlgo`),
   isomorphism with `(coarseBlockCutTree, coarseBlockCutBag)`, and at scale `3 * d + 2`
   (`coarseBlockCutAlgo`) adhesion weak diameter `≤ 3 * d + 2`, coarse 2-connectivity of every bag,
   the `O(n(n + m))` instrumented elementary step bound (`≤ 117 * (n * (n + m))`), and a concrete
   computable witness on `pathGraphAdjList 6`.

## Source correspondence

Corresponds to `notes.tex` and
`intro.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 3. Phase 4 Tree-Decomposition Builder and Verification -/

section CoarseDecompSpec

/-- Output bundle of the computable coarse block-cut tree-decomposition algorithm. -/
structure ComputableTreeDecomp (n : ℕ) where
  /-- Number of nodes in the coarse block-cut tree. -/
  numNodes : ℕ
  /-- Adjacency-list representation of the coarse block-cut tree on `Fin numNodes`. -/
  treeAdj : AdjListGraph numNodes
  /-- Explicit vertex bag assigned to each node `x : Fin numNodes`. -/
  bags : Fin numNodes → List (Fin n)
  /-- Elementary step count of Phase 4 tree-and-block-bag construction (`O(n)`). -/
  treeBuildSteps : ℕ
  /-- Total elementary step count across Phases 1–4 (`O(n(n + m))`). -/
  steps : ℕ

/-- Builds a `ComputableTreeDecomp n` from the Phase 1–3 block data `data` using the unified
`O(k)` builder `buildCoarseGraphAndBlockBags` and `O(1)`-indexed `groupByKeyVec` vertex buckets,
accumulating every elementary operation into `steps`. -/
def buildCoarseDecomp {n : ℕ} (data : ComputableBlockData n) : ComputableTreeDecomp n :=
  let g := buildCoarseGraphAndBlockBags data.blockTreeAdj data.isCompact
  let bVertsRes := groupByKeyVec (fun v : Fin n ↦ some (data.blockIdx v)) (List.finRange n) 0
  let vBagsRes := tabulateVec (fun x : Fin g.nodes.length ↦
    flatMapSteps (fun b : Fin data.numBlocks ↦ bVertsRes.1[b.1]) (g.blockBags[x.1]) 0)
    bVertsRes.2
  { numNodes := g.nodes.length
    treeAdj := g.treeAdj
    bags := fun x ↦ vBagsRes.1[x.1]
    treeBuildSteps := g.steps
    steps := data.steps + g.steps + vBagsRes.2 }

/-- Full computable $O(n(n + m))$ algorithm constructing the `d`-coarse block-cut tree
decomposition of an adjacency-list graph `A` rooted at `r`. -/
def coarseBlockCutDecompAlgo {n : ℕ} (A : AdjListGraph n) (r : Fin n) (d : ℕ) :
    ComputableTreeDecomp n :=
  buildCoarseDecomp (computeBlockData A r d)

/-- Full computable $O(n(n + m))$ algorithm constructing the `(3 * d + 2)`-coarse block-cut
tree decomposition of an adjacency-list graph `A` rooted at `r`. -/
def coarseBlockCutAlgo {n : ℕ} (A : AdjListGraph n) (r : Fin n) (d : ℕ) :
    ComputableTreeDecomp n :=
  coarseBlockCutDecompAlgo A r (3 * d + 2)

private lemma unique_wide_nbr_of_isTree {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree)
    (isCompact : Fin k → Bool) {comp : Fin k → Option (Fin k)}
    (hcomp_eq : ∀ {w₁ w₂ : Fin k} (hw₁ : isCompact w₁ = false) (hw₂ : isCompact w₂ = false),
      comp w₁ = comp w₂ ↔
        (T.induce {b | isCompact b = false}).connectedComponentMk ⟨w₁, hw₁⟩ =
          (T.induce {b | isCompact b = false}).connectedComponentMk ⟨w₂, hw₂⟩)
    {b w₁ w₂ : Fin k} (hb : isCompact b = true) (hw₁ : isCompact w₁ = false)
    (hw₂ : isCompact w₂ = false) (hadj₁ : T.Adj b w₁) (hadj₂ : T.Adj b w₂)
    (hcomp : comp w₁ = comp w₂) : w₁ = w₂ := by
  classical
  obtain ⟨q, hq⟩ := (ConnectedComponent.eq.mp ((hcomp_eq hw₁ hw₂).mp hcomp)).exists_isPath
  let ι : T.induce {z | isCompact z = false} ↪g T := SimpleGraph.Embedding.induce _
  let q' : T.Walk w₁ w₂ := q.map ι.toHom
  have hb_not : b ∉ q'.support := by
    change b ∉ (q.map ι.toHom).support; rw [Walk.support_map, List.mem_map]
    rintro ⟨z, _, hzb⟩; have hz := z.2; have hzb' : z.1 = b := hzb; simp [hzb', hb] at hz
  have hp₁ : (Walk.cons hadj₁ q').IsPath := (hq.map ι.injective).cons hb_not
  simpa using congrArg Walk.snd ((hT.existsUnique_path b w₂).unique hp₁ hadj₂.isPath_toWalk)

private lemma nodup_wideCompactNbrs {k : ℕ} {treeAdj : AdjListGraph k} {T : SimpleGraph (Fin k)}
    (hT_rep : treeAdj.Represents T) (hT : T.IsTree) (isCompact : Fin k → Bool) (c : Fin k) :
    ((groupByKeyAux (fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1]) (List.finRange k)
      (fun _ ↦ []) c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact).Nodup := by
  obtain ⟨h1, _, h3, _⟩ := computeWideComps_spec hT_rep isCompact 0
  have hcm := groupByKeyAux_spec (fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1])
    (List.finRange k) (fun _ ↦ []) (List.nodup_finRange k)
    (fun _ ↦ ⟨List.nodup_nil, fun _ _ ↦ List.not_mem_nil⟩) c
  rw [List.nodup_flatMap]
  refine ⟨fun w _ ↦ (hT_rep.nodup w).filter _,
    hcm.1.pairwise_of_forall_ne fun w₁ hw₁ w₂ hw₂ hne b hb₁ hb₂ ↦ ?_⟩
  simp only [List.mem_filter] at hb₁ hb₂
  have hcw₁ := ((hcm.2 w₁).mp hw₁).elim (False.elim ∘ List.not_mem_nil) And.right
  have hcw₂ := ((hcm.2 w₂).mp hw₂).elim (False.elim ∘ List.not_mem_nil) And.right
  exact hne (unique_wide_nbr_of_isTree hT isCompact h3 hb₁.2
    ((h1 w₁).mp (by simp [hcw₁])) ((h1 w₂).mp (by simp [hcw₂]))
    ((hT_rep.mem_adj_iff w₁ b).mp hb₁.1).symm ((hT_rep.mem_adj_iff w₂ b).mp hb₂.1).symm
    (hcw₁.trans hcw₂.symm))

private lemma nodup_coarseBlockBags {k : ℕ} {treeAdj : AdjListGraph k} {T : SimpleGraph (Fin k)}
    (hT_rep : treeAdj.Represents T) (hT : T.IsTree) (isCompact : Fin k → Bool)
    (x : Fin (coarseNodeList treeAdj isCompact
      (fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1])).length) :
    (coarseBlockBags treeAdj isCompact
      (fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1]) x).Nodup := by
  obtain ⟨h1, _, _, _⟩ := computeWideComps_spec hT_rep isCompact 0
  rw [coarseBlockBags_def]; dsimp only
  cases hx : (coarseNodeList treeAdj isCompact
      (fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1]))[x] with
  | compact b => exact List.nodup_singleton b
  | edge b₁ b₂ =>
    have hlt := ((mem_coarseNodeList_edge treeAdj isCompact _ b₁ b₂).mp
      (hx ▸ List.getElem_mem x.isLt)).2.1
    exact List.nodup_cons.mpr ⟨by simp [Fin.ne_of_lt hlt], List.nodup_singleton b₂⟩
  | wideComp c =>
    have hcm := groupByKeyAux_spec (fun w ↦ (computeWideComps treeAdj isCompact 0).1[w.1])
      (List.finRange k) (fun _ ↦ []) (List.nodup_finRange k)
      (fun _ ↦ ⟨List.nodup_nil, fun _ _ ↦ List.not_mem_nil⟩) c
    refine List.nodup_append.mpr ⟨hcm.1, nodup_wideCompactNbrs hT_rep hT isCompact c, ?_⟩
    rintro b₁ hb₁ b₂ hb₂ rfl
    have hc1 := ((hcm.2 b₁).mp hb₁).elim (False.elim ∘ List.not_mem_nil) And.right
    have hf1 := (h1 b₁).mp (by simp [hc1])
    simp only [List.mem_flatMap, List.mem_filter] at hb₂; obtain ⟨_, _, _, ht1⟩ := hb₂
    simp [hf1] at ht1

private lemma indexMapAux_slice_iff {k : ℕ} (l : List (Fin k)) (hnd : l.Nodup)
    {nList : List (CoarseNodeDesc k)} (hnd_n : nList.Nodup) (pos : ℕ)
    (f : Fin k → CoarseNodeDesc k) (hmem_iff : ∀ a, f a ∈ nList ↔ a ∈ l)
    (hslice : ∀ (i : ℕ) (hi : i < l.length),
      ∃ hlt : pos + i < nList.length, nList[pos + i] = f l[i]) :
    let m := indexMapAux l pos (fun _ ↦ none)
    (∀ a j, m a = some j → ∃ hj : j < nList.length, nList[j] = f a) ∧
    (∀ (a : Fin k) (x : Fin nList.length), m a = some x.1 ↔ nList[x] = f a) := by
  dsimp only
  have hspec := indexMapAux_spec l hnd pos (fun _ ↦ none) (fun _ _ ↦ rfl)
  have h1 : ∀ a j, indexMapAux l pos (fun _ ↦ none) a = some j →
      ∃ hj : j < nList.length, nList[j] = f a := fun a j hj ↦ by
    obtain hnone | ⟨i, hi, hai, rfl⟩ := (hspec a j).mp hj
    · simp at hnone
    · obtain ⟨hlt, hget⟩ := hslice i hi; exact ⟨hlt, hget.trans (congrArg f hai)⟩
  refine ⟨h1, fun a x ↦ ⟨fun hx ↦ (h1 a x.1 hx).2, fun hx ↦ ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem_iff a).mp (hx ▸ List.getElem_mem x.isLt))
  have hmi := (hspec l[i] (pos + i)).mpr (Or.inr ⟨i, hi, rfl, rfl⟩)
  obtain ⟨_, hget⟩ := h1 _ _ hmi; rwa [← (hnd_n.getElem_inj_iff).mp (hget.trans hx.symm)]

private lemma nodeList_edge_index {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) (comp : Fin k → Option (Fin k))
    (hnd : (coarseNodeList treeAdj isCompact comp).Nodup) :
    let cEdgeAdj := addEdgeAdjAux (edgePairNodesList treeAdj isCompact)
      ((compactNodesList isCompact).length + (wideRepNodesList comp).length) (fun _ ↦ [])
    (∀ b, (cEdgeAdj b).Nodup ∧ ∀ j ∈ cEdgeAdj b,
        j < (coarseNodeList treeAdj isCompact comp).length) ∧
    (∀ (b : Fin k) (x : Fin (coarseNodeList treeAdj isCompact comp).length),
      x.1 ∈ cEdgeAdj b ↔
        ∃ b₁ b₂ : Fin k, (coarseNodeList treeAdj isCompact comp)[x] = .edge b₁ b₂ ∧
          (b₁ = b ∨ b₂ = b)) := by
  dsimp only
  have hne : ∀ p ∈ edgePairNodesList treeAdj isCompact, p.1 ≠ p.2 := fun p hp heq ↦ by
    have hlt := ((mem_edgePairNodesList_iff treeAdj isCompact).mp hp).2.1
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hspec := addEdgeAdjAux_spec (edgePairNodesList treeAdj isCompact) hne
    ((compactNodesList isCompact).length + (wideRepNodesList comp).length) (fun _ ↦ [])
    (fun _ ↦ ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩)
  have hget : ∀ (i : ℕ) (hi : i < (edgePairNodesList treeAdj isCompact).length),
      ∃ hlt : (compactNodesList isCompact).length + (wideRepNodesList comp).length + i <
          (coarseNodeList treeAdj isCompact comp).length,
        (coarseNodeList treeAdj isCompact comp)[
            (compactNodesList isCompact).length + (wideRepNodesList comp).length + i] =
          .edge (edgePairNodesList treeAdj isCompact)[i].1
            (edgePairNodesList treeAdj isCompact)[i].2 := fun i hi ↦ by
    refine ⟨by simp only [coarseNodeList_def, List.length_append, List.length_map]; omega, ?_⟩
    simp only [coarseNodeList_def]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; omega)]
    simp only [List.length_append, List.length_map, List.getElem_map, Nat.add_sub_cancel_left]
  refine ⟨fun b ↦ ⟨(hspec b).1, fun j hj ↦ by
      have hlt := (hspec b).2.2 j hj
      simp only [coarseNodeList_def, List.length_append, List.length_map]; exact hlt⟩, fun b x ↦ ?_⟩
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, hor⟩ ↦ ?_⟩
  · obtain hnil | ⟨i, hi, heq, hor⟩ := ((hspec b).2.1 x.1).mp hx
    · simp at hnil
    · obtain ⟨_, hget_i⟩ := hget i hi
      exact ⟨_, _, by simp only [Fin.getElem_fin, heq]; exact hget_i, hor⟩
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp
      ((mem_edgePairNodesList_iff treeAdj isCompact).mpr
        ((mem_coarseNodeList_edge _ _ _ _ _).mp (hx ▸ List.getElem_mem x.isLt)))
    obtain ⟨_, hget_i⟩ := hget i hi
    exact ((hspec b).2.1 x.1).mpr
      (Or.inr ⟨i, hi, (hnd.getElem_inj_iff).mp (hx.trans (by rw [hget_i, heq])),
        by rw [heq]; exact hor⟩)

private lemma mem_cWideAdj_iff {k : ℕ} (tAdj : AdjListGraph k) (isC : Fin k → Bool)
    (comp : Fin k → Option (Fin k)) (wMap : Fin k → Option ℕ) (b : Fin k) (j : ℕ) :
    j ∈ (tAdj.adj b).filterMap (fun w ↦ if !isC w then (comp w).bind wMap else none) ↔
      ∃ w ∈ tAdj.adj b, isC w = false ∧ ∃ c, comp w = some c ∧ wMap c = some j := by
  simp only [List.mem_filterMap]
  refine ⟨fun ⟨w, hw, hm⟩ ↦ ?_, fun ⟨w, hw, hwf, c, hcw, hwc⟩ ↦ ⟨w, hw, by simp [hwf, hcw, hwc]⟩⟩
  cases h : isC w <;> simp_all [Option.bind_eq_some_iff]

private lemma coarseList_idxOf_getElem {k : ℕ} {l : List (CoarseNodeDesc k)} (hnd : l.Nodup)
    (z : Fin l.length) : l.idxOf l[z] = z.1 := by
  change l.idxOf l[z.1] = z.1; rw [← List.get_eq_getElem]; exact List.get_idxOf hnd z

section CoarseEquivSection

variable {n k : ℕ} {G : SimpleGraph (Fin n)} (r : Fin n) (d' : ℕ) (e : Block G r ≃ Fin k)
  {tAdj : AdjListGraph k} (hrep : tAdj.Represents ((blockTree G r).comap e.symm))
  {isC : Fin k → Bool} (hcomp : ∀ b : Fin k, isC b = true ↔ IsCompactBlock G r d' (e.symm b))

private lemma isCompact_eq_false_iff
    (hcomp : ∀ b : Fin k, isC b = true ↔ IsCompactBlock G r d' (e.symm b)) (B : Block G r) :
    isC (e B) = false ↔ IsWideBlock G r d' B := by
  have h := hcomp (e B); rw [e.symm_apply_apply] at h; rw [isWideBlock_iff, ← h, Bool.eq_false_iff]

private lemma isWideBlock_symm_iff
    (hcomp : ∀ b : Fin k, isC b = true ↔ IsCompactBlock G r d' (e.symm b)) (b : Fin k) :
    IsWideBlock G r d' (e.symm b) ↔ isC b = false := by
  simpa [e.apply_symm_apply] using (isCompact_eq_false_iff r d' e hcomp (e.symm b)).symm

private noncomputable def wideSubgraphIso
    (hcomp : ∀ b : Fin k, isC b = true ↔ IsCompactBlock G r d' (e.symm b)) :
    (blockTree G r).induce {B : Block G r | IsWideBlock G r d' B} ≃g
      ((blockTree G r).comap e.symm).induce {b : Fin k | isC b = false} where
  toFun z := ⟨e z.1, (isCompact_eq_false_iff r d' e hcomp z.1).mpr z.2⟩
  invFun z := ⟨e.symm z.1, (isWideBlock_symm_iff r d' e hcomp z.1).mpr z.2⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)
  map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; simp [comap_adj]

private lemma wideComp_eq_iff (hrep : tAdj.Represents ((blockTree G r).comap e.symm))
    (hcomp : ∀ b : Fin k, isC b = true ↔ IsCompactBlock G r d' (e.symm b))
    {c : Fin k} (hc_f : isC c = false) (hcc : (computeWideComps tAdj isC 0).1[c.1] = some c)
    {B : Block G r} (hB : IsWideBlock G r d' B) :
    ((blockTree G r).induce {B | IsWideBlock G r d' B}).connectedComponentMk ⟨B, hB⟩ =
      ((blockTree G r).induce {B | IsWideBlock G r d' B}).connectedComponentMk
        ⟨e.symm c, (isWideBlock_symm_iff r d' e hcomp c).mpr hc_f⟩ ↔
      (computeWideComps tAdj isC 0).1[(e B).1] = some c := by
  let iso := wideSubgraphIso r d' e hcomp
  have hb : isC (e B) = false := (isCompact_eq_false_iff r d' e hcomp B).mpr hB
  rw [← hcc, (computeWideComps_spec hrep isC 0).2.2.1 hb hc_f]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> obtain ⟨q⟩ := ConnectedComponent.eq.mp h
  · exact ConnectedComponent.eq.mpr
      ⟨(q.map iso.toHom).copy rfl (Subtype.ext (e.apply_symm_apply c))⟩
  · exact ConnectedComponent.eq.mpr
      ⟨(q.map iso.symm.toHom).copy (Subtype.ext (e.symm_apply_apply B)) rfl⟩

private lemma compact_wide_adj_iff (hrep : tAdj.Represents ((blockTree G r).comap e.symm))
    (hcomp : ∀ b : Fin k, isC b = true ↔ IsCompactBlock G r d' (e.symm b))
    {b c : Fin k} (hb : IsCompactBlock G r d' (e.symm b))
    (hc_f : isC c = false) (hcc : (computeWideComps tAdj isC 0).1[c.1] = some c) :
    (coarseBlockCutTree G r d').Adj (.compact (e.symm b) hb) (.wideComp
      (((blockTree G r).induce {B | IsWideBlock G r d' B}).connectedComponentMk
        ⟨e.symm c, (isWideBlock_symm_iff r d' e hcomp c).mpr hc_f⟩)) ↔
      ∃ w : Fin k, isC w = false ∧ (computeWideComps tAdj isC 0).1[w.1] = some c ∧
        w ∈ tAdj.adj b := by
  rw [coarseBlockCutTree_adj_compact_wideComp]
  refine ⟨fun ⟨W, hW, hC, hadj⟩ ↦ ?_, fun ⟨w, hw_f, hcw, hbw⟩ ↦ ?_⟩
  · refine ⟨e W, (isCompact_eq_false_iff r d' e hcomp W).mpr hW,
      (wideComp_eq_iff r d' e hrep hcomp hc_f hcc hW).mp hC, (hrep.mem_adj_iff b (e W)).mpr ?_⟩
    change (blockTree G r).Adj (e.symm b) (e.symm (e W)); rwa [e.symm_apply_apply]
  · refine ⟨e.symm w, (isWideBlock_symm_iff r d' e hcomp w).mpr hw_f,
      (wideComp_eq_iff r d' e hrep hcomp hc_f hcc
        ((isWideBlock_symm_iff r d' e hcomp w).mpr hw_f)).mpr
        (by simpa [e.apply_symm_apply] using hcw), (hrep.mem_adj_iff b w).mp hbw⟩

private noncomputable def buildCoarseNodeEquiv :
    CoarseBlockCutNode G r d' ≃
      Fin (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1])).length :=
  let compVec := (computeWideComps tAdj isC 0).1
  let comp : Fin k → Option (Fin k) := fun w ↦ compVec[w.1]
  let nList := coarseNodeList tAdj isC comp
  let W_blk : Set (Block G r) := {B : Block G r | IsWideBlock G r d' B}
  let iso := wideSubgraphIso r d' e hcomp
  have h1 := (computeWideComps_spec hrep isC 0).1
  have h2 := (computeWideComps_spec hrep isC 0).2.1
  let toWide : ((blockTree G r).induce W_blk).ConnectedComponent →
      {c : Fin k // comp c = some c} :=
    ConnectedComponent.lift
      (fun ⟨B, hB⟩ ↦
        have hs : (comp (e B)).isSome = true :=
          (h1 (e B)).mpr ((isCompact_eq_false_iff r d' e hcomp B).mpr hB)
        ⟨(comp (e B)).get hs, (h2 (e B) ((comp (e B)).get hs) (Option.some_get hs).symm).2⟩)
      fun ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ p _ ↦ Subtype.ext <| Option.some.inj <| by
        have hceq := ((computeWideComps_spec hrep isC 0).2.2.1
          ((isCompact_eq_false_iff r d' e hcomp B₁).mpr hB₁)
          ((isCompact_eq_false_iff r d' e hcomp B₂).mpr hB₂)).mpr
          (ConnectedComponent.eq.mpr ⟨p.map iso.toHom⟩)
        dsimp only [comp, compVec] at *; rw [Option.some_get, hceq, Option.some_get]
  let ofWide : {c : Fin k // comp c = some c} →
      ((blockTree G r).induce W_blk).ConnectedComponent := fun ⟨c, hc⟩ ↦
    ((blockTree G r).induce W_blk).connectedComponentMk
      ⟨e.symm c, (isWideBlock_symm_iff r d' e hcomp c).mpr
        ((h1 c).mp (by dsimp only [comp, compVec] at hc; simp [hc]))⟩
  let toF : CoarseBlockCutNode G r d' → {d : CoarseNodeDesc k // d ∈ nList} := fun
    | .compact B _ => ⟨.compact (e B), (mem_coarseNodeList_compact _ _ _ _).mpr
        ((hcomp (e B)).mpr (by rwa [e.symm_apply_apply]))⟩
    | .edge esym he hc =>
      ⟨Sym2.lift ⟨fun B₁ B₂ ↦ if (e B₁).1 < (e B₂).1 then .edge (e B₁) (e B₂)
          else .edge (e B₂) (e B₁), fun B₁ B₂ ↦ by
            by_cases h12 : (e B₁).1 < (e B₂).1
            · simp [h12, show ¬ (e B₂).1 < (e B₁).1 by omega]
            · by_cases heq : e B₁ = e B₂
              · simp [heq]
              · have hne : (e B₁).1 ≠ (e B₂).1 := fun h ↦ heq (Fin.ext h)
                simp [h12, show (e B₂).1 < (e B₁).1 by omega]⟩ esym, by
        induction esym using Sym2.ind with
        | _ B₁ B₂ =>
          have hadj : (blockTree G r).Adj B₁ B₂ := (blockTree G r).mem_edgeSet.mp he
          have hne : (e B₁).1 ≠ (e B₂).1 := fun h ↦ hadj.ne (e.injective (Fin.ext h))
          have hc₁ := (hcomp (e B₁)).mpr
            (by rw [e.symm_apply_apply]; exact hc B₁ (Sym2.mem_mk_left _ _))
          have hc₂ := (hcomp (e B₂)).mpr
            (by rw [e.symm_apply_apply]; exact hc B₂ (Sym2.mem_mk_right _ _))
          have hadj_fin : ((blockTree G r).comap e.symm).Adj (e B₁) (e B₂) := by
            simpa [comap_adj] using hadj
          dsimp only [Sym2.lift_mk]; split_ifs with hlt
          · exact (mem_coarseNodeList_edge _ _ _ _ _).mpr
              ⟨(hrep.mem_adj_iff (e B₁) (e B₂)).mpr hadj_fin, hlt, hc₁, hc₂⟩
          · exact (mem_coarseNodeList_edge _ _ _ _ _).mpr
              ⟨(hrep.mem_adj_iff (e B₂) (e B₁)).mpr hadj_fin.symm, by omega, hc₂, hc₁⟩⟩
    | .wideComp C =>
      ⟨.wideComp (toWide C).1, (mem_coarseNodeList_wideComp _ _ _ _).mpr (toWide C).2⟩
  let invF : {d : CoarseNodeDesc k // d ∈ nList} → CoarseBlockCutNode G r d' :=
    fun ⟨d, hd⟩ ↦ match d, hd with
      | .compact b, hd =>
        .compact (e.symm b) ((hcomp b).mp ((mem_coarseNodeList_compact _ _ _ _).mp hd))
      | .edge b₁ b₂, hd =>
        have hmem := (mem_coarseNodeList_edge _ _ _ _ _).mp hd
        .edge s(e.symm b₁, e.symm b₂)
          ((blockTree G r).mem_edgeSet.mpr (comap_adj.mp ((hrep.mem_adj_iff b₁ b₂).mp hmem.1)))
          fun B hB ↦ by
            rcases Sym2.mem_iff.mp hB with rfl | rfl <;>
              exact (hcomp _).mp (by first | exact hmem.2.2.1 | exact hmem.2.2.2)
      | .wideComp c, hd => .wideComp (ofWide ⟨c, (mem_coarseNodeList_wideComp _ _ _ _).mp hd⟩)
  let eDesc0 : CoarseBlockCutNode G r d' ≃ {d : CoarseNodeDesc k // d ∈ nList} :=
    { toFun := toF
      invFun := invF
      left_inv := by
        rintro (⟨B, hB⟩ | ⟨esym, he, hc⟩ | C)
        · simp [toF, invF]
        · induction esym using Sym2.ind with
          | _ B₁ B₂ =>
            set x := toF (.edge s(B₁, B₂) he hc)
            have hx_val : x.1 = if (e B₁).1 < (e B₂).1 then .edge (e B₁) (e B₂)
                else .edge (e B₂) (e B₁) := rfl
            rcases hx : x with ⟨d, hd⟩
            rw [hx] at hx_val
            by_cases hlt : (e B₁).1 < (e B₂).1
            · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at hx_val
              subst hx_val; simp [invF]
            · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim] at hx_val
              subst hx_val; simp [invF, Sym2.eq_swap]
        · obtain ⟨⟨B, hB⟩, rfl⟩ := C.exists_rep
          dsimp only [toF, invF, toWide, ofWide, ConnectedComponent.lift_mk]
          have hs : (comp (e B)).isSome = true :=
            (h1 (e B)).mpr ((isCompact_eq_false_iff r d' e hcomp B).mpr hB)
          set c := (comp (e B)).get hs
          obtain ⟨hc_f, hcc⟩ := h2 (e B) c (Option.some_get hs).symm
          exact congrArg CoarseBlockCutNode.wideComp
            ((wideComp_eq_iff r d' e hrep hcomp hc_f hcc hB).mpr (Option.some_get hs).symm).symm
      right_inv := by
        rintro ⟨d, hd⟩; apply Subtype.ext; rcases d with b | ⟨b₁, b₂⟩ | c
        · simp [toF, invF]
        · have hlt := ((mem_coarseNodeList_edge _ _ _ _ _).mp hd).2.1
          simp only [toF, invF, Sym2.lift_mk, e.apply_symm_apply, ite_eq_left_iff, not_lt]
          omega
        · have hc := (mem_coarseNodeList_wideComp _ _ _ _).mp hd
          dsimp only [toF, invF, toWide, ofWide, ConnectedComponent.lift_mk]
          congr 1; exact Option.some.inj (by rw [Option.some_get, e.apply_symm_apply, hc]) }
  eDesc0.trans
    { toFun := fun d ↦ ⟨nList.idxOf d.1, List.idxOf_lt_length_of_mem d.2⟩
      invFun := fun x ↦ ⟨nList[x], List.getElem_mem x.isLt⟩
      left_inv := fun d ↦ Subtype.ext (by simp)
      right_inv := fun x ↦
        Fin.ext (coarseList_idxOf_getElem (nodup_coarseNodeList hrep.nodup isC comp) x) }

private lemma buildCoarseNodeEquiv_symm_compact
    {z : Fin (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1])).length}
    {b : Fin k}
    (hz : (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1]))[z] =
      .compact b) :
    ∃ hb, (buildCoarseNodeEquiv r d' e hrep hcomp).symm z = .compact (e.symm b) hb := by
  have hb := (hcomp b).mp ((mem_coarseNodeList_compact _ _ _ _).mp (hz ▸ List.getElem_mem z.isLt))
  refine ⟨hb, (buildCoarseNodeEquiv r d' e hrep hcomp).symm_apply_eq.mpr (Fin.ext ?_)⟩
  dsimp only [buildCoarseNodeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [e.apply_symm_apply, ← hz, coarseList_idxOf_getElem (nodup_coarseNodeList hrep.nodup isC _)]

private lemma buildCoarseNodeEquiv_symm_wide
    {z : Fin (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1])).length}
    {c : Fin k}
    (hz : (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1]))[z] =
      .wideComp c) :
    ∃ hc : isC c = false, (buildCoarseNodeEquiv r d' e hrep hcomp).symm z = .wideComp
      (((blockTree G r).induce {B | IsWideBlock G r d' B}).connectedComponentMk
        ⟨e.symm c, (isWideBlock_symm_iff r d' e hcomp c).mpr hc⟩) := by
  have h1 := (computeWideComps_spec hrep isC 0).1
  have hcc := (mem_coarseNodeList_wideComp _ _ _ _).mp (hz ▸ List.getElem_mem z.isLt)
  have hc_f := (h1 c).mp (by simp [hcc])
  refine ⟨hc_f, (buildCoarseNodeEquiv r d' e hrep hcomp).symm_apply_eq.mpr (Fin.ext ?_)⟩
  have hget : ((computeWideComps tAdj isC 0).1[(e (e.symm c)).1]).get
      ((h1 _).mpr (by rw [e.apply_symm_apply]; exact hc_f)) = c :=
    Option.some.inj (by simp only [Option.some_get, e.apply_symm_apply, hcc])
  dsimp only [buildCoarseNodeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, ConnectedComponent.lift_mk]
  rw [hget, ← hz, coarseList_idxOf_getElem (nodup_coarseNodeList hrep.nodup isC _)]

private lemma buildCoarseNodeEquiv_symm_edge
    {z : Fin (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1])).length}
    {b₁ b₂ : Fin k}
    (hz : (coarseNodeList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1]))[z] =
      .edge b₁ b₂) :
    ∃ he hc, (buildCoarseNodeEquiv r d' e hrep hcomp).symm z =
      .edge s(e.symm b₁, e.symm b₂) he hc := by
  have hmem := (mem_coarseNodeList_edge _ _ _ _ _).mp (hz ▸ List.getElem_mem z.isLt)
  have hc : ∀ B ∈ s(e.symm b₁, e.symm b₂), IsCompactBlock G r d' B := fun B hB ↦ by
    rcases Sym2.mem_iff.mp hB with rfl | rfl <;>
      exact (hcomp _).mp (by first | exact hmem.2.2.1 | exact hmem.2.2.2)
  refine ⟨(hrep.mem_adj_iff b₁ b₂).mp hmem.1, hc,
    (buildCoarseNodeEquiv r d' e hrep hcomp).symm_apply_eq.mpr (Fin.ext ?_)⟩
  dsimp only [buildCoarseNodeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Sym2.lift_mk]
  rw [e.apply_symm_apply, e.apply_symm_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hmem.2.1 h, ← hz,
    coarseList_idxOf_getElem (nodup_coarseNodeList hrep.nodup isC _)]

private lemma coarseTreeAdjList_represents (hG : G.Connected) :
    (coarseTreeAdjList tAdj isC (fun w ↦ (computeWideComps tAdj isC 0).1[w.1])).Represents
      ((coarseBlockCutTree G r d').comap (buildCoarseNodeEquiv r d' e hrep hcomp).symm) := by
  classical
  obtain ⟨h1, _, h3, _⟩ := computeWideComps_spec hrep isC 0
  let comp : Fin k → Option (Fin k) := fun w ↦ (computeWideComps tAdj isC 0).1[w.1]
  set nList := coarseNodeList tAdj isC comp
  have hnd : nList.Nodup := nodup_coarseNodeList hrep.nodup isC comp
  have hT_blk : ((blockTree G r).comap e.symm).IsTree :=
    (SimpleGraph.Iso.isTree_iff (⟨e.symm, fun {a b} ↦ Iff.rfl⟩ :
      (blockTree G r).comap e.symm ≃g blockTree G r)).mpr (blockTree_isTree G hG r)
  obtain ⟨hcMap_lt, hcMap_iff⟩ := indexMapAux_slice_iff (compactNodesList isC)
    ((List.nodup_finRange k).filter _) hnd 0 .compact
    (fun a ↦ by simp [nList, mem_compactNodesList_iff]) fun i hi ↦ by
      refine ⟨by
        simp only [nList, coarseNodeList_def, List.length_append, List.length_map]; omega, ?_⟩
      simp only [nList, coarseNodeList_def, List.append_assoc, zero_add]
      rw [List.getElem_append_left (by simp only [List.length_map]; exact hi), List.getElem_map]
  obtain ⟨hwMap_lt, hwMap_iff⟩ := indexMapAux_slice_iff (wideRepNodesList comp)
    ((List.nodup_finRange k).filter _) hnd (compactNodesList isC).length .wideComp
    (fun a ↦ by simp [nList, mem_wideRepNodesList_iff]) fun i hi ↦ by
      refine ⟨by
        simp only [nList, coarseNodeList_def, List.length_append, List.length_map]; omega, ?_⟩
      simp only [nList, coarseNodeList_def]
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem_append_right (by simp only [List.length_map]; omega)]
      simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
  obtain ⟨hcEdge_prop, hcEdge_iff⟩ := nodeList_edge_index tAdj isC comp hnd
  have hcm := groupByKeyAux_spec comp (List.finRange k) (fun _ ↦ [])
    (List.nodup_finRange k) (fun _ ↦ ⟨List.nodup_nil, fun _ _ ↦ List.not_mem_nil⟩)
  have hcm_iff : ∀ c w, w ∈ groupByKeyAux comp (List.finRange k) (fun _ ↦ []) c ↔
      comp w = some c := fun c w ↦ by simpa [List.mem_finRange] using (hcm c).2 w
  rw [AdjListGraph.represents_iff]; intro x
  have hx_nd : ((coarseTreeAdjList tAdj isC comp).adj x).Nodup := by
    rw [coarseTreeAdjList_adj_def]; dsimp only
    cases hx : nList[x] with
    | compact b =>
      have hb_c := (mem_coarseNodeList_compact _ _ _ _).mp (hx ▸ List.getElem_mem x.isLt)
      refine nodup_toFinList (List.nodup_append.mpr ⟨(hcEdge_prop b).1, ?_, ?_⟩)
      · refine nodup_filterMap_of_injOn (hrep.nodup b) fun w₁ hw₁ w₂ hw₂ j hj₁ hj₂ ↦ ?_
        have hex : ∀ w j, (if !isC w then (comp w).bind (indexMapAux (wideRepNodesList comp)
              (compactNodesList isC).length (fun _ ↦ none)) else none) = some j →
            ∃ h : isC w = false, ∃ c, comp w = some c ∧
              indexMapAux (wideRepNodesList comp) (compactNodesList isC).length
                (fun _ ↦ none) c = some j := fun w j hj ↦ by
          cases h : isC w <;> simp_all [Option.bind_eq_some_iff]
        obtain ⟨h1', c₁, hc₁, hj₁'⟩ := hex w₁ j hj₁; obtain ⟨h2', c₂, hc₂, hj₂'⟩ := hex w₂ j hj₂
        have hc₁₂ := CoarseNodeDesc.wideComp.inj
          ((hwMap_lt c₁ j hj₁').2.symm.trans (hwMap_lt c₂ j hj₂').2)
        exact unique_wide_nbr_of_isTree hT_blk isC h3 hb_c h1' h2'
          ((hrep.mem_adj_iff b w₁).mp hw₁) ((hrep.mem_adj_iff b w₂).mp hw₂)
          (hc₁.trans (hc₁₂ ▸ hc₂.symm))
      · intro j₁ hj₁ j₂ hj₂ heq; subst heq
        obtain ⟨_, _, _, c, _, hc_w⟩ := (mem_cWideAdj_iff tAdj isC comp _ b j₁).mp hj₂
        obtain ⟨hlt_w, hget_w⟩ := hwMap_lt c j₁ hc_w
        obtain ⟨_, _, hget_e, _⟩ := (hcEdge_iff b ⟨j₁, hlt_w⟩).mp hj₁
        simp only [Fin.getElem_fin] at hget_e; rw [hget_w] at hget_e; cases hget_e
    | wideComp c =>
      refine nodup_toFinList (nodup_filterMap_of_injOn (nodup_wideCompactNbrs hrep hT_blk isC c)
        fun b₁ _ b₂ _ j hb₁ hb₂ ↦ CoarseNodeDesc.compact.inj
          ((hcMap_lt b₁ j hb₁).2.symm.trans (hcMap_lt b₂ j hb₂).2))
    | edge b₁ b₂ =>
      have hmem := (mem_coarseNodeList_edge _ _ _ _ _).mp (hx ▸ List.getElem_mem x.isLt)
      obtain ⟨i₁, hi₁, hci₁⟩ := List.mem_iff_getElem.mp
        ((mem_compactNodesList_iff isC).mpr hmem.2.2.1)
      obtain ⟨i₂, hi₂, hci₂⟩ := List.mem_iff_getElem.mp
        ((mem_compactNodesList_iff isC).mpr hmem.2.2.2)
      have hsc := indexMapAux_spec (compactNodesList isC) ((List.nodup_finRange k).filter _) 0
        (fun _ ↦ none) (fun _ _ ↦ rfl)
      have hm1 := (hsc b₁ i₁).mpr (Or.inr ⟨i₁, hi₁, hci₁, (zero_add i₁).symm⟩)
      have hm2 := (hsc b₂ i₂).mpr (Or.inr ⟨i₂, hi₂, hci₂, (zero_add i₂).symm⟩)
      have hj_ne : i₁ ≠ i₂ := fun heq ↦ by
        subst heq; have hbeq := CoarseNodeDesc.compact.inj
          ((hcMap_lt b₁ i₁ hm1).2.symm.trans (hcMap_lt b₂ i₁ hm2).2)
        rw [hbeq] at hmem; exact lt_irrefl _ hmem.2.1
      refine nodup_toFinList ?_; rw [hm1, hm2]; simp [hj_ne]
  refine ⟨hx_nd, fun y ↦ ?_⟩
  rw [comap_adj, coarseTreeAdjList_adj_def]; dsimp only
  cases hx : nList[x] with
  | compact b =>
    obtain ⟨hb, hnx⟩ := buildCoarseNodeEquiv_symm_compact r d' e hrep hcomp hx
    rw [hnx]; simp only [mem_toFinList_iff, List.mem_append, mem_cWideAdj_iff]
    cases hy : nList[y] with
    | compact b' =>
      obtain ⟨_, hny⟩ := buildCoarseNodeEquiv_symm_compact r d' e hrep hcomp hy
      rw [hny]; simp only [coarseBlockCutTree_not_adj_compact_compact, iff_false, not_or]
      exact ⟨(by intro he; obtain ⟨_, _, hg, _⟩ := (hcEdge_iff b y).mp he; rw [hy] at hg; cases hg),
        (by rintro ⟨_, _, _, c, _, hw⟩; have hg := (hwMap_iff c y).mp hw; rw [hy] at hg; cases hg)⟩
    | wideComp c =>
      obtain ⟨hc_f, hny⟩ := buildCoarseNodeEquiv_symm_wide r d' e hrep hcomp hy
      have hcc := (mem_coarseNodeList_wideComp _ _ _ _).mp (hy ▸ List.getElem_mem y.isLt)
      rw [hny, compact_wide_adj_iff r d' e hrep hcomp hb hc_f hcc]
      refine ⟨?_, fun ⟨w, hw_f, hcw, hw_adj⟩ ↦
          Or.inr ⟨w, hw_adj, hw_f, c, hcw, (hwMap_iff c y).mpr hy⟩⟩
      rintro (hy_e | ⟨w, hw_adj, hw_f, c', hcw, hwc⟩)
      · obtain ⟨_, _, hg, _⟩ := (hcEdge_iff b y).mp hy_e; rw [hy] at hg; cases hg
      · obtain rfl : c' = c :=
          CoarseNodeDesc.wideComp.inj (((hwMap_iff c' y).mp hwc).symm.trans hy)
        exact ⟨w, hw_f, hcw, hw_adj⟩
    | edge b₁ b₂ =>
      obtain ⟨_, _, hny⟩ := buildCoarseNodeEquiv_symm_edge r d' e hrep hcomp hy
      rw [hny]; simp only [coarseBlockCutTree_adj_compact_edge, Sym2.mem_iff]
      refine ⟨?_, fun hor ↦ Or.inl ((hcEdge_iff b y).mpr ⟨b₁, b₂, hy,
        hor.imp (fun h ↦ (e.symm.injective h).symm) (fun h ↦ (e.symm.injective h).symm)⟩)⟩
      rintro (hy_e | ⟨_, _, _, c, _, hwc⟩)
      · obtain ⟨_, _, hg, hor⟩ := (hcEdge_iff b y).mp hy_e
        rw [hy] at hg; obtain ⟨rfl, rfl⟩ := CoarseNodeDesc.edge.inj hg
        rcases hor with rfl | rfl <;> simp
      · have hg := (hwMap_iff c y).mp hwc; rw [hy] at hg; cases hg
  | wideComp c =>
    obtain ⟨hc_f, hnx⟩ := buildCoarseNodeEquiv_symm_wide r d' e hrep hcomp hx
    have hcc := (mem_coarseNodeList_wideComp _ _ _ _).mp (hx ▸ List.getElem_mem x.isLt)
    rw [hnx]; simp only [mem_toFinList_iff]
    cases hy : nList[y] with
    | compact b =>
      obtain ⟨hb, hny⟩ := buildCoarseNodeEquiv_symm_compact r d' e hrep hcomp hy
      have hb_c := (mem_coarseNodeList_compact _ _ _ _).mp (hy ▸ List.getElem_mem y.isLt)
      rw [hny, adj_comm, compact_wide_adj_iff r d' e hrep hcomp hb hc_f hcc]
      simp only [List.mem_filterMap, List.mem_flatMap, List.mem_filter]
      refine ⟨fun ⟨b', ⟨w, hcw, hw_adj, _⟩, hbc⟩ ↦ ?_, fun ⟨w, _, hcw, hw_adj⟩ ↦ ⟨b,
        ⟨w, (hcm_iff c w).mpr hcw,
          (hrep.mem_adj_iff w b).mpr ((hrep.mem_adj_iff b w).mp hw_adj).symm, hb_c⟩,
        (hcMap_iff b y).mpr hy⟩⟩
      have hb' : b' = b := CoarseNodeDesc.compact.inj (((hcMap_iff b' y).mp hbc).symm.trans hy)
      rw [hb'] at hw_adj
      have hcw' : (computeWideComps tAdj isC 0).1[w.1] = some c := (hcm_iff c w).mp hcw
      exact ⟨w, (h1 w).mp (Option.isSome_iff_exists.mpr ⟨c, hcw'⟩), hcw',
        (hrep.mem_adj_iff b w).mpr ((hrep.mem_adj_iff w b).mp hw_adj).symm⟩
    | wideComp _ | edge _ _ =>
      first
      | (obtain ⟨_, hny⟩ := buildCoarseNodeEquiv_symm_wide r d' e hrep hcomp hy
         rw [hny]; simp only [coarseBlockCutTree_not_adj_wideComp_wideComp, iff_false,
           List.mem_filterMap, not_exists, not_and])
      | (obtain ⟨_, _, hny⟩ := buildCoarseNodeEquiv_symm_edge r d' e hrep hcomp hy
         rw [hny]; simp only [coarseBlockCutTree_not_adj_wideComp_edge, iff_false,
           List.mem_filterMap, not_exists, not_and])
      intro b' _ hbc; have := (hcMap_iff b' y).mp hbc; rw [hy] at this; cases this
  | edge b₁ b₂ =>
    obtain ⟨_, _, hnx⟩ := buildCoarseNodeEquiv_symm_edge r d' e hrep hcomp hx
    rw [hnx]; simp only [mem_toFinList_iff, List.mem_append]
    have hmem := (mem_coarseNodeList_edge _ _ _ _ _).mp (hx ▸ List.getElem_mem x.isLt)
    have hc_iff : ∀ b₀, isC b₀ = true →
        ∀ z : Fin (coarseNodeList tAdj isC comp).length,
        z.1 ∈ (match indexMapAux (compactNodesList isC) 0 (fun _ ↦ none) b₀ with
          | some i => [i] | none => []) ↔ nList[z] = .compact b₀ := fun b₀ hb₀ z ↦ by
      obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp ((mem_compactNodesList_iff isC).mpr hb₀)
      have hm := (indexMapAux_spec (compactNodesList isC) ((List.nodup_finRange k).filter _) 0
        (fun _ ↦ none) (fun _ _ ↦ rfl) b₀ i).mpr (Or.inr ⟨i, hi, hci, (zero_add i).symm⟩)
      rw [hm, List.mem_singleton]
      exact ⟨fun heq ↦ by simp only [Fin.getElem_fin, heq]; exact (hcMap_lt b₀ i hm).2,
        fun hz ↦ (Option.some.inj (hm.symm.trans ((hcMap_iff b₀ z).mpr hz))).symm⟩
    erw [hc_iff b₁ hmem.2.2.1 y, hc_iff b₂ hmem.2.2.2 y]
    cases hy : nList[y] with
    | compact b =>
      obtain ⟨_, hny⟩ := buildCoarseNodeEquiv_symm_compact r d' e hrep hcomp hy
      rw [hny]; simp only [coarseBlockCutTree_adj_edge_compact, Sym2.mem_iff]
      simp only [CoarseNodeDesc.compact.injEq, e.symm.injective.eq_iff, eq_comm]
    | wideComp _ =>
      obtain ⟨_, hny⟩ := buildCoarseNodeEquiv_symm_wide r d' e hrep hcomp hy
      rw [hny]; simp
    | edge _ _ =>
      obtain ⟨_, _, hny⟩ := buildCoarseNodeEquiv_symm_edge r d' e hrep hcomp hy
      rw [hny]; simp

end CoarseEquivSection

private lemma coarseBlockBags_sum_le {k : ℕ} (tAdj : AdjListGraph k) (isC : Fin k → Bool)
    (comp : Fin k → Option (Fin k))
    (hcw : (compactNodesList isC).length + (wideRepNodesList comp).length ≤ k)
    (he : (edgePairNodesList tAdj isC).length ≤ ∑ b : Fin k, (tAdj.adj b).length)
    (hadj : ∑ b : Fin k, (tAdj.adj b).length ≤ 2 * k) :
    ∑ x : Fin (coarseNodeList tAdj isC comp).length,
      (coarseBlockBags tAdj isC comp x).length ≤ 8 * k := by
  let compMembers := groupByKeyAux comp (List.finRange k) (fun _ ↦ [])
  let descLen : CoarseNodeDesc k → ℕ
    | .compact _ => 1
    | .wideComp c => (compMembers c).length +
        ((compMembers c).flatMap fun w ↦ (tAdj.adj w).filter isC).length
    | .edge _ _ => 2
  have hsum_eq : ∑ x : Fin (coarseNodeList tAdj isC comp).length,
      (coarseBlockBags tAdj isC comp x).length =
      ((coarseNodeList tAdj isC comp).map descLen).sum := by
    have h1' : ∑ x : Fin (coarseNodeList tAdj isC comp).length,
        descLen (coarseNodeList tAdj isC comp)[x] =
        ((coarseNodeList tAdj isC comp).map descLen).sum := by
      rw [Fin.sum_univ_def]; congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [← h1']; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coarseBlockBags_def]; dsimp only
    cases (coarseNodeList tAdj isC comp)[x] <;> simp [descLen, compMembers]
  have hm1 := groupByKeyAux_sum_map comp (fun _ ↦ 1) (List.finRange k) (fun _ ↦ [])
  have hm2 := groupByKeyAux_sum_map comp (fun w ↦ (tAdj.adj w).length)
    (List.finRange k) (fun _ ↦ [])
  simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_one,
    List.map_nil, List.sum_nil, Finset.sum_const_zero, zero_add] at hm1 hm2
  have hwnbr_sum : ∑ c : Fin k, ((compMembers c).flatMap fun w ↦ (tAdj.adj w).filter isC).length ≤
      ∑ w : Fin k, (tAdj.adj w).length := by
    calc ∑ c : Fin k, ((compMembers c).flatMap fun w ↦ (tAdj.adj w).filter isC).length
        ≤ ∑ c : Fin k, ((compMembers c).map fun w ↦ (tAdj.adj w).length).sum :=
            Finset.sum_le_sum fun c _ ↦ by
              rw [List.length_flatMap]; exact List.sum_le_sum fun _ _ ↦ List.length_filter_le _ _
      _ ≤ ((List.finRange k).map fun w ↦ (tAdj.adj w).length).sum := hm2
      _ = ∑ w : Fin k, (tAdj.adj w).length :=
            (Fin.sum_univ_def (fun w : Fin k ↦ (tAdj.adj w).length)).symm
  have hw_sum : ((wideRepNodesList comp).map fun c ↦ descLen (.wideComp c)).sum ≤
      k + ∑ w : Fin k, (tAdj.adj w).length := by
    have hnd_w : (wideRepNodesList comp).Nodup := (List.nodup_finRange k).filter _
    calc ((wideRepNodesList comp).map fun c ↦ descLen (.wideComp c)).sum
        = ∑ c ∈ (wideRepNodesList comp).toFinset, descLen (.wideComp c) := by
            rw [Finset.sum_eq_multiset_sum, List.toFinset_val, hnd_w.dedup,
              Multiset.map_coe, Multiset.sum_coe]
      _ ≤ ∑ c : Fin k, descLen (.wideComp c) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ c : Fin k, (compMembers c).length + ∑ c : Fin k,
            ((compMembers c).flatMap fun w ↦ (tAdj.adj w).filter isC).length :=
            Finset.sum_add_distrib
      _ ≤ k + ∑ w : Fin k, (tAdj.adj w).length :=
            add_le_add (by simpa [compMembers] using hm1) hwnbr_sum
  have hn_split : ((coarseNodeList tAdj isC comp).map descLen).sum =
      (compactNodesList isC).length +
        ((wideRepNodesList comp).map fun c ↦ descLen (.wideComp c)).sum +
        2 * (edgePairNodesList tAdj isC).length := by
    simp only [coarseNodeList_def, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, descLen, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]; ring
  rw [hsum_eq, hn_split]; omega

/-- Correctness, tree isomorphism, bag equality, node count (`≤ 3 * n`), and linear Phase 4
instrumented step-count bound (`≤ 75 * n`) for `buildCoarseDecomp`. -/
theorem buildCoarseDecomp_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (r : Fin n) (d' : ℕ) {data : ComputableBlockData n}
    (e : Block G r ≃ Fin data.numBlocks)
    (hidx : ∀ u : Fin n, e (blockOf G r u) = data.blockIdx u)
    (hrep : data.blockTreeAdj.Represents ((blockTree G r).comap e.symm))
    (hcomp : ∀ b : Fin data.numBlocks,
      data.isCompact b = true ↔ IsCompactBlock G r d' (e.symm b))
    (hnum : data.numBlocks ≤ n) :
    let decomp := buildCoarseDecomp data
    let T_comp := adjListToSimpleGraph decomp.treeAdj
    ∃ eNode : CoarseBlockCutNode G r d' ≃ Fin decomp.numNodes,
      decomp.treeAdj.Represents ((coarseBlockCutTree G r d').comap eNode.symm) ∧
      T_comp = (coarseBlockCutTree G r d').comap eNode.symm ∧
      (∀ x : Fin decomp.numNodes,
        {v : Fin n | v ∈ decomp.bags x} = coarseBlockCutBag G r d' (eNode.symm x)) ∧
      decomp.numNodes ≤ 3 * n ∧
      decomp.treeBuildSteps ≤ 75 * n ∧
      decomp.steps ≤ data.steps + 75 * n + (5 * n + 11 * n + 3 * (n * n)) := by
  classical
  dsimp only [buildCoarseDecomp]
  set tAdj := data.blockTreeAdj; set isC := data.isCompact
  set g := buildCoarseGraphAndBlockBags tAdj isC
  let comp : Fin data.numBlocks → Option (Fin data.numBlocks) :=
    fun w ↦ (computeWideComps tAdj isC 0).1[w.1]
  obtain ⟨hn_eq, htree_eq, hbag_eq⟩ := coarseGraphData_eq tAdj isC
  set nList := coarseNodeList tAdj isC comp
  set cTree := coarseTreeAdjList tAdj isC comp; set bBags := coarseBlockBags tAdj isC comp
  set bVertsRes := groupByKeyVec (fun v : Fin n ↦ some (data.blockIdx v)) (List.finRange n) 0
  let bVerts := groupByKeyAux (fun v : Fin n ↦ some (data.blockIdx v)) (List.finRange n)
    (fun _ ↦ [])
  have hbv_eq : ∀ b : Fin data.numBlocks, bVertsRes.1[b.1] = bVerts b :=
    (groupByKeyVec_spec _ _ 0).1
  set vBagsRes := tabulateVec (fun x : Fin g.nodes.length ↦
    flatMapSteps (fun b : Fin data.numBlocks ↦ bVertsRes.1[b.1]) (g.blockBags[x.1]) 0)
    bVertsRes.2
  have hvBags_eq : ∀ x : Fin g.nodes.length, vBagsRes.1[x.1] =
      (bBags (x.cast (congrArg List.length hn_eq))).flatMap bVerts := fun x ↦ by
    dsimp only [vBagsRes]
    rw [tabulateVec_get, (flatMapSteps_spec _ _ 0).1, hbag_eq x]
    congr 1; funext b; exact hbv_eq b
  have hT_blk : ((blockTree G r).comap e.symm).IsTree :=
    (SimpleGraph.Iso.isTree_iff (⟨e.symm, fun {a b} ↦ Iff.rfl⟩ :
      (blockTree G r).comap e.symm ≃g blockTree G r)).mpr (blockTree_isTree G hG r)
  have h1 := (computeWideComps_spec hrep isC 0).1
  have hadj_sum : ∑ b : Fin data.numBlocks, (tAdj.adj b).length = 2 * (data.numBlocks - 1) :=
    hrep.sum_adj_length_of_isTree hT_blk
  have hadj_le : ∑ b : Fin data.numBlocks, (tAdj.adj b).length ≤ 2 * data.numBlocks := by omega
  let eCast : Fin nList.length ≃ Fin g.nodes.length :=
    Fin.castOrderIso (congrArg List.length hn_eq).symm |>.toEquiv
  let eNode : CoarseBlockCutNode G r d' ≃ Fin g.nodes.length :=
    (buildCoarseNodeEquiv r d' e hrep hcomp).trans eCast
  have heNode_symm : ∀ x : Fin g.nodes.length, eNode.symm x =
      (buildCoarseNodeEquiv r d' e hrep hcomp).symm (x.cast (congrArg List.length hn_eq)) :=
    fun _ ↦ rfl
  have hcTree_rep0 := coarseTreeAdjList_represents r d' e hrep hcomp hG
  have hcTree_rep : g.treeAdj.Represents ((coarseBlockCutTree G r d').comap eNode.symm) := by
    rw [AdjListGraph.represents_iff] at hcTree_rep0 ⊢
    intro x
    have hcx := hcTree_rep0 (x.cast (congrArg List.length hn_eq))
    rw [htree_eq x]
    have hcast_inj : Function.Injective (Fin.cast (congrArg List.length hn_eq).symm) :=
      Fin.cast_injective _
    refine ⟨hcx.1.map hcast_inj, fun y ↦ ?_⟩
    change ((y.cast (congrArg List.length hn_eq)).cast (congrArg List.length hn_eq).symm ∈ _) ↔ _
    rw [List.mem_map_of_injective hcast_inj]
    simpa [comap_adj, heNode_symm] using hcx.2 (y.cast (congrArg List.length hn_eq))
  have hT_comp : adjListToSimpleGraph g.treeAdj = (coarseBlockCutTree G r d').comap eNode.symm :=
    adjListToSimpleGraph_eq_of_represents hcTree_rep
  have hcm := groupByKeyAux_spec comp (List.finRange data.numBlocks) (fun _ ↦ [])
    (List.nodup_finRange data.numBlocks) (fun _ ↦ ⟨List.nodup_nil, fun _ _ ↦ List.not_mem_nil⟩)
  have hcm_iff : ∀ c w, w ∈ groupByKeyAux comp (List.finRange data.numBlocks) (fun _ ↦ []) c ↔
      comp w = some c := fun c w ↦ by simpa [List.mem_finRange] using (hcm c).2 w
  have hbv := groupByKeyAux_spec (fun v : Fin n ↦ some (data.blockIdx v)) (List.finRange n)
    (fun _ ↦ []) (List.nodup_finRange n) (fun _ ↦ ⟨List.nodup_nil, fun _ _ ↦ List.not_mem_nil⟩)
  have hbv_iff : ∀ (b : Fin data.numBlocks) (v : Fin n),
      v ∈ bVerts b ↔ v ∈ blockSupport G r (e.symm b) := fun b v ↦ by
    have hv := (hbv b).2 v
    simp only [List.not_mem_nil, List.mem_finRange, true_and, false_or, Option.some.injEq] at hv
    rw [hv, mem_blockSupport_iff, ← hidx v]
    exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  have hbags : ∀ x : Fin g.nodes.length,
      {v : Fin n | v ∈ vBagsRes.1[x.1]} = coarseBlockCutBag G r d' (eNode.symm x) := fun x ↦ by
    ext v; simp only [Set.mem_ofPred_eq, hvBags_eq x, List.mem_flatMap, hbv_iff, heNode_symm]
    set x' := x.cast (congrArg List.length hn_eq)
    dsimp only [bBags]; rw [coarseBlockBags_def]; dsimp only
    cases hx : nList[x'] with
    | compact b =>
      obtain ⟨_, hnx⟩ := buildCoarseNodeEquiv_symm_compact r d' e hrep hcomp hx
      rw [hnx, coarseBlockCutBag_compact]; simp
    | edge b₁ b₂ =>
      obtain ⟨_, _, hnx⟩ := buildCoarseNodeEquiv_symm_edge r d' e hrep hcomp hx
      rw [hnx, coarseBlockCutBag_edge]; simp [Sym2.mem_iff]
    | wideComp c =>
      obtain ⟨hc_f, hnx⟩ := buildCoarseNodeEquiv_symm_wide r d' e hrep hcomp hx; rw [hnx]
      have hcc := (mem_coarseNodeList_wideComp _ _ _ _).mp (hx ▸ List.getElem_mem x'.isLt)
      simp only [List.mem_append, List.mem_flatMap, List.mem_filter, hcm_iff,
        coarseBlockCutBag_wideComp, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨b, (hcb | ⟨w, hcw, hwb, hb_c⟩), hv⟩
        · have hb_w := (isWideBlock_symm_iff r d' e hcomp b).mpr
            ((h1 b).mp (Option.isSome_iff_exists.mpr ⟨c, hcb⟩))
          exact Or.inl ⟨e.symm b, ⟨hb_w, (wideComp_eq_iff r d' e hrep hcomp hc_f hcc hb_w).mpr
            (by simpa [e.apply_symm_apply] using hcb)⟩, hv⟩
        · have hw_w := (isWideBlock_symm_iff r d' e hcomp w).mpr
            ((h1 w).mp (Option.isSome_iff_exists.mpr ⟨c, hcw⟩))
          exact Or.inr ⟨e.symm b, ⟨(hcomp b).mp hb_c, e.symm w, hw_w,
            (wideComp_eq_iff r d' e hrep hcomp hc_f hcc hw_w).mpr
              (by simpa [e.apply_symm_apply] using hcw),
            ((hrep.mem_adj_iff w b).mp hwb).symm⟩, hv⟩
      · rintro (⟨B, ⟨hB, hCB⟩, hv⟩ | ⟨B, ⟨_, B', hB', hCB', hadj⟩, hv⟩)
        · exact ⟨e B, Or.inl ((wideComp_eq_iff r d' e hrep hcomp hc_f hcc hB).mp hCB),
            by rwa [e.symm_apply_apply]⟩
        · have hadj_fin : e B ∈ tAdj.adj (e B') := by
            rw [hrep.mem_adj_iff]; change (blockTree G r).Adj (e.symm (e B')) (e.symm (e B))
            rw [e.symm_apply_apply, e.symm_apply_apply]; exact hadj.symm
          exact ⟨e B, Or.inr ⟨e B', (wideComp_eq_iff r d' e hrep hcomp hc_f hcc hB').mp hCB',
            hadj_fin, (hcomp (e B)).mpr (by rwa [e.symm_apply_apply])⟩,
            by rwa [e.symm_apply_apply]⟩
  have hcw_le : (compactNodesList isC).length + (wideRepNodesList comp).length ≤
      data.numBlocks := by
    have hc_nd : (compactNodesList isC).Nodup := (List.nodup_finRange data.numBlocks).filter _
    have hw_nd : (wideRepNodesList comp).Nodup := (List.nodup_finRange data.numBlocks).filter _
    have hdisj : Disjoint (compactNodesList isC).toFinset (wideRepNodesList comp).toFinset :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [List.mem_toFinset, mem_compactNodesList_iff,
          mem_wideRepNodesList_iff] at hz1 hz2
        have := (h1 z).mp (Option.isSome_iff_exists.mpr ⟨z, hz2⟩); rw [hz1] at this; simp at this
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [List.toFinset_card_of_nodup hc_nd, List.toFinset_card_of_nodup hw_nd] at hcard
    have huniv : ((compactNodesList isC).toFinset ∪ (wideRepNodesList comp).toFinset).card ≤
        data.numBlocks := (Finset.card_le_univ _).trans_eq (Fintype.card_fin data.numBlocks)
    omega
  have heList_le : (edgePairNodesList tAdj isC).length ≤
      ∑ b : Fin data.numBlocks, (tAdj.adj b).length :=
    edgePairNodesList_length_le tAdj isC
  have hnList_le_k : nList.length ≤ 3 * data.numBlocks := by
    dsimp only [nList]; simp only [coarseNodeList_def, List.length_append, List.length_map]
    omega
  have hg_len : g.nodes.length = nList.length := congrArg List.length hn_eq
  have hnList_le : g.nodes.length ≤ 3 * n := hg_len ▸ hnList_le_k.trans (Nat.mul_le_mul_left 3 hnum)
  have hg_steps : g.steps ≤ 75 * n :=
    (buildCoarseGraphAndBlockBags_steps_le hrep hT_blk isC).trans (Nat.mul_le_mul_left 75 hnum)
  have hbBags_sum : ∑ x : Fin g.nodes.length, (g.blockBags[x.1]).length ≤ 8 * data.numBlocks := by
    have hsum_cast : ∑ x : Fin g.nodes.length, (g.blockBags[x.1]).length =
        ∑ x : Fin nList.length, (bBags x).length :=
      Fintype.sum_equiv eCast.symm _ _ fun x ↦ congrArg List.length (hbag_eq x)
    rw [hsum_cast]
    exact coarseBlockBags_sum_le tAdj isC comp hcw_le heList_le hadj_le
  have hvBags_len : ∀ x : Fin g.nodes.length, (vBagsRes.1[x.1]).length ≤ n := fun x ↦ by
    have hnd_bb := nodup_coarseBlockBags hrep hT_blk isC (x.cast (congrArg List.length hn_eq))
    have hnd_vb : (vBagsRes.1[x.1]).Nodup := by
      rw [hvBags_eq x, List.nodup_flatMap]
      refine ⟨fun b _ ↦ (hbv b).1, hnd_bb.pairwise_of_forall_ne fun b₁ _ b₂ _ hne v hv₁ hv₂ ↦ ?_⟩
      have h1' := ((hbv b₁).2 v).mp hv₁ |>.elim (False.elim ∘ List.not_mem_nil) And.right
      have h2' := ((hbv b₂).2 v).mp hv₂ |>.elim (False.elim ∘ List.not_mem_nil) And.right
      exact hne (Option.some.inj (h1'.symm.trans h2'))
    rw [← List.toFinset_card_of_nodup hnd_vb]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hvBags_sum : ∑ x : Fin g.nodes.length, (vBagsRes.1[x.1]).length ≤ 3 * (n * n) := by
    calc ∑ x : Fin g.nodes.length, (vBagsRes.1[x.1]).length
        ≤ ∑ _x : Fin g.nodes.length, n := Finset.sum_le_sum fun x _ ↦ hvBags_len x
      _ = g.nodes.length * n := by simp
      _ ≤ (3 * n) * n := Nat.mul_le_mul_right n hnList_le
      _ = 3 * (n * n) := by ring
  have hvb_sum : vBagsRes.2 ≤ 5 * n + 11 * n + 3 * (n * n) := by
    have hbv_steps : bVertsRes.2 = data.numBlocks + n := by
      dsimp only [bVertsRes]; rw [(groupByKeyVec_spec _ _ 0).2, List.length_finRange, zero_add]
    have hv_steps : vBagsRes.2 = bVertsRes.2 + g.nodes.length +
        ∑ x : Fin g.nodes.length, (g.blockBags[x.1]).length +
        ∑ x : Fin g.nodes.length, (vBagsRes.1[x.1]).length := by
      conv_lhs => dsimp only [vBagsRes]; rw [tabulateVec_steps]
      have hpt : ∀ x : Fin g.nodes.length,
          1 + (flatMapSteps (fun b : Fin data.numBlocks ↦ bVertsRes.1[b.1])
            (g.blockBags[x.1]) 0).2 =
          1 + (g.blockBags[x.1]).length + (vBagsRes.1[x.1]).length := fun x ↦ by
        have hfm := flatMapSteps_spec (fun b : Fin data.numBlocks ↦ bVertsRes.1[b.1])
          (g.blockBags[x.1]) 0
        have hvx : vBagsRes.1[x.1] = (g.blockBags[x.1]).flatMap (fun b ↦ bVertsRes.1[b.1]) := by
          dsimp only [vBagsRes]; rw [tabulateVec_get, hfm.1]
        rw [hfm.2, zero_add, hvx]; omega
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]; omega
    omega
  exact ⟨eNode, hcTree_rep, hT_comp, hbags, hnList_le, hg_steps,
    add_le_add (add_le_add le_rfl hg_steps) hvb_sum⟩

end CoarseDecompSpec

/-! ### 4. Main Algorithmic Theorems and Concrete Witness -/

section MainAlgorithmTheorems

/-- Computable algorithmic realization of the `d`-coarse block-cut tree decomposition: given an
adjacency-list representation `A` of a connected graph `G` on
`Fin n`, root `r`, and parameter `d : ℕ`, `coarseBlockCutDecompAlgo A r d` outputs a valid tree
decomposition isomorphic to `(coarseBlockCutTree G r d, coarseBlockCutBag G r d)` with adhesion
weak diameter at most `d`, Phase 4 instrumented tree-and-block-bag time `≤ 75 * n`, and total
instrumented time `≤ 117 * (n * (n + G.edgeFinset.card))`. -/
theorem obs_algo {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)} [Fintype G.edgeSet]
    (hA : A.Represents G) (hG : G.Connected) (r : Fin n) (d : ℕ) :
    let decomp := coarseBlockCutDecompAlgo A r d
    let T_comp := adjListToSimpleGraph decomp.treeAdj
    ∃ eNode : CoarseBlockCutNode G r d ≃ Fin decomp.numNodes,
      decomp.treeAdj.Represents T_comp ∧
      T_comp = (coarseBlockCutTree G r d).comap eNode.symm ∧
      (∀ x : Fin decomp.numNodes,
        {v : Fin n | v ∈ decomp.bags x} = coarseBlockCutBag G r d (eNode.symm x)) ∧
      G.IsTreeDecomposition T_comp (fun x ↦ {v : Fin n | v ∈ decomp.bags x}) ∧
      (∀ ⦃x y : Fin decomp.numNodes⦄, T_comp.Adj x y →
        weakEdiam G (adhesionSet (fun z ↦ {v : Fin n | v ∈ decomp.bags z}) s(x, y)) ≤ d) ∧
      decomp.numNodes ≤ 3 * n ∧
      decomp.treeBuildSteps ≤ 75 * n ∧
      decomp.steps ≤ 117 * (n * (n + G.edgeFinset.card)) := by
  dsimp only [coarseBlockCutDecompAlgo]
  obtain ⟨e, hidx, _, hrep, hcomp, hnum, hdata_steps⟩ := computeBlockData_spec hA hG r d
  obtain ⟨eNode, hcTree_rep, hT_comp, hbags, hnodes, htree_steps, htotal_steps⟩ :=
    buildCoarseDecomp_spec hG r d e hidx hrep hcomp hnum
  have hvalid := obs_valid_decomposition G hG r d
  have hbag_eq : (fun x ↦
      {v : Fin n | v ∈ (buildCoarseDecomp (computeBlockData A r d)).bags x}) =
      coarseBlockCutBag G r d ∘ eNode.symm := funext hbags
  let hiso : adjListToSimpleGraph (buildCoarseDecomp (computeBlockData A r d)).treeAdj ≃g
      coarseBlockCutTree G r d :=
    { toEquiv := eNode.symm, map_rel_iff' := by rw [hT_comp]; intro _ _; rfl }
  have htd : G.IsTreeDecomposition
      (adjListToSimpleGraph (buildCoarseDecomp (computeBlockData A r d)).treeAdj)
      (fun x ↦ {v : Fin n | v ∈ (buildCoarseDecomp (computeBlockData A r d)).bags x}) := by
    rw [hbag_eq]; exact hvalid.1.comap_treeIso hiso
  have hadh : ∀ ⦃x y : Fin (buildCoarseDecomp (computeBlockData A r d)).numNodes⦄,
      (adjListToSimpleGraph (buildCoarseDecomp (computeBlockData A r d)).treeAdj).Adj x y →
      weakEdiam G (adhesionSet (fun z ↦
        {v : Fin n | v ∈ (buildCoarseDecomp (computeBlockData A r d)).bags z}) s(x, y)) ≤ d := by
    intro x y hxy; rw [hT_comp, comap_adj] at hxy
    have heq : adhesionSet (fun z ↦
        {v : Fin n | v ∈ (buildCoarseDecomp (computeBlockData A r d)).bags z}) s(x, y) =
        adhesionSet (coarseBlockCutBag G r d) s(eNode.symm x, eNode.symm y) := by
      rw [adhesionSet_mk, adhesionSet_mk, hbags, hbags]
    rw [heq]; exact hvalid.2 hxy
  have hnpos : 0 < n := r.pos
  have hn_le_sq : n ≤ n * n := Nat.le_mul_of_pos_right n hnpos
  have hsq_le_m : n * n ≤ n * (n + G.edgeFinset.card) :=
    Nat.mul_le_mul_left n (Nat.le_add_right n _)
  exact ⟨eNode, by rwa [hT_comp], hT_comp, hbags, htd, hadh, hnodes, htree_steps, by omega⟩

/-- Full algorithmic coarse block-cut tree theorem: for every connected graph `G` on `Fin n`
represented by `A`, root `r`, and `0 < d`, `coarseBlockCutAlgo A r d` computes in
`≤ 117 * (n * (n + G.edgeFinset.card))` instrumented steps a valid tree decomposition whose
adhesion sets have extended weak diameter at most `3 * d + 2` and in which no two vertices sharing
a bag can be separated by a set `S` with `weakEdiam G S ≤ d` and
`(d + 1 : ℕ∞) < G.edistSets S {u, v}`. -/
theorem thm_block_cut_tree_algo {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [Fintype G.edgeSet] (hA : A.Represents G) (hG : G.Connected) (r : Fin n) {d : ℕ}
    (hd : 0 < d) :
    let decomp := coarseBlockCutAlgo A r d
    let T_comp := adjListToSimpleGraph decomp.treeAdj
    G.IsTreeDecomposition T_comp (fun x ↦ {v : Fin n | v ∈ decomp.bags x}) ∧
    (∀ ⦃x y : Fin decomp.numNodes⦄, T_comp.Adj x y →
      weakEdiam G (adhesionSet (fun z ↦ {v : Fin n | v ∈ decomp.bags z}) s(x, y)) ≤ 3 * d + 2) ∧
    (∀ ⦃x : Fin decomp.numNodes⦄ ⦃u v : Fin n⦄,
      u ∈ decomp.bags x → v ∈ decomp.bags x →
      ¬ ∃ S : Set (Fin n), weakEdiam G S ≤ d ∧ (d + 1 : ℕ∞) < G.edistSets S {u, v} ∧
        G.Separates S u v) ∧
    decomp.numNodes ≤ 3 * n ∧
    decomp.treeBuildSteps ≤ 75 * n ∧
    decomp.steps ≤ 117 * (n * (n + G.edgeFinset.card)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only [coarseBlockCutAlgo]
  obtain ⟨eNode, _, _, hbags, htd, hadh, hnodes, htree_steps, hsteps⟩ :=
    obs_algo hA hG r (3 * (k + 1) + 2)
  have hcast : ((3 * (k + 1) + 2 : ℕ) : ℕ∞) = 3 * ↑(k + 1) + 2 := by push_cast; ring
  refine ⟨htd, fun x y hxy ↦ hcast ▸ hadh hxy, fun x u v hu hv ↦ ?_, hnodes, htree_steps, hsteps⟩
  have hu' : u ∈ coarseBlockCutBag G r (3 * (k + 1) + 2) (eNode.symm x) := by
    rw [← hbags x]; exact hu
  have hv' : v ∈ coarseBlockCutBag G r (3 * (k + 1) + 2) (eNode.symm x) := by
    rw [← hbags x]; exact hv
  exact coarseBlockCutTree_not_separates G hG r (k + 1) hu' hv'

/-- Concrete computable witness evaluating `coarseBlockCutAlgo` on `pathGraphAdjList 6` from
root `0` at scale `d = 1`: produces an `11`-node coarse block-cut tree decomposition of
`pathGraph 6` satisfying all invariants of `thm_block_cut_tree_algo`. -/
theorem pathGraph_six_coarseBlockCutAlgo_witness :
    let decomp := coarseBlockCutAlgo (pathGraphAdjList 6) 0 1
    let T_comp := adjListToSimpleGraph decomp.treeAdj
    decomp.numNodes = 11 ∧
    (pathGraph 6).IsTreeDecomposition T_comp (fun x ↦ {v : Fin 6 | v ∈ decomp.bags x}) ∧
    (∀ ⦃x y : Fin decomp.numNodes⦄, T_comp.Adj x y →
      weakEdiam (pathGraph 6)
        (adhesionSet (fun z ↦ {v : Fin 6 | v ∈ decomp.bags z}) s(x, y)) ≤ 5) ∧
    (∀ ⦃x : Fin decomp.numNodes⦄ ⦃u v : Fin 6⦄,
      u ∈ decomp.bags x → v ∈ decomp.bags x →
      ¬ ∃ S : Set (Fin 6), weakEdiam (pathGraph 6) S ≤ 1 ∧
        (2 : ℕ∞) < (pathGraph 6).edistSets S {u, v} ∧ (pathGraph 6).Separates S u v) ∧
    decomp.treeBuildSteps ≤ 75 * 6 ∧
    decomp.steps ≤ 117 * (6 * (6 + (pathGraph 6).edgeFinset.card)) := by
  have htree := isTree_pathGraph_add_one 5
  have hmain := thm_block_cut_tree_algo (represents_pathGraphAdjList 6) htree.connected 0
    (d := 1) (by decide)
  exact ⟨by decide, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

end MainAlgorithmTheorems

end Papers.arxiv_2607_07111
