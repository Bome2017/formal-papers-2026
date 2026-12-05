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

public import Papers.arxiv_2607_07111.WideComponents

/-!
# Coarse Node Indexing, Tree Adjacency, and Block Bags

This module defines the computable coarse tree node descriptors, linear-time index maps, edge
bucket builders, and graph conversion utilities for Phase 4 of the coarse block-cut
tree-decomposition algorithm from Section 3 of *A coarse block-cut tree theorem*
(`arXiv:2607.07111v1`), under standard Lean axioms:

1. **Coarse node descriptors and deduplicated enumeration**: `CoarseNodeDesc`, `compactNodesList`,
   `wideRepNodesList`, `edgePairNodesList`, `edgePairNodesListSteps`, and `coarseNodeList`.
2. **Materialized linear-time index maps and edge buckets**: `indexMapAux`, `indexMapVec`,
   `addEdgeAdjAux`, `addEdgeAdjVec`, `toFinList`, and `toFinListSteps`.
3. **Coarse tree adjacency, block bags, and graph bridge**: `CoarseGraphData`,
   `coarseTreeAdjList`, `coarseBlockBags`, and `adjListToSimpleGraph`.

## Source correspondence

Corresponds to `notes.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 2. Computable Coarse Node Indexing, Tree Adjacency, and Block Bags -/

section CoarseNodeIndexing

/-- Computable descriptor of a node in the coarse block-cut tree indexed by `Fin k`. -/
inductive CoarseNodeDesc (k : ℕ) : Type
  | compact (b : Fin k) : CoarseNodeDesc k
  | edge (b₁ b₂ : Fin k) : CoarseNodeDesc k
  | wideComp (c : Fin k) : CoarseNodeDesc k
  deriving DecidableEq

/-- Ordered list of compact block indices `b : Fin k` with `isCompact b = true`. -/
def compactNodesList {k : ℕ} (isCompact : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter (fun b ↦ isCompact b)

/-- Ordered list of canonical wide-component representative indices `c : Fin k` with
`comp c = some c`. -/
def wideRepNodesList {k : ℕ} (comp : Fin k → Option (Fin k)) : List (Fin k) :=
  (List.finRange k).filter (fun c ↦ decide (comp c = some c))

/-- Ordered list of compact–compact edge pairs `(b₁, b₂)` with `b₁.1 < b₂.1`,
`b₂ ∈ treeAdj.adj b₁`, and both endpoints compact. -/
def edgePairNodesList {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool) :
    List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun b₁ ↦
    if isCompact b₁ then
      ((treeAdj.adj b₁).filter (fun b₂ ↦ decide (b₁.1 < b₂.1) && isCompact b₂)).map (b₁, ·)
    else []

/-- Instrumented builder for `edgePairNodesList` accumulating steps across vertices and incident
adjacency lists. -/
def edgePairNodesListSteps {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (steps : ℕ) : List (Fin k × Fin k) × ℕ :=
  flatMapSteps (fun b₁ ↦
    if isCompact b₁ then
      ((treeAdj.adj b₁).filter (fun b₂ ↦ decide (b₁.1 < b₂.1) && isCompact b₂)).map (b₁, ·)
    else []) (List.finRange k) steps

/-- Value and step-count bound for `edgePairNodesListSteps`. -/
lemma edgePairNodesListSteps_spec {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) (steps : ℕ) :
    (edgePairNodesListSteps treeAdj isCompact steps).1 = edgePairNodesList treeAdj isCompact ∧
      (edgePairNodesListSteps treeAdj isCompact steps).2 ≤
        steps + k + ∑ b : Fin k, (treeAdj.adj b).length := by
  dsimp only [edgePairNodesListSteps, edgePairNodesList]
  obtain ⟨h1, h2⟩ := flatMapSteps_spec (fun b₁ : Fin k ↦
    if isCompact b₁ then
      ((treeAdj.adj b₁).filter (fun b₂ ↦ decide (b₁.1 < b₂.1) && isCompact b₂)).map (b₁, ·)
    else []) (List.finRange k) steps
  have hlen : ((List.finRange k).flatMap fun b₁ ↦
      if isCompact b₁ then
        ((treeAdj.adj b₁).filter (fun b₂ ↦ decide (b₁.1 < b₂.1) && isCompact b₂)).map (b₁, ·)
      else []).length ≤ ∑ b : Fin k, (treeAdj.adj b).length := by
    rw [List.length_flatMap, Fin.sum_univ_def]
    refine List.sum_le_sum fun b₁ _ ↦ ?_
    split_ifs <;> [exact (List.length_map _).trans_le (List.length_filter_le _ _); simp]
  refine ⟨h1, ?_⟩
  rw [h2, List.length_finRange]; omega

/-- Deduplicated list of all coarse block-cut tree node descriptors. -/
def coarseNodeList {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k)) : List (CoarseNodeDesc k) :=
  (compactNodesList isCompact).map .compact ++
    (wideRepNodesList comp).map .wideComp ++
    (edgePairNodesList treeAdj isCompact).map (fun p ↦ .edge p.1 p.2)

/-- Definitional expansion of `coarseNodeList`. -/
lemma coarseNodeList_def {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k)) :
    coarseNodeList treeAdj isCompact comp =
      (compactNodesList isCompact).map .compact ++
        (wideRepNodesList comp).map .wideComp ++
        (edgePairNodesList treeAdj isCompact).map (fun p ↦ .edge p.1 p.2) := rfl

/-- Membership in `compactNodesList`. -/
@[simp] lemma mem_compactNodesList_iff {k : ℕ} (isCompact : Fin k → Bool) {b : Fin k} :
    b ∈ compactNodesList isCompact ↔ isCompact b = true := by simp [compactNodesList]

/-- Membership in `wideRepNodesList`. -/
@[simp] lemma mem_wideRepNodesList_iff {k : ℕ} (comp : Fin k → Option (Fin k))
    {c : Fin k} : c ∈ wideRepNodesList comp ↔ comp c = some c := by simp [wideRepNodesList]

/-- Membership in `edgePairNodesList`. -/
@[simp] lemma mem_edgePairNodesList_iff {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) {b₁ b₂ : Fin k} :
    (b₁, b₂) ∈ edgePairNodesList treeAdj isCompact ↔
      b₂ ∈ treeAdj.adj b₁ ∧ b₁.1 < b₂.1 ∧ isCompact b₁ = true ∧ isCompact b₂ = true := by
  simp only [edgePairNodesList, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hadj, hlt, hc₁, hc₂⟩ ↦ ⟨b₁, ?_⟩⟩
  · split_ifs at hx with hcx
    · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        Prod.mk.injEq] at hx
      obtain ⟨_, ⟨h1, h2, h3⟩, rfl, rfl⟩ := hx; exact ⟨h1, h2, hcx, h3⟩
    · simp at hx
  · simp only [hc₁, ↓reduceIte, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq, true_and]; exact ⟨b₂, ⟨hadj, hlt, hc₂⟩, rfl⟩

/-- Compact-node membership in `coarseNodeList`. -/
@[simp] lemma mem_coarseNodeList_compact {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) (comp : Fin k → Option (Fin k)) (b : Fin k) :
    CoarseNodeDesc.compact b ∈ coarseNodeList treeAdj isCompact comp ↔ isCompact b = true := by
  simp [coarseNodeList]

/-- Wide-component membership in `coarseNodeList`. -/
@[simp] lemma mem_coarseNodeList_wideComp {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) (comp : Fin k → Option (Fin k)) (c : Fin k) :
    CoarseNodeDesc.wideComp c ∈ coarseNodeList treeAdj isCompact comp ↔ comp c = some c := by
  simp [coarseNodeList]

/-- Edge-node membership in `coarseNodeList`. -/
@[simp] lemma mem_coarseNodeList_edge {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) (comp : Fin k → Option (Fin k)) (b₁ b₂ : Fin k) :
    CoarseNodeDesc.edge b₁ b₂ ∈ coarseNodeList treeAdj isCompact comp ↔
      b₂ ∈ treeAdj.adj b₁ ∧ b₁.1 < b₂.1 ∧ isCompact b₁ = true ∧ isCompact b₂ = true := by
  simp [coarseNodeList]

private lemma nodup_edgePairNodesList {k : ℕ} {treeAdj : AdjListGraph k}
    (hnd : ∀ b : Fin k, (treeAdj.adj b).Nodup) (isCompact : Fin k → Bool) :
    (edgePairNodesList treeAdj isCompact).Nodup := by
  rw [edgePairNodesList, List.nodup_flatMap]
  refine ⟨fun b₁ _ ↦ ?_, (List.nodup_finRange k).pairwise_of_forall_ne
    fun a _ b _ hab ⟨_, _⟩ hxa hxb ↦ ?_⟩
  · split_ifs
    · exact ((hnd b₁).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
    · exact List.nodup_nil
  · dsimp only at hxa hxb
    split_ifs at hxa <;> [skip; simp at hxa]; split_ifs at hxb <;> [skip; simp at hxb]
    obtain ⟨_, _, h1⟩ := List.mem_map.mp hxa; obtain ⟨_, _, h2⟩ := List.mem_map.mp hxb
    exact hab ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

/-- `coarseNodeList` has no duplicate descriptors when `treeAdj` has deduplicated neighbor
lists. -/
lemma nodup_coarseNodeList {k : ℕ} {treeAdj : AdjListGraph k}
    (hnd : ∀ b : Fin k, (treeAdj.adj b).Nodup) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k)) : (coarseNodeList treeAdj isCompact comp).Nodup := by
  rw [coarseNodeList, List.nodup_append, List.nodup_append]
  refine ⟨⟨((List.nodup_finRange k).filter _).map fun _ _ h ↦ CoarseNodeDesc.compact.inj h,
      ((List.nodup_finRange k).filter _).map fun _ _ h ↦ CoarseNodeDesc.wideComp.inj h, ?_⟩,
    (nodup_edgePairNodesList hnd isCompact).map fun _ _ h ↦ by
      have := CoarseNodeDesc.edge.inj h; exact Prod.ext this.1 this.2, ?_⟩
  · intro _ h1 _ h2 heq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; cases heq
  · intro d₁ h1 d₂ h2 heq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
    rcases List.mem_append.mp h1 with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;>
      cases heq

/-- Length bound on `edgePairNodesList` by the total adjacency-list length of `treeAdj`. -/
lemma edgePairNodesList_length_le {k : ℕ} (treeAdj : AdjListGraph k)
    (isCompact : Fin k → Bool) :
    (edgePairNodesList treeAdj isCompact).length ≤ ∑ b : Fin k, (treeAdj.adj b).length := by
  rw [edgePairNodesList, List.length_flatMap, Fin.sum_univ_def]
  refine List.sum_le_sum fun b₁ _ ↦ ?_
  split_ifs <;> [exact (List.length_map _).trans_le (List.length_filter_le _ _); simp]

/-- Assigns consecutive indices starting at `pos` to elements of `xs` in `O(xs.length)` steps. -/
def indexMapAux {k : ℕ} : List (Fin k) → ℕ → (Fin k → Option ℕ) → (Fin k → Option ℕ)
  | [], _, m => m
  | x :: xs, pos, m => indexMapAux xs (pos + 1) (Function.update m x (some pos))

/-- Materializes `indexMapAux` into an `O(1)`-indexed `Vector (Option ℕ) k` in `xs.length`
instrumented steps. -/
def indexMapVec {k : ℕ} (xs : List (Fin k)) (pos : ℕ) (steps : ℕ) :
    Vector (Option ℕ) k × ℕ :=
  let init := replicateVecSteps k (none : Option ℕ) steps
  let res := listFoldSteps (fun p x ↦ ((p.1.set x.1 (some p.2), p.2 + 1), 0)) xs
    (init.1, pos) init.2
  (res.1.1, res.2)

private lemma indexMapVec_fold_spec {k : ℕ} :
    ∀ (xs : List (Fin k)) (vec : Vector (Option ℕ) k) (m : Fin k → Option ℕ)
      (pos steps : ℕ),
      (∀ b : Fin k, vec[b.1] = m b) →
      let res := listFoldSteps (fun p x ↦ ((p.1.set x.1 (some p.2), p.2 + 1), 0)) xs
        (vec, pos) steps
      (∀ b : Fin k, res.1.1[b.1] = indexMapAux xs pos m b) ∧ res.2 = steps + xs.length
  | [], vec, m, pos, steps, hm => by simp [indexMapAux, hm]
  | x :: xs, vec, m, pos, steps, hm => by
    rw [listFoldSteps_cons]
    dsimp only [indexMapAux]
    let vec' := vec.set x.1 (some pos)
    let m' := Function.update m x (some pos)
    have hm' : ∀ b : Fin k, vec'[b.1] = m' b := fun b ↦ by
      by_cases hb : b = x
      · subst hb; simp [vec', m']
      · have hne : x.1 ≠ b.1 := fun h ↦ hb (Fin.ext h).symm
        simp [vec', m', Function.update_of_ne hb, Vector.getElem_set_ne x.isLt b.isLt hne, hm b]
    obtain ⟨h1, h2⟩ := indexMapVec_fold_spec xs vec' m' (pos + 1) (steps + (1 + 0)) hm'
    refine ⟨h1, ?_⟩
    rw [h2]; simp only [List.length_cons]; omega

/-- Random-access and step-count specification for `indexMapVec`. -/
lemma indexMapVec_spec {k : ℕ} (xs : List (Fin k)) (pos steps : ℕ) :
    (∀ b : Fin k, (indexMapVec xs pos steps).1[b.1] = indexMapAux xs pos (fun _ ↦ none) b) ∧
      (indexMapVec xs pos steps).2 = steps + k + xs.length := by
  dsimp only [indexMapVec]
  obtain ⟨h1, h2⟩ := indexMapVec_fold_spec xs
    (replicateVecSteps k (none : Option ℕ) steps).1 (fun _ ↦ none) pos
    (replicateVecSteps k (none : Option ℕ) steps).2 (fun b ↦ replicateVecSteps_get k none steps b)
  refine ⟨h1, ?_⟩
  rw [h2, replicateVecSteps_steps]

/-- Lookup specification for `indexMapAux`. -/
lemma indexMapAux_spec {k : ℕ} (xs : List (Fin k)) (hnd : xs.Nodup) :
    ∀ (pos : ℕ) (m : Fin k → Option ℕ), (∀ x ∈ xs, m x = none) →
      ∀ (x : Fin k) (j : ℕ), indexMapAux xs pos m x = some j ↔
        m x = some j ∨ ∃ (i : ℕ) (hi : i < xs.length), xs[i] = x ∧ j = pos + i := by
  induction xs with
  | nil => intro _ _ _ _ _; simp [indexMapAux]
  | cons a xs ih =>
    intro pos m hm x j; rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    let m' := Function.update m a (some pos)
    have hm'_ne : ∀ {y}, y ≠ a → m' y = m y := fun hy ↦ Function.update_of_ne hy _ _
    have hm' : ∀ y ∈ xs, m' y = none := fun y hy ↦ by
      rw [hm'_ne (fun (h : y = a) ↦ ha (h ▸ hy))]; exact hm y (List.mem_cons_of_mem a hy)
    rw [indexMapAux, ih hnd' (pos + 1) m' hm' x j]
    by_cases hxa : x = a
    · subst hxa; have hnone : m x = none := hm x List.mem_cons_self
      simp only [m', Function.update_self, Option.some.injEq, hnone, reduceCtorEq, false_or]
      refine ⟨fun h ↦ h.elim (fun _ ↦ ⟨0, Nat.zero_lt_succ _, rfl, by omega⟩)
          (fun ⟨_, _, hxi, _⟩ ↦ absurd (hxi ▸ List.getElem_mem _) ha), fun ⟨i, _, hxi, _⟩ ↦ ?_⟩
      cases i with
      | zero => exact Or.inl (by omega)
      | succ _ => exact absurd (hxi ▸ List.getElem_mem _) ha
    · rw [hm'_ne hxa]
      refine or_congr_right ⟨fun ⟨i, hi, hxi, _⟩ ↦ ⟨i + 1, Nat.succ_lt_succ hi, hxi, by omega⟩,
        fun ⟨i, hi, hxi, _⟩ ↦ ?_⟩
      cases i with
      | zero => exact absurd hxi.symm hxa
      | succ i => exact ⟨i, Nat.lt_of_succ_lt_succ hi, hxi, by omega⟩

/-- Records the index `pos + i` of each compact–compact edge `(b₁, b₂)` in the neighbor lists of
`b₁` and `b₂` in `O(es.length)` steps. -/
def addEdgeAdjAux {k : ℕ} : List (Fin k × Fin k) → ℕ → (Fin k → List ℕ) → (Fin k → List ℕ)
  | [], _, adj => adj
  | (b₁, b₂) :: es, pos, adj =>
    let adj₁ := Function.update adj b₁ (pos :: adj b₁)
    addEdgeAdjAux es (pos + 1) (Function.update adj₁ b₂ (pos :: adj₁ b₂))

/-- Materializes `addEdgeAdjAux` into an `O(1)`-indexed `Vector (List ℕ) k` in `k + es.length`
instrumented steps. -/
def addEdgeAdjVec {k : ℕ} (es : List (Fin k × Fin k)) (pos : ℕ) (steps : ℕ) :
    Vector (List ℕ) k × ℕ :=
  let init := replicateVecSteps k ([] : List ℕ) steps
  let res := listFoldSteps (fun p e ↦
    let v₁ := p.1.set e.1.1 (p.2 :: p.1[e.1.1])
    let v₂ := v₁.set e.2.1 (p.2 :: v₁[e.2.1])
    ((v₂, p.2 + 1), 0)) es (init.1, pos) init.2
  (res.1.1, res.2)

private lemma addEdgeAdjVec_fold_spec {k : ℕ} :
    ∀ (es : List (Fin k × Fin k)) (vec : Vector (List ℕ) k) (adj : Fin k → List ℕ)
      (pos steps : ℕ),
      (∀ b : Fin k, vec[b.1] = adj b) →
      let res := listFoldSteps (fun p e ↦
        let v₁ := p.1.set e.1.1 (p.2 :: p.1[e.1.1])
        let v₂ := v₁.set e.2.1 (p.2 :: v₁[e.2.1])
        ((v₂, p.2 + 1), 0)) es (vec, pos) steps
      (∀ b : Fin k, res.1.1[b.1] = addEdgeAdjAux es pos adj b) ∧ res.2 = steps + es.length
  | [], vec, adj, pos, steps, hm => by simp [addEdgeAdjAux, hm]
  | (b₁, b₂) :: es, vec, adj, pos, steps, hm => by
    rw [listFoldSteps_cons]
    dsimp only [addEdgeAdjAux]
    let vec₁ := vec.set b₁.1 (pos :: vec[b₁.1])
    let adj₁ := Function.update adj b₁ (pos :: adj b₁)
    have hm₁ : ∀ b : Fin k, vec₁[b.1] = adj₁ b := fun b ↦ by
      by_cases hb : b = b₁
      · subst hb; simp [vec₁, adj₁, hm b]
      · have hne : b₁.1 ≠ b.1 := fun h ↦ hb (Fin.ext h).symm
        simp [vec₁, adj₁, Function.update_of_ne hb, Vector.getElem_set_ne b₁.isLt b.isLt hne, hm b]
    let vec₂ := vec₁.set b₂.1 (pos :: vec₁[b₂.1])
    let adj₂ := Function.update adj₁ b₂ (pos :: adj₁ b₂)
    have hm₂ : ∀ b : Fin k, vec₂[b.1] = adj₂ b := fun b ↦ by
      by_cases hb : b = b₂
      · subst hb; simp [vec₂, adj₂, hm₁ b]
      · have hne : b₂.1 ≠ b.1 := fun h ↦ hb (Fin.ext h).symm
        simp [vec₂, adj₂, Function.update_of_ne hb, Vector.getElem_set_ne b₂.isLt b.isLt hne, hm₁ b]
    obtain ⟨h1, h2⟩ := addEdgeAdjVec_fold_spec es vec₂ adj₂ (pos + 1) (steps + (1 + 0)) hm₂
    refine ⟨h1, ?_⟩
    rw [h2]; simp only [List.length_cons]; omega

/-- Random-access and step-count specification for `addEdgeAdjVec`. -/
lemma addEdgeAdjVec_spec {k : ℕ} (es : List (Fin k × Fin k)) (pos steps : ℕ) :
    (∀ b : Fin k, (addEdgeAdjVec es pos steps).1[b.1] = addEdgeAdjAux es pos (fun _ ↦ []) b) ∧
      (addEdgeAdjVec es pos steps).2 = steps + k + es.length := by
  dsimp only [addEdgeAdjVec]
  obtain ⟨h1, h2⟩ := addEdgeAdjVec_fold_spec es
    (replicateVecSteps k ([] : List ℕ) steps).1 (fun _ ↦ []) pos
    (replicateVecSteps k ([] : List ℕ) steps).2 (fun b ↦ replicateVecSteps_get k [] steps b)
  refine ⟨h1, ?_⟩
  rw [h2, replicateVecSteps_steps]

/-- Deduplication, membership, and index bound specification for `addEdgeAdjAux`. -/
lemma addEdgeAdjAux_spec {k : ℕ} (es : List (Fin k × Fin k))
    (hne : ∀ p ∈ es, p.1 ≠ p.2) :
    ∀ (pos : ℕ) (adj : Fin k → List ℕ),
      (∀ b, (adj b).Nodup ∧ ∀ j ∈ adj b, j < pos) →
      ∀ b, (addEdgeAdjAux es pos adj b).Nodup ∧
        (∀ j, j ∈ addEdgeAdjAux es pos adj b ↔
          j ∈ adj b ∨ ∃ (i : ℕ) (hi : i < es.length), j = pos + i ∧
            (es[i].1 = b ∨ es[i].2 = b)) ∧
        (∀ j ∈ addEdgeAdjAux es pos adj b, j < pos + es.length) := by
  induction es with
  | nil =>
    intro _ _ hadj b; exact ⟨(hadj b).1, by simp [addEdgeAdjAux],
      fun j hj ↦ by simpa [addEdgeAdjAux] using (hadj b).2 j hj⟩
  | cons p es ih =>
    rcases p with ⟨b₁, b₂⟩; intro pos adj hadj
    have hne_p : b₁ ≠ b₂ := hne (b₁, b₂) List.mem_cons_self
    let adj₁ := Function.update adj b₁ (pos :: adj b₁)
    let adj₂ := Function.update adj₁ b₂ (pos :: adj₁ b₂)
    have hupd : ∀ {g : Fin k → List ℕ} (b₀ : Fin k),
        (∀ b, (g b).Nodup ∧ ∀ j ∈ g b, j < pos + 1) → pos ∉ g b₀ →
        ∀ b, (Function.update g b₀ (pos :: g b₀) b).Nodup ∧
          ∀ j ∈ Function.update g b₀ (pos :: g b₀) b, j < pos + 1 := fun b₀ hg hnot b ↦ by
      by_cases hb : b = b₀
      · subst hb; simp only [Function.update_self, List.nodup_cons, List.mem_cons]
        exact ⟨⟨hnot, (hg b).1⟩, fun j hj ↦ hj.elim (· ▸ Nat.lt_succ_self _) ((hg b).2 j)⟩
      · simp only [Function.update_of_ne hb]; exact hg b
    have hadj₁ := hupd b₁ (fun b ↦ ⟨(hadj b).1, fun j hj ↦
      Nat.lt_trans ((hadj b).2 j hj) (Nat.lt_succ_self _)⟩)
      (fun h ↦ Nat.lt_irrefl _ ((hadj b₁).2 pos h))
    have hadj₂ := hupd b₂ hadj₁ (by
      simp only [Function.update_of_ne hne_p.symm]
      exact fun h ↦ Nat.lt_irrefl _ ((hadj b₂).2 pos h))
    intro b
    obtain ⟨h1, h2, h3⟩ := ih (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)) (pos + 1) adj₂ hadj₂ b
    refine ⟨h1, fun j ↦ ?_, fun j hj ↦ by have := h3 j hj; simp only [List.length_cons]; omega⟩
    rw [addEdgeAdjAux, h2 j]
    have hj₂ : j ∈ adj₂ b ↔ j ∈ adj b ∨ j = pos ∧ (b₁ = b ∨ b₂ = b) := by
      by_cases hb₂ : b = b₂
      · subst hb₂; simp [adj₂, adj₁, Function.update_of_ne hne_p.symm, eq_comm]; tauto
      · simp only [adj₂, Function.update_of_ne hb₂]
        by_cases hb₁ : b = b₁
        · subst hb₁; simp [adj₁, eq_comm]; tauto
        · simp [adj₁, Function.update_of_ne hb₁, Ne.symm hb₁, Ne.symm hb₂]
    rw [hj₂]; refine ⟨?_, ?_⟩
    · rintro ((h | ⟨_, hm⟩) | ⟨i, hi, _, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, Nat.zero_lt_succ _, by omega, hm⟩
      · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, by omega, hm⟩
    · rintro (h | ⟨_ | i, hi, _, hm⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨by omega, hm⟩)
      · exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, by omega, hm⟩

/-- Filters a list of natural numbers `js` down to bounded indices `Fin m`. -/
def toFinList (m : ℕ) (js : List ℕ) : List (Fin m) :=
  js.filterMap fun j ↦ if h : j < m then some ⟨j, h⟩ else none

/-- Instrumented `toFinList` accumulating `1` step per element. -/
def toFinListSteps (m : ℕ) (js : List ℕ) (steps : ℕ) : List (Fin m) × ℕ :=
  filterMapSteps (fun j ↦ if h : j < m then some ⟨j, h⟩ else none) js steps

/-- Value and step-count specification for `toFinListSteps`. -/
lemma toFinListSteps_spec (m : ℕ) (js : List ℕ) (steps : ℕ) :
    (toFinListSteps m js steps).1 = toFinList m js ∧
      (toFinListSteps m js steps).2 = steps + js.length :=
  filterMapSteps_spec _ js steps

/-- Membership characterization for `toFinList`. -/
@[simp] lemma mem_toFinList_iff {m : ℕ} (js : List ℕ) {y : Fin m} :
    y ∈ toFinList m js ↔ y.1 ∈ js := by
  simp only [toFinList, List.mem_filterMap]
  refine ⟨fun ⟨j, hj, hmap⟩ ↦ ?_, fun hy ↦ ⟨y.1, hy, by simp [y.isLt]⟩⟩
  split_ifs at hmap; obtain rfl := Option.some.inj hmap; exact hj

/-- `toFinList` preserves list deduplication. -/
lemma nodup_toFinList {m : ℕ} {js : List ℕ} (hnd : js.Nodup) : (toFinList m js).Nodup := by
  rw [toFinList]; refine hnd.filterMap fun _ _ _ ha hb ↦ ?_
  split_ifs at ha hb <;> simp at ha hb; exact congrArg Fin.val (ha.trans hb.symm)

/-- `List.filterMap` preserves deduplication when `f` is injective on `some` outputs over `l`. -/
lemma nodup_filterMap_of_injOn {α β : Type*} {l : List α} (hnd : l.Nodup)
    {f : α → Option β} (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ y, f a = some y → f b = some y → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    have ih' := ih has fun x hx y hy z h1 h2 ↦
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z h1 h2
    cases hfa : f a with
    | none => simp [hfa, ih']
    | some y =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons, List.mem_filterMap]
      exact ⟨fun ⟨b, hb, hfb⟩ ↦ ha ((hinj a List.mem_cons_self b
        (List.mem_cons_of_mem _ hb) y hfa hfb) ▸ hb), ih'⟩

/-- Output bundle of the unified linear-time Phase 4a builder for coarse node descriptors,
`coarseTreeAdj`, and `coarseBlockBags`. -/
structure CoarseGraphData (k : ℕ) where
  /-- Ordered list of all coarse block-cut tree node descriptors. -/
  nodes : List (CoarseNodeDesc k)
  /-- Adjacency-list representation of `coarseBlockCutTree` on `Fin nodes.length`. -/
  treeAdj : AdjListGraph nodes.length
  /-- Block indices belonging to each coarse tree node `x : Fin nodes.length`. -/
  blockBags : Vector (List (Fin k)) nodes.length
  /-- Total instrumented elementary step count for Phase 4a (`O(k)`). -/
  steps : ℕ


/-- Computable adjacency-list representation of `coarseBlockCutTree` on
`Fin (coarseNodeList treeAdj isCompact comp).length`. -/
def coarseTreeAdjList {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k)) :
    AdjListGraph (coarseNodeList treeAdj isCompact comp).length where
  adj :=
    let cList := compactNodesList isCompact; let wList := wideRepNodesList comp
    let eList := edgePairNodesList treeAdj isCompact
    let nList := coarseNodeList treeAdj isCompact comp
    let cMap := indexMapAux cList 0 (fun _ ↦ none)
    let wMap := indexMapAux wList cList.length (fun _ ↦ none)
    let compMembers := groupByKeyAux comp (List.finRange k) (fun _ ↦ [])
    let cEdgeAdj := addEdgeAdjAux eList (cList.length + wList.length) (fun _ ↦ [])
    let cWideAdj : Fin k → List ℕ := fun b ↦
      (treeAdj.adj b).filterMap fun w ↦ if !isCompact w then (comp w).bind wMap else none
    let wAdj : Fin k → List ℕ := fun c ↦
      ((compMembers c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact).filterMap cMap
    fun x ↦ match nList[x] with
      | .compact b => toFinList nList.length (cEdgeAdj b ++ cWideAdj b)
      | .wideComp c => toFinList nList.length (wAdj c)
      | .edge b₁ b₂ =>
        let l₁ := match cMap b₁ with | some i => [i] | none => []
        let l₂ := match cMap b₂ with | some i => [i] | none => []
        toFinList nList.length (l₁ ++ l₂)

/-- Definitional expansion of `(coarseTreeAdjList treeAdj isCompact comp).adj x`. -/
lemma coarseTreeAdjList_adj_def {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k))
    (x : Fin (coarseNodeList treeAdj isCompact comp).length) :
    (coarseTreeAdjList treeAdj isCompact comp).adj x =
      let cList := compactNodesList isCompact; let wList := wideRepNodesList comp
      let eList := edgePairNodesList treeAdj isCompact
      let nList := coarseNodeList treeAdj isCompact comp
      let cMap := indexMapAux cList 0 (fun _ ↦ none)
      let wMap := indexMapAux wList cList.length (fun _ ↦ none)
      let compMembers := groupByKeyAux comp (List.finRange k) (fun _ ↦ [])
      let cEdgeAdj := addEdgeAdjAux eList (cList.length + wList.length) (fun _ ↦ [])
      let cWideAdj : Fin k → List ℕ := fun b ↦
        (treeAdj.adj b).filterMap fun w ↦ if !isCompact w then (comp w).bind wMap else none
      let wAdj : Fin k → List ℕ := fun c ↦
        ((compMembers c).flatMap fun w ↦ (treeAdj.adj w).filter isCompact).filterMap cMap
      match nList[x] with
      | .compact b => toFinList nList.length (cEdgeAdj b ++ cWideAdj b)
      | .wideComp c => toFinList nList.length (wAdj c)
      | .edge b₁ b₂ =>
        let l₁ := match cMap b₁ with | some i => [i] | none => []
        let l₂ := match cMap b₂ with | some i => [i] | none => []
        toFinList nList.length (l₁ ++ l₂) := rfl

/-- Computable list of block indices belonging to each node of `coarseNodeList`. -/
def coarseBlockBags {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k)) :
    Fin (coarseNodeList treeAdj isCompact comp).length → List (Fin k) :=
  let nList := coarseNodeList treeAdj isCompact comp
  let compMembers := groupByKeyAux comp (List.finRange k) (fun _ ↦ [])
  fun x ↦ match nList[x] with
    | .compact b => [b]
    | .wideComp c =>
      compMembers c ++ (compMembers c).flatMap (fun w ↦ (treeAdj.adj w).filter isCompact)
    | .edge b₁ b₂ => [b₁, b₂]

/-- Definitional expansion of `coarseBlockBags`. -/
lemma coarseBlockBags_def {k : ℕ} (treeAdj : AdjListGraph k) (isCompact : Fin k → Bool)
    (comp : Fin k → Option (Fin k))
    (x : Fin (coarseNodeList treeAdj isCompact comp).length) :
    coarseBlockBags treeAdj isCompact comp x =
      let nList := coarseNodeList treeAdj isCompact comp
      let compMembers := groupByKeyAux comp (List.finRange k) (fun _ ↦ [])
      match nList[x] with
      | .compact b => [b]
      | .wideComp c =>
        compMembers c ++ (compMembers c).flatMap (fun w ↦ (treeAdj.adj w).filter isCompact)
      | .edge b₁ b₂ => [b₁, b₂] := rfl


/-- Simple graph on `Fin n` induced by an adjacency-list graph `A`. -/
def adjListToSimpleGraph {n : ℕ} (A : AdjListGraph n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (v ∈ A.adj u ∨ u ∈ A.adj v)
  symm := { symm := fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩ }
  loopless := { irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }

/-- Definitional characterization of adjacency in `adjListToSimpleGraph`. -/
@[simp, grind =]
lemma adjListToSimpleGraph_adj {n : ℕ} (A : AdjListGraph n) {u v : Fin n} :
    (adjListToSimpleGraph A).Adj u v ↔ u ≠ v ∧ (v ∈ A.adj u ∨ u ∈ A.adj v) := Iff.rfl

/-- If `A` represents `H`, then `adjListToSimpleGraph A = H`. -/
lemma adjListToSimpleGraph_eq_of_represents {n : ℕ} {A : AdjListGraph n}
    {H : SimpleGraph (Fin n)} (hA : A.Represents H) : adjListToSimpleGraph A = H := by
  ext u v; simp only [adjListToSimpleGraph_adj, hA.mem_adj_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.symm, fun h ↦ ⟨H.ne_of_adj h, Or.inl h⟩⟩

end CoarseNodeIndexing

end Papers.arxiv_2607_07111
