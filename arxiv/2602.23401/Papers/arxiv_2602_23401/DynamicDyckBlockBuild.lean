module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckBlockTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Direct and Staged Construction of `BlockPairTree` (Regime 2 Builder)

This module provides the direct and budgeted staged builders for `BlockPairTree N`:

- **`BlockPairTree.buildDirect` & `BlockPairTree.buildDirect_spec`**: constructs a valid
  `BlockPairTree N` directly from any initial edge list `E₀` in
  `≤ 5 * E₀.length + 18 * N * numBlocks N * (5 * α(6 * N) + 5)` total steps
  (`O(m₀)` whenever `m₀ ≥ N * B * α(6 * N)`).
- **`treeBuildStepGuarded` & `BlockPairTree.stagedBuild_spec`**: using `runBudgetedStages_spec`
  from `DynamicDyckTree`, completes the entire build of `BlockPairTree N` in `≤ 2 * numBlocks N + 1`
  budgeted stages of `≤ 36 * N * (5 * α(6 * N) + 6)` (`O(N · α(N))`) steps each whenever
  `E₀.length < N * numBlocks N * (5 * α(6 * N) + 6)` (for canonical `Nodup` `E₀`).
-/

namespace Papers.arxiv_2602_23401

public section

/-- Atomic task for building `BlockPairTree N` from an initial edge list `E₀`. -/
inductive TreeBuildTask (N : ℕ) where
  /-- Insert one edge `e` of `E₀` into its leaf edge bucket and `adj`. -/
  | insertLeafEdge (e : Fin N × Fin N)
  /-- Compute the leaf spanning forest for `(b₁, b₂)` via linear-time BFS. -/
  | buildLeaf (b₁ b₂ : ℕ)
  /-- Compute internal node `(ℓ, b₁, b₂)` from its 4 child forests via `UnionFind`. -/
  | buildInternal (ℓ b₁ b₂ : ℕ)
  /-- Compute the root `comp : Fin N → Fin N` table from `forest 0 0 0`. -/
  | buildRootComp

/-- Mutable builder state for direct and staged construction of `BlockPairTree N`. -/
structure TreeBuildState (N : ℕ) where
  /-- Partial adjacency table being populated. -/
  adj : Fin N → Fin N → Bool
  /-- Per-leaf edge lists populated during phase 1. -/
  leafEdges : ℕ → ℕ → List (Fin N × Fin N)
  /-- Per-node spanning forests populated during phases 2 and 3. -/
  forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)
  /-- Root component table populated during phase 4. -/
  comp : Fin N → Fin N

/-- Initial empty builder state on `Fin N`. -/
def TreeBuildState.empty (N : ℕ) : TreeBuildState N where
  adj := fun _ _ ↦ false
  leafEdges := fun _ _ ↦ []
  forest := fun _ _ _ ↦ []
  comp := fun x ↦ x

/-- Extract the finished `BlockPairTree N` from a `TreeBuildState N`. -/
@[expose] def TreeBuildState.toTree {N : ℕ} (s : TreeBuildState N) : BlockPairTree N :=
  ⟨s.adj, s.forest, s.comp⟩

/-- Execute one atomic `TreeBuildTask N`, returning `(nextState, liveSteps)`. -/
def treeBuildStep {N : ℕ} (st : TreeBuildState N) :
    TreeBuildTask N → TreeBuildState N × ℕ
  | .insertLeafEdge e =>
    let c := canonEdge e.1 e.2
    let s := blockWidth N
    let b₁ := c.1.1 / s
    let b₂ := c.2.1 / s
    ({ st with
        adj := fun x y ↦ if x = c.1 ∧ y = c.2 then true else st.adj x y
        leafEdges := fun a₁ a₂ ↦
          if a₁ = b₁ ∧ a₂ = b₂ then c :: st.leafEdges a₁ a₂ else st.leafEdges a₁ a₂ }, 1)
  | .buildLeaf b₁ b₂ =>
    let (f, c) := compressLeafBFS b₁ b₂ (st.leafEdges b₁ b₂)
    let d := treeDepth N
    ({ st with forest := fun ℓ a₁ a₂ ↦
        if ℓ = d ∧ a₁ = b₁ ∧ a₂ = b₂ then f else st.forest ℓ a₁ a₂ }, c)
  | .buildInternal ℓ b₁ b₂ =>
    let (f, c) := recomputeInternal st.forest ℓ b₁ b₂
    ({ st with forest := fun l a₁ a₂ ↦
        if l = ℓ ∧ a₁ = b₁ ∧ a₂ = b₂ then f else st.forest l a₁ a₂ }, c)
  | .buildRootComp =>
    let (_, comp', c) := ufSpanningForest id (st.forest 0 0 0)
    ({ st with comp := comp' }, c)

/-- All leaf tasks `(b₁, b₂) ∈ Fin B × Fin B`. -/
def leafTaskList (N : ℕ) : List (TreeBuildTask N) :=
  (List.range (numBlocks N)).flatMap fun b₁ ↦
    (List.range (numBlocks N)).map fun b₂ ↦ .buildLeaf b₁ b₂

/-- All internal-node tasks at a single level `ℓ`: `(b₁, b₂) ∈ Fin (2^ℓ) × Fin (2^ℓ)`. -/
def levelInternalTaskList (N ℓ : ℕ) : List (TreeBuildTask N) :=
  (List.range (2 ^ ℓ)).flatMap fun b₁ ↦
    (List.range (2 ^ ℓ)).map fun b₂ ↦ .buildInternal ℓ b₁ b₂

/-- All internal-node tasks from level `k - 1` down to `0` (bottom-up). -/
def internalTaskList (N : ℕ) : ℕ → List (TreeBuildTask N)
  | 0 => []
  | k + 1 => levelInternalTaskList N k ++ internalTaskList N k

/-- Complete deterministic build task sequence for `BlockPairTree N` on initial edge list `E₀`. -/
def treeBuildTaskList (N : ℕ) (E₀ : List (Fin N × Fin N)) : List (TreeBuildTask N) :=
  E₀.map .insertLeafEdge ++ leafTaskList N ++
    internalTaskList N (treeDepth N) ++ [.buildRootComp]

/-- Direct full build of `BlockPairTree N` from `E₀`, returning `(tree, totalSteps)`. -/
def BlockPairTree.buildDirect {N : ℕ} (E₀ : List (Fin N × Fin N)) : BlockPairTree N × ℕ :=
  let (stf, steps) := runAllTasks treeBuildStep (TreeBuildState.empty N) (treeBuildTaskList N E₀)
  (stf.toTree, steps)

/-- Per-task worst-case step cap `W_tree N = 18 * N * (5 * α(6 * N) + 6)` (`O(N · α(N))`). -/
@[expose] def treeTaskCap (N : ℕ) : ℕ :=
  18 * N * (5 * Nat.inverseAckermann (6 * N) + 6)

/-- Exact formula for `treeTaskCap N`. -/
theorem treeTaskCap_eq_mul (N : ℕ) :
    treeTaskCap N = 18 * N * (5 * Nat.inverseAckermann (6 * N) + 6) :=
  rfl

private theorem filter_cons_length {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    ((a :: l).filter p).length = (if p a = true then 1 else 0) + (l.filter p).length := by
  rw [List.filter_cons]
  cases p a <;> simp [Nat.add_comm]

private theorem filter_append_singleton_length {α : Type*} (p : α → Bool) (l : List α) (a : α) :
    ((l ++ [a]).filter p).length = (l.filter p).length + (if p a = true then 1 else 0) := by
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  cases p a <;> simp

private theorem phase1_spec {N : ℕ} (E₀ : List (Fin N × Fin N)) :
    let res := runAllTasks treeBuildStep (TreeBuildState.empty N) (E₀.map .insertLeafEdge)
    res.1.adj = adjOfEdgeList E₀ ∧
    res.1.forest = (fun _ _ _ ↦ []) ∧
    (∀ b₁ b₂ u v, (u, v) ∈ res.1.leafEdges b₁ b₂ ↔
      ∃ e ∈ E₀, canonEdge e.1 e.2 = (u, v) ∧
        u.1 / blockWidth N = b₁ ∧ v.1 / blockWidth N = b₂) ∧
    (∀ b₁ b₂, (res.1.leafEdges b₁ b₂).length ≤
      (E₀.filter fun e ↦ (canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
        (canonEdge e.1 e.2).2.1 / blockWidth N = b₂).length) ∧
    ((Finset.range (numBlocks N)).sum fun b₁ ↦
      (Finset.range (numBlocks N)).sum fun b₂ ↦ (res.1.leafEdges b₁ b₂).length) = E₀.length ∧
    res.2 = E₀.length := by
  suffices h : ∀ (l : List (Fin N × Fin N)) (st : TreeBuildState N),
      let res := runAllTasks treeBuildStep st (l.map .insertLeafEdge)
      res.1.adj = l.foldl (fun adj e ↦ let c := canonEdge e.1 e.2
        fun x y ↦ if x = c.1 ∧ y = c.2 then true else adj x y) st.adj ∧
      res.1.forest = st.forest ∧
      (∀ b₁ b₂ u v, (u, v) ∈ res.1.leafEdges b₁ b₂ ↔
        (u, v) ∈ st.leafEdges b₁ b₂ ∨
        ∃ e ∈ l, canonEdge e.1 e.2 = (u, v) ∧
          u.1 / blockWidth N = b₁ ∧ v.1 / blockWidth N = b₂) ∧
      (∀ b₁ b₂, (res.1.leafEdges b₁ b₂).length =
        (st.leafEdges b₁ b₂).length +
        (l.filter fun e ↦ (canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
          (canonEdge e.1 e.2).2.1 / blockWidth N = b₂).length) ∧
      ((Finset.range (numBlocks N)).sum fun b₁ ↦
        (Finset.range (numBlocks N)).sum fun b₂ ↦ (res.1.leafEdges b₁ b₂).length) =
        ((Finset.range (numBlocks N)).sum fun b₁ ↦
          (Finset.range (numBlocks N)).sum fun b₂ ↦ (st.leafEdges b₁ b₂).length) + l.length ∧
      res.2 = l.length by
    have h0 := h E₀ (TreeBuildState.empty N)
    dsimp only [TreeBuildState.empty] at h0 ⊢
    refine ⟨h0.1, h0.2.1, fun b₁ b₂ u v ↦ by simpa using h0.2.2.1 b₁ b₂ u v,
      fun b₁ b₂ ↦ by
        have hlen := h0.2.2.2.1 b₁ b₂
        rw [List.length_nil, Nat.zero_add] at hlen
        exact le_of_eq hlen,
      by simpa using h0.2.2.2.2.1, h0.2.2.2.2.2⟩
  intro l
  induction l with
  | nil =>
    intro st
    simp [runAllTasks_nil]
  | cons e es ih =>
    intro st
    simp only [List.map_cons, runAllTasks_cons, List.foldl_cons]
    let st1 := (treeBuildStep st (.insertLeafEdge e)).1
    have ih1 := ih st1
    dsimp only at ih1 ⊢
    let c := canonEdge e.1 e.2
    let s := blockWidth N
    let cb₁ := c.1.1 / s
    let cb₂ := c.2.1 / s
    have hcb₁ : cb₁ < numBlocks N := by
      have h1 : c.1.1 < numBlocks N * s := lt_of_lt_of_le c.1.2 (le_numBlocks_mul_blockWidth N)
      exact (Nat.div_lt_iff_lt_mul (blockWidth_pos N)).mpr h1
    have hcb₂ : cb₂ < numBlocks N := by
      have h2 : c.2.1 < numBlocks N * s := lt_of_lt_of_le c.2.2 (le_numBlocks_mul_blockWidth N)
      exact (Nat.div_lt_iff_lt_mul (blockWidth_pos N)).mpr h2
    refine ⟨ih1.1, ih1.2.1, ?_, ?_, ?_, by
      rw [ih1.2.2.2.2.2, List.length_cons]; dsimp only [treeBuildStep]; omega⟩
    · intro b₁ b₂ u v
      rw [ih1.2.2.1]
      change ((u, v) ∈ if b₁ = cb₁ ∧ b₂ = cb₂ then c :: st.leafEdges b₁ b₂
        else st.leafEdges b₁ b₂) ∨ _ ↔ _
      by_cases hbb : b₁ = cb₁ ∧ b₂ = cb₂
      · rcases hbb with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((heq | hst) | ⟨f, hf, hfc, hf1, hf2⟩)
          · have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp only at h1 h2
            exact Or.inr ⟨e, Or.inl rfl, heq.symm, by rw [h1], by rw [h2]⟩
          · exact Or.inl hst
          · exact Or.inr ⟨f, Or.inr hf, hfc, hf1, hf2⟩
        · rintro (hst | ⟨f, hf, hfc, hf1, hf2⟩)
          · exact Or.inl (Or.inr hst)
          · rcases hf with rfl | htl
            · exact Or.inl (Or.inl hfc.symm)
            · exact Or.inr ⟨f, htl, hfc, hf1, hf2⟩
      · simp only [hbb, ↓reduceIte]
        constructor
        · rintro (hst | ⟨f, hf, hfc, hf1, hf2⟩)
          · exact Or.inl hst
          · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hfc, hf1, hf2⟩
        · rintro (hst | ⟨f, hf, hfc, hf1, hf2⟩)
          · exact Or.inl hst
          · rcases List.mem_cons.mp hf with rfl | htl
            · exfalso; apply hbb
              have h1 := congrArg Prod.fst hfc
              have h2 := congrArg Prod.snd hfc
              dsimp only at h1 h2
              exact ⟨by rw [← hf1, ← h1], by rw [← hf2, ← h2]⟩
            · exact Or.inr ⟨f, htl, hfc, hf1, hf2⟩
    · intro b₁ b₂
      rw [ih1.2.2.2.1]
      change (if b₁ = cb₁ ∧ b₂ = cb₂ then c :: st.leafEdges b₁ b₂ else st.leafEdges b₁ b₂).length +
        _ = (st.leafEdges b₁ b₂).length + _
      rw [filter_cons_length]
      by_cases hbb : b₁ = cb₁ ∧ b₂ = cb₂
      · rcases hbb with ⟨rfl, rfl⟩
        have htrue : decide ((canonEdge e.1 e.2).1.1 / blockWidth N = cb₁ ∧
            (canonEdge e.1 e.2).2.1 / blockWidth N = cb₂) = true := by
          rw [decide_eq_true_eq]
          exact ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, htrue, List.length_cons]
        omega
      · have hfalse : decide ((canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
            (canonEdge e.1 e.2).2.1 / blockWidth N = b₂) = false := by
          rw [decide_eq_false_iff_not]
          exact fun ⟨h1, h2⟩ ↦ hbb ⟨h1.symm, h2.symm⟩
        simp only [hbb, ↓reduceIte, hfalse, Bool.false_eq_true, Nat.zero_add]
    · rw [ih1.2.2.2.2.1]
      have hsum1 : ((Finset.range (numBlocks N)).sum fun b₁ ↦
          (Finset.range (numBlocks N)).sum fun b₂ ↦ (st1.leafEdges b₁ b₂).length) =
          ((Finset.range (numBlocks N)).sum fun b₁ ↦
            (Finset.range (numBlocks N)).sum fun b₂ ↦ (st.leafEdges b₁ b₂).length) + 1 := by
        have hpt : ∀ b₁ b₂, (st1.leafEdges b₁ b₂).length =
            (st.leafEdges b₁ b₂).length + if b₁ = cb₁ ∧ b₂ = cb₂ then 1 else 0 := by
          intro b₁ b₂
          change (if b₁ = cb₁ ∧ b₂ = cb₂ then c :: st.leafEdges b₁ b₂
            else st.leafEdges b₁ b₂).length = _
          split_ifs <;> simp
        simp_rw [hpt, Finset.sum_add_distrib]
        have h1 : ((Finset.range (numBlocks N)).sum fun b₁ ↦
            (Finset.range (numBlocks N)).sum fun b₂ ↦
              if b₁ = cb₁ ∧ b₂ = cb₂ then (1 : ℕ) else 0) = 1 := by
          have hinner : ∀ b₁, ((Finset.range (numBlocks N)).sum fun b₂ ↦
              if b₁ = cb₁ ∧ b₂ = cb₂ then (1 : ℕ) else 0) = if b₁ = cb₁ then 1 else 0 := by
            intro b₁
            by_cases h : b₁ = cb₁
            · subst h; simp [Finset.sum_ite_eq', Finset.mem_range.mpr hcb₂]
            · simp [h]
          simp_rw [hinner]
          simp [Finset.sum_ite_eq', Finset.mem_range.mpr hcb₁]
        rw [h1]
      rw [hsum1, List.length_cons]; omega

private theorem leafEdges_nodup_len_le {N : ℕ} {E₀ : List (Fin N × Fin N)}
    (hnd : E₀.Nodup) (hcan : ∀ e ∈ E₀, e.1.1 ≤ e.2.1) (b₁ b₂ : ℕ) :
    (E₀.filter fun e ↦ (canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
      (canonEdge e.1 e.2).2.1 / blockWidth N = b₂).length ≤ blockWidth N * blockWidth N := by
  let L := E₀.filter fun e ↦ (canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
    (canonEdge e.1 e.2).2.1 / blockWidth N = b₂
  have hL_nd : L.Nodup := hnd.filter _
  have hsub : L.toFinset ⊆ (leafBlockVerts N b₁).toFinset ×ˢ (leafBlockVerts N b₂).toFinset := by
    intro e he
    have hm := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hce : canonEdge e.1 e.2 = e := canonEdge_of_le (hcan e hm.1)
    have hp : e.1.1 / blockWidth N = b₁ ∧ e.2.1 / blockWidth N = b₂ := by
      simpa [hce] using hm.2
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset,
      mem_leafBlockVerts_iff, mem_leafBlockVerts_iff]
    exact hp
  calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL_nd).symm
    _ ≤ ((leafBlockVerts N b₁).toFinset ×ˢ (leafBlockVerts N b₂).toFinset).card :=
        Finset.card_le_card hsub
    _ = (leafBlockVerts N b₁).toFinset.card * (leafBlockVerts N b₂).toFinset.card :=
        Finset.card_product _ _
    _ ≤ (leafBlockVerts N b₁).length * (leafBlockVerts N b₂).length :=
        Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ ≤ blockWidth N * blockWidth N :=
        Nat.mul_le_mul (leafBlockVerts_length_le N b₁) (leafBlockVerts_length_le N b₂)

private theorem runAllTasks_map_range {S : Type} {T : Type} (step : S → T → S × ℕ) (f : ℕ → T) :
    ∀ (m : ℕ) (s : S) (P : ℕ → S → Prop) (cost : ℕ → ℕ),
      P 0 s →
      (∀ i < m, ∀ s', P i s' → P (i + 1) (step s' (f i)).1 ∧ (step s' (f i)).2 ≤ cost i) →
      let res := runAllTasks step s ((List.range m).map f)
      P m res.1 ∧ res.2 ≤ (Finset.range m).sum cost
  | 0, s, P, _, h0, _ => by
    simp only [List.range_zero, List.map_nil, runAllTasks_nil, Finset.range_zero, Finset.sum_empty]
    exact ⟨h0, Nat.le_refl 0⟩
  | m + 1, s, P, cost, h0, hstep => by
    rw [List.range_succ, List.map_append, List.map_singleton, runAllTasks_append]
    dsimp only
    obtain ⟨hm, hsum⟩ := runAllTasks_map_range step f m s P cost h0
      (fun i hi s' hp ↦ hstep i (Nat.lt_succ_of_lt hi) s' hp)
    obtain ⟨hm1, hc⟩ := hstep m (Nat.lt_succ_self m) _ hm
    simp only [runAllTasks_cons, runAllTasks_nil]
    refine ⟨hm1, ?_⟩
    rw [Finset.sum_range_succ, Nat.add_zero]
    exact Nat.add_le_add hsum hc

private theorem phase2_spec {N : ℕ} {st : TreeBuildState N}
    (hadj_leaf : ∀ b₁ b₂ u v, (u, v) ∈ st.leafEdges b₁ b₂ ↔
      u.1 ≤ v.1 ∧ st.adj u v = true ∧ InBlockPair N (treeDepth N) b₁ b₂ u v) :
    let res := runAllTasks treeBuildStep st (leafTaskList N)
    res.1.adj = st.adj ∧
    res.1.leafEdges = st.leafEdges ∧
    (∀ b₁ < numBlocks N, ∀ b₂ < numBlocks N,
      BlockNodeValid st.adj res.1.forest (treeDepth N) b₁ b₂) ∧
    res.2 ≤ (Finset.range (numBlocks N)).sum fun b₁ ↦
      (Finset.range (numBlocks N)).sum fun b₂ ↦
        6 * blockWidth N + 4 * (st.leafEdges b₁ b₂).length := by
  unfold leafTaskList
  let B := numBlocks N
  let d := treeDepth N
  have houter : ∀ (m : ℕ) (hm : m ≤ B),
      let res := runAllTasks treeBuildStep st
        ((List.range m).flatMap fun b₁ ↦ (List.range B).map fun b₂ ↦ .buildLeaf b₁ b₂)
      res.1.adj = st.adj ∧
      res.1.leafEdges = st.leafEdges ∧
      (∀ b₁ < m, ∀ b₂ < B, BlockNodeValid st.adj res.1.forest d b₁ b₂) ∧
      res.2 ≤ (Finset.range m).sum fun b₁ ↦
        (Finset.range B).sum fun b₂ ↦ 6 * blockWidth N + 4 * (st.leafEdges b₁ b₂).length := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [List.range_zero, List.flatMap_nil, runAllTasks_nil, Finset.range_zero, Finset.sum_empty]
      exact ⟨rfl, rfl, (fun _ h ↦ by omega), Nat.le_refl 0⟩
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, runAllTasks_append]
      dsimp only
      obtain ⟨hadj1, hle1, hval1, hcost1⟩ := ih (by omega)
      let st1 := (runAllTasks treeBuildStep st
        ((List.range m).flatMap fun b₁ ↦ (List.range B).map fun b₂ ↦ .buildLeaf b₁ b₂)).1
      let P : ℕ → TreeBuildState N → Prop := fun j s' ↦
        s'.adj = st.adj ∧ s'.leafEdges = st.leafEdges ∧
        (∀ b₁ < m, ∀ b₂ < B, BlockNodeValid st.adj s'.forest d b₁ b₂) ∧
        (∀ b₂ < j, BlockNodeValid st.adj s'.forest d m b₂)
      have hP0 : P 0 st1 := ⟨hadj1, hle1, hval1, fun _ h ↦ by omega⟩
      have hinner := runAllTasks_map_range treeBuildStep (fun b₂ ↦ TreeBuildTask.buildLeaf m b₂)
        B st1 P (fun b₂ ↦ 6 * blockWidth N + 4 * (st.leafEdges m b₂).length) hP0 (by
          intro j hj s' hPs
          rcases hPs with ⟨ha', hl', hv_prev, hv_cur⟩
          have hend : ∀ e ∈ s'.leafEdges m j, EndpointsInBlocks N d m j e.1 e.2 := by
            intro e he
            rw [hl'] at he
            exact inBlockPair_endpoints ((hadj_leaf m j e.1 e.2).mp he).2.2
          obtain ⟨hsub, hlen, heqv, hst_le⟩ := compressLeafBFS_spec m j (s'.leafEdges m j) hend
          refine ⟨⟨ha', hl', ?_, ?_⟩, ?_⟩
          · intro b₁ hb₁ b₂ hb₂
            have hf : s'.forest d b₁ b₂ = (treeBuildStep s' (.buildLeaf m j)).1.forest d b₁ b₂ := by
              have hne : b₁ ≠ m := by omega
              simp [treeBuildStep, hne]
            exact (hv_prev b₁ hb₁ b₂ hb₂).congr_forest hf
          · intro b₂ hb₂
            by_cases hbj : b₂ = j
            · subst hbj
              have hf : (treeBuildStep s' (.buildLeaf m b₂)).1.forest d m b₂ =
                  (compressLeafBFS m b₂ (s'.leafEdges m b₂)).1 := by
                simp [treeBuildStep, d]
              refine ⟨?_, ?_, ?_⟩
              · rw [hf]
                intro e he
                rcases hsub e he with h | h
                · exact hend e h
                · exact endpointsInBlocks_symm (hend (e.2, e.1) h)
              · rw [hf, levelWidth_depth]; exact hlen
              · intro x y
                rw [hf, heqv x y, hl']
                simp_rw [hadj_leaf]
                exact Iff.rfl
            · have hf : s'.forest d m b₂ = (treeBuildStep s' (.buildLeaf m j)).1.forest d m b₂ := by
                simp [treeBuildStep, hbj]
              exact (hv_cur b₂ (by omega)).congr_forest hf
          · change (compressLeafBFS m j (s'.leafEdges m j)).2 ≤ _
            rw [← hl']
            exact hst_le)
      dsimp only at hinner
      refine ⟨hinner.1.1, hinner.1.2.1, ?_, ?_⟩
      · intro b₁ hb₁ b₂ hb₂
        by_cases hbm : b₁ = m
        · subst hbm; exact hinner.1.2.2.2 b₂ hb₂
        · exact hinner.1.2.2.1 b₁ (by omega) b₂ hb₂
      · rw [Finset.sum_range_succ]
        exact Nat.add_le_add hcost1 hinner.2
  exact houter B (Nat.le_refl B)

private theorem phase3_level_spec {N ℓ : ℕ} (hℓ : ℓ < treeDepth N) {st : TreeBuildState N}
    (habove : ∀ l, ℓ + 1 ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
      BlockNodeValid st.adj st.forest l c₁ c₂) :
    let res := runAllTasks treeBuildStep st (levelInternalTaskList N ℓ)
    res.1.adj = st.adj ∧
    (∀ l, ℓ ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
      BlockNodeValid st.adj res.1.forest l c₁ c₂) ∧
    res.2 ≤ 4 ^ ℓ * (4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3)) := by
  unfold levelInternalTaskList
  let K := 2 ^ ℓ
  let C := 4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3)
  have houter : ∀ (m : ℕ) (hm : m ≤ K),
      let res := runAllTasks treeBuildStep st
        ((List.range m).flatMap fun b₁ ↦ (List.range K).map fun b₂ ↦ .buildInternal ℓ b₁ b₂)
      res.1.adj = st.adj ∧
      (∀ l, ℓ + 1 ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
        BlockNodeValid st.adj res.1.forest l c₁ c₂) ∧
      (∀ b₁ < m, ∀ b₂ < K, BlockNodeValid st.adj res.1.forest ℓ b₁ b₂) ∧
      res.2 ≤ m * (K * C) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [List.range_zero, List.flatMap_nil, runAllTasks_nil, zero_mul]
      exact ⟨rfl, habove, (fun _ h ↦ by omega), Nat.le_refl 0⟩
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, runAllTasks_append]
      dsimp only
      obtain ⟨ha1, hab1, hv1, hc1⟩ := ih (by omega)
      let st1 := (runAllTasks treeBuildStep st
        ((List.range m).flatMap fun b₁ ↦ (List.range K).map fun b₂ ↦ .buildInternal ℓ b₁ b₂)).1
      let P : ℕ → TreeBuildState N → Prop := fun j s' ↦
        s'.adj = st.adj ∧
        (∀ l, ℓ + 1 ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
          BlockNodeValid st.adj s'.forest l c₁ c₂) ∧
        (∀ b₁ < m, ∀ b₂ < K, BlockNodeValid st.adj s'.forest ℓ b₁ b₂) ∧
        (∀ b₂ < j, BlockNodeValid st.adj s'.forest ℓ m b₂)
      have hP0 : P 0 st1 := ⟨ha1, hab1, hv1, fun _ h ↦ by omega⟩
      have hinner := runAllTasks_map_range treeBuildStep
        (fun b₂ ↦ TreeBuildTask.buildInternal ℓ m b₂) K st1 P (fun _ ↦ C) hP0 (by
          intro j hj s' hPs
          rcases hPs with ⟨ha', hab', hv_prev, hv_cur⟩
          have hpow : 2 ^ (ℓ + 1) = 2 * K := by rw [pow_succ, Nat.mul_comm]
          have h00 := hab' (ℓ + 1) (Nat.le_refl _) hℓ (2 * m) (by omega) (2 * j) (by omega)
          have h01 := hab' (ℓ + 1) (Nat.le_refl _) hℓ (2 * m) (by omega) (2 * j + 1) (by omega)
          have h10 := hab' (ℓ + 1) (Nat.le_refl _) hℓ (2 * m + 1) (by omega) (2 * j) (by omega)
          have h11 := hab' (ℓ + 1) (Nat.le_refl _) hℓ (2 * m + 1) (by omega) (2 * j + 1) (by omega)
          obtain ⟨hend, hlen, heqv, hst_le⟩ := recomputeInternal_spec hℓ h00 h01 h10 h11
          refine ⟨⟨ha', ?_, ?_, ?_⟩, hst_le⟩
          · intro l hl1 hld c₁ hc₁ c₂ hc₂
            have hf : s'.forest l c₁ c₂ =
                (treeBuildStep s' (.buildInternal ℓ m j)).1.forest l c₁ c₂ := by
              have hne : ¬(l = ℓ ∧ c₁ = m ∧ c₂ = j) := fun h ↦ by omega
              simp [treeBuildStep, hne]
            exact (hab' l hl1 hld c₁ hc₁ c₂ hc₂).congr_forest hf
          · intro b₁ hb₁ b₂ hb₂
            have hf : s'.forest ℓ b₁ b₂ =
                (treeBuildStep s' (.buildInternal ℓ m j)).1.forest ℓ b₁ b₂ := by
              have hne : b₁ ≠ m := by omega
              simp [treeBuildStep, hne]
            exact (hv_prev b₁ hb₁ b₂ hb₂).congr_forest hf
          · intro b₂ hb₂
            by_cases hbj : b₂ = j
            · subst hbj
              have hf : (treeBuildStep s' (.buildInternal ℓ m b₂)).1.forest ℓ m b₂ =
                  (recomputeInternal s'.forest ℓ m b₂).1 := by simp [treeBuildStep]
              exact ⟨by rw [hf]; exact hend, by rw [hf]; exact hlen, by rw [hf]; exact heqv⟩
            · have hf : s'.forest ℓ m b₂ =
                  (treeBuildStep s' (.buildInternal ℓ m j)).1.forest ℓ m b₂ := by
                simp [treeBuildStep, hbj]
              exact (hv_cur b₂ (by omega)).congr_forest hf)
      dsimp only at hinner
      refine ⟨hinner.1.1, hinner.1.2.1, ?_, ?_⟩
      · intro b₁ hb₁ b₂ hb₂
        by_cases hbm : b₁ = m
        · subst hbm; exact hinner.1.2.2.2 b₂ hb₂
        · exact hinner.1.2.2.1 b₁ (by omega) b₂ hb₂
      · have hsumC : (Finset.range K).sum (fun _ ↦ C) = K * C := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [hsumC] at hinner
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hc1 hinner.2
  obtain ⟨ha, hab, hcur, hcost⟩ := houter K (Nat.le_refl K)
  refine ⟨ha, ?_, ?_⟩
  · intro l hl1 hld c₁ hc₁ c₂ hc₂
    by_cases hle : l = ℓ
    · subst hle; exact hcur c₁ hc₁ c₂ hc₂
    · exact hab l (by omega) hld c₁ hc₁ c₂ hc₂
  · have hKK : K * K = 4 ^ ℓ := by
      calc K * K = 2 ^ ℓ * 2 ^ ℓ := rfl
        _ = (2 * 2) ^ ℓ := (Nat.mul_pow 2 2 ℓ).symm
        _ = 4 ^ ℓ := rfl
    rw [← Nat.mul_assoc, hKK] at hcost
    exact hcost

private theorem phase3_spec {N : ℕ} :
    ∀ (k : ℕ), k ≤ treeDepth N →
      ∀ (st : TreeBuildState N),
        (∀ l, k ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
          BlockNodeValid st.adj st.forest l c₁ c₂) →
        let res := runAllTasks treeBuildStep st (internalTaskList N k)
        res.1.adj = st.adj ∧
        (∀ l ≤ treeDepth N, ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
          BlockNodeValid st.adj res.1.forest l c₁ c₂) ∧
        res.2 ≤ (Finset.range k).sum fun ℓ ↦
          4 ^ ℓ * (4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3))
  | 0, _, st, hge => by
    rw [internalTaskList, runAllTasks_nil, Finset.range_zero, Finset.sum_empty]
    exact ⟨rfl, (fun l hl ↦ hge l (Nat.zero_le _) hl), Nat.le_refl 0⟩
  | k + 1, hk, st, hge => by
    unfold internalTaskList
    rw [runAllTasks_append]
    dsimp only
    obtain ⟨ha1, hge1, hc1⟩ := phase3_level_spec (by omega) hge
    let st1 := (runAllTasks treeBuildStep st (levelInternalTaskList N k)).1
    have hge1' : ∀ l, k ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
        BlockNodeValid st1.adj st1.forest l c₁ c₂ := by
      rw [ha1]; exact hge1
    obtain ⟨ha2, hnodes2, hc2⟩ := phase3_spec k (by omega) st1 hge1'
    refine ⟨ha2.trans ha1, ?_, ?_⟩
    · rw [ha1] at hnodes2; exact hnodes2
    · exact le_trans (Nat.add_le_add hc1 hc2) (by rw [Finset.sum_range_succ, Nat.add_comm])

/-- **Direct build correctness and total step bound for `BlockPairTree.buildDirect`**:
for any `N ≥ 1` and initial edge list `E₀`, `BlockPairTree.buildDirect E₀` produces a valid
`BlockPairTree N` with `adj = adjOfEdgeList E₀` in at most
`5 * E₀.length + 18 * N * numBlocks N * (5 * α(6 * N) + 5)` total steps. -/
theorem BlockPairTree.buildDirect_spec {N : ℕ} (hN : 0 < N) (E₀ : List (Fin N × Fin N)) :
    let res := BlockPairTree.buildDirect E₀
    res.1.adj = adjOfEdgeList E₀ ∧
    res.1.Valid ∧
    res.2 ≤ 5 * E₀.length + 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) := by
  unfold BlockPairTree.buildDirect treeBuildTaskList
  rw [runAllTasks_append, runAllTasks_append, runAllTasks_append]
  dsimp only
  obtain ⟨ha1, -, hmem1, -, hsum1, hc1⟩ := phase1_spec E₀
  let r1 := runAllTasks treeBuildStep (TreeBuildState.empty N) (E₀.map .insertLeafEdge)
  have hadj_leaf : ∀ b₁ b₂ u v, (u, v) ∈ r1.1.leafEdges b₁ b₂ ↔
      u.1 ≤ v.1 ∧ r1.1.adj u v = true ∧ InBlockPair N (treeDepth N) b₁ b₂ u v := by
    intro b₁ b₂ u v
    rw [hmem1, ha1, adjOfEdgeList_eq_true_iff, inBlockPair_iff, levelWidth_depth]
    constructor
    · rintro ⟨e, he, hc, h1, h2⟩
      have hle : u.1 ≤ v.1 := by
        have := canonEdge_le e.1 e.2; rw [hc] at this; exact this
      exact ⟨hle, ⟨e, he, hc⟩, h1, h2⟩
    · rintro ⟨_, ⟨e, he, hc⟩, h1, h2⟩
      exact ⟨e, he, hc, h1, h2⟩
  obtain ⟨ha2, -, hleaf_val, hc2⟩ := phase2_spec hadj_leaf
  let r2 := runAllTasks treeBuildStep r1.1 (leafTaskList N)
  have hge_d : ∀ l, treeDepth N ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
      BlockNodeValid r2.1.adj r2.1.forest l c₁ c₂ := by
    intro l h1 h2 c₁ hc₁ c₂ hc₂
    have hld : l = treeDepth N := by omega
    subst hld
    rw [ha2]; exact hleaf_val c₁ hc₁ c₂ hc₂
  obtain ⟨ha3, hnodes3, hc3⟩ := phase3_spec (treeDepth N) (Nat.le_refl _) r2.1 hge_d
  let r3 := runAllTasks treeBuildStep r2.1 (internalTaskList N (treeDepth N))
  have hadj3 : r3.1.adj = adjOfEdgeList E₀ := ha3.trans (ha2.trans ha1)
  have hnodes3' : ∀ l ≤ treeDepth N, ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
      BlockNodeValid (adjOfEdgeList E₀) r3.1.forest l c₁ c₂ := by
    rw [ha2, ha1] at hnodes3; exact hnodes3
  have hroot_v := hnodes3' 0 (Nat.zero_le _) 0 (by simp) 0 (by simp)
  obtain ⟨-, -, hcomp_es, -, hroot_steps⟩ := ufSpanningForest_spec id (r3.1.forest 0 0 0)
  have hcomp_ok : ∀ x y : Fin N,
      (ufSpanningForest id (r3.1.forest 0 0 0)).2.1 x =
      (ufSpanningForest id (r3.1.forest 0 0 0)).2.1 y ↔ AdjConn (adjOfEdgeList E₀) x y := by
    intro x y
    rw [hcomp_es x y, adjConn_iff]
    have hrel : ∀ u v : Fin N,
        (∃ e ∈ r3.1.forest 0 0 0, u = e.1 ∧ v = e.2) ↔ (u, v) ∈ r3.1.forest 0 0 0 :=
      fun u v ↦ ⟨fun ⟨⟨a, b⟩, h, ha, hb⟩ ↦ ha ▸ hb ▸ h, fun h ↦ ⟨(u, v), h, rfl, rfl⟩⟩
    simp_rw [id, hrel]
    rw [hroot_v.eqv_iff x y]
    simp_rw [inBlockPair_zero, and_true]
  simp only [runAllTasks_cons, runAllTasks_nil, treeBuildStep, TreeBuildState.toTree]
  refine ⟨hadj3, ⟨hadj3.symm ▸ hnodes3', hadj3.symm ▸ hcomp_ok⟩, ?_⟩
  have hc2_le : r2.2 ≤ 18 * N * numBlocks N + 4 * E₀.length := by
    have hdist : ((Finset.range (numBlocks N)).sum fun b₁ ↦
        (Finset.range (numBlocks N)).sum fun b₂ ↦
          6 * blockWidth N + 4 * (r1.1.leafEdges b₁ b₂).length) =
        6 * (numBlocks N * (numBlocks N * blockWidth N)) + 4 * E₀.length := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum]
      rw [hsum1]
      have h1 : numBlocks N * (numBlocks N * (6 * blockWidth N)) =
          6 * (numBlocks N * (numBlocks N * blockWidth N)) := by
        rw [Nat.mul_left_comm (numBlocks N) 6, Nat.mul_left_comm (numBlocks N) 6]
      rw [h1]
    have hBs := numBlocks_mul_blockWidth_le N hN
    have hB_le : 6 * (numBlocks N * (numBlocks N * blockWidth N)) ≤ 18 * N * numBlocks N := by
      calc 6 * (numBlocks N * (numBlocks N * blockWidth N))
          ≤ 6 * (numBlocks N * (3 * N)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hBs)
        _ = 18 * N * numBlocks N := by ring
    exact le_trans hc2 (by rw [hdist]; exact Nat.add_le_add_right hB_le _)
  have hc3_le : r3.2 ≤ 12 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 3) := by
    have hα : ∀ ℓ, Nat.inverseAckermann (2 * levelWidth N ℓ) ≤ Nat.inverseAckermann (6 * N) :=
      fun ℓ ↦ Nat.inverseAckermann_mono (by have := levelWidth_le_three_mul N ℓ hN; omega)
    have h1 : ((Finset.range (treeDepth N)).sum fun ℓ ↦
        4 ^ ℓ * (4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3))) ≤
        ((Finset.range (treeDepth N)).sum fun ℓ ↦ 4 ^ ℓ * levelWidth N ℓ) *
          (4 * (5 * Nat.inverseAckermann (6 * N) + 3)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have ha := hα ℓ
      calc 4 ^ ℓ * (4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3))
          ≤ 4 ^ ℓ * (4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (6 * N) + 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 4 ^ ℓ * levelWidth N ℓ * (4 * (5 * Nat.inverseAckermann (6 * N) + 3)) := by ring
    have hsum := sum_four_pow_mul_levelWidth N hN
    have h2 : 3 * N * numBlocks N * (4 * (5 * Nat.inverseAckermann (6 * N) + 3)) =
        12 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 3) := by ring
    exact le_trans hc3 (le_trans h1 (by rw [← h2]; exact Nat.mul_le_mul_right _ hsum))
  have hroot_le : (ufSpanningForest id (r3.1.forest 0 0 0)).2.2 ≤
      6 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 3) := by
    have hlen : (r3.1.forest 0 0 0).length ≤ 6 * N := by
      have := hroot_v.length_le; have := levelWidth_le_three_mul N 0 hN; omega
    have hαN : Nat.inverseAckermann N ≤ Nat.inverseAckermann (6 * N) :=
      Nat.inverseAckermann_mono (by omega)
    have hB1 : 1 ≤ numBlocks N := numBlocks_pos N
    have h0 : 2 * N + (r3.1.forest 0 0 0).length * (5 * Nat.inverseAckermann N + 2) ≤
        6 * N * (5 * Nat.inverseAckermann (6 * N) + 3) := by
      have h1 := Nat.mul_le_mul hlen (show 5 * Nat.inverseAckermann N + 2 ≤
        5 * Nat.inverseAckermann (6 * N) + 2 by omega)
      have h3 : 6 * N * (5 * Nat.inverseAckermann (6 * N) + 3) =
          6 * N * (5 * Nat.inverseAckermann (6 * N) + 2) + 6 * N := by ring
      omega
    have hmulB : 6 * N * (5 * Nat.inverseAckermann (6 * N) + 3) ≤
        6 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 3) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hB1)
    omega
  have h18 : 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) =
      12 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 3) +
      6 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 3) +
      36 * N * numBlocks N := by ring
  have hr1 : r1.2 = E₀.length := hc1
  have h18_le_36 : 18 * N * numBlocks N ≤ 36 * N * numBlocks N :=
    Nat.mul_le_mul_right _ (by omega)
  change r1.2 + r2.2 + r3.2 + ((ufSpanningForest id (r3.1.forest 0 0 0)).2.2 + 0) ≤ _
  omega

/-- State invariant preserved by every `treeBuildStepGuarded`. -/
def TreeBuildStepInv {N : ℕ} (st : TreeBuildState N) : Prop :=
  (∀ b₁ b₂, (st.leafEdges b₁ b₂).length ≤ blockWidth N * blockWidth N) ∧
  (∀ ℓ ≤ treeDepth N, ∀ b₁ b₂, (st.forest ℓ b₁ b₂).length ≤ 2 * levelWidth N ℓ)

theorem treeBuildStep_cap {N : ℕ} (hN : 0 < N) (st : TreeBuildState N) (t : TreeBuildTask N)
    (hinv : TreeBuildStepInv st)
    (ht : ∀ ℓ b₁ b₂, t = .buildInternal ℓ b₁ b₂ → ℓ < treeDepth N) :
    (treeBuildStep st t).2 ≤ treeTaskCap N := by
  unfold treeBuildStep treeTaskCap
  cases t with
  | insertLeafEdge e =>
    dsimp only
    have h1 : 1 ≤ 5 * Nat.inverseAckermann (6 * N) + 6 := by omega
    have h2 : 1 ≤ 18 * N := by omega
    exact le_trans (by omega : 1 ≤ 18 * N) (Nat.le_mul_of_pos_right _ h1)
  | buildLeaf b₁ b₂ =>
    dsimp only
    have hbfs := compressLeafBFS_steps_le b₁ b₂ (st.leafEdges b₁ b₂)
    have hlen := hinv.1 b₁ b₂
    have hss := blockWidth_sq_le N hN
    have hs_le : blockWidth N ≤ 3 * N := by
      have := levelWidth_le_three_mul N (treeDepth N) hN
      rwa [levelWidth_depth] at this
    have h54 : 54 * N ≤ 18 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := by
      have : 3 ≤ 5 * Nat.inverseAckermann (6 * N) + 6 := by omega
      calc 54 * N = 18 * N * 3 := by omega
        _ ≤ 18 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := Nat.mul_le_mul_left _ this
    omega
  | buildInternal ℓ b₁ b₂ =>
    dsimp only
    have hℓ := ht ℓ b₁ b₂ rfl
    have hstep := recomputeInternal_steps_le hℓ
      (hinv.2 (ℓ + 1) hℓ (2 * b₁) (2 * b₂))
      (hinv.2 (ℓ + 1) hℓ (2 * b₁) (2 * b₂ + 1))
      (hinv.2 (ℓ + 1) hℓ (2 * b₁ + 1) (2 * b₂))
      (hinv.2 (ℓ + 1) hℓ (2 * b₁ + 1) (2 * b₂ + 1))
    have hw_le := levelWidth_le_three_mul N ℓ hN
    have hα : Nat.inverseAckermann (2 * levelWidth N ℓ) ≤ Nat.inverseAckermann (6 * N) :=
      Nat.inverseAckermann_mono (by omega)
    have h1 := Nat.mul_le_mul (show 4 * levelWidth N ℓ ≤ 18 * N by omega)
      (show 5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3 ≤
        5 * Nat.inverseAckermann (6 * N) + 6 by omega)
    omega
  | buildRootComp =>
    dsimp only
    have huf := (ufSpanningForest_spec id (st.forest 0 0 0)).2.2.2.2
    have hlen := hinv.2 0 (Nat.zero_le _) 0 0
    have hw_le := levelWidth_le_three_mul N 0 hN
    have hα : Nat.inverseAckermann N ≤ Nat.inverseAckermann (6 * N) :=
      Nat.inverseAckermann_mono (by omega)
    have h1 := Nat.mul_le_mul (show (st.forest 0 0 0).length ≤ 6 * N by omega)
      (show 5 * Nat.inverseAckermann N + 2 ≤ 5 * Nat.inverseAckermann (6 * N) + 2 by omega)
    have h2 : 6 * N * (5 * Nat.inverseAckermann (6 * N) + 2) ≤
        18 * N * (5 * Nat.inverseAckermann (6 * N) + 2) := Nat.mul_le_mul_right _ (by omega)
    have hmul : 18 * N * (5 * Nat.inverseAckermann (6 * N) + 6) =
        18 * N * (5 * Nat.inverseAckermann (6 * N) + 2) + 72 * N := by ring
    change (ufSpanningForest id (st.forest 0 0 0)).2.2 ≤ _
    omega

/-- Guarded version of `treeBuildStep` capping `leafEdges` updates at `blockWidth N ^ 2` (a no-op
for canonical `Nodup` inputs `E₀`, while making the per-task step cap `≤ treeTaskCap N` hold
unconditionally across arbitrary intermediate states for `runBudgetedStages_spec`). -/
def treeBuildStepGuarded {N : ℕ} (st : TreeBuildState N) (t : TreeBuildTask N) :
    TreeBuildState N × ℕ :=
  match t with
  | .insertLeafEdge e =>
    let c := canonEdge e.1 e.2
    let s := blockWidth N
    let b₁ := c.1.1 / s
    let b₂ := c.2.1 / s
    let cur := st.leafEdges b₁ b₂
    let nextList := if cur.length < s * s then c :: cur else cur
    ({ st with
        adj := fun x y ↦ if x = c.1 ∧ y = c.2 then true else st.adj x y
        leafEdges := fun a₁ a₂ ↦
          if a₁ = b₁ ∧ a₂ = b₂ then nextList else st.leafEdges a₁ a₂ }, 1)
  | .buildLeaf b₁ b₂ => treeBuildStep st (.buildLeaf b₁ b₂)
  | .buildInternal ℓ b₁ b₂ =>
    if ℓ < treeDepth N then treeBuildStep st (.buildInternal ℓ b₁ b₂) else (st, 0)
  | .buildRootComp => treeBuildStep st .buildRootComp

theorem treeBuildStepGuarded_preserves_inv {N : ℕ} (st : TreeBuildState N) (t : TreeBuildTask N)
    (hinv : TreeBuildStepInv st) :
    TreeBuildStepInv (treeBuildStepGuarded st t).1 := by
  cases t with
  | insertLeafEdge e =>
    refine ⟨fun b₁ b₂ ↦ ?_, hinv.2⟩
    dsimp only [treeBuildStepGuarded]
    split_ifs <;> have := hinv.1 b₁ b₂ <;> simp_all
  | buildLeaf b₁ b₂ =>
    refine ⟨hinv.1, fun ℓ hℓ a₁ a₂ ↦ ?_⟩
    dsimp only [treeBuildStepGuarded, treeBuildStep]
    split_ifs with hc
    · rcases hc with ⟨rfl, rfl, rfl⟩
      rw [levelWidth_depth]
      exact compressLeafBFS_len_le a₁ a₂ (st.leafEdges a₁ a₂)
    · exact hinv.2 ℓ hℓ a₁ a₂
  | buildInternal ℓ b₁ b₂ =>
    dsimp only [treeBuildStepGuarded]
    split_ifs with hlt
    · refine ⟨hinv.1, fun l hl a₁ a₂ ↦ ?_⟩
      dsimp only [treeBuildStep]
      split_ifs with hc
      · rcases hc with ⟨rfl, rfl, rfl⟩
        exact recomputeInternal_len_le st.forest l a₁ a₂
      · exact hinv.2 l hl a₁ a₂
    · exact hinv
  | buildRootComp => exact hinv

theorem treeBuildStepGuarded_cap {N : ℕ} (hN : 0 < N) (st : TreeBuildState N)
    (t : TreeBuildTask N) (hinv : TreeBuildStepInv st) :
    (treeBuildStepGuarded st t).2 ≤ treeTaskCap N := by
  cases t with
  | insertLeafEdge e =>
    exact treeBuildStep_cap hN st (.insertLeafEdge e) hinv (fun _ _ _ h ↦ by cases h)
  | buildLeaf b₁ b₂ =>
    exact treeBuildStep_cap hN st (.buildLeaf b₁ b₂) hinv (fun _ _ _ h ↦ by cases h)
  | buildInternal ℓ b₁ b₂ =>
    dsimp only [treeBuildStepGuarded]
    split_ifs with hlt
    · exact treeBuildStep_cap hN st (.buildInternal ℓ b₁ b₂) hinv
        (fun _ _ _ h ↦ by cases h; exact hlt)
    · exact Nat.zero_le _
  | buildRootComp =>
    exact treeBuildStep_cap hN st .buildRootComp hinv (fun _ _ _ h ↦ by cases h)

private theorem runAllTasks_guarded_eq {N : ℕ} {E₀ : List (Fin N × Fin N)}
    (hnd : E₀.Nodup) (hcan : ∀ e ∈ E₀, e.1.1 ≤ e.2.1) :
    runAllTasks treeBuildStepGuarded (TreeBuildState.empty N) (treeBuildTaskList N E₀) =
    runAllTasks treeBuildStep (TreeBuildState.empty N) (treeBuildTaskList N E₀) := by
  have hp1 : ∀ (pref suf : List (Fin N × Fin N)) (st : TreeBuildState N),
      (pref ++ suf).Nodup → (∀ e ∈ pref ++ suf, e.1.1 ≤ e.2.1) →
      (∀ b₁ b₂, (st.leafEdges b₁ b₂).length =
        (pref.filter fun e ↦ (canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
          (canonEdge e.1 e.2).2.1 / blockWidth N = b₂).length) →
      runAllTasks treeBuildStepGuarded st (suf.map .insertLeafEdge) =
      runAllTasks treeBuildStep st (suf.map .insertLeafEdge) := by
    intro pref suf
    induction suf generalizing pref with
    | nil => intro _ _ _ _; rw [List.map_nil, runAllTasks_nil, runAllTasks_nil]
    | cons e es ih =>
      intro st hnd_ps hcan_ps hlen_pref
      simp only [List.map_cons, runAllTasks_cons]
      let c := canonEdge e.1 e.2
      let b₁ := c.1.1 / blockWidth N
      let b₂ := c.2.1 / blockWidth N
      have htot : ((pref ++ [e]).filter fun f ↦
          (canonEdge f.1 f.2).1.1 / blockWidth N = b₁ ∧
          (canonEdge f.1 f.2).2.1 / blockWidth N = b₂).length ≤ blockWidth N * blockWidth N := by
        have hnd_pe : (pref ++ [e]).Nodup := by
          have : pref ++ e :: es = (pref ++ [e]) ++ es := by simp
          rw [this] at hnd_ps
          exact (List.nodup_append.mp hnd_ps).1
        have hcan_pe : ∀ f ∈ pref ++ [e], f.1.1 ≤ f.2.1 := fun f hf ↦ by
          apply hcan_ps f
          rcases List.mem_append.mp hf with h | h
          · exact List.mem_append_left _ h
          · obtain rfl := List.mem_singleton.mp h
            exact List.mem_append_right _ List.mem_cons_self
        exact leafEdges_nodup_len_le hnd_pe hcan_pe b₁ b₂
      have hlt : (st.leafEdges b₁ b₂).length < blockWidth N * blockWidth N := by
        rw [hlen_pref b₁ b₂]
        rw [filter_append_singleton_length] at htot
        have htrue : decide ((canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
            (canonEdge e.1 e.2).2.1 / blockWidth N = b₂) = true := by
          rw [decide_eq_true_eq]; exact ⟨rfl, rfl⟩
        simp only [htrue, ↓reduceIte] at htot
        omega
      have hstep_eq : treeBuildStepGuarded st (.insertLeafEdge e) =
          treeBuildStep st (.insertLeafEdge e) := by
        unfold treeBuildStepGuarded treeBuildStep
        dsimp only
        have hlt' : (st.leafEdges ((canonEdge e.1 e.2).1.1 / blockWidth N)
            ((canonEdge e.1 e.2).2.1 / blockWidth N)).length <
            blockWidth N * blockWidth N := hlt
        simp only [hlt', ↓reduceIte]
        congr 1
        congr 1
        funext a₁ a₂
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rfl
        · rfl
      rw [hstep_eq]
      have hih := ih (pref ++ [e]) (treeBuildStep st (.insertLeafEdge e)).1
        (by simpa [List.append_assoc] using hnd_ps)
        (fun f hf ↦ hcan_ps f (by simpa [List.append_assoc] using hf))
        (by
          intro a₁ a₂
          rw [filter_append_singleton_length]
          change (if a₁ = b₁ ∧ a₂ = b₂ then c :: st.leafEdges a₁ a₂
            else st.leafEdges a₁ a₂).length = _
          by_cases hab : a₁ = b₁ ∧ a₂ = b₂
          · rcases hab with ⟨rfl, rfl⟩
            have htrue : decide ((canonEdge e.1 e.2).1.1 / blockWidth N = b₁ ∧
                (canonEdge e.1 e.2).2.1 / blockWidth N = b₂) = true := by
              rw [decide_eq_true_eq]; exact ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, List.length_cons, htrue, hlen_pref]
          · have hfalse : decide ((canonEdge e.1 e.2).1.1 / blockWidth N = a₁ ∧
                (canonEdge e.1 e.2).2.1 / blockWidth N = a₂) = false := by
              rw [decide_eq_false_iff_not]
              exact fun ⟨h1, h2⟩ ↦ hab ⟨h1.symm, h2.symm⟩
            simp only [hab, ↓reduceIte, hfalse, Bool.false_eq_true, Nat.add_zero, hlen_pref])
      rw [hih]
  have hnon1 : ∀ (l : List (TreeBuildTask N)) (st : TreeBuildState N),
      (∀ t ∈ l, (∀ e, t ≠ .insertLeafEdge e) ∧
        ∀ ℓ b₁ b₂, t = .buildInternal ℓ b₁ b₂ → ℓ < treeDepth N) →
      runAllTasks treeBuildStepGuarded st l = runAllTasks treeBuildStep st l := by
    intro l
    induction l with
    | nil => intro _ _; rw [runAllTasks_nil, runAllTasks_nil]
    | cons t ts ih =>
      intro st hl
      simp only [runAllTasks_cons]
      have ht := hl t List.mem_cons_self
      have hstep_eq : treeBuildStepGuarded st t = treeBuildStep st t := by
        cases t with
        | insertLeafEdge e => exact absurd rfl (ht.1 e)
        | buildLeaf b₁ b₂ => rfl
        | buildInternal ℓ b₁ b₂ =>
          have hlt := ht.2 ℓ b₁ b₂ rfl
          simp [treeBuildStepGuarded, hlt]
        | buildRootComp => rfl
      rw [hstep_eq, ih _ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
  unfold treeBuildTaskList
  rw [List.append_assoc, List.append_assoc, runAllTasks_append, runAllTasks_append]
  have h1 := hp1 [] E₀ (TreeBuildState.empty N) (by simpa using hnd) (by simpa using hcan)
    (fun _ _ ↦ rfl)
  rw [h1]
  have h2 := hnon1 (leafTaskList N ++ (internalTaskList N (treeDepth N) ++ [.buildRootComp]))
    (runAllTasks treeBuildStep (TreeBuildState.empty N) (E₀.map .insertLeafEdge)).1 (by
      intro t ht
      simp only [List.mem_append, List.mem_singleton] at ht
      rcases ht with hleaf | (hint | rfl)
      · unfold leafTaskList at hleaf
        simp only [List.mem_flatMap, List.mem_map] at hleaf
        rcases hleaf with ⟨_, _, _, _, rfl⟩
        exact ⟨(fun _ h ↦ by cases h), (fun _ _ _ h ↦ by cases h)⟩
      · have hmem_int : ∀ k ≤ treeDepth N, ∀ x ∈ internalTaskList N k,
            (∀ e, x ≠ .insertLeafEdge e) ∧
            ∀ ℓ b₁ b₂, x = .buildInternal ℓ b₁ b₂ → ℓ < treeDepth N := by
          intro k
          induction k with
          | zero => intro _ _ hx; cases hx
          | succ k ihk =>
            intro hk x hx
            unfold internalTaskList at hx
            rcases List.mem_append.mp hx with hlev | hrest
            · unfold levelInternalTaskList at hlev
              simp only [List.mem_flatMap, List.mem_map] at hlev
              rcases hlev with ⟨_, _, _, _, rfl⟩
              exact ⟨(fun _ h ↦ by cases h), (fun ℓ _ _ h ↦ by cases h; omega)⟩
            · exact ihk (by omega) x hrest
        exact hmem_int (treeDepth N) (Nat.le_refl _) t hint
      · exact ⟨(fun _ h ↦ by cases h), (fun _ _ _ h ↦ by cases h)⟩)
  dsimp only
  rw [h2]

/-- **Staged build theorem for `BlockPairTree N` (used for Regime 1 → Regime 2 de-amortization)**:
whenever `E₀.length < N * numBlocks N * (5 * α(6 * N) + 6)` (for `N ≥ 1`, canonical `Nodup` `E₀`),
running `2 * numBlocks N + 1` budgeted stages of `runBudgetedStage treeBuildStepGuarded` with
per-stage budget `2 * treeTaskCap N = 36 * N * (5 * α(6 * N) + 6)` finishes the ENTIRE task list
`treeBuildTaskList N E₀` and produces the exact valid `BlockPairTree N` of `buildDirect E₀`. -/
theorem BlockPairTree.stagedBuild_spec {N : ℕ} (hN : 0 < N) {E₀ : List (Fin N × Fin N)}
    (hnd : E₀.Nodup) (hcan : ∀ e ∈ E₀, e.1.1 ≤ e.2.1)
    (hsparse : E₀.length < N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) :
    let res := runBudgetedStages treeBuildStepGuarded (2 * treeTaskCap N)
      (2 * numBlocks N + 1) (TreeBuildState.empty N) (treeBuildTaskList N E₀)
    res.2 = [] ∧
    res.1.toTree = (BlockPairTree.buildDirect E₀).1 ∧
    res.1.toTree.adj = adjOfEdgeList E₀ ∧
    res.1.toTree.Valid := by
  have hinv0 : TreeBuildStepInv (TreeBuildState.empty N) :=
    ⟨fun _ _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ Nat.zero_le _⟩
  have hdirect := BlockPairTree.buildDirect_spec hN E₀
  dsimp only [BlockPairTree.buildDirect] at hdirect
  have heq := runAllTasks_guarded_eq hnd hcan
  have hcost_le : (runAllTasks treeBuildStepGuarded (TreeBuildState.empty N)
      (treeBuildTaskList N E₀)).2 ≤ 2 * numBlocks N * treeTaskCap N := by
    rw [heq]
    have h1 := hdirect.2.2
    have h2 : 5 * E₀.length + 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤
        23 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) := by
      have hmul : 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤
          18 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) := by
        rw [Nat.mul_assoc 18 N (numBlocks N), Nat.mul_assoc 18]
        exact Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left _ (by omega))
      omega
    have h3 : 2 * numBlocks N * treeTaskCap N =
        36 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) := by
      unfold treeTaskCap; ring
    omega
  have hst := runBudgetedStages_spec treeBuildStepGuarded TreeBuildStepInv (treeTaskCap N)
    treeBuildStepGuarded_preserves_inv (treeBuildStepGuarded_cap hN)
    (2 * numBlocks N) (TreeBuildState.empty N) (treeBuildTaskList N E₀) hinv0 hcost_le
  dsimp only at hst ⊢
  have htree : (runBudgetedStages treeBuildStepGuarded (2 * treeTaskCap N) (2 * numBlocks N + 1)
      (TreeBuildState.empty N) (treeBuildTaskList N E₀)).1.toTree =
      (BlockPairTree.buildDirect E₀).1 := by
    unfold BlockPairTree.buildDirect
    rw [hst.2, heq]
  exact ⟨hst.1, htree, htree.symm ▸ hdirect.1, htree.symm ▸ hdirect.2.1⟩

/-- Initial `TreeBuildState.empty N` satisfies `TreeBuildStepInv`, and on any canonical `Nodup`
sparse edge list `E₀`, the guarded sequential run `runAllTasks treeBuildStepGuarded` finishes
with total cost `≤ 2 * numBlocks N * treeTaskCap N` and produces the exact valid
`BlockPairTree N` on `adjOfEdgeList E₀`. -/
theorem BlockPairTree.runAllTasks_guarded_spec {N : ℕ} (hN : 0 < N) {E₀ : List (Fin N × Fin N)}
    (hnd : E₀.Nodup) (hcan : ∀ e ∈ E₀, e.1.1 ≤ e.2.1)
    (hsparse : E₀.length < N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) :
    TreeBuildStepInv (TreeBuildState.empty N) ∧
    let full := runAllTasks treeBuildStepGuarded (TreeBuildState.empty N) (treeBuildTaskList N E₀)
    full.1.toTree.adj = adjOfEdgeList E₀ ∧
    full.1.toTree.Valid ∧
    full.2 ≤ 2 * numBlocks N * treeTaskCap N := by
  have hinv0 : TreeBuildStepInv (TreeBuildState.empty N) :=
    ⟨fun _ _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ Nat.zero_le _⟩
  have hdirect := BlockPairTree.buildDirect_spec hN E₀
  dsimp only [BlockPairTree.buildDirect] at hdirect
  have heq := runAllTasks_guarded_eq hnd hcan
  have hcost_le : (runAllTasks treeBuildStepGuarded (TreeBuildState.empty N)
      (treeBuildTaskList N E₀)).2 ≤ 2 * numBlocks N * treeTaskCap N := by
    rw [heq]
    have h1 := hdirect.2.2
    have h2 : 5 * E₀.length + 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤
        23 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) := by
      have hmul : 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤
          18 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) := by
        rw [Nat.mul_assoc 18 N (numBlocks N), Nat.mul_assoc 18]
        exact Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left _ (by omega))
      omega
    have h3 : 2 * numBlocks N * treeTaskCap N =
        36 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)) := by
      unfold treeTaskCap; ring
    omega
  refine ⟨hinv0, ?_, ?_, hcost_le⟩
  · rw [heq]; exact hdirect.1
  · rw [heq]; exact hdirect.2.1

end

end Papers.arxiv_2602_23401
