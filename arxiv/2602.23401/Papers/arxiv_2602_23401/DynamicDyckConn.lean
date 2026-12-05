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

public import Papers.arxiv_2602_23401.DynamicDyckBlockBuild
public import Papers.arxiv_2602_23401.DynamicDyckClusterUpdate

import Mathlib.Tactic.Ring

/-!
# De-Amortized Fully Dynamic Connectivity (`DynConn N`)

Combines the Regime 1 sparse clustering index (`ClusterForest N`, `O(N + m₀)` preprocessing and
`O(N · α(6 * N))` worst-case updates for `4 * B + 2` steps) and the Regime 2 dense sparsification
tree (`BlockPairTree N`, `O(m₀ + N · B · α(6 * N))` preprocessing and `O(N · α(6 * N))` worst-case
updates forever) via staged background construction and 2-for-1 replay into an unbounded fully
dynamic undirected connectivity data structure `DynConn N`:

- **`DynConn.init` & `DynConn.init_spec`**: `O(N + m₀)` preprocessing (`≤ 19 * N + 36 * m₀ + 1`
  steps), branching at `m₀ < N * numBlocks N * (5 * α(6 * N) + 6)` between immediate `.direct`
  `BlockPairTree.buildDirect` and `.building` (`ClusterForest.init` + staged background build).
- **`DynConn.update` & `DynConn.update_spec`**: `O(N · α(6 * N))` worst-case per single-edge
  insertion/deletion (`≤ dynConnUpdateCap N`) for **arbitrarily long** update sequences:
  - `.building`: `2 * B + 1` stages of `runBudgetedStage` (`2 * treeTaskCap N` per stage) finish
    `BlockPairTree` while `ClusterForest` serves live queries and queues updates.
  - `.replaying`: replays `2` queued updates into `BlockPairTree` per real update while
    `ClusterForest` serves live queries, catching up within `≤ 2 * B + 1` more steps (total
    `≤ 4 * B + 2 = clusterHorizon N`) and transitioning permanently to `.direct`.
  - `.direct`: delegates directly to `BlockPairTree.update`.
- **`DynConn.comp` & `DynConn.query_spec`**: `O(1)` (`1`-step) exact connectivity queries via
  `comp x = comp y ↔ AdjConn adj x y`.
-/

namespace Papers.arxiv_2602_23401

public section

/-- Sequential application of a list of connectivity operations to an adjacency matrix. -/
def applyConnOps {N : ℕ} (adj : Fin N → Fin N → Bool) (ops : List (ConnOp N)) :
    Fin N → Fin N → Bool :=
  ops.foldl applyConnOp adj

/-- De-amortized fully dynamic undirected connectivity index on `Fin N`. -/
inductive DynConn (N : ℕ) where
  /-- Permanent Regime 2 mode served directly by `BlockPairTree N`. -/
  | direct (tree : BlockPairTree N)
  /-- Background build mode: `cf` serves live updates while `buildSt`/`remTasks` complete
  `BlockPairTree N` over `remStages` budgeted stages, queueing updates in `queue`. -/
  | building (cf : ClusterForest N) (buildSt : TreeBuildState N)
      (remTasks : List (TreeBuildTask N)) (queue : List (ConnOp N)) (remStages : ℕ)
  /-- Replay mode: `cf` serves live updates while `tree` replays `2` ops from `queue` per real
  update until caught up, then transitions permanently to `.direct`. -/
  | replaying (cf : ClusterForest N) (tree : BlockPairTree N) (queue : List (ConnOp N))

/-- Current canonical adjacency matrix tracked by `DynConn N`. -/
def DynConn.adj {N : ℕ} : DynConn N → (Fin N → Fin N → Bool)
  | .direct tree => tree.adj
  | .building cf _ _ _ _ => cf.adj
  | .replaying cf _ _ => cf.adj

/-- Current `O(1)` component representative table exposed by `DynConn N`. -/
def DynConn.comp {N : ℕ} : DynConn N → (Fin N → Fin N)
  | .direct tree => tree.comp
  | .building cf _ _ _ _ => cf.comp
  | .replaying cf _ _ => cf.comp

/-- Exact `O(1)` (`1`-step) connectivity query on `DynConn N`. -/
def DynConn.query {N : ℕ} (dc : DynConn N) (x y : Fin N) : Bool :=
  decide (dc.comp x = dc.comp y)

/-- Worst-case per-update step cap of `DynConn.update` (`O(N · α(6 * N))`). -/
@[expose] def dynConnUpdateCap (N : ℕ) : ℕ :=
  2100 * N * (5 * Nat.inverseAckermann (6 * N) + 50)

/-- Sparsity threshold separating Regime 1 (`ClusterForest` + staged build) from Regime 2
(immediate `BlockPairTree.buildDirect`). -/
@[expose] def dynConnSparseThresh (N : ℕ) : ℕ :=
  N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6)

/-- Initialize `DynConn N` from a canonical `Nodup` edge list `E₀` in `O(N + m₀)` steps. -/
def DynConn.init {N : ℕ} (E₀ : List (Fin N × Fin N)) : DynConn N × ℕ :=
  if E₀.length < dynConnSparseThresh N then
    let pcf := ClusterForest.init E₀
    (.building pcf.1 (TreeBuildState.empty N) (treeBuildTaskList N E₀) [] (2 * numBlocks N + 1),
      pcf.2 + 1)
  else
    let pt := BlockPairTree.buildDirect E₀
    (.direct pt.1, pt.2 + 1)

/-- Execute one single-edge insertion or deletion on `DynConn N` in worst-case
`≤ dynConnUpdateCap N` steps. -/
def DynConn.update {N : ℕ} (dc : DynConn N) (op : ConnOp N) : DynConn N × ℕ :=
  match dc with
  | .direct tree =>
    let pt := tree.update op
    (.direct pt.1, pt.2 + 1)
  | .building cf buildSt remTasks queue remStages =>
    let pcf := cf.update op
    let pSt := runBudgetedStage treeBuildStepGuarded (2 * treeTaskCap N) buildSt remTasks 0
    let queue' := queue ++ [op]
    let steps := pcf.2 + pSt.2.2 + queue.length + 1
    match remStages with
    | 0 => (.direct pSt.1.toTree, steps)
    | 1 => (.replaying pcf.1 pSt.1.toTree queue', steps)
    | r + 2 => (.building pcf.1 pSt.1 pSt.2.1 queue' (r + 1), steps)
  | .replaying cf tree queue =>
    let queue1 := queue ++ [op]
    match queue1 with
    | op₁ :: op₂ :: rest =>
      let pt1 := tree.update op₁
      let pt2 := pt1.1.update op₂
      match rest with
      | [] => (.direct pt2.1, pt1.2 + pt2.2 + queue.length + 1)
      | _ :: _ =>
        let pcf := cf.update op
        (.replaying pcf.1 pt2.1 rest, pt1.2 + pt2.2 + pcf.2 + queue.length + 1)
    | [op₁] =>
      let pt1 := tree.update op₁
      (.direct pt1.1, pt1.2 + queue.length + 1)
    | [] => (.direct tree, 1)

/-- Well-formedness invariant of `DynConn N` across all three operating modes. -/
def DynConn.Valid {N : ℕ} : DynConn N → Prop
  | .direct tree => tree.Valid
  | .building cf buildSt remTasks queue remStages =>
    cf.Valid ∧
    TreeBuildStepInv buildSt ∧
    0 < remStages ∧
    cf.stepCount + remStages = 2 * numBlocks N + 1 ∧
    queue.length = cf.stepCount ∧
    (let full := runAllTasks treeBuildStepGuarded buildSt remTasks
     full.2 ≤ (remStages - 1) * treeTaskCap N ∧
     full.1.toTree.Valid ∧
     applyConnOps full.1.toTree.adj queue = cf.adj)
  | .replaying cf tree queue =>
    cf.Valid ∧
    tree.Valid ∧
    0 < queue.length ∧
    cf.stepCount + queue.length = clusterHorizon N ∧
    applyConnOps tree.adj queue = cf.adj

private theorem applyConnOps_nil {N : ℕ} (adj : Fin N → Fin N → Bool) :
    applyConnOps adj [] = adj := rfl

private theorem applyConnOps_cons {N : ℕ} (adj : Fin N → Fin N → Bool)
    (op : ConnOp N) (ops : List (ConnOp N)) :
    applyConnOps adj (op :: ops) = applyConnOps (applyConnOp adj op) ops := rfl

private theorem applyConnOps_append_singleton {N : ℕ} (adj : Fin N → Fin N → Bool)
    (ops : List (ConnOp N)) (op : ConnOp N) :
    applyConnOps adj (ops ++ [op]) = applyConnOp (applyConnOps adj ops) op := by
  unfold applyConnOps
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem numBlocks_le_two_mul_conn {N : ℕ} (hN : 0 < N) : numBlocks N ≤ 2 * N := by
  have hsq := numBlocks_sq_le N hN
  by_cases h1 : numBlocks N ≤ 1
  · omega
  · have h2 : 2 * numBlocks N ≤ numBlocks N * numBlocks N :=
      Nat.mul_le_mul_right (numBlocks N) (by omega)
    omega

/-- **Exact `O(1)` query specification for `DynConn N`**: whenever `dc.Valid`,
`dc.comp x = dc.comp y ↔ AdjConn dc.adj x y` (and equivalently `dc.query x y = true`). -/
theorem DynConn.query_spec {N : ℕ} {dc : DynConn N} (h : dc.Valid) (x y : Fin N) :
    (dc.comp x = dc.comp y ↔ AdjConn dc.adj x y) ∧
    (dc.query x y = true ↔ AdjConn dc.adj x y) := by
  have hcomp : dc.comp x = dc.comp y ↔ AdjConn dc.adj x y := by
    cases dc with
    | direct tree => exact h.comp_spec x y
    | building cf _ _ _ _ => exact h.1.comp_ok x y
    | replaying cf _ _ => exact h.1.comp_ok x y
  refine ⟨hcomp, ?_⟩
  unfold DynConn.query
  rw [decide_eq_true_eq]
  exact hcomp

/-- **Preprocessing specification (`O(N + m₀)` steps)**: for any `N ≥ 1` and canonical `Nodup`
edge list `E₀`, `DynConn.init E₀` produces a valid `DynConn N` with `adj = adjOfEdgeList E₀` in
strictly `≤ 19 * N + 36 * E₀.length + 1` steps. -/
theorem DynConn.init_spec {N : ℕ} (hN : 0 < N) {E₀ : List (Fin N × Fin N)}
    (hnd : E₀.Nodup) (hcan : ∀ e ∈ E₀, e.1.1 ≤ e.2.1) :
    let res := DynConn.init E₀
    res.1.adj = adjOfEdgeList E₀ ∧
    res.1.Valid ∧
    res.2 ≤ 19 * N + 36 * E₀.length + 1 := by
  unfold DynConn.init
  dsimp only
  by_cases hsp : E₀.length < dynConnSparseThresh N
  · simp only [hsp, ↓reduceIte]
    have hsp' : E₀.length < N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6) := hsp
    obtain ⟨hadj, hstep, hval, hsteps⟩ := ClusterForest.init_spec hnd hcan hsp'
    obtain ⟨hinv0, hadjT, hvalT, hcostT⟩ := BlockPairTree.runAllTasks_guarded_spec hN hnd hcan hsp'
    refine ⟨hadj, ⟨hval, hinv0, Nat.succ_pos _, by omega, by simp [hstep], ?_⟩, by omega⟩
    refine ⟨by simpa using hcostT, hvalT, ?_⟩
    rw [applyConnOps_nil, hadjT, hadj]
  · simp only [hsp, ↓reduceIte]
    obtain ⟨hadj, hval, hsteps⟩ := BlockPairTree.buildDirect_spec hN E₀
    refine ⟨hadj, hval, ?_⟩
    have hge : N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6) ≤ E₀.length := by
      unfold dynConnSparseThresh at hsp; omega
    have h18 : 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤ 18 * E₀.length := by
      have hle : N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤ E₀.length := by
        have : N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) ≤
            N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 6) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have heq : 18 * N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5) =
          18 * (N * numBlocks N * (5 * Nat.inverseAckermann (6 * N) + 5)) := by ring
      rw [heq]
      exact Nat.mul_le_mul_left 18 hle
    omega

/-- **Unbounded worst-case update specification (`O(N · α(6 * N))` steps)**: for any `N ≥ 1`, any
valid `DynConn N` state `dc`, and any single-edge update `op`, `dc.update op` produces a valid
`DynConn N` with `adj = applyConnOp dc.adj op` in strictly `≤ dynConnUpdateCap N` worst-case
steps. -/
theorem DynConn.update_spec {N : ℕ} (hN : 0 < N) {dc : DynConn N} (hv : dc.Valid)
    (op : ConnOp N) :
    let res := dc.update op
    res.1.adj = applyConnOp dc.adj op ∧
    res.1.Valid ∧
    res.2 ≤ dynConnUpdateCap N := by
  have hB_le : numBlocks N ≤ 2 * N := numBlocks_le_two_mul_conn hN
  have hcap_split : dynConnUpdateCap N =
      clusterUpdateCap N + 100 * N * (5 * Nat.inverseAckermann (6 * N) + 50) := by
    unfold dynConnUpdateCap; rw [clusterUpdateCap_eq_mul]; ring
  have h30_le : 30 * N * (5 * Nat.inverseAckermann (6 * N) + 6) ≤
      30 * N * (5 * Nat.inverseAckermann (6 * N) + 50) :=
    Nat.mul_le_mul_left _ (by omega)
  have h60_eq : 60 * N * (5 * Nat.inverseAckermann (6 * N) + 50) =
      2 * (30 * N * (5 * Nat.inverseAckermann (6 * N) + 50)) := by ring
  have h36_le : 2 * treeTaskCap N ≤ 36 * N * (5 * Nat.inverseAckermann (6 * N) + 50) := by
    have heq : 2 * treeTaskCap N = 36 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := by
      rw [treeTaskCap_eq_mul]; ring
    rw [heq]
    exact Nat.mul_le_mul_left _ (by omega)
  have h100_split : 100 * N * (5 * Nat.inverseAckermann (6 * N) + 50) =
      36 * N * (5 * Nat.inverseAckermann (6 * N) + 50) +
      60 * N * (5 * Nat.inverseAckermann (6 * N) + 50) +
      4 * N * (5 * Nat.inverseAckermann (6 * N) + 50) := by ring
  have h4N : 4 * N * (5 * Nat.inverseAckermann (6 * N) + 50) ≥ 200 * N := by
    have : 50 ≤ 5 * Nat.inverseAckermann (6 * N) + 50 := by omega
    calc 200 * N = 4 * N * 50 := by ring
      _ ≤ 4 * N * (5 * Nat.inverseAckermann (6 * N) + 50) := Nat.mul_le_mul_left _ this
  cases dc with
  | direct tree =>
    unfold DynConn.update DynConn.adj DynConn.Valid
    dsimp only
    obtain ⟨hadj, hval, hsteps⟩ := BlockPairTree.update_spec hN hv op
    refine ⟨hadj, hval, ?_⟩
    have : clusterUpdateCap N ≥ 0 := Nat.zero_le _
    omega
  | building cf buildSt remTasks queue remStages =>
    obtain ⟨hcfV, hinv, hrem_pos, hsum_st, hq_len, hfull_cost, hfull_val, hfull_adj⟩ := hv
    have hstep_lt : cf.stepCount < clusterHorizon N := by
      rw [clusterHorizon_eq_mul_add]; omega
    obtain ⟨hcf_adj, hcf_step, hcf_val, hcf_steps⟩ := ClusterForest.update_spec hN hcfV hstep_lt op
    have hstage := runBudgetedStage_inv_spec treeBuildStepGuarded TreeBuildStepInv
      (2 * treeTaskCap N) (treeTaskCap N) (Nat.le_refl _)
      treeBuildStepGuarded_preserves_inv (treeBuildStepGuarded_cap hN)
      remTasks buildSt 0 hinv (Nat.zero_le _)
    dsimp only at hstage
    obtain ⟨hinv', hrem_eq, hrem_cost, hstage_steps, hgtW⟩ := hstage
    have hq_le : queue.length ≤ 4 * N + 1 := by omega
    unfold DynConn.update
    dsimp only
    cases hrem : remStages with
    | zero => omega
    | succ r =>
      cases hr : r with
      | zero =>
        subst hr
        rw [hrem] at hfull_cost
        have hcost0 : (runAllTasks treeBuildStepGuarded buildSt remTasks).2 = 0 := by
          simp only [Nat.add_sub_cancel, Nat.zero_mul, Nat.le_zero] at hfull_cost; exact hfull_cost
        have hnil : (runBudgetedStage treeBuildStepGuarded (2 * treeTaskCap N)
            buildSt remTasks 0).2.1 = [] := by
          by_contra hne
          have := hgtW hne
          omega
        have hst_eq : (runBudgetedStage treeBuildStepGuarded (2 * treeTaskCap N)
            buildSt remTasks 0).1 = (runAllTasks treeBuildStepGuarded buildSt remTasks).1 := by
          rw [← hrem_eq, hnil, runAllTasks_nil]
        refine ⟨hcf_adj, ⟨hcf_val, hst_eq.symm ▸ hfull_val, ?_, ?_, ?_⟩, ?_⟩
        · simp
        · simp only [List.length_append, List.length_singleton]
          rw [clusterHorizon_eq_mul_add]; omega
        · rw [hst_eq, applyConnOps_append_singleton, hfull_adj, hcf_adj]
        · dsimp only; omega
      | succ r' =>
        subst hr
        rw [hrem] at hfull_cost
        have hnext_cost : (runAllTasks treeBuildStepGuarded
            (runBudgetedStage treeBuildStepGuarded (2 * treeTaskCap N) buildSt remTasks 0).1
            (runBudgetedStage treeBuildStepGuarded (2 * treeTaskCap N) buildSt remTasks 0).2.1).2 ≤
            ((r' + 1) - 1) * treeTaskCap N := by
          by_cases hnil : (runBudgetedStage treeBuildStepGuarded (2 * treeTaskCap N)
              buildSt remTasks 0).2.1 = []
          · rw [hnil, runAllTasks_nil]; exact Nat.zero_le _
          · have hgt := hgtW hnil
            have hmul : (r' + 1 + 1 - 1) * treeTaskCap N =
                ((r' + 1) - 1) * treeTaskCap N + treeTaskCap N := by
              have : r' + 1 + 1 - 1 = r' + 1 := by omega
              have : r' + 1 - 1 = r' := by omega
              rw [‹r' + 1 + 1 - 1 = r' + 1›, ‹r' + 1 - 1 = r'›, Nat.add_mul, Nat.one_mul]
            omega
        refine ⟨hcf_adj, ⟨hcf_val, hinv', Nat.succ_pos _, ?_, ?_, hnext_cost, ?_, ?_⟩, ?_⟩
        · omega
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [hrem_eq]; exact hfull_val
        · rw [hrem_eq, applyConnOps_append_singleton, hfull_adj, hcf_adj]
        · dsimp only; omega
  | replaying cf tree queue =>
    obtain ⟨hcfV, htreeV, hq_pos, hsum_hor, hq_adj⟩ := hv
    have hstep_lt : cf.stepCount < clusterHorizon N := by omega
    have hq_le : queue.length ≤ 8 * N + 2 := by
      rw [clusterHorizon_eq_mul_add] at hsum_hor; omega
    unfold DynConn.update
    dsimp only
    have hlen1 : (queue ++ [op]).length ≥ 2 := by
      rw [List.length_append, List.length_singleton]; omega
    cases hq1 : queue ++ [op] with
    | nil => rw [hq1] at hlen1; simp at hlen1
    | cons op₁ tail1 =>
      cases htail1 : tail1 with
      | nil => rw [hq1, htail1] at hlen1; simp at hlen1
      | cons op₂ rest =>
        dsimp only
        obtain ⟨hadj1, hval1, hst1⟩ := BlockPairTree.update_spec hN htreeV op₁
        obtain ⟨hadj2, hval2, hst2⟩ := BlockPairTree.update_spec hN hval1 op₂
        have happ_eq : applyConnOps (tree.update op₁).1.adj (op₂ :: rest) =
            applyConnOp cf.adj op := by
          rw [hadj1, ← applyConnOps_cons, ← htail1, ← hq1,
            applyConnOps_append_singleton, hq_adj]
        have hrest_adj : applyConnOps ((tree.update op₁).1.update op₂).1.adj rest =
            applyConnOp cf.adj op := by
          rw [hadj2, ← applyConnOps_cons]; exact happ_eq
        have hrest_len : rest.length + 1 = queue.length := by
          have := congrArg List.length hq1
          rw [List.length_append, List.length_singleton, htail1,
            List.length_cons, List.length_cons] at this
          omega
        cases hrest : rest with
        | nil =>
          dsimp only [DynConn.adj, DynConn.Valid]
          rw [hrest, applyConnOps_nil] at hrest_adj
          refine ⟨hrest_adj, hval2, ?_⟩
          have : clusterUpdateCap N ≥ 0 := Nat.zero_le _
          omega
        | cons op₃ rest' =>
          dsimp only [DynConn.adj, DynConn.Valid]
          obtain ⟨hcf_adj, hcf_step, hcf_val, hcf_steps⟩ :=
            ClusterForest.update_spec hN hcfV hstep_lt op
          refine ⟨hcf_adj, ⟨hcf_val, hval2, Nat.succ_pos _, ?_, ?_⟩, ?_⟩
          · rw [hrest] at hrest_len; omega
          · rw [← hrest, hrest_adj, hcf_adj]
          · omega

end

end Papers.arxiv_2602_23401
