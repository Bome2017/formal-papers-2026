module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.GreedyTree

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Local-Maximum Dual-Tree Merge State Machine

State machine, transition step, termination, and graph-completeness / priority-monotonicity
invariants for merging two compressed net-trees `T₁ : NetTree S₁` and `T₂ : NetTree S₂`
in $2^{O(\delta)}(|S_1| + |S_2|)$ time without sorting or global priority queues
(Lemma 2.3 / `lem:construction`, `main.tex:295-302`).

## Main definitions

- `MergeKind`, `MergeNode`, `MergeNode.prioLt`: nodes in the local-maximum conflict graph and
  their strict total priority order `(rad, isTree, id)`.
- `MergeState`: active graph (`nodes`, `active`, `outEdges`, `inDeg`), merged output maps
  (`placedLvl`, `placedPar`, `placedCh`), exact operation counter `steps`, and history logs.
- `mergeInit`, `mergeStep`, `mergeRun`: initialization, single ready-node pop, and terminating
  loop of the local-maximum merge.
- `MergeInv`: full inductive invariant, including exact graph completeness and the past-pop
  priority-monotonicity invariant.

## Main results

- `mergeInit_inv`: `mergeInit` satisfies `MergeInv`.
- `mergeStep_inv`: every step of `mergeStep` preserves `MergeInv` and strictly decreases the
  termination measure.
- `mergeRun_inv`, `mergeRun_done`: `mergeRun` terminates with `MergeInv` and no remaining
  poppable active nodes.
-/

public section

namespace Papers.arxiv_2603_22500

/-- Kind of node in the local-maximum dual-tree merge graph. -/
public inductive MergeKind (P : Type*) : Type _
  | tree (side : Bool) (bt : BallTree P)
  | cand (lvl : ℤ)

namespace MergeKind

/-- Whether a `MergeKind` is a tree node (`true`) or a candidate node (`false`). -/
public def isTree {P : Type*} : MergeKind P → Bool
  | .tree _ _ => true
  | .cand _ => false

/-- Whether a node of this kind can be popped (internal tree nodes and all candidates). -/
public def isPoppable {P : Type*} : MergeKind P → Bool
  | .tree _ (.leaf _) => false
  | .tree _ (.node _ _ _ _ _) => true
  | .cand _ => true

@[simp] public theorem isTree_tree {P : Type*} (s : Bool) (t : BallTree P) :
    (MergeKind.tree s t).isTree = true := by rfl

@[simp] public theorem isTree_cand {P : Type*} (k : ℤ) :
    (MergeKind.cand (P := P) k).isTree = false := by rfl

@[simp] public theorem isPoppable_leaf {P : Type*} (s : Bool) (p : P) :
    (MergeKind.tree s (.leaf p)).isPoppable = false := by rfl

@[simp] public theorem isPoppable_node {P : Type*} (s : Bool) (p : P) (r : ℝ) (l : ℤ)
    (lt rt : BallTree P) :
    (MergeKind.tree s (.node p r l lt rt)).isPoppable = true := by rfl

@[simp] public theorem isPoppable_cand {P : Type*} (k : ℤ) :
    (MergeKind.cand (P := P) k).isPoppable = true := by rfl

end MergeKind

/-- A node in the local-maximum dual-tree merge graph. -/
public structure MergeNode (P : Type*) where
  /-- Unique creation identifier. -/
  id : ℕ
  /-- Metric center point. -/
  pt : P
  /-- Graph radius (`32 * 2^s` for internal tree nodes, `0` for leaves, `8 * 2^k` for cands). -/
  rad : ℝ
  /-- Tree node or candidate node payload. -/
  kind : MergeKind P

namespace MergeNode

/-- Strict total priority order on `MergeNode`: larger `rad` first, then tree before cand,
then smaller `id` first (so spawned children with equal `rad` strictly decrease in priority). -/
public def prioLt {P : Type*} (a b : MergeNode P) : Prop :=
  a.rad < b.rad ∨
  (a.rad = b.rad ∧
    ((a.kind.isTree = false ∧ b.kind.isTree = true) ∨
      (a.kind.isTree = b.kind.isTree ∧ b.id < a.id)))

/-- `prioLt` implies `a.rad ≤ b.rad`. -/
public theorem prioLt_rad_le {P : Type*} {a b : MergeNode P} (h : prioLt a b) :
    a.rad ≤ b.rad := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- `prioLt` is irreflexive. -/
public theorem prioLt_irrefl {P : Type*} (a : MergeNode P) : ¬ prioLt a a := by
  rintro (hlt | ⟨_, (⟨h1, h2⟩ | ⟨_, hid⟩)⟩)
  · exact lt_irrefl _ hlt
  · rw [h1] at h2; exact Bool.false_ne_true h2
  · exact lt_irrefl _ hid

/-- `prioLt` is transitive. -/
public theorem prioLt_trans {P : Type*} {a b c : MergeNode P}
    (hab : prioLt a b) (hbc : prioLt b c) : prioLt a c := by
  rcases hab with h1 | ⟨heq1, ht1⟩
  · exact Or.inl (lt_of_lt_of_le h1 (prioLt_rad_le hbc))
  · rcases hbc with h2 | ⟨heq2, ht2⟩
    · exact Or.inl (heq1 ▸ h2)
    · refine Or.inr ⟨heq1.trans heq2, ?_⟩
      rcases ht1 with ⟨ha, hb⟩ | ⟨hab_t, haid⟩
      · rcases ht2 with ⟨hb', _⟩ | ⟨hbc_t, _⟩
        · rw [hb] at hb'; exact absurd hb' (by decide)
        · exact Or.inl ⟨ha, hbc_t ▸ hb⟩
      · rcases ht2 with ⟨hb, hc⟩ | ⟨hbc_t, hbid⟩
        · exact Or.inl ⟨hab_t.trans hb, hc⟩
        · exact Or.inr ⟨hab_t.trans hbc_t, hbid.trans haid⟩

/-- `prioLt` is asymmetric. -/
public theorem prioLt_asymm {P : Type*} {a b : MergeNode P} (h : prioLt a b) :
    ¬ prioLt b a :=
  fun h' ↦ prioLt_irrefl a (prioLt_trans h h')

/-- Any two nodes with distinct IDs are comparable under `prioLt`. -/
public theorem prioLt_trichotomy {P : Type*} {a b : MergeNode P} (hne : a.id ≠ b.id) :
    prioLt a b ∨ prioLt b a := by
  rcases lt_trichotomy a.rad b.rad with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · cases ha : a.kind.isTree <;> cases hb : b.kind.isTree
    · rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨hb.trans ha.symm, h1⟩⟩)
      · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨ha.trans hb.symm, h2⟩⟩)
    · exact Or.inl (Or.inr ⟨heq, Or.inl ⟨ha, hb⟩⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, Or.inl ⟨hb, ha⟩⟩)
    · rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨hb.trans ha.symm, h1⟩⟩)
      · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨ha.trans hb.symm, h2⟩⟩)
  · exact Or.inr (Or.inl hgt)

/-- Strict inequality on radii implies `prioLt`. -/
public theorem prioLt_of_rad_lt {P : Type*} {a b : MergeNode P} (h : a.rad < b.rad) :
    prioLt a b := Or.inl h

/-- Equal radius with `cand` vs `tree` gives `prioLt`. -/
public theorem prioLt_of_rad_eq_cand_tree {P : Type*} {a b : MergeNode P}
    (h : a.rad = b.rad) (ha : a.kind.isTree = false) (hb : b.kind.isTree = true) :
    prioLt a b := Or.inr ⟨h, Or.inl ⟨ha, hb⟩⟩

/-- Equal radius and same `isTree` flag with `b.id < a.id` gives `prioLt a b`. -/
public theorem prioLt_of_rad_eq_same_kind {P : Type*} {a b : MergeNode P}
    (h : a.rad = b.rad) (ht : a.kind.isTree = b.kind.isTree) (hid : b.id < a.id) :
    prioLt a b := Or.inr ⟨h, Or.inr ⟨ht, hid⟩⟩

end MergeNode

/-- Complete state of the local-maximum dual-tree merge algorithm. -/
public structure MergeState (P : Type*) where
  /-- Next fresh node ID. -/
  nextId : ℕ
  /-- Table of all created nodes (`id < nextId`). -/
  nodes : ℕ → Option (MergeNode P)
  /-- Currently active node IDs in the conflict graph. -/
  active : Finset ℕ
  /-- Directed outgoing conflict edges `u → v` (`prioLt v u`). -/
  outEdges : ℕ → Finset ℕ
  /-- In-degree of each active node (number of higher-priority active neighbors). -/
  inDeg : ℕ → ℕ
  /-- Merged birth levels assigned to placed points so far. -/
  placedLvl : P → Option (WithTop ℤ)
  /-- Merged parent map for placed points so far. -/
  placedPar : P → P
  /-- Merged children lists (appended in placement order, hence non-increasing in level). -/
  placedCh : P → List P
  /-- Exact operation counter (increments by `1 + nbrs.card` per popped node). -/
  steps : ℕ
  /-- ID of the popped node that spawned each node (`none` for initial 3 nodes). -/
  spawnParent : ℕ → Option ℕ
  /-- History of `(poppedNodeId, nbrsCard)` for complexity accounting. -/
  poppedLog : List (ℕ × ℕ)
  /-- Last blocking event `(blockerPoint, blockedLevel)` recorded per point `y`. -/
  lastBlocker : P → Option (P × ℤ)
  /-- Log of all subsequent (non-first) re-blocking events `(y, kStar, newBlocker)`. -/
  reblockLog : List (P × ℤ × P)
  /-- Log of all first-time blocking events per point `y`. -/
  firstBlockLog : List P

namespace MergeState

/-- Active nodes that have `inDeg = 0` and are poppable (internal tree nodes or candidates). -/
public noncomputable def readySet {P : Type*} (st : MergeState P) : Finset ℕ := by
  classical
  exact st.active.filter fun id ↦
    st.inDeg id = 0 ∧
      match st.nodes id with
      | some nd => nd.kind.isPoppable = true
      | none => false

/-- Connect a newly added node `c` (already in `nodes`) to a set of active nodes `targets`
satisfying `dist c.pt v.pt ≤ c.rad + v.rad`, updating `outEdges` and `inDeg`. -/
public noncomputable def connectToSet {P : Type*} [MetricSpace P]
    (st : MergeState P) (cid : ℕ) (cnd : MergeNode P) (targets : Finset ℕ) : MergeState P := by
  classical
  let hit := targets.filter fun vid ↦
    vid ≠ cid ∧
    match st.nodes vid with
    | some vnd => dist cnd.pt vnd.pt ≤ cnd.rad + vnd.rad
    | none => false
  let toOut := hit.filter fun vid ↦
    match st.nodes vid with
    | some vnd => MergeNode.prioLt vnd cnd
    | none => false
  let toIn := hit.filter fun vid ↦
    match st.nodes vid with
    | some vnd => MergeNode.prioLt cnd vnd
    | none => false
  exact
    { st with
      outEdges := fun id ↦
        if id = cid then st.outEdges cid ∪ toOut
        else if id ∈ toIn then insert cid (st.outEdges id)
        else st.outEdges id
      inDeg := fun id ↦
        if id = cid then st.inDeg cid + toIn.card
        else if id ∈ toOut then st.inDeg id + 1
        else st.inDeg id }

/-- Initial state for the slow path of `mergeNetTrees` (when `dist r₁ r₂ ≤ rad₁ + rad₂`). -/
public noncomputable def mergeInit {P : Type*} [MetricSpace P] {S₁ S₂ : Finset P}
    (T₁ : NetTree S₁) (T₂ : NetTree S₂) : MergeState P := by
  classical
  let b₁ := T₁.toBallTree
  let b₂ := T₂.toBallTree
  let L₂ : ℤ := Int.floor (Real.logb 2 (dist T₁.root T₂.root))
  let n₀ : MergeNode P := ⟨0, T₁.root, b₁.rad, .tree true b₁⟩
  let n₁ : MergeNode P := ⟨1, T₂.root, b₂.rad, .tree false b₂⟩
  let n₂ : MergeNode P := ⟨2, T₂.root, 8 * (2 : ℝ) ^ L₂, .cand L₂⟩
  let base : MergeState P :=
    { nextId := 3
      nodes := fun id ↦ if id = 0 then some n₀ else if id = 1 then some n₁
        else if id = 2 then some n₂ else none
      active := {0, 1, 2}
      outEdges := fun _ ↦ ∅
      inDeg := fun _ ↦ 0
      placedLvl := fun x ↦ if x = T₁.root then some ⊤ else none
      placedPar := fun _ ↦ T₁.root
      placedCh := fun _ ↦ []
      steps := 3
      spawnParent := fun _ ↦ none
      poppedLog := []
      lastBlocker := fun _ ↦ none
      reblockLog := []
      firstBlockLog := [] }
  let s1 := base.connectToSet 1 n₁ {2}
  exact s1.connectToSet 0 n₀ {1, 2}

/-- Single transition step of the local-maximum merge when `u ∈ st.readySet`. -/
public noncomputable def mergeStep {P : Type*} [MetricSpace P]
    (st : MergeState P) (uid : ℕ) (und : MergeNode P) : MergeState P := by
  classical
  let nbrs : Finset ℕ := st.outEdges uid
  let st0 : MergeState P :=
    { st with
      active := st.active.erase uid
      inDeg := fun id ↦ if id ∈ nbrs then st.inDeg id - 1 else st.inDeg id
      steps := st.steps + (1 + nbrs.card)
      poppedLog := (uid, nbrs.card) :: st.poppedLog }
  match und.kind with
  | .tree side (.node _ _ sl lt rt) =>
    let idL := st0.nextId
    let idR := st0.nextId + 1
    let idC := st0.nextId + 2
    let nL : MergeNode P := ⟨idL, lt.pt, lt.rad, .tree side lt⟩
    let nR : MergeNode P := ⟨idR, rt.pt, rt.rad, .tree side rt⟩
    let nC : MergeNode P := ⟨idC, rt.pt, 8 * (2 : ℝ) ^ (sl + 1), .cand (sl + 1)⟩
    let st1 : MergeState P :=
      { st0 with
        nextId := st0.nextId + 3
        nodes := fun id ↦
          if id = idL then some nL else if id = idR then some nR
          else if id = idC then some nC else st0.nodes id
        active := insert idC (insert idR (insert idL st0.active))
        outEdges := fun id ↦
          if id = idL ∨ id = idR ∨ id = idC then ∅ else st0.outEdges id
        inDeg := fun id ↦
          if id = idL ∨ id = idR ∨ id = idC then 0 else st0.inDeg id
        spawnParent := fun id ↦
          if id = idL ∨ id = idR ∨ id = idC then some uid else st0.spawnParent id }
    let st2 := st1.connectToSet idL nL nbrs
    let st3 := st2.connectToSet idR nR (insert idL nbrs)
    exact st3.connectToSet idC nC (insert idR (insert idL nbrs))
  | .tree _ (.leaf _) => exact st0
  | .cand k =>
    let y := und.pt
    let blockers : Finset ℕ := nbrs.filter fun vid ↦
      match st0.nodes vid with
      | some vnd =>
        match st0.placedLvl vnd.pt with
        | some ql => (k : WithTop ℤ) ≤ ql ∧ dist y vnd.pt < (2 : ℝ) ^ k
        | none => false
      | none => false
    if hb : blockers.Nonempty then
      -- Pick a closest blocker `bestVid ∈ blockers` minimizing `dist y vnd.pt`.
      let distOf (vid : ℕ) : ℝ :=
        match st0.nodes vid with
        | some vnd => dist y vnd.pt
        | none => 0
      let bestVid := (Finset.exists_min_image blockers distOf hb).choose
      let bPt : P :=
        match st0.nodes bestVid with
        | some vnd => vnd.pt
        | none => y
      let kStar : ℤ := Int.floor (Real.logb 2 (dist y bPt))
      let idC := st0.nextId
      let nC : MergeNode P := ⟨idC, y, 8 * (2 : ℝ) ^ kStar, .cand kStar⟩
      let newReblock :=
        match st0.lastBlocker y with
        | some _ => (y, k, bPt) :: st0.reblockLog
        | none => st0.reblockLog
      let newFirst :=
        match st0.lastBlocker y with
        | some _ => st0.firstBlockLog
        | none => y :: st0.firstBlockLog
      let st1 : MergeState P :=
        { st0 with
          nextId := st0.nextId + 1
          nodes := fun id ↦ if id = idC then some nC else st0.nodes id
          active := insert idC st0.active
          outEdges := fun id ↦ if id = idC then ∅ else st0.outEdges id
          inDeg := fun id ↦ if id = idC then 0 else st0.inDeg id
          spawnParent := fun id ↦ if id = idC then some uid else st0.spawnParent id
          lastBlocker := fun z ↦ if z = y then some (bPt, k) else st0.lastBlocker z
          reblockLog := newReblock
          firstBlockLog := newFirst }
      exact st1.connectToSet idC nC nbrs
    else
      let parCands : Finset ℕ := nbrs.filter fun vid ↦
        match st0.nodes vid with
        | some vnd =>
          match st0.placedLvl vnd.pt with
          | some ql => (k : WithTop ℤ) < ql ∧ dist y vnd.pt < 4 * (2 : ℝ) ^ k
          | none => false
        | none => false
      let parPt : P :=
        if hp : parCands.Nonempty then
          match st0.nodes hp.choose with
          | some vnd => vnd.pt
          | none => y
        else y
      exact
        { st0 with
          placedLvl := fun z ↦ if z = y then some (k : WithTop ℤ) else st0.placedLvl z
          placedPar := fun z ↦ if z = y then parPt else st0.placedPar z
          placedCh := fun z ↦ if z = parPt then st0.placedCh z ++ [y] else st0.placedCh z }

end MergeState

/-- Number of active tree nodes on the given side (`true` for `T₁`, `false` for `T₂`). -/
public noncomputable def activeTreeCount {P : Type*} (st : MergeState P) (side : Bool) : ℕ := by
  classical
  exact (st.active.filter fun id ↦
    match st.nodes id with
    | some ⟨_, _, _, .tree s _⟩ => s = side
    | _ => false).card

/-- Number of non-root points in `S₁ ∪ S₂` already placed in `st`. -/
public noncomputable def placedNonRootCount {P : Type*} (S₁ S₂ : Finset P) (root₁ : P)
    (st : MergeState P) : ℕ := by
  classical
  exact ((S₁ ∪ S₂).filter fun x ↦ x ≠ root₁ ∧ st.placedLvl x ≠ none).card

/-- Every entry `(u, deg)` in `st.poppedLog` satisfies `deg ≤ B`. -/
public def PoppedDegBound {P : Type*} (B : ℕ) (st : MergeState P) : Prop :=
  ∀ u deg, (u, deg) ∈ st.poppedLog → deg ≤ B

/-- Characterization of `PoppedDegBound`. -/
public theorem poppedDegBound_iff {P : Type*} (B : ℕ) (st : MergeState P) :
    PoppedDegBound B st ↔ ∀ u deg, (u, deg) ∈ st.poppedLog → deg ≤ B :=
  show ((∀ u deg, (u, deg) ∈ st.poppedLog → deg ≤ B) ↔ _) from Iff.rfl

/-- Fuel-based runner for `mergeStep`: pops `st.readySet.min'` until `readySet` is empty
or fuel reaches `0`. We prove below that fuel `measure(mergeInit)` always suffices to reach
`readySet = ∅`. -/
public noncomputable def mergeRunFuel {P : Type*} [MetricSpace P] :
    ℕ → MergeState P → MergeState P
  | 0, st => st
  | n + 1, st =>
    if h : st.readySet.Nonempty then
      let uid := st.readySet.min' h
      match st.nodes uid with
      | some und => mergeRunFuel n (st.mergeStep uid und)
      | none => st
    else st

/-- Core graph, tree-partition, telescoping, and past-pop invariant for the local-maximum merge
of two disjoint `NetTree`s `T₁ : NetTree S₁` and `T₂ : NetTree S₂`. -/
public structure MergeInv {P : Type*} [MetricSpace P] {S₁ S₂ : Finset P}
    (T₁ : NetTree S₁) (T₂ : NetTree S₂) (kFloor : ℤ) (st : MergeState P) : Prop where
  /-- Node table domain is `{id | id < nextId}`, and `nd.id = id`. -/
  nodes_dom : ∀ id, id < st.nextId ↔ (st.nodes id).isSome
  /-- Stored node IDs match their table indices. -/
  nodes_id : ∀ id nd, st.nodes id = some nd → nd.id = id
  /-- All active IDs are `< nextId`. -/
  active_lt : ∀ id ∈ st.active, id < st.nextId
  /-- Active tree nodes on side `true` lie in `T₁.toBallTree.subtrees`; on `false`, in `T₂`. -/
  tree_sub : ∀ id nd s bt, st.nodes id = some nd → nd.kind = .tree s bt →
    nd.pt = bt.pt ∧ nd.rad = bt.rad ∧
    (if s then bt ∈ T₁.toBallTree.subtrees else bt ∈ T₂.toBallTree.subtrees)
  /-- Every point in `S₁` belongs to a unique active side-`true` tree node; same for `S₂`. -/
  active_tree_part₁ : ∀ x ∈ S₁, ∃! id, id ∈ st.active ∧
    ∃ nd bt, st.nodes id = some nd ∧ nd.kind = .tree true bt ∧ x ∈ bt.ptList
  /-- Every point in `S₂` belongs to a unique active side-`false` tree node. -/
  active_tree_part₂ : ∀ x ∈ S₂, ∃! id, id ∈ st.active ∧
    ∃ nd bt, st.nodes id = some nd ∧ nd.kind = .tree false bt ∧ x ∈ bt.ptList
  /-- Every placed point lies in `S₁ ∪ S₂` and has an active tree node centered at it. -/
  placed_mem : ∀ x l, st.placedLvl x = some l →
    x ∈ S₁ ∨ x ∈ S₂
  /-- `T₁.root` is placed with level `⊤`. -/
  placed_root₁ : st.placedLvl T₁.root = some ⊤
  /-- Only `T₁.root` has placed level `⊤`. -/
  placed_ne_top : ∀ x, st.placedLvl x = some ⊤ → x = T₁.root
  /-- Every placed point is the center of an active tree node. -/
  placed_has_active_tree : ∀ x l, st.placedLvl x = some l →
    ∃ id ∈ st.active, ∃ nd s bt, st.nodes id = some nd ∧ nd.kind = .tree s bt ∧ nd.pt = x
  /-- Every candidate node has valid radius `8 * 2^k`, `kFloor ≤ k`, and point in
  `(S₁ ∪ S₂) \ {T₁.root}` with original level bound. -/
  cand_spec : ∀ id nd k, st.nodes id = some nd → nd.kind = .cand k →
    nd.rad = 8 * (2 : ℝ) ^ k ∧
    kFloor ≤ k ∧
    nd.pt ≠ T₁.root ∧
    ((nd.pt ∈ S₁ ∧ ((k - 1 : ℤ) : WithTop ℤ) ≤ T₁.level nd.pt) ∨
     (nd.pt ∈ S₂ ∧ ((k - 1 : ℤ) : WithTop ℤ) ≤ T₂.level nd.pt))
  /-- Active candidates are unplaced and have distinct points. -/
  active_cand_unplaced : ∀ id ∈ st.active, ∀ nd k,
    st.nodes id = some nd → nd.kind = .cand k → st.placedLvl nd.pt = none
  /-- At most one active candidate per point. -/
  active_cand_inj : ∀ id₁ ∈ st.active, ∀ id₂ ∈ st.active, ∀ nd₁ nd₂ k₁ k₂,
    st.nodes id₁ = some nd₁ → st.nodes id₂ = some nd₂ →
    nd₁.kind = .cand k₁ → nd₂.kind = .cand k₂ → nd₁.pt = nd₂.pt → id₁ = id₂
  /-- Every active candidate's point is the center of an active tree node. -/
  active_cand_has_tree : ∀ id ∈ st.active, ∀ nd k,
    st.nodes id = some nd → nd.kind = .cand k →
    ∃ tid ∈ st.active, ∃ tnd s bt,
      st.nodes tid = some tnd ∧ tnd.kind = .tree s bt ∧ tnd.pt = nd.pt
  /-- Every active candidate `(y, k)` with `lastBlocker y = none` sits at its initial level. -/
  unblocked_cand_lvl : ∀ id ∈ st.active, ∀ nd k,
    st.nodes id = some nd → nd.kind = .cand k → st.lastBlocker nd.pt = none →
    (nd.pt = T₂.root ∧ k = Int.floor (Real.logb 2 (dist T₁.root T₂.root))) ∨
    (nd.pt ∈ S₁ ∧ T₁.level nd.pt = ((k - 1 : ℤ) : WithTop ℤ)) ∨
    (nd.pt ∈ S₂ ∧ T₂.level nd.pt = ((k - 1 : ℤ) : WithTop ℤ))
  /-- Every non-root point in `S₁ ∪ S₂` is either placed, has an active candidate, or is a
  non-center point in some active internal tree node. -/
  point_status : ∀ x, x ∈ S₁ ∨ x ∈ S₂ →
    st.placedLvl x ≠ none ∨
    (∃ id ∈ st.active, ∃ nd k, st.nodes id = some nd ∧ nd.kind = .cand k ∧ nd.pt = x) ∨
    (∃ id ∈ st.active, ∃ nd s p r sl lt rt, st.nodes id = some nd ∧
      nd.kind = .tree s (.node p r sl lt rt) ∧ x ∈ (BallTree.node p r sl lt rt).ptList ∧ x ≠ p)
  /-- Telescoping contraction on `spawnParent`. -/
  spawn_spec : ∀ id nd pid, st.nodes id = some nd → st.spawnParent id = some pid →
    pid < id ∧ pid ∉ st.active ∧
    ∃ pnd, st.nodes pid = some pnd ∧
      dist nd.pt pnd.pt + nd.rad ≤ pnd.rad ∧ MergeNode.prioLt nd pnd
  /-- Every non-initial node (`3 ≤ id`) has a `spawnParent`. -/
  spawn_some : ∀ id, 3 ≤ id → id < st.nextId → (st.spawnParent id).isSome
  /-- Exact Graph Completeness Invariant on `outEdges` for active nodes. -/
  outEdges_iff : ∀ u ∈ st.active, ∀ v,
    v ∈ st.outEdges u ↔
      v ∈ st.active ∧
      ∃ und vnd, st.nodes u = some und ∧ st.nodes v = some vnd ∧
        dist und.pt vnd.pt ≤ und.rad + vnd.rad ∧ MergeNode.prioLt vnd und
  /-- Exact in-degree invariant on active nodes. -/
  inDeg_eq : ∀ v ∈ st.active,
    st.inDeg v = (st.active.filter fun u ↦ v ∈ st.outEdges u).card
  /-- **Past-Pop Priority-Monotonicity Invariant (M4)**: every already-popped node `p` has
  higher priority than every currently active node `v` within distance `p.rad + v.rad`. -/
  past_pop_prio : ∀ p, p < st.nextId → p ∉ st.active → ∀ v ∈ st.active,
    ∀ pnd vnd, st.nodes p = some pnd → st.nodes v = some vnd →
      dist pnd.pt vnd.pt ≤ pnd.rad + vnd.rad → MergeNode.prioLt vnd pnd
  /-- Every placed point `x ≠ T₁.root` has integer level, valid parent, `(N1)` and `(N2)`. -/
  placed_parent_spec : ∀ x (k : ℤ), st.placedLvl x = some (k : WithTop ℤ) →
    x ≠ T₁.root ∧
    ∃ ql, st.placedLvl (st.placedPar x) = some ql ∧
      (k : WithTop ℤ) < ql ∧ dist x (st.placedPar x) < 4 * (2 : ℝ) ^ k
  /-- Placed points satisfy `(N3)` packing. -/
  placed_packing : ∀ p lp q lq,
    st.placedLvl p = some lp → st.placedLvl q = some lq → p ≠ q →
    ∀ k : ℤ, (k : WithTop ℤ) ≤ lp → (k : WithTop ℤ) ≤ lq → (2 : ℝ) ^ k ≤ dist p q
  /-- Placed children lists match `placedPar`, are duplicate-free, and sorted non-increasing. -/
  placed_ch_nodup : ∀ p, (st.placedCh p).Nodup
  /-- Placed children membership matches `placedPar` on placed non-root points. -/
  placed_ch_mem : ∀ p c, c ∈ st.placedCh p ↔
    (∃ k : ℤ, st.placedLvl c = some (k : WithTop ℤ)) ∧ st.placedPar c = p
  /-- Placed children lists are sorted non-increasing by `placedLvl`. -/
  placed_ch_sorted : ∀ p, (st.placedCh p).Pairwise fun c₁ c₂ ↦
    ∀ l₁ l₂, st.placedLvl c₁ = some l₁ → st.placedLvl c₂ = some l₂ → l₂ ≤ l₁
  /-- Every popped node was recorded in `poppedLog` with its exact neighbor count, and `steps`
  equals `3 + ∑ (1 + deg)` over `poppedLog`. -/
  steps_eq : st.steps = 3 + (st.poppedLog.map fun e ↦ 1 + e.2).sum
  /-- `lastBlocker` records a closest blocker from the most recent blocking event of `y`. -/
  lastBlocker_spec : ∀ y a kPrev, st.lastBlocker y = some (a, kPrev) →
    y ≠ a ∧
    (∃ tid ∈ st.active, ∃ tnd s bt,
      st.nodes tid = some tnd ∧ tnd.kind = .tree s bt ∧ tnd.pt = y) ∧
    (∃ la, st.placedLvl a = some la ∧ (kPrev : WithTop ℤ) ≤ la) ∧
    dist y a < (2 : ℝ) ^ kPrev ∧
    ((y ∈ S₁ ∧ ((kPrev - 1 : ℤ) : WithTop ℤ) ≤ T₁.level y) ∨
     (y ∈ S₂ ∧ ((kPrev - 1 : ℤ) : WithTop ℤ) ≤ T₂.level y)) ∧
    (∃ id, id < st.nextId ∧ id ∉ st.active ∧
      ∃ nd, st.nodes id = some nd ∧ nd.pt = y ∧ nd.kind = .cand kPrev ∧
        nd.rad = 8 * (2 : ℝ) ^ kPrev) ∧
    (∀ id ∈ st.active, ∀ nd k, st.nodes id = some nd → nd.kind = .cand k → nd.pt = y →
      k = Int.floor (Real.logb 2 (dist y a))) ∧
    (∀ q lq, st.placedLvl q = some lq → ((kPrev + 1 : ℤ) : WithTop ℤ) ≤ lq →
      dist y a ≤ dist y q)
  /-- `firstBlockLog` has no duplicates and tracks points whose `lastBlocker` is `some`. -/
  firstBlockLog_nodup : st.firstBlockLog.Nodup
  /-- Membership in `firstBlockLog` matches `lastBlocker ≠ none`. -/
  firstBlockLog_mem : ∀ y, y ∈ st.firstBlockLog ↔ st.lastBlocker y ≠ none
  /-- Every point in `firstBlockLog` lies in `S₁ ∪ S₂`. -/
  firstBlockLog_sub : ∀ y ∈ st.firstBlockLog, y ∈ S₁ ∨ y ∈ S₂
  /-- Every entry `(y, k, b)` in `reblockLog` has unique `(y, k)`, strictly greater `k` than any
  active candidate of `y`, `y` at old level `≥ k`, `dist y b < 2^k`, and `b` placed at `k`
  or `k + 1`. -/
  reblockLog_nodup : (st.reblockLog.map fun e ↦ (e.1, e.2.1)).Nodup
  /-- Active candidates have strictly smaller level than any already-recorded `reblockLog` entry
  for the same point. -/
  reblockLog_lt_active : ∀ y k b, (y, k, b) ∈ st.reblockLog →
    ∀ id ∈ st.active, ∀ nd k', st.nodes id = some nd → nd.kind = .cand k' → nd.pt = y → k' < k
  /-- Packing and level specification for every entry `(y, k, b)` of `reblockLog`. -/
  reblockLog_spec : ∀ y k b, (y, k, b) ∈ st.reblockLog →
    st.lastBlocker y ≠ none ∧
    ((y ∈ S₁ ∧ (k : WithTop ℤ) ≤ T₁.level y) ∨ (y ∈ S₂ ∧ (k : WithTop ℤ) ≤ T₂.level y)) ∧
    dist y b < (2 : ℝ) ^ k ∧
    ∃ kb : ℤ, st.placedLvl b = some (kb : WithTop ℤ) ∧ (kb = k ∨ kb = k + 1)
  /-- Exact decomposition of total pops into tree splits, placements, first blockings, and
  subsequent re-blockings. -/
  popped_count_eq :
    st.poppedLog.length =
      (activeTreeCount st true - 1) +
      (activeTreeCount st false - 1) +
      placedNonRootCount S₁ S₂ T₁.root st +
      st.firstBlockLog.length + st.reblockLog.length
  /-- Status of any point `z ∈ S₁ ∪ S₂` relative to any level `k ≤ k_init(z)`: either already
  covered within `< 2^k` by a placed point of level `≥ k`, or represented by an active candidate
  at level `≥ k` or an active internal tree node of radius `≥ 16 * 2^k` with center within
  `< bt.rad / 4` of `z`. -/
  level_coverage_status : ∀ z (k : ℤ),
    ((z ∈ S₁ ∧ z ≠ T₁.root ∧ (k - 1 : WithTop ℤ) ≤ T₁.level z) ∨
     (z ∈ S₂ ∧ z ≠ T₂.root ∧ (k - 1 : WithTop ℤ) ≤ T₂.level z) ∨
     (z = T₂.root ∧ k ≤ Int.floor (Real.logb 2 (dist T₁.root T₂.root)))) →
    (∃ a la, st.placedLvl a = some la ∧ (k : WithTop ℤ) ≤ la ∧ dist z a < (2 : ℝ) ^ k) ∨
    (∃ id ∈ st.active, ∃ nd k', st.nodes id = some nd ∧ nd.kind = .cand k' ∧
      nd.pt = z ∧ k ≤ k') ∨
    (∃ id ∈ st.active, ∃ nd s bt, st.nodes id = some nd ∧ nd.kind = .tree s bt ∧
      z ∈ bt.ptList ∧ z ≠ bt.pt ∧ 16 * (2 : ℝ) ^ k ≤ bt.rad ∧ dist bt.pt z < bt.rad / 4)
  /-- Every already-placed non-root point `c` was placed by a popped candidate `(c, kc)`
  stored in `st.nodes`. -/
  placed_from_popped_cand : ∀ c (kc : ℤ), st.placedLvl c = some (kc : WithTop ℤ) →
    ∃ id, id < st.nextId ∧ id ∉ st.active ∧
      ∃ nd, st.nodes id = some nd ∧ nd.pt = c ∧ nd.kind = .cand kc ∧ nd.rad = 8 * (2 : ℝ) ^ kc
  /-- Every active node `v` with `spawnParent v = some pid` satisfies `pnd.rad ≥` any active
  tree node's parent radius, and for active tree nodes `bt` with `spawnParent`, `bt` is a child
  of the popped parent `pbt` in `T₁` or `T₂`. -/
  spawn_tree_child : ∀ id ∈ st.active, ∀ nd s bt pid,
    st.nodes id = some nd → nd.kind = .tree s bt → st.spawnParent id = some pid →
    ∃ pnd pbt, st.nodes pid = some pnd ∧ pnd.kind = .tree s pbt ∧
      ∃ sl lt rt, pbt = BallTree.node pbt.pt pbt.rad sl lt rt ∧ (bt = lt ∨ bt = rt)
  /-- Every active candidate `v` with `spawnParent v = some pid` has `pnd.rad / 32 ≤ 2 ^ oldLvl`
  for `v.pt` in `S₁` or `S₂`. -/
  spawn_cand_lvl : ∀ id ∈ st.active, ∀ nd k pid,
    st.nodes id = some nd → nd.kind = .cand k → st.spawnParent id = some pid →
    ∃ pnd, st.nodes pid = some pnd ∧
      ((nd.pt ∈ S₁ ∧ ∀ l : ℤ, T₁.level nd.pt = (l : WithTop ℤ) → pnd.rad / 32 ≤ (2 : ℝ) ^ l) ∨
       (nd.pt ∈ S₂ ∧ ∀ l : ℤ, T₂.level nd.pt = (l : WithTop ℤ) → pnd.rad / 32 ≤ (2 : ℝ) ^ l))

/-! ### Helper lemmas for `NetTree.toBallTree` subtrees and `connectToSet` -/

/-- Basic structural invariants for any subtree `bt ∈ T.toBallTree.subtrees`. -/
public theorem subtree_spec {P : Type*} [MetricSpace P] {S : Finset P} (T : NetTree S)
    {bt : BallTree P} (hbt : bt ∈ T.toBallTree.subtrees) :
    bt.pt ∈ bt.ptList ∧ (∀ z ∈ bt.ptList, z ∈ S) ∧ 0 ≤ bt.rad ∧ bt.ptList.Nodup := by
  have hgreedy := (BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree)
  have hu := hgreedy.2 bt hbt
  obtain ⟨q, hq, rem, hrem, _, rfl⟩ :=
    T.subtrees_toBallTreeAux_spec T.root T.root_mem (T.children T.root)
      (fun _ h ↦ h) (T.children_sorted T.root T.root_mem) (T.toBallTree_eq_aux ▸ hbt)
  refine ⟨hu.1, ?_, hu.2.1, ?_⟩
  · intro z hz
    rw [T.mem_ptList_toBallTreeAux_iff] at hz
    rcases hz with rfl | ⟨_, _, hzS, _⟩
    · exact hq
    · exact hzS
  · exact BallTree.nodup_of_mem_subtrees hgreedy.1 hbt

/-- Detailed structural invariants for any internal subtree
`BallTree.node p r sl lt rt ∈ T.toBallTree.subtrees`. -/
public theorem subtree_node_spec {P : Type*} [MetricSpace P] {S : Finset P} (T : NetTree S)
    {p : P} {r : ℝ} {sl : ℤ} {lt rt : BallTree P}
    (hbt : BallTree.node p r sl lt rt ∈ T.toBallTree.subtrees) :
    r = 32 * (2 : ℝ) ^ sl ∧
    p ∈ S ∧ rt.pt ∈ S ∧ rt.pt ≠ T.root ∧
    T.level rt.pt = (sl : WithTop ℤ) ∧ T.parent rt.pt = p ∧
    lt.pt = p ∧ lt.rad ≤ r ∧ rt.rad ≤ 16 * (2 : ℝ) ^ sl ∧
    dist p rt.pt < 4 * (2 : ℝ) ^ sl ∧
    lt ∈ T.toBallTree.subtrees ∧ rt ∈ T.toBallTree.subtrees ∧
    (∀ z ∈ (BallTree.node p r sl lt rt).ptList, z ∈ S ∧ dist p z < 8 * (2 : ℝ) ^ sl) ∧
    (∀ z ∈ (BallTree.node p r sl lt rt).ptList, z ≠ p →
      z ≠ T.root ∧ T.level z ≤ (sl : WithTop ℤ)) ∧
    (∀ z, z ∈ lt.ptList → z ∈ rt.ptList → False) := by
  have hgreedy := (BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree)
  have hu := hgreedy.2 (BallTree.node p r sl lt rt) hbt
  obtain ⟨q, hq, rem, hrem, hsort, haux⟩ :=
    T.subtrees_toBallTreeAux_spec T.root T.root_mem (T.children T.root)
      (fun _ h ↦ h) (T.children_sorted T.root T.root_mem) (T.toBallTree_eq_aux ▸ hbt)
  cases rem with
  | nil =>
    rw [T.toBallTreeAux_eq_leaf_of_nil q hq [] hrem rfl] at haux
    exact absurd haux (by simp)
  | cons c cs =>
    have hc_ch : c ∈ T.children q := hrem c (List.mem_cons_self ..)
    have hc_mem := (T.mem_children_iff q hq c).1 hc_ch
    have hc_S : c ∈ S := hc_mem.1
    rw [T.toBallTreeAux_eq_node_of_cons q hq (c :: cs) hrem rfl] at haux
    have hinj := BallTree.node.inj haux
    rcases hinj with ⟨hpq, hr_eq, hsl_eq, hlt_eq, hrt_eq⟩
    subst hpq; subst hsl_eq
    have hrt_pt : rt.pt = c := by rw [hrt_eq]; exact T.toBallTreeAux_pt c hc_S (T.children c) _
    have hlt_sub : lt ∈ T.toBallTree.subtrees :=
      BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees]) hbt
    have hrt_sub : rt ∈ T.toBallTree.subtrees :=
      BallTree.subtrees_trans (by simp [BallTree.subtrees_node, BallTree.self_mem_subtrees]) hbt
    have hnd : (BallTree.node p r (T.intLevel c) lt rt).ptList.Nodup :=
      BallTree.nodup_of_mem_subtrees hgreedy.1 hbt
    rw [BallTree.ptList_node, List.nodup_append] at hnd
    have hspec := subtree_spec T hbt
    refine ⟨hr_eq, hq, hrt_pt ▸ hc_S, hrt_pt ▸ hc_mem.2.1,
      hrt_pt ▸ (T.coe_intLevel hc_S hc_mem.2.1).symm, hrt_pt ▸ hc_mem.2.2,
      hu.2.2.2.2.1, hu.2.2.2.2.2.1, ?_, hu.2.2.2.2.2.2.2.1, hlt_sub, hrt_sub, ?_, ?_, ?_⟩
    · have := hu.2.2.2.2.2.2.1; rw [hr_eq] at this; linarith
    · intro z hz
      exact ⟨hspec.2.1 z hz, hu.2.2.2.2.2.2.2.2 z hz⟩
    · intro z hz hzp
      have hz_aux : z ∈ (T.toBallTreeAux p hq (c :: cs) hrem).ptList := by
        rw [T.toBallTreeAux_eq_node_of_cons p hq (c :: cs) hrem rfl, ← hr_eq, ← hlt_eq, ← hrt_eq]
        exact hz
      rw [T.mem_ptList_toBallTreeAux_iff] at hz_aux
      rcases hz_aux with rfl | ⟨c', hc', hzS, hanc⟩
      · exact absurd rfl hzp
      · have hc'_ch : c' ∈ T.children p := hrem c' hc'
        have hc'_mem := (T.mem_children_iff p hq c').1 hc'_ch
        have hlev_c' : T.level c' ≤ T.level c := by
          rw [List.mem_cons] at hc'
          rcases hc' with rfl | hcs
          · exact le_rfl
          · exact (List.pairwise_cons.1 hsort).1 c' hcs
        have hlev_z : T.level z ≤ T.level c' := (T.level_le_of_isAncestor hzS hanc).1
        have hlev_le : T.level z ≤ (T.intLevel c : WithTop ℤ) := by
          rw [T.coe_intLevel hc_S hc_mem.2.1]
          exact hlev_z.trans hlev_c'
        have hz_ne_root : z ≠ T.root := by
          intro hzr
          rw [hzr, T.level_root] at hlev_le
          exact absurd (top_le_iff.1 hlev_le) (WithTop.coe_ne_top)
        exact ⟨hz_ne_root, hlev_le⟩
    · intro z hzl hzr
      exact hnd.2.2 z hzl z hzr rfl

/-- Membership characterization for `MergeState.readySet`. -/
public theorem readySet_mem_iff {P : Type*} (st : MergeState P) (u : ℕ) :
    u ∈ st.readySet ↔
      u ∈ st.active ∧ st.inDeg u = 0 ∧
        ∃ nd, st.nodes u = some nd ∧ nd.kind.isPoppable = true := by
  classical
  unfold MergeState.readySet
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hact, hdeg, hpop⟩
    cases hnd : st.nodes u with
    | none => simp only [hnd, Bool.false_eq_true] at hpop
    | some nd => simp only [hnd] at hpop; exact ⟨hact, hdeg, nd, rfl, hpop⟩
  · rintro ⟨hact, hdeg, nd, hnd, hpop⟩
    exact ⟨hact, hdeg, by simp [hnd, hpop]⟩

/-- `connectToSet` preserves all non-graph fields of `MergeState`. -/
public theorem connectToSet_fields {P : Type*} [MetricSpace P]
    (st : MergeState P) (cid : ℕ) (cnd : MergeNode P) (targets : Finset ℕ) :
    let st' := st.connectToSet cid cnd targets
    st'.nextId = st.nextId ∧ st'.nodes = st.nodes ∧ st'.active = st.active ∧
    st'.placedLvl = st.placedLvl ∧ st'.placedPar = st.placedPar ∧ st'.placedCh = st.placedCh ∧
    st'.steps = st.steps ∧ st'.spawnParent = st.spawnParent ∧ st'.poppedLog = st.poppedLog ∧
    st'.lastBlocker = st.lastBlocker ∧ st'.reblockLog = st.reblockLog ∧
    st'.firstBlockLog = st.firstBlockLog := by
  unfold MergeState.connectToSet
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Master inductive graph-wiring lemma for `connectToSet`: wiring a fresh isolated node
`cid ∉ wired` against `targets ⊆ wired` (covering all conflicting neighbors in `wired`)
extends the exact `outEdges` and `inDeg` invariants from `wired` to `insert cid wired`
while leaving nodes outside `insert cid wired` untouched. -/
public theorem connectToSet_graph_step {P : Type*} [MetricSpace P]
    (st : MergeState P) (wired targets : Finset ℕ) (cid : ℕ) (cnd : MergeNode P)
    (hcid_not : cid ∉ wired)
    (htarg_sub : targets ⊆ wired)
    (hcid_node : st.nodes cid = some cnd)
    (hcid_out : st.outEdges cid = ∅)
    (hcid_in : st.inDeg cid = 0)
    (hcid_no_in : ∀ u ∈ wired, cid ∉ st.outEdges u)
    (htarg_cov : ∀ v ∈ wired, ∀ vnd, st.nodes v = some vnd →
      dist cnd.pt vnd.pt ≤ cnd.rad + vnd.rad → v ∈ targets)
    (hout_w : ∀ u ∈ wired, ∀ v,
      v ∈ st.outEdges u ↔
        v ∈ wired ∧ ∃ und vnd, st.nodes u = some und ∧ st.nodes v = some vnd ∧
          dist und.pt vnd.pt ≤ und.rad + vnd.rad ∧ MergeNode.prioLt vnd und)
    (hin_w : ∀ v ∈ wired,
      st.inDeg v = (wired.filter fun u ↦ v ∈ st.outEdges u).card) :
    let st' := st.connectToSet cid cnd targets
    (∀ u ∈ insert cid wired, ∀ v,
      v ∈ st'.outEdges u ↔
        v ∈ insert cid wired ∧ ∃ und vnd, st'.nodes u = some und ∧ st'.nodes v = some vnd ∧
          dist und.pt vnd.pt ≤ und.rad + vnd.rad ∧ MergeNode.prioLt vnd und) ∧
    (∀ v ∈ insert cid wired,
      st'.inDeg v = ((insert cid wired).filter fun u ↦ v ∈ st'.outEdges u).card) ∧
    (∀ u, u ∉ insert cid wired → st'.outEdges u = st.outEdges u ∧ st'.inDeg u = st.inDeg u) := by
  classical
  dsimp only
  set st' := st.connectToSet cid cnd targets with hst'_def
  have hst'_eq : st' = MergeState.connectToSet st cid cnd targets := rfl
  let hit := targets.filter fun vid ↦
    vid ≠ cid ∧
    match st.nodes vid with
    | some vnd => dist cnd.pt vnd.pt ≤ cnd.rad + vnd.rad
    | none => false
  let toOut := hit.filter fun vid ↦
    match st.nodes vid with
    | some vnd => MergeNode.prioLt vnd cnd
    | none => false
  let toIn := hit.filter fun vid ↦
    match st.nodes vid with
    | some vnd => MergeNode.prioLt cnd vnd
    | none => false
  have hnodes' : st'.nodes = st.nodes := (connectToSet_fields st cid cnd targets).2.1
  have hout_def : ∀ id, st'.outEdges id =
      if id = cid then st.outEdges cid ∪ toOut
      else if id ∈ toIn then insert cid (st.outEdges id)
      else st.outEdges id := by
    intro id; rw [hst'_eq]; unfold MergeState.connectToSet; rfl
  have hin_def : ∀ id, st'.inDeg id =
      if id = cid then st.inDeg cid + toIn.card
      else if id ∈ toOut then st.inDeg id + 1
      else st.inDeg id := by
    intro id; rw [hst'_eq]; unfold MergeState.connectToSet; rfl
  have hhit_iff : ∀ v, v ∈ hit ↔
      v ∈ wired ∧ ∃ vnd, st.nodes v = some vnd ∧ dist cnd.pt vnd.pt ≤ cnd.rad + vnd.rad := by
    intro v
    simp only [hit, Finset.mem_filter]
    constructor
    · rintro ⟨hvt, _, hdist⟩
      have hvw : v ∈ wired := htarg_sub hvt
      cases hnv : st.nodes v with
      | none => simp only [hnv, Bool.false_eq_true] at hdist
      | some vnd => simp only [hnv] at hdist; exact ⟨hvw, vnd, rfl, hdist⟩
    · rintro ⟨hvw, vnd, hnv, hdist⟩
      have hne : v ≠ cid := fun h ↦ hcid_not (h ▸ hvw)
      exact ⟨htarg_cov v hvw vnd hnv hdist, hne, by simp [hnv, hdist]⟩
  have htoOut_iff : ∀ v, v ∈ toOut ↔
      v ∈ wired ∧ ∃ vnd, st.nodes v = some vnd ∧
        dist cnd.pt vnd.pt ≤ cnd.rad + vnd.rad ∧ MergeNode.prioLt vnd cnd := by
    intro v
    simp only [toOut, Finset.mem_filter, hhit_iff]
    constructor
    · rintro ⟨⟨hvw, vnd, hnv, hdist⟩, hpr⟩
      simp only [hnv] at hpr
      exact ⟨hvw, vnd, hnv, hdist, hpr⟩
    · rintro ⟨hvw, vnd, hnv, hdist, hpr⟩
      exact ⟨⟨hvw, vnd, hnv, hdist⟩, by simp [hnv, hpr]⟩
  have htoIn_iff : ∀ v, v ∈ toIn ↔
      v ∈ wired ∧ ∃ vnd, st.nodes v = some vnd ∧
        dist cnd.pt vnd.pt ≤ cnd.rad + vnd.rad ∧ MergeNode.prioLt cnd vnd := by
    intro v
    simp only [toIn, Finset.mem_filter, hhit_iff]
    constructor
    · rintro ⟨⟨hvw, vnd, hnv, hdist⟩, hpr⟩
      simp only [hnv] at hpr
      exact ⟨hvw, vnd, hnv, hdist, hpr⟩
    · rintro ⟨hvw, vnd, hnv, hdist, hpr⟩
      exact ⟨⟨hvw, vnd, hnv, hdist⟩, by simp [hnv, hpr]⟩
  have hout_spec : ∀ u ∈ insert cid wired, ∀ v,
      v ∈ st'.outEdges u ↔
        v ∈ insert cid wired ∧ ∃ und vnd, st'.nodes u = some und ∧ st'.nodes v = some vnd ∧
          dist und.pt vnd.pt ≤ und.rad + vnd.rad ∧ MergeNode.prioLt vnd und := by
    intro u hu v
    rw [hnodes', hout_def u]
    rcases Finset.mem_insert.1 hu with hucid | huw
    · subst hucid
      simp only [↓reduceIte, hcid_out, Finset.empty_union, htoOut_iff]
      constructor
      · rintro ⟨hvw, vnd, hnv, hdist, hpr⟩
        exact ⟨Finset.mem_insert_of_mem hvw, cnd, vnd, hcid_node, hnv, hdist, hpr⟩
      · rintro ⟨hv_ins, und, vnd, hnu, hnv, hdist, hpr⟩
        rw [hcid_node] at hnu
        have huc : und = cnd := Option.some.inj hnu.symm
        rw [huc] at hdist hpr
        rcases Finset.mem_insert.1 hv_ins with hvcid | hvw
        · rw [hvcid, hcid_node] at hnv
          have hvc : vnd = cnd := Option.some.inj hnv.symm
          exact absurd (hvc ▸ hpr) (MergeNode.prioLt_irrefl cnd)
        · exact ⟨hvw, vnd, hnv, hdist, hpr⟩
    · have hucid : u ≠ cid := fun h ↦ hcid_not (h ▸ huw)
      simp only [hucid, ↓reduceIte]
      by_cases huIn : u ∈ toIn
      · simp only [huIn, ↓reduceIte, Finset.mem_insert, hout_w u huw v]
        rw [htoIn_iff] at huIn
        obtain ⟨_, und₀, hnu₀, hdist₀, hpr₀⟩ := huIn
        constructor
        · rintro (hvcid | ⟨hvw, und, vnd, hnu, hnv, hdist, hpr⟩)
          · rw [hvcid]
            exact ⟨Or.inl rfl, und₀, cnd, hnu₀, hcid_node,
              by rw [dist_comm, add_comm]; exact hdist₀, hpr₀⟩
          · exact ⟨Or.inr hvw, und, vnd, hnu, hnv, hdist, hpr⟩
        · rintro ⟨hv_ins, und, vnd, hnu, hnv, hdist, hpr⟩
          rcases hv_ins with hvcid | hvw
          · exact Or.inl hvcid
          · exact Or.inr ⟨hvw, und, vnd, hnu, hnv, hdist, hpr⟩
      · simp only [huIn, ↓reduceIte, hout_w u huw v]
        constructor
        · rintro ⟨hvw, und, vnd, hnu, hnv, hdist, hpr⟩
          exact ⟨Finset.mem_insert_of_mem hvw, und, vnd, hnu, hnv, hdist, hpr⟩
        · rintro ⟨hv_ins, und, vnd, hnu, hnv, hdist, hpr⟩
          rcases Finset.mem_insert.1 hv_ins with hvcid | hvw
          · rw [hvcid, hcid_node] at hnv
            have hvc : vnd = cnd := Option.some.inj hnv.symm
            rw [hvc] at hdist hpr
            exfalso; apply huIn; rw [htoIn_iff]
            exact ⟨huw, und, hnu, by rw [dist_comm, add_comm]; exact hdist, hpr⟩
          · exact ⟨hvw, und, vnd, hnu, hnv, hdist, hpr⟩
  refine ⟨hout_spec, ?_, ?_⟩
  · intro v hv
    rw [hin_def v]
    rcases Finset.mem_insert.1 hv with hvcid | hvw
    · rw [hvcid]
      simp only [↓reduceIte, hcid_in, zero_add]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, htoIn_iff]
      constructor
      · rintro ⟨huw, und, hnu, hdist, hpr⟩
        refine ⟨Or.inr huw, ?_⟩
        rw [hout_spec u (Finset.mem_insert_of_mem huw) cid, hnodes']
        exact ⟨Finset.mem_insert_self .., und, cnd, hnu, hcid_node,
          by rw [dist_comm, add_comm]; exact hdist, hpr⟩
      · rintro ⟨hu_ins, hmem⟩
        rw [hout_spec u (Finset.mem_insert.2 hu_ins) cid, hnodes'] at hmem
        obtain ⟨_, und, vnd, hnu, hnv, hdist, hpr⟩ := hmem
        rw [hcid_node] at hnv
        have hvc : vnd = cnd := Option.some.inj hnv.symm
        rw [hvc] at hdist hpr
        rcases hu_ins with hucid | huw
        · rw [hucid, hcid_node] at hnu
          have huc : und = cnd := Option.some.inj hnu.symm
          exact absurd (huc ▸ hpr) (MergeNode.prioLt_irrefl cnd)
        · exact ⟨huw, und, hnu, by rw [dist_comm, add_comm]; exact hdist, hpr⟩
    · have hvcid : v ≠ cid := fun h ↦ hcid_not (h ▸ hvw)
      simp only [hvcid, ↓reduceIte]
      have hfilt_eq : (wired.filter fun u ↦ v ∈ st'.outEdges u) =
          (wired.filter fun u ↦ v ∈ st.outEdges u) := by
        ext u
        simp only [Finset.mem_filter]
        refine and_congr_right fun huw ↦ ?_
        rw [hout_spec u (Finset.mem_insert_of_mem huw) v, hout_w u huw v, hnodes']
        constructor
        · rintro ⟨_, rest⟩; exact ⟨hvw, rest⟩
        · rintro ⟨_, rest⟩; exact ⟨Finset.mem_insert_of_mem hvw, rest⟩
      have hcid_mem_iff : v ∈ st'.outEdges cid ↔ v ∈ toOut := by
        rw [hout_def cid]
        simp only [↓reduceIte, hcid_out, Finset.empty_union]
      rw [Finset.filter_insert]
      by_cases hvOut : v ∈ toOut
      · simp only [hvOut, ↓reduceIte, hcid_mem_iff.2 hvOut, hin_w v hvw, hfilt_eq]
        rw [Finset.card_insert_of_notMem (by simp [hcid_not])]
      · simp only [hvOut, ↓reduceIte, hcid_mem_iff, hin_w v hvw, hfilt_eq]
  · intro u hu
    have hucid : u ≠ cid := fun h ↦ hu (h ▸ Finset.mem_insert_self ..)
    have huw : u ∉ wired := fun h ↦ hu (Finset.mem_insert_of_mem h)
    have huIn : u ∉ toIn := fun h ↦ huw (htoIn_iff u |>.1 h).1
    have huOut : u ∉ toOut := fun h ↦ huw (htoOut_iff u |>.1 h).1
    rw [hout_def u, hin_def u]
    simp [hucid, huIn, huOut]

/-- Initial state `mergeInit T₁ T₂` satisfies `MergeInv` whenever `Disjoint S₁ S₂` and
`kFloor ≤ ⌊log₂(dist T₁.root T₂.root)⌋`. -/
public theorem mergeInit_inv {P : Type*} [MetricSpace P] {S₁ S₂ : Finset P}
    (T₁ : NetTree S₁) (T₂ : NetTree S₂) (hdisj : Disjoint S₁ S₂)
    (kFloor : ℤ) (hkFloor : kFloor ≤ Int.floor (Real.logb 2 (dist T₁.root T₂.root))) :
    MergeInv T₁ T₂ kFloor (MergeState.mergeInit T₁ T₂) := by
  classical
  let b₁ := T₁.toBallTree
  let b₂ := T₂.toBallTree
  let L₂ : ℤ := Int.floor (Real.logb 2 (dist T₁.root T₂.root))
  let n₀ : MergeNode P := ⟨0, T₁.root, b₁.rad, .tree true b₁⟩
  let n₁ : MergeNode P := ⟨1, T₂.root, b₂.rad, .tree false b₂⟩
  let n₂ : MergeNode P := ⟨2, T₂.root, 8 * (2 : ℝ) ^ L₂, .cand L₂⟩
  let base : MergeState P :=
    { nextId := 3
      nodes := fun id ↦ if id = 0 then some n₀ else if id = 1 then some n₁
        else if id = 2 then some n₂ else none
      active := {0, 1, 2}
      outEdges := fun _ ↦ ∅
      inDeg := fun _ ↦ 0
      placedLvl := fun x ↦ if x = T₁.root then some ⊤ else none
      placedPar := fun _ ↦ T₁.root
      placedCh := fun _ ↦ []
      steps := 3
      spawnParent := fun _ ↦ none
      poppedLog := []
      lastBlocker := fun _ ↦ none
      reblockLog := []
      firstBlockLog := [] }
  let s1 := base.connectToSet 1 n₁ {2}
  let st := s1.connectToSet 0 n₀ {1, 2}
  have hst_eq : MergeState.mergeInit T₁ T₂ = st := rfl
  rw [hst_eq]
  have hf1 := connectToSet_fields base 1 n₁ {2}
  have hf2 := connectToSet_fields s1 0 n₀ {1, 2}
  have hnext : st.nextId = 3 := hf2.1.trans hf1.1
  have hnodes : st.nodes = base.nodes := hf2.2.1.trans hf1.2.1
  have hact : st.active = {0, 1, 2} := hf2.2.2.1.trans hf1.2.2.1
  have hplvl : st.placedLvl = base.placedLvl := hf2.2.2.2.1.trans hf1.2.2.2.1
  have hppar : st.placedPar = base.placedPar := hf2.2.2.2.2.1.trans hf1.2.2.2.2.1
  have hpch : st.placedCh = base.placedCh := hf2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.1
  have hsteps : st.steps = 3 := hf2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.1
  have hsp : st.spawnParent = base.spawnParent := hf2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.1
  have hplog : st.poppedLog = [] := hf2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.1
  have hlb : st.lastBlocker = base.lastBlocker :=
    hf2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.1
  have hrb : st.reblockLog = [] :=
    hf2.2.2.2.2.2.2.2.2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.1
  have hfb : st.firstBlockLog = [] :=
    hf2.2.2.2.2.2.2.2.2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2
  have hne_roots : T₂.root ≠ T₁.root := fun h ↦
    Finset.disjoint_left.1 hdisj T₁.root_mem (h ▸ T₂.root_mem)
  have hb₁_pt : b₁.pt = T₁.root := T₁.toBallTree_pt
  have hb₂_pt : b₂.pt = T₂.root := T₂.toBallTree_pt
  have hbase_id : ∀ id nd, base.nodes id = some nd → nd.id = id := by
    intro id nd h
    dsimp [base] at h
    split_ifs at h with h0 h1 h2
    · subst h0; exact (Option.some.inj h).symm ▸ rfl
    · subst h1; exact (Option.some.inj h).symm ▸ rfl
    · subst h2; exact (Option.some.inj h).symm ▸ rfl
  have hgraph1 := connectToSet_graph_step base {2} {2} 1 n₁ (by decide) (by rfl)
    (by simp [base]) rfl rfl (by simp [base]) (fun v hv _ _ _ ↦ hv)
    (by
      intro u hu v
      simp only [Finset.mem_singleton] at hu; subst hu
      change v ∈ (∅ : Finset ℕ) ↔ _
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hv, und, vnd, hnu, hnv, _, hpr⟩
      rw [Finset.mem_singleton] at hv
      rw [hv] at hnv
      rw [hnu] at hnv
      have heq := Option.some.inj hnv
      exact MergeNode.prioLt_irrefl _ (heq ▸ hpr))
    (by intro v hv; simp [base])
  have hgraph2 := connectToSet_graph_step s1 ({1, 2} : Finset ℕ) {1, 2} 0 n₀ (by decide) (by rfl)
    (by rw [hf1.2.1]; simp [base])
    (by exact (hgraph1.2.2 0 (by decide)).1) (by exact (hgraph1.2.2 0 (by decide)).2)
    (by
      intro u hu
      rw [hgraph1.1 u hu 0]
      rintro ⟨h0, _⟩
      exact absurd h0 (by decide))
    (fun v hv _ _ _ ↦ hv) hgraph1.1 hgraph1.2.1
  have hact_eq : (insert (0 : ℕ) ({1, 2} : Finset ℕ)) = st.active := by
    rw [hact]
  refine
    { nodes_dom := fun id ↦ by
        rw [hnext, hnodes]; dsimp [base]; split_ifs <;> simp <;> omega
      nodes_id := fun id nd h ↦ hbase_id id nd (hnodes ▸ h)
      active_lt := fun id hid ↦ by
        rw [hnext]; rw [hact] at hid; simp only [Finset.mem_insert, Finset.mem_singleton] at hid
        omega
      tree_sub := fun id nd s bt hnd hkind ↦ by
        rw [hnodes] at hnd; dsimp [base] at hnd
        split_ifs at hnd with h0 h1 h2
        · have := Option.some.inj hnd; subst this
          simp only [n₀, MergeKind.tree.injEq] at hkind
          rcases hkind with ⟨rfl, rfl⟩
          exact ⟨hb₁_pt.symm, rfl, by simp [b₁, BallTree.self_mem_subtrees]⟩
        · have := Option.some.inj hnd; subst this
          simp only [n₁, MergeKind.tree.injEq] at hkind
          rcases hkind with ⟨rfl, rfl⟩
          exact ⟨hb₂_pt.symm, rfl, by simp [b₂, BallTree.self_mem_subtrees]⟩
        · have := Option.some.inj hnd; subst this; simp [n₂] at hkind
      active_tree_part₁ := fun x hx ↦ by
        refine ⟨0, ⟨by rw [hact]; simp, n₀, b₁, by rw [hnodes]; simp [base], rfl,
          (T₁.mem_ptList_toBallTree_iff x).2 hx⟩, ?_⟩
        rintro id ⟨hid, nd, bt, hnd, hkind, _⟩
        rw [hnodes] at hnd; rw [hact] at hid
        simp only [Finset.mem_insert, Finset.mem_singleton] at hid
        rcases hid with rfl | rfl | rfl
        · rfl
        · have h1 := Option.some.inj (by simpa [base] using hnd)
          rw [← h1] at hkind; simp [n₁] at hkind
        · have h2 := Option.some.inj (by simpa [base] using hnd)
          rw [← h2] at hkind; simp [n₂] at hkind
      active_tree_part₂ := fun x hx ↦ by
        refine ⟨1, ⟨by rw [hact]; simp, n₁, b₂, by rw [hnodes]; simp [base], rfl,
          (T₂.mem_ptList_toBallTree_iff x).2 hx⟩, ?_⟩
        rintro id ⟨hid, nd, bt, hnd, hkind, _⟩
        rw [hnodes] at hnd; rw [hact] at hid
        simp only [Finset.mem_insert, Finset.mem_singleton] at hid
        rcases hid with rfl | rfl | rfl
        · have h0 := Option.some.inj (by simpa [base] using hnd)
          rw [← h0] at hkind; simp [n₀] at hkind
        · rfl
        · have h2 := Option.some.inj (by simpa [base] using hnd)
          rw [← h2] at hkind; simp [n₂] at hkind
      placed_mem := fun x l hl ↦ by
        rw [hplvl] at hl; dsimp [base] at hl
        split_ifs at hl with hx
        exact Or.inl (hx ▸ T₁.root_mem)
      placed_root₁ := by rw [hplvl]; simp [base]
      placed_ne_top := fun x hx ↦ by
        rw [hplvl] at hx; dsimp [base] at hx
        split_ifs at hx with h
        exact h
      placed_has_active_tree := fun x l hl ↦ by
        rw [hplvl] at hl; dsimp [base] at hl
        split_ifs at hl with hx
        exact ⟨0, by rw [hact]; simp, n₀, true, b₁, by rw [hnodes]; simp [base], rfl, hx.symm⟩
      cand_spec := fun id nd k hnd hkind ↦ by
        rw [hnodes] at hnd; dsimp [base] at hnd
        split_ifs at hnd with h0 h1 h2
        · have := Option.some.inj hnd; subst this; simp [n₀] at hkind
        · have := Option.some.inj hnd; subst this; simp [n₁] at hkind
        · have := Option.some.inj hnd; subst this
          simp only [n₂, MergeKind.cand.injEq] at hkind
          subst hkind
          exact ⟨rfl, hkFloor, hne_roots, Or.inr ⟨T₂.root_mem, by rw [T₂.level_root]; exact le_top⟩⟩
      active_cand_unplaced := fun id _ nd k hnd hkind ↦ by
        rw [hnodes] at hnd; dsimp [base] at hnd
        split_ifs at hnd with h0 h1 h2
        · have := Option.some.inj hnd; subst this; simp [n₀] at hkind
        · have := Option.some.inj hnd; subst this; simp [n₁] at hkind
        · have := Option.some.inj hnd; subst this
          rw [hplvl]; simp [base, n₂, hne_roots]
      active_cand_inj := fun id₁ _ id₂ _ nd₁ nd₂ k₁ k₂ h1 h2 hk1 hk2 _ ↦ by
        rw [hnodes] at h1 h2; dsimp [base] at h1 h2
        have eq1 : id₁ = 2 := by
          split_ifs at h1 with h0 h1' h2'
          · have := Option.some.inj h1; subst this; simp [n₀] at hk1
          · have := Option.some.inj h1; subst this; simp [n₁] at hk1
          · exact h2'
        have eq2 : id₂ = 2 := by
          split_ifs at h2 with h0 h1' h2'
          · have := Option.some.inj h2; subst this; simp [n₀] at hk2
          · have := Option.some.inj h2; subst this; simp [n₁] at hk2
          · exact h2'
        exact eq1.trans eq2.symm
      active_cand_has_tree := fun id _ nd k hnd hkind ↦ by
        rw [hnodes] at hnd; dsimp [base] at hnd
        split_ifs at hnd with h0 h1 h2
        · have := Option.some.inj hnd; subst this; simp [n₀] at hkind
        · have := Option.some.inj hnd; subst this; simp [n₁] at hkind
        · have := Option.some.inj hnd; subst this
          exact ⟨1, by rw [hact]; simp, n₁, false, b₂, by rw [hnodes]; simp [base], rfl, rfl⟩
      unblocked_cand_lvl := fun id _ nd k hnd hkind _ ↦ by
        rw [hnodes] at hnd; dsimp [base] at hnd
        split_ifs at hnd with h0 h1 h2
        · have := Option.some.inj hnd; subst this; simp [n₀] at hkind
        · have := Option.some.inj hnd; subst this; simp [n₁] at hkind
        · have := Option.some.inj hnd; subst this
          simp only [n₂, MergeKind.cand.injEq] at hkind
          exact Or.inl ⟨rfl, hkind.symm⟩
      point_status := fun x hx ↦ by
        rcases hx with hx1 | hx2
        · by_cases hxr : x = T₁.root
          · exact Or.inl (by rw [hplvl, hxr]; simp [base])
          · right; right
            have hmem : x ∈ b₁.ptList := (T₁.mem_ptList_toBallTree_iff x).2 hx1
            cases hb1 : b₁ with
            | leaf q =>
              rw [hb1, BallTree.ptList_leaf, List.mem_singleton] at hmem
              have hq : q = T₁.root := by rw [← hb₁_pt, hb1, BallTree.pt_leaf]
              exact absurd (hmem.trans hq) hxr
            | node p r sl lt rt =>
              have hp : p = T₁.root := by rw [← hb₁_pt, hb1, BallTree.pt_node]
              exact ⟨0, by rw [hact]; simp, n₀, true, p, r, sl, lt, rt,
                by rw [hnodes]; simp [base], by simp [n₀, hb1], hb1 ▸ hmem, hp ▸ hxr⟩
        · by_cases hxr : x = T₂.root
          · right; left
            exact ⟨2, by rw [hact]; simp, n₂, L₂, by rw [hnodes]; simp [base], rfl, hxr.symm⟩
          · right; right
            have hmem : x ∈ b₂.ptList := (T₂.mem_ptList_toBallTree_iff x).2 hx2
            cases hb2 : b₂ with
            | leaf q =>
              rw [hb2, BallTree.ptList_leaf, List.mem_singleton] at hmem
              have hq : q = T₂.root := by rw [← hb₂_pt, hb2, BallTree.pt_leaf]
              exact absurd (hmem.trans hq) hxr
            | node p r sl lt rt =>
              have hp : p = T₂.root := by rw [← hb₂_pt, hb2, BallTree.pt_node]
              exact ⟨1, by rw [hact]; simp, n₁, false, p, r, sl, lt, rt,
                by rw [hnodes]; simp [base], by simp [n₁, hb2], hb2 ▸ hmem, hp ▸ hxr⟩
      spawn_spec := fun id _ _ _ hsp' ↦ by rw [hsp] at hsp'; simp [base] at hsp'
      spawn_some := fun id h3 hlt ↦ by rw [hnext] at hlt; omega
      outEdges_iff := by rw [← hact_eq]; exact hgraph2.1
      inDeg_eq := by rw [← hact_eq]; exact hgraph2.2.1
      past_pop_prio := fun p hlt hnact ↦ by
        rw [hnext] at hlt; rw [hact] at hnact
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnact
        omega
      placed_parent_spec := fun x k hl ↦ by
        rw [hplvl] at hl; dsimp [base] at hl
        split_ifs at hl
        exact absurd (Option.some.inj hl) (WithTop.top_ne_coe)
      placed_packing := fun p lp q lq hp hq hpq ↦ by
        rw [hplvl] at hp hq; dsimp [base] at hp hq
        split_ifs at hp; split_ifs at hq; simp_all
      placed_ch_nodup := fun p ↦ by rw [hpch]; exact List.nodup_nil
      placed_ch_mem := fun p c ↦ by
        rw [hpch, hplvl]; dsimp [base]
        simp only [List.not_mem_nil, false_iff, not_and]
        rintro ⟨k, hk⟩
        split_ifs at hk
        exact absurd (Option.some.inj hk) (WithTop.top_ne_coe)
      placed_ch_sorted := fun p ↦ by rw [hpch]; exact List.Pairwise.nil
      steps_eq := by rw [hsteps, hplog]; simp
      lastBlocker_spec := fun y a kPrev h ↦ by rw [hlb] at h; simp [base] at h
      firstBlockLog_nodup := by rw [hfb]; exact List.nodup_nil
      firstBlockLog_mem := fun y ↦ by rw [hfb, hlb]; simp [base]
      firstBlockLog_sub := fun y hy ↦ by rw [hfb] at hy; simp at hy
      reblockLog_nodup := by rw [hrb]; simp
      reblockLog_lt_active := fun y k b h ↦ by rw [hrb] at h; simp at h
      reblockLog_spec := fun y k b h ↦ by rw [hrb] at h; simp at h
      popped_count_eq := by
        rw [hplog, hfb, hrb]
        have hc1 : activeTreeCount st true = 1 := by
          unfold activeTreeCount
          have hset : (st.active.filter fun id ↦
              match st.nodes id with
              | some ⟨_, _, _, .tree s _⟩ => s = true
              | _ => false) = {0} := by
            ext id
            rw [hact, hnodes]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, h⟩
              · rfl
              · simp [base, n₁] at h
              · simp [base, n₂] at h
            · rintro rfl; exact ⟨Or.inl rfl, by simp [base, n₀]⟩
          rw [hset]; rfl
        have hc2 : activeTreeCount st false = 1 := by
          unfold activeTreeCount
          have hset : (st.active.filter fun id ↦
              match st.nodes id with
              | some ⟨_, _, _, .tree s _⟩ => s = false
              | _ => false) = {1} := by
            ext id
            rw [hact, hnodes]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, h⟩
              · simp [base, n₀] at h
              · rfl
              · simp [base, n₂] at h
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by simp [base, n₁]⟩
          rw [hset]; rfl
        have hpl : placedNonRootCount S₁ S₂ T₁.root st = 0 := by
          unfold placedNonRootCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ ⟨hxne, hne⟩
          rw [hplvl] at hne; simp [base, hxne] at hne
        rw [hc1, hc2, hpl]
        simp
      level_coverage_status := fun z k hz ↦ by
        rcases hz with ⟨hz1, hzne, hlev⟩ | ⟨hz2, hzne, hlev⟩ | ⟨rfl, hkL⟩
        · right; right
          have hmem : z ∈ b₁.ptList := (T₁.mem_ptList_toBallTree_iff z).2 hz1
          cases hb1 : b₁ with
          | leaf q =>
            rw [hb1, BallTree.ptList_leaf, List.mem_singleton] at hmem
            have hq : q = T₁.root := by rw [← hb₁_pt, hb1, BallTree.pt_leaf]
            exact absurd (hmem.trans hq) hzne
          | node p r sl lt rt =>
            have hp : p = T₁.root := by rw [← hb₁_pt, hb1, BallTree.pt_node]
            have hself : BallTree.node p r sl lt rt ∈ T₁.toBallTree.subtrees := by
              change BallTree.node p r sl lt rt ∈ b₁.subtrees
              rw [← hb1]; exact BallTree.self_mem_subtrees b₁
            have hns := subtree_node_spec T₁ hself
            have hlev_z : T₁.level z ≤ (sl : WithTop ℤ) :=
              (hns.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z (hb1 ▸ hmem) (hp ▸ hzne)).2
            have hk_le : k - 1 ≤ sl := WithTop.coe_le_coe.1 (hlev.trans hlev_z)
            have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (sl + 1) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            refine ⟨0, by rw [hact]; simp, n₀, true, b₁, by rw [hnodes]; simp [base], rfl,
              hmem, hb₁_pt ▸ hzne, ?_, ?_⟩
            · rw [hb1, BallTree.rad_node, hns.1]
              rw [zpow_add_one₀ (by norm_num)] at hpow
              linarith
            · rw [hb1, BallTree.pt_node, BallTree.rad_node, hns.1]
              have hd := (hns.2.2.2.2.2.2.2.2.2.2.2.2.1 z (hb1 ▸ hmem)).2
              linarith
        · right; right
          have hmem : z ∈ b₂.ptList := (T₂.mem_ptList_toBallTree_iff z).2 hz2
          cases hb2 : b₂ with
          | leaf q =>
            rw [hb2, BallTree.ptList_leaf, List.mem_singleton] at hmem
            have hq : q = T₂.root := by rw [← hb₂_pt, hb2, BallTree.pt_leaf]
            exact absurd (hmem.trans hq) hzne
          | node p r sl lt rt =>
            have hp : p = T₂.root := by rw [← hb₂_pt, hb2, BallTree.pt_node]
            have hself : BallTree.node p r sl lt rt ∈ T₂.toBallTree.subtrees := by
              change BallTree.node p r sl lt rt ∈ b₂.subtrees
              rw [← hb2]; exact BallTree.self_mem_subtrees b₂
            have hns := subtree_node_spec T₂ hself
            have hlev_z : T₂.level z ≤ (sl : WithTop ℤ) :=
              (hns.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z (hb2 ▸ hmem) (hp ▸ hzne)).2
            have hk_le : k - 1 ≤ sl := WithTop.coe_le_coe.1 (hlev.trans hlev_z)
            have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (sl + 1) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            refine ⟨1, by rw [hact]; simp, n₁, false, b₂, by rw [hnodes]; simp [base], rfl,
              hmem, hb₂_pt ▸ hzne, ?_, ?_⟩
            · rw [hb2, BallTree.rad_node, hns.1]
              rw [zpow_add_one₀ (by norm_num)] at hpow
              linarith
            · rw [hb2, BallTree.pt_node, BallTree.rad_node, hns.1]
              have hd := (hns.2.2.2.2.2.2.2.2.2.2.2.2.1 z (hb2 ▸ hmem)).2
              linarith
        · right; left
          exact ⟨2, by rw [hact]; simp, n₂, L₂, by rw [hnodes]; simp [base], rfl, rfl, hkL⟩
      placed_from_popped_cand := fun c kc hl ↦ by
        rw [hplvl] at hl; dsimp [base] at hl
        split_ifs at hl
        exact absurd (Option.some.inj hl) (WithTop.top_ne_coe)
      spawn_tree_child := fun id _ _ _ _ _ _ _ hsp' ↦ by rw [hsp] at hsp'; simp [base] at hsp'
      spawn_cand_lvl := fun id _ _ _ _ _ _ hsp' ↦ by rw [hsp] at hsp'; simp [base] at hsp' }

/-- `mergeInit` has empty `poppedLog`, hence trivially satisfies `PoppedDegBound B`. -/
public theorem mergeInit_poppedDegBound {P : Type*} [MetricSpace P] {S₁ S₂ : Finset P}
    (T₁ : NetTree S₁) (T₂ : NetTree S₂) (B : ℕ) :
    PoppedDegBound B (MergeState.mergeInit T₁ T₂) := by
  intro u deg h
  dsimp only [MergeState.mergeInit] at h
  rw [(connectToSet_fields _ 0 _ _).2.2.2.2.2.2.2.2.1,
    (connectToSet_fields _ 1 _ _).2.2.2.2.2.2.2.2.1] at h
  simp at h

/-! ### Branch characterization lemmas for `mergeStep` and `mergeRunFuel` -/

/-- Explicit characterization of `mergeStep` when popping an internal tree node. -/
public theorem mergeStep_tree_node {P : Type*} [MetricSpace P]
    (st : MergeState P) (uid : ℕ) (und : MergeNode P)
    (side : Bool) (p : P) (r : ℝ) (sl : ℤ) (lt rt : BallTree P)
    (hkind : und.kind = .tree side (.node p r sl lt rt)) :
    let nbrs := st.outEdges uid
    let st0 : MergeState P :=
      { st with
        active := st.active.erase uid
        inDeg := fun id ↦ if id ∈ nbrs then st.inDeg id - 1 else st.inDeg id
        steps := st.steps + (1 + nbrs.card)
        poppedLog := (uid, nbrs.card) :: st.poppedLog }
    let idL := st.nextId
    let idR := st.nextId + 1
    let idC := st.nextId + 2
    let nL : MergeNode P := ⟨idL, lt.pt, lt.rad, .tree side lt⟩
    let nR : MergeNode P := ⟨idR, rt.pt, rt.rad, .tree side rt⟩
    let nC : MergeNode P := ⟨idC, rt.pt, 8 * (2 : ℝ) ^ (sl + 1), .cand (sl + 1)⟩
    let st1 : MergeState P :=
      { st0 with
        nextId := st.nextId + 3
        nodes := fun id ↦
          if id = idL then some nL else if id = idR then some nR
          else if id = idC then some nC else st.nodes id
        active := insert idC (insert idR (insert idL st0.active))
        outEdges := fun id ↦
          if id = idL ∨ id = idR ∨ id = idC then ∅ else st.outEdges id
        inDeg := fun id ↦
          if id = idL ∨ id = idR ∨ id = idC then 0 else st0.inDeg id
        spawnParent := fun id ↦
          if id = idL ∨ id = idR ∨ id = idC then some uid else st.spawnParent id }
    st.mergeStep uid und =
      ((st1.connectToSet idL nL nbrs).connectToSet idR nR (insert idL nbrs)).connectToSet
        idC nC (insert idR (insert idL nbrs)) := by
  unfold MergeState.mergeStep
  rw [hkind]

/-- Explicit characterization of `mergeStep` when popping a blocked candidate node. -/
public theorem mergeStep_cand_block {P : Type*} [MetricSpace P]
    (st : MergeState P) (uid : ℕ) (und : MergeNode P) (k : ℤ)
    (hkind : und.kind = .cand k)
    (hblock : ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
      st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
      (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k) :
    ∃ (bPt : P) (bl : WithTop ℤ),
      st.placedLvl bPt = some bl ∧ (k : WithTop ℤ) ≤ bl ∧ dist und.pt bPt < (2 : ℝ) ^ k ∧
      (∀ vid ∈ st.outEdges uid, ∀ vnd ql, st.nodes vid = some vnd →
        st.placedLvl vnd.pt = some ql → (k : WithTop ℤ) ≤ ql →
        dist und.pt vnd.pt < (2 : ℝ) ^ k → dist und.pt bPt ≤ dist und.pt vnd.pt) ∧
      let kStar : ℤ := Int.floor (Real.logb 2 (dist und.pt bPt))
      let nC : MergeNode P := ⟨st.nextId, und.pt, 8 * (2 : ℝ) ^ kStar, .cand kStar⟩
      let st1 : MergeState P :=
        { st with
          nextId := st.nextId + 1
          nodes := fun id ↦ if id = st.nextId then some nC else st.nodes id
          active := insert st.nextId (st.active.erase uid)
          outEdges := fun id ↦ if id = st.nextId then ∅ else st.outEdges id
          inDeg := fun id ↦
            if id = st.nextId then 0
            else if id ∈ st.outEdges uid then st.inDeg id - 1 else st.inDeg id
          steps := st.steps + (1 + (st.outEdges uid).card)
          spawnParent := fun id ↦ if id = st.nextId then some uid else st.spawnParent id
          poppedLog := (uid, (st.outEdges uid).card) :: st.poppedLog
          lastBlocker := fun z ↦
            @ite _ (z = und.pt) (Classical.propDecidable _) (some (bPt, k)) (st.lastBlocker z)
          reblockLog := match st.lastBlocker und.pt with
            | some _ => (und.pt, k, bPt) :: st.reblockLog
            | none => st.reblockLog
          firstBlockLog := match st.lastBlocker und.pt with
            | some _ => st.firstBlockLog
            | none => und.pt :: st.firstBlockLog }
      st.mergeStep uid und = st1.connectToSet st.nextId nC (st.outEdges uid) := by
  classical
  unfold MergeState.mergeStep
  rw [hkind]
  dsimp only
  set blockers : Finset ℕ := (st.outEdges uid).filter fun vid ↦
    match st.nodes vid with
    | some vnd =>
      match st.placedLvl vnd.pt with
      | some ql => (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k
      | none => false
    | none => false
  have hmem_blk : ∀ vid, vid ∈ blockers ↔
      vid ∈ st.outEdges uid ∧ ∃ vnd ql, st.nodes vid = some vnd ∧
        st.placedLvl vnd.pt = some ql ∧ (k : WithTop ℤ) ≤ ql ∧
        dist und.pt vnd.pt < (2 : ℝ) ^ k := by
    intro vid; simp only [blockers, Finset.mem_filter]
    refine ⟨fun ⟨hv, hcond⟩ ↦ ?_, fun ⟨hv, vnd, ql, hnv, hpl, hle, hlt⟩ ↦
      ⟨hv, by simp [hnv, hpl, hle, hlt]⟩⟩
    cases hnv : st.nodes vid with
    | none => simp only [hnv, Bool.false_eq_true] at hcond
    | some vnd =>
      simp only [hnv] at hcond
      cases hpl : st.placedLvl vnd.pt with
      | none => simp only [hpl, Bool.false_eq_true] at hcond
      | some ql => simp only [hpl] at hcond; exact ⟨hv, vnd, ql, rfl, hpl, hcond.1, hcond.2⟩
  have hb : blockers.Nonempty := by
    obtain ⟨vid, hv, rest⟩ := hblock; exact ⟨vid, (hmem_blk vid).2 ⟨hv, rest⟩⟩
  simp only [hb, ↓reduceDIte]
  let distOf (vid : ℕ) : ℝ :=
    match st.nodes vid with | some vnd => dist und.pt vnd.pt | none => 0
  have hmin := (Finset.exists_min_image blockers distOf hb).choose_spec
  set bestVid := (Finset.exists_min_image blockers distOf hb).choose
  obtain ⟨_, bnd, bl, hnb, hplb, hleb, hltb⟩ := (hmem_blk bestVid).1 hmin.1
  refine ⟨bnd.pt, bl, hplb, hleb, hltb, ?_, ?_⟩
  · intro vid hvid vnd ql hnv hpl hle hlt
    have hle_d := hmin.2 vid ((hmem_blk vid).2 ⟨hvid, vnd, ql, hnv, hpl, hle, hlt⟩)
    dsimp [distOf] at hle_d; rw [hnb, hnv] at hle_d; exact hle_d
  · simp only [hnb]
    congr 1

/-- Explicit characterization of `mergeStep` when popping an unblocked candidate node. -/
public theorem mergeStep_cand_place {P : Type*} [MetricSpace P]
    (st : MergeState P) (uid : ℕ) (und : MergeNode P) (k : ℤ)
    (hkind : und.kind = .cand k)
    (hnoblock : ∀ vid ∈ st.outEdges uid, ∀ vnd ql,
      st.nodes vid = some vnd → st.placedLvl vnd.pt = some ql →
      (k : WithTop ℤ) ≤ ql → ¬ dist und.pt vnd.pt < (2 : ℝ) ^ k)
    (hpar : ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
      st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
      (k : WithTop ℤ) < ql ∧ dist und.pt vnd.pt < 4 * (2 : ℝ) ^ k) :
    ∃ (parPt : P) (parLvl : WithTop ℤ),
      st.placedLvl parPt = some parLvl ∧ (k : WithTop ℤ) < parLvl ∧
      dist und.pt parPt < 4 * (2 : ℝ) ^ k ∧
      st.mergeStep uid und =
        { st with
          active := st.active.erase uid
          inDeg := fun id ↦ if id ∈ st.outEdges uid then st.inDeg id - 1 else st.inDeg id
          steps := st.steps + (1 + (st.outEdges uid).card)
          poppedLog := (uid, (st.outEdges uid).card) :: st.poppedLog
          placedLvl := fun z ↦
            @ite _ (z = und.pt) (Classical.propDecidable _) (some (k : WithTop ℤ)) (st.placedLvl z)
          placedPar := fun z ↦
            @ite _ (z = und.pt) (Classical.propDecidable _) parPt (st.placedPar z)
          placedCh := fun z ↦
            @ite _ (z = parPt) (Classical.propDecidable _)
              (st.placedCh z ++ [und.pt]) (st.placedCh z) } := by
  classical
  unfold MergeState.mergeStep
  rw [hkind]
  dsimp only
  set blockers : Finset ℕ := (st.outEdges uid).filter fun vid ↦
    match st.nodes vid with
    | some vnd =>
      match st.placedLvl vnd.pt with
      | some ql => (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k
      | none => false
    | none => false
  have hnb : ¬ blockers.Nonempty := by
    rintro ⟨vid, hvid⟩
    simp only [blockers, Finset.mem_filter] at hvid
    rcases hvid with ⟨hvn, hcond⟩
    cases hnv : st.nodes vid with
    | none => simp only [hnv, Bool.false_eq_true] at hcond
    | some vnd =>
      simp only [hnv] at hcond
      cases hpl : st.placedLvl vnd.pt with
      | none => simp only [hpl, Bool.false_eq_true] at hcond
      | some ql =>
        simp only [hpl] at hcond
        exact hnoblock vid hvn vnd ql hnv hpl hcond.1 hcond.2
  simp only [hnb, ↓reduceDIte]
  set parCands : Finset ℕ := (st.outEdges uid).filter fun vid ↦
    match st.nodes vid with
    | some vnd =>
      match st.placedLvl vnd.pt with
      | some ql => (k : WithTop ℤ) < ql ∧ dist und.pt vnd.pt < 4 * (2 : ℝ) ^ k
      | none => false
    | none => false
  have hmem_par : ∀ vid, vid ∈ parCands ↔
      vid ∈ st.outEdges uid ∧ ∃ vnd ql, st.nodes vid = some vnd ∧
        st.placedLvl vnd.pt = some ql ∧ (k : WithTop ℤ) < ql ∧
        dist und.pt vnd.pt < 4 * (2 : ℝ) ^ k := by
    intro vid; simp only [parCands, Finset.mem_filter]
    refine ⟨fun ⟨hv, hcond⟩ ↦ ?_, fun ⟨hv, vnd, ql, hnv, hpl, hlt1, hlt2⟩ ↦
      ⟨hv, by simp [hnv, hpl, hlt1, hlt2]⟩⟩
    cases hnv : st.nodes vid with
    | none => simp only [hnv, Bool.false_eq_true] at hcond
    | some vnd =>
      simp only [hnv] at hcond
      cases hpl : st.placedLvl vnd.pt with
      | none => simp only [hpl, Bool.false_eq_true] at hcond
      | some ql => simp only [hpl] at hcond; exact ⟨hv, vnd, ql, rfl, hpl, hcond.1, hcond.2⟩
  have hp : parCands.Nonempty := by
    obtain ⟨vid, hv, rest⟩ := hpar; exact ⟨vid, (hmem_par vid).2 ⟨hv, rest⟩⟩
  obtain ⟨_, pnd, pl, hnp, hplp, hlt1, hlt2⟩ := (hmem_par hp.choose).1 hp.choose_spec
  refine ⟨pnd.pt, pl, hplp, hlt1, hlt2, ?_⟩
  simp only [hp, ↓reduceDIte, hnp]

/-- `mergeRunFuel 0 st = st`. -/
@[simp] public theorem mergeRunFuel_zero {P : Type*} [MetricSpace P] (st : MergeState P) :
    mergeRunFuel 0 st = st := by rfl

/-- When `st.readySet = ∅`, `mergeRunFuel (n + 1) st = st`. -/
public theorem mergeRunFuel_succ_empty {P : Type*} [MetricSpace P] (n : ℕ) (st : MergeState P)
    (h : ¬ st.readySet.Nonempty) : mergeRunFuel (n + 1) st = st :=
  show mergeRunFuel (n + 1) st = st from by
    conv_lhs => unfold mergeRunFuel; simp only [h, ↓reduceDIte]

/-- When `h : st.readySet.Nonempty` and `st.nodes (st.readySet.min' h) = some und`,
`mergeRunFuel (n + 1) st` steps by `st.mergeStep (st.readySet.min' h) und`. -/
public theorem mergeRunFuel_succ_nonempty {P : Type*} [MetricSpace P] (n : ℕ) (st : MergeState P)
    (h : st.readySet.Nonempty) (und : MergeNode P)
    (hnd : st.nodes (st.readySet.min' h) = some und) :
    mergeRunFuel (n + 1) st = mergeRunFuel n (st.mergeStep (st.readySet.min' h) und) :=
  show mergeRunFuel (n + 1) st = mergeRunFuel n (st.mergeStep (st.readySet.min' h) und) from by
    conv_lhs => unfold mergeRunFuel; simp only [h, ↓reduceDIte, hnd]

/-- Characterization of `activeTreeCount` as a `Finset.filter` cardinality. -/
public theorem activeTreeCount_eq {P : Type*} (st : MergeState P) (side : Bool) :
    activeTreeCount st side =
      (@Finset.filter _ (fun id ↦
        match st.nodes id with | some ⟨_, _, _, .tree s _⟩ => s = side | _ => false)
        (fun _ ↦ Classical.propDecidable _) st.active).card := by
  classical
  unfold activeTreeCount; congr 1

/-- Characterization of `placedNonRootCount` as a `Finset.filter` cardinality. -/
public theorem placedNonRootCount_eq {P : Type*} [DecidableEq P] (S₁ S₂ : Finset P)
    (root₁ : P) (st : MergeState P) :
    placedNonRootCount S₁ S₂ root₁ st =
      (@Finset.filter _ (fun x ↦ x ≠ root₁ ∧ st.placedLvl x ≠ none)
        (fun _ ↦ Classical.propDecidable _) (S₁ ∪ S₂)).card := by
  classical
  exact show placedNonRootCount S₁ S₂ root₁ st = _ from by
    unfold placedNonRootCount; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union]

end Papers.arxiv_2603_22500
