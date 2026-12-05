module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.DynamicLCA

/-!
# Suffix-Tree Specifications, Representation Invariant, and Reduction Programs (Section 4.2)

This module defines the abstract dynamic and incremental suffix-tree specifications
(`dynamicSuffixTreeSpec`, `incrSuffixTreeSpec`), the combined lower specifications
(`STLowerSpec`, `STIncrLowerSpec`), the representation invariant `STRep` with `O(N)` space bounds
(`STRep.space_bounds`), the online reduction programs (`stDynamicMethods`, `stIncrMethods`), and
the incremental-to-dynamic embedding (`stIncrEmbedClient_spec`, `stIncrEmbedClient_methods`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section SuffixTreeSpecsAndReduction

/-- Operations on the fully dynamic backward-trie suffix tree
(`Theorem 6`, `main.tex:1296-1300`). -/
inductive DynamicSuffixTreeOp (α : Type)
  /-- Insert fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Delete existing leaf `v`. -/
  | deleteLeaf (v : List α)
  /-- Query the set of suffix-tree nodes `T.stNodes`. -/
  | queryNodes
  /-- Query the parent of suffix-tree node `x` (`T.stParent x`). -/
  | queryParent (x : List (Option α))
  /-- Query the lowest common ancestor of `x, y ∈ T.stNodes` (`lcp x y`). -/
  | queryLca (x y : List (Option α))

/-- Result type for `DynamicSuffixTreeOp`. -/
abbrev DynamicSuffixTreeOp.Result (α : Type) : DynamicSuffixTreeOp α → Type
  | .insertLeaf _ _ => Unit
  | .deleteLeaf _ => Unit
  | .queryNodes => Finset (List (Option α))
  | .queryParent _ => Option (List (Option α))
  | .queryLca _ _ => List (Option α)

/-- Validity predicate for `DynamicSuffixTreeOp`. -/
@[expose] def dynamicSuffixTreeValid {α : Type} [DecidableEq α] (T : Trie α) :
    DynamicSuffixTreeOp α → Prop
  | .insertLeaf u c => u ∈ T.nodes ∧ u ++ [c] ∉ T.nodes
  | .deleteLeaf v => T.IsLeaf v
  | .queryNodes => True
  | .queryParent x => x ∈ T.stNodes
  | .queryLca x y => x ∈ T.stNodes ∧ y ∈ T.stNodes

/-- Validity of `.insertLeaf` in `dynamicSuffixTreeValid`. -/
theorem dynamicSuffixTreeValid_insertLeaf {α : Type} [DecidableEq α] (T : Trie α)
    (u : List α) (c : α) :
    dynamicSuffixTreeValid T (.insertLeaf u c) ↔ u ∈ T.nodes ∧ u ++ [c] ∉ T.nodes := Iff.rfl

/-- Validity of `.deleteLeaf` in `dynamicSuffixTreeValid`. -/
@[simp] theorem dynamicSuffixTreeValid_deleteLeaf {α : Type} [DecidableEq α] (T : Trie α)
    (v : List α) :
    dynamicSuffixTreeValid T (.deleteLeaf v) ↔ T.IsLeaf v := Iff.rfl

/-- Validity of `.queryNodes` in `dynamicSuffixTreeValid`. -/
@[simp] theorem dynamicSuffixTreeValid_queryNodes {α : Type} [DecidableEq α] (T : Trie α) :
    dynamicSuffixTreeValid T .queryNodes ↔ True := Iff.rfl

/-- Validity of `.queryParent` in `dynamicSuffixTreeValid`. -/
@[simp] theorem dynamicSuffixTreeValid_queryParent {α : Type} [DecidableEq α] (T : Trie α)
    (x : List (Option α)) :
    dynamicSuffixTreeValid T (.queryParent x) ↔ x ∈ T.stNodes := Iff.rfl

/-- Validity of `.queryLca` in `dynamicSuffixTreeValid`. -/
theorem dynamicSuffixTreeValid_queryLca {α : Type} [DecidableEq α] (T : Trie α)
    (x y : List (Option α)) :
    dynamicSuffixTreeValid T (.queryLca x y) ↔ x ∈ T.stNodes ∧ y ∈ T.stNodes := Iff.rfl

/-- Pure transition function for `DynamicSuffixTreeOp`. -/
@[expose] def dynamicSuffixTreeStepFn {α : Type} [DecidableEq α] (T : Trie α) :
    (o : DynamicSuffixTreeOp α) → Trie α × o.Result α
  | .insertLeaf u c =>
    if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ())
  | .deleteLeaf v =>
    if hv : T.IsLeaf v then (T.deleteLeaf v hv, ()) else (T, ())
  | .queryNodes => (T, T.stNodes)
  | .queryParent x => (T, T.stParent x)
  | .queryLca x y => (T, lcp x y)

/-- Step equation of `dynamicSuffixTreeStepFn` on `.insertLeaf`. -/
@[simp] theorem dynamicSuffixTreeStepFn_insertLeaf {α : Type} [DecidableEq α] (T : Trie α)
    (u : List α) (c : α) :
    dynamicSuffixTreeStepFn T (.insertLeaf u c) =
      if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ()) := rfl

/-- Step equation of `dynamicSuffixTreeStepFn` on `.deleteLeaf`. -/
@[simp] theorem dynamicSuffixTreeStepFn_deleteLeaf {α : Type} [DecidableEq α] (T : Trie α)
    (v : List α) :
    dynamicSuffixTreeStepFn T (.deleteLeaf v) =
      if hv : T.IsLeaf v then (T.deleteLeaf v hv, ()) else (T, ()) := rfl

/-- Step equation of `dynamicSuffixTreeStepFn` on `.queryNodes`. -/
@[simp] theorem dynamicSuffixTreeStepFn_queryNodes {α : Type} [DecidableEq α] (T : Trie α) :
    dynamicSuffixTreeStepFn T .queryNodes = (T, T.stNodes) := rfl

/-- Step equation of `dynamicSuffixTreeStepFn` on `.queryParent`. -/
@[simp] theorem dynamicSuffixTreeStepFn_queryParent {α : Type} [DecidableEq α] (T : Trie α)
    (x : List (Option α)) :
    dynamicSuffixTreeStepFn T (.queryParent x) = (T, T.stParent x) := rfl

/-- Step equation of `dynamicSuffixTreeStepFn` on `.queryLca`. -/
@[simp] theorem dynamicSuffixTreeStepFn_queryLca {α : Type} [DecidableEq α] (T : Trie α)
    (x y : List (Option α)) :
    dynamicSuffixTreeStepFn T (.queryLca x y) = (T, lcp x y) := rfl

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for fully dynamic backward-trie suffix tree
maintenance (`Theorem 6`, `main.tex:1296-1300`). -/
abbrev dynamicSuffixTreeSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (dynamicSuffixTreeStepFn (α := α)) (dynamicSuffixTreeValid (α := α))

/-- Incremental operations for online suffix-tree construction
(`Theorem 5`, `main.tex:1180-1182`). -/
inductive IncrSuffixTreeOp (α : Type)
  /-- Insert fresh leaf `u ++ [c]` under existing node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Query the set of suffix-tree nodes `T.stNodes`. -/
  | queryNodes
  /-- Query the parent of suffix-tree node `x` (`T.stParent x`). -/
  | queryParent (x : List (Option α))
  /-- Query the lowest common ancestor of `x, y ∈ T.stNodes` (`lcp x y`). -/
  | queryLca (x y : List (Option α))

/-- Embed an incremental suffix-tree op into `DynamicSuffixTreeOp`. -/
@[expose] def IncrSuffixTreeOp.toFull {α : Type} : IncrSuffixTreeOp α → DynamicSuffixTreeOp α
  | .insertLeaf u c => .insertLeaf u c
  | .queryNodes => .queryNodes
  | .queryParent x => .queryParent x
  | .queryLca x y => .queryLca x y

/-- Embedding `.insertLeaf` via `IncrSuffixTreeOp.toFull`. -/
@[simp] theorem IncrSuffixTreeOp.toFull_insertLeaf {α : Type} (u : List α) (c : α) :
    (IncrSuffixTreeOp.insertLeaf u c).toFull = .insertLeaf u c := rfl

/-- Embedding `.queryNodes` via `IncrSuffixTreeOp.toFull`. -/
@[simp] theorem IncrSuffixTreeOp.toFull_queryNodes {α : Type} :
    (IncrSuffixTreeOp.queryNodes (α := α)).toFull = .queryNodes := rfl

/-- Embedding `.queryParent` via `IncrSuffixTreeOp.toFull`. -/
@[simp] theorem IncrSuffixTreeOp.toFull_queryParent {α : Type} (x : List (Option α)) :
    (IncrSuffixTreeOp.queryParent x).toFull = .queryParent x := rfl

/-- Embedding `.queryLca` via `IncrSuffixTreeOp.toFull`. -/
@[simp] theorem IncrSuffixTreeOp.toFull_queryLca {α : Type} (x y : List (Option α)) :
    (IncrSuffixTreeOp.queryLca x y).toFull = .queryLca x y := rfl

/-- Result type for `IncrSuffixTreeOp`. -/
abbrev IncrSuffixTreeOp.Result (α : Type) (o : IncrSuffixTreeOp α) : Type := o.toFull.Result α

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for incremental online backward-trie suffix
tree construction (`Theorem 5`, `main.tex:1180-1182`). -/
abbrev incrSuffixTreeSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun T (o : IncrSuffixTreeOp α) ↦ dynamicSuffixTreeStepFn T o.toFull)
    (fun T (o : IncrSuffixTreeOp α) ↦ dynamicSuffixTreeValid T o.toFull)

/-- Metadata keys stored in `O(1)` per-node / per-token RAM fields for Section 4.2. -/
inductive STMetaKey (α : Type)
  /-- Child count `(T.stChildren u).card` of node `u`. -/
  | childCountKey (u : List (Option α))
  /-- Immediate predecessor token of `t` in the Euler tour. -/
  | prevTokKey (t : EulerTok (List (Option α)))
  /-- Immediate successor token of `t` in the Euler tour. -/
  | nextTokKey (t : EulerTok (List (Option α)))
  /-- Active suffix-tree node set `T.stNodes`. -/
  | nodesKey
  deriving DecidableEq

/-- Metadata values stored in `STMetaKey`. -/
inductive STMetaVal (α : Type)
  /-- Natural-number count. -/
  | cnt (n : ℕ)
  /-- Optional Euler-tour neighbor token. -/
  | tok (t : Option (EulerTok (List (Option α))))
  /-- Suffix-tree node set. -/
  | nodeset (S : Finset (List (Option α)))

/-- Decode a count value. -/
@[expose] def stDecodeCnt {α : Type} : STMetaVal α → ℕ
  | .cnt n => n
  | _ => 0

/-- Decoding a `.cnt` payload yields the stored count. -/
@[simp] theorem stDecodeCnt_cnt {α : Type} (n : ℕ) : stDecodeCnt (α := α) (.cnt n) = n := rfl

/-- Decode an optional neighbor token. -/
@[expose] def stDecodeTok {α : Type} : STMetaVal α → Option (EulerTok (List (Option α)))
  | .tok t => t
  | _ => none

/-- Decoding a `.tok` payload yields the stored optional neighbor token. -/
@[simp] theorem stDecodeTok_tok {α : Type} (t : Option (EulerTok (List (Option α)))) :
    stDecodeTok (.tok t) = t := rfl

/-- Decode a node-set value. -/
@[expose] def stDecodeNodeSet {α : Type} : STMetaVal α → Finset (List (Option α))
  | .nodeset S => S
  | _ => ∅

/-- Decoding a `.nodeset` payload yields the stored node finset. -/
@[simp] theorem stDecodeNodeSet_nodeset {α : Type} (S : Finset (List (Option α))) :
    stDecodeNodeSet (.nodeset S) = S := rfl

/-- Lower specification for fully dynamic suffix-tree maintenance (`Theorem 6`):
colored predecessor on Euler-tour tokens + dynamic LCA + Weiner-link dictionary + `O(1)` store. -/
abbrev STLowerSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec
    (pairSpec
      (pairSpec
        (coloredPredecessorSpec (EulerTok (List (Option α))) α)
        (dynamicLCASpec (List (Option α))))
      (edgeDictSpec (List (Option α)) α))
    (STMetaKey α) (STMetaVal α)

/-- Lower specification for incremental suffix-tree construction (`Theorem 5`):
incremental colored predecessor + incremental dynamic LCA + incremental Weiner-link dictionary +
`O(1)` store. -/
abbrev STIncrLowerSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec
    (pairSpec
      (pairSpec
        (incrColoredPredecessorSpec (EulerTok (List (Option α))) α)
        (incrDynamicLCASpec (List (Option α))))
      (incrEdgeDictSpec (List (Option α)) α))
    (STMetaKey α) (STMetaVal α)

variable {α : Type} [DecidableEq α]

/-- Canonical Weiner-link map of `ST(T)`: `(u, c) ↦ some (some c :: u)` iff `T.stIsMarked u c`. -/
@[expose] def stWeinerMap (T : Trie α) (u : List (Option α)) (c : α) :
    Option (List (Option α)) :=
  if T.stIsMarked u c then some (some c :: u) else none

/-- Conditional equation for `stWeinerMap`. -/
theorem stWeinerMap_eq_ite (T : Trie α) (u : List (Option α)) (c : α) :
    stWeinerMap T u c = if T.stIsMarked u c then some (some c :: u) else none := rfl

/-- Value of `stWeinerMap` when `u` is marked by `c`. -/
theorem stWeinerMap_of_marked {T : Trie α} {u : List (Option α)} {c : α}
    (h : T.stIsMarked u c) : stWeinerMap T u c = some (some c :: u) := by
  simp [stWeinerMap, h]

/-- Value of `stWeinerMap` when `u` is not marked by `c`. -/
theorem stWeinerMap_of_not_marked {T : Trie α} {u : List (Option α)} {c : α}
    (h : ¬ T.stIsMarked u c) : stWeinerMap T u c = none := by
  simp [stWeinerMap, h]

/-- Representation invariant linking `T : Trie α` with lower state `(((cp, lca), dict), tbl)`. -/
structure STRep (T : Trie α) (s : (STLowerSpec α).State) : Prop where
  /-- Euler-tour list of `cp` is a valid `STEulerRep` of `T`. -/
  euler : STEulerRep T s.1.1.1.elems
  /-- Each Euler-tour token `(v, _)` carries color `c` iff `T.stIsMarked v c`. -/
  colors_eq : ∀ t ∈ s.1.1.1.elems, ∀ c, c ∈ s.1.1.1.colors t ↔ T.stIsMarked t.1 c
  /-- `lca` root is `[]`. -/
  lca_root : s.1.1.2.root = []
  /-- `lca` node set equals `T.stNodes`. -/
  lca_nodes : s.1.1.2.nodes = T.stNodes
  /-- `lca` parent agrees with `T.stParent` on all nodes in `T.stNodes`. -/
  lca_parent : ∀ v ∈ T.stNodes, s.1.1.2.parent v = T.stParent v
  /-- Weiner-link dictionary matches `stWeinerMap T`. -/
  dict_eq : ∀ u c, s.1.2 u c = stWeinerMap T u c
  /-- `childCountKey u` stores `(T.stChildren u).card` for all `u ∈ T.stNodes`. -/
  childCount_eq : ∀ u ∈ T.stNodes, s.2 (.childCountKey u) = .cnt (T.stChildren u).card
  /-- Doubly-linked list pointers match the exact order of `s.1.1.1.elems`. -/
  dll : DLLRep s.1.1.1.elems
    (fun t ↦ stDecodeTok (s.2 (.prevTokKey t)))
    (fun t ↦ stDecodeTok (s.2 (.nextTokKey t)))
  /-- `nodesKey` stores `T.stNodes`. -/
  nodes_eq : s.2 .nodesKey = .nodeset T.stNodes

/-- **Linear Space Bounds (`O(N)` space)** under `STRep T s`:
`lca.nodes.card ≤ 2 |V|`, `cp.elems.length ≤ 4 |V|`, and `cp.totalSize ≤ 8 |V|` (`= O(N)`). -/
theorem STRep.space_bounds {T : Trie α} {s : (STLowerSpec α).State} (hr : STRep T s) :
    s.1.1.2.nodes.card ≤ 2 * T.nodes.card ∧
    s.1.1.1.elems.length ≤ 4 * T.nodes.card ∧
    s.1.1.1.totalSize ≤ 8 * T.nodes.card := by
  have hlen_nodes : s.1.1.2.nodes.card ≤ 2 * T.nodes.card := by
    rw [hr.lca_nodes]; exact T.card_stNodes_le
  have htoFin : s.1.1.1.elems.toFinset =
      T.stNodes.image (·, false) ∪ T.stNodes.image (·, true) := by
    ext ⟨v, b⟩
    simp only [List.mem_toFinset, hr.euler.mem_iff, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq]
    cases b <;> simp
  have hlen_elems : s.1.1.1.elems.length = 2 * T.stNodes.card := by
    rw [← List.toFinset_card_of_nodup hr.euler.nodup, htoFin, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      omega
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
      simp at h2
  have hcol_card : ∀ v ∈ T.stNodes, ∀ b : Bool,
      (s.1.1.1.colors (v, b)).card = (T.stMarks.filter (fun p ↦ p.1 = v)).card := by
    intro v hv b
    have ht : (v, b) ∈ s.1.1.1.elems := (hr.euler.mem_iff _).mpr hv
    refine Finset.card_bij (fun c _ ↦ (v, c)) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun p hp ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨(T.mem_stMarks_iff v c).mpr ((hr.colors_eq _ ht c).mp hc), rfl⟩
    · obtain ⟨hpm, hp1⟩ := Finset.mem_filter.mp hp
      exact ⟨p.2, (hr.colors_eq _ ht p.2).mpr ((T.mem_stMarks_iff v p.2).mp (hp1 ▸ hpm)),
        Prod.ext hp1.symm rfl⟩
  have hsum_col : (s.1.1.1.elems.map fun e ↦ (s.1.1.1.colors e).card).sum = 2 * T.stMarks.card := by
    rw [← list_toFinset_sum_eq_map_sum hr.euler.nodup, htoFin, Finset.sum_union]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
        Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      have hf : ∀ b : Bool,
          ∑ v ∈ T.stNodes, (s.1.1.1.colors (v, b)).card = T.stMarks.card := by
        intro b
        calc ∑ v ∈ T.stNodes, (s.1.1.1.colors (v, b)).card
            = ∑ v ∈ T.stNodes, (T.stMarks.filter (fun p ↦ p.1 = v)).card :=
              Finset.sum_congr rfl fun v hv ↦ hcol_card v hv b
          _ = T.stMarks.card := (Finset.card_eq_sum_card_fiberwise fun p hp ↦
              ((T.mem_stMarks_iff p.1 p.2).mp hp).1).symm
      rw [hf false, hf true]; omega
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
      simp at h2
  have hnodes_le := T.card_stNodes_le
  have hmarks_le := T.card_stMarks_le
  refine ⟨hlen_nodes, by omega, ?_⟩
  simp only [ColoredListState.totalSize_eq_add, hlen_elems, hsum_col]
  omega

/-- Initial lower state representing `Trie.rootOnly`. -/
@[expose] def stLowerInit : (STLowerSpec α).State :=
  let cp : ColoredListState (EulerTok (List (Option α))) α :=
    ⟨stEulerInit, stEulerInit_nodup, fun _ ↦ ∅, fun _ _ ↦ rfl⟩
  let lca : RootedTree (List (Option α)) :=
    (RootedTree.singleton ([] : List (Option α))).insertLeaf [] [none] (by simp) (by simp)
  let dict : List (Option α) → α → Option (List (Option α)) := fun _ _ ↦ none
  let tbl : STMetaKey α → STMetaVal α := fun k ↦
    match k with
    | .childCountKey [] => .cnt 1
    | .childCountKey [none] => .cnt 0
    | .prevTokKey ([none], false) => .tok (some ([], false))
    | .prevTokKey ([none], true) => .tok (some ([none], false))
    | .prevTokKey ([], true) => .tok (some ([none], true))
    | .nextTokKey ([], false) => .tok (some ([none], false))
    | .nextTokKey ([none], false) => .tok (some ([none], true))
    | .nextTokKey ([none], true) => .tok (some ([], true))
    | .nodesKey => .nodeset {[], [none]}
    | _ => .tok none
  (((cp, lca), dict), tbl)

/-- `stLowerInit` satisfies `STRep Trie.rootOnly`. -/
theorem stRep_init : STRep (Trie.rootOnly (α := α)) stLowerInit := by
  have hnodes := root_stNodes (α := α)
  have hpar_nil : (Trie.rootOnly (α := α)).stParent [] = none := rfl
  have hpar_sent : (Trie.rootOnly (α := α)).stParent [none] = some [] := by
    rw [Trie.stParent_eq_longestStrictPrefixIn, hnodes, longestStrictPrefixIn_eq_some_iff]
    refine ⟨Finset.mem_insert_self _ _, List.nil_prefix, by simp, fun q hq hqp hqne ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact List.prefix_rfl
    · exact absurd rfl hqne
  have hch_nil : (Trie.rootOnly (α := α)).stChildren [] = {[none]} := by
    ext q
    simp only [Trie.stChildren_eq_filter, hnodes, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hp⟩
      · rw [hpar_nil] at hp; cases hp
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hpar_sent⟩
  have hch_sent : (Trie.rootOnly (α := α)).stChildren [none] = ∅ := by
    ext q
    simp only [Trie.stChildren_eq_filter, hnodes, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) hp
    · rw [hpar_nil] at hp; cases hp
    · rw [hpar_sent] at hp; simp at hp
  refine
    { euler := stEulerRep_init
      colors_eq := fun t _ c ↦ by
        simp only [stLowerInit, Finset.notMem_empty, false_iff, Trie.stIsMarked_iff, hnodes,
          Finset.mem_insert, Finset.mem_singleton, not_and]
        intro _ h
        rcases h with h1 | h2
        · simp at h1
        · simp at h2
      lca_root := rfl
      lca_nodes := by
        dsimp only [stLowerInit]
        simp only [RootedTree.insertLeaf_nodes, RootedTree.singleton_nodes]
        rw [hnodes]; ext x; simp [or_comm]
      lca_parent := fun v hv ↦ by
        rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · rw [hpar_nil]; simp [stLowerInit]
        · rw [hpar_sent]; simp [stLowerInit]
      dict_eq := fun u c ↦ by
        change none = stWeinerMap Trie.rootOnly u c
        rw [stWeinerMap, ite_eq_right]
        rintro ⟨_, h2⟩
        rw [hnodes] at h2; simp at h2
      childCount_eq := fun u hu ↦ by
        rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · rw [hch_nil]; rfl
        · rw [hch_sent]; rfl
      dll :=
        { prev_eq := fun i hi ↦ by
            simp only [stLowerInit] at hi ⊢
            match i with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | 3 => rfl
            | n + 4 => simp at hi
          next_eq := fun i hi ↦ by
            simp only [stLowerInit] at hi ⊢
            match i with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | 3 => rfl
            | n + 4 => simp at hi }
      nodes_eq := by simp [stLowerInit, hnodes] }

/-- Client subroutine inserting token `newTok` immediately after `pTok` in `cp` and updating
the doubly-linked list pointers in `O(1)` (`1` `cp.insertAfter` + `≤ 5` store ops). -/
@[expose] def stDllInsertAfter (pTok newTok : EulerTok (List (Option α))) :
    (STLowerSpec α).Client Unit :=
  .liftBind (.inl (.inl (.inl (.insertAfter (some pTok) newTok)))) fun _ ↦
    .liftBind (.inr (.get (.nextTokKey pTok))) fun mvNxt ↦
      let nxt := stDecodeTok mvNxt
      .liftBind (.inr (.set (.nextTokKey pTok) (.tok (some newTok)))) fun _ ↦
        .liftBind (.inr (.set (.prevTokKey newTok) (.tok (some pTok)))) fun _ ↦
          .liftBind (.inr (.set (.nextTokKey newTok) (.tok nxt))) fun _ ↦
            match nxt with
            | none => .pure ()
            | some q => (STLowerSpec α).call (.inr (.set (.prevTokKey q) (.tok (some newTok))))

/-- Client subroutine deleting token `tok` from `cp` and splicing the doubly-linked list in
`O(1)` (`1` `cp.delete` + `≤ 4` store ops). -/
@[expose] def stDllDelete (tok : EulerTok (List (Option α))) :
    (STLowerSpec α).Client Unit :=
  .liftBind (.inl (.inl (.inl (.delete tok)))) fun _ ↦
    .liftBind (.inr (.get (.prevTokKey tok))) fun mvPrv ↦
      .liftBind (.inr (.get (.nextTokKey tok))) fun mvNxt ↦
        let prv := stDecodeTok mvPrv
        let nxt := stDecodeTok mvNxt
        let stepNext : (STLowerSpec α).Client Unit :=
          match prv with
          | none => .pure ()
          | some p => (STLowerSpec α).call (.inr (.set (.nextTokKey p) (.tok nxt)))
        match nxt with
        | none => stepNext
        | some q => .liftBind (.inr (.set (.prevTokKey q) (.tok prv))) fun _ ↦ stepNext

/-- Attach fresh leaf `Y = some c :: X` under existing parent `par` in `STLowerSpec α`:
`1` `lca.insertLeaf` + `4` `cp` calls (`2` `insertAfter`, `2` `color`) + `1` `dict.insert` +
`≤ 15` `O(1)` store calls. -/
@[expose] def stAttachLeaf (par Y X : List (Option α)) (c : α) :
    (STLowerSpec α).Client Unit :=
  .liftBind (.inl (.inl (.inr (.insertLeaf par Y)))) fun _ ↦
    (stDllInsertAfter (par, false) (Y, false)).bind fun _ ↦
      (stDllInsertAfter (Y, false) (Y, true)).bind fun _ ↦
        .liftBind (.inl (.inl (.inl (.color (X, false) c)))) fun _ ↦
          .liftBind (.inl (.inl (.inl (.color (X, true) c)))) fun _ ↦
            .liftBind (.inl (.inr (.insert X c Y))) fun _ ↦
              .liftBind (.inr (.get (.childCountKey par))) fun mvCC ↦
                .liftBind (.inr (.set (.childCountKey par) (.cnt (stDecodeCnt mvCC + 1)))) fun _ ↦
                  .liftBind (.inr (.set (.childCountKey Y) (.cnt 0))) fun _ ↦
                    .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                      (STLowerSpec α).call
                        (.inr (.set .nodesKey (.nodeset (insert Y (stDecodeNodeSet mvS)))))

/-- Split edge `(parent w_top, w_top)` with fresh internal node `y' = some c :: x'`, then attach
leaf `Y = some c :: X` under `y'`. -/
@[expose] def stSplitAndAttach (w_top x' y' Y X : List (Option α)) (c : α) :
    (STLowerSpec α).Client Unit :=
  .liftBind (.inr (.get (.prevTokKey (w_top, false)))) fun mvPrv ↦
    match stDecodeTok mvPrv with
    | none => .pure ()
    | some prv =>
      .liftBind (.inl (.inl (.inr (.splitEdge w_top y')))) fun _ ↦
        (stDllInsertAfter prv (y', false)).bind fun _ ↦
          (stDllInsertAfter (w_top, true) (y', true)).bind fun _ ↦
            .liftBind (.inl (.inl (.inl (.color (x', false) c)))) fun _ ↦
              .liftBind (.inl (.inl (.inl (.color (x', true) c)))) fun _ ↦
                .liftBind (.inl (.inr (.insert x' c y'))) fun _ ↦
                  .liftBind (.inr (.set (.childCountKey y') (.cnt 1))) fun _ ↦
                    .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                      .liftBind (.inr (.set .nodesKey
                        (.nodeset (insert y' (stDecodeNodeSet mvS))))) fun _ ↦
                        stAttachLeaf y' Y X c

/-- Dispatch Case B once `x'` and winning token node `winZ` have been found by Euler-tour
`pred`/`succ` + `lca`. -/
@[expose] def stInsertWithAnc (x' winZ Y X : List (Option α)) (c : α) :
    (STLowerSpec α).Client Unit :=
  .liftBind (.inl (.inr (.lookup x' c))) fun oy' ↦
    match oy' with
    | some y' => stAttachLeaf y' Y X c
    | none =>
      .liftBind (.inl (.inr (.lookup winZ c))) fun ow ↦
        match ow with
        | none => .pure ()
        | some w_top => stSplitAndAttach w_top x' (some c :: x') Y X c

/-- Full dynamic suffix-tree reduction methods (`Theorem 6`, `main.tex:1207-1231, 1286-1300`). -/
@[expose] def stDynamicMethods :
    (o : DynamicSuffixTreeOp α) → (STLowerSpec α).Client (o.Result α)
  | .insertLeaf u c =>
    let X := backwardStr u
    let Y := backwardStr (u ++ [c])
    .liftBind (.inl (.inl (.inl (.pred (X, false) c)))) fun op₁ ↦
      .liftBind (.inl (.inl (.inl (.succ (X, false) c)))) fun op₂ ↦
        match op₁, op₂ with
        | none, none => stAttachLeaf [] Y X c
        | some t₁, none =>
          .liftBind (.inl (.inl (.inr (.lca X t₁.1)))) fun x' ↦
            stInsertWithAnc x' t₁.1 Y X c
        | none, some t₂ =>
          .liftBind (.inl (.inl (.inr (.lca X t₂.1)))) fun x' ↦
            stInsertWithAnc x' t₂.1 Y X c
        | some t₁, some t₂ =>
          .liftBind (.inl (.inl (.inr (.lca X t₁.1)))) fun a₁ ↦
            .liftBind (.inl (.inl (.inr (.lca X t₂.1)))) fun a₂ ↦
              if a₂.length ≤ a₁.length then stInsertWithAnc a₁ t₁.1 Y X c
              else stInsertWithAnc a₂ t₂.1 Y X c
  | .deleteLeaf v =>
    let Y := backwardStr v
    match Y with
    | some c :: X =>
      .liftBind (.inl (.inl (.inr (.parent (some c :: X))))) fun oy' ↦
        match oy' with
        | none => .pure ()
        | some y' =>
          .liftBind (.inl (.inl (.inr (.deleteLeaf (some c :: X))))) fun _ ↦
            (stDllDelete (some c :: X, false)).bind fun _ ↦
              (stDllDelete (some c :: X, true)).bind fun _ ↦
                .liftBind (.inl (.inl (.inl (.uncolor (X, false) c)))) fun _ ↦
                  .liftBind (.inl (.inl (.inl (.uncolor (X, true) c)))) fun _ ↦
                    .liftBind (.inl (.inr (.delete X c))) fun _ ↦
                      .liftBind (.inr (.get (.childCountKey y'))) fun mvCC ↦
                        let cc := stDecodeCnt mvCC
                        .liftBind (.inr (.set (.childCountKey y') (.cnt (cc - 1)))) fun _ ↦
                          .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                            .liftBind (.inr (.set .nodesKey
                              (.nodeset ((stDecodeNodeSet mvS).erase (some c :: X))))) fun _ ↦
                              if y' ≠ [] ∧ cc = 2 then
                                match y' with
                                | some c' :: x' =>
                                  .liftBind (.inl (.inl (.inr (.contractNode (some c' :: x')))))
                                    fun _ ↦
                                    (stDllDelete (some c' :: x', false)).bind fun _ ↦
                                      (stDllDelete (some c' :: x', true)).bind fun _ ↦
                                        .liftBind (.inl (.inl (.inl (.uncolor (x', false) c'))))
                                          fun _ ↦
                                          .liftBind (.inl (.inl (.inl (.uncolor (x', true) c'))))
                                            fun _ ↦
                                            .liftBind (.inl (.inr (.delete x' c'))) fun _ ↦
                                              .liftBind (.inr (.get .nodesKey)) fun mvS2 ↦
                                                (STLowerSpec α).call (.inr (.set .nodesKey
                                                  (.nodeset ((stDecodeNodeSet mvS2).erase
                                                    (some c' :: x')))))
                                | _ => .pure ()
                              else .pure ()
    | _ => .pure ()
  | .queryNodes =>
    .liftBind (.inr (.get .nodesKey)) fun mvS ↦ .pure (stDecodeNodeSet mvS)
  | .queryParent x =>
    (STLowerSpec α).call (.inl (.inl (.inr (.parent x))))
  | .queryLca x y =>
    (STLowerSpec α).call (.inl (.inl (.inr (.lca x y))))

/-- Program expansion of `stDllInsertAfter`. -/
theorem stDllInsertAfter_eq_liftBind (pTok newTok : EulerTok (List (Option α))) :
    stDllInsertAfter pTok newTok =
      ((.liftBind (.inl (.inl (.inl (.insertAfter (some pTok) newTok)))) fun _ ↦
        .liftBind (.inr (.get (.nextTokKey pTok))) fun mvNxt ↦
          let nxt := stDecodeTok mvNxt
          .liftBind (.inr (.set (.nextTokKey pTok) (.tok (some newTok)))) fun _ ↦
            .liftBind (.inr (.set (.prevTokKey newTok) (.tok (some pTok)))) fun _ ↦
              .liftBind (.inr (.set (.nextTokKey newTok) (.tok nxt))) fun _ ↦
                match nxt with
                | none => .pure ()
                | some q =>
                  (STLowerSpec α).call (.inr (.set (.prevTokKey q) (.tok (some newTok))))) :
        (STLowerSpec α).Client Unit) := rfl

/-- Program expansion of `stDllDelete`. -/
theorem stDllDelete_eq_liftBind (tok : EulerTok (List (Option α))) :
    stDllDelete tok =
      ((.liftBind (.inl (.inl (.inl (.delete tok)))) fun _ ↦
        .liftBind (.inr (.get (.prevTokKey tok))) fun mvPrv ↦
          .liftBind (.inr (.get (.nextTokKey tok))) fun mvNxt ↦
            let prv := stDecodeTok mvPrv
            let nxt := stDecodeTok mvNxt
            let stepNext : (STLowerSpec α).Client Unit :=
              match prv with
              | none => .pure ()
              | some p => (STLowerSpec α).call (.inr (.set (.nextTokKey p) (.tok nxt)))
            match nxt with
            | none => stepNext
            | some q => .liftBind (.inr (.set (.prevTokKey q) (.tok prv))) fun _ ↦ stepNext) :
        (STLowerSpec α).Client Unit) := rfl

/-- Program expansion of `stAttachLeaf`. -/
theorem stAttachLeaf_eq_liftBind (par Y X : List (Option α)) (c : α) :
    stAttachLeaf par Y X c =
      ((.liftBind (.inl (.inl (.inr (.insertLeaf par Y)))) fun _ ↦
        (stDllInsertAfter (par, false) (Y, false)).bind fun _ ↦
          (stDllInsertAfter (Y, false) (Y, true)).bind fun _ ↦
            .liftBind (.inl (.inl (.inl (.color (X, false) c)))) fun _ ↦
              .liftBind (.inl (.inl (.inl (.color (X, true) c)))) fun _ ↦
                .liftBind (.inl (.inr (.insert X c Y))) fun _ ↦
                  .liftBind (.inr (.get (.childCountKey par))) fun mvCC ↦
                    .liftBind (.inr (.set (.childCountKey par) (.cnt (stDecodeCnt mvCC + 1))))
                      fun _ ↦
                      .liftBind (.inr (.set (.childCountKey Y) (.cnt 0))) fun _ ↦
                        .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                          (STLowerSpec α).call
                            (.inr (.set .nodesKey (.nodeset (insert Y (stDecodeNodeSet mvS)))))) :
        (STLowerSpec α).Client Unit) := rfl

/-- Program expansion of `stSplitAndAttach`. -/
theorem stSplitAndAttach_eq_liftBind (w_top x' y' Y X : List (Option α)) (c : α) :
    stSplitAndAttach w_top x' y' Y X c =
      ((.liftBind (.inr (.get (.prevTokKey (w_top, false)))) fun mvPrv ↦
        match stDecodeTok mvPrv with
        | none => .pure ()
        | some prv =>
          .liftBind (.inl (.inl (.inr (.splitEdge w_top y')))) fun _ ↦
            (stDllInsertAfter prv (y', false)).bind fun _ ↦
              (stDllInsertAfter (w_top, true) (y', true)).bind fun _ ↦
                .liftBind (.inl (.inl (.inl (.color (x', false) c)))) fun _ ↦
                  .liftBind (.inl (.inl (.inl (.color (x', true) c)))) fun _ ↦
                    .liftBind (.inl (.inr (.insert x' c y'))) fun _ ↦
                      .liftBind (.inr (.set (.childCountKey y') (.cnt 1))) fun _ ↦
                        .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                          .liftBind (.inr (.set .nodesKey
                            (.nodeset (insert y' (stDecodeNodeSet mvS))))) fun _ ↦
                            stAttachLeaf y' Y X c) :
        (STLowerSpec α).Client Unit) := rfl

/-- Program expansion of `stInsertWithAnc`. -/
theorem stInsertWithAnc_eq_liftBind (x' winZ Y X : List (Option α)) (c : α) :
    stInsertWithAnc x' winZ Y X c =
      ((.liftBind (.inl (.inr (.lookup x' c))) fun oy' ↦
        match oy' with
        | some y' => stAttachLeaf y' Y X c
        | none =>
          .liftBind (.inl (.inr (.lookup winZ c))) fun ow ↦
            match ow with
            | none => .pure ()
            | some w_top => stSplitAndAttach w_top x' (some c :: x') Y X c) :
        (STLowerSpec α).Client Unit) := rfl

/-- Method equation of `stDynamicMethods` on `.insertLeaf`. -/
theorem stDynamicMethods_insertLeaf (u : List α) (c : α) :
    stDynamicMethods (.insertLeaf u c) =
      ((let X := backwardStr u
        let Y := backwardStr (u ++ [c])
        .liftBind (.inl (.inl (.inl (.pred (X, false) c)))) fun op₁ ↦
          .liftBind (.inl (.inl (.inl (.succ (X, false) c)))) fun op₂ ↦
            match op₁, op₂ with
            | none, none => stAttachLeaf [] Y X c
            | some t₁, none =>
              .liftBind (.inl (.inl (.inr (.lca X t₁.1)))) fun x' ↦
                stInsertWithAnc x' t₁.1 Y X c
            | none, some t₂ =>
              .liftBind (.inl (.inl (.inr (.lca X t₂.1)))) fun x' ↦
                stInsertWithAnc x' t₂.1 Y X c
            | some t₁, some t₂ =>
              .liftBind (.inl (.inl (.inr (.lca X t₁.1)))) fun a₁ ↦
                .liftBind (.inl (.inl (.inr (.lca X t₂.1)))) fun a₂ ↦
                  if a₂.length ≤ a₁.length then stInsertWithAnc a₁ t₁.1 Y X c
                  else stInsertWithAnc a₂ t₂.1 Y X c) :
        (STLowerSpec α).Client Unit) := rfl

/-- Method equation of `stDynamicMethods` on `.deleteLeaf`. -/
theorem stDynamicMethods_deleteLeaf (v : List α) :
    stDynamicMethods (.deleteLeaf v) =
      ((let Y := backwardStr v
        match Y with
        | some c :: X =>
          .liftBind (.inl (.inl (.inr (.parent (some c :: X))))) fun oy' ↦
            match oy' with
            | none => .pure ()
            | some y' =>
              .liftBind (.inl (.inl (.inr (.deleteLeaf (some c :: X))))) fun _ ↦
                (stDllDelete (some c :: X, false)).bind fun _ ↦
                  (stDllDelete (some c :: X, true)).bind fun _ ↦
                    .liftBind (.inl (.inl (.inl (.uncolor (X, false) c)))) fun _ ↦
                      .liftBind (.inl (.inl (.inl (.uncolor (X, true) c)))) fun _ ↦
                        .liftBind (.inl (.inr (.delete X c))) fun _ ↦
                          .liftBind (.inr (.get (.childCountKey y'))) fun mvCC ↦
                            let cc := stDecodeCnt mvCC
                            .liftBind (.inr (.set (.childCountKey y') (.cnt (cc - 1)))) fun _ ↦
                              .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                                .liftBind (.inr (.set .nodesKey
                                  (.nodeset ((stDecodeNodeSet mvS).erase (some c :: X))))) fun _ ↦
                                  if y' ≠ [] ∧ cc = 2 then
                                    match y' with
                                    | some c' :: x' =>
                                      .liftBind (.inl (.inl (.inr (.contractNode (some c' :: x')))))
                                        fun _ ↦
                                        (stDllDelete (some c' :: x', false)).bind fun _ ↦
                                          (stDllDelete (some c' :: x', true)).bind fun _ ↦
                                            .liftBind (.inl (.inl (.inl (.uncolor (x', false) c'))))
                                              fun _ ↦
                                              .liftBind
                                                (.inl (.inl (.inl (.uncolor (x', true) c'))))
                                                fun _ ↦
                                                .liftBind (.inl (.inr (.delete x' c'))) fun _ ↦
                                                  .liftBind (.inr (.get .nodesKey)) fun mvS2 ↦
                                                    (STLowerSpec α).call (.inr (.set .nodesKey
                                                      (.nodeset ((stDecodeNodeSet mvS2).erase
                                                        (some c' :: x')))))
                                    | _ => .pure ()
                                  else .pure ()
        | _ => .pure ()) :
        (STLowerSpec α).Client Unit) := rfl

/-- Method equation of `stDynamicMethods` on `.queryNodes`. -/
theorem stDynamicMethods_queryNodes :
    stDynamicMethods (α := α) .queryNodes =
      ((.liftBind (.inr (.get .nodesKey)) fun mvS ↦ .pure (stDecodeNodeSet mvS)) :
        (STLowerSpec α).Client (Finset (List (Option α)))) := rfl

/-- Method equation of `stDynamicMethods` on `.queryParent`. -/
theorem stDynamicMethods_queryParent (x : List (Option α)) :
    stDynamicMethods (.queryParent x) =
      (STLowerSpec α).call (.inl (.inl (.inr (.parent x)))) := rfl

/-- Method equation of `stDynamicMethods` on `.queryLca`. -/
theorem stDynamicMethods_queryLca (x y : List (Option α)) :
    stDynamicMethods (.queryLca x y) =
      (STLowerSpec α).call (.inl (.inl (.inr (.lca x y)))) := rfl

/-- Incremental DLL insertion subroutine on `STIncrLowerSpec α`. -/
@[expose] def stIncrDllInsertAfter (pTok newTok : EulerTok (List (Option α))) :
    (STIncrLowerSpec α).Client Unit :=
  .liftBind (.inl (.inl (.inl (.insertAfter (some pTok) newTok)))) fun _ ↦
    .liftBind (.inr (.get (.nextTokKey pTok))) fun mvNxt ↦
      let nxt := stDecodeTok mvNxt
      .liftBind (.inr (.set (.nextTokKey pTok) (.tok (some newTok)))) fun _ ↦
        .liftBind (.inr (.set (.prevTokKey newTok) (.tok (some pTok)))) fun _ ↦
          .liftBind (.inr (.set (.nextTokKey newTok) (.tok nxt))) fun _ ↦
            match nxt with
            | none => .pure ()
            | some q => (STIncrLowerSpec α).call (.inr (.set (.prevTokKey q) (.tok (some newTok))))

/-- Incremental leaf attachment subroutine on `STIncrLowerSpec α`. -/
@[expose] def stIncrAttachLeaf (par Y X : List (Option α)) (c : α) :
    (STIncrLowerSpec α).Client Unit :=
  .liftBind (.inl (.inl (.inr (.insertLeaf par Y)))) fun _ ↦
    (stIncrDllInsertAfter (par, false) (Y, false)).bind fun _ ↦
      (stIncrDllInsertAfter (Y, false) (Y, true)).bind fun _ ↦
        .liftBind (.inl (.inl (.inl (.color (X, false) c)))) fun _ ↦
          .liftBind (.inl (.inl (.inl (.color (X, true) c)))) fun _ ↦
            .liftBind (.inl (.inr (.insert X c Y))) fun _ ↦
              .liftBind (.inr (.get (.childCountKey par))) fun mvCC ↦
                .liftBind (.inr (.set (.childCountKey par) (.cnt (stDecodeCnt mvCC + 1)))) fun _ ↦
                  .liftBind (.inr (.set (.childCountKey Y) (.cnt 0))) fun _ ↦
                    .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                      (STIncrLowerSpec α).call
                        (.inr (.set .nodesKey (.nodeset (insert Y (stDecodeNodeSet mvS)))))

/-- Incremental edge split + leaf attachment subroutine on `STIncrLowerSpec α`. -/
@[expose] def stIncrSplitAndAttach (w_top x' y' Y X : List (Option α)) (c : α) :
    (STIncrLowerSpec α).Client Unit :=
  .liftBind (.inr (.get (.prevTokKey (w_top, false)))) fun mvPrv ↦
    match stDecodeTok mvPrv with
    | none => .pure ()
    | some prv =>
      .liftBind (.inl (.inl (.inr (.splitEdge w_top y')))) fun _ ↦
        (stIncrDllInsertAfter prv (y', false)).bind fun _ ↦
          (stIncrDllInsertAfter (w_top, true) (y', true)).bind fun _ ↦
            .liftBind (.inl (.inl (.inl (.color (x', false) c)))) fun _ ↦
              .liftBind (.inl (.inl (.inl (.color (x', true) c)))) fun _ ↦
                .liftBind (.inl (.inr (.insert x' c y'))) fun _ ↦
                  .liftBind (.inr (.set (.childCountKey y') (.cnt 1))) fun _ ↦
                    .liftBind (.inr (.get .nodesKey)) fun mvS ↦
                      .liftBind (.inr (.set .nodesKey
                        (.nodeset (insert y' (stDecodeNodeSet mvS))))) fun _ ↦
                        stIncrAttachLeaf y' Y X c

/-- Incremental Case B dispatch on `STIncrLowerSpec α`. -/
@[expose] def stIncrInsertWithAnc (x' winZ Y X : List (Option α)) (c : α) :
    (STIncrLowerSpec α).Client Unit :=
  .liftBind (.inl (.inr (.lookup x' c))) fun oy' ↦
    match oy' with
    | some y' => stIncrAttachLeaf y' Y X c
    | none =>
      .liftBind (.inl (.inr (.lookup winZ c))) fun ow ↦
        match ow with
        | none => .pure ()
        | some w_top => stIncrSplitAndAttach w_top x' (some c :: x') Y X c

/-- Incremental online suffix-tree reduction methods (`Theorem 5`, `main.tex:1180-1285`). -/
@[expose] def stIncrMethods :
    (o : IncrSuffixTreeOp α) → (STIncrLowerSpec α).Client (o.Result α)
  | .insertLeaf u c =>
    let X := backwardStr u
    let Y := backwardStr (u ++ [c])
    .liftBind (.inl (.inl (.inl (.pred (X, false) c)))) fun op₁ ↦
      .liftBind (.inl (.inl (.inl (.succ (X, false) c)))) fun op₂ ↦
        match op₁, op₂ with
        | none, none => stIncrAttachLeaf [] Y X c
        | some t₁, none =>
          .liftBind (.inl (.inl (.inr (.lca X t₁.1)))) fun x' ↦
            stIncrInsertWithAnc x' t₁.1 Y X c
        | none, some t₂ =>
          .liftBind (.inl (.inl (.inr (.lca X t₂.1)))) fun x' ↦
            stIncrInsertWithAnc x' t₂.1 Y X c
        | some t₁, some t₂ =>
          .liftBind (.inl (.inl (.inr (.lca X t₁.1)))) fun a₁ ↦
            .liftBind (.inl (.inl (.inr (.lca X t₂.1)))) fun a₂ ↦
              if a₂.length ≤ a₁.length then stIncrInsertWithAnc a₁ t₁.1 Y X c
              else stIncrInsertWithAnc a₂ t₂.1 Y X c
  | .queryNodes =>
    .liftBind (.inr (.get .nodesKey)) fun mvS ↦ .pure (stDecodeNodeSet mvS)
  | .queryParent x =>
    (STIncrLowerSpec α).call (.inl (.inl (.inr (.parent x))))
  | .queryLca x y =>
    (STIncrLowerSpec α).call (.inl (.inl (.inr (.lca x y))))

/-- Embed any `STIncrLowerSpec α` client into `STLowerSpec α` preserving state, result, validity,
and per-operation charges identically (so Theorem 5 inherits every proof from Theorem 6!). -/
@[expose] def stIncrEmbedOp : (STIncrLowerSpec α).Op → (STLowerSpec α).Op
  | .inl (.inl (.inl o)) => .inl (.inl (.inl o.toFull))
  | .inl (.inl (.inr o)) => .inl (.inl (.inr o.toFull))
  | .inl (.inr o) => .inl (.inr o.toFull)
  | .inr o => .inr o

/-- Lift an incremental client program to `STLowerSpec α`. -/
@[expose] def stIncrEmbedClient {β : Type} :
    (STIncrLowerSpec α).Client β → (STLowerSpec α).Client β
  | .pure a => .pure a
  | .liftBind o k =>
    match o with
    | .inl (.inl (.inl op)) => .liftBind (.inl (.inl (.inl op.toFull)))
      (fun r ↦ stIncrEmbedClient (k r))
    | .inl (.inl (.inr op)) => .liftBind (.inl (.inl (.inr op.toFull)))
      (fun r ↦ stIncrEmbedClient (k r))
    | .inl (.inr op) => .liftBind (.inl (.inr op.toFull)) (fun r ↦ stIncrEmbedClient (k r))
    | .inr op => .liftBind (.inr op) (fun r ↦ stIncrEmbedClient (k r))

/-- `stIncrEmbedClient` preserves validity, result, state, and cost identically on the shared
state type `(STIncrLowerSpec α).State = (STLowerSpec α).State`! -/
theorem stIncrEmbedClient_spec {β : Type} (s : (STLowerSpec α).State)
    (p : (STIncrLowerSpec α).Client β) :
    ((STIncrLowerSpec α).ValidHistory s ((STIncrLowerSpec α).clientHistory s p) ↔
      (STLowerSpec α).ValidHistory s ((STLowerSpec α).clientHistory s (stIncrEmbedClient p))) ∧
    (STIncrLowerSpec α).clientResult s p =
      (STLowerSpec α).clientResult s (stIncrEmbedClient p) ∧
    (STIncrLowerSpec α).clientState s p =
      (STLowerSpec α).clientState s (stIncrEmbedClient p) ∧
    ∀ (ch : (STLowerSpec α).State → (STLowerSpec α).Op → ℕ),
      (STIncrLowerSpec α).totalCost (fun st o ↦ ch st (stIncrEmbedOp o)) s
        ((STIncrLowerSpec α).clientHistory s p) =
      (STLowerSpec α).totalCost ch s
        ((STLowerSpec α).clientHistory s (stIncrEmbedClient p)) := by
  induction p generalizing s with
  | pure a =>
    refine ⟨Iff.rfl, rfl, rfl, fun _ ↦ rfl⟩
  | liftBind o k ih =>
    rcases s with ⟨⟨⟨cp, lca⟩, dict⟩, tbl⟩
    rcases o with ((op | op) | op) | op
    · simp only [stIncrEmbedClient]
      have hih := ih (coloredPredStepFn cp op.toFull).2
        ((((coloredPredStepFn cp op.toFull).1, lca), dict), tbl)
      refine ⟨and_congr Iff.rfl hih.1, hih.2.1, hih.2.2.1, fun ch ↦ ?_⟩
      change ch (((cp, lca), dict), tbl) (stIncrEmbedOp (.inl (.inl (.inl op)))) + _ =
        ch (((cp, lca), dict), tbl) (.inl (.inl (.inl op.toFull))) + _
      exact congrArg (ch (((cp, lca), dict), tbl) (.inl (.inl (.inl op.toFull))) + ·)
        (hih.2.2.2 ch)
    · simp only [stIncrEmbedClient]
      have hih := ih (dynamicLCAStepFn lca op.toFull).2
        (((cp, (dynamicLCAStepFn lca op.toFull).1), dict), tbl)
      refine ⟨and_congr Iff.rfl hih.1, hih.2.1, hih.2.2.1, fun ch ↦ ?_⟩
      change ch (((cp, lca), dict), tbl) (stIncrEmbedOp (.inl (.inl (.inr op)))) + _ =
        ch (((cp, lca), dict), tbl) (.inl (.inl (.inr op.toFull))) + _
      exact congrArg (ch (((cp, lca), dict), tbl) (.inl (.inl (.inr op.toFull))) + ·)
        (hih.2.2.2 ch)
    · simp only [stIncrEmbedClient]
      have hih := ih (edgeDictStepFn dict op.toFull).2
        (((cp, lca), (edgeDictStepFn dict op.toFull).1), tbl)
      refine ⟨and_congr Iff.rfl hih.1, hih.2.1, hih.2.2.1, fun ch ↦ ?_⟩
      change ch (((cp, lca), dict), tbl) (stIncrEmbedOp (.inl (.inr op))) + _ =
        ch (((cp, lca), dict), tbl) (.inl (.inr op.toFull)) + _
      exact congrArg (ch (((cp, lca), dict), tbl) (.inl (.inr op.toFull)) + ·) (hih.2.2.2 ch)
    · simp only [stIncrEmbedClient]
      cases op with
      | get key =>
        have hih := ih (tbl key) (((cp, lca), dict), tbl)
        refine ⟨and_congr Iff.rfl hih.1, hih.2.1, hih.2.2.1, fun ch ↦ ?_⟩
        change ch (((cp, lca), dict), tbl) (.inr (.get key)) + _ =
          ch (((cp, lca), dict), tbl) (.inr (.get key)) + _
        exact congrArg (ch (((cp, lca), dict), tbl) (.inr (.get key)) + ·) (hih.2.2.2 ch)
      | set key val =>
        have hih := ih () (((cp, lca), dict), Function.update tbl key val)
        refine ⟨and_congr Iff.rfl hih.1, hih.2.1, hih.2.2.1, fun ch ↦ ?_⟩
        change ch (((cp, lca), dict), tbl) (.inr (.set key val)) + _ =
          ch (((cp, lca), dict), tbl) (.inr (.set key val)) + _
        exact congrArg (ch (((cp, lca), dict), tbl) (.inr (.set key val)) + ·) (hih.2.2.2 ch)

/-- Embedding `stIncrMethods o` yields `stDynamicMethods o.toFull` syntactically! -/
theorem stIncrEmbedClient_methods (o : IncrSuffixTreeOp α) :
    stIncrEmbedClient (stIncrMethods o) = stDynamicMethods o.toFull := by
  have hbind : ∀ {β γ : Type} (p : (STIncrLowerSpec α).Client β)
      (f : β → (STIncrLowerSpec α).Client γ),
      stIncrEmbedClient (p.bind f) =
        (stIncrEmbedClient p).bind (fun x ↦ stIncrEmbedClient (f x)) := by
    intro β γ p f
    induction p with
    | pure a => rfl
    | liftBind o k ih =>
      rcases o with ((op | op) | op) | op <;>
        · simp only [PFunctor.FreeM.bind, stIncrEmbedClient]
          congr 1; funext r; exact ih r
  have hdll : ∀ p n,
      stIncrEmbedClient (α := α) (stIncrDllInsertAfter p n) = stDllInsertAfter p n := by
    intro p n
    simp only [stIncrDllInsertAfter, stDllInsertAfter, stIncrEmbedClient]
    congr 1; funext _; congr 1; funext mvNxt; congr 1; funext _; congr 1; funext _
    congr 1; funext _; cases stDecodeTok mvNxt with | none => rfl | some _ => rfl
  have hatt : ∀ (par Y X : List (Option α)) (c : α),
      stIncrEmbedClient (stIncrAttachLeaf par Y X c) = stAttachLeaf par Y X c := by
    intro par Y X c
    simp only [stIncrAttachLeaf, stAttachLeaf, stIncrEmbedClient]
    congr 1; funext _
    rw [hbind, hdll]; congr 1; funext _
    rw [hbind, hdll]; congr 1
  have hspl : ∀ (w x' y' Y X : List (Option α)) (c : α),
      stIncrEmbedClient (stIncrSplitAndAttach w x' y' Y X c) = stSplitAndAttach w x' y' Y X c := by
    intro w x' y' Y X c
    simp only [stIncrSplitAndAttach, stSplitAndAttach, stIncrEmbedClient]
    congr 1; funext mvPrv
    cases stDecodeTok mvPrv with
    | none => rfl
    | some prv =>
      simp only [stIncrEmbedClient]; congr 1; funext _
      rw [hbind, hdll]; congr 1; funext _
      rw [hbind, hdll]; congr 1; funext _
      simp only [stIncrEmbedClient]; congr 1; funext _; congr 1; funext _; congr 1; funext _
      congr 1; funext _; congr 1; funext _; congr 1; funext _; exact hatt y' Y X c
  have hanc : ∀ (x' winZ Y X : List (Option α)) (c : α),
      stIncrEmbedClient (stIncrInsertWithAnc x' winZ Y X c) = stInsertWithAnc x' winZ Y X c := by
    intro x' winZ Y X c
    simp only [stIncrInsertWithAnc, stInsertWithAnc, stIncrEmbedClient]
    congr 1; funext oy'
    cases oy' with
    | some y' => exact hatt y' Y X c
    | none =>
      simp only [stIncrEmbedClient]; congr 1; funext ow
      cases ow with
      | none => rfl
      | some w_top => exact hspl w_top x' (some c :: x') Y X c
  cases o with
  | insertLeaf u c =>
    simp only [stIncrMethods, IncrSuffixTreeOp.toFull, stDynamicMethods, stIncrEmbedClient]
    congr 1; funext op₁; congr 1; funext op₂
    cases op₁ with
    | none =>
      cases op₂ with
      | none => exact hatt [] _ _ c
      | some t₂ =>
        simp only [stIncrEmbedClient]; congr 1; funext x'; exact hanc x' t₂.1 _ _ c
    | some t₁ =>
      cases op₂ with
      | none =>
        simp only [stIncrEmbedClient]; congr 1; funext x'; exact hanc x' t₁.1 _ _ c
      | some t₂ =>
        simp only [stIncrEmbedClient]; congr 1; funext a₁; congr 1; funext a₂
        by_cases hle : (a₂ : List (Option α)).length ≤ (a₁ : List (Option α)).length
        · simp only [hle, ↓reduceIte]; exact hanc a₁ t₁.1 _ _ c
        · simp only [hle, ↓reduceIte]; exact hanc a₂ t₂.1 _ _ c
  | queryNodes => rfl
  | queryParent x => rfl
  | queryLca x y => rfl

end SuffixTreeSpecsAndReduction

end Papers.arxiv_2601_16485
