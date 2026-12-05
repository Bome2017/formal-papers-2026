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

public import Papers.arxiv_2601_16485.EertreeQuickLink

/-!
# Online EERTREE via Direct Links with Persistent AVL Trees (Theorem 3, Corollaries 3 & 5(2))

This module formalizes the **Direct-Link + Persistent Tree Online EERTREE Algorithm**
(`ssse:directlink`, `ssse:leaf_deletion`, `main.tex:932-986, 1131-1136`):

- **Concrete state & implementation** (`PersistentEertreeState`, `persistentEertreeStep`,
  `PersistentEertreeRep`, `persistentEertreeImpl`): each EERTREE node `x` stores a purely
  functional path-copying persistent `AVLTree (MapEntry α (PalStr α))` representing `dlink(x, ·)`,
  obtained in `O(1)` version copy + one `avlPut` from `dlink(slink(x), ·)`.
- **Direct-Link Tree Size Bound** (`PersistentEertreeRep.dlinkTree_card_le`): every node's
  persistent direct-link tree has size `≤ min (4 * Nat.log 2 (T.height + 1) + 5) σ` (via
  `card_dlink_support_le_min`).
- **Exact Corollary 5 Bullet 2** (`cor5_bullet2_dlink_persistent_deletion`): dynamic insertions
  and deletions run in `≤ 10 * Nat.log 2 (min (4 * Nat.log 2 (T.height + 1) + 5) σ + 1)`
  persistent-tree visits and `≤ 10 * Nat.log 2 (σ + 1)` AVL edge visits.
- **Exact Theorem 3 & Corollary 3** (`thm_eertree_online_dlink_persistent`,
  `cor_eertree_online_dlink_persistent`): exact `O(N + D * log min(log h, σ))` cumulative
  path-copying space (`totalDlinkAllocs`) and `O(N (log min(log h, σ) + log σ))` total time.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

section PersistentDlinkOnline

variable {α : Type} [LinearOrder α]

/-- Concrete state of the **Direct-Link + Persistent AVL Tree Online EERTREE Algorithm**
(`ssse:directlink`, Theorem 3, Corollary 3, Corollary 5(2)). -/
structure PersistentEertreeState (α : Type) where
  /-- Current trie. -/
  trie : Trie α
  /-- Active distinct palindromes (`T.distinctPalindromes`). -/
  pals : Finset (List α)
  /-- Longest palindromic suffix node for each trie node `v`. -/
  lpsNode : List α → List α
  /-- Suffix link table `slink(x)`. -/
  slink : EertreeNode α → EertreeNode α
  /-- Number of trie nodes `u ∈ T.nodes` with `lps u = p`. -/
  inCount : List α → ℕ
  /-- Number of outgoing EERTREE transition edges from `x`. -/
  childCount : EertreeNode α → ℕ
  /-- Per-node AVL transition-edge dictionary. -/
  edges : EertreeNode α → AVLTree (MapEntry α (PalStr α))
  /-- Per-node persistent AVL direct-link dictionary (`c ↦ dlink(x, c)`). -/
  dlinkTrees : EertreeNode α → AVLTree (MapEntry α (PalStr α))
  /-- Cumulative persistent-tree nodes path-copied across all new palindrome insertions. -/
  totalDlinkAllocs : ℕ
  /-- Cumulative number of new EERTREE nodes created (tracks `D`). -/
  numNewPals : ℕ

/-- Initial state for the root-only trie (`N = 0`, `D = 1`, `0` persistent allocations). -/
@[expose] def PersistentEertreeState.init : PersistentEertreeState α where
  trie := Trie.rootOnly
  pals := {[]}
  lpsNode := fun _ ↦ []
  slink := fun _ ↦ none
  inCount := fun p ↦ if p = [] then 1 else 0
  childCount := fun _ ↦ 0
  edges := fun _ ↦ .nil
  dlinkTrees := fun _ ↦ .nil
  totalDlinkAllocs := 0
  numNewPals := 0

/-- Concrete online step function for the Direct-Link + Persistent AVL Tree algorithm, returning
a `StepResult` with trace `(dlinkVisits, edgeVisits)`. -/
@[expose] def persistentEertreeStep (st : PersistentEertreeState α) :
    (o : DynamicEertreeOp α) → StepResult (PersistentEertreeState α) (ℕ × ℕ) (o.Result α)
  | .insertLeaf u c =>
    if hu : u ∈ st.trie.nodes then
      let T' := st.trie.insertLeaf u c hu
      let pu := st.lpsNode u
      let (par, dvis1) :=
        if precChar u u.length pu.length = some c then (some pu, 0)
        else
          let res := match avlLookup (st.dlinkTrees (some pu)) c with
            | some ⟨q⟩ => some q
            | none => none
          (res, avlLookupVisits (st.dlinkTrees (some pu)) c)
      let edgeLook1 := avlLookup (st.edges par) c
      let evis1 := avlLookupVisits (st.edges par) c
      match edgeLook1 with
      | some ⟨p⟩ =>
        let st' : PersistentEertreeState α :=
          { st with
            trie := T'
            lpsNode := Function.update st.lpsNode (u ++ [c]) p
            inCount := Function.update st.inCount p (st.inCount p + 1) }
        ⟨st', (), (dvis1, evis1)⟩
      | none =>
        let p := EertreeNode.wrap c par
        let (sl, dvis2, evis2) :=
          match par with
          | none => (some ([] : List α), 0, 0)
          | some q =>
            let par2 := match avlLookup (st.dlinkTrees (some q)) c with
              | some ⟨r⟩ => some r
              | none => none
            let dv2 := avlLookupVisits (st.dlinkTrees (some q)) c
            let ev2 := avlLookupVisits (st.edges par2) c
            let slNode := match avlLookup (st.edges par2) c with
              | some ⟨s⟩ => some s
              | none => some ([] : List α)
            (slNode, dv2, ev2)
        let (newDlinkTree, dvisPut, dAllocs) :=
          match sl with
          | some s =>
            match precChar (u ++ [c]) (u ++ [c]).length s.length with
            | some b =>
              (avlPut (st.dlinkTrees (some s)) b ⟨s⟩,
               avlPutVisits (st.dlinkTrees (some s)) b ⟨s⟩,
               avlPutAllocs (st.dlinkTrees (some s)) b ⟨s⟩)
            | none => (st.dlinkTrees (some s), 0, 0)
          | none => (.nil, 0, 0)
        let evisPut := avlPutVisits (st.edges par) c ⟨p⟩
        let st' : PersistentEertreeState α :=
          { trie := T'
            pals := insert p st.pals
            lpsNode := Function.update st.lpsNode (u ++ [c]) p
            slink := Function.update st.slink (some p) sl
            inCount := Function.update st.inCount p 1
            childCount := Function.update st.childCount par (st.childCount par + 1)
            edges := Function.update st.edges par (avlPut (st.edges par) c ⟨p⟩)
            dlinkTrees := Function.update st.dlinkTrees (some p) newDlinkTree
            totalDlinkAllocs := st.totalDlinkAllocs + dAllocs
            numNewPals := st.numNewPals + 1 }
        ⟨st', (), (dvis1 + dvis2 + dvisPut, evis1 + evis2 + evisPut)⟩
    else ⟨st, (), (0, 0)⟩
  | .deleteLeaf v =>
    if hv : st.trie.IsLeaf v then
      let T' := st.trie.deleteLeaf v hv
      let p := st.lpsNode v
      let cnt := st.inCount p
      if cnt = 1 ∧ st.childCount (some p) = 0 then
        let (par, oc) := eertreeParent p
        let (edges', ch', evisRem) :=
          match oc with
          | some c =>
            (Function.update st.edges par (avlRemove (st.edges par) c),
             Function.update st.childCount par (st.childCount par - 1),
             avlRemoveVisits (st.edges par) c)
          | none => (st.edges, st.childCount, 0)
        let st' : PersistentEertreeState α :=
          { st with
            trie := T'
            pals := st.pals.erase p
            inCount := Function.update st.inCount p 0
            childCount := ch'
            edges := edges'
            dlinkTrees := Function.update st.dlinkTrees (some p) .nil }
        ⟨st', (), (0, evisRem)⟩
      else
        let st' : PersistentEertreeState α :=
          { st with
            trie := T'
            inCount := Function.update st.inCount p (cnt - 1) }
        ⟨st', (), (0, 0)⟩
    else ⟨st, (), (0, 0)⟩
  | .queryEertree => ⟨st, insert none (st.pals.image some), (0, 0)⟩
  | .queryDistinctPals => ⟨st, st.pals, (0, 0)⟩
  | .queryLps v => ⟨st, st.lpsNode v, (0, 0)⟩

/-- Exact abstract direct-link partial map `c ↦ (eertreeDlink x c).map PalStr.mk`. -/
@[expose] def eertreeDlinkMap (x : EertreeNode α) (c : α) : Option (PalStr α) :=
  (eertreeDlink x c).map PalStr.mk

/-- Representation invariant for the Direct-Link + Persistent AVL Tree algorithm. -/
structure PersistentEertreeRep (T : Trie α) (st : PersistentEertreeState α) : Prop where
  /-- Exact trie equality. -/
  trie_eq : st.trie = T
  /-- Exact distinct palindrome set. -/
  pals_eq : st.pals = T.distinctPalindromes
  /-- Exact `lps` stored at every trie node. -/
  lps_eq : ∀ v ∈ T.nodes, st.lpsNode v = lps v
  /-- Exact `slink` stored at every EERTREE node. -/
  slink_eq : ∀ x ∈ T.eertreeNodes, st.slink x = eertreeSlink x
  /-- Exact incoming trie-node count for every palindrome. -/
  inCount_eq : ∀ p ∈ T.distinctPalindromes,
    st.inCount p = (T.nodes.filter fun v ↦ lps v = p).card
  /-- Exact outgoing transition-edge AVL representation at every EERTREE node. -/
  edges_rep : ∀ x ∈ T.eertreeNodes, AVLMapRep (eertreeEdgeMap T x) (st.edges x)
  /-- Exact outgoing child count equals AVL cardinality at every EERTREE node. -/
  childCount_eq : ∀ x ∈ T.eertreeNodes, st.childCount x = (AVLTree.elements (st.edges x)).card
  /-- Empty AVL edge maps outside `T.eertreeNodes`. -/
  edges_outside : ∀ x, x ∉ T.eertreeNodes → st.edges x = .nil
  /-- Zero child count outside `T.eertreeNodes`. -/
  childCount_outside : ∀ x, x ∉ T.eertreeNodes → st.childCount x = 0
  /-- Exact persistent AVL direct-link map at every EERTREE node. -/
  dlink_rep : ∀ x ∈ T.eertreeNodes, AVLMapRep (eertreeDlinkMap x) (st.dlinkTrees x)

/-- Initial state satisfies `PersistentEertreeRep Trie.rootOnly`. -/
theorem persistentEertreeRep_init :
    PersistentEertreeRep (Trie.rootOnly (α := α)) PersistentEertreeState.init := by
  have hq := qlinkEertreeRep_init (α := α)
  have hnodes : (Trie.rootOnly (α := α)).eertreeNodes = {none, some []} := by
    have hdp := hq.pals_eq.symm
    simp [Trie.eertreeNodes_eq_insert_image, hdp]
  refine ⟨hq.trie_eq, hq.pals_eq, hq.lps_eq, hq.slink_eq, hq.inCount_eq, hq.edges_rep,
    hq.childCount_eq, hq.edges_outside, hq.childCount_outside, ?_⟩
  intro x hx
  rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · have h0 : eertreeDlinkMap (none : EertreeNode α) = fun _ ↦ none := by
      funext c; simp [eertreeDlinkMap]
    rw [h0]; exact avlMapRep_empty
  · have h0 : eertreeDlinkMap (some ([] : List α)) = fun _ ↦ none := by
      funext c; simp [eertreeDlinkMap]
    rw [h0]; exact avlMapRep_empty

/-- Support-size bound on every persistent direct-link AVL tree:
for every `x ∈ T.eertreeNodes`, `(AVLTree.elements (st.dlinkTrees x)).card ≤
min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α)`. -/
theorem PersistentEertreeRep.dlinkTree_card_le [Fintype α] {T : Trie α}
    {st : PersistentEertreeState α} (hr : PersistentEertreeRep T st)
    {x : EertreeNode α} (hx : x ∈ T.eertreeNodes) :
    (AVLTree.elements (st.dlinkTrees x)).card ≤
      min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α) := by
  have hdom := (hr.dlink_rep x hx).card_eq_dom
    (dom := Finset.univ.filter fun c : α ↦ eertreeDlink x c ≠ none) (by
      intro c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eertreeDlinkMap]
      cases eertreeDlink x c <;> simp)
  rw [hdom]
  cases x with
  | none =>
    have hemp :
        (Finset.univ.filter fun c : α ↦ eertreeDlink (none : EertreeNode α) c ≠ none) = ∅ := by
      ext c; simp
    rw [hemp]; simp
  | some p =>
    obtain ⟨hppal, w, hw, hsuf⟩ :=
      Trie.mem_distinctPalindromes_iff_suffix.mp (Trie.some_mem_eertreeNodes_iff.mp hx)
    have h1 := card_dlink_support_le_min hppal
    have hlen : p.length ≤ T.height + 1 :=
      (hsuf.length_le.trans (T.length_le_height hw)).trans (Nat.le_succ _)
    have hlog := Nat.log_mono_right (b := 2) hlen
    exact h1.trans (min_le_min (by omega) (le_refl _))

/-- Shared parent-node resolution lemma for `persistentEertreeStep` on `.insertLeaf u c`. -/
private lemma persistent_insert_par_spec {T : Trie α} {st : PersistentEertreeState α}
    (hr : PersistentEertreeRep T st) {u : List α} {c : α} (hu : u ∈ T.nodes)
    {par : EertreeNode α}
    (hpar : par = if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c) :
    u ∈ st.trie.nodes ∧
    some (lps u) ∈ T.eertreeNodes ∧
    (if precChar u u.length (st.lpsNode u).length = some c then (some (st.lpsNode u), 0)
     else (match avlLookup (st.dlinkTrees (some (st.lpsNode u))) c with
        | some ⟨q⟩ => some q | none => none,
        avlLookupVisits (st.dlinkTrees (some (st.lpsNode u))) c)).1 = par ∧
    EertreeNode.wrap c par = lps (u ++ [c]) ∧
    par ∈ T.eertreeNodes := by
  subst hpar
  have hu_st : u ∈ st.trie.nodes := hr.trie_eq ▸ hu
  have hpu_eq : st.lpsNode u = lps u := hr.lps_eq u hu
  have hpu_mem : some (lps u) ∈ T.eertreeNodes :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
      (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps u, u, hu, lps_isSuffix u⟩))
  have hpar_eq :
      (if precChar u u.length (st.lpsNode u).length = some c then (some (st.lpsNode u), 0)
       else (match avlLookup (st.dlinkTrees (some (st.lpsNode u))) c with
          | some ⟨q⟩ => some q | none => none,
          avlLookupVisits (st.dlinkTrees (some (st.lpsNode u))) c)).1 =
      if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c := by
    rw [hpu_eq]
    split_ifs
    · rfl
    · rw [(hr.dlink_rep _ hpu_mem).lookup_eq c]
      simp only [eertreeDlinkMap]
      cases eertreeDlink (some (lps u)) c <;> rfl
  have hpar_wrap : EertreeNode.wrap c
      (if precChar u u.length (lps u).length = some c then some (lps u)
       else eertreeDlink (some (lps u)) c) = lps (u ++ [c]) := by
    rw [lps_append_eq_wrap u c]; split_ifs <;> rfl
  have hpar_mem : (if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c) ∈ T.eertreeNodes := by
    split_ifs
    · exact hpu_mem
    · have hd := eertreeDlink_spec (lps u).length (lps u) rfl (palindrome_lps u) c
      cases hdl : eertreeDlink (some (lps u)) c with
      | none => exact Finset.mem_insert_self _ _
      | some q =>
        rw [hdl] at hd
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Trie.mem_distinctPalindromes_iff_suffix.mpr
            ⟨hd.1, u, hu, hd.2.1.trans (lps_isSuffix u)⟩))
  exact ⟨hu_st, hpu_mem, hpar_eq, hpar_wrap, hpar_mem⟩

/-- Helper extracting membership of `EertreeNode.wrap c (eertreeDlink (some q) c)` from
`eertreeSlink_wrap_mem`. -/
private lemma wrap_dlink_mem_distinctPalindromes {T : Trie α} {q : List α} {c : α}
    (hs_mem : lps (EertreeNode.wrap c (some q)).tail ∈ T.distinctPalindromes)
    (hs_eq : eertreeSlink (some (EertreeNode.wrap c (some q))) =
      some (EertreeNode.wrap c (eertreeDlink (some q) c))) :
    EertreeNode.wrap c (eertreeDlink (some q) c) ∈ T.distinctPalindromes := by
  have h1 : lps (EertreeNode.wrap c (some q)).tail =
      EertreeNode.wrap c (eertreeDlink (some q) c) := by
    simp only [EertreeNode.wrap_some, eertreeSlink_some_cons, Option.some.injEq] at hs_eq
    exact hs_eq
  rwa [← h1]

/-- Exact preservation of `PersistentEertreeRep` under `persistentEertreeStep`. -/
theorem persistentEertreeStep_correct {T : Trie α} {st : PersistentEertreeState α}
    (hr : PersistentEertreeRep T st) (o : DynamicEertreeOp α) (hv : dynamicEertreeValid T o) :
    (persistentEertreeStep st o).answer = (dynamicEertreeStepFn T o).2 ∧
    PersistentEertreeRep (dynamicEertreeStepFn T o).1 (persistentEertreeStep st o).state := by
  cases o with
  | queryEertree =>
    exact ⟨by simp [persistentEertreeStep, Trie.eertreeNodes_eq_insert_image, hr.pals_eq], hr⟩
  | queryDistinctPals =>
    exact ⟨by simp [persistentEertreeStep, hr.pals_eq], hr⟩
  | queryLps v =>
    exact ⟨by simp [persistentEertreeStep, hr.lps_eq v hv], hr⟩
  | insertLeaf u c =>
    rcases hv with ⟨hu, hfresh⟩
    let par : EertreeNode α :=
      if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c
    obtain ⟨hu_st, hpu_mem, hpar_eq, hpar_wrap, hpar_mem⟩ :=
      persistent_insert_par_spec hr hu (par := par) rfl
    have hlookup1 : avlLookup (st.edges par) c = eertreeEdgeMap T par c :=
      (hr.edges_rep par hpar_mem).lookup_eq c
    refine ⟨by simp [persistentEertreeStep], ?_⟩
    simp only [persistentEertreeStep, dite_eq_left hu_st, dynamicEertreeStepFn_insertLeaf,
      dite_eq_left hu]
    rw [hpar_eq, hlookup1]
    by_cases hold : lps (u ++ [c]) ∈ T.distinctPalindromes
    · have hem : eertreeEdgeMap T par c = some ⟨lps (u ++ [c])⟩ := by
        rw [eertreeEdgeMap_eq_ite, hpar_wrap, ite_eq_left hold]
      rw [hem]
      dsimp only
      obtain ⟨hdp_eq, hnodes_eq, hedge_eq⟩ := insertLeaf_old_pal hu hold
      refine ⟨by ext w; simp [Trie.insertLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_eq],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv'
        simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hv'
        rcases hv' with rfl | hvT
        · simp
        · have hne : v ≠ u ++ [c] := fun h ↦ hfresh (h ▸ hvT)
          simp [Function.update_of_ne hne, hr.lps_eq v hvT]
      · intro x hx; rw [hnodes_eq] at hx; exact hr.slink_eq x hx
      · intro q hq
        rw [hdp_eq] at hq
        rw [card_filter_lps_insertLeaf hu hfresh q]
        by_cases hqp : q = lps (u ++ [c])
        · subst hqp; simp [hr.inCount_eq _ hq]
        · rw [ite_eq_right hqp]; simp [Function.update_of_ne hqp, hr.inCount_eq q hq]
      · intro x hx; rw [hnodes_eq] at hx; rw [hedge_eq x]; exact hr.edges_rep x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.childCount_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.edges_outside x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.childCount_outside x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.dlink_rep x hx
    · have hem : eertreeEdgeMap T par c = none := by
        rw [eertreeEdgeMap_eq_ite, hpar_wrap, ite_eq_right hold]
      rw [hem]
      dsimp only
      set p := EertreeNode.wrap c par
      have hp_eq : p = lps (u ++ [c]) := hpar_wrap
      have hp_ne : p ≠ [] := by dsimp only [p]; cases hpc : par <;> simp
      have hdp_new :
          (T.insertLeaf u c hu).distinctPalindromes = insert p T.distinctPalindromes := by
        rw [hp_eq]; exact T.distinctPalindromes_insertLeaf hu
      have hnodes_new : (T.insertLeaf u c hu).eertreeNodes = insert (some p) T.eertreeNodes := by
        simp [Trie.eertreeNodes_eq_insert_image, hdp_new, Finset.image_insert, Finset.insert_comm]
      let slTriple := match par with
        | none => (some ([] : List α), 0, 0)
        | some q =>
          let par2 := match avlLookup (st.dlinkTrees (some q)) c with
            | some ⟨r⟩ => some r | none => none
          let dv2 := avlLookupVisits (st.dlinkTrees (some q)) c
          let ev2 := avlLookupVisits (st.edges par2) c
          let slNode := match avlLookup (st.edges par2) c with
            | some ⟨s⟩ => some s | none => some ([] : List α)
          (slNode, dv2, ev2)
      have hsl_eq : slTriple.1 = eertreeSlink (some p) := by
        cases hpar_c : par with
        | none =>
          simp only [slTriple, hpar_c, p, EertreeNode.wrap_none, eertreeSlink_some_cons, lps_nil]
        | some q =>
          simp only [slTriple, hpar_c]
          have hq_mem : some q ∈ T.eertreeNodes := hpar_c ▸ hpar_mem
          have hwrap_q : EertreeNode.wrap c (some q) = lps (u ++ [c]) := hpar_c ▸ hpar_wrap
          have hw := (wrap_suffix_append_iff (x := some q)).mp (hwrap_q ▸ lps_isSuffix (u ++ [c]))
          have hqpal : q.Palindrome :=
            (Trie.mem_distinctPalindromes_iff_suffix.mp
              (Trie.some_mem_eertreeNodes_iff.mp hq_mem)).1
          have hdl2 : (match avlLookup (st.dlinkTrees (some q)) c with
              | some ⟨r⟩ => some r | none => none) = eertreeDlink (some q) c := by
            rw [(hr.dlink_rep _ hq_mem).lookup_eq c]
            simp only [eertreeDlinkMap]
            cases eertreeDlink (some q) c <;> rfl
          rw [hdl2]
          have hpar2_mem : eertreeDlink (some q) c ∈ T.eertreeNodes := by
            have hd := eertreeDlink_spec q.length q rfl hqpal c
            cases hdl : eertreeDlink (some q) c with
            | none => exact Finset.mem_insert_self _ _
            | some r =>
              rw [hdl] at hd
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
                (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨hd.1, u, hu, hd.2.1.trans hw.1⟩))
          rw [(hr.edges_rep _ hpar2_mem).lookup_eq c]
          obtain ⟨hs_mem, hs_eq⟩ := eertreeSlink_wrap_mem hu hqpal hw.1 hw.2
          have hwrap_in := wrap_dlink_mem_distinctPalindromes hs_mem hs_eq
          rw [eertreeEdgeMap_of_mem hwrap_in]
          simpa [p, hpar_c] using hs_eq.symm
      have hsl_mem : eertreeSlink (some p) ∈ T.eertreeNodes := by
        cases hpar_c : par with
        | none =>
          simp only [p, hpar_c, EertreeNode.wrap_none, eertreeSlink_some_cons, lps_nil]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem some T.nil_mem_distinctPalindromes)
        | some q =>
          have hq_mem : some q ∈ T.eertreeNodes := hpar_c ▸ hpar_mem
          have hwrap_q : EertreeNode.wrap c (some q) = lps (u ++ [c]) := hpar_c ▸ hpar_wrap
          have hw := (wrap_suffix_append_iff (x := some q)).mp (hwrap_q ▸ lps_isSuffix (u ++ [c]))
          have hqpal : q.Palindrome :=
            (Trie.mem_distinctPalindromes_iff_suffix.mp
              (Trie.some_mem_eertreeNodes_iff.mp hq_mem)).1
          obtain ⟨hs_mem, _⟩ := eertreeSlink_wrap_mem hu hqpal hw.1 hw.2
          have : eertreeSlink (some p) = some (lps (EertreeNode.wrap c (some q)).tail) := by
            simp [p, hpar_c]
          rw [this]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hs_mem)
      have hp_not_mem : some p ∉ T.eertreeNodes := by
        rw [Trie.some_mem_eertreeNodes_iff]
        exact hp_eq ▸ hold
      have hnew_dlink_rep : AVLMapRep (eertreeDlinkMap (some p))
          (match slTriple.1 with
          | some s =>
            match precChar (u ++ [c]) (u ++ [c]).length s.length with
            | some b =>
              (avlPut (st.dlinkTrees (some s)) b ⟨s⟩,
               avlPutVisits (st.dlinkTrees (some s)) b ⟨s⟩,
               avlPutAllocs (st.dlinkTrees (some s)) b ⟨s⟩)
            | none => (st.dlinkTrees (some s), 0, 0)
          | none => (.nil, 0, 0)).1 := by
        rw [hsl_eq]
        obtain ⟨s, hs_eq, _, _, hslt, _⟩ := eertreeSlink_spec hp_ne
        rw [hs_eq]
        dsimp only
        have hpc_eq : precChar (u ++ [c]) (u ++ [c]).length s.length = slinkPrecChar (some p) := by
          rw [precChar_of_suffix (hp_eq ▸ lps_isSuffix (u ++ [c])) hslt]
          cases hp_c : p with
          | nil => exact absurd hp_c hp_ne
          | cons a rest =>
            rw [hp_c] at hs_eq
            simp only [eertreeSlink_some_cons, Option.some.injEq] at hs_eq
            rw [← hs_eq]; rfl
        obtain ⟨b, hb⟩ := slinkPrecChar_isSome hp_ne
        rw [hpc_eq, hb]
        dsimp only
        have hmap_eq : eertreeDlinkMap (some p) =
            Function.update (eertreeDlinkMap (some s)) b (some ⟨s⟩) := by
          funext a
          rw [eertreeDlinkMap, eertreeDlink_eq (some p) a, hb, hs_eq]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : some b ≠ some a := fun h ↦ hab (Option.some.inj h).symm
            simp [eertreeDlinkMap, Function.update_of_ne hab, hne]
        rw [hmap_eq]
        exact (hr.dlink_rep (some s) (hs_eq ▸ hsl_mem)).put b ⟨s⟩
      refine ⟨by ext w; simp [Trie.insertLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_new],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv'
        simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hv'
        rcases hv' with rfl | hvT
        · simp [hp_eq]
        · have hne : v ≠ u ++ [c] := fun h ↦ hfresh (h ▸ hvT)
          simp [Function.update_of_ne hne, hr.lps_eq v hvT]
      · intro x hx
        rw [hnodes_new, Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp only [Function.update_self]; exact hsl_eq
        · have hne : x ≠ some p := fun h ↦ hp_not_mem (h ▸ hxT)
          simp [Function.update_of_ne hne, hr.slink_eq x hxT]
      · intro q hq
        rw [card_filter_lps_insertLeaf hu hfresh q]
        rw [hdp_new, Finset.mem_insert] at hq
        rcases hq with rfl | hqT
        · simp only [Function.update_self, hp_eq, ↓reduceIte]
          have hzero : (T.nodes.filter fun v ↦ lps v = lps (u ++ [c])).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v hvT hlv
            exact hold (hlv ▸ Trie.mem_distinctPalindromes_iff_suffix.mpr
              ⟨palindrome_lps v, v, hvT, lps_isSuffix v⟩)
          omega
        · have hne : q ≠ p := fun h ↦ hold (hp_eq ▸ h ▸ hqT)
          have hne' : q ≠ lps (u ++ [c]) := hp_eq ▸ hne
          simp [Function.update_of_ne hne, hne', hr.inCount_eq q hqT]
      · intro x hx
        rw [eertreeEdgeMap_insertLeaf hu hpar_wrap x]
        by_cases hxp : x = par
        · subst hxp
          simp only [↓reduceIte, Function.update_self, ← hp_eq]
          exact (hr.edges_rep par hpar_mem).put c ⟨p⟩
        · simp only [ite_eq_right hxp, Function.update_of_ne hxp]
          rw [hnodes_new, Finset.mem_insert] at hx
          rcases hx with rfl | hxT
          · have hem0 : eertreeEdgeMap T (some p) = fun _ ↦ none := by
              funext b
              have hnot : EertreeNode.wrap b (some p) ∉ T.distinctPalindromes := fun hb ↦ by
                rw [Trie.mem_distinctPalindromes_iff_suffix] at hb
                obtain ⟨_, w, hw, ⟨pre, hpre⟩⟩ := hb
                have hpref : pre ++ [b] ++ p <+: w :=
                  ⟨[b], by simpa [List.append_assoc] using hpre⟩
                have hw' := T.prefix_closed hpref hw
                exact hold (hp_eq ▸ Trie.mem_distinctPalindromes_iff_suffix.mpr
                  ⟨hp_eq ▸ palindrome_lps (u ++ [c]), pre ++ [b] ++ p, hw', List.suffix_append _ _⟩)
              exact eertreeEdgeMap_of_notMem hnot
            rw [hem0, hr.edges_outside (some p) hp_not_mem]
            exact avlMapRep_empty
          · exact hr.edges_rep x hxT
      · intro x hx
        by_cases hxp : x = par
        · subst hxp
          simp only [Function.update_self]
          rw [hr.childCount_eq par hpar_mem]
          have hrep_par := hr.edges_rep par hpar_mem
          have hnot_c : avlLookup (st.edges par) c = none := by rw [hrep_par.lookup_eq c, hem]
          have hput_eq :
              avlPut (st.edges par) c ⟨p⟩ = AVLTree.insert ⟨c, some ⟨p⟩⟩ (st.edges par) :=
            avlPut_of_lookup_none hnot_c
          rw [hput_eq, AVLTree.elements_insert]
          have hnot_in :
              (⟨c, some ⟨p⟩⟩ : MapEntry α (PalStr α)) ∉ AVLTree.elements (st.edges par) := by
            intro hmem
            obtain ⟨_, _, hfv⟩ := hrep_par.2.1 _ hmem
            rw [hem] at hfv; cases hfv
          exact (Finset.card_insert_of_notMem hnot_in).symm
        · simp only [Function.update_of_ne hxp]
          rw [hnodes_new, Finset.mem_insert] at hx
          rcases hx with rfl | hxT
          · rw [hr.childCount_outside (some p) hp_not_mem, hr.edges_outside (some p) hp_not_mem]
            rfl
          · exact hr.childCount_eq x hxT
      · intro x hx
        rw [hnodes_new, Finset.mem_insert, not_or] at hx
        have hne_par : x ≠ par := fun h ↦ hx.2 (h ▸ hpar_mem)
        simp [Function.update_of_ne hne_par, hr.edges_outside x hx.2]
      · intro x hx
        rw [hnodes_new, Finset.mem_insert, not_or] at hx
        have hne_par : x ≠ par := fun h ↦ hx.2 (h ▸ hpar_mem)
        simp [Function.update_of_ne hne_par, hr.childCount_outside x hx.2]
      · intro x hx
        rw [hnodes_new, Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp only [Function.update_self]
          exact hnew_dlink_rep
        · have hne : x ≠ some p := fun h ↦ hp_not_mem (h ▸ hxT)
          simp only [Function.update_of_ne hne]
          exact hr.dlink_rep x hxT
  | deleteLeaf v =>
    change T.IsLeaf v at hv
    have hv_st : st.trie.IsLeaf v := hr.trie_eq ▸ hv
    have hp_eq : st.lpsNode v = lps v := hr.lps_eq v hv.1
    have hp_mem : lps v ∈ T.distinctPalindromes :=
      Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps v, v, hv.1, lps_isSuffix v⟩
    have hp_node : some (lps v) ∈ T.eertreeNodes :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hp_mem)
    have hcond_iff : (st.inCount (st.lpsNode v) = 1 ∧ st.childCount (some (st.lpsNode v)) = 0) ↔
        T.ShouldDeletePal v := by
      rw [hp_eq, hr.inCount_eq _ hp_mem, hr.childCount_eq _ hp_node]
      exact (shouldDeletePal_iff_counts hv hr.edges_rep).symm
    have hiff := T.distinctPalindromes_deleteLeaf_iff hv
    refine ⟨by simp [persistentEertreeStep], ?_⟩
    simp only [persistentEertreeStep, dite_eq_left hv_st, dynamicEertreeStepFn_deleteLeaf,
      dite_eq_left hv]
    by_cases hdel : T.ShouldDeletePal v
    · have hcond : st.inCount (st.lpsNode v) = 1 ∧ st.childCount (some (st.lpsNode v)) = 0 :=
        hcond_iff.mpr hdel
      rw [ite_eq_left hcond, hp_eq]
      have hlps_ne : lps v ≠ [] := (T.eertreeSlink_ne_of_shouldDelete hv hdel).1
      obtain ⟨par, c, hpar_eq, hpar_wrap, hpar_val⟩ := eertreeParent_spec (palindrome_lps v) hlps_ne
      rw [hpar_eq]
      dsimp only
      have hdp_del : (T.deleteLeaf v hv).distinctPalindromes =
          T.distinctPalindromes.erase (lps v) := by
        ext q; rw [Finset.mem_erase]
        by_cases hq : q = lps v
        · subst hq; simp [hiff.1.mpr hdel]
        · simp [hq, hiff.2 q hq]
      have hnodes_del : (T.deleteLeaf v hv).eertreeNodes =
          T.eertreeNodes.erase (some (lps v)) := by
        ext x
        simp only [Trie.eertreeNodes_eq_insert_image, hdp_del, Finset.mem_insert, Finset.mem_image,
          Finset.mem_erase]
        cases x with
        | none => simp
        | some q =>
          simp only [Option.some.injEq, false_or, exists_eq_right, ne_eq, reduceCtorEq]
      have hpar_mem : par ∈ T.eertreeNodes := by
        cases hpc : par with
        | none => exact Finset.mem_insert_self _ _
        | some q =>
          rw [hpc] at hpar_wrap hpar_val
          obtain ⟨pre_v, hpre_v⟩ := lps_isSuffix v
          have h1 : c :: (q ++ [c]) = lps v := hpar_wrap
          have hpref : (pre_v ++ [c]) ++ q <+: v :=
            ⟨[c], by simpa [List.append_assoc, h1] using hpre_v⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (Trie.mem_distinctPalindromes_iff_suffix.mpr
              ⟨hpar_val, (pre_v ++ [c]) ++ q, T.prefix_closed hpref hv.1,
                List.suffix_append _ _⟩))
      have hpar_ne : par ≠ some (lps v) := fun h ↦ by
        have := congrArg List.length hpar_wrap
        simp only [h, EertreeNode.length_wrap] at this
        omega
      refine ⟨by ext w; simp [Trie.deleteLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_del],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; exact hr.lps_eq w (Finset.mem_of_mem_erase hw)
      · intro x hx; rw [hnodes_del] at hx; exact hr.slink_eq x (Finset.mem_of_mem_erase hx)
      · intro q hq
        rw [hdp_del, Finset.mem_erase] at hq
        rw [card_filter_lps_deleteLeaf hv q, ite_eq_right hq.1]
        dsimp only
        rw [Function.update_of_ne hq.1]
        exact hr.inCount_eq q hq.2
      · intro x hx
        rw [eertreeEdgeMap_deleteLeaf_removed hv hdel hpar_wrap x]
        by_cases hxp : x = par
        · subst hxp
          simp only [↓reduceIte, Function.update_self]
          exact (hr.edges_rep x hpar_mem).remove c
        · simp only [ite_eq_right hxp, Function.update_of_ne hxp]
          rw [hnodes_del] at hx; exact hr.edges_rep x (Finset.mem_of_mem_erase hx)
      · intro x hx
        by_cases hxp : x = par
        · subst hxp
          simp only [Function.update_self]
          rw [hr.childCount_eq x hpar_mem]
          have hrep_par := hr.edges_rep x hpar_mem
          have hmem_c : eertreeEdgeMap T x c = some ⟨lps v⟩ := by
            rw [eertreeEdgeMap_eq_ite, hpar_wrap, ite_eq_left hp_mem]
          have hlook_c : avlLookup (st.edges x) c = some ⟨lps v⟩ := by
            rw [hrep_par.lookup_eq c, hmem_c]
          have hrem_eq : avlRemove (st.edges x) c =
              AVLTree.erase ⟨c, some ⟨lps v⟩⟩ (st.edges x) :=
            avlRemove_of_lookup_some hlook_c
          rw [hrem_eq, AVLTree.elements_erase hrep_par.1.ordered]
          exact (Finset.card_erase_of_mem (hrep_par.2.2 c ⟨lps v⟩ hmem_c)).symm
        · simp only [Function.update_of_ne hxp]
          rw [hnodes_del] at hx; exact hr.childCount_eq x (Finset.mem_of_mem_erase hx)
      · intro x hx
        rw [hnodes_del, Finset.mem_erase, not_and] at hx
        by_cases hxv : x = some (lps v)
        · subst hxv
          dsimp only
          rw [Function.update_of_ne hpar_ne.symm]
          have h0 : (AVLTree.elements (st.edges (some (lps v)))).card = 0 := by
            rw [← hr.childCount_eq _ hp_node, ← hp_eq]; exact hcond.2
          cases ht : st.edges (some (lps v)) with
          | nil => rfl
          | node k h l r =>
            rw [ht] at h0
            have hmem : k ∈ AVLTree.elements (AVLTree.node k h l r) := by
              simp [AVLTree.elements, SearchTree.elements]
            exact absurd hmem (by rw [Finset.card_eq_zero.mp h0]; simp)
        · have hx_not : x ∉ T.eertreeNodes := fun h ↦ hx hxv h
          have hxp : x ≠ par := fun h ↦ hx_not (h ▸ hpar_mem)
          simp [Function.update_of_ne hxp, hr.edges_outside x hx_not]
      · intro x hx
        rw [hnodes_del, Finset.mem_erase, not_and] at hx
        by_cases hxv : x = some (lps v)
        · subst hxv
          dsimp only
          rw [Function.update_of_ne hpar_ne.symm, ← hp_eq]
          exact hcond.2
        · have hx_not : x ∉ T.eertreeNodes := fun h ↦ hx hxv h
          have hxp : x ≠ par := fun h ↦ hx_not (h ▸ hpar_mem)
          simp [Function.update_of_ne hxp, hr.childCount_outside x hx_not]
      · intro x hx
        rw [hnodes_del, Finset.mem_erase] at hx
        simp only [Function.update_of_ne hx.1]
        exact hr.dlink_rep x hx.2
    · have hcond : ¬ (st.inCount (st.lpsNode v) = 1 ∧ st.childCount (some (st.lpsNode v)) = 0) :=
        fun h ↦ hdel (hcond_iff.mp h)
      rw [ite_eq_right hcond, hp_eq]
      have hdp_eq : (T.deleteLeaf v hv).distinctPalindromes = T.distinctPalindromes := by
        ext q
        by_cases hq : q = lps v
        · subst hq
          have hstay : lps v ∈ (T.deleteLeaf v hv).distinctPalindromes := by
            by_contra hnot; exact hdel (hiff.1.mp hnot)
          simp [hstay, hp_mem]
        · exact hiff.2 q hq
      have hnodes_eq : (T.deleteLeaf v hv).eertreeNodes = T.eertreeNodes := by
        simp [Trie.eertreeNodes_eq_insert_image, hdp_eq]
      have hedge_eq : ∀ x, eertreeEdgeMap (T.deleteLeaf v hv) x = eertreeEdgeMap T x := by
        intro x; funext b; simp [eertreeEdgeMap_eq_ite, hdp_eq]
      refine ⟨by ext w; simp [Trie.deleteLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_eq],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; exact hr.lps_eq w (Finset.mem_of_mem_erase hw)
      · intro x hx; rw [hnodes_eq] at hx; exact hr.slink_eq x hx
      · intro q hq
        rw [hdp_eq] at hq
        rw [card_filter_lps_deleteLeaf hv q]
        by_cases hqp : q = lps v
        · subst hqp; simp [hr.inCount_eq _ hp_mem]
        · rw [ite_eq_right hqp]; simp [Function.update_of_ne hqp, hr.inCount_eq q hq]
      · intro x hx; rw [hnodes_eq] at hx; rw [hedge_eq x]; exact hr.edges_rep x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.childCount_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.edges_outside x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.childCount_outside x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.dlink_rep x hx

/-- Concrete `StateTransitionImpl` for the Direct-Link + Persistent AVL Tree online EERTREE
algorithm (Theorem 3, Corollary 3, Corollary 5(2)). -/
@[expose] def persistentEertreeImpl :
    StateTransitionImpl (dynamicEertreeSpec α)
      (Execution.ofStep (S := dynamicEertreeSpec α) (persistentEertreeStep (α := α))) :=
  StateTransitionImpl.ofStep (D := dynamicEertreeSpec α) PersistentEertreeRep
    (persistentEertreeStep (α := α)) fun o hr hv ↦ persistentEertreeStep_correct hr o hv

/-- **Exact Corollary 5 Bullet 2 (`cor:dpal_deletion`, `main.tex:1131-1136`)**:
every dynamic update on `persistentEertreeImpl` executes
`≤ 10 * Nat.log 2 (min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α) + 1)` persistent-tree
node visits (`O(log min(log h, σ))`) and `≤ 10 * Nat.log 2 (Fintype.card α + 1)` AVL edge visits
(`O(P(σ))`). -/
theorem cor5_bullet2_dlink_persistent_deletion [Fintype α] :
    Bound (persistentEertreeImpl (α := α)) (fun tr ↦ tr.1 + tr.2)
      (fun T _ ↦
        10 * Nat.log 2 (min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α) + 1) +
        10 * Nat.log 2 (Fintype.card α + 1)) := by
  intro T st o a st' tr hr hv he
  have htr : tr = (persistentEertreeStep st o).trace := (congrArg StepResult.trace he).symm
  rw [htr]
  dsimp only
  set M := min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α)
  have hlog_sig : ∀ x ∈ T.eertreeNodes,
      Nat.log 2 ((AVLTree.elements (st.edges x)).card + 1) ≤ Nat.log 2 (Fintype.card α + 1) := by
    intro x hx
    apply Nat.log_mono_right
    have hdom := (hr.edges_rep x hx).card_eq_dom
      (dom := Finset.univ.filter fun c : α ↦ (eertreeEdgeMap T x c).isSome) (by intro c; simp)
    rw [hdom]
    have := (Finset.card_filter_le (Finset.univ : Finset α)
      (fun c ↦ (eertreeEdgeMap T x c).isSome)).trans (by rw [Finset.card_univ])
    omega
  have hlog_dl : ∀ x ∈ T.eertreeNodes,
      Nat.log 2 ((AVLTree.elements (st.dlinkTrees x)).card + 1) ≤ Nat.log 2 (M + 1) :=
    fun x hx ↦ Nat.log_mono_right (Nat.add_le_add_right (hr.dlinkTree_card_le hx) 1)
  cases o with
  | queryEertree => simp [persistentEertreeStep]
  | queryDistinctPals => simp [persistentEertreeStep]
  | queryLps v => simp [persistentEertreeStep]
  | insertLeaf u c =>
    rcases hv with ⟨hu, _⟩
    let par : EertreeNode α :=
      if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c
    obtain ⟨hu_st, hpu_mem, hpar_eq, hpar_wrap, hpar_mem⟩ :=
      persistent_insert_par_spec hr hu (par := par) rfl
    have hpu_eq : st.lpsNode u = lps u := hr.lps_eq u hu
    have hdvis1 :
        (if precChar u u.length (st.lpsNode u).length = some c then (some (st.lpsNode u), 0)
         else (match avlLookup (st.dlinkTrees (some (st.lpsNode u))) c with
            | some ⟨q⟩ => some q | none => none,
            avlLookupVisits (st.dlinkTrees (some (st.lpsNode u))) c)).2 ≤
        2 * Nat.log 2 (M + 1) := by
      rw [hpu_eq]
      split_ifs
      · omega
      · have h1 := (hr.dlink_rep _ hpu_mem).lookupVisits_le c
        have h2 := hlog_dl _ hpu_mem
        omega
    have hevis1 : avlLookupVisits (st.edges par) c ≤ 2 * Nat.log 2 (Fintype.card α + 1) := by
      have h1 := (hr.edges_rep par hpar_mem).lookupVisits_le c
      have h2 := hlog_sig par hpar_mem
      omega
    simp only [persistentEertreeStep, dite_eq_left hu_st]
    rw [hpar_eq]
    cases hlook : avlLookup (st.edges par) c with
    | some _ => dsimp only; omega
    | none =>
      dsimp only
      have hevisPut : avlPutVisits (st.edges par) c ⟨EertreeNode.wrap c par⟩ ≤
          6 * Nat.log 2 (Fintype.card α + 1) := by
        have h1 := (hr.edges_rep par hpar_mem).putVisits_le c ⟨EertreeNode.wrap c par⟩
        have h2 := hlog_sig par hpar_mem
        omega
      cases hpc : par with
      | none =>
        rw [hpc] at hevis1 hevisPut
        dsimp only
        have hnil_mem : some ([] : List α) ∈ T.eertreeNodes :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some T.nil_mem_distinctPalindromes)
        cases precChar (u ++ [c]) (u ++ [c]).length [].length with
        | none => dsimp only; omega
        | some b =>
          dsimp only
          have h1 := (hr.dlink_rep (some []) hnil_mem).putVisits_le b ⟨[]⟩
          have h2 := hlog_dl (some []) hnil_mem
          omega
      | some q =>
        rw [hpc] at hevis1 hevisPut
        dsimp only
        have hq_mem : some q ∈ T.eertreeNodes := hpc ▸ hpar_mem
        have hq_valid : q.Palindrome ∧ q <:+ u ∧ precChar u u.length q.length = some c := by
          have hw := (wrap_suffix_append_iff (x := some q)).mp
            ((hpc ▸ hpar_wrap) ▸ lps_isSuffix (u ++ [c]))
          exact ⟨(Trie.mem_distinctPalindromes_iff_suffix.mp
            (Trie.some_mem_eertreeNodes_iff.mp hq_mem)).1, hw.1, hw.2⟩
        have hdvis2 : avlLookupVisits (st.dlinkTrees (some q)) c ≤ 2 * Nat.log 2 (M + 1) := by
          have h1 := (hr.dlink_rep (some q) hq_mem).lookupVisits_le c
          have h2 := hlog_dl (some q) hq_mem
          omega
        have hdl2 : (match avlLookup (st.dlinkTrees (some q)) c with
            | some ⟨r⟩ => some r | none => none) = eertreeDlink (some q) c := by
          rw [(hr.dlink_rep _ hq_mem).lookup_eq c]
          simp only [eertreeDlinkMap]
          cases eertreeDlink (some q) c <;> rfl
        rw [hdl2]
        have hpar2_mem : eertreeDlink (some q) c ∈ T.eertreeNodes := by
          have hd := eertreeDlink_spec q.length q rfl hq_valid.1 c
          cases hdl : eertreeDlink (some q) c with
          | none => exact Finset.mem_insert_self _ _
          | some r =>
            rw [hdl] at hd
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              (Trie.mem_distinctPalindromes_iff_suffix.mpr
                ⟨hd.1, u, hu, hd.2.1.trans hq_valid.2.1⟩))
        have hevis2 : avlLookupVisits (st.edges (eertreeDlink (some q) c)) c ≤
            2 * Nat.log 2 (Fintype.card α + 1) := by
          have h1 := (hr.edges_rep _ hpar2_mem).lookupVisits_le c
          have h2 := hlog_sig _ hpar2_mem
          omega
        obtain ⟨hs_mem, hs_eq⟩ := eertreeSlink_wrap_mem hu hq_valid.1 hq_valid.2.1 hq_valid.2.2
        have hwrap_in := wrap_dlink_mem_distinctPalindromes hs_mem hs_eq
        rw [(hr.edges_rep _ hpar2_mem).lookup_eq c, eertreeEdgeMap_of_mem hwrap_in]
        dsimp only
        have hsl_mem : some (EertreeNode.wrap c (eertreeDlink (some q) c)) ∈ T.eertreeNodes :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hwrap_in)
        cases precChar (u ++ [c]) (u ++ [c]).length
            (EertreeNode.wrap c (eertreeDlink (some q) c)).length with
        | none => dsimp only; omega
        | some b =>
          dsimp only
          have h1 := (hr.dlink_rep _ hsl_mem).putVisits_le b
            ⟨EertreeNode.wrap c (eertreeDlink (some q) c)⟩
          have h2 := hlog_dl _ hsl_mem
          omega
  | deleteLeaf v =>
    have hv_st : st.trie.IsLeaf v := hr.trie_eq ▸ hv
    simp only [persistentEertreeStep, dite_eq_left hv_st]
    split_ifs with hcond
    · rw [hr.lps_eq v hv.1]
      have hpar_mem_if : ∀ (par : EertreeNode α) (c : α), eertreeParent (lps v) = (par, some c) →
          par ∈ T.eertreeNodes := by
        intro par c hpeq
        have hlps_ne : lps v ≠ [] := fun h0 ↦ by
          have := lps_length_pos hv.2.1; rw [h0] at this; simp at this
        obtain ⟨par', c', hpeq', hwrap', hval'⟩ := eertreeParent_spec (palindrome_lps v) hlps_ne
        have h1 : par = par' ∧ c = c' := by
          rw [hpeq] at hpeq'
          exact ⟨(Prod.mk.inj hpeq').1, Option.some.inj (Prod.mk.inj hpeq').2⟩
        rcases h1 with ⟨rfl, rfl⟩
        cases hpc : par with
        | none => exact Finset.mem_insert_self _ _
        | some q =>
          rw [hpc] at hwrap' hval'
          obtain ⟨pre_v, hpre_v⟩ := lps_isSuffix v
          have h1 : c :: (q ++ [c]) = lps v := hwrap'
          have hpref : (pre_v ++ [c]) ++ q <+: v :=
            ⟨[c], by simpa [List.append_assoc, h1] using hpre_v⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (Trie.mem_distinctPalindromes_iff_suffix.mpr
              ⟨hval', (pre_v ++ [c]) ++ q, T.prefix_closed hpref hv.1,
                List.suffix_append _ _⟩))
      cases hpe : eertreeParent (lps v) with
      | mk par oc =>
        cases oc with
        | none => dsimp only; omega
        | some c =>
          dsimp only
          have hpm := hpar_mem_if par c hpe
          have h1 := (hr.edges_rep par hpm).removeVisits_le c
          have h2 := hlog_sig par hpm
          omega
    · dsimp only
      omega

/-- Single-step persistent allocation bound for `insertLeaf`:
if `lps (u ++ [c])` already exists, neither `numNewPals` nor `totalDlinkAllocs` changes;
if it is new, `numNewPals` increases by `1` and `totalDlinkAllocs` increases by at most
`12 * Nat.log 2 (min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α) + 1) + 3`. -/
private theorem persistentEertreeStep_insert_allocs [Fintype α] {T : Trie α}
    {st : PersistentEertreeState α} (hr : PersistentEertreeRep T st) {u : List α} {c : α}
    (hu : u ∈ T.nodes) :
    let st' := (persistentEertreeStep st (.insertLeaf u c)).state
    (st'.numNewPals = st.numNewPals ∧
      st'.totalDlinkAllocs = st.totalDlinkAllocs ∧
      (T.insertLeaf u c hu).distinctPalindromes.card = T.distinctPalindromes.card) ∨
    (st'.numNewPals = st.numNewPals + 1 ∧
      (T.insertLeaf u c hu).distinctPalindromes.card = T.distinctPalindromes.card + 1 ∧
      st'.totalDlinkAllocs ≤ st.totalDlinkAllocs +
        (12 * Nat.log 2 (min (4 * Nat.log 2 (T.height + 1) + 5) (Fintype.card α) + 1) + 3)) := by
  let par : EertreeNode α :=
    if precChar u u.length (lps u).length = some c then some (lps u)
    else eertreeDlink (some (lps u)) c
  obtain ⟨hu_st, _, hpar_eq, hpar_wrap, hpar_mem⟩ :=
    persistent_insert_par_spec hr hu (par := par) rfl
  dsimp only
  simp only [persistentEertreeStep, dite_eq_left hu_st]
  rw [hpar_eq, (hr.edges_rep par hpar_mem).lookup_eq c]
  by_cases hold : lps (u ++ [c]) ∈ T.distinctPalindromes
  · left
    have hem : eertreeEdgeMap T par c = some ⟨lps (u ++ [c])⟩ := by
      rw [eertreeEdgeMap_eq_ite, hpar_wrap, ite_eq_left hold]
    rw [hem]
    exact ⟨rfl, rfl, congrArg Finset.card (insertLeaf_old_pal hu hold).1⟩
  · right
    have hem : eertreeEdgeMap T par c = none := by
      rw [eertreeEdgeMap_eq_ite, hpar_wrap, ite_eq_right hold]
    rw [hem]
    have hdp : (T.insertLeaf u c hu).distinctPalindromes =
        insert (lps (u ++ [c])) T.distinctPalindromes := T.distinctPalindromes_insertLeaf hu
    have hcard_new : (T.insertLeaf u c hu).distinctPalindromes.card =
        T.distinctPalindromes.card + 1 := by rw [hdp, Finset.card_insert_of_notMem hold]
    refine ⟨rfl, hcard_new, ?_⟩
    dsimp only
    cases hpc : par with
    | none =>
      dsimp only
      have hnil_mem : some ([] : List α) ∈ T.eertreeNodes :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some T.nil_mem_distinctPalindromes)
      cases precChar (u ++ [c]) (u ++ [c]).length [].length with
      | none => dsimp only; omega
      | some b =>
        dsimp only
        have h1 := (hr.dlink_rep (some []) hnil_mem).putAllocs_le b ⟨[]⟩
        have h2 := Nat.log_mono_right (b := 2)
          (Nat.add_le_add_right (hr.dlinkTree_card_le hnil_mem) 1)
        omega
    | some q =>
      dsimp only
      have hq_mem : some q ∈ T.eertreeNodes := hpc ▸ hpar_mem
      have hq_valid : q.Palindrome ∧ q <:+ u ∧ precChar u u.length q.length = some c := by
        have hw := (wrap_suffix_append_iff (x := some q)).mp
          ((hpc ▸ hpar_wrap) ▸ lps_isSuffix (u ++ [c]))
        exact ⟨(Trie.mem_distinctPalindromes_iff_suffix.mp
          (Trie.some_mem_eertreeNodes_iff.mp hq_mem)).1, hw.1, hw.2⟩
      have hdl2 : (match avlLookup (st.dlinkTrees (some q)) c with
          | some ⟨r⟩ => some r | none => none) = eertreeDlink (some q) c := by
        rw [(hr.dlink_rep _ hq_mem).lookup_eq c]
        simp only [eertreeDlinkMap]; cases eertreeDlink (some q) c <;> rfl
      rw [hdl2]
      have hpar2_mem : eertreeDlink (some q) c ∈ T.eertreeNodes := by
        have hd := eertreeDlink_spec q.length q rfl hq_valid.1 c
        cases hdl : eertreeDlink (some q) c with
        | none => exact Finset.mem_insert_self _ _
        | some r =>
          rw [hdl] at hd
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨hd.1, u, hu, hd.2.1.trans hq_valid.2.1⟩))
      obtain ⟨hs_mem, hs_eq⟩ := eertreeSlink_wrap_mem hu hq_valid.1 hq_valid.2.1 hq_valid.2.2
      have hwrap_in := wrap_dlink_mem_distinctPalindromes hs_mem hs_eq
      rw [(hr.edges_rep _ hpar2_mem).lookup_eq c, eertreeEdgeMap_of_mem hwrap_in]
      dsimp only
      have hsl_mem : some (EertreeNode.wrap c (eertreeDlink (some q) c)) ∈ T.eertreeNodes :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hwrap_in)
      cases precChar (u ++ [c]) (u ++ [c]).length
          (EertreeNode.wrap c (eertreeDlink (some q) c)).length with
      | none => dsimp only; omega
      | some b =>
        dsimp only
        have h1 := (hr.dlink_rep _ hsl_mem).putAllocs_le b
          ⟨EertreeNode.wrap c (eertreeDlink (some q) c)⟩
        have h2 := Nat.log_mono_right (b := 2)
          (Nat.add_le_add_right (hr.dlinkTree_card_le hsl_mem) 1)
        omega

/-- **Exact Theorem 3 & Corollary 3 (`thm:eertree_online_dlink_persistent`,
`cor:eertree_online_dlink_persistent`, `main.tex:977-986`)**:
online EERTREE construction via direct links with persistent AVL trees achieves exact
`O(N + D * log min(log h, σ))` cumulative persistent-tree space (`totalDlinkAllocs`) and
`O(N (log min(log h, σ) + log σ))` total time. -/
theorem thm_eertree_online_dlink_persistent [Fintype α] (ops : List (List α × α))
    (hvalid : ∀ i (hi : i < ops.length),
      let st_i := (ops.take i).foldl
        (fun st op ↦ (persistentEertreeStep st (.insertLeaf op.1 op.2)).state)
        PersistentEertreeState.init
      ops[i].1 ∈ st_i.trie.nodes ∧ ops[i].1 ++ [ops[i].2] ∉ st_i.trie.nodes) :
    let run := ops.foldl (fun (acc : PersistentEertreeState α × ℕ) op ↦
      let res := persistentEertreeStep acc.1 (.insertLeaf op.1 op.2)
      (res.state, acc.2 + res.trace.1 + res.trace.2)) (PersistentEertreeState.init, 0)
    PersistentEertreeRep run.1.trie run.1 ∧
    run.1.pals = run.1.trie.distinctPalindromes ∧
    run.1.numNewPals + 1 = run.1.trie.distinctPalindromes.card ∧
    run.1.totalDlinkAllocs ≤
      run.1.trie.distinctPalindromes.card *
        (12 * Nat.log 2
          (min (4 * Nat.log 2 (run.1.trie.height + 1) + 5) (Fintype.card α) + 1) + 3) ∧
    run.2 ≤ ops.length *
      (10 * Nat.log 2 (min (4 * Nat.log 2 (run.1.trie.height + 1) + 5) (Fintype.card α) + 1) +
       10 * Nat.log 2 (Fintype.card α + 1)) := by
  have haux : ∀ (L : List (List α × α)),
      (∀ i (hi : i < L.length),
        let st_i := (L.take i).foldl
          (fun st op ↦ (persistentEertreeStep st (.insertLeaf op.1 op.2)).state)
          PersistentEertreeState.init
        L[i].1 ∈ st_i.trie.nodes ∧ L[i].1 ++ [L[i].2] ∉ st_i.trie.nodes) →
      let run := L.foldl (fun (acc : PersistentEertreeState α × ℕ) op ↦
        let res := persistentEertreeStep acc.1 (.insertLeaf op.1 op.2)
        (res.state, acc.2 + res.trace.1 + res.trace.2)) (PersistentEertreeState.init, 0)
      PersistentEertreeRep run.1.trie run.1 ∧
      run.1 = L.foldl (fun st op ↦ (persistentEertreeStep st (.insertLeaf op.1 op.2)).state)
        PersistentEertreeState.init ∧
      run.1.numNewPals + 1 = run.1.trie.distinctPalindromes.card ∧
      run.1.totalDlinkAllocs ≤
        run.1.numNewPals *
          (12 * Nat.log 2
            (min (4 * Nat.log 2 (run.1.trie.height + 1) + 5) (Fintype.card α) + 1) + 3) ∧
      run.2 ≤ L.length *
        (10 * Nat.log 2 (min (4 * Nat.log 2 (run.1.trie.height + 1) + 5) (Fintype.card α) + 1) +
         10 * Nat.log 2 (Fintype.card α + 1)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      have hr0 := persistentEertreeRep_init (α := α)
      have hcard0 : (Trie.rootOnly (α := α)).distinctPalindromes.card = 1 := by
        rw [← hr0.pals_eq]; simp [PersistentEertreeState.init]
      exact ⟨hr0, rfl, by simp [PersistentEertreeState.init, hcard0],
        by simp [PersistentEertreeState.init], by simp⟩
    | append_singleton pre op ih =>
      intro hval
      have hval_pre : ∀ i (hi : i < pre.length),
          let st_i := (pre.take i).foldl
            (fun st op ↦ (persistentEertreeStep st (.insertLeaf op.1 op.2)).state)
            PersistentEertreeState.init
          pre[i].1 ∈ st_i.trie.nodes ∧ pre[i].1 ++ [pre[i].2] ∉ st_i.trie.nodes := by
        intro i hi
        have h := hval i (by simp; omega)
        have htake : (pre ++ [op]).take i = pre.take i :=
          List.take_append_of_le_length (le_of_lt hi)
        have hget : (pre ++ [op])[i]'(by simp; omega) = pre[i]'hi := List.getElem_append_left hi
        simpa [htake, hget] using h
      obtain ⟨hrep_pre, hst_pre, hnew_pre, halloc_pre, hcost_pre⟩ := ih hval_pre
      have hval_last := hval pre.length (by simp)
      have htake_last : (pre ++ [op]).take pre.length = pre := by simp
      have hget_last : (pre ++ [op])[pre.length]'(by simp) = op := by simp
      rw [htake_last, hget_last] at hval_last
      set runPre := pre.foldl (fun (acc : PersistentEertreeState α × ℕ) op ↦
        let res := persistentEertreeStep acc.1 (.insertLeaf op.1 op.2)
        (res.state, acc.2 + res.trace.1 + res.trace.2)) (PersistentEertreeState.init, 0)
      rw [← hst_pre] at hval_last
      have hstep := persistentEertreeStep_correct hrep_pre (.insertLeaf op.1 op.2) hval_last
      have hbound := cor5_bullet2_dlink_persistent_deletion (α := α)
        (o := .insertLeaf op.1 op.2) hrep_pre hval_last
        (a := (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).answer)
        (c' := (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state)
        (trace := (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).trace) rfl
      have hT'_eq : (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state.trie =
          runPre.1.trie.insertLeaf op.1 op.2 hval_last.1 := by
        simpa [dynamicEertreeStepFn_insertLeaf, dite_eq_left hval_last.1] using hstep.2.trie_eq
      set stNext := (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state
      have hh_mono : runPre.1.trie.height ≤ stNext.trie.height := by
        rw [hT'_eq]; exact Finset.sup_mono (by simp [Trie.insertLeaf_nodes])
      have hlog_h := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hh_mono 1)
      have hlog_M := Nat.log_mono_right (b := 2)
        (Nat.add_le_add_right (min_le_min
          (show 4 * Nat.log 2 (runPre.1.trie.height + 1) + 5 ≤
            4 * Nat.log 2 (stNext.trie.height + 1) + 5 by omega)
          (le_refl (Fintype.card α))) 1)
      have hallocs := persistentEertreeStep_insert_allocs hrep_pre (c := op.2) hval_last.1
      have halloc_step :
          stNext.numNewPals + 1 = stNext.trie.distinctPalindromes.card ∧
          stNext.totalDlinkAllocs ≤ stNext.numNewPals *
            (12 * Nat.log 2 (min (4 * Nat.log 2 (stNext.trie.height + 1) + 5)
              (Fintype.card α) + 1) + 3) := by
        rcases hallocs with ⟨hnp, hta, hcd⟩ | ⟨hnp, hcd, hta⟩
        · change stNext.numNewPals = _ at hnp
          change stNext.totalDlinkAllocs = _ at hta
          refine ⟨by rw [hT'_eq]; omega, ?_⟩
          rw [hnp]
          have hmul := Nat.mul_le_mul_left runPre.1.numNewPals
            (show 12 * Nat.log 2 (min (4 * Nat.log 2 (runPre.1.trie.height + 1) + 5)
                (Fintype.card α) + 1) + 3 ≤
              12 * Nat.log 2 (min (4 * Nat.log 2 (stNext.trie.height + 1) + 5)
                (Fintype.card α) + 1) + 3 by omega)
          omega
        · change stNext.numNewPals = _ at hnp
          change stNext.totalDlinkAllocs ≤ _ at hta
          refine ⟨by rw [hT'_eq]; omega, ?_⟩
          rw [hnp]
          have hmul := Nat.mul_le_mul_left (runPre.1.numNewPals + 1)
            (show 12 * Nat.log 2 (min (4 * Nat.log 2 (runPre.1.trie.height + 1) + 5)
                (Fintype.card α) + 1) + 3 ≤
              12 * Nat.log 2 (min (4 * Nat.log 2 (stNext.trie.height + 1) + 5)
                (Fintype.card α) + 1) + 3 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      refine ⟨hT'_eq.symm ▸
          (by simpa [dynamicEertreeStepFn_insertLeaf, dite_eq_left hval_last.1] using hstep.2),
        by rw [hst_pre], halloc_step.1, halloc_step.2, ?_⟩
      change runPre.2 + (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).trace.1 +
          (persistentEertreeStep runPre.1 (.insertLeaf op.1 op.2)).trace.2 ≤
        (pre.length + 1) *
          (10 * Nat.log 2 (min (4 * Nat.log 2 (stNext.trie.height + 1) + 5)
            (Fintype.card α) + 1) + 10 * Nat.log 2 (Fintype.card α + 1))
      dsimp only at hbound
      have hmul := Nat.mul_le_mul_left pre.length
        (show 10 * Nat.log 2
            (min (4 * Nat.log 2 (runPre.1.trie.height + 1) + 5) (Fintype.card α) + 1) +
            10 * Nat.log 2 (Fintype.card α + 1) ≤
          10 * Nat.log 2 (min (4 * Nat.log 2 (stNext.trie.height + 1) + 5)
            (Fintype.card α) + 1) + 10 * Nat.log 2 (Fintype.card α + 1) by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨hrep, _, hnew, halloc, hcost⟩ := haux ops hvalid
  refine ⟨hrep, hrep.pals_eq, hnew, ?_, hcost⟩
  exact halloc.trans (Nat.mul_le_mul_right _ (by omega))

/-- **Exact Corollary 3 (`cor:eertree_online_dlink_persistent`, `main.tex:982-986`)**:
all distinct palindromes are maintained online via direct links with persistent AVL trees in
`O(N (log min(log h, σ) + log σ))` time and `O(N + D log min(log h, σ))` space. -/
theorem cor_eertree_online_dlink_persistent [Fintype α] (ops : List (List α × α))
    (hvalid : ∀ i (hi : i < ops.length),
      let st_i := (ops.take i).foldl
        (fun st op ↦ (persistentEertreeStep st (.insertLeaf op.1 op.2)).state)
        PersistentEertreeState.init
      ops[i].1 ∈ st_i.trie.nodes ∧ ops[i].1 ++ [ops[i].2] ∉ st_i.trie.nodes) :
    let run := ops.foldl (fun (acc : PersistentEertreeState α × ℕ) op ↦
      let res := persistentEertreeStep acc.1 (.insertLeaf op.1 op.2)
      (res.state, acc.2 + res.trace.1 + res.trace.2)) (PersistentEertreeState.init, 0)
    run.1.pals = run.1.trie.distinctPalindromes ∧
    run.1.totalDlinkAllocs ≤
      run.1.trie.distinctPalindromes.card *
        (12 * Nat.log 2
          (min (4 * Nat.log 2 (run.1.trie.height + 1) + 5) (Fintype.card α) + 1) + 3) ∧
    run.2 ≤ ops.length *
      (10 * Nat.log 2 (min (4 * Nat.log 2 (run.1.trie.height + 1) + 5) (Fintype.card α) + 1) +
       10 * Nat.log 2 (Fintype.card α + 1)) := by
  have h := thm_eertree_online_dlink_persistent ops hvalid
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end PersistentDlinkOnline

end Papers.arxiv_2601_16485
