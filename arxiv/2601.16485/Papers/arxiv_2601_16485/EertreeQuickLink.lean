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

public import Papers.arxiv_2601_16485.EertreeSpecs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Online EERTREE via Quick Links (Theorem 2, Corollary 2, Corollary 5 Bullet 1)

This module formalizes the **Quick-Link Online EERTREE Algorithm** (`ssse:quicklink`,
`ssse:leaf_deletion`, `main.tex:828-876, 1126-1129`) over any finite ordered alphabet:

- **Concrete state & implementation** (`QlinkEertreeState`, `qlinkTraverse`, `qlinkEertreeStep`,
  `QlinkEertreeRep`, `qlinkEertreeImpl`): traverses only stored `slink`/`qlink`/`slinkPrec`/
  `qlinkPrec` tables and maintains outgoing transition edges in per-node `AVLTree`s.
- **Linear Space Bound** (`QlinkEertreeRep.space_bounds`): `≤ N + 2` EERTREE nodes and `≤ N`
  total transition-edge AVL entries across all nodes.
- **Repaired Corollary 5 Bullet 1** (`cor5_bullet1_qlink_deletion_repaired`): each dynamic leaf
  insertion or deletion executes `≤ 4 * Nat.log 2 (T.height + 1) + 8` quick-link hops and
  `≤ 10 * Nat.log 2 (Fintype.card α + 1)` AVL edge node visits.
- **Repaired Theorem 2 & Corollary 2** (`thm_eertree_online_qlink_repaired`,
  `cor_eertree_online_qlink_repaired`): online EERTREE construction and distinct-palindrome
  enumeration in `O(N (log h + log σ))` time and `O(N)` space (repairing the refuted
  `O(min(log h, σ))` quick-link traversal claim).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

section QuickLinkOnline

variable {α : Type} [LinearOrder α]

/-- Concrete state of the **Quick-Link Online EERTREE Algorithm** (`ssse:quicklink`,
`ssse:leaf_deletion`, Theorem 2, Corollary 2, Corollary 5(1)). -/
structure QlinkEertreeState (α : Type) where
  /-- Current trie. -/
  trie : Trie α
  /-- Active distinct palindromes (`T.distinctPalindromes`). -/
  pals : Finset (List α)
  /-- Longest palindromic suffix node for each trie node `v`. -/
  lpsNode : List α → List α
  /-- Suffix link table `slink(x)`. -/
  slink : EertreeNode α → EertreeNode α
  /-- Quick link table `qlink(x)`. -/
  qlink : EertreeNode α → EertreeNode α
  /-- Character preceding `slink(x)` inside `x`. -/
  slinkPrec : EertreeNode α → Option α
  /-- Character preceding `qlink(x)` inside `x`. -/
  qlinkPrec : EertreeNode α → Option α
  /-- Number of trie nodes `u ∈ T.nodes` with `lps u = p`. -/
  inCount : List α → ℕ
  /-- Number of outgoing EERTREE transition edges from `x`. -/
  childCount : EertreeNode α → ℕ
  /-- Per-node AVL transition-edge dictionary (`x --c--> some (EertreeNode.wrap c x)`). -/
  edges : EertreeNode α → AVLTree (MapEntry α (PalStr α))

/-- Initial state for the root-only trie (`N = 0`, `D = 1`). -/
@[expose, simps] def QlinkEertreeState.init : QlinkEertreeState α where
  trie := Trie.rootOnly
  pals := {[]}
  lpsNode := fun _ ↦ []
  slink := fun _ ↦ none
  qlink := fun _ ↦ none
  slinkPrec := fun _ ↦ none
  qlinkPrec := fun _ ↦ none
  inCount := fun p ↦ if p = [] then 1 else 0
  childCount := fun _ ↦ 0
  edges := fun _ ↦ .nil

/-- Concrete quick-link traversal using only the stored `slink`, `qlink`, `slinkPrec`, `qlinkPrec`
tables (`main.tex:838-848`), returning `(parentNode, numHops)`. -/
@[expose] def qlinkTraverse (st : QlinkEertreeState α) :
    ℕ → EertreeNode α → α → EertreeNode α × ℕ
  | 0, _, _ => (none, 0)
  | _ + 1, none, _ => (none, 0)
  | _ + 1, some [], _ => (none, 0)
  | fuel + 1, some (a :: rest), c =>
    let x : EertreeNode α := some (a :: rest)
    if st.slinkPrec x = some c then (st.slink x, 1)
    else if st.qlinkPrec x = some c then (st.qlink x, 1)
    else
      let (res, steps) := qlinkTraverse st fuel (st.qlink x) c
      (res, steps + 1)

/-- Concrete online step function for the Quick-Link EERTREE algorithm, returning a `StepResult`
whose trace `(linkHops, edgeVisits)` records exact quick-link hops and AVL edge visits. -/
@[expose] def qlinkEertreeStep (st : QlinkEertreeState α) :
    (o : DynamicEertreeOp α) → StepResult (QlinkEertreeState α) (ℕ × ℕ) (o.Result α)
  | .insertLeaf u c =>
    if hu : u ∈ st.trie.nodes then
      let T' := st.trie.insertLeaf u c hu
      let pu := st.lpsNode u
      let (par, hops1) :=
        if precChar u u.length pu.length = some c then (some pu, 0)
        else qlinkTraverse st (pu.length + 1) (some pu) c
      let edgeLook1 := avlLookup (st.edges par) c
      let vis1 := avlLookupVisits (st.edges par) c
      match edgeLook1 with
      | some ⟨p⟩ =>
        let st' : QlinkEertreeState α :=
          { st with
            trie := T'
            lpsNode := Function.update st.lpsNode (u ++ [c]) p
            inCount := Function.update st.inCount p (st.inCount p + 1) }
        ⟨st', (), (hops1, vis1)⟩
      | none =>
        let p := EertreeNode.wrap c par
        let (sl, hops2, vis2) :=
          match par with
          | none => (some ([] : List α), 0, 0)
          | some q =>
            let (par2, h2) := qlinkTraverse st (q.length + 1) (some q) c
            let v2 := avlLookupVisits (st.edges par2) c
            let slNode := match avlLookup (st.edges par2) c with
              | some ⟨s⟩ => some s
              | none => some ([] : List α)
            (slNode, h2, v2)
        let spc : Option α :=
          match sl with
          | some s => precChar (u ++ [c]) (u ++ [c]).length s.length
          | none => none
        let ql := if st.slinkPrec sl = spc then st.qlink sl else st.slink sl
        let qpc := if st.slinkPrec sl = spc then st.qlinkPrec sl else st.slinkPrec sl
        let visPut := avlPutVisits (st.edges par) c ⟨p⟩
        let st' : QlinkEertreeState α :=
          { trie := T'
            pals := insert p st.pals
            lpsNode := Function.update st.lpsNode (u ++ [c]) p
            slink := Function.update st.slink (some p) sl
            qlink := Function.update st.qlink (some p) ql
            slinkPrec := Function.update st.slinkPrec (some p) spc
            qlinkPrec := Function.update st.qlinkPrec (some p) qpc
            inCount := Function.update st.inCount p 1
            childCount := Function.update st.childCount par (st.childCount par + 1)
            edges := Function.update st.edges par (avlPut (st.edges par) c ⟨p⟩) }
        ⟨st', (), (hops1 + hops2, vis1 + vis2 + visPut)⟩
    else ⟨st, (), (0, 0)⟩
  | .deleteLeaf v =>
    if hv : st.trie.IsLeaf v then
      let T' := st.trie.deleteLeaf v hv
      let p := st.lpsNode v
      let cnt := st.inCount p
      if cnt = 1 ∧ st.childCount (some p) = 0 then
        let (par, oc) := eertreeParent p
        let (edges', ch', visRem) :=
          match oc with
          | some c =>
            (Function.update st.edges par (avlRemove (st.edges par) c),
             Function.update st.childCount par (st.childCount par - 1),
             avlRemoveVisits (st.edges par) c)
          | none => (st.edges, st.childCount, 0)
        let st' : QlinkEertreeState α :=
          { st with
            trie := T'
            pals := st.pals.erase p
            inCount := Function.update st.inCount p 0
            childCount := ch'
            edges := edges' }
        ⟨st', (), (0, visRem)⟩
      else
        let st' : QlinkEertreeState α :=
          { st with
            trie := T'
            inCount := Function.update st.inCount p (cnt - 1) }
        ⟨st', (), (0, 0)⟩
    else ⟨st, (), (0, 0)⟩
  | .queryEertree => ⟨st, insert none (st.pals.image some), (0, 0)⟩
  | .queryDistinctPals => ⟨st, st.pals, (0, 0)⟩
  | .queryLps v => ⟨st, st.lpsNode v, (0, 0)⟩

/-- Representation invariant for the Quick-Link EERTREE algorithm (`QlinkEertreeState`). -/
structure QlinkEertreeRep (T : Trie α) (st : QlinkEertreeState α) : Prop where
  /-- Exact trie equality. -/
  trie_eq : st.trie = T
  /-- Exact distinct palindrome set. -/
  pals_eq : st.pals = T.distinctPalindromes
  /-- Exact `lps` stored at every trie node. -/
  lps_eq : ∀ v ∈ T.nodes, st.lpsNode v = lps v
  /-- Exact `slink` stored at every EERTREE node. -/
  slink_eq : ∀ x ∈ T.eertreeNodes, st.slink x = eertreeSlink x
  /-- Exact `qlink` stored at every EERTREE node. -/
  qlink_eq : ∀ x ∈ T.eertreeNodes, st.qlink x = eertreeQlink x
  /-- Exact `slinkPrec` stored at every EERTREE node. -/
  slinkPrec_eq : ∀ x ∈ T.eertreeNodes, st.slinkPrec x = slinkPrecChar x
  /-- Exact `qlinkPrec` stored at every EERTREE node. -/
  qlinkPrec_eq : ∀ x ∈ T.eertreeNodes, st.qlinkPrec x = qlinkPrecChar x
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

/-- Initial state satisfies `QlinkEertreeRep Trie.rootOnly`. -/
theorem qlinkEertreeRep_init : QlinkEertreeRep (Trie.rootOnly (α := α)) QlinkEertreeState.init := by
  have hdp : (Trie.rootOnly (α := α)).distinctPalindromes = {[]} := by
    ext p
    rw [Trie.mem_distinctPalindromes_iff_suffix, Finset.mem_singleton]
    constructor
    · rintro ⟨_, v, hv, hsuf⟩
      have hv0 : v = [] := Finset.mem_singleton.mp hv
      subst hv0
      exact List.suffix_nil.mp hsuf
    · rintro rfl
      exact ⟨List.Palindrome.nil, [], Finset.mem_singleton_self [], List.nil_suffix⟩
  have hnodes : (Trie.rootOnly (α := α)).eertreeNodes = {none, some []} := by
    simp [Trie.eertreeNodes_eq_insert_image, hdp]
  have hedge_none :
      ∀ x : EertreeNode α, eertreeEdgeMap (Trie.rootOnly (α := α)) x = fun _ ↦ none := by
    intro x; funext c
    rw [eertreeEdgeMap_eq_ite]
    simp only [hdp, Finset.mem_singleton]
    have hne : EertreeNode.wrap c x ≠ [] := by cases x <;> simp
    simp [hne]
  refine ⟨rfl, hdp.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro v hv
    have hv0 : v = [] := Finset.mem_singleton.mp hv
    subst hv0; simp
  · intro x hx
    rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  · intro x hx
    rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · intro x hx
    rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  · intro x hx
    rw [hnodes, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · intro p hp
    rw [hdp, Finset.mem_singleton] at hp
    subst hp
    simp only [QlinkEertreeState.init_inCount, Trie.rootOnly_nodes, ↓reduceIte]
    rw [Finset.filter_singleton, ite_eq_left lps_nil, Finset.card_singleton]
  · intro x _
    rw [hedge_none x]
    exact avlMapRep_empty
  · intro x _
    simp [AVLTree.elements, SearchTree.elements]

/-- **Linear Space Bound (`O(N)`) for the Quick-Link EERTREE**:
total EERTREE nodes `≤ N + 2` and total transition-edge AVL entries across all EERTREE nodes
`≤ N`. -/
theorem QlinkEertreeRep.space_bounds {T : Trie α} {st : QlinkEertreeState α}
    (hr : QlinkEertreeRep T st) :
    T.eertreeNodes.card ≤ T.numEdges + 2 ∧
      (T.eertreeNodes.sum fun x ↦ (AVLTree.elements (st.edges x)).card) ≤ T.numEdges := by
  refine ⟨T.card_eertreeNodes_le, ?_⟩
  let E : Finset ((_ : EertreeNode α) × MapEntry α (PalStr α)) :=
    T.eertreeNodes.sigma fun x ↦ AVLTree.elements (st.edges x)
  have hsum : (T.eertreeNodes.sum fun x ↦ (AVLTree.elements (st.edges x)).card) = E.card :=
    (Finset.card_sigma _ _).symm
  rw [hsum]
  have hle : E.card ≤ (T.distinctPalindromes.erase []).card := by
    apply Finset.card_le_card_of_injOn (fun p ↦ EertreeNode.wrap p.2.key p.1)
    · rintro ⟨x, e⟩ hmem
      obtain ⟨hx, he⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨v, _, hfv⟩ := (hr.edges_rep x hx).2.1 e he
      rw [eertreeEdgeMap_eq_ite] at hfv
      split_ifs at hfv with hwrap
      · refine Finset.mem_erase.mpr ⟨?_, hwrap⟩
        cases x <;> simp
    · rintro ⟨x₁, e₁⟩ h₁ ⟨x₂, e₂⟩ h₂ hwrap
      obtain ⟨hx₁, he₁⟩ := Finset.mem_sigma.mp h₁
      obtain ⟨hx₂, he₂⟩ := Finset.mem_sigma.mp h₂
      obtain ⟨hx_eq, hk_eq⟩ := eertreeNode_wrap_injective hwrap
      subst hx_eq
      obtain ⟨v₁, hv₁, hfv₁⟩ := (hr.edges_rep x₁ hx₁).2.1 e₁ he₁
      obtain ⟨v₂, hv₂, hfv₂⟩ := (hr.edges_rep x₁ hx₂).2.1 e₂ he₂
      rw [hk_eq] at hfv₁
      have hv_eq : v₁ = v₂ := Option.some.inj (hfv₁.symm.trans hfv₂)
      have he_eq : e₁ = e₂ := MapEntry.ext hk_eq (by rw [hv₁, hv₂, hv_eq])
      subst he_eq
      rfl
  have hdp := T.card_distinctPalindromes_le
  have hnil := T.nil_mem_distinctPalindromes
  have herase : (T.distinctPalindromes.erase []).card + 1 = T.distinctPalindromes.card := by
    rw [Finset.card_erase_add_one hnil]
  omega

/-- Under `QlinkEertreeRep`, `eertreeQlink` stays inside `T.eertreeNodes`. -/
private theorem eertreeQlink_mem_eertreeNodes {T : Trie α} :
    ∀ n (p : List α), p.length = n → some p ∈ T.eertreeNodes →
      eertreeQlink (some p) ∈ T.eertreeNodes := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hp
    cases p with
    | nil =>
      rw [eertreeQlink_some_nil]
      exact T.none_mem_eertreeNodes
    | cons a rest =>
      rw [eertreeQlink_recurrence]
      have hs : eertreeSlink (some (a :: rest)) ∈ T.eertreeNodes :=
        eertreeSlink_mem_eertreeNodes hp
      split_ifs
      · have hlt : (lps rest).length < n := by
          have := (lps_isSuffix rest).length_le
          simp only [List.length_cons] at hlen
          omega
        exact ih (lps rest).length hlt (lps rest) rfl hs
      · exact eertreeSlink_mem_eertreeNodes hs

/-- Under `QlinkEertreeRep T st`, `qlinkTraverse st fuel (some p) c` with `p.length < fuel`
matches `qlinkFindParent (some p) c` identically. -/
private theorem qlinkTraverse_eq {T : Trie α} {st : QlinkEertreeState α}
    (hr : QlinkEertreeRep T st) :
    ∀ n (p : List α), p.length = n → some p ∈ T.eertreeNodes → ∀ fuel c, p.length < fuel →
      qlinkTraverse st fuel (some p) c = qlinkFindParent (some p) c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hp fuel c hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      cases p with
      | nil => simp only [qlinkTraverse, qlinkFindParent_some_nil]
      | cons a rest =>
        rw [qlinkTraverse, qlinkFindParent_some_cons]
        dsimp only
        rw [hr.slinkPrec_eq _ hp, hr.qlinkPrec_eq _ hp, hr.slink_eq _ hp, hr.qlink_eq _ hp]
        split_ifs
        · rfl
        · rfl
        · have hql_mem : eertreeQlink (some (a :: rest)) ∈ T.eertreeNodes :=
            eertreeQlink_mem_eertreeNodes _ (a :: rest) rfl hp
          have hql_lt := eertreeQlink_length_lt (a :: rest).length (a :: rest) rfl
            (List.cons_ne_nil a rest)
          cases hql : eertreeQlink (some (a :: rest)) with
          | none =>
            rw [qlinkFindParent_none]
            cases f <;> rfl
          | some q =>
            rw [hql] at hql_mem hql_lt
            dsimp only at hql_lt
            have hrec := ih q.length (by omega) q rfl hql_mem f c (by omega)
            rw [hrec]

/-- Exact preservation of `QlinkEertreeRep` under `qlinkEertreeStep` on every valid operation. -/
theorem qlinkEertreeStep_correct {T : Trie α} {st : QlinkEertreeState α}
    (hr : QlinkEertreeRep T st) (o : DynamicEertreeOp α) (hv : dynamicEertreeValid T o) :
    (qlinkEertreeStep st o).answer = (dynamicEertreeStepFn T o).2 ∧
    QlinkEertreeRep (dynamicEertreeStepFn T o).1 (qlinkEertreeStep st o).state := by
  cases o with
  | queryEertree =>
    exact ⟨by simp [qlinkEertreeStep, Trie.eertreeNodes_eq_insert_image, hr.pals_eq], hr⟩
  | queryDistinctPals =>
    exact ⟨by simp [qlinkEertreeStep, hr.pals_eq], hr⟩
  | queryLps v =>
    exact ⟨by simp [qlinkEertreeStep, hr.lps_eq v hv], hr⟩
  | insertLeaf u c =>
    rcases hv with ⟨hu, hfresh⟩
    have hu_st : u ∈ st.trie.nodes := hr.trie_eq ▸ hu
    have hpu_eq : st.lpsNode u = lps u := hr.lps_eq u hu
    have hpu_mem : some (lps u) ∈ T.eertreeNodes :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps u, u, hu, lps_isSuffix u⟩))
    have htrav1 : qlinkTraverse st ((lps u).length + 1) (some (lps u)) c =
        qlinkFindParent (some (lps u)) c :=
      qlinkTraverse_eq hr (lps u).length (lps u) rfl hpu_mem _ c (Nat.lt_succ_self _)
    let par : EertreeNode α :=
      if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c
    have hpar_eq :
        (if precChar u u.length (st.lpsNode u).length = some c then (some (st.lpsNode u), 0)
         else qlinkTraverse st ((st.lpsNode u).length + 1) (some (st.lpsNode u)) c).1 = par := by
      rw [hpu_eq, htrav1]
      dsimp only [par]
      split_ifs
      · rfl
      · exact qlinkFindParent_fst (x := some (lps u)) (palindrome_lps u) c
    have hpar_wrap : EertreeNode.wrap c par = lps (u ++ [c]) := by
      rw [lps_append_eq_wrap u c]
      dsimp only [par]
      split_ifs <;> rfl
    have hpar_mem : par ∈ T.eertreeNodes := by
      dsimp only [par]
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
    have hlookup1 : avlLookup (st.edges par) c = eertreeEdgeMap T par c :=
      (hr.edges_rep par hpar_mem).lookup_eq c
    refine ⟨by simp [qlinkEertreeStep], ?_⟩
    simp only [qlinkEertreeStep, dite_eq_left hu_st, dynamicEertreeStepFn_insertLeaf,
      dite_eq_left hu]
    rw [hpar_eq, hlookup1]
    by_cases hold : lps (u ++ [c]) ∈ T.distinctPalindromes
    · have hem : eertreeEdgeMap T par c = some ⟨lps (u ++ [c])⟩ := by
        rw [eertreeEdgeMap_eq_ite, hpar_wrap, ite_eq_left hold]
      rw [hem]
      dsimp only
      obtain ⟨hdp_eq, hnodes_eq, hedge_eq⟩ := insertLeaf_old_pal hu hold
      refine ⟨by ext w; simp [Trie.insertLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_eq],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv'
        simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hv'
        rcases hv' with rfl | hvT
        · simp
        · have hne : v ≠ u ++ [c] := fun h ↦ hfresh (h ▸ hvT)
          simp [Function.update_of_ne hne, hr.lps_eq v hvT]
      · intro x hx; rw [hnodes_eq] at hx; exact hr.slink_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.qlink_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.slinkPrec_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.qlinkPrec_eq x hx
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
          let (par2, h2) := qlinkTraverse st (q.length + 1) (some q) c
          let v2 := avlLookupVisits (st.edges par2) c
          let slNode := match avlLookup (st.edges par2) c with
            | some ⟨s⟩ => some s
            | none => some ([] : List α)
          (slNode, h2, v2)
      have hsl_eq : slTriple.1 = eertreeSlink (some p) := by
        cases hpar_c : par with
        | none =>
          simp only [slTriple, hpar_c, p, EertreeNode.wrap_none, eertreeSlink_some_cons, lps_nil]
        | some q =>
          simp only [slTriple, hpar_c]
          have hq_mem : some q ∈ T.eertreeNodes := hpar_c ▸ hpar_mem
          have hq_valid : q.Palindrome ∧ q <:+ u ∧ precChar u u.length q.length = some c := by
            have hwrap_q : EertreeNode.wrap c (some q) = lps (u ++ [c]) := hpar_c ▸ hpar_wrap
            have hsuf_w : EertreeNode.wrap c (some q) <:+ u ++ [c] :=
              hwrap_q ▸ lps_isSuffix (u ++ [c])
            have hw := (wrap_suffix_append_iff (x := some q)).mp hsuf_w
            have hqpal : q.Palindrome :=
              (Trie.mem_distinctPalindromes_iff_suffix.mp
                (Trie.some_mem_eertreeNodes_iff.mp hq_mem)).1
            exact ⟨hqpal, hw.1, hw.2⟩
          have htrav2 : qlinkTraverse st (q.length + 1) (some q) c =
              qlinkFindParent (some q) c :=
            qlinkTraverse_eq hr q.length q rfl hq_mem _ c (Nat.lt_succ_self _)
          rw [htrav2, qlinkFindParent_fst (x := some q) hq_valid.1 c]
          have hpar2_mem : eertreeDlink (some q) c ∈ T.eertreeNodes := by
            have hd := eertreeDlink_spec q.length q rfl hq_valid.1 c
            cases hdl : eertreeDlink (some q) c with
            | none => exact Finset.mem_insert_self _ _
            | some r =>
              rw [hdl] at hd
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
                (Trie.mem_distinctPalindromes_iff_suffix.mpr
                  ⟨hd.1, u, hu, hd.2.1.trans hq_valid.2.1⟩))
          rw [(hr.edges_rep _ hpar2_mem).lookup_eq c]
          obtain ⟨hs_mem, hs_eq⟩ := eertreeSlink_wrap_mem hu hq_valid.1 hq_valid.2.1 hq_valid.2.2
          have hwrap_in : EertreeNode.wrap c (eertreeDlink (some q) c) ∈ T.distinctPalindromes := by
            have h1 : lps (EertreeNode.wrap c (some q)).tail =
                EertreeNode.wrap c (eertreeDlink (some q) c) := by
              have h2 := hs_eq
              simp only [EertreeNode.wrap_some, eertreeSlink_some_cons, Option.some.injEq] at h2
              exact h2
            rwa [← h1]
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
      have hspc_eq : (match slTriple.1 with
          | some s => precChar (u ++ [c]) (u ++ [c]).length s.length | none => none) =
          slinkPrecChar (some p) := by
        rw [hsl_eq]
        obtain ⟨s, hs_eq, _, _, hslt, _⟩ := eertreeSlink_spec hp_ne
        rw [hs_eq]
        dsimp only
        rw [precChar_of_suffix (hp_eq ▸ lps_isSuffix (u ++ [c])) hslt]
        cases hp_c : p with
        | nil => exact absurd hp_c hp_ne
        | cons a rest =>
          rw [hp_c] at hs_eq
          simp only [eertreeSlink_some_cons, Option.some.injEq] at hs_eq
          rw [← hs_eq]; rfl
      have hql_eq : (if st.slinkPrec slTriple.1 =
          (match slTriple.1 with
            | some s => precChar (u ++ [c]) (u ++ [c]).length s.length | none => none)
          then st.qlink slTriple.1 else st.slink slTriple.1) = eertreeQlink (some p) := by
        rw [hspc_eq, hsl_eq, hr.slinkPrec_eq _ hsl_mem, hr.qlink_eq _ hsl_mem,
          hr.slink_eq _ hsl_mem, eertreeQlink_recurrence (some p)]
      have hqpc_eq : (if st.slinkPrec slTriple.1 =
          (match slTriple.1 with
            | some s => precChar (u ++ [c]) (u ++ [c]).length s.length | none => none)
          then st.qlinkPrec slTriple.1 else st.slinkPrec slTriple.1) = qlinkPrecChar (some p) := by
        rw [hspc_eq, hsl_eq, hr.slinkPrec_eq _ hsl_mem, hr.qlinkPrec_eq _ hsl_mem,
          qlinkPrecChar_recurrence (some p)]
      have hp_not_mem : some p ∉ T.eertreeNodes := by
        rw [Trie.some_mem_eertreeNodes_iff]
        exact hp_eq ▸ hold
      refine ⟨by ext w; simp [Trie.insertLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_new],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · intro x hx
        rw [hnodes_new, Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp only [Function.update_self]; exact hql_eq
        · have hne : x ≠ some p := fun h ↦ hp_not_mem (h ▸ hxT)
          simp [Function.update_of_ne hne, hr.qlink_eq x hxT]
      · intro x hx
        rw [hnodes_new, Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp only [Function.update_self]; exact hspc_eq
        · have hne : x ≠ some p := fun h ↦ hp_not_mem (h ▸ hxT)
          simp [Function.update_of_ne hne, hr.slinkPrec_eq x hxT]
      · intro x hx
        rw [hnodes_new, Finset.mem_insert] at hx
        rcases hx with rfl | hxT
        · simp only [Function.update_self]; exact hqpc_eq
        · have hne : x ≠ some p := fun h ↦ hp_not_mem (h ▸ hxT)
          simp [Function.update_of_ne hne, hr.qlinkPrec_eq x hxT]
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
    refine ⟨by simp [qlinkEertreeStep], ?_⟩
    simp only [qlinkEertreeStep, dite_eq_left hv_st, dynamicEertreeStepFn_deleteLeaf,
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
        ext q
        rw [Finset.mem_erase]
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
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; exact hr.lps_eq w (Finset.mem_of_mem_erase hw)
      · intro x hx; rw [hnodes_del] at hx; exact hr.slink_eq x (Finset.mem_of_mem_erase hx)
      · intro x hx; rw [hnodes_del] at hx; exact hr.qlink_eq x (Finset.mem_of_mem_erase hx)
      · intro x hx; rw [hnodes_del] at hx; exact hr.slinkPrec_eq x (Finset.mem_of_mem_erase hx)
      · intro x hx; rw [hnodes_del] at hx; exact hr.qlinkPrec_eq x (Finset.mem_of_mem_erase hx)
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
          rw [hnodes_del] at hx
          exact hr.edges_rep x (Finset.mem_of_mem_erase hx)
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
          rw [hnodes_del] at hx
          exact hr.childCount_eq x (Finset.mem_of_mem_erase hx)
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
    · have hcond : ¬ (st.inCount (st.lpsNode v) = 1 ∧ st.childCount (some (st.lpsNode v)) = 0) :=
        fun h ↦ hdel (hcond_iff.mp h)
      rw [ite_eq_right hcond, hp_eq]
      have hdp_eq : (T.deleteLeaf v hv).distinctPalindromes = T.distinctPalindromes := by
        ext q
        by_cases hq : q = lps v
        · subst hq
          have hstay : lps v ∈ (T.deleteLeaf v hv).distinctPalindromes := by
            by_contra hnot
            exact hdel (hiff.1.mp hnot)
          simp [hstay, hp_mem]
        · exact hiff.2 q hq
      have hnodes_eq : (T.deleteLeaf v hv).eertreeNodes = T.eertreeNodes := by
        simp [Trie.eertreeNodes_eq_insert_image, hdp_eq]
      have hedge_eq : ∀ x, eertreeEdgeMap (T.deleteLeaf v hv) x = eertreeEdgeMap T x := by
        intro x; funext b; simp [eertreeEdgeMap_eq_ite, hdp_eq]
      refine ⟨by ext w; simp [Trie.deleteLeaf_nodes, hr.trie_eq], by rw [hr.pals_eq, hdp_eq],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; exact hr.lps_eq w (Finset.mem_of_mem_erase hw)
      · intro x hx; rw [hnodes_eq] at hx; exact hr.slink_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.qlink_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.slinkPrec_eq x hx
      · intro x hx; rw [hnodes_eq] at hx; exact hr.qlinkPrec_eq x hx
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

/-- Concrete `StateTransitionImpl` for the Quick-Link online EERTREE algorithm (supporting both
leaf insertions and leaf deletions). -/
@[expose] def qlinkEertreeImpl :
    StateTransitionImpl (dynamicEertreeSpec α)
      (Execution.ofStep (S := dynamicEertreeSpec α) (qlinkEertreeStep (α := α))) :=
  StateTransitionImpl.ofStep (D := dynamicEertreeSpec α) QlinkEertreeRep
    (qlinkEertreeStep (α := α)) fun o hr hv ↦ qlinkEertreeStep_correct hr o hv

/-- **Repaired Corollary 5 Bullet 1 (`cor:dpal_deletion`, `main.tex:1129`) & Repaired Theorem 2 /
Corollary 2 per-operation bound**:
every dynamic update on `qlinkEertreeImpl` executes `≤ 4 * Nat.log 2 (T.height + 1) + 8` quick-link
hops and `≤ 10 * Nat.log 2 (Fintype.card α + 1)` AVL transition-edge node visits (with `O(N)` space
by `QlinkEertreeRep.space_bounds`). -/
theorem cor5_bullet1_qlink_deletion_repaired [Fintype α] :
    Bound (qlinkEertreeImpl (α := α)) (fun tr ↦ tr.1 + tr.2)
      (fun T _ ↦ 4 * Nat.log 2 (T.height + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1)) := by
  intro T st o a st' tr hr hv he
  have htr : tr = (qlinkEertreeStep st o).trace := (congrArg StepResult.trace he).symm
  rw [htr]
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
  cases o with
  | queryEertree => simp [qlinkEertreeStep]
  | queryDistinctPals => simp [qlinkEertreeStep]
  | queryLps v => simp [qlinkEertreeStep]
  | insertLeaf u c =>
    rcases hv with ⟨hu, _⟩
    have hu_st : u ∈ st.trie.nodes := hr.trie_eq ▸ hu
    have hpu_eq : st.lpsNode u = lps u := hr.lps_eq u hu
    have hpu_mem : some (lps u) ∈ T.eertreeNodes :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps u, u, hu, lps_isSuffix u⟩))
    have hpu_le_h : (lps u).length ≤ T.height :=
      (lps_isSuffix u).length_le.trans (T.length_le_height hu)
    have htrav1 : qlinkTraverse st ((lps u).length + 1) (some (lps u)) c =
        qlinkFindParent (some (lps u)) c :=
      qlinkTraverse_eq hr (lps u).length (lps u) rfl hpu_mem _ c (Nat.lt_succ_self _)
    have hhops1 :
        (if precChar u u.length (st.lpsNode u).length = some c then (some (st.lpsNode u), 0)
         else qlinkTraverse st ((st.lpsNode u).length + 1) (some (st.lpsNode u)) c).2 ≤
        2 * Nat.log 2 (T.height + 1) + 4 := by
      rw [hpu_eq, htrav1]
      split_ifs
      · omega
      · have h1 := qlinkFindParent_steps_le_log (palindrome_lps u) c
        have h2 := Nat.log_mono_right (b := 2) (show (lps u).length ≤ T.height + 1 by omega)
        omega
    let par : EertreeNode α :=
      if precChar u u.length (lps u).length = some c then some (lps u)
      else eertreeDlink (some (lps u)) c
    have hpar_eq :
        (if precChar u u.length (st.lpsNode u).length = some c then (some (st.lpsNode u), 0)
         else qlinkTraverse st ((st.lpsNode u).length + 1) (some (st.lpsNode u)) c).1 = par := by
      rw [hpu_eq, htrav1]
      dsimp only [par]
      split_ifs
      · rfl
      · exact qlinkFindParent_fst (x := some (lps u)) (palindrome_lps u) c
    have hpar_mem : par ∈ T.eertreeNodes := by
      dsimp only [par]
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
    have hvis1 : avlLookupVisits (st.edges par) c ≤ 2 * Nat.log 2 (Fintype.card α + 1) := by
      have h1 := (hr.edges_rep par hpar_mem).lookupVisits_le c
      have h2 := hlog_sig par hpar_mem
      omega
    simp only [qlinkEertreeStep, dite_eq_left hu_st]
    rw [hpar_eq]
    cases avlLookup (st.edges par) c with
    | some _ =>
      dsimp only
      omega
    | none =>
      dsimp only
      have hvisPut : avlPutVisits (st.edges par) c ⟨EertreeNode.wrap c par⟩ ≤
          6 * Nat.log 2 (Fintype.card α + 1) := by
        have h1 := (hr.edges_rep par hpar_mem).putVisits_le c ⟨EertreeNode.wrap c par⟩
        have h2 := hlog_sig par hpar_mem
        omega
      cases hpc : par with
      | none =>
        rw [hpc] at hvis1 hvisPut
        dsimp only
        omega
      | some q =>
        rw [hpc] at hvis1 hvisPut
        dsimp only
        have hq_mem : some q ∈ T.eertreeNodes := hpc ▸ hpar_mem
        have hq_info : q.Palindrome ∧ q.length ≤ T.height := by
          obtain ⟨hqpal, w, hw, hsuf⟩ :=
            Trie.mem_distinctPalindromes_iff_suffix.mp (Trie.some_mem_eertreeNodes_iff.mp hq_mem)
          exact ⟨hqpal, hsuf.length_le.trans (T.length_le_height hw)⟩
        have htrav2 : qlinkTraverse st (q.length + 1) (some q) c =
            qlinkFindParent (some q) c :=
          qlinkTraverse_eq hr q.length q rfl hq_mem _ c (Nat.lt_succ_self _)
        rw [htrav2]
        have hhops2 : (qlinkFindParent (some q) c).2 ≤ 2 * Nat.log 2 (T.height + 1) + 4 := by
          have h1 := qlinkFindParent_steps_le_log hq_info.1 c
          have h2 := Nat.log_mono_right (b := 2) (show q.length ≤ T.height + 1 by omega)
          omega
        have hpar2_mem : (qlinkFindParent (some q) c).1 ∈ T.eertreeNodes := by
          rw [qlinkFindParent_fst (x := some q) hq_info.1 c]
          have hd := eertreeDlink_spec q.length q rfl hq_info.1 c
          cases hdl : eertreeDlink (some q) c with
          | none => exact Finset.mem_insert_self _ _
          | some r =>
            rw [hdl] at hd
            obtain ⟨_, w, hw, hsuf⟩ :=
              Trie.mem_distinctPalindromes_iff_suffix.mp (Trie.some_mem_eertreeNodes_iff.mp hq_mem)
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨hd.1, w, hw, hd.2.1.trans hsuf⟩))
        have hvis2 : avlLookupVisits (st.edges (qlinkFindParent (some q) c).1) c ≤
            2 * Nat.log 2 (Fintype.card α + 1) := by
          have h1 := (hr.edges_rep _ hpar2_mem).lookupVisits_le c
          have h2 := hlog_sig _ hpar2_mem
          omega
        omega
  | deleteLeaf v =>
    have hv_st : st.trie.IsLeaf v := hr.trie_eq ▸ hv
    simp only [qlinkEertreeStep, dite_eq_left hv_st]
    split_ifs with hcond
    · rw [hr.lps_eq v hv.1]
      have hpar_mem_if : ∀ (par : EertreeNode α) (c : α), eertreeParent (lps v) = (par, some c) →
          par ∈ T.eertreeNodes := by
        intro par c hpeq
        have hv_ne : v ≠ [] := hv.2.1
        have hlps_ne : lps v ≠ [] := fun h0 ↦ by
          have := lps_length_pos hv_ne; rw [h0] at this; simp at this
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

/-- **Repaired Theorem 2 & Corollary 2 (`thm:eertree_online_qlink`, `cor:eertree_online_qlink`,
`main.tex:871-876`)**:
online EERTREE construction and distinct-palindrome enumeration via quick links over any finite
ordered alphabet executes in `O(N (log h + log σ))` total time and `O(N)` space. -/
theorem thm_eertree_online_qlink_repaired [Fintype α]
    (ops : List (List α × α))
    (hvalid : ∀ i (hi : i < ops.length),
      let st_i := (ops.take i).foldl
        (fun st op ↦ (qlinkEertreeStep st (.insertLeaf op.1 op.2)).state) QlinkEertreeState.init
      ops[i].1 ∈ st_i.trie.nodes ∧ ops[i].1 ++ [ops[i].2] ∉ st_i.trie.nodes) :
    let run := ops.foldl (fun (acc : QlinkEertreeState α × ℕ) op ↦
      let res := qlinkEertreeStep acc.1 (.insertLeaf op.1 op.2)
      (res.state, acc.2 + res.trace.1 + res.trace.2)) (QlinkEertreeState.init, 0)
    QlinkEertreeRep run.1.trie run.1 ∧
    run.1.pals = run.1.trie.distinctPalindromes ∧
    run.1.trie.eertreeNodes.card ≤ run.1.trie.numEdges + 2 ∧
    (run.1.trie.eertreeNodes.sum fun x ↦ (AVLTree.elements (run.1.edges x)).card) ≤
      run.1.trie.numEdges ∧
    run.2 ≤ ops.length *
      (4 * Nat.log 2 (run.1.trie.height + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1)) := by
  have haux : ∀ (L : List (List α × α)),
      (∀ i (hi : i < L.length),
        let st_i := (L.take i).foldl
          (fun st op ↦ (qlinkEertreeStep st (.insertLeaf op.1 op.2)).state) QlinkEertreeState.init
        L[i].1 ∈ st_i.trie.nodes ∧ L[i].1 ++ [L[i].2] ∉ st_i.trie.nodes) →
      let run := L.foldl (fun (acc : QlinkEertreeState α × ℕ) op ↦
        let res := qlinkEertreeStep acc.1 (.insertLeaf op.1 op.2)
        (res.state, acc.2 + res.trace.1 + res.trace.2)) (QlinkEertreeState.init, 0)
      QlinkEertreeRep run.1.trie run.1 ∧
      run.1 = L.foldl (fun st op ↦ (qlinkEertreeStep st (.insertLeaf op.1 op.2)).state)
        QlinkEertreeState.init ∧
      run.2 ≤ L.length *
        (4 * Nat.log 2 (run.1.trie.height + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨qlinkEertreeRep_init, rfl, by simp⟩
    | append_singleton pre op ih =>
      intro hval
      have hval_pre : ∀ i (hi : i < pre.length),
          let st_i := (pre.take i).foldl
            (fun st op ↦ (qlinkEertreeStep st (.insertLeaf op.1 op.2)).state)
            QlinkEertreeState.init
          pre[i].1 ∈ st_i.trie.nodes ∧ pre[i].1 ++ [pre[i].2] ∉ st_i.trie.nodes := by
        intro i hi
        have h := hval i (by simp; omega)
        have htake : (pre ++ [op]).take i = pre.take i :=
          List.take_append_of_le_length (le_of_lt hi)
        have hget : (pre ++ [op])[i]'(by simp; omega) = pre[i]'hi := List.getElem_append_left hi
        simpa [htake, hget] using h
      obtain ⟨hrep_pre, hst_pre, hcost_pre⟩ := ih hval_pre
      have hval_last := hval pre.length (by simp)
      have htake_last : (pre ++ [op]).take pre.length = pre := by simp
      have hget_last : (pre ++ [op])[pre.length]'(by simp) = op := by simp
      rw [htake_last, hget_last] at hval_last
      set runPre := pre.foldl (fun (acc : QlinkEertreeState α × ℕ) op ↦
        let res := qlinkEertreeStep acc.1 (.insertLeaf op.1 op.2)
        (res.state, acc.2 + res.trace.1 + res.trace.2)) (QlinkEertreeState.init, 0)
      rw [← hst_pre] at hval_last
      have hstep := qlinkEertreeStep_correct hrep_pre (.insertLeaf op.1 op.2) hval_last
      have hbound := cor5_bullet1_qlink_deletion_repaired (α := α)
        (o := .insertLeaf op.1 op.2) hrep_pre hval_last
        (a := (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).answer)
        (c' := (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state)
        (trace := (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).trace) rfl
      have hT'_eq : (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state.trie =
          runPre.1.trie.insertLeaf op.1 op.2 hval_last.1 := by
        simpa [dynamicEertreeStepFn_insertLeaf, dite_eq_left hval_last.1] using hstep.2.trie_eq
      have hh_mono : runPre.1.trie.height ≤
          (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state.trie.height := by
        rw [hT'_eq]
        exact Finset.sup_mono (by simp [Trie.insertLeaf_nodes])
      have hlog_mono := Nat.log_mono_right (b := 2) (Nat.add_le_add_right hh_mono 1)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      refine ⟨hT'_eq.symm ▸
        (by simpa [dynamicEertreeStepFn_insertLeaf, dite_eq_left hval_last.1] using hstep.2),
        by rw [hst_pre], ?_⟩
      set hNext := (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).state.trie.height
      change runPre.2 + (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).trace.1 +
          (qlinkEertreeStep runPre.1 (.insertLeaf op.1 op.2)).trace.2 ≤
        (pre.length + 1) *
          (4 * Nat.log 2 (hNext + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1))
      dsimp only at hbound
      have hmul : pre.length *
          (4 * Nat.log 2 (runPre.1.trie.height + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1)) ≤
          pre.length *
          (4 * Nat.log 2 (hNext + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1)) :=
        Nat.mul_le_mul_left pre.length (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨hrep, _, hcost⟩ := haux ops hvalid
  exact ⟨hrep, hrep.pals_eq, hrep.space_bounds.1, hrep.space_bounds.2, hcost⟩

/-- **Repaired Corollary 2 (`cor:eertree_online_qlink`, `main.tex:874-876`)**:
all distinct palindromes `T.distinctPalindromes` are maintained online by `qlinkEertreeImpl` in
`O(N (log h + log σ))` total time and `O(N)` space. -/
theorem cor_eertree_online_qlink_repaired [Fintype α] (ops : List (List α × α))
    (hvalid : ∀ i (hi : i < ops.length),
      let st_i := (ops.take i).foldl
        (fun st op ↦ (qlinkEertreeStep st (.insertLeaf op.1 op.2)).state) QlinkEertreeState.init
      ops[i].1 ∈ st_i.trie.nodes ∧ ops[i].1 ++ [ops[i].2] ∉ st_i.trie.nodes) :
    let run := ops.foldl (fun (acc : QlinkEertreeState α × ℕ) op ↦
      let res := qlinkEertreeStep acc.1 (.insertLeaf op.1 op.2)
      (res.state, acc.2 + res.trace.1 + res.trace.2)) (QlinkEertreeState.init, 0)
    run.1.pals = run.1.trie.distinctPalindromes ∧
    run.2 ≤ ops.length *
      (4 * Nat.log 2 (run.1.trie.height + 1) + 8 + 10 * Nat.log 2 (Fintype.card α + 1)) := by
  have h := thm_eertree_online_qlink_repaired ops hvalid
  exact ⟨h.2.1, h.2.2.2.2⟩

end QuickLinkOnline

end Papers.arxiv_2601_16485
