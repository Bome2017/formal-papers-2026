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

public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2601_16485.EertreeLinks
public import Papers.arxiv_2601_16485.PersistentAVL

/-!
# Online EERTREE Specifications, Ordered Payloads, and AVL Edge Dictionary (Section 4.1)

This module provides the shared foundations for all three online EERTREE algorithms in
Section 4.1 of `arXiv:2601.16485`:

- **Ordered palindrome payloads** (`PalStr`, `instLinearOrderPalStr`): local lexicographic
  `LinearOrder` avoiding orphan instances on `List`.
- **Abstract specifications** (`dynamicEertreeSpec`, `incrEertreeSpec`): online maintenance of
  `T.eertreeNodes`, `T.distinctPalindromes`, and `lps v` on dynamic and incremental tries.
- **Structural link/update lemmas** (`eertreeNode_wrap_injective`, `eertreeParent_spec`,
  `eertreeSlink_wrap`, `eertreeSlink_wrap_mem`, `eertreeEdgeMap_insertLeaf`, `insertLeaf_old_pal`,
  `card_filter_lps_insertLeaf`, `card_filter_lps_deleteLeaf`, `eertreeEdgeMap_deleteLeaf_removed`,
  `shouldDeletePal_iff_counts`).
- **Per-node transition-edge dictionary** (`edgeDictSpec`, `incrEdgeDictSpec`, `avlEdgeDictImpl`,
  `avlEdgeDict_bound`, `avlIncrEdgeDictImpl`, `avlIncrEdgeDict_bound`): concrete `AVLTree`-backed
  outgoing-edge dictionary running in `O(log σ)` visits per operation.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

section PalStrOrder

/-- Wrapper around `List α` carrying a local lexicographic `LinearOrder` without adding orphan
instances on `List`. Used as value payloads in `AVLTree (MapEntry α (PalStr α))`. -/
@[ext] structure PalStr (α : Type) where
  /-- Underlying palindrome character sequence. -/
  str : List α
  deriving DecidableEq

/-- Lexicographic strict comparison on `List α`. -/
@[expose] def listLexLt {α : Type} [LinearOrder α] : List α → List α → Prop
  | [], _ :: _ => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLt as bs)
  | _, [] => False

/-- Decidability of `listLexLt`. -/
instance instDecidableListLexLt {α : Type} [LinearOrder α] :
    ∀ x y : List α, Decidable (listLexLt x y)
  | [], [] => isFalse (by simp [listLexLt])
  | [], _ :: _ => isTrue (by simp [listLexLt])
  | _ :: _, [] => isFalse (by simp [listLexLt])
  | a :: as, b :: bs =>
    have : Decidable (listLexLt as bs) := instDecidableListLexLt as bs
    by dsimp only [listLexLt]; infer_instance

private theorem listLexLt_irrefl {α : Type} [LinearOrder α] (x : List α) : ¬ listLexLt x x := by
  induction x with
  | nil => simp [listLexLt]
  | cons a as ih =>
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl a h
    · exact ih h

private theorem listLexLt_trans {α : Type} [LinearOrder α] :
    ∀ {x y z : List α}, listLexLt x y → listLexLt y z → listLexLt x z
  | [], _ :: _, _ :: _, _, _ => trivial
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rcases h1 with hab | ⟨rfl, has⟩
    · rcases h2 with hbc | ⟨rfl, _⟩
      · exact Or.inl (lt_trans hab hbc)
      · exact Or.inl hab
    · rcases h2 with hbc | ⟨rfl, hbs⟩
      · exact Or.inl hbc
      · exact Or.inr ⟨rfl, listLexLt_trans has hbs⟩

private theorem listLexLt_trichotomy {α : Type} [LinearOrder α] :
    ∀ x y : List α, listLexLt x y ∨ x = y ∨ listLexLt y x
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl trivial
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | a :: as, b :: bs => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inl hab)
    · rcases listLexLt_trichotomy as bs with h1 | rfl | h2
      · exact Or.inl (Or.inr ⟨rfl, h1⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl hba))

/-- Lexicographic `LinearOrder` on `PalStr α`. -/
instance instLinearOrderPalStr {α : Type} [LinearOrder α] : LinearOrder (PalStr α) where
  le x y := listLexLt x.str y.str ∨ x = y
  lt x y := listLexLt x.str y.str
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with h1 | rfl
    · rcases hyz with h2 | rfl
      · exact Or.inl (listLexLt_trans h1 h2)
      · exact Or.inl h1
    · exact hyz
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inl h, fun hge ↦ ?_⟩
      rcases hge with h' | heq
      · exact listLexLt_irrefl x.str (listLexLt_trans h h')
      · rw [heq] at h; exact listLexLt_irrefl x.str h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact absurd (Or.inr rfl) hnot
  le_antisymm x y hxy hyx := by
    rcases hxy with h1 | rfl
    · rcases hyx with h2 | rfl
      · exact absurd (listLexLt_trans h1 h2) (listLexLt_irrefl x.str)
      · rfl
    · rfl
  le_total x y := by
    rcases listLexLt_trichotomy x.str y.str with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (PalStr.ext h2))
    · exact Or.inr (Or.inl h3)
  toDecidableLE x y := by
    change Decidable (listLexLt x.str y.str ∨ x = y)
    infer_instance
  toDecidableLT x y := instDecidableListLexLt x.str y.str
  toDecidableEq := inferInstance

end PalStrOrder

section EertreeSpecs

variable {α : Type}

/-- Operations on the dynamic EERTREE / distinct-palindromes trie data structure (Section 4.1). -/
inductive DynamicEertreeOp (α : Type)
  /-- Insert a fresh leaf `u ++ [c]` under existing trie node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Delete an existing leaf `v` from the trie. -/
  | deleteLeaf (v : List α)
  /-- Query the current set of EERTREE nodes `T.eertreeNodes`. -/
  | queryEertree
  /-- Query the current set of distinct palindromes `T.distinctPalindromes`. -/
  | queryDistinctPals
  /-- Query `lps v` for an existing trie node `v ∈ T.nodes`. -/
  | queryLps (v : List α)

/-- Return type for `DynamicEertreeOp`. -/
abbrev DynamicEertreeOp.Result (α : Type) : DynamicEertreeOp α → Type
  | .insertLeaf _ _ => Unit
  | .deleteLeaf _ => Unit
  | .queryEertree => Finset (EertreeNode α)
  | .queryDistinctPals => Finset (List α)
  | .queryLps _ => List α

/-- Validity predicate for `DynamicEertreeOp` on a trie `T`. -/
@[expose] def dynamicEertreeValid (T : Trie α) : DynamicEertreeOp α → Prop
  | .insertLeaf u c => u ∈ T.nodes ∧ u ++ [c] ∉ T.nodes
  | .deleteLeaf v => T.IsLeaf v
  | .queryEertree => True
  | .queryDistinctPals => True
  | .queryLps v => v ∈ T.nodes

/-- Pure transition function of `dynamicEertreeSpec`. -/
@[expose] def dynamicEertreeStepFn [DecidableEq α] (T : Trie α) :
    (o : DynamicEertreeOp α) → Trie α × o.Result α
  | .insertLeaf u c =>
    if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ())
  | .deleteLeaf v =>
    if hv : T.IsLeaf v then (T.deleteLeaf v hv, ()) else (T, ())
  | .queryEertree => (T, T.eertreeNodes)
  | .queryDistinctPals => (T, T.distinctPalindromes)
  | .queryLps v => (T, lps v)

/-- Transition equation of `dynamicEertreeStepFn` on `.insertLeaf`. -/
@[simp] theorem dynamicEertreeStepFn_insertLeaf [DecidableEq α] (T : Trie α) (u : List α) (c : α) :
    dynamicEertreeStepFn T (.insertLeaf u c) =
      if hu : u ∈ T.nodes then (T.insertLeaf u c hu, ()) else (T, ()) := rfl

/-- Transition equation of `dynamicEertreeStepFn` on `.deleteLeaf`. -/
@[simp] theorem dynamicEertreeStepFn_deleteLeaf [DecidableEq α] (T : Trie α) (v : List α) :
    dynamicEertreeStepFn T (.deleteLeaf v) =
      if hv : T.IsLeaf v then (T.deleteLeaf v hv, ()) else (T, ()) := rfl

/-- Transition equation of `dynamicEertreeStepFn` on `.queryEertree`. -/
@[simp] theorem dynamicEertreeStepFn_queryEertree [DecidableEq α] (T : Trie α) :
    dynamicEertreeStepFn T .queryEertree = (T, T.eertreeNodes) := rfl

/-- Transition equation of `dynamicEertreeStepFn` on `.queryDistinctPals`. -/
@[simp] theorem dynamicEertreeStepFn_queryDistinctPals [DecidableEq α] (T : Trie α) :
    dynamicEertreeStepFn T .queryDistinctPals = (T, T.distinctPalindromes) := rfl

/-- Transition equation of `dynamicEertreeStepFn` on `.queryLps`. -/
@[simp] theorem dynamicEertreeStepFn_queryLps [DecidableEq α] (T : Trie α) (v : List α) :
    dynamicEertreeStepFn T (.queryLps v) = (T, lps v) := rfl

/-- Abstract `Cslib.DataStructure.StateTransitionSpec` for fully dynamic online EERTREE and
distinct-palindromes maintenance on a forward trie. -/
abbrev dynamicEertreeSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (dynamicEertreeStepFn (α := α)) (dynamicEertreeValid (α := α))

/-- Operations on the incremental (insertion-only) EERTREE / distinct-palindromes data structure. -/
inductive IncrEertreeOp (α : Type)
  /-- Insert a fresh leaf `u ++ [c]` under existing trie node `u`. -/
  | insertLeaf (u : List α) (c : α)
  /-- Query `T.eertreeNodes`. -/
  | queryEertree
  /-- Query `T.distinctPalindromes`. -/
  | queryDistinctPals
  /-- Query `lps v` for `v ∈ T.nodes`. -/
  | queryLps (v : List α)

/-- Embed an incremental operation into `DynamicEertreeOp`. -/
@[expose] def IncrEertreeOp.toFull : IncrEertreeOp α → DynamicEertreeOp α
  | .insertLeaf u c => .insertLeaf u c
  | .queryEertree => .queryEertree
  | .queryDistinctPals => .queryDistinctPals
  | .queryLps v => .queryLps v

/-- Embedding of `.insertLeaf` into `DynamicEertreeOp`. -/
@[simp] theorem IncrEertreeOp.toFull_insertLeaf (u : List α) (c : α) :
    (IncrEertreeOp.insertLeaf u c).toFull = .insertLeaf u c := rfl

/-- Embedding of `.queryEertree` into `DynamicEertreeOp`. -/
@[simp] theorem IncrEertreeOp.toFull_queryEertree :
    (IncrEertreeOp.queryEertree (α := α)).toFull = .queryEertree := rfl

/-- Embedding of `.queryDistinctPals` into `DynamicEertreeOp`. -/
@[simp] theorem IncrEertreeOp.toFull_queryDistinctPals :
    (IncrEertreeOp.queryDistinctPals (α := α)).toFull = .queryDistinctPals := rfl

/-- Embedding of `.queryLps` into `DynamicEertreeOp`. -/
@[simp] theorem IncrEertreeOp.toFull_queryLps (v : List α) :
    (IncrEertreeOp.queryLps v).toFull = .queryLps v := rfl

/-- Return type for `IncrEertreeOp`. -/
abbrev IncrEertreeOp.Result (α : Type) (o : IncrEertreeOp α) : Type :=
  o.toFull.Result α

/-- Abstract `StateTransitionSpec` for incremental online EERTREE and distinct-palindromes
maintenance (Theorems 2–4, Corollaries 2–4). -/
abbrev incrEertreeSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun (T : Trie α) (o : IncrEertreeOp α) ↦ dynamicEertreeStepFn T o.toFull)
    (fun (T : Trie α) (o : IncrEertreeOp α) ↦ dynamicEertreeValid T o.toFull)

/-- `EertreeNode.wrap` is jointly injective in `(x, c)`. -/
theorem eertreeNode_wrap_injective {x₁ x₂ : EertreeNode α} {c₁ c₂ : α}
    (h : EertreeNode.wrap c₁ x₁ = EertreeNode.wrap c₂ x₂) : x₁ = x₂ ∧ c₁ = c₂ := by
  cases x₁ <;> cases x₂
  · simp only [EertreeNode.wrap_none, List.cons.injEq, and_true] at h
    exact ⟨rfl, h⟩
  · have hlen := congrArg List.length h
    simp only [EertreeNode.length_wrap] at hlen
    omega
  · have hlen := congrArg List.length h
    simp only [EertreeNode.length_wrap] at hlen
    omega
  · simp only [EertreeNode.wrap_some, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    have hmid := List.append_inj_left' htail rfl
    exact ⟨congrArg some hmid, rfl⟩

/-- Unique EERTREE parent `(parentNode, edgeChar)` of any non-empty palindrome `p`. -/
@[expose] def eertreeParent : List α → EertreeNode α × Option α
  | [] => (none, none)
  | [c] => (none, some c)
  | c :: a :: rest => (some (a :: rest).dropLast, some c)

/-- `eertreeParent` of the empty string `[]`. -/
@[simp] theorem eertreeParent_nil : eertreeParent ([] : List α) = (none, none) := rfl

/-- `eertreeParent` of a singleton `[c]`. -/
@[simp] theorem eertreeParent_singleton (c : α) : eertreeParent [c] = (none, some c) := rfl

/-- `eertreeParent` of a list of length `≥ 2`. -/
@[simp] theorem eertreeParent_cons_cons (c a : α) (rest : List α) :
    eertreeParent (c :: a :: rest) = (some (a :: rest).dropLast, some c) := rfl

/-- For every non-empty palindrome `p`, `eertreeParent p = (x, some c)` satisfies
`EertreeNode.wrap c x = p` and `x.IsValid`. -/
theorem eertreeParent_spec {p : List α} (hp : p.Palindrome) (hne : p ≠ []) :
    ∃ x c, eertreeParent p = (x, some c) ∧ EertreeNode.wrap c x = p ∧ x.IsValid := by
  cases p with
  | nil => exact absurd rfl hne
  | cons c rest =>
    cases rest with
    | nil => exact ⟨none, c, rfl, rfl, trivial⟩
    | cons a bs =>
      have hlen : 2 ≤ (c :: a :: bs).length := by simp
      obtain ⟨c', q, hqpal, hpeq⟩ := palindrome_peel hp hlen
      have hc : c = c' := (List.cons.inj hpeq).1
      subst hc
      have hrest : a :: bs = q ++ [c] := (List.cons.inj hpeq).2
      have hdl : (a :: bs).dropLast = q := by rw [hrest, List.dropLast_concat]
      exact ⟨some q, c, by simp [hdl], hpeq.symm, hqpal⟩

/-- Exact characterization of `eertreeSlink` on wrapped nodes: for any palindrome `q` and `c : α`,
`eertreeSlink (some (EertreeNode.wrap c (some q))) =
some (EertreeNode.wrap c (eertreeDlink (some q) c))`. -/
theorem eertreeSlink_wrap [DecidableEq α] {q : List α} (hq : q.Palindrome) (c : α) :
    eertreeSlink (some (EertreeNode.wrap c (some q))) =
      some (EertreeNode.wrap c (eertreeDlink (some q) c)) := by
  simp only [EertreeNode.wrap_some, eertreeSlink_some_cons, Option.some.injEq]
  rw [lps_append_eq_wrap q c, lps_of_palindrome hq, precChar_self]
  rfl

/-- When `p = EertreeNode.wrap c (some q)` is a suffix of `u ++ [c]` (`u ∈ T.nodes`), its suffix
link `s = lps p.tail` is already a member of `T.distinctPalindromes`. -/
theorem eertreeSlink_wrap_mem [DecidableEq α] {T : Trie α} {u q : List α} {c : α}
    (hu : u ∈ T.nodes) (hq : q.Palindrome) (hqsuf : q <:+ u)
    (hqpc : precChar u u.length q.length = some c) :
    let p := EertreeNode.wrap c (some q)
    lps p.tail ∈ T.distinctPalindromes ∧
      eertreeSlink (some p) = some (EertreeNode.wrap c (eertreeDlink (some q) c)) := by
  have hslink := eertreeSlink_wrap hq c
  refine ⟨?_, hslink⟩
  set p := EertreeNode.wrap c (some q)
  set s := lps p.tail
  have hppal : p.Palindrome := EertreeNode.palindrome_wrap (x := some q) hq c
  have hspal : s.Palindrome := palindrome_lps p.tail
  have hssuf_p : s <:+ p := (lps_isSuffix p.tail).trans (List.suffix_cons c (q ++ [c]))
  have hslen_le : s.length ≤ (c :: q).length := by
    have := (lps_isSuffix (q ++ [c])).length_le
    simp only [List.length_append, List.length_cons] at this ⊢
    exact this
  have hspref_p : s <+: p := by
    obtain ⟨pre, hpre⟩ := hssuf_p
    refine ⟨pre.reverse, ?_⟩
    have hrev := congrArg List.reverse hpre
    rw [List.reverse_append, hspal.reverse_eq, hppal.reverse_eq] at hrev
    exact hrev
  have hp_eq : p = (c :: q) ++ [c] := by simp [p]
  rw [hp_eq] at hspref_p
  have hspref_cq : s <+: c :: q := by
    have ht := List.prefix_iff_eq_take.mp hspref_p
    rw [List.take_append_of_le_length hslen_le] at ht
    rw [ht]
    exact List.take_prefix _ _
  have hcq_suf : c :: q <:+ u := (cons_suffix_iff_precChar hqsuf).mpr hqpc
  obtain ⟨pre_u, hpre_u⟩ := hcq_suf
  obtain ⟨post_s, hpost_s⟩ := hspref_cq
  have hw_pref : pre_u ++ s <+: u := ⟨post_s, by rw [List.append_assoc, hpost_s, hpre_u]⟩
  have hw_mem : pre_u ++ s ∈ T.nodes := T.prefix_closed hw_pref hu
  exact Trie.mem_distinctPalindromes_iff_suffix.mpr
    ⟨hspal, pre_u ++ s, hw_mem, List.suffix_append _ _⟩

/-- Exact abstract transition-edge map of `EERTREE(T)` at node `x`. -/
@[expose] def eertreeEdgeMap [DecidableEq α] (T : Trie α) (x : EertreeNode α) (c : α) :
    Option (PalStr α) :=
  if EertreeNode.wrap c x ∈ T.distinctPalindromes then some ⟨EertreeNode.wrap c x⟩ else none

/-- Conditional formula for `eertreeEdgeMap`. -/
theorem eertreeEdgeMap_eq_ite [DecidableEq α] (T : Trie α) (x : EertreeNode α) (c : α) :
    eertreeEdgeMap T x c =
      if EertreeNode.wrap c x ∈ T.distinctPalindromes then some ⟨EertreeNode.wrap c x⟩ else none :=
  rfl

/-- `eertreeEdgeMap` returns `some ⟨wrap c x⟩` when `wrap c x ∈ T.distinctPalindromes`. -/
theorem eertreeEdgeMap_of_mem [DecidableEq α] {T : Trie α} {x : EertreeNode α} {c : α}
    (h : EertreeNode.wrap c x ∈ T.distinctPalindromes) :
    eertreeEdgeMap T x c = some ⟨EertreeNode.wrap c x⟩ :=
  ite_eq_left h

/-- `eertreeEdgeMap` returns `none` when `wrap c x ∉ T.distinctPalindromes`. -/
theorem eertreeEdgeMap_of_notMem [DecidableEq α] {T : Trie α} {x : EertreeNode α} {c : α}
    (h : EertreeNode.wrap c x ∉ T.distinctPalindromes) :
    eertreeEdgeMap T x c = none :=
  ite_eq_right h

/-- Inserting leaf `u ++ [c]` updates `eertreeEdgeMap` only at the parent `par` of
`lps (u ++ [c])`. -/
theorem eertreeEdgeMap_insertLeaf [DecidableEq α] {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) {par : EertreeNode α} (hwrap : EertreeNode.wrap c par = lps (u ++ [c]))
    (x : EertreeNode α) :
    eertreeEdgeMap (T.insertLeaf u c hu) x =
      if x = par then Function.update (eertreeEdgeMap T x) c (some ⟨lps (u ++ [c])⟩)
      else eertreeEdgeMap T x := by
  have hins := T.distinctPalindromes_insertLeaf hu (c := c)
  funext b
  by_cases hxp : x = par
  · subst hxp
    rw [ite_eq_left rfl]
    by_cases hbc : b = c
    · subst hbc
      simp only [eertreeEdgeMap, hins, Finset.mem_insert, Function.update_self, hwrap, true_or,
        ↓reduceIte]
    · simp only [eertreeEdgeMap, hins, Finset.mem_insert, Function.update_of_ne hbc]
      have hne : EertreeNode.wrap b x ≠ lps (u ++ [c]) := fun h ↦
        hbc (eertreeNode_wrap_injective (h.trans hwrap.symm)).2
      simp [hne]
  · rw [ite_eq_right hxp]
    simp only [eertreeEdgeMap, hins, Finset.mem_insert]
    have hne : EertreeNode.wrap b x ≠ lps (u ++ [c]) := fun h ↦
      hxp (eertreeNode_wrap_injective (h.trans hwrap.symm)).1
    simp [hne]

/-- When `lps (u ++ [c])` is already in `T.distinctPalindromes`, inserting `u ++ [c]` leaves
`distinctPalindromes`, `eertreeNodes`, and `eertreeEdgeMap` unchanged. -/
theorem insertLeaf_old_pal [DecidableEq α] {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hold : lps (u ++ [c]) ∈ T.distinctPalindromes) :
    (T.insertLeaf u c hu).distinctPalindromes = T.distinctPalindromes ∧
    (T.insertLeaf u c hu).eertreeNodes = T.eertreeNodes ∧
    ∀ x, eertreeEdgeMap (T.insertLeaf u c hu) x = eertreeEdgeMap T x := by
  have hdp : (T.insertLeaf u c hu).distinctPalindromes = T.distinctPalindromes := by
    rw [T.distinctPalindromes_insertLeaf hu, Finset.insert_eq_of_mem hold]
  refine ⟨hdp, by simp [Trie.eertreeNodes_eq_insert_image, hdp], fun x ↦ ?_⟩
  funext b
  simp [eertreeEdgeMap, hdp]

/-- On `T.insertLeaf u c hu` (with `u ++ [c] ∉ T.nodes`), the count of trie nodes with `lps v = q`
increases by 1 iff `q = lps (u ++ [c])`. -/
theorem card_filter_lps_insertLeaf [DecidableEq α] {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) (q : List α) :
    ((T.insertLeaf u c hu).nodes.filter fun v ↦ lps v = q).card =
      if q = lps (u ++ [c]) then (T.nodes.filter fun v ↦ lps v = q).card + 1
      else (T.nodes.filter fun v ↦ lps v = q).card := by
  simp only [Trie.insertLeaf_nodes, Finset.filter_insert]
  by_cases hq : q = lps (u ++ [c])
  · subst hq
    simp only [↓reduceIte]
    exact Finset.card_insert_of_notMem (fun h ↦ hfresh (Finset.mem_filter.mp h).1)
  · have hne : ¬ lps (u ++ [c]) = q := Ne.symm hq
    simp [hq, hne]

/-- On `T.deleteLeaf v hv`, the count of trie nodes with `lps w = q` decreases by 1 iff
`q = lps v`. -/
theorem card_filter_lps_deleteLeaf [DecidableEq α] {T : Trie α} {v : List α} (hv : T.IsLeaf v)
    (q : List α) :
    ((T.deleteLeaf v hv).nodes.filter fun w ↦ lps w = q).card =
      if q = lps v then (T.nodes.filter fun w ↦ lps w = q).card - 1
      else (T.nodes.filter fun w ↦ lps w = q).card := by
  simp only [Trie.deleteLeaf_nodes, Finset.filter_erase]
  by_cases hq : q = lps v
  · subst hq
    simp only [↓reduceIte]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv.1, rfl⟩)
  · simp only [ite_eq_right hq]
    rw [Finset.erase_eq_of_notMem (fun h ↦ hq (Finset.mem_filter.mp h).2.symm)]

/-- Deleting a leaf whose `lps v` is removed updates `eertreeEdgeMap` only at `eertreeParent`. -/
theorem eertreeEdgeMap_deleteLeaf_removed [DecidableEq α] {T : Trie α} {v : List α}
    (hv : T.IsLeaf v) (hdel : T.ShouldDeletePal v) {par : EertreeNode α} {c : α}
    (hwrap : EertreeNode.wrap c par = lps v) (x : EertreeNode α) :
    eertreeEdgeMap (T.deleteLeaf v hv) x =
      if x = par then Function.update (eertreeEdgeMap T x) c none
      else eertreeEdgeMap T x := by
  have hiff := T.distinctPalindromes_deleteLeaf_iff hv
  have hnot := hiff.1.mpr hdel
  have hdp : (T.deleteLeaf v hv).distinctPalindromes = T.distinctPalindromes.erase (lps v) := by
    ext q
    rw [Finset.mem_erase]
    by_cases hq : q = lps v
    · subst hq; simp [hnot]
    · simp [hq, hiff.2 q hq]
  funext b
  by_cases hxp : x = par
  · subst hxp
    rw [ite_eq_left rfl]
    by_cases hbc : b = c
    · subst hbc
      simp [eertreeEdgeMap, hdp, hwrap]
    · simp only [eertreeEdgeMap, hdp, Finset.mem_erase, Function.update_of_ne hbc]
      have hne : EertreeNode.wrap b x ≠ lps v := fun h ↦
        hbc (eertreeNode_wrap_injective (h.trans hwrap.symm)).2
      simp [hne]
  · rw [ite_eq_right hxp]
    simp only [eertreeEdgeMap, hdp, Finset.mem_erase]
    have hne : EertreeNode.wrap b x ≠ lps v := fun h ↦
      hxp (eertreeNode_wrap_injective (h.trans hwrap.symm)).1
    simp [hne]

/-- Characterizing `T.ShouldDeletePal v` via `inCount = 1 ∧ childCount = 0`. -/
theorem shouldDeletePal_iff_counts [LinearOrder α] {T : Trie α} {v : List α} (hv : T.IsLeaf v)
    {edges : EertreeNode α → AVLTree (MapEntry α (PalStr α))}
    (hedges : ∀ x ∈ T.eertreeNodes, AVLMapRep (eertreeEdgeMap T x) (edges x)) :
    T.ShouldDeletePal v ↔
      (T.nodes.filter fun u ↦ lps u = lps v).card = 1 ∧
      (AVLTree.elements (edges (some (lps v)))).card = 0 := by
  have hv_mem : some (lps v) ∈ T.eertreeNodes :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
      (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps v, v, hv.1, lps_isSuffix v⟩))
  have hrep := hedges (some (lps v)) hv_mem
  have hcond1 : (∀ c : α, EertreeNode.wrap c (some (lps v)) ∉ T.distinctPalindromes) ↔
      (AVLTree.elements (edges (some (lps v)))).card = 0 := by
    rw [Finset.card_eq_zero]
    constructor
    · intro hno
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨_, _, hfv⟩ := hrep.2.1 e he
      simp only [eertreeEdgeMap] at hfv
      split_ifs at hfv with hwrap
      · exact hno e.key hwrap
    · intro hemp c hc
      have hmem := hrep.2.2 c ⟨EertreeNode.wrap c (some (lps v))⟩ (eertreeEdgeMap_of_mem hc)
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
  have hcond2 : (∀ u ∈ T.nodes, lps u = lps v → u = v) ↔
      (T.nodes.filter fun u ↦ lps u = lps v).card = 1 := by
    have hv_in : v ∈ T.nodes.filter fun u ↦ lps u = lps v := Finset.mem_filter.mpr ⟨hv.1, rfl⟩
    rw [Finset.card_eq_one]
    constructor
    · intro huniq
      refine ⟨v, ?_⟩
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq u h.1 h.2, fun h ↦ by rw [h]; exact ⟨hv.1, rfl⟩⟩
    · rintro ⟨w, hw⟩ u hu hlps
      have hu_in : u ∈ T.nodes.filter fun x ↦ lps x = lps v := Finset.mem_filter.mpr ⟨hu, hlps⟩
      rw [hw, Finset.mem_singleton] at hv_in hu_in
      exact hu_in.trans hv_in.symm
  exact (and_congr hcond1 hcond2).trans and_comm

end EertreeSpecs

section EdgeDict

variable {ν α : Type}

/-- Operations on a per-node transition-edge dictionary `ν → α → Option ν`. -/
inductive EdgeDictOp (ν α : Type)
  /-- Look up the `c`-labeled outgoing edge of `u`. -/
  | lookup (u : ν) (c : α)
  /-- Insert or overwrite the `c`-labeled outgoing edge of `u` to point to `v`. -/
  | insert (u : ν) (c : α) (v : ν)
  /-- Delete the `c`-labeled outgoing edge of `u`. -/
  | delete (u : ν) (c : α)

/-- Return type for `EdgeDictOp`. -/
abbrev EdgeDictOp.Result (ν α : Type) : EdgeDictOp ν α → Type
  | .lookup _ _ => Option ν
  | .insert _ _ _ => Unit
  | .delete _ _ => Unit

/-- Pure transition function for `edgeDictSpec`. -/
@[expose] def edgeDictStepFn [DecidableEq ν] [DecidableEq α] (m : ν → α → Option ν) :
    (o : EdgeDictOp ν α) → (ν → α → Option ν) × o.Result ν α
  | .lookup u c => (m, m u c)
  | .insert u c v => (Function.update m u (Function.update (m u) c (some v)), ())
  | .delete u c => (Function.update m u (Function.update (m u) c none), ())

/-- Transition equation of `edgeDictStepFn` on `.lookup`. -/
@[simp] theorem edgeDictStepFn_lookup [DecidableEq ν] [DecidableEq α] (m : ν → α → Option ν)
    (u : ν) (c : α) :
    edgeDictStepFn m (.lookup u c) = (m, m u c) := rfl

/-- Transition equation of `edgeDictStepFn` on `.insert`. -/
@[simp] theorem edgeDictStepFn_insert [DecidableEq ν] [DecidableEq α] (m : ν → α → Option ν)
    (u : ν) (c : α) (v : ν) :
    edgeDictStepFn m (.insert u c v) =
      (Function.update m u (Function.update (m u) c (some v)), ()) := rfl

/-- Transition equation of `edgeDictStepFn` on `.delete`. -/
@[simp] theorem edgeDictStepFn_delete [DecidableEq ν] [DecidableEq α] (m : ν → α → Option ν)
    (u : ν) (c : α) :
    edgeDictStepFn m (.delete u c) = (Function.update m u (Function.update (m u) c none), ()) := rfl

/-- Abstract `StateTransitionSpec` for a dynamic per-node outgoing-edge dictionary
(`main.tex:589-595`). -/
abbrev edgeDictSpec (ν α : Type) [DecidableEq ν] [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (edgeDictStepFn (ν := ν) (α := α)) (fun _ _ ↦ True)

/-- Incremental (insertion + lookup only) edge-dictionary operations. -/
inductive IncrEdgeDictOp (ν α : Type)
  /-- Look up the `c`-labeled outgoing edge of `u`. -/
  | lookup (u : ν) (c : α)
  /-- Insert the `c`-labeled outgoing edge of `u` to point to `v`. -/
  | insert (u : ν) (c : α) (v : ν)

/-- Embed `IncrEdgeDictOp` into `EdgeDictOp`. -/
@[expose] def IncrEdgeDictOp.toFull : IncrEdgeDictOp ν α → EdgeDictOp ν α
  | .lookup u c => .lookup u c
  | .insert u c v => .insert u c v

/-- Embedding of `.lookup` into `EdgeDictOp`. -/
@[simp] theorem IncrEdgeDictOp.toFull_lookup (u : ν) (c : α) :
    (IncrEdgeDictOp.lookup u c).toFull = .lookup u c := rfl

/-- Embedding of `.insert` into `EdgeDictOp`. -/
@[simp] theorem IncrEdgeDictOp.toFull_insert (u : ν) (c : α) (v : ν) :
    (IncrEdgeDictOp.insert u c v).toFull = .insert u c v := rfl

/-- Abstract `StateTransitionSpec` for an incremental outgoing-edge dictionary (`P_incr(σ)`). -/
abbrev incrEdgeDictSpec (ν α : Type) [DecidableEq ν] [DecidableEq α] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (fun (m : ν → α → Option ν) (o : IncrEdgeDictOp ν α) ↦ edgeDictStepFn m o.toFull)
    (fun _ _ ↦ True)

/-- Concrete AVL-backed step function implementing `edgeDictSpec ν α` for any ordered alphabet
`[LinearOrder α]` and ordered node type `[LinearOrder ν]`. -/
@[expose] def avlEdgeDictStep [DecidableEq ν] [LinearOrder α] [LinearOrder ν]
    (tbl : ν → AVLTree (MapEntry α ν)) :
    (o : EdgeDictOp ν α) → StepResult (ν → AVLTree (MapEntry α ν)) ℕ (o.Result ν α)
  | .lookup u c => ⟨tbl, avlLookup (tbl u) c, avlLookupVisits (tbl u) c⟩
  | .insert u c v => ⟨Function.update tbl u (avlPut (tbl u) c v), (), avlPutVisits (tbl u) c v⟩
  | .delete u c => ⟨Function.update tbl u (avlRemove (tbl u) c), (), avlRemoveVisits (tbl u) c⟩

/-- Concrete `StateTransitionImpl` realizing `edgeDictSpec ν α` with per-node `AVLTree`s. -/
@[expose] def avlEdgeDictImpl [DecidableEq ν] [LinearOrder α] [LinearOrder ν] :
    StateTransitionImpl (edgeDictSpec ν α)
      (Execution.ofStep (S := edgeDictSpec ν α) (avlEdgeDictStep (ν := ν) (α := α))) :=
  StateTransitionImpl.ofStep (D := edgeDictSpec ν α)
    (fun m tbl ↦ ∀ u, AVLMapRep (m u) (tbl u))
    (avlEdgeDictStep (ν := ν) (α := α)) fun {m tbl} o hr _ ↦ by
    cases o with
    | lookup u c =>
      exact ⟨(hr u).lookup_eq c, hr⟩
    | insert u c v =>
      refine ⟨rfl, fun w ↦ ?_⟩
      by_cases hwu : w = u
      · subst hwu; simpa [avlEdgeDictStep, edgeDictStepFn] using (hr w).put c v
      · simpa [avlEdgeDictStep, edgeDictStepFn, Function.update_of_ne hwu] using hr w
    | delete u c =>
      refine ⟨rfl, fun w ↦ ?_⟩
      by_cases hwu : w = u
      · subst hwu; simpa [avlEdgeDictStep, edgeDictStepFn] using (hr w).remove c
      · simpa [avlEdgeDictStep, edgeDictStepFn, Function.update_of_ne hwu] using hr w

/-- Exact `O(log σ)` worst-case bound for `avlEdgeDictImpl` over any finite ordered alphabet
`[Fintype α] [LinearOrder α]`: every operation visits `≤ 6 * Nat.log 2 (Fintype.card α + 1)`
AVL tree nodes. -/
theorem avlEdgeDict_bound [DecidableEq ν] [LinearOrder α] [Fintype α] [LinearOrder ν] :
    Bound (avlEdgeDictImpl (ν := ν) (α := α)) id
      (fun _ _ ↦ 6 * Nat.log 2 (Fintype.card α + 1)) := by
  intro m tbl o a tbl' tr hr _ he
  have htr : tr = (avlEdgeDictStep tbl o).trace := (congrArg StepResult.trace he).symm
  rw [htr]
  have hcard_le : ∀ u, (AVLTree.elements (tbl u)).card ≤ Fintype.card α := by
    intro u
    have hdom := (hr u).card_eq_dom (dom := Finset.univ.filter fun c : α ↦ (m u c).isSome)
      (by intro c; simp)
    rw [hdom]
    exact (Finset.card_filter_le _ _).trans (by simp)
  cases o with
  | lookup u c =>
    have h1 := (hr u).lookupVisits_le c
    have h2 := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (hcard_le u) 1)
    dsimp only [avlEdgeDictStep, id_eq]
    omega
  | insert u c v =>
    have h1 := (hr u).putVisits_le c v
    have h2 := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (hcard_le u) 1)
    dsimp only [avlEdgeDictStep, id_eq]
    omega
  | delete u c =>
    have h1 := (hr u).removeVisits_le c
    have h2 := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (hcard_le u) 1)
    dsimp only [avlEdgeDictStep, id_eq]
    omega

/-- Incremental restriction of `avlEdgeDictImpl`. -/
@[expose] def avlIncrEdgeDictImpl [DecidableEq ν] [LinearOrder α] [LinearOrder ν] :
    StateTransitionImpl (incrEdgeDictSpec ν α)
      (Execution.ofStep (S := incrEdgeDictSpec ν α)
        (fun tbl (o : IncrEdgeDictOp ν α) ↦ avlEdgeDictStep tbl o.toFull)) :=
  StateTransitionImpl.ofStep (D := incrEdgeDictSpec ν α)
    (fun m tbl ↦ ∀ u, AVLMapRep (m u) (tbl u))
    (fun tbl o ↦ avlEdgeDictStep tbl o.toFull) fun {m tbl} o hr _ ↦ by
    cases o with
    | lookup u c => exact ⟨(hr u).lookup_eq c, hr⟩
    | insert u c v =>
      refine ⟨rfl, fun w ↦ ?_⟩
      by_cases hwu : w = u
      · subst hwu
        simpa [avlEdgeDictStep, IncrEdgeDictOp.toFull, edgeDictStepFn] using (hr w).put c v
      · simpa [avlEdgeDictStep, IncrEdgeDictOp.toFull, edgeDictStepFn,
          Function.update_of_ne hwu] using hr w

/-- `O(log σ)` worst-case bound for `avlIncrEdgeDictImpl`. -/
theorem avlIncrEdgeDict_bound [DecidableEq ν] [LinearOrder α] [Fintype α] [LinearOrder ν] :
    Bound (avlIncrEdgeDictImpl (ν := ν) (α := α)) id
      (fun _ _ ↦ 6 * Nat.log 2 (Fintype.card α + 1)) := by
  intro m tbl o a tbl' tr hr _ he
  exact avlEdgeDict_bound (ν := ν) (α := α) hr trivial he

end EdgeDict

end Papers.arxiv_2601_16485
