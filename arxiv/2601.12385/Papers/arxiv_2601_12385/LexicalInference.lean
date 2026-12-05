module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feifei Li, Xiao Chen, Xiaoyu Sun, Xi Xiao,
   Shaohua Wang, Yong Ding, Sheng Wen, Qing Li, "Context-Free Grammar Inference for Complex
   Programming Languages in Black Box Settings", arXiv:2601.12385,
   https://arxiv.org/abs/2601.12385. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.Language
public import Papers.arxiv_2601_12385.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Lexical Inference, Segmentation, and Decision-Tree Classification (`arXiv:2601.12385`, §3.2)

This module formalizes the four stages of lexical inference from Section 3.2 (`main.tex:313-555`):

- **Section 3.2.1 (`main.tex:330-394`)**: Grammar-insensitive delimiters (`IsGrammarInsensitive`)
  and oracle-guided boundary refinement (`refineBoundaries`), proved string-preserving
  (`refineBoundaries_flatten`), length-nonincreasing (`refineBoundaries_length_le`), and
  boundary-sound (`refineBoundaries_confirmed`).
- **Section 3.2.2 (`main.tex:395-485`, Algorithm 1)**: Token classification decision trees
  (`TokenDecisionTree`), behavioral consistency (`ConsistentOn`), the two decision-tree
  invariants (`TokenDecisionTree.SatisfiesInvariant`), terminating `updateNode` and
  `classifyToken` procedures, exact behavioral equivalence partitioning across leaves
  (`same_leaf_iff_context_equiv`), and a compiling witness (`alg1_line477_literal_drops_tokens`)
  documenting the `V \ T.r.v` vs. `T.v \ T.r.v` pseudocode typo at `main.tex:477`.
- **Section 3.2.3–3.2.4 (`main.tex:486-555`)**: Token oracle `tokenOracle` well-definedness,
  approximate equivalence query acceptance (`ApproxEquivAccepted`), `Cslib` regular-language
  bridging (`lexicalDFA_isRegular`), and lexical validation counterexample detection.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section Segmentation

/-- A character `d` is grammar-insensitive for language `L` if repeating `d` wherever it occurs
preserves membership in `L` (`main.tex:334,366`). -/
@[expose] def IsGrammarInsensitive {T : Type*} (L : Language T) (d : T) : Prop :=
  ∀ p q : List T, p ++ [d] ++ q ∈ L → p ++ [d, d] ++ q ∈ L

/-- Characterization of `IsGrammarInsensitive`. -/
theorem isGrammarInsensitive_iff {T : Type*} {L : Language T} {d : T} :
    IsGrammarInsensitive L d ↔ ∀ p q : List T, p ++ [d] ++ q ∈ L → p ++ [d, d] ++ q ∈ L :=
  Iff.rfl

/-- Auxiliary loop for boundary refinement (`main.tex:338-339,393`): confirms each boundary
between `cur` and the next candidate token `nxt` iff inserting delimiter `delim` is accepted by
`oracle`; otherwise merges `cur` and `nxt`. -/
@[expose] def refineBoundariesAux {T : Type*} (oracle : List T → Bool) (delim : T)
    (acc : List (List T)) (cur : List T) : List (List T) → List (List T)
  | [] => acc ++ [cur]
  | nxt :: rest =>
    if oracle (acc.flatten ++ cur ++ [delim] ++ nxt ++ rest.flatten) then
      refineBoundariesAux oracle delim (acc ++ [cur]) nxt rest
    else
      refineBoundariesAux oracle delim acc (cur ++ nxt) rest

/-- Refine candidate token boundaries using delimiter `delim` and oracle queries
(`main.tex:338-339,393`). -/
@[expose] def refineBoundaries {T : Type*} (oracle : List T → Bool) (delim : T) :
    List (List T) → List (List T)
  | [] => []
  | hd :: tl => refineBoundariesAux oracle delim [] hd tl

private lemma refineBoundariesAux_flatten {T : Type*} (oracle : List T → Bool) (delim : T) :
    ∀ (rest acc : List (List T)) (cur : List T),
      (refineBoundariesAux oracle delim acc cur rest).flatten =
        acc.flatten ++ cur ++ rest.flatten
  | [], acc, cur => by simp [refineBoundariesAux]
  | nxt :: rest, acc, cur => by
    simp only [refineBoundariesAux]
    split_ifs
    · rw [refineBoundariesAux_flatten oracle delim rest (acc ++ [cur]) nxt]
      simp [List.append_assoc]
    · rw [refineBoundariesAux_flatten oracle delim rest acc (cur ++ nxt)]
      simp [List.append_assoc]

/-- **Segmentation Preservation (`main.tex:338-339`)**: Boundary refinement preserves the exact
underlying input string upon concatenation. -/
theorem refineBoundaries_flatten {T : Type*} (oracle : List T → Bool) (delim : T)
    (segs : List (List T)) :
    (refineBoundaries oracle delim segs).flatten = segs.flatten := by
  cases segs with
  | nil => rfl
  | cons hd tl =>
    simp [refineBoundaries, refineBoundariesAux_flatten]

private lemma refineBoundariesAux_length_le {T : Type*} (oracle : List T → Bool) (delim : T) :
    ∀ (rest acc : List (List T)) (cur : List T),
      (refineBoundariesAux oracle delim acc cur rest).length ≤ acc.length + 1 + rest.length
  | [], acc, cur => by simp [refineBoundariesAux]
  | nxt :: rest, acc, cur => by
    simp only [refineBoundariesAux]
    split_ifs
    · have h := refineBoundariesAux_length_le oracle delim rest (acc ++ [cur]) nxt
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
    · have h := refineBoundariesAux_length_le oracle delim rest acc (cur ++ nxt)
      simp only [List.length_cons] at h ⊢
      omega

/-- Merging unconfirmed boundaries never increases the number of segments (`main.tex:339,393`). -/
theorem refineBoundaries_length_le {T : Type*} (oracle : List T → Bool) (delim : T)
    (segs : List (List T)) :
    (refineBoundaries oracle delim segs).length ≤ segs.length := by
  cases segs with
  | nil => simp [refineBoundaries]
  | cons hd tl =>
    have h := refineBoundariesAux_length_le oracle delim tl [] hd
    simp only [refineBoundaries, List.length_nil, List.length_cons] at h ⊢
    omega

private lemma refineBoundariesAux_confirmed {T : Type*} (oracle : List T → Bool) (delim : T) :
    ∀ (rest acc : List (List T)) (cur : List T),
      (∀ pre s₁ s₂ suf, acc ++ [cur] ++ rest = pre ++ [s₁, s₂] ++ suf →
        pre.length + 1 < acc.length + 1 →
        oracle (pre.flatten ++ s₁ ++ [delim] ++ s₂ ++ suf.flatten) = true) →
      ∀ pre s₁ s₂ suf,
        refineBoundariesAux oracle delim acc cur rest = pre ++ [s₁, s₂] ++ suf →
        oracle (pre.flatten ++ s₁ ++ [delim] ++ s₂ ++ suf.flatten) = true := by
  intro rest
  induction rest with
  | nil =>
    intro acc cur hinv pre s₁ s₂ suf heq
    simp only [refineBoundariesAux] at heq
    have hlen : pre.length + 2 + suf.length = acc.length + 1 := by
      have h := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    exact hinv pre s₁ s₂ suf (by simpa using heq) (by omega)
  | cons nxt rest ih =>
    intro acc cur hinv pre s₁ s₂ suf heq
    simp only [refineBoundariesAux] at heq
    split_ifs at heq with hacc
    · refine ih (acc ++ [cur]) nxt ?_ pre s₁ s₂ suf heq
      intro pre' a b suf' hsplit hlt
      by_cases hlast : pre'.length + 1 < acc.length + 1
      · apply hinv pre' a b suf' _ hlast
        simpa [List.append_assoc] using hsplit
      · have hpos : pre'.length = acc.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          omega
        have hsplit' : acc ++ (cur :: nxt :: rest) = pre' ++ (a :: b :: suf') := by
          simpa [List.append_assoc] using hsplit
        have hinj := List.append_inj hsplit' hpos.symm
        rcases hinj with ⟨hpre, htail⟩
        injection htail with ha htail'
        injection htail' with hb hsuf
        subst hpre ha hb hsuf
        exact hacc
    · refine ih acc (cur ++ nxt) ?_ pre s₁ s₂ suf heq
      intro pre' a b suf' hsplit hlt
      have hpre_lt : pre'.length < acc.length := by omega
      have hsplit' : acc ++ ((cur ++ nxt) :: rest) = pre' ++ (a :: b :: suf') := by
        simpa [List.append_assoc] using hsplit
      have hlen_acc : pre'.length + 1 ≤ acc.length := by omega
      have hacc_eq : acc = pre' ++ a :: (acc.drop (pre'.length + 1)) := by
        have htake : acc.take (pre'.length + 1) = pre' ++ [a] := by
          have h1 := congrArg (List.take (pre'.length + 1)) hsplit'
          rw [List.take_append_of_le_length hlen_acc] at h1
          have h2 : (pre' ++ a :: b :: suf').take (pre'.length + 1) = pre' ++ [a] := by
            rw [List.take_append]
            have hsub : pre'.length + 1 - pre'.length = 1 := by omega
            rw [List.take_of_length_le (by omega), hsub]
            rfl
          rw [h1, h2]
        conv_lhs => rw [← List.take_append_drop (pre'.length + 1) acc, htake]
        simp [List.append_assoc]
      have hrest_eq : acc.drop (pre'.length + 1) ++ ((cur ++ nxt) :: rest) = b :: suf' := by
        rw [hacc_eq, List.append_assoc, List.cons_append] at hsplit'
        have h1 := List.append_cancel_left hsplit'
        exact (List.cons.inj h1).2
      cases hdrop : acc.drop (pre'.length + 1) with
      | nil =>
        rw [hdrop, List.nil_append] at hrest_eq
        injection hrest_eq with hb hsuf
        have hlen_drop : (acc.drop (pre'.length + 1)).length = 0 := by rw [hdrop]; rfl
        simp only [List.length_drop] at hlen_drop
        have hpre_eq : pre'.length + 1 = acc.length := by omega
        have hacc_pre : acc = pre' ++ [a] := by
          rw [hacc_eq, hdrop]
        have hinv_use := hinv pre' a cur (nxt :: rest) (by
          rw [hacc_pre]
          simp [List.append_assoc]) (by omega)
        subst hb hsuf
        simpa [List.flatten_cons, List.append_assoc] using hinv_use
      | cons d ds =>
        rw [hdrop, List.cons_append] at hrest_eq
        injection hrest_eq with hb hsuf
        subst hb hsuf
        have hinv_use := hinv pre' a d (ds ++ [cur] ++ (nxt :: rest)) (by
          rw [hacc_eq, hdrop]
          simp [List.append_assoc]) (by omega)
        simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using hinv_use

/-- **Boundary Confirmation Soundness (`main.tex:338-339,393`)**: Every surviving adjacent token
boundary in `refineBoundaries oracle delim segs` was confirmed by the oracle upon inserting
`delim`. -/
theorem refineBoundaries_confirmed {T : Type*} (oracle : List T → Bool) (delim : T)
    (segs : List (List T)) (pre : List (List T)) (s₁ s₂ : List T) (suf : List (List T))
    (heq : refineBoundaries oracle delim segs = pre ++ [s₁, s₂] ++ suf) :
    oracle (pre.flatten ++ s₁ ++ [delim] ++ s₂ ++ suf.flatten) = true := by
  cases segs with
  | nil =>
    simp [refineBoundaries] at heq
  | cons hd tl =>
    refine refineBoundariesAux_confirmed oracle delim tl [] hd ?_ pre s₁ s₂ suf heq
    intro pre' _ _ _ _ hlt
    simp at hlt

/-- If `delim` is grammar-insensitive for `oracleLanguage oracle`, then at every surviving
boundary in `refineBoundaries oracle delim segs`, inserting a repeated `delim` remains accepted
by `oracle` (`main.tex:334-339,366`). -/
theorem refineBoundaries_confirmed_double {T : Type*} (oracle : List T → Bool) (delim : T)
    (hins : IsGrammarInsensitive (oracleLanguage oracle) delim)
    (segs pre : List (List T)) (s₁ s₂ : List T) (suf : List (List T))
    (heq : refineBoundaries oracle delim segs = pre ++ [s₁, s₂] ++ suf) :
    oracle (pre.flatten ++ s₁ ++ [delim, delim] ++ s₂ ++ suf.flatten) = true := by
  have h1 := refineBoundaries_confirmed oracle delim segs pre s₁ s₂ suf heq
  simp only [List.append_assoc] at h1
  have hmem : (pre.flatten ++ s₁) ++ [delim] ++ (s₂ ++ suf.flatten) ∈ oracleLanguage oracle := by
    rw [mem_oracleLanguage_iff]
    simp only [List.append_assoc]
    exact h1
  have h2 := hins (pre.flatten ++ s₁) (s₂ ++ suf.flatten) hmem
  rw [mem_oracleLanguage_iff] at h2
  simp only [List.append_assoc] at h2 ⊢
  exact h2

end Segmentation

section TokenClassification

/-- Contexts of individual tokens derived from decomposed examples `E` (`main.tex:441-442`). -/
@[expose] def tokenContexts {T : Type*} [DecidableEq T] (E : List (List T)) : Finset (Context T) :=
  E.foldr (fun w acc ↦
    ((Finset.range w.length).image fun i ↦ Context.mk (w.take i) (w.drop (i + 1))) ∪ acc) ∅

/-- A token set `S` is behaviorally consistent under context set `C` if all strings in `S` produce
the same oracle outcome in every context `c ∈ C` (`main.tex:439`). -/
@[expose] def ConsistentOn {T : Type*} (O : List T → Bool) (C : Finset (Context T))
    (S : Finset (List T)) : Prop :=
  ∀ c ∈ C, ∀ u ∈ S, ∀ v ∈ S, O (c.plug u) = O (c.plug v)

/-- Characterization of behavioral consistency `ConsistentOn`. -/
theorem consistentOn_iff {T : Type*} {O : List T → Bool} {C : Finset (Context T)}
    {S : Finset (List T)} :
    ConsistentOn O C S ↔ ∀ c ∈ C, ∀ u ∈ S, ∀ v ∈ S, O (c.plug u) = O (c.plug v) :=
  Iff.rfl

/-- A decision tree classifier for grouping tokens into lexical classes (`main.tex:399-485`,
Algorithm 1). Internal nodes store a distinguishing context `ctx` and all tokens routed through
the node; leaves store behaviorally equivalent token classes. -/
inductive TokenDecisionTree (T : Type*) where
  /-- A leaf storing a token class `tokens`. -/
  | leaf (tokens : Finset (List T)) : TokenDecisionTree T
  /-- An internal node splitting `tokens` on context `ctx` into rejected (`left`) and accepted
  (`right`) children. -/
  | branch (ctx : Context T) (tokens : Finset (List T))
      (left right : TokenDecisionTree T) : TokenDecisionTree T

namespace TokenDecisionTree

/-- The token set stored at the root of a decision tree (`T.v` in Algorithm 1). -/
@[expose] def rootTokens {T : Type*} : TokenDecisionTree T → Finset (List T)
  | .leaf S => S
  | .branch _ S _ _ => S

/-- The list of all leaf token classes of a decision tree. -/
@[expose] def leaves {T : Type*} : TokenDecisionTree T → List (Finset (List T))
  | .leaf S => [S]
  | .branch _ _ l r => l.leaves ++ r.leaves

/-- The set of splitting contexts used at internal nodes of a decision tree. -/
@[expose] def splitContexts {T : Type*} [DecidableEq T] :
    TokenDecisionTree T → Finset (Context T)
  | .leaf _ => ∅
  | .branch c _ l r => insert c (l.splitContexts ∪ r.splitContexts)

/-- **Decision Tree Invariants (`main.tex:439-440`)**:
1. Every leaf token set is behaviorally consistent on `C`.
2. Every internal node with context `c` partitions its token set into non-accepted tokens in the
   left child and accepted tokens in the right child. -/
@[expose] def SatisfiesInvariant {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : Finset (Context T)) : TokenDecisionTree T → Prop
  | .leaf S => ConsistentOn O C S
  | .branch c S l r =>
    l.rootTokens = S.filter (fun u ↦ !O (c.plug u)) ∧
    r.rootTokens = S.filter (fun u ↦ O (c.plug u)) ∧
    l.SatisfiesInvariant O C ∧
    r.SatisfiesInvariant O C

/-- Leaf characterization of `TokenDecisionTree.SatisfiesInvariant`. -/
@[simp]
theorem satisfiesInvariant_leaf_iff {T : Type*} [DecidableEq T] {O : List T → Bool}
    {C : Finset (Context T)} {S : Finset (List T)} :
    (TokenDecisionTree.leaf S).SatisfiesInvariant O C ↔ ConsistentOn O C S :=
  Iff.rfl

/-- Branch characterization of `TokenDecisionTree.SatisfiesInvariant`. -/
@[simp]
theorem satisfiesInvariant_branch_iff {T : Type*} [DecidableEq T] {O : List T → Bool}
    {C : Finset (Context T)} {c : Context T} {S : Finset (List T)}
    {l r : TokenDecisionTree T} :
    (TokenDecisionTree.branch c S l r).SatisfiesInvariant O C ↔
      l.rootTokens = S.filter (fun u ↦ !O (c.plug u)) ∧
      r.rootTokens = S.filter (fun u ↦ O (c.plug u)) ∧
      l.SatisfiesInvariant O C ∧
      r.SatisfiesInvariant O C :=
  Iff.rfl

@[simp]
theorem rootTokens_leaf {T : Type*} (S : Finset (List T)) :
    (TokenDecisionTree.leaf S).rootTokens = S :=
  rfl

@[simp]
theorem rootTokens_branch {T : Type*} (c : Context T) (S : Finset (List T))
    (l r : TokenDecisionTree T) :
    (TokenDecisionTree.branch c S l r).rootTokens = S :=
  rfl

@[simp]
theorem leaves_leaf {T : Type*} (S : Finset (List T)) :
    (TokenDecisionTree.leaf S).leaves = [S] :=
  rfl

@[simp]
theorem leaves_branch {T : Type*} (c : Context T) (S : Finset (List T))
    (l r : TokenDecisionTree T) :
    (TokenDecisionTree.branch c S l r).leaves = l.leaves ++ r.leaves :=
  rfl

@[simp]
theorem splitContexts_leaf {T : Type*} [DecidableEq T] (S : Finset (List T)) :
    (TokenDecisionTree.leaf S).splitContexts = ∅ :=
  rfl

@[simp]
theorem splitContexts_branch {T : Type*} [DecidableEq T] (c : Context T) (S : Finset (List T))
    (l r : TokenDecisionTree T) :
    (TokenDecisionTree.branch c S l r).splitContexts =
      insert c (l.splitContexts ∪ r.splitContexts) :=
  rfl

/-- Check whether `S` exhibits inconsistent behavior on some context in `C`, returning the first
distinguishing context (`CheckContexts(T.v, C)` in Algorithm 1, `main.tex:469`). -/
@[expose] def findDistinguishingContext {T : Type*}
    (O : List T → Bool) (C : List (Context T)) (S : Finset (List T)) : Option (Context T) :=
  C.find? fun c ↦
    (S.filter fun u ↦ O (c.plug u)).Nonempty ∧ (S.filter fun u ↦ !O (c.plug u)).Nonempty

theorem findDistinguishingContext_none_iff {T : Type*} [DecidableEq T]
    (O : List T → Bool) (C : List (Context T)) (S : Finset (List T)) :
    findDistinguishingContext O C S = none ↔ ConsistentOn O C.toFinset S := by
  simp only [findDistinguishingContext, List.find?_eq_none, decide_eq_true_eq, not_and_or,
    Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Bool.not_eq_true']
  constructor
  · intro h c hc u hu v hv
    have hc' := h c (List.mem_toFinset.mp hc)
    rcases hc' with hfalse | htrue
    · have hu0 : O (c.plug u) = false := by
        cases hval : O (c.plug u)
        · rfl
        · exact absurd hval (hfalse hu)
      have hv0 : O (c.plug v) = false := by
        cases hval : O (c.plug v)
        · rfl
        · exact absurd hval (hfalse hv)
      rw [hu0, hv0]
    · have hu1 : O (c.plug u) = true := by
        cases hval : O (c.plug u)
        · exact absurd hval (htrue hu)
        · rfl
      have hv1 : O (c.plug v) = true := by
        cases hval : O (c.plug v)
        · exact absurd hval (htrue hv)
        · rfl
      rw [hu1, hv1]
  · intro hcons c hc
    by_cases hpos : ∃ u ∈ S, O (c.plug u) = true
    · right
      rcases hpos with ⟨u₀, hu₀, htru⟩
      intro v hv hval
      rw [hcons c (List.mem_toFinset.mpr hc) v hv u₀ hu₀, htru] at hval
      exact Bool.noConfusion hval
    · left
      push Not at hpos
      intro v hv
      exact hpos v hv

theorem findDistinguishingContext_some {T : Type*}
    {O : List T → Bool} {C : List (Context T)} {S : Finset (List T)} {c : Context T}
    (h : findDistinguishingContext O C S = some c) :
    c ∈ C ∧
    (S.filter fun u ↦ O (c.plug u)).Nonempty ∧
    (S.filter fun u ↦ !O (c.plug u)).Nonempty := by
  simp only [findDistinguishingContext, List.find?_eq_some_iff_append] at h
  rcases h with ⟨hpred, xs, ys, hC, _⟩
  simp only [decide_eq_true_eq] at hpred
  refine ⟨?_, hpred.1, hpred.2⟩
  rw [hC]
  simp

private lemma card_filter_lt_of_complement_nonempty {α : Type*} (S : Finset α) (p : α → Bool)
    (hneg : (S.filter fun x ↦ !p x).Nonempty) :
    (S.filter fun x ↦ p x).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
  rcases hneg with ⟨x, hx⟩
  simp only [Finset.mem_filter, Bool.not_eq_true'] at hx
  exact ⟨x, hx.1, by simp [hx.2]⟩

/-- Recursively split a leaf token set `S` whenever a distinguishing context in `C` exists
(leaf branch of `UpdateNode` in Algorithm 1, `main.tex:467-479`). Terminates strictly by
`S.card`. -/
def refineLeaf {T : Type*} (O : List T → Bool) (C : List (Context T))
    (S : Finset (List T)) : TokenDecisionTree T :=
  match h : findDistinguishingContext O C S with
  | none => .leaf S
  | some c =>
    have hspec := findDistinguishingContext_some h
    have hlt_left : (S.filter fun u ↦ !O (c.plug u)).card < S.card := by
      have h1 := card_filter_lt_of_complement_nonempty S (fun u ↦ !O (c.plug u))
      have hpos : (S.filter fun u ↦ !(!O (c.plug u))).Nonempty := by
        simpa [Bool.not_not] using hspec.2.1
      exact h1 hpos
    have hlt_right : (S.filter fun u ↦ O (c.plug u)).card < S.card :=
      card_filter_lt_of_complement_nonempty S (fun u ↦ O (c.plug u)) hspec.2.2
    .branch c S
      (refineLeaf O C (S.filter fun u ↦ !O (c.plug u)))
      (refineLeaf O C (S.filter fun u ↦ O (c.plug u)))
termination_by S.card

/-- **Algorithm 1 (`UpdateNode`, `main.tex:466-480`)**: update decision tree `t` with updated token
set `S`, splitting inconsistent leaves on a distinguishing context from `C` and routing tokens
through existing internal splits using `S \ right` (correcting the `V \ T.r.v` typo at
`main.tex:477`). -/
def updateNode {T : Type*} (O : List T → Bool) (C : List (Context T)) :
    TokenDecisionTree T → Finset (List T) → TokenDecisionTree T
  | .leaf _, S => refineLeaf O C S
  | .branch c _ l r, S =>
    .branch c S
      (updateNode O C l (S.filter fun u ↦ !O (c.plug u)))
      (updateNode O C r (S.filter fun u ↦ O (c.plug u)))

/-- **Algorithm 1 (`ClassifyToken`, `main.tex:460-464`)**: insert token `v` into decision tree `t`
and update all affected nodes to restore the decision-tree invariants. -/
def classifyToken {T : Type*} [DecidableEq T] (O : List T → Bool) (C : List (Context T))
    (t : TokenDecisionTree T) (v : List T) : TokenDecisionTree T :=
  updateNode O C t (insert v t.rootTokens)

theorem refineLeaf_rootTokens {T : Type*} (O : List T → Bool)
    (C : List (Context T)) (S : Finset (List T)) :
    (refineLeaf O C S).rootTokens = S := by
  unfold refineLeaf
  split <;> rfl

theorem updateNode_rootTokens {T : Type*} (O : List T → Bool)
    (C : List (Context T)) (t : TokenDecisionTree T) (S : Finset (List T)) :
    (updateNode O C t S).rootTokens = S := by
  cases t with
  | leaf _ => exact refineLeaf_rootTokens O C S
  | branch _ _ _ _ => rfl

/-- `classifyToken` records exactly `insert v t.rootTokens` at the root (`main.tex:461`). -/
theorem classifyToken_rootTokens {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) (t : TokenDecisionTree T) (v : List T) :
    (classifyToken O C t v).rootTokens = insert v t.rootTokens :=
  updateNode_rootTokens O C t (insert v t.rootTokens)

theorem refineLeaf_satisfiesInvariant {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) :
    ∀ S : Finset (List T), (refineLeaf O C S).SatisfiesInvariant O C.toFinset := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    unfold refineLeaf
    split
    · rename_i h
      exact (findDistinguishingContext_none_iff O C S).mp h
    · rename_i c h
      have hspec := findDistinguishingContext_some h
      have hlt_l : (S.filter fun u ↦ !O (c.plug u)).card < n := by
        rw [← hn]
        have h1 := card_filter_lt_of_complement_nonempty S (fun u ↦ !O (c.plug u))
        have hpos : (S.filter fun u ↦ !(!O (c.plug u))).Nonempty := by
          simpa [Bool.not_not] using hspec.2.1
        exact h1 hpos
      have hlt_r : (S.filter fun u ↦ O (c.plug u)).card < n := by
        rw [← hn]
        exact card_filter_lt_of_complement_nonempty S (fun u ↦ O (c.plug u)) hspec.2.2
      exact ⟨refineLeaf_rootTokens O C _, refineLeaf_rootTokens O C _,
        ih _ hlt_l _ rfl, ih _ hlt_r _ rfl⟩

theorem updateNode_satisfiesInvariant {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) :
    ∀ (t : TokenDecisionTree T) (S : Finset (List T)),
      (updateNode O C t S).SatisfiesInvariant O C.toFinset
  | .leaf _, S => refineLeaf_satisfiesInvariant O C S
  | .branch _ _ l r, _ =>
    ⟨updateNode_rootTokens O C l _, updateNode_rootTokens O C r _,
      updateNode_satisfiesInvariant O C l _, updateNode_satisfiesInvariant O C r _⟩

/-- **Algorithm 1 Correctness (`main.tex:439-440,454-482`)**: After running `classifyToken`, the
resulting decision tree satisfies both required invariants (leaf consistency on `C` and internal
left/right context routing). -/
theorem classifyToken_satisfiesInvariant {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) (t : TokenDecisionTree T) (v : List T) :
    (classifyToken O C t v).SatisfiesInvariant O C.toFinset :=
  updateNode_satisfiesInvariant O C t (insert v t.rootTokens)

theorem refineLeaf_splitContexts_subset {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) :
    ∀ S : Finset (List T), (refineLeaf O C S).splitContexts ⊆ C.toFinset := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    unfold refineLeaf
    split
    · simp
    · rename_i c h
      have hspec := findDistinguishingContext_some h
      have hlt_l : (S.filter fun u ↦ !O (c.plug u)).card < n := by
        rw [← hn]
        have h1 := card_filter_lt_of_complement_nonempty S (fun u ↦ !O (c.plug u))
        have hpos : (S.filter fun u ↦ !(!O (c.plug u))).Nonempty := by
          simpa [Bool.not_not] using hspec.2.1
        exact h1 hpos
      have hlt_r : (S.filter fun u ↦ O (c.plug u)).card < n := by
        rw [← hn]
        exact card_filter_lt_of_complement_nonempty S (fun u ↦ O (c.plug u)) hspec.2.2
      simp only [splitContexts_branch, Finset.insert_subset_iff, Finset.union_subset_iff]
      exact ⟨List.mem_toFinset.mpr hspec.1, ih _ hlt_l _ rfl, ih _ hlt_r _ rfl⟩

theorem updateNode_splitContexts_subset {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) :
    ∀ (t : TokenDecisionTree T) (S : Finset (List T)),
      t.splitContexts ⊆ C.toFinset → (updateNode O C t S).splitContexts ⊆ C.toFinset
  | .leaf _, S, _ => refineLeaf_splitContexts_subset O C S
  | .branch c _ l r, S, hsub => by
    simp only [updateNode, splitContexts_branch, Finset.insert_subset_iff,
      Finset.union_subset_iff] at hsub ⊢
    exact ⟨hsub.1, updateNode_splitContexts_subset O C l _ hsub.2.1,
      updateNode_splitContexts_subset O C r _ hsub.2.2⟩

/-- All internal splitting contexts remain within `C` after `classifyToken`. -/
theorem classifyToken_splitContexts_subset {T : Type*} [DecidableEq T] (O : List T → Bool)
    (C : List (Context T)) (t : TokenDecisionTree T) (v : List T)
    (hsub : t.splitContexts ⊆ C.toFinset) :
    (classifyToken O C t v).splitContexts ⊆ C.toFinset :=
  updateNode_splitContexts_subset O C t (insert v t.rootTokens) hsub

/-- Every internal node in a tree satisfying `SatisfiesInvariant` routes rejected tokens to the
left child and accepted tokens to the right child (`main.tex:440`). -/
theorem branch_children_sound {T : Type*} [DecidableEq T] {O : List T → Bool}
    {C : Finset (Context T)} {c : Context T} {S : Finset (List T)} {l r : TokenDecisionTree T}
    (hinv : (TokenDecisionTree.branch c S l r).SatisfiesInvariant O C) :
    (∀ u ∈ l.rootTokens, O (c.plug u) = false) ∧
    (∀ u ∈ r.rootTokens, O (c.plug u) = true) := by
  rcases hinv with ⟨hl, hr, _, _⟩
  constructor
  · intro u hu
    rw [hl, Finset.mem_filter] at hu
    simpa using hu.2
  · intro u hu
    rw [hr, Finset.mem_filter] at hu
    exact hu.2

/-- For any tree satisfying `SatisfiesInvariant`, the union of all leaf token sets equals the
root token set, and every token in a leaf belongs to the root. -/
theorem mem_rootTokens_iff_exists_leaf {T : Type*} [DecidableEq T] {O : List T → Bool}
    {C : Finset (Context T)} :
    ∀ {t : TokenDecisionTree T}, t.SatisfiesInvariant O C →
      ∀ u : List T, u ∈ t.rootTokens ↔ ∃ L ∈ t.leaves, u ∈ L
  | .leaf S, _, u => by simp
  | .branch c S l r, hinv, u => by
    rcases hinv with ⟨hl, hr, hinv_l, hinv_r⟩
    simp only [rootTokens_branch, leaves_branch, List.mem_append]
    constructor
    · intro hu
      cases hval : O (c.plug u) with
      | false =>
        have hul : u ∈ l.rootTokens := by rw [hl, Finset.mem_filter]; exact ⟨hu, by simp [hval]⟩
        rcases (mem_rootTokens_iff_exists_leaf hinv_l u).mp hul with ⟨L, hL, huL⟩
        exact ⟨L, Or.inl hL, huL⟩
      | true =>
        have hur : u ∈ r.rootTokens := by rw [hr, Finset.mem_filter]; exact ⟨hu, hval⟩
        rcases (mem_rootTokens_iff_exists_leaf hinv_r u).mp hur with ⟨L, hL, huL⟩
        exact ⟨L, Or.inr hL, huL⟩
    · rintro ⟨L, hL | hL, huL⟩
      · have hul := (mem_rootTokens_iff_exists_leaf hinv_l u).mpr ⟨L, hL, huL⟩
        rw [hl, Finset.mem_filter] at hul
        exact hul.1
      · have hur := (mem_rootTokens_iff_exists_leaf hinv_r u).mpr ⟨L, hL, huL⟩
        rw [hr, Finset.mem_filter] at hur
        exact hur.1

/-- Distinct leaves in a valid decision tree contain disjoint token sets. -/
theorem leaves_pairwise_disjoint {T : Type*} [DecidableEq T] {O : List T → Bool}
    {C : Finset (Context T)} :
    ∀ {t : TokenDecisionTree T}, t.SatisfiesInvariant O C →
      t.leaves.Pairwise Disjoint
  | .leaf S, _ => by simp
  | .branch c S l r, hinv => by
    rcases hinv with ⟨hl, hr, hinv_l, hinv_r⟩
    simp only [leaves_branch, List.pairwise_append]
    refine ⟨leaves_pairwise_disjoint hinv_l, leaves_pairwise_disjoint hinv_r, ?_⟩
    intro L₁ hL₁ L₂ hL₂
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hul := (mem_rootTokens_iff_exists_leaf hinv_l u).mpr ⟨L₁, hL₁, hu₁⟩
    have hur := (mem_rootTokens_iff_exists_leaf hinv_r u).mpr ⟨L₂, hL₂, hu₂⟩
    rw [hl, Finset.mem_filter] at hul
    rw [hr, Finset.mem_filter] at hur
    simp [hur.2] at hul

/-- **Exact Contextual Equivalence Partition (`main.tex:323,439-440,484`)**: In any valid decision
tree whose internal split contexts lie in `C`, two tokens `u, v ∈ t.rootTokens` fall into the same
leaf iff they exhibit identical oracle behavior on every context `c ∈ C`. -/
theorem same_leaf_iff_context_equiv {T : Type*} [DecidableEq T] {O : List T → Bool}
    {C : Finset (Context T)} :
    ∀ {t : TokenDecisionTree T},
      t.SatisfiesInvariant O C → t.splitContexts ⊆ C →
      ∀ u ∈ t.rootTokens, ∀ v ∈ t.rootTokens,
        (∃ L ∈ t.leaves, u ∈ L ∧ v ∈ L) ↔ (∀ c ∈ C, O (c.plug u) = O (c.plug v))
  | .leaf S, hinv, _, u, hu, v, hv => by
    simp only [leaves_leaf, List.mem_singleton, exists_eq_left, rootTokens_leaf] at hu hv ⊢
    exact ⟨fun _ c hc ↦ hinv c hc u hu v hv, fun _ ↦ ⟨hu, hv⟩⟩
  | .branch c S l r, hinv, hsub, u, hu, v, hv => by
    rcases hinv with ⟨hl, hr, hinv_l, hinv_r⟩
    simp only [splitContexts_branch, Finset.insert_subset_iff, Finset.union_subset_iff] at hsub
    simp only [rootTokens_branch, leaves_branch, List.mem_append] at hu hv ⊢
    constructor
    · rintro ⟨L, hL | hL, huL, hvL⟩
      · have hul := (mem_rootTokens_iff_exists_leaf hinv_l u).mpr ⟨L, hL, huL⟩
        have hvl := (mem_rootTokens_iff_exists_leaf hinv_l v).mpr ⟨L, hL, hvL⟩
        exact (same_leaf_iff_context_equiv hinv_l hsub.2.1 u hul v hvl).mp ⟨L, hL, huL, hvL⟩
      · have hur := (mem_rootTokens_iff_exists_leaf hinv_r u).mpr ⟨L, hL, huL⟩
        have hvr := (mem_rootTokens_iff_exists_leaf hinv_r v).mpr ⟨L, hL, hvL⟩
        exact (same_leaf_iff_context_equiv hinv_r hsub.2.2 u hur v hvr).mp ⟨L, hL, huL, hvL⟩
    · intro heq
      have hc_eq : O (c.plug u) = O (c.plug v) := heq c hsub.1
      cases hval : O (c.plug u) with
      | false =>
        have hul : u ∈ l.rootTokens := by rw [hl, Finset.mem_filter]; exact ⟨hu, by simp [hval]⟩
        have hvl : v ∈ l.rootTokens := by
          rw [hl, Finset.mem_filter]
          exact ⟨hv, by simp [← hc_eq, hval]⟩
        rcases (same_leaf_iff_context_equiv hinv_l hsub.2.1 u hul v hvl).mpr heq with
          ⟨L, hL, huL, hvL⟩
        exact ⟨L, Or.inl hL, huL, hvL⟩
      | true =>
        have hur : u ∈ r.rootTokens := by rw [hr, Finset.mem_filter]; exact ⟨hu, hval⟩
        have hvr : v ∈ r.rootTokens := by
          rw [hr, Finset.mem_filter]
          exact ⟨hv, by rw [← hc_eq, hval]⟩
        rcases (same_leaf_iff_context_equiv hinv_r hsub.2.2 u hur v hvr).mpr heq with
          ⟨L, hL, huL, hvL⟩
        exact ⟨L, Or.inr hL, huL, hvL⟩

end TokenDecisionTree

/-- **Formalization Note Witness (Algorithm 1, `main.tex:477`)**: Literally computing
`T.l.v ← {V} \ T.r.v` instead of `T.v \ T.r.v` when inserting a new token `V` into a node whose
token set `T.v` already contains a rejected token `old ≠ V` drops `old` from `T.l.v`, violating
token preservation (`T.l.v ∪ T.r.v = T.v`). -/
theorem alg1_line477_literal_drops_tokens :
    let O : List Char → Bool := fun w ↦ w == ['a']
    let c : Context Char := Context.empty
    let V : List Char := ['b']
    let old : List Char := ['c']
    let Tv : Finset (List Char) := {['a'], old, V}
    let Tr : Finset (List Char) := Tv.filter (fun u ↦ O (c.plug u))
    let Tl_literal : Finset (List Char) := ({V} : Finset (List Char)) \ Tr
    let Tl_repaired : Finset (List Char) := Tv \ Tr
    old ∉ Tl_literal ∧ old ∈ Tl_repaired ∧ Tl_literal ∪ Tr ≠ Tv ∧ Tl_repaired ∪ Tr = Tv := by
  decide

end TokenClassification

section CharacterGeneralization

/-- **Token Oracle `G(x, C)` (`main.tex:518`)**: A string `x` belongs to the lexical class
determined by leaf token set `S` and root-to-leaf contexts `C` iff `x` behaves consistently with
every string `s ∈ S` across every context `c ∈ C`. -/
def tokenOracle {T : Type*} (O : List T → Bool) (S : Finset (List T))
    (C : Finset (Context T)) (x : List T) : Prop :=
  ∀ c ∈ C, ∀ s ∈ S, O (c.plug x) = O (c.plug s)

/-- Semantic characterization of `tokenOracle`. -/
theorem tokenOracle_iff {T : Type*} {O : List T → Bool} {S : Finset (List T)}
    {C : Finset (Context T)} {x : List T} :
    tokenOracle O S C x ↔ ∀ c ∈ C, ∀ s ∈ S, O (c.plug x) = O (c.plug s) :=
  Iff.rfl

/-- When leaf set `S` is consistent on `C` and contains a representative `s₀ ∈ S`, the token
oracle reduces to comparing `x` against `s₀` alone (`main.tex:516-518`). -/
theorem tokenOracle_iff_representative {T : Type*} {O : List T → Bool} {S : Finset (List T)}
    {C : Finset (Context T)} (hcons : ConsistentOn O C S) {s₀ : List T} (hs₀ : s₀ ∈ S)
    (x : List T) :
    tokenOracle O S C x ↔ ∀ c ∈ C, O (c.plug x) = O (c.plug s₀) := by
  constructor
  · intro h c hc
    exact h c hc s₀ hs₀
  · intro h c hc s hs
    rw [h c hc, hcons c hc s₀ hs₀ s hs]

/-- Every seed token `s ∈ S` of a consistent leaf satisfies its own token oracle
(`main.tex:516-518`). -/
theorem tokenOracle_of_mem {T : Type*} {O : List T → Bool} {S : Finset (List T)}
    {C : Finset (Context T)} (hcons : ConsistentOn O C S) {s : List T} (hs : s ∈ S) :
    tokenOracle O S C s :=
  fun c hc s' hs' ↦ hcons c hc s hs s' hs'

/-- **Approximate Equivalence Query Oracle `H(X)` (`main.tex:518`)**: A hypothesis language `L_hyp`
passes approximate equivalence checking against leaf seeds `S`, contexts `C`, and sampled probes
`samples` iff all seed strings `S` lie in `L_hyp` and all accepted samples satisfy `tokenOracle`. -/
def ApproxEquivAccepted {T : Type*} (O : List T → Bool) (S : Finset (List T))
    (C : Finset (Context T)) (samples : Finset (List T)) (L_hyp : Language T) : Prop :=
  (∀ s ∈ S, s ∈ L_hyp) ∧ (∀ x ∈ samples, x ∈ L_hyp → tokenOracle O S C x)

/-- Semantic characterization of `ApproxEquivAccepted`. -/
theorem approxEquivAccepted_iff {T : Type*} {O : List T → Bool} {S : Finset (List T)}
    {C : Finset (Context T)} {samples : Finset (List T)} {L_hyp : Language T} :
    ApproxEquivAccepted O S C samples L_hyp ↔
      (∀ s ∈ S, s ∈ L_hyp) ∧ (∀ x ∈ samples, x ∈ L_hyp → tokenOracle O S C x) :=
  Iff.rfl

/-- Every finite-state deterministic automaton (`Cslib.Automata.DA.FinAcc`) inferred by character-
level generalization recognizes a regular language in `Cslib` (`main.tex:488,518-522`). -/
theorem lexicalDFA_isRegular {T : Type*} {State : Type} [Finite State]
    (dfa : Cslib.Automata.DA.FinAcc State T) :
    Language.IsRegular (Cslib.Automata.Acceptor.language dfa) :=
  Cslib.Language.IsRegular.iff_dfa.mpr ⟨State, inferInstance, dfa, rfl⟩

/-- If an inferred lexical DFA passes `ApproxEquivAccepted`, its recognized language is regular
and covers every observed token in the leaf class `S` (`main.tex:518-522`). -/
theorem lexicalDFA_covers_seeds_and_regular {T : Type*} {State : Type} [Finite State]
    {O : List T → Bool} {S : Finset (List T)} {C : Finset (Context T)}
    {samples : Finset (List T)} (dfa : Cslib.Automata.DA.FinAcc State T)
    (hacc : ApproxEquivAccepted O S C samples (Cslib.Automata.Acceptor.language dfa)) :
    Language.IsRegular (Cslib.Automata.Acceptor.language dfa) ∧
      ∀ s ∈ S, s ∈ Cslib.Automata.Acceptor.language dfa :=
  ⟨lexicalDFA_isRegular dfa, hacc.1⟩

/-- **Lexical Validation Counterexample Property (`main.tex:523-545`)**: If replacing a token `u`
by an allegedly equivalent token `v` in a valid example `c.plug u` produces a string rejected by
the oracle `O`, then `u` and `v` are NOT behaviorally equivalent once context `c` is included. -/
theorem lexical_validation_separates_tokens {T : Type*} [DecidableEq T]
    {O : List T → Bool} {C : Finset (Context T)} {c : Context T} {u v : List T}
    (hu : O (c.plug u) = true) (hv : O (c.plug v) = false) :
    ¬ ConsistentOn O (insert c C) ({u, v} : Finset (List T)) := by
  intro hcons
  have heq := hcons c (Finset.mem_insert_self c C) u (Finset.mem_insert_self u _) v
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  rw [hu, hv] at heq
  exact Bool.noConfusion heq

end CharacterGeneralization

end Papers.arxiv_2601_12385
