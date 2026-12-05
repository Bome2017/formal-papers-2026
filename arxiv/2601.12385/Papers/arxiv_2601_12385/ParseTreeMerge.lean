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

public import Papers.arxiv_2601_12385.Defs

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Tactic.Linarith

/-!
# Parse-Tree Bubble Merging and CFG Language Monotonicity (`arXiv:2601.12385`, Section 3.3)

This module formalizes the elementary parse-tree transformations used by bubble merging in
Section 3.3 (`main.tex:676-733`):

- **Span wrapping** (`ParseTree.wrapAt`, `wrapForestSpan`): wraps a contiguous sibling slice
  `[lo, hi)` at a given path into a nonterminal node `X`, preserving tree yields and roots,
  updating `forestSubstrings`/`forestContexts`/`forestNonterminals` cleanly, and monotonically
  expanding `(toGrammar start F).language` (`wrapForestSpan_language_mono`).
- **Nonterminal renaming** (`ParseTree.renameNT`, `renameForestNT`): merges an existing
  nonterminal `y ≠ start` into `X`, preserving yields and roots and monotonically expanding
  `(toGrammar start F).language` (`renameForestNT_language_mono`).
- **Realized multi-bubble merges** (`MergeOp`, `applyMergeOps`, `RealizesMerge`): chains
  elementary wraps and renames to merge arbitrary laminar bubble cliques into a shared nonterminal
  while tracking exact substring/context bounds (`RealizesMerge.substrings_contexts_bound`) and
  CFG language monotonicity (`RealizesMerge.language_mono`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section TreeTransformations

namespace ParseTree

/-- Replace a contiguous child slice `[lo, hi)` of `cs` with a single node `.node X slice`. -/
@[expose] def wrapSlice {T NT : Type*} (cs : List (ParseTree T NT))
    (lo hi : ℕ) (X : NT) : List (ParseTree T NT) :=
  cs.take lo ++ [.node X ((cs.drop lo).take (hi - lo))] ++ cs.drop hi

/-- Yield of the contiguous sibling slice `[lo, hi)` at `path` inside tree `t`. -/
@[expose] def spanYield {T NT : Type*} :
    ParseTree T NT → List ℕ → ℕ → ℕ → Option (List T)
  | .leaf _, _, _, _ => none
  | .node _ cs, [], lo, hi =>
    if lo < hi ∧ hi ≤ cs.length then
      some (yieldList ((cs.drop lo).take (hi - lo)))
    else none
  | .node _ cs, k :: rest, lo, hi =>
    match cs[k]? with
    | some child => spanYield child rest lo hi
    | none => none

/-- Terminal context of the contiguous sibling slice `[lo, hi)` at `path` inside tree `t`,
relative to outer context `outer`. -/
@[expose] def spanContext {T NT : Type*} :
    ParseTree T NT → Context T → List ℕ → ℕ → ℕ → Option (Context T)
  | .leaf _, _, _, _, _ => none
  | .node _ cs, outer, [], lo, hi =>
    if lo < hi ∧ hi ≤ cs.length then
      some (outer.shift (yieldList (cs.take lo)) (yieldList (cs.drop hi)))
    else none
  | .node _ cs, outer, k :: rest, lo, hi =>
    match cs[k]? with
    | some child =>
      spanContext child
        (outer.shift (yieldList (cs.take k)) (yieldList (cs.drop (k + 1))))
        rest lo hi
    | none => none

/-- Wrap the contiguous sibling slice `[lo, hi)` at `path` inside tree `t` into a new internal
node labeled `X`. Returns `none` if `path` or `[lo, hi)` is out of bounds. -/
@[expose] def wrapAt {T NT : Type*} :
    ParseTree T NT → List ℕ → ℕ → ℕ → NT → Option (ParseTree T NT)
  | .leaf _, _, _, _, _ => none
  | .node p cs, [], lo, hi, X =>
    if lo < hi ∧ hi ≤ cs.length then
      some (.node p (wrapSlice cs lo hi X))
    else none
  | .node p cs, k :: rest, lo, hi, X =>
    match cs[k]? with
    | some child =>
      match wrapAt child rest lo hi X with
      | some child' => some (.node p (cs.set k child'))
      | none => none
    | none => none

private lemma list_split_three {α : Type*} (cs : List α) {lo hi : ℕ} (hlo : lo ≤ hi) :
    cs = cs.take lo ++ (cs.drop lo).take (hi - lo) ++ cs.drop hi := by
  rw [List.append_assoc]
  have hdrop : cs.drop hi = (cs.drop lo).drop (hi - lo) := by
    rw [List.drop_drop, Nat.add_sub_of_le hlo]
  rw [hdrop, List.take_append_drop, List.take_append_drop]

private lemma list_split_at_getElem {α : Type*} (cs : List α) {k : ℕ} {c : α}
    (hk : cs[k]? = some c) :
    cs = cs.take k ++ [c] ++ cs.drop (k + 1) := by
  have hlt : k < cs.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hk
    simp at hk
  have hc : cs[k] = c := by
    rw [List.getElem?_eq_getElem hlt] at hk
    exact Option.some.inj hk
  rw [← hc]
  simp

private lemma list_set_eq_split {α : Type*} (cs : List α) {k : ℕ} {c' : α} (hlt : k < cs.length) :
    cs.set k c' = cs.take k ++ [c'] ++ cs.drop (k + 1) := by
  simp only [List.set_eq_take_append_cons_drop, hlt, ↓reduceIte, List.cons_append,
    List.append_assoc, List.nil_append]

theorem wrapAt_rootSymbol {T NT : Type*} :
    ∀ {t t' : ParseTree T NT} {path : List ℕ} {lo hi : ℕ} {X : NT},
      t.wrapAt path lo hi X = some t' → t'.rootSymbol = t.rootSymbol
  | .leaf _, _, _, _, _, _, h => by simp [wrapAt] at h
  | .node p cs, t', [], lo, hi, X, h => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    rfl
  | .node p cs, t', k :: rest, lo, hi, X, h => by
    simp only [wrapAt] at h
    cases hget : cs[k]? with
    | none => simp [hget] at h
    | some child =>
      simp only [hget] at h
      cases hwrap : wrapAt child rest lo hi X with
      | none => simp [hwrap] at h
      | some child' =>
        simp only [hwrap, Option.some.injEq] at h
        subst h
        rfl

theorem wrapAt_yield {T NT : Type*} :
    ∀ {t t' : ParseTree T NT} {path : List ℕ} {lo hi : ℕ} {X : NT},
      t.wrapAt path lo hi X = some t' → t'.yield = t.yield
  | .leaf _, _, _, _, _, _, h => by simp [wrapAt] at h
  | .node p cs, t', [], lo, hi, X, h => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [yield_node, wrapSlice, yieldList_append, yieldList_cons, yieldList_nil,
      List.append_nil]
    conv_rhs => rw [list_split_three cs (le_of_lt hcond.1)]
    simp [yieldList_append]
  | .node p cs, t', k :: rest, lo, hi, X, h => by
    simp only [wrapAt] at h
    cases hget : cs[k]? with
    | none => simp [hget] at h
    | some child =>
      simp only [hget] at h
      cases hwrap : wrapAt child rest lo hi X with
      | none => simp [hwrap] at h
      | some child' =>
        simp only [hwrap, Option.some.injEq] at h
        subst h
        have hlt : k < cs.length := by
          by_contra hn
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hget
          simp at hget
        have hsplit := list_split_at_getElem cs hget
        have hset := list_set_eq_split cs (c' := child') hlt
        simp only [yield_node]
        rw [hset]
        conv_rhs => rw [hsplit]
        simp [yieldList_append, wrapAt_yield hwrap]

theorem wrapAt_spanYield_and_context {T NT : Type*} :
    ∀ {t t' : ParseTree T NT} {outer : Context T} {path : List ℕ} {lo hi : ℕ} {X : NT},
      t.wrapAt path lo hi X = some t' →
      ∃ u c,
        t.spanYield path lo hi = some u ∧
        t.spanContext outer path lo hi = some c ∧
        c.plug u = outer.plug t.yield
  | .leaf _, _, _, _, _, _, _, h => by simp [wrapAt] at h
  | .node p cs, t', outer, [], lo, hi, X, h => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    refine ⟨yieldList ((cs.drop lo).take (hi - lo)),
      outer.shift (yieldList (cs.take lo)) (yieldList (cs.drop hi)), ?_, ?_, ?_⟩
    · simp [spanYield, hcond]
    · simp [spanContext, hcond]
    · simp only [Context.shift_plug, yield_node]
      congr 1
      conv_rhs => rw [list_split_three cs (le_of_lt hcond.1)]
      simp [yieldList_append]
  | .node p cs, t', outer, k :: rest, lo, hi, X, h => by
    simp only [wrapAt] at h
    cases hget : cs[k]? with
    | none => simp [hget] at h
    | some child =>
      simp only [hget] at h
      cases hwrap : wrapAt child rest lo hi X with
      | none => simp [hwrap] at h
      | some child' =>
        simp only [hwrap, Option.some.injEq] at h
        obtain ⟨u, c, hy, hc, hplug⟩ :=
          wrapAt_spanYield_and_context
            (outer := outer.shift (yieldList (cs.take k)) (yieldList (cs.drop (k + 1)))) hwrap
        refine ⟨u, c, ?_, ?_, ?_⟩
        · simp [spanYield, hget, hy]
        · simp [spanContext, hget, hc]
        · rw [hplug, Context.shift_plug]
          congr 1
          simp only [yield_node]
          conv_rhs => rw [list_split_at_getElem cs hget]
          simp [yieldList_append]

theorem wrapAt_nonterminals {T NT : Type*} [DecidableEq NT] :
    ∀ {t t' : ParseTree T NT} {path : List ℕ} {lo hi : ℕ} {X : NT},
      t.wrapAt path lo hi X = some t' →
      t'.nonterminals = insert X t.nonterminals
  | .leaf _, _, _, _, _, _, h => by simp [wrapAt] at h
  | .node p cs, t', [], lo, hi, X, h => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [nonterminals_node, wrapSlice, nonterminalsList_append, nonterminalsList_cons,
      nonterminalsList_nil, Finset.union_empty]
    conv_rhs => rw [list_split_three cs (le_of_lt hcond.1)]
    simp only [nonterminalsList_append]
    ext z
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto
  | .node p cs, t', k :: rest, lo, hi, X, h => by
    simp only [wrapAt] at h
    cases hget : cs[k]? with
    | none => simp [hget] at h
    | some child =>
      simp only [hget] at h
      cases hwrap : wrapAt child rest lo hi X with
      | none => simp [hwrap] at h
      | some child' =>
        simp only [hwrap, Option.some.injEq] at h
        subst h
        have hlt : k < cs.length := by
          by_contra hn
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hget
          simp at hget
        have ih := wrapAt_nonterminals hwrap
        simp only [nonterminals_node]
        rw [list_set_eq_split cs (c' := child') hlt]
        conv_rhs => rw [list_split_at_getElem cs hget]
        simp only [nonterminalsList_append, nonterminalsList_cons, nonterminalsList_nil,
          Finset.union_empty, ih]
        ext z
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto

private lemma wrapAt_cons_eq_some {T NT : Type*} {p : NT} {cs : List (ParseTree T NT)}
    {t' : ParseTree T NT} {k : ℕ} {rest : List ℕ} {lo hi : ℕ} {X : NT}
    (h : (ParseTree.node p cs).wrapAt (k :: rest) lo hi X = some t') :
    ∃ (child child' : ParseTree T NT),
      k < cs.length ∧
      cs[k]? = some child ∧
      child.wrapAt rest lo hi X = some child' ∧
      t' = .node p (cs.set k child') := by
  simp only [wrapAt] at h
  cases hget : cs[k]? with
  | none => simp [hget] at h
  | some child =>
    simp only [hget] at h
    cases hwrap : wrapAt child rest lo hi X with
    | none => simp [hwrap] at h
    | some child' =>
      simp only [hwrap, Option.some.injEq] at h
      have hlt : k < cs.length := by
        by_contra hn
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hget
        simp at hget
      exact ⟨child, child', hlt, rfl, hwrap, h.symm⟩

theorem wrapAt_substringsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
    ∀ {t t' : ParseTree T NT} {path : List ℕ} {lo hi : ℕ} {X y : NT} {u : List T},
      t.wrapAt path lo hi X = some t' →
      t.spanYield path lo hi = some u →
      t'.substringsOf y = (if X = y then {u} else ∅) ∪ t.substringsOf y
  | .leaf _, _, _, _, _, _, _, _, h, _ => by simp [wrapAt] at h
  | .node p cs, t', [], lo, hi, X, y, u, h, hy => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [spanYield, hcond, and_self, ↓reduceIte, Option.some.injEq] at hy
    subst hy
    set pre := cs.take lo
    set mid := (cs.drop lo).take (hi - lo)
    set suf := cs.drop hi
    have hcs : cs = pre ++ mid ++ suf := list_split_three cs (le_of_lt hcond.1)
    have hy_eq : yieldList (wrapSlice cs lo hi X) = yieldList cs := by
      simp only [wrapSlice, yieldList_append, yieldList_cons, yieldList_nil, List.append_nil,
        yield_node]
      conv_rhs => rw [hcs]
      simp [yieldList_append, pre, mid, suf]
    have hsub_cs : substringsOfList y cs =
        substringsOfList y pre ∪ substringsOfList y mid ∪ substringsOfList y suf := by
      conv_lhs => rw [hcs]
      simp [substringsOfList_append]
    have hsub_wrap :
        substringsOfList y (wrapSlice cs lo hi X) =
          (if X = y then {yieldList mid} else ∅) ∪ substringsOfList y cs := by
      rw [hsub_cs]
      simp only [wrapSlice, substringsOfList_append, substringsOfList_cons, substringsOfList_nil,
        Finset.union_empty, substringsOf_node]
      ext w
      simp only [Finset.mem_union]
      tauto
    simp only [substringsOf_node, hy_eq, hsub_wrap]
    ext w
    simp only [Finset.mem_union]
    tauto
  | .node p cs, t', k :: rest, lo, hi, X, y, u, h, hy => by
    rcases wrapAt_cons_eq_some h with ⟨child, child', hlt, hget, hwrap, rfl⟩
    simp only [spanYield, hget] at hy
    set pre := cs.take k
    set suf := cs.drop (k + 1)
    have hcs : cs = pre ++ [child] ++ suf := list_split_at_getElem cs hget
    have hset : cs.set k child' = pre ++ [child'] ++ suf := list_set_eq_split cs hlt
    have hy_eq : yieldList (cs.set k child') = yieldList cs := by
      rw [hset]
      conv_rhs => rw [hcs]
      simp [yieldList_append, wrapAt_yield hwrap]
    have hsub_cs : substringsOfList y cs =
        substringsOfList y pre ∪ child.substringsOf y ∪ substringsOfList y suf := by
      conv_lhs => rw [hcs]
      simp [substringsOfList_append]
    have hsub_set : substringsOfList y (cs.set k child') =
        substringsOfList y pre ∪ child'.substringsOf y ∪ substringsOfList y suf := by
      rw [hset]
      simp [substringsOfList_append]
    have ih := wrapAt_substringsOf (y := y) hwrap hy
    simp only [substringsOf_node, hy_eq, hsub_set, hsub_cs, ih]
    ext w
    simp only [Finset.mem_union]
    tauto

theorem wrapAt_contextsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] :
    ∀ {t t' : ParseTree T NT} {outer c : Context T} {path : List ℕ} {lo hi : ℕ} {X y : NT},
      t.wrapAt path lo hi X = some t' →
      t.spanContext outer path lo hi = some c →
      t'.contextsOf y outer = (if X = y then {c} else ∅) ∪ t.contextsOf y outer
  | .leaf _, _, _, _, _, _, _, _, _, h, _ => by simp [wrapAt] at h
  | .node p cs, t', outer, c, [], lo, hi, X, y, h, hc => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [spanContext, hcond, and_self, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    set pre := cs.take lo
    set mid := (cs.drop lo).take (hi - lo)
    set suf := cs.drop hi
    have hcs : cs = pre ++ mid ++ suf := list_split_three cs (le_of_lt hcond.1)
    simp only [contextsOf_node, wrapSlice]
    change (if p = y then {outer} else ∅) ∪
        contextsOfList y outer [] (pre ++ [.node X mid] ++ suf) =
      (if X = y then {outer.shift (yieldList pre) (yieldList suf)} else ∅) ∪
        ((if p = y then {outer} else ∅) ∪ contextsOfList y outer [] cs)
    have hmid_eq :
        contextsOfList y outer [] (pre ++ [.node X mid] ++ suf) =
          (if X = y then {outer.shift (yieldList pre) (yieldList suf)} else ∅) ∪
            contextsOfList y outer [] (pre ++ mid ++ suf) := by
      rw [contextsOfList_append, contextsOfList_append, contextsOfList_append,
        contextsOfList_append]
      simp only [List.nil_append, contextsOfList_cons, contextsOfList_nil, Finset.union_empty,
        contextsOf_node, yieldList_append, yieldList_cons, yieldList_nil, List.append_nil,
        yield_node]
      have hshift1 :
          (outer.shift [] (yieldList suf)).shift (yieldList pre) [] =
            outer.shift (yieldList pre) (yieldList suf) := by
        simp [Context.shift_shift]
      have hshift2 :
          contextsOfList y (outer.shift (yieldList pre) (yieldList suf)) [] mid =
            contextsOfList y (outer.shift [] (yieldList suf)) (yieldList pre) mid := by
        rw [contextsOfList_shift_left, List.append_nil]
      rw [hshift1, hshift2]
      ext z
      simp only [Finset.mem_union]
      tauto
    rw [hmid_eq, ← hcs]
    ext z
    simp only [Finset.mem_union]
    tauto
  | .node p cs, t', outer, c, k :: rest, lo, hi, X, y, h, hc => by
    rcases wrapAt_cons_eq_some h with ⟨child, child', hlt, hget, hwrap, rfl⟩
    simp only [spanContext, hget] at hc
    set pre := cs.take k
    set suf := cs.drop (k + 1)
    have hcs : cs = pre ++ [child] ++ suf := list_split_at_getElem cs hget
    have hset : cs.set k child' = pre ++ [child'] ++ suf := list_set_eq_split cs hlt
    have hy_child : child'.yield = child.yield := wrapAt_yield hwrap
    have ih := wrapAt_contextsOf (y := y) hwrap hc
    have hshift_eq :
        (outer.shift [] (yieldList suf)).shift (yieldList pre) [] =
          outer.shift (yieldList pre) (yieldList suf) := by
      simp [Context.shift_shift]
    simp only [contextsOf_node]
    rw [hset]
    conv_rhs => rw [hcs]
    rw [contextsOfList_append, contextsOfList_append, contextsOfList_append,
      contextsOfList_append]
    simp only [List.nil_append, contextsOfList_cons, contextsOfList_nil, Finset.union_empty,
      yieldList_append, yieldList_cons, yieldList_nil, List.append_nil, hy_child,
      hshift_eq, ih]
    ext z
    simp only [Finset.mem_union]
    tauto

/-- Every production rule of `t` remains derivable in any CFG containing all rules of `t'`,
when `t'` is obtained from `t` by wrapping a contiguous span into a nonterminal node. -/
theorem wrapAt_derives_rules {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] :
    ∀ {t t' : ParseTree T g.NT} {path : List ℕ} {lo hi : ℕ} {X : g.NT},
      t.wrapAt path lo hi X = some t' → t'.rules ⊆ g.rules →
      ∀ r ∈ t.rules, g.Derives [.nonterminal r.input] r.output
  | .leaf _, _, _, _, _, _, h, _, _, _ => by simp [wrapAt] at h
  | .node p cs, t', [], lo, hi, X, h, hsub, r, hr => by
    simp only [wrapAt] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    set pre := cs.take lo
    set mid := (cs.drop lo).take (hi - lo)
    set suf := cs.drop hi
    have hcs : cs = pre ++ mid ++ suf := list_split_three cs (le_of_lt hcond.1)
    simp only [rules_node, Finset.mem_insert] at hr
    rcases hr with rfl | hr_cs
    · have hp_mem : (⟨p, (wrapSlice cs lo hi X).map rootSymbol⟩ : ContextFreeRule T g.NT) ∈
          g.rules :=
        hsub (Finset.mem_insert_self _ _)
      have hX_mem : (⟨X, mid.map rootSymbol⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
        apply hsub
        apply Finset.mem_insert_of_mem
        simp only [wrapSlice, rulesList_append, rulesList_cons, rules_node, Finset.mem_union,
          Finset.mem_insert]
        left; right; left; left; rfl
      have hwrap_map : (wrapSlice cs lo hi X).map rootSymbol =
          pre.map rootSymbol ++ [.nonterminal X] ++ suf.map rootSymbol := by
        simp [wrapSlice, List.map_append, pre, suf]
      have hstep1 : g.Produces [.nonterminal p]
          (pre.map rootSymbol ++ [.nonterminal X] ++ suf.map rootSymbol) := by
        rw [← hwrap_map]
        exact ⟨⟨p, (wrapSlice cs lo hi X).map rootSymbol⟩, hp_mem,
          ContextFreeRule.Rewrites.input_output⟩
      have hstep2 : g.Produces
          (pre.map rootSymbol ++ [.nonterminal X] ++ suf.map rootSymbol)
          (pre.map rootSymbol ++ mid.map rootSymbol ++ suf.map rootSymbol) := by
        have hX : g.Produces [.nonterminal X] (mid.map rootSymbol) :=
          ⟨⟨X, mid.map rootSymbol⟩, hX_mem, ContextFreeRule.Rewrites.input_output⟩
        exact (hX.append_left (pre.map rootSymbol)).append_right (suf.map rootSymbol)
      have hder := hstep1.single.trans_produces hstep2
      have hmap : cs.map rootSymbol =
          pre.map rootSymbol ++ mid.map rootSymbol ++ suf.map rootSymbol := by
        conv_lhs => rw [hcs]
        simp [List.map_append]
      simpa [hmap] using hder
    · have hr_in : r ∈ g.rules := by
        apply hsub
        apply Finset.mem_insert_of_mem
        rw [hcs] at hr_cs
        simp only [wrapSlice, rulesList_append, rulesList_cons, rulesList_nil, rules_node,
          Finset.union_empty, Finset.mem_union, Finset.mem_insert] at hr_cs ⊢
        tauto
      exact ContextFreeGrammar.Produces.single ⟨r, hr_in, ContextFreeRule.Rewrites.input_output⟩
  | .node p cs, t', k :: rest, lo, hi, X, h, hsub, r, hr => by
    rcases wrapAt_cons_eq_some h with ⟨child, child', hlt, hget, hwrap, rfl⟩
    set pre := cs.take k
    set suf := cs.drop (k + 1)
    have hcs : cs = pre ++ [child] ++ suf := list_split_at_getElem cs hget
    have hset : cs.set k child' = pre ++ [child'] ++ suf := list_set_eq_split cs hlt
    have hroot_eq : child'.rootSymbol = child.rootSymbol := wrapAt_rootSymbol hwrap
    simp only [rules_node, Finset.mem_insert] at hr
    rcases hr with rfl | hr_cs
    · have hmap : (cs.set k child').map rootSymbol = cs.map rootSymbol := by
        rw [hset]
        conv_rhs => rw [hcs]
        simp [List.map_append, hroot_eq]
      have hr_in : (⟨p, cs.map rootSymbol⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
        rw [← hmap]
        exact hsub (Finset.mem_insert_self _ _)
      exact ContextFreeGrammar.Produces.single
        ⟨⟨p, cs.map rootSymbol⟩, hr_in, ContextFreeRule.Rewrites.input_output⟩
    · rw [hcs] at hr_cs
      simp only [rulesList_append, rulesList_cons, rulesList_nil, Finset.union_empty,
        Finset.mem_union] at hr_cs
      have hsub_child' : child'.rules ⊆ g.rules := by
        intro q hq
        apply hsub
        apply Finset.mem_insert_of_mem
        rw [hset]
        simp [rulesList_append, hq]
      rcases hr_cs with (hpre | hchild) | hsuf
      · have hr_in : r ∈ g.rules := by
          apply hsub; apply Finset.mem_insert_of_mem
          rw [hset]; simp [rulesList_append, hpre]
        exact ContextFreeGrammar.Produces.single
          ⟨r, hr_in, ContextFreeRule.Rewrites.input_output⟩
      · exact wrapAt_derives_rules g hwrap hsub_child' r hchild
      · have hr_in : r ∈ g.rules := by
          apply hsub; apply Finset.mem_insert_of_mem
          rw [hset]; simp [rulesList_append, hsuf]
        exact ContextFreeGrammar.Produces.single
          ⟨r, hr_in, ContextFreeRule.Rewrites.input_output⟩

mutual
  /-- Rename every occurrence of nonterminal `y` to `X` inside parse tree `t`. -/
  @[expose] def renameNT {T NT : Type*} [DecidableEq NT] (y X : NT) :
      ParseTree T NT → ParseTree T NT
    | .leaf a => .leaf a
    | .node nt cs => .node (if nt = y then X else nt) (renameNTList y X cs)

  /-- List counterpart of `renameNT`. -/
  @[expose] def renameNTList {T NT : Type*} [DecidableEq NT] (y X : NT) :
      List (ParseTree T NT) → List (ParseTree T NT)
    | [] => []
    | c :: cs => renameNT y X c :: renameNTList y X cs
end

/-- Map a grammar symbol by renaming nonterminal `y` to `X`. -/
@[expose] def renameSymbol {T NT : Type*} [DecidableEq NT] (y X : NT) :
    Symbol T NT → Symbol T NT
  | .terminal a => .terminal a
  | .nonterminal nt => .nonterminal (if nt = y then X else nt)

theorem renameNT_rootSymbol {T NT : Type*} [DecidableEq NT] (y X : NT) :
    ∀ t : ParseTree T NT, (t.renameNT y X).rootSymbol = renameSymbol y X t.rootSymbol
  | .leaf _ => rfl
  | .node _ _ => rfl

mutual
  theorem renameNT_yield {T NT : Type*} [DecidableEq NT] (y X : NT) :
      ∀ t : ParseTree T NT, (t.renameNT y X).yield = t.yield
    | .leaf _ => rfl
    | .node _ cs => renameNTList_yield y X cs

  theorem renameNTList_yield {T NT : Type*} [DecidableEq NT] (y X : NT) :
      ∀ cs : List (ParseTree T NT), yieldList (renameNTList y X cs) = yieldList cs
    | [] => rfl
    | c :: cs => by simp [renameNTList, renameNT_yield, renameNTList_yield]
end

mutual
  theorem renameNT_nonterminals {T NT : Type*} [DecidableEq NT] (y X : NT) :
      ∀ t : ParseTree T NT,
        (t.renameNT y X).nonterminals = t.nonterminals.image (fun z ↦ if z = y then X else z)
    | .leaf _ => by simp [renameNT]
    | .node nt cs => by
      simp [renameNT, renameNTList_nonterminals, Finset.image_insert]

  theorem renameNTList_nonterminals {T NT : Type*} [DecidableEq NT] (y X : NT) :
      ∀ cs : List (ParseTree T NT),
        nonterminalsList (renameNTList y X cs) =
          (nonterminalsList cs).image (fun z ↦ if z = y then X else z)
    | [] => by simp [renameNTList]
    | c :: cs => by
      simp [renameNTList, renameNT_nonterminals, renameNTList_nonterminals, Finset.image_union]
end

mutual
  theorem renameNT_substringsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (y X z : NT) :
      ∀ t : ParseTree T NT,
        (t.renameNT y X).substringsOf z =
          if z = X then t.substringsOf X ∪ t.substringsOf y
          else if z = y then ∅
          else t.substringsOf z
    | .leaf _ => by split_ifs <;> simp [renameNT]
    | .node nt cs => by
      simp only [renameNT, substringsOf_node, renameNTList_yield, renameNTList_substringsOf]
      ext w
      by_cases hzx : z = X <;> by_cases hzy : z = y <;>
        by_cases hny : nt = y <;> by_cases hnz : nt = z <;>
        simp_all [Ne.symm]

  theorem renameNTList_substringsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (y X z : NT) :
      ∀ cs : List (ParseTree T NT),
        substringsOfList z (renameNTList y X cs) =
          if z = X then substringsOfList X cs ∪ substringsOfList y cs
          else if z = y then ∅
          else substringsOfList z cs
    | [] => by split_ifs <;> simp [renameNTList]
    | c :: cs => by
      simp only [renameNTList, substringsOfList_cons, renameNT_substringsOf,
        renameNTList_substringsOf]
      split_ifs
      · ext w; simp only [Finset.mem_union]; tauto
      · simp
      · rfl
end

mutual
  theorem renameNT_contextsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (y X z : NT) :
      ∀ (outer : Context T) (t : ParseTree T NT),
        (t.renameNT y X).contextsOf z outer =
          if z = X then t.contextsOf X outer ∪ t.contextsOf y outer
          else if z = y then ∅
          else t.contextsOf z outer
    | outer, .leaf _ => by split_ifs <;> simp [renameNT]
    | outer, .node nt cs => by
      simp only [renameNT, contextsOf_node, renameNTList_contextsOf]
      ext c
      by_cases hzx : z = X <;> by_cases hzy : z = y <;>
        by_cases hny : nt = y <;> by_cases hnz : nt = z <;>
        simp_all [Ne.symm]

  theorem renameNTList_contextsOf {T NT : Type*} [DecidableEq T] [DecidableEq NT] (y X z : NT) :
      ∀ (outer : Context T) (l : List T) (cs : List (ParseTree T NT)),
        contextsOfList z outer l (renameNTList y X cs) =
          if z = X then contextsOfList X outer l cs ∪ contextsOfList y outer l cs
          else if z = y then ∅
          else contextsOfList z outer l cs
    | _, _, [] => by split_ifs <;> simp [renameNTList]
    | outer, l, c :: cs => by
      simp only [renameNTList, contextsOfList_cons, renameNTList_yield, renameNT_yield,
        renameNT_contextsOf, renameNTList_contextsOf]
      split_ifs
      · ext w; simp only [Finset.mem_union]; tauto
      · simp
      · rfl
end

private lemma renameNTList_map_rootSymbol {T NT : Type*} [DecidableEq NT] (y X : NT) :
    ∀ cs : List (ParseTree T NT),
      (renameNTList y X cs).map rootSymbol = (cs.map rootSymbol).map (renameSymbol y X)
  | [] => rfl
  | c :: cs => by
    simp [renameNTList, renameNT_rootSymbol, renameNTList_map_rootSymbol]

mutual
  theorem renameNT_rules_mem {T NT : Type*} [DecidableEq T] [DecidableEq NT] (y X : NT) :
      ∀ {t : ParseTree T NT} {r : ContextFreeRule T NT}, r ∈ t.rules →
        (⟨if r.input = y then X else r.input, r.output.map (renameSymbol y X)⟩ :
          ContextFreeRule T NT) ∈ (t.renameNT y X).rules
    | .leaf _, _, h => by simp at h
    | .node nt cs, r, hr => by
      simp only [rules_node, Finset.mem_insert] at hr
      simp only [renameNT, rules_node, Finset.mem_insert]
      rcases hr with rfl | hcs
      · left
        exact ContextFreeRule.ext rfl (renameNTList_map_rootSymbol y X cs).symm
      · right
        exact renameNTList_rules_mem y X hcs

  theorem renameNTList_rules_mem {T NT : Type*} [DecidableEq T] [DecidableEq NT] (y X : NT) :
      ∀ {cs : List (ParseTree T NT)} {r : ContextFreeRule T NT}, r ∈ rulesList cs →
        (⟨if r.input = y then X else r.input, r.output.map (renameSymbol y X)⟩ :
          ContextFreeRule T NT) ∈ rulesList (renameNTList y X cs)
    | [], _, h => by simp at h
    | c :: cs, r, h => by
      simp only [rulesList_cons, Finset.mem_union] at h
      simp only [renameNTList, rulesList_cons, Finset.mem_union]
      rcases h with h1 | h2
      · exact Or.inl (renameNT_rules_mem y X h1)
      · exact Or.inr (renameNTList_rules_mem y X h2)
end

end ParseTree

/-- Span yield lookup at tree `treeIdx` inside forest `F`. -/
@[expose] def forestSpanYield {T NT : Type*} (F : List (ParseTree T NT))
    (treeIdx : ℕ) (path : List ℕ) (lo hi : ℕ) : Option (List T) :=
  match F[treeIdx]? with
  | some t => t.spanYield path lo hi
  | none => none

/-- Span context lookup at tree `treeIdx` inside forest `F`. -/
@[expose] def forestSpanContext {T NT : Type*} (F : List (ParseTree T NT))
    (treeIdx : ℕ) (path : List ℕ) (lo hi : ℕ) : Option (Context T) :=
  match F[treeIdx]? with
  | some t => t.spanContext Context.empty path lo hi
  | none => none

private lemma spanYield_plug_context {T NT : Type*} {lo hi : ℕ} {u₀ : List T} {c₀ : Context T} :
    ∀ (p : List ℕ) (outer : Context T) (t : ParseTree T NT),
      t.spanYield p lo hi = some u₀ →
      t.spanContext outer p lo hi = some c₀ →
      c₀.plug u₀ = outer.plug t.yield
  | [], outer, .leaf _, hy, _ => by simp [ParseTree.spanYield] at hy
  | [], outer, .node _ cs, hy, hc => by
    simp only [ParseTree.spanYield] at hy
    simp only [ParseTree.spanContext] at hc
    split_ifs at hy hc with hcond
    simp only [Option.some.injEq] at hy hc
    subst hy hc
    simp only [Context.shift_plug, ParseTree.yield_node]
    congr 1
    have hsplit : cs = cs.take lo ++ (cs.drop lo).take (hi - lo) ++ cs.drop hi := by
      rw [List.append_assoc]
      have hdrop : cs.drop hi = (cs.drop lo).drop (hi - lo) := by
        rw [List.drop_drop, Nat.add_sub_of_le (le_of_lt hcond.1)]
      rw [hdrop, List.take_append_drop, List.take_append_drop]
    conv_rhs => rw [hsplit]
    simp [ParseTree.yieldList_append]
  | _ :: _, _, .leaf _, hy, _ => by simp [ParseTree.spanYield] at hy
  | i :: rest, outer, .node _ cs, hy, hc => by
    simp only [ParseTree.spanYield] at hy
    simp only [ParseTree.spanContext] at hc
    cases hci : cs[i]? with
    | none => simp [hci] at hy
    | some ch =>
      simp only [hci] at hy hc
      have hp := spanYield_plug_context rest _ ch hy hc
      rw [hp, Context.shift_plug]
      congr 1
      simp only [ParseTree.yield_node]
      have hlt : i < cs.length := by
        by_contra hn
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hci
        simp at hci
      have hch : cs[i] = ch := by
        rw [List.getElem?_eq_getElem hlt] at hci; exact Option.some.inj hci
      have hsplit : cs = cs.take i ++ [ch] ++ cs.drop (i + 1) := by
        rw [← hch]; simp
      conv_rhs => rw [hsplit]
      simp [ParseTree.yieldList_append]

/-- Plugging a forest span's yield into its corresponding forest span context recovers the yield
of a parse tree in `F`. -/
theorem forestSpanYield_plug_context {T NT : Type*} {F : List (ParseTree T NT)}
    {k : ℕ} {path : List ℕ} {lo hi : ℕ} {u₀ : List T} {c₀ : Context T}
    (hy : forestSpanYield F k path lo hi = some u₀)
    (hc : forestSpanContext F k path lo hi = some c₀) :
    ∃ t ∈ F, c₀.plug u₀ = t.yield := by
  simp only [forestSpanYield] at hy
  simp only [forestSpanContext] at hc
  cases hget : F[k]? with
  | none => simp [hget] at hy
  | some t =>
    simp only [hget] at hy hc
    refine ⟨t, List.mem_of_getElem? hget, ?_⟩
    simpa using spanYield_plug_context path Context.empty t hy hc

/-- Wrap a single span `[lo, hi)` at `(treeIdx, path)` inside forest `F` into nonterminal `X`. -/
@[expose] def wrapForestSpan {T NT : Type*} (F : List (ParseTree T NT))
    (treeIdx : ℕ) (path : List ℕ) (lo hi : ℕ) (X : NT) : Option (List (ParseTree T NT)) :=
  match F[treeIdx]? with
  | some t =>
    match t.wrapAt path lo hi X with
    | some t' => some (F.set treeIdx t')
    | none => none
  | none => none

/-- Rename nonterminal `y` to `X` across every parse tree in forest `F`. -/
@[expose] def renameForestNT {T NT : Type*} [DecidableEq NT]
    (F : List (ParseTree T NT)) (y X : NT) : List (ParseTree T NT) :=
  F.map (ParseTree.renameNT y X)

private lemma derives_mono_of_rule_derives {T : Type*} {N : Type}
    {R₁ R₂ : Finset (ContextFreeRule T N)} {s : N}
    (hder : ∀ r ∈ R₁, (⟨N, s, R₂⟩ : ContextFreeGrammar T).Derives [.nonterminal r.input] r.output) :
    ∀ {u v : List (Symbol T N)},
      (⟨N, s, R₁⟩ : ContextFreeGrammar T).Derives u v →
      (⟨N, s, R₂⟩ : ContextFreeGrammar T).Derives u v := by
  intro u v huv
  induction huv with
  | refl => exact ContextFreeGrammar.Derives.refl _
  | @tail w z _ hprod ih =>
    rcases hprod with ⟨r, hr, hrw⟩
    rw [ContextFreeRule.rewrites_iff] at hrw
    rcases hrw with ⟨p, q, rfl, rfl⟩
    have hstep := ((hder r hr).append_left p).append_right q
    exact ih.trans hstep

private lemma wrapForestSpan_eq_some {T NT : Type*} {F F' : List (ParseTree T NT)}
    {k : ℕ} {path : List ℕ} {lo hi : ℕ} {X : NT}
    (h : wrapForestSpan F k path lo hi X = some F') :
    ∃ t₀ t',
      F[k]? = some t₀ ∧
      t₀.wrapAt path lo hi X = some t' ∧
      F' = F.set k t' ∧
      F.set k t' = F.take k ++ [t'] ++ F.drop (k + 1) ∧
      F = F.take k ++ [t₀] ++ F.drop (k + 1) := by
  simp only [wrapForestSpan] at h
  cases hget : F[k]? with
  | none => simp [hget] at h
  | some t₀ =>
    simp only [hget] at h
    cases hwrap : t₀.wrapAt path lo hi X with
    | none => simp [hwrap] at h
    | some t' =>
      simp only [hwrap, Option.some.injEq] at h
      have hlt : k < F.length := by
        by_contra hn
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hget
        simp at hget
      have hset : F.set k t' = F.take k ++ [t'] ++ F.drop (k + 1) := by
        simp only [List.set_eq_take_append_cons_drop, hlt, ↓reduceIte, List.cons_append,
          List.append_assoc, List.nil_append]
      have hsplit : F = F.take k ++ [t₀] ++ F.drop (k + 1) := by
        have ht : F[k] = t₀ := by
          rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← ht]
        simp
      exact ⟨t₀, t', rfl, hwrap, h.symm, hset, hsplit⟩

theorem wrapForestSpan_yields {T NT : Type*} {F F' : List (ParseTree T NT)}
    {k : ℕ} {path : List ℕ} {lo hi : ℕ} {X : NT}
    (h : wrapForestSpan F k path lo hi X = some F') :
    F'.map ParseTree.yield = F.map ParseTree.yield := by
  rcases wrapForestSpan_eq_some h with ⟨t, t', _, hwrap, rfl, hset, hsplit⟩
  rw [hset]
  conv_rhs => rw [hsplit]
  simp [List.map_append, ParseTree.wrapAt_yield hwrap]

theorem wrapForestSpan_roots {T NT : Type*} {F F' : List (ParseTree T NT)}
    {start X : NT} {k : ℕ} {path : List ℕ} {lo hi : ℕ}
    (h : wrapForestSpan F k path lo hi X = some F')
    (hroots : ∀ t ∈ F, t.rootSymbol = .nonterminal start) :
    ∀ t ∈ F', t.rootSymbol = .nonterminal start := by
  rcases wrapForestSpan_eq_some h with ⟨t₀, t', hget, hwrap, rfl, _, _⟩
  intro t ht
  rcases List.mem_or_eq_of_mem_set ht with hmem | rfl
  · exact hroots t hmem
  · rw [ParseTree.wrapAt_rootSymbol hwrap]
    exact hroots t₀ (List.mem_of_getElem? hget)

theorem wrapForestSpan_substrings_and_contexts {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F F' : List (ParseTree T NT)} {k : ℕ} {path : List ℕ} {lo hi : ℕ} {X : NT}
    (h : wrapForestSpan F k path lo hi X = some F') :
    ∃ u c,
      forestSpanYield F k path lo hi = some u ∧
      forestSpanContext F k path lo hi = some c ∧
      (∀ y, forestSubstrings F' y = (if X = y then {u} else ∅) ∪ forestSubstrings F y) ∧
      (∀ y, forestContexts F' y = (if X = y then {c} else ∅) ∪ forestContexts F y) ∧
      forestNonterminals F' = insert X (forestNonterminals F) := by
  rcases wrapForestSpan_eq_some h with ⟨t₀, t', hget, hwrap, rfl, hset, hsplit⟩
  obtain ⟨u, c, hy, hc, _⟩ := ParseTree.wrapAt_spanYield_and_context (outer := Context.empty) hwrap
  refine ⟨u, c, by simp [forestSpanYield, hget, hy], by simp [forestSpanContext, hget, hc],
    ?_, ?_, ?_⟩
  · intro y
    ext w
    simp only [mem_forestSubstrings_iff, Finset.mem_union]
    rw [hset]
    conv_rhs => rw [hsplit]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨t, (ht | rfl) | ht, hwt⟩
      · right; exact ⟨t, Or.inl (Or.inl ht), hwt⟩
      · rw [ParseTree.wrapAt_substringsOf hwrap hy, Finset.mem_union] at hwt
        rcases hwt with hnew | hold
        · left; exact hnew
        · right; exact ⟨t₀, Or.inl (Or.inr rfl), hold⟩
      · right; exact ⟨t, Or.inr ht, hwt⟩
    · rintro (hnew | ⟨t, (ht | rfl) | ht, hwt⟩)
      · refine ⟨t', Or.inl (Or.inr rfl), ?_⟩
        rw [ParseTree.wrapAt_substringsOf hwrap hy, Finset.mem_union]
        exact Or.inl hnew
      · exact ⟨t, Or.inl (Or.inl ht), hwt⟩
      · refine ⟨t', Or.inl (Or.inr rfl), ?_⟩
        rw [ParseTree.wrapAt_substringsOf hwrap hy, Finset.mem_union]
        exact Or.inr hwt
      · exact ⟨t, Or.inr ht, hwt⟩
  · intro y
    ext ctx
    simp only [mem_forestContexts_iff, Finset.mem_union]
    rw [hset]
    conv_rhs => rw [hsplit]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨t, (ht | rfl) | ht, hct⟩
      · right; exact ⟨t, Or.inl (Or.inl ht), hct⟩
      · rw [ParseTree.wrapAt_contextsOf hwrap hc, Finset.mem_union] at hct
        rcases hct with hnew | hold
        · left; exact hnew
        · right; exact ⟨t₀, Or.inl (Or.inr rfl), hold⟩
      · right; exact ⟨t, Or.inr ht, hct⟩
    · rintro (hnew | ⟨t, (ht | rfl) | ht, hct⟩)
      · refine ⟨t', Or.inl (Or.inr rfl), ?_⟩
        rw [ParseTree.wrapAt_contextsOf hwrap hc, Finset.mem_union]
        exact Or.inl hnew
      · exact ⟨t, Or.inl (Or.inl ht), hct⟩
      · refine ⟨t', Or.inl (Or.inr rfl), ?_⟩
        rw [ParseTree.wrapAt_contextsOf hwrap hc, Finset.mem_union]
        exact Or.inr hct
      · exact ⟨t, Or.inr ht, hct⟩
  · ext z
    simp only [mem_forestNonterminals_iff, Finset.mem_insert]
    rw [hset]
    conv_rhs => rw [hsplit]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨t, (ht | rfl) | ht, hzt⟩
      · right; exact ⟨t, Or.inl (Or.inl ht), hzt⟩
      · rw [ParseTree.wrapAt_nonterminals hwrap, Finset.mem_insert] at hzt
        rcases hzt with rfl | hold
        · left; rfl
        · right; exact ⟨t₀, Or.inl (Or.inr rfl), hold⟩
      · right; exact ⟨t, Or.inr ht, hzt⟩
    · rintro (rfl | ⟨t, (ht | rfl) | ht, hzt⟩)
      · refine ⟨t', Or.inl (Or.inr rfl), ?_⟩
        rw [ParseTree.wrapAt_nonterminals hwrap, Finset.mem_insert]
        exact Or.inl rfl
      · exact ⟨t, Or.inl (Or.inl ht), hzt⟩
      · refine ⟨t', Or.inl (Or.inr rfl), ?_⟩
        rw [ParseTree.wrapAt_nonterminals hwrap, Finset.mem_insert]
        exact Or.inr hzt
      · exact ⟨t, Or.inr ht, hzt⟩

/-- **CFG Language Monotonicity under Span Wrapping**: Wrapping a contiguous span into a
nonterminal never shrinks the generated language of `toGrammar`. -/
theorem wrapForestSpan_language_mono {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {start X : NT} {F F' : List (ParseTree T NT)} {k : ℕ} {path : List ℕ} {lo hi : ℕ}
    (h : wrapForestSpan F k path lo hi X = some F') :
    (toGrammar start F).language ≤ (toGrammar start F').language := by
  rcases wrapForestSpan_eq_some h with ⟨t₀, t', _, hwrap, rfl, hset, hsplit⟩
  intro w hw
  change (toGrammar start F).Derives [.nonterminal start] (w.map Symbol.terminal) at hw
  change (toGrammar start (F.set k t')).Derives [.nonterminal start] (w.map Symbol.terminal)
  refine derives_mono_of_rule_derives ?_ hw
  intro r hr
  rw [mem_forestRules_iff] at hr
  rcases hr with ⟨t, ht, hrt⟩
  rw [hsplit] at ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with (hpre | rfl) | hsuf
  · have hr' : r ∈ forestRules (F.set k t') := by
      rw [mem_forestRules_iff]
      exact ⟨t, by rw [hset]; simp [hpre], hrt⟩
    exact ContextFreeGrammar.Produces.single
      ⟨r, hr', ContextFreeRule.Rewrites.input_output⟩
  · have hsub : t'.rules ⊆ (toGrammar start (F.set k t')).rules :=
      rules_subset_forestRules (by rw [hset]; simp)
    exact ParseTree.wrapAt_derives_rules (toGrammar start (F.set k t')) hwrap hsub r hrt
  · have hr' : r ∈ forestRules (F.set k t') := by
      rw [mem_forestRules_iff]
      exact ⟨t, by rw [hset]; simp [hsuf], hrt⟩
    exact ContextFreeGrammar.Produces.single
      ⟨r, hr', ContextFreeRule.Rewrites.input_output⟩

theorem renameForestNT_yields {T NT : Type*} [DecidableEq NT]
    (F : List (ParseTree T NT)) (y X : NT) :
    (renameForestNT F y X).map ParseTree.yield = F.map ParseTree.yield := by
  simp [renameForestNT, List.map_map, Function.comp_def, ParseTree.renameNT_yield]

theorem renameForestNT_roots {T NT : Type*} [DecidableEq NT]
    {F : List (ParseTree T NT)} {start y X : NT} (hys : y ≠ start)
    (hroots : ∀ t ∈ F, t.rootSymbol = .nonterminal start) :
    ∀ t ∈ renameForestNT F y X, t.rootSymbol = .nonterminal start := by
  intro t ht
  simp only [renameForestNT, List.mem_map] at ht
  rcases ht with ⟨t₀, ht₀, rfl⟩
  rw [ParseTree.renameNT_rootSymbol, hroots t₀ ht₀]
  simp [ParseTree.renameSymbol, hys.symm]

theorem renameForestNT_nonterminals {T NT : Type*} [DecidableEq NT]
    (F : List (ParseTree T NT)) (y X : NT) :
    forestNonterminals (renameForestNT F y X) =
      (forestNonterminals F).image (fun z ↦ if z = y then X else z) := by
  ext z
  simp only [mem_forestNonterminals_iff, renameForestNT, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hzt⟩
    rw [ParseTree.renameNT_nonterminals, Finset.mem_image] at hzt
    rcases hzt with ⟨a, ha, rfl⟩
    exact ⟨a, ⟨t, ht, ha⟩, rfl⟩
  · rintro ⟨a, ⟨t, ht, ha⟩, rfl⟩
    refine ⟨t.renameNT y X, ⟨t, ht, rfl⟩, ?_⟩
    rw [ParseTree.renameNT_nonterminals]
    exact Finset.mem_image_of_mem _ ha

theorem renameForestNT_substrings {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (y X z : NT) :
    forestSubstrings (renameForestNT F y X) z =
      if z = X then forestSubstrings F X ∪ forestSubstrings F y
      else if z = y then ∅
      else forestSubstrings F z := by
  ext w
  simp only [mem_forestSubstrings_iff, renameForestNT, List.mem_map]
  split_ifs with hzx hzy
  · simp only [Finset.mem_union, mem_forestSubstrings_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
      rw [ParseTree.renameNT_substringsOf] at hw
      simp only [hzx, ↓reduceIte, Finset.mem_union] at hw
      rcases hw with h1 | h2
      · exact Or.inl ⟨t, ht, h1⟩
      · exact Or.inr ⟨t, ht, h2⟩
    · rintro (⟨t, ht, hw⟩ | ⟨t, ht, hw⟩)
      · exact ⟨t.renameNT y X, ⟨t, ht, rfl⟩, by
          rw [ParseTree.renameNT_substringsOf]; simp only [hzx, ↓reduceIte]
          exact Finset.mem_union_left _ hw⟩
      · exact ⟨t.renameNT y X, ⟨t, ht, rfl⟩, by
          rw [ParseTree.renameNT_substringsOf]; simp only [hzx, ↓reduceIte]
          exact Finset.mem_union_right _ hw⟩
  · subst hzy
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro _ ⟨t, _, rfl⟩ hw
    rw [ParseTree.renameNT_substringsOf] at hw
    simp [hzx] at hw
  · simp only [mem_forestSubstrings_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hw⟩
      rw [ParseTree.renameNT_substringsOf] at hw
      simp only [hzx, hzy, ↓reduceIte] at hw
      exact ⟨t, ht, hw⟩
    · rintro ⟨t, ht, hw⟩
      exact ⟨t.renameNT y X, ⟨t, ht, rfl⟩, by
        rw [ParseTree.renameNT_substringsOf]; simp only [hzx, hzy, ↓reduceIte]; exact hw⟩

theorem renameForestNT_contexts {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (y X z : NT) :
    forestContexts (renameForestNT F y X) z =
      if z = X then forestContexts F X ∪ forestContexts F y
      else if z = y then ∅
      else forestContexts F z := by
  ext c
  simp only [mem_forestContexts_iff, renameForestNT, List.mem_map]
  split_ifs with hzx hzy
  · simp only [Finset.mem_union, mem_forestContexts_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hc⟩
      rw [ParseTree.renameNT_contextsOf] at hc
      simp only [hzx, ↓reduceIte, Finset.mem_union] at hc
      rcases hc with h1 | h2
      · exact Or.inl ⟨t, ht, h1⟩
      · exact Or.inr ⟨t, ht, h2⟩
    · rintro (⟨t, ht, hc⟩ | ⟨t, ht, hc⟩)
      · exact ⟨t.renameNT y X, ⟨t, ht, rfl⟩, by
          rw [ParseTree.renameNT_contextsOf]; simp only [hzx, ↓reduceIte]
          exact Finset.mem_union_left _ hc⟩
      · exact ⟨t.renameNT y X, ⟨t, ht, rfl⟩, by
          rw [ParseTree.renameNT_contextsOf]; simp only [hzx, ↓reduceIte]
          exact Finset.mem_union_right _ hc⟩
  · subst hzy
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro _ ⟨t, _, rfl⟩ hc
    rw [ParseTree.renameNT_contextsOf] at hc
    simp [hzx] at hc
  · simp only [mem_forestContexts_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hc⟩
      rw [ParseTree.renameNT_contextsOf] at hc
      simp only [hzx, hzy, ↓reduceIte] at hc
      exact ⟨t, ht, hc⟩
    · rintro ⟨t, ht, hc⟩
      exact ⟨t.renameNT y X, ⟨t, ht, rfl⟩, by
        rw [ParseTree.renameNT_contextsOf]; simp only [hzx, hzy, ↓reduceIte]; exact hc⟩

/-- **CFG Language Monotonicity under Nonterminal Merging**: Renaming nonterminal `y ≠ start`
to `X` throughout `F` never shrinks the generated language of `toGrammar`. -/
theorem renameForestNT_language_mono {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {start y X : NT} (hys : y ≠ start) (F : List (ParseTree T NT)) :
    (toGrammar start F).language ≤ (toGrammar start (renameForestNT F y X)).language := by
  have hder_map : ∀ {u v : List (Symbol T NT)},
      (toGrammar start F).Derives u v →
      (toGrammar start (renameForestNT F y X)).Derives
        (u.map (ParseTree.renameSymbol y X)) (v.map (ParseTree.renameSymbol y X)) := by
    intro u v huv
    induction huv with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | @tail a b _ hprod ih =>
      rcases hprod with ⟨r, hr, hrw⟩
      rw [ContextFreeRule.rewrites_iff] at hrw
      rcases hrw with ⟨p, q, rfl, rfl⟩
      rw [mem_forestRules_iff] at hr
      rcases hr with ⟨t, ht, hrt⟩
      let r' : ContextFreeRule T NT :=
        ⟨if r.input = y then X else r.input, r.output.map (ParseTree.renameSymbol y X)⟩
      have hr' : r' ∈ forestRules (renameForestNT F y X) := by
        rw [mem_forestRules_iff]
        exact ⟨t.renameNT y X, List.mem_map_of_mem ht, ParseTree.renameNT_rules_mem y X hrt⟩
      have hstep : (toGrammar start (renameForestNT F y X)).Produces
          ((p ++ [Symbol.nonterminal r.input] ++ q).map (ParseTree.renameSymbol y X))
          ((p ++ r.output ++ q).map (ParseTree.renameSymbol y X)) := by
        refine ⟨r', hr', ?_⟩
        rw [ContextFreeRule.rewrites_iff]
        exact ⟨p.map (ParseTree.renameSymbol y X), q.map (ParseTree.renameSymbol y X),
          by simp [r', ParseTree.renameSymbol, List.map_append],
          by simp [r', List.map_append]⟩
      exact ih.trans_produces hstep
  intro w hw
  change (toGrammar start F).Derives [.nonterminal start] (w.map Symbol.terminal) at hw
  change (toGrammar start (renameForestNT F y X)).Derives [.nonterminal start]
    (w.map Symbol.terminal)
  have h := hder_map hw
  have hstart : (([Symbol.nonterminal start] : List (Symbol T NT)).map
      (ParseTree.renameSymbol y X)) = [.nonterminal start] := by
    simp [ParseTree.renameSymbol, hys.symm]
  have hterm : (w.map Symbol.terminal).map (ParseTree.renameSymbol y X) =
      w.map Symbol.terminal := by
    simp [List.map_map, Function.comp_def, ParseTree.renameSymbol]
  simpa [hstart, hterm] using h

end TreeTransformations

section MergeSequences

/-- An elementary bubble-merge action merging either a contiguous span or an existing nonterminal
into a target nonterminal `X`. -/
inductive MergeOp (NT : Type*) where
  /-- Wrap contiguous sibling slice `[lo, hi)` at `(treeIdx, path)` into `X`. -/
  | wrap (treeIdx : ℕ) (path : List ℕ) (lo hi : ℕ) : MergeOp NT
  /-- Rename every occurrence of existing nonterminal `nt` to `X`. -/
  | rename (nt : NT) : MergeOp NT
  deriving DecidableEq, Repr

/-- Apply a single elementary merge action targeting nonterminal `X`. -/
@[expose] def applyMergeOp {T NT : Type*} [DecidableEq NT]
    (F : List (ParseTree T NT)) (X : NT) : MergeOp NT → Option (List (ParseTree T NT))
  | .wrap k path lo hi => wrapForestSpan F k path lo hi X
  | .rename y => some (renameForestNT F y X)

/-- Apply a sequence of elementary merge actions targeting nonterminal `X`. -/
@[expose] def applyMergeOps {T NT : Type*} [DecidableEq NT]
    (F : List (ParseTree T NT)) (X : NT) : List (MergeOp NT) → Option (List (ParseTree T NT))
  | [] => some F
  | op :: rest =>
    match applyMergeOp F X op with
    | some F₁ => applyMergeOps F₁ X rest
    | none => none

/-- Relation certifying that a sequence `ops` of elementary wraps/renames cleanly realizes the
merge of a bubble set with substrings `S_K` and contexts `C_K` into `X` without renaming `start`
(`main.tex:710,726-731`). -/
inductive RealizesMerge {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (start X : NT) (S_K : Finset (List T)) (C_K : Finset (Context T)) :
    List (ParseTree T NT) → List (MergeOp NT) → List (ParseTree T NT) → Prop
  | nil (F : List (ParseTree T NT)) : RealizesMerge start X S_K C_K F [] F
  | wrap {F F₁ F₂ : List (ParseTree T NT)} {k : ℕ} {path : List ℕ} {lo hi : ℕ}
      {u : List T} {c : Context T} {rest : List (MergeOp NT)}
      (hwrap : wrapForestSpan F k path lo hi X = some F₁)
      (hy : forestSpanYield F k path lo hi = some u)
      (hc : forestSpanContext F k path lo hi = some c)
      (hu : u ∈ S_K) (hcmem : c ∈ C_K)
      (hrest : RealizesMerge start X S_K C_K F₁ rest F₂) :
      RealizesMerge start X S_K C_K F (.wrap k path lo hi :: rest) F₂
  | rename {F F₂ : List (ParseTree T NT)} {y : NT} {rest : List (MergeOp NT)}
      (hys : y ≠ start)
      (hsub : forestSubstrings F y ⊆ S_K)
      (hctx : forestContexts F y ⊆ C_K)
      (hrest : RealizesMerge start X S_K C_K (renameForestNT F y X) rest F₂) :
      RealizesMerge start X S_K C_K F (.rename y :: rest) F₂

theorem RealizesMerge.apply_eq {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {start X : NT} {S_K : Finset (List T)} {C_K : Finset (Context T)}
    {F F' : List (ParseTree T NT)} {ops : List (MergeOp NT)}
    (h : RealizesMerge start X S_K C_K F ops F') :
    applyMergeOps F X ops = some F' := by
  induction h with
  | nil _ => rfl
  | wrap hwrap _ _ _ _ _ ih =>
    simp [applyMergeOps, applyMergeOp, hwrap, ih]
  | rename _ _ _ _ ih =>
    simp [applyMergeOps, applyMergeOp, ih]

theorem RealizesMerge.yields_eq {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {start X : NT} {S_K : Finset (List T)} {C_K : Finset (Context T)}
    {F F' : List (ParseTree T NT)} {ops : List (MergeOp NT)}
    (h : RealizesMerge start X S_K C_K F ops F') :
    F'.map ParseTree.yield = F.map ParseTree.yield := by
  induction h with
  | nil _ => rfl
  | wrap hwrap _ _ _ _ _ ih =>
    rw [ih, wrapForestSpan_yields hwrap]
  | rename _ _ _ _ ih =>
    rw [ih, renameForestNT_yields]

theorem RealizesMerge.roots_preserved {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {start X : NT} {S_K : Finset (List T)} {C_K : Finset (Context T)}
    {F F' : List (ParseTree T NT)} {ops : List (MergeOp NT)}
    (h : RealizesMerge start X S_K C_K F ops F')
    (hroots : ∀ t ∈ F, t.rootSymbol = .nonterminal start) :
    ∀ t ∈ F', t.rootSymbol = .nonterminal start := by
  induction h with
  | nil _ => exact hroots
  | wrap hwrap _ _ _ _ _ ih =>
    exact ih (wrapForestSpan_roots hwrap hroots)
  | rename hys _ _ _ ih =>
    exact ih (renameForestNT_roots hys hroots)

/-- **Monotonicity of Generalized Grammar under Clique Merging**: Every realized merge of bubbles
into `X` preserves or expands the language generated by `toGrammar`. -/
theorem RealizesMerge.language_mono {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {start X : NT} {S_K : Finset (List T)} {C_K : Finset (Context T)}
    {F F' : List (ParseTree T NT)} {ops : List (MergeOp NT)}
    (h : RealizesMerge start X S_K C_K F ops F') :
    (toGrammar start F).language ≤ (toGrammar start F').language := by
  induction h with
  | nil _ => exact le_rfl
  | wrap hwrap _ _ _ _ _ ih =>
    exact le_trans (wrapForestSpan_language_mono hwrap) ih
  | rename hys _ _ _ ih =>
    exact le_trans (renameForestNT_language_mono hys _) ih

theorem RealizesMerge.substrings_contexts_bound {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {start X : NT} {S_K : Finset (List T)} {C_K : Finset (Context T)}
    {F F' : List (ParseTree T NT)} {ops : List (MergeOp NT)}
    (h : RealizesMerge start X S_K C_K F ops F') :
    (forestSubstrings F' X ⊆ S_K ∪ forestSubstrings F X) ∧
    (forestContexts F' X ⊆ C_K ∪ forestContexts F X) ∧
    (∀ z, z ≠ X →
      forestSubstrings F' z ⊆ forestSubstrings F z ∧
      forestContexts F' z ⊆ forestContexts F z) := by
  induction h with
  | nil F =>
    exact ⟨Finset.subset_union_right, Finset.subset_union_right,
      fun _ _ ↦ ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
  | @wrap F F₁ F₂ k path lo hi u c rest hwrap hy hc hu hcmem _ ih =>
    obtain ⟨u', c', hy', hc', hsub_eq, hctx_eq, _⟩ := wrapForestSpan_substrings_and_contexts hwrap
    rw [hy] at hy'; injection hy' with hu_eq; subst hu_eq
    rw [hc] at hc'; injection hc' with hc_eq; subst hc_eq
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw₁ := ih.1 hw
      rw [hsub_eq X] at hw₁
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hw₁ ⊢
      rcases hw₁ with h1 | (rfl | h2)
      · exact Or.inl h1
      · exact Or.inl hu
      · exact Or.inr h2
    · intro ctx hctx
      have hctx₁ := ih.2.1 hctx
      rw [hctx_eq X] at hctx₁
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hctx₁ ⊢
      rcases hctx₁ with h1 | (rfl | h2)
      · exact Or.inl h1
      · exact Or.inl hcmem
      · exact Or.inr h2
    · intro z hzx
      have hne : X ≠ z := hzx.symm
      have h1 := ih.2.2 z hzx
      rw [hsub_eq z] at h1
      rw [hctx_eq z] at h1
      simpa [hne] using h1
  | @rename F F₂ y rest _ hsub hctx _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw₁ := ih.1 hw
      rw [renameForestNT_substrings] at hw₁
      simp only [↓reduceIte, Finset.mem_union] at hw₁ ⊢
      rcases hw₁ with h1 | (h2 | h3)
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl (hsub h3)
    · intro ctx hctx'
      have hctx₁ := ih.2.1 hctx'
      rw [renameForestNT_contexts] at hctx₁
      simp only [↓reduceIte, Finset.mem_union] at hctx₁ ⊢
      rcases hctx₁ with h1 | (h2 | h3)
      · exact Or.inl h1
      · exact Or.inr h2
      · exact Or.inl (hctx h3)
    · intro z hzx
      have h1 := ih.2.2 z hzx
      rw [renameForestNT_substrings] at h1
      rw [renameForestNT_contexts] at h1
      simp only [hzx, ↓reduceIte] at h1
      split_ifs at h1 with hzy
      · exact ⟨h1.1.trans (Finset.empty_subset _), h1.2.trans (Finset.empty_subset _)⟩
      · exact h1

end MergeSequences

end Papers.arxiv_2601_12385
