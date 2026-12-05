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
public import Papers.arxiv_2601_12385.DecompositionForest
public import Papers.arxiv_2601_12385.LexicalInference
public import Papers.arxiv_2601_12385.ParseTreeMerge
public import Papers.arxiv_2601_12385.DistributionalMatrix
public import Papers.arxiv_2601_12385.SwapPrecision

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Non-Vacuity Witnesses (`arXiv:2601.12385`)

This module formalizes the worked examples from `arXiv:2601.12385` (`main.tex`) and provides
unconditional, non-degenerate joint-hypothesis witnesses for every headline theorem in the
package:

- **Section 2 CFG Example (`main.tex:232-236`)**: `{a^n b^n | n ≥ 1}` via `abGrammar`.
- **Section 3.1 Decomposition Search (`main.tex:296-312`)**: concrete `searchTree` reduction
  under `crucioDecompositionStrategy`.
- **Section 3.2 Lexical Inference (`main.tex:341-545`)**: concrete `refineBoundaries` merge and
  confirmation, Algorithm 1 (`classifyToken`) on a TinyC-style token sample separating `[';']`
  and `['=']` while grouping identifiers `['b']` and `['c']`, and a 3-state `Cslib` lexical DFA
  satisfying `ApproxEquivAccepted` and `lexicalDFA_covers_seeds_and_regular`.
- **Section 3.3 Substrings, Contexts, and Algorithm 2 TinyC Example (`main.tex:590-706`)**:
  exact 6-substring / 6-context cardinality on `"abc"`, plus end-to-end execution of Algorithm 2
  (`inferGrammar` / `inferGrammarForest`) on `E = [";", "a;", "(a);"]`, merging the nested
  clique `{Bubble 3, Bubble 5, Bubble 7}` into a recursive nonterminal generating
  `{ ; } ∪ { (^k a )^k ; | k ≥ 0 }` with `swapPrecision = 1`.
- **Section 4.2 Structural Bias (`main.tex:860`, Table 4)**: concrete instantiation of
  `structural_bias_sampling_vs_swap_precision` at `ε = 1 / 10`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section Section2Example

/-- **Section 2 Worked Example (`main.tex:232-236`)**: The grammar `abGrammar 'a' 'b'` generates
`"ab"` and `"aabb"`, rejects `"aba"`, and witnesses that `abLanguage 'a' 'b'` is context-free. -/
theorem abGrammar_worked_example :
    ['a', 'b'] ∈ (abGrammar 'a' 'b').language ∧
    ['a', 'a', 'b', 'b'] ∈ (abGrammar 'a' 'b').language ∧
    ['a', 'b', 'a'] ∉ (abGrammar 'a' 'b').language ∧
    Language.IsContextFree (abLanguage 'a' 'b') := by
  refine ⟨?_, ?_, ?_, abLanguage_isContextFree 'a' 'b'⟩
  · rw [abGrammar_language, mem_abLanguage_iff]
    exact ⟨1, le_rfl, rfl⟩
  · rw [abGrammar_language, mem_abLanguage_iff]
    exact ⟨2, by omega, rfl⟩
  · rw [abGrammar_language, mem_abLanguage_iff]
    rintro ⟨n, hn, heq⟩
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen
    omega

end Section2Example

section Section31Example

/-- **Section 3.1 Decomposition Search Non-Vacuity Witness (`main.tex:296-312`)**:
Running `searchTree` with `crucioDecompositionStrategy` on `['x', 'a', 'y', 'b', 'z']` under the
predicate requiring both `'a'` and `'b'` returns a strictly shorter, locally minimal valid
subsequence. -/
theorem decomposition_search_witness :
    let P : List Char → Bool := fun w ↦ decide ('a' ∈ w ∧ 'b' ∈ w)
    let w : List Char := ['x', 'a', 'y', 'b', 'z']
    ∃ u : List Char,
      searchTree (crucioDecompositionStrategy Char) P w = some u ∧
      P u = true ∧
      u.length < w.length ∧
      List.Sublist u w ∧
      (∀ c ∈ (crucioDecompositionStrategy Char).children u, P c = false) := by
  let P : List Char → Bool := fun w ↦ decide ('a' ∈ w ∧ 'b' ∈ w)
  let w : List Char := ['x', 'a', 'y', 'b', 'z']
  have hsome : (searchTree (crucioDecompositionStrategy Char) P w).isSome :=
    (searchTree_isSome_iff (crucioDecompositionStrategy Char) P w).mpr (by decide)
  rcases Option.isSome_iff_exists.mp hsome with ⟨u, hu⟩
  refine ⟨u, hu, searchTree_satisfies _ _ _ _ hu, ?_,
    searchTree_sublist _ _ _ _ hu, searchTree_locally_minimal _ _ _ _ hu⟩
  have hle := searchTree_length_le (crucioDecompositionStrategy Char) P w u hu
  have hmin := searchTree_locally_minimal (crucioDecompositionStrategy Char) P w u hu
  have hne : u ≠ w := by
    rintro rfl
    have hc_mem : ['a', 'y', 'b', 'z'] ∈ (crucioDecompositionStrategy Char).children w := by
      rw [crucioDecompositionStrategy_children]
      simp only [List.mem_append]
      left; right
      decide
    have hfalse := hmin ['a', 'y', 'b', 'z'] hc_mem
    have htrue : P ['a', 'y', 'b', 'z'] = true := by decide
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue
  have hlen_ne : u.length ≠ w.length := by
    intro heq
    exact hne ((searchTree_sublist _ _ _ _ hu).eq_of_length heq)
  change u.length < w.length
  omega

end Section31Example

section Section32Example

/-- **Section 3.2.1 Lexical Boundary Refinement Witness (`main.tex:341-394`)**:
On an oracle requiring `'a'` and `'b'` to remain adjacent (`"ab c"` or `"ab  c"`), boundary
refinement merges the unconfirmed boundary between `['a']` and `['b']` while confirming the
grammar-insensitive space boundary before `['c']`. -/
theorem boundary_refinement_witness :
    let O : List Char → Bool := fun w ↦
      decide (w = ['a', 'b', ' ', 'c'] ∨ w = ['a', 'b', ' ', ' ', 'c'])
    let segs : List (List Char) := [['a'], ['b'], [' '], ['c']]
    let refined := refineBoundaries O ' ' segs
    refined = [['a', 'b'], [' '], ['c']] ∧
    refined.flatten = segs.flatten ∧
    refined.length < segs.length := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · exact refineBoundaries_flatten _ ' ' _
  · decide

/-- Concrete TinyC-style oracle for Section 3.2.2 (`main.tex:402-436`), accepting single-character
statement forms `";"` and `"<id>;"` and binary expressions `"<id>=<id>;"` and `"<id>+<id>;"`
for identifiers `'b'` and `'c'`. -/
@[expose] def tinyCLexOracle (w : List Char) : Bool :=
  let isId : Char → Bool := fun ch ↦ ch == 'b' || ch == 'c'
  match w with
  | [';'] => true
  | [x, ';'] => isId x
  | [x, '=', y, ';'] => isId x && isId y
  | [x, '+', y, ';'] => isId x && isId y
  | _ => false

/-- **Section 3.2.2 Algorithm 1 Worked Example (`main.tex:402-485`)**:
Iteratively classifying `[';']`, `['b']`, `['c']`, and `['=']` over TinyC contexts yields a
decision tree satisfying `SatisfiesInvariant` in which identifiers `['b']` and `['c']` share a
leaf while `[';']` and `['=']` are placed in distinct leaves. -/
theorem alg1_tinyC_worked_example :
    let C : List (Context Char) :=
      [ Context.empty,
        ⟨[], [';']⟩,
        ⟨['b'], ['c', ';']⟩,
        ⟨['b', '='], [';']⟩ ]
    let t0 : TokenDecisionTree Char := .leaf ∅
    let t1 := TokenDecisionTree.classifyToken tinyCLexOracle C t0 [';']
    let t2 := TokenDecisionTree.classifyToken tinyCLexOracle C t1 ['b']
    let t3 := TokenDecisionTree.classifyToken tinyCLexOracle C t2 ['c']
    let t4 := TokenDecisionTree.classifyToken tinyCLexOracle C t3 ['=']
    t4.SatisfiesInvariant tinyCLexOracle C.toFinset ∧
    t4.splitContexts ⊆ C.toFinset ∧
    (∃ L ∈ t4.leaves, ['b'] ∈ L ∧ ['c'] ∈ L) ∧
    (¬ ∃ L ∈ t4.leaves, ['b'] ∈ L ∧ [';'] ∈ L) ∧
    (¬ ∃ L ∈ t4.leaves, ['b'] ∈ L ∧ ['='] ∈ L) := by
  let C : List (Context Char) :=
    [ Context.empty,
      ⟨[], [';']⟩,
      ⟨['b'], ['c', ';']⟩,
      ⟨['b', '='], [';']⟩ ]
  let t0 : TokenDecisionTree Char := .leaf ∅
  let t1 := TokenDecisionTree.classifyToken tinyCLexOracle C t0 [';']
  let t2 := TokenDecisionTree.classifyToken tinyCLexOracle C t1 ['b']
  let t3 := TokenDecisionTree.classifyToken tinyCLexOracle C t2 ['c']
  let t4 := TokenDecisionTree.classifyToken tinyCLexOracle C t3 ['=']
  have hsub0 : t0.splitContexts ⊆ C.toFinset := by simp [t0]
  have hsub1 := TokenDecisionTree.classifyToken_splitContexts_subset tinyCLexOracle C t0 [';'] hsub0
  have hsub2 := TokenDecisionTree.classifyToken_splitContexts_subset tinyCLexOracle C t1 ['b'] hsub1
  have hsub3 := TokenDecisionTree.classifyToken_splitContexts_subset tinyCLexOracle C t2 ['c'] hsub2
  have hinv4 := TokenDecisionTree.classifyToken_satisfiesInvariant tinyCLexOracle C t3 ['=']
  have hsub4 := TokenDecisionTree.classifyToken_splitContexts_subset tinyCLexOracle C t3 ['='] hsub3
  have hroot : t4.rootTokens = {['='], ['c'], ['b'], [';']} := by
    simp [t4, t3, t2, t1, t0, TokenDecisionTree.classifyToken_rootTokens]
  have hb_mem : ['b'] ∈ t4.rootTokens := by rw [hroot]; simp
  have hc_mem : ['c'] ∈ t4.rootTokens := by rw [hroot]; simp
  have hs_mem : [';'] ∈ t4.rootTokens := by rw [hroot]; simp
  have he_mem : ['='] ∈ t4.rootTokens := by rw [hroot]; simp
  refine ⟨hinv4, hsub4, ?_, ?_, ?_⟩
  · rw [TokenDecisionTree.same_leaf_iff_context_equiv hinv4 hsub4 ['b'] hb_mem ['c'] hc_mem]
    intro c hc
    simp only [C, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  · rw [TokenDecisionTree.same_leaf_iff_context_equiv hinv4 hsub4 ['b'] hb_mem [';'] hs_mem]
    intro h
    have h0 := h Context.empty (by simp [C])
    simp [Context.plug_empty, tinyCLexOracle] at h0
  · rw [TokenDecisionTree.same_leaf_iff_context_equiv hinv4 hsub4 ['b'] hb_mem ['='] he_mem]
    intro h
    have h1 := h ⟨[], [';']⟩ (by simp [C])
    simp [Context.plug_mk, tinyCLexOracle] at h1

/-- Concrete 3-state `Cslib` DFA recognizing single-character TinyC identifiers `{['b'], ['c']}`
(`main.tex:518-522`). -/
@[expose] def tinyCIdDFA : Cslib.Automata.DA.FinAcc (Fin 3) Char where
  tr := fun s ch ↦
    if s = 0 ∧ (ch = 'b' ∨ ch = 'c') then 1 else 2
  start := 0
  accept := {1}

/-- **Section 3.2.3 Character-Level Lexical Generalization Witness (`main.tex:516-522`)**:
The 3-state `Cslib` DFA `tinyCIdDFA` satisfies `ApproxEquivAccepted` for the identifier leaf
`{['b'], ['c']}` and is proved regular while covering all seed tokens. -/
theorem lexical_dfa_worked_example :
    let S : Finset (List Char) := {['b'], ['c']}
    let C : Finset (Context Char) := {Context.empty, ⟨[], [';']⟩, ⟨['b', '='], [';']⟩}
    let samples : Finset (List Char) := {['b'], ['c'], [';'], ['='], ['b', 'c']}
    ApproxEquivAccepted tinyCLexOracle S C samples
      (Cslib.Automata.Acceptor.language tinyCIdDFA) ∧
    Language.IsRegular (Cslib.Automata.Acceptor.language tinyCIdDFA) ∧
    (∀ s ∈ S, s ∈ Cslib.Automata.Acceptor.language tinyCIdDFA) := by
  let S : Finset (List Char) := {['b'], ['c']}
  let C : Finset (Context Char) := {Context.empty, ⟨[], [';']⟩, ⟨['b', '='], [';']⟩}
  let samples : Finset (List Char) := {['b'], ['c'], [';'], ['='], ['b', 'c']}
  have hmem_b : ['b'] ∈ Cslib.Automata.Acceptor.language tinyCIdDFA := by
    change tinyCIdDFA.mtr tinyCIdDFA.start ['b'] ∈ tinyCIdDFA.accept
    simp [tinyCIdDFA, Cslib.FLTS.mtr]
  have hmem_c : ['c'] ∈ Cslib.Automata.Acceptor.language tinyCIdDFA := by
    change tinyCIdDFA.mtr tinyCIdDFA.start ['c'] ∈ tinyCIdDFA.accept
    simp [tinyCIdDFA, Cslib.FLTS.mtr]
  have hnot_s : [';'] ∉ Cslib.Automata.Acceptor.language tinyCIdDFA := by
    change tinyCIdDFA.mtr tinyCIdDFA.start [';'] ∉ tinyCIdDFA.accept
    simp [tinyCIdDFA, Cslib.FLTS.mtr]
  have hnot_e : ['='] ∉ Cslib.Automata.Acceptor.language tinyCIdDFA := by
    change tinyCIdDFA.mtr tinyCIdDFA.start ['='] ∉ tinyCIdDFA.accept
    simp [tinyCIdDFA, Cslib.FLTS.mtr]
  have hnot_bc : ['b', 'c'] ∉ Cslib.Automata.Acceptor.language tinyCIdDFA := by
    change tinyCIdDFA.mtr tinyCIdDFA.start ['b', 'c'] ∉ tinyCIdDFA.accept
    simp [tinyCIdDFA, Cslib.FLTS.mtr]
  have hacc : ApproxEquivAccepted tinyCLexOracle S C samples
      (Cslib.Automata.Acceptor.language tinyCIdDFA) := by
    rw [approxEquivAccepted_iff]
    constructor
    · intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hmem_b
      · exact hmem_c
    · intro x hx hxin
      simp only [samples, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [tokenOracle_iff]
        intro c hc s hs
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hc with rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> rfl
      · rw [tokenOracle_iff]
        intro c hc s hs
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hc with rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> rfl
      · exact absurd hxin hnot_s
      · exact absurd hxin hnot_e
      · exact absurd hxin hnot_bc
  have hreg := lexicalDFA_covers_seeds_and_regular tinyCIdDFA hacc
  exact ⟨hacc, hreg.1, hreg.2⟩

end Section32Example

section Section33Example

private lemma abc_decomp {l u r : List Char} (hne : u ≠ [])
    (heq : l ++ u ++ r = ['a', 'b', 'c']) :
    (l = [] ∧ u = ['a'] ∧ r = ['b', 'c']) ∨
    (l = ['a'] ∧ u = ['b'] ∧ r = ['c']) ∨
    (l = ['a', 'b'] ∧ u = ['c'] ∧ r = []) ∨
    (l = [] ∧ u = ['a', 'b'] ∧ r = ['c']) ∨
    (l = ['a'] ∧ u = ['b', 'c'] ∧ r = []) ∨
    (l = [] ∧ u = ['a', 'b', 'c'] ∧ r = []) := by
  have hlen : l.length + u.length + r.length = 3 := by
    have := congrArg List.length heq
    simp at this
    omega
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hne
  have hl_eq : l = ['a', 'b', 'c'].take l.length := by
    rw [← heq, List.append_assoc, List.take_left]
  have hu_eq : u = (['a', 'b', 'c'].drop l.length).take u.length := by
    rw [← heq, List.append_assoc, List.drop_left, List.take_left]
  have hr_eq : r = ['a', 'b', 'c'].drop (l.length + u.length) := by
    rw [← heq, ← List.length_append, List.drop_left]
  have hli : l.length ≤ 2 := by omega
  have hui : u.length ≤ 3 := by omega
  generalize hi : l.length = i at hl_eq hu_eq hr_eq hlen hli
  generalize hk : u.length = k at hu_eq hr_eq hlen hu_pos hui
  interval_cases i <;> interval_cases k <;> simp at hl_eq hu_eq hr_eq <;>
    (try omega) <;> simp [hl_eq, hu_eq, hr_eq]

/-- **Section 3.3 Substrings and Contexts Example (`main.tex:590-593,608`)**:
For `"abc"`, there are `6` nonempty substrings and `6` nonempty-substring contexts, and plugging
`'a'` into context `b □ c` inserts `'a'` into the hole to yield `"bac"`. -/
theorem abc_substrings_and_contexts_example :
    (nonemptySubstrings ['a', 'b', 'c']).card = 6 ∧
    (nonemptyContexts ['a', 'b', 'c']).card = 6 ∧
    (Context.mk ['b'] ['c']).plug ['a'] = ['b', 'a', 'c'] := by
  refine ⟨?_, ?_, rfl⟩
  · have hsub : nonemptySubstrings ['a', 'b', 'c'] =
        {['a'], ['b'], ['c'], ['a', 'b'], ['b', 'c'], ['a', 'b', 'c']} := by
      ext u
      rw [mem_nonemptySubstrings_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, l, r, heq⟩
        rcases abc_decomp hne heq with
          ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
          simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨by decide, [], ['b', 'c'], rfl⟩
        · exact ⟨by decide, ['a'], ['c'], rfl⟩
        · exact ⟨by decide, ['a', 'b'], [], rfl⟩
        · exact ⟨by decide, [], ['c'], rfl⟩
        · exact ⟨by decide, ['a'], [], rfl⟩
        · exact ⟨by decide, [], [], rfl⟩
    rw [hsub]
    decide
  · have hctx : nonemptyContexts ['a', 'b', 'c'] =
        { ⟨[], ['b', 'c']⟩, ⟨['a'], ['c']⟩, ⟨['a', 'b'], []⟩,
          ⟨[], ['c']⟩, ⟨['a'], []⟩, ⟨[], []⟩ } := by
      ext ⟨l, r⟩
      rw [mem_nonemptyContexts_iff]
      simp only [Context.plug_mk, Finset.mem_insert, Finset.mem_singleton, Context.mk.injEq]
      constructor
      · rintro ⟨u, hne, heq⟩
        rcases abc_decomp hne heq with
          ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ |
          ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
          simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨['a'], by decide, rfl⟩
        · exact ⟨['b'], by decide, rfl⟩
        · exact ⟨['c'], by decide, rfl⟩
        · exact ⟨['a', 'b'], by decide, rfl⟩
        · exact ⟨['b', 'c'], by decide, rfl⟩
        · exact ⟨['a', 'b', 'c'], by decide, rfl⟩
    rw [hctx]
    simp [Finset.card_insert_of_notMem]

/-- Oracle for the Section 3.3 TinyC worked example (`main.tex:623-706`), accepting the exact
infinite context-free language `{ ";" } ∪ { "("^k ++ "a" ++ ")"^k ++ ";" | k ≥ 0 }`. -/
@[expose] def tinyCOracle (w : List Char) : Bool :=
  w == [';'] ||
  let n := (w.takeWhile (· == '(')).length
  w == List.replicate n '(' ++ ['a'] ++ List.replicate n ')' ++ [';']

/-- Example corpus `E = [";", "a;", "(a);"]` from Section 3.3 (`main.tex:625`). -/
@[expose] def tinyCExamples : List (List Char) :=
  [[';'], ['a', ';'], ['(', 'a', ')', ';']]

/-- Every example in `tinyCExamples` is accepted by `tinyCOracle`. -/
theorem tinyCExamples_valid : ∀ e ∈ tinyCExamples, tinyCOracle e = true := by
  intro e he
  simp only [tinyCExamples, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

/-- Initial flat parse forest `F₀` for `tinyCExamples` (`main.tex:627`). -/
@[expose] def tinyCFlatForest : List (ParseTree Char ℕ) :=
  buildFlatParseTrees (0 : ℕ) tinyCExamples

/-- Merged parse forest `F₁` obtained by merging the clique `{Bubble 3, Bubble 5, Bubble 7}`
into nonterminal `1` (`main.tex:699-706`), yielding rules `0 → ; | 1 ;` and `1 → a | ( 1 )`. -/
@[expose] def tinyCMergedForest : List (ParseTree Char ℕ) :=
  [ .node 0 [.leaf ';'],
    .node 0 [.node 1 [.leaf 'a'], .leaf ';'],
    .node 0 [.node 1 [.leaf '(', .node 1 [.leaf 'a'], .leaf ')'], .leaf ';'] ]

private lemma tinyC_matrixAccepts_helper {u : List Char} {c : Context Char}
    (hu : ∃ w ∈ tinyCExamples, u <:+: w)
    (hc : ∃ w ∈ tinyCExamples, ∃ v, c.plug v = w)
    (hacc : tinyCOracle (c.plug u) = true) :
    matrixAccepts tinyCOracle tinyCExamples u c = true :=
  matrixAccepts_eq_true_iff.mpr
    ⟨mem_exampleSubstrings_iff.mpr hu, mem_exampleContexts_iff.mpr hc, hacc⟩

/-- Concrete generalizing clique step for the Section 3.3 TinyC worked example
(`main.tex:665-706`), merging Bubble 3 (`a` in `a;`), Bubble 5 (`a` in `(a);`), and Bubble 7
(`(a)` in `(a);`) into fresh nonterminal `1` to derive the unseen string `"((a));"`. -/
def tinyCCliqueStep : GeneralizingCliqueStep tinyCOracle tinyCExamples (0 : ℕ) tinyCFlatForest where
  clique := {.span 1 [] 0 1, .span 2 [] 1 2, .span 2 [] 0 3}
  freshNT := 1
  ops := [.wrap 1 [] 0 1, .wrap 2 [] 0 3, .wrap 2 [0] 1 2]
  nextForest := tinyCMergedForest
  freshNT_notMem := fun h1 ↦ by
    have h0 := eq_start_of_mem_forestNonterminals_buildFlatParseTrees h1
    omega
  isClique := by
    have hb3_sub : (BubbleSpec.span 1 [] 0 1 : BubbleSpec ℕ).substrings tinyCFlatForest =
        {['a']} := rfl
    have hb5_sub : (BubbleSpec.span 2 [] 1 2 : BubbleSpec ℕ).substrings tinyCFlatForest =
        {['a']} := rfl
    have hb7_sub : (BubbleSpec.span 2 [] 0 3 : BubbleSpec ℕ).substrings tinyCFlatForest =
        {['(', 'a', ')']} := rfl
    have hb3_ctx : (BubbleSpec.span 1 [] 0 1 : BubbleSpec ℕ).contexts tinyCFlatForest =
        {⟨[], [';']⟩} := rfl
    have hb5_ctx : (BubbleSpec.span 2 [] 1 2 : BubbleSpec ℕ).contexts tinyCFlatForest =
        {⟨['('], [')', ';']⟩} := rfl
    have hb7_ctx : (BubbleSpec.span 2 [] 0 3 : BubbleSpec ℕ).contexts tinyCFlatForest =
        {⟨[], [';']⟩} := rfl
    have hall : ∀ u ∈ ({['a'], ['(', 'a', ')']} : Finset (List Char)),
        ∀ c ∈ ({⟨[], [';']⟩, ⟨['('], [')', ';']⟩} : Finset (Context Char)),
          matrixAccepts tinyCOracle tinyCExamples u c = true := by
      intro u hu c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hc
      rcases hu with rfl | rfl <;> rcases hc with rfl | rfl
      · exact tinyC_matrixAccepts_helper
          ⟨['a', ';'], by simp [tinyCExamples], ⟨[], [';'], rfl⟩⟩
          ⟨['a', ';'], by simp [tinyCExamples], ['a'], rfl⟩ rfl
      · exact tinyC_matrixAccepts_helper
          ⟨['a', ';'], by simp [tinyCExamples], ⟨[], [';'], rfl⟩⟩
          ⟨['(', 'a', ')', ';'], by simp [tinyCExamples], ['a'], rfl⟩ rfl
      · exact tinyC_matrixAccepts_helper
          ⟨['(', 'a', ')', ';'], by simp [tinyCExamples], ⟨[], [';'], rfl⟩⟩
          ⟨['a', ';'], by simp [tinyCExamples], ['a'], rfl⟩ rfl
      · exact tinyC_matrixAccepts_helper
          ⟨['(', 'a', ')', ';'], by simp [tinyCExamples], ⟨[], [';'], rfl⟩⟩
          ⟨['(', 'a', ')', ';'], by simp [tinyCExamples], ['a'], rfl⟩ rfl
    intro x hx y hy hxy
    rw [swapGraph_adj]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine ⟨hxy, fun u hu c hc ↦ hall u ?_ c ?_⟩
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [hb3_sub, hb5_sub, hb7_sub, Finset.mem_union, Finset.mem_singleton] at hu <;>
        (rcases hu with rfl | rfl <;> simp)
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [hb3_ctx, hb5_ctx, hb7_ctx, Finset.mem_union, Finset.mem_singleton] at hc <;>
        (rcases hc with rfl | rfl <;> simp)
  realizes := by
    let b3 : BubbleSpec ℕ := .span 1 [] 0 1
    let b5 : BubbleSpec ℕ := .span 2 [] 1 2
    let b7 : BubbleSpec ℕ := .span 2 [] 0 3
    let K : Finset (BubbleSpec ℕ) := {b3, b5, b7}
    let F1 : List (ParseTree Char ℕ) :=
      [ .node 0 [.leaf ';'],
        .node 0 [.node 1 [.leaf 'a'], .leaf ';'],
        .node 0 [.leaf '(', .leaf 'a', .leaf ')', .leaf ';'] ]
    let F2 : List (ParseTree Char ℕ) :=
      [ .node 0 [.leaf ';'],
        .node 0 [.node 1 [.leaf 'a'], .leaf ';'],
        .node 0 [.node 1 [.leaf '(', .leaf 'a', .leaf ')'], .leaf ';'] ]
    have hb3_sub : b3.substrings tinyCFlatForest = {['a']} := rfl
    have hb7_sub : b7.substrings tinyCFlatForest = {['(', 'a', ')']} := rfl
    have hb3_ctx : b3.contexts tinyCFlatForest = {⟨[], [';']⟩} := rfl
    have hb5_ctx : b5.contexts tinyCFlatForest = {⟨['('], [')', ';']⟩} := rfl
    have ha_sub : ['a'] ∈ K.biUnion fun b ↦ b.substrings tinyCFlatForest :=
      Finset.mem_biUnion.mpr ⟨b3, by simp [K], by simp [hb3_sub]⟩
    have hpa_sub : ['(', 'a', ')'] ∈ K.biUnion fun b ↦ b.substrings tinyCFlatForest :=
      Finset.mem_biUnion.mpr ⟨b7, by simp [K], by simp [hb7_sub]⟩
    have hc1_ctx : (⟨[], [';']⟩ : Context Char) ∈ K.biUnion fun b ↦ b.contexts tinyCFlatForest :=
      Finset.mem_biUnion.mpr ⟨b3, by simp [K], by simp [hb3_ctx]⟩
    have hc2_ctx : (⟨['('], [')', ';']⟩ : Context Char) ∈
        K.biUnion fun b ↦ b.contexts tinyCFlatForest :=
      Finset.mem_biUnion.mpr ⟨b5, by simp [K], by simp [hb5_ctx]⟩
    exact RealizesMerge.wrap (F₁ := F1) (u := ['a']) (c := ⟨[], [';']⟩)
      rfl rfl rfl ha_sub hc1_ctx <|
      RealizesMerge.wrap (F₁ := F2) (u := ['(', 'a', ')']) (c := ⟨[], [';']⟩)
        rfl rfl rfl hpa_sub hc1_ctx <|
        RealizesMerge.wrap (F₁ := tinyCMergedForest) (u := ['a']) (c := ⟨['('], [')', ';']⟩)
          rfl rfl rfl ha_sub hc2_ctx (RealizesMerge.nil tinyCMergedForest)
  generalizes := by
    refine ⟨['(', '(', 'a', ')', ')', ';'], ?_, ?_⟩
    · refine mem_swapSet_iff.mpr ⟨1, ?_, ['(', 'a', ')'], ?_, ⟨['('], [')', ';']⟩, ?_, rfl⟩
      · refine mem_forestNonterminals_iff.mpr
          ⟨.node 0 [.node 1 [.leaf 'a'], .leaf ';'], by simp [tinyCMergedForest], by simp⟩
      · refine mem_forestSubstrings_iff.mpr
          ⟨.node 0 [.node 1 [.leaf '(', .node 1 [.leaf 'a'], .leaf ')'], .leaf ';'],
            by simp [tinyCMergedForest], by simp⟩
      · refine mem_forestContexts_iff.mpr
          ⟨.node 0 [.node 1 [.leaf '(', .node 1 [.leaf 'a'], .leaf ')'], .leaf ';'],
            by simp [tinyCMergedForest], by simp [Context.shift_empty]⟩
    · intro hmem
      have hflat : (toGrammar (0 : ℕ) tinyCFlatForest).language =
          { w : List Char | w ∈ tinyCExamples } :=
        toGrammar_buildFlatParseTrees_language 0 tinyCExamples
      rw [hflat] at hmem
      change ['(', '(', 'a', ')', ')', ';'] ∈ tinyCExamples at hmem
      simp [tinyCExamples] at hmem

/-- Single-step clique selector executing the Section 3.3 TinyC worked example (`main.tex:699`). -/
def tinyCSelect (F : List (ParseTree Char ℕ)) :
    Option (GeneralizingCliqueStep tinyCOracle tinyCExamples (0 : ℕ) F) :=
  if h : F = tinyCFlatForest then some (h ▸ tinyCCliqueStep) else none

private lemma tinyCMergedForest_derives_nested_X (k : ℕ) :
    (toGrammar (0 : ℕ) tinyCMergedForest).Derives [.nonterminal 1]
      ((List.replicate k '(' ++ ['a'] ++ List.replicate k ')').map Symbol.terminal) := by
  have hr_a : (⟨1, [.terminal 'a']⟩ : ContextFreeRule Char ℕ) ∈ forestRules tinyCMergedForest := by
    rw [mem_forestRules_iff]
    exact ⟨.node 0 [.node 1 [.leaf 'a'], .leaf ';'], by simp [tinyCMergedForest], by simp⟩
  have hr_p : (⟨1, [.terminal '(', .nonterminal 1, .terminal ')']⟩ : ContextFreeRule Char ℕ) ∈
      forestRules tinyCMergedForest := by
    rw [mem_forestRules_iff]
    exact ⟨.node 0 [.node 1 [.leaf '(', .node 1 [.leaf 'a'], .leaf ')'], .leaf ';'],
      by simp [tinyCMergedForest], by simp⟩
  induction k with
  | zero =>
    exact ContextFreeGrammar.Produces.single ⟨_, hr_a, ContextFreeRule.Rewrites.input_output⟩
  | succ k ih =>
    have hstep : (toGrammar (0 : ℕ) tinyCMergedForest).Produces [.nonterminal 1]
        [.terminal '(', .nonterminal 1, .terminal ')'] :=
      ⟨_, hr_p, ContextFreeRule.Rewrites.input_output⟩
    have hmid : (toGrammar (0 : ℕ) tinyCMergedForest).Derives
        [.terminal '(', .nonterminal 1, .terminal ')']
        ([.terminal '('] ++
          (List.replicate k '(' ++ ['a'] ++ List.replicate k ')').map Symbol.terminal ++
          [.terminal ')']) := by
      have h1 := ih.append_left [.terminal '(']
      have h2 := h1.append_right [.terminal ')']
      simpa [List.append_assoc] using h2
    have hres := hstep.single.trans hmid
    have heq : [.terminal '('] ++
        (List.replicate k '(' ++ ['a'] ++ List.replicate k ')').map Symbol.terminal ++
        [.terminal ')'] =
        ((List.replicate (k + 1) '(' ++ ['a'] ++ List.replicate (k + 1) ')').map
          Symbol.terminal : List (Symbol Char ℕ)) := by
      simp only [List.map_append, List.map_replicate, List.map_cons,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [List.replicate_succ, List.replicate_succ']
      simp
    rwa [heq] at hres

/-- **Section 3.3 Algorithm 2 End-to-End Worked Example and Non-Vacuity Witness
(`main.tex:623-706,868-880`)**:
Running `inferGrammarForest` / `inferGrammar` on the TinyC corpus `E = [";", "a;", "(a);"]`
returns `tinyCMergedForest`, satisfies `FirstOrderSwapCorrect`, achieves `swapPrecision = 1`,
accepts every training example, and generalizes from 3 finite examples to the entire infinite
recursive family `{(^k a )^k ; | k ≥ 0}` (including unseen `"((a));"`). -/
theorem alg2_tinyC_worked_example :
    let F_final := inferGrammarForest tinyCOracle tinyCExamples 0 tinyCExamples_valid tinyCSelect
    let G_final := inferGrammar tinyCOracle tinyCExamples 0 tinyCExamples_valid tinyCSelect
    F_final = tinyCMergedForest ∧
    FirstOrderSwapCorrect F_final (oracleLanguage tinyCOracle) ∧
    swapPrecision F_final (oracleLanguage tinyCOracle) = 1 ∧
    (∀ e ∈ tinyCExamples, e ∈ G_final.language) ∧
    (∀ k : ℕ, List.replicate k '(' ++ ['a'] ++ List.replicate k ')' ++ [';'] ∈ G_final.language) ∧
    ['(', '(', 'a', ')', ')', ';'] ∉ tinyCExamples := by
  have hF_eq : inferGrammarForest tinyCOracle tinyCExamples 0 tinyCExamples_valid tinyCSelect =
      tinyCMergedForest := by
    rw [inferGrammarForest_eq]
    have hinit : (initialInferenceState tinyCOracle tinyCExamples 0 tinyCExamples_valid).forest =
        tinyCFlatForest := initialInferenceState_forest _ _ _ _
    have hsel0 : tinyCSelect
        (initialInferenceState tinyCOracle tinyCExamples 0 tinyCExamples_valid).forest =
        some (hinit ▸ tinyCCliqueStep) := by
      simp [tinyCSelect, hinit]
    rw [inferGrammarLoop_eq_some hsel0]
    have hnext : ∀ {F : List (ParseTree Char ℕ)} (h : F = tinyCFlatForest),
        (h ▸ tinyCCliqueStep).nextForest = tinyCMergedForest := by
      intro F h; subst h; rfl
    have hne : (hinit ▸ tinyCCliqueStep).nextForest ≠ tinyCFlatForest := by
      rw [hnext hinit]
      intro h
      have h1 : (1 : ℕ) ∈ forestNonterminals tinyCMergedForest :=
        mem_forestNonterminals_iff.mpr
          ⟨.node 0 [.node 1 [.leaf 'a'], .leaf ';'], by simp [tinyCMergedForest], by simp⟩
      rw [h] at h1
      exact tinyCCliqueStep.freshNT_notMem h1
    have hsel1 : tinyCSelect (hinit ▸ tinyCCliqueStep).nextForest = none := by
      simp [tinyCSelect, hne]
    rw [inferGrammarLoop_eq_none hsel1]
    exact hnext hinit
  have hcorr := inferGrammar_correct tinyCOracle tinyCExamples 0 tinyCExamples_valid tinyCSelect
  have hsp := swapPrecision_inferGrammar_eq_one tinyCOracle tinyCExamples 0 (by decide)
    tinyCExamples_valid tinyCSelect
  refine ⟨hF_eq, hcorr.1, hsp, hcorr.2.1, ?_, by decide⟩
  intro k
  rw [inferGrammar_eq, hF_eq, ContextFreeGrammar.mem_language_iff]
  have hrS : (⟨0, [.nonterminal 1, .terminal ';']⟩ : ContextFreeRule Char ℕ) ∈
      forestRules tinyCMergedForest := by
    rw [mem_forestRules_iff]
    exact ⟨.node 0 [.node 1 [.leaf 'a'], .leaf ';'], by simp [tinyCMergedForest], by simp⟩
  have h1 : (toGrammar (0 : ℕ) tinyCMergedForest).Produces [.nonterminal 0]
      [.nonterminal 1, .terminal ';'] :=
    ⟨_, hrS, ContextFreeRule.Rewrites.input_output⟩
  have h2 := (tinyCMergedForest_derives_nested_X k).append_right [.terminal ';']
  have h3 := h1.single.trans h2
  simpa [List.append_assoc] using h3

end Section33Example

section Section42Example

/-- **Section 4.2 Structural Bias Non-Vacuity Witness (`main.tex:860`, Table 4)**:
Concrete instantiation of `structural_bias_sampling_vs_swap_precision` at `ε = 1 / 10`. -/
theorem structural_bias_witness :
    ∃ (k m : ℕ),
      let G := biasedGrammar k
      let L := abLanguage 'a' 'b'
      let testSet := abTestSet m
      let F := biasedTestForest m
      testSet.Nonempty ∧
      (∀ w ∈ testSet, w ∈ L) ∧
      (∀ t ∈ F, t.rules ⊆ G.rules) ∧
      grammarRecall G testSet = 1 ∧
      (9 : ℝ) / 10 ≤ startRulePrecision G L ∧
      swapPrecision F L ≤ (1 : ℝ) / 10 ∧
      f1Score (swapPrecision F L) (grammarRecall G testSet) ≤ (1 : ℝ) / 5 := by
  have h := structural_bias_sampling_vs_swap_precision (ε := (1 : ℝ) / 10) (by norm_num)
  rcases h with ⟨k, m, hne, hsub, hrules, hrec, hsr, hsp, hf1⟩
  exact ⟨k, m, hne, hsub, hrules, hrec, by linarith, hsp, by linarith⟩

end Section42Example

end Papers.arxiv_2601_12385
