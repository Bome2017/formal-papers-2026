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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2601_12385.Defs
public import Papers.arxiv_2601_12385.ParseTreeMerge

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Distributional Matrix Based Grammar Inference (`arXiv:2601.12385`, Section 3.3 & Algorithm 2)

This module formalizes the distributional matrix, swap graph, clique merging soundness, and
Algorithm 2 (`InferGrammar`) termination and correctness from Section 3.3 (`main.tex:557-733`):

- **Distributional Matrix (`main.tex:604-622`)**: `distributionalMatrix` (`M[i, j] ∈ {0, 1}`),
  oracle-free matrix lookup `matrixAccepts`, and proofs that all substrings and contexts of
  yield-preserving parse forests remain inside `M(E)` (`forestSubstrings_subset_examples`,
  `forestContexts_subset_examples`).
- **Swap Graph and Clique Merging (`main.tex:676-733`)**: `BubbleSpec`, `swapGraph` as a
  `Mathlib` `SimpleGraph`, clique soundness (`swapGraph_clique_sound`), preservation of
  first-order swap correctness under arbitrary clique merges (`cliqueMerge_firstOrderSwapCorrect`,
  `maximalClique_merge_firstOrderSwapCorrect`), and a matrix-boundary witness (`main.tex:684`).
- **Algorithm 2 Termination & End-to-End Correctness (`main.tex:557-579,587,724-733`)**:
  `inferGrammarLoop`, `inferGrammarForest`, and `inferGrammar` proved terminating via the finite
  matrix-coverage measure (`generalizingStep_card_lt`) and proved correct (`inferGrammar_correct`).
- **Sharpness (`main.tex:733,1070`)**: `firstOrderSwapCorrect_not_implies_perfect_precision`,
  showing that first-order swap correctness does not imply perfect precision (`L(G) ≤ L`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section MatrixDefinition

/-- The distributional matrix `M` over all substrings and contexts of example list `E`
(`main.tex:604-622`): entry `(s, c)` equals `1` if `oracle (c.plug s) = true` and `0`
otherwise. -/
@[expose] def distributionalMatrix {T : Type*} [DecidableEq T]
    (oracle : List T → Bool) (E : List (List T)) :
    Matrix { s : List T // s ∈ exampleSubstrings E }
      { c : Context T // c ∈ exampleContexts E } ℕ :=
  Matrix.of fun s c ↦ if oracle (c.val.plug s.val) then 1 else 0

/-- Matrix lookup predicate reading exclusively from `distributionalMatrix oracle E` with no
additional oracle queries (`main.tex:605,679,708`). -/
@[expose] def matrixAccepts {T : Type*} [DecidableEq T]
    (oracle : List T → Bool) (E : List (List T)) (u : List T) (c : Context T) : Bool :=
  if hu : u ∈ exampleSubstrings E then
    if hc : c ∈ exampleContexts E then
      distributionalMatrix oracle E ⟨u, hu⟩ ⟨c, hc⟩ == 1
    else false
  else false

/-- `matrixAccepts` returns `true` iff `u` is an example substring, `c` is an example context,
and the oracle accepts `c.plug u`. -/
theorem matrixAccepts_eq_true_iff {T : Type*} [DecidableEq T]
    {oracle : List T → Bool} {E : List (List T)} {u : List T} {c : Context T} :
    matrixAccepts oracle E u c = true ↔
      u ∈ exampleSubstrings E ∧ c ∈ exampleContexts E ∧ oracle (c.plug u) = true := by
  unfold matrixAccepts
  by_cases hu : u ∈ exampleSubstrings E
  · by_cases hc : c ∈ exampleContexts E
    · simp only [hu, hc, ↓reduceDIte, distributionalMatrix, Matrix.of_apply]
      cases oracle (c.plug u) <;> simp
    · simp [hu, hc]
  · simp [hu]

/-- The finite set of oracle-accepted strings representable as `c.plug u` from entries of the
distributional matrix `M(E)`. -/
@[expose] def matrixAcceptedWords {T : Type*} [DecidableEq T]
    (oracle : List T → Bool) (E : List (List T)) : Finset (List T) :=
  (contextProductFinset (exampleSubstrings E) (exampleContexts E)).filter fun w ↦ oracle w

theorem mem_matrixAcceptedWords_iff {T : Type*} [DecidableEq T]
    {oracle : List T → Bool} {E : List (List T)} {w : List T} :
    w ∈ matrixAcceptedWords oracle E ↔
      (∃ u ∈ exampleSubstrings E, ∃ c ∈ exampleContexts E, c.plug u = w) ∧
      oracle w = true := by
  simp [matrixAcceptedWords, mem_contextProductFinset_iff]

theorem plug_mem_matrixAcceptedWords_of_matrixAccepts {T : Type*} [DecidableEq T]
    {oracle : List T → Bool} {E : List (List T)} {u : List T} {c : Context T}
    (h : matrixAccepts oracle E u c = true) :
    c.plug u ∈ matrixAcceptedWords oracle E := by
  rcases matrixAccepts_eq_true_iff.mp h with ⟨hu, hc, hacc⟩
  exact mem_matrixAcceptedWords_iff.mpr ⟨⟨u, hu, c, hc, rfl⟩, hacc⟩

/-- **Oracle-Freeness (Substrings, `main.tex:587,679`)**: Every nonterminal substring in any
parse-tree forest `F` whose tree yields match `E` is already a row of `distributionalMatrix`. -/
theorem forestSubstrings_subset_examples {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {E : List (List T)} (hE : F.map ParseTree.yield = E) (x : NT) :
    forestSubstrings F x ⊆ exampleSubstrings E := by
  intro u hu
  rcases mem_forestSubstrings_iff.mp hu with ⟨t, ht, hut⟩
  rw [mem_exampleSubstrings_iff]
  refine ⟨t.yield, ?_, ParseTree.mem_substringsOf_isInfix hut⟩
  rw [← hE]
  exact List.mem_map_of_mem ht

/-- **Oracle-Freeness (Contexts, `main.tex:587,679`)**: Every nonterminal context in any
parse-tree forest `F` whose tree yields match `E` is already a column of `distributionalMatrix`. -/
theorem forestContexts_subset_examples {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {E : List (List T)} (hE : F.map ParseTree.yield = E) (x : NT) :
    forestContexts F x ⊆ exampleContexts E := by
  intro c hc
  rcases mem_forestContexts_iff.mp hc with ⟨t, ht, hct⟩
  rcases ParseTree.mem_contextsOf_exists_plug hct with ⟨u, _, hplug⟩
  rw [mem_exampleContexts_iff]
  refine ⟨t.yield, ?_, u, by simpa using hplug⟩
  rw [← hE]
  exact List.mem_map_of_mem ht

/-- Every string in `swapSet F` of a first-order swap-correct forest with yields `E` lies in the
finite matrix-accepted set `matrixAcceptedWords oracle E`. -/
theorem swapSet_subset_matrixAcceptedWords {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {F : List (ParseTree T NT)} {E : List (List T)}
    (hE : F.map ParseTree.yield = E)
    (hswap : FirstOrderSwapCorrect F (oracleLanguage oracle)) :
    swapSet F ⊆ matrixAcceptedWords oracle E := by
  intro w hw
  rcases mem_swapSet_iff.mp hw with ⟨x, _, u, hu, c, hc, rfl⟩
  rw [mem_matrixAcceptedWords_iff]
  refine ⟨⟨u, forestSubstrings_subset_examples hE x hu,
    c, forestContexts_subset_examples hE x hc, rfl⟩, ?_⟩
  exact (mem_oracleLanguage_iff oracle (c.plug u)).mp (hswap.mem hw)

end MatrixDefinition

section SwapGraphAndCliques

/-- A candidate bubble in a parse-tree forest (`main.tex:679-685`): either an existing
nonterminal symbol (representing all its occurrences in `F`) or a contiguous sibling span
`[lo, hi)` at `(treeIdx, path)`. -/
inductive BubbleSpec (NT : Type*) where
  /-- An existing nonterminal bubble (`main.tex:683`). -/
  | nonterminal (nt : NT) : BubbleSpec NT
  /-- A contiguous sibling span bubble at tree `treeIdx`, path `path`, slice `[lo, hi)`. -/
  | span (treeIdx : ℕ) (path : List ℕ) (lo hi : ℕ) : BubbleSpec NT
  deriving DecidableEq, Repr

namespace BubbleSpec

/-- Substrings associated with a bubble in forest `F` (`main.tex:683`). -/
@[expose] def substrings {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) : BubbleSpec NT → Finset (List T)
  | .nonterminal y => forestSubstrings F y
  | .span k path lo hi =>
    match forestSpanYield F k path lo hi with
    | some u => {u}
    | none => ∅

/-- Parse-tree contexts associated with a bubble in forest `F` (`main.tex:684`). -/
@[expose] def contexts {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) : BubbleSpec NT → Finset (Context T)
  | .nonterminal y => forestContexts F y
  | .span k path lo hi =>
    match forestSpanContext F k path lo hi with
    | some c => {c}
    | none => ∅

/-- Any single bubble `b` in a first-order swap-correct forest `F` with valid yields `E ⊆ L`
is self-consistent in `distributionalMatrix oracle E`. -/
theorem self_consistent {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {F : List (ParseTree T NT)} {E : List (List T)}
    (hE : F.map ParseTree.yield = E)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (hswap : FirstOrderSwapCorrect F (oracleLanguage oracle))
    (b : BubbleSpec NT) :
    ∀ u ∈ b.substrings F, ∀ c ∈ b.contexts F, matrixAccepts oracle E u c = true := by
  cases b with
  | nonterminal y =>
    intro u hu c hc
    rw [matrixAccepts_eq_true_iff]
    refine ⟨forestSubstrings_subset_examples hE y hu,
      forestContexts_subset_examples hE y hc, ?_⟩
    have hy : y ∈ forestNonterminals F := by
      rcases mem_forestSubstrings_iff.mp hu with ⟨t, ht, hut⟩
      exact mem_forestNonterminals_iff.mpr ⟨t, ht,
        ParseTree.mem_nonterminals_iff_substringsOf_nonempty.mpr ⟨u, hut⟩⟩
    exact (mem_oracleLanguage_iff oracle _).mp ((firstOrderSwapCorrect_iff.mp hswap) y hy u hu c hc)
  | span k path lo hi =>
    intro u hu c hc
    simp only [substrings] at hu
    simp only [contexts] at hc
    cases hy : forestSpanYield F k path lo hi with
    | none => simp [hy] at hu
    | some u₀ =>
      cases hctx : forestSpanContext F k path lo hi with
      | none => simp [hctx] at hc
      | some c₀ =>
        simp only [hy, Finset.mem_singleton] at hu
        simp only [hctx, Finset.mem_singleton] at hc
        subst hu hc
        rcases forestSpanYield_plug_context hy hctx with ⟨t, ht, hplug⟩
        have ht_mem : t.yield ∈ E := by
          rw [← hE]
          exact List.mem_map_of_mem ht
        rw [matrixAccepts_eq_true_iff]
        refine ⟨mem_exampleSubstrings_iff.mpr
            ⟨t.yield, ht_mem, ⟨c.prefixWord, c.suffixWord,
              (Context.plug_eq_append c u).symm.trans hplug⟩⟩,
          mem_exampleContexts_iff.mpr ⟨t.yield, ht_mem, u, hplug⟩, ?_⟩
        rw [hplug]
        exact hvalid t.yield ht_mem

end BubbleSpec

/-- **The Swap Graph (`main.tex:676-710`)**: An undirected `Mathlib` `SimpleGraph` over candidate
bubbles in `F`, where two distinct bubbles are adjacent iff all substrings of either bubble can be
plugged into all contexts of either bubble according to the distributional matrix `M(E)` — using
zero additional oracle queries (`main.tex:679,708`). -/
def swapGraph {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (F : List (ParseTree T NT)) :
    SimpleGraph (BubbleSpec NT) where
  Adj b₁ b₂ :=
    b₁ ≠ b₂ ∧
    ∀ u ∈ b₁.substrings F ∪ b₂.substrings F,
    ∀ c ∈ b₁.contexts F ∪ b₂.contexts F,
      matrixAccepts oracle E u c = true
  symm := ⟨fun b₁ b₂ ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, fun u hu c hc ↦ h u ?_ c ?_⟩
    · rwa [Finset.union_comm]
    · rwa [Finset.union_comm]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `swapGraph` (`main.tex:676-710`). -/
theorem swapGraph_adj {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {F : List (ParseTree T NT)}
    {b₁ b₂ : BubbleSpec NT} :
    (swapGraph oracle E F).Adj b₁ b₂ ↔
      b₁ ≠ b₂ ∧
      ∀ u ∈ b₁.substrings F ∪ b₂.substrings F,
      ∀ c ∈ b₁.contexts F ∪ b₂.contexts F,
        matrixAccepts oracle E u c = true :=
  Iff.rfl

/-- **Clique Soundness Theorem (`main.tex:710,726`)**: Every pair `(u, c)` formed from the union
of substrings and the union of contexts of any clique `K` in `swapGraph oracle E F` is accepted by
the distributional matrix (and therefore belongs to the target language). -/
theorem swapGraph_clique_sound {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {F : List (ParseTree T NT)}
    (hE : F.map ParseTree.yield = E)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (hswap : FirstOrderSwapCorrect F (oracleLanguage oracle))
    {K : Finset (BubbleSpec NT)}
    (hK : (swapGraph oracle E F).IsClique (K : Set (BubbleSpec NT))) :
    ∀ u ∈ K.biUnion (fun b ↦ b.substrings F),
    ∀ c ∈ K.biUnion (fun b ↦ b.contexts F),
      matrixAccepts oracle E u c = true := by
  intro u hu c hc
  rw [Finset.mem_biUnion] at hu hc
  rcases hu with ⟨b₁, hb₁, hub₁⟩
  rcases hc with ⟨b₂, hb₂, hcb₂⟩
  by_cases heq : b₁ = b₂
  · subst heq
    exact BubbleSpec.self_consistent hE hvalid hswap b₁ u hub₁ c hcb₂
  · have hadj : (swapGraph oracle E F).Adj b₁ b₂ := hK hb₁ hb₂ heq
    exact hadj.2 u (Finset.mem_union_left _ hub₁) c (Finset.mem_union_right _ hcb₂)

/-- **First-Order Swap Correctness Preservation under Clique Merging (`main.tex:587,710,726`)**:
Merging any clique `K` in `swapGraph oracle E F` into a fresh nonterminal `X ∉ forestNonterminals F`
preserves `FirstOrderSwapCorrect` with respect to `oracleLanguage oracle`. -/
theorem cliqueMerge_firstOrderSwapCorrect {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {F F' : List (ParseTree T NT)}
    {start X : NT} {K : Finset (BubbleSpec NT)} {ops : List (MergeOp NT)}
    (hE : F.map ParseTree.yield = E)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (hswap : FirstOrderSwapCorrect F (oracleLanguage oracle))
    (hfresh : X ∉ forestNonterminals F)
    (hK : (swapGraph oracle E F).IsClique (K : Set (BubbleSpec NT)))
    (hmerge : RealizesMerge start X
      (K.biUnion fun b ↦ b.substrings F) (K.biUnion fun b ↦ b.contexts F) F ops F') :
    FirstOrderSwapCorrect F' (oracleLanguage oracle) := by
  have hsound := swapGraph_clique_sound hE hvalid hswap hK
  have hbounds := hmerge.substrings_contexts_bound
  have hsubX_empty : forestSubstrings F X = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases mem_forestSubstrings_iff.mp hu with ⟨t, ht, hut⟩
    exact hfresh (mem_forestNonterminals_iff.mpr
      ⟨t, ht, ParseTree.mem_nonterminals_iff_substringsOf_nonempty.mpr ⟨u, hut⟩⟩)
  have hctxX_empty : forestContexts F X = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rcases mem_forestContexts_iff.mp hc with ⟨t, ht, hct⟩
    rcases ParseTree.mem_contextsOf_exists_plug hct with ⟨u, hut, _⟩
    exact hfresh (mem_forestNonterminals_iff.mpr
      ⟨t, ht, ParseTree.mem_nonterminals_iff_substringsOf_nonempty.mpr ⟨u, hut⟩⟩)
  rw [firstOrderSwapCorrect_iff]
  intro z _ u hu c hc
  by_cases hzX : z = X
  · subst hzX
    have hu' : u ∈ K.biUnion fun b ↦ b.substrings F := by
      have h := hbounds.1 hu
      simpa [hsubX_empty] using h
    have hc' : c ∈ K.biUnion fun b ↦ b.contexts F := by
      have h := hbounds.2.1 hc
      simpa [hctxX_empty] using h
    exact (mem_oracleLanguage_iff oracle _).mpr
      (matrixAccepts_eq_true_iff.mp (hsound u hu' c hc')).2.2
  · have hu' : u ∈ forestSubstrings F z := (hbounds.2.2 z hzX).1 hu
    have hc' : c ∈ forestContexts F z := (hbounds.2.2 z hzX).2 hc
    have hzF : z ∈ forestNonterminals F := by
      rcases mem_forestSubstrings_iff.mp hu' with ⟨t, ht, hut⟩
      exact mem_forestNonterminals_iff.mpr
        ⟨t, ht, ParseTree.mem_nonterminals_iff_substringsOf_nonempty.mpr ⟨u, hut⟩⟩
    exact (firstOrderSwapCorrect_iff.mp hswap) z hzF u hu' c hc'

/-- **Maximal Clique Corollary (`main.tex:726`)**: In particular, merging any maximal clique
`Maximal (swapGraph oracle E F).IsClique K` preserves first-order swap correctness. -/
theorem maximalClique_merge_firstOrderSwapCorrect {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {F F' : List (ParseTree T NT)}
    {start X : NT} {K : Finset (BubbleSpec NT)} {ops : List (MergeOp NT)}
    (hE : F.map ParseTree.yield = E)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (hswap : FirstOrderSwapCorrect F (oracleLanguage oracle))
    (hfresh : X ∉ forestNonterminals F)
    (hK : Maximal (fun s : Set (BubbleSpec NT) ↦ (swapGraph oracle E F).IsClique s)
      (K : Set (BubbleSpec NT)))
    (hmerge : RealizesMerge start X
      (K.biUnion fun b ↦ b.substrings F) (K.biUnion fun b ↦ b.contexts F) F ops F') :
    FirstOrderSwapCorrect F' (oracleLanguage oracle) :=
  cliqueMerge_firstOrderSwapCorrect hE hvalid hswap hfresh hK.prop hmerge

end SwapGraphAndCliques

section Algorithm2

/-- Data certifying one valid generalizing clique-merge iteration of Algorithm 2's `while` loop
(`main.tex:566-575,728-732`). -/
structure GeneralizingCliqueStep {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT) (F : List (ParseTree T NT)) where
  /-- Selected clique `C_merge` in the current swap graph (`main.tex:569`). -/
  clique : Finset (BubbleSpec NT)
  /-- Proof that `clique` is a clique in `swapGraph oracle E F`. -/
  isClique : (swapGraph oracle E F).IsClique (clique : Set (BubbleSpec NT))
  /-- Fresh nonterminal introduced for the merged bubble class. -/
  freshNT : NT
  /-- Freshness of `freshNT`. -/
  freshNT_notMem : freshNT ∉ forestNonterminals F
  /-- Concrete elementary merge operations realizing `clique`. -/
  ops : List (MergeOp NT)
  /-- Resulting parse-tree forest after `mergeBubbles`. -/
  nextForest : List (ParseTree T NT)
  /-- Proof that `ops` realizes the clique merge from `F` to `nextForest`. -/
  realizes : RealizesMerge start freshNT
    (clique.biUnion fun b ↦ b.substrings F) (clique.biUnion fun b ↦ b.contexts F)
    F ops nextForest
  /-- Generalization witness (`main.tex:729`): merging produces a first-order swap string not yet
  generated by `toGrammar start F`. -/
  generalizes : ∃ w ∈ swapSet nextForest, w ∉ (toGrammar start F).language

/-- Finite set of matrix-accepted strings not yet covered by `toGrammar start F`. -/
noncomputable def uncoveredMatrixWords {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (F : List (ParseTree T NT)) : Finset (List T) := by
  classical
  exact (matrixAcceptedWords oracle E).filter fun w ↦ w ∉ (toGrammar start F).language

/-- **Strict Termination Measure Decrease (Algorithm 2, `main.tex:566-575,728-732`)**: Every
generalizing clique-merge iteration strictly decreases the number of uncovered matrix-accepted
strings. -/
theorem generalizingStep_card_lt {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {start : NT} {F : List (ParseTree T NT)}
    (hE : F.map ParseTree.yield = E)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (hroots : ∀ t ∈ F, t.rootSymbol = .nonterminal start)
    (hswap : FirstOrderSwapCorrect F (oracleLanguage oracle))
    (step : GeneralizingCliqueStep oracle E start F) :
    (uncoveredMatrixWords oracle E start step.nextForest).card <
      (uncoveredMatrixWords oracle E start F).card := by
  classical
  have hswap' : FirstOrderSwapCorrect step.nextForest (oracleLanguage oracle) :=
    cliqueMerge_firstOrderSwapCorrect hE hvalid hswap step.freshNT_notMem
      step.isClique step.realizes
  have hE' : step.nextForest.map ParseTree.yield = E := by
    rw [step.realizes.yields_eq, hE]
  have hroots' : ∀ t ∈ step.nextForest, t.rootSymbol = .nonterminal start :=
    step.realizes.roots_preserved hroots
  have hmono : (toGrammar start F).language ≤ (toGrammar start step.nextForest).language :=
    step.realizes.language_mono
  have hsub : uncoveredMatrixWords oracle E start step.nextForest ⊆
      uncoveredMatrixWords oracle E start F := by
    intro w hw
    simp only [uncoveredMatrixWords, Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, fun hmem ↦ hw.2 (hmono hmem)⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  rcases step.generalizes with ⟨w, hw_swap, hw_not_lang⟩
  refine ⟨w, ?_, ?_⟩
  · simp only [uncoveredMatrixWords, Finset.mem_filter]
    exact ⟨swapSet_subset_matrixAcceptedWords hE' hswap' hw_swap, hw_not_lang⟩
  · simp only [uncoveredMatrixWords, Finset.mem_filter, not_and, Classical.not_not]
    intro _
    exact swapSet_subset_toGrammar_language hroots' w hw_swap

/-- Valid state of Algorithm 2's inference loop (`main.tex:563-577`), bundling the current forest
with its preserved invariants. -/
structure InferenceState {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT) where
  /-- Current parse-tree forest `T`. -/
  forest : List (ParseTree T NT)
  /-- Tree yields remain equal to the original examples `E`. -/
  yields_eq : forest.map ParseTree.yield = E
  /-- Every parse tree remains rooted at `start`. -/
  roots_eq : ∀ t ∈ forest, t.rootSymbol = .nonterminal start
  /-- First-order swap correctness holds for `forest`. -/
  swap_correct : FirstOrderSwapCorrect forest (oracleLanguage oracle)

/-- Initial state of Algorithm 2 built from flat parse trees (`main.tex:565`). -/
def initialInferenceState {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true) : InferenceState oracle E start where
  forest := buildFlatParseTrees start E
  yields_eq := buildFlatParseTrees_map_yield start E
  roots_eq := by
    intro t ht
    rcases mem_buildFlatParseTrees_iff.mp ht with ⟨e, _, rfl⟩
    exact ParseTree.flatParseTree_rootSymbol start e
  swap_correct := firstOrderSwapCorrect_buildFlatParseTrees start E (oracleLanguage oracle)
    fun e he ↦ (mem_oracleLanguage_iff oracle e).mpr (hvalid e he)

/-- **Algorithm 2 Loop (`InferGrammar`, `main.tex:566-576`)**: Given a clique selector choosing
a generalizing clique merge step whenever one exists (and `none` otherwise), repeatedly merges
bubbles until termination, proved terminating unconditionally by `uncoveredMatrixWords.card`. -/
noncomputable def inferGrammarLoop {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F))
    (st : InferenceState oracle E start) : InferenceState oracle E start :=
  match select st.forest with
  | none => st
  | some step =>
    have _hlt : (uncoveredMatrixWords oracle E start step.nextForest).card <
        (uncoveredMatrixWords oracle E start st.forest).card :=
      generalizingStep_card_lt st.yields_eq hvalid st.roots_eq st.swap_correct step
    let st' : InferenceState oracle E start :=
      { forest := step.nextForest
        yields_eq := by rw [step.realizes.yields_eq, st.yields_eq]
        roots_eq := step.realizes.roots_preserved st.roots_eq
        swap_correct := cliqueMerge_firstOrderSwapCorrect st.yields_eq hvalid st.swap_correct
          step.freshNT_notMem step.isClique step.realizes }
    inferGrammarLoop oracle E start hvalid select st'
termination_by (uncoveredMatrixWords oracle E start st.forest).card

/-- Full **Algorithm 2 (`InferGrammar`, `main.tex:557-579`)** returning the final inferred parse
forest starting from flat parse trees over `E`. -/
noncomputable def inferGrammarForest {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)) :
    List (ParseTree T NT) :=
  (inferGrammarLoop oracle E start hvalid select
    (initialInferenceState oracle E start hvalid)).forest

/-- Full **Algorithm 2 (`InferGrammar`, `main.tex:557-579`)** returning the extracted
`ContextFreeGrammar` (`ToGrammar(T)`). -/
noncomputable def inferGrammar {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)) :
    ContextFreeGrammar T :=
  toGrammar start (inferGrammarForest oracle E start hvalid select)

/-- Initial forest of `initialInferenceState` is `buildFlatParseTrees start E`. -/
theorem initialInferenceState_forest {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true) :
    (initialInferenceState oracle E start hvalid).forest = buildFlatParseTrees start E := by
  rfl

/-- `inferGrammarForest` returns the forest field of `inferGrammarLoop` from the initial state. -/
theorem inferGrammarForest_eq {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)) :
    inferGrammarForest oracle E start hvalid select =
      (inferGrammarLoop oracle E start hvalid select
        (initialInferenceState oracle E start hvalid)).forest := by
  rfl

/-- `inferGrammar` equals `toGrammar start` applied to `inferGrammarForest`. -/
theorem inferGrammar_eq {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)) :
    inferGrammar oracle E start hvalid select =
      toGrammar start (inferGrammarForest oracle E start hvalid select) := by
  rfl

/-- Base step of `inferGrammarLoop`: when `select st.forest = none`, the loop returns `st`. -/
theorem inferGrammarLoop_eq_none {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {start : NT}
    {hvalid : ∀ e ∈ E, oracle e = true}
    {select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)}
    {st : InferenceState oracle E start} (hnone : select st.forest = none) :
    inferGrammarLoop oracle E start hvalid select st = st := by
  rw [inferGrammarLoop, hnone]

/-- Recursive step of `inferGrammarLoop`: when `select st.forest = some step`, the loop advances
to `step.nextForest` while preserving all invariants. -/
theorem inferGrammarLoop_eq_some {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    {oracle : List T → Bool} {E : List (List T)} {start : NT}
    {hvalid : ∀ e ∈ E, oracle e = true}
    {select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)}
    {st : InferenceState oracle E start}
    {step : GeneralizingCliqueStep oracle E start st.forest}
    (hsome : select st.forest = some step) :
    inferGrammarLoop oracle E start hvalid select st =
      inferGrammarLoop oracle E start hvalid select
        { forest := step.nextForest
          yields_eq := by rw [step.realizes.yields_eq, st.yields_eq]
          roots_eq := step.realizes.roots_preserved st.roots_eq
          swap_correct := cliqueMerge_firstOrderSwapCorrect st.yields_eq hvalid st.swap_correct
            step.freshNT_notMem step.isClique step.realizes } := by
  rw [inferGrammarLoop, hsome]

/-- **Algorithm 2 End-to-End Correctness Theorem (`main.tex:557-587,665-733`)**:
Starting from valid examples `E`, Algorithm 2 terminates and outputs a forest `F_final` and CFG
`G_final = toGrammar start F_final` such that:
1. `F_final` satisfies first-order swap correctness with respect to `oracleLanguage oracle`;
2. every input example `e ∈ E` is accepted by `G_final` (100% training recall);
3. every first-order swap string `w ∈ swapSet F_final` is generated by `G_final`;
4. `F_final` preserves the yields `E`, so every nonterminal substring and context lies inside the
   initial distributional matrix domain (zero extra oracle queries). -/
theorem inferGrammar_correct {T : Type*} {NT : Type} [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)) :
    let F_final := inferGrammarForest oracle E start hvalid select
    let G_final := inferGrammar oracle E start hvalid select
    FirstOrderSwapCorrect F_final (oracleLanguage oracle) ∧
    (∀ e ∈ E, e ∈ G_final.language) ∧
    (∀ w ∈ swapSet F_final, w ∈ G_final.language) ∧
    F_final.map ParseTree.yield = E ∧
    (∀ t ∈ F_final, t.rootSymbol = .nonterminal start) ∧
    (∀ x, forestSubstrings F_final x ⊆ exampleSubstrings E) ∧
    (∀ x, forestContexts F_final x ⊆ exampleContexts E) := by
  set st := inferGrammarLoop oracle E start hvalid select
    (initialInferenceState oracle E start hvalid)
  refine ⟨st.swap_correct, ?_, swapSet_subset_toGrammar_language st.roots_eq, st.yields_eq,
    st.roots_eq, forestSubstrings_subset_examples st.yields_eq,
    forestContexts_subset_examples st.yields_eq⟩
  intro e he
  rw [← st.yields_eq, List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩
  exact yield_mem_toGrammar_language ht (st.roots_eq t ht)

end Algorithm2

section FormalizationNotesAndSharpness

private lemma matrixAccepts_ab_helper (oracle : List Char → Bool) (E : List (List Char))
    {u : List Char} {c : Context Char}
    (hu : ∃ w ∈ E, u <:+: w) (hc : ∃ w ∈ E, ∃ v, c.plug v = w)
    (hacc : oracle (c.plug u) = true) :
    matrixAccepts oracle E u c = true :=
  matrixAccepts_eq_true_iff.mpr
    ⟨mem_exampleSubstrings_iff.mpr hu, mem_exampleContexts_iff.mpr hc, hacc⟩

/-- **Sharpness / Insufficiency of First-Order Swap Correctness (`main.tex:733,1070`)**:
There exists a target language `L` and a parse-tree forest `F'` obtained via a single valid
swap-graph clique merge from flat parse trees over `E ⊆ L` such that `F'` satisfies
`FirstOrderSwapCorrect F' L`, yet `toGrammar 0 F'` derives a string `['b', 'b'] ∉ L`.
This rigorously verifies the paper's observation that first-order swap correctness does not
guarantee perfect precision (`L(G) ≤ L`). -/
theorem firstOrderSwapCorrect_not_implies_perfect_precision :
    ∃ (L : Language Char) (F₀ F' : List (ParseTree Char ℕ)) (K : Finset (BubbleSpec ℕ)),
      let oracle : List Char → Bool :=
        fun w ↦ decide (w = ['a'] ∨ w = ['b'] ∨ w = ['a', 'a'] ∨ w = ['a', 'b'] ∨ w = ['b', 'a'])
      L = oracleLanguage oracle ∧
      F₀ = buildFlatParseTrees (0 : ℕ) [['a', 'a'], ['b']] ∧
      (swapGraph oracle [['a', 'a'], ['b']] F₀).IsClique (K : Set (BubbleSpec ℕ)) ∧
      (∃ ops, RealizesMerge (0 : ℕ) (1 : ℕ)
        (K.biUnion fun b ↦ b.substrings F₀) (K.biUnion fun b ↦ b.contexts F₀) F₀ ops F') ∧
      FirstOrderSwapCorrect F' L ∧
      ['b', 'b'] ∈ (toGrammar (0 : ℕ) F').language ∧
      ['b', 'b'] ∉ L := by
  let oracle : List Char → Bool :=
    fun w ↦ decide (w = ['a'] ∨ w = ['b'] ∨ w = ['a', 'a'] ∨ w = ['a', 'b'] ∨ w = ['b', 'a'])
  let E : List (List Char) := [['a', 'a'], ['b']]
  let F₀ : List (ParseTree Char ℕ) := buildFlatParseTrees (0 : ℕ) E
  let b₁ : BubbleSpec ℕ := .span 0 [] 0 1
  let b₂ : BubbleSpec ℕ := .span 0 [] 1 2
  let b₃ : BubbleSpec ℕ := .span 1 [] 0 1
  let K : Finset (BubbleSpec ℕ) := {b₁, b₂, b₃}
  let F₁ : List (ParseTree Char ℕ) :=
    [.node 0 [.node 1 [.leaf 'a'], .leaf 'a'], .node 0 [.leaf 'b']]
  let F₂ : List (ParseTree Char ℕ) :=
    [.node 0 [.node 1 [.leaf 'a'], .node 1 [.leaf 'a']], .node 0 [.leaf 'b']]
  let F' : List (ParseTree Char ℕ) :=
    [.node 0 [.node 1 [.leaf 'a'], .node 1 [.leaf 'a']], .node 0 [.node 1 [.leaf 'b']]]
  have hb₁_sub : b₁.substrings F₀ = {['a']} := rfl
  have hb₂_sub : b₂.substrings F₀ = {['a']} := rfl
  have hb₃_sub : b₃.substrings F₀ = {['b']} := rfl
  have hb₁_ctx : b₁.contexts F₀ = {⟨[], ['a']⟩} := rfl
  have hb₂_ctx : b₂.contexts F₀ = {⟨['a'], []⟩} := rfl
  have hb₃_ctx : b₃.contexts F₀ = {⟨[], []⟩} := rfl
  have hall_mat : ∀ u ∈ ({['a'], ['b']} : Finset (List Char)),
      ∀ c ∈ ({⟨[], ['a']⟩, ⟨['a'], []⟩, ⟨[], []⟩} : Finset (Context Char)),
        matrixAccepts oracle E u c = true := by
    intro u hu c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hc
    rcases hu with rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact matrixAccepts_ab_helper oracle E ⟨['a', 'a'], by simp [E], ⟨[], ['a'], rfl⟩⟩
        ⟨['a', 'a'], by simp [E], ['a'], rfl⟩ rfl
    · exact matrixAccepts_ab_helper oracle E ⟨['a', 'a'], by simp [E], ⟨[], ['a'], rfl⟩⟩
        ⟨['a', 'a'], by simp [E], ['a'], rfl⟩ rfl
    · exact matrixAccepts_ab_helper oracle E ⟨['a', 'a'], by simp [E], ⟨[], ['a'], rfl⟩⟩
        ⟨['b'], by simp [E], ['b'], rfl⟩ rfl
    · exact matrixAccepts_ab_helper oracle E ⟨['b'], by simp [E], ⟨[], [], rfl⟩⟩
        ⟨['a', 'a'], by simp [E], ['a'], rfl⟩ rfl
    · exact matrixAccepts_ab_helper oracle E ⟨['b'], by simp [E], ⟨[], [], rfl⟩⟩
        ⟨['a', 'a'], by simp [E], ['a'], rfl⟩ rfl
    · exact matrixAccepts_ab_helper oracle E ⟨['b'], by simp [E], ⟨[], [], rfl⟩⟩
        ⟨['b'], by simp [E], ['b'], rfl⟩ rfl
  have hK_clique : (swapGraph oracle E F₀).IsClique (K : Set (BubbleSpec ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, K, Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine ⟨hxy, fun u hu c hc ↦ hall_mat u ?_ c ?_⟩
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [hb₁_sub, hb₂_sub, hb₃_sub, Finset.mem_union, Finset.mem_singleton] at hu <;>
        (rcases hu with rfl | rfl <;> simp)
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp only [hb₁_ctx, hb₂_ctx, hb₃_ctx, Finset.mem_union, Finset.mem_singleton] at hc <;>
        (rcases hc with rfl | rfl <;> simp)
  have hmerge : RealizesMerge (0 : ℕ) (1 : ℕ)
      (K.biUnion fun b ↦ b.substrings F₀) (K.biUnion fun b ↦ b.contexts F₀)
      F₀ [.wrap 0 [] 0 1, .wrap 0 [] 1 2, .wrap 1 [] 0 1] F' := by
    have ha_mem : ['a'] ∈ K.biUnion fun b ↦ b.substrings F₀ :=
      Finset.mem_biUnion.mpr ⟨b₁, by simp [K], by simp [hb₁_sub]⟩
    have hb_mem : ['b'] ∈ K.biUnion fun b ↦ b.substrings F₀ :=
      Finset.mem_biUnion.mpr ⟨b₃, by simp [K], by simp [hb₃_sub]⟩
    have hc1_mem : (⟨[], ['a']⟩ : Context Char) ∈ K.biUnion fun b ↦ b.contexts F₀ :=
      Finset.mem_biUnion.mpr ⟨b₁, by simp [K], by simp [hb₁_ctx]⟩
    have hc2_mem : (⟨['a'], []⟩ : Context Char) ∈ K.biUnion fun b ↦ b.contexts F₀ :=
      Finset.mem_biUnion.mpr ⟨b₂, by simp [K], by simp [hb₂_ctx]⟩
    have hc3_mem : (⟨[], []⟩ : Context Char) ∈ K.biUnion fun b ↦ b.contexts F₀ :=
      Finset.mem_biUnion.mpr ⟨b₃, by simp [K], by simp [hb₃_ctx]⟩
    exact RealizesMerge.wrap (F₁ := F₁) (u := ['a']) (c := ⟨[], ['a']⟩)
      rfl rfl rfl ha_mem hc1_mem <|
      RealizesMerge.wrap (F₁ := F₂) (u := ['a']) (c := ⟨['a'], []⟩)
        rfl rfl rfl ha_mem hc2_mem <|
        RealizesMerge.wrap (F₁ := F') (u := ['b']) (c := ⟨[], []⟩)
          rfl rfl rfl hb_mem hc3_mem (RealizesMerge.nil F')
  have hswap' : FirstOrderSwapCorrect F' (oracleLanguage oracle) :=
    cliqueMerge_firstOrderSwapCorrect
      (by rfl)
      (fun e he ↦ by
        simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl)
      (firstOrderSwapCorrect_buildFlatParseTrees 0 E (oracleLanguage oracle) fun e he ↦ by
        simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rw [mem_oracleLanguage_iff] <;> rfl)
      (fun h1 ↦ by
        have h0 := eq_start_of_mem_forestNonterminals_buildFlatParseTrees h1
        omega)
      hK_clique hmerge
  refine ⟨oracleLanguage oracle, F₀, F', K, rfl, rfl, hK_clique, ⟨_, hmerge⟩, hswap', ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_language_iff]
    have hrS : (⟨0, [.nonterminal 1, .nonterminal 1]⟩ : ContextFreeRule Char ℕ) ∈
        forestRules F' := by
      rw [mem_forestRules_iff]
      exact ⟨.node 0 [.node 1 [.leaf 'a'], .node 1 [.leaf 'a']], by simp [F'], by simp⟩
    have hrX : (⟨1, [.terminal 'b']⟩ : ContextFreeRule Char ℕ) ∈ forestRules F' := by
      rw [mem_forestRules_iff]
      exact ⟨.node 0 [.node 1 [.leaf 'b']], by simp [F'], by simp⟩
    have h1 : (toGrammar 0 F').Produces [.nonterminal 0] [.nonterminal 1, .nonterminal 1] :=
      ⟨_, hrS, ContextFreeRule.Rewrites.input_output⟩
    have h2 : (toGrammar 0 F').Produces [.nonterminal 1, .nonterminal 1]
        [.terminal 'b', .nonterminal 1] :=
      ⟨_, hrX, ContextFreeRule.Rewrites.head [.nonterminal 1]⟩
    have h3 : (toGrammar 0 F').Produces [.terminal 'b', .nonterminal 1]
        [.terminal 'b', .terminal 'b'] :=
      ⟨_, hrX, ContextFreeRule.Rewrites.cons (.terminal 'b') (ContextFreeRule.Rewrites.head [])⟩
    exact (h1.single.trans_produces h2).trans_produces h3
  · rw [mem_oracleLanguage_iff]
    decide

/-- **Formalization Note Witness (Section 3.3.3, `main.tex:684`)**: When a bubble `b` is a child
with nonempty sibling yield inside a nonterminal parent `P` occurring across multiple trees,
lifting `b`'s sibling offsets across all contexts of `P` can produce a context outside
`exampleContexts E` (whereas actual parse-tree contexts always stay inside `exampleContexts E`). -/
theorem lifted_parent_context_outside_matrix_example :
    let E : List (List Char) := [['a', 'x', 'b'], ['c', 'y']]
    let F : List (ParseTree Char ℕ) :=
      [ .node 0 [.leaf 'a', .node 1 [.leaf 'x', .leaf 'b']],
        .node 0 [.leaf 'c', .node 1 [.leaf 'y']] ]
    let liftedCtx : Context Char := ⟨['c'], ['b']⟩
    let actualCtx : Context Char := ⟨['a'], ['b']⟩
    F.map ParseTree.yield = E ∧
    actualCtx ∈ exampleContexts E ∧
    ⟨['c'], []⟩ ∈ forestContexts F 1 ∧
    liftedCtx ∉ exampleContexts E := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [mem_exampleContexts_iff]
    exact ⟨['a', 'x', 'b'], by simp, ['x'], rfl⟩
  · rw [mem_forestContexts_iff]
    exact ⟨.node 0 [.leaf 'c', .node 1 [.leaf 'y']], by simp,
      by simp [Context.shift_empty]⟩
  · rw [mem_exampleContexts_iff]
    rintro ⟨w, hw, u, hplug⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [Context.plug_mk, List.cons_append, List.cons.injEq] at hplug
      exact absurd hplug.1 (by decide)
    · have hlen := congrArg List.length hplug
      simp only [Context.plug_mk, List.length_append, List.length_cons, List.length_nil] at hlen
      have hlast : (['c'] ++ u ++ ['b']).getLast (by simp) = 'b' := by
        simp [List.getLast_append_of_ne_nil]
      have hlast2 : (['c', 'y'] : List Char).getLast (by simp) = 'y' := rfl
      have heq : 'b' = 'y' := by
        rw [← hlast, ← hlast2]
        congr 1
      exact absurd heq (by decide)

end FormalizationNotesAndSharpness

end Papers.arxiv_2601_12385
