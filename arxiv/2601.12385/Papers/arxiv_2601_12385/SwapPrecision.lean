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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2601_12385.Defs
public import Papers.arxiv_2601_12385.DistributionalMatrix

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Swap Precision, Recall, F1 Score, and Structural Bias (`arXiv:2601.12385`, Section 4.2)

This module formalizes the grammar evaluation metrics and structural-bias analysis from Section 4.2
(`main.tex:855-893`, Table 4):

- **Swap Precision** (`main.tex:868-880`): `swapPrecision F L = |{s ∈ swapSet F | s ∈ L}| / |S|`,
  proved bounded in `[0, 1]`, equal to `1` iff `FirstOrderSwapCorrect F L` (for nonempty swap
  sets), equal to `1` whenever `(toGrammar start F).language ≤ L`, and equal to `1` on the output
  forest of Algorithm 2 (`swapPrecision_inferGrammar_eq_one`).
- **Recall and F1 Score** (`main.tex:888-892`): `grammarRecall`, `f1Score`, harmonic-mean bounds
  (`min p r ≤ f1Score p r ≤ max p r`, `f1Score p r ≤ (p + r) / 2`, and
  `f1Score p r = 1 ↔ p = 1 ∧ r = 1` on `[0, 1]`).
- **Structural Bias of Sampling Precision vs. Swap Precision** (`main.tex:860`, Table 4):
  `structural_bias_sampling_vs_swap_precision` constructs for every `ε > 0` an overgeneralized
  `ContextFreeGrammar Char` for the Section 2 language `{a^n b^n | n ≥ 1}` with
  `grammarRecall = 1` and top-level rule sampling precision `≥ 1 - ε`, while its parse-tree forest
  over the test set has `swapPrecision ≤ ε` (and `f1Score ≤ 2 * ε`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_12385

section Metrics

/-- **Swap Precision (`main.tex:868-880`)**: Proportion of strings in the first-order swap set
`swapSet F` that belong to the target language `L`. -/
noncomputable def swapPrecision {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (L : Language T) : ℝ := by
  classical
  exact (((swapSet F).filter fun w ↦ w ∈ L).card : ℝ) / ((swapSet F).card : ℝ)

/-- **Recall (`main.tex:888-890`)**: Proportion of test-set programs accepted by grammar `G`. -/
noncomputable def grammarRecall {T : Type*} (G : ContextFreeGrammar T)
    (testSet : Finset (List T)) : ℝ := by
  classical
  exact ((testSet.filter fun w ↦ w ∈ G.language).card : ℝ) / (testSet.card : ℝ)

/-- **F1 Score (`main.tex:891-892`)**: Harmonic mean of precision `p` and recall `r` (defined as
`0` when `p + r = 0`). -/
noncomputable def f1Score (p r : ℝ) : ℝ :=
  if p + r = 0 then 0 else 2 * p * r / (p + r)

/-- Swap precision is always nonnegative. -/
theorem swapPrecision_nonneg {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (L : Language T) :
    0 ≤ swapPrecision F L := by
  unfold swapPrecision
  positivity

/-- Swap precision never exceeds `1`. -/
theorem swapPrecision_le_one {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    (F : List (ParseTree T NT)) (L : Language T) :
    swapPrecision F L ≤ 1 := by
  classical
  unfold swapPrecision
  by_cases hcard : (swapSet F).card = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < ((swapSet F).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (swapSet F) (fun w ↦ w ∈ L)

/-- **Swap Precision Characterization (`main.tex:595-602,868-880`)**: For a forest with nonempty
swap set, `swapPrecision F L = 1` iff `F` satisfies `FirstOrderSwapCorrect F L`. -/
theorem swapPrecision_eq_one_iff {T NT : Type*} [DecidableEq T] [DecidableEq NT]
    {F : List (ParseTree T NT)} {L : Language T} (hne : (swapSet F).Nonempty) :
    swapPrecision F L = 1 ↔ FirstOrderSwapCorrect F L := by
  classical
  unfold swapPrecision
  have hpos : (0 : ℝ) < ((swapSet F).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  norm_cast
  constructor
  · intro hcard
    refine FirstOrderSwapCorrect.of_forall fun w hw ↦ ?_
    have heq : (swapSet F).filter (fun w ↦ w ∈ L) = swapSet F :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
    have hmem : w ∈ (swapSet F).filter (fun w ↦ w ∈ L) := by rwa [heq]
    exact (Finset.mem_filter.mp hmem).2
  · intro hswap
    have heq : (swapSet F).filter (fun w ↦ w ∈ L) = swapSet F :=
      Finset.filter_true_of_mem fun w hw ↦ hswap.mem hw
    rw [heq]

/-- If every parse tree in `F` is rooted at `start`, `swapSet F` is nonempty, and `toGrammar`
is completely precise (`(toGrammar start F).language ≤ L`), then `swapPrecision F L = 1`. -/
theorem swapPrecision_eq_one_of_language_subset {T : Type*} {NT : Type}
    [DecidableEq T] [DecidableEq NT]
    {start : NT} {F : List (ParseTree T NT)} {L : Language T}
    (hroots : ∀ t ∈ F, t.rootSymbol = .nonterminal start)
    (hne : (swapSet F).Nonempty)
    (hprec : (toGrammar start F).language ≤ L) :
    swapPrecision F L = 1 :=
  (swapPrecision_eq_one_iff hne).mpr <| FirstOrderSwapCorrect.of_forall fun w hw ↦
    hprec (swapSet_subset_toGrammar_language hroots w hw)

/-- **Algorithm 2 Achieves Swap Precision `1` on Training Forest (`main.tex:587,868-880`)**:
For any nonempty valid example list `E`, the forest returned by Algorithm 2 has swap precision `1`
with respect to `oracleLanguage oracle`. -/
theorem swapPrecision_inferGrammar_eq_one {T : Type*} {NT : Type}
    [DecidableEq T] [DecidableEq NT]
    (oracle : List T → Bool) (E : List (List T)) (start : NT)
    (hE_ne : E ≠ [])
    (hvalid : ∀ e ∈ E, oracle e = true)
    (select : ∀ F, Option (GeneralizingCliqueStep oracle E start F)) :
    swapPrecision (inferGrammarForest oracle E start hvalid select)
      (oracleLanguage oracle) = 1 := by
  have hcorr := inferGrammar_correct oracle E start hvalid select
  rcases hcorr with ⟨hswap, _, _, hyields, hroots, _, _⟩
  have hne : (swapSet (inferGrammarForest oracle E start hvalid select)).Nonempty := by
    obtain ⟨e, es, hE⟩ := List.exists_cons_of_ne_nil hE_ne
    have hy : e ∈ (inferGrammarForest oracle E start hvalid select).map ParseTree.yield := by
      rw [hyields, hE]
      exact List.mem_cons_self
    rcases List.mem_map.mp hy with ⟨t, ht, _⟩
    exact ⟨t.yield, yield_mem_swapSet ht (hroots t ht)⟩
  exact (swapPrecision_eq_one_iff hne).mpr hswap

/-- Grammar recall is always nonnegative. -/
theorem grammarRecall_nonneg {T : Type*} (G : ContextFreeGrammar T) (testSet : Finset (List T)) :
    0 ≤ grammarRecall G testSet := by
  unfold grammarRecall
  positivity

/-- Grammar recall never exceeds `1`. -/
theorem grammarRecall_le_one {T : Type*} (G : ContextFreeGrammar T) (testSet : Finset (List T)) :
    grammarRecall G testSet ≤ 1 := by
  classical
  unfold grammarRecall
  by_cases hcard : testSet.card = 0
  · simp [hcard]
  · have hpos : (0 : ℝ) < (testSet.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le testSet (fun w ↦ w ∈ G.language)

/-- On a nonempty test set, `grammarRecall G testSet = 1` iff every test string belongs to
`G.language`. -/
theorem grammarRecall_eq_one_iff {T : Type*} {G : ContextFreeGrammar T}
    {testSet : Finset (List T)} (hne : testSet.Nonempty) :
    grammarRecall G testSet = 1 ↔ ∀ w ∈ testSet, w ∈ G.language := by
  classical
  unfold grammarRecall
  have hpos : (0 : ℝ) < (testSet.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  norm_cast
  constructor
  · intro hcard w hw
    have heq : testSet.filter (fun w ↦ w ∈ G.language) = testSet :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
    exact (Finset.mem_filter.mp (heq ▸ hw)).2
  · intro hall
    rw [Finset.filter_true_of_mem hall]

/-- The F1 score of nonnegative precision and recall is nonnegative. -/
theorem f1Score_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : 0 ≤ f1Score p r := by
  unfold f1Score
  split_ifs
  · exact le_rfl
  · positivity

/-- The F1 score (harmonic mean) is bounded above by the arithmetic mean `(p + r) / 2`. -/
theorem f1Score_le_arithMean {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    f1Score p r ≤ (p + r) / 2 := by
  unfold f1Score
  split_ifs with h0
  · linarith
  · have hpos : 0 < p + r := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (p - r)]

/-- The F1 score is bounded below by `min p r` for nonnegative `p, r`. -/
theorem min_le_f1Score {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    min p r ≤ f1Score p r := by
  unfold f1Score
  split_ifs with h0
  · have hp0 : p = 0 := by linarith
    simp [hp0, hr]
  · have hpos : 0 < p + r := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [le_div_iff₀ hpos]
    rcases le_total p r with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith

/-- The F1 score is bounded above by `max p r` for nonnegative `p, r`. -/
theorem f1Score_le_max {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    f1Score p r ≤ max p r := by
  unfold f1Score
  split_ifs with h0
  · exact le_trans hp (le_max_left p r)
  · have hpos : 0 < p + r := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    rcases le_total p r with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith

/-- For `p, r ∈ [0, 1]`, the F1 score never exceeds `1`. -/
theorem f1Score_le_one {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f1Score p r ≤ 1 :=
  (f1Score_le_max hp0 hr0).trans (max_le hp1 hr1)

/-- For `p, r ∈ [0, 1]`, `f1Score p r = 1` iff both `p = 1` and `r = 1`. -/
theorem f1Score_eq_one_iff {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f1Score p r = 1 ↔ p = 1 ∧ r = 1 := by
  constructor
  · intro h
    have hmean := f1Score_le_arithMean hp0 hr0
    rw [h] at hmean
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    unfold f1Score
    norm_num

end Metrics

section StructuralBias

/-- Auxiliary rule set for the overgeneralized grammar `biasedGrammar k` (`main.tex:860`):
- Nonterminal `0` is the start symbol `S`.
- Nonterminal `1` is a wildcard nonterminal `W` generating all nonempty strings over `{'a', 'b'}`.
- Nonterminals `2, ..., k + 1` are `k` valid-example nonterminals each generating `['a', 'b']`.
- `S` has `k` valid-example rules `S → V_i` (`i < k`) and `1` overly general rule `S → W W`. -/
@[expose] def biasedGrammarRules (k : ℕ) : Finset (ContextFreeRule Char ℕ) :=
  let startValid : Finset (ContextFreeRule Char ℕ) :=
    (Finset.range k).image fun i ↦ ⟨0, [.nonterminal (i + 2)]⟩
  let auxValid : Finset (ContextFreeRule Char ℕ) :=
    (Finset.range k).image fun i ↦ ⟨i + 2, [.terminal 'a', .terminal 'b']⟩
  let wildRules : Finset (ContextFreeRule Char ℕ) :=
    { ⟨0, [.nonterminal 1, .nonterminal 1]⟩,
      ⟨1, [.terminal 'a']⟩,
      ⟨1, [.terminal 'b']⟩,
      ⟨1, [.terminal 'a', .nonterminal 1]⟩,
      ⟨1, [.terminal 'b', .nonterminal 1]⟩ }
  startValid ∪ auxValid ∪ wildRules

/-- Overgeneralized context-free grammar parameterized by `k` valid start productions and one
wildcard production (`main.tex:860`). -/
abbrev biasedGrammar (k : ℕ) : ContextFreeGrammar Char :=
  ⟨ℕ, 0, biasedGrammarRules k⟩

/-- Top-level productions of the start symbol in `G`. -/
@[expose] def startProductions (G : ContextFreeGrammar Char) [DecidableEq G.NT] :
    Finset (ContextFreeRule Char G.NT) :=
  G.rules.filter fun r ↦ r.input = G.initial

/-- Top-level rule sampling precision: the fraction of start productions `S → α` of `G` whose
generated strings all belong to `L` (so any sample drawn from that production is valid in `L`). -/
noncomputable def startRulePrecision (G : ContextFreeGrammar Char) [DecidableEq G.NT]
    (L : Language Char) : ℝ := by
  classical
  let sr := startProductions G
  exact ((sr.filter fun r ↦
    ∀ w : List Char, G.Derives r.output (w.map Symbol.terminal) → w ∈ L).card : ℝ) /
    (sr.card : ℝ)

/-- Right-recursive wildcard parse tree under nonterminal `1` for `n + 1` copies of `ch`. -/
@[expose] def wildRepTree (ch : Char) : ℕ → ParseTree Char ℕ
  | 0 => .node 1 [.leaf ch]
  | n + 1 => .node 1 [.leaf ch, wildRepTree ch n]

/-- Parse tree of `a^(j+1) b^(j+1)` under the overly general rule `S → W W` of
`biasedGrammar k`. -/
@[expose] def biasedTestTree (j : ℕ) : ParseTree Char ℕ :=
  .node 0 [wildRepTree 'a' j, wildRepTree 'b' j]

/-- Test forest parsing `{a^j b^j | 1 ≤ j ≤ m}` under the overly general rule `S → W W`. -/
@[expose] def biasedTestForest (m : ℕ) : List (ParseTree Char ℕ) :=
  (List.range m).map biasedTestTree

/-- Test set `{a^j b^j | 1 ≤ j ≤ m} ⊆ abLanguage 'a' 'b'`. -/
@[expose] def abTestSet (m : ℕ) : Finset (List Char) :=
  (Finset.range m).image fun j ↦ List.replicate (j + 1) 'a' ++ List.replicate (j + 1) 'b'

private lemma wildRepTree_yield (ch : Char) :
    ∀ n : ℕ, (wildRepTree ch n).yield = List.replicate (n + 1) ch
  | 0 => rfl
  | n + 1 => by
    simp [wildRepTree, wildRepTree_yield ch n, List.replicate_succ]

private lemma wildRepTree_nonterminals (ch : Char) :
    ∀ n : ℕ, (wildRepTree ch n).nonterminals = {1}
  | 0 => by simp [wildRepTree]
  | n + 1 => by simp [wildRepTree, wildRepTree_nonterminals ch n]

private lemma wildRepTree_rules_subset (k : ℕ) (ch : Char) (hch : ch = 'a' ∨ ch = 'b') :
    ∀ n : ℕ, (wildRepTree ch n).rules ⊆ (biasedGrammar k).rules
  | 0 => by
    intro r hr
    simp only [wildRepTree, ParseTree.rules_node, ParseTree.rulesList_cons, ParseTree.rules_leaf,
      ParseTree.rulesList_nil, Finset.union_empty, List.map_cons, List.map_nil,
      ParseTree.rootSymbol_leaf, Finset.mem_insert, Finset.notMem_empty, or_false] at hr
    subst hr
    rcases hch with rfl | rfl <;> simp [biasedGrammarRules]
  | n + 1 => by
    intro r hr
    simp only [wildRepTree, ParseTree.rules_node, ParseTree.rulesList_cons, ParseTree.rules_leaf,
      ParseTree.rulesList_nil, Finset.union_empty, Finset.empty_union, Finset.mem_insert] at hr
    rcases hr with rfl | hrest
    · have hroot : (wildRepTree ch n).rootSymbol = .nonterminal 1 := by
        cases n <;> rfl
      rcases hch with rfl | rfl <;> simp [hroot, biasedGrammarRules]
    · exact wildRepTree_rules_subset k ch hch n hrest

private lemma biasedTestTree_rules_subset (k j : ℕ) :
    (biasedTestTree j).rules ⊆ (biasedGrammar k).rules := by
  intro r hr
  simp only [biasedTestTree, ParseTree.rules_node, ParseTree.rulesList_cons,
    ParseTree.rulesList_nil, Finset.union_empty, Finset.mem_insert, Finset.mem_union] at hr
  rcases hr with rfl | (ha | hb)
  · have h1 : (wildRepTree 'a' j).rootSymbol = .nonterminal 1 := by cases j <;> rfl
    have h2 : (wildRepTree 'b' j).rootSymbol = .nonterminal 1 := by cases j <;> rfl
    simp [h1, h2, biasedGrammarRules]
  · exact wildRepTree_rules_subset k 'a' (Or.inl rfl) j ha
  · exact wildRepTree_rules_subset k 'b' (Or.inr rfl) j hb

private lemma wildRepTree_substringsOf (ch : Char) :
    ∀ (n : ℕ) {u : List Char}, u ∈ (wildRepTree ch n).substringsOf 1 →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ n + 1 ∧ u = List.replicate r ch
  | 0, u, hu => by
    simp only [wildRepTree, ParseTree.substringsOf_node, ↓reduceIte,
      ParseTree.substringsOfList_cons, ParseTree.substringsOf_leaf,
      ParseTree.substringsOfList_nil, Finset.union_empty, Finset.mem_singleton] at hu
    exact ⟨1, le_rfl, le_rfl, hu⟩
  | n + 1, u, hu => by
    simp only [wildRepTree, ParseTree.substringsOf_node, ↓reduceIte,
      ParseTree.substringsOfList_cons, ParseTree.substringsOf_leaf,
      ParseTree.substringsOfList_nil, Finset.union_empty, Finset.empty_union,
      Finset.mem_union, Finset.mem_singleton] at hu
    rcases hu with rfl | hrest
    · refine ⟨n + 2, by omega, le_rfl, ?_⟩
      simp [wildRepTree_yield ch n, List.replicate_succ]
    · rcases wildRepTree_substringsOf ch n hrest with ⟨r, hr1, hr2, rfl⟩
      exact ⟨r, hr1, by omega, rfl⟩

private lemma wildRepTree_contextsOf (ch : Char) :
    ∀ (n : ℕ) (outer : Context Char) {c : Context Char},
      c ∈ (wildRepTree ch n).contextsOf 1 outer →
      ∃ p : ℕ, p ≤ n ∧ c = outer.shift (List.replicate p ch) []
  | 0, outer, c, hc => by
    simp only [wildRepTree, ParseTree.contextsOf_node, ↓reduceIte, ParseTree.contextsOfList_cons,
      ParseTree.contextsOf_leaf, ParseTree.contextsOfList_nil, Finset.union_empty,
      Finset.mem_singleton] at hc
    exact ⟨0, le_rfl, by simpa using hc⟩
  | n + 1, outer, c, hc => by
    simp only [wildRepTree, ParseTree.contextsOf_node, ↓reduceIte, ParseTree.contextsOfList_cons,
      ParseTree.contextsOf_leaf, ParseTree.contextsOfList_nil, Finset.union_empty,
      Finset.empty_union, Finset.mem_union, Finset.mem_singleton, List.nil_append,
      ParseTree.yield_leaf, ParseTree.yieldList_nil] at hc
    rcases hc with rfl | hrest
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · rcases wildRepTree_contextsOf ch n (outer.shift [ch] []) hrest with ⟨p, hp, rfl⟩
      refine ⟨p + 1, by omega, ?_⟩
      simp [Context.shift_shift, List.replicate_succ]

private lemma list_replicate_eq_ab_impossible {n r : ℕ} (hn : 1 ≤ n)
    (heq : List.replicate r 'a' = List.replicate n 'a' ++ List.replicate n 'b') : False := by
  have hmem : 'b' ∈ List.replicate n 'a' ++ List.replicate n 'b' := by
    simp only [List.mem_append, List.mem_replicate]
    right
    exact ⟨by omega, trivial⟩
  rw [← heq, List.mem_replicate] at hmem
  exact absurd hmem.2 (by decide)

private lemma list_ab_eq_ab_inj {i₁ j₁ i₂ j₂ : ℕ}
    (heq : List.replicate i₁ 'a' ++ List.replicate j₁ 'b' =
      List.replicate i₂ 'a' ++ List.replicate j₂ 'b') :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hca : (List.replicate i₁ 'a' ++ List.replicate j₁ 'b').count 'a' =
      (List.replicate i₂ 'a' ++ List.replicate j₂ 'b').count 'a' := congrArg (List.count 'a') heq
  have hcb : (List.replicate i₁ 'a' ++ List.replicate j₁ 'b').count 'b' =
      (List.replicate i₂ 'a' ++ List.replicate j₂ 'b').count 'b' := congrArg (List.count 'b') heq
  simp only [List.count_append, List.count_replicate] at hca hcb
  norm_num at hca hcb
  exact ⟨hca, hcb⟩

private lemma ab_b_a_not_in_abLanguage {j p r : ℕ} (hr : 1 ≤ r) :
    List.replicate j 'a' ++ List.replicate p 'b' ++ List.replicate r 'a' ∉ abLanguage 'a' 'b' := by
  rw [mem_abLanguage_iff]
  rintro ⟨n, hn, heq⟩
  have hne_lhs : List.replicate j 'a' ++ List.replicate p 'b' ++ List.replicate r 'a' ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hne_rhs : List.replicate n 'a' ++ List.replicate n 'b' ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hlast_lhs :
      (List.replicate j 'a' ++ List.replicate p 'b' ++ List.replicate r 'a').getLast hne_lhs =
      'a' := by
    rw [List.getLast_append_of_ne_nil _
      (by intro h; have := congrArg List.length h; simp at this; omega)]
    exact List.getLast_replicate _
  have hlast_rhs :
      (List.replicate n 'a' ++ List.replicate n 'b').getLast hne_rhs = 'b' := by
    rw [List.getLast_append_of_ne_nil _
      (by intro h; have := congrArg List.length h; simp at this; omega)]
    exact List.getLast_replicate _
  have hsame :
      (List.replicate j 'a' ++ List.replicate p 'b' ++ List.replicate r 'a').getLast hne_lhs =
      (List.replicate n 'a' ++ List.replicate n 'b').getLast hne_rhs := by
    simp [heq]
  rw [hlast_lhs, hlast_rhs] at hsame
  exact absurd hsame (by decide)

private lemma biasedTestForest_valid_swaps_subset (m : ℕ) :
    ∀ w ∈ swapSet (biasedTestForest m), w ∈ abLanguage 'a' 'b' → w ∈ abTestSet m := by
  intro w hw hL
  rcases mem_swapSet_iff.mp hw with ⟨x, hx, u, hu, c, hc, rfl⟩
  have hx01 : x = 0 ∨ x = 1 := by
    rcases mem_forestNonterminals_iff.mp hx with ⟨t, ht, hxt⟩
    simp only [biasedTestForest, List.mem_map, List.mem_range] at ht
    rcases ht with ⟨j, _, rfl⟩
    simp only [biasedTestTree, ParseTree.nonterminals_node, ParseTree.nonterminalsList_cons,
      ParseTree.nonterminalsList_nil, Finset.union_empty, wildRepTree_nonterminals,
      Finset.union_idempotent, Finset.mem_insert, Finset.mem_singleton] at hxt
    exact hxt
  rcases hx01 with rfl | rfl
  · rcases mem_forestSubstrings_iff.mp hu with ⟨t₁, ht₁, hu₁⟩
    rcases mem_forestContexts_iff.mp hc with ⟨t₂, ht₂, hc₂⟩
    simp only [biasedTestForest, List.mem_map, List.mem_range] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, hj₁, rfl⟩
    rcases ht₂ with ⟨j₂, _, rfl⟩
    have h0_not_wild : ∀ ch n, (wildRepTree ch n).substringsOf 0 = ∅ := by
      intro ch n
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have h0 := ParseTree.mem_nonterminals_iff_substringsOf_nonempty.mpr ⟨s, hs⟩
      rw [wildRepTree_nonterminals] at h0
      simp at h0
    have h0_not_wild_ctx : ∀ ch n outer, (wildRepTree ch n).contextsOf 0 outer = ∅ := by
      intro ch n outer
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ctx hctx
      rcases ParseTree.mem_contextsOf_exists_plug hctx with ⟨s, hs, _⟩
      rw [h0_not_wild ch n] at hs
      simp at hs
    simp only [biasedTestTree, ParseTree.substringsOf_node, ↓reduceIte,
      ParseTree.substringsOfList_cons, ParseTree.substringsOfList_nil, Finset.union_empty,
      h0_not_wild, Finset.mem_singleton] at hu₁
    simp only [biasedTestTree, ParseTree.contextsOf_node, ↓reduceIte,
      ParseTree.contextsOfList_cons, ParseTree.contextsOfList_nil, Finset.union_empty,
      h0_not_wild_ctx, Finset.mem_singleton] at hc₂
    subst hu₁ hc₂
    simp only [Context.plug_empty, ParseTree.yieldList_cons, ParseTree.yieldList_nil,
      List.append_nil, wildRepTree_yield, abTestSet, Finset.mem_image, Finset.mem_range]
    exact ⟨j₁, hj₁, rfl⟩
  · rcases mem_forestSubstrings_iff.mp hu with ⟨t₁, ht₁, hu₁⟩
    rcases mem_forestContexts_iff.mp hc with ⟨t₂, ht₂, hc₂⟩
    simp only [biasedTestForest, List.mem_map, List.mem_range] at ht₁ ht₂
    rcases ht₁ with ⟨j₁, _, rfl⟩
    rcases ht₂ with ⟨j₂, hj₂, rfl⟩
    simp only [biasedTestTree, ParseTree.substringsOf_node, Nat.zero_ne_one, ↓reduceIte,
      Finset.empty_union, ParseTree.substringsOfList_cons, ParseTree.substringsOfList_nil,
      Finset.union_empty, Finset.mem_union] at hu₁
    simp only [biasedTestTree, ParseTree.contextsOf_node, Nat.zero_ne_one, ↓reduceIte,
      Finset.empty_union, ParseTree.contextsOfList_cons, ParseTree.contextsOfList_nil,
      Finset.union_empty, Finset.mem_union, List.nil_append, ParseTree.yieldList_cons,
      ParseTree.yieldList_nil, List.append_nil, wildRepTree_yield] at hc₂
    rcases hu₁ with hua | hub <;> rcases hc₂ with hca | hcb
    · rcases wildRepTree_substringsOf 'a' j₁ hua with ⟨r, _, _, rfl⟩
      rcases wildRepTree_contextsOf 'a' j₂ _ hca with ⟨p, _, rfl⟩
      simp only [Context.shift_shift, Context.shift_plug, Context.plug_empty, List.nil_append,
        ← List.replicate_add] at hL ⊢
      rcases mem_abLanguage_iff.mp hL with ⟨n, _, heq⟩
      have ⟨_, h2⟩ := list_ab_eq_ab_inj heq
      rw [heq, ← h2]
      simp only [abTestSet, Finset.mem_image, Finset.mem_range]
      exact ⟨j₂, hj₂, rfl⟩
    · rcases wildRepTree_substringsOf 'a' j₁ hua with ⟨r, hr1, _, rfl⟩
      rcases wildRepTree_contextsOf 'b' j₂ _ hcb with ⟨p, _, rfl⟩
      simp only [Context.shift_shift, Context.shift_plug, Context.plug_empty,
        List.append_nil] at hL
      by_cases hp0 : p = 0
      · subst hp0
        simp only [List.replicate_zero, List.append_nil, ← List.replicate_add] at hL
        rcases mem_abLanguage_iff.mp hL with ⟨n, hn, heq⟩
        exact absurd heq (list_replicate_eq_ab_impossible hn)
      · exfalso
        exact ab_b_a_not_in_abLanguage hr1 (by simpa [List.append_assoc] using hL)
    · rcases wildRepTree_substringsOf 'b' j₁ hub with ⟨r, hr1, _, rfl⟩
      rcases wildRepTree_contextsOf 'a' j₂ _ hca with ⟨p, hp, rfl⟩
      simp only [Context.shift_shift, Context.shift_plug, Context.plug_empty, List.nil_append,
        List.append_assoc, ← List.replicate_add] at hL
      rcases mem_abLanguage_iff.mp hL with ⟨n, _, heq⟩
      have ⟨h1, h2⟩ := list_ab_eq_ab_inj heq
      omega
    · rcases wildRepTree_substringsOf 'b' j₁ hub with ⟨r, _, _, rfl⟩
      rcases wildRepTree_contextsOf 'b' j₂ _ hcb with ⟨p, _, rfl⟩
      simp only [Context.shift_shift, Context.shift_plug, Context.plug_empty,
        List.append_nil, List.append_assoc, ← List.replicate_add] at hL ⊢
      rcases mem_abLanguage_iff.mp hL with ⟨n, _, heq⟩
      have ⟨h1, _⟩ := list_ab_eq_ab_inj heq
      rw [heq, ← h1]
      simp only [abTestSet, Finset.mem_image, Finset.mem_range]
      exact ⟨j₂, hj₂, rfl⟩

private lemma biasedTestForest_swapSet_card_ge (m : ℕ) :
    m * m ≤ (swapSet (biasedTestForest m)).card := by
  let pairs : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let f : ℕ × ℕ → List Char := fun p ↦
    List.replicate (p.1 + 1) 'a' ++ List.replicate (p.2 + 1) 'b'
  have hinj : Set.InjOn f (pairs : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ heq
    have ⟨h1, h2⟩ := list_ab_eq_ab_inj heq
    ext <;> omega
  have hsub : pairs.image f ⊆ swapSet (biasedTestForest m) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨i, j⟩, hij, rfl⟩
    simp only [pairs, Finset.mem_product, Finset.mem_range] at hij
    refine mem_swapSet_iff.mpr ⟨1, ?_, List.replicate (i + 1) 'a', ?_,
      Context.mk [] (List.replicate (j + 1) 'b'), ?_, by simp [f]⟩
    · refine mem_forestNonterminals_iff.mpr ⟨biasedTestTree i, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hij.1, rfl⟩
      · simp [biasedTestTree, wildRepTree_nonterminals]
    · refine mem_forestSubstrings_iff.mpr ⟨biasedTestTree i, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hij.1, rfl⟩
      · simp only [biasedTestTree, ParseTree.substringsOf_node, Nat.zero_ne_one, ↓reduceIte,
          Finset.empty_union, ParseTree.substringsOfList_cons, Finset.mem_union]
        left
        have htop : (wildRepTree 'a' i).yield ∈ (wildRepTree 'a' i).substringsOf 1 := by
          cases i <;> simp [wildRepTree]
        simpa [wildRepTree_yield] using htop
    · refine mem_forestContexts_iff.mpr ⟨biasedTestTree j, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hij.2, rfl⟩
      · simp only [biasedTestTree, ParseTree.contextsOf_node, Nat.zero_ne_one, ↓reduceIte,
          Finset.empty_union, ParseTree.contextsOfList_cons, List.nil_append,
          ParseTree.yieldList_cons, ParseTree.yieldList_nil, List.append_nil,
          wildRepTree_yield, Finset.mem_union]
        left
        have htop : (Context.empty.shift [] (List.replicate (j + 1) 'b')) ∈
            (wildRepTree 'a' j).contextsOf 1
              (Context.empty.shift [] (List.replicate (j + 1) 'b')) := by
          cases j <;> simp [wildRepTree]
        simpa [Context.shift_empty] using htop
  calc
    m * m = pairs.card := by simp [pairs, Finset.card_product]
    _ = (pairs.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (swapSet (biasedTestForest m)).card := Finset.card_le_card hsub

private lemma biasedGrammar_aux_derives_only_ab (k i : ℕ) :
    ∀ {w : List Char},
      (biasedGrammar k).Derives [.nonterminal (i + 2)] (w.map Symbol.terminal) →
      w = ['a', 'b'] := by
  intro w hder
  rw [ContextFreeGrammar.derives_nonterminal_iff] at hder
  rcases hder with hnil | ⟨r, hr, hrin, hrest⟩
  · exfalso
    have hmem : Symbol.nonterminal (i + 2) ∈
        (w.map Symbol.terminal : List (Symbol Char ℕ)) := by
      rw [hnil]; simp
    simp at hmem
  · have hr_eq : r = ⟨i + 2, [.terminal 'a', .terminal 'b']⟩ := by
      simp only [biasedGrammarRules, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | (rfl | rfl | rfl | rfl | rfl))
      · simp at hrin
      · simp only at hrin
        have hij : j = i := by omega
        subst hij; rfl
      · simp at hrin
      · simp at hrin
      · simp at hrin
      · simp at hrin
      · simp at hrin
    subst hr_eq
    change (biasedGrammar k).Derives (['a', 'b'].map Symbol.terminal)
      (w.map Symbol.terminal) at hrest
    rw [ContextFreeGrammar.derives_map_terminal_iff] at hrest
    exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hrest

private lemma startRulePrecision_biasedGrammar_ge (k : ℕ) :
    (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ startRulePrecision (biasedGrammar k) (abLanguage 'a' 'b') := by
  classical
  unfold startRulePrecision
  let startValid : Finset (ContextFreeRule Char ℕ) :=
    (Finset.range k).image fun i ↦ ⟨0, [.nonterminal (i + 2)]⟩
  let wildStart : ContextFreeRule Char ℕ := ⟨0, [.nonterminal 1, .nonterminal 1]⟩
  have hsr_eq : startProductions (biasedGrammar k) = insert wildStart startValid := by
    ext r
    simp only [startProductions, Finset.mem_filter, biasedGrammarRules, Finset.mem_union,
      Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, startValid,
      wildStart]
    constructor
    · rintro ⟨((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)), hin⟩
      · right; exact ⟨i, hi, rfl⟩
      · simp at hin
      · left; rfl
      · simp at hin
      · simp at hin
      · simp at hin
      · simp at hin
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨Or.inl (Or.inl ⟨i, hi, rfl⟩), rfl⟩
  have hnotmem : wildStart ∉ startValid := by
    simp only [startValid, wildStart, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i _ h
    have hout := congrArg ContextFreeRule.output h
    simp at hout
  have hcard_valid : startValid.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have hout := congrArg ContextFreeRule.output h
      simp only [List.cons.injEq, Symbol.nonterminal.injEq, and_true] at hout
      omega), Finset.card_range]
  have hcard_sr : (startProductions (biasedGrammar k)).card = k + 1 := by
    rw [hsr_eq, Finset.card_insert_of_notMem hnotmem, hcard_valid]
  have hvalid_sub : startValid ⊆ (startProductions (biasedGrammar k)).filter fun r ↦
      ∀ w : List Char, (biasedGrammar k).Derives r.output (w.map Symbol.terminal) →
        w ∈ abLanguage 'a' 'b' := by
    intro r hr
    rw [Finset.mem_filter]
    refine ⟨by rw [hsr_eq]; exact Finset.mem_insert_of_mem hr, ?_⟩
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    intro w hder
    have hw := biasedGrammar_aux_derives_only_ab k i hder
    exact mem_abLanguage_iff.mpr ⟨1, le_rfl, hw⟩
  dsimp only
  rw [hcard_sr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (hcard_valid ▸ Finset.card_le_card hvalid_sub)

private lemma biasedTestForest_swapPrecision_le (N : ℕ) (hN : 1 ≤ N) :
    swapPrecision (biasedTestForest N) (abLanguage 'a' 'b') ≤ 1 / (N : ℝ) := by
  classical
  unfold swapPrecision
  have hnum_le :
      ((swapSet (biasedTestForest N)).filter fun w ↦ w ∈ abLanguage 'a' 'b').card ≤ N := by
    have hsub : (swapSet (biasedTestForest N)).filter (fun w ↦ w ∈ abLanguage 'a' 'b') ⊆
        abTestSet N := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact biasedTestForest_valid_swaps_subset N w hw.1 hw.2
    exact (Finset.card_le_card hsub).trans (by
      calc (abTestSet N).card ≤ (Finset.range N).card := Finset.card_image_le
        _ = N := Finset.card_range N)
  have hden_ge : N * N ≤ (swapSet (biasedTestForest N)).card :=
    biasedTestForest_swapSet_card_ge N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((swapSet (biasedTestForest N)).card : ℝ) := by
    have : 0 < N * N := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast lt_of_lt_of_le this hden_ge
  rw [div_le_div_iff₀ hden_pos hN_pos]
  have hnum_r : (((swapSet (biasedTestForest N)).filter fun w ↦
      w ∈ abLanguage 'a' 'b').card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnum_le
  have hden_r : (N : ℝ) * (N : ℝ) ≤ ((swapSet (biasedTestForest N)).card : ℝ) := by
    exact_mod_cast hden_ge
  nlinarith

/-- **Structural Bias of Sampling Precision vs. Swap Precision (`main.tex:860`, Table 4)**:
For every `ε > 0`, there exist an overgeneralized context-free grammar `G` for the Section 2
language `L = {a^n b^n | n ≥ 1}`, a nonempty test set `testSet ⊆ L`, and a parse-tree forest `F`
whose rules all belong to `G`, such that:
1. `grammarRecall G testSet = 1` (100% test recall);
2. `1 - ε ≤ startRulePrecision G L` (sampling precision is arbitrarily close to `1`);
3. `swapPrecision F L ≤ ε` (swap precision is arbitrarily close to `0`, detecting the
   overgeneralization);
4. `f1Score (swapPrecision F L) (grammarRecall G testSet) ≤ 2 * ε`. -/
theorem structural_bias_sampling_vs_swap_precision {ε : ℝ} (hε : 0 < ε) :
    ∃ (k m : ℕ),
      let G := biasedGrammar k
      let L := abLanguage 'a' 'b'
      let testSet := abTestSet m
      let F := biasedTestForest m
      testSet.Nonempty ∧
      (∀ w ∈ testSet, w ∈ L) ∧
      (∀ t ∈ F, t.rules ⊆ G.rules) ∧
      grammarRecall G testSet = 1 ∧
      1 - ε ≤ startRulePrecision G L ∧
      swapPrecision F L ≤ ε ∧
      f1Score (swapPrecision F L) (grammarRecall G testSet) ≤ 2 * ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    have : 0 < 1 / ε := div_pos zero_lt_one hε
    linarith
  have hne : (abTestSet N).Nonempty :=
    ⟨['a', 'b'], Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hrec : grammarRecall (biasedGrammar N) (abTestSet N) = 1 := by
    rw [grammarRecall_eq_one_iff hne]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    rw [ContextFreeGrammar.mem_language_iff]
    have hder := ParseTree.derives_yield (biasedGrammar N) (biasedTestTree_rules_subset N j)
    simpa [biasedTestTree, wildRepTree_yield] using hder
  have hsp_le : swapPrecision (biasedTestForest N) (abLanguage 'a' 'b') ≤ ε := by
    have h1 := biasedTestForest_swapPrecision_le N hN_pos
    have hinv : 1 / (N : ℝ) ≤ ε := by
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hN_pos_r]
      have hmul : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
      linarith
    exact le_trans h1 hinv
  refine ⟨N, N, hne, ?_, ?_, hrec, ?_, hsp_le, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact mem_abLanguage_iff.mpr ⟨j + 1, by omega, rfl⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    exact biasedTestTree_rules_subset N j
  · have hge := startRulePrecision_biasedGrammar_ge N
    have h1 : 1 - ε ≤ (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ hpos1]
      have hmul : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
      nlinarith
    exact le_trans h1 hge
  · have hp0 : 0 ≤ swapPrecision (biasedTestForest N) (abLanguage 'a' 'b') :=
      swapPrecision_nonneg _ _
    rw [hrec]
    unfold f1Score
    have hpos : 0 < swapPrecision (biasedTestForest N) (abLanguage 'a' 'b') + 1 := by linarith
    simp only [ne_of_gt hpos, ↓reduceIte]
    rw [div_le_iff₀ hpos]
    nlinarith

end StructuralBias

end Papers.arxiv_2601_12385
