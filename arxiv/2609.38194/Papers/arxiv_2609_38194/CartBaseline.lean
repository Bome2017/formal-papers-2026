module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenxuanyin Zou, Jiayang Ren, Qiangqiang
   Mao, Jing Liu, Marcus Lai, Yankai Cao, "A Moving-Horizon Approximate Branch-and-Reduce Method
   for Deep Classification Trees", arXiv:2609.38194 (v1), https://arxiv.org/abs/2609.38194.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38194.Defs

/-!
# Misclassification-Based Greedy `CART`, Depth-1 Optimality, and Depth Monotonicity

This module formalizes the deterministic misclassification-based greedy `CART` baseline over
supervised classification datasets in $\mathbb{R}^p \times Y$, its lexicographic-first candidate
split selector, its recursive tree construction and empirical misclassification loss, exact
depth-$1$ optimality, and depth monotonicity.

## Main declarations
- `Papers.arxiv_2609_38194.majorityLabel`, `Papers.arxiv_2609_38194.constLoss_majorityLabel`,
  `Papers.arxiv_2609_38194.majorityLabel_le_of_constLoss_eq`: deterministic least-index majority
  class prediction attaining $V_0(\mathcal{I})$.
- `Papers.arxiv_2609_38194.greedySplitScore`, `Papers.arxiv_2609_38194.cartScanFeature`,
  `Papers.arxiv_2609_38194.cartBestSplit`, `Papers.arxiv_2609_38194.cartBestSplit_lex_min`,
  `Papers.arxiv_2609_38194.cartBestSplit_fst_ne_of_exists_lt`: one-step greedy misclassification
  split score and deterministic lexicographic-first split selector.
- `Papers.arxiv_2609_38194.cartTree`, `Papers.arxiv_2609_38194.cartLoss`,
  `Papers.arxiv_2609_38194.cartLoss_one_eq_optimalLoss`,
  `Papers.arxiv_2609_38194.cartLoss_succ_le`, `Papers.arxiv_2609_38194.cartLoss_anti_depth`:
  recursive misclassification `CART` tree $\hat{T}_d(\mathcal{I})$, its loss $W_d(\mathcal{I})$,
  exact depth-$1$ optimality $W_1(\mathcal{I}) = V_1(\mathcal{I})$, and depth monotonicity
  $W_{d+1}(\mathcal{I}) \le W_d(\mathcal{I})$.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`appendix.tex`):
- `\label{recallCART}`, `\label{potentialloss}`: `majorityLabel`, `constLoss_majorityLabel`,
  `majorityLabel_le_of_constLoss_eq`, `majorityLabel_eq_iff`.
- `\label{losscart}`: `greedySplitScore`, `greedySplitScore_le_leafOptimalLoss`,
  `greedySplitScore_eq_splitOptimalLoss_one`, `cartScanFeature`, `cartBestSplit`,
  `cartBestSplit_snd_mem_candidateIndices`, `greedySplitScore_cartBestSplit_le`,
  `greedySplitScore_cartBestSplit_eq_optimalLoss_one`, `cartBestSplit_lex_min`,
  `cartBestSplit_fst_ne_of_exists_lt`.
- `\label{eq:cart_loss}`, `\label{eq:cart_loss_recursion}`:
  `cartTree`, `cartLoss`, `cartTree_depth`, `cartLoss_zero`, `cartTree_of_terminal`,
  `cartLoss_of_terminal`, `cartTree_succ_of_nonterminal`, `cartLoss_succ_of_nonterminal`,
  `cartLoss_succ`, `optimalLoss_le_cartLoss`.
- Depth-$1$ optimality: `cartLoss_one_eq_optimalLoss`.
- Depth monotonicity: `cartLoss_succ_le`, `cartLoss_anti_depth`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Majority-Class Leaf Prediction -/

section MajorityLabel
variable {n p : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] [Nonempty Y] (D : Dataset n p Y)

/-- Deterministic majority-class leaf prediction $c' \in \arg\min_{c \in Y} L(\mathcal{I}, c)$,
selecting the least class label in $Y$ attaining the optimal leaf loss $V_0(\mathcal{I})$. -/
noncomputable def majorityLabel (I : Finset (Fin n)) : Y :=
  (Finset.univ.filter (fun c : Y ↦ constLoss D I c = leafOptimalLoss D I)).min'
    ((exists_constLoss_eq_leafOptimalLoss D I).imp fun _ hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)

lemma majorityLabel_def (I : Finset (Fin n)) :
    majorityLabel D I =
      (Finset.univ.filter (fun c : Y ↦ constLoss D I c = leafOptimalLoss D I)).min'
        ((exists_constLoss_eq_leafOptimalLoss D I).imp fun _ hc ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩) := by rfl

/-- The constant-label loss of `majorityLabel D I` attains `leafOptimalLoss D I`. -/
@[simp] theorem constLoss_majorityLabel (I : Finset (Fin n)) :
    constLoss D I (majorityLabel D I) = leafOptimalLoss D I := by
  rw [majorityLabel_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun c : Y ↦ constLoss D I c = leafOptimalLoss D I) _)).2

/-- `majorityLabel D I` is less than or equal to any class label attaining `leafOptimalLoss D I`. -/
theorem majorityLabel_le_of_constLoss_eq {I : Finset (Fin n)} {c : Y}
    (hc : constLoss D I c = leafOptimalLoss D I) : majorityLabel D I ≤ c := by
  rw [majorityLabel_def]; exact Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)

lemma majorityLabel_le_of_constLoss_le {I : Finset (Fin n)} {c : Y}
    (hc : constLoss D I c ≤ leafOptimalLoss D I) : majorityLabel D I ≤ c :=
  majorityLabel_le_of_constLoss_eq D (le_antisymm hc (leafOptimalLoss_le_constLoss D I c))

/-- Characterization of `majorityLabel D I` as the unique least minimizer of `constLoss D I`. -/
theorem majorityLabel_eq_iff {I : Finset (Fin n)} {c : Y} :
    majorityLabel D I = c ↔ constLoss D I c = leafOptimalLoss D I ∧
      ∀ c' : Y, constLoss D I c' = leafOptimalLoss D I → c ≤ c' := by
  refine ⟨?_, fun ⟨hc, hmin⟩ ↦
    le_antisymm (majorityLabel_le_of_constLoss_eq D hc) (hmin _ (constLoss_majorityLabel D I))⟩
  rintro rfl
  exact ⟨constLoss_majorityLabel D I, fun _ hc' ↦ majorityLabel_le_of_constLoss_eq D hc'⟩
end MajorityLabel

/-! ### One-Step Greedy Split Score and Feature Candidate Scan -/

section GreedySplitScore
variable {n p : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] [Nonempty Y] (D : Dataset n p Y)

/-- One-step misclassification greedy split score
$V_0(\mathcal{I}_{[0, k]}^a) + V_0(\mathcal{I}_{[k, n_a]}^a)$ on sample subset $I$ for feature $a$
and candidate threshold index $k$. -/
noncomputable def greedySplitScore (I : Finset (Fin n)) (a : Fin p) (k : ℕ) : ℕ :=
  leafOptimalLoss D (leftChildSamples D I a k) + leafOptimalLoss D (rightChildSamples D I a k)

lemma greedySplitScore_def (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    greedySplitScore D I a k = leafOptimalLoss D (leftChildSamples D I a k) +
      leafOptimalLoss D (rightChildSamples D I a k) := by rfl

@[simp] lemma greedySplitScore_empty (a : Fin p) (k : ℕ) : greedySplitScore D ∅ a k = 0 := by
  obtain ⟨hL, hR⟩ := Finset.union_eq_empty.mp (leftChildSamples_union_rightChildSamples D ∅ a k)
  rw [greedySplitScore_def, hL, hR, leafOptimalLoss_empty, add_zero]

@[simp] lemma greedySplitScore_zero (I : Finset (Fin n)) (a : Fin p) :
    greedySplitScore D I a 0 = leafOptimalLoss D I := by
  rw [greedySplitScore_def, leftChildSamples_zero, rightChildSamples_zero, leafOptimalLoss_empty,
    zero_add]

@[simp] lemma greedySplitScore_numDistinctValues (I : Finset (Fin n)) (a : Fin p) :
    greedySplitScore D I a (numDistinctValues D I a) = leafOptimalLoss D I := by
  rw [greedySplitScore_def, leftChildSamples_numDistinctValues,
    rightChildSamples_numDistinctValues, leafOptimalLoss_empty, add_zero]

/-- Splitting sample set $I$ at any feature $a$ and index $k$ never increases combined child leaf
loss beyond $V_0(I)$. -/
theorem greedySplitScore_le_leafOptimalLoss (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    greedySplitScore D I a k ≤ leafOptimalLoss D I :=
  calc greedySplitScore D I a k
      = leafOptimalLoss D (leftChildSamples D I a k) +
          leafOptimalLoss D (rightChildSamples D I a k) := greedySplitScore_def D I a k
    _ ≤ leafOptimalLoss D (leftChildSamples D I a k ∪ rightChildSamples D I a k) :=
        leafOptimalLoss_add_le_of_disjoint_union D
          (disjoint_leftChildSamples_rightChildSamples D I a k)
    _ = leafOptimalLoss D I := by rw [leftChildSamples_union_rightChildSamples]

/-- Left-to-right scan of candidate split indices `ks` on feature $a$, updating the incumbent
triple `(bestU, bestA, bestK)` strictly when `greedySplitScore D I a k < bestU`. -/
noncomputable def cartScanFeature (I : Finset (Fin n)) (a : Fin p)
    (init : ℕ × Fin p × ℕ) (ks : List ℕ) : ℕ × Fin p × ℕ :=
  ks.foldl (fun state k ↦
    let v := greedySplitScore D I a k
    if v < state.1 then (v, a, k) else state) init

lemma cartScanFeature_def (I : Finset (Fin n)) (a : Fin p)
    (init : ℕ × Fin p × ℕ) (ks : List ℕ) :
    cartScanFeature D I a init ks = ks.foldl (fun state k ↦
      let v := greedySplitScore D I a k
      if v < state.1 then (v, a, k) else state) init := by rfl

@[simp] lemma cartScanFeature_nil (I : Finset (Fin n)) (a : Fin p) (init : ℕ × Fin p × ℕ) :
    cartScanFeature D I a init [] = init := by rfl

@[simp] lemma cartScanFeature_cons (I : Finset (Fin n)) (a : Fin p) (init : ℕ × Fin p × ℕ)
    (k : ℕ) (ks : List ℕ) :
    cartScanFeature D I a init (k :: ks) = cartScanFeature D I a
      (if greedySplitScore D I a k < init.1 then (greedySplitScore D I a k, a, k) else init) ks :=
  by rfl

lemma cartScanFeature_append (I : Finset (Fin n)) (a : Fin p) (init : ℕ × Fin p × ℕ)
    (ks₁ ks₂ : List ℕ) :
    cartScanFeature D I a init (ks₁ ++ ks₂) =
      cartScanFeature D I a (cartScanFeature D I a init ks₁) ks₂ := by
  rw [cartScanFeature_def, List.foldl_append, ← cartScanFeature_def, ← cartScanFeature_def]

lemma cartScanFeature_fst_le (I : Finset (Fin n)) (a : Fin p) (init : ℕ × Fin p × ℕ)
    (ks : List ℕ) : (cartScanFeature D I a init ks).1 ≤ init.1 := by
  induction ks generalizing init with
  | nil => exact le_rfl
  | cons k ks ih =>
    rw [cartScanFeature_cons]; refine (ih _).trans ?_
    split_ifs with h; · exact h.le
    · exact le_rfl

lemma cartScanFeature_fst_le_of_mem (I : Finset (Fin n)) (a : Fin p) (init : ℕ × Fin p × ℕ)
    {ks : List ℕ} {k : ℕ} (hk : k ∈ ks) :
    (cartScanFeature D I a init ks).1 ≤ greedySplitScore D I a k := by
  induction ks generalizing init with
  | nil => cases hk
  | cons k₀ ks ih =>
    rw [cartScanFeature_cons]
    rcases List.mem_cons.mp hk with rfl | hk'
    · refine (cartScanFeature_fst_le D I a _ ks).trans ?_
      split_ifs with h; · exact le_rfl
      · exact not_lt.mp h
    · exact ih _ hk'

/-- If no index in `ks` strictly improves upon `init.1`, `cartScanFeature` leaves `init`
unchanged. -/
theorem cartScanFeature_eq_init_of_forall_ge (I : Finset (Fin n)) (a : Fin p)
    (init : ℕ × Fin p × ℕ) {ks : List ℕ}
    (h : ∀ k ∈ ks, init.1 ≤ greedySplitScore D I a k) :
    cartScanFeature D I a init ks = init := by
  induction ks generalizing init with
  | nil => rfl
  | cons k ks ih =>
    have hk : ¬ greedySplitScore D I a k < init.1 := not_lt_of_ge (h k List.mem_cons_self)
    simp only [cartScanFeature_cons, hk, ↓reduceIte]
    exact ih init fun k' hk' ↦ h k' (List.mem_cons_of_mem k hk')

private def IsLexMinOn (I : Finset (Fin n)) (S : Set (Fin p × ℕ)) (s : ℕ × Fin p × ℕ) : Prop :=
  s.1 = greedySplitScore D I s.2.1 s.2.2 ∧ s.2 ∈ S ∧
    (∀ q ∈ S, s.1 ≤ greedySplitScore D I q.1 q.2) ∧
    (∀ q ∈ S, (q.1 < s.2.1 ∨ (q.1 = s.2.1 ∧ q.2 < s.2.2)) → s.1 < greedySplitScore D I q.1 q.2)

private lemma isLexMinOn_step {I : Finset (Fin n)} {S : Set (Fin p × ℕ)} {s : ℕ × Fin p × ℕ}
    (hs : IsLexMinOn D I S s) (a : Fin p) (k : ℕ)
    (hlex : ∀ q ∈ S, q.1 < a ∨ (q.1 = a ∧ q.2 < k)) :
    IsLexMinOn D I (S ∪ {(a, k)})
      (if greedySplitScore D I a k < s.1 then (greedySplitScore D I a k, a, k) else s) := by
  rcases hs with ⟨hval, hmem, hle, hlt⟩
  split_ifs with himp
  · refine ⟨rfl, Or.inr rfl, ?_, ?_⟩
    · rintro q (hq | rfl); · exact himp.le.trans (hle q hq)
      · exact le_rfl
    · rintro q (hq | rfl) hq_lt; · exact himp.trans_le (hle q hq)
      · exact hq_lt.elim (fun ha ↦ absurd ha (lt_irrefl _)) (fun ⟨_, hk⟩ ↦ absurd hk (lt_irrefl _))
  · refine ⟨hval, Or.inl hmem, ?_, ?_⟩
    · rintro q (hq | rfl); · exact hle q hq
      · exact not_lt.mp himp
    · rintro q (hq | rfl) hq_lt; · exact hlt q hq hq_lt
      · exfalso
        rcases hlex s.2 hmem with hs_lt | ⟨hs_eq, hs_k⟩
        · exact hq_lt.elim (lt_asymm hs_lt) fun ⟨ha, _⟩ ↦ hs_lt.ne ha.symm
        · exact hq_lt.elim (fun ha ↦ ha.ne hs_eq.symm) fun ⟨_, hk⟩ ↦ lt_asymm hs_k hk

private lemma isLexMinOn_cartScanFeature_next {I : Finset (Fin n)} {S : Set (Fin p × ℕ)}
    {s : ℕ × Fin p × ℕ} (hs : IsLexMinOn D I S s) (a : Fin p) (ha : ∀ q ∈ S, q.1 < a) (m : ℕ) :
    IsLexMinOn D I (S ∪ {q : Fin p × ℕ | q.1 = a ∧ q.2 < m})
      (cartScanFeature D I a s (List.range m)) := by
  induction m with
  | zero =>
    have hset : S ∪ {q : Fin p × ℕ | q.1 = a ∧ q.2 < 0} = S := by simp
    rw [hset]; exact hs
  | succ m ih =>
    rw [List.range_succ, cartScanFeature_append, cartScanFeature_cons, cartScanFeature_nil]
    have hset : S ∪ {q : Fin p × ℕ | q.1 = a ∧ q.2 < m + 1} =
        (S ∪ {q : Fin p × ℕ | q.1 = a ∧ q.2 < m}) ∪ {(a, m)} := by
      ext ⟨a', k'⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro (hq | ⟨rfl, hk⟩)
        · exact Or.inl (Or.inl hq)
        · exact (Nat.lt_succ_iff_lt_or_eq.mp hk).imp (fun hlt ↦ Or.inr ⟨rfl, hlt⟩)
            fun heq ↦ ⟨rfl, heq⟩
      · rintro ((hq | ⟨rfl, hk⟩) | ⟨rfl, rfl⟩)
        · exact Or.inl hq
        · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hk⟩
        · exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
    rw [hset]; refine isLexMinOn_step D ih a m ?_
    rintro q (hq | ⟨rfl, hk⟩)
    · exact Or.inl (ha q hq)
    · exact Or.inr ⟨rfl, hk⟩
end GreedySplitScore

/-! ### Lexicographic-First Greedy Split Selector -/

section CartBestSplit
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Over a nonempty feature set, the one-step greedy split score equals the depth-$1$ root-split
optimal loss $V_1(\mathcal{I}, a, k)$. -/
theorem greedySplitScore_eq_splitOptimalLoss_one (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    greedySplitScore D I a k = splitOptimalLoss D 1 I a k := by
  rw [greedySplitScore_def, splitOptimalLoss_succ, optimalLoss_zero, optimalLoss_zero]

/-- Deterministic lexicographic-first greedy split selector $(a', k')$ scanning features
$a \in \mathrm{Fin}\,p$ in ascending index order and threshold indices $k \in \{0, \dots, n_a\}$ in
ascending order, updating only on strict score improvement. -/
noncomputable def cartBestSplit (I : Finset (Fin n)) : Fin p × ℕ :=
  let a₀ : Fin p := ⟨0, NeZero.pos p⟩
  let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
  ((List.finRange p).foldl
    (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1))) init).2

lemma cartBestSplit_def (I : Finset (Fin n)) :
    cartBestSplit D I =
      let a₀ : Fin p := ⟨0, NeZero.pos p⟩
      let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
      ((List.finRange p).foldl
        (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1)))
        init).2 := by rfl

private lemma isLexMinOn_cartScanFeature_first (I : Finset (Fin n)) :
    let a₀ : Fin p := ⟨0, NeZero.pos p⟩
    ∀ m : ℕ, IsLexMinOn D I {q : Fin p × ℕ | q.1 = a₀ ∧ q.2 < m + 1}
      (cartScanFeature D I a₀ (greedySplitScore D I a₀ 0, a₀, 0) (List.range (m + 1))) := by
  intro a₀ m; induction m with
  | zero =>
    have hset : {q : Fin p × ℕ | q.1 = a₀ ∧ q.2 < 1} = {(a₀, 0)} := by
      ext ⟨a, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Nat.lt_one_iff]
    have hscan : cartScanFeature D I a₀ (greedySplitScore D I a₀ 0, a₀, 0) (List.range 1) =
        (greedySplitScore D I a₀ 0, a₀, 0) := by
      change cartScanFeature D I a₀ (greedySplitScore D I a₀ 0, a₀, 0) [0] = _; simp
    rw [hset, hscan]; refine ⟨rfl, rfl, ?_, ?_⟩
    · rintro _ rfl; exact le_rfl
    · rintro _ rfl (ha | ⟨_, hk⟩)
      · exact absurd ha (lt_irrefl _)
      · exact absurd hk (lt_irrefl _)
  | succ m ih =>
    rw [List.range_succ, cartScanFeature_append, cartScanFeature_cons, cartScanFeature_nil]
    have hset : {q : Fin p × ℕ | q.1 = a₀ ∧ q.2 < m + 2} =
        {q : Fin p × ℕ | q.1 = a₀ ∧ q.2 < m + 1} ∪ {(a₀, m + 1)} := by
      ext ⟨a, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]; omega
    rw [hset]; exact isLexMinOn_step D ih a₀ (m + 1) fun q hq ↦ Or.inr ⟨hq.1, hq.2⟩

private lemma isLexMinOn_foldl_take_finRange (I : Finset (Fin n)) :
    let a₀ : Fin p := ⟨0, NeZero.pos p⟩
    let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
    ∀ r : ℕ, 1 ≤ r → r ≤ p →
      IsLexMinOn D I {q : Fin p × ℕ | q.1.val < r ∧ q.2 ≤ numDistinctValues D I q.1}
        (((List.finRange p).take r).foldl
          (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1)))
          init) := by
  intro a₀ init r hr1 hrp
  have ha0_val : a₀.val = 0 := rfl
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction t with
  | zero =>
    have hlen : 0 < (List.finRange p).length := by simp [NeZero.pos p]
    rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem hlen, Option.toList_some,
      List.nil_append, List.foldl_cons, List.foldl_nil]
    simp only [List.getElem_finRange, Fin.cast_mk]
    have hset : {q : Fin p × ℕ | q.1.val < 1 ∧ q.2 ≤ numDistinctValues D I q.1} =
        {q : Fin p × ℕ | q.1 = a₀ ∧ q.2 < numDistinctValues D I a₀ + 1} := by
      ext ⟨a, k⟩; simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨ha, hk⟩
        have ha' : a = a₀ := Fin.ext (by omega)
        rw [ha'] at hk ⊢; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, hk⟩; exact ⟨by omega, by omega⟩
    rw [hset]; exact isLexMinOn_cartScanFeature_first D I (numDistinctValues D I a₀)
  | succ t ih =>
    have hlen : t + 1 < (List.finRange p).length := by rw [List.length_finRange]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.getElem_finRange, Fin.cast_mk]
    let ar : Fin p := ⟨t + 1, by omega⟩
    have har : ar.val = t + 1 := rfl
    have hstep := isLexMinOn_cartScanFeature_next D (ih (Nat.succ_pos t) (by omega)) ar
      (fun q hq ↦ Fin.lt_def.mpr hq.1) (numDistinctValues D I ar + 1)
    have hset : {q : Fin p × ℕ | q.1.val < t + 2 ∧ q.2 ≤ numDistinctValues D I q.1} =
        {q : Fin p × ℕ | q.1.val < t + 1 ∧ q.2 ≤ numDistinctValues D I q.1} ∪
          {q : Fin p × ℕ | q.1 = ar ∧ q.2 < numDistinctValues D I ar + 1} := by
      ext ⟨a, k⟩; simp only [Set.mem_ofPred_eq, Set.mem_union]; constructor
      · rintro ⟨ha, hk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · exact Or.inl ⟨hlt, hk⟩
        · have ha' : a = ar := Fin.ext heq
          rw [ha'] at hk; exact Or.inr ⟨ha', by omega⟩
      · rintro (⟨ha, hk⟩ | ⟨ha', hk⟩)
        · exact ⟨by omega, hk⟩
        · rw [ha', har]; exact ⟨by omega, by omega⟩
    rw [hset]; exact hstep

private lemma isLexMinOn_cartBestSplit_full (I : Finset (Fin n)) :
    let a₀ : Fin p := ⟨0, NeZero.pos p⟩
    let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
    IsLexMinOn D I {q : Fin p × ℕ | q.2 ∈ candidateIndices D I q.1}
      ((List.finRange p).foldl
        (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1)))
        init) := by
  have h := isLexMinOn_foldl_take_finRange D I p (NeZero.pos p) le_rfl
  have htake : (List.finRange p).take p = List.finRange p := List.take_of_length_le (by simp)
  have hset : {q : Fin p × ℕ | q.1.val < p ∧ q.2 ≤ numDistinctValues D I q.1} =
      {q : Fin p × ℕ | q.2 ∈ candidateIndices D I q.1} := by ext ⟨a, k⟩; simp
  simpa only [htake, hset] using h

/-- Full fold identity relating the feature scan accumulator to `cartBestSplit D I` and its
`greedySplitScore`. -/
theorem foldl_cartScanFeature_eq_cartBestSplit (I : Finset (Fin n)) :
    (List.finRange p).foldl
      (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1)))
      (greedySplitScore D I ⟨0, NeZero.pos p⟩ 0, ⟨0, NeZero.pos p⟩, 0) =
      (greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2,
        (cartBestSplit D I).1, (cartBestSplit D I).2) := by
  have h := isLexMinOn_cartBestSplit_full D I
  rcases heq : (List.finRange p).foldl
    (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1)))
    (greedySplitScore D I ⟨0, NeZero.pos p⟩ 0, ⟨0, NeZero.pos p⟩, 0) with ⟨u, a', k'⟩
  have hu : u = greedySplitScore D I a' k' := by
    have h1 := h.1; rw [heq] at h1; exact h1
  have hpair : cartBestSplit D I = (a', k') := by rw [cartBestSplit_def]; dsimp only; rw [heq]
  rw [hpair, hu]

private lemma isLexMinOn_cartBestSplit (I : Finset (Fin n)) :
    IsLexMinOn D I {q : Fin p × ℕ | q.2 ∈ candidateIndices D I q.1}
      (greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2,
        (cartBestSplit D I).1, (cartBestSplit D I).2) := by
  have h := isLexMinOn_cartBestSplit_full D I
  dsimp only at h
  rwa [foldl_cartScanFeature_eq_cartBestSplit D I] at h

/-- The threshold index selected by `cartBestSplit D I` belongs to `candidateIndices` for the
selected feature. -/
theorem cartBestSplit_snd_mem_candidateIndices (I : Finset (Fin n)) :
    (cartBestSplit D I).2 ∈ candidateIndices D I (cartBestSplit D I).1 :=
  (isLexMinOn_cartBestSplit D I).2.1

/-- `cartBestSplit D I` minimizes `greedySplitScore D I a k` over all features $a$ and candidate
indices $k \in \mathcal{K}^a$. -/
theorem greedySplitScore_cartBestSplit_le (I : Finset (Fin n)) (a : Fin p) {k : ℕ}
    (hk : k ∈ candidateIndices D I a) :
    greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2 ≤
      greedySplitScore D I a k :=
  (isLexMinOn_cartBestSplit D I).2.2.1 (a, k) hk

/-- The greedy split score achieved by `cartBestSplit D I` equals the globally optimal depth-$1$
loss $V_1(\mathcal{I})$. -/
theorem greedySplitScore_cartBestSplit_eq_optimalLoss_one (I : Finset (Fin n)) :
    greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2 = optimalLoss D 1 I := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, k, hk_mem, hk_eq⟩ := exists_root_split_eq_optimalLoss D I (le_refl 1)
    calc greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2
        ≤ greedySplitScore D I a k := greedySplitScore_cartBestSplit_le D I a hk_mem
      _ = splitOptimalLoss D 1 I a k := greedySplitScore_eq_splitOptimalLoss_one D I a k
      _ = optimalLoss D 1 I := hk_eq
  · rw [greedySplitScore_eq_splitOptimalLoss_one]
    exact optimalLoss_le_splitOptimalLoss D I _ _ (le_refl 1)

/-- Every candidate pair $(a, k)$ lexicographically preceding `cartBestSplit D I` has strictly
larger greedy split score. -/
theorem lt_greedySplitScore_of_lex_lt (I : Finset (Fin n)) {a : Fin p} {k : ℕ}
    (hk : k ∈ candidateIndices D I a)
    (hlex : a < (cartBestSplit D I).1 ∨ (a = (cartBestSplit D I).1 ∧ k < (cartBestSplit D I).2)) :
    greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2 <
      greedySplitScore D I a k :=
  (isLexMinOn_cartBestSplit D I).2.2.2 (a, k) hk hlex

/-- Lexicographic optimality characterization of `cartBestSplit D I`: it precedes in lexicographic
order every candidate split $(a, k)$ whose score is at most that of `cartBestSplit D I`. -/
theorem cartBestSplit_lex_min (I : Finset (Fin n)) {a : Fin p} {k : ℕ}
    (hk : k ∈ candidateIndices D I a)
    (hle : greedySplitScore D I a k ≤
      greedySplitScore D I (cartBestSplit D I).1 (cartBestSplit D I).2) :
    (cartBestSplit D I).1 < a ∨ ((cartBestSplit D I).1 = a ∧ (cartBestSplit D I).2 ≤ k) := by
  rcases lt_trichotomy (cartBestSplit D I).1 a with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_of_not_gt fun hk_lt ↦
      not_lt_of_ge hle (lt_greedySplitScore_of_lex_lt D I hk (Or.inr ⟨heq.symm, hk_lt⟩))⟩
  · exact absurd (lt_greedySplitScore_of_lex_lt D I hk (Or.inl hgt)) (not_lt_of_ge hle)

/-- Unique characterization of `cartBestSplit D I` as the lexicographically least minimizer of
`greedySplitScore D I` over all candidate splits. -/
theorem cartBestSplit_eq_iff (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    cartBestSplit D I = (a, k) ↔
      k ∈ candidateIndices D I a ∧
        (∀ a' : Fin p, ∀ k' ∈ candidateIndices D I a',
          greedySplitScore D I a k ≤ greedySplitScore D I a' k') ∧
        (∀ a' : Fin p, ∀ k' ∈ candidateIndices D I a',
          greedySplitScore D I a' k' ≤ greedySplitScore D I a k →
            a < a' ∨ (a = a' ∧ k ≤ k')) := by
  constructor
  · rintro heq
    have ha : (cartBestSplit D I).1 = a := congrArg Prod.fst heq
    have hk : (cartBestSplit D I).2 = k := congrArg Prod.snd heq
    refine ⟨ha ▸ hk ▸ cartBestSplit_snd_mem_candidateIndices D I,
      fun a' k' hk' ↦ ha ▸ hk ▸ greedySplitScore_cartBestSplit_le D I a' hk',
      fun a' k' hk' hle ↦ ?_⟩
    simpa [ha, hk] using cartBestSplit_lex_min D I hk' (by simpa [ha, hk] using hle)
  · rintro ⟨hk, hmin, hlex⟩
    have hbest_mem := cartBestSplit_snd_mem_candidateIndices D I
    have h1 := cartBestSplit_lex_min D I hk (hmin _ _ hbest_mem)
    have h2 := hlex _ _ hbest_mem (greedySplitScore_cartBestSplit_le D I a hk)
    refine Prod.ext ?_ ?_
    · rcases h1 with hlt1 | ⟨heq1, _⟩
      · rcases h2 with hlt2 | ⟨heq2, _⟩
        · exact absurd (hlt1.trans hlt2) (lt_irrefl _)
        · exact heq2.symm
      · exact heq1
    · rcases h1 with hlt1 | ⟨heq1, hkle1⟩
      · rcases h2 with hlt2 | ⟨heq2, _⟩
        · exact absurd (hlt1.trans hlt2) (lt_irrefl _)
        · exact absurd (heq2 ▸ hlt1) (lt_irrefl _)
      · rcases h2 with hlt2 | ⟨_, hkle2⟩
        · exact absurd (heq1 ▸ hlt2) (lt_irrefl _)
        · exact le_antisymm hkle1 hkle2

/-- If some feature $h$ admits a candidate index $k_h \in \mathcal{K}^h$ with strictly smaller
greedy split score than every candidate index on feature $a$, then `cartBestSplit D I` does not
select feature $a$. -/
theorem cartBestSplit_fst_ne_of_exists_lt (I : Finset (Fin n)) {a h : Fin p} {kh : ℕ}
    (hkh : kh ∈ candidateIndices D I h)
    (hlt : ∀ k ∈ candidateIndices D I a, greedySplitScore D I h kh < greedySplitScore D I a k) :
    (cartBestSplit D I).1 ≠ a := by
  intro heq
  have hk_mem : (cartBestSplit D I).2 ∈ candidateIndices D I a :=
    heq ▸ cartBestSplit_snd_mem_candidateIndices D I
  have h1 := hlt (cartBestSplit D I).2 hk_mem
  have h2 := greedySplitScore_cartBestSplit_le D I h hkh
  rw [heq] at h2; exact not_lt_of_ge h2 h1
end CartBestSplit

/-! ### Recursive Misclassification-Based `CART` Tree and Loss -/

section CartTreeAndLoss
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Recursive misclassification-based `CART` tree $\hat{T}_d(\mathcal{I})$ of depth $d$ on sample
subset $I \subseteq \mathrm{Fin}\,n$, returning a constant majority-class tree when $d = 0$,
$|I| \le 1$, or $V_0(I) = 0$, and otherwise splitting at `cartBestSplit D I`. -/
noncomputable def cartTree (I : Finset (Fin n)) : ℕ → AxisAlignedTree (Fin p) ℝ Y
  | 0 => AxisAlignedTree.constTree 0 ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
  | d + 1 =>
    if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then
      AxisAlignedTree.constTree (d + 1) ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
    else
      let (a', k') := cartBestSplit D I
      AxisAlignedTree.joinSubtrees a' (candidateThreshold D I a' k')
        (cartTree (leftChildSamples D I a' k') d)
        (cartTree (rightChildSamples D I a' k') d)

lemma cartTree_def (I : Finset (Fin n)) (d : ℕ) :
    cartTree D I d =
      match d with
      | 0 => AxisAlignedTree.constTree 0 ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
      | d + 1 =>
        if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then
          AxisAlignedTree.constTree (d + 1) ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
        else
          let (a', k') := cartBestSplit D I
          AxisAlignedTree.joinSubtrees a' (candidateThreshold D I a' k')
            (cartTree D (leftChildSamples D I a' k') d)
            (cartTree D (rightChildSamples D I a' k') d) := by cases d <;> rfl

@[simp] lemma cartTree_zero (I : Finset (Fin n)) :
    cartTree D I 0 = AxisAlignedTree.constTree 0 ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I) := by rfl

lemma cartTree_succ (I : Finset (Fin n)) (d : ℕ) :
    cartTree D I (d + 1) =
      if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then
        AxisAlignedTree.constTree (d + 1) ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
      else
        let (a', k') := cartBestSplit D I
        AxisAlignedTree.joinSubtrees a' (candidateThreshold D I a' k')
          (cartTree D (leftChildSamples D I a' k') d)
          (cartTree D (rightChildSamples D I a' k') d) := by rfl

/-- `cartTree D I d` has exact depth $d$. -/
@[simp] theorem cartTree_depth (I : Finset (Fin n)) (d : ℕ) : (cartTree D I d).depth = d := by
  induction d generalizing I with
  | zero => simp
  | succ d ih =>
    rw [cartTree_succ]; split_ifs
    · simp
    · simp [ih]

/-- On any terminal sample subset ($|I| \le 1$ or $V_0(I) = 0$), `cartTree D I d` is the constant
tree predicting `majorityLabel D I`. -/
theorem cartTree_of_terminal {I : Finset (Fin n)} (d : ℕ)
    (h : I.card ≤ 1 ∨ leafOptimalLoss D I = 0) :
    cartTree D I d = AxisAlignedTree.constTree d ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I) := by
  cases d with
  | zero => rfl
  | succ d => simp only [cartTree_succ, h, ↓reduceIte]

/-- On a nonterminal sample subset ($\neg (|I| \le 1 \lor V_0(I) = 0)$), `cartTree D I (d + 1)`
joins the recursive left and right `CART` subtrees at `cartBestSplit D I`. -/
theorem cartTree_succ_of_nonterminal {I : Finset (Fin n)} (d : ℕ)
    (h : ¬ (I.card ≤ 1 ∨ leafOptimalLoss D I = 0)) :
    cartTree D I (d + 1) =
      AxisAlignedTree.joinSubtrees (cartBestSplit D I).1
        (candidateThreshold D I (cartBestSplit D I).1 (cartBestSplit D I).2)
        (cartTree D (leftChildSamples D I (cartBestSplit D I).1 (cartBestSplit D I).2) d)
        (cartTree D (rightChildSamples D I (cartBestSplit D I).1 (cartBestSplit D I).2) d) := by
  simp only [cartTree_succ, h, ↓reduceIte]

/-- Empirical misclassification loss $W_d(\mathcal{I}) = L(\mathcal{I}, \hat{T}_d(\mathcal{I}))$ of
the depth-$d$ recursive `CART` tree on sample subset $I$. -/
noncomputable def cartLoss (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  empiricalLoss D I (cartTree D I d)

lemma cartLoss_def (I : Finset (Fin n)) (d : ℕ) :
    cartLoss D I d = empiricalLoss D I (cartTree D I d) := by rfl

@[simp] lemma cartLoss_empty (d : ℕ) : cartLoss D ∅ d = 0 := by
  rw [cartLoss_def, empiricalLoss_empty]

/-- At depth $0$, the `CART` loss equals the optimal constant-label leaf loss:
$W_0(\mathcal{I}) = V_0(\mathcal{I})$. -/
@[simp] theorem cartLoss_zero (I : Finset (Fin n)) : cartLoss D I 0 = leafOptimalLoss D I := by
  rw [cartLoss_def, cartTree_zero, empiricalLoss_constTree, constLoss_majorityLabel]

/-- On any terminal sample subset ($|I| \le 1$ or $V_0(I) = 0$), the `CART` loss vanishes at every
depth $d$. -/
theorem cartLoss_of_terminal {I : Finset (Fin n)} (d : ℕ)
    (h : I.card ≤ 1 ∨ leafOptimalLoss D I = 0) : cartLoss D I d = 0 := by
  have hleaf : leafOptimalLoss D I = 0 := h.elim (leafOptimalLoss_eq_zero_of_card_le_one D) id
  rw [cartLoss_def, cartTree_of_terminal D d h, empiricalLoss_constTree, constLoss_majorityLabel,
    hleaf]

/-- On a nonterminal sample subset, $W_{d+1}(\mathcal{I})$ decomposes additively across the child
sample sets induced by `cartBestSplit D I`. -/
theorem cartLoss_succ_of_nonterminal {I : Finset (Fin n)} (d : ℕ)
    (h : ¬ (I.card ≤ 1 ∨ leafOptimalLoss D I = 0)) :
    cartLoss D I (d + 1) =
      cartLoss D (leftChildSamples D I (cartBestSplit D I).1 (cartBestSplit D I).2) d +
        cartLoss D (rightChildSamples D I (cartBestSplit D I).1 (cartBestSplit D I).2) d := by
  rw [cartLoss_def, cartTree_succ_of_nonterminal D d h,
    empiricalLoss_joinSubtrees_candidateThreshold D I _ _
      ((cartTree_depth D _ d).trans (cartTree_depth D _ d).symm),
    ← cartLoss_def, ← cartLoss_def]

/-- Unconditional additive root-split recursion
$W_{d+1}(\mathcal{I}) = W_d(\mathcal{I}_{[0, k']}^{a'}) + W_d(\mathcal{I}_{[k', n_{a'}]}^{a'})$ at
$(a', k') = \mathrm{cartBestSplit}(D, \mathcal{I})$. -/
theorem cartLoss_succ (I : Finset (Fin n)) (d : ℕ) :
    cartLoss D I (d + 1) =
      cartLoss D (leftChildSamples D I (cartBestSplit D I).1 (cartBestSplit D I).2) d +
        cartLoss D (rightChildSamples D I (cartBestSplit D I).1 (cartBestSplit D I).2) d := by
  by_cases h : I.card ≤ 1 ∨ leafOptimalLoss D I = 0
  · have hleaf : leafOptimalLoss D I = 0 := h.elim (leafOptimalLoss_eq_zero_of_card_le_one D) id
    have hsum : leafOptimalLoss D (leftChildSamples D I (cartBestSplit D I).1
          (cartBestSplit D I).2) +
        leafOptimalLoss D (rightChildSamples D I (cartBestSplit D I).1
          (cartBestSplit D I).2) ≤ 0 := by
      rw [← greedySplitScore_def, ← hleaf]; exact greedySplitScore_le_leafOptimalLoss D I _ _
    have hL : leafOptimalLoss D (leftChildSamples D I (cartBestSplit D I).1
        (cartBestSplit D I).2) = 0 := by omega
    have hR : leafOptimalLoss D (rightChildSamples D I (cartBestSplit D I).1
        (cartBestSplit D I).2) = 0 := by omega
    rw [cartLoss_of_terminal D (d + 1) h, cartLoss_of_terminal D d (Or.inr hL),
      cartLoss_of_terminal D d (Or.inr hR), add_zero]
  · exact cartLoss_succ_of_nonterminal D d h

/-- The optimal depth-$d$ loss never exceeds the depth-$d$ `CART` loss:
$V_d(\mathcal{I}) \le W_d(\mathcal{I})$. -/
theorem optimalLoss_le_cartLoss (I : Finset (Fin n)) (d : ℕ) :
    optimalLoss D d I ≤ cartLoss D I d :=
  optimalLoss_le_empiricalLoss D I (cartTree_depth D I d)

/-- Exact depth-$1$ optimality of misclassification-based `CART`:
$W_1(\mathcal{I}) = V_1(\mathcal{I})$ for every sample subset $I \subseteq \mathrm{Fin}\,n$. -/
theorem cartLoss_one_eq_optimalLoss (I : Finset (Fin n)) :
    cartLoss D I 1 = optimalLoss D 1 I := by
  rw [cartLoss_succ, cartLoss_zero, cartLoss_zero, ← greedySplitScore_def,
    greedySplitScore_cartBestSplit_eq_optimalLoss_one]

/-- One-step depth monotonicity of `CART` misclassification loss:
$W_{d+1}(\mathcal{I}) \le W_d(\mathcal{I})$ for all $d \in \mathbb{N}$ and
$I \subseteq \mathrm{Fin}\,n$. -/
theorem cartLoss_succ_le (I : Finset (Fin n)) (d : ℕ) :
    cartLoss D I (d + 1) ≤ cartLoss D I d := by
  induction d generalizing I with
  | zero =>
    rw [cartLoss_one_eq_optimalLoss, cartLoss_zero, ← optimalLoss_zero]
    exact optimalLoss_succ_le D 0 I
  | succ d ih =>
    rw [cartLoss_succ D I (d + 1), cartLoss_succ D I d]
    exact Nat.add_le_add (ih _) (ih _)

/-- Depth antitone monotonicity of `CART` misclassification loss: for $d_1 \le d_2$,
$W_{d_2}(\mathcal{I}) \le W_{d_1}(\mathcal{I})$. -/
theorem cartLoss_anti_depth (I : Finset (Fin n)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    cartLoss D I d₂ ≤ cartLoss D I d₁ := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact (cartLoss_succ_le D I _).trans ih
end CartTreeAndLoss

end Papers.arxiv_2609_38194
