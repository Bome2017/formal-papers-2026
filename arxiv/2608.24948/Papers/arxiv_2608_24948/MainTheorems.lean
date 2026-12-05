module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "The equality cases
   $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures", arXiv:2608.24948,
   https://arxiv.org/abs/2608.24948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24948.BlockProfile
public import Papers.arxiv_2608_24948.RunningMassAndNodes
public import Papers.arxiv_2608_24948.SumOfDigitsMeasures
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Equality Cases, Lower Bounds, and Density Zero for Deconvolved Sum-of-Digits Measures

This module formalizes the main results of Dawid Tarłowski's paper *The equality cases
$P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures* (`arXiv:2608.24948`)
under standard Lean axioms.

## Main declarations

- `flipTree`, `growthTree_wordCompl`, `treeLaw_flipTree`, `wordMeasure_wordCompl`: complement
  reflection symmetry $P_{\overline{w}}(\mathbb{N}) = P_w(-\mathbb{N})$.
- `admissibleSlotSet`, `failingSlotSet`, `failingCount`, `markedOneSet`,
  `card_markedOneSet_eq_card_admissibleSlotSet`, `marked_count_int`, `marked_count_real`:
  marked-ones bijection and level-set identity
  $\frac{n + x}{2}|B_n^x(w)| + F_1(n, x) = n |B_{n-1}^{x-1}(w)|$.
- `card_levelSet_le_two_mul_of_nonneg`, `card_levelSet_le_two_mul_of_nonpos`,
  `killedOcc_le_of_nonneg`, `killedOcc_le_of_nonpos`, `defect_nonneg`,
  `mul_defect_eq_failingCount`, `half_le_wordMeasure_real_Ici_zero`,
  `half_le_deconvMeasure_real_Ici_zero`, `half_le_deconvMeasure_real_Iic_zero`:
  level domination $\rho_n(x) \le \rho_{n-1}(x \mp 1)$, defect formula
  $m \Delta^-_m(w) = F_1(2m, 0)$, and median property $P_t(\mathbb{N}) \ge \tfrac12$,
  $P_t(-\mathbb{N}) \ge \tfrac12$.
- `wordMeasure_real_Ici_zero_eq_half_iff_insertDigit`, `deficientWords`, `deficientCount`,
  `wordMeasure_real_Ici_zero_eq_half_add_sum_failingCount`,
  `half_add_sum_ceil_deficientCount_le_wordMeasure`, `half_add_pow_le_wordMeasure_of_not_sublist`:
  insertion criterion, exact $F_1$ expansion, ceiling lower bound, and failing-slot lower bound.
- `not_isSaturated_lower_bound`, `wordMeasure_zero_cons_lower_bound`,
  `half_lt_wordMeasure_zero_cons`, `half_lt_wordMeasure_one_cons_Iic_zero`:
  Cheng's lower bound extended to all non-saturated words and tree asymmetry.
- `wordMeasure_real_Ici_zero_eq_half_iff_isSaturated`,
  `deconvMeasure_oddCode_real_Ici_zero_eq_half_iff`, `deconvMeasure_real_Ici_zero_eq_half_iff`,
  `isSaturated_iff_binaryBlockProfile`: exact characterization $P_t(\mathbb{N}) = \tfrac12$ via
  saturated block profiles and binary expansions.
- `digitDiffMeasure_oddCode_real_Ici_zero_eq_rev`,
  `range_digitDiffMeasure_real_Ici_zero_subset_odd_deconvMeasure`,
  `digitDiffMeasure_pos_of_second_digit_zero`, `half_lt_digitDiffMeasure_real_Ici_zero`,
  `half_lt_setAsymptoticDensity_binDigitSum_le`: Tarłowski's reduction identities and unconditional
  proof of Cusick's conjecture $\mu_t(\mathbb{N}) > \tfrac12$.
- `hasAsymptoticDensity_deconvMeasure_eq_half`: zero asymptotic density of
  $\{t \in \mathbb{N} : P_t(\mathbb{N}) = \tfrac12\}$.
- `oddCode_shortestSaturatedWord_two`, `deconvMeasure_951_real_Ici_zero`: concrete $k = 2$
  benchmark $t = \langle 11011011 \rangle = 951$ with $P_{951}(\mathbb{N}) = \tfrac12$.

## Source correspondence

- `main2.tex`:
  - Introduction (`\eqref{TT}`, `\eqref{ll}`, `\eqref{M1}`, `\eqref{M2}`, `\eqref{eq:median}`,
    `\eqref{eq:cheng55}`, Theorem `main`, Corollary `cor:count`):
    `half_lt_deconvMeasure_oddCode_zero_cons`, `digitDiffMeasure_oddCode_real_Ici_zero_eq_rev`,
    `range_digitDiffMeasure_real_Ici_zero_subset_odd_deconvMeasure`,
    `digitDiffMeasure_pos_of_second_digit_zero`, `half_lt_digitDiffMeasure_real_Ici_zero`,
    `half_le_deconvMeasure_real_Ici_zero`, `wordMeasure_zero_cons_lower_bound`,
    `wordMeasure_real_Ici_zero_eq_half_iff_isSaturated`, `deconvMeasure_real_Ici_zero_eq_half_iff`,
    `isSaturated_iff_binaryBlockProfile`, `hasAsymptoticDensity_deconvMeasure_eq_half`.
  - Section 5 (Proposition `prop:markedcount`, Theorem `thm:domination`, Corollary `cor:defects`,
    Corollary `cor:star`, Examples `ex:LR` and `ex:RLR`, Theorem `thm:cumulative`, Corollary
    `star`): `marked_count_int`, `marked_count_real`, `killedOcc_le_of_nonneg`,
    `killedOcc_le_of_nonpos`, `defect_nonneg`, `mul_defect_eq_failingCount`,
    `wordMeasure_real_Ici_zero_eq_half_iff_insertDigit`, `ex_LR_summary`, `ex_RLR_summary`,
    `wordMeasure_real_Ici_zero_eq_half_add_tsum_failingCount`,
    `half_add_tsum_ceil_deficientCount_le_wordMeasure`,
    `half_add_pow_le_wordMeasure_of_not_sublist`.
  - Section 6 (Corollary `cor:main-ii` and proof of Theorem `main`):
    `not_isSaturated_lower_bound`, `wordMeasure_real_Ici_zero_eq_half_iff_isSaturated`.

## Formalization Notes

- In `main2.tex` (`arXiv:2608.24948`), Example `ex:LR` writes for
  $w = 01$ and $v = 0$ that "$v1 = 01 \not\trianglelefteq 01$"; in fact $01 = \iota^1_1(0)
  \trianglelefteq 01$ (`ex_LR_insertDigit_one_sublist`), and the failing insertion slot for $v = 0$
  is $q = 0$, giving $1v = \iota^1_0(0) = 10 \not\trianglelefteq 01$
  (`ex_LR_insertDigit_zero_not_sublist`).
-/

@[expose] public section

open BinaryTree Filter MeasureTheory ProbabilityTheory
open scoped ENNReal List Topology

namespace Papers.arxiv_2608_24948

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega

/-! ### 1. Complement symmetry $P_{\overline{w}}(\mathbb{N}) = P_w(-\mathbb{N})$ -/

/-- Mirror image of a planar binary tree obtained by recursively swapping left and right
subtrees. -/
def flipTree : BinaryTree Unit → BinaryTree Unit
  | .nil => .nil
  | .node a l r => .node a (flipTree r) (flipTree l)

lemma flipTree_def (T : BinaryTree Unit) :
    flipTree T =
      match T with
      | .nil => .nil
      | .node a l r => .node a (flipTree r) (flipTree l) := by
  cases T <;> rfl

@[simp, grind =]
lemma flipTree_nil : flipTree .nil = .nil := rfl

@[simp, grind =]
lemma flipTree_node (l r : BinaryTree Unit) :
    flipTree (l △ r) = flipTree r △ flipTree l := rfl

@[simp]
lemma flipTree_flipTree (T : BinaryTree Unit) : flipTree (flipTree T) = T := by
  induction T using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr => rw [flipTree_node, flipTree_node, ihl, ihr]

lemma left_flipTree (T : BinaryTree Unit) : (flipTree T).left = flipTree T.right := by
  cases T <;> rfl

lemma right_flipTree (T : BinaryTree Unit) : (flipTree T).right = flipTree T.left := by
  cases T <;> rfl

/-- Complementing a digit word mirrors the corresponding recursively grown tree. -/
lemma growthTree_wordCompl (w : List (Fin 2)) :
    growthTree (wordCompl w) = flipTree (growthTree w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [wordCompl_append]
    rcases fin2_cases a with rfl | rfl
    · have hc : wordCompl [0] = [1] := by decide
      rw [hc, growthTree_append_one, growthTree_append_zero, flipTree_node, ih, left_flipTree]
    · have hc : wordCompl [1] = [0] := by decide
      rw [hc, growthTree_append_zero, growthTree_append_one, flipTree_node, ih, right_flipTree]

private lemma shiftMeasure_map_neg (d : ℤ) (μ : Measure ℤ) :
    (shiftMeasure d μ).map Neg.neg = shiftMeasure (-d) (μ.map Neg.neg) := by
  rw [shiftMeasure_def, shiftMeasure_def,
    Measure.map_map measurable_neg (measurable_add_const d),
    Measure.map_map (measurable_add_const (-d)) measurable_neg]
  congr 1
  ext x
  simp only [Function.comp_apply]
  omega

private lemma phiMeasure_map_neg (μ ν : Measure ℤ) :
    (phiMeasure μ ν).map Neg.neg = phiMeasure (ν.map Neg.neg) (μ.map Neg.neg) := by
  rw [phiMeasure_def, phiMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    shiftMeasure_map_neg, shiftMeasure_map_neg, neg_neg, add_comm]

/-- Mirroring a binary tree negates the law of the stopped simple random walk. -/
lemma treeLaw_flipTree (T : BinaryTree Unit) :
    treeLaw (flipTree T) = (treeLaw T).map Neg.neg := by
  induction T using BinaryTree.unitRecOn with
  | base =>
    rw [flipTree_nil, treeLaw_nil, Measure.map_dirac' measurable_neg, neg_zero]
  | ind l r ihl ihr =>
    rw [flipTree_node, treeLaw_node, treeLaw_node, ihl, ihr, phiMeasure_map_neg]

/-- Complement symmetry in measure form: $P_{\overline{w}}$ is the pushforward of $P_w$ under
negation $x \mapsto -x$. -/
lemma wordMeasure_wordCompl (w : List (Fin 2)) :
    wordMeasure (wordCompl w) = (wordMeasure w).map Neg.neg := by
  rw [← treeLaw_growthTree (wordCompl w), growthTree_wordCompl, treeLaw_flipTree,
    treeLaw_growthTree]

/-- Complement symmetry on half-lines: $P_{\overline{w}}(\mathbb{N}) = P_w(-\mathbb{N})$. -/
lemma wordMeasure_wordCompl_real_Ici_zero (w : List (Fin 2)) :
    (wordMeasure (wordCompl w)).real (Set.Ici 0) = (wordMeasure w).real (Set.Iic 0) := by
  rw [wordMeasure_wordCompl, Measure.real,
    Measure.map_apply measurable_neg MeasurableSet.of_discrete, Measure.real]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
  omega

/-- Dual complement symmetry on half-lines: $P_{\overline{w}}(-\mathbb{N}) = P_w(\mathbb{N})$. -/
lemma wordMeasure_wordCompl_real_Iic_zero (w : List (Fin 2)) :
    (wordMeasure (wordCompl w)).real (Set.Iic 0) = (wordMeasure w).real (Set.Ici 0) := by
  simpa [wordCompl_wordCompl] using (wordMeasure_wordCompl_real_Ici_zero (wordCompl w)).symm

/-! ### 2. Level-set marked counts, slot domination, and defects (Section 5) -/

/-- Set $I$ of admissible marked slots $(v, q)$ with $v \in B_{n-1}^{x-1}(w)$, $0 \le q < n$,
and $\iota^1_q(v) \trianglelefteq w$. -/
def admissibleSlotSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) : Finset (List (Fin 2) × ℕ) :=
  (levelSet w (n - 1) (x - 1) ×ˢ Finset.range n).filter fun p ↦ insertDigit 1 p.2 p.1 <+ w

/-- Set of failing marked slots $(v, q)$ with $v \in B_{n-1}^{x-1}(w)$, $0 \le q < n$, and
$\iota^1_q(v) \not\trianglelefteq w$. -/
def failingSlotSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) : Finset (List (Fin 2) × ℕ) :=
  (levelSet w (n - 1) (x - 1) ×ˢ Finset.range n).filter fun p ↦ ¬ insertDigit 1 p.2 p.1 <+ w

/-- Failing slot count $F_1(n, x)$ counting pairs $(v, q)$ with $v \in B_{n-1}^{x-1}(w)$,
$0 \le q \le n - 1$, and $\iota^1_q(v) \not\trianglelefteq w$. -/
def failingCount (w : List (Fin 2)) (n : ℕ) (x : ℤ) : ℕ :=
  (failingSlotSet w n x).card

/-- Set $M$ of marked ones $(u, i)$ with $u \in B_n^x(w)$, $1 \le i \le n$, and $u_i = 1$. -/
def markedOneSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) : Finset (List (Fin 2) × ℕ) :=
  (levelSet w n x ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1[p.2 - 1]? = some 1

lemma admissibleSlotSet_def (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    admissibleSlotSet w n x =
      (levelSet w (n - 1) (x - 1) ×ˢ Finset.range n).filter
        fun p ↦ insertDigit 1 p.2 p.1 <+ w :=
  rfl

@[simp, grind =]
lemma mem_admissibleSlotSet {w : List (Fin 2)} {n : ℕ} {x : ℤ} {p : List (Fin 2) × ℕ} :
    p ∈ admissibleSlotSet w n x ↔
      p.1 ∈ levelSet w (n - 1) (x - 1) ∧ p.2 ∈ Finset.range n ∧ insertDigit 1 p.2 p.1 <+ w := by
  simp [admissibleSlotSet_def, and_assoc]

lemma failingSlotSet_def (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    failingSlotSet w n x =
      (levelSet w (n - 1) (x - 1) ×ˢ Finset.range n).filter
        fun p ↦ ¬ insertDigit 1 p.2 p.1 <+ w :=
  rfl

@[simp, grind =]
lemma mem_failingSlotSet {w : List (Fin 2)} {n : ℕ} {x : ℤ} {p : List (Fin 2) × ℕ} :
    p ∈ failingSlotSet w n x ↔
      p.1 ∈ levelSet w (n - 1) (x - 1) ∧ p.2 ∈ Finset.range n ∧ ¬ insertDigit 1 p.2 p.1 <+ w := by
  simp [failingSlotSet_def, and_assoc]

lemma failingCount_def (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    failingCount w n x = (failingSlotSet w n x).card := rfl

lemma markedOneSet_def (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    markedOneSet w n x =
      (levelSet w n x ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1[p.2 - 1]? = some 1 :=
  rfl

@[simp, grind =]
lemma mem_markedOneSet {w : List (Fin 2)} {n : ℕ} {x : ℤ} {p : List (Fin 2) × ℕ} :
    p ∈ markedOneSet w n x ↔
      p.1 ∈ levelSet w n x ∧ p.2 ∈ Finset.Icc 1 n ∧ p.1[p.2 - 1]? = some 1 := by
  simp [markedOneSet_def, and_assoc]

private lemma card_filter_getElem?_eq_one (u : List (Fin 2)) :
    ((Finset.range u.length).filter fun j ↦ u[j]? = some 1).card = oneCount u := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ]
    rw [ih, oneCount_cons, add_comm]

private lemma card_filter_Icc_getElem?_eq_one (u : List (Fin 2)) :
    ((Finset.Icc 1 u.length).filter fun i ↦ u[i - 1]? = some 1).card = oneCount u := by
  rw [← card_filter_getElem?_eq_one u]
  refine Finset.card_bij' (fun i _ ↦ i - 1) (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, by simpa using hj.2⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    omega
  · intro j _
    omega

private lemma two_mul_card_markedOneSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    2 * ((markedOneSet w n x).card : ℤ) = ((n : ℤ) + x) * ((levelSet w n x).card : ℤ) := by
  have hpart : markedOneSet w n x = (levelSet w n x).biUnion
      fun u ↦ ((Finset.Icc 1 n).filter fun i ↦ u[i - 1]? = some 1).image (u, ·) := by
    ext ⟨u, i⟩
    simp only [mem_markedOneSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hi, hget⟩
      exact ⟨u, hu, i, ⟨hi, hget⟩, rfl, rfl⟩
    · rintro ⟨u', hu', i', ⟨hi', hget'⟩, rfl, rfl⟩
      exact ⟨hu', hi', hget'⟩
  have hdisj : (levelSet w n x : Set (List (Fin 2))).PairwiseDisjoint
      fun u ↦ ((Finset.Icc 1 n).filter fun i ↦ u[i - 1]? = some 1).image (u, ·) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨u, i⟩ h₁ h₂
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl, _⟩
    rcases h₂ with ⟨_, _, hu, _⟩
    exact hne hu.symm
  have hcard : (markedOneSet w n x).card = ∑ u ∈ levelSet w n x, oneCount u := by
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlen : u.length = n := (mem_levelSet.mp hu).2.1
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.2), ← hlen,
      card_filter_Icc_getElem?_eq_one]
  have hcast : 2 * ((markedOneSet w n x).card : ℤ) =
      ∑ u ∈ levelSet w n x, 2 * (oneCount u : ℤ) := by
    rw [hcard]
    push_cast
    rw [Finset.mul_sum]
  rw [hcast]
  have hconst : ∑ u ∈ levelSet w n x, 2 * (oneCount u : ℤ) =
      ∑ _ ∈ levelSet w n x, ((n : ℤ) + x) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact (mem_levelSet_iff_counts.mp hu).2.2
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_admissibleSlotSet_add_failingCount (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    (admissibleSlotSet w n x).card + failingCount w n x =
      n * (levelSet w (n - 1) (x - 1)).card := by
  rw [admissibleSlotSet_def, failingCount_def, failingSlotSet_def,
    Finset.card_filter_add_card_filter_not, Finset.card_product, Finset.card_range, mul_comm]

/-- Bijection between marked ones $M$ and admissible marked slots $I$ via one-digit deletion
and insertion. -/
lemma card_markedOneSet_eq_card_admissibleSlotSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    (markedOneSet w n x).card = (admissibleSlotSet w n x).card := by
  refine Finset.card_bij' (fun p _ ↦ (p.1.eraseIdx (p.2 - 1), p.2 - 1))
    (fun p _ ↦ (insertDigit 1 p.2 p.1, p.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨u, i⟩ hp
    simp only [mem_markedOneSet, Finset.mem_Icc] at hp
    rcases hp with ⟨hu, ⟨hi1, hin⟩, hget⟩
    obtain ⟨huw, hlen, hbal⟩ := mem_levelSet.mp hu
    have hq_lt : i - 1 < u.length := by omega
    have hget_elem : u[i - 1] = 1 := by
      have hg := List.getElem?_eq_getElem hq_lt
      rw [hget] at hg
      exact (Option.some.inj hg).symm
    have hins : insertDigit 1 (i - 1) (u.eraseIdx (i - 1)) = u :=
      insertDigit_eraseIdx_of_getElem hq_lt hget_elem
    have herase_len : (u.eraseIdx (i - 1)).length = n - 1 := by
      rw [List.length_eraseIdx_of_lt hq_lt, hlen]
    have hq_le : i - 1 ≤ (u.eraseIdx (i - 1)).length := by omega
    have hbal_erase : wordBalance (u.eraseIdx (i - 1)) = x - 1 := by
      have hw := wordBalance_insertDigit_one hq_le
      rw [hins, hbal] at hw
      omega
    exact mem_admissibleSlotSet.mpr ⟨mem_levelSet.mpr ⟨(List.eraseIdx_sublist ..).trans huw,
      herase_len, hbal_erase⟩, Finset.mem_range.mpr (by omega), by rwa [hins]⟩
  · rintro ⟨v, q⟩ hp
    simp only [mem_admissibleSlotSet, Finset.mem_range] at hp
    rcases hp with ⟨hv, hqn, hins_sub⟩
    obtain ⟨_, hvlen, hvbal⟩ := mem_levelSet.mp hv
    have hq_le : q ≤ v.length := by omega
    have hlen_ins : (insertDigit 1 q v).length = n := by
      rw [length_insertDigit hq_le, hvlen]
      omega
    have hbal_ins : wordBalance (insertDigit 1 q v) = x := by
      rw [wordBalance_insertDigit_one hq_le, hvbal]
      omega
    have hget_ins : (insertDigit 1 q v)[q + 1 - 1]? = some 1 := by
      have hql : q < (insertDigit 1 q v).length := by omega
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hql, getElem_insertDigit_self_lt hql]
    exact mem_markedOneSet.mpr ⟨mem_levelSet.mpr ⟨hins_sub, hlen_ins, hbal_ins⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hget_ins⟩
  · rintro ⟨u, i⟩ hp
    simp only [mem_markedOneSet, Finset.mem_Icc] at hp
    rcases hp with ⟨hu, ⟨hi1, hin⟩, hget⟩
    have hlen : u.length = n := (mem_levelSet.mp hu).2.1
    have hq_lt : i - 1 < u.length := by omega
    have hget_elem : u[i - 1] = 1 := by
      have hg := List.getElem?_eq_getElem hq_lt
      rw [hget] at hg
      exact (Option.some.inj hg).symm
    ext1
    · exact insertDigit_eraseIdx_of_getElem hq_lt hget_elem
    · omega
  · rintro ⟨v, q⟩ _
    simp

/-- Integer level-set marked-ones identity:
$(n + x)|B_n^x(w)| + 2 F_1(n, x) = 2n |B_{n-1}^{x-1}(w)|$. -/
lemma marked_count_int (w : List (Fin 2)) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    ((n : ℤ) + x) * ((levelSet w n x).card : ℤ) + 2 * (failingCount w n x : ℤ) =
      2 * (n : ℤ) * ((levelSet w (n - 1) (x - 1)).card : ℤ) := by
  rcases n with _ | m
  · omega
  · have hm := two_mul_card_markedOneSet w (m + 1) x
    have hbij :=
      congrArg (Nat.cast (R := ℤ)) (card_markedOneSet_eq_card_admissibleSlotSet w (m + 1) x)
    have hpart :=
      congrArg (Nat.cast (R := ℤ)) (card_admissibleSlotSet_add_failingCount w (m + 1) x)
    push_cast at hm hbij hpart ⊢
    linarith

/-- Real level-set marked-ones identity:
$\frac{n + x}{2}|B_n^x(w)| + F_1(n, x) = n |B_{n-1}^{x-1}(w)|$. -/
lemma marked_count_real (w : List (Fin 2)) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    (((n : ℝ) + x) / 2) * ((levelSet w n x).card : ℝ) + (failingCount w n x : ℝ) =
      (n : ℝ) * ((levelSet w (n - 1) (x - 1)).card : ℝ) := by
  have hint : (((n : ℤ) + x) * ((levelSet w n x).card : ℤ) + 2 * (failingCount w n x : ℤ) : ℝ) =
      (2 * (n : ℤ) * ((levelSet w (n - 1) (x - 1)).card : ℤ) : ℝ) := by
    exact_mod_cast marked_count_int w hn x
  push_cast at hint
  linarith

/-- Nonnegative-balance level-set domination $|B_n^x(w)| \le 2 |B_{n-1}^{x-1}(w)|$ for $n \ge 1$
and $x \ge 0$. -/
lemma card_levelSet_le_two_mul_of_nonneg (w : List (Fin 2)) {n : ℕ} (hn : 1 ≤ n) {x : ℤ}
    (hx : 0 ≤ x) : (levelSet w n x).card ≤ 2 * (levelSet w (n - 1) (x - 1)).card := by
  have hm := marked_count_int w hn x
  have hf : (0 : ℤ) ≤ 2 * (failingCount w n x : ℤ) := by positivity
  have h1 : (n : ℤ) * ((levelSet w n x).card : ℤ) ≤ ((n : ℤ) + x) * ((levelSet w n x).card : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
  have h2 : (n : ℤ) * ((levelSet w n x).card : ℤ) ≤
      (n : ℤ) * (2 * ((levelSet w (n - 1) (x - 1)).card : ℤ)) := by
    linarith
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn
  exact_mod_cast (mul_le_mul_iff_right₀ hn_pos).mp h2

/-- Nonpositive-balance level-set domination $|B_n^x(w)| \le 2 |B_{n-1}^{x+1}(w)|$ for $n \ge 1$
and $x \le 0$. -/
lemma card_levelSet_le_two_mul_of_nonpos (w : List (Fin 2)) {n : ℕ} (hn : 1 ≤ n) {x : ℤ}
    (hx : x ≤ 0) : (levelSet w n x).card ≤ 2 * (levelSet w (n - 1) (x + 1)).card := by
  have hdom := card_levelSet_le_two_mul_of_nonneg (wordCompl w) hn (x := -x) (by omega)
  rwa [card_levelSet_wordCompl, show -x - 1 = -(x + 1) by omega, card_levelSet_wordCompl] at hdom

/-- Occupation domination (nonnegative side): $\rho^w_n(x) \le \rho^w_{n-1}(x - 1)$ for
$n \ge 1$ and $x \ge 0$. -/
lemma killedOcc_le_of_nonneg (w : List (Fin 2)) {n : ℕ} (hn : 1 ≤ n) {x : ℤ} (hx : 0 ≤ x) :
    killedOcc w n x ≤ killedOcc w (n - 1) (x - 1) := by
  rw [killedOcc_eq_card_levelSet, killedOcc_eq_card_levelSet]
  have hle : ((levelSet w n x).card : ℝ) ≤ 2 * ((levelSet w (n - 1) (x - 1)).card : ℝ) := by
    exact_mod_cast card_levelSet_le_two_mul_of_nonneg w hn hx
  have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]
  have hle2 : (1 / 2 : ℝ) * ((levelSet w n x).card : ℝ) ≤
      ((levelSet w (n - 1) (x - 1)).card : ℝ) := by linarith
  calc (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) * ((levelSet w n x).card : ℝ)
      = (1 / 2 : ℝ) ^ (n - 1) * ((1 / 2 : ℝ) * ((levelSet w n x).card : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (n - 1) * ((levelSet w (n - 1) (x - 1)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hle2 (by positivity)

/-- Occupation domination (nonpositive side): $\rho^w_n(x) \le \rho^w_{n-1}(x + 1)$ for
$n \ge 1$ and $x \le 0$. -/
lemma killedOcc_le_of_nonpos (w : List (Fin 2)) {n : ℕ} (hn : 1 ≤ n) {x : ℤ} (hx : x ≤ 0) :
    killedOcc w n x ≤ killedOcc w (n - 1) (x + 1) := by
  rw [killedOcc_eq_card_levelSet, killedOcc_eq_card_levelSet]
  have hle : ((levelSet w n x).card : ℝ) ≤ 2 * ((levelSet w (n - 1) (x + 1)).card : ℝ) := by
    exact_mod_cast card_levelSet_le_two_mul_of_nonpos w hn hx
  have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]
  have hle2 : (1 / 2 : ℝ) * ((levelSet w n x).card : ℝ) ≤
      ((levelSet w (n - 1) (x + 1)).card : ℝ) := by linarith
  calc (1 / 2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) * ((levelSet w n x).card : ℝ)
      = (1 / 2 : ℝ) ^ (n - 1) * ((1 / 2 : ℝ) * ((levelSet w n x).card : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (n - 1) * ((levelSet w (n - 1) (x + 1)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hle2 (by positivity)

/-- Occupation bound at balance zero: $\rho^w_{2m}(0) \le \rho^w_{2m-1}(-1)$ for $m \ge 1$. -/
lemma killedOcc_two_mul_zero_le (w : List (Fin 2)) {m : ℕ} (hm : 1 ≤ m) :
    killedOcc w (2 * m) 0 ≤ killedOcc w (2 * m - 1) (-1) := by
  simpa using killedOcc_le_of_nonneg w (n := 2 * m) (by omega) le_rfl

/-- Defect nonnegativity: $\Delta^-_m(w) \ge 0$ for $m \ge 1$. -/
lemma defect_nonneg (w : List (Fin 2)) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ defect w m := by
  rw [defect_def]
  have hle := card_levelSet_le_two_mul_of_nonneg w (n := 2 * m) (by omega) le_rfl
  norm_num at hle
  omega

/-- Defect–failing-count identity: $m \cdot \Delta^-_m(w) = F_1(2m, 0)$ for $m \ge 1$. -/
lemma mul_defect_eq_failingCount (w : List (Fin 2)) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℤ) * defect w m = (failingCount w (2 * m) 0 : ℤ) := by
  have hm_eq := marked_count_int w (n := 2 * m) (by omega) 0
  rw [defect_def]
  push_cast at hm_eq
  norm_num at hm_eq
  linarith

/-- For $m \ge 1$, $\Delta^-_m(w) = 0$ if and only if $F_1(2m, 0) = 0$. -/
lemma defect_eq_zero_iff_failingCount_eq_zero (w : List (Fin 2)) {m : ℕ} (hm : 1 ≤ m) :
    defect w m = 0 ↔ failingCount w (2 * m) 0 = 0 := by
  have hmul := mul_defect_eq_failingCount w hm
  have hm0 : (m : ℤ) ≠ 0 := by omega
  constructor
  · intro hd
    rw [hd, mul_zero] at hmul
    omega
  · intro hf
    rw [hf, Nat.cast_zero, mul_eq_zero] at hmul
    exact hmul.resolve_left hm0

/-- Median property for word measures on $\mathbb{N}$: $P_w(\mathbb{N}) \ge \tfrac12$. -/
lemma half_le_wordMeasure_real_Ici_zero (w : List (Fin 2)) :
    (1 / 2 : ℝ) ≤ (wordMeasure w).real (Set.Ici 0) := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_defect]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun m hm ↦ ?_)
  rw [Finset.mem_Icc] at hm
  exact mul_nonneg (by positivity) (by exact_mod_cast defect_nonneg w hm.1)

/-- Median property for word measures on $-\mathbb{N}$: $P_w(-\mathbb{N}) \ge \tfrac12$. -/
lemma half_le_wordMeasure_real_Iic_zero (w : List (Fin 2)) :
    (1 / 2 : ℝ) ≤ (wordMeasure w).real (Set.Iic 0) := by
  rw [← wordMeasure_wordCompl_real_Ici_zero]
  exact half_le_wordMeasure_real_Ici_zero (wordCompl w)

private lemma exists_two_pow_mul_odd_of_pos {t : ℕ} (ht : 1 ≤ t) :
    ∃ a m : ℕ, Odd m ∧ 1 ≤ m ∧ t = 2 ^ a * m := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.even_or_odd' t with ⟨k, rfl | hk⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨a, m, hm_odd, hm1, hk_eq⟩ := ih k (by omega) hk1
      exact ⟨a + 1, m, hm_odd, hm1, by rw [pow_succ', mul_assoc, ← hk_eq]⟩
    · exact ⟨0, t, ⟨k, hk⟩, ht, by simp⟩

private lemma deconvMeasure_two_pow_mul_eq (a : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    deconvMeasure (2 ^ a * t) = deconvMeasure t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hpos : 1 ≤ 2 ^ a * t := Nat.mul_pos Nat.one_le_two_pow ht
    rw [pow_succ', mul_assoc, deconvMeasure_two_mul hpos, ih]

/-- Median property on $\mathbb{N}$ for all $t \ge 1$: $P_t(\mathbb{N}) \ge \tfrac12$. -/
lemma half_le_deconvMeasure_real_Ici_zero {t : ℕ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) ≤ (deconvMeasure t).real (Set.Ici 0) := by
  obtain ⟨a, m, hm_odd, hm1, rfl⟩ := exists_two_pow_mul_odd_of_pos ht
  rw [deconvMeasure_two_pow_mul_eq a hm1]
  rcases eq_or_ne m 1 with rfl | hm_ne
  · rw [deconvMeasure_one_real_Ici_zero]
    norm_num
  · have hm3 : 3 ≤ m := by
      rcases hm_odd with ⟨q, rfl⟩
      omega
    rw [deconvMeasure_odd_eq_wordMeasure ⟨hm_odd, hm3⟩]
    exact half_le_wordMeasure_real_Ici_zero _

/-- Median property on $-\mathbb{N}$ for all $t \ge 1$: $P_t(-\mathbb{N}) \ge \tfrac12$. -/
lemma half_le_deconvMeasure_real_Iic_zero {t : ℕ} (ht : 1 ≤ t) :
    (1 / 2 : ℝ) ≤ (deconvMeasure t).real (Set.Iic 0) := by
  obtain ⟨a, m, hm_odd, hm1, rfl⟩ := exists_two_pow_mul_odd_of_pos ht
  rw [deconvMeasure_two_pow_mul_eq a hm1]
  rcases eq_or_ne m 1 with rfl | hm_ne
  · rw [deconvMeasure_one, Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
    norm_num
  · have hm3 : 3 ≤ m := by
      rcases hm_odd with ⟨q, rfl⟩
      omega
    rw [deconvMeasure_odd_eq_wordMeasure ⟨hm_odd, hm3⟩]
    exact half_le_wordMeasure_real_Iic_zero _

/-- Characterization of $P_w(\mathbb{N}) = \tfrac12$ by vanishing of all failing counts
$F_1(2m, 0)$ for $m \ge 1$. -/
lemma wordMeasure_real_Ici_zero_eq_half_iff_forall_failingCount (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) = 1 / 2 ↔ ∀ m, 1 ≤ m → failingCount w (2 * m) 0 = 0 := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_defect, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact mul_nonneg (by positivity) (by exact_mod_cast defect_nonneg w hm.1)]
  constructor
  · intro h m hm
    rw [← defect_eq_zero_iff_failingCount_eq_zero w hm]
    by_cases hle : m ≤ w.length + 1
    · have hm_mem : m ∈ Finset.Icc 1 (w.length + 1) := Finset.mem_Icc.mpr ⟨hm, hle⟩
      have hterm := h m hm_mem
      have hpow : (1 / 2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
      have hd : (defect w m : ℝ) = 0 := (mul_eq_zero.mp hterm).resolve_left hpow
      exact_mod_cast hd
    · exact defect_eq_zero_of_lt (by omega)
  · intro h m hm
    rw [Finset.mem_Icc] at hm
    have hd : defect w m = 0 := (defect_eq_zero_iff_failingCount_eq_zero w hm.1).mpr (h m hm.1)
    simp [hd]

/-- Insertion criterion for equality: $P_w(\mathbb{N}) = \tfrac12$ if and only if for every subword
$v \trianglelefteq w$ with $\ell_0(v) = \ell_1(v) + 1$ and every slot $0 \le q \le |v|$,
inserting $1$ at slot $q$ produces a subword $\iota^1_q(v) \trianglelefteq w$. -/
lemma wordMeasure_real_Ici_zero_eq_half_iff_insertDigit (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) = 1 / 2 ↔
      ∀ v, v <+ w → zeroCount v = oneCount v + 1 →
        ∀ q ≤ v.length, insertDigit 1 q v <+ w := by
  rw [wordMeasure_real_Ici_zero_eq_half_iff_forall_failingCount]
  have hslot : (∀ m, 1 ≤ m → failingCount w (2 * m) 0 = 0) ↔
      ∀ m, 1 ≤ m → ∀ v ∈ levelSet w (2 * m - 1) (-1),
        ∀ q ≤ v.length, insertDigit 1 q v <+ w := by
    refine forall₂_congr fun m hm ↦ ?_
    rw [failingCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h v hv q hq
      have hvlen : v.length = 2 * m - 1 := (mem_levelSet.mp hv).2.1
      by_contra hnot
      exact h (v, q) (mem_failingSlotSet.mpr ⟨hv, Finset.mem_range.mpr (by omega), hnot⟩)
    · rintro h ⟨v, q⟩ hmem
      obtain ⟨hv, hq, hnot⟩ := mem_failingSlotSet.mp hmem
      have hvlen : v.length = 2 * m - 1 := (mem_levelSet.mp hv).2.1
      rw [Finset.mem_range] at hq
      exact hnot (h v hv q (by omega))
  rw [hslot]
  constructor
  · intro h v hv hz q hq
    obtain ⟨m, hm, hvm⟩ := exists_mem_levelSet_odd_neg_one_iff.mpr ⟨hv, hz⟩
    exact h m hm v hvm q hq
  · intro h m hm v hv q hq
    obtain ⟨hvw, hz⟩ := exists_mem_levelSet_odd_neg_one_iff.mp ⟨m, hm, hv⟩
    exact h v hvw hz q hq

/-! ### Benchmark Examples `ex:LR` and `ex:RLR` -/

/-- For $w = 01$ and $v = 0$, inserting `1` at slot `1` yields $01 \trianglelefteq 01$
(contrary to the typographical remark "$v1 = 01 \not\trianglelefteq 01$" in the source). -/
lemma ex_LR_insertDigit_one_sublist : insertDigit 1 1 [0] <+ [0, 1] := by
  decide

/-- The actual failing insertion for $w = 01$ and $v = 0$ occurs at slot $q = 0$:
$\iota^1_0(0) = 10 \not\trianglelefteq 01$. -/
lemma ex_LR_insertDigit_zero_not_sublist : ¬ (insertDigit 1 0 [0] <+ [0, 1]) := by
  decide

/-- Benchmark evaluation on $w = 01$: $\langle 01 \rangle = 11$ and
$P_{01}(\mathbb{N}) = \tfrac58$. -/
lemma ex_LR_summary : oddCode [0, 1] = 11 ∧ (wordMeasure [0, 1]).real (Set.Ici 0) = 5 / 8 :=
  ⟨oddCode_zeroOne, wordMeasure_zeroOne_real_Ici_zero⟩

/-- Benchmark evaluation on $w = 101$: $\langle 101 \rangle = 27$,
$\mathrm{Sub}(101) = \{\varepsilon, 0, 1, 01, 10, 11, 101\}$, and
$P_{27}(\mathbb{N}) = \tfrac12$. -/
lemma ex_RLR_summary :
    oddCode [1, 0, 1] = 27 ∧
      subwords [1, 0, 1] = {[], [0], [1], [0, 1], [1, 0], [1, 1], [1, 0, 1]} ∧
      (deconvMeasure 27).real (Set.Ici 0) = 1 / 2 := by
  refine ⟨oddCode_oneZeroOne, ?_, ?_⟩
  · ext u
    rw [mem_subwords]
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u⟩⟩⟩⟩
    · decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · constructor
      · intro h
        have hlen := h.length_le
        simp at hlen
        omega
      · intro h
        simp at h
  · rw [← oddCode_oneZeroOne, ← wordMeasure_def, wordMeasure_oneZeroOne_real_Ici_zero]

/-! ### Deficient words, Theorem `thm:cumulative`, and Corollary `star` -/

/-- Set of deficient subwords $D_m(w) = \{v \in B_{2m-1}^{-1}(w) : \exists q < 2m,\,
\iota^1_q(v) \not\trianglelefteq w\}$. -/
def deficientWords (w : List (Fin 2)) (m : ℕ) : Finset (List (Fin 2)) :=
  (levelSet w (2 * m - 1) (-1)).filter fun v ↦ ∃ q < 2 * m, ¬ insertDigit 1 q v <+ w

/-- Count of deficient words $d_m(w) = |D_m(w)|$. -/
def deficientCount (w : List (Fin 2)) (m : ℕ) : ℕ :=
  (deficientWords w m).card

lemma deficientWords_def (w : List (Fin 2)) (m : ℕ) :
    deficientWords w m =
      (levelSet w (2 * m - 1) (-1)).filter fun v ↦ ∃ q < 2 * m, ¬ insertDigit 1 q v <+ w :=
  rfl

@[simp, grind =]
lemma mem_deficientWords {w : List (Fin 2)} {m : ℕ} {v : List (Fin 2)} :
    v ∈ deficientWords w m ↔
      v ∈ levelSet w (2 * m - 1) (-1) ∧ ∃ q ∈ Finset.range (2 * m), ¬ insertDigit 1 q v <+ w := by
  simp [deficientWords_def, Finset.mem_range]

lemma deficientCount_def (w : List (Fin 2)) (m : ℕ) :
    deficientCount w m = (deficientWords w m).card := rfl

lemma deficientWords_eq_empty_of_lt {w : List (Fin 2)} {m : ℕ} (hm : w.length < 2 * m - 1) :
    deficientWords w m = ∅ := by
  rw [deficientWords_def, levelSet_eq_empty_of_length_lt hm, Finset.filter_empty]

lemma deficientCount_le_failingCount (w : List (Fin 2)) (m : ℕ) :
    deficientCount w m ≤ failingCount w (2 * m) 0 := by
  rw [deficientCount_def, failingCount_def]
  have hsub : deficientWords w m ⊆ (failingSlotSet w (2 * m) 0).image Prod.fst := by
    intro v hv
    obtain ⟨hvl, q, hq, hnot⟩ := mem_deficientWords.mp hv
    exact Finset.mem_image.mpr ⟨(v, q), mem_failingSlotSet.mpr ⟨hvl, hq, hnot⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Finite-sum $F_1$ expansion:
$P_w(\mathbb{N}) = \frac12 + \sum_{m=1}^{|w|+1} \frac{2^{-2m-1}}{m} F_1(2m, 0)$. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_sum_failingCount (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑ m ∈ Finset.Icc 1 (w.length + 1),
        ((1 / 2 : ℝ) ^ (2 * m + 1) / (m : ℝ)) * (failingCount w (2 * m) 0 : ℝ) := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_defect]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (m : ℝ) * (defect w m : ℝ) = (failingCount w (2 * m) 0 : ℝ) := by
    exact_mod_cast mul_defect_eq_failingCount w hm.1
  calc (1 / 2 : ℝ) ^ (2 * m + 1) * (defect w m : ℝ)
      = ((1 / 2 : ℝ) ^ (2 * m + 1) / (m : ℝ)) * ((m : ℝ) * (defect w m : ℝ)) := by
        field_simp [hm_pos]
    _ = ((1 / 2 : ℝ) ^ (2 * m + 1) / (m : ℝ)) * (failingCount w (2 * m) 0 : ℝ) := by rw [hmul]

/-- Infinite-series $F_1$ expansion:
$P_w(\mathbb{N}) = \frac12 + \sum_{m \ge 1} \frac{2^{-2m-1}}{m} F_1(2m, 0)$. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_tsum_failingCount (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑' m : ℕ, if 1 ≤ m then
        ((1 / 2 : ℝ) ^ (2 * m + 1) / (m : ℝ)) * (failingCount w (2 * m) 0 : ℝ) else 0 := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_failingCount]
  congr 1
  symm
  rw [tsum_eq_sum (s := Finset.Icc 1 (w.length + 1))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp [hm.1]
  · intro m hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm0 | hmhi
    · have : ¬ 1 ≤ m := by omega
      simp [this]
    · split_ifs with hm1
      · have hfail : failingCount w (2 * m) 0 = 0 := by
          rw [failingCount_def, Finset.card_eq_zero, failingSlotSet_def,
            levelSet_eq_empty_of_length_lt (by omega), Finset.empty_product, Finset.filter_empty]
        simp [hfail]
      · rfl

/-- Ceiling lower bound $\lceil d_m(w) / m \rceil \le \Delta^-_m(w)$ for $m \ge 1$. -/
lemma ceil_deficientCount_div_le_defect (w : List (Fin 2)) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℤ) ≤ defect w m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdn := defect_nonneg w hm
  have hmul : (m : ℝ) * (defect w m : ℝ) = (failingCount w (2 * m) 0 : ℝ) := by
    exact_mod_cast mul_defect_eq_failingCount w hm
  have hle_real : (deficientCount w m : ℝ) / (m : ℝ) ≤ ((defect w m).toNat : ℝ) := by
    have h1 : (deficientCount w m : ℝ) ≤ (failingCount w (2 * m) 0 : ℝ) := by
      exact_mod_cast deficientCount_le_failingCount w m
    have hnat : ((defect w m).toNat : ℝ) = (defect w m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdn
    rw [hnat, div_le_iff₀ hm_pos, mul_comm, hmul]
    exact h1
  have hceil : Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) ≤ (defect w m).toNat :=
    Nat.ceil_le.mpr hle_real
  have hcast : (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℤ) ≤ ((defect w m).toNat : ℤ) := by
    exact_mod_cast hceil
  rwa [Int.toNat_of_nonneg hdn] at hcast

/-- Finite-sum ceiling bound:
$\frac12 + \sum_{m=1}^{|w|+1} 2^{-2m-1} \lceil d_m(w)/m \rceil \le P_w(\mathbb{N})$. -/
lemma half_add_sum_ceil_deficientCount_le_wordMeasure (w : List (Fin 2)) :
    (1 / 2 : ℝ) + ∑ m ∈ Finset.Icc 1 (w.length + 1),
        (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ) ≤
      (wordMeasure w).real (Set.Ici 0) := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_defect]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [Finset.mem_Icc] at hm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast ceil_deficientCount_div_le_defect w hm.1

/-- Infinite-series ceiling bound:
$\frac12 + \sum_{m \ge 1} 2^{-2m-1} \lceil d_m(w)/m \rceil \le P_w(\mathbb{N})$. -/
lemma half_add_tsum_ceil_deficientCount_le_wordMeasure (w : List (Fin 2)) :
    (1 / 2 : ℝ) + ∑' m : ℕ,
        (if 1 ≤ m then
          (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ)
        else 0) ≤
      (wordMeasure w).real (Set.Ici 0) := by
  have htsum :
      (∑' m : ℕ, if 1 ≤ m then
          (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ)
        else 0) =
        ∑ m ∈ Finset.Icc 1 (w.length + 1),
          (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (w.length + 1))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      simp [hm.1]
    · intro m hm
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with hm0 | hmhi
      · have : ¬ 1 ≤ m := by omega
        simp [this]
      · split_ifs
        · rw [deficientCount_def, deficientWords_eq_empty_of_lt (by omega)]
          simp
        · rfl
  rw [htsum]
  exact half_add_sum_ceil_deficientCount_le_wordMeasure w

/-- A single failing $1$-insertion into $v \trianglelefteq w$ with
$\ell_0(v) = m = \ell_1(v) + 1$ forces $P_w(\mathbb{N}) \ge \frac12 + 2^{-2m-1}$. -/
lemma half_add_pow_le_wordMeasure_of_not_sublist {w v : List (Fin 2)} {m : ℕ}
    (hv : v <+ w) (hz : zeroCount v = m) (ho : m = oneCount v + 1)
    {q : ℕ} (hq : q ≤ v.length) (hnot : ¬ insertDigit 1 q v <+ w) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (2 * m + 1) ≤ (wordMeasure w).real (Set.Ici 0) := by
  have hm1 : 1 ≤ m := by omega
  have hvlen : v.length = 2 * m - 1 := by
    have := zeroCount_add_oneCount v
    omega
  have hmem : v ∈ deficientWords w m := by
    refine mem_deficientWords.mpr ⟨(mem_levelSet_odd_neg_one hm1).mpr ⟨hv, hz, by omega⟩,
      q, Finset.mem_range.mpr (by omega), hnot⟩
  have hd_pos : 1 ≤ deficientCount w m := by
    rw [deficientCount_def, Finset.one_le_card]
    exact ⟨v, hmem⟩
  have hceil_ge : (1 : ℝ) ≤ (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ) := by
    have hpos : (0 : ℝ) < (deficientCount w m : ℝ) / (m : ℝ) := by positivity
    exact_mod_cast Nat.one_le_ceil_iff.mpr hpos
  have hm_mem : m ∈ Finset.Icc 1 (w.length + 1) := by
    have hle := hv.length_le
    exact Finset.mem_Icc.mpr ⟨hm1, by omega⟩
  have hterm : (1 / 2 : ℝ) ^ (2 * m + 1) ≤
      (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ) := by
    calc (1 / 2 : ℝ) ^ (2 * m + 1)
        = (1 / 2 : ℝ) ^ (2 * m + 1) * 1 := (mul_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ) :=
        mul_le_mul_of_nonneg_left hceil_ge (by positivity)
  have hsum : (1 / 2 : ℝ) ^ (2 * m + 1) * (Nat.ceil ((deficientCount w m : ℝ) / (m : ℝ)) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (w.length + 1),
        (1 / 2 : ℝ) ^ (2 * k + 1) * (Nat.ceil ((deficientCount w k : ℝ) / (k : ℝ)) : ℝ) :=
    Finset.single_le_sum (f := fun k ↦
      (1 / 2 : ℝ) ^ (2 * k + 1) * (Nat.ceil ((deficientCount w k : ℝ) / (k : ℝ)) : ℝ))
      (fun _ _ ↦ by positivity) hm_mem
  linarith [half_add_sum_ceil_deficientCount_le_wordMeasure w]

/-! ### 3. Main Characterization, Lower Bounds, Cusick's Conjecture, and Density Zero -/

/-- Every non-saturated word satisfies Cheng's quantitative lower bound
$P_w(\mathbb{N}) \ge \frac12 + 2^{-2\min(\ell_0(w), \ell_1(w) + 1) - 1}$. -/
lemma not_isSaturated_lower_bound {w : List (Fin 2)} (hw : ¬ IsSaturated w) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (2 * min (zeroCount w) (oneCount w + 1) + 1) ≤
      (wordMeasure w).real (Set.Ici 0) := by
  obtain ⟨hm, v, hvw, hzv, hov, q, hq, hnot⟩ := exists_deficient_subword_of_not_isSaturated hw
  have hvlen : v.length = 2 * min (zeroCount w) (oneCount w + 1) - 1 := by
    have := zeroCount_add_oneCount v
    omega
  exact half_add_pow_le_wordMeasure_of_not_sublist hvw hzv (by omega) (by omega) hnot

/-- Cheng's lower bound on $\mathbb{N}$ for words beginning with `0`. -/
lemma wordMeasure_zero_cons_lower_bound (u : List (Fin 2)) :
    (1 / 2 : ℝ) +
        (1 / 2 : ℝ) ^ (2 * min (zeroCount (0 :: u)) (oneCount (0 :: u) + 1) + 1) ≤
      (wordMeasure (0 :: u)).real (Set.Ici 0) := by
  have hns : ¬ IsSaturated (0 :: u) := fun hsat ↦
    head?_ne_zero_of_isSaturated hsat (by simp) rfl
  exact not_isSaturated_lower_bound hns

/-- Dual lower bound on $-\mathbb{N}$ for words beginning with `1`. -/
lemma wordMeasure_one_cons_Iic_zero_lower_bound (u : List (Fin 2)) :
    (1 / 2 : ℝ) +
        (1 / 2 : ℝ) ^ (2 * min (oneCount (1 :: u)) (zeroCount (1 :: u) + 1) + 1) ≤
      (wordMeasure (1 :: u)).real (Set.Iic 0) := by
  rw [← wordMeasure_wordCompl_real_Ici_zero, wordCompl_cons,
    show (1 - 1 : Fin 2) = 0 by decide]
  simpa [zeroCount_one_cons, oneCount_one_cons, zeroCount_zero_cons, oneCount_zero_cons] using
    wordMeasure_zero_cons_lower_bound (wordCompl u)

/-- Tree asymmetry on $\mathbb{N}$: $P_{0u}(\mathbb{N}) > \tfrac12$. -/
lemma half_lt_wordMeasure_zero_cons (u : List (Fin 2)) :
    (1 / 2 : ℝ) < (wordMeasure (0 :: u)).real (Set.Ici 0) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * min (zeroCount (0 :: u)) (oneCount (0 :: u) + 1) + 1) :=
    by positivity
  linarith [wordMeasure_zero_cons_lower_bound u]

/-- Tree asymmetry on $-\mathbb{N}$: $P_{1u}(-\mathbb{N}) > \tfrac12$. -/
lemma half_lt_wordMeasure_one_cons_Iic_zero (u : List (Fin 2)) :
    (1 / 2 : ℝ) < (wordMeasure (1 :: u)).real (Set.Iic 0) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * min (oneCount (1 :: u)) (zeroCount (1 :: u) + 1) + 1) :=
    by positivity
  linarith [wordMeasure_one_cons_Iic_zero_lower_bound u]

/-- Tree asymmetry in odd-code form on $\mathbb{N}$:
$P_{(10u1)_2}(\mathbb{N}) > \tfrac12$. -/
lemma half_lt_deconvMeasure_oddCode_zero_cons (u : List (Fin 2)) :
    (1 / 2 : ℝ) < (deconvMeasure (oddCode (0 :: u))).real (Set.Ici 0) := by
  rw [← wordMeasure_def]
  exact half_lt_wordMeasure_zero_cons u

/-- Tree asymmetry in odd-code form on $-\mathbb{N}$:
$P_{(11u1)_2}(-\mathbb{N}) > \tfrac12$. -/
lemma half_lt_deconvMeasure_oddCode_one_cons_Iic_zero (u : List (Fin 2)) :
    (1 / 2 : ℝ) < (deconvMeasure (oddCode (1 :: u))).real (Set.Iic 0) := by
  rw [← wordMeasure_def]
  exact half_lt_wordMeasure_one_cons_Iic_zero u

/-- Saturation characterization (word form): $P_w(\mathbb{N}) = \tfrac12$ if and only if $w$ is
saturated. -/
theorem wordMeasure_real_Ici_zero_eq_half_iff_isSaturated (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) = 1 / 2 ↔ IsSaturated w := by
  constructor
  · intro heq
    by_contra hns
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * min (zeroCount w) (oneCount w + 1) + 1) := by
      positivity
    linarith [not_isSaturated_lower_bound hns]
  · intro hsat
    rw [wordMeasure_real_Ici_zero_eq_half_iff_insertDigit]
    intro v hv hz q hq
    refine sublist_of_isSaturated hsat ?_ ?_
    · rw [zeroCount_insertDigit_one hq]
      exact zeroCount_le_of_sublist hv
    · rw [oneCount_insertDigit_one hq, ← hz]
      exact zeroCount_le_of_sublist hv

/-- Saturation characterization (odd-code form): $P_{(1w1)_2}(\mathbb{N}) = \tfrac12$ if and only
if $w$ is saturated. -/
theorem deconvMeasure_oddCode_real_Ici_zero_eq_half_iff (w : List (Fin 2)) :
    (deconvMeasure (oddCode w)).real (Set.Ici 0) = 1 / 2 ↔ IsSaturated w := by
  rw [← wordMeasure_def, wordMeasure_real_Ici_zero_eq_half_iff_isSaturated]

/-- Saturation characterization (general $t \ge 1$ form): $P_t(\mathbb{N}) = \tfrac12$ if and only
if $t = 2^a \langle w \rangle$ for some $a \in \mathbb{N}$ and saturated word $w$. -/
theorem deconvMeasure_real_Ici_zero_eq_half_iff {t : ℕ} (ht : 1 ≤ t) :
    (deconvMeasure t).real (Set.Ici 0) = 1 / 2 ↔
      ∃ a w, IsSaturated w ∧ t = 2 ^ a * oddCode w := by
  constructor
  · intro heq
    obtain ⟨a, m, hm_odd, hm1, rfl⟩ := exists_two_pow_mul_odd_of_pos ht
    rw [deconvMeasure_two_pow_mul_eq a hm1] at heq
    rcases eq_or_ne m 1 with rfl | hm_ne
    · rw [deconvMeasure_one_real_Ici_zero] at heq
      norm_num at heq
    · have hm3 : 3 ≤ m := by
        rcases hm_odd with ⟨q, rfl⟩
        omega
      let w : List (Fin 2) := oddCodeEquiv.symm ⟨m, hm_odd, hm3⟩
      have hw : oddCode w = m := oddCode_oddCodeEquiv_symm ⟨m, hm_odd, hm3⟩
      rw [← hw] at heq ⊢
      exact ⟨a, w, (deconvMeasure_oddCode_real_Ici_zero_eq_half_iff w).mp heq, rfl⟩
  · rintro ⟨a, w, hsat, rfl⟩
    rw [deconvMeasure_two_pow_mul_eq a (by have := three_le_oddCode w; omega)]
    exact (deconvMeasure_oddCode_real_Ici_zero_eq_half_iff w).mpr hsat

/-! ### Binary-expansion block-profile form of saturation -/

/-- MSB-first binary digits of $(1w1)_2$ equal `1 :: w ++ [1]`. -/
lemma digits_reverse_oddCode (w : List (Fin 2)) :
    (Nat.digits 2 (oddCode w)).reverse = (1 :: w ++ [1]).map Fin.val := by
  simp [digits_oddCode, List.cons_append]

private def incLastBlock : List ℕ → List ℕ
  | [] => []
  | [a] => [a + 1]
  | a :: b :: rest => a :: incLastBlock (b :: rest)

private lemma length_incLastBlock (c : List ℕ) : (incLastBlock c).length = c.length := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' => simpa [incLastBlock] using ih

private lemma getElem_incLastBlock {c : List ℕ} {i : ℕ} (hi : i < c.length) :
    (incLastBlock c)[i]'(by rw [length_incLastBlock]; exact hi) =
      if i + 1 = c.length then c[i] + 1 else c[i] := by
  induction c generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton] at hi
      obtain rfl : i = 0 := by omega
      simp [incLastBlock]
    | cons b rest' =>
      cases i with
      | zero => simp [incLastBlock]
      | succ i' =>
        have ih' := ih (i := i') (by simpa using hi)
        simpa [incLastBlock] using ih'

private lemma blockProfile_append_one (w : List (Fin 2)) :
    blockProfile (w ++ [1]) = incLastBlock (blockProfile w) := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    rcases fin2_cases a with rfl | rfl
    · rw [List.cons_append, blockProfile_zero_cons, blockProfile_zero_cons, ih]
      rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil tl) with ⟨b, rest, hb⟩
      rw [hb]
      rfl
    · rcases List.exists_cons_of_ne_nil (blockProfile_ne_nil tl) with ⟨b, rest, hb⟩
      have hih := ih
      rw [hb] at hih
      cases rest with
      | nil =>
        simp only [incLastBlock] at hih
        rw [List.cons_append, blockProfile_one_cons_of_eq hih, blockProfile_one_cons_of_eq hb]
        rfl
      | cons d rest' =>
        simp only [incLastBlock] at hih
        rw [List.cons_append, blockProfile_one_cons_of_eq hih, blockProfile_one_cons_of_eq hb]
        rfl

private lemma length_blockProfile_flanked (w : List (Fin 2)) :
    (blockProfile (1 :: w ++ [1])).length = (blockProfile w).length := by
  rw [List.cons_append, blockProfile_one_cons, List.length_cons, List.length_tail,
    blockProfile_append_one, length_incLastBlock]
  have hpos : 0 < (blockProfile w).length := List.length_pos_of_ne_nil (blockProfile_ne_nil w)
  omega

private lemma getElem_blockProfile_flanked (w : List (Fin 2)) {i : ℕ}
    (hi : i < (blockProfile (1 :: w ++ [1])).length) :
    (blockProfile (1 :: w ++ [1]))[i] =
      (blockProfile w)[i]'(by rwa [← length_blockProfile_flanked w]) +
        (if i = 0 then 1 else 0) +
        (if i + 1 = (blockProfile w).length then 1 else 0) := by
  have hlen_w : i < (blockProfile w).length := by rwa [← length_blockProfile_flanked w]
  have hne : blockProfile (w ++ [1]) ≠ [] := blockProfile_ne_nil _
  rcases List.exists_cons_of_ne_nil hne with ⟨b, rest, hb⟩
  have h1 : blockProfile (1 :: w ++ [1]) = (b + 1) :: rest := by
    rw [List.cons_append, blockProfile_one_cons_of_eq hb]
  have hg? : (b :: rest)[i]? =
      some (if i + 1 = (blockProfile w).length then (blockProfile w)[i] + 1
        else (blockProfile w)[i]) := by
    rw [← hb, blockProfile_append_one,
      List.getElem?_eq_getElem (by rw [length_incLastBlock]; exact hlen_w),
      getElem_incLastBlock hlen_w]
  have hget_fl? : ((b + 1) :: rest)[i]? = some (blockProfile (1 :: w ++ [1]))[i] := by
    rw [← h1, List.getElem?_eq_getElem hi]
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget_fl? hg?
    rw [← hget_fl?, hg?]
    split_ifs <;> omega
  | succ i' =>
    simp only [List.getElem?_cons_succ] at hget_fl? hg?
    rw [hg?] at hget_fl?
    have hval := Option.some.inj hget_fl?
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    rw [← hval]
    split_ifs <;> omega

/-- Binary-expansion characterization of saturation: `w` is saturated iff in the MSB-first binary
word `1 :: w ++ [1]` of $t = (1w1)_2$ with $k = \ell_0(1w1)$ zeros, all zeros are isolated, every
interior block of ones has length $\ge k$, and the two outer blocks of ones have length
$\ge k + 1$. -/
lemma isSaturated_iff_binaryBlockProfile (w : List (Fin 2)) :
    IsSaturated w ↔
      (∀ i (hi : i + 1 < (1 :: w ++ [1]).length),
        ¬ (((1 :: w ++ [1] : List (Fin 2))[i] = 0) ∧
          ((1 :: w ++ [1] : List (Fin 2))[i + 1] = 0))) ∧
      (∀ i (hi : i < (blockProfile (1 :: w ++ [1])).length),
        (if i = 0 ∨ i + 1 = (blockProfile (1 :: w ++ [1])).length
          then zeroCount (1 :: w ++ [1]) + 1
          else zeroCount (1 :: w ++ [1])) ≤ (blockProfile (1 :: w ++ [1]))[i]) := by
  have hzb : zeroCount (1 :: w ++ [1]) = zeroCount w := by
    simp [zeroCount_append]
  have hlen_eq : (blockProfile (1 :: w ++ [1])).length = (blockProfile w).length :=
    length_blockProfile_flanked w
  constructor
  · intro hsat
    refine ⟨?_, fun i hi ↦ ?_⟩
    · intro i hi hzero
      rcases i with _ | i'
      · simp at hzero
      · have hlen_b : (1 :: w ++ [1]).length = w.length + 2 := by simp
        have hiw : i' + 1 < w.length + 1 := by omega
        have hc1 : (1 :: w ++ [1] : List (Fin 2))[i' + 1] =
            (w ++ [1] : List (Fin 2))[i']'(by simp; omega) := rfl
        have hc2 : (1 :: w ++ [1] : List (Fin 2))[i' + 2] =
            (w ++ [1] : List (Fin 2))[i' + 1]'(by simp; omega) := rfl
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hiw) with hlt | heq
        · have h1 : (w ++ [1])[i']'(by simp; omega) = w[i']'(by omega) :=
            List.getElem_append_left (by omega)
          have h2 : (w ++ [1])[i' + 1]'(by simp; omega) = w[i' + 1] :=
            List.getElem_append_left hlt
          rw [hc1, h1, hc2, h2] at hzero
          exact not_zero_adj_of_isSaturated hsat hlt hzero
        · have h2 : (w ++ [1])[i' + 1]'(by simp; omega) = 1 := by
            rw [List.getElem_append_right (by omega)]
            simp [heq]
          rw [hc2, h2] at hzero
          exact absurd hzero.2 (by decide)
    · have hiw : i < (blockProfile w).length := hlen_eq ▸ hi
      have hge := (isSaturated_iff_forall_getElem w).mp hsat i hiw
      rw [getElem_blockProfile_flanked w hi]
      simp only [hlen_eq, hzb]
      split_ifs <;> omega
  · rintro ⟨_, hblk⟩
    rcases eq_or_ne (zeroCount w) 0 with hz0 | hz0
    · exact isSaturated_of_zeroCount_eq_zero hz0
    · rw [isSaturated_iff_forall_getElem]
      intro i hiw
      have hib : i < (blockProfile (1 :: w ++ [1])).length := hlen_eq.symm ▸ hiw
      have hbi := hblk i hib
      rw [getElem_blockProfile_flanked w hib] at hbi
      simp only [hlen_eq, hzb] at hbi
      have hlen_ge : 2 ≤ (blockProfile w).length := by
        rw [length_blockProfile]
        omega
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [true_or, ↓reduceIte] at hbi
        have hne_last : ¬ (0 + 1 = (blockProfile w).length) := by omega
        simp only [hne_last, ↓reduceIte] at hbi
        omega
      · by_cases hilast : i + 1 = (blockProfile w).length
        · simp only [hi0, hilast, or_true, ↓reduceIte] at hbi
          omega
        · simp only [hi0, hilast, or_self, ↓reduceIte, add_zero] at hbi
          exact hbi

/-! ### Reduction lemmas (`ll`, `M1`, `M2`), Cusick's conjecture, and density zero -/

/-- Second equality of Tarłowski's reduction lemma:
$\mu_{(1u1)_2}(\mathbb{N}) = P_{(10^k 1 \overleftarrow{u} 1)_2}(\mathbb{N})$ for
$k \ge \ell_1(u) + 2$. -/
lemma digitDiffMeasure_oddCode_real_Ici_zero_eq_rev (u : List (Fin 2)) {k : ℕ}
    (hk : oneCount u + 2 ≤ k) :
    (digitDiffMeasure (oddCode u)).real (Set.Ici 0) =
      (wordMeasure (List.replicate k 0 ++ [1] ++ u.reverse)).real (Set.Ici 0) := by
  rw [digitDiffMeasure_oddCode_real_Ici_zero_eq u hk,
    ← wordMeasure_reverse_real_Ici_zero (u ++ [1] ++ List.replicate k 0),
    List.reverse_append, List.reverse_append, List.reverse_replicate, List.reverse_singleton,
    List.append_assoc]

/-- Value inclusion $\{\mu_t(\mathbb{N}) : t \in \mathbb{N}\} \subseteq
\{P_t(\mathbb{N}) : t \in 2\mathbb{N} + 1\}$. -/
lemma range_digitDiffMeasure_real_Ici_zero_subset_odd_deconvMeasure :
    Set.range (fun t : ℕ ↦ (digitDiffMeasure t).real (Set.Ici 0)) ⊆
      (fun t : ℕ ↦ (deconvMeasure t).real (Set.Ici 0)) '' {t : ℕ | Odd t} := by
  rintro y ⟨t, rfl⟩
  obtain ⟨r, hr_odd, _, hr_eq⟩ := exists_odd_digitDiffMeasure_real_Ici_zero_eq t
  exact ⟨r, hr_odd, hr_eq.symm⟩

private lemma odd_three_le_second_digit_zero_iff (t : ℕ) :
    (Odd t ∧ 3 ≤ t ∧ (Nat.digits 2 t).reverse[1]? = some 0) ↔ ∃ u, t = oddCode (0 :: u) := by
  constructor
  · rintro ⟨ht_odd, ht3, hdig⟩
    set w := oddCodeEquiv.symm ⟨t, ht_odd, ht3⟩
    have hw : oddCode w = t := oddCode_oddCodeEquiv_symm ⟨t, ht_odd, ht3⟩
    rw [← hw, digits_reverse_oddCode] at hdig
    cases hw_cases : w with
    | nil =>
      rw [hw_cases] at hdig
      simp at hdig
    | cons a u =>
      rw [hw_cases] at hdig
      simp only [List.cons_append, List.map_cons, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hdig
      have ha : a = 0 := Fin.ext hdig
      exact ⟨u, by rw [← hw, hw_cases, ha]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨odd_oddCode _, three_le_oddCode _, ?_⟩
    rw [digits_reverse_oddCode]
    simp

/-- Conditional implication: if $P_t(\mathbb{N}) > \tfrac12$ for all odd $t \ge 3$ whose
second binary digit is `0`, then $\mu_t(\mathbb{N}) > \tfrac12$ for all $t \in \mathbb{N}$. -/
lemma digitDiffMeasure_pos_of_second_digit_zero
    (h : {t : ℕ | Odd t ∧ 3 ≤ t ∧ (Nat.digits 2 t).reverse[1]? = some 0} ⊆
      {t : ℕ | (1 / 2 : ℝ) < (deconvMeasure t).real (Set.Ici 0)}) :
    {t : ℕ | (1 / 2 : ℝ) < (digitDiffMeasure t).real (Set.Ici 0)} = Set.univ := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [digitDiffMeasure_zero_real_Ici_zero]
    norm_num
  · obtain ⟨a, m, hm_odd, hm1, rfl⟩ := exists_two_pow_mul_odd_of_pos (Nat.pos_of_ne_zero ht0)
    rw [digitDiffMeasure_two_pow_mul]
    rcases eq_or_ne m 1 with rfl | hm_ne
    · rw [digitDiffMeasure_one_real_Ici_zero]
      norm_num
    · have hm3 : 3 ≤ m := by
        rcases hm_odd with ⟨q, rfl⟩
        omega
      let u := oddCodeEquiv.symm ⟨m, hm_odd, hm3⟩
      have hu : oddCode u = m := oddCode_oddCodeEquiv_symm ⟨m, hm_odd, hm3⟩
      let k := oneCount u + 2
      have hrep : List.replicate k 0 ++ [1] ++ u.reverse =
          0 :: (List.replicate (k - 1) 0 ++ [1] ++ u.reverse) := by
        have hk1 : 1 ≤ k := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hk1, add_comm (k - 1) 1, List.replicate_add]
        simp
      have hmem : oddCode (0 :: (List.replicate (k - 1) 0 ++ [1] ++ u.reverse)) ∈
          {t : ℕ | Odd t ∧ 3 ≤ t ∧ (Nat.digits 2 t).reverse[1]? = some 0} :=
        (odd_three_le_second_digit_zero_iff _).mpr ⟨_, rfl⟩
      have hgt := h hmem
      rw [Set.mem_ofPred_eq, ← wordMeasure_def] at hgt
      rwa [← hu, digitDiffMeasure_oddCode_real_Ici_zero_eq_rev u (k := k) le_rfl, hrep]

/-- Unconditional Cusick's conjecture: $\mu_t(\mathbb{N}) > \tfrac12$ for every $t \in \mathbb{N}$.
-/
theorem half_lt_digitDiffMeasure_real_Ici_zero :
    ∀ t : ℕ, (1 / 2 : ℝ) < (digitDiffMeasure t).real (Set.Ici 0) := by
  have hall : {t : ℕ | (1 / 2 : ℝ) < (digitDiffMeasure t).real (Set.Ici 0)} = Set.univ := by
    refine digitDiffMeasure_pos_of_second_digit_zero fun t ht ↦ ?_
    obtain ⟨u, rfl⟩ := (odd_three_le_second_digit_zero_iff t).mp ht
    exact half_lt_deconvMeasure_oddCode_zero_cons u
  intro t
  have ht : t ∈ {t : ℕ | (1 / 2 : ℝ) < (digitDiffMeasure t).real (Set.Ici 0)} := by
    rw [hall]
    trivial
  exact ht

/-- Unconditional Cusick's conjecture in asymptotic-density form:
$\delta(\{n \in \mathbb{N} : s(n) \le s(n + t)\}) > \tfrac12$ for all $t \in \mathbb{N}$. -/
theorem half_lt_setAsymptoticDensity_binDigitSum_le (t : ℕ) :
    (1 / 2 : ℝ) < ProbabilityTheory.setAsymptoticDensity
      {n : ℕ | binDigitSum n ≤ binDigitSum (n + t)} := by
  rw [← digitDiffMeasure_real_Ici_zero_eq_setAsymptoticDensity]
  exact half_lt_digitDiffMeasure_real_Ici_zero t

private lemma sum_two_pow_range_lt (m : ℕ) :
    ∑ ℓ ∈ Finset.range (m + 1), 2 ^ ℓ < 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sum_half_pow_add_one_le (A : ℕ) :
    ∑ a ∈ Finset.range A, (1 / 2 : ℝ) ^ (a + 1) ≤ 1 := by
  induction A with
  | zero => simp
  | succ A _ =>
    have hgeom : ∀ n : ℕ,
        ∑ a ∈ Finset.range n, (1 / 2 : ℝ) ^ (a + 1) = 1 - (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, pow_succ]
        ring
    rw [hgeom]
    have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (A + 1) := by positivity
    linarith

private lemma natInitialCount_deconvMeasure_eq_half_le (N A K : ℕ) (hK : 16 ≤ K) :
    (ProbabilityTheory.natInitialCount
        {t : ℕ | (deconvMeasure t).real (Set.Ici 0) = 1 / 2} N : ℝ) ≤
      (N : ℝ) / (2 ^ A : ℝ) + (2 ^ (A + K + 1) : ℝ) + (8 : ℝ) * (N : ℝ) / (K : ℝ) := by
  classical
  set S : Set ℕ := {t : ℕ | (deconvMeasure t).real (Set.Ici 0) = 1 / 2}
  set F₁ : Finset ℕ := (Finset.Icc 1 (N / 2 ^ A)).image (2 ^ A * ·)
  set F₂ : Finset ℕ := Finset.range (2 ^ (A + K + 1))
  set F₃ : Finset ℕ := (Finset.range A).biUnion fun a ↦
    ((Finset.Ico K N).filter fun ℓ ↦ 2 ^ (a + ℓ + 1) < N).biUnion fun ℓ ↦
      (saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w
  have hsub : (Finset.range N).filter (· ∈ S) ⊆ F₁ ∪ F₂ ∪ F₃ := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨htN, htS⟩ := ht
    have ht_ne : t ≠ 0 := by
      rintro rfl
      have h0 : (deconvMeasure 0).real (Set.Ici 0) = 1 := by
        rw [deconvMeasure_zero, Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp
      rw [Set.mem_ofPred_eq, h0] at htS
      norm_num at htS
    obtain ⟨a, w, hsat, rfl⟩ :=
      (deconvMeasure_real_Ici_zero_eq_half_iff (Nat.pos_of_ne_zero ht_ne)).mp htS
    rcases le_or_gt A a with haA | haA
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨2 ^ (a - A) * oddCode w, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.mul_pos Nat.one_le_two_pow (by have := three_le_oddCode w; omega)
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos A)]
        have hpow : 2 ^ (a - A) * oddCode w * 2 ^ A = 2 ^ a * oddCode w := by
          calc 2 ^ (a - A) * oddCode w * 2 ^ A
              = (2 ^ (a - A) * 2 ^ A) * oddCode w := by ring
            _ = 2 ^ (a - A + A) * oddCode w := by rw [← pow_add]
            _ = 2 ^ a * oddCode w := by rw [Nat.sub_add_cancel haA]
        omega
      · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' haA]
    · by_cases hlen : w.length < K
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [Finset.mem_range]
        have hlt1 : oddCode w < 2 ^ (w.length + 2) := oddCode_lt_two_pow w
        have hpow1 : 2 ^ a ≤ 2 ^ (A - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : 2 ^ (w.length + 2) ≤ 2 ^ (K + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 ^ a * oddCode w < 2 ^ (A - 1) * 2 ^ (K + 1) :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt1 (Nat.two_pow_pos a))
            (Nat.mul_le_mul hpow1 hpow2)
        have hexp : 2 ^ (A - 1) * 2 ^ (K + 1) ≤ 2 ^ (A + K + 1) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact hmul.trans_le hexp
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_range.mpr haA, Finset.mem_biUnion.mpr ⟨w.length, ?_, ?_⟩⟩
        · have hpow_le : 2 ^ (a + w.length + 1) < N := by
            have hle1 : 2 ^ (w.length + 1) ≤ oddCode w := two_pow_le_oddCode w
            have hle2 : 2 ^ a * 2 ^ (w.length + 1) ≤ 2 ^ a * oddCode w :=
              Nat.mul_le_mul_left _ hle1
            rw [← pow_add, ← add_assoc] at hle2
            exact hle2.trans_lt htN
          have hlt_len : w.length < N :=
            (Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
              (Nat.pow_le_pow_right (by decide) (by omega))).trans hpow_le
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt_len⟩, hpow_le⟩
        · exact Finset.mem_image.mpr ⟨w, mem_saturatedWordsOfLength.mpr ⟨rfl, hsat⟩, rfl⟩
  have hF₁ : (F₁.card : ℝ) ≤ (N : ℝ) / (2 ^ A : ℝ) := by
    have hcard : F₁.card ≤ (Finset.Icc 1 (N / 2 ^ A)).card := Finset.card_image_le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    have hleN : ((N / 2 ^ A : ℕ) : ℝ) * (2 ^ A : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N (2 ^ A)
    have hcast : (F₁.card : ℝ) ≤ (N / 2 ^ A : ℕ) := by exact_mod_cast hcard
    exact hcast.trans ((le_div_iff₀ (by positivity)).mpr hleN)
  have hF₂ : (F₂.card : ℝ) ≤ (2 ^ (A + K + 1) : ℝ) := by
    rw [Finset.card_range]
    norm_cast
  have hF₃_fiber : ∀ a ∈ Finset.range A,
      ((((Finset.Ico K N).filter fun ℓ ↦ 2 ^ (a + ℓ + 1) < N).biUnion
          fun ℓ ↦ (saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card : ℝ) ≤
        (8 : ℝ) * (N : ℝ) / (K : ℝ) * (1 / 2 : ℝ) ^ (a + 1) := by
    intro a _
    set La := (Finset.Ico K N).filter fun ℓ ↦ 2 ^ (a + ℓ + 1) < N
    have hcard_bi : ((La.biUnion fun ℓ ↦
        (saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card : ℝ) ≤
        ∑ ℓ ∈ La, (saturatedCount ℓ : ℝ) := by
      have h1 : (La.biUnion fun ℓ ↦
          (saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card ≤
          ∑ ℓ ∈ La, ((saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card :=
        Finset.card_biUnion_le
      have h2 : ∑ ℓ ∈ La, ((saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card ≤
          ∑ ℓ ∈ La, saturatedCount ℓ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        rw [saturatedCount_def]
        exact Finset.card_image_le
      exact_mod_cast h1.trans h2
    refine hcard_bi.trans ?_
    rcases La.eq_empty_or_nonempty with hLa | hLa
    · rw [hLa, Finset.sum_empty]
      positivity
    · set m := La.max' hLa
      have hm_mem : m ∈ La := Finset.max'_mem La hLa
      have hm_lt : 2 ^ (a + m + 1) < N := (Finset.mem_filter.mp hm_mem).2
      have hLa_sub : La ⊆ Finset.range (m + 1) := fun ℓ hℓ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' La ℓ hℓ))
      have hnat_bound : K * ∑ ℓ ∈ La, saturatedCount ℓ ≤ 4 * ∑ ℓ ∈ La, 2 ^ ℓ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hKℓ : K ≤ ℓ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hℓ).1).1
        have h16ℓ : 16 ≤ ℓ := hK.trans hKℓ
        calc K * saturatedCount ℓ
            ≤ ℓ * saturatedCount ℓ := Nat.mul_le_mul_right _ hKℓ
          _ ≤ 4 * 2 ^ ℓ := saturatedCount_mul_le ℓ h16ℓ
      have hsum_pow : ∑ ℓ ∈ La, 2 ^ ℓ < 2 ^ (m + 1) :=
        (Finset.sum_le_sum_of_subset hLa_sub).trans_lt (sum_two_pow_range_lt m)
      have hmul_pow : 2 ^ (a + 1) * (K * ∑ ℓ ∈ La, saturatedCount ℓ) ≤ 8 * N := by
        calc 2 ^ (a + 1) * (K * ∑ ℓ ∈ La, saturatedCount ℓ)
            ≤ 2 ^ (a + 1) * (4 * ∑ ℓ ∈ La, 2 ^ ℓ) := Nat.mul_le_mul_left _ hnat_bound
          _ ≤ 2 ^ (a + 1) * (4 * 2 ^ (m + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_pow.le)
          _ = 8 * 2 ^ (a + m + 1) := by
            rw [show a + m + 1 = a + 1 + m by omega, pow_add, pow_succ]
            ring
          _ ≤ 8 * N := Nat.mul_le_mul_left _ hm_lt.le
      have hreal : (2 : ℝ) ^ (a + 1) * ((K : ℝ) * ∑ ℓ ∈ La, (saturatedCount ℓ : ℝ)) ≤
          8 * (N : ℝ) := by
        exact_mod_cast hmul_pow
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      rw [le_div_iff₀ (by positivity)] at *
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
      calc (∑ ℓ ∈ La, (saturatedCount ℓ : ℝ))
          = (2 ^ (a + 1) * (K : ℝ) * ∑ ℓ ∈ La, (saturatedCount ℓ : ℝ)) /
              ((2 : ℝ) ^ (a + 1) * (K : ℝ)) := by field_simp
        _ ≤ (8 * (N : ℝ)) / ((2 : ℝ) ^ (a + 1) * (K : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (8 : ℝ) * (N : ℝ) / (K : ℝ) * (1 / 2 : ℝ) ^ (a + 1) := by
          rw [one_div, inv_pow]
          ring
  have hF₃ : (F₃.card : ℝ) ≤ (8 : ℝ) * (N : ℝ) / (K : ℝ) := by
    have hcard_outer : (F₃.card : ℝ) ≤
        ∑ a ∈ Finset.range A, ((((Finset.Ico K N).filter fun ℓ ↦ 2 ^ (a + ℓ + 1) < N).biUnion
          fun ℓ ↦ (saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hcard_outer.trans ?_
    calc ∑ a ∈ Finset.range A,
          ((((Finset.Ico K N).filter fun ℓ ↦ 2 ^ (a + ℓ + 1) < N).biUnion
            fun ℓ ↦ (saturatedWordsOfLength ℓ).image fun w ↦ 2 ^ a * oddCode w).card : ℝ)
        ≤ ∑ a ∈ Finset.range A, (8 : ℝ) * (N : ℝ) / (K : ℝ) * (1 / 2 : ℝ) ^ (a + 1) :=
          Finset.sum_le_sum hF₃_fiber
      _ = (8 : ℝ) * (N : ℝ) / (K : ℝ) * ∑ a ∈ Finset.range A, (1 / 2 : ℝ) ^ (a + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (8 : ℝ) * (N : ℝ) / (K : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_add_one_le A) (by positivity)
      _ = (8 : ℝ) * (N : ℝ) / (K : ℝ) := mul_one _
  have hcard_tot : ProbabilityTheory.natInitialCount S N ≤ F₁.card + F₂.card + F₃.card := by
    rw [ProbabilityTheory.natInitialCount_eq_card_filter]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcast_tot : (ProbabilityTheory.natInitialCount S N : ℝ) ≤
      (F₁.card : ℝ) + (F₂.card : ℝ) + (F₃.card : ℝ) := by
    exact_mod_cast hcard_tot
  linarith

/-- Density-zero theorem: the set $\{t \in \mathbb{N} : P_t(\mathbb{N}) = \tfrac12\}$ has
asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_deconvMeasure_eq_half :
    ProbabilityTheory.HasAsymptoticDensity
      {t : ℕ | (deconvMeasure t).real (Set.Ici 0) = 1 / 2} 0 := by
  set S : Set ℕ := {t : ℕ | (deconvMeasure t).real (Set.Ici 0) = 1 / 2}
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA⟩ :=
    exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 3) (by norm_num : (1 / 2 : ℝ) < 1)
  let K : ℕ := max 16 (Nat.ceil (24 / ε) + 1)
  have hK16 : 16 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK_gt : 24 / ε < (K : ℝ) := by
    have h1 : 24 / ε ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (24 / ε) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 16 (Nat.ceil (24 / ε) + 1)
    linarith
  have h8K : (8 : ℝ) / (K : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hK_pos]
    have h24 : 24 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
    linarith
  set N₀ : ℕ := max 1 (Nat.ceil (3 * (2 ^ (A + K + 1) : ℝ) / ε) + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_gt : 3 * (2 ^ (A + K + 1) : ℝ) / ε < (N : ℝ) := by
    have h1 : 3 * (2 ^ (A + K + 1) : ℝ) / ε ≤
        (Nat.ceil (3 * (2 ^ (A + K + 1) : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2_nat : Nat.ceil (3 * (2 ^ (A + K + 1) : ℝ) / ε) + 1 ≤ N₀ := le_max_right _ _
    have h2 : (Nat.ceil (3 * (2 ^ (A + K + 1) : ℝ) / ε) : ℝ) + 1 ≤ (N₀ : ℝ) := by
      exact_mod_cast h2_nat
    have h3 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hmid : (2 ^ (A + K + 1) : ℝ) / (N : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hN_pos]
    have h3 : 3 * (2 ^ (A + K + 1) : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hbound := natInitialCount_deconvMeasure_eq_half_le N A K hK16
  have hdens : ProbabilityTheory.natInitialDensity S N ≤
      (1 / 2 : ℝ) ^ A + (2 ^ (A + K + 1) : ℝ) / (N : ℝ) + (8 : ℝ) / (K : ℝ) := by
    rw [ProbabilityTheory.natInitialDensity_def, div_le_iff₀ hN_pos]
    calc (ProbabilityTheory.natInitialCount S N : ℝ)
        ≤ (N : ℝ) / (2 ^ A : ℝ) + (2 ^ (A + K + 1) : ℝ) + (8 : ℝ) * (N : ℝ) / (K : ℝ) := hbound
      _ = ((1 / 2 : ℝ) ^ A + (2 ^ (A + K + 1) : ℝ) / (N : ℝ) + (8 : ℝ) / (K : ℝ)) * (N : ℝ) := by
        rw [one_div, inv_pow]
        field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ProbabilityTheory.natInitialDensity_nonneg S N)]
  linarith

/-! ### Concrete $k = 2$ saturation benchmark -/

/-- The shortest saturated word with $k = 2$ zeros, $11011011$, encodes $951 = (1110110111)_2$.
-/
lemma oddCode_shortestSaturatedWord_two : oddCode (shortestSaturatedWord 2) = 951 := by
  decide

/-- Concrete $k = 2$ saturation equality: $P_{951}(\mathbb{N}) = \tfrac12$. -/
lemma deconvMeasure_951_real_Ici_zero : (deconvMeasure 951).real (Set.Ici 0) = 1 / 2 := by
  rw [← oddCode_shortestSaturatedWord_two, deconvMeasure_oddCode_real_Ici_zero_eq_half_iff]
  exact isSaturated_shortestSaturatedWord 2

end Papers.arxiv_2608_24948
