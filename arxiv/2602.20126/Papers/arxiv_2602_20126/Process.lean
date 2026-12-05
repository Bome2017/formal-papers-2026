module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunxiao Zhao, Changxiao Cai, "Adaptation to
   Intrinsic Dependence in Diffusion Language Models", arXiv:2602.20126 (v1),
   https://arxiv.org/abs/2602.20126v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Forward Masking, Reverse Unmasking Process, and Single-Batch KL Identity

This module formalizes the stochastic process foundations of masked diffusion language models
(DLMs) from Zhao and Cai (*Adaptation to Intrinsic Dependence in Diffusion Language Models*,
`arXiv:2602.20126v1`):

1. **Vocabulary extension and masking projections**: the extended token alphabet
   $\mathrm{Option}\,X$ representing $\mathbb{X} \cup \{\mathsf{M}\}$, coordinate masking
   projections $\mathcal{P}_S$, in-place unmasking updates, cumulative unmasked and masked index
   sets, list partitions, and the $K$-step forward masking process $X^{(0)}, \dots, X^{(K)}$.
2. **True conditional marginals and factorized mask predictors**: factorized mask predictors
   $\widehat{p} = \prod_{i=1}^L \widehat{p}_i$ and the optimal mask predictor $p^\star$ built from
   the exact conditional marginals $p_i^\star(\cdot \mid z_S)$ under $p_{\mathrm{data}}$.
3. **Reverse unmasking Markov chain and closed-form factorization**: the $K$-step parallel
   unmasking chain $Y^{(0)}, \dots, Y^{(K)}$, its conditioned and marginal output distributions
   $p_{Y_{\mathrm{out}}^S}$ and $p_{Y_{\mathrm{out}}}$, invariance with respect to the fallback
   token outside the unmasked set, and the closed-form product factorization over partitions.
4. **Single-batch KL identity**: the finite product `PMF` chain rule for relative entropy and the
   exact identification of the single-batch parallel sampling KL divergence with conditional
   multi-information and conditional total correlation.

## Main declarations

- `maskProj`, `allMasked`, `unmaskUpdate`, `unmaskedSet`, `extractTokens`, `cumulUnmasked`,
  `cumulMasked`, `IsPartitionOf`, `forwardSeq`, `forwardSeq_zero`, `forwardSeq_succ`,
  `forwardSeq_full`.
- `MaskPredictor`, `condMarginalPMF`, `trueMaskPredictor`, `trueMaskPredictor_maskProj`,
  `trueMaskPredictor_ne_zero_of_support`.
- `reverseChain`, `condSampleDist`, `marginalSampleDist`, `condSampleDist_apply`,
  `condSampleDist_apply_eq_of_isPartitionOf`, `pData_mem_support_idealSampleDist`.
- `klDiv_pmf_prod_eq_add`, `klDiv_prodPMF_eq_multiInfo`, `single_batch_klDiv_eq_multiInfo`,
  `toReal_single_batch_klDiv_eq_multiInfo`, `single_batch_klDiv_eq_tc`,
  `toReal_single_batch_klDiv_eq_tc`.

## Source correspondence

In `arXiv:2602.20126`:
- `notation.tex` and `problem.tex` (`\label{eq:true-conditional}`,
  forward process, mask predictors, reverse process):
  `maskProj`, `allMasked`, `unmaskUpdate`, `unmaskedSet`, `extractTokens`, `cumulUnmasked`,
  `cumulMasked`, `IsPartitionOf`, `forwardSeq`, `MaskPredictor`, `condMarginalPMF`,
  `trueMaskPredictor`, `reverseChain`, `condSampleDist`, and `marginalSampleDist`.
- `analysis.tex` and `proof-aux.tex`: `reverseChain_maskProj`, `condSampleDist_apply`,
  `single_batch_klDiv_eq_multiInfo`, `toReal_single_batch_klDiv_eq_multiInfo`,
  `single_batch_klDiv_eq_tc`, and `toReal_single_batch_klDiv_eq_tc`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2602_20126

/-! ### 1. Vocabulary Extension, Masking Projections, Partitions, and Forward Process -/

section MaskingAndPartitions

variable {L : ℕ} {X : Type*}

/-- Masking projection $\mathcal{P}_S : \mathbb{X}^L \to (\mathbb{X} \cup \{\mathsf{M}\})^L$
retaining coordinates in $S$ as `some (x i)` and replacing coordinates outside $S$ with `none`. -/
def maskProj (S : Finset (Fin L)) (x : Fin L → X) : Fin L → Option X :=
  fun i ↦ if i ∈ S then some (x i) else none

/-- Unfolding formula for `maskProj`. -/
lemma maskProj_def (S : Finset (Fin L)) (x : Fin L → X) :
    maskProj S x = fun i ↦ if i ∈ S then some (x i) else none := rfl

/-- Pointwise evaluation of `maskProj S x`. -/
@[simp, grind =]
lemma maskProj_apply (S : Finset (Fin L)) (x : Fin L → X) (i : Fin L) :
    maskProj S x i = if i ∈ S then some (x i) else none := rfl

/-- Two sequences have identical masking projection on $S$ iff their restrictions to $S$ agree. -/
lemma maskProj_eq_maskProj_iff {S : Finset (Fin L)} {x x' : Fin L → X} :
    maskProj S x = maskProj S x' ↔ S.restrict x = S.restrict x' := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := congr_fun h i.1
    simp only [maskProj_apply, i.2, ↓reduceIte, Option.some.injEq] at hi
    exact hi
  · by_cases hi : i ∈ S
    · have hval : x i = x' i := congr_fun h ⟨i, hi⟩
      simp [maskProj_apply, hi, hval]
    · simp [maskProj_apply, hi]

/-- The fully masked sequence $(\mathsf{M}, \dots, \mathsf{M}) \in \overline{\mathbb{X}}^L$. -/
def allMasked (L : ℕ) (X : Type*) : Fin L → Option X := fun _ ↦ none

/-- Unfolding formula for `allMasked`. -/
lemma allMasked_def (L : ℕ) (X : Type*) : allMasked L X = fun _ ↦ none := rfl

/-- Pointwise evaluation of `allMasked`. -/
@[simp, grind =]
lemma allMasked_apply (L : ℕ) (X : Type*) (i : Fin L) : allMasked L X i = none := rfl

/-- Masking projection onto the empty set produces `allMasked L X`. -/
lemma maskProj_empty (x : Fin L → X) : maskProj (∅ : Finset (Fin L)) x = allMasked L X := by
  funext i; simp

/-- In-place unmasking update replacing positions $i \in S$ in `y` with `some (z ⟨i, h⟩)`. -/
def unmaskUpdate (y : Fin L → Option X) (S : Finset (Fin L)) (z : ↥S → X) :
    Fin L → Option X :=
  fun i ↦ if h : i ∈ S then some (z ⟨i, h⟩) else y i

/-- Unfolding formula for `unmaskUpdate`. -/
lemma unmaskUpdate_def (y : Fin L → Option X) (S : Finset (Fin L)) (z : ↥S → X) :
    unmaskUpdate y S z = fun i ↦ if h : i ∈ S then some (z ⟨i, h⟩) else y i := rfl

/-- Pointwise evaluation of `unmaskUpdate` at an index inside $S$. -/
@[simp, grind =]
lemma unmaskUpdate_apply_of_mem (y : Fin L → Option X) (S : Finset (Fin L)) (z : ↥S → X)
    {i : Fin L} (hi : i ∈ S) : unmaskUpdate y S z i = some (z ⟨i, hi⟩) :=
  dite_eq_left hi

/-- Pointwise evaluation of `unmaskUpdate` at an index outside $S$. -/
@[simp, grind =]
lemma unmaskUpdate_apply_of_notMem (y : Fin L → Option X) (S : Finset (Fin L)) (z : ↥S → X)
    {i : Fin L} (hi : i ∉ S) : unmaskUpdate y S z i = y i :=
  dite_eq_right hi

/-- Unmasking `maskProj U x` on $S$ using `S.restrict x` yields `maskProj (U ∪ S) x`. -/
lemma unmaskUpdate_maskProj (U S : Finset (Fin L)) (x : Fin L → X) :
    unmaskUpdate (maskProj U x) S (S.restrict x) = maskProj (U ∪ S) x := by
  funext i; by_cases hi : i ∈ S <;> simp [hi]

/-- The set of currently unmasked positions in a partially masked sequence `y`. -/
def unmaskedSet (y : Fin L → Option X) : Finset (Fin L) :=
  Finset.univ.filter (fun i ↦ (y i).isSome)

/-- Unfolding formula for `unmaskedSet`. -/
lemma unmaskedSet_def (y : Fin L → Option X) :
    unmaskedSet y = Finset.univ.filter (fun i ↦ (y i).isSome) := rfl

/-- Membership characterization for `unmaskedSet`. -/
@[simp, grind =]
lemma mem_unmaskedSet_iff (y : Fin L → Option X) (i : Fin L) :
    i ∈ unmaskedSet y ↔ (y i).isSome := by simp [unmaskedSet]

/-- The unmasked set of `maskProj S x` is $S$. -/
@[simp, grind =]
lemma unmaskedSet_maskProj (S : Finset (Fin L)) (x : Fin L → X) :
    unmaskedSet (maskProj S x) = S := by ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- The unmasked set of `allMasked L X` is empty. -/
@[simp, grind =]
lemma unmaskedSet_allMasked (L : ℕ) (X : Type*) : unmaskedSet (allMasked L X) = ∅ := by
  ext i; simp

/-- Updating `y` on $S$ takes the union of `unmaskedSet y` with $S$. -/
@[simp, grind =]
lemma unmaskedSet_unmaskUpdate (y : Fin L → Option X) (S : Finset (Fin L)) (z : ↥S → X) :
    unmaskedSet (unmaskUpdate y S z) = unmaskedSet y ∪ S := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Extract a full token sequence from `y` using fallback token `x₀` at masked positions. -/
def extractTokens (x₀ : X) (y : Fin L → Option X) : Fin L → X := fun i ↦ (y i).getD x₀

/-- Unfolding formula for `extractTokens`. -/
lemma extractTokens_def (x₀ : X) (y : Fin L → Option X) :
    extractTokens x₀ y = fun i ↦ (y i).getD x₀ := rfl

/-- Pointwise evaluation of `extractTokens`. -/
@[simp, grind =]
lemma extractTokens_apply (x₀ : X) (y : Fin L → Option X) (i : Fin L) :
    extractTokens x₀ y i = (y i).getD x₀ := rfl

/-- Extracting tokens from `maskProj Finset.univ x` recovers `x` regardless of fallback token. -/
@[simp, grind =]
lemma extractTokens_maskProj_univ (x₀ : X) (x : Fin L → X) :
    extractTokens x₀ (maskProj Finset.univ x) = x := by funext i; simp

/-- When all positions are unmasked, `extractTokens x₀ y` is independent of `x₀`. -/
lemma extractTokens_eq_of_unmaskedSet_eq_univ {x₀ x₁ : X} {y : Fin L → Option X}
    (hy : unmaskedSet y = Finset.univ) : extractTokens x₀ y = extractTokens x₁ y := by
  funext i
  have hi : (y i).isSome := (mem_unmaskedSet_iff y i).mp (hy ▸ Finset.mem_univ i)
  cases h : y i with
  | none => simp [h] at hi
  | some a => simp [extractTokens_apply, h]

/-- Projecting `extractTokens x₀ y` onto `unmaskedSet y` recovers `y` identically. -/
lemma maskProj_unmaskedSet_extractTokens (x₀ : X) (y : Fin L → Option X) :
    maskProj (unmaskedSet y) (extractTokens x₀ y) = y := by
  funext i; cases h : y i <;> simp [h]

/-- Cumulative set $U^{(k)} = \bigcup_{j=1}^k S^{(j)}$ of positions unmasked during the first $k$
steps of schedule $S$. -/
def cumulUnmasked (S : List (Finset (Fin L))) (k : ℕ) : Finset (Fin L) :=
  (S.take k).foldr (· ∪ ·) ∅

/-- Unfolding formula for `cumulUnmasked`. -/
lemma cumulUnmasked_def (S : List (Finset (Fin L))) (k : ℕ) :
    cumulUnmasked S k = (S.take k).foldr (· ∪ ·) ∅ := rfl

/-- At step $0$, no positions have been unmasked yet. -/
@[simp, grind =]
lemma cumulUnmasked_zero (S : List (Finset (Fin L))) : cumulUnmasked S 0 = ∅ := rfl

/-- Stepwise recurrence for `cumulUnmasked` on a cons list. -/
@[simp, grind =]
lemma cumulUnmasked_cons_succ (S₁ : Finset (Fin L)) (rest : List (Finset (Fin L))) (k : ℕ) :
    cumulUnmasked (S₁ :: rest) (k + 1) = S₁ ∪ cumulUnmasked rest k := rfl

/-- Stepwise recurrence for `cumulUnmasked` at index $k < |S|$. -/
lemma cumulUnmasked_succ_of_lt {S : List (Finset (Fin L))} {k : ℕ} (hk : k < S.length) :
    cumulUnmasked S (k + 1) = cumulUnmasked S k ∪ S.getD k ∅ := by
  induction S generalizing k with
  | nil => simp at hk
  | cons S₁ rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simp [cumulUnmasked_cons_succ, ih hk, Finset.union_assoc]

/-- Cumulative set $M^{(k)} = \bigcup_{j=k+1}^K S^{(j)}$ of positions remaining masked at step
$k$ (0-indexed) of schedule $S$. -/
def cumulMasked (S : List (Finset (Fin L))) (k : ℕ) : Finset (Fin L) :=
  (S.drop k).foldr (· ∪ ·) ∅

/-- Unfolding formula for `cumulMasked`. -/
lemma cumulMasked_def (S : List (Finset (Fin L))) (k : ℕ) :
    cumulMasked S k = (S.drop k).foldr (· ∪ ·) ∅ := rfl

/-- At step $0$, `cumulMasked S 0` is the union of all batches in $S$. -/
@[simp, grind =]
lemma cumulMasked_zero (S : List (Finset (Fin L))) :
    cumulMasked S 0 = S.foldr (· ∪ ·) ∅ := rfl

/-- Stepwise recurrence for `cumulMasked` on a cons list. -/
@[simp, grind =]
lemma cumulMasked_cons_succ (S₁ : Finset (Fin L)) (rest : List (Finset (Fin L))) (k : ℕ) :
    cumulMasked (S₁ :: rest) (k + 1) = cumulMasked rest k := rfl

/-- Decomposition `cumulMasked S k = S_k ∪ cumulMasked S (k + 1)` for $k < |S|$. -/
lemma cumulMasked_eq_union_of_lt {S : List (Finset (Fin L))} {k : ℕ} (hk : k < S.length) :
    cumulMasked S k = S.getD k ∅ ∪ cumulMasked S (k + 1) := by
  induction S generalizing k with
  | nil => simp at hk
  | cons S₁ rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      exact ih hk

private lemma foldr_union_append (A B : List (Finset (Fin L))) :
    (A ++ B).foldr (· ∪ ·) ∅ = A.foldr (· ∪ ·) ∅ ∪ B.foldr (· ∪ ·) ∅ := by
  induction A with
  | nil => simp
  | cons a as ih => simp [ih, Finset.union_assoc]

/-- At every step $k$, `cumulUnmasked S k ∪ cumulMasked S k` equals the total union of $S$. -/
lemma cumulUnmasked_union_cumulMasked (S : List (Finset (Fin L))) (k : ℕ) :
    cumulUnmasked S k ∪ cumulMasked S k = S.foldr (· ∪ ·) ∅ := by
  rw [cumulUnmasked_def, cumulMasked_def, ← foldr_union_append, List.take_append_drop]

/-- A list $S = (S^{(1)}, \dots, S^{(K)})$ of subsets of $\mathrm{Fin}\,L$ is a partition of $I$ if
each batch $S^{(k)}$ is nonempty, the batches are pairwise disjoint, and their union is $I$. -/
def IsPartitionOf (I : Finset (Fin L)) (S : List (Finset (Fin L))) : Prop :=
  (∀ A ∈ S, A.Nonempty) ∧ S.Pairwise Disjoint ∧ S.foldr (· ∪ ·) ∅ = I

/-- Unfolding formula for `IsPartitionOf`. -/
lemma isPartitionOf_def (I : Finset (Fin L)) (S : List (Finset (Fin L))) :
    IsPartitionOf I S = ((∀ A ∈ S, A.Nonempty) ∧ S.Pairwise Disjoint ∧ S.foldr (· ∪ ·) ∅ = I) :=
  rfl

/-- Characterization of `IsPartitionOf`. -/
@[simp, grind =]
lemma isPartitionOf_iff (I : Finset (Fin L)) (S : List (Finset (Fin L))) :
    IsPartitionOf I S ↔ (∀ A ∈ S, A.Nonempty) ∧ S.Pairwise Disjoint ∧ S.foldr (· ∪ ·) ∅ = I :=
  Iff.rfl

/-- The empty list partitions $I$ if and only if $I = \emptyset$. -/
@[grind =]
lemma isPartitionOf_nil_iff (I : Finset (Fin L)) : IsPartitionOf I [] ↔ I = ∅ := by
  simp [IsPartitionOf, eq_comm]

/-- Disjointness of $S_1$ from a list union holds iff $S_1$ is disjoint from every member. -/
lemma disjoint_foldr_union_iff {S₁ : Finset (Fin L)} {rest : List (Finset (Fin L))} :
    Disjoint S₁ (rest.foldr (· ∪ ·) ∅) ↔ ∀ A ∈ rest, Disjoint S₁ A := by
  induction rest with
  | nil => simp
  | cons B bs ih =>
    simp only [List.foldr_cons, Finset.disjoint_union_right, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- A non-empty list `S₁ :: rest` partitions $I$ iff $S_1$ is nonempty, $S_1 \subseteq I$, and
`rest` partitions $I \setminus S_1$. -/
lemma isPartitionOf_cons_iff {I S₁ : Finset (Fin L)} {rest : List (Finset (Fin L))} :
    IsPartitionOf I (S₁ :: rest) ↔ S₁.Nonempty ∧ S₁ ⊆ I ∧ IsPartitionOf (I \ S₁) rest := by
  simp only [IsPartitionOf, List.mem_cons, forall_eq_or_imp, List.pairwise_cons,
    List.foldr_cons, ← disjoint_foldr_union_iff]
  refine ⟨fun ⟨⟨hS₁, hne⟩, ⟨hdisj, hpw⟩, hunion⟩ ↦ ?_,
    fun ⟨hS₁, hsub, hne, hpw, hunion⟩ ↦ ?_⟩
  · exact ⟨hS₁, hunion ▸ Finset.subset_union_left, hne, hpw,
      by rw [← hunion, Finset.union_sdiff_cancel_left hdisj]⟩
  · exact ⟨⟨hS₁, hne⟩, ⟨by rw [hunion]; exact Finset.disjoint_sdiff, hpw⟩,
      by rw [hunion, Finset.union_sdiff_of_subset hsub]⟩

/-- Every batch in a partition of $I$ is a subset of $I$. -/
lemma subset_of_mem_isPartitionOf {I A : Finset (Fin L)} {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf I S) (hA : A ∈ S) : A ⊆ I := by
  induction S generalizing I with
  | nil => simp at hA
  | cons S₁ rest ih =>
    obtain ⟨_, hS₁, hrest⟩ := isPartitionOf_cons_iff.mp hpart
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact hS₁
    · exact (ih hrest hA').trans Finset.sdiff_subset

/-- If `S.Pairwise Disjoint`, then `cumulUnmasked S k` and `cumulMasked S k` are disjoint. -/
lemma disjoint_cumulUnmasked_cumulMasked {S : List (Finset (Fin L))} (hpw : S.Pairwise Disjoint)
    (k : ℕ) : Disjoint (cumulUnmasked S k) (cumulMasked S k) := by
  induction S generalizing k with
  | nil => simp [cumulUnmasked, cumulMasked]
  | cons S₁ rest ih =>
    rw [List.pairwise_cons] at hpw
    cases k with
    | zero => simp
    | succ k' =>
      rw [cumulUnmasked_cons_succ, cumulMasked_cons_succ, Finset.disjoint_union_left]
      refine ⟨?_, ih hpw.2 k'⟩
      rw [cumulMasked_def, disjoint_foldr_union_iff]
      exact fun A hA ↦ hpw.1 A (List.mem_of_mem_drop hA)

/-- For a partition $S$ of $I$, `cumulUnmasked S k = I \ cumulMasked S k`. -/
lemma cumulUnmasked_eq_sdiff_cumulMasked {I : Finset (Fin L)} {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf I S) (k : ℕ) : cumulUnmasked S k = I \ cumulMasked S k := by
  rw [← (cumulUnmasked_union_cumulMasked S k).trans hpart.2.2,
    Finset.union_sdiff_cancel_right (disjoint_cumulUnmasked_cumulMasked hpart.2.1 k)]

/-- For a partition $S$ of $I$, `cumulMasked S k = I \ cumulUnmasked S k`. -/
lemma cumulMasked_eq_sdiff_cumulUnmasked {I : Finset (Fin L)} {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf I S) (k : ℕ) : cumulMasked S k = I \ cumulUnmasked S k := by
  rw [← (cumulUnmasked_union_cumulMasked S k).trans hpart.2.2,
    Finset.union_sdiff_cancel_left (disjoint_cumulUnmasked_cumulMasked hpart.2.1 k)]

/-- Any partition of $I$ has length at most $|I|$. -/
lemma isPartitionOf_length_le {I : Finset (Fin L)} {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf I S) : S.length ≤ I.card := by
  induction S generalizing I with
  | nil => simp
  | cons S₁ rest ih =>
    obtain ⟨hS₁_ne, hS₁_sub, hrest⟩ := isPartitionOf_cons_iff.mp hpart
    have h1 := ih hrest
    have hcard := Finset.card_sdiff_add_card_eq_card hS₁_sub
    have hpos := hS₁_ne.card_pos
    simp only [List.length_cons]; omega

/-- The set of lists of subsets of `Fin L` of length at most $m$ is finite. -/
lemma finite_list_length_le (L m : ℕ) : {S : List (Finset (Fin L)) | S.length ≤ m}.Finite := by
  let f : (Σ k : Fin (m + 1), (Fin k.1 → Finset (Fin L))) → List (Finset (Fin L)) :=
    fun p ↦ List.ofFn p.2
  refine (Set.finite_range f).subset fun S hS ↦ ⟨⟨⟨S.length, Nat.lt_succ_of_le hS⟩,
    fun i ↦ S[i.1]⟩, ?_⟩
  simp [f]

/-- Any `PMF` supported on partitions of $I$ has finite support. -/
lemma finite_support_of_isPartitionOf {I : Finset (Fin L)} {π : PMF (List (Finset (Fin L)))}
    (hπ : ∀ S ∈ π.support, IsPartitionOf I S) : π.support.Finite :=
  (finite_list_length_le L L).subset fun S hS ↦
    (isPartitionOf_length_le (hπ S hS)).trans
      ((Finset.card_le_univ I).trans_eq (Fintype.card_fin L))

/-- For a partition $S$ of $I$ and $k < |S|$, the $k$-th batch `S.getD k ∅` is nonempty. -/
lemma nonempty_getD_of_isPartitionOf {I : Finset (Fin L)} {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf I S) {k : ℕ} (hk : k < S.length) : (S.getD k ∅).Nonempty := by
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using
    hpart.1 S[k] (List.getElem_mem hk)

/-- For a partition $S$ of $I$ and $k < |S|$, `cumulMasked S k` is nonempty. -/
lemma nonempty_cumulMasked_of_isPartitionOf {I : Finset (Fin L)} {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf I S) {k : ℕ} (hk : k < S.length) : (cumulMasked S k).Nonempty :=
  (nonempty_getD_of_isPartitionOf hpart hk).mono
    (by rw [cumulMasked_eq_union_of_lt hk]; exact Finset.subset_union_left)

/-- Forward masking sequence $X^{(k)} = \mathcal{P}_{[L] \setminus M^{(k)}}(X^{(0)})$ for a
forward masking schedule $T = (T^{(1)}, \dots, T^{(K)})$. -/
def forwardSeq {K : ℕ} (T : Fin K → Finset (Fin L)) (k : ℕ) (x₀ : Fin L → X) :
    Fin L → Option X :=
  maskProj (Finset.univ \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < k)).biUnion T) x₀

/-- Unfolding formula for `forwardSeq`. -/
lemma forwardSeq_def {K : ℕ} (T : Fin K → Finset (Fin L)) (k : ℕ) (x₀ : Fin L → X) :
    forwardSeq T k x₀ =
      maskProj (Finset.univ \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < k)).biUnion T) x₀ := rfl

/-- At step $0$, `forwardSeq T 0 x₀` leaves all coordinates unmasked. -/
lemma forwardSeq_zero {K : ℕ} (T : Fin K → Finset (Fin L)) (x₀ : Fin L → X) :
    forwardSeq T 0 x₀ = maskProj Finset.univ x₀ := by simp [forwardSeq]

/-- At step $k + 1$, `forwardSeq T (k.1 + 1) x₀` masks positions in $T_k$ and preserves all other
coordinates from `forwardSeq T k.1 x₀`. -/
lemma forwardSeq_succ {K : ℕ} (T : Fin K → Finset (Fin L)) (k : Fin K) (x₀ : Fin L → X) :
    forwardSeq T (k.1 + 1) x₀ =
      fun i ↦ if i ∈ T k then none else forwardSeq T k.1 x₀ i := by
  funext i
  have hfilt : (Finset.univ.filter (fun j : Fin K ↦ j.1 < k.1 + 1)) =
      insert k (Finset.univ.filter (fun j : Fin K ↦ j.1 < k.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, eq_comm]
    tauto
  rw [forwardSeq_def, forwardSeq_def, hfilt, Finset.biUnion_insert]
  by_cases hi : i ∈ T k <;> simp [hi]

/-- After $K$ steps, if $T$ covers `Finset.univ`, `forwardSeq T K x₀` is `allMasked L X`. -/
lemma forwardSeq_full {K : ℕ} (T : Fin K → Finset (Fin L))
    (hT : Finset.univ.biUnion T = Finset.univ) (x₀ : Fin L → X) :
    forwardSeq T K x₀ = allMasked L X := by
  have hfilt : (Finset.univ.filter (fun j : Fin K ↦ j.1 < K)) = Finset.univ := by ext j; simp
  rw [forwardSeq_def, hfilt, hT, Finset.sdiff_self, maskProj_empty]

end MaskingAndPartitions

/-! ### 2. True Conditional Marginals and Factorized Mask Predictors -/

section MaskPredictors

variable {L : ℕ} {X : Type*}

/-- Pointwise mass of `p` at `a` is bounded above by the pushforward mass `(p.map f) (f a)`. -/
lemma pmf_le_map {α β : Type*} (p : PMF α) (f : α → β) (a : α) :
    p a ≤ p.map f (f a) := by
  classical
  rw [PMF.map_apply]
  simpa using le_tsum (fun x ↦ if f a = f x then p x else 0) a

/-- A factorized mask predictor assigns to each position $i \in \mathrm{Fin}\,L$ and partially
masked context $y \in \overline{\mathbb{X}}^L$ a token distribution on $\mathbb{X}$. -/
abbrev MaskPredictor (L : ℕ) (X : Type*) : Type _ :=
  Fin L → (Fin L → Option X) → PMF X

/-- The true conditional marginal distribution $p_i^\star(\cdot \mid z_S)$ of coordinate $i$ given
the unmasked sub-assignment $z_S \in \mathbb{X}^{|S|}$ under $p_{\mathrm{data}}$. -/
noncomputable def condMarginalPMF (pData : PMF (Fin L → X)) (S : Finset (Fin L))
    (z : ↥S → X) (hz : pData.map S.restrict z ≠ 0) (i : Fin L) : PMF X :=
  (pData.fiberCond S.restrict z hz).map (fun x ↦ x i)

/-- Unfolding formula for `condMarginalPMF`. -/
lemma condMarginalPMF_def (pData : PMF (Fin L → X)) (S : Finset (Fin L))
    (z : ↥S → X) (hz : pData.map S.restrict z ≠ 0) (i : Fin L) :
    condMarginalPMF pData S z hz i = (pData.fiberCond S.restrict z hz).map (fun x ↦ x i) := rfl

/-- The optimal mask predictor $p^\star$, returning the exact conditional marginal of coordinate $i$
given the unmasked tokens of $y$ when $y$ lies in the support of $\mathcal{P}_{U}(X^{(0)})$, and
the uniform vocabulary distribution outside the support. -/
noncomputable def trueMaskPredictor [Fintype X] [Nonempty X]
    (pData : PMF (Fin L → X)) : MaskPredictor L X :=
  fun i y ↦
    let U := unmaskedSet y
    if hy : pData.map (maskProj U) y ≠ 0 then
      (pData.fiberCond (maskProj U) y hy).map (fun x ↦ x i)
    else
      PMF.uniformFintype X

/-- Unfolding formula for `trueMaskPredictor`. -/
lemma trueMaskPredictor_def [Fintype X] [Nonempty X]
    (pData : PMF (Fin L → X)) :
    trueMaskPredictor pData = fun i y ↦
      let U := unmaskedSet y
      if hy : pData.map (maskProj U) y ≠ 0 then
        (pData.fiberCond (maskProj U) y hy).map (fun x ↦ x i)
      else PMF.uniformFintype X := rfl

/-- Evaluation of `trueMaskPredictor` on a reachable context `y` with `unmaskedSet y = S`. -/
lemma trueMaskPredictor_apply_of_eq [Fintype X] [Nonempty X]
    (pData : PMF (Fin L → X)) (i : Fin L) {y : Fin L → Option X} {S : Finset (Fin L)}
    (hU : unmaskedSet y = S) (hy : pData.map (maskProj S) y ≠ 0) :
    trueMaskPredictor pData i y = (pData.fiberCond (maskProj S) y hy).map (fun x ↦ x i) := by
  cases hU; exact dite_eq_left hy

/-- Evaluation of `trueMaskPredictor` on an unreachable context `y` with `unmaskedSet y = S`. -/
lemma trueMaskPredictor_apply_of_zero [Fintype X] [Nonempty X]
    (pData : PMF (Fin L → X)) (i : Fin L) {y : Fin L → Option X} {S : Finset (Fin L)}
    (hU : unmaskedSet y = S) (hy : pData.map (maskProj S) y = 0) :
    trueMaskPredictor pData i y = PMF.uniformFintype X := by
  cases hU; exact dite_eq_right (not_not.mpr hy)

/-- Pointwise evaluation of `PMF.fiberCond`. -/
lemma pmf_fiberCond_apply_eq {α β : Type*} [DecidableEq β] (p : PMF α) (f : α → β)
    (y : β) (hy : p.map f y ≠ 0) (x : α) :
    p.fiberCond f y hy x = if f x = y then p x * (p.map f y)⁻¹ else 0 := by
  rw [PMF.fiberCond_apply]
  by_cases h : f x = y
  · rw [Set.indicator_of_mem h, ite_eq_left h]
  · rw [Set.indicator_of_notMem h, zero_mul, ite_eq_right h]

/-- Pushforward mass of `maskProj S` at `maskProj S x` equals that of `S.restrict` at
`S.restrict x`. -/
lemma map_maskProj_eq_map_restrict (pData : PMF (Fin L → X)) (S : Finset (Fin L))
    (x : Fin L → X) :
    pData.map (maskProj S) (maskProj S x) = pData.map S.restrict (S.restrict x) := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x' ↦ ?_
  by_cases h : S.restrict x = S.restrict x'
  · simp [h, maskProj_eq_maskProj_iff.mpr h]
  · simp [h, mt maskProj_eq_maskProj_iff.mp h]

private lemma fiberCond_maskProj_eq_fiberCond_restrict (pData : PMF (Fin L → X))
    (S : Finset (Fin L)) (x : Fin L → X) (hy : pData.map (maskProj S) (maskProj S x) ≠ 0)
    (hz : pData.map S.restrict (S.restrict x) ≠ 0) :
    pData.fiberCond (maskProj S) (maskProj S x) hy =
      pData.fiberCond S.restrict (S.restrict x) hz := by
  classical
  ext x'
  rw [pmf_fiberCond_apply_eq, pmf_fiberCond_apply_eq, map_maskProj_eq_map_restrict]
  simp only [maskProj_eq_maskProj_iff]

/-- On any reachable masked context `maskProj S x`, `trueMaskPredictor pData` coincides with
`condMarginalPMF pData S (S.restrict x) hz`, and its point mass satisfies the Bayes chain identity
$p_i^\star(x_i \mid \mathcal{P}_S(x)) \, p_{X_S}(x_S) = p_{X_{\{i\} \cup S}}(x_{\{i\} \cup S})$. -/
theorem trueMaskPredictor_maskProj [Fintype X] [Nonempty X]
    (pData : PMF (Fin L → X)) (S : Finset (Fin L)) (x : Fin L → X) (i : Fin L) :
    (∀ (_hy : pData.map (maskProj S) (maskProj S x) ≠ 0)
       (hz : pData.map S.restrict (S.restrict x) ≠ 0),
       trueMaskPredictor pData i (maskProj S x) = condMarginalPMF pData S (S.restrict x) hz i) ∧
    trueMaskPredictor pData i (maskProj S x) (x i) * pData.map S.restrict (S.restrict x) =
      pData.map (insert i S).restrict ((insert i S).restrict x) := by
  classical
  refine ⟨fun hy hz ↦ ?_, ?_⟩
  · rw [trueMaskPredictor_apply_of_eq pData i (unmaskedSet_maskProj S x) hy,
      condMarginalPMF_def, fiberCond_maskProj_eq_fiberCond_restrict pData S x hy hz]
  · by_cases hz : pData.map S.restrict (S.restrict x) = 0
    · rw [hz, mul_zero]; symm; rw [PMF.map_apply, tsum_eq_zero_iff]
      intro x'; split_ifs with heq
      · have hS : S.restrict x = S.restrict x' :=
          funext fun ⟨j, hj⟩ ↦ congr_fun heq ⟨j, Finset.mem_insert_of_mem hj⟩
        have hle : pData x' ≤ pData.map S.restrict (S.restrict x) := by
          simpa [hS] using pmf_le_map pData S.restrict x'
        rw [hz, nonpos_iff_eq_zero] at hle; exact hle
      · rfl
    · have hy : pData.map (maskProj S) (maskProj S x) ≠ 0 := by rwa [map_maskProj_eq_map_restrict]
      rw [trueMaskPredictor_apply_of_eq pData i (unmaskedSet_maskProj S x) hy,
        fiberCond_maskProj_eq_fiberCond_restrict pData S x hy hz,
        PMF.map_apply, ← ENNReal.tsum_mul_right, PMF.map_apply]
      refine tsum_congr fun x' ↦ ?_
      have hiff : (insert i S).restrict x = (insert i S).restrict x' ↔
          x i = x' i ∧ S.restrict x = S.restrict x' := by
        refine ⟨fun h ↦ ⟨congr_fun h ⟨i, Finset.mem_insert_self i S⟩,
          funext fun ⟨j, hj⟩ ↦ congr_fun h ⟨j, Finset.mem_insert_of_mem hj⟩⟩, fun ⟨hi, hS⟩ ↦ ?_⟩
        funext ⟨j, hj⟩; rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hi
        · exact congr_fun hS ⟨j, hj'⟩
      by_cases hS : S.restrict x = S.restrict x'
      · by_cases hi : x i = x' i
        · have hins := hiff.mpr ⟨hi, hS⟩
          rw [pmf_fiberCond_apply_eq, ite_eq_left hS.symm, ite_eq_left hi,
            Function.comp_apply, PMF.pure_apply, ite_eq_left hins, mul_assoc,
            ← PMF.map_apply, ENNReal.inv_mul_cancel hz (PMF.apply_ne_top _ _), mul_one]
        · simp [hi, show (insert i S).restrict x ≠ (insert i S).restrict x' from
            fun h ↦ hi (hiff.mp h).1]
      · rw [pmf_fiberCond_apply_eq, ite_eq_right (Ne.symm hS)]
        simp [show (insert i S).restrict x ≠ (insert i S).restrict x' from
          fun h ↦ hS (hiff.mp h).2]

/-- For any sequence `x` in the support of `pData` and any unmasked set `S`, the true conditional
marginal assigns strictly positive probability to `x i`. -/
lemma trueMaskPredictor_ne_zero_of_support [Fintype X] [Nonempty X]
    {pData : PMF (Fin L → X)} {x : Fin L → X} (hx : pData x ≠ 0)
    (S : Finset (Fin L)) (i : Fin L) :
    trueMaskPredictor pData i (maskProj S x) (x i) ≠ 0 := by
  have hmul := (trueMaskPredictor_maskProj pData S x i).2
  have hins : pData.map (insert i S).restrict ((insert i S).restrict x) ≠ 0 := by
    intro h0; have hle := pmf_le_map pData (insert i S).restrict x
    rw [h0, nonpos_iff_eq_zero] at hle; exact hx hle
  intro hzero; rw [hzero, zero_mul] at hmul; exact hins hmul.symm

end MaskPredictors

/-! ### 3. Reverse Unmasking Markov Chain and Closed-Form Factorization -/

section ReverseChain

variable {L : ℕ} {X : Type*}

/-- The $K$-step reverse unmasking Markov chain starting from a partially masked sequence `y` and
unmasking batches $S^{(1)}, \dots, S^{(K)}$ sequentially using independent coordinate draws from
`pHat`. -/
noncomputable def reverseChain [Fintype X] [DecidableEq X] (pHat : MaskPredictor L X) :
    (Fin L → Option X) → List (Finset (Fin L)) → PMF (Fin L → Option X)
  | y, [] => PMF.pure y
  | y, S₁ :: rest =>
    (ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pHat i.1 y)).bind fun z ↦
      reverseChain pHat (unmaskUpdate y S₁ z) rest

/-- Unfolding of `reverseChain` on the empty schedule. -/
@[simp, grind =]
lemma reverseChain_nil [Fintype X] [DecidableEq X] (pHat : MaskPredictor L X)
    (y : Fin L → Option X) : reverseChain pHat y [] = PMF.pure y := rfl

/-- Unfolding of `reverseChain` on a non-empty schedule. -/
@[simp, grind =]
lemma reverseChain_cons [Fintype X] [DecidableEq X] (pHat : MaskPredictor L X)
    (y : Fin L → Option X) (S₁ : Finset (Fin L)) (rest : List (Finset (Fin L))) :
    reverseChain pHat y (S₁ :: rest) =
      (ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pHat i.1 y)).bind fun z ↦
        reverseChain pHat (unmaskUpdate y S₁ z) rest := rfl

/-- Coordinates outside all unmasking batches remain unchanged along `reverseChain`. -/
lemma reverseChain_apply_eq_of_notMem [Fintype X] [DecidableEq X]
    {pHat : MaskPredictor L X} {y y' : Fin L → Option X} {S : List (Finset (Fin L))}
    {i : Fin L} (hi : i ∉ S.foldr (· ∪ ·) ∅) (hy' : reverseChain pHat y S y' ≠ 0) :
    y' i = y i := by
  induction S generalizing y with
  | nil =>
    rw [reverseChain_nil, PMF.pure_apply] at hy'
    have heq : y' = y := by by_contra hne; exact hy' (ite_eq_right hne)
    rw [heq]
  | cons S₁ rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, not_or] at hi
    rw [reverseChain_cons, PMF.bind_apply] at hy'
    have hex : ∃ z : ↥S₁ → X, ProbabilityTheory.prodPMF (fun j : ↥S₁ ↦ pHat j.1 y) z *
        reverseChain pHat (unmaskUpdate y S₁ z) rest y' ≠ 0 := by
      by_contra! hall; exact hy' (tsum_eq_zero_iff.mpr hall)
    obtain ⟨z, hz⟩ := hex
    rw [ih hi.2 (right_ne_zero_of_mul hz), unmaskUpdate_apply_of_notMem y S₁ z hi.1]

/-- Any reachable state `y'` of `reverseChain` from `y` along `S` has unmasked set equal to
`unmaskedSet y ∪ S.foldr (· ∪ ·) ∅`. -/
lemma unmaskedSet_eq_of_reverseChain_ne_zero [Fintype X] [DecidableEq X]
    {pHat : MaskPredictor L X} {y y' : Fin L → Option X} {S : List (Finset (Fin L))}
    (hy' : reverseChain pHat y S y' ≠ 0) :
    unmaskedSet y' = unmaskedSet y ∪ S.foldr (· ∪ ·) ∅ := by
  induction S generalizing y with
  | nil =>
    rw [reverseChain_nil, PMF.pure_apply] at hy'
    have heq : y' = y := by by_contra hne; exact hy' (ite_eq_right hne)
    simp [heq]
  | cons S₁ rest ih =>
    rw [reverseChain_cons, PMF.bind_apply] at hy'
    have hex : ∃ z : ↥S₁ → X, ProbabilityTheory.prodPMF (fun j : ↥S₁ ↦ pHat j.1 y) z *
        reverseChain pHat (unmaskUpdate y S₁ z) rest y' ≠ 0 := by
      by_contra! hall; exact hy' (tsum_eq_zero_iff.mpr hall)
    obtain ⟨z, hz⟩ := hex
    rw [ih (right_ne_zero_of_mul hz), unmaskedSet_unmaskUpdate, List.foldr_cons,
      Finset.union_assoc]

/-- Exact closed-form evaluation of `reverseChain` starting from `maskProj U x` along a pairwise
disjoint schedule `S` disjoint from `U`. -/
theorem reverseChain_maskProj [Fintype X] [DecidableEq X] (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (S : List (Finset (Fin L)))
    (hpw : S.Pairwise Disjoint) (hdisj : Disjoint U (S.foldr (· ∪ ·) ∅)) (x : Fin L → X) :
    reverseChain pHat (maskProj U x) S (maskProj (U ∪ S.foldr (· ∪ ·) ∅) x) =
      ∏ k ∈ Finset.range S.length, ∏ i ∈ S.getD k ∅,
        pHat i (maskProj (U ∪ cumulUnmasked S k) x) (x i) := by
  induction S generalizing U with
  | nil => simp [PMF.pure_apply]
  | cons S₁ rest ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.foldr_cons, Finset.disjoint_union_right] at hdisj
    have hdisj_S₁ : Disjoint S₁ (rest.foldr (· ∪ ·) ∅) := disjoint_foldr_union_iff.mpr hpw.1
    have hdisj' : Disjoint (U ∪ S₁) (rest.foldr (· ∪ ·) ∅) :=
      Finset.disjoint_union_left.mpr ⟨hdisj.2, hdisj_S₁⟩
    rw [reverseChain_cons, PMF.bind_apply]
    change ∑' z : ↥S₁ → X, ProbabilityTheory.prodPMF (fun i : ↥S₁ ↦ pHat i.1 (maskProj U x)) z *
        reverseChain pHat (unmaskUpdate (maskProj U x) S₁ z) rest
          (maskProj (U ∪ (S₁ ∪ rest.foldr (· ∪ ·) ∅)) x) = _
    rw [tsum_eq_single (S₁.restrict x)]
    · rw [unmaskUpdate_maskProj, ← Finset.union_assoc, ih (U ∪ S₁) hpw.2 hdisj',
        ProbabilityTheory.prodPMF_apply]
      dsimp only [Finset.restrict]
      rw [Finset.prod_coe_sort S₁ (fun i ↦ pHat i (maskProj U x) (x i)),
        List.length_cons, Finset.prod_range_succ']
      simp only [cumulUnmasked_zero, Finset.union_empty, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, cumulUnmasked_cons_succ,
        List.getElem?_cons_succ, Finset.union_assoc]
      ring
    · intro z hz
      suffices h0 : reverseChain pHat (unmaskUpdate (maskProj U x) S₁ z) rest
          (maskProj (U ∪ (S₁ ∪ rest.foldr (· ∪ ·) ∅)) x) = 0 by rw [h0, mul_zero]
      by_contra hne; apply hz; funext ⟨i, hi⟩
      have heq := reverseChain_apply_eq_of_notMem (Finset.disjoint_left.mp hdisj_S₁ hi) hne
      have hi_mem : i ∈ U ∪ (S₁ ∪ rest.foldr (· ∪ ·) ∅) :=
        Finset.mem_union_right U (Finset.mem_union_left _ hi)
      simp only [maskProj_apply, hi_mem, ↓reduceIte,
        unmaskUpdate_apply_of_mem _ _ _ hi, Option.some.injEq] at heq
      exact heq.symm

/-- Conditional generated sample distribution $p_{Y_{\mathrm{out}}^S}$ of the reverse chain
given a fixed unmasking schedule $S$. -/
noncomputable def condSampleDist [Fintype X] [DecidableEq X] [Nonempty X]
    (pHat : MaskPredictor L X) (S : List (Finset (Fin L))) : PMF (Fin L → X) :=
  (reverseChain pHat (allMasked L X) S).map (extractTokens (Classical.arbitrary X))

/-- Unfolding formula for `condSampleDist`. -/
lemma condSampleDist_def [Fintype X] [DecidableEq X] [Nonempty X]
    (pHat : MaskPredictor L X) (S : List (Finset (Fin L))) :
    condSampleDist pHat S =
      (reverseChain pHat (allMasked L X) S).map (extractTokens (Classical.arbitrary X)) := rfl

/-- Marginal generated sample distribution
$p_{Y_{\mathrm{out}}} = \mathbb{E}_{S \sim \pi}[p_{Y_{\mathrm{out}}^S}]$. -/
noncomputable def marginalSampleDist [Fintype X] [DecidableEq X] [Nonempty X]
    (pHat : MaskPredictor L X) (π : PMF (List (Finset (Fin L)))) : PMF (Fin L → X) :=
  π.bind (condSampleDist pHat)

/-- Unfolding formula for `marginalSampleDist`. -/
lemma marginalSampleDist_def [Fintype X] [DecidableEq X] [Nonempty X]
    (pHat : MaskPredictor L X) (π : PMF (List (Finset (Fin L)))) :
    marginalSampleDist pHat π = π.bind (condSampleDist pHat) := rfl

private lemma reverseChain_allMasked_eq_of_extractTokens [Fintype X] [DecidableEq X]
    (pHat : MaskPredictor L X) {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) (x₀ : X) (x : Fin L → X) :
    ((reverseChain pHat (allMasked L X) S).map (extractTokens x₀)) x =
      ∏ k ∈ Finset.range S.length, ∏ i ∈ S.getD k ∅,
        pHat i (maskProj (cumulUnmasked S k) x) (x i) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (maskProj Finset.univ x)]
  · rw [extractTokens_maskProj_univ, ite_eq_left rfl]
    simpa [maskProj_empty, hpart.2.2] using
      reverseChain_maskProj pHat ∅ S hpart.2.1 (Finset.disjoint_empty_left _) x
  · intro y hy
    by_cases hval : x = extractTokens x₀ y
    · by_cases hrev0 : reverseChain pHat (allMasked L X) S y = 0
      · rw [ite_eq_left hval, hrev0]
      · exfalso
        have hunm := unmaskedSet_eq_of_reverseChain_ne_zero hrev0
        rw [unmaskedSet_allMasked, Finset.empty_union, hpart.2.2] at hunm
        have hy_eq : maskProj Finset.univ x = y := by
          rw [hval, ← hunm, maskProj_unmaskedSet_extractTokens]
        exact hy hy_eq.symm
    · exact ite_eq_right hval

/-- Closed-form product factorization of `condSampleDist pHat S` on any partition $S$ of
$\mathrm{Fin}\,L$. -/
theorem condSampleDist_apply [Fintype X] [DecidableEq X] [Nonempty X]
    (pHat : MaskPredictor L X) {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) (x : Fin L → X) :
    condSampleDist pHat S x =
      ∏ k ∈ Finset.range S.length, ∏ i ∈ S.getD k ∅,
        pHat i (maskProj (cumulUnmasked S k) x) (x i) :=
  reverseChain_allMasked_eq_of_extractTokens pHat hpart (Classical.arbitrary X) x

/-- When $S$ partitions `Finset.univ`, `condSampleDist pHat S` does not depend on the fallback
token `x₀` passed to `extractTokens`. -/
theorem condSampleDist_apply_eq_of_isPartitionOf [Fintype X] [DecidableEq X] [Nonempty X]
    (pHat : MaskPredictor L X) {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) (x₀ : X) :
    (reverseChain pHat (allMasked L X) S).map (extractTokens x₀) = condSampleDist pHat S := by
  ext x
  rw [reverseChain_allMasked_eq_of_extractTokens pHat hpart x₀ x,
    condSampleDist_apply pHat hpart x]

/-- Under the optimal mask predictor $p^\star$, every sequence `x` in the support of `pData` has
strictly positive probability under `condSampleDist (trueMaskPredictor pData) S`. -/
theorem pData_mem_support_idealSampleDist [Fintype X] [DecidableEq X] [Nonempty X]
    {pData : PMF (Fin L → X)} {x : Fin L → X} (hx : pData x ≠ 0)
    {S : List (Finset (Fin L))} (hpart : IsPartitionOf Finset.univ S) :
    condSampleDist (trueMaskPredictor pData) S x ≠ 0 := by
  rw [condSampleDist_apply (trueMaskPredictor pData) hpart x]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
    trueMaskPredictor_ne_zero_of_support hx (cumulUnmasked S k) i

end ReverseChain

/-! ### 4. Finite Product PMF Chain Rule and Single-Batch KL = Multi-Information -/

section SingleBatchKL

variable {L : ℕ} {X : Type*}

private lemma measurable_of_fintype {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _
  have hfin : (f ⁻¹' s).Finite := Set.toFinite _
  have hunion : f ⁻¹' s = ⋃ x ∈ hfin.toFinset, ({x} : Set α) := by
    ext x
    simp
  rw [hunion]
  exact MeasurableSet.biUnion hfin.toFinset.countable_toSet fun x _ ↦ measurableSet_singleton x

private lemma measure_eq_of_singleton_eq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ ν : Measure Ω} (h : ∀ x : Ω, μ {x} = ν {x}) : μ = ν := by
  ext s _
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma pmf_ac_of_support_subset {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : PMF Ω} (hsub : p.support ⊆ q.support) :
    p.toMeasure ≪ q.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hq0 : q.toMeasure {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hqs
  rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)] at hq0
  have hp0 : p x = 0 := by
    by_contra hpne
    exact hsub ((p.mem_support_iff x).mpr hpne) hq0
  rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), hp0]

/-- If $p(x) \neq 0$ and $q(x) = 0$, then $D(p \Vert q) = \top$. -/
lemma klDiv_pmf_eq_top_of_not_ac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : PMF Ω} {x : Ω} (hpx : p x ≠ 0) (hqx : q x = 0) :
    klDiv p.toMeasure q.toMeasure = ⊤ := by
  refine klDiv_of_not_ac fun hac ↦ hpx ?_
  have hq0 : q.toMeasure {x} = 0 := by
    rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
  have hp0 := hac hq0
  rwa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0

/-- Relative entropy of finite PMFs is finite iff the support of $p$ is contained in that of $q$. -/
lemma klDiv_pmf_ne_top_iff {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p q : PMF Ω) :
    klDiv p.toMeasure q.toMeasure ≠ ⊤ ↔ p.support ⊆ q.support := by
  refine ⟨fun hne x hx ↦ ?_, fun hsub ↦ klDiv_ne_top (pmf_ac_of_support_subset hsub)
    Integrable.of_finite⟩
  rw [PMF.mem_support_iff] at hx ⊢
  intro hqx
  exact hne (klDiv_pmf_eq_top_of_not_ac hx hqx)

/-- Finite sum formula $\sum_x p(x) \log(p(x)/q(x))$ for real-valued relative entropy of PMFs. -/
lemma toReal_klDiv_pmf_eq_sum_log {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p q : PMF Ω} (hsub : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ x : Ω, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  have hac := pmf_ac_of_support_subset hsub
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [smul_eq_mul, Measure.real,
    p.toMeasure_apply_singleton x (measurableSet_singleton x)]
  by_cases hqx : q x = 0
  · have hpx : p x = 0 := by
      by_contra hpne
      exact hsub ((p.mem_support_iff x).mpr hpne) hqx
    simp [hpx]
  · have hq_meas : q.toMeasure {x} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure x hq_meas
      (measure_ne_top _ _), Measure.real, Measure.real,
      p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- Invariance of PMF relative entropy under pushforward by an equivalence `e : α ≃ β`. -/
lemma klDiv_pmf_map_equiv {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p q : PMF α) (e : α ≃ β) :
    klDiv (p.map e).toMeasure (q.map e).toMeasure = klDiv p.toMeasure q.toMeasure := by
  let em : α ≃ᵐ β := ⟨e, measurable_of_fintype e, measurable_of_fintype e.symm⟩
  have h1 : (p.map e).toMeasure = p.toMeasure.map em :=
    (p.toMeasure_map (⇑em) em.measurable).symm
  have h2 : (q.map e).toMeasure = q.toMeasure.map em :=
    (q.toMeasure_map (⇑em) em.measurable).symm
  rw [h1, h2]
  refine le_antisymm (klDiv_map_le _ _ em.measurable) ?_
  have h := klDiv_map_le (p.toMeasure.map em) (q.toMeasure.map em) em.symm.measurable
  rwa [em.map_symm_map, em.map_symm_map] at h

private noncomputable def condMarginalSnd {A B : Type*} [Fintype B] [Nonempty B]
    (p : PMF (A × B)) (a : A) : PMF B :=
  if ha : p.map Prod.fst a ≠ 0 then (p.fiberCond Prod.fst a ha).map Prod.snd
  else PMF.uniformFintype B

private lemma mul_condMarginalSnd {A B : Type*} [Fintype B] [Nonempty B]
    (p : PMF (A × B)) (a : A) (b : B) :
    p.map Prod.fst a * condMarginalSnd p a b = p (a, b) := by
  classical
  by_cases ha : p.map Prod.fst a ≠ 0
  · rw [condMarginalSnd, dite_eq_left ha, PMF.map_apply (f := Prod.snd), tsum_eq_single (a, b)]
    · rw [pmf_fiberCond_apply_eq, ite_eq_left rfl, ite_eq_left rfl,
        mul_comm ((p.map Prod.fst) a), mul_assoc,
        ENNReal.inv_mul_cancel ha (PMF.apply_ne_top _ a), mul_one]
    · intro z hz
      by_cases hzb : b = z.2
      · rw [pmf_fiberCond_apply_eq, ite_eq_right (fun hza ↦ hz (Prod.ext hza hzb.symm))]
        simp
      · simp [hzb]
  · push Not at ha
    rw [ha, zero_mul]
    symm
    have hle := pmf_le_map p Prod.fst (a, b)
    rw [ha, nonpos_iff_eq_zero] at hle
    exact hle

private noncomputable def condKernel {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (p : PMF (A × B)) : Kernel A B where
  toFun a := (condMarginalSnd p a).toMeasure
  measurable' := measurable_of_fintype _

private instance instIsMarkovKernelCondKernel {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (p : PMF (A × B)) : IsMarkovKernel (condKernel p) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

private lemma compProd_condKernel_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (p : PMF (A × B)) :
    (p.map Prod.fst).toMeasure ⊗ₘ condKernel p = p.toMeasure := by
  classical
  refine measure_eq_of_singleton_eq fun ⟨a, b⟩ ↦ ?_
  rw [Measure.compProd_apply (measurableSet_singleton (a, b)), lintegral_fintype,
    Finset.sum_eq_single a]
  · have hpre : Prod.mk a ⁻¹' ({(a, b)} : Set (A × B)) = {b} := by ext b'; simp
    rw [hpre]
    simp only [condKernel, Kernel.coe_mk,
      (condMarginalSnd p a).toMeasure_apply_singleton b (measurableSet_singleton b),
      (p.map Prod.fst).toMeasure_apply_singleton a (measurableSet_singleton a)]
    rw [p.toMeasure_apply_singleton (a, b) (measurableSet_singleton (a, b)), mul_comm]
    exact mul_condMarginalSnd p a b
  · intro x _ hxa
    have hpre : Prod.mk x ⁻¹' ({(a, b)} : Set (A × B)) = ∅ := by
      ext b'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h ↦ absurd h hxa
    simp [hpre]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Chain rule for relative entropy on finite product PMFs**: for
$p, q \in \mathrm{PMF}(A \times B)$ with $A, B$ finite and $B$ nonempty,
$D(p \Vert q) = D(p_A \Vert q_A) + \sum_{a \in A} p_A(a)\,
D(p_{B \mid A}(\cdot \mid a) \Vert q_{B \mid A}(\cdot \mid a))$. -/
theorem klDiv_pmf_prod_eq_add {A B : Type*} [Fintype A] [Finite B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (p q : PMF (A × B)) :
    klDiv p.toMeasure q.toMeasure =
      klDiv (p.map Prod.fst).toMeasure (q.map Prod.fst).toMeasure +
        ∑ a : A, p.map Prod.fst a *
          (if ha : p.map Prod.fst a ≠ 0 then
            if qa : q.map Prod.fst a ≠ 0 then
              klDiv ((p.fiberCond Prod.fst a ha).map Prod.snd).toMeasure
                ((q.fiberCond Prod.fst a qa).map Prod.snd).toMeasure
            else ⊤
          else 0) := by
  let _ : Fintype B := Fintype.ofFinite B
  conv_lhs => rw [← compProd_condKernel_eq p, ← compProd_condKernel_eq q]
  rw [TauCeti.klDiv_compProd_eq_add_lintegral, lintegral_fintype]
  by_cases htop : ∃ a : A, p.map Prod.fst a ≠ 0 ∧ q.map Prod.fst a = 0
  · obtain ⟨a₀, hp0, hq0⟩ := htop
    rw [klDiv_pmf_eq_top_of_not_ac hp0 hq0, top_add, top_add]
  · push Not at htop
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : p.map Prod.fst a = 0
    · simp [ha, (p.map Prod.fst).toMeasure_apply_singleton a (measurableSet_singleton a)]
    · have qa : q.map Prod.fst a ≠ 0 := htop a ha
      rw [dite_eq_left ha, dite_eq_left qa,
        (p.map Prod.fst).toMeasure_apply_singleton a (measurableSet_singleton a), mul_comm]
      simp only [condKernel, Kernel.coe_mk, condMarginalSnd, dite_eq_left ha, dite_eq_left qa]

private lemma toMeasure_prodPMF {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (P : ∀ i, PMF (α i)) :
    (ProbabilityTheory.prodPMF P).toMeasure = Measure.pi (fun i ↦ (P i).toMeasure) := by
  refine measure_eq_of_singleton_eq fun f ↦ ?_
  rw [(ProbabilityTheory.prodPMF P).toMeasure_apply_singleton f (measurableSet_singleton f),
    ProbabilityTheory.prodPMF_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦
    ((P i).toMeasure_apply_singleton (f i) (measurableSet_singleton (f i))).symm

/-- Relative entropy of a joint PMF on a finite product against the product of its coordinate
marginals equals its multi-information (total correlation). -/
theorem klDiv_prodPMF_eq_multiInfo {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF (∀ i : ι, α i)) :
    klDiv p.toMeasure (ProbabilityTheory.prodPMF (fun i ↦ p.map (fun z ↦ z i))).toMeasure =
      multiInfo p.toMeasure := by
  rw [toMeasure_prodPMF]
  have hmarg : (fun i : ι ↦ (p.map (fun z ↦ z i)).toMeasure) =
      fun i : ι ↦ p.toMeasure.map (Function.eval i) := by
    funext i; rw [← p.toMeasure_map (Function.eval i) (measurable_pi_apply i)]
  rw [hmarg, klDiv_pi_eq_multiInfo_add_sum]; simp

/-- Multi-information (total correlation) of a finite product PMF is always finite. -/
lemma multiInfo_pmf_ne_top {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF (∀ i : ι, α i)) : multiInfo p.toMeasure ≠ ⊤ := by
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  rw [← klDiv_prodPMF_eq_multiInfo p, klDiv_pmf_ne_top_iff]
  intro z hz; rw [PMF.mem_support_iff] at hz
  rw [PMF.mem_support_iff, ProbabilityTheory.prodPMF_apply, Finset.prod_ne_zero_iff]
  intro i _ h0; have hle := pmf_le_map p (fun w ↦ w i) z
  rw [h0, nonpos_iff_eq_zero] at hle; exact hz hle

private lemma toReal_multiInfo_restrict_eq_tc [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF (Fin L → X)) (A : Finset (Fin L)) :
    (multiInfo (q.map A.restrict).toMeasure).toReal = pmfTotalCorrelationReal q A := by
  have hmeas : Measurable (A.restrict : (Fin L → X) → (↥A → X)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [toReal_multiInfo_eq_totalCorrelationReal, totalCorrelationReal_def,
    pmfTotalCorrelationReal_def, totalCorrelationReal_def, subsetEntropyReal_univ,
    subsetEntropyReal_eq_shannonEntropyReal, ← PMF.toMeasure_map A.restrict q hmeas]
  congr 1
  have hmarg : ∀ i : ↥A,
      shannonEntropyReal ((q.toMeasure.map A.restrict).map (fun z ↦ z i)) =
        shannonEntropyReal (q.toMeasure.map (fun x ↦ x i.1)) := fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) hmeas]; rfl
  simp_rw [hmarg]
  exact Finset.sum_bij (fun (i : ↥A) _ ↦ i.1) (fun i _ ↦ i.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Single-batch KL equals multi-information**: conditioned on already revealed tokens
$X_{I^c} = x_{I^c}$, the KL divergence between the true joint conditional distribution
$p_{X_S \mid X_{I^c}}(\cdot \mid x_{I^c})$ and the product of conditional marginals
$\prod_{i \in S} p_{X_i \mid X_{I^c}}(\cdot \mid x_{I^c})$ equals the multi-information of
$p_{X_S \mid X_{I^c}}(\cdot \mid x_{I^c})$. -/
theorem single_batch_klDiv_eq_multiInfo [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    (S : Finset (Fin L)) (hSI : S ⊆ I) :
    let pCond : PMF (↥I → X) := (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict
    let pCondS : PMF (↥S → X) := pCond.map (fun z (i : ↥S) ↦ z ⟨i.1, hSI i.2⟩)
    let qProdS : PMF (↥S → X) := ProbabilityTheory.prodPMF (fun i : ↥S ↦ pCondS.map (fun z ↦ z i))
    klDiv pCondS.toMeasure qProdS.toMeasure = multiInfo pCondS.toMeasure := by
  intro _ pCondS qProdS
  exact klDiv_prodPMF_eq_multiInfo pCondS

/-- Real-valued version of `single_batch_klDiv_eq_multiInfo`. -/
theorem toReal_single_batch_klDiv_eq_multiInfo [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    (S : Finset (Fin L)) (hSI : S ⊆ I) :
    let pCond : PMF (↥I → X) := (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx).map I.restrict
    let pCondS : PMF (↥S → X) := pCond.map (fun z (i : ↥S) ↦ z ⟨i.1, hSI i.2⟩)
    let qProdS : PMF (↥S → X) := ProbabilityTheory.prodPMF (fun i : ↥S ↦ pCondS.map (fun z ↦ z i))
    (klDiv pCondS.toMeasure qProdS.toMeasure).toReal = (multiInfo pCondS.toMeasure).toReal := by
  intro _ _ _
  exact congrArg ENNReal.toReal (single_batch_klDiv_eq_multiInfo pData I x_Ic hx S hSI)

/-- **Single-batch KL equals conditional total correlation** (`ℝ` form): conditioned on already
revealed tokens $X_{I^c} = x_{I^c}$, the real-valued KL divergence between
$p_{X_S \mid X_{I^c}}(\cdot \mid x_{I^c})$ and
$\prod_{i \in S} p_{X_i \mid X_{I^c}}(\cdot \mid x_{I^c})$ equals
$\mathrm{TC}(p_{X_S \mid X_{I^c}}(\cdot \mid x_{I^c}))$. -/
theorem toReal_single_batch_klDiv_eq_tc [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    (S : Finset (Fin L)) (hSI : S ⊆ I) :
    let q : PMF (Fin L → X) := pData.fiberCond (Finset.univ \ I).restrict x_Ic hx
    let pCond : PMF (↥I → X) := q.map I.restrict
    let pCondS : PMF (↥S → X) := pCond.map (fun z (i : ↥S) ↦ z ⟨i.1, hSI i.2⟩)
    let qProdS : PMF (↥S → X) := ProbabilityTheory.prodPMF (fun i : ↥S ↦ pCondS.map (fun z ↦ z i))
    (klDiv pCondS.toMeasure qProdS.toMeasure).toReal = pmfTotalCorrelationReal q S := by
  intro q pCond pCondS qProdS
  have hcomp : pCondS = q.map S.restrict := by
    dsimp only [pCondS, pCond]; rw [PMF.map_comp]; rfl
  rw [toReal_single_batch_klDiv_eq_multiInfo pData I x_Ic hx S hSI]
  change (multiInfo pCondS.toMeasure).toReal = pmfTotalCorrelationReal q S
  rw [hcomp, toReal_multiInfo_restrict_eq_tc q S]

/-- **Single-batch KL equals conditional total correlation** (`ℝ≥0∞` form): conditioned on already
revealed tokens $X_{I^c} = x_{I^c}$, the KL divergence between
$p_{X_S \mid X_{I^c}}(\cdot \mid x_{I^c})$ and
$\prod_{i \in S} p_{X_i \mid X_{I^c}}(\cdot \mid x_{I^c})$ equals
$\mathrm{ofReal}(\mathrm{TC}(p_{X_S \mid X_{I^c}}(\cdot \mid x_{I^c})))$. -/
theorem single_batch_klDiv_eq_tc [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L))
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0)
    (S : Finset (Fin L)) (hSI : S ⊆ I) :
    let q : PMF (Fin L → X) := pData.fiberCond (Finset.univ \ I).restrict x_Ic hx
    let pCond : PMF (↥I → X) := q.map I.restrict
    let pCondS : PMF (↥S → X) := pCond.map (fun z (i : ↥S) ↦ z ⟨i.1, hSI i.2⟩)
    let qProdS : PMF (↥S → X) := ProbabilityTheory.prodPMF (fun i : ↥S ↦ pCondS.map (fun z ↦ z i))
    klDiv pCondS.toMeasure qProdS.toMeasure = ENNReal.ofReal (pmfTotalCorrelationReal q S) := by
  intro q pCond pCondS qProdS
  have h1 := single_batch_klDiv_eq_multiInfo pData I x_Ic hx S hSI
  have h2 := toReal_single_batch_klDiv_eq_multiInfo pData I x_Ic hx S hSI
  have h3 := toReal_single_batch_klDiv_eq_tc pData I x_Ic hx S hSI
  dsimp only at h1 h2 h3
  change klDiv pCondS.toMeasure qProdS.toMeasure = multiInfo pCondS.toMeasure at h1
  change (klDiv pCondS.toMeasure qProdS.toMeasure).toReal =
    (multiInfo pCondS.toMeasure).toReal at h2
  change (klDiv pCondS.toMeasure qProdS.toMeasure).toReal = pmfTotalCorrelationReal q S at h3
  rw [h1, ← ENNReal.ofReal_toReal (multiInfo_pmf_ne_top pCondS), ← h2, h3]

end SingleBatchKL

end Papers.arxiv_2602_20126
