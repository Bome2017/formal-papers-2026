module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Rui Rao, "On the $\ell$-th
   largest degree of an intersecting family", arXiv:2602.01692,
   https://arxiv.org/abs/2602.01692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Papers.arxiv_2602_01692.Defs

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Open Questions, Finite Designs, and Extremal Counterexamples for Intersecting Degrees

This module formalizes the concluding open problems, underlying finite block designs (certified via
`Finset.IsBIBD`, `Finset.IsSymmetricBIBD`, and `SteinerTriple.fanoBlocks`), concrete extremal
counterexamples at $n = 2k + 2$ for $k \in \{4, 5, 7\}$, and the infinite odd-$k$ threshold
construction at $n = 2k + 1$ for `arXiv:2602.01692` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_01692.QuestionFiveOneAt`, `Papers.arxiv_2602_01692.QuestionFiveOne`,
  `Papers.arxiv_2602_01692.QuestionFiveOneThree`: additive-margin problem asking whether there
  exists $M \in \mathbb{N}$ (and specifically $M = 3$) such that $d_{k+2}(\mathcal{F}) \le
  \binom{n-2}{k-2}$ holds for every $k$-uniform intersecting family on $[n]$ with $n \ge 2k + M$.
- `Papers.arxiv_2602_01692.QuestionFiveFiveAt`, `Papers.arxiv_2602_01692.QuestionFiveFive`:
  unified linear-threshold problem asking whether there exists $C > 0$ such that
  $d_{\ell+1}(\mathcal{F}) \le \binom{n-2}{k-2} + \binom{n-\ell-1}{k-\ell}$ holds whenever
  $4 \le \ell \le k$ and $n > C k$.
- `Papers.arxiv_2602_01692.designSixThreeTwo`,
  `Papers.arxiv_2602_01692.isBIBD_designSixThreeTwo`,
  `Papers.arxiv_2602_01692.isBIBD_fanoBlocks`,
  `Papers.arxiv_2602_01692.isSymmetricBIBD_fanoBlocks`: explicit $2$-$(6, 3, 2)$ block design on
  `Fin 6` certified as `Finset.IsBIBD 6 3 2` and bridges for canonical `SteinerTriple.fanoBlocks`
  ($S(2, 3, 7)$ as `Finset.IsSymmetricBIBD 7 3 1`).
- `Papers.arxiv_2602_01692.counterexampleTenFour`,
  `Papers.arxiv_2602_01692.counterexampleTwelveFive`,
  `Papers.arxiv_2602_01692.counterexampleSixteenSevenG`,
  `Papers.arxiv_2602_01692.counterexampleSixteenSeven`: $k$-uniform intersecting families at
  $(k, n) \in \{(4, 10), (5, 12), (7, 16)\}$ achieving $d_{k+2}(\mathcal{F}) = 30 > 28$,
  $125 > 120$, and $2023 > 2002$.
- `Papers.arxiv_2602_01692.oddThresholdFamily`,
  `Papers.arxiv_2602_01692.choose_lt_nthLargestDegree_oddThresholdFamily`,
  `Papers.arxiv_2602_01692.not_questionFiveOneAt_two`,
  `Papers.arxiv_2602_01692.not_questionFiveOneAt_one`,
  `Papers.arxiv_2602_01692.not_questionFiveOneAt_zero`: infinite odd-$k$ family at $n = 2k + 1$
  exceeding $\binom{n-2}{k-2}$ at degree rank $k + 2$, and refutation of $M \in \{0, 1, 2\}$.

## Source correspondence

From `main.tex` (`arXiv:2602.01692`):

-  (lines 792–798): `QuestionFiveOneAt`, `QuestionFiveOne`,
  `QuestionFiveOneThree`, `not_questionFiveOneAt_two`, `not_questionFiveOneAt_one`,
  `not_questionFiveOneAt_zero`.
-  (lines 810–817): `designSixThreeTwo`, `isBIBD_designSixThreeTwo`,
  `counterexampleTenFour`, `sized_counterexampleTenFour`, `intersecting_counterexampleTenFour`,
  `nthLargestDegree_counterexampleTenFour`, `choose_lt_nthLargestDegree_counterexampleTenFour`.
-  (lines 819–821): `isBIBD_fanoBlocks`, `isSymmetricBIBD_fanoBlocks`,
  `counterexampleTwelveFive`, `sized_counterexampleTwelveFive`,
  `intersecting_counterexampleTwelveFive`, `nthLargestDegree_counterexampleTwelveFive`,
  `choose_lt_nthLargestDegree_counterexampleTwelveFive`.
-  (lines 824–828): `counterexampleSixteenSevenG`,
  `counterexampleSixteenSeven`, `sized_counterexampleSixteenSeven`,
  `intersecting_counterexampleSixteenSeven`, `nthLargestDegree_counterexampleSixteenSeven`,
  `choose_lt_nthLargestDegree_counterexampleSixteenSeven`.
- Odd-$k$ construction for $n = 2k + 1$ (line 830): `oddThresholdFamily`,
  `sized_oddThresholdFamily`, `intersecting_oddThresholdFamily`,
  `choose_lt_nthLargestDegree_oddThresholdFamily`.
-  (lines 848–854): `QuestionFiveFiveAt`, `QuestionFiveFive`.

## Formalization notes

None.
-/

public section

open Finset
open scoped FinsetFamily

namespace Papers.arxiv_2602_01692

/-! ### 1. Open questions on $(k + 2)$-th and $(\ell + 1)$-th largest degrees -/

section OpenQuestions

/-- Predicate asserting that the additive margin $M \in \mathbb{N}$ suffices for the $(k + 2)$-th
largest degree bound: for every $k, n \in \mathbb{N}$ with $2k + M \le n$, every $k$-uniform
intersecting family $\mathcal{F} \subseteq \binom{[n]}{k}$ satisfies
$d_{k+2}(\mathcal{F}) \le \binom{n-2}{k-2}$. -/
@[expose] def QuestionFiveOneAt (M : ℕ) : Prop :=
  ∀ ⦃k n : ℕ⦄, 2 * k + M ≤ n →
    ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).Intersecting →
      nthLargestDegree ℱ (k + 2) ≤ binom (n - 2) ((k : ℤ) - 2)

/-- Definitional unfolding of `QuestionFiveOneAt`. -/
theorem questionFiveOneAt_def (M : ℕ) :
    QuestionFiveOneAt M =
      (∀ ⦃k n : ℕ⦄, 2 * k + M ≤ n →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          (ℱ : Set (Finset (Fin n))).Intersecting →
          nthLargestDegree ℱ (k + 2) ≤ binom (n - 2) ((k : ℤ) - 2)) := rfl

@[simp, grind =]
theorem questionFiveOneAt_iff {M : ℕ} :
    QuestionFiveOneAt M ↔
      ∀ ⦃k n : ℕ⦄, 2 * k + M ≤ n →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          (ℱ : Set (Finset (Fin n))).Intersecting →
          nthLargestDegree ℱ (k + 2) ≤ binom (n - 2) ((k : ℤ) - 2) := Iff.rfl

/-- Monotonicity of `QuestionFiveOneAt` with respect to the additive threshold `M`. -/
theorem QuestionFiveOneAt.mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (hM₁ : QuestionFiveOneAt M₁) :
    QuestionFiveOneAt M₂ :=
  fun _ _ hn _ hsz hint ↦ hM₁ (by omega) hsz hint

/-- Open existence question asking whether some constant $M \in \mathbb{N}$ makes
$d_{k+2}(\mathcal{F}) \le \binom{n-2}{k-2}$ hold for all $n \ge 2k + M$ and all $k$-uniform
intersecting families $\mathcal{F} \subseteq \binom{[n]}{k}$. -/
@[expose] def QuestionFiveOne : Prop :=
  ∃ M : ℕ, QuestionFiveOneAt M

/-- Definitional unfolding of `QuestionFiveOne`. -/
theorem questionFiveOne_def :
    QuestionFiveOne = (∃ M : ℕ, QuestionFiveOneAt M) := rfl

@[simp, grind =]
theorem questionFiveOne_iff :
    QuestionFiveOne ↔ ∃ M : ℕ, QuestionFiveOneAt M := Iff.rfl

/-- Sharp $M = 3$ specialization asking whether $n \ge 2k + 3$ already implies
$d_{k+2}(\mathcal{F}) \le \binom{n-2}{k-2}$ for every $k$-uniform intersecting family
$\mathcal{F} \subseteq \binom{[n]}{k}$. -/
@[expose] def QuestionFiveOneThree : Prop :=
  QuestionFiveOneAt 3

/-- Definitional unfolding of `QuestionFiveOneThree`. -/
theorem questionFiveOneThree_def :
    QuestionFiveOneThree = QuestionFiveOneAt 3 := rfl

@[simp, grind =]
theorem questionFiveOneThree_iff :
    QuestionFiveOneThree ↔ QuestionFiveOneAt 3 := Iff.rfl

/-- `QuestionFiveOneThree` implies the existential statement `QuestionFiveOne`. -/
theorem QuestionFiveOneThree.questionFiveOne (h : QuestionFiveOneThree) : QuestionFiveOne :=
  ⟨3, h⟩

/-- Predicate asserting that the linear multiplier $C \in \mathbb{R}$ suffices for the unified
$(\ell + 1)$-th largest degree bound: for all $4 \le \ell \le k$ and $n > C k$, every $k$-uniform
intersecting family $\mathcal{F} \subseteq \binom{[n]}{k}$ satisfies
$d_{\ell+1}(\mathcal{F}) \le \binom{n-2}{k-2} + \binom{n-\ell-1}{k-\ell}$. -/
@[expose] def QuestionFiveFiveAt (C : ℝ) : Prop :=
  ∀ ⦃k ℓ n : ℕ⦄, 4 ≤ ℓ → ℓ ≤ k → C * (k : ℝ) < (n : ℝ) →
    ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
      (ℱ : Set (Finset (Fin n))).Sized k →
      (ℱ : Set (Finset (Fin n))).Intersecting →
      nthLargestDegree ℱ (ℓ + 1) ≤ (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)

/-- Definitional unfolding of `QuestionFiveFiveAt`. -/
theorem questionFiveFiveAt_def (C : ℝ) :
    QuestionFiveFiveAt C =
      (∀ ⦃k ℓ n : ℕ⦄, 4 ≤ ℓ → ℓ ≤ k → C * (k : ℝ) < (n : ℝ) →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          (ℱ : Set (Finset (Fin n))).Intersecting →
          nthLargestDegree ℱ (ℓ + 1) ≤
            (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)) := rfl

@[simp, grind =]
theorem questionFiveFiveAt_iff {C : ℝ} :
    QuestionFiveFiveAt C ↔
      ∀ ⦃k ℓ n : ℕ⦄, 4 ≤ ℓ → ℓ ≤ k → C * (k : ℝ) < (n : ℝ) →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          (ℱ : Set (Finset (Fin n))).Intersecting →
          nthLargestDegree ℱ (ℓ + 1) ≤
            (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) := Iff.rfl

/-- Monotonicity of `QuestionFiveFiveAt` with respect to the linear multiplier `C`. -/
theorem QuestionFiveFiveAt.mono {C₁ C₂ : ℝ} (h : C₁ ≤ C₂) (hC₁ : QuestionFiveFiveAt C₁) :
    QuestionFiveFiveAt C₂ := by
  intro k ℓ n h4 hℓk hn ℱ hsz hint
  have hle : C₁ * (k : ℝ) ≤ C₂ * (k : ℝ) :=
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)
  exact hC₁ h4 hℓk (hle.trans_lt hn) hsz hint

/-- Open existence question asking whether some absolute constant $C > 0$ makes the Hilton–Milner
degree bound $d_{\ell+1}(\mathcal{F}) \le \binom{n-2}{k-2} + \binom{n-\ell-1}{k-\ell}$ hold for all
$4 \le \ell \le k$, all $n > C k$, and all $k$-uniform intersecting families
$\mathcal{F} \subseteq \binom{[n]}{k}$. -/
@[expose] def QuestionFiveFive : Prop :=
  ∃ C : ℝ, 0 < C ∧ QuestionFiveFiveAt C

/-- Definitional unfolding of `QuestionFiveFive`. -/
theorem questionFiveFive_def :
    QuestionFiveFive = (∃ C : ℝ, 0 < C ∧ QuestionFiveFiveAt C) := rfl

@[simp, grind =]
theorem questionFiveFive_iff :
    QuestionFiveFive ↔ ∃ C : ℝ, 0 < C ∧ QuestionFiveFiveAt C := Iff.rfl

end OpenQuestions

/-! ### 2. Prefix embeddings, disjoint-split subset counting, and finite block designs -/

section DesignsAndSplitHelpers

/-- Canonical order-preserving embedding of `Fin m` into the initial segment of `Fin n` for
`m ≤ n`. -/
@[expose] def finPrefixEmb {m n : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n :=
  ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩

/-- Definitional unfolding of `finPrefixEmb`. -/
theorem finPrefixEmb_def {m n : ℕ} (hmn : m ≤ n) :
    finPrefixEmb hmn = ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩ := rfl

@[simp, grind =]
theorem val_finPrefixEmb {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (finPrefixEmb hmn i).val = i.val := rfl

private lemma subset_finInitialSegment_map_finPrefixEmb {m n : ℕ} (hmn : m ≤ n)
    (B : Finset (Fin m)) :
    B.map (finPrefixEmb hmn) ⊆ finInitialSegment n m := by
  intro x hx
  rcases mem_map.mp hx with ⟨i, _, rfl⟩
  exact mem_finInitialSegment.mpr i.isLt

private lemma map_finPrefixEmb_univ {m n : ℕ} (hmn : m ≤ n) :
    (univ : Finset (Fin m)).map (finPrefixEmb hmn) = finInitialSegment n m := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_finInitialSegment]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩

private lemma map_finPrefixEmb_erase_univ {m n : ℕ} (hmn : m ≤ n) (v₀ : Fin m) :
    ((univ : Finset (Fin m)).erase v₀).map (finPrefixEmb hmn) =
      (finInitialSegment n m).erase (finPrefixEmb hmn v₀) := by
  rw [map_erase, map_finPrefixEmb_univ]

private lemma card_filter_powersetCard_map {α β : Type*} (e : α ↪ β) (U₀ : Finset α) (s : ℕ)
    (Q : Finset β → Prop) [DecidablePred Q] :
    #{X ∈ (U₀.map e).powersetCard s | Q X} =
      #{X₀ ∈ U₀.powersetCard s | Q (X₀.map e)} := by
  rw [powersetCard_map, card_filter, card_filter, sum_map]
  rfl

private lemma card_filter_powersetCard_succ_mem {α : Type*} [DecidableEq α] {P : Finset α} {v : α}
    (hv : v ∈ P) (k : ℕ) (Q : Finset α → Prop) [DecidablePred Q] :
    #{A ∈ P.powersetCard (k + 1) | Q A ∧ v ∈ A} =
      #{A' ∈ (P.erase v).powersetCard k | Q (insert v A')} := by
  refine card_nbij' (fun A ↦ A.erase v) (fun A' ↦ insert v A') ?_ ?_ ?_ ?_
  · intro A hA
    rcases mem_filter.mp (mem_coe.mp hA) with ⟨hApow, hQA, hvA⟩
    rcases mem_powersetCard.mp hApow with ⟨hAsub, hAc⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨erase_subset_erase v hAsub, by rw [card_erase_of_mem hvA, hAc]; omega⟩, ?_⟩)
    rwa [insert_erase hvA]
  · intro A' hA'
    rcases mem_filter.mp (mem_coe.mp hA') with ⟨hA'k, hQA'⟩
    rcases mem_powersetCard.mp hA'k with ⟨hA'sub, hA'c⟩
    have hvnot : v ∉ A' := fun hm ↦ (mem_erase.mp (hA'sub hm)).1 rfl
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hv, hA'sub.trans (erase_subset v P)⟩,
        by rw [card_insert_of_notMem hvnot, hA'c]⟩, hQA', mem_insert_self v A'⟩)
  · intro A hA; exact insert_erase (mem_filter.mp (mem_coe.mp hA)).2.2
  · intro A' hA'
    have hsub := (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hA')).1).1
    exact erase_insert (fun hm ↦ (mem_erase.mp (hsub hm)).1 rfl)

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α] {P : Finset α} {v : α}
    (hv : v ∈ P) (k : ℕ) :
    #{A ∈ P.powersetCard (k + 1) | v ∈ A} = (#P - 1).choose k := by
  simpa [card_erase_of_mem hv] using card_filter_powersetCard_succ_mem hv k (fun _ ↦ True)

private lemma elemDegree_filter_powersetCard_succ {α : Type*} [DecidableEq α] [Fintype α]
    (k : ℕ) (Q : Finset α → Prop) [DecidablePred Q] (v : α) :
    #{A ∈ (univ : Finset α).powersetCard (k + 1) | Q A ∧ v ∈ A} =
      #{A' ∈ ((univ : Finset α).erase v).powersetCard k | Q (insert v A')} :=
  card_filter_powersetCard_succ_mem (mem_univ v) k Q

private lemma card_filter_powersetCard_union_card_right {α : Type*} [DecidableEq α]
    {U₁ U₂ : Finset α} (hdisj : Disjoint U₁ U₂) (r : ℕ)
    (P : Finset α → ℕ → Prop) [∀ X, DecidablePred (P X)] :
    #{A ∈ (U₁ ∪ U₂).powersetCard r | P (A ∩ U₁) #(A ∩ U₂)} =
      ∑ s ∈ range (r + 1), #{X ∈ U₁.powersetCard s | P X (r - s)} * (#U₂).choose (r - s) := by
  set S := {A ∈ (U₁ ∪ U₂).powersetCard r | P (A ∩ U₁) #(A ∩ U₂)}
  have hmaps : ∀ A ∈ S, #(A ∩ U₁) ∈ range (r + 1) := fun A hA ↦
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.mp (mem_filter.mp hA).1).2))
  have hinter : ∀ {X Y : Finset α}, X ⊆ U₁ → Y ⊆ U₂ →
      (X ∪ Y) ∩ U₁ = X ∧ (X ∪ Y) ∩ U₂ = Y := fun {X Y} hX hY ↦
    ⟨by rw [union_inter_distrib_right, inter_eq_left.mpr hX,
          disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hY), union_empty],
     by rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hX),
          inter_eq_left.mpr hY, empty_union]⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [← card_powersetCard (r - s) U₂, ← card_product]
  refine card_nbij' (fun A ↦ (A ∩ U₁, A ∩ U₂)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro A hA
    rcases mem_filter.mp (mem_coe.mp hA) with ⟨hAS, hAs⟩
    rcases mem_filter.mp hAS with ⟨hApow, hPA⟩
    rcases mem_powersetCard.mp hApow with ⟨hAsub, hAcard⟩
    have hunion : (A ∩ U₁) ∪ (A ∩ U₂) = A := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hAsub]
    have hd : Disjoint (A ∩ U₁) (A ∩ U₂) := hdisj.mono inter_subset_right inter_subset_right
    have hcard₂ : #(A ∩ U₂) = r - s := by
      have := card_union_of_disjoint hd
      rw [hunion, hAcard, hAs] at this; omega
    exact mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right, hAs⟩, hcard₂ ▸ hPA⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, hcard₂⟩⟩)
  · intro p hp
    rcases mem_product.mp (mem_coe.mp hp) with ⟨hp₁, hp₂⟩
    rcases mem_filter.mp hp₁ with ⟨hXpow, hPX⟩
    rcases mem_powersetCard.mp hXpow with ⟨hXsub, hXcard⟩
    rcases mem_powersetCard.mp hp₂ with ⟨hYsub, hYcard⟩
    have hdXY : Disjoint p.1 p.2 := hdisj.mono hXsub hYsub
    obtain ⟨hi₁, hi₂⟩ := hinter hXsub hYsub
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset_union hXsub hYsub,
        by rw [card_union_of_disjoint hdXY, hXcard, hYcard]; omega⟩,
      by rwa [hi₁, hi₂, hYcard]⟩, by rw [hi₁, hXcard]⟩)
  · intro A hA
    have hAsub := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hA)).1).1).1
    dsimp only; rw [← inter_union_distrib_left, inter_eq_left.mpr hAsub]
  · intro p hp
    rcases mem_product.mp (mem_coe.mp hp) with ⟨hp₁, hp₂⟩
    obtain ⟨hi₁, hi₂⟩ := hinter (mem_powersetCard.mp (mem_filter.mp hp₁).1).1
      (mem_powersetCard.mp hp₂).1
    exact Prod.ext hi₁ hi₂

private lemma card_elemDegree_of_mem_prefix {α : Type*} [DecidableEq α] [Fintype α]
    {P : Finset α} {v : α} (hv : v ∈ P) (k : ℕ)
    (Q : Finset α → Prop) [DecidablePred Q]
    (hQ : ∀ A B : Finset α, A ∩ P = B ∩ P → (Q A ↔ Q B)) :
    #{A ∈ (univ : Finset α).powersetCard (k + 1) | Q A ∧ v ∈ A} =
      ∑ r ∈ range (k + 1),
        #{W ∈ (P.erase v).powersetCard r | Q (insert v W)} *
          (#((univ : Finset α) \ P)).choose (k - r) := by
  rw [elemDegree_filter_powersetCard_succ k Q v]
  have hunion : (P.erase v) ∪ ((univ : Finset α) \ P) = (univ : Finset α).erase v := by
    ext x; simp only [mem_union, mem_erase, mem_sdiff, mem_univ, and_true, true_and]
    by_cases hxP : x ∈ P <;> by_cases hxv : x = v <;> subst_vars <;> tauto
  have hdisj : Disjoint (P.erase v) ((univ : Finset α) \ P) :=
    disjoint_sdiff_self_right.mono_left (erase_subset v P)
  rw [← hunion, ← card_filter_powersetCard_union_card_right hdisj k (fun W _ ↦ Q (insert v W))]
  refine congrArg card (filter_congr fun A' hA' ↦ hQ _ _ ?_)
  have hA'v : v ∉ A' := fun hm ↦
    (mem_union.mp ((mem_powersetCard.mp hA').1 hm)).elim
      (fun h1 ↦ (mem_erase.mp h1).1 rfl) (fun h2 ↦ (mem_sdiff.mp h2).2 hv)
  ext x; simp only [mem_inter, mem_insert, mem_erase]
  by_cases hxv : x = v <;> subst_vars <;> tauto

private lemma card_elemDegree_of_notMem_prefix {α : Type*} [DecidableEq α] [Fintype α]
    {P : Finset α} {v : α} (hv : v ∉ P) (k : ℕ)
    (Q : Finset α → Prop) [DecidablePred Q]
    (hQ : ∀ A B : Finset α, A ∩ P = B ∩ P → (Q A ↔ Q B)) :
    #{A ∈ (univ : Finset α).powersetCard (k + 1) | Q A ∧ v ∈ A} =
      ∑ r ∈ range (k + 1),
        #{W ∈ P.powersetCard r | Q W} *
          (#(((univ : Finset α) \ P).erase v)).choose (k - r) := by
  rw [elemDegree_filter_powersetCard_succ k Q v]
  have hunion : P ∪ (((univ : Finset α) \ P).erase v) = (univ : Finset α).erase v := by
    ext x; simp only [mem_union, mem_erase, mem_sdiff, mem_univ, and_true, true_and]
    by_cases hxP : x ∈ P <;> by_cases hxv : x = v <;> subst_vars <;> tauto
  have hdisj : Disjoint P (((univ : Finset α) \ P).erase v) :=
    disjoint_sdiff_self_right.mono_right (erase_subset v _)
  rw [← hunion, ← card_filter_powersetCard_union_card_right hdisj k (fun W _ ↦ Q W)]
  refine congrArg card (filter_congr fun A' _ ↦ hQ _ _ ?_)
  ext x; simp only [mem_inter, mem_insert]
  by_cases hxv : x = v <;> subst_vars <;> tauto

private lemma antitone_of_two_step {n m a b : ℕ} {f : Fin n → ℕ} (hab : b ≤ a)
    (h1 : ∀ v : Fin n, v.val < m → f v = a) (h2 : ∀ v : Fin n, m ≤ v.val → f v = b) :
    Antitone f := by
  intro i j hij
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · rw [h1 i hi, h1 j hj]
  · rw [h1 i hi, h2 j (Nat.le_of_not_lt hj)]; exact hab
  · exfalso; have : i.val ≤ j.val := hij; omega
  · rw [h2 i (Nat.le_of_not_lt hi), h2 j (Nat.le_of_not_lt hj)]

/-- Explicit $2$-$(6, 3, 2)$ block design on `Fin 6`, formed by the $5$ blocks
$\{5, i, i + 1 \bmod 5\}$ and the $5$ blocks $\{i, i + 2 \bmod 5, i + 3 \bmod 5\}$ for
$i \in \mathrm{Fin}\, 5$. -/
@[expose] def designSixThreeTwo : Finset (Finset (Fin 6)) :=
  let e := finPrefixEmb (by decide : 5 ≤ 6)
  ((univ : Finset (Fin 5)).image fun i ↦ ({5, e i, e (i + 1)} : Finset (Fin 6))) ∪
    ((univ : Finset (Fin 5)).image fun i ↦ ({e i, e (i + 2), e (i + 3)} : Finset (Fin 6)))

/-- Definitional unfolding of `designSixThreeTwo`. -/
theorem designSixThreeTwo_def :
    designSixThreeTwo =
      let e := finPrefixEmb (by decide : 5 ≤ 6)
      ((univ : Finset (Fin 5)).image fun i ↦ ({5, e i, e (i + 1)} : Finset (Fin 6))) ∪
        ((univ : Finset (Fin 5)).image fun i ↦
          ({e i, e (i + 2), e (i + 3)} : Finset (Fin 6))) := rfl

/-- `designSixThreeTwo` is a balanced incomplete block design `Finset.IsBIBD 6 3 2`. -/
theorem isBIBD_designSixThreeTwo : designSixThreeTwo.IsBIBD 6 3 2 := by
  rw [isBIBD_iff]
  refine ⟨Fintype.card_fin 6, by decide, ?_, ?_⟩
  · intro B hB
    rcases mem_union.mp hB with h1 | h2
    · rcases mem_image.mp h1 with ⟨i, _, rfl⟩; revert i; decide
    · rcases mem_image.mp h2 with ⟨i, _, rfl⟩; revert i; decide
  · have hpair : ∀ x y : Fin 6, x < y →
        #{B ∈ designSixThreeTwo | ({x, y} : Finset (Fin 6)) ⊆ B} = 2 := by decide
    intro P hP
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hP
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hpair x y hlt
    · rw [pair_comm]; exact hpair y x hgt

/-- `designSixThreeTwo` consists of exactly $10$ blocks. -/
theorem card_designSixThreeTwo : #designSixThreeTwo = 10 := by decide

/-- Every block of `designSixThreeTwo` has cardinality $3$. -/
theorem sized_designSixThreeTwo : (designSixThreeTwo : Set (Finset (Fin 6))).Sized 3 :=
  fun _ hB ↦ isBIBD_designSixThreeTwo.card_block hB

/-- Replication number of `designSixThreeTwo`: every element of `Fin 6` lies in exactly $5$
blocks. -/
theorem replication_designSixThreeTwo :
    ∀ x : Fin 6, #{B ∈ designSixThreeTwo | x ∈ B} = 5 := by
  intro x
  have h := isBIBD_designSixThreeTwo.card_filter_mem_mul_eq (by decide : 1 ≤ 2) x
  have h1 : (3 - 1).choose (2 - 1) = 2 := by decide
  have h2 : 2 * (6 - 1).choose (2 - 1) = 10 := by decide
  rw [h1, h2] at h
  omega

/-- `designSixThreeTwo` is an intersecting family: no two complementary $3$-subsets of `Fin 6`
both belong to `designSixThreeTwo`. -/
theorem intersecting_designSixThreeTwo :
    (designSixThreeTwo : Set (Finset (Fin 6))).Intersecting := by
  intro A hA B hB
  rcases mem_union.mp hA with hA1 | hA2 <;> rcases mem_union.mp hB with hB1 | hB2
  · rcases mem_image.mp hA1 with ⟨i, _, rfl⟩
    rcases mem_image.mp hB1 with ⟨j, _, rfl⟩; revert i j; decide
  · rcases mem_image.mp hA1 with ⟨i, _, rfl⟩
    rcases mem_image.mp hB2 with ⟨j, _, rfl⟩; revert i j; decide
  · rcases mem_image.mp hA2 with ⟨i, _, rfl⟩
    rcases mem_image.mp hB1 with ⟨j, _, rfl⟩; revert i j; decide
  · rcases mem_image.mp hA2 with ⟨i, _, rfl⟩
    rcases mem_image.mp hB2 with ⟨j, _, rfl⟩; revert i j; decide

/-- Every subset of `Fin 6` of cardinality at least $4$ contains at least one block of
`designSixThreeTwo`. -/
theorem exists_subset_designSixThreeTwo_of_card_ge_four :
    ∀ Y : Finset (Fin 6), 4 ≤ #Y → ∃ B ∈ designSixThreeTwo, B ⊆ Y := by
  have havoid : ∀ x y : Fin 6, ∃ B ∈ designSixThreeTwo, x ∉ B ∧ y ∉ B := by decide
  intro Y hY
  have hc : #(univ \ Y) ≤ 2 := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ, Fintype.card_fin]; omega
  interval_cases hdiff : #(univ \ Y)
  · obtain ⟨B, hB, _⟩ := havoid 0 0
    have hempty : univ \ Y = ∅ := card_eq_zero.mp hdiff
    refine ⟨B, hB, fun z _ ↦ ?_⟩
    by_contra hzY
    exact notMem_empty z (hempty ▸ mem_sdiff.mpr ⟨mem_univ z, hzY⟩)
  · obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    obtain ⟨B, hB, hxB, _⟩ := havoid x x
    refine ⟨B, hB, fun z hzB ↦ ?_⟩
    by_contra hzY
    have hzx : z ∈ ({x} : Finset (Fin 6)) := hx ▸ mem_sdiff.mpr ⟨mem_univ z, hzY⟩
    exact hxB (mem_singleton.mp hzx ▸ hzB)
  · obtain ⟨x, y, _, hxy⟩ := card_eq_two.mp hdiff
    obtain ⟨B, hB, hxB, hyB⟩ := havoid x y
    refine ⟨B, hB, fun z hzB ↦ ?_⟩
    by_contra hzY
    have hzxy : z ∈ ({x, y} : Finset (Fin 6)) := hxy ▸ mem_sdiff.mpr ⟨mem_univ z, hzY⟩
    rcases mem_insert.mp hzxy with rfl | hzy
    · exact hxB hzB
    · exact hyB (mem_singleton.mp hzy ▸ hzB)

/-- Canonical `SteinerTriple.fanoBlocks` is a balanced incomplete block design
`Finset.IsBIBD 7 3 1`. -/
theorem isBIBD_fanoBlocks : SteinerTriple.fanoBlocks.IsBIBD 7 3 1 := by
  simpa [Fintype.card_fin] using SteinerTriple.isBIBD SteinerTriple.fanoBlocks

/-- Canonical `SteinerTriple.fanoBlocks` is a symmetric BIBD `Finset.IsSymmetricBIBD 7 3 1`. -/
theorem isSymmetricBIBD_fanoBlocks : SteinerTriple.fanoBlocks.IsSymmetricBIBD 7 3 1 :=
  isSymmetricBIBD_iff.mpr ⟨isBIBD_fanoBlocks, SteinerTriple.card_fanoBlocks⟩

/-- Every two lines of `SteinerTriple.fanoBlocks` intersect. -/
theorem intersecting_fanoBlocks :
    (SteinerTriple.fanoBlocks : Set (Finset (Fin 7))).Intersecting := by
  have := isBIBD_fanoBlocks.configurationIsBlockDesign
  intro A hA B hB hdisj
  by_cases heq : A = B
  · subst heq
    have hcard := SteinerTriple.card_of_mem hA
    rw [disjoint_self.mp hdisj, bot_eq_empty, card_empty] at hcard
    omega
  · have hc : Nat.card (Fin 7) = Nat.card SteinerTriple.fanoBlocks := by
      simp [SteinerTriple.card_fanoBlocks]
    have hne : (⟨A, hA⟩ : SteinerTriple.fanoBlocks) ≠ ⟨B, hB⟩ :=
      fun h ↦ heq (congrArg Subtype.val h)
    have hinter := Configuration.IsBlockDesign.blockInterCount_eq_of_card_eq (k := 3) (m := 1)
      hc (by simp) (by simp) (by decide) hne
    rw [blockInterCount_blockSubtype_eq_card_inter] at hinter
    change #(A ∩ B) = 1 at hinter
    have hzero := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hdisj)
    omega

end DesignsAndSplitHelpers

/-! ### 3. Extremal counterexample at $k = 4$, $n = 10$ -/

section CounterexampleTenFour

/-- The $4$-uniform family on `Fin 10` consisting of all $4$-subsets of the prefix
`finInitialSegment 10 6` together with all sets `insert b B'` where `B'` lifts a block of
`designSixThreeTwo` to `finInitialSegment 10 6` and `b` lies in the suffix `{6, 7, 8, 9}`. -/
@[expose] def counterexampleTenFour : Finset (Finset (Fin 10)) :=
  (finInitialSegment 10 6).powersetCard 4 ∪
    (designSixThreeTwo.biUnion fun B ↦
      (univ \ finInitialSegment 10 6).image fun b ↦
        insert b (B.map (finPrefixEmb (by decide : 6 ≤ 10))))

/-- Definitional unfolding of `counterexampleTenFour`. -/
theorem counterexampleTenFour_def :
    counterexampleTenFour =
      (finInitialSegment 10 6).powersetCard 4 ∪
        (designSixThreeTwo.biUnion fun B ↦
          (univ \ finInitialSegment 10 6).image fun b ↦
            insert b (B.map (finPrefixEmb (by decide : 6 ≤ 10)))) := rfl

private def tenFourPartB : Finset (Finset (Fin 10)) :=
  designSixThreeTwo.biUnion fun B ↦
    (univ \ finInitialSegment 10 6).image fun b ↦
      insert b (B.map (finPrefixEmb (by decide : 6 ≤ 10)))

private lemma disjoint_tenFour_parts :
    Disjoint ((finInitialSegment 10 6).powersetCard 4) tenFourPartB := by
  rw [disjoint_left]
  intro A hA₁ hA₂
  have hAsub : A ⊆ finInitialSegment 10 6 := (mem_powersetCard.mp hA₁).1
  rcases mem_biUnion.mp hA₂ with ⟨B, _, hAb⟩
  rcases mem_image.mp hAb with ⟨b, hb, rfl⟩
  exact (mem_sdiff.mp hb).2 (hAsub (mem_insert_self b _))

/-- `counterexampleTenFour` is $4$-uniform. -/
theorem sized_counterexampleTenFour :
    (counterexampleTenFour : Set (Finset (Fin 10))).Sized 4 := by
  intro A hA
  rcases mem_union.mp (mem_coe.mp hA) with hA₁ | hA₂
  · exact (mem_powersetCard.mp hA₁).2
  · rcases mem_biUnion.mp hA₂ with ⟨B, hB, hAb⟩
    rcases mem_image.mp hAb with ⟨b, hb, rfl⟩
    have hbnot : b ∉ B.map (finPrefixEmb (by decide : 6 ≤ 10)) := fun hm ↦
      (mem_sdiff.mp hb).2 (subset_finInitialSegment_map_finPrefixEmb _ B hm)
    rw [card_insert_of_notMem hbnot, card_map, sized_designSixThreeTwo hB]

/-- `counterexampleTenFour` is intersecting. -/
theorem intersecting_counterexampleTenFour :
    (counterexampleTenFour : Set (Finset (Fin 10))).Intersecting := by
  have hP₆ : #(finInitialSegment 10 6) = 6 := card_finInitialSegment_of_le (by decide)
  have hpigeon : ∀ {X Y : Finset (Fin 10)},
      X ⊆ finInitialSegment 10 6 → Y ⊆ finInitialSegment 10 6 → 7 ≤ #X + #Y → ¬ Disjoint X Y := by
    intro X Y hX hY hsum hdisj
    have hle : #(X ∪ Y) ≤ 6 := (card_le_card (union_subset hX hY)).trans_eq hP₆
    rw [card_union_of_disjoint hdisj] at hle; omega
  intro A₁ hA₁ A₂ hA₂ hdisj
  rcases mem_union.mp (mem_coe.mp hA₁) with h₁ | h₁ <;>
    rcases mem_union.mp (mem_coe.mp hA₂) with h₂ | h₂
  · rcases mem_powersetCard.mp h₁ with ⟨hA₁sub, hA₁c⟩
    rcases mem_powersetCard.mp h₂ with ⟨hA₂sub, hA₂c⟩
    exact hpigeon hA₁sub hA₂sub (by omega) hdisj
  · rcases mem_powersetCard.mp h₁ with ⟨hA₁sub, hA₁c⟩
    rcases mem_biUnion.mp h₂ with ⟨B₂, hB₂, hAb₂⟩
    rcases mem_image.mp hAb₂ with ⟨b₂, _, rfl⟩
    exact hpigeon hA₁sub (subset_finInitialSegment_map_finPrefixEmb _ B₂)
      (by rw [hA₁c, card_map, sized_designSixThreeTwo hB₂])
      (hdisj.mono_right (subset_insert b₂ _))
  · rcases mem_biUnion.mp h₁ with ⟨B₁, hB₁, hAb₁⟩
    rcases mem_image.mp hAb₁ with ⟨b₁, _, rfl⟩
    rcases mem_powersetCard.mp h₂ with ⟨hA₂sub, hA₂c⟩
    exact hpigeon (subset_finInitialSegment_map_finPrefixEmb _ B₁) hA₂sub
      (by rw [hA₂c, card_map, sized_designSixThreeTwo hB₁])
      (hdisj.mono_left (subset_insert b₁ _))
  · rcases mem_biUnion.mp h₁ with ⟨B₁, hB₁, hAb₁⟩
    rcases mem_image.mp hAb₁ with ⟨b₁, _, rfl⟩
    rcases mem_biUnion.mp h₂ with ⟨B₂, hB₂, hAb₂⟩
    rcases mem_image.mp hAb₂ with ⟨b₂, _, rfl⟩
    apply intersecting_designSixThreeTwo hB₁ hB₂
    rw [disjoint_left] at hdisj ⊢
    intro x hx₁ hx₂
    exact hdisj (mem_insert_of_mem (mem_map_of_mem _ hx₁))
      (mem_insert_of_mem (mem_map_of_mem _ hx₂))

private lemma injOn_tenFourPartB :
    Set.InjOn
      (fun p : Finset (Fin 6) × Fin 10 ↦
        insert p.2 (p.1.map (finPrefixEmb (by decide : 6 ≤ 10))))
      ((designSixThreeTwo ×ˢ (univ \ finInitialSegment 10 6) :
          Finset (Finset (Fin 6) × Fin 10)) : Set (Finset (Fin 6) × Fin 10)) := by
  intro ⟨B₁, b₁⟩ hp₁ ⟨B₂, b₂⟩ hp₂ heq
  dsimp only at heq
  rcases mem_product.mp (mem_coe.mp hp₁) with ⟨_, hb₁⟩
  have hb₁not : b₁ ∉ finInitialSegment 10 6 := (mem_sdiff.mp hb₁).2
  have hb_eq : b₁ = b₂ := by
    have hmem : b₁ ∈ insert b₂ (B₂.map (finPrefixEmb (by decide : 6 ≤ 10))) :=
      heq ▸ mem_insert_self b₁ _
    exact (mem_insert.mp hmem).resolve_right fun h ↦
      hb₁not (subset_finInitialSegment_map_finPrefixEmb _ B₂ h)
  subst hb_eq
  have h1 : (insert b₁ (B₁.map (finPrefixEmb (by decide : 6 ≤ 10)))).erase b₁ =
      B₁.map (finPrefixEmb (by decide : 6 ≤ 10)) :=
    erase_insert (fun hm ↦ hb₁not (subset_finInitialSegment_map_finPrefixEmb _ B₁ hm))
  have h2 : (insert b₁ (B₂.map (finPrefixEmb (by decide : 6 ≤ 10)))).erase b₁ =
      B₂.map (finPrefixEmb (by decide : 6 ≤ 10)) :=
    erase_insert (fun hm ↦ hb₁not (subset_finInitialSegment_map_finPrefixEmb _ B₂ hm))
  have hmap_eq : B₁.map (finPrefixEmb (by decide : 6 ≤ 10)) =
      B₂.map (finPrefixEmb (by decide : 6 ≤ 10)) := by rw [← h1, ← h2, heq]
  exact Prod.ext (map_injective _ hmap_eq) rfl

/-- Every prefix element $v \in \{0, \dots, 5\}$ has degree $30$ in `counterexampleTenFour`. -/
theorem elemDegree_counterexampleTenFour_of_lt (v : Fin 10) (hv : v.val < 6) :
    elemDegree counterexampleTenFour v = 30 := by
  have hvP : v ∈ finInitialSegment 10 6 := mem_finInitialSegment.mpr hv
  let v₀ : Fin 6 := ⟨v.val, hv⟩
  have hv_eq : finPrefixEmb (by decide : 6 ≤ 10) v₀ = v := Fin.ext rfl
  rw [elemDegree_def, counterexampleTenFour_def]
  change #{A ∈ (finInitialSegment 10 6).powersetCard 4 ∪ tenFourPartB | v ∈ A} = 30
  rw [filter_union, card_union_of_disjoint
    (disjoint_tenFour_parts.mono (filter_subset _ _) (filter_subset _ _)),
    card_powersetCard_filter_mem hvP 3, card_finInitialSegment_of_le (by decide : 6 ≤ 10)]
  have hcard₂ : #{A ∈ tenFourPartB | v ∈ A} = 20 := by
    set S₄ := (univ : Finset (Fin 10)) \ finInitialSegment 10 6
    have himg : {A ∈ tenFourPartB | v ∈ A} =
        (({B ∈ designSixThreeTwo | v₀ ∈ B} ×ˢ S₄).image
          fun p ↦ insert p.2 (p.1.map (finPrefixEmb (by decide : 6 ≤ 10)))) := by
      ext A; simp only [tenFourPartB, S₄, mem_filter, mem_biUnion, mem_image, mem_product]
      constructor
      · rintro ⟨⟨B, hB, b, hb, rfl⟩, hvA⟩
        have hvb : v ≠ b := fun h ↦ (mem_sdiff.mp hb).2 (h ▸ hvP)
        have hvmap := (mem_insert.mp hvA).resolve_left hvb
        have hv₀B : v₀ ∈ B := by rwa [← hv_eq, mem_map'] at hvmap
        exact ⟨(B, b), ⟨⟨hB, hv₀B⟩, hb⟩, rfl⟩
      · rintro ⟨⟨B, b⟩, ⟨⟨hB, hv₀B⟩, hb⟩, rfl⟩
        exact ⟨⟨B, hB, b, hb, rfl⟩, mem_insert_of_mem (hv_eq ▸ mem_map_of_mem _ hv₀B)⟩
    have hsub : (({B ∈ designSixThreeTwo | v₀ ∈ B} ×ˢ S₄ :
          Finset (Finset (Fin 6) × Fin 10)) : Set (Finset (Fin 6) × Fin 10)) ⊆
        ((designSixThreeTwo ×ˢ S₄ :
          Finset (Finset (Fin 6) × Fin 10)) : Set (Finset (Fin 6) × Fin 10)) :=
      coe_subset.mpr (product_subset_product_left (filter_subset _ _))
    have hS₄ : #S₄ = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_finInitialSegment_of_le (by decide)]
    rw [himg, card_image_of_injOn (injOn_tenFourPartB.mono hsub), card_product,
      replication_designSixThreeTwo v₀, hS₄]
  rw [hcard₂]; decide

/-- Every suffix element $v \in \{6, 7, 8, 9\}$ has degree $10$ in `counterexampleTenFour`. -/
theorem elemDegree_counterexampleTenFour_of_ge (v : Fin 10) (hv : 6 ≤ v.val) :
    elemDegree counterexampleTenFour v = 10 := by
  have hvnot : v ∉ finInitialSegment 10 6 := fun hm ↦ (mem_finInitialSegment.mp hm).not_ge hv
  have hvS : v ∈ (univ : Finset (Fin 10)) \ finInitialSegment 10 6 :=
    mem_sdiff.mpr ⟨mem_univ v, hvnot⟩
  rw [elemDegree_def, counterexampleTenFour_def]
  change #{A ∈ (finInitialSegment 10 6).powersetCard 4 ∪ tenFourPartB | v ∈ A} = 10
  rw [filter_union, card_union_of_disjoint
    (disjoint_tenFour_parts.mono (filter_subset _ _) (filter_subset _ _))]
  have hcard₁ : #{A ∈ (finInitialSegment 10 6).powersetCard 4 | v ∈ A} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun A hA hvA ↦ hvnot ((mem_powersetCard.mp hA).1 hvA)
  have hcard₂ : #{A ∈ tenFourPartB | v ∈ A} = 10 := by
    have himg : {A ∈ tenFourPartB | v ∈ A} =
        designSixThreeTwo.image
          (fun B ↦ insert v (B.map (finPrefixEmb (by decide : 6 ≤ 10)))) := by
      ext A; simp only [tenFourPartB, mem_filter, mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨B, hB, b, _, rfl⟩, hvA⟩
        have hvmap : v ∉ B.map (finPrefixEmb (by decide : 6 ≤ 10)) := fun hm ↦
          hvnot (subset_finInitialSegment_map_finPrefixEmb _ B hm)
        exact ⟨B, hB, ((mem_insert.mp hvA).resolve_right hvmap) ▸ rfl⟩
      · rintro ⟨B, hB, rfl⟩
        exact ⟨⟨B, hB, v, hvS, rfl⟩, mem_insert_self v _⟩
    have hinj : Set.InjOn
        (fun B : Finset (Fin 6) ↦ insert v (B.map (finPrefixEmb (by decide : 6 ≤ 10))))
        (designSixThreeTwo : Set (Finset (Fin 6))) := fun B₁ hB₁ B₂ hB₂ heq ↦
      (Prod.ext_iff.mp (@injOn_tenFourPartB (B₁, v)
        (mem_coe.mpr (mem_product.mpr ⟨mem_coe.mp hB₁, hvS⟩)) (B₂, v)
        (mem_coe.mpr (mem_product.mpr ⟨mem_coe.mp hB₂, hvS⟩)) heq)).1
    rw [himg, card_image_of_injOn hinj, card_designSixThreeTwo]
  rw [hcard₁, hcard₂]

/-- The $6$-th largest degree of `counterexampleTenFour` equals $30$. -/
theorem nthLargestDegree_counterexampleTenFour :
    nthLargestDegree counterexampleTenFour 6 = 30 := by
  have hant := antitone_of_two_step (m := 6) (by decide : 10 ≤ 30)
    elemDegree_counterexampleTenFour_of_lt elemDegree_counterexampleTenFour_of_ge
  rw [nthLargestDegree_eq_of_antitone hant (by decide) (by decide)]
  exact elemDegree_counterexampleTenFour_of_lt ⟨5, by decide⟩ (by decide)

/-- At $k = 4$, $n = 10 = 2k + 2$, `counterexampleTenFour` satisfies
$\binom{10 - 2}{4 - 2} = 28 < 30 = d_6(\mathcal{F})$. -/
theorem choose_lt_nthLargestDegree_counterexampleTenFour :
    (10 - 2).choose (4 - 2) < nthLargestDegree counterexampleTenFour 6 := by
  rw [nthLargestDegree_counterexampleTenFour]
  decide

end CounterexampleTenFour

/-! ### 4. Extremal counterexample at $k = 5$, $n = 12$ -/

section CounterexampleTwelveFive

/-- The $5$-uniform family on `Fin 12` consisting of all $5$-subsets of `Fin 12` that contain at
least one lifted line of `SteinerTriple.fanoBlocks` inside `finInitialSegment 12 7`. -/
@[expose] def counterexampleTwelveFive : Finset (Finset (Fin 12)) :=
  {A ∈ (univ : Finset (Fin 12)).powersetCard 5 |
    ∃ B ∈ SteinerTriple.fanoBlocks, B.map (finPrefixEmb (by decide : 7 ≤ 12)) ⊆ A}

/-- Definitional unfolding of `counterexampleTwelveFive`. -/
theorem counterexampleTwelveFive_def :
    counterexampleTwelveFive =
      {A ∈ (univ : Finset (Fin 12)).powersetCard 5 |
        ∃ B ∈ SteinerTriple.fanoBlocks, B.map (finPrefixEmb (by decide : 7 ≤ 12)) ⊆ A} := rfl

/-- `counterexampleTwelveFive` is $5$-uniform. -/
theorem sized_counterexampleTwelveFive :
    (counterexampleTwelveFive : Set (Finset (Fin 12))).Sized 5 :=
  fun _A hA ↦ mem_powersetCard_univ.mp (mem_filter.mp hA).1

/-- `counterexampleTwelveFive` is intersecting because every member contains a lifted Fano line and
`SteinerTriple.fanoBlocks` is intersecting. -/
theorem intersecting_counterexampleTwelveFive :
    (counterexampleTwelveFive : Set (Finset (Fin 12))).Intersecting := by
  intro A₁ hA₁ A₂ hA₂ hdisj
  rcases (mem_filter.mp (mem_coe.mp hA₁)).2 with ⟨B₁, hB₁, hsub₁⟩
  rcases (mem_filter.mp (mem_coe.mp hA₂)).2 with ⟨B₂, hB₂, hsub₂⟩
  apply intersecting_fanoBlocks hB₁ hB₂
  rw [disjoint_left] at hdisj ⊢
  intro x hx₁ hx₂
  exact hdisj (hsub₁ (mem_map_of_mem _ hx₁)) (hsub₂ (mem_map_of_mem _ hx₂))

private lemma fano_count_mem_lt_two {s : ℕ} (hs : s < 2) (v₀ : Fin 7) :
    #{X₀ ∈ ((univ : Finset (Fin 7)).erase v₀).powersetCard s |
      ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ insert v₀ X₀} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro X₀ hX₀ ⟨B, hB, hsub⟩
  have hc := (card_le_card hsub).trans (card_insert_le v₀ X₀)
  rw [(mem_powersetCard.mp hX₀).2, SteinerTriple.card_of_mem hB] at hc; omega

private lemma fano_count_mem_two :
    ∀ v₀ : Fin 7,
      #{X₀ ∈ ((univ : Finset (Fin 7)).erase v₀).powersetCard 2 |
        ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ insert v₀ X₀} = 3 := by decide

private lemma fano_count_mem_three :
    ∀ v₀ : Fin 7,
      #{X₀ ∈ ((univ : Finset (Fin 7)).erase v₀).powersetCard 3 |
        ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ insert v₀ X₀} = 16 := by decide

private lemma fano_count_mem_four :
    ∀ v₀ : Fin 7,
      #{X₀ ∈ ((univ : Finset (Fin 7)).erase v₀).powersetCard 4 |
        ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ insert v₀ X₀} = 15 := by decide

private lemma fano_count_all_lt_three {s : ℕ} (hs : s < 3) :
    #{X₀ ∈ (univ : Finset (Fin 7)).powersetCard s |
      ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ X₀} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro X₀ hX₀ ⟨B, hB, hsub⟩
  have hc := card_le_card hsub
  rw [mem_powersetCard_univ.mp hX₀, SteinerTriple.card_of_mem hB] at hc; omega

private lemma fano_count_all_three :
    #{X₀ ∈ (univ : Finset (Fin 7)).powersetCard 3 |
      ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ X₀} = 7 := by decide

private lemma fano_count_all_four :
    #{X₀ ∈ (univ : Finset (Fin 7)).powersetCard 4 |
      ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ X₀} = 28 := by decide

private lemma fano_prefix_dep {hmn : 7 ≤ 12} {A₁ A₂ : Finset (Fin 12)}
    (h : A₁ ∩ finInitialSegment 12 7 = A₂ ∩ finInitialSegment 12 7) :
    (∃ B ∈ SteinerTriple.fanoBlocks, B.map (finPrefixEmb hmn) ⊆ A₁) ↔
      (∃ B ∈ SteinerTriple.fanoBlocks, B.map (finPrefixEmb hmn) ⊆ A₂) := by
  refine exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
  have hBP := subset_finInitialSegment_map_finPrefixEmb hmn B
  constructor <;> intro hs x hx
  · have hx_int : x ∈ A₁ ∩ finInitialSegment 12 7 := mem_inter.mpr ⟨hs hx, hBP hx⟩
    rw [h] at hx_int; exact (mem_inter.mp hx_int).1
  · have hx_int : x ∈ A₂ ∩ finInitialSegment 12 7 := mem_inter.mpr ⟨hs hx, hBP hx⟩
    rw [← h] at hx_int; exact (mem_inter.mp hx_int).1

/-- Every prefix element $v \in \{0, \dots, 6\}$ has degree $125$ in `counterexampleTwelveFive`. -/
theorem elemDegree_counterexampleTwelveFive_of_lt (v : Fin 12) (hv : v.val < 7) :
    elemDegree counterexampleTwelveFive v = 125 := by
  have hvP : v ∈ finInitialSegment 12 7 := mem_finInitialSegment.mpr hv
  let v₀ : Fin 7 := ⟨v.val, hv⟩
  rw [elemDegree_def, counterexampleTwelveFive_def, filter_filter,
    card_elemDegree_of_mem_prefix hvP 4 _ fun _ _ ↦ fano_prefix_dep]
  have hS₅ : #((univ : Finset (Fin 12)) \ finInitialSegment 12 7) = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_finInitialSegment_of_le (by decide)]
  have hbij : ∀ (hmn : 7 ≤ 12) (s : ℕ),
      #{W ∈ ((finInitialSegment 12 7).erase v).powersetCard s |
        ∃ B ∈ SteinerTriple.fanoBlocks, B.map (finPrefixEmb hmn) ⊆ insert v W} =
        #{X₀ ∈ ((univ : Finset (Fin 7)).erase v₀).powersetCard s |
          ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ insert v₀ X₀} := by
    intro hmn s
    have hv_eq : finPrefixEmb hmn v₀ = v := Fin.ext rfl
    have hU : ((univ : Finset (Fin 7)).erase v₀).map (finPrefixEmb hmn) =
        (finInitialSegment 12 7).erase v := by
      rw [map_finPrefixEmb_erase_univ, hv_eq]
    rw [← hU, card_filter_powersetCard_map]
    refine congrArg card (filter_congr fun X₀ _ ↦ exists_congr fun B ↦ and_congr_right fun _ ↦ ?_)
    rw [← hv_eq, ← map_insert, map_subset_map]
  simp only [hbij, hS₅, sum_range_succ, sum_range_zero,
    fano_count_mem_lt_two (by decide : 0 < 2) v₀,
    fano_count_mem_lt_two (by decide : 1 < 2) v₀,
    fano_count_mem_two v₀, fano_count_mem_three v₀, fano_count_mem_four v₀]
  decide

/-- Every suffix element $v \in \{7, \dots, 11\}$ has degree $56$ in `counterexampleTwelveFive`. -/
theorem elemDegree_counterexampleTwelveFive_of_ge (v : Fin 12) (hv : 7 ≤ v.val) :
    elemDegree counterexampleTwelveFive v = 56 := by
  have hvnot : v ∉ finInitialSegment 12 7 := fun hm ↦ (mem_finInitialSegment.mp hm).not_ge hv
  have hvS : v ∈ (univ : Finset (Fin 12)) \ finInitialSegment 12 7 :=
    mem_sdiff.mpr ⟨mem_univ v, hvnot⟩
  rw [elemDegree_def, counterexampleTwelveFive_def, filter_filter,
    card_elemDegree_of_notMem_prefix hvnot 4 _ fun _ _ ↦ fano_prefix_dep]
  have hS₅er : #(((univ : Finset (Fin 12)) \ finInitialSegment 12 7).erase v) = 4 := by
    rw [card_erase_of_mem hvS, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_finInitialSegment_of_le (by decide)]
  have hbij : ∀ (hmn : 7 ≤ 12) (s : ℕ),
      #{W ∈ (finInitialSegment 12 7).powersetCard s |
        ∃ B ∈ SteinerTriple.fanoBlocks, B.map (finPrefixEmb hmn) ⊆ W} =
        #{X₀ ∈ (univ : Finset (Fin 7)).powersetCard s |
          ∃ B ∈ SteinerTriple.fanoBlocks, B ⊆ X₀} := by
    intro hmn s
    rw [← map_finPrefixEmb_univ hmn, card_filter_powersetCard_map]
    refine congrArg card (filter_congr fun X₀ _ ↦ exists_congr fun B ↦ and_congr_right fun _ ↦ ?_)
    exact map_subset_map
  simp only [hbij, hS₅er, sum_range_succ, sum_range_zero,
    fano_count_all_lt_three (by decide : 0 < 3),
    fano_count_all_lt_three (by decide : 1 < 3),
    fano_count_all_lt_three (by decide : 2 < 3),
    fano_count_all_three, fano_count_all_four]
  decide

/-- The $7$-th largest degree of `counterexampleTwelveFive` equals $125$. -/
theorem nthLargestDegree_counterexampleTwelveFive :
    nthLargestDegree counterexampleTwelveFive 7 = 125 := by
  have hant := antitone_of_two_step (m := 7) (by decide : 56 ≤ 125)
    elemDegree_counterexampleTwelveFive_of_lt elemDegree_counterexampleTwelveFive_of_ge
  rw [nthLargestDegree_eq_of_antitone hant (by decide) (by decide)]
  exact elemDegree_counterexampleTwelveFive_of_lt ⟨6, by decide⟩ (by decide)

/-- At $k = 5$, $n = 12 = 2k + 2$, `counterexampleTwelveFive` satisfies
$\binom{12 - 2}{5 - 2} = 120 < 125 = d_7(\mathcal{F})$. -/
theorem choose_lt_nthLargestDegree_counterexampleTwelveFive :
    (12 - 2).choose (5 - 2) < nthLargestDegree counterexampleTwelveFive 7 := by
  rw [nthLargestDegree_counterexampleTwelveFive]
  decide

end CounterexampleTwelveFive

/-! ### 5. Extremal counterexample at $k = 7$, $n = 16$ -/

section CounterexampleSixteenSeven

/-- The generating $4$-uniform intersecting family $\mathcal{G}$ supported on
`finInitialSegment 16 9`, formed by all sets `insert i S'` for a lifted block `S'` of
`designSixThreeTwo` and `i ∈ {6, 7, 8}`, together with `insert j {6, 7, 8}` for
`j ∈ finInitialSegment 16 6`. -/
@[expose] def counterexampleSixteenSevenG : Finset (Finset (Fin 16)) :=
  (designSixThreeTwo.biUnion fun S ↦
      (finInitialSegment 16 9 \ finInitialSegment 16 6).image fun i ↦
        insert i (S.map (finPrefixEmb (by decide : 6 ≤ 16)))) ∪
    ((finInitialSegment 16 6).image fun j ↦
      insert j (finInitialSegment 16 9 \ finInitialSegment 16 6))

/-- Definitional unfolding of `counterexampleSixteenSevenG`. -/
theorem counterexampleSixteenSevenG_def :
    counterexampleSixteenSevenG =
      (designSixThreeTwo.biUnion fun S ↦
          (finInitialSegment 16 9 \ finInitialSegment 16 6).image fun i ↦
            insert i (S.map (finPrefixEmb (by decide : 6 ≤ 16)))) ∪
        ((finInitialSegment 16 6).image fun j ↦
          insert j (finInitialSegment 16 9 \ finInitialSegment 16 6)) := rfl

/-- The $7$-uniform family on `Fin 16` consisting of all $7$-subsets whose intersection with
`finInitialSegment 16 9` contains at least one member of `counterexampleSixteenSevenG`. -/
@[expose] def counterexampleSixteenSeven : Finset (Finset (Fin 16)) :=
  {A ∈ (univ : Finset (Fin 16)).powersetCard 7 |
    ∃ G ∈ counterexampleSixteenSevenG, G ⊆ A ∩ finInitialSegment 16 9}

/-- Definitional unfolding of `counterexampleSixteenSeven`. -/
theorem counterexampleSixteenSeven_def :
    counterexampleSixteenSeven =
      {A ∈ (univ : Finset (Fin 16)).powersetCard 7 |
        ∃ G ∈ counterexampleSixteenSevenG, G ⊆ A ∩ finInitialSegment 16 9} := rfl

/-- `counterexampleSixteenSevenG` is an intersecting family. -/
theorem intersecting_counterexampleSixteenSevenG :
    (counterexampleSixteenSevenG : Set (Finset (Fin 16))).Intersecting := by
  have h6M₃ : (⟨6, by decide⟩ : Fin 16) ∈ finInitialSegment 16 9 \ finInitialSegment 16 6 := by
    simp [mem_sdiff, mem_finInitialSegment]
  intro G₁ hG₁ G₂ hG₂ hdisj
  rcases mem_union.mp (mem_coe.mp hG₁) with h₁ | h₁ <;>
    rcases mem_union.mp (mem_coe.mp hG₂) with h₂ | h₂
  · rcases mem_biUnion.mp h₁ with ⟨S₁, hS₁, hi₁⟩
    rcases mem_image.mp hi₁ with ⟨i₁, _, rfl⟩
    rcases mem_biUnion.mp h₂ with ⟨S₂, hS₂, hi₂⟩
    rcases mem_image.mp hi₂ with ⟨i₂, _, rfl⟩
    apply intersecting_designSixThreeTwo hS₁ hS₂
    rw [disjoint_left] at hdisj ⊢
    exact fun x hx₁ hx₂ ↦ hdisj (mem_insert_of_mem (mem_map_of_mem _ hx₁))
      (mem_insert_of_mem (mem_map_of_mem _ hx₂))
  · rcases mem_biUnion.mp h₁ with ⟨S₁, _, hi₁⟩
    rcases mem_image.mp hi₁ with ⟨i₁, hi₁M, rfl⟩
    rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
    exact disjoint_left.mp hdisj (mem_insert_self i₁ _) (mem_insert_of_mem hi₁M)
  · rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases mem_biUnion.mp h₂ with ⟨S₂, _, hi₂⟩
    rcases mem_image.mp hi₂ with ⟨i₂, hi₂M, rfl⟩
    exact disjoint_left.mp hdisj (mem_insert_of_mem hi₂M) (mem_insert_self i₂ _)
  · rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
    exact disjoint_left.mp hdisj (mem_insert_of_mem h6M₃) (mem_insert_of_mem h6M₃)

/-- `counterexampleSixteenSeven` is $7$-uniform. -/
theorem sized_counterexampleSixteenSeven :
    (counterexampleSixteenSeven : Set (Finset (Fin 16))).Sized 7 :=
  fun _A hA ↦ mem_powersetCard_univ.mp (mem_filter.mp hA).1

/-- `counterexampleSixteenSeven` is intersecting. -/
theorem intersecting_counterexampleSixteenSeven :
    (counterexampleSixteenSeven : Set (Finset (Fin 16))).Intersecting := by
  intro A₁ hA₁ A₂ hA₂ hdisj
  rcases (mem_filter.mp (mem_coe.mp hA₁)).2 with ⟨G₁, hG₁, hsub₁⟩
  rcases (mem_filter.mp (mem_coe.mp hA₂)).2 with ⟨G₂, hG₂, hsub₂⟩
  exact intersecting_counterexampleSixteenSevenG hG₁ hG₂
    (hdisj.mono (hsub₁.trans inter_subset_left) (hsub₂.trans inter_subset_left))

private lemma exists_mem_counterexampleSixteenSevenG_subset_iff (A : Finset (Fin 16)) :
    (∃ G ∈ counterexampleSixteenSevenG, G ⊆ A ∩ finInitialSegment 16 9) ↔
      (1 ≤ #(A ∩ (finInitialSegment 16 9 \ finInitialSegment 16 6)) ∧
          ∃ S ∈ designSixThreeTwo,
            S.map (finPrefixEmb (by decide : 6 ≤ 16)) ⊆ A ∩ finInitialSegment 16 6) ∨
        (#(A ∩ (finInitialSegment 16 9 \ finInitialSegment 16 6)) = 3 ∧
          1 ≤ #(A ∩ finInitialSegment 16 6)) := by
  set P₆ := finInitialSegment 16 6
  set P₉ := finInitialSegment 16 9
  set M₃ := P₉ \ P₆
  have hP₆sub : P₆ ⊆ P₉ := fun x hx ↦
    mem_finInitialSegment.mpr ((mem_finInitialSegment.mp hx).trans (by decide))
  have hM₃c : #M₃ = 3 := by
    rw [card_sdiff_of_subset hP₆sub, card_finInitialSegment_of_le (by decide),
      card_finInitialSegment_of_le (by decide)]
  constructor
  · rintro ⟨G, hG, hGsub⟩
    rcases mem_union.mp hG with h₁ | h₂
    · rcases mem_biUnion.mp h₁ with ⟨S, hS, hi⟩
      rcases mem_image.mp hi with ⟨i, hiM, rfl⟩
      left
      have hiA : i ∈ A ∩ M₃ := mem_inter.mpr ⟨(mem_inter.mp (hGsub (mem_insert_self i _))).1, hiM⟩
      exact ⟨card_pos.mpr ⟨i, hiA⟩, S, hS, fun x hx ↦
        mem_inter.mpr ⟨(mem_inter.mp (hGsub (mem_insert_of_mem hx))).1,
          subset_finInitialSegment_map_finPrefixEmb _ S hx⟩⟩
    · rcases mem_image.mp h₂ with ⟨j, hjP, rfl⟩
      right
      have hMsub : M₃ ⊆ A ∩ M₃ := fun x hx ↦
        mem_inter.mpr ⟨(mem_inter.mp (hGsub (mem_insert_of_mem hx))).1, hx⟩
      have hjA : j ∈ A ∩ P₆ := mem_inter.mpr ⟨(mem_inter.mp (hGsub (mem_insert_self j _))).1, hjP⟩
      exact ⟨le_antisymm ((card_le_card inter_subset_right).trans_eq hM₃c)
        (hM₃c ▸ card_le_card hMsub), card_pos.mpr ⟨j, hjA⟩⟩
  · rintro (⟨hMpos, S, hS, hSsub⟩ | ⟨hM3, hPpos⟩)
    · obtain ⟨i, hi⟩ := card_pos.mp hMpos
      rcases mem_inter.mp hi with ⟨hiA, hiM⟩
      refine ⟨insert i (S.map (finPrefixEmb (by decide : 6 ≤ 16))),
        mem_union_left _ (mem_biUnion.mpr ⟨S, hS, mem_image_of_mem _ hiM⟩),
        insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hiA, (mem_sdiff.mp hiM).1⟩, fun x hx ↦ ?_⟩⟩
      rcases mem_inter.mp (hSsub hx) with ⟨hxA, hxP₆⟩
      exact mem_inter.mpr ⟨hxA, hP₆sub hxP₆⟩
    · obtain ⟨j, hj⟩ := card_pos.mp hPpos
      rcases mem_inter.mp hj with ⟨hjA, hjP₆⟩
      have hMeq : A ∩ M₃ = M₃ := eq_of_subset_of_card_le inter_subset_right (by rw [hM₃c, hM3])
      refine ⟨insert j M₃, mem_union_right _ (mem_image_of_mem _ hjP₆),
        insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hjA, hP₆sub hjP₆⟩, fun x hx ↦ ?_⟩⟩
      have hxAM : x ∈ A ∩ M₃ := hMeq.symm ▸ hx
      exact mem_inter.mpr ⟨(mem_inter.mp hxAM).1, (mem_sdiff.mp hx).1⟩

private def designSixPred (X₀ : Finset (Fin 6)) (m : ℕ) : Prop :=
  (1 ≤ m ∧ ∃ S ∈ designSixThreeTwo, S ⊆ X₀) ∨ (m = 3 ∧ 1 ≤ #X₀)

private instance instDecidableDesignSixPred (X₀ : Finset (Fin 6)) :
    DecidablePred (designSixPred X₀) :=
  fun m ↦ inferInstanceAs (Decidable ((1 ≤ m ∧ ∃ S ∈ designSixThreeTwo, S ⊆ X₀) ∨
    (m = 3 ∧ 1 ≤ #X₀)))

private lemma count_designSix_all (s : ℕ) :
    #{X₀ ∈ (univ : Finset (Fin 6)).powersetCard s | ∃ S ∈ designSixThreeTwo, S ⊆ X₀} =
      if s < 3 then 0 else if s = 3 then 10 else (6 : ℕ).choose s := by
  split_ifs with hlt heq
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro X₀ hX₀ ⟨S, hS, hsub⟩
    have hc := card_le_card hsub
    rw [mem_powersetCard_univ.mp hX₀, sized_designSixThreeTwo hS] at hc; omega
  · subst heq
    have heq_set : {X₀ ∈ (univ : Finset (Fin 6)).powersetCard 3 |
        ∃ S ∈ designSixThreeTwo, S ⊆ X₀} = designSixThreeTwo := by
      ext X₀; simp only [mem_filter, mem_powersetCard_univ]
      exact ⟨fun ⟨hX₀3, S, hS, hsub⟩ ↦
        (eq_of_subset_of_card_le hsub (by rw [hX₀3, sized_designSixThreeTwo hS])) ▸ hS,
        fun hX₀ ↦ ⟨sized_designSixThreeTwo hX₀, X₀, hX₀, Subset.rfl⟩⟩
    rw [heq_set, card_designSixThreeTwo]
  · have h4 : 4 ≤ s := by omega
    rw [filter_true_of_mem fun X₀ hX₀ ↦ exists_subset_designSixThreeTwo_of_card_ge_four X₀
      (h4.trans_eq (mem_powersetCard_univ.mp hX₀).symm),
      card_powersetCard, card_univ, Fintype.card_fin]

private lemma count_designSix_mem (v₀ : Fin 6) (s : ℕ) :
    #{X₀ ∈ ((univ : Finset (Fin 6)).erase v₀).powersetCard s |
      ∃ S ∈ designSixThreeTwo, S ⊆ insert v₀ X₀} =
      if s < 2 then 0 else if s = 2 then 5 else (5 : ℕ).choose s := by
  split_ifs with hlt heq
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro X₀ hX₀ ⟨S, hS, hsub⟩
    have hc := (card_le_card hsub).trans (card_insert_le v₀ X₀)
    rw [(mem_powersetCard.mp hX₀).2, sized_designSixThreeTwo hS] at hc; omega
  · subst heq
    revert v₀; decide
  · have h3 : 3 ≤ s := by omega
    have heq_set : {X₀ ∈ ((univ : Finset (Fin 6)).erase v₀).powersetCard s |
        ∃ S ∈ designSixThreeTwo, S ⊆ insert v₀ X₀} =
        ((univ : Finset (Fin 6)).erase v₀).powersetCard s :=
      filter_true_of_mem fun X₀ hX₀ ↦ by
        rcases mem_powersetCard.mp hX₀ with ⟨hX₀sub, hX₀c⟩
        have hvnot : v₀ ∉ X₀ := fun hm ↦ (mem_erase.mp (hX₀sub hm)).1 rfl
        exact exists_subset_designSixThreeTwo_of_card_ge_four (insert v₀ X₀)
          (by rw [card_insert_of_notMem hvnot, hX₀c]; omega)
    rw [heq_set, card_powersetCard, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]

private lemma count_designSixPred_all (s m : ℕ) :
    #{X₀ ∈ (univ : Finset (Fin 6)).powersetCard s | designSixPred X₀ m} =
      if m = 0 then 0
      else if m = 3 then (if s = 0 then 0 else (6 : ℕ).choose s)
      else (if s < 3 then 0 else if s = 3 then 10 else (6 : ℕ).choose s) := by
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte, card_eq_zero, filter_eq_empty_iff]
    intro X₀ _ h; simp [designSixPred] at h
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
    by_cases hm3 : m = 3
    · subst hm3; simp only [↓reduceIte]
      by_cases hs0 : s = 0
      · subst hs0; simp only [↓reduceIte, card_eq_zero, filter_eq_empty_iff]
        intro X₀ hX₀ h
        rw [card_eq_zero.mp (mem_powersetCard_univ.mp hX₀)] at h
        rcases h with ⟨_, S, hS, hsub⟩ | ⟨_, hc⟩
        · have := card_le_card hsub; simp [sized_designSixThreeTwo hS] at this
        · simp at hc
      · have heq : {X₀ ∈ (univ : Finset (Fin 6)).powersetCard s | designSixPred X₀ 3} =
            (univ : Finset (Fin 6)).powersetCard s :=
          filter_true_of_mem fun X₀ hX₀ ↦ Or.inr
            ⟨rfl, (Nat.pos_of_ne_zero hs0).trans_eq (mem_powersetCard_univ.mp hX₀).symm⟩
        rw [ite_eq_right_iff.mpr fun h ↦ (hs0 h).elim, heq,
          card_powersetCard, card_univ, Fintype.card_fin]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm3 h).elim, ← count_designSix_all s]
      exact congrArg card (filter_congr fun X₀ _ ↦ by
        simp [designSixPred, hm3, Nat.one_le_iff_ne_zero.mpr hm0])

private lemma count_designSixPred_mem (v₀ : Fin 6) (s m : ℕ) :
    #{X₀ ∈ ((univ : Finset (Fin 6)).erase v₀).powersetCard s |
      designSixPred (insert v₀ X₀) m} =
      if m = 0 then 0
      else if m = 3 then (5 : ℕ).choose s
      else (if s < 2 then 0 else if s = 2 then 5 else (5 : ℕ).choose s) := by
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte, card_eq_zero, filter_eq_empty_iff]
    intro X₀ _ h; simp [designSixPred] at h
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
    by_cases hm3 : m = 3
    · subst hm3; simp only [↓reduceIte]
      have heq : {X₀ ∈ ((univ : Finset (Fin 6)).erase v₀).powersetCard s |
          designSixPred (insert v₀ X₀) 3} = ((univ : Finset (Fin 6)).erase v₀).powersetCard s :=
        filter_true_of_mem fun X₀ _ ↦ Or.inr ⟨rfl, card_pos.mpr ⟨v₀, mem_insert_self v₀ X₀⟩⟩
      rw [heq, card_powersetCard, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hm3 h).elim, ← count_designSix_mem v₀ s]
      exact congrArg card (filter_congr fun X₀ _ ↦ by
        simp [designSixPred, hm3, Nat.one_le_iff_ne_zero.mpr hm0])

private lemma sixteenSeven_sub : finInitialSegment 16 6 ⊆ finInitialSegment 16 9 :=
  fun _ hx ↦ mem_finInitialSegment.mpr ((mem_finInitialSegment.mp hx).trans (by decide))

private lemma sixteenSeven_card_M3 : #(finInitialSegment 16 9 \ finInitialSegment 16 6) = 3 := by
  rw [card_sdiff_of_subset sixteenSeven_sub, card_finInitialSegment_of_le (by decide),
    card_finInitialSegment_of_le (by decide)]

private lemma sixteenSeven_card_S7 : #((univ : Finset (Fin 16)) \ finInitialSegment 16 9) = 7 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_finInitialSegment_of_le (by decide)]

private lemma card_sixteenSeven_split_right {U : Finset (Fin 16)}
    (hdisj : Disjoint (finInitialSegment 16 6) U) (r c : ℕ) :
    #{W ∈ (finInitialSegment 16 6 ∪ U).powersetCard r |
      (1 ≤ #(W ∩ U) + c ∧
          ∃ S ∈ designSixThreeTwo,
            S.map (finPrefixEmb (by decide : 6 ≤ 16)) ⊆ W ∩ finInitialSegment 16 6) ∨
        (#(W ∩ U) + c = 3 ∧ 1 ≤ #(W ∩ finInitialSegment 16 6))} =
      ∑ s ∈ range (r + 1),
        #{X₀ ∈ (univ : Finset (Fin 6)).powersetCard s |
          designSixPred X₀ (r - s + c)} * (#U).choose (r - s) := by
  rw [card_filter_powersetCard_union_card_right hdisj r
    (fun X m ↦ (1 ≤ m + c ∧ ∃ S ∈ designSixThreeTwo,
        S.map (finPrefixEmb (by decide : 6 ≤ 16)) ⊆ X) ∨
      (m + c = 3 ∧ 1 ≤ #X))]
  refine sum_congr rfl fun s _ ↦ congrArg (· * _) ?_
  rw [← map_finPrefixEmb_univ (by decide : 6 ≤ 16), card_filter_powersetCard_map]
  refine congrArg card (filter_congr fun X₀ _ ↦ ?_)
  dsimp only [designSixPred]; rw [card_map]
  exact or_congr (and_congr_right fun _ ↦
    exists_congr fun S ↦ and_congr_right fun _ ↦ map_subset_map) Iff.rfl

/-- Every element $v \in \{0, \dots, 5\}$ has degree $2023$ in `counterexampleSixteenSeven`. -/
theorem elemDegree_counterexampleSixteenSeven_of_lt_six (v : Fin 16) (hv : v.val < 6) :
    elemDegree counterexampleSixteenSeven v = 2023 := by
  have hvP₆ : v ∈ finInitialSegment 16 6 := mem_finInitialSegment.mpr hv
  have hvP₉ : v ∈ finInitialSegment 16 9 := sixteenSeven_sub hvP₆
  let v₀ : Fin 6 := ⟨v.val, hv⟩
  have hv_eq : finPrefixEmb (by decide : 6 ≤ 16) v₀ = v := Fin.ext rfl
  rw [elemDegree_def, counterexampleSixteenSeven_def, filter_filter,
    card_elemDegree_of_mem_prefix hvP₉ 6 _ fun _ _ h ↦ by rw [h], sixteenSeven_card_S7]
  set P₆ := finInitialSegment 16 6
  set P₉ := finInitialSegment 16 9
  set M₃ := P₉ \ P₆
  have hunion₂ : (P₆.erase v) ∪ M₃ = P₉.erase v := by
    ext x; simp only [M₃, mem_union, mem_erase, mem_sdiff]
    by_cases hxP₆ : x ∈ P₆ <;> by_cases hxv : x = v <;> subst_vars
    · tauto
    · exact ⟨fun _ ↦ ⟨hxv, sixteenSeven_sub hxP₆⟩, fun _ ↦ Or.inl ⟨hxv, hxP₆⟩⟩
    · exact ⟨fun h ↦ (h.elim (fun h1 ↦ h1.1 rfl) (fun h2 ↦ h2.2 hvP₆)).elim,
        fun h ↦ (h.1 rfl).elim⟩
    · tauto
  have hdisj₂ : Disjoint (P₆.erase v) M₃ :=
    disjoint_sdiff_self_right.mono_left (erase_subset v P₆)
  have hstep₂ : ∀ r : ℕ,
      #{W ∈ (P₉.erase v).powersetCard r |
        ∃ G ∈ counterexampleSixteenSevenG, G ⊆ insert v W ∩ P₉} =
        ∑ s ∈ range (r + 1),
          #{X₀ ∈ ((univ : Finset (Fin 6)).erase v₀).powersetCard s |
            designSixPred (insert v₀ X₀) (r - s)} * (3 : ℕ).choose (r - s) := by
    intro r
    have hdom : (P₉.erase v).powersetCard r = ((P₆.erase v) ∪ M₃).powersetCard r := by
      rw [hunion₂]
    rw [hdom]
    have hrew₂ : #{W ∈ ((P₆.erase v) ∪ M₃).powersetCard r |
        ∃ G ∈ counterexampleSixteenSevenG, G ⊆ insert v W ∩ P₉} =
        #{W ∈ ((P₆.erase v) ∪ M₃).powersetCard r |
          (fun X m ↦ (1 ≤ m ∧ ∃ S ∈ designSixThreeTwo,
              S.map (finPrefixEmb (by decide : 6 ≤ 16)) ⊆ insert v X) ∨
            (m = 3 ∧ 1 ≤ #(insert v X))) (W ∩ P₆.erase v) #(W ∩ M₃)} := by
      refine congrArg card (filter_congr fun W hW ↦ ?_)
      have hWv : v ∉ W := fun hm ↦
        (mem_union.mp ((mem_powersetCard.mp hW).1 hm)).elim
          (fun h1 ↦ (mem_erase.mp h1).1 rfl) (fun h2 ↦ (mem_sdiff.mp h2).2 hvP₆)
      rw [exists_mem_counterexampleSixteenSevenG_subset_iff]
      have hWM : insert v W ∩ M₃ = W ∩ M₃ := by
        ext x; simp only [M₃, mem_inter, mem_insert, mem_sdiff]
        by_cases hxv : x = v <;> subst_vars <;> tauto
      have hWP : insert v W ∩ P₆ = insert v (W ∩ P₆.erase v) := by
        ext x; simp only [mem_inter, mem_insert, mem_erase]
        by_cases hxv : x = v <;> subst_vars <;> tauto
      dsimp only; rw [hWM, hWP]
    rw [hrew₂, card_filter_powersetCard_union_card_right hdisj₂ r
      (fun X m ↦ (1 ≤ m ∧ ∃ S ∈ designSixThreeTwo,
          S.map (finPrefixEmb (by decide : 6 ≤ 16)) ⊆ insert v X) ∨
        (m = 3 ∧ 1 ≤ #(insert v X))), sixteenSeven_card_M3]
    refine sum_congr rfl fun s _ ↦ congrArg (· * _) ?_
    have hU : ((univ : Finset (Fin 6)).erase v₀).map (finPrefixEmb (by decide : 6 ≤ 16)) =
        P₆.erase v := by rw [map_finPrefixEmb_erase_univ, hv_eq]
    rw [← hU, card_filter_powersetCard_map]
    refine congrArg card (filter_congr fun X₀ _ ↦ ?_)
    dsimp only [designSixPred]; rw [← hv_eq, ← map_insert, card_map]
    exact or_congr (and_congr_right fun _ ↦
      exists_congr fun S ↦ and_congr_right fun _ ↦ map_subset_map) Iff.rfl
  simp only [hstep₂, count_designSixPred_mem v₀, sum_range_succ, sum_range_zero]; decide

/-- Every middle element $v \in \{6, 7, 8\}$ has degree $2030$ in `counterexampleSixteenSeven`. -/
theorem elemDegree_counterexampleSixteenSeven_of_six_le_lt_nine (v : Fin 16)
    (hv1 : 6 ≤ v.val) (hv2 : v.val < 9) :
    elemDegree counterexampleSixteenSeven v = 2030 := by
  have hvnotP₆ : v ∉ finInitialSegment 16 6 := fun hm ↦ (mem_finInitialSegment.mp hm).not_ge hv1
  have hvP₉ : v ∈ finInitialSegment 16 9 := mem_finInitialSegment.mpr hv2
  rw [elemDegree_def, counterexampleSixteenSeven_def, filter_filter,
    card_elemDegree_of_mem_prefix hvP₉ 6 _ fun _ _ h ↦ by rw [h], sixteenSeven_card_S7]
  set P₆ := finInitialSegment 16 6
  set P₉ := finInitialSegment 16 9
  set M₃ := P₉ \ P₆
  have hvM₃ : v ∈ M₃ := mem_sdiff.mpr ⟨hvP₉, hvnotP₆⟩
  have hunion₂ : P₆ ∪ (M₃.erase v) = P₉.erase v := by
    ext x; simp only [M₃, mem_union, mem_erase, mem_sdiff]
    by_cases hxP₆ : x ∈ P₆ <;> by_cases hxv : x = v <;> subst_vars
    · exact (hvnotP₆ hxP₆).elim
    · exact ⟨fun _ ↦ ⟨hxv, sixteenSeven_sub hxP₆⟩, fun _ ↦ Or.inl hxP₆⟩
    · tauto
    · tauto
  have hdisj₂ : Disjoint P₆ (M₃.erase v) :=
    disjoint_sdiff_self_right.mono_right (erase_subset v M₃)
  have hM₃er : #(M₃.erase v) = 2 := by rw [card_erase_of_mem hvM₃, sixteenSeven_card_M3]
  have hstep₂ : ∀ r : ℕ,
      #{W ∈ (P₉.erase v).powersetCard r |
        ∃ G ∈ counterexampleSixteenSevenG, G ⊆ insert v W ∩ P₉} =
        ∑ s ∈ range (r + 1),
          #{X₀ ∈ (univ : Finset (Fin 6)).powersetCard s |
            designSixPred X₀ (r - s + 1)} * (2 : ℕ).choose (r - s) := by
    intro r
    have hdom : (P₉.erase v).powersetCard r = (P₆ ∪ M₃.erase v).powersetCard r := by
      rw [hunion₂]
    rw [hdom, ← hM₃er, ← card_sixteenSeven_split_right hdisj₂ r 1]
    refine congrArg card (filter_congr fun W hW ↦ ?_)
    have hWv : v ∉ W := fun hm ↦
      (mem_union.mp ((mem_powersetCard.mp hW).1 hm)).elim hvnotP₆ fun h2 ↦ (mem_erase.mp h2).1 rfl
    rw [exists_mem_counterexampleSixteenSevenG_subset_iff]
    have hWM : insert v W ∩ M₃ = insert v (W ∩ M₃.erase v) := by
      ext x; simp only [mem_inter, mem_insert, mem_erase]
      by_cases hxv : x = v <;> subst_vars <;> tauto
    have hWP : insert v W ∩ P₆ = W ∩ P₆ := by
      ext x; simp only [mem_inter, mem_insert]
      by_cases hxv : x = v <;> subst_vars <;> tauto
    rw [hWM, card_insert_of_notMem (fun hm ↦ hWv (mem_inter.mp hm).1), hWP]
  simp only [hstep₂, count_designSixPred_all, sum_range_succ, sum_range_zero]; decide

/-- Every suffix element $v \in \{9, \dots, 15\}$ has degree $1163$ in
`counterexampleSixteenSeven`. -/
theorem elemDegree_counterexampleSixteenSeven_of_nine_le (v : Fin 16) (hv : 9 ≤ v.val) :
    elemDegree counterexampleSixteenSeven v = 1163 := by
  have hvnotP₉ : v ∉ finInitialSegment 16 9 := fun hm ↦ (mem_finInitialSegment.mp hm).not_ge hv
  rw [elemDegree_def, counterexampleSixteenSeven_def, filter_filter,
    card_elemDegree_of_notMem_prefix hvnotP₉ 6 _ fun _ _ h ↦ by rw [h]]
  set P₆ := finInitialSegment 16 6
  set P₉ := finInitialSegment 16 9
  set M₃ := P₉ \ P₆
  have hS₇er : #(((univ : Finset (Fin 16)) \ P₉).erase v) = 6 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ v, hvnotP₉⟩), sixteenSeven_card_S7]
  have hunion₂ : P₆ ∪ M₃ = P₉ := union_sdiff_of_subset sixteenSeven_sub
  have hstep₂ : ∀ r : ℕ,
      #{W ∈ P₉.powersetCard r | ∃ G ∈ counterexampleSixteenSevenG, G ⊆ W ∩ P₉} =
        ∑ s ∈ range (r + 1),
          #{X₀ ∈ (univ : Finset (Fin 6)).powersetCard s |
            designSixPred X₀ (r - s)} * (3 : ℕ).choose (r - s) := by
    intro r
    have hdom : P₉.powersetCard r = (P₆ ∪ M₃).powersetCard r := by rw [hunion₂]
    rw [hdom, ← sixteenSeven_card_M3]
    simpa only [add_zero] using (congrArg card (filter_congr fun W _ ↦
      exists_mem_counterexampleSixteenSevenG_subset_iff W)).trans
      (card_sixteenSeven_split_right disjoint_sdiff_self_right r 0)
  simp only [hstep₂, hS₇er, count_designSixPred_all, sum_range_succ, sum_range_zero]; decide

/-- The $9$-th largest degree of `counterexampleSixteenSeven` equals $2023$. -/
theorem nthLargestDegree_counterexampleSixteenSeven :
    nthLargestDegree counterexampleSixteenSeven 9 = 2023 := by
  apply le_antisymm
  · rw [nthLargestDegree_le_iff_card_filter_lt (by decide) (by decide)]
    have hsub : ({v ∈ univ | 2023 < elemDegree counterexampleSixteenSeven v} :
        Finset (Fin 16)) ⊆ finInitialSegment 16 9 \ finInitialSegment 16 6 := by
      intro v hv
      have hgt : 2023 < elemDegree counterexampleSixteenSeven v := (mem_filter.mp hv).2
      rw [mem_sdiff, mem_finInitialSegment, mem_finInitialSegment]
      by_cases h6 : v.val < 6
      · rw [elemDegree_counterexampleSixteenSeven_of_lt_six v h6] at hgt; omega
      · by_cases h9 : v.val < 9
        · exact ⟨h9, h6⟩
        · rw [elemDegree_counterexampleSixteenSeven_of_nine_le v (Nat.le_of_not_lt h9)] at hgt
          omega
    exact ((card_le_card hsub).trans_eq sixteenSeven_card_M3).trans_lt (by decide)
  · rw [le_nthLargestDegree_iff_le_card_filter (by decide) (by decide)]
    have hsub : finInitialSegment 16 9 ⊆
        ({v ∈ univ | 2023 ≤ elemDegree counterexampleSixteenSeven v} : Finset (Fin 16)) := by
      intro v hv
      have h9 : v.val < 9 := mem_finInitialSegment.mp hv
      refine mem_filter.mpr ⟨mem_univ v, ?_⟩
      by_cases h6 : v.val < 6
      · rw [elemDegree_counterexampleSixteenSeven_of_lt_six v h6]
      · rw [elemDegree_counterexampleSixteenSeven_of_six_le_lt_nine v (Nat.le_of_not_lt h6) h9]
        decide
    exact (card_finInitialSegment_of_le (by decide : 9 ≤ 16)).symm.trans_le (card_le_card hsub)

/-- At $k = 7$, $n = 16 = 2k + 2$, `counterexampleSixteenSeven` satisfies
$\binom{16 - 2}{7 - 2} = 2002 < 2023 = d_9(\mathcal{F})$. -/
theorem choose_lt_nthLargestDegree_counterexampleSixteenSeven :
    (16 - 2).choose (7 - 2) < nthLargestDegree counterexampleSixteenSeven 9 := by
  rw [nthLargestDegree_counterexampleSixteenSeven]; decide

end CounterexampleSixteenSeven

/-! ### 6. Infinite odd-$k$ threshold family at $n = 2k + 1$ and refutation of $M \le 2$ -/

section OddThresholdAndNegativeAnswers

/-- For $n = 2k + 1$, the $k$-uniform threshold family consisting of all $k$-subsets of
`Fin (2 * k + 1)` whose intersection with `finInitialSegment (2 * k + 1) (k + 2)` satisfies
$k + 3 \le 2 |A \cap [k + 2]|$ (i.e., $|A \cap [k + 2]| \ge \frac{k + 3}{2}$ when $k$ is odd). -/
@[expose] def oddThresholdFamily (k : ℕ) : Finset (Finset (Fin (2 * k + 1))) :=
  {A ∈ (univ : Finset (Fin (2 * k + 1))).powersetCard k |
    k + 3 ≤ 2 * #(A ∩ finInitialSegment (2 * k + 1) (k + 2))}

/-- Definitional unfolding of `oddThresholdFamily`. -/
theorem oddThresholdFamily_def (k : ℕ) :
    oddThresholdFamily k =
      {A ∈ (univ : Finset (Fin (2 * k + 1))).powersetCard k |
        k + 3 ≤ 2 * #(A ∩ finInitialSegment (2 * k + 1) (k + 2))} := rfl

@[simp, grind =]
theorem mem_oddThresholdFamily {k : ℕ} {A : Finset (Fin (2 * k + 1))} :
    A ∈ oddThresholdFamily k ↔
      #A = k ∧ k + 3 ≤ 2 * #(A ∩ finInitialSegment (2 * k + 1) (k + 2)) := by
  simp [oddThresholdFamily_def]

/-- `oddThresholdFamily k` is $k$-uniform for every $k \in \mathbb{N}$. -/
theorem sized_oddThresholdFamily (k : ℕ) :
    (oddThresholdFamily k : Set (Finset (Fin (2 * k + 1)))).Sized k :=
  fun _A hA ↦ (mem_oddThresholdFamily.mp hA).1

/-- `oddThresholdFamily k` is intersecting for every $k \in \mathbb{N}$ by pigeonhole on
`finInitialSegment (2 * k + 1) (k + 2)`. -/
theorem intersecting_oddThresholdFamily (k : ℕ) :
    (oddThresholdFamily k : Set (Finset (Fin (2 * k + 1)))).Intersecting := by
  intro A hA B hB hdisj
  set P := finInitialSegment (2 * k + 1) (k + 2)
  have hP_le : #P ≤ k + 2 := (card_finInitialSegment _ _).trans_le (min_le_right _ _)
  have hA' : k + 3 ≤ 2 * #(A ∩ P) := (mem_oddThresholdFamily.mp (mem_coe.mp hA)).2
  have hB' : k + 3 ≤ 2 * #(B ∩ P) := (mem_oddThresholdFamily.mp (mem_coe.mp hB)).2
  have hunion : #(A ∩ P) + #(B ∩ P) ≤ k + 2 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hP_le
  omega

private lemma choose_term_strict_lt {r j : ℕ} (hj : j < r) :
    (2 * r + 1).choose j * (2 * r).choose (j + 1) <
      (2 * r + 1).choose (j + 1) * (2 * r).choose j := by
  apply Nat.lt_of_mul_lt_mul_right (a := j + 1)
  have h1 : (2 * r + 1).choose j * (2 * r).choose (j + 1) * (j + 1) =
      (2 * r + 1).choose j * (2 * r).choose j * (2 * r - j) := by
    rw [mul_assoc, Nat.choose_succ_right_eq, ← mul_assoc]
  have h2 : (2 * r + 1).choose (j + 1) * (2 * r).choose j * (j + 1) =
      (2 * r + 1).choose j * (2 * r).choose j * (2 * r + 1 - j) := by
    rw [mul_right_comm, Nat.choose_succ_right_eq, mul_right_comm]
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left (by omega)
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

private lemma choose_lt_elemDegree_oddThresholdFamily {r : ℕ} (hr : 1 ≤ r)
    {v : Fin (2 * (2 * r + 1) + 1)}
    (hv : v ∈ finInitialSegment (2 * (2 * r + 1) + 1) ((2 * r + 1) + 2)) :
    (4 * r + 1).choose (2 * r - 1) < elemDegree (oddThresholdFamily (2 * r + 1)) v := by
  rw [elemDegree_def, oddThresholdFamily_def, filter_filter,
    card_elemDegree_of_mem_prefix hv (2 * r) _ fun _ _ h ↦ by rw [h]]
  set P := finInitialSegment (2 * (2 * r + 1) + 1) ((2 * r + 1) + 2)
  set U₁ := P.erase v
  set U₂ := (univ : Finset (Fin (2 * (2 * r + 1) + 1))) \ P
  have hU₁ : #U₁ = 2 * r + 2 := by
    rw [card_erase_of_mem hv, card_finInitialSegment_of_le (by omega)]; omega
  have hU₂ : #U₂ = 2 * r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_finInitialSegment_of_le (by omega)]; omega
  have hfilt : ∀ s : ℕ,
      #{W ∈ U₁.powersetCard s | (2 * r + 1) + 3 ≤ 2 * #(insert v W ∩ P)} =
        #{W ∈ U₁.powersetCard s | r + 1 ≤ #W} := by
    intro s
    refine congrArg card (filter_congr fun W hW ↦ ?_)
    rcases mem_powersetCard.mp hW with ⟨hWsub, _⟩
    have hvnot : v ∉ W := fun hm ↦ (mem_erase.mp (hWsub hm)).1 rfl
    have hint : insert v W ∩ P = insert v W :=
      inter_eq_left.mpr (insert_subset_iff.mpr ⟨hv, hWsub.trans (erase_subset v P)⟩)
    rw [hint, card_insert_of_notMem hvnot]; omega
  simp only [hfilt, hU₂]
  rw [show range (2 * r + 1) = range ((r + 1) + r) from congrArg range (by omega), sum_range_add]
  have hzero : ∑ s ∈ range (r + 1),
      #{W ∈ U₁.powersetCard s | r + 1 ≤ #W} * (2 * r).choose (2 * r - s) = 0 := by
    refine sum_eq_zero fun s hs ↦ ?_
    have hslt : s < r + 1 := mem_range.mp hs
    have hempty : {W ∈ U₁.powersetCard s | r + 1 ≤ #W} = ∅ :=
      filter_eq_empty_iff.mpr fun W hW hle ↦ by rw [(mem_powersetCard.mp hW).2] at hle; omega
    rw [hempty, card_empty, zero_mul]
  rw [hzero, zero_add]
  have htail : ∑ i ∈ range r,
      #{W ∈ U₁.powersetCard (r + 1 + i) | r + 1 ≤ #W} *
        (2 * r).choose (2 * r - (r + 1 + i)) =
      ∑ i ∈ range r,
        (2 * r + 1).choose (r + i) * (2 * r).choose (r - 1 - i) +
      ∑ i ∈ range r,
        (2 * r + 1).choose (r + i + 1) * (2 * r).choose (r - 1 - i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hilt : i < r := mem_range.mp hi
    have hfull : {W ∈ U₁.powersetCard (r + 1 + i) | r + 1 ≤ #W} = U₁.powersetCard (r + 1 + i) :=
      filter_true_of_mem fun W hW ↦ by rw [(mem_powersetCard.mp hW).2]; omega
    rw [hfull, card_powersetCard, hU₁, show 2 * r - (r + 1 + i) = r - 1 - i by omega,
      show r + 1 + i = (r + i) + 1 by omega, show 2 * r + 2 = (2 * r + 1) + 1 by omega,
      Nat.choose_succ_succ, add_mul]
  rw [htail]
  have hreflect : ∑ i ∈ range r,
      (2 * r + 1).choose (r + i + 1) * (2 * r).choose (r - 1 - i) =
      ∑ j ∈ range r, (2 * r + 1).choose (j + 1) * (2 * r).choose j := by
    refine sum_nbij' (fun i ↦ r - 1 - i) (fun j ↦ r - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range] at hi ⊢; omega
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro i hi; simp only [mem_range] at hi; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro i hi
      simp only [mem_range] at hi
      rw [show r + i + 1 = (2 * r + 1) - (r - 1 - i + 1) by omega, Nat.choose_symm (by omega)]
  rw [hreflect]
  have hvand : (4 * r + 1).choose (2 * r - 1) =
      ∑ j ∈ range r, (2 * r + 1).choose j * (2 * r).choose (j + 1) +
        ∑ i ∈ range r, (2 * r + 1).choose (r + i) * (2 * r).choose (r - 1 - i) := by
    rw [show 4 * r + 1 = (2 * r + 1) + 2 * r by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (2 * r - 1).succ = r + r by omega, sum_range_add]
    congr 1
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < r := mem_range.mp hj
      rw [show 2 * r - 1 - j = 2 * r - (j + 1) by omega, Nat.choose_symm (by omega)]
    · refine sum_congr rfl fun i hi ↦ ?_
      have hilt : i < r := mem_range.mp hi
      rw [show 2 * r - 1 - (r + i) = r - 1 - i by omega]
  rw [hvand, add_comm (∑ j ∈ range r, _)]
  exact Nat.add_lt_add_left
    (sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hr⟩ fun j hj ↦
      choose_term_strict_lt (mem_range.mp hj)) _

/-- For every odd integer $k \ge 3$ and $n = 2k + 1$, the $(k + 2)$-th largest degree of
`oddThresholdFamily k` strictly exceeds $\binom{n - 2}{k - 2}$. -/
theorem choose_lt_nthLargestDegree_oddThresholdFamily {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    (2 * k + 1 - 2).choose (k - 2) < nthLargestDegree (oddThresholdFamily k) (k + 2) := by
  obtain ⟨r, rfl⟩ := hodd
  have hr : 1 ≤ r := by omega
  have h1 : 1 ≤ (2 * r + 1) + 2 := by omega
  have h2 : (2 * r + 1) + 2 ≤ 2 * (2 * r + 1) + 1 := by omega
  have hM_eq : (2 * (2 * r + 1) + 1 - 2).choose ((2 * r + 1) - 2) =
      (4 * r + 1).choose (2 * r - 1) := by
    rw [show 2 * (2 * r + 1) + 1 - 2 = 4 * r + 1 by omega,
      show (2 * r + 1) - 2 = 2 * r - 1 by omega]
  rw [hM_eq, Nat.lt_iff_add_one_le, le_nthLargestDegree_iff_le_card_filter h1 h2]
  have hsub : finInitialSegment (2 * (2 * r + 1) + 1) ((2 * r + 1) + 2) ⊆
      {v ∈ (univ : Finset (Fin (2 * (2 * r + 1) + 1))) |
        (4 * r + 1).choose (2 * r - 1) + 1 ≤
          elemDegree (oddThresholdFamily (2 * r + 1)) v} :=
    fun v hv ↦ mem_filter.mpr ⟨mem_univ v, choose_lt_elemDegree_oddThresholdFamily hr hv⟩
  exact (card_finInitialSegment_of_le h2).symm.trans_le (card_le_card hsub)

/-- `QuestionFiveOneAt 2` is false, witnessed by `counterexampleTenFour` at $k = 4$, $n = 10$. -/
theorem not_questionFiveOneAt_two : ¬ QuestionFiveOneAt 2 := by
  intro h
  have hle := h (k := 4) (n := 10) (by decide) sized_counterexampleTenFour
    intersecting_counterexampleTenFour
  have hcast : (((4 : ℕ) : ℤ) - 2) = ((2 : ℕ) : ℤ) := by decide
  rw [hcast, binom_natCast] at hle
  exact not_lt_of_ge hle choose_lt_nthLargestDegree_counterexampleTenFour

/-- `QuestionFiveOneAt 1` is false. -/
theorem not_questionFiveOneAt_one : ¬ QuestionFiveOneAt 1 :=
  mt (QuestionFiveOneAt.mono (by decide : 1 ≤ 2)) not_questionFiveOneAt_two

/-- `QuestionFiveOneAt 0` is false. -/
theorem not_questionFiveOneAt_zero : ¬ QuestionFiveOneAt 0 :=
  mt (QuestionFiveOneAt.mono (by decide : 0 ≤ 2)) not_questionFiveOneAt_two

end OddThresholdAndNegativeAnswers

end Papers.arxiv_2602_01692
