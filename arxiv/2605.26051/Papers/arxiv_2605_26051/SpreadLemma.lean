module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import PaperLib.Combinatorics.BooleanFunction.ParkPham
import Mathlib.Tactic

/-!
# The Spread Lemma and Disjoint Pairs in Spread Families

Self-contained formalization of the probabilistic spread lemma
(`spread_lemma_pBiasedMeasure`) and its disjoint-pair corollary
(`exists_disjoint_of_isRSpread_paper`).

The proof of `spread_lemma_pBiasedMeasure` uses the two-chains / Gibbs–Jensen
fragmentation argument: given an $r$-spread probability distribution $\nu$ on subsets of size at
most $n$ and a $\delta$-random subset $W$, replacing $R$ by
$T(R, W) := F^*(R \cup W) \setminus W$ (for a cardinality-first minimum-rank witness
$F^*(Z) \in \mathrm{supp}(\nu)$ contained in $Z$) preserves $r$-spreadness pointwise and
contracts expected cardinality by a factor of at most $(\log_2(r \delta))^{-1}$ per step whenever
$r \delta > 1$. Coupling $m$ independent $\delta$-random subsets with
$p_m = 1 - (1 - \delta)^m \le m\delta$ yields both the sharp bound with constant $1$ and the
bound with constant $5$.

## Main declarations

- `Papers.arxiv_2605_26051.spread_lemma_pBiasedMeasure_sharp`
- `Papers.arxiv_2605_26051.spread_lemma_pBiasedMeasure`
- `Papers.arxiv_2605_26051.spread_lemma_pBiasedMeasure_fin`
- `Papers.arxiv_2605_26051.spread_lemma_counterexample_small_r_delta`
- `Papers.arxiv_2605_26051.exists_disjoint_of_isRSpread_paper`
- `Papers.arxiv_2605_26051.exists_disjoint_of_isRSpread_paper_fin`

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):

- `\label{lem:spread}`: `spread_lemma_pBiasedMeasure` (together with the sharper
  `spread_lemma_pBiasedMeasure_sharp` and the `Fin N` specialization
  `spread_lemma_pBiasedMeasure_fin`; the proofs hold without requiring $1 \le n$ or $n \le N$).
- `\label{cor:spread_lemma}`: `exists_disjoint_of_isRSpread_paper` and
  `exists_disjoint_of_isRSpread_paper_fin` (holding for all $N$ without requiring $n \le N$).

## Formalization Notes

In `\label{lem:spread}` (`arXiv:2605.26051v1`), the hypotheses $r > 0$ and $0 < \delta < 1/m$ alone
are not sufficient without $1 < r \delta$ and $\mathcal{F} \neq \emptyset$:

- When $\mathcal{F} = \emptyset$, the spread inequality $|\mathcal{F}[S]| \le r^{-|S|}|\mathcal{F}|$
  holds vacuously, yet $\mu_{m\delta}(\emptyset) = 0$ can be strictly smaller than
  $1 - n (5 / \log_2(r\delta))^m$ (for example, at $n = 1, m = 2, \delta = 1/4, r = 2^{12}$).
  Nonemptiness is enforced here via `Finset.IsRSpread`.
- When $r \delta \le 1$ and $\mathcal{F}$ is nonempty, the inequality can also fail: for
  $N = n = m = 2$, $\delta = 1/4$, $r = 2^{-10}$, and $\mathcal{F} = \{\{0, 1\}\}$, one has
  $r \delta = 2^{-12} < 1$, $\mathcal{F}$ is $r$-spread, and every set in $\mathcal{F}$ has size
  at most $2$, while $\mu_{1/2}(\{W \mid \{0, 1\} \subseteq W\}) = 1/4 < 94/144 =
  1 - 2(5 / (-12))^2$ (`spread_lemma_counterexample_small_r_delta`).
  Adding $1 < r \delta$ repairs the statement.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_26051

open BooleanFunction Finset

/-! ### Rank Ordering and Canonical Witness Selection -/

section CanonicalWitness

private def finsetRank (X : Type*) [Fintype X] (A : Finset X) : ℕ :=
  A.card * (Fintype.card (Finset X) + 1) + (Fintype.equivFin (Finset X) A : ℕ)

private lemma finsetRank_card_le {X : Type*} [Fintype X] {A B : Finset X}
    (h : finsetRank X A ≤ finsetRank X B) : A.card ≤ B.card := by
  set M := Fintype.card (Finset X) + 1
  have hltB : (Fintype.equivFin (Finset X) B : ℕ) < M := Nat.lt_succ_of_lt (Fin.isLt _)
  have hmul : A.card * M < (B.card + 1) * M := by
    have hA : A.card * M ≤ finsetRank X A := Nat.le_add_right _ _
    have hB : finsetRank X B < (B.card + 1) * M := by
      dsimp only [finsetRank]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hltB _
    exact (hA.trans h).trans_lt hB
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)

private lemma finsetRank_injective (X : Type*) [Fintype X] :
    Function.Injective (finsetRank X) := by
  intro A B hEq
  have hCard : A.card = B.card :=
    le_antisymm (finsetRank_card_le hEq.le) (finsetRank_card_le hEq.ge)
  have hIdx : (Fintype.equivFin (Finset X) A : ℕ) = (Fintype.equivFin (Finset X) B : ℕ) := by
    have h1 := hEq
    dsimp only [finsetRank] at h1
    rw [hCard] at h1
    omega
  exact (Fintype.equivFin (Finset X)).injective (Fin.ext hIdx)

private def suppCandidates {X : Type*} [Fintype X] (ν : Finset X → ℝ) (Z : Finset X) :
    Finset (Finset X) :=
  by
  classical
  exact Finset.univ.filter fun F ↦ 0 < ν F ∧ F ⊆ Z

private lemma mem_suppCandidates {X : Type*} [Fintype X] {ν : Finset X → ℝ} {Z F : Finset X} :
    F ∈ suppCandidates ν Z ↔ 0 < ν F ∧ F ⊆ Z := by
  classical
  simp [suppCandidates]

private def bestSub {X : Type*} [Fintype X]
    (ν : Finset X → ℝ) (Z : Finset X) : Finset X :=
  by
  classical
  exact if h : (suppCandidates ν Z).Nonempty then
    Classical.choose (Finset.exists_min_image (suppCandidates ν Z) (finsetRank X) h)
  else ∅

private lemma bestSub_mem {X : Type*} [Fintype X]
    {ν : Finset X → ℝ} {Z : Finset X} (h : (suppCandidates ν Z).Nonempty) :
    bestSub ν Z ∈ suppCandidates ν Z := by
  classical
  simp only [bestSub, h, ↓reduceDIte]
  exact (Classical.choose_spec
    (Finset.exists_min_image (suppCandidates ν Z) (finsetRank X) h)).1

private lemma bestSub_min {X : Type*} [Fintype X]
    {ν : Finset X → ℝ} {Z : Finset X} (h : (suppCandidates ν Z).Nonempty)
    {A : Finset X} (hA : A ∈ suppCandidates ν Z) :
    finsetRank X (bestSub ν Z) ≤ finsetRank X A := by
  classical
  simp only [bestSub, h, ↓reduceDIte]
  exact (Classical.choose_spec
    (Finset.exists_min_image (suppCandidates ν Z) (finsetRank X) h)).2 A hA

private lemma bestSub_card_le {X : Type*} [Fintype X]
    {ν : Finset X → ℝ} {Z R : Finset X} (hν : 0 < ν R) (hRZ : R ⊆ Z) :
    (bestSub ν Z).card ≤ R.card := by
  have hR : R ∈ suppCandidates ν Z := mem_suppCandidates.mpr ⟨hν, hRZ⟩
  exact finsetRank_card_le (bestSub_min ⟨R, hR⟩ hR)

private lemma bestSub_eq_of_subset {X : Type*} [Fintype X]
    {ν : Finset X → ℝ} {Z Z' : Finset X} (h : (suppCandidates ν Z).Nonempty)
    (hBZ' : bestSub ν Z ⊆ Z') (hZ'Z : Z' ⊆ Z) :
    bestSub ν Z' = bestSub ν Z := by
  have hBpos : 0 < ν (bestSub ν Z) := (mem_suppCandidates.mp (bestSub_mem h)).1
  have hBinZ' : bestSub ν Z ∈ suppCandidates ν Z' := mem_suppCandidates.mpr ⟨hBpos, hBZ'⟩
  have h' : (suppCandidates ν Z').Nonempty := ⟨bestSub ν Z, hBinZ'⟩
  have hB'mem : bestSub ν Z' ∈ suppCandidates ν Z' := bestSub_mem h'
  have hB'inZ : bestSub ν Z' ∈ suppCandidates ν Z :=
    mem_suppCandidates.mpr ⟨(mem_suppCandidates.mp hB'mem).1,
      (mem_suppCandidates.mp hB'mem).2.trans hZ'Z⟩
  exact finsetRank_injective X (le_antisymm (bestSub_min h' hBinZ') (bestSub_min h hB'inZ))

end CanonicalWitness

/-! ### One-Step Gibbs–Jensen Contraction -/

section OneStepGibbs

private lemma pBiasedWeight_sdiff_le {X : Type*} [Fintype X] [DecidableEq X]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Z₀ T₀ : Finset X} (hTZ : T₀ ⊆ Z₀) :
    pBiasedWeight δ (Z₀ \ T₀) ≤ pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card := by
  have hCardDiff : (Z₀ \ T₀).card = Z₀.card - T₀.card := Finset.card_sdiff_of_subset hTZ
  have hTleZ : T₀.card ≤ Z₀.card := Finset.card_le_card hTZ
  have hZleN : Z₀.card ≤ Fintype.card X := Finset.card_le_univ Z₀
  have hNsub : Fintype.card X - (Z₀.card - T₀.card) = (Fintype.card X - Z₀.card) + T₀.card := by
    omega
  have hZeq : Z₀.card = (Z₀.card - T₀.card) + T₀.card := by omega
  have hDeltaPow : δ ^ Z₀.card = δ ^ (Z₀.card - T₀.card) * δ ^ T₀.card := by
    rw [← pow_add, ← hZeq]
  have hCancel : δ ^ T₀.card * δ⁻¹ ^ T₀.card = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hδ0.ne', one_pow]
  have hIdentity : pBiasedWeight δ (Z₀ \ T₀) =
      pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card * (1 - δ) ^ T₀.card := by
    rw [pBiasedWeight_def, pBiasedWeight_def, hCardDiff, hNsub, pow_add, hDeltaPow]
    calc δ ^ (Z₀.card - T₀.card) * ((1 - δ) ^ (Fintype.card X - Z₀.card) * (1 - δ) ^ T₀.card)
        = δ ^ (Z₀.card - T₀.card) * 1 * (1 - δ) ^ (Fintype.card X - Z₀.card) *
            (1 - δ) ^ T₀.card := by ring
      _ = δ ^ (Z₀.card - T₀.card) * (δ ^ T₀.card * δ⁻¹ ^ T₀.card) *
            (1 - δ) ^ (Fintype.card X - Z₀.card) * (1 - δ) ^ T₀.card := by rw [hCancel]
      _ = δ ^ (Z₀.card - T₀.card) * δ ^ T₀.card * (1 - δ) ^ (Fintype.card X - Z₀.card) *
            δ⁻¹ ^ T₀.card * (1 - δ) ^ T₀.card := by ring
  rw [hIdentity]
  have hOneSubLe : (1 - δ) ^ T₀.card ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hδ1.le) (by linarith)
  have hBaseNonneg : 0 ≤ pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card :=
    mul_nonneg (pBiasedWeight_nonneg ⟨hδ0.le, hδ1.le⟩ Z₀) (pow_nonneg (inv_nonneg.mpr hδ0.le) _)
  calc pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card * (1 - δ) ^ T₀.card
      ≤ pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card * 1 := mul_le_mul_of_nonneg_left hOneSubLe hBaseNonneg
    _ = pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card := mul_one _

private def stepZ {X : Type*} [Fintype X] [DecidableEq X]
    (ν : Finset X → ℝ) (R W : Finset X) : Finset X :=
  W ∪ bestSub ν (R ∪ W)

private def stepT {X : Type*} [Fintype X] [DecidableEq X]
    (ν : Finset X → ℝ) (R W : Finset X) : Finset X :=
  bestSub ν (R ∪ W) \ W

private def pairProb {X : Type*} [Fintype X] [DecidableEq X]
    (ν : Finset X → ℝ) (δ : ℝ) (Z₀ T₀ : Finset X) : ℝ :=
  by
  classical
  exact ∑ R : Finset X, ∑ W : Finset X,
    if 0 < ν R ∧ stepZ ν R W = Z₀ ∧ stepT ν R W = T₀ then ν R * pBiasedWeight δ W else 0

private def refProb {X : Type*} [Fintype X] [DecidableEq X]
    (ν : Finset X → ℝ) (δ : ℝ) (Z₀ T₀ : Finset X) : ℝ :=
  by
  classical
  exact if (suppCandidates ν Z₀).Nonempty ∧ T₀ ⊆ bestSub ν Z₀ then
    pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card
  else 0

private lemma pairProb_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {δ : ℝ} (hδIcc : δ ∈ Set.Icc (0 : ℝ) 1) (ν : Finset X → ℝ)
    (hν_nonneg : ∀ R, 0 ≤ ν R) (Z₀ T₀ : Finset X) : 0 ≤ pairProb ν δ Z₀ T₀ := by
  classical
  refine Finset.sum_nonneg fun R _ ↦ Finset.sum_nonneg fun W _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hν_nonneg R) (pBiasedWeight_nonneg hδIcc W)
  · exact le_rfl

private lemma refProb_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {δ : ℝ} (hδIcc : δ ∈ Set.Icc (0 : ℝ) 1) (ν : Finset X → ℝ) (Z₀ T₀ : Finset X) :
    0 ≤ refProb ν δ Z₀ T₀ := by
  classical
  dsimp only [refProb]
  split_ifs
  · exact mul_nonneg (pBiasedWeight_nonneg hδIcc Z₀) (by positivity)
  · exact le_rfl

private lemma pairProb_sum_mul {X : Type*} [Fintype X] [DecidableEq X]
    (ν : Finset X → ℝ) (δ : ℝ) (f : Finset X → Finset X → ℝ) :
    (∑ Z₀ : Finset X, ∑ T₀ : Finset X, pairProb ν δ Z₀ T₀ * f Z₀ T₀) =
      ∑ R : Finset X, ∑ W : Finset X,
        if 0 < ν R then ν R * pBiasedWeight δ W * f (stepZ ν R W) (stepT ν R W) else 0 := by
  classical
  simp only [pairProb, Finset.sum_mul]
  let g : Finset X → Finset X → Finset X → Finset X → ℝ := fun Z₀ T₀ R W ↦
    (if 0 < ν R ∧ stepZ ν R W = Z₀ ∧ stepT ν R W = T₀ then ν R * pBiasedWeight δ W else 0) *
      f Z₀ T₀
  have hSwap : (∑ Z₀ : Finset X, ∑ T₀ : Finset X, ∑ R : Finset X, ∑ W : Finset X, g Z₀ T₀ R W) =
      ∑ R : Finset X, ∑ W : Finset X, ∑ Z₀ : Finset X, ∑ T₀ : Finset X,
        if 0 < ν R then
          if stepZ ν R W = Z₀ ∧ stepT ν R W = T₀ then ν R * pBiasedWeight δ W * f Z₀ T₀ else 0
        else 0 := by
    calc ∑ Z₀, ∑ T₀, ∑ R, ∑ W, g Z₀ T₀ R W
        = ∑ Z₀, ∑ R, ∑ T₀, ∑ W, g Z₀ T₀ R W := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ R, ∑ Z₀, ∑ T₀, ∑ W, g Z₀ T₀ R W := Finset.sum_comm
      _ = ∑ R, ∑ Z₀, ∑ W, ∑ T₀, g Z₀ T₀ R W :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ R, ∑ W, ∑ Z₀, ∑ T₀, g Z₀ T₀ R W := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun W _ ↦
          Finset.sum_congr rfl fun Z₀ _ ↦ Finset.sum_congr rfl fun T₀ _ ↦ by
            by_cases hνR : 0 < ν R <;>
              by_cases hEq : stepZ ν R W = Z₀ ∧ stepT ν R W = T₀ <;>
              simp [g, hνR, hEq]
  rw [hSwap]
  refine Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
  by_cases hνR : 0 < ν R <;> simp [hνR, ite_and]

private lemma pairProb_sum_eq_one {X : Type*} [Fintype X] [DecidableEq X]
    (ν : Finset X → ℝ) (hν_nonneg : ∀ R, 0 ≤ ν R) (hν_sum : ∑ R : Finset X, ν R = 1) (δ : ℝ) :
    ∑ Z₀ : Finset X, ∑ T₀ : Finset X, pairProb ν δ Z₀ T₀ = 1 := by
  have h1 := pairProb_sum_mul ν δ (fun _ _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1]
  have hZero : ∀ R W : Finset X,
      (if 0 < ν R then ν R * pBiasedWeight δ W else 0) = ν R * pBiasedWeight δ W := fun R W ↦ by
    by_cases hνR : 0 < ν R
    · simp [hνR]
    · have hEq0 : ν R = 0 := le_antisymm (not_lt.mp hνR) (hν_nonneg R)
      simp [hEq0]
  simp_rw [hZero, ← Finset.mul_sum, sum_pBiasedWeight_eq_one, mul_one, hν_sum]

private lemma sum_refProb_le_one {X : Type*} [Fintype X] [DecidableEq X]
    {δ : ℝ} (hδIcc : δ ∈ Set.Icc (0 : ℝ) 1) (ν : Finset X → ℝ) :
    ∑ Z₀ : Finset X, ∑ T₀ : Finset X, refProb ν δ Z₀ T₀ ≤ 1 := by
  classical
  calc ∑ Z₀ : Finset X, ∑ T₀ : Finset X, refProb ν δ Z₀ T₀
      ≤ ∑ Z₀ : Finset X, pBiasedWeight δ Z₀ := by
        refine Finset.sum_le_sum fun Z₀ _ ↦ ?_
        by_cases hZ : (suppCandidates ν Z₀).Nonempty
        · have hEq : (∑ T₀ : Finset X, refProb ν δ Z₀ T₀) =
              ∑ T₀ ∈ (bestSub ν Z₀).powerset,
                pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card := by
            calc ∑ T₀ : Finset X, refProb ν δ Z₀ T₀
                = ∑ T₀ : Finset X, if T₀ ∈ (bestSub ν Z₀).powerset then
                    pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card else 0 := by
                  refine Finset.sum_congr rfl fun T₀ _ ↦ ?_
                  simp [refProb, hZ, Finset.mem_powerset]
              _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hEq, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
            show ((2 ^ (bestSub ν Z₀).card : ℕ) : ℝ) *
                (pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card) =
              pBiasedWeight δ Z₀ * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ (bestSub ν Z₀).card by
              push_cast; rw [mul_pow]; ring,
            mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
        · simp [refProb, hZ, pBiasedWeight_nonneg hδIcc Z₀]
    _ = 1 := sum_pBiasedWeight_eq_one δ

private lemma pairProb_gibbs_bound {X : Type*} [Fintype X] [DecidableEq X]
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrδ : 1 < r * δ)
    (ν : Finset X → ℝ) (hν_nonneg : ∀ R, 0 ≤ ν R)
    (hν_spread : ∀ S : Finset X, (∑ R : Finset X, if S ⊆ R then ν R else 0) ≤ r⁻¹ ^ S.card)
    (Z₀ T₀ : Finset X) :
    pairProb ν δ Z₀ T₀ - refProb ν δ Z₀ T₀ ≤
      pairProb ν δ Z₀ T₀ * ((bestSub ν Z₀).card * Real.log 2 - T₀.card * Real.log (r * δ)) := by
  classical
  have hδIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, hδ1.le⟩
  have hrδ_pos : 0 < r * δ := lt_trans zero_lt_one hrδ
  by_cases hp0 : pairProb ν δ Z₀ T₀ = 0
  · rw [hp0, zero_mul, zero_sub]
    exact neg_nonpos.mpr (refProb_nonneg hδIcc ν Z₀ T₀)
  · have hp_pos : 0 < pairProb ν δ Z₀ T₀ :=
      lt_of_le_of_ne (pairProb_nonneg hδIcc ν hν_nonneg Z₀ T₀) (Ne.symm hp0)
    have hWit : ∃ R₀ W₀ : Finset X, 0 < ν R₀ ∧ stepZ ν R₀ W₀ = Z₀ ∧ stepT ν R₀ W₀ = T₀ := by
      by_contra hNo; push Not at hNo
      exact hp0 (Finset.sum_eq_zero fun R _ ↦ Finset.sum_eq_zero fun W _ ↦ by
        by_cases hνR : 0 < ν R <;> by_cases hZ : stepZ ν R W = Z₀
        · simp [hνR, hZ, hNo R W hνR hZ]
        · simp [hνR, hZ]
        · simp [hνR]
        · simp [hνR])
    obtain ⟨R₀, W₀, hνR₀, hZ₀, hT₀⟩ := hWit
    have hCand₀ : (suppCandidates ν (R₀ ∪ W₀)).Nonempty :=
      ⟨R₀, mem_suppCandidates.mpr ⟨hνR₀, Finset.subset_union_left⟩⟩
    have hB₀mem := bestSub_mem hCand₀
    have hB_eq : bestSub ν Z₀ = bestSub ν (R₀ ∪ W₀) := by
      rw [← hZ₀]
      exact bestSub_eq_of_subset hCand₀ Finset.subset_union_right
        (Finset.union_subset Finset.subset_union_right (mem_suppCandidates.mp hB₀mem).2)
    have hCandZ₀ : (suppCandidates ν Z₀).Nonempty := ⟨bestSub ν Z₀, mem_suppCandidates.mpr
      ⟨hB_eq ▸ (mem_suppCandidates.mp hB₀mem).1, hB_eq ▸ hZ₀ ▸ Finset.subset_union_right⟩⟩
    have hTsubB : T₀ ⊆ bestSub ν Z₀ := hT₀ ▸ hB_eq ▸ Finset.sdiff_subset
    have hTsubZ : T₀ ⊆ Z₀ := hT₀ ▸ hZ₀ ▸ Finset.sdiff_subset.trans Finset.subset_union_right
    have hq_eq : refProb ν δ Z₀ T₀ = pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card := by
      simp [refProb, hCandZ₀, hTsubB]
    have hW_pos : 0 < pBiasedWeight δ Z₀ := pBiasedWeight_pos ⟨hδ0, hδ1⟩ Z₀
    have hq_pos : 0 < refProb ν δ Z₀ T₀ := by rw [hq_eq]; positivity
    have hp_term_le : ∀ R W : Finset X,
        (if 0 < ν R ∧ stepZ ν R W = Z₀ ∧ stepT ν R W = T₀ then ν R * pBiasedWeight δ W else 0) ≤
          if W = Z₀ \ T₀ ∧ T₀ ⊆ R then ν R * pBiasedWeight δ (Z₀ \ T₀) else 0 := fun R W ↦ by
      by_cases hCond : 0 < ν R ∧ stepZ ν R W = Z₀ ∧ stepT ν R W = T₀
      · obtain ⟨hνR, hZ, hT⟩ := hCond
        have hW_eq : W = Z₀ \ T₀ := by
          rw [← hZ, ← hT]; ext x
          simp only [stepZ, stepT, Finset.mem_sdiff, Finset.mem_union]; tauto
        have hCandRW : (suppCandidates ν (R ∪ W)).Nonempty :=
          ⟨R, mem_suppCandidates.mpr ⟨hνR, Finset.subset_union_left⟩⟩
        have hSubRW : bestSub ν (R ∪ W) ⊆ R ∪ W := (mem_suppCandidates.mp (bestSub_mem hCandRW)).2
        have hTR : T₀ ⊆ R := fun x hx ↦ by
          obtain ⟨hxB, hxW⟩ := Finset.mem_sdiff.mp (hT.symm ▸ hx)
          exact (Finset.mem_union.mp (hSubRW hxB)).resolve_right hxW
        have hL : (if 0 < ν R ∧ stepZ ν R W = Z₀ ∧ stepT ν R W = T₀
            then ν R * pBiasedWeight δ W else 0) = ν R * pBiasedWeight δ W := by simp [hνR, hZ, hT]
        have hR : (if W = Z₀ \ T₀ ∧ T₀ ⊆ R then ν R * pBiasedWeight δ (Z₀ \ T₀) else 0) =
            ν R * pBiasedWeight δ (Z₀ \ T₀) := by simp [hW_eq, hTR]
        rw [hL, hR, hW_eq]
      · simp only [hCond, ↓reduceIte]
        split_ifs
        · exact mul_nonneg (hν_nonneg R) (pBiasedWeight_nonneg hδIcc (Z₀ \ T₀))
        · exact le_rfl
    have hp_ub : pairProb ν δ Z₀ T₀ ≤ pBiasedWeight δ Z₀ * (r * δ)⁻¹ ^ T₀.card := by
      calc pairProb ν δ Z₀ T₀
          ≤ ∑ R : Finset X, ∑ W : Finset X,
              if W = Z₀ \ T₀ ∧ T₀ ⊆ R then ν R * pBiasedWeight δ (Z₀ \ T₀) else 0 :=
            Finset.sum_le_sum fun R _ ↦ Finset.sum_le_sum fun W _ ↦ hp_term_le R W
        _ = (∑ R : Finset X, if T₀ ⊆ R then ν R else 0) * pBiasedWeight δ (Z₀ \ T₀) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun R _ ↦ by by_cases hTR : T₀ ⊆ R <;> simp [hTR]
        _ ≤ r⁻¹ ^ T₀.card * pBiasedWeight δ (Z₀ \ T₀) :=
            mul_le_mul_of_nonneg_right (hν_spread T₀) (pBiasedWeight_nonneg hδIcc (Z₀ \ T₀))
        _ ≤ r⁻¹ ^ T₀.card * (pBiasedWeight δ Z₀ * δ⁻¹ ^ T₀.card) :=
            mul_le_mul_of_nonneg_left (pBiasedWeight_sdiff_le hδ0 hδ1 hTsubZ)
              (pow_nonneg (inv_nonneg.mpr hr.le) _)
        _ = pBiasedWeight δ Z₀ * (r * δ)⁻¹ ^ T₀.card := by rw [mul_inv, mul_pow]; ring
    have hRatio_le : pairProb ν δ Z₀ T₀ / refProb ν δ Z₀ T₀ ≤
        (2 : ℝ) ^ (bestSub ν Z₀).card / (r * δ) ^ T₀.card := by
      rw [hq_eq]
      have hW_ne : pBiasedWeight δ Z₀ ≠ 0 := hW_pos.ne'
      have hrδ_ne : (r * δ) ^ T₀.card ≠ 0 := pow_ne_zero _ hrδ_pos.ne'
      calc pairProb ν δ Z₀ T₀ / (pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card)
          ≤ (pBiasedWeight δ Z₀ * (r * δ)⁻¹ ^ T₀.card) /
              (pBiasedWeight δ Z₀ * (2 : ℝ)⁻¹ ^ (bestSub ν Z₀).card) :=
            div_le_div_of_nonneg_right hp_ub (by positivity)
        _ = (2 : ℝ) ^ (bestSub ν Z₀).card / (r * δ) ^ T₀.card := by
            rw [inv_pow, inv_pow]; field_simp [hW_ne, hrδ_ne]
    have hGibbs : pairProb ν δ Z₀ T₀ - refProb ν δ Z₀ T₀ ≤
        pairProb ν δ Z₀ T₀ * Real.log (pairProb ν δ Z₀ T₀ / refProb ν δ Z₀ T₀) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have h2 : Real.log (refProb ν δ Z₀ T₀ / pairProb ν δ Z₀ T₀) =
          -Real.log (pairProb ν δ Z₀ T₀ / refProb ν δ Z₀ T₀) := by rw [← inv_div, Real.log_inv]
      have h3 := mul_le_mul_of_nonneg_left (h2 ▸ h1) hp_pos.le
      have h4 : pairProb ν δ Z₀ T₀ * (refProb ν δ Z₀ T₀ / pairProb ν δ Z₀ T₀ - 1) =
          refProb ν δ Z₀ T₀ - pairProb ν δ Z₀ T₀ := by field_simp [hp_pos.ne']
      linarith
    have hLog_le : Real.log (pairProb ν δ Z₀ T₀ / refProb ν δ Z₀ T₀) ≤
        (bestSub ν Z₀).card * Real.log 2 - T₀.card * Real.log (r * δ) := by
      have h1 := Real.log_le_log (div_pos hp_pos hq_pos) hRatio_le
      have h2 : Real.log ((2 : ℝ) ^ (bestSub ν Z₀).card / (r * δ) ^ T₀.card) =
          (bestSub ν Z₀).card * Real.log 2 - T₀.card * Real.log (r * δ) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      exact h1.trans_eq h2
    exact hGibbs.trans (mul_le_mul_of_nonneg_left hLog_le hp_pos.le)

private lemma one_step_spread_expected_card_le {X : Type*} [Fintype X] [DecidableEq X]
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrδ : 1 < r * δ)
    (ν : Finset X → ℝ) (hν_nonneg : ∀ R, 0 ≤ ν R)
    (hν_sum : ∑ R : Finset X, ν R = 1)
    (hν_spread : ∀ S : Finset X, (∑ R : Finset X, if S ⊆ R then ν R else 0) ≤ r⁻¹ ^ S.card) :
    ∑ R : Finset X, ∑ W : Finset X,
        ν R * pBiasedWeight δ W * ((stepT ν R W).card : ℝ) ≤
      (Real.logb 2 (r * δ))⁻¹ * ∑ R : Finset X, ν R * (R.card : ℝ) := by
  have hδIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, hδ1.le⟩
  have hDiffSum : 0 ≤ ∑ Z₀ : Finset X, ∑ T₀ : Finset X,
      pairProb ν δ Z₀ T₀ * ((bestSub ν Z₀).card * Real.log 2 - T₀.card * Real.log (r * δ)) := by
    have hpSum := pairProb_sum_eq_one ν hν_nonneg hν_sum δ
    have hqSum := sum_refProb_le_one hδIcc ν
    have h0 : 0 ≤ ∑ Z₀ : Finset X, ∑ T₀ : Finset X,
        (pairProb ν δ Z₀ T₀ - refProb ν δ Z₀ T₀) := by
      simp_rw [Finset.sum_sub_distrib]
      linarith
    exact h0.trans (Finset.sum_le_sum fun Z₀ _ ↦ Finset.sum_le_sum fun T₀ _ ↦
      pairProb_gibbs_bound hr hδ0 hδ1 hrδ ν hν_nonneg hν_spread Z₀ T₀)
  rw [pairProb_sum_mul] at hDiffSum
  have hStepBound : (∑ R : Finset X, ∑ W : Finset X,
      if 0 < ν R then
        ν R * pBiasedWeight δ W *
          ((bestSub ν (stepZ ν R W)).card * Real.log 2 - (stepT ν R W).card * Real.log (r * δ))
      else 0) ≤
      ∑ R : Finset X, ∑ W : Finset X,
        ν R * pBiasedWeight δ W *
          (R.card * Real.log 2 - (stepT ν R W).card * Real.log (r * δ)) := by
    refine Finset.sum_le_sum fun R _ ↦ Finset.sum_le_sum fun W _ ↦ ?_
    by_cases hνR : 0 < ν R
    · simp only [hνR, ↓reduceIte]
      have hCandRW : (suppCandidates ν (R ∪ W)).Nonempty :=
        ⟨R, mem_suppCandidates.mpr ⟨hνR, Finset.subset_union_left⟩⟩
      have hBsub : bestSub ν (R ∪ W) ⊆ R ∪ W := (mem_suppCandidates.mp (bestSub_mem hCandRW)).2
      have hBestEq : bestSub ν (stepZ ν R W) = bestSub ν (R ∪ W) :=
        bestSub_eq_of_subset hCandRW Finset.subset_union_right
          (Finset.union_subset Finset.subset_union_right hBsub)
      have hCardNat : (bestSub ν (stepZ ν R W)).card ≤ R.card := by
        rw [hBestEq]; exact bestSub_card_le hνR Finset.subset_union_left
      have hCardLe : ((bestSub ν (stepZ ν R W)).card : ℝ) ≤ (R.card : ℝ) := by
        exact_mod_cast hCardNat
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν_nonneg R) (pBiasedWeight_nonneg hδIcc W))
      linarith [mul_le_mul_of_nonneg_right hCardLe (Real.log_pos one_lt_two).le]
    · have hEq0 : ν R = 0 := le_antisymm (not_lt.mp hνR) (hν_nonneg R)
      simp [hEq0]
  have hTotal := hDiffSum.trans hStepBound
  have hSplit :
      (∑ R : Finset X, ∑ W : Finset X,
        ν R * pBiasedWeight δ W *
          (R.card * Real.log 2 - (stepT ν R W).card * Real.log (r * δ))) =
        Real.log 2 * (∑ R : Finset X, ν R * (R.card : ℝ)) -
          Real.log (r * δ) * (∑ R : Finset X, ∑ W : Finset X,
            ν R * pBiasedWeight δ W * ((stepT ν R W).card : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      calc ∑ W : Finset X, ν R * pBiasedWeight δ W * ((R.card : ℝ) * Real.log 2)
          = (∑ W : Finset X, pBiasedWeight δ W) * (ν R * (R.card : ℝ) * Real.log 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun W _ ↦ by ring
        _ = Real.log 2 * (ν R * (R.card : ℝ)) := by rw [sum_pBiasedWeight_eq_one, one_mul]; ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun W _ ↦ by ring
  rw [hSplit] at hTotal
  have hDiv : ∑ R : Finset X, ∑ W : Finset X,
      ν R * pBiasedWeight δ W * ((stepT ν R W).card : ℝ) ≤
      (Real.log 2 / Real.log (r * δ)) * ∑ R : Finset X, ν R * (R.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos hrδ)]
    linarith
  have hLogbInv : (Real.logb 2 (r * δ))⁻¹ = Real.log 2 / Real.log (r * δ) := by
    rw [Real.logb, inv_div]
  rwa [hLogbInv]

end OneStepGibbs

/-! ### Multi-Step Chain Induction and Coupling -/

section ChainInduction

private def pushLaw {X : Type*} (ℱ : Finset (Finset X)) (f : Finset X → Finset X)
    (R : Finset X) : ℝ :=
  by
  classical
  exact ∑ F ∈ ℱ, if f F = R then (ℱ.card : ℝ)⁻¹ else 0

private lemma pushLaw_nonneg {X : Type*} (ℱ : Finset (Finset X))
    (f : Finset X → Finset X) (R : Finset X) : 0 ≤ pushLaw ℱ f R := by
  classical
  exact Finset.sum_nonneg fun F _ ↦ by
    split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg ℱ.card); exact le_rfl]

private lemma pushLaw_sum {X : Type*} [Fintype X] {ℱ : Finset (Finset X)} (hℱ : ℱ.Nonempty)
    (f : Finset X → Finset X) : ∑ R : Finset X, pushLaw ℱ f R = 1 := by
  classical
  simp only [pushLaw]
  rw [Finset.sum_comm]
  have hEach : ∀ F ∈ ℱ, (∑ R : Finset X, if f F = R then (ℱ.card : ℝ)⁻¹ else 0) =
      (ℱ.card : ℝ)⁻¹ := fun F _ ↦ by simp
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hℱ.card_pos.ne')

private lemma pushLaw_sum_mul {X : Type*} [Fintype X] (ℱ : Finset (Finset X))
    (f : Finset X → Finset X) (g : Finset X → ℝ) :
    ∑ R : Finset X, pushLaw ℱ f R * g R = ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * g (f F) := by
  classical
  simp only [pushLaw, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun F _ ↦ by simp

private lemma pushLaw_pos_of_mem {X : Type*} {ℱ : Finset (Finset X)}
    (f : Finset X → Finset X) {F : Finset X} (hF : F ∈ ℱ) :
    0 < pushLaw ℱ f (f F) := by
  classical
  have hPos : (0 : ℝ) < (ℱ.card : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Finset.Nonempty.card_pos ⟨F, hF⟩)
  rw [pushLaw]
  refine lt_of_lt_of_le hPos ?_
  simpa using Finset.single_le_sum (f := fun F' ↦ if f F' = f F then (ℱ.card : ℝ)⁻¹ else 0)
    (fun F' _ ↦ by split_ifs; exacts [hPos.le, le_rfl]) hF

private lemma exists_of_pushLaw_pos {X : Type*} {ℱ : Finset (Finset X)}
    {f : Finset X → Finset X} {R : Finset X} (h : 0 < pushLaw ℱ f R) :
    ∃ F ∈ ℱ, f F = R := by
  classical
  by_contra hNo; push Not at hNo
  have h0 : pushLaw ℱ f R = 0 := by
    rw [pushLaw]; exact Finset.sum_eq_zero fun F hF ↦ by simp [hNo F hF]
  linarith

private lemma pushLaw_spread_of_subset {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℝ} {ℱ : Finset (Finset X)} {f g : Finset X → Finset X}
    (hSub : ∀ F ∈ ℱ, g F ⊆ f F)
    (hSpread : ∀ S : Finset X, (∑ R : Finset X, if S ⊆ R then pushLaw ℱ f R else 0) ≤ r⁻¹ ^ S.card)
    (S : Finset X) :
    (∑ R : Finset X, if S ⊆ R then pushLaw ℱ g R else 0) ≤ r⁻¹ ^ S.card := by
  have hRewrite : ∀ (h : Finset X → Finset X),
      (∑ R : Finset X, if S ⊆ R then pushLaw ℱ h R else 0) =
        ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * (if S ⊆ h F then 1 else 0) := fun h ↦ by
    rw [← pushLaw_sum_mul ℱ h (fun R ↦ if S ⊆ R then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
  rw [hRewrite g]
  calc ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * (if S ⊆ g F then (1 : ℝ) else 0)
      ≤ ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * (if S ⊆ f F then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun F hF ↦ mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        by_cases hSg : S ⊆ g F
        · simp [hSg, hSg.trans (hSub F hF)]
        · split_ifs <;> linarith
    _ = ∑ R : Finset X, if S ⊆ R then pushLaw ℱ f R else 0 := (hRewrite f).symm
    _ ≤ r⁻¹ ^ S.card := hSpread S

private def chainSet {X : Type*} [Fintype X] [DecidableEq X] (ℱ : Finset (Finset X)) :
    (j : ℕ) → Finset X → (Fin j → Finset X) → Finset X
  | 0, F, _ => F
  | j + 1, F, w =>
      stepT (pushLaw ℱ (fun F' ↦ chainSet ℱ j F' (Fin.init w)))
        (chainSet ℱ j F (Fin.init w)) (w (Fin.last j))

private def snocEquiv (j : ℕ) (α : Type*) : (Fin j → α) × α ≃ (Fin (j + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun w := (Fin.init w, w (Fin.last j))
  left_inv p := Prod.ext (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc]) (by simp)
  right_inv w := Fin.snoc_init_self w

private lemma prod_snoc {j : ℕ} {α : Type*} (g : α → ℝ) (w : Fin j → α) (W : α) :
    (∏ i : Fin (j + 1), g (Fin.snoc (α := fun _ ↦ α) w W i)) =
      (∏ i : Fin j, g (w i)) * g W := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc]
  · simp

private lemma biUnion_snoc {X : Type*} [DecidableEq X] {j : ℕ}
    (w : Fin j → Finset X) (W : Finset X) :
    Finset.univ.biUnion (Fin.snoc w W) = Finset.univ.biUnion w ∪ W := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr (by simpa using hi)
    | cast k => exact Or.inl ⟨k, by simpa using hi⟩
  · rintro (⟨k, hk⟩ | hW)
    · exact ⟨k.castSucc, by simpa using hk⟩
    · exact ⟨Fin.last j, by simpa using hW⟩

private lemma chainSet_spread_and_cover {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℝ} {ℱ : Finset (Finset X)} (hℱ : ℱ.IsRSpread r) :
    ∀ (j : ℕ) (w : Fin j → Finset X),
      (∀ S : Finset X,
        (∑ R : Finset X, if S ⊆ R then pushLaw ℱ (fun F ↦ chainSet ℱ j F w) R else 0) ≤
          r⁻¹ ^ S.card) ∧
      (∀ F ∈ ℱ, ∃ F' ∈ ℱ, F' ⊆ chainSet ℱ j F w ∪ Finset.univ.biUnion w)
  | 0, w => by
    refine ⟨fun S ↦ ?_, fun F hF ↦ ⟨F, hF, Finset.subset_union_left⟩⟩
    have hEq : (∑ R : Finset X, if S ⊆ R then pushLaw ℱ (fun F ↦ chainSet ℱ 0 F w) R else 0) =
        ((ℱ.starAt S).card : ℝ) * (ℱ.card : ℝ)⁻¹ := by
      have h1 : (∑ R : Finset X, if S ⊆ R then pushLaw ℱ (fun F ↦ chainSet ℱ 0 F w) R else 0) =
          ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * (if S ⊆ F then (1 : ℝ) else 0) := by
        dsimp only [chainSet]
        rw [← pushLaw_sum_mul ℱ (fun F ↦ F) (fun R ↦ if S ⊆ R then (1 : ℝ) else 0)]
        exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
      have hFilt : ℱ.filter (S ⊆ ·) = ℱ.starAt S := by ext F; simp [Finset.mem_starAt]
      calc (∑ R : Finset X, if S ⊆ R then pushLaw ℱ (fun F ↦ chainSet ℱ 0 F w) R else 0)
          = ∑ F ∈ ℱ, if S ⊆ F then (ℱ.card : ℝ)⁻¹ else 0 := by
            rw [h1]; exact Finset.sum_congr rfl fun F _ ↦ by split_ifs <;> simp
        _ = ((ℱ.starAt S).card : ℝ) * (ℱ.card : ℝ)⁻¹ := by
            rw [← Finset.sum_filter, hFilt, Finset.sum_const, nsmul_eq_mul]
    rw [hEq]
    have hℱpos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hℱ.2.1.card_pos
    calc ((ℱ.starAt S).card : ℝ) * (ℱ.card : ℝ)⁻¹
        ≤ (r⁻¹ ^ S.card * (ℱ.card : ℝ)) * (ℱ.card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hℱ.2.2 S) (inv_nonneg.mpr hℱpos.le)
      _ = r⁻¹ ^ S.card := by field_simp [hℱpos.ne']
  | j + 1, w => by
    obtain ⟨ihSpread, ihCover⟩ := chainSet_spread_and_cover hℱ j (Fin.init w)
    let w₀ := Fin.init w; let W := w (Fin.last j)
    let ν := pushLaw ℱ (fun F' ↦ chainSet ℱ j F' w₀)
    have hCandOf : ∀ F ∈ ℱ, (suppCandidates ν (chainSet ℱ j F w₀ ∪ W)).Nonempty := fun F hF ↦
      ⟨chainSet ℱ j F w₀, mem_suppCandidates.mpr
        ⟨pushLaw_pos_of_mem _ hF, Finset.subset_union_left⟩⟩
    have hSub : ∀ F ∈ ℱ, chainSet ℱ (j + 1) F w ⊆ chainSet ℱ j F w₀ := fun F hF ↦ by
      have hBsub := (mem_suppCandidates.mp (bestSub_mem (hCandOf F hF))).2
      intro x hx
      obtain ⟨hxB, hxW⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (hBsub hxB)).resolve_right hxW
    refine ⟨pushLaw_spread_of_subset hSub ihSpread, fun F hF ↦ ?_⟩
    have hBpos : 0 < ν (bestSub ν (chainSet ℱ j F w₀ ∪ W)) :=
      (mem_suppCandidates.mp (bestSub_mem (hCandOf F hF))).1
    obtain ⟨F₀, hF₀, hF₀eq⟩ := exists_of_pushLaw_pos hBpos
    obtain ⟨F', hF', hF'sub⟩ := ihCover F₀ hF₀
    refine ⟨F', hF', hF'sub.trans ?_⟩
    have hwEq : Finset.univ.biUnion w = Finset.univ.biUnion w₀ ∪ W := by
      have hSnoc : w = Fin.snoc w₀ W := (Fin.snoc_init_self w).symm
      conv_lhs => rw [hSnoc]
      exact biUnion_snoc w₀ W
    rw [hwEq, hF₀eq]
    intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxU
    · by_cases hxW : x ∈ W
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxW)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxB, hxW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxU)

private lemma chainSet_expected_card_le {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} {r δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hrδ : 1 < r * δ)
    {ℱ : Finset (Finset X)} (hℱ : ℱ.IsRSpread r) (hsz : ∀ F ∈ ℱ, F.card ≤ n) :
    ∀ j : ℕ,
      ∑ w : Fin j → Finset X,
          (∏ i : Fin j, pBiasedWeight δ (w i)) *
            (∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ j F w).card : ℝ)) ≤
        (Real.logb 2 (r * δ))⁻¹ ^ j * (n : ℝ)
  | 0 => by
    simp only [pow_zero, one_mul]
    rw [Fintype.sum_unique]
    have hProd : ∀ w : Fin 0 → Finset X, ∏ i : Fin 0, pBiasedWeight δ (w i) = 1 :=
      fun _ ↦ Finset.prod_empty
    rw [hProd, one_mul]
    calc ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ 0 F default).card : ℝ)
        ≤ ∑ _F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * (n : ℝ) := by
          refine Finset.sum_le_sum fun F hF ↦ mul_le_mul_of_nonneg_left ?_
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          exact_mod_cast hsz F hF
      _ = (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hPos : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hℱ.2.1.card_pos.ne'
          field_simp [hPos]
  | j + 1 => by
    have ih := chainSet_expected_card_le hδ0 hδ1 hrδ hℱ hsz j
    let curAvg : (Fin j → Finset X) → ℝ := fun w₀ ↦
      ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ j F w₀).card : ℝ)
    let nextAvg : (Fin j → Finset X) → Finset X → ℝ := fun w₀ W ↦
      ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ *
        ((stepT (pushLaw ℱ (fun F' ↦ chainSet ℱ j F' w₀)) (chainSet ℱ j F w₀) W).card : ℝ)
    have hSplit :
        (∑ w : Fin (j + 1) → Finset X, (∏ i : Fin (j + 1), pBiasedWeight δ (w i)) *
            (∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ (j + 1) F w).card : ℝ))) =
          ∑ w₀ : Fin j → Finset X, (∏ i : Fin j, pBiasedWeight δ (w₀ i)) *
            (∑ W : Finset X, pBiasedWeight δ W * nextAvg w₀ W) := by
      rw [← Fintype.sum_equiv (snocEquiv j (Finset X)) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      dsimp only [snocEquiv, Equiv.coe_fn_mk, nextAvg]
      rw [prod_snoc (pBiasedWeight δ) w₀ W, mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      simp [chainSet, Fin.init_snoc, Fin.snoc_last]
    have hStep : ∀ w₀ : Fin j → Finset X,
        (∑ W : Finset X, pBiasedWeight δ W * nextAvg w₀ W) ≤
          (Real.logb 2 (r * δ))⁻¹ * curAvg w₀ := fun w₀ ↦ by
      let f : Finset X → Finset X := fun F ↦ chainSet ℱ j F w₀
      let ν := pushLaw ℱ f
      have hLHS : (∑ W : Finset X, pBiasedWeight δ W * nextAvg w₀ W) =
          ∑ R : Finset X, ∑ W : Finset X, ν R * pBiasedWeight δ W * ((stepT ν R W).card : ℝ) := by
        calc ∑ W : Finset X, pBiasedWeight δ W * nextAvg w₀ W
            = ∑ W : Finset X, ∑ F ∈ ℱ,
                (ℱ.card : ℝ)⁻¹ * (pBiasedWeight δ W * ((stepT ν (f F) W).card : ℝ)) := by
              refine Finset.sum_congr rfl fun W _ ↦ ?_
              dsimp only [nextAvg]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun F _ ↦ by ring
          _ = ∑ W : Finset X, ∑ R : Finset X,
                ν R * (pBiasedWeight δ W * ((stepT ν R W).card : ℝ)) :=
              Finset.sum_congr rfl fun W _ ↦ (pushLaw_sum_mul ℱ f
                (fun R ↦ pBiasedWeight δ W * ((stepT ν R W).card : ℝ))).symm
          _ = _ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun W _ ↦ by ring
      have hRHS : (∑ R : Finset X, ν R * (R.card : ℝ)) = curAvg w₀ :=
        pushLaw_sum_mul ℱ f (fun R ↦ (R.card : ℝ))
      rw [hLHS, ← hRHS]
      exact one_step_spread_expected_card_le hℱ.1 hδ0 hδ1 hrδ ν
        (pushLaw_nonneg ℱ f) (pushLaw_sum hℱ.2.1 f) (chainSet_spread_and_cover hℱ j w₀).1
    have hδIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, hδ1.le⟩
    have hLogbNonneg : 0 ≤ (Real.logb 2 (r * δ))⁻¹ :=
      inv_nonneg.mpr (Real.logb_pos one_lt_two hrδ).le
    rw [hSplit]
    calc ∑ w₀ : Fin j → Finset X, (∏ i : Fin j, pBiasedWeight δ (w₀ i)) *
            (∑ W : Finset X, pBiasedWeight δ W * nextAvg w₀ W)
        ≤ ∑ w₀ : Fin j → Finset X, (∏ i : Fin j, pBiasedWeight δ (w₀ i)) *
            ((Real.logb 2 (r * δ))⁻¹ * curAvg w₀) :=
          Finset.sum_le_sum fun w₀ _ ↦ mul_le_mul_of_nonneg_left (hStep w₀)
            (Finset.prod_nonneg fun i _ ↦ pBiasedWeight_nonneg hδIcc (w₀ i))
      _ = (Real.logb 2 (r * δ))⁻¹ * ∑ w₀ : Fin j → Finset X,
            (∏ i : Fin j, pBiasedWeight δ (w₀ i)) * curAvg w₀ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w₀ _ ↦ by ring
      _ ≤ (Real.logb 2 (r * δ))⁻¹ * ((Real.logb 2 (r * δ))⁻¹ ^ j * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hLogbNonneg
      _ = (Real.logb 2 (r * δ))⁻¹ ^ (j + 1) * (n : ℝ) := by rw [pow_succ']; ring

private lemma pBiasedMeasure_one_sub_pow_eq {X : Type*} [Fintype X] [DecidableEq X]
    (δ : ℝ) : ∀ (m : ℕ) (𝒢 : Set (Finset X)),
      pBiasedMeasure (1 - (1 - δ) ^ m) 𝒢 =
        ∑ w : Fin m → Finset X,
          (∏ i : Fin m, pBiasedWeight δ (w i)) *
            (by classical exact if Finset.univ.biUnion w ∈ 𝒢 then 1 else 0)
  | 0, 𝒢 => by
    classical
    simp only [pow_zero, sub_self, pBiasedMeasure_zero]
    rw [Fintype.sum_unique]
    have hProd : ∀ w : Fin 0 → Finset X, ∏ i : Fin 0, pBiasedWeight δ (w i) = 1 :=
      fun _ ↦ Finset.prod_empty
    have hUnion : ∀ w : Fin 0 → Finset X, (Finset.univ : Finset (Fin 0)).biUnion w = ∅ :=
      fun _ ↦ by simp
    rw [hProd, hUnion, one_mul]
  | m + 1, 𝒢 => by
    classical
    have hProbEq : 1 - (1 - δ) ^ (m + 1) = (1 - (1 - δ) ^ m) + δ - (1 - (1 - δ) ^ m) * δ := by
      rw [pow_succ]; ring
    rw [hProbEq, pBiasedMeasure_union_coupling]
    have hRHS : (∑ w : Fin (m + 1) → Finset X,
          (∏ i : Fin (m + 1), pBiasedWeight δ (w i)) *
            (if Finset.univ.biUnion w ∈ 𝒢 then 1 else 0)) =
        ∑ W : Finset X, pBiasedWeight δ W * ∑ w : Fin m → Finset X,
          (∏ i : Fin m, pBiasedWeight δ (w i)) *
            (if Finset.univ.biUnion w ∪ W ∈ 𝒢 then 1 else 0) := by
      rw [← Fintype.sum_equiv (snocEquiv m (Finset X)) _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [snocEquiv, Equiv.coe_fn_mk]
      rw [prod_snoc (pBiasedWeight δ) w W]; simp only [biUnion_snoc]; ring
    rw [hRHS]
    calc ∑ A : Finset X, pBiasedWeight (1 - (1 - δ) ^ m) A *
          pBiasedMeasure δ {B : Finset X | A ∪ B ∈ 𝒢}
        = ∑ A : Finset X, pBiasedWeight (1 - (1 - δ) ^ m) A *
            ∑ W : Finset X, if A ∪ W ∈ 𝒢 then pBiasedWeight δ W else 0 :=
          Finset.sum_congr rfl fun A _ ↦ by simp only [pBiasedMeasure_def, Set.mem_ofPred_eq]
      _ = ∑ W : Finset X, pBiasedWeight δ W *
            ∑ A : Finset X, if A ∪ W ∈ 𝒢 then pBiasedWeight (1 - (1 - δ) ^ m) A else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun A _ ↦ by
            split_ifs <;> simp [mul_comm]
      _ = ∑ W : Finset X, pBiasedWeight δ W *
            pBiasedMeasure (1 - (1 - δ) ^ m) {A : Finset X | A ∪ W ∈ 𝒢} :=
          Finset.sum_congr rfl fun W _ ↦ by simp only [pBiasedMeasure_def, Set.mem_ofPred_eq]
      _ = _ := Finset.sum_congr rfl fun W _ ↦ by
          rw [pBiasedMeasure_one_sub_pow_eq δ m {A : Finset X | A ∪ W ∈ 𝒢}]
          simp [Set.mem_ofPred_eq]

private lemma one_sub_pow_le_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    1 - (1 - δ) ^ m ≤ (m : ℝ) * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hPow : (1 - δ) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ1) (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

end ChainInduction

/-! ### Spread Lemma -/

section SpreadLemma

/-- Sharp form of the probabilistic spread lemma: if $\mathcal{F}$ is a nonempty $r$-spread
family of subsets of size at most $n$, $m \ge 1$, $0 < \delta < 1/m$, and $1 < r \delta$, then a
$(m\delta)$-random subset $W \subseteq X$ contains a member of $\mathcal{F}$ with probability at
least $1 - n (\log_2(r\delta))^{-m}$. -/
theorem spread_lemma_pBiasedMeasure_sharp {X : Type*} [Fintype X] [DecidableEq X]
    {n m : ℕ} {r δ : ℝ} {ℱ : Finset (Finset X)}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hmδ : (m : ℝ) * δ < 1) (hrδ : 1 < r * δ)
    (hℱ : ℱ.IsRSpread r) (hsz : ∀ F ∈ ℱ, F.card ≤ n) :
    1 - (n : ℝ) * (Real.logb 2 (r * δ))⁻¹ ^ m ≤
      pBiasedMeasure ((m : ℝ) * δ) {W : Finset X | ∃ F ∈ ℱ, F ⊆ W} := by
  classical
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδ1 : δ < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hδ0.le hm_ge) hmδ
  have hδIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0.le, hδ1.le⟩
  set pm : ℝ := 1 - (1 - δ) ^ m
  set 𝒰 : Set (Finset X) := {W : Finset X | ∃ F ∈ ℱ, F ⊆ W}
  have hpmIcc : pm ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hδ1.le) (by linarith)),
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hδ1.le) m)⟩
  have hmδIcc : (m : ℝ) * δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hmδ.le⟩
  have hpm_le : pm ≤ (m : ℝ) * δ := one_sub_pow_le_mul hδ0.le hδ1.le m
  have hUp : IsUpperSet 𝒰 := fun _ _ hSub ⟨F, hF, hFW⟩ ↦ ⟨F, hF, hFW.trans hSub⟩
  have hMono : pBiasedMeasure pm 𝒰 ≤ pBiasedMeasure ((m : ℝ) * δ) 𝒰 :=
    monotoneOn_pBiasedMeasure hUp hpmIcc hmδIcc hpm_le
  have hCompl : 1 - pBiasedMeasure pm 𝒰 =
      ∑ w : Fin m → Finset X, (∏ i : Fin m, pBiasedWeight δ (w i)) *
        (if ∃ F ∈ ℱ, F ⊆ Finset.univ.biUnion w then 0 else 1) := by
    rw [← pBiasedMeasure_compl, pBiasedMeasure_one_sub_pow_eq δ m 𝒰ᶜ]
    exact Finset.sum_congr rfl fun w _ ↦ by
      by_cases hw : ∃ F ∈ ℱ, F ⊆ Finset.univ.biUnion w <;> simp [𝒰, hw]
  have hPointwise : ∀ w : Fin m → Finset X,
      (if ∃ F ∈ ℱ, F ⊆ Finset.univ.biUnion w then (0 : ℝ) else 1) ≤
        ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ m F w).card : ℝ) := fun w ↦ by
    by_cases hw : ∃ F ∈ ℱ, F ⊆ Finset.univ.biUnion w
    · simp only [hw, ↓reduceIte]
      exact Finset.sum_nonneg fun F _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    · simp only [hw, ↓reduceIte]
      have hCardGe1 : ∀ F ∈ ℱ, (1 : ℝ) ≤ ((chainSet ℱ m F w).card : ℝ) := fun F hF ↦ by
        obtain ⟨F', hF', hF'sub⟩ := (chainSet_spread_and_cover hℱ m w).2 F hF
        have hNe : (chainSet ℱ m F w).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hEmpty ↦
          hw ⟨F', hF', by rwa [hEmpty, Finset.empty_union] at hF'sub⟩
        exact_mod_cast hNe.card_pos
      calc (1 : ℝ) = ∑ _F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact (mul_inv_cancel₀ (by exact_mod_cast hℱ.2.1.card_pos.ne')).symm
        _ ≤ ∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ m F w).card : ℝ) :=
            Finset.sum_le_sum fun F hF ↦ mul_le_mul_of_nonneg_left (hCardGe1 F hF)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hFailBound : 1 - pBiasedMeasure pm 𝒰 ≤ (n : ℝ) * (Real.logb 2 (r * δ))⁻¹ ^ m := by
    calc 1 - pBiasedMeasure pm 𝒰
        ≤ ∑ w : Fin m → Finset X, (∏ i : Fin m, pBiasedWeight δ (w i)) *
            (∑ F ∈ ℱ, (ℱ.card : ℝ)⁻¹ * ((chainSet ℱ m F w).card : ℝ)) := by
          rw [hCompl]
          exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hPointwise w)
            (Finset.prod_nonneg fun i _ ↦ pBiasedWeight_nonneg hδIcc (w i))
      _ ≤ (Real.logb 2 (r * δ))⁻¹ ^ m * (n : ℝ) := chainSet_expected_card_le hδ0 hδ1 hrδ hℱ hsz m
      _ = (n : ℝ) * (Real.logb 2 (r * δ))⁻¹ ^ m := mul_comm _ _
  linarith

/-- **Spread Lemma**: if $\mathcal{F}$ is a nonempty $r$-spread family of subsets of size at most
$n$, $m \ge 1$, $0 < \delta < 1/m$, and $1 < r \delta$, then a $(m\delta)$-random subset
$W \subseteq X$ contains a member of $\mathcal{F}$ with probability at least
$1 - n (5 / \log_2(r\delta))^m$. -/
theorem spread_lemma_pBiasedMeasure {X : Type*} [Fintype X] [DecidableEq X]
    {n m : ℕ} {r δ : ℝ} {ℱ : Finset (Finset X)}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hmδ : (m : ℝ) * δ < 1) (hrδ : 1 < r * δ)
    (hℱ : ℱ.IsRSpread r) (hsz : ∀ F ∈ ℱ, F.card ≤ n) :
    1 - (n : ℝ) * (5 / Real.logb 2 (r * δ)) ^ m ≤
      pBiasedMeasure ((m : ℝ) * δ) {W : Finset X | ∃ F ∈ ℱ, F ⊆ W} := by
  have hSharp := spread_lemma_pBiasedMeasure_sharp hm hδ0 hmδ hrδ hℱ hsz
  have hLogPos : 0 < Real.logb 2 (r * δ) := Real.logb_pos one_lt_two hrδ
  have hBaseLe : (Real.logb 2 (r * δ))⁻¹ ≤ 5 / Real.logb 2 (r * δ) := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hLogPos.le
  have hPowLe : (Real.logb 2 (r * δ))⁻¹ ^ m ≤ (5 / Real.logb 2 (r * δ)) ^ m :=
    pow_le_pow_left₀ (inv_nonneg.mpr hLogPos.le) hBaseLe m
  have hMulLe : (n : ℝ) * (Real.logb 2 (r * δ))⁻¹ ^ m ≤
      (n : ℝ) * (5 / Real.logb 2 (r * δ)) ^ m :=
    mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg n)
  linarith

/-- Specialization of the Spread Lemma (`spread_lemma_pBiasedMeasure`) to the
canonical ground set `Fin N`. -/
theorem spread_lemma_pBiasedMeasure_fin {N n m : ℕ} {r δ : ℝ} {ℱ : Finset (Finset (Fin N))}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hmδ : (m : ℝ) * δ < 1) (hrδ : 1 < r * δ)
    (hℱ : ℱ.IsRSpread r) (hsz : ∀ F ∈ ℱ, F.card ≤ n) :
    1 - (n : ℝ) * (5 / Real.logb 2 (r * δ)) ^ m ≤
      pBiasedMeasure ((m : ℝ) * δ) {W : Finset (Fin N) | ∃ F ∈ ℱ, F ⊆ W} :=
  spread_lemma_pBiasedMeasure hm hδ0 hmδ hrδ hℱ hsz

/-- Counterexample showing that $1 < r \delta$ cannot be omitted from the Spread Lemma: for
$N = n = m = 2$, $\delta = 1/4$, $r = 2^{-10}$, and $\mathcal{F} = \{\{0, 1\}\}$, $\mathcal{F}$ is
$r$-spread with every member of cardinality at most $2$ and $0 < \delta < 1/m$, yet
$\mu_{1/2}(\{W \mid \{0, 1\} \subseteq W\}) = 1/4 < 94/144 = 1 - 2 (5 / \log_2(r\delta))^2$. -/
theorem spread_lemma_counterexample_small_r_delta :
    let ℱ : Finset (Finset (Fin 2)) := {{0, 1}}
    let r : ℝ := (2 : ℝ) ^ (-10 : ℤ)
    let δ : ℝ := 1 / 4
    let n : ℕ := 2
    let m : ℕ := 2
    1 ≤ n ∧ n ≤ 2 ∧ 1 ≤ m ∧ 0 < δ ∧ (m : ℝ) * δ < 1 ∧
      ℱ.IsRSpread r ∧ (∀ F ∈ ℱ, F.card ≤ n) ∧
      pBiasedMeasure ((m : ℝ) * δ) {W : Finset (Fin 2) | ∃ F ∈ ℱ, F ⊆ W} <
        1 - (n : ℝ) * (5 / Real.logb 2 (r * δ)) ^ m := by
  intro ℱ r δ n m
  have hrPos : 0 < r := by positivity
  have hSpread : ℱ.IsRSpread r := by
    refine ⟨hrPos, ⟨{0, 1}, by simp [ℱ]⟩, fun S ↦ ?_⟩
    have hStarLe : ((ℱ.starAt S).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card (Finset.starAt_subset ℱ S)).trans (by simp [ℱ])
    have hrInvGe1 : (1 : ℝ) ≤ r⁻¹ := by dsimp only [r]; norm_num
    have hRhsGe1 : 1 ≤ r⁻¹ ^ S.card * (ℱ.card : ℝ) := by
      have hCardℱ : (ℱ.card : ℝ) = 1 := by simp [ℱ]
      rw [hCardℱ, mul_one]
      exact one_le_pow₀ hrInvGe1
    exact hStarLe.trans hRhsGe1
  have hFamEq : {W : Finset (Fin 2) | ∃ F ∈ ℱ, F ⊆ W} = principalUpper {(0 : Fin 2), 1} := by
    ext W; simp [ℱ, mem_principalUpper_iff]
  have hMeas : pBiasedMeasure ((m : ℝ) * δ) {W : Finset (Fin 2) | ∃ F ∈ ℱ, F ⊆ W} = 1 / 4 := by
    rw [hFamEq, pBiasedMeasure_principalUpper]
    have hCard : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
    rw [hCard]; dsimp only [m, δ]; norm_num
  have hLogb : Real.logb 2 (r * δ) = -12 := by
    have hProd : r * δ = (2 : ℝ) ^ (-12 : ℝ) := by dsimp only [r, δ]; norm_num
    rw [hProd, Real.logb_rpow zero_lt_two one_lt_two.ne']
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [δ], by norm_num [m, δ],
    hSpread, fun F hF ↦ ?_, ?_⟩
  · simp only [ℱ, Finset.mem_singleton] at hF; rw [hF]; decide
  · rw [hMeas, hLogb]; dsimp only [n, m]; norm_num

end SpreadLemma

/-! ### Disjoint Pairs in Spread Families -/

section DisjointSpreadPairs

/-- **Disjoint pairs in spread families**: any two nonempty $r$-spread families
$\mathcal{G}_1, \mathcal{G}_2$ of subsets of cardinality at most $n \ge 1$ with
$r \ge 2^{12} \log_2(2n)$ admit a disjoint pair $G_1 \in \mathcal{G}_1$,
$G_2 \in \mathcal{G}_2$. -/
theorem exists_disjoint_of_isRSpread_paper {α : Type*} [DecidableEq α]
    {n : ℕ} {r : ℝ} {𝒢₁ 𝒢₂ : Finset (Finset α)}
    (hn : 1 ≤ n)
    (h𝒢₁ : 𝒢₁.IsRSpread r) (h𝒢₂ : 𝒢₂.IsRSpread r)
    (hsz₁ : ∀ A ∈ 𝒢₁, #A ≤ n) (hsz₂ : ∀ B ∈ 𝒢₂, #B ≤ n)
    (hr : (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ r) :
    ∃ G₁ ∈ 𝒢₁, ∃ G₂ ∈ 𝒢₂, Disjoint G₁ G₂ := by
  have hLogLe : (Nat.log 2 n + 1 : ℝ) ≤ Real.logb 2 (2 * n : ℝ) := by
    have hPowLe : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ (2 * n : ℝ) := by
      rw [pow_succ']
      have hNat : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      linarith
    have h1 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) = (Nat.log 2 n + 1 : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_cast
    rw [← h1]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) hPowLe
  have hLogNonneg : 0 ≤ (Nat.log 2 n + 1 : ℝ) := by positivity
  have hr32 : 32 * (Nat.log 2 n + 1 : ℝ) ≤ r := by
    calc 32 * (Nat.log 2 n + 1 : ℝ)
        ≤ (2 : ℝ) ^ 12 * (Nat.log 2 n + 1 : ℝ) := by nlinarith
      _ ≤ (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) := by gcongr
      _ ≤ r := hr
  exact exists_disjoint_of_isRSpread h𝒢₁ h𝒢₂ hsz₁ hsz₂ hr32

/-- Specialization of `exists_disjoint_of_isRSpread_paper` to the ground set `Fin N`. -/
theorem exists_disjoint_of_isRSpread_paper_fin {N n : ℕ} {r : ℝ}
    {𝒢₁ 𝒢₂ : Finset (Finset (Fin N))}
    (hn : 1 ≤ n)
    (h𝒢₁ : 𝒢₁.IsRSpread r) (h𝒢₂ : 𝒢₂.IsRSpread r)
    (hsz₁ : ∀ A ∈ 𝒢₁, #A ≤ n) (hsz₂ : ∀ B ∈ 𝒢₂, #B ≤ n)
    (hr : (2 : ℝ) ^ 12 * Real.logb 2 (2 * n : ℝ) ≤ r) :
    ∃ G₁ ∈ 𝒢₁, ∃ G₂ ∈ 𝒢₂, Disjoint G₁ G₂ :=
  exists_disjoint_of_isRSpread_paper hn h𝒢₁ h𝒢₂ hsz₁ hsz₂ hr

end DisjointSpreadPairs

end Papers.arxiv_2605_26051

end
end
