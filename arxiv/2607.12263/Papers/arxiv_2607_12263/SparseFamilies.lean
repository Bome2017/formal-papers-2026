module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Random sets
   are close to low-discrepancy sets", arXiv:2607.12263v1, https://arxiv.org/abs/2607.12263v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.IteratedThinning
public import Papers.arxiv_2607_12263.BinomialCoupling

import PaperLib.Combinatorics.Discrepancy.OnlinePartialColoring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Low-Discrepancy Subset Selection for Sparse Set Families

This module formalizes sparse set-family discrepancy under both independent Bernoulli subset
sampling and uniform fixed-cardinality subset sampling:

1. **Sparse set families (`Papers.arxiv_2607_12263.IsSparseFamily`)**: a family
   $A_0, \dots, A_{D-1} \subseteq \mathrm{Fin}\,N$ is $s$-sparse if every point
   $i \in \mathrm{Fin}\,N$ lies in at most $s$ of the sets $A_j$.
2. **Deterministic cardinality adjustment (`Papers.arxiv_2607_12263.adjustToCard`)**: adjusts a
   candidate subset $Q_0 \subseteq \mathrm{Fin}\,N$ to cardinality $n \le N$ by adding the
   smallest available elements outside $Q_0$ when $|Q_0| \le n$, or removing elements outside $S$
   first and then inside $S$ when $|Q_0| > n$, preserving $|Q \cap S| \ge |Q_0 \cap S| -
   (|S| - n)_+$ and $|Q_0 \triangle Q| = ||Q_0| - n|$.
3. **Iterated thinning (`Papers.arxiv_2607_12263.proposition_partial_coloring`,
   `Papers.arxiv_2607_12263.lemma_full_coloring`,
   `Papers.arxiv_2607_12263.proposition_iterated_thinning`)**: unconditional theorems
   instantiating online partial coloring, full coloring, and iterated thinning.
4. **Bernoulli sparse selection (`Papers.arxiv_2607_12263.bernoulli_sparse_selection`)**:
   applies iterated thinning to the scaled incidence vectors of
   $\{A_0, \dots, A_{D-1}\} \cup \{\mathrm{Fin}\,N\}$ and adjusts the resulting subset to
   cardinality $n$.
5. **Uniform fixed-cardinality sparse selection
   (`Papers.arxiv_2607_12263.sparse_families_discrepancy`)**: composes the Bernoulli selection
   kernel with `Papers.arxiv_2607_12263.depoissonizationKernel` to achieve expected overlap at
   least $n(1 - \delta) - 2\sqrt{n}$ with a uniform $n$-element subset $S$.

## Main declarations

* `Papers.arxiv_2607_12263.IsSparseFamily`, `Papers.arxiv_2607_12263.isSparseFamily_iff`,
  `Papers.arxiv_2607_12263.isSparseFamily_zero_iff`,
  `Papers.arxiv_2607_12263.IsSparseFamily.mono`.
* `Papers.arxiv_2607_12263.adjustToCard` and its cardinality, symmetric-difference, and overlap
  preservation lemmas.
* `Papers.arxiv_2607_12263.sparseFamilyConst`,
  `Papers.arxiv_2607_12263.sparseFamilyConst_def`,
  `Papers.arxiv_2607_12263.sparseFamilyConst_pos`.
* `Papers.arxiv_2607_12263.proposition_partial_coloring`,
  `Papers.arxiv_2607_12263.lemma_full_coloring`,
  `Papers.arxiv_2607_12263.proposition_iterated_thinning`.
* `Papers.arxiv_2607_12263.bernoulli_sparse_selection`.
* `Papers.arxiv_2607_12263.sparse_families_discrepancy`.

## Source correspondence

* `main.tex`:
  Proposition 1 (`\label{fisher}`, `proposition_partial_coloring`), Lemma 1
  (`\label{full_coloring}`, `lemma_full_coloring`), Proposition 2 (`\label{summary_vectors}`,
  `proposition_iterated_thinning`), Lemma 2 (`\label{lem:bernoulli-sparse}`,
  `bernoulli_sparse_selection`), and Theorem 2 (`\label{thm_sparse}`,
  `sparse_families_discrepancy`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_12263

private lemma integrable_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  classical
  cases nonempty_fintype α
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x : α, ‖f x‖)
    (ae_of_all _ fun x ↦ ?_)
  exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x)

private lemma integral_comp_eq_integral_compProd {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (f : β → ℝ) :
    ∫ b, f b ∂(κ ∘ₘ μ) = ∫ a, (∫ b, f b ∂(κ a)) ∂μ := by
  have hsnd : κ ∘ₘ μ = (μ ⊗ₘ κ).snd := by
    ext s hs
    rw [MeasureTheory.Measure.bind_apply hs κ.aemeasurable, Measure.snd_apply hs,
      Measure.compProd_apply (measurable_snd hs)]
    rfl
  rw [hsnd, Measure.snd, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,
    Measure.integral_compProd (integrable_of_finite _ _)]

/-! ### 1. Sparse Set Families -/

section SparseFamily

/-- A family `A : Fin D → Finset (Fin N)` is `s`-sparse if every point `i : Fin N` belongs to at
most `s` members of the family. -/
@[expose] def IsSparseFamily {N D : ℕ} (A : Fin D → Finset (Fin N)) (s : ℕ) : Prop :=
  ∀ i : Fin N, (Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card ≤ s

/-- Characterization of `IsSparseFamily` by pointwise fiber cardinalities. -/
@[grind =]
theorem isSparseFamily_iff {N D : ℕ} (A : Fin D → Finset (Fin N)) (s : ℕ) :
    IsSparseFamily A s ↔ ∀ i : Fin N, (Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card ≤ s :=
  Iff.rfl

/-- A family of subsets is `0`-sparse if and only if every member set is empty. -/
theorem isSparseFamily_zero_iff {N D : ℕ} (A : Fin D → Finset (Fin N)) :
    IsSparseFamily A 0 ↔ ∀ j : Fin D, A j = ∅ := by
  constructor
  · intro h j
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    have hmem : j ∈ Finset.univ.filter fun j' : Fin D ↦ i ∈ A j' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩
    have hpos : 1 ≤ (Finset.univ.filter fun j' : Fin D ↦ i ∈ A j').card :=
      Finset.card_pos.mpr ⟨j, hmem⟩
    exact Nat.not_succ_le_zero 0 (hpos.trans (h i))
  · intro h i
    have hemp : (Finset.univ.filter fun j : Fin D ↦ i ∈ A j) = ∅ := by
      ext j
      simp [h j]
    simp [hemp]

/-- Monotonicity of `IsSparseFamily` in the sparsity parameter `s`. -/
theorem IsSparseFamily.mono {N D : ℕ} {A : Fin D → Finset (Fin N)} {s₁ s₂ : ℕ}
    (h : IsSparseFamily A s₁) (hs : s₁ ≤ s₂) :
    IsSparseFamily A s₂ :=
  fun i ↦ (h i).trans hs

end SparseFamily

/-! ### 2. Deterministic Cardinality Adjustment -/

section AdjustToCard

private lemma toFinset_take_sort_subset {N : ℕ} (k : ℕ) (U : Finset (Fin N)) :
    ((U.sort (· ≤ ·)).take k).toFinset ⊆ U := by
  intro x hx
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

private lemma card_toFinset_take_sort {N : ℕ} (k : ℕ) (U : Finset (Fin N)) :
    ((U.sort (· ≤ ·)).take k).toFinset.card = min k U.card := by
  rw [List.toFinset_card_of_nodup ((U.sort_nodup (· ≤ ·)).take),
    List.length_take, Finset.length_sort]

/-- Deterministically adjusts a subset `Q₀ : Finset (Fin N)` to cardinality `n` (when `n ≤ N`):
* if `Q₀.card ≤ n`, adds the first `n - Q₀.card` elements of `Finset.univ \ Q₀` in increasing
  order;
* if `n < Q₀.card`, removes the first `min (Q₀.card - n) (Q₀ \ S).card` elements of `Q₀ \ S`
  and then the first `(Q₀.card - n) - (Q₀ \ S).card` elements of `Q₀ ∩ S`. -/
@[expose] def adjustToCard (N n : ℕ) (S Q₀ : Finset (Fin N)) : Finset (Fin N) :=
  if Q₀.card ≤ n then
    Q₀ ∪ (((Finset.univ \ Q₀).sort (· ≤ ·)).take (n - Q₀.card)).toFinset
  else
    let rem := Q₀.card - n
    let R₁ := (((Q₀ \ S).sort (· ≤ ·)).take rem).toFinset
    let R₂ := (((Q₀ ∩ S).sort (· ≤ ·)).take (rem - (Q₀ \ S).card)).toFinset
    Q₀ \ (R₁ ∪ R₂)

/-- Definitional unfolding of `adjustToCard`. -/
theorem adjustToCard_def (N n : ℕ) (S Q₀ : Finset (Fin N)) :
    adjustToCard N n S Q₀ =
      if Q₀.card ≤ n then
        Q₀ ∪ (((Finset.univ \ Q₀).sort (· ≤ ·)).take (n - Q₀.card)).toFinset
      else
        let rem := Q₀.card - n
        let R₁ := (((Q₀ \ S).sort (· ≤ ·)).take rem).toFinset
        let R₂ := (((Q₀ ∩ S).sort (· ≤ ·)).take (rem - (Q₀ \ S).card)).toFinset
        Q₀ \ (R₁ ∪ R₂) :=
  rfl

/-- When `Q₀.card ≤ n`, `adjustToCard N n S Q₀` contains `Q₀`. -/
theorem subset_adjustToCard_of_card_le {N n : ℕ} (S : Finset (Fin N)) {Q₀ : Finset (Fin N)}
    (h : Q₀.card ≤ n) :
    Q₀ ⊆ adjustToCard N n S Q₀ := by
  rw [adjustToCard_def, ite_eq_left h]
  exact Finset.subset_union_left

/-- When `n < Q₀.card`, `adjustToCard N n S Q₀` is a subset of `Q₀`. -/
theorem adjustToCard_subset_of_lt_card {N n : ℕ} (S : Finset (Fin N)) {Q₀ : Finset (Fin N)}
    (h : n < Q₀.card) :
    adjustToCard N n S Q₀ ⊆ Q₀ := by
  rw [adjustToCard_def, ite_eq_right (not_le.mpr h)]
  exact Finset.sdiff_subset

/-- Whenever `n ≤ N`, `adjustToCard N n S Q₀` has cardinality `n`. -/
theorem card_adjustToCard {N n : ℕ} (hn : n ≤ N) (S Q₀ : Finset (Fin N)) :
    (adjustToCard N n S Q₀).card = n := by
  by_cases h : Q₀.card ≤ n
  · rw [adjustToCard_def, ite_eq_left h]
    have hdisj :
        Disjoint Q₀ (((Finset.univ \ Q₀).sort (· ≤ ·)).take (n - Q₀.card)).toFinset := by
      refine Finset.disjoint_left.mpr fun x hxQ hxT ↦ ?_
      exact (Finset.mem_sdiff.mp (toFinset_take_sort_subset _ _ hxT)).2 hxQ
    have hcomp : (Finset.univ \ Q₀).card = N - Q₀.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q₀), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj, card_toFinset_take_sort, hcomp, min_eq_left (by omega)]
    omega
  · rw [adjustToCard_def, ite_eq_right h]
    have hlt : n < Q₀.card := not_le.mp h
    set rem := Q₀.card - n
    set R₁ := (((Q₀ \ S).sort (· ≤ ·)).take rem).toFinset
    set R₂ := (((Q₀ ∩ S).sort (· ≤ ·)).take (rem - (Q₀ \ S).card)).toFinset
    have hR₁_sub : R₁ ⊆ Q₀ \ S := toFinset_take_sort_subset _ _
    have hR₂_sub : R₂ ⊆ Q₀ ∩ S := toFinset_take_sort_subset _ _
    have hR_sub : R₁ ∪ R₂ ⊆ Q₀ :=
      Finset.union_subset (hR₁_sub.trans Finset.sdiff_subset)
        (hR₂_sub.trans Finset.inter_subset_left)
    have hdisj : Disjoint R₁ R₂ := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      exact (Finset.mem_sdiff.mp (hR₁_sub hx1)).2 (Finset.mem_inter.mp (hR₂_sub hx2)).2
    have hpart : (Q₀ \ S).card + (Q₀ ∩ S).card = Q₀.card := Finset.card_sdiff_add_card_inter Q₀ S
    have hR₁_card : R₁.card = min rem (Q₀ \ S).card := card_toFinset_take_sort _ _
    have hR₂_card : R₂.card = rem - (Q₀ \ S).card := by
      rw [card_toFinset_take_sort, min_eq_left]
      omega
    have hR_card : (R₁ ∪ R₂).card = rem := by
      rw [Finset.card_union_of_disjoint hdisj, hR₁_card, hR₂_card]
      omega
    rw [Finset.card_sdiff_of_subset hR_sub, hR_card]
    omega

/-- When `Q₀.card ≤ n ≤ N`, the symmetric difference between `Q₀` and `adjustToCard N n S Q₀` has
cardinality `n - Q₀.card`. -/
theorem card_symmDiff_adjustToCard_of_card_le {N n : ℕ} (hn : n ≤ N) (S : Finset (Fin N))
    {Q₀ : Finset (Fin N)} (h : Q₀.card ≤ n) :
    (symmDiff Q₀ (adjustToCard N n S Q₀)).card = n - Q₀.card := by
  have hsub : Q₀ ⊆ adjustToCard N n S Q₀ := subset_adjustToCard_of_card_le S h
  have hsd : symmDiff Q₀ (adjustToCard N n S Q₀) = adjustToCard N n S Q₀ \ Q₀ := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · exact False.elim (hx2 (hsub hx1))
      · exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩
      exact Or.inr ⟨hx1, hx2⟩
  rw [hsd, Finset.card_sdiff_of_subset hsub, card_adjustToCard hn S Q₀]

/-- When `n < Q₀.card`, the symmetric difference between `Q₀` and `adjustToCard N n S Q₀` has
cardinality `Q₀.card - n`. -/
theorem card_symmDiff_adjustToCard_of_lt_card {N n : ℕ} (S : Finset (Fin N)) {Q₀ : Finset (Fin N)}
    (h : n < Q₀.card) :
    (symmDiff Q₀ (adjustToCard N n S Q₀)).card = Q₀.card - n := by
  have hsub : adjustToCard N n S Q₀ ⊆ Q₀ := adjustToCard_subset_of_lt_card S h
  have hsd : symmDiff Q₀ (adjustToCard N n S Q₀) = Q₀ \ adjustToCard N n S Q₀ := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
      · exact ⟨hx1, hx2⟩
      · exact False.elim (hx2 (hsub hx1))
    · rintro ⟨hx1, hx2⟩
      exact Or.inl ⟨hx1, hx2⟩
  have hnN : n ≤ N := le_trans h.le ((Finset.card_le_univ Q₀).trans_eq (Fintype.card_fin N))
  rw [hsd, Finset.card_sdiff_of_subset hsub, card_adjustToCard hnN S Q₀]

/-- Whenever `n ≤ N`, the real cardinality of `symmDiff Q₀ (adjustToCard N n S Q₀)` equals
`|(Q₀.card : ℝ) - (n : ℝ)|`. -/
theorem real_card_symmDiff_adjustToCard {N n : ℕ} (hn : n ≤ N) (S Q₀ : Finset (Fin N)) :
    ((symmDiff Q₀ (adjustToCard N n S Q₀)).card : ℝ) = |(Q₀.card : ℝ) - (n : ℝ)| := by
  by_cases h : Q₀.card ≤ n
  · rw [card_symmDiff_adjustToCard_of_card_le hn S h,
      Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
  · have hlt : n < Q₀.card := not_le.mp h
    rw [card_symmDiff_adjustToCard_of_lt_card S hlt,
      Nat.cast_sub hlt.le, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]

/-- Deterministic overlap preservation under `adjustToCard`: removing elements outside `S` first
loses at most `max (#S - n) 0` elements of `Q₀ ∩ S`. -/
theorem le_real_card_adjustToCard_inter (N n : ℕ) (S Q₀ : Finset (Fin N)) :
    ((Q₀ ∩ S).card : ℝ) - max ((S.card : ℝ) - (n : ℝ)) 0 ≤
      (((adjustToCard N n S Q₀) ∩ S).card : ℝ) := by
  by_cases h : Q₀.card ≤ n
  · have hsub : Q₀ ∩ S ⊆ (adjustToCard N n S Q₀) ∩ S :=
      Finset.inter_subset_inter_right (subset_adjustToCard_of_card_le S h)
    have hle : ((Q₀ ∩ S).card : ℝ) ≤ (((adjustToCard N n S Q₀) ∩ S).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith [le_max_right ((S.card : ℝ) - (n : ℝ)) 0]
  · rw [adjustToCard_def, ite_eq_right h]
    set rem := Q₀.card - n
    set R₁ := (((Q₀ \ S).sort (· ≤ ·)).take rem).toFinset
    set R₂ := (((Q₀ ∩ S).sort (· ≤ ·)).take (rem - (Q₀ \ S).card)).toFinset
    have hR₁_sub : R₁ ⊆ Q₀ \ S := toFinset_take_sort_subset _ _
    have hR₂_sub : R₂ ⊆ Q₀ ∩ S := toFinset_take_sort_subset _ _
    have hinter_eq : (Q₀ \ (R₁ ∪ R₂)) ∩ S = (Q₀ ∩ S) \ R₂ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      refine ⟨fun ⟨⟨hxQ, hxR⟩, hxS⟩ ↦ ⟨⟨hxQ, hxS⟩, fun hx2 ↦ hxR (Or.inr hx2)⟩,
        fun ⟨⟨hxQ, hxS⟩, hx2⟩ ↦ ⟨⟨hxQ, ?_⟩, hxS⟩⟩
      rintro (hx1 | hx2')
      · exact (Finset.mem_sdiff.mp (hR₁_sub hx1)).2 hxS
      · exact hx2 hx2'
    have hpart : (Q₀ \ S).card + (Q₀ ∩ S).card = Q₀.card := Finset.card_sdiff_add_card_inter Q₀ S
    have hR₂_card : R₂.card = (Q₀ ∩ S).card - n := by
      rw [card_toFinset_take_sort, min_eq_left (by omega)]
      omega
    have hR₂_le_S : R₂.card ≤ S.card - n := by
      have hQS_le_S : (Q₀ ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hcard_nat : (Q₀ ∩ S).card - (S.card - n) ≤ ((Q₀ \ (R₁ ∪ R₂)) ∩ S).card := by
      rw [hinter_eq, Finset.card_sdiff_of_subset hR₂_sub]
      omega
    have hmax_cast : max ((S.card : ℝ) - (n : ℝ)) 0 = ((S.card - n : ℕ) : ℝ) := by
      by_cases hSn : n ≤ S.card
      · rw [Nat.cast_sub hSn, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hSn))]
      · have hlt : S.card < n := not_le.mp hSn
        rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero,
          max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hlt.le))]
    rw [hmax_cast]
    by_cases hsub_le : S.card - n ≤ (Q₀ ∩ S).card
    · rw [← Nat.cast_sub hsub_le]
      exact Nat.cast_le.mpr hcard_nat
    · have hneg : ((Q₀ ∩ S).card : ℝ) - ((S.card - n : ℕ) : ℝ) ≤ 0 := by
        have hlt : (Q₀ ∩ S).card < S.card - n := not_le.mp hsub_le
        have hlt' : ((Q₀ ∩ S).card : ℝ) < ((S.card - n : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      exact hneg.trans (Nat.cast_nonneg _)

end AdjustToCard

/-! ### 3. Discrepancy Constant and Measure Bridge -/

section SparseSelection

/-- The universal constant `2 * √2 * C_thin` appearing in the sparse set-family discrepancy
bound. -/
@[expose] noncomputable def sparseFamilyConst : ℝ :=
  2 * Real.sqrt 2 * Discrepancy.iteratedThinningConst

/-- Definitional unfolding of `sparseFamilyConst`. -/
theorem sparseFamilyConst_def :
    sparseFamilyConst = 2 * Real.sqrt 2 * Discrepancy.iteratedThinningConst :=
  rfl

/-- `sparseFamilyConst` is strictly positive. -/
theorem sparseFamilyConst_pos : 0 < sparseFamilyConst := by
  rw [sparseFamilyConst_def]
  exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr two_pos)) Discrepancy.iteratedThinningConst_pos

/-- **Online Fisher partial coloring**: for any `v : Fin m → EuclideanSpace ℝ (Fin D)` and
`T > 0`, there exists a Markov kernel `κ` from `Fin m → ℤˣ` to `Finset (Fin m)` such that
accepted prefix sums have `ℓ_∞`-norm at most `T` almost surely and each coordinate `i` is
discarded with probability at most `(π / T) * ‖v i‖`. -/
theorem proposition_partial_coloring
    (m D : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin D)) {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Finset (Fin m))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ A ∂(κ ε),
        ∀ r ≤ m, ∀ j : Fin D,
          |∑ i ∈ A.filter (fun i : Fin m ↦ i.1 < r), ((ε i : ℤ) : ℝ) * v i j| ≤ T) ∧
      (∀ i : Fin m,
        (Discrepancy.rademacherUnitsPi m ⊗ₘ κ).real {p | i ∉ p.2} ≤ Real.pi / T * ‖v i‖) :=
  PaperLib.Discrepancy.onlineFisherPartialColoring m D v T hT

/-- **Full coloring**: for any vectors `v : Fin m → EuclideanSpace ℝ (Fin D)` with `‖v i‖ ≤ 1`
and any `T > 0`, there exists a Markov kernel `κ` mapping signs `ε : Fin m → ℤˣ` to full signs
`ε' : Fin m → ℤˣ` with `‖∑ i, ε' i • v i‖_∞ ≤ T + fullColoringLogConst * log (2 * m)` almost
surely and flip probability `P(ε' i ≠ ε i) ≤ π / T` for each `i`. -/
theorem lemma_full_coloring {m D : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin D)}
    (hv : ∀ i : Fin m, ‖v i‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∃ (κ : ProbabilityTheory.Kernel (Fin m → ℤˣ) (Fin m → ℤˣ)),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ε : Fin m → ℤˣ, ∀ᵐ ε' ∂(κ ε),
        ∀ j : Fin D,
          |∑ i : Fin m, ((ε' i : ℤ) : ℝ) * v i j| ≤
            T + Discrepancy.fullColoringLogConst * Real.log (2 * (m : ℝ))) ∧
      (∀ i : Fin m,
        (Discrepancy.rademacherUnitsPi m ⊗ₘ κ).real {p | p.2 i ≠ p.1 i} ≤ Real.pi / T) :=
  Discrepancy.exists_fullColoring_kernel PaperLib.Discrepancy.onlineFisherPartialColoring hv hT

/-- **Iterated thinning**: for `n ≥ 1`, `k ≥ 0`, `0 < δ < 1`, and vectors
`v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)` with `‖v i‖ ≤ 1`, there exists a Markov kernel
`κ` taking a Bernoulli(`2 ^ (-k)`) subset `S` (under `Discrepancy.bernoulliSubsetMeasure`) to
`Q` with expected overlap at least `n * (1 - δ)` and discrepancy at most
`(iteratedThinningConst / n) * (k / δ + log (2 * n))` almost surely. -/
theorem proposition_iterated_thinning {n k D : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) {v : Fin (n * 2 ^ k) → EuclideanSpace ℝ (Fin D)}
    (hv : ∀ i : Fin (n * 2 ^ k), ‖v i‖ ≤ 1) :
    ∃ (κ : ProbabilityTheory.Kernel (Finset (Fin (n * 2 ^ k))) (Finset (Fin (n * 2 ^ k)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      ((n : ℝ) * (1 - δ) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) ((1 / 2 : ℝ) ^ k) ⊗ₘ κ)) ∧
      (∀ S : Finset (Fin (n * 2 ^ k)), ∀ᵐ Q ∂(κ S),
        ∀ j : Fin D,
          |(1 / (n : ℝ)) * ∑ i ∈ Q, v i j -
            (1 / ((n * 2 ^ k : ℕ) : ℝ)) * ∑ i : Fin (n * 2 ^ k), v i j| ≤
          (Discrepancy.iteratedThinningConst / (n : ℝ)) *
            ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) :=
  Discrepancy.exists_iteratedThinning_kernel
    PaperLib.Discrepancy.onlineFisherPartialColoring hn hδ₀ hδ₁ hv

private lemma abs_card_inter_sub_card_inter_le {N : ℕ} (B Q₀ Q : Finset (Fin N)) :
    |((B ∩ Q).card : ℝ) - ((B ∩ Q₀).card : ℝ)| ≤ ((symmDiff Q₀ Q).card : ℝ) := by
  have hsub1 : B ∩ Q ⊆ (B ∩ Q₀) ∪ symmDiff Q₀ Q := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    by_cases hx0 : x ∈ Q₀
    · exact Or.inl ⟨hx.1, hx0⟩
    · exact Or.inr (Or.inr ⟨hx.2, hx0⟩)
  have hsub2 : B ∩ Q₀ ⊆ (B ∩ Q) ∪ symmDiff Q₀ Q := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    by_cases hx1 : x ∈ Q
    · exact Or.inl ⟨hx.1, hx1⟩
    · exact Or.inr (Or.inl ⟨hx.2, hx1⟩)
  have hc1 : ((B ∩ Q).card : ℝ) ≤ ((B ∩ Q₀).card : ℝ) + ((symmDiff Q₀ Q).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have hc2 : ((B ∩ Q₀).card : ℝ) ≤ ((B ∩ Q).card : ℝ) + ((symmDiff Q₀ Q).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

private noncomputable def scaledSparseVectors {N D : ℕ} (A : Fin D → Finset (Fin N)) (s : ℕ) :
    Fin N → EuclideanSpace ℝ (Fin (D + 1)) := fun i ↦
  let denom : ℝ := Real.sqrt (2 * (max s 1 : ℕ))
  WithLp.toLp 2 fun idx : Fin (D + 1) ↦
    Fin.cases (1 / denom) (fun j ↦ if i ∈ A j then 1 / denom else 0) idx

private lemma norm_scaledSparseVectors_le_one {N D s : ℕ} {A : Fin D → Finset (Fin N)}
    (hsparse : IsSparseFamily A s) (i : Fin N) :
    ‖scaledSparseVectors A s i‖ ≤ 1 := by
  let m : ℕ := max s 1
  have hm_pos : (0 : ℝ) < (2 * (max s 1 : ℕ) : ℝ) := by
    have : 1 ≤ m := le_max_right s 1
    exact_mod_cast (show 0 < 2 * m by omega)
  let denom : ℝ := Real.sqrt (2 * (max s 1 : ℕ))
  have hdenom_sq : denom ^ 2 = (2 * (max s 1 : ℕ) : ℝ) := Real.sq_sqrt hm_pos.le
  have hsum_tail :
      (∑ j : Fin D, (if i ∈ A j then 1 / denom else 0) ^ 2) =
        ((Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card : ℝ) * (1 / denom) ^ 2 := by
    have hite :
        ∀ j : Fin D,
          (if i ∈ A j then 1 / denom else 0) ^ 2 =
            if i ∈ A j then (1 / denom) ^ 2 else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hnorm_sq : ‖scaledSparseVectors A s i‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp only [scaledSparseVectors, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ,
      Real.norm_eq_abs, sq_abs]
    change (1 / denom) ^ 2 + (∑ j : Fin D, (if i ∈ A j then 1 / denom else 0) ^ 2) ≤ 1
    rw [hsum_tail, ← one_add_mul]
    have hcard_le :
        (1 : ℝ) + ((Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card : ℝ) ≤
          (2 * (max s 1 : ℕ) : ℝ) := by
      have hc : (Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card ≤ m :=
        (hsparse i).trans (le_max_left s 1)
      have hm1 : 1 ≤ m := le_max_right s 1
      have : 1 + (Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card ≤ 2 * m := by omega
      exact_mod_cast this
    calc
      ((1 : ℝ) + ((Finset.univ.filter fun j : Fin D ↦ i ∈ A j).card : ℝ)) * (1 / denom) ^ 2
        ≤ (2 * (max s 1 : ℕ) : ℝ) * (1 / denom) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      _ = (2 * (max s 1 : ℕ) : ℝ) * (1 / (2 * (max s 1 : ℕ) : ℝ)) := by
            rw [one_div_pow, hdenom_sq, one_div]
      _ = 1 := mul_one_div_cancel hm_pos.ne'
  nlinarith [norm_nonneg (scaledSparseVectors A s i)]

/-- **Sparse families under Bernoulli sampling**: for integers `n ≥ 1`, `k ≥ 0`, `0 < δ < 1`, and
an `s`-sparse family `A : Fin D → Finset (Fin (n * 2 ^ k))`, there exists a Markov kernel `κ`
producing an `n`-element subset `Q` almost surely with coordinatewise discrepancy at most
`sparseFamilyConst * (√s / n) * (k / δ + log (2 * n))` and expected overlap at least
`n * (1 - δ) - √n` under `Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) (2 ^ (-k))`. -/
theorem bernoulli_sparse_selection
    {n k D s : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {A : Fin D → Finset (Fin (n * 2 ^ k))} (hsparse : IsSparseFamily A s) :
    ∃ (κ : ProbabilityTheory.Kernel (Finset (Fin (n * 2 ^ k))) (Finset (Fin (n * 2 ^ k)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ S : Finset (Fin (n * 2 ^ k)), ∀ᵐ Q ∂(κ S),
        Q.card = n ∧
        ∀ j : Fin D,
          |((A j ∩ Q).card : ℝ) / (n : ℝ) - ((A j).card : ℝ) / ((n * 2 ^ k : ℕ) : ℝ)| ≤
            sparseFamilyConst * (Real.sqrt (s : ℝ) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) ∧
      ((n : ℝ) * (1 - δ) - Real.sqrt (n : ℝ) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (Discrepancy.bernoulliSubsetMeasure (n * 2 ^ k) ((1 / 2 : ℝ) ^ k) ⊗ₘ κ)) := by
  let N : ℕ := n * 2 ^ k
  let p : ℝ := (1 / 2 : ℝ) ^ k
  have hnN : n ≤ N := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < ((N : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hn (Nat.two_pow_pos k))
  obtain ⟨κ₀, hκ₀_markov, hκ₀_overlap, hκ₀_ae⟩ :=
    Discrepancy.exists_iteratedThinning_kernel
      PaperLib.Discrepancy.onlineFisherPartialColoring hn hδ₀ hδ₁
      (norm_scaledSparseVectors_le_one hsparse)
  let κ : ProbabilityTheory.Kernel (Finset (Fin N)) (Finset (Fin N)) :=
    ProbabilityTheory.Kernel.ofFunOfCountable fun S ↦
      (κ₀ S).map (adjustToCard N n S)
  have hκ_markov : ProbabilityTheory.IsMarkovKernel κ := by
    refine ⟨fun S ↦ ?_⟩
    change IsProbabilityMeasure ((κ₀ S).map (adjustToCard N n S))
    have : AEMeasurable (adjustToCard N n S) (κ₀ S) := Measurable.of_discrete.aemeasurable
    infer_instance
  refine ⟨κ, hκ_markov, ?_, ?_⟩
  · intro S
    change ∀ᵐ Q ∂((κ₀ S).map (adjustToCard N n S)), _
    rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
    filter_upwards [hκ₀_ae S] with Q₀ hQ₀
    refine ⟨card_adjustToCard hnN S Q₀, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hAj : A j = ∅ := (isSparseFamily_zero_iff A).mp hsparse j
      simp [hAj]
    · have hmax : max s 1 = s := max_eq_left hs_pos
      let denom : ℝ := Real.sqrt (2 * (s : ℝ))
      have hdenom_eq : Real.sqrt (2 * (max s 1 : ℕ)) = denom := by
        simp [hmax, denom]
      have hdenom_pos : 0 < denom :=
        Real.sqrt_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr hs_pos))
      let B : ℝ := (Discrepancy.iteratedThinningConst / (n : ℝ)) *
        ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))
      have h0 := hQ₀ 0
      simp only [scaledSparseVectors, WithLp.ofLp_toLp, Fin.cases_zero, hdenom_eq,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h0
      have h0_id :
          (1 / (n : ℝ)) * ((Q₀.card : ℝ) * (1 / denom)) -
            (1 / ((N : ℕ) : ℝ)) * (((N : ℕ) : ℝ) * (1 / denom)) =
          (((Q₀.card : ℝ) - (n : ℝ)) / (n : ℝ)) * (1 / denom) := by
        field_simp [hn_pos.ne', hN_pos.ne', hdenom_pos.ne']
      rw [h0_id, abs_mul, abs_div, abs_of_pos hn_pos, abs_of_pos (one_div_pos.mpr hdenom_pos)] at h0
      have hcard_diff : |(Q₀.card : ℝ) - (n : ℝ)| / (n : ℝ) ≤ denom * B := by
        have hmul := mul_le_mul_of_nonneg_left h0 hdenom_pos.le
        rwa [mul_left_comm, mul_one_div_cancel hdenom_pos.ne', mul_one] at hmul
      have hj := hQ₀ j.succ
      simp only [scaledSparseVectors, WithLp.ofLp_toLp, Fin.cases_succ, hdenom_eq] at hj
      have hsum_Q₀ :
          (∑ i ∈ Q₀, if i ∈ A j then 1 / denom else 0) =
            ((A j ∩ Q₀).card : ℝ) * (1 / denom) := by
        have hinter : A j ∩ Q₀ = Q₀.filter (fun i ↦ i ∈ A j) := by
          ext i
          simp [and_comm]
        rw [← Finset.sum_filter, ← hinter, Finset.sum_const, nsmul_eq_mul]
      have hsum_univ :
          (∑ i : Fin N, if i ∈ A j then 1 / denom else 0) =
            ((A j).card : ℝ) * (1 / denom) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum_Q₀, hsum_univ] at hj
      have hj_id :
          (1 / (n : ℝ)) * (((A j ∩ Q₀).card : ℝ) * (1 / denom)) -
            (1 / ((N : ℕ) : ℝ)) * (((A j).card : ℝ) * (1 / denom)) =
          (((A j ∩ Q₀).card : ℝ) / (n : ℝ) - ((A j).card : ℝ) / ((N : ℕ) : ℝ)) *
            (1 / denom) := by
        field_simp [hn_pos.ne', hN_pos.ne', hdenom_pos.ne']
      rw [hj_id, abs_mul, abs_of_pos (one_div_pos.mpr hdenom_pos)] at hj
      have hj_base :
          |((A j ∩ Q₀).card : ℝ) / (n : ℝ) - ((A j).card : ℝ) / ((N : ℕ) : ℝ)| ≤ denom * B := by
        have hmul := mul_le_mul_of_nonneg_left hj hdenom_pos.le
        rwa [mul_left_comm, mul_one_div_cancel hdenom_pos.ne', mul_one] at hmul
      have hadj_diff :
          |((A j ∩ adjustToCard N n S Q₀).card : ℝ) / (n : ℝ) -
            ((A j ∩ Q₀).card : ℝ) / (n : ℝ)| ≤ denom * B := by
        rw [← sub_div, abs_div, abs_of_pos hn_pos]
        refine (div_le_div_of_nonneg_right
          (abs_card_inter_sub_card_inter_le (A j) Q₀ (adjustToCard N n S Q₀))
          hn_pos.le).trans ?_
        rw [real_card_symmDiff_adjustToCard hnN S Q₀]
        exact hcard_diff
      have htri :
          |((A j ∩ adjustToCard N n S Q₀).card : ℝ) / (n : ℝ) -
            ((A j).card : ℝ) / ((N : ℕ) : ℝ)| ≤
          |((A j ∩ adjustToCard N n S Q₀).card : ℝ) / (n : ℝ) -
            ((A j ∩ Q₀).card : ℝ) / (n : ℝ)| +
          |((A j ∩ Q₀).card : ℝ) / (n : ℝ) - ((A j).card : ℝ) / ((N : ℕ) : ℝ)| := by
        simpa using abs_sub_le
          (((A j ∩ adjustToCard N n S Q₀).card : ℝ) / (n : ℝ))
          (((A j ∩ Q₀).card : ℝ) / (n : ℝ))
          (((A j).card : ℝ) / ((N : ℕ) : ℝ))
      have hconst_eq :
          denom * B + denom * B =
            sparseFamilyConst * (Real.sqrt (s : ℝ) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ))) := by
        dsimp only [denom, B]
        rw [sparseFamilyConst_def, Real.sqrt_mul (by norm_num)]
        ring
      exact htri.trans ((add_le_add hadj_diff hj_base).trans_eq hconst_eq)
  · let μB := Discrepancy.bernoulliSubsetMeasure N p
    have hstep1 :
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μB ⊗ₘ κ) =
          ∫ S, (∫ Q₀, (((adjustToCard N n S Q₀) ∩ S).card : ℝ) ∂(κ₀ S)) ∂μB := by
      rw [Measure.integral_compProd (integrable_of_finite _ _)]
      refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
      change ∫ Q, ((Q ∩ S).card : ℝ) ∂((κ₀ S).map (adjustToCard N n S)) = _
      rw [integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    have hstep2 :
        ∀ S : Finset (Fin N),
          (∫ Q₀, ((Q₀ ∩ S).card : ℝ) ∂(κ₀ S)) - max ((S.card : ℝ) - (n : ℝ)) 0 ≤
            ∫ Q₀, (((adjustToCard N n S Q₀) ∩ S).card : ℝ) ∂(κ₀ S) := by
      intro S
      have hsub_int :
          (∫ Q₀, ((Q₀ ∩ S).card : ℝ) ∂(κ₀ S)) - max ((S.card : ℝ) - (n : ℝ)) 0 =
            ∫ Q₀, (((Q₀ ∩ S).card : ℝ) - max ((S.card : ℝ) - (n : ℝ)) 0) ∂(κ₀ S) := by
        rw [integral_sub (integrable_of_finite _ _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
      rw [hsub_int]
      exact integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _)
        fun Q₀ ↦ le_real_card_adjustToCard_inter N n S Q₀
    have hstep3 :
        (∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μB ⊗ₘ κ₀)) -
          (∫ S, max ((S.card : ℝ) - (n : ℝ)) 0 ∂μB) ≤
        ∫ S, (∫ Q₀, (((adjustToCard N n S Q₀) ∩ S).card : ℝ) ∂(κ₀ S)) ∂μB := by
      have hint_lhs :
          (∫ S, ((∫ Q₀, ((Q₀ ∩ S).card : ℝ) ∂(κ₀ S)) - max ((S.card : ℝ) - (n : ℝ)) 0) ∂μB) =
            (∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μB ⊗ₘ κ₀)) -
              (∫ S, max ((S.card : ℝ) - (n : ℝ)) 0 ∂μB) := by
        rw [integral_sub (integrable_of_finite _ _) (integrable_of_finite _ _),
          Measure.integral_compProd (integrable_of_finite _ _)]
      rw [← hint_lhs]
      exact integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _) hstep2
    have hsqrt_le : ∫ S, max ((S.card : ℝ) - (n : ℝ)) 0 ∂μB ≤ Real.sqrt (n : ℝ) :=
      integral_posPart_card_sub_le_sqrt_of_bernoulliSubset n k
    dsimp only [μB] at hstep1 hstep3 hsqrt_le
    rw [hstep1]
    linarith

/-! ### 4. Uniform Fixed-Cardinality Sparse Selection -/

private lemma card_inter_sub_card_symmDiff_le {N : ℕ} (S S' Q : Finset (Fin N)) :
    ((Q ∩ S').card : ℝ) - ((symmDiff S S').card : ℝ) ≤ ((Q ∩ S).card : ℝ) := by
  have hsub : Q ∩ S' ⊆ (Q ∩ S) ∪ symmDiff S S' := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx.1, hxS⟩
    · exact Or.inr (Or.inr ⟨hx.2, hxS⟩)
  have hle : ((Q ∩ S').card : ℝ) ≤ ((Q ∩ S).card : ℝ) + ((symmDiff S S').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- **Sparse families under uniform fixed-size sampling**: for integers `n ≥ 1`, `k ≥ 0`,
`0 < δ < 1`, and an `s`-sparse family `A : Fin D → Finset (Fin (n * 2 ^ k))`, there exists a
Markov kernel `κ` mapping a uniform `n`-element subset `S` to an `n`-element subset `Q` almost
surely with coordinatewise discrepancy at most
`sparseFamilyConst * (√s / n) * (k / δ + log (2 * n))` and expected overlap at least
`n * (1 - δ) - 2 * √n` under `fixedCardSubsetMeasure (n * 2 ^ k) n`. -/
theorem sparse_families_discrepancy
    {n k D s : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {A : Fin D → Finset (Fin (n * 2 ^ k))} (hsparse : IsSparseFamily A s) :
    ∃ (κ : ProbabilityTheory.Kernel (Finset (Fin (n * 2 ^ k))) (Finset (Fin (n * 2 ^ k)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ S : Finset (Fin (n * 2 ^ k)), ∀ᵐ Q ∂(κ S),
        Q.card = n ∧
        ∀ j : Fin D,
          |((A j ∩ Q).card : ℝ) / (n : ℝ) - ((A j).card : ℝ) / ((n * 2 ^ k : ℕ) : ℝ)| ≤
            sparseFamilyConst * (Real.sqrt (s : ℝ) / (n : ℝ)) *
              ((k : ℝ) / δ + Real.log (2 * (n : ℝ)))) ∧
      ((n : ℝ) * (1 - δ) - 2 * Real.sqrt (n : ℝ) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (fixedCardSubsetMeasure (n * 2 ^ k) n ⊗ₘ κ)) := by
  let N : ℕ := n * 2 ^ k
  obtain ⟨κbern, hκbern_markov, hκbern_ae, hκbern_overlap⟩ :=
    bernoulli_sparse_selection hn hδ₀ hδ₁ hsparse
  let κdep : ProbabilityTheory.Kernel (Finset (Fin N)) (Finset (Fin N)) :=
    depoissonizationKernel n k
  let κ : ProbabilityTheory.Kernel (Finset (Fin N)) (Finset (Fin N)) := κbern ∘ₖ κdep
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · intro S
    change ∀ᵐ Q ∂(κbern ∘ₘ (κdep S)), _
    rw [Measure.ae_comp_iff MeasurableSet.of_discrete]
    exact Filter.Eventually.of_forall fun S' ↦ hκbern_ae S'
  · let μU := fixedCardSubsetMeasure N n
    obtain ⟨hpush, hcoup⟩ := bernoulli_fixedSize_coupling n k
    have hA :
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μU ⊗ₘ κ) =
          ∫ S, (∫ S', (∫ Q, ((Q ∩ S).card : ℝ) ∂(κbern S')) ∂(κdep S)) ∂μU := by
      rw [Measure.integral_compProd (integrable_of_finite _ _)]
      refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
      exact integral_comp_eq_integral_compProd (κdep S) κbern
        (fun Q ↦ ((Q ∩ S).card : ℝ))
    have hB :
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂((κdep ∘ₘ μU) ⊗ₘ κbern) =
          ∫ S, (∫ S', (∫ Q, ((Q ∩ S').card : ℝ) ∂(κbern S')) ∂(κdep S)) ∂μU := by
      rw [Measure.integral_compProd (integrable_of_finite _ _)]
      exact integral_comp_eq_integral_compProd μU κdep
        (fun S' ↦ ∫ Q, ((Q ∩ S').card : ℝ) ∂(κbern S'))
    have hC :
        ∫ pair, ((symmDiff pair.1 pair.2).card : ℝ) ∂(μU ⊗ₘ κdep) =
          ∫ S, (∫ S', (∫ Q, ((symmDiff S S').card : ℝ) ∂(κbern S')) ∂(κdep S)) ∂μU := by
      rw [Measure.integral_compProd (integrable_of_finite _ _)]
      simp only [integral_const, probReal_univ, one_smul]
    have hmono_Q :
        ∀ (S S' : Finset (Fin N)),
          (∫ Q, ((Q ∩ S').card : ℝ) ∂(κbern S')) - ((symmDiff S S').card : ℝ) ≤
            ∫ Q, ((Q ∩ S).card : ℝ) ∂(κbern S') := by
      intro S S'
      have hsub :
          (∫ Q, ((Q ∩ S').card : ℝ) ∂(κbern S')) - ((symmDiff S S').card : ℝ) =
            ∫ Q, (((Q ∩ S').card : ℝ) - ((symmDiff S S').card : ℝ)) ∂(κbern S') := by
        rw [integral_sub (integrable_of_finite _ _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
      rw [hsub]
      exact integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _)
        fun Q ↦ card_inter_sub_card_symmDiff_le S S' Q
    have hmono_S' :
        ∀ S : Finset (Fin N),
          (∫ S', (∫ Q, ((Q ∩ S').card : ℝ) ∂(κbern S')) ∂(κdep S)) -
            (∫ S', (∫ Q, ((symmDiff S S').card : ℝ) ∂(κbern S')) ∂(κdep S)) ≤
          ∫ S', (∫ Q, ((Q ∩ S).card : ℝ) ∂(κbern S')) ∂(κdep S) := by
      intro S
      rw [← integral_sub (integrable_of_finite _ _) (integrable_of_finite _ _)]
      refine integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _) fun S' ↦ ?_
      rw [integral_const, probReal_univ, one_smul]
      exact hmono_Q S S'
    have hmono_S :
        (∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂((κdep ∘ₘ μU) ⊗ₘ κbern)) -
          (∫ pair, ((symmDiff pair.1 pair.2).card : ℝ) ∂(μU ⊗ₘ κdep)) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂(μU ⊗ₘ κ) := by
      rw [hA, hB, hC, ← integral_sub (integrable_of_finite _ _) (integrable_of_finite _ _)]
      exact integral_mono (integrable_of_finite _ _) (integrable_of_finite _ _) hmono_S'
    rw [hpush] at hmono_S
    linarith

end SparseSelection

/- Unconditional non-degenerate non-vacuity witness for `sparse_families_discrepancy` on a
non-empty `2`-sparse family `A : Fin 2 → Finset (Fin (25 * 2 ^ 1))` (`A 0 ∩ A 1 = {1}` is
nonempty, `n = 25 ≥ 2`, `s = 2`, and `25 * (1 - 1 / 2) - 2 * √25 = 5 / 2 > 0`). -/
example :
    let A : Fin 2 → Finset (Fin (25 * 2 ^ 1)) := fun j ↦
      if j = 0 then ({0, 1} : Finset (Fin (25 * 2 ^ 1)))
      else ({1, 2} : Finset (Fin (25 * 2 ^ 1)))
    ∃ (κ : ProbabilityTheory.Kernel
        (Finset (Fin (25 * 2 ^ 1))) (Finset (Fin (25 * 2 ^ 1)))),
      ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ S : Finset (Fin (25 * 2 ^ 1)), ∀ᵐ Q ∂(κ S),
        Q.card = 25 ∧
        ∀ j : Fin 2,
          |((A j ∩ Q).card : ℝ) / (25 : ℝ) -
              ((A j).card : ℝ) / ((25 * 2 ^ 1 : ℕ) : ℝ)| ≤
            sparseFamilyConst * (Real.sqrt (2 : ℝ) / (25 : ℝ)) *
              ((1 : ℝ) / (1 / 2 : ℝ) + Real.log (2 * (25 : ℝ)))) ∧
      ((25 : ℝ) * (1 - (1 / 2 : ℝ)) - 2 * Real.sqrt (25 : ℝ) ≤
        ∫ pair, ((pair.2 ∩ pair.1).card : ℝ) ∂
          (fixedCardSubsetMeasure (25 * 2 ^ 1) 25 ⊗ₘ κ)) := by
  intro A
  have hsparse : IsSparseFamily A 2 := fun i ↦
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 2)
  have hspec := sparse_families_discrepancy (n := 25) (k := 1) (D := 2) (s := 2)
    (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) hsparse
  simpa only [Nat.cast_ofNat, Nat.cast_one] using hspec

end Papers.arxiv_2607_12263
