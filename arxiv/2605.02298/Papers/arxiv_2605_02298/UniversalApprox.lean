module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_02298.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Universal Approximability of Permutons

This module formalizes the point-to-permutation regularization machinery and universal and
absolutely continuous approximability bounds for permutons under closed-rectangle discrepancy:

1. **Step-permuton vs. permutation point-measure equivalence**:
   for every `π : Equiv.Perm (Fin n)` (`n ≥ 1`),
   `1 / n ≤ rectDist (empiricalPermuton π).toMeasure (permPointMeasure π) ≤ 4 / n`.
2. **Two-stage order-preserving permutation regularization**:
   for every `n`-point configuration `P` in `unitSquare` with
   `starDist (pointConfigMeasure P) μ.toMeasure < C / n` (`C > 0`), passing horizontally to
   `P_horiz` and vertically to `inducedPermOfPoints P` yields
   `starDist (pointConfigMeasure P) (permPointMeasure (inducedPermOfPoints P)) < (2 * C + 3) / n`.
3. **Halton permutation approximation of the uniform permuton**:
   `∃ C > 0, ∀ n ≥ 2, ∃ τ : Equiv.Perm (Fin n)` with
   `rectDist unitSquareMeasure (empiricalPermuton τ).toMeasure ≤ C * Real.log n / n`.
4. **Universal and absolutely continuous approximability bounds**:
   - Universal upper bound `D_n(μ) = O((log n)^{3/2} / n)` with a uniform constant across all
     permutons `μ`.
   - Absolutely continuous lower bound `D_n(μ) = Ω((log n)^{1/2} / n)` when `μ.toMeasure ≪ volume`.

Coordinatewise monotone curve cover bounds (`O(1 / n)` upper bound and strict positivity) are
formalized in `Papers.«arxiv-2605.02298».MonotoneCurveApprox`. All results in this module are
proved under standard Lean axioms using the Halton, Aistleitner, and Chen discrepancy bounds
imported via `Papers.«arxiv-2605.02298».Defs`.

## Main declarations

* `Papers.«arxiv-2605.02298».rectDist_empiricalPermuton_permPointMeasure_ge`,
  `Papers.«arxiv-2605.02298».rectDist_empiricalPermuton_permPointMeasure_le`,
  `Papers.«arxiv-2605.02298».step_permuton_permutation_point_measure_equivalence`.
* `Papers.«arxiv-2605.02298».ds_permutation_regularization`,
  `Papers.«arxiv-2605.02298».ds_permutation_regularization_ofFn`.
* `Papers.«arxiv-2605.02298».halton_empiricalPermuton_rectDist_le`.
* `Papers.«arxiv-2605.02298».universal_approximability_upper`,
  `Papers.«arxiv-2605.02298».isBigO_permApproxError_universal`,
  `Papers.«arxiv-2605.02298».universal_approximability_absCont_lower`,
  `Papers.«arxiv-2605.02298».isBigO_absCont_permApproxError`.

## Source correspondence

* Section 3, Lemma 3.1 (`\label{lemma:step_permuton_permutation_point_measure_equivalence}`) ->
  `rectDist_empiricalPermuton_permPointMeasure_ge`,
  `rectDist_empiricalPermuton_permPointMeasure_le`,
  `step_permuton_permutation_point_measure_equivalence`
* Section 3, Lemma 3.2 (`\label{lemma:ds_permutation_regularization}`) ->
  `ds_permutation_regularization`, `ds_permutation_regularization_ofFn`
* Section 3 & Section 5 Halton permutation bound -> `halton_empiricalPermuton_rectDist_le`
* Section 1, Theorem 1.1 parts 1–2 (`\label{thm:universal_approximability}`) ->
  `universal_approximability_upper`, `isBigO_permApproxError_universal`,
  `universal_approximability_absCont_lower`, `isBigO_absCont_permApproxError`
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Equivalence of Empirical Permutons and Permutation Point Measures -/

private lemma finset_sum_measure_apply_ua {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma empiricalPermuton_real_rect_ua {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    {a b c d : ℝ} :
    (ProbabilityTheory.empiricalPermuton π).toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d) =
      ∑ i : Fin n,
        (n : ℝ) *
          max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) *
          max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) -
            max c (((π i : ℕ) : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [ProbabilityTheory.toMeasure_empiricalPermuton,
    ProbabilityTheory.empiricalPermutonMeasure_def, measureReal_def, finset_sum_measure_apply_ua]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (ENNReal.ofReal (n : ℝ) •
        volume.restrict (ProbabilityTheory.empiricalCell n i (π i)))
        (Set.Icc a b ×ˢ Set.Icc c d) ≠ ⊤ := fun i _ ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono Set.inter_subset_right).trans_lt (by
        rw [ProbabilityTheory.volume_empiricalCell]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn_pos.le,
    Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
    ProbabilityTheory.empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← mul_assoc]
  have h1d (u v p q : ℝ) :
      volume.real (Set.Icc u v ∩ Set.Icc p q) = max 0 (min v q - max u p) := by
    have hinter : Set.Icc u v ∩ Set.Icc p q = Set.Icc (max u p) (min v q) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]
      tauto
    rw [hinter, measureReal_def, Real.volume_Icc]
    rcases le_total (max u p) (min v q) with h | h
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)]
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h), ENNReal.toReal_zero,
        max_eq_left (sub_nonpos.mpr h)]
  rw [h1d a b _ _, h1d c d _ _]

/-- Lower bound `1 / n ≤ rectDist (empiricalPermuton π).toMeasure (permPointMeasure π)`, witnessed
by the vertical line segment `[1/n, 1/n] × [0, 1]`. -/
theorem rectDist_empiricalPermuton_permPointMeasure_ge {n : ℕ} [NeZero n]
    (π : Equiv.Perm (Fin n)) :
    1 / (n : ℝ) ≤
      rectDist (ProbabilityTheory.empiricalPermuton π).toMeasure (permPointMeasure π) := by
  classical
  have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hx_mem : 1 / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr hn1⟩
  let R : Set (ℝ × ℝ) := Set.Icc (1 / (n : ℝ)) (1 / (n : ℝ)) ×ˢ Set.Icc (0 : ℝ) 1
  have hemp : (ProbabilityTheory.empiricalPermuton π).toMeasure.real R = 0 := by
    rw [(ProbabilityTheory.empiricalPermuton π).isPermuton.measureReal_Icc_prod_Icc_fst
      hx_mem.1 le_rfl hx_mem.2, sub_self]
  have hpt : 1 / (n : ℝ) ≤ (permPointMeasure π).real R := by
    rw [permPointMeasure_def,
      pointConfigMeasure_real_apply _ (measurableSet_Icc.prod measurableSet_Icc)]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    let i₀ : Fin n := ⟨0, hn_pos_nat⟩
    have hmem : permPointConfig π i₀ ∈ R := by
      refine ⟨?_, (permPointConfig_mem_unitSquare π i₀).2⟩
      simp [permPointConfig_def, i₀]
    have hcard : 1 ≤ (Finset.univ.filter fun k ↦ permPointConfig π k ∈ R).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hmem⟩⟩
    exact_mod_cast hcard
  have hle := abs_measureReal_rect_sub_le_rectDist
    (ProbabilityTheory.empiricalPermuton π).toMeasure (permPointMeasure π)
    hx_mem hx_mem (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    le_rfl zero_le_one
  change |(ProbabilityTheory.empiricalPermuton π).toMeasure.real R -
    (permPointMeasure π).real R| ≤ _ at hle
  rw [hemp, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at hle
  exact hpt.trans hle

private lemma card_straddle_le_one {n : ℕ} [NeZero n] (f : Fin n → ℕ)
    (hf : Function.Injective f) (x : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦
      (f i : ℝ) / (n : ℝ) < x ∧ x ≤ ((f i : ℝ) + 1) / (n : ℝ)).card ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Finset.card_le_one_iff]
  intro i j hi hj
  by_contra hne
  rw [Finset.mem_filter] at hi hj
  have hne_f : f i ≠ f j := fun h ↦ hne (hf h)
  rcases lt_or_gt_of_ne hne_f with hlt | hgt
  · have hle : (f i : ℝ) + 1 ≤ (f j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((f i : ℝ) + 1) / (n : ℝ) ≤ (f j : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle hn_pos.le
    linarith [hi.2.2, hj.2.1]
  · have hle : (f j : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((f j : ℝ) + 1) / (n : ℝ) ≤ (f i : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle hn_pos.le
    linarith [hj.2.2, hi.2.1]

/-- Upper bound `rectDist (empiricalPermuton π).toMeasure (permPointMeasure π) ≤ 4 / n` via
cell-by-cell comparison on the `n` base squares of `π`. -/
theorem rectDist_empiricalPermuton_permPointMeasure_le {n : ℕ} [NeZero n]
    (π : Equiv.Perm (Fin n)) :
    rectDist (ProbabilityTheory.empiricalPermuton π).toMeasure (permPointMeasure π) ≤
      4 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [rectDist_def]
  refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one,
    0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, le_rfl, le_rfl, rfl⟩ ?_
  rintro _ ⟨a, _, b, _, c, _, d, _, _, _, rfl⟩
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  let α (i : Fin n) : ℝ :=
    (n : ℝ) *
      max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) *
      max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) - max c (((π i : ℕ) : ℝ) / (n : ℝ)))
  let β (i : Fin n) : ℝ := if permPointConfig π i ∈ R then 1 / (n : ℝ) else 0
  have hemp : (ProbabilityTheory.empiricalPermuton π).toMeasure.real R = ∑ i : Fin n, α i :=
    empiricalPermuton_real_rect_ua π
  have hpt : (permPointMeasure π).real R = ∑ i : Fin n, β i := by
    rw [permPointMeasure_def,
      pointConfigMeasure_real_apply _ (measurableSet_Icc.prod measurableSet_Icc)]
    dsimp only [β]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div]
  have h1d_le (u v : ℝ) (k : ℕ) :
      max 0 (min v (((k : ℝ) + 1) / (n : ℝ)) - max u ((k : ℝ) / (n : ℝ))) ≤ 1 / (n : ℝ) := by
    refine max_le (by positivity) ?_
    calc min v (((k : ℝ) + 1) / (n : ℝ)) - max u ((k : ℝ) / (n : ℝ))
        ≤ ((k : ℝ) + 1) / (n : ℝ) - (k : ℝ) / (n : ℝ) :=
          sub_le_sub (min_le_right _ _) (le_max_right _ _)
      _ = 1 / (n : ℝ) := by ring
  have hα_bounds (i : Fin n) : 0 ≤ α i ∧ α i ≤ 1 / (n : ℝ) := by
    refine ⟨by dsimp [α]; positivity, ?_⟩
    dsimp [α]
    calc (n : ℝ) *
          max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) *
          max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) - max c (((π i : ℕ) : ℝ) / (n : ℝ)))
        ≤ (n : ℝ) * (1 / (n : ℝ)) * (1 / (n : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (h1d_le a b i) hn_pos.le)
            (h1d_le c d (π i)) (by positivity) (by positivity)
      _ = 1 / (n : ℝ) := by field_simp [hn_ne]
  have hβ_bounds (i : Fin n) : 0 ≤ β i ∧ β i ≤ 1 / (n : ℝ) := by
    dsimp [β]; split_ifs <;> exact ⟨by positivity, by linarith [one_div_pos.mpr hn_pos]⟩
  have habs_le (i : Fin n) : |α i - β i| ≤ 1 / (n : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [(hα_bounds i).1, (hβ_bounds i).2],
      by linarith [(hα_bounds i).2, (hβ_bounds i).1]⟩
  let S₁ := Finset.univ.filter fun i : Fin n ↦
    (i : ℝ) / (n : ℝ) < a ∧ a ≤ ((i : ℝ) + 1) / (n : ℝ)
  let S₂ := Finset.univ.filter fun i : Fin n ↦
    ((π i : ℕ) : ℝ) / (n : ℝ) < c ∧ c ≤ (((π i : ℕ) : ℝ) + 1) / (n : ℝ)
  let S₃ := Finset.univ.filter fun i : Fin n ↦
    (i : ℝ) / (n : ℝ) < b ∧ b ≤ ((i : ℝ) + 1) / (n : ℝ)
  let S₄ := Finset.univ.filter fun i : Fin n ↦
    ((π i : ℕ) : ℝ) / (n : ℝ) < d ∧ d ≤ (((π i : ℕ) : ℝ) + 1) / (n : ℝ)
  let B := (S₁ ∪ S₂) ∪ (S₃ ∪ S₄)
  have hB_card : B.card ≤ 4 := by
    have hc1 : S₁.card ≤ 1 := card_straddle_le_one (fun i ↦ (i : ℕ)) Fin.val_injective a
    have hc2 : S₂.card ≤ 1 :=
      card_straddle_le_one (fun i ↦ (π i : ℕ)) (Fin.val_injective.comp π.injective) c
    have hc3 : S₃.card ≤ 1 := card_straddle_le_one (fun i ↦ (i : ℕ)) Fin.val_injective b
    have hc4 : S₄.card ≤ 1 :=
      card_straddle_le_one (fun i ↦ (π i : ℕ)) (Fin.val_injective.comp π.injective) d
    calc B.card ≤ (S₁ ∪ S₂).card + (S₃ ∪ S₄).card := Finset.card_union_le _ _
      _ ≤ (S₁.card + S₂.card) + (S₃.card + S₄.card) :=
          add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ 4 := by omega
  have heq_outside : ∀ i : Fin n, i ∉ B → α i = β i := by
    intro i hiB
    simp only [B, S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at hiB
    obtain ⟨⟨hn1, hn2⟩, ⟨hn3, hn4⟩⟩ := hiB
    by_cases hmem : permPointConfig π i ∈ R
    · have hβ : β i = 1 / (n : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hmem h
      rw [permPointConfig_def] at hmem
      obtain ⟨⟨ha_hi, hhi_b⟩, ⟨hc_pi, hpi_d⟩⟩ := hmem
      have ha_lo : a ≤ (i : ℝ) / (n : ℝ) := by
        by_contra hlt; push Not at hlt; exact hn1 ⟨hlt, ha_hi⟩
      have hc_lo : c ≤ ((π i : ℕ) : ℝ) / (n : ℝ) := by
        by_contra hlt; push Not at hlt; exact hn2 ⟨hlt, hc_pi⟩
      have hx_len : max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) =
          1 / (n : ℝ) := by
        rw [min_eq_right hhi_b, max_eq_right ha_lo]
        have hd1 : ((i : ℝ) + 1) / (n : ℝ) - (i : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by ring
        rw [hd1, max_eq_right (by positivity)]
      have hy_len : max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) -
          max c (((π i : ℕ) : ℝ) / (n : ℝ))) = 1 / (n : ℝ) := by
        rw [min_eq_right hpi_d, max_eq_right hc_lo]
        have hd2 : (((π i : ℕ) : ℝ) + 1) / (n : ℝ) - ((π i : ℕ) : ℝ) / (n : ℝ) =
            1 / (n : ℝ) := by ring
        rw [hd2, max_eq_right (by positivity)]
      rw [hβ]
      dsimp [α]
      rw [hx_len, hy_len]
      field_simp [hn_ne]
    · have hβ : β i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hmem
      rw [hβ]
      by_contra hα_ne
      have hα_pos : 0 < α i := lt_of_le_of_ne (hα_bounds i).1 (Ne.symm hα_ne)
      dsimp [α] at hα_pos
      have hx_pos : 0 < max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) := by
        by_contra hle; push Not at hle
        have h0 : max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) = 0 :=
          le_antisymm hle (le_max_left _ _)
        rw [h0, mul_zero, zero_mul] at hα_pos
        exact lt_irrefl 0 hα_pos
      have hy_pos : 0 < max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) -
          max c (((π i : ℕ) : ℝ) / (n : ℝ))) := by
        by_contra hle; push Not at hle
        have h0 : max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) -
            max c (((π i : ℕ) : ℝ) / (n : ℝ))) = 0 := le_antisymm hle (le_max_left _ _)
        rw [h0, mul_zero] at hα_pos
        exact lt_irrefl 0 hα_pos
      rw [lt_max_iff] at hx_pos hy_pos
      have hx_lt := hx_pos.resolve_left (lt_irrefl 0)
      have hy_lt := hy_pos.resolve_left (lt_irrefl 0)
      have ha_hi : a < ((i : ℝ) + 1) / (n : ℝ) := by
        linarith [le_max_left a ((i : ℝ) / (n : ℝ)),
          min_le_right b (((i : ℝ) + 1) / (n : ℝ))]
      have hlo_b : (i : ℝ) / (n : ℝ) < b := by
        linarith [le_max_right a ((i : ℝ) / (n : ℝ)),
          min_le_left b (((i : ℝ) + 1) / (n : ℝ))]
      have hc_pi : c < (((π i : ℕ) : ℝ) + 1) / (n : ℝ) := by
        linarith [le_max_left c (((π i : ℕ) : ℝ) / (n : ℝ)),
          min_le_right d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ))]
      have hlo_d : ((π i : ℕ) : ℝ) / (n : ℝ) < d := by
        linarith [le_max_right c (((π i : ℕ) : ℝ) / (n : ℝ)),
          min_le_left d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ))]
      rw [permPointConfig_def] at hmem
      by_cases hb_hi : ((i : ℝ) + 1) / (n : ℝ) ≤ b
      · by_cases hd_pi : (((π i : ℕ) : ℝ) + 1) / (n : ℝ) ≤ d
        · exact hmem ⟨⟨ha_hi.le, hb_hi⟩, ⟨hc_pi.le, hd_pi⟩⟩
        · push Not at hd_pi
          exact hn4 ⟨hlo_d, hd_pi.le⟩
      · push Not at hb_hi
        exact hn3 ⟨hlo_b, hb_hi.le⟩
  rw [hemp, hpt, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (α i - β i)|
      ≤ ∑ i : Fin n, |α i - β i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ B, |α i - β i| := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun i _ hiB ↦ ?_
        rw [heq_outside i hiB, sub_self, abs_zero]
    _ ≤ ∑ _i ∈ B, (1 / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ habs_le i
    _ = (B.card : ℝ) * (1 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (by positivity)
    _ = 4 / (n : ℝ) := by ring

/-- Two-sided rectangle-distance comparison between the empirical permuton `empiricalPermuton π`
and the permutation point-set measure `permPointMeasure π`:
`1 / n ≤ rectDist (empiricalPermuton π).toMeasure (permPointMeasure π) ≤ 4 / n`. -/
theorem step_permuton_permutation_point_measure_equivalence {n : ℕ} [NeZero n]
    (π : Equiv.Perm (Fin n)) :
    1 / (n : ℝ) ≤
        rectDist (ProbabilityTheory.empiricalPermuton π).toMeasure (permPointMeasure π) ∧
      rectDist (ProbabilityTheory.empiricalPermuton π).toMeasure (permPointMeasure π) ≤
        4 / (n : ℝ) :=
  ⟨rectDist_empiricalPermuton_permPointMeasure_ge π,
    rectDist_empiricalPermuton_permPointMeasure_le π⟩

/-! ### 2. Two-Stage Order-Preserving Permutation Regularization -/

private lemma abs_card_inter_le_of_monotone {n : ℕ} {f g : Fin n → ℝ}
    (hf : Monotone f) (hg : Monotone g) (T : Finset (Fin n)) (x : ℝ)
    [DecidablePred fun j : Fin n ↦ f j ≤ x]
    [DecidablePred fun j : Fin n ↦ g j ≤ x] :
    |(((Finset.univ.filter fun j ↦ f j ≤ x) ∩ T).card : ℝ) -
        (((Finset.univ.filter fun j ↦ g j ≤ x) ∩ T).card : ℝ)| ≤
      |((Finset.univ.filter fun j ↦ f j ≤ x).card : ℝ) -
        ((Finset.univ.filter fun j ↦ g j ≤ x).card : ℝ)| := by
  let S₁ := Finset.univ.filter fun j : Fin n ↦ f j ≤ x
  let S₂ := Finset.univ.filter fun j : Fin n ↦ g j ≤ x
  have hcomp : S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
    rw [Finset.subset_iff, Finset.subset_iff]
    by_contra! hnot
    obtain ⟨⟨j₁, hj₁_in, hj₁_out⟩, ⟨j₂, hj₂_in, hj₂_out⟩⟩ := hnot
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      at hj₁_in hj₁_out hj₂_in hj₂_out
    rcases le_total j₁ j₂ with hle | hle
    · linarith [hg hle]
    · linarith [hf hle]
  rcases hcomp with hsub | hsub
  · have hsub_T : S₁ ∩ T ⊆ S₂ ∩ T := Finset.inter_subset_inter_right hsub
    have hsdiff_sub : (S₂ ∩ T) \ (S₁ ∩ T) ⊆ S₂ \ S₁ := fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hj ⊢
      exact ⟨hj.1.1, fun h1 ↦ hj.2 ⟨h1, hj.1.2⟩⟩
    have hcard1 : ((S₂ \ S₁).card : ℝ) = (S₂.card : ℝ) - (S₁.card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      exact eq_sub_of_add_eq (by exact_mod_cast this)
    have hcard2 : (((S₂ ∩ T) \ (S₁ ∩ T)).card : ℝ) =
        ((S₂ ∩ T).card : ℝ) - ((S₁ ∩ T).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hsub_T
      exact eq_sub_of_add_eq (by exact_mod_cast this)
    have hle_nat : ((S₂ ∩ T) \ (S₁ ∩ T)).card ≤ (S₂ \ S₁).card := Finset.card_le_card hsdiff_sub
    have hle_real : ((S₂ ∩ T).card : ℝ) - ((S₁ ∩ T).card : ℝ) ≤
        (S₂.card : ℝ) - (S₁.card : ℝ) := by
      rw [← hcard1, ← hcard2]; exact_mod_cast hle_nat
    have hnn1 : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hnn2 : ((S₁ ∩ T).card : ℝ) ≤ ((S₂ ∩ T).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_T
    rw [abs_sub_comm ((S₁ ∩ T).card : ℝ), abs_sub_comm (S₁.card : ℝ),
      abs_of_nonneg (sub_nonneg.mpr hnn2), abs_of_nonneg (sub_nonneg.mpr hnn1)]
    exact hle_real
  · have hsub_T : S₂ ∩ T ⊆ S₁ ∩ T := Finset.inter_subset_inter_right hsub
    have hsdiff_sub : (S₁ ∩ T) \ (S₂ ∩ T) ⊆ S₁ \ S₂ := fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hj ⊢
      exact ⟨hj.1.1, fun h2 ↦ hj.2 ⟨h2, hj.1.2⟩⟩
    have hcard1 : ((S₁ \ S₂).card : ℝ) = (S₁.card : ℝ) - (S₂.card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      exact eq_sub_of_add_eq (by exact_mod_cast this)
    have hcard2 : (((S₁ ∩ T) \ (S₂ ∩ T)).card : ℝ) =
        ((S₁ ∩ T).card : ℝ) - ((S₂ ∩ T).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hsub_T
      exact eq_sub_of_add_eq (by exact_mod_cast this)
    have hle_nat : ((S₁ ∩ T) \ (S₂ ∩ T)).card ≤ (S₁ \ S₂).card := Finset.card_le_card hsdiff_sub
    have hle_real : ((S₁ ∩ T).card : ℝ) - ((S₂ ∩ T).card : ℝ) ≤
        (S₁.card : ℝ) - (S₂.card : ℝ) := by
      rw [← hcard1, ← hcard2]; exact_mod_cast hle_nat
    have hnn1 : (S₂.card : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hnn2 : ((S₂ ∩ T).card : ℝ) ≤ ((S₁ ∩ T).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_T
    rw [abs_of_nonneg (sub_nonneg.mpr hnn2), abs_of_nonneg (sub_nonneg.mpr hnn1)]
    exact hle_real

private lemma abs_grid_le_card_sub_le_one {n : ℕ} [NeZero n] {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    [DecidablePred fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ x] :
    |((Finset.univ.filter fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ x).card : ℝ) -
        (n : ℝ) * x| ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnx_nn : 0 ≤ (n : ℝ) * x := mul_nonneg hn_pos.le hx.1
  have hnx_le : (n : ℝ) * x ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le hx.2
  let m : ℕ := ⌊(n : ℝ) * x⌋₊
  have hm_le_n : m ≤ n := Nat.floor_le_of_le hnx_le
  have hcard : (Finset.univ.filter fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ x).card = m := by
    trans (Finset.range m).card
    · refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hj
        have hle1 : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) * x := by
          have := (div_le_iff₀ hn_pos).mp hj.2
          push_cast
          linarith
        have hle2 : (j : ℕ) + 1 ≤ m := Nat.le_floor hle1
        exact Finset.mem_range.mpr (Nat.lt_of_succ_le hle2)
      · have hk_lt : k < m := Finset.mem_range.mp hk
        refine ⟨⟨k, hk_lt.trans_le hm_le_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [div_le_iff₀ hn_pos]
        have hsucc : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
        have hm_le_nx : (m : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx_nn
        dsimp
        push_cast at hsucc
        linarith
    · exact Finset.card_range m
  rw [hcard]
  have h1 : (m : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx_nn
  have h2 : (n : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * x)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Star-discrepancy permutation regularization: if `P : Fin n → ℝ × ℝ` lies in `unitSquare` and
`starDist (pointConfigMeasure P) μ.toMeasure < C / n` (`C > 0`) for a permuton `μ`, then
`starDist (pointConfigMeasure P) (permPointMeasure (inducedPermOfPoints P)) < (2 * C + 3) / n`. -/
theorem ds_permutation_regularization {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ}
    (hP : ∀ i, P i ∈ unitSquare) (μ : ProbabilityTheory.Permuton) {C : ℝ} (hC : 0 < C)
    (hstar : starDist (pointConfigMeasure P) μ.toMeasure < C / (n : ℝ)) :
    starDist (pointConfigMeasure P) (permPointMeasure (inducedPermOfPoints P)) <
      (2 * C + 3) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let τ : Equiv.Perm (Fin n) := xOrderPerm P
  let P₁ : Fin n → ℝ × ℝ := P ∘ τ
  let P_horiz : Fin n → ℝ × ℝ := fun j ↦ (((j : ℝ) + 1) / (n : ℝ), (P₁ j).2)
  have hP₁_meas : pointConfigMeasure P₁ = pointConfigMeasure P := by
    rw [pointConfigMeasure_def, pointConfigMeasure_def]
    exact NumberTheory.Discrepancy.empiricalPointMeasure_comp_equiv P τ
  have hgrid_mono : Monotone (fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ)) := fun i j hij ↦ by
    have hle : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hgrid_mem (j : Fin n) : ((j : ℝ) + 1) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    exact ⟨div_nonneg (by positivity) hn_pos.le, (div_le_one hn_pos).mpr hj_le⟩
  have hstep1 : starDist (pointConfigMeasure P) (pointConfigMeasure P_horiz) ≤
      (C + 1) / (n : ℝ) := by
    rw [← hP₁_meas, starDist_def]
    refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let R := Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y
    rw [pointConfigMeasure_real_apply P₁ (measurableSet_Icc.prod measurableSet_Icc),
      pointConfigMeasure_real_apply P_horiz (measurableSet_Icc.prod measurableSet_Icc),
      ← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    let S₁ := Finset.univ.filter fun j : Fin n ↦ (P₁ j).1 ≤ x
    let S₂ := Finset.univ.filter fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ x
    let T := Finset.univ.filter fun j : Fin n ↦ (P₁ j).2 ∈ Set.Icc (0 : ℝ) y
    have hf1 : (Finset.univ.filter fun j : Fin n ↦ P₁ j ∈ R) = S₁ ∩ T := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, R, S₁, T,
        Set.mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(hP (τ j)).1.1, h1⟩, h2⟩⟩
    have hf2 : (Finset.univ.filter fun j : Fin n ↦ P_horiz j ∈ R) = S₂ ∩ T := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, R, S₂, T,
        P_horiz, Set.mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(hgrid_mem j).1, h1⟩, h2⟩⟩
    rw [hf1, hf2]
    rcases eq_or_ne (S₁ ∩ T) (S₂ ∩ T) with hsame | _hne
    · rw [hsame, sub_self, abs_zero]
      linarith [hC]
    · have hmono_inter := abs_card_inter_le_of_monotone (monotone_fst_comp_xOrderPerm P)
        hgrid_mono T x
      have hS₁_strip : (S₁.card : ℝ) =
          (n : ℝ) * (pointConfigMeasure P).real (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) 1) := by
        rw [← hP₁_meas,
          pointConfigMeasure_real_apply P₁ (measurableSet_Icc.prod measurableSet_Icc),
          mul_div_cancel₀ _ hn_ne]
        congr 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, Set.mem_prod, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨⟨(hP (τ j)).1.1, h⟩, (hP (τ j)).2⟩, fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
      have hstrip_diff : |(S₁.card : ℝ) - (n : ℝ) * x| ≤ C := by
        have hμ_x : μ.toMeasure.real (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) 1) = x := by
          rw [μ.isPermuton.measureReal_Icc_prod_Icc_fst le_rfl hx.1 hx.2, sub_zero]
        have hle := (abs_measureReal_Icc_zero_sub_le_starDist (pointConfigMeasure P) μ.toMeasure
          hx (right_mem_Icc.mpr zero_le_one)).trans hstar.le
        rw [hμ_x] at hle
        have hmul :
            (n : ℝ) *
                |(pointConfigMeasure P).real (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) 1) - x| ≤
              C := by
          have h1 := mul_le_mul_of_nonneg_left hle hn_pos.le
          rwa [mul_div_cancel₀ _ hn_ne] at h1
        have hlhs :
            (n : ℝ) *
                |(pointConfigMeasure P).real (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) 1) - x| =
              |(S₁.card : ℝ) - (n : ℝ) * x| := by
          symm
          rw [hS₁_strip, ← mul_sub, abs_mul, abs_of_pos hn_pos]
        rwa [hlhs] at hmul
      have hgrid_diff : |(S₂.card : ℝ) - (n : ℝ) * x| ≤ 1 := abs_grid_le_card_sub_le_one hx
      calc |((S₁ ∩ T).card : ℝ) - ((S₂ ∩ T).card : ℝ)|
          ≤ |(S₁.card : ℝ) - (S₂.card : ℝ)| := hmono_inter
        _ = |((S₁.card : ℝ) - (n : ℝ) * x) - ((S₂.card : ℝ) - (n : ℝ) * x)| := by ring_nf
        _ ≤ |(S₁.card : ℝ) - (n : ℝ) * x| + |(S₂.card : ℝ) - (n : ℝ) * x| := abs_sub _ _
        _ ≤ C + 1 := add_le_add hstrip_diff hgrid_diff
  let σ : Equiv.Perm (Fin n) := yOrderPerm P₁
  let Q₁ : Fin n → ℝ × ℝ := P_horiz ∘ σ
  let Q₂ : Fin n → ℝ × ℝ := permPointConfig (inducedPermOfPoints P) ∘ σ
  have hQ₁_meas : pointConfigMeasure Q₁ = pointConfigMeasure P_horiz := by
    rw [pointConfigMeasure_def, pointConfigMeasure_def]
    exact NumberTheory.Discrepancy.empiricalPointMeasure_comp_equiv P_horiz σ
  have hQ₂_meas : pointConfigMeasure Q₂ = permPointMeasure (inducedPermOfPoints P) := by
    rw [permPointMeasure_def, pointConfigMeasure_def, pointConfigMeasure_def]
    exact NumberTheory.Discrepancy.empiricalPointMeasure_comp_equiv _ σ
  have hQ₂_eq (k : Fin n) : Q₂ k = ((((σ k : ℕ) : ℝ) + 1) / (n : ℝ), ((k : ℝ) + 1) / (n : ℝ)) := by
    change permPointConfig (inducedPermOfPoints P) (σ k) = _
    rw [permPointConfig_def, inducedPermOfPoints_def]
    change ((((σ k : ℕ) : ℝ) + 1) / (n : ℝ), (((σ⁻¹ (σ k) : ℕ) : ℝ) + 1) / (n : ℝ)) = _
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hstep2 : starDist (pointConfigMeasure P_horiz) (permPointMeasure (inducedPermOfPoints P)) ≤
      (C + 1) / (n : ℝ) := by
    rw [← hQ₁_meas, ← hQ₂_meas, starDist_def]
    refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let R := Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y
    rw [pointConfigMeasure_real_apply Q₁ (measurableSet_Icc.prod measurableSet_Icc),
      pointConfigMeasure_real_apply Q₂ (measurableSet_Icc.prod measurableSet_Icc),
      ← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    let S₁ := Finset.univ.filter fun k : Fin n ↦ (P₁ (σ k)).2 ≤ y
    let S₂ := Finset.univ.filter fun k : Fin n ↦ ((k : ℝ) + 1) / (n : ℝ) ≤ y
    let T := Finset.univ.filter fun k : Fin n ↦
      (((σ k : ℕ) : ℝ) + 1) / (n : ℝ) ∈ Set.Icc (0 : ℝ) x
    have hf1 : (Finset.univ.filter fun k : Fin n ↦ Q₁ k ∈ R) = S₁ ∩ T := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, R, S₁, T, Q₁,
        P_horiz, Function.comp_apply, Set.mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, ⟨(hP (τ (σ k))).2.1, h2⟩⟩⟩
    have hf2 : (Finset.univ.filter fun k : Fin n ↦ Q₂ k ∈ R) = S₂ ∩ T := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, R, S₂, T,
        hQ₂_eq, Set.mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, ⟨(hgrid_mem k).1, h2⟩⟩⟩
    rw [hf1, hf2]
    have hmono_inter := abs_card_inter_le_of_monotone (monotone_snd_comp_yOrderPerm P₁)
      hgrid_mono T y
    have hP₁σ_meas : pointConfigMeasure (P₁ ∘ σ) = pointConfigMeasure P := by
      rw [← hP₁_meas, pointConfigMeasure_def, pointConfigMeasure_def]
      exact NumberTheory.Discrepancy.empiricalPointMeasure_comp_equiv P₁ σ
    have hS₁_strip : (S₁.card : ℝ) =
        (n : ℝ) * (pointConfigMeasure P).real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) y) := by
      rw [← hP₁σ_meas,
        pointConfigMeasure_real_apply (P₁ ∘ σ) (measurableSet_Icc.prod measurableSet_Icc),
        mul_div_cancel₀ _ hn_ne]
      congr 2
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, Function.comp_apply,
        Set.mem_prod, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨(hP (τ (σ k))).1, ⟨(hP (τ (σ k))).2.1, h⟩⟩, fun ⟨_, ⟨_, h⟩⟩ ↦ h⟩
    have hstrip_diff : |(S₁.card : ℝ) - (n : ℝ) * y| ≤ C := by
      have hμ_y : μ.toMeasure.real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) y) = y := by
        rw [μ.isPermuton.measureReal_Icc_prod_Icc_snd le_rfl hy.1 hy.2, sub_zero]
      have hle := (abs_measureReal_Icc_zero_sub_le_starDist (pointConfigMeasure P) μ.toMeasure
        (right_mem_Icc.mpr zero_le_one) hy).trans hstar.le
      rw [hμ_y] at hle
      have hmul :
          (n : ℝ) *
              |(pointConfigMeasure P).real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) y) - y| ≤
            C := by
        have h1 := mul_le_mul_of_nonneg_left hle hn_pos.le
        rwa [mul_div_cancel₀ _ hn_ne] at h1
      have hlhs :
          (n : ℝ) *
              |(pointConfigMeasure P).real (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) y) - y| =
            |(S₁.card : ℝ) - (n : ℝ) * y| := by
        symm
        rw [hS₁_strip, ← mul_sub, abs_mul, abs_of_pos hn_pos]
      rwa [hlhs] at hmul
    have hgrid_diff : |(S₂.card : ℝ) - (n : ℝ) * y| ≤ 1 := abs_grid_le_card_sub_le_one hy
    calc |((S₁ ∩ T).card : ℝ) - ((S₂ ∩ T).card : ℝ)|
        ≤ |(S₁.card : ℝ) - (S₂.card : ℝ)| := hmono_inter
      _ = |((S₁.card : ℝ) - (n : ℝ) * y) - ((S₂.card : ℝ) - (n : ℝ) * y)| := by ring_nf
      _ ≤ |(S₁.card : ℝ) - (n : ℝ) * y| + |(S₂.card : ℝ) - (n : ℝ) * y| := abs_sub _ _
      _ ≤ C + 1 := add_le_add hstrip_diff hgrid_diff
  calc starDist (pointConfigMeasure P) (permPointMeasure (inducedPermOfPoints P))
      ≤ starDist (pointConfigMeasure P) (pointConfigMeasure P_horiz) +
          starDist (pointConfigMeasure P_horiz) (permPointMeasure (inducedPermOfPoints P)) :=
        starDist_triangle _ _ _
    _ ≤ (C + 1) / (n : ℝ) + (C + 1) / (n : ℝ) := add_le_add hstep1 hstep2
    _ = (2 * C + 2) / (n : ℝ) := by ring
    _ < (2 * C + 3) / (n : ℝ) := div_lt_div_of_pos_right (by linarith) hn_pos

/-- Multiset formulation of `ds_permutation_regularization` for `pointMultisetMeasure`. -/
theorem ds_permutation_regularization_ofFn {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ}
    (hP : ∀ i, P i ∈ unitSquare) (μ : ProbabilityTheory.Permuton) {C : ℝ} (hC : 0 < C)
    (hstar : starDist (pointMultisetMeasure (List.ofFn P : Multiset (ℝ × ℝ))) μ.toMeasure <
      C / (n : ℝ)) :
    starDist (pointMultisetMeasure (List.ofFn P : Multiset (ℝ × ℝ)))
      (permPointMeasure (inducedPermOfPoints P)) < (2 * C + 3) / (n : ℝ) := by
  rw [pointMultisetMeasure_ofFn] at hstar ⊢
  exact ds_permutation_regularization hP μ hC hstar

/-! ### 3. Halton Permutation Approximation of the Uniform Permuton -/

/-- Halton permutation corollary: there exists `C > 0` such that for every `n ≥ 2`, some
permutation `τ : Equiv.Perm (Fin n)` satisfies
`rectDist unitSquareMeasure (empiricalPermuton τ).toMeasure ≤ C * Real.log n / n`. -/
theorem halton_empiricalPermuton_rectDist_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∃ τ : Equiv.Perm (Fin n),
        rectDist unitSquareMeasure (ProbabilityTheory.empiricalPermuton τ).toMeasure ≤
          C * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C_h, hC_h, hhalton⟩ := halton_starDist_le
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let C_tot : ℝ := 12 * C_h + 28 / Real.log (2 : ℝ)
  have hC_tot : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot, fun n _ hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlog_ge
  obtain ⟨P, hP_mem, hP_disc⟩ := hhalton n hn
  let C₁ : ℝ := C_h * Real.log (n : ℝ) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hstar_lt :
      starDist (pointConfigMeasure P) ProbabilityTheory.Permuton.indep.toMeasure <
        C₁ / (n : ℝ) := by
    rw [← unitSquareMeasure_eq_indep]
    exact hP_disc.trans_lt (div_lt_div_of_pos_right (by dsimp [C₁]; linarith) hn_pos)
  let τ : Equiv.Perm (Fin n) := inducedPermOfPoints P
  have hreg := ds_permutation_regularization hP_mem ProbabilityTheory.Permuton.indep
    hC₁_pos hstar_lt
  have hstar_τ : starDist unitSquareMeasure (permPointMeasure τ) ≤
      (3 * C_h * Real.log (n : ℝ) + 6) / (n : ℝ) := by
    calc starDist unitSquareMeasure (permPointMeasure τ)
        ≤ starDist unitSquareMeasure (pointConfigMeasure P) +
            starDist (pointConfigMeasure P) (permPointMeasure τ) := starDist_triangle _ _ _
      _ = starDist (pointConfigMeasure P) unitSquareMeasure +
            starDist (pointConfigMeasure P) (permPointMeasure τ) := by
          rw [starDist_comm unitSquareMeasure]
      _ ≤ C_h * Real.log (n : ℝ) / (n : ℝ) + (2 * C₁ + 3) / (n : ℝ) :=
          add_le_add hP_disc hreg.le
      _ = (3 * C_h * Real.log (n : ℝ) + 5) / (n : ℝ) := by dsimp [C₁]; ring
      _ ≤ (3 * C_h * Real.log (n : ℝ) + 6) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
  refine ⟨τ, ?_⟩
  calc rectDist unitSquareMeasure (ProbabilityTheory.empiricalPermuton τ).toMeasure
      ≤ rectDist unitSquareMeasure (permPointMeasure τ) +
          rectDist (permPointMeasure τ) (ProbabilityTheory.empiricalPermuton τ).toMeasure :=
        rectDist_triangle _ _ _
    _ ≤ 4 * starDist unitSquareMeasure (permPointMeasure τ) + 4 / (n : ℝ) := by
        refine add_le_add (rectDist_le_four_mul_starDist _ _) ?_
        rw [rectDist_comm]
        exact rectDist_empiricalPermuton_permPointMeasure_le τ
    _ ≤ 4 * ((3 * C_h * Real.log (n : ℝ) + 6) / (n : ℝ)) + 4 / (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hstar_τ (by norm_num)) le_rfl
    _ = (12 * C_h * Real.log (n : ℝ) + 28) / (n : ℝ) := by ring
    _ ≤ C_tot * Real.log (n : ℝ) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have h1 : (28 : ℝ) ≤ (28 / Real.log (2 : ℝ)) * Real.log (n : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          nlinarith
        have hdist : C_tot * Real.log (n : ℝ) =
            12 * C_h * Real.log (n : ℝ) + (28 / Real.log (2 : ℝ)) * Real.log (n : ℝ) := by
          dsimp [C_tot]; ring
        linarith

/-! ### 4. Universal and Absolutely Continuous Approximability Bounds -/

/-- Universal upper bound on `permApproxError`: there exists a single constant `C > 0` such that
for every permuton `μ` and every `n ≥ 2`,
`permApproxError n μ ≤ C * (Real.log n) ^ (3 / 2) / n`. -/
theorem universal_approximability_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : ProbabilityTheory.Permuton) (n : ℕ) [NeZero n], 2 ≤ n →
      permApproxError n μ ≤ C * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) := by
  obtain ⟨C_a, hC_a, habn⟩ := aistleitner_starDist_le
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hrpow2 : 0 < (Real.log (2 : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2 _
  let C_tot : ℝ := 12 * C_a + 28 / (Real.log (2 : ℝ)) ^ ((3 : ℝ) / 2)
  have hC_tot : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot, fun μ n _ hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hrpow_ge : (Real.log (2 : ℝ)) ^ ((3 : ℝ) / 2) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hlog2.le hlog_ge (by norm_num)
  obtain ⟨P, hP_mem, hP_disc⟩ := habn μ.toMeasure μ.isPermuton.measure_compl_Icc_prod_Icc n hn
  let C₁ : ℝ := C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hstar_lt : starDist (pointConfigMeasure P) μ.toMeasure < C₁ / (n : ℝ) :=
    hP_disc.trans_lt (div_lt_div_of_pos_right (by dsimp [C₁]; linarith) hn_pos)
  let τ : Equiv.Perm (Fin n) := inducedPermOfPoints P
  have hreg := ds_permutation_regularization hP_mem μ hC₁_pos hstar_lt
  have hstar_τ : starDist μ.toMeasure (permPointMeasure τ) ≤
      (3 * C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) + 5) / (n : ℝ) := by
    calc starDist μ.toMeasure (permPointMeasure τ)
        ≤ starDist μ.toMeasure (pointConfigMeasure P) +
            starDist (pointConfigMeasure P) (permPointMeasure τ) := starDist_triangle _ _ _
      _ = starDist (pointConfigMeasure P) μ.toMeasure +
            starDist (pointConfigMeasure P) (permPointMeasure τ) := by
          rw [starDist_comm μ.toMeasure]
      _ ≤ C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) + (2 * C₁ + 3) / (n : ℝ) :=
          add_le_add hP_disc hreg.le
      _ = (3 * C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) + 5) / (n : ℝ) := by dsimp [C₁]; ring
  calc permApproxError n μ
      ≤ rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton τ).toMeasure :=
        permApproxError_le μ τ
    _ ≤ rectDist μ.toMeasure (permPointMeasure τ) +
          rectDist (permPointMeasure τ) (ProbabilityTheory.empiricalPermuton τ).toMeasure :=
        rectDist_triangle _ _ _
    _ ≤ 4 * starDist μ.toMeasure (permPointMeasure τ) + 4 / (n : ℝ) := by
        refine add_le_add (rectDist_le_four_mul_starDist _ _) ?_
        rw [rectDist_comm]
        exact rectDist_empiricalPermuton_permPointMeasure_le τ
    _ ≤ 4 * ((3 * C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) + 5) / (n : ℝ)) + 4 / (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hstar_τ (by norm_num)) le_rfl
    _ = (12 * C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) + 24) / (n : ℝ) := by ring
    _ ≤ C_tot * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have h28 : (24 : ℝ) ≤
            (28 / (Real.log (2 : ℝ)) ^ ((3 : ℝ) / 2)) *
              (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hrpow2]
          nlinarith
        have hdist : C_tot * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) =
            12 * C_a * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) +
              (28 / (Real.log (2 : ℝ)) ^ ((3 : ℝ) / 2)) *
                (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
          dsimp [C_tot]; ring
        linarith

/-- Big-`O` formulation `D_n(μ) = O((log n)^{3/2} / n)` along `atTop` on `ℕ+`. -/
theorem isBigO_permApproxError_universal (μ : ProbabilityTheory.Permuton) :
    (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) =O[atTop]
      (fun n : ℕ+ ↦ (Real.log ((n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((n : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hup⟩ := universal_approximability_upper
  rw [Asymptotics.isBigO_iff']
  refine ⟨C, hC, Filter.eventually_atTop.mpr ⟨⟨2, by decide⟩, fun n hn ↦ ?_⟩⟩
  have hn2 : 2 ≤ (n : ℕ) := hn
  have hlog_nn : 0 ≤ Real.log ((n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (n : ℕ)))
  have hrhs_nn : 0 ≤ (Real.log ((n : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) / ((n : ℕ) : ℝ) := by
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (permApproxError_nonneg (n : ℕ) μ), abs_of_nonneg hrhs_nn, ← mul_div_assoc]
  exact hup μ (n : ℕ) hn2

/-- Absolutely continuous lower bound: if `μ.toMeasure ≪ volume`, there exist `c > 0` and `N₀ : ℕ`
such that `c * Real.sqrt (Real.log n) / n ≤ permApproxError n μ` for every `n ≥ N₀`. -/
theorem universal_approximability_absCont_lower (μ : ProbabilityTheory.Permuton)
    (hac : μ.toMeasure ≪ volume) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
      c * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ≤ permApproxError n μ := by
  obtain ⟨c₀, hc₀, hchen⟩ :=
    chen_starDist_gt μ.toMeasure μ.isPermuton.measure_compl_Icc_prod_Icc hac
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let K : ℕ := ⌈((8 / c₀) ^ 2) / Real.log (2 : ℝ)⌉₊ + 1
  let N₀ : ℕ := 2 ^ K
  refine ⟨c₀ / 2, by positivity, N₀, fun n _ hn ↦ ?_⟩
  have hN₀_ge1 : 1 ≤ N₀ := Nat.one_le_pow K 2 (by decide)
  have hn1 : 1 ≤ n := hN₀_ge1.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK_ge : ((8 / c₀) ^ 2) / Real.log (2 : ℝ) ≤ (K : ℝ) := by
    calc ((8 / c₀) ^ 2) / Real.log (2 : ℝ)
        ≤ (⌈((8 / c₀) ^ 2) / Real.log (2 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
  have hlog_ge : (8 / c₀) ^ 2 ≤ Real.log (n : ℝ) := by
    have h1 : (8 / c₀) ^ 2 ≤ (K : ℝ) * Real.log (2 : ℝ) :=
      (div_le_iff₀ hlog2).mp hK_ge
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : Real.log (((2 ^ K : ℕ) : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h3
    linarith
  have hsqrt_ge : 8 / c₀ ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have := Real.sqrt_le_sqrt hlog_ge
    rwa [Real.sqrt_sq (by positivity)] at this
  have hc₀_sqrt : 8 ≤ c₀ * Real.sqrt (Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsqrt_ge hc₀.le
    rwa [mul_div_cancel₀ 8 hc₀.ne'] at this
  obtain ⟨π, hπ⟩ := exists_perm_eq_permApproxError n μ
  rw [← hπ]
  have hch := hchen n hn1 (permPointConfig π)
  rw [← permPointMeasure_def] at hch
  have htri : starDist (permPointMeasure π) μ.toMeasure ≤
      4 / (n : ℝ) + rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure := by
    calc starDist (permPointMeasure π) μ.toMeasure
        ≤ rectDist (permPointMeasure π) μ.toMeasure := starDist_le_rectDist _ _
      _ ≤ rectDist (permPointMeasure π) (ProbabilityTheory.empiricalPermuton π).toMeasure +
            rectDist (ProbabilityTheory.empiricalPermuton π).toMeasure μ.toMeasure :=
          rectDist_triangle _ _ _
      _ = rectDist (ProbabilityTheory.empiricalPermuton π).toMeasure (permPointMeasure π) +
            rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure := by
          rw [rectDist_comm (permPointMeasure π), rectDist_comm _ μ.toMeasure]
      _ ≤ 4 / (n : ℝ) +
            rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure :=
          add_le_add (rectDist_empiricalPermuton_permPointMeasure_le π) le_rfl
  have hgap : (c₀ / 2) * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ≤
      c₀ * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) - 4 / (n : ℝ) := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    linarith
  linarith

/-- Big-`O` (`Ω`) formulation `(log n)^{1/2} / n = O(D_n(μ))` when `μ.toMeasure ≪ volume`. -/
theorem isBigO_absCont_permApproxError (μ : ProbabilityTheory.Permuton)
    (hac : μ.toMeasure ≪ volume) :
    (fun n : ℕ+ ↦ (Real.log ((n : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) / ((n : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) := by
  obtain ⟨c, hc, N₀, hlow⟩ := universal_approximability_absCont_lower μ hac
  rw [Asymptotics.isBigO_iff']
  refine ⟨1 / c, by positivity, Filter.eventually_atTop.mpr ⟨⟨max N₀ 1, by positivity⟩, ?_⟩⟩
  intro n hn
  have hN₀ : N₀ ≤ (n : ℕ) := (le_max_left N₀ 1).trans hn
  have hn1 : 1 ≤ (n : ℕ) := (le_max_right N₀ 1).trans hn
  have hlog_nn : 0 ≤ Real.log ((n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlhs_nn : 0 ≤ (Real.log ((n : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) / ((n : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn,
    abs_of_nonneg (permApproxError_nonneg (n : ℕ) μ), ← Real.sqrt_eq_rpow]
  have hstep := hlow (n : ℕ) hN₀
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 1 / c)
  rwa [← mul_div_assoc, ← mul_assoc, one_div_mul_cancel hc.ne', one_mul] at hmul

end Papers.arxiv_2605_02298
