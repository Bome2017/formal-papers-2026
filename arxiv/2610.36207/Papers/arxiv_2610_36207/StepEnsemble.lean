/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.WTTripleTransforms

/-!
# Discrete Step-Function Ensembles and Unconditional Strict Improvement over `(1, 1, 1)`

Formalization of the discrete step-function window and table ensembles from Section
`\label{sec:optimization}` (`\label{sec:setup}`, Subsection "Constraints",
`\label{eq:condition0}`--`\label{eq:condition5}`), soundness of the finite matrix verification
criteria for `IsWTTriple` and `IsStrongWTTriple`, and
an unconditional explicit rational step-function instantiation proving that `(2, 16 / 9, 5 / 9)` is
a strong WT-triple with `2 * √(α * β) = 8 * √5 / 9 < 2`, strictly beating the Erdős--Turán
constant `2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36207.stepWindow`,
  `Papers.arxiv_2610_36207.stepTable`,
  `Papers.arxiv_2610_36207.realConv_stepWindow_stepTable`,
  `Papers.arxiv_2610_36207.realConv_stepWindow_stepTable_grid`: discrete step-function window and
  mirrored table constructions and their tent-series and gridpoint convolution formulas.
* `Papers.arxiv_2610_36207.isWTTripleWitness_of_discrete_matrices`,
  `Papers.arxiv_2610_36207.isWTTriple_of_discrete_matrices`,
  `Papers.arxiv_2610_36207.isStrongWTTripleWitness_of_discrete_matrices`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_of_discrete_matrices`: soundness of the discrete
  matrix constraints for WT-triples and strong WT-triples.
* `Papers.arxiv_2610_36207.isStrongWTTripleWitness_two_sixteen_ninths_five_ninths`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_two_sixteen_ninths_five_ninths`,
  `Papers.arxiv_2610_36207.exists_isStrongWTTriple_lt_two`: unconditional rational step-function
  strong WT-triple `(2, 16 / 9, 5 / 9)` achieving `2 * √(α * β) = 8 * √5 / 9 < 2`.

## Source correspondence

Corresponds to Section `\label{sec:optimization}` (`\label{sec:setup}`, Subsection "Constraints",
`\label{eq:condition0}`--`\label{eq:condition5}`) of `main.tex`
(`arXiv:2610.36207`), plus an unconditional `N = 4` rational step-ensemble instantiation
demonstrating strict improvement below `2 * √(α * β) = 2`.

## Formalization Notes

* In `\label{sec:setup}` and `\label{eq:condition3}` (`main.tex` line 1154), because `h` is
  mirrored in `t_i`, the inner product `G_i · H_i[j, j + N - 1]` computes
  `(w_i * t_i)((2N - j)δ) / δ` rather than `(w_i * t_i)(jδ) / δ`; as `j` ranges over
  `0 ≤ j ≤ 2N`, the system of constraints is nevertheless equivalent to `E[w * t(kδ)] ≥ 1` for all
  `0 ≤ k ≤ 2N`.
* In Subsection "Constraints" (`\label{eq:condition2}`, `main.tex` lines 1146--1149), the text
  states that `G_{ij} ≥ 0` alone produces strong WT-triples, whereas `\label{def:WT-triple}`
  requires both `w ≥ 0` and `t ≥ 0` (so `H_{ij} ≥ 0` is also required for `IsStrongWTTriple`, while
  `G_{ij} ≥ 0` alone suffices for `IsWTTriple`).
-/

@[expose] public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set

private lemma ae_notMem_pair (a b : ℝ) : ∀ᵐ y ∂volume, y ∉ ({a, b} : Set ℝ) :=
  ae_iff.mpr (by
    convert (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume using 2
    ext y; simp [or_iff_not_imp_left])

section DiscreteMatrices

private noncomputable def gridStep (δ c : ℝ) {M : ℕ} (v : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin M, v j * stepIndicator ((j : ℝ) * δ - c) (((j : ℝ) + 1) * δ - c) x

/-- Discrete step-function window on `[0, υ)` with `N` equal bins of width `υ / N`. -/
noncomputable def stepWindow (υ : ℝ) {N : ℕ} (g : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, g j * stepIndicator ((j : ℝ) * (υ / N)) (((j : ℝ) + 1) * (υ / N)) x

/-- Definitional unfolding of `stepWindow`. -/
lemma stepWindow_def (υ : ℝ) {N : ℕ} (g : Fin N → ℝ) (x : ℝ) :
    stepWindow υ g x =
      ∑ j : Fin N, g j * stepIndicator ((j : ℝ) * (υ / N)) (((j : ℝ) + 1) * (υ / N)) x := rfl

/-- Discrete step-function table on `[-υ, 2υ)` with `3 * N` equal bins of width `υ / N`, indexed
in mirrored order `h (Fin.rev j)`. -/
noncomputable def stepTable (υ : ℝ) {N : ℕ} (h : Fin (3 * N) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (3 * N),
    h (Fin.rev j) * stepIndicator ((j : ℝ) * (υ / N) - υ) (((j : ℝ) + 1) * (υ / N) - υ) x

/-- Definitional unfolding of `stepTable`. -/
lemma stepTable_def (υ : ℝ) {N : ℕ} (h : Fin (3 * N) → ℝ) (x : ℝ) :
    stepTable υ h x =
      ∑ j : Fin (3 * N),
        h (Fin.rev j) *
          stepIndicator ((j : ℝ) * (υ / N) - υ) (((j : ℝ) + 1) * (υ / N) - υ) x := rfl

private lemma stepWindow_eq_gridStep (υ : ℝ) {N : ℕ} (g : Fin N → ℝ) :
    stepWindow υ g = gridStep (υ / N) 0 g := by ext x; simp [stepWindow_def, gridStep]

private lemma stepTable_eq_gridStep (υ : ℝ) {N : ℕ} (h : Fin (3 * N) → ℝ) :
    stepTable υ h = gridStep (υ / N) υ (fun j ↦ h (Fin.rev j)) := rfl

private lemma stepIndicator_grid_disjoint_mul {M : ℕ} {δ c : ℝ} (hδ : 0 ≤ δ) {a b : Fin M}
    (hab : a ≠ b) (x : ℝ) :
    stepIndicator ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c) x *
      stepIndicator ((b : ℝ) * δ - c) (((b : ℝ) + 1) * δ - c) x = 0 := by
  by_cases ha : x ∈ Set.Ico ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c)
  · have hb : x ∉ Set.Ico ((b : ℝ) * δ - c) (((b : ℝ) + 1) * δ - c) := fun hb ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · have hle : ((a : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast hlt
        nlinarith [ha.2, hb.1]
      · have hle : ((b : ℝ) + 1) ≤ (a : ℝ) := by exact_mod_cast hlt
        nlinarith [hb.2, ha.1]
    rw [stepIndicator_of_notMem hb, mul_zero]
  · rw [stepIndicator_of_notMem ha, zero_mul]

private lemma measurable_gridStep (δ c : ℝ) {M : ℕ} (v : Fin M → ℝ) :
    Measurable (gridStep δ c v) := by
  unfold gridStep
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_stepIndicator _ _)

private lemma integrable_sq_gridStep (δ c : ℝ) {M : ℕ} (v : Fin M → ℝ) :
    Integrable (fun x ↦ gridStep δ c v x ^ 2) := by
  have hint : Integrable (gridStep δ c v) :=
    integrable_finsetSum _ fun _ _ ↦ (integrable_stepIndicator _ _).const_mul _
  refine integrable_sq_of_integrable_of_bdd hint ⟨∑ j : Fin M, |v j|, fun x ↦ ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_stepIndicator_le_one _ _ x)

private lemma gridStep_nonneg {δ c : ℝ} {M : ℕ} {v : Fin M → ℝ} (hv : ∀ j, 0 ≤ v j) (x : ℝ) :
    0 ≤ gridStep δ c v x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j) (stepIndicator_nonneg _ _ x)

private lemma gridStep_eq_zero_of_notMem {δ c : ℝ} (hδ : 0 ≤ δ) {M : ℕ} (v : Fin M → ℝ)
    {x : ℝ} (hx : x ∉ Set.Icc (-c) ((M : ℝ) * δ - c)) : gridStep δ c v x = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico ((j : ℝ) * δ - c) (((j : ℝ) + 1) * δ - c) := fun hm ↦ hx
    ⟨(by have := mul_nonneg (Nat.cast_nonneg j.1) hδ; linarith [hm.1]),
     (by have hle : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.2
         nlinarith [hm.2])⟩
  rw [stepIndicator_of_notMem hnot, mul_zero]

private lemma integral_gridStep {δ c : ℝ} (hδ : 0 ≤ δ) {M : ℕ} (v : Fin M → ℝ) :
    ∫ x : ℝ, gridStep δ c v x = (∑ j : Fin M, v j) * δ := by
  unfold gridStep
  rw [integral_finsetSum _ fun j _ ↦ (integrable_stepIndicator _ _).const_mul (v j)]
  have hterm (j : Fin M) :
      ∫ x : ℝ, v j * stepIndicator ((j : ℝ) * δ - c) (((j : ℝ) + 1) * δ - c) x = v j * δ := by
    rw [integral_const_mul, integral_stepIndicator,
      show (((j : ℝ) + 1) * δ - c - ((j : ℝ) * δ - c)) = δ by ring, max_eq_right hδ]
  simp_rw [hterm, Finset.sum_mul]

private lemma integral_sq_gridStep {δ c : ℝ} (hδ : 0 ≤ δ) {M : ℕ} (v : Fin M → ℝ) :
    ∫ x : ℝ, gridStep δ c v x ^ 2 = (∑ j : Fin M, v j ^ 2) * δ := by
  have hsq : (fun x : ℝ ↦ gridStep δ c v x ^ 2) = gridStep δ c (fun j ↦ v j ^ 2) := by
    ext x; simp only [gridStep, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [show (v a * stepIndicator ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c) x) *
          (v a * stepIndicator ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c) x) =
        v a * v a * stepIndicator ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c) x ^ 2 by ring,
        stepIndicator_sq]
    · intro b _ hba
      rw [show (v a * stepIndicator ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c) x) *
          (v b * stepIndicator ((b : ℝ) * δ - c) (((b : ℝ) + 1) * δ - c) x) =
        (v a * v b) * (stepIndicator ((a : ℝ) * δ - c) (((a : ℝ) + 1) * δ - c) x *
          stepIndicator ((b : ℝ) * δ - c) (((b : ℝ) + 1) * δ - c) x) by ring,
        stepIndicator_grid_disjoint_mul hδ hba.symm x, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsq, integral_gridStep hδ]

private lemma stepTable_eq_one_of_mem_Ioo {υ : ℝ} (hυ : 0 < υ) {N : ℕ} (hN : 0 < N)
    {h : Fin (3 * N) → ℝ} (hh1 : ∀ j : Fin (3 * N), N ≤ j.1 → j.1 < 2 * N → h j = 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 υ) : stepTable υ h x = 1 := by
  let δ : ℝ := υ / N
  have hδ : 0 < δ := div_pos hυ (Nat.cast_pos.mpr hN)
  have hNδ : (N : ℝ) * δ = υ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  let k : ℕ := Nat.floor ((x + υ) / δ)
  have hk_ge : N ≤ k := by refine Nat.le_floor ?_; rw [le_div_iff₀ hδ, hNδ]; linarith [hx.1]
  have hk_lt : k < 2 * N := by
    refine (Nat.floor_lt (div_nonneg (by linarith [hx.1, hυ]) hδ.le)).mpr ?_
    rw [div_lt_iff₀ hδ]; push_cast; linarith [hx.2, hNδ]
  let j₀ : Fin (3 * N) := ⟨k, by omega⟩
  have hmem : x ∈ Set.Ico ((j₀ : ℝ) * δ - υ) (((j₀ : ℝ) + 1) * δ - υ) := by
    have hfl : (k : ℝ) ≤ (x + υ) / δ := Nat.floor_le (div_nonneg (by linarith [hx.1, hυ]) hδ.le)
    have hlt : (x + υ) / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one ((x + υ) / δ)
    exact ⟨by have := (le_div_iff₀ hδ).mp hfl; dsimp [j₀]; linarith,
      by have := (div_lt_iff₀ hδ).mp hlt; dsimp [j₀]; linarith⟩
  rw [stepTable_def, Finset.sum_eq_single j₀]
  · rw [stepIndicator_of_mem hmem, mul_one, hh1 (Fin.rev j₀)] <;>
      · rw [Fin.val_rev]; dsimp [j₀]; omega
  · intro j _ hjj0
    have hnot : x ∉ Set.Ico ((j : ℝ) * δ - υ) (((j : ℝ) + 1) * δ - υ) := fun hm ↦ by
      have hmul := stepIndicator_grid_disjoint_mul (c := υ) hδ.le hjj0 x
      rw [stepIndicator_of_mem hm, stepIndicator_of_mem hmem] at hmul; norm_num at hmul
    rw [stepIndicator_of_notMem hnot, mul_zero]
  · intro hj0; exact absurd (Finset.mem_univ j₀) hj0

private lemma realConv_stepIndicator_stepIndicator {a b L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    Real.realConv (stepIndicator a (a + L)) (stepIndicator b (b + L)) x =
      L * tent ((x - (a + b + L)) / L) := by
  have hae : (fun y : ℝ ↦ stepIndicator a (a + L) y * stepIndicator b (b + L) (x - y)) =ᵐ[volume]
      fun y : ℝ ↦ stepIndicator a (a + L) y * tilde (stepIndicator (-(b + L)) (-b)) (x - y) := by
    filter_upwards [ae_notMem_pair (x - b) (x - (b + L))] with y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    simp only [tilde_apply, stepIndicator_apply]
    have hiff : (b ≤ x - y ∧ x - y < b + L) ↔ (-(b + L) ≤ -(x - y) ∧ -(x - y) < -b) :=
      ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, lt_of_le_of_ne (by linarith) fun heq ↦ hy.1 (by linarith)⟩,
       fun ⟨_, _⟩ ↦ ⟨by linarith, lt_of_le_of_ne (by linarith) fun heq ↦ hy.2 (by linarith)⟩⟩
    by_cases h2 : -(b + L) ≤ -(x - y) ∧ -(x - y) < -b
    · have h1 := hiff.mpr h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · have h1 : ¬ (b ≤ x - y ∧ x - y < b + L) := fun hm ↦ h2 (hiff.mp hm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  rw [Real.realConv_def, integral_congr_ae hae, ← Real.realConv_def]
  rw [show stepIndicator (-(b + L)) (-b) = stepIndicator (-(b + L)) (-(b + L) + L) by
    congr 1; ring, realConv_stepIndicator_tilde hL x]
  congr 2; ring

/-- Exact tent-series formula for `Real.realConv (stepWindow υ g) (stepTable υ h)`. -/
theorem realConv_stepWindow_stepTable {υ : ℝ} (hυ : 0 < υ) {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ) (h : Fin (3 * N) → ℝ) (x : ℝ) :
    Real.realConv (stepWindow υ g) (stepTable υ h) x =
      (υ / N) * ∑ a : Fin N, ∑ r : Fin (3 * N),
        g a * h r * tent (x / (υ / N) - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ))) := by
  let δ : ℝ := υ / N
  have hδ : 0 < δ := div_pos hυ (Nat.cast_pos.mpr hN)
  have hNδ : (N : ℝ) * δ = υ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  rw [Real.realConv_def]
  have hexp : (fun y : ℝ ↦ stepWindow υ g y * stepTable υ h (x - y)) =
      fun y : ℝ ↦ ∑ a : Fin N, ∑ b : Fin (3 * N), (g a * h (Fin.rev b)) *
        (stepIndicator ((a : ℝ) * δ) ((a : ℝ) * δ + δ) y *
          stepIndicator ((b : ℝ) * δ - υ) (((b : ℝ) * δ - υ) + δ) (x - y)) := by
    ext y; simp only [stepWindow_def, stepTable_def]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show ((a : ℝ) + 1) * δ = (a : ℝ) * δ + δ by ring,
      show ((b : ℝ) + 1) * δ - υ = ((b : ℝ) * δ - υ) + δ by ring]; ring
  have hint_pair (a : Fin N) (b : Fin (3 * N)) :
      Integrable fun y : ℝ ↦ (g a * h (Fin.rev b)) *
        (stepIndicator ((a : ℝ) * δ) ((a : ℝ) * δ + δ) y *
          stepIndicator ((b : ℝ) * δ - υ) (((b : ℝ) * δ - υ) + δ) (x - y)) :=
    (integrable_mul_of_integrable_of_bdd (integrable_stepIndicator _ _)
      ((measurable_stepIndicator _ _).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      ⟨1, fun z ↦ abs_stepIndicator_le_one _ _ _⟩).const_mul _
  rw [hexp, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_pair a b]
  have hsum_a (a : Fin N) :
      (∫ y : ℝ, ∑ b : Fin (3 * N), (g a * h (Fin.rev b)) *
        (stepIndicator ((a : ℝ) * δ) ((a : ℝ) * δ + δ) y *
          stepIndicator ((b : ℝ) * δ - υ) (((b : ℝ) * δ - υ) + δ) (x - y))) =
      δ * ∑ r : Fin (3 * N), g a * h r * tent (x / δ - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ))) := by
    rw [integral_finsetSum _ fun b _ ↦ hint_pair a b]
    have hterm (b : Fin (3 * N)) :
        (∫ y : ℝ, (g a * h (Fin.rev b)) *
          (stepIndicator ((a : ℝ) * δ) ((a : ℝ) * δ + δ) y *
            stepIndicator ((b : ℝ) * δ - υ) (((b : ℝ) * δ - υ) + δ) (x - y))) =
          (g a * h (Fin.rev b)) *
            (δ * tent ((x - ((a : ℝ) * δ + ((b : ℝ) * δ - υ) + δ)) / δ)) := by
      rw [integral_const_mul, ← Real.realConv_def, realConv_stepIndicator_stepIndicator hδ.le x]
    simp_rw [hterm]
    rw [← Fintype.sum_equiv Fin.revPerm (fun r : Fin (3 * N) ↦ (g a * h (Fin.rev (Fin.rev r))) *
        (δ * tent ((x - ((a : ℝ) * δ + (((Fin.rev r : ℕ) : ℝ) * δ - υ) + δ)) / δ)))
      (fun b : Fin (3 * N) ↦ (g a * h (Fin.rev b)) *
        (δ * tent ((x - ((a : ℝ) * δ + ((b : ℝ) * δ - υ) + δ)) / δ))) (fun r ↦ by simp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.rev_rev, Fin.val_rev]
    have hcast : ((3 * N - (r.1 + 1) : ℕ) : ℝ) = 3 * (N : ℝ) - ((r : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : r.1 + 1 ≤ 3 * N)]; push_cast; ring
    have hnum : (a : ℝ) * δ + (((3 * N - (r.1 + 1) : ℕ) : ℝ) * δ - υ) + δ =
        ((2 * (N : ℤ) + (a : ℤ) - (r : ℤ) : ℤ) : ℝ) * δ := by
      rw [hcast]; push_cast; linarith [hNδ]
    rw [hnum, sub_div, mul_div_cancel_right₀ _ hδ.ne']; push_cast; ring
  simp_rw [hsum_a, ← Finset.mul_sum]; dsimp [δ]

private lemma tent_sub_int_affine (k m : ℤ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    tent ((k : ℝ) + θ - (m : ℝ)) =
      (1 - θ) * tent ((k : ℝ) - (m : ℝ)) + θ * tent ((k : ℝ) + 1 - (m : ℝ)) := by
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · have hm1 : (m : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    rw [tent_eq_zero_of_one_le (le_abs.mpr (Or.inl (by linarith))),
      tent_eq_zero_of_one_le (le_abs.mpr (Or.inl (by linarith))),
      tent_eq_zero_of_one_le (le_abs.mpr (Or.inl (by linarith)))]; ring
  · rw [show (m : ℝ) + θ - (m : ℝ) = θ by ring, tent_def, abs_of_nonneg hθ0,
      max_eq_right (by linarith), show (m : ℝ) - (m : ℝ) = 0 by ring, tent_zero,
      show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, tent_eq_zero_of_one_le (by norm_num)]; ring
  · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hgt) with rfl | hgt2
    · rw [show (k : ℝ) + θ - ((k + 1 : ℤ) : ℝ) = -(1 - θ) by push_cast; ring, tent_neg,
        tent_def, abs_of_nonneg (by linarith), max_eq_right (by linarith),
        show (k : ℝ) - ((k + 1 : ℤ) : ℝ) = -1 by push_cast; ring, tent_neg,
        tent_eq_zero_of_one_le (by norm_num),
        show (k : ℝ) + 1 - ((k + 1 : ℤ) : ℝ) = 0 by push_cast; ring, tent_zero]; ring
    · have hm2 : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ m)
      rw [tent_eq_zero_of_one_le (le_abs.mpr (Or.inr (by linarith))),
        tent_eq_zero_of_one_le (le_abs.mpr (Or.inr (by linarith))),
        tent_eq_zero_of_one_le (le_abs.mpr (Or.inr (by linarith)))]; ring

/-- Gridpoint evaluation of `Real.realConv (stepWindow υ g) (stepTable υ h)` at `m * (υ / N)`
for `m ≤ 2 * N`. -/
theorem realConv_stepWindow_stepTable_grid {υ : ℝ} (hυ : 0 < υ) {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ) (h : Fin (3 * N) → ℝ) {m : ℕ} (hm : m ≤ 2 * N) :
    Real.realConv (stepWindow υ g) (stepTable υ h) ((m : ℝ) * (υ / N)) =
      (∑ a : Fin N, g a * h ⟨2 * N - m + a.1, by omega⟩) * (υ / N) := by
  have hδ : 0 < υ / N := div_pos hυ (Nat.cast_pos.mpr hN)
  rw [realConv_stepWindow_stepTable hυ hN g h, mul_comm (υ / N)]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  let r₀ : Fin (3 * N) := ⟨2 * N - m + a.1, by omega⟩
  have hr₀z : (r₀ : ℤ) = 2 * (N : ℤ) - (m : ℤ) + (a : ℤ) := by
    have : (r₀ : ℕ) = 2 * N - m + a.1 := rfl; omega
  rw [Finset.sum_eq_single r₀]
  · have harg : ((m : ℝ) * (υ / N)) / (υ / N) - (2 * (N : ℤ) + (a : ℤ) - (r₀ : ℤ)) = 0 := by
      rw [mul_div_cancel_right₀ _ hδ.ne']
      have hcast : (m : ℝ) - (2 * ((N : ℤ) : ℝ) + ((a : ℤ) : ℝ) - ((r₀ : ℤ) : ℝ)) =
          (((m : ℤ) - (2 * (N : ℤ) + (a : ℤ) - (r₀ : ℤ)) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, show ((m : ℤ) - (2 * (N : ℤ) + (a : ℤ) - (r₀ : ℤ)) : ℤ) = 0 by omega,
        Int.cast_zero]
    rw [harg, tent_zero, mul_one]
  · intro r _ hrr₀
    have hne : (m : ℤ) - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ)) ≠ 0 := fun heq ↦ hrr₀ (by ext; omega)
    have habs :
        (1 : ℝ) ≤ |((m : ℝ) * (υ / N)) / (υ / N) - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ))| := by
      rw [mul_div_cancel_right₀ _ hδ.ne']
      have hcast : (m : ℝ) - (2 * ((N : ℤ) : ℝ) + ((a : ℤ) : ℝ) - ((r : ℤ) : ℝ)) =
          (((m : ℤ) - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ)) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    rw [tent_eq_zero_of_one_le habs, mul_zero]
  · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀

private lemma expected_realConv_stepWindow_stepTable_ge_of_grid {υ : ℝ} (hυ : 0 < υ)
    {K N : ℕ} (hN : 0 < N) {p : Fin K → ℝ}
    {G : Fin K → Fin N → ℝ} {H : Fin K → Fin (3 * N) → ℝ}
    (hconv : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin K, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (υ / N))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * υ)) :
    1 ≤ ∑ i : Fin K, p i * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i)) x := by
  let δ : ℝ := υ / N
  have hδ : 0 < δ := div_pos hυ (Nat.cast_pos.mpr hN)
  have hNδ : (N : ℝ) * δ = υ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  let k : ℕ := Nat.floor (x / δ)
  have hk_lt : k < 2 * N := (Nat.floor_lt (div_nonneg hx.1.le hδ.le)).mpr <| by
    rw [div_lt_iff₀ hδ]; push_cast; linarith [hx.2, hNδ]
  let θ : ℝ := x / δ - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (div_nonneg hx.1.le hδ.le))
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one (x / δ)]
  have hpiece (i : Fin K) :
      Real.realConv (stepWindow υ (G i)) (stepTable υ (H i)) x =
        (1 - θ) * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i)) ((k : ℝ) * δ) +
          θ * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i))
            (((k + 1 : ℕ) : ℝ) * δ) := by
    rw [realConv_stepWindow_stepTable hυ hN, realConv_stepWindow_stepTable hυ hN,
      realConv_stepWindow_stepTable hυ hN]
    have hx_eq : x / δ = ((k : ℤ) : ℝ) + θ := by push_cast; simp [θ]
    have hk_eq : ((k : ℝ) * δ) / δ = ((k : ℤ) : ℝ) := by
      rw [mul_div_cancel_right₀ _ hδ.ne']; push_cast; rfl
    have hk1_eq : (((k + 1 : ℕ) : ℝ) * δ) / δ = ((k : ℤ) : ℝ) + 1 := by
      rw [mul_div_cancel_right₀ _ hδ.ne']; push_cast; ring
    have hsum_aff :
        (∑ a : Fin N, ∑ r : Fin (3 * N),
          G i a * H i r * tent (x / δ - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ)))) =
        (1 - θ) * (∑ a : Fin N, ∑ r : Fin (3 * N),
          G i a * H i r * tent ((k : ℝ) * δ / δ - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ)))) +
        θ * (∑ a : Fin N, ∑ r : Fin (3 * N),
          G i a * H i r *
            tent (((k + 1 : ℕ) : ℝ) * δ / δ - (2 * (N : ℤ) + (a : ℤ) - (r : ℤ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub := tent_sub_int_affine (k : ℤ) (2 * (N : ℤ) + (a : ℤ) - (r : ℤ)) hθ0 hθ1
      push_cast at hsub; rw [hx_eq, hk_eq, hk1_eq]; push_cast; rw [hsub]; ring
    rw [hsum_aff]; ring
  have hgrid (m : ℕ) (hm : m ≤ 2 * N) :
      1 ≤ ∑ i : Fin K,
        p i * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i)) ((m : ℝ) * δ) := by
    let j : Fin (2 * N + 1) := ⟨2 * N - m, by omega⟩
    refine (hconv j).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [realConv_stepWindow_stepTable_grid hυ hN (G i) (H i) hm]
    have hinner : (∑ a : Fin N, G i a * H i ⟨2 * N - m + a.1, by omega⟩) =
        ∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩ := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hinner]; ring
  have hcomb :
      ∑ i : Fin K, p i * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i)) x =
        (1 - θ) * (∑ i : Fin K,
          p i * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i)) ((k : ℝ) * δ)) +
        θ * (∑ i : Fin K,
          p i * Real.realConv (stepWindow υ (G i)) (stepTable υ (H i))
            (((k + 1 : ℕ) : ℝ) * δ)) := by
    simp_rw [hpiece, mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcomb]; have h1 := hgrid k hk_lt.le; have h2 := hgrid (k + 1) (by omega); nlinarith

/-- Any probability vector `p` and matrices `G, H` satisfying the discrete flatness, unit
normalization, window nonnegativity, $L^2$, and gridpoint convolution constraints yield a WT-triple
witness for `(υ, α, β)` at table scale `σ = 2υ`. -/
theorem isWTTripleWitness_of_discrete_matrices {υ α β : ℝ} {K N : ℕ}
    (hK : 0 < K) (hN : 0 < N) (hυ : 0 < υ) (hα : 0 < α) (hβ : 0 < β)
    {p : Fin K → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin K → Fin N → ℝ} {H : Fin K → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin K) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (υ / N) = 1) (hG_nonneg : ∀ i j, 0 ≤ G i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (υ / N) ≤ 2 * υ + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (υ / N) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin K, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (υ / N)) :
    IsWTTripleWitness υ α β (2 * υ) p
      (fun i ↦ stepWindow υ (G i)) (fun i ↦ stepTable υ (H i)) := by
  have hδ : 0 ≤ υ / N := div_nonneg hυ.le (Nat.cast_nonneg N)
  have hNδ : (N : ℝ) * (υ / N) = υ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  refine ⟨hK, hυ, hα, hβ, le_rfl, hp_nonneg, hp_sum, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_,
    fun x ↦ ?_, fun _ hx ↦ expected_realConv_stepWindow_stepTable_ge_of_grid hυ hN hconv_grid hx⟩
  · dsimp only; rw [stepWindow_eq_gridStep]
    refine ⟨(measurable_gridStep _ _ _).aestronglyMeasurable, integrable_sq_gridStep _ _ _,
      fun _ hx ↦ gridStep_eq_zero_of_notMem hδ (G i) (by simpa [hNδ] using hx), ?_⟩
    rw [integral_gridStep hδ, Finset.sum_mul]; exact hG_norm i
  · dsimp only; rw [stepTable_eq_gridStep]
    refine ⟨(measurable_gridStep _ _ _).aestronglyMeasurable, integrable_sq_gridStep _ _ _,
      fun _ hx ↦ gridStep_eq_zero_of_notMem hδ _ (by
        have h3 : (3 * N : ℕ) * (υ / N) - υ = 2 * υ := by push_cast; rw [mul_assoc, hNδ]; ring
        rwa [h3]),
      fun _ hx ↦ by
        rw [← stepTable_eq_gridStep]
        exact stepTable_eq_one_of_mem_Ioo hυ hN (hH_mid i) (by simpa [two_mul] using hx)⟩
  · have hrev (i : Fin K) :
        ∑ j : Fin (3 * N), H i (Fin.rev j) ^ 2 = ∑ j : Fin (3 * N), H i j ^ 2 :=
      Fintype.sum_equiv Fin.revPerm _ (fun j ↦ H i j ^ 2) fun _ ↦ rfl
    simp only [stepTable_eq_gridStep, integral_sq_gridStep hδ]
    simp_rw [hrev, ← mul_assoc]; exact hA_le
  · simp only [stepWindow_eq_gridStep, integral_sq_gridStep hδ]
    simp_rw [← mul_assoc]; exact hB_le
  · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nonneg i) ?_
    dsimp only; rw [Real.realConv_def, stepWindow_eq_gridStep]
    exact integral_nonneg fun y ↦ mul_nonneg (gridStep_nonneg (hG_nonneg i) y)
      (tilde_nonneg (gridStep_nonneg (hG_nonneg i)) (x - y))

/-- Any discrete ensemble `(p, G, H)` satisfying the discrete flatness, unit normalization, window
nonnegativity, $L^2$, and gridpoint convolution constraints yields `IsWTTriple υ α β`. -/
theorem isWTTriple_of_discrete_matrices {υ α β : ℝ} {K N : ℕ}
    (hK : 0 < K) (hN : 0 < N) (hυ : 0 < υ) (hα : 0 < α) (hβ : 0 < β)
    {p : Fin K → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin K → Fin N → ℝ} {H : Fin K → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin K) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (υ / N) = 1) (hG_nonneg : ∀ i j, 0 ≤ G i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (υ / N) ≤ 2 * υ + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (υ / N) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin K, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (υ / N)) :
    IsWTTriple υ α β :=
  ⟨2 * υ, K, p, fun i ↦ stepWindow υ (G i), fun i ↦ stepTable υ (H i),
    isWTTripleWitness_of_discrete_matrices hK hN hυ hα hβ hp_nonneg hp_sum hH_mid hG_norm
      hG_nonneg hA_le hB_le hconv_grid⟩

/-- Any nonnegative discrete step-function ensemble `(p, G, H)` satisfying the discrete WT-triple
matrix constraints together with `0 ≤ H i j` yields a strong WT-triple witness for `(υ, α, β)` at
table scale `σ = 2υ`. -/
theorem isStrongWTTripleWitness_of_discrete_matrices {υ α β : ℝ} {K N : ℕ}
    (hK : 0 < K) (hN : 0 < N) (hυ : 0 < υ) (hα : 0 < α) (hβ : 0 < β)
    {p : Fin K → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin K → Fin N → ℝ} {H : Fin K → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin K) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (υ / N) = 1)
    (hG_nonneg : ∀ i j, 0 ≤ G i j) (hH_nonneg : ∀ i j, 0 ≤ H i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (υ / N) ≤ 2 * υ + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (υ / N) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin K, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (υ / N)) :
    IsStrongWTTripleWitness υ α β (2 * υ) p
      (fun i ↦ stepWindow υ (G i)) (fun i ↦ stepTable υ (H i)) :=
  ⟨isWTTripleWitness_of_discrete_matrices hK hN hυ hα hβ hp_nonneg hp_sum hH_mid hG_norm
      hG_nonneg hA_le hB_le hconv_grid,
    fun i ↦ by dsimp only; rw [stepWindow_eq_gridStep]; exact gridStep_nonneg (hG_nonneg i),
    fun i ↦ by
      dsimp only; rw [stepTable_eq_gridStep]
      exact gridStep_nonneg fun j ↦ hH_nonneg i (Fin.rev j)⟩

/-- Any nonnegative discrete step-function ensemble `(p, G, H)` satisfying the discrete WT-triple
matrix constraints together with `0 ≤ H i j` witnesses `IsStrongWTTriple υ α β`. -/
theorem isStrongWTTriple_of_discrete_matrices {υ α β : ℝ} {K N : ℕ}
    (hK : 0 < K) (hN : 0 < N) (hυ : 0 < υ) (hα : 0 < α) (hβ : 0 < β)
    {p : Fin K → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin K → Fin N → ℝ} {H : Fin K → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin K) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (υ / N) = 1)
    (hG_nonneg : ∀ i j, 0 ≤ G i j) (hH_nonneg : ∀ i j, 0 ≤ H i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (υ / N) ≤ 2 * υ + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (υ / N) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin K, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (υ / N)) :
    IsStrongWTTriple υ α β :=
  ⟨2 * υ, K, p, fun i ↦ stepWindow υ (G i), fun i ↦ stepTable υ (H i),
    isStrongWTTripleWitness_of_discrete_matrices hK hN hυ hα hβ hp_nonneg hp_sum hH_mid hG_norm
      hG_nonneg hH_nonneg hA_le hB_le hconv_grid⟩

end DiscreteMatrices

section ExplicitImprovement

/-- Explicit `N = 4` deterministic step-function strong WT-triple witness for `(2, 16 / 9, 5 / 9)`
at table scale `σ = 4`. -/
theorem isStrongWTTripleWitness_two_sixteen_ninths_five_ninths :
    IsStrongWTTripleWitness 2 (16 / 9) (5 / 9) (2 * 2) (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ stepWindow 2 ![1 / 3, 2 / 3, 2 / 3, 1 / 3])
      (fun _ ↦ stepTable 2 (N := 4)
        ![5 / 9, 10 / 9, 10 / 9, 1, 1, 1, 1, 1, 1, 10 / 9, 10 / 9, 5 / 9]) := by
  let gVecFour : Fin 4 → ℝ := ![1 / 3, 2 / 3, 2 / 3, 1 / 3]
  let hVecTwelve : Fin 12 → ℝ :=
    ![5 / 9, 10 / 9, 10 / 9, 1, 1, 1, 1, 1, 1, 10 / 9, 10 / 9, 5 / 9]
  refine isStrongWTTripleWitness_of_discrete_matrices (υ := 2) (α := 16 / 9) (β := 5 / 9)
    (K := 1) (N := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ zero_le_one) (by simp)
    (G := fun _ ↦ gVecFour) (H := fun _ ↦ hVecTwelve)
    (fun _ j hj1 hj2 ↦ ?_) (fun _ ↦ ?_) (fun _ j ↦ ?_) (fun _ j ↦ ?_) ?_ ?_ (fun j ↦ ?_)
  · change j.1 < 8 at hj2
    fin_cases j <;> (dsimp at hj1 hj2; first | omega | norm_num [hVecTwelve])
  · rw [Fin.sum_univ_four]; norm_num [gVecFour]
  · fin_cases j <;> norm_num [gVecFour]
  · fin_cases j <;> norm_num [hVecTwelve]
  · rw [Fin.sum_univ_one]
    change 1 * (∑ j : Fin 12, hVecTwelve j ^ 2) * ((2 : ℝ) / (4 : ℕ)) ≤ 2 * 2 + 16 / 9
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [hVecTwelve]
  · rw [Fin.sum_univ_one, Fin.sum_univ_four]; norm_num [gVecFour]
  · rw [Fin.sum_univ_one, Fin.sum_univ_four]
    change 1 ≤ 1 * (gVecFour 0 * hVecTwelve ⟨j.1 + 0, _⟩ +
        gVecFour 1 * hVecTwelve ⟨j.1 + 1, _⟩ +
        gVecFour 2 * hVecTwelve ⟨j.1 + 2, _⟩ +
        gVecFour 3 * hVecTwelve ⟨j.1 + 3, _⟩) * ((2 : ℝ) / (4 : ℕ))
    fin_cases j <;> norm_num [gVecFour, hVecTwelve]

/-- Unconditional rational step-function strong WT-triple `(2, 16 / 9, 5 / 9)`, achieving
`2 * √((16 / 9) * (5 / 9)) = 8 * √5 / 9 < 2`. -/
theorem isStrongWTTriple_two_sixteen_ninths_five_ninths :
    IsStrongWTTriple 2 (16 / 9) (5 / 9) :=
  ⟨2 * 2, 1, fun _ ↦ 1, _, _, isStrongWTTripleWitness_two_sixteen_ninths_five_ninths⟩

/-- Existence of a strong WT-triple `(υ, α, β)` with `2 * √(α * β) < 2`, strictly beating the
Erdős--Turán constant `2`. -/
theorem exists_isStrongWTTriple_lt_two :
    ∃ υ α β : ℝ, IsStrongWTTriple υ α β ∧ 2 * Real.sqrt (α * β) < 2 := by
  refine ⟨2, 16 / 9, 5 / 9, isStrongWTTriple_two_sixteen_ninths_five_ninths, ?_⟩
  have hprod : 2 * Real.sqrt ((16 / 9 : ℝ) * (5 / 9)) = 8 * Real.sqrt 5 / 9 := by
    rw [show (16 / 9 : ℝ) * (5 / 9) = (4 / 9) ^ 2 * 5 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h5 : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end ExplicitImprovement

end Papers.arxiv_2610_36207
