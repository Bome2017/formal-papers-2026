/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.SurpriseCorollary
public import TauCeti.Probability.Process.Excursion.MarkovChain

/-!
# Failure of the Good–Turing Estimator Under Dependence (Appendix B, Example 1)

This module formalizes Appendix B (`example:1`) of Nakul, Muthukumar, and Pananjady,
*Next-token functional estimation* (`arXiv:2609.19529v1`): the stationary repeated-block process
on any finite state space `α` with uniform base symbols and block lengths `Unif({2, ..., ℓ})`
(`ℓ ≥ 3`), showing that for `n ≥ 2 * ℓ`:

- almost surely `surpriseEstimator n 1 (trajPrefix X n ω) ≤ 2 / n` (hence its expectation is at
  most `2 / n`), because singletons can occur only at the initial or final truncated block;
- `surpriseProb μ X n ≥ 2 / (ℓ + 2) - 2 * n / ((ℓ + 2) * Fintype.card α)`;
- hence `surpriseProb μ X n - E[Ŝ_{GT}] ≥ 2 / (ℓ + 2) - 2 * n / ((ℓ + 2) * |α|) - 2 / n`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2609_19529

section RepeatedBlockChain

/-- Block-length law `Unif({2, ..., ℓ})` on `Fin ℓ`, where `r : Fin ℓ` represents remaining
block length `r.1 + 1 ∈ {1, ..., ℓ}` (`Q₀ 0 = 0` so every complete block has length ≥ 2). -/
def repeatedBlockLengthLaw (ℓ : ℕ) (r : Fin ℓ) : ℝ :=
  if r.1 = 0 then 0 else ((ℓ - 1 : ℕ) : ℝ)⁻¹

lemma repeatedBlockLengthLaw_nonneg (ℓ : ℕ) (r : Fin ℓ) : 0 ≤ repeatedBlockLengthLaw ℓ r := by
  dsimp only [repeatedBlockLengthLaw]
  split_ifs <;> positivity

lemma isProbDist_repeatedBlockLengthLaw {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsProbDist (repeatedBlockLengthLaw ℓ) := by
  rw [isProbDist_iff]
  refine ⟨repeatedBlockLengthLaw_nonneg ℓ, ?_⟩
  let r0 : Fin ℓ := ⟨0, by omega⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
    (repeatedBlockLengthLaw ℓ) (Finset.mem_univ r0)
  have hr0 : repeatedBlockLengthLaw ℓ r0 = 0 := by simp [repeatedBlockLengthLaw, r0]
  have hrest : ∀ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
      repeatedBlockLengthLaw ℓ r = ((ℓ - 1 : ℕ) : ℝ)⁻¹ := by
    intro r hr
    have hne : r.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
    simp [repeatedBlockLengthLaw, hne]
  have hcard : ((Finset.univ : Finset (Fin ℓ)).erase r0).card = ℓ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]
  have hsum_rest :
      ∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0, repeatedBlockLengthLaw ℓ r = 1 := by
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, hcard, nsmul_eq_mul]
    have hpos : ((ℓ - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ - 1 ≠ 0)
    exact mul_inv_cancel₀ hpos
  linarith

/-- Stationary remaining-block-length distribution `ρ r = P(L̃ ≥ r + 1) / E[L̃]` for
`L̃ ~ Unif({2..ℓ})` (`ρ 0 = 2 / (ℓ + 2)`). -/
def repeatedBlockCounterDist (ℓ : ℕ) (r : Fin ℓ) : ℝ :=
  (2 / ((ℓ + 2 : ℕ) : ℝ)) *
    (if r.1 = 0 then 1 else ((ℓ - r.1 : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ))

lemma repeatedBlockCounterDist_nonneg (ℓ : ℕ) (r : Fin ℓ) :
    0 ≤ repeatedBlockCounterDist ℓ r := by
  dsimp only [repeatedBlockCounterDist]
  split_ifs <;> positivity

lemma repeatedBlockCounterDist_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    repeatedBlockCounterDist ℓ ⟨0, hℓ⟩ = 2 / ((ℓ + 2 : ℕ) : ℝ) := by
  simp [repeatedBlockCounterDist]

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

lemma isProbDist_repeatedBlockCounterDist {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsProbDist (repeatedBlockCounterDist ℓ) := by
  rw [isProbDist_iff]
  refine ⟨repeatedBlockCounterDist_nonneg ℓ, ?_⟩
  let r0 : Fin ℓ := ⟨0, by omega⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
    (repeatedBlockCounterDist ℓ) (Finset.mem_univ r0)
  have h0 : repeatedBlockCounterDist ℓ r0 = 2 / ((ℓ + 2 : ℕ) : ℝ) := by
    simp [repeatedBlockCounterDist, r0]
  have htail_two :
      2 * ∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0, (ℓ - r.1) = ℓ * (ℓ - 1) := by
    have hsum_all : ∑ r : Fin ℓ, (ℓ - r.1) =
        ℓ + ∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0, (ℓ - r.1) := by
      have hs := (Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ))
        (fun r : Fin ℓ ↦ ℓ - r.1) (Finset.mem_univ r0)).symm
      simpa [r0] using hs
    have hbij : ∑ r : Fin ℓ, (ℓ - r.1) = ∑ i ∈ Finset.range ℓ, (i + 1) := by
      refine Finset.sum_nbij' (fun r : Fin ℓ ↦ ℓ - 1 - r.1)
        (fun i : ℕ ↦ ⟨ℓ - 1 - i, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro r _; rw [Finset.mem_range]; omega
      · intro i _; exact Finset.mem_univ _
      · intro r _; ext; simp only; have := r.isLt; omega
      · intro i hi; rw [Finset.mem_range] at hi; simp; omega
      · intro r _; have := r.isLt; omega
    have h2all : 2 * ∑ r : Fin ℓ, (ℓ - r.1) = ℓ * (ℓ + 1) := by
      rw [hbij, two_mul_sum_range_succ]
    have hℓ_split : ℓ * (ℓ + 1) = 2 * ℓ + ℓ * (ℓ - 1) := by
      cases ℓ with
      | zero => omega
      | succ k => simp; ring
    omega
  have hrest_sum : ∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0, repeatedBlockCounterDist ℓ r =
      (2 / ((ℓ + 2 : ℕ) : ℝ)) * ((ℓ : ℝ) / 2) := by
    have hcongr : ∀ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
        repeatedBlockCounterDist ℓ r =
          (2 / ((ℓ + 2 : ℕ) : ℝ)) * ((ℓ - r.1 : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ) := by
      intro r hr
      have hne : r.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
      dsimp only [repeatedBlockCounterDist]
      rw [ite_eq_right hne]
      ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, ← Finset.mul_sum]
    have hcast : 2 * ∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0, ((ℓ - r.1 : ℕ) : ℝ) =
        (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by
      exact_mod_cast htail_two
    have hsum_val : ∑ r ∈ (Finset.univ : Finset (Fin ℓ)).erase r0, ((ℓ - r.1 : ℕ) : ℝ) =
        (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) / 2 := by linarith
    rw [hsum_val]
    have hℓ1 : ((ℓ - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ - 1 ≠ 0)
    field_simp [hℓ1]
  have hℓ2 : ((ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← hsplit, h0, hrest_sum]
  push_cast
  field_simp [hℓ2]
  ring

/-- Stationary joint distribution `μ_ex(y, r) = |α|⁻¹ * ρ(r)` on `α × Fin ℓ`. -/
def repeatedBlockDist (α : Type*) [Fintype α] (ℓ : ℕ) (p : α × Fin ℓ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ p.2

lemma isProbDist_repeatedBlockDist {α : Type*} [Fintype α] [Nonempty α] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsProbDist (repeatedBlockDist α ℓ) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (by positivity) (repeatedBlockCounterDist_nonneg ℓ p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ y : α, ∑ r : Fin ℓ, repeatedBlockDist α ℓ (y, r) = (Fintype.card α : ℝ)⁻¹ :=
    fun y ↦ by
      simp_rw [repeatedBlockDist, ← Finset.mul_sum,
        (isProbDist_repeatedBlockCounterDist hℓ).sum_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun y _ ↦ hrow y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hcard

/-- Transition matrix on `α × Fin ℓ`: while `r > 0`, retain symbol `y` and decrement `r`; when
`r = 0`, draw a fresh uniform `y' ∈ α` and fresh block length `r' ~ repeatedBlockLengthLaw ℓ`. -/
def repeatedBlockMatrix (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    Matrix (α × Fin ℓ) (α × Fin ℓ) ℝ :=
  fun p q ↦
    if p.2.1 = 0 then (Fintype.card α : ℝ)⁻¹ * repeatedBlockLengthLaw ℓ q.2
    else if q.1 = p.1 ∧ q.2.1 + 1 = p.2.1 then 1 else 0

lemma isStochasticMatrix_repeatedBlockMatrix {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsStochasticMatrix (repeatedBlockMatrix α ℓ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [repeatedBlockMatrix]
    split_ifs
    · exact mul_nonneg (by positivity) (repeatedBlockLengthLaw_nonneg ℓ q.2)
    · positivity
    · positivity
  · rw [Fintype.sum_prod_type]
    by_cases hp0 : p.2.1 = 0
    · have hrow : ∀ y : α, ∑ r : Fin ℓ, repeatedBlockMatrix α ℓ p (y, r) =
          (Fintype.card α : ℝ)⁻¹ := fun y ↦ by
        simp_rw [repeatedBlockMatrix, ite_eq_left hp0, ← Finset.mul_sum,
          (isProbDist_repeatedBlockLengthLaw hℓ).sum_eq_one, mul_one]
      rw [Finset.sum_congr rfl fun y _ ↦ hrow y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_inv_cancel₀ hcard
    · let r' : Fin ℓ := ⟨p.2.1 - 1, by omega⟩
      have heq_sum : ∀ y : α, ∑ s : Fin ℓ, repeatedBlockMatrix α ℓ p (y, s) =
          if y = p.1 then 1 else 0 := fun y ↦ by
        by_cases hy : y = p.1
        · rw [ite_eq_left hy, Finset.sum_eq_single r']
          · dsimp only [repeatedBlockMatrix]
            rw [ite_eq_right hp0, ite_eq_left ⟨hy, by dsimp [r']; omega⟩]
          · intro s _ hs
            dsimp only [repeatedBlockMatrix]
            rw [ite_eq_right hp0, ite_eq_right]
            rintro ⟨_, hsr⟩
            exact hs (Fin.ext (by dsimp [r']; omega))
          · intro h; exact absurd (Finset.mem_univ r') h
        · rw [ite_eq_right hy]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          dsimp only [repeatedBlockMatrix]
          rw [ite_eq_right hp0]
          exact ite_eq_right fun h ↦ hy h.1
      simp_rw [heq_sum]
      simp

lemma isStationaryMeasure_repeatedBlock {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsStationaryMeasure (repeatedBlockMatrix α ℓ) (repeatedBlockDist α ℓ) := by
  rw [isStationaryMeasure_iff]
  ext ⟨y', r'⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, repeatedBlockDist]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let r0 : Fin ℓ := ⟨0, by omega⟩
  have hsplit_inner : ∀ p : α,
      ∑ s : Fin ℓ, (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ s *
          repeatedBlockMatrix α ℓ (p, s) (y', r') =
        (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ r0 *
            ((Fintype.card α : ℝ)⁻¹ * repeatedBlockLengthLaw ℓ r') +
          ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
            (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ s *
              (if y' = p ∧ r'.1 + 1 = s.1 then (1 : ℝ) else 0) := fun p ↦ by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ)) _ (Finset.mem_univ r0)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun s hs ↦ ?_)
    · have hr0 : (p, r0).2.1 = 0 := rfl
      dsimp only [repeatedBlockMatrix]
      rw [ite_eq_left hr0]
    · have hne : s.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hs (Fin.ext h)
      dsimp only [repeatedBlockMatrix]
      rw [ite_eq_right hne]
  simp_rw [hsplit_inner, Finset.sum_add_distrib]
  have hfirst : ∑ _p : α, (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ r0 *
        ((Fintype.card α : ℝ)⁻¹ * repeatedBlockLengthLaw ℓ r') =
      (Fintype.card α : ℝ)⁻¹ *
        ((2 / ((ℓ + 2 : ℕ) : ℝ)) * repeatedBlockLengthLaw ℓ r') := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, repeatedBlockCounterDist_zero (by omega)]
    field_simp [hcard]
  have hsecond :
      ∑ p : α, ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
          (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ s *
            (if y' = p ∧ r'.1 + 1 = s.1 then (1 : ℝ) else 0) =
        (Fintype.card α : ℝ)⁻¹ *
          ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
            repeatedBlockCounterDist ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0) := by
    have hp_term : ∀ p : α,
        ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
            (Fintype.card α : ℝ)⁻¹ * repeatedBlockCounterDist ℓ s *
              (if y' = p ∧ r'.1 + 1 = s.1 then (1 : ℝ) else 0) =
          if p = y' then
            (Fintype.card α : ℝ)⁻¹ * ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
              repeatedBlockCounterDist ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0)
          else 0 := fun p ↦ by
      by_cases hp : p = y'
      · subst hp
        rw [ite_eq_left rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [true_and, mul_assoc]
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ¬ (y' = p ∧ r'.1 + 1 = s.1) := fun h ↦ hp h.1.symm
        simp [hne]
    simp_rw [hp_term]
    simp
  rw [hfirst, hsecond, ← mul_add]
  congr 1
  have hℓ1 : ((ℓ - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ - 1 ≠ 0)
  have hℓ2 : ((ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases hlt : r'.1 + 1 < ℓ
  · let s₁ : Fin ℓ := ⟨r'.1 + 1, hlt⟩
    have hs₁_er : s₁ ∈ (Finset.univ : Finset (Fin ℓ)).erase r0 :=
      Finset.mem_erase.mpr ⟨fun h ↦ by simp [s₁, r0, Fin.ext_iff] at h, Finset.mem_univ _⟩
    have hsum_s : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
        repeatedBlockCounterDist ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0) =
        repeatedBlockCounterDist ℓ s₁ := by
      rw [Finset.sum_eq_single s₁]
      · simp [s₁]
      · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext (by simp [s₁, h]))), mul_zero]
      · intro h; exact absurd hs₁_er h
    rw [hsum_s]
    by_cases hr0 : r'.1 = 0
    · have hlen0 : repeatedBlockLengthLaw ℓ r' = 0 := by
        dsimp only [repeatedBlockLengthLaw]; rw [ite_eq_left hr0]
      have hs1_1 : s₁.1 = 1 := by simp [s₁, hr0]
      have hne0 : s₁.1 ≠ 0 := by omega
      dsimp only [repeatedBlockCounterDist]
      rw [hlen0, mul_zero, zero_add, ite_eq_right hne0, ite_eq_left hr0, hs1_1]
      simp [hℓ1]
    · have hlen : repeatedBlockLengthLaw ℓ r' = ((ℓ - 1 : ℕ) : ℝ)⁻¹ := by
        dsimp only [repeatedBlockLengthLaw]; rw [ite_eq_right hr0]
      have hne0 : s₁.1 ≠ 0 := by simp [s₁]
      have hnum : ((ℓ - s₁.1 : ℕ) : ℝ) + 1 = ((ℓ - r'.1 : ℕ) : ℝ) := by
        have h1 : (ℓ - s₁.1) + 1 = ℓ - r'.1 := by dsimp [s₁]; omega
        exact_mod_cast h1
      dsimp only [repeatedBlockCounterDist]
      rw [hlen, ite_eq_right hne0, ite_eq_right hr0, ← hnum]
      field_simp [hℓ1, hℓ2]
      ring
  · have hr_eq : r'.1 = ℓ - 1 := by omega
    have hr0 : r'.1 ≠ 0 := by omega
    have hsum0 : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
        repeatedBlockCounterDist ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : r'.1 + 1 ≠ s.1 := by omega
      simp [hne]
    have hnum : ((ℓ - r'.1 : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : ℓ - r'.1 = 1)
    rw [hsum0, add_zero]
    dsimp only [repeatedBlockLengthLaw, repeatedBlockCounterDist]
    rw [ite_eq_right hr0, ite_eq_right hr0, hnum]
    field_simp [hℓ1, hℓ2]

/-- Row-stochastic nonnegative matrix for the repeated-block Markov chain on `α × Fin ℓ`. -/
def repeatedBlockRowStoch (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : Matrix.rowStochastic ℝ≥0 (α × Fin ℓ) :=
  let M : Matrix (α × Fin ℓ) (α × Fin ℓ) ℝ≥0 := fun p q ↦
    ⟨repeatedBlockMatrix α ℓ p q, (isStochasticMatrix_repeatedBlockMatrix hℓ).nonneg p q⟩
  ⟨M, Matrix.mem_rowStochastic.mpr ⟨fun _ _ ↦ zero_le, funext fun p ↦ by
    apply NNReal.coe_injective
    rw [Matrix.mulVec, dotProduct, NNReal.coe_sum]
    calc ∑ i : α × Fin ℓ, ((M p i * (1 : (α × Fin ℓ) → ℝ≥0) i : ℝ≥0) : ℝ)
        = ∑ i : α × Fin ℓ, repeatedBlockMatrix α ℓ p i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.one_apply, mul_one]; rfl
      _ = 1 := (isStochasticMatrix_repeatedBlockMatrix hℓ).row_sum p
      _ = ((1 : (α × Fin ℓ) → ℝ≥0) p : ℝ) := by simp⟩⟩

/-- Markov kernel of the repeated-block chain on `α × Fin ℓ`. -/
def repeatedBlockKernel (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    Kernel (α × Fin ℓ) (α × Fin ℓ) :=
  Matrix.rowStochastic.toKernel (repeatedBlockRowStoch α ℓ hℓ)

instance instIsMarkovKernel_repeatedBlockKernel (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    IsMarkovKernel (repeatedBlockKernel α ℓ hℓ) := by
  dsimp only [repeatedBlockKernel]; infer_instance

/-- Stationary probability law on `ℕ → α × Fin ℓ` for the repeated-block Markov chain. -/
def repeatedBlockLaw (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    Measure (ℕ → α × Fin ℓ) :=
  TauCeti.Probability.markovChainLaw
    (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure
    (repeatedBlockKernel α ℓ hℓ)

instance instIsProbabilityMeasure_repeatedBlockLaw (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    IsProbabilityMeasure (repeatedBlockLaw α ℓ hℓ) := by
  dsimp only [repeatedBlockLaw]; infer_instance

/-- Stationary repeated-block symbol process `X t ω = (ω t).1` on `α`. -/
def repeatedBlockProcess (α : Type*) (ℓ : ℕ) (t : ℕ) (ω : ℕ → α × Fin ℓ) : α :=
  (ω t).1

lemma measurable_repeatedBlockProcess {α : Type*} [MeasurableSpace α] (ℓ t : ℕ) :
    Measurable (repeatedBlockProcess α ℓ t) :=
  measurable_fst.comp (measurable_pi_apply t)

private lemma repeatedBlockKernel_invariant (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (repeatedBlockKernel α ℓ hℓ).Invariant
      (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure := by
  rw [repeatedBlockKernel, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  funext q
  apply NNReal.coe_injective
  have hq_nn : ∀ p,
      ((ENNReal.ofReal (repeatedBlockDist α ℓ p)).toNNReal : ℝ) = repeatedBlockDist α ℓ p :=
    fun p ↦ ENNReal.toReal_ofReal
      (mul_nonneg (by positivity) (repeatedBlockCounterDist_nonneg ℓ p.2))
  have hstat := congrFun
    ((isStationaryMeasure_iff _ _).mp (isStationaryMeasure_repeatedBlock (α := α) hℓ)) q
  rw [Matrix.vecMul, dotProduct, NNReal.coe_sum]
  calc ∑ i : α × Fin ℓ,
        ((((isProbDist_repeatedBlockDist hℓ).toPMF i).toNNReal *
          (repeatedBlockRowStoch α ℓ hℓ).1 i q : ℝ≥0) : ℝ)
      = ∑ i : α × Fin ℓ, repeatedBlockDist α ℓ i * repeatedBlockMatrix α ℓ i q := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [NNReal.coe_mul, IsProbDist.toPMF_apply, hq_nn i]
        rfl
    _ = repeatedBlockDist α ℓ q := hstat
    _ = (((isProbDist_repeatedBlockDist hℓ).toPMF q).toNNReal : ℝ) := by
        rw [IsProbDist.toPMF_apply, hq_nn q]

lemma isStationaryProcess_repeatedBlockProcess (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    IsStationaryProcess (repeatedBlockProcess α ℓ) (repeatedBlockLaw α ℓ hℓ) :=
  ((isStationaryProcess_markovChainLaw_iff _ _).mpr
    (repeatedBlockKernel_invariant α ℓ hℓ)).comp_measurable measurable_fst

private lemma kernel_apply_repeatedBlock (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (p q : α × Fin ℓ) :
    repeatedBlockKernel α ℓ hℓ p {q} = ENNReal.ofReal (repeatedBlockMatrix α ℓ p q) := by
  rw [repeatedBlockKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_repeatedBlockMatrix hℓ).nonneg p q)]
  rfl

private lemma valid_repeatedBlock_ae (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(repeatedBlockLaw α ℓ hℓ),
      ∀ t : Fin (n - 1),
        if (ω t.1).2.1 = 0 then (ω (t.1 + 1)).2.1 ≠ 0
        else (ω (t.1 + 1)).1 = (ω t.1).1 ∧ (ω (t.1 + 1)).2.1 + 1 = (ω t.1).2.1 := by
  let μ := repeatedBlockLaw α ℓ hℓ
  let proj : (ℕ → α × Fin ℓ) → Fin n → α × Fin ℓ := fun ω i ↦ ω i.1
  have hmeas_proj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let bad : Set (Fin n → α × Fin ℓ) := {w | ¬ ∀ t : Fin (n - 1),
    if (w ⟨t.1, by omega⟩).2.1 = 0 then (w ⟨t.1 + 1, by omega⟩).2.1 ≠ 0
    else (w ⟨t.1 + 1, by omega⟩).1 = (w ⟨t.1, by omega⟩).1 ∧
      (w ⟨t.1 + 1, by omega⟩).2.1 + 1 = (w ⟨t.1, by omega⟩).2.1}
  have hbad_zero : ∀ w ∈ bad, (μ.map proj) {w} = 0 := by
    intro w hw
    have hw_not : ∃ t : Fin (n - 1),
        ¬ (if (w ⟨t.1, by omega⟩).2.1 = 0 then (w ⟨t.1 + 1, by omega⟩).2.1 ≠ 0
          else (w ⟨t.1 + 1, by omega⟩).1 = (w ⟨t.1, by omega⟩).1 ∧
            (w ⟨t.1 + 1, by omega⟩).2.1 + 1 = (w ⟨t.1, by omega⟩).2.1) := by
      simpa [bad] using hw
    obtain ⟨t, ht⟩ := hw_not
    let m := n - 1
    let e : Fin (m + 1) ≃ Fin n :=
      { toFun := fun i ↦ ⟨i.1, by omega⟩
        invFun := fun i ↦ ⟨i.1, by omega⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Fin.ext rfl }
    let g : (Fin n → α × Fin ℓ) → Fin (m + 1) → α × Fin ℓ := fun f ↦ f ∘ e
    have hmeas_g : Measurable g := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
    have hmap : (μ.map proj) {w} =
        TauCeti.Probability.prefixLaw μ (fun k ω ↦ ω k) (m + 1) {w ∘ e} := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
      have hcomp : (fun (ω : ℕ → α × Fin ℓ) (i : Fin (m + 1)) ↦ ω i.1) = g ∘ proj := rfl
      rw [hcomp, ← Measure.map_map hmeas_g hmeas_proj,
        Measure.map_apply hmeas_g (measurableSet_singleton _)]
      congr 1; ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by simpa [e] using congrFun h (e.symm i)⟩
    rw [hmap]
    dsimp only [μ, repeatedBlockLaw]
    rw [MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton]
    have hfac0 : repeatedBlockKernel α ℓ hℓ ((w ∘ e) t.castSucc) {(w ∘ e) t.succ} = 0 := by
      rw [kernel_apply_repeatedBlock]
      have hmat0 : repeatedBlockMatrix α ℓ ((w ∘ e) t.castSucc) ((w ∘ e) t.succ) = 0 := by
        have ht0 : (w ∘ e) t.castSucc = w ⟨t.1, by omega⟩ := rfl
        have ht1 : (w ∘ e) t.succ = w ⟨t.1 + 1, by omega⟩ := rfl
        rw [ht0, ht1]
        dsimp only [repeatedBlockMatrix]
        by_cases h0 : (w ⟨t.1, by omega⟩).2.1 = 0
        · rw [ite_eq_left h0]
          have h1 : (w ⟨t.1 + 1, by omega⟩).2.1 = 0 := by simpa [h0] using ht
          simp [repeatedBlockLengthLaw, h1]
        · rw [ite_eq_right h0]
          have h1 : ¬ ((w ⟨t.1 + 1, by omega⟩).1 = (w ⟨t.1, by omega⟩).1 ∧
              (w ⟨t.1 + 1, by omega⟩).2.1 + 1 = (w ⟨t.1, by omega⟩).2.1) := by
            simpa [h0] using ht
          exact ite_eq_right h1
      rw [hmat0, ENNReal.ofReal_zero]
    have hprod0 : ∏ i : Fin m,
        repeatedBlockKernel α ℓ hℓ ((w ∘ e) i.castSucc) {(w ∘ e) i.succ} = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) hfac0
    rw [hprod0, mul_zero]
  have hmeas_bad : MeasurableSet bad := (Set.toFinite bad).measurableSet
  have hmap_bad : (μ.map proj) bad = 0 := by
    have h1 : ∑ w ∈ bad.toFinset, (μ.map proj) {w} = (μ.map proj) bad := by
      rw [sum_measure_singleton, Set.coe_toFinset]
    rw [← h1]
    exact Finset.sum_eq_zero fun w hw ↦ hbad_zero w ((Set.mem_toFinset).mp hw)
  rw [Measure.map_apply hmeas_proj hmeas_bad] at hmap_bad
  rw [ae_iff]
  convert hmap_bad using 2
  ext ω
  simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, proj]

lemma goodTuring_ae_le_two_div (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(repeatedBlockLaw α ℓ hℓ),
      surpriseEstimator n 1 (trajPrefix (repeatedBlockProcess α ℓ) n ω) ≤ 2 / (n : ℝ) := by
  filter_upwards [valid_repeatedBlock_ae α ℓ hℓ n hn] with ω hvalid
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω) ≠ 0
  have hA_sub : A ⊆ ({⟨0, hn⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    by_contra hnot
    push Not at hnot
    have hi0 : 0 < i.1 := Nat.pos_of_ne_zero hnot.1
    have hin : i.1 + 1 < n := by have := i.isLt; omega
    have hloc0 : surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω) = 0 := by
      rw [surpriseLocalEstimator_def, ite_eq_right]
      intro hall
      have hp := hvalid ⟨i.1 - 1, by omega⟩
      by_cases hprev : (ω (i.1 - 1)).2.1 = 0
      · have hci : (ω (i.1 - 1 + 1)).2.1 ≠ 0 := by simpa [hprev] using hp
        have hci' : (ω i.1).2.1 ≠ 0 := by rwa [show i.1 - 1 + 1 = i.1 by omega] at hci
        have hnext := hvalid ⟨i.1, by omega⟩
        rw [ite_eq_right hci'] at hnext
        let k : Fin n := ⟨i.1 + 1, hin⟩
        have hk_mem : k ∈ retainedSet n 1 i := by rw [mem_retainedSet]; right; dsimp [k]; omega
        exact hall k hk_mem (by simp [trajPrefix_apply, repeatedBlockProcess, k, hnext.1])
      · rw [ite_eq_right hprev] at hp
        have hpeq : (ω i.1).1 = (ω (i.1 - 1)).1 := by
          simpa [show i.1 - 1 + 1 = i.1 by omega] using hp.1
        let k : Fin n := ⟨i.1 - 1, by omega⟩
        have hk_mem : k ∈ retainedSet n 1 i := by rw [mem_retainedSet]; left; dsimp [k]; omega
        exact hall k hk_mem (by simp [trajPrefix_apply, repeatedBlockProcess, k, hpeq])
    exact (Finset.mem_filter.mp hi).2 hloc0
  have hA_card : A.card ≤ 2 :=
    (Finset.card_le_card hA_sub).trans (Finset.card_le_two)
  rw [surpriseEstimator_def]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω)
      = (n : ℝ)⁻¹ * ∑ i ∈ A,
          surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω) := by
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n ↦
            surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω) ≠ 0)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            ¬ (surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω) ≠ 0)),
            surpriseLocalEstimator n 1 i (trajPrefix (repeatedBlockProcess α ℓ) n ω) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          exact not_not.mp (Finset.mem_filter.mp hi).2
        rw [hz, add_zero]
    _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ A, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [surpriseLocalEstimator_def]; split_ifs <;> norm_num
    _ = (n : ℝ)⁻¹ * (A.card : ℝ) := by simp
    _ ≤ (n : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by exact_mod_cast hA_card) (by positivity)
    _ = 2 / (n : ℝ) := by ring

lemma surpriseProb_repeatedBlock_ge (α : Type*) [Fintype α] [Nonempty α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (n : ℕ) (hn : 1 ≤ n) :
    2 / ((ℓ + 2 : ℕ) : ℝ) - 2 * (n : ℝ) / (((ℓ + 2 : ℕ) : ℝ) * Fintype.card α) ≤
      surpriseProb (repeatedBlockLaw α ℓ hℓ) (repeatedBlockProcess α ℓ) n := by
  let μ := repeatedBlockLaw α ℓ hℓ
  have hsur_nn : 0 ≤ surpriseProb μ (repeatedBlockProcess α ℓ) n := by
    rw [surpriseProb_def]; exact measureReal_nonneg
  by_cases hcard_le : Fintype.card α ≤ n
  · have hle0 : 2 / ((ℓ + 2 : ℕ) : ℝ) -
        2 * (n : ℝ) / (((ℓ + 2 : ℕ) : ℝ) * Fintype.card α) ≤ 0 := by
      have hℓ2 : (0 : ℝ) < (ℓ + 2 : ℕ) := by positivity
      have ha : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
      have hcn : (Fintype.card α : ℝ) ≤ n := Nat.cast_le.mpr hcard_le
      rw [sub_nonpos, div_le_div_iff₀ hℓ2 (mul_pos hℓ2 ha)]
      nlinarith
    exact hle0.trans hsur_nn
  · have hn_lt_card : n < Fintype.card α := lt_of_not_ge hcard_le
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let E : Set (Fin (m + 1 + 1) → α × Fin ℓ) := {w |
      (w ⟨m, by omega⟩).2.1 = 0 ∧
      ∀ i : Fin (m + 1), (w (Fin.last (m + 1))).1 ≠ (w i.castSucc).1}
    let proj : (ℕ → α × Fin ℓ) → Fin (m + 1 + 1) → α × Fin ℓ := fun ω i ↦ ω i.1
    have hmeas_proj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hsub : proj ⁻¹' E ⊆ {ω | ∀ i : Fin (m + 1),
        repeatedBlockProcess α ℓ i.1 ω ≠ repeatedBlockProcess α ℓ (m + 1) ω} := by
      rintro ω ⟨_, hne⟩ i
      exact (hne i).symm
    have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
    have hprob_ge : (TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1 + 1)).real E ≤
        surpriseProb μ (repeatedBlockProcess α ℓ) (m + 1) := by
      rw [surpriseProb_def, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        measureReal_def, measureReal_def, Measure.map_apply hmeas_proj hE_meas]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    let ν := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1 + 1)
    let ν₀ := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1)
    have hnu_split : ∀ (u : Fin (m + 1) → α × Fin ℓ) (q : α × Fin ℓ),
        ν {Fin.snoc u q} = ν₀ {u} * repeatedBlockKernel α ℓ hℓ (u ⟨m, by omega⟩) {q} := by
      intro u q
      dsimp only [ν, ν₀, μ, repeatedBlockLaw]
      rw [MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton
          (κ := repeatedBlockKernel α ℓ hℓ) (w := Fin.snoc u q),
        MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton
          (κ := repeatedBlockKernel α ℓ hℓ) (w := u)]
      have h0 : (Fin.snoc u q : Fin (m + 1 + 1) → α × Fin ℓ) 0 = u 0 := by
        simp [Fin.snoc]
      rw [h0, Fin.prod_univ_castSucc, mul_assoc]
      refine congrArg _ (congrArg₂ (· * ·) ?_ ?_)
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsuc : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
        rw [Fin.snoc_castSucc, hsuc, Fin.snoc_castSucc]
      · have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
        rw [Fin.snoc_castSucc, hlast, Fin.snoc_last]
        rfl
    let goodU : Finset (Fin (m + 1) → α × Fin ℓ) :=
      Finset.univ.filter fun u ↦ (u ⟨m, by omega⟩).2.1 = 0
    let freshY (u : Fin (m + 1) → α × Fin ℓ) : Finset α :=
      Finset.univ \ (Finset.univ.image fun i : Fin (m + 1) ↦ (u i).1)
    have hfresh_card : ∀ u, Fintype.card α - (m + 1) ≤ (freshY u).card := fun u ↦ by
      have himg : (Finset.univ.image fun i : Fin (m + 1) ↦ (u i).1).card ≤ m + 1 :=
        (Finset.card_image_le).trans (by simp)
      have hsub_u : (Finset.univ.image fun i : Fin (m + 1) ↦ (u i).1) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    have hsum_E : ν E = ∑ u ∈ goodU, ∑ y ∈ freshY u, ∑ r : Fin ℓ, ν {Fin.snoc u (y, r)} := by
      have h1 : ∑ w ∈ E.toFinset, ν {w} = ν E := by
        rw [sum_measure_singleton, Set.coe_toFinset]
      rw [← h1]
      let f : (Σ u : Fin (m + 1) → α × Fin ℓ, α × Fin ℓ) →
          (Fin (m + 1 + 1) → α × Fin ℓ) := fun p ↦ Fin.snoc p.1 p.2
      let T : Finset (Σ u : Fin (m + 1) → α × Fin ℓ, α × Fin ℓ) :=
        goodU.sigma fun u ↦ Finset.univ.filter fun q : α × Fin ℓ ↦ q.1 ∈ freshY u
      have hbij : ∑ w ∈ E.toFinset, ν {w} = ∑ p ∈ T, ν {f p} := by
        refine (Finset.sum_bij (fun p _ ↦ f p) ?_ ?_ ?_ ?_).symm
        · rintro ⟨u, y, r⟩ hp
          rw [Set.mem_toFinset]
          simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, goodU,
            freshY, Finset.mem_sdiff, Finset.mem_image, not_exists] at hp
          refine ⟨by simpa [f, Fin.snoc] using hp.1, fun i ↦ ?_⟩
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc]
          exact Ne.symm (hp.2 i)
        · rintro ⟨u₁, q₁⟩ _ ⟨u₂, q₂⟩ _ heq
          have hu : u₁ = u₂ := funext fun i ↦ by
            have := congrFun heq i.castSucc
            simpa [f, Fin.snoc, i.isLt] using this
          subst hu
          have hq : q₁ = q₂ := by
            have := congrFun heq (Fin.last (m + 1))
            simpa [f, Fin.snoc] using this
          subst hq; rfl
        · intro w hw
          rw [Set.mem_toFinset] at hw
          refine ⟨⟨Fin.init w, w (Fin.last (m + 1))⟩, ?_, Fin.snoc_init_self w⟩
          simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, goodU,
            freshY, Finset.mem_sdiff, Finset.mem_image, not_exists]
          refine ⟨by simpa [Fin.init] using hw.1, fun i hi ↦ ?_⟩
          exact hw.2 i (by simpa [Fin.init] using hi.symm)
        · intro _ _; rfl
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ by simpa using hp)
        (fun a _ b _ h ↦ Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
        (fun q hq ↦ ⟨q, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)
    have hinner : ∀ u ∈ goodU, ∀ y ∈ freshY u,
        ∑ r : Fin ℓ, ν {Fin.snoc u (y, r)} = ν₀ {u} * ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ := by
      intro u hu y _
      have hu0 : (u ⟨m, by omega⟩).2.1 = 0 := (Finset.mem_filter.mp hu).2
      simp_rw [hnu_split, kernel_apply_repeatedBlock, repeatedBlockMatrix, ite_eq_left hu0,
        ← Finset.mul_sum]
      congr 1
      have hnonneg : ∀ r : Fin ℓ, 0 ≤ (Fintype.card α : ℝ)⁻¹ * repeatedBlockLengthLaw ℓ r :=
        fun r ↦ mul_nonneg (by positivity) (repeatedBlockLengthLaw_nonneg ℓ r)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hnonneg r), ← Finset.mul_sum,
        (isProbDist_repeatedBlockLengthLaw hℓ).sum_eq_one, mul_one]
    have hmid : ∀ u ∈ goodU,
        ∑ y ∈ freshY u, ∑ r : Fin ℓ, ν {Fin.snoc u (y, r)} ≥
          ν₀ {u} * ((((Fintype.card α - (m + 1) : ℕ) : ℝ≥0∞)) *
            ENNReal.ofReal (Fintype.card α : ℝ)⁻¹) := by
      intro u hu
      rw [Finset.sum_congr rfl (hinner u hu), Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hfresh_card u) zero_le) zero_le
    have htot_E : ∑ u ∈ goodU, ν₀ {u} *
          ((((Fintype.card α - (m + 1) : ℕ) : ℝ≥0∞)) *
            ENNReal.ofReal (Fintype.card α : ℝ)⁻¹) ≤ ν E := by
      rw [hsum_E]
      exact Finset.sum_le_sum fun u hu ↦ hmid u hu
    rw [← Finset.sum_mul] at htot_E
    have hgoodU_mass : ∑ u ∈ goodU, ν₀ {u} = ENNReal.ofReal (2 / ((ℓ + 2 : ℕ) : ℝ)) := by
      have hset : goodU = ({u : Fin (m + 1) → α × Fin ℓ | (u ⟨m, by omega⟩).2.1 = 0}).toFinset :=
        by ext u; simp [goodU]
      have hsum_meas : ∑ u ∈ goodU, ν₀ {u} =
          ν₀ {u : Fin (m + 1) → α × Fin ℓ | (u ⟨m, by omega⟩).2.1 = 0} := by
        rw [hset, sum_measure_singleton, Set.coe_toFinset]
      have hstat_eval : μ.map (fun ω ↦ ω m) =
          (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure := by
        dsimp only [μ, repeatedBlockLaw]
        rw [MeasureTheory.Measure.markovChainLaw_map_eval]
        exact (repeatedBlockKernel_invariant α ℓ hℓ).pow_comp m
      have hproj_n : ν₀ {u : Fin (m + 1) → α × Fin ℓ | (u ⟨m, by omega⟩).2.1 = 0} =
          (μ.map (fun ω ↦ ω m)) {q : α × Fin ℓ | q.2.1 = 0} := by
        dsimp only [ν₀]
        rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
          Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
            (Set.toFinite _).measurableSet,
          Measure.map_apply (measurable_pi_apply m) (Set.toFinite _).measurableSet]
        rfl
      rw [hsum_meas, hproj_n, hstat_eval]
      let S0 : Set (α × Fin ℓ) := {q : α × Fin ℓ | q.2.1 = 0}
      have hS0 : ∑ q ∈ S0.toFinset, (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure {q} =
          (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure S0 := by
        rw [sum_measure_singleton, Set.coe_toFinset]
      change (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure S0 = _
      rw [← hS0]
      have hbij0 : ∑ q ∈ S0.toFinset, (isProbDist_repeatedBlockDist hℓ).toPMF.toMeasure {q} =
          ∑ _y : α, ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ * (2 / ((ℓ + 2 : ℕ) : ℝ))) := by
        refine Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ heq
          simp only [Set.mem_toFinset, S0, Set.mem_ofPred_eq] at h₁ h₂
          exact Prod.ext heq (Fin.ext (h₁.trans h₂.symm))
        · intro y _
          refine ⟨(y, ⟨0, by omega⟩), by simp [S0], rfl⟩
        · rintro ⟨y, r⟩ hr
          simp only [Set.mem_toFinset, S0, Set.mem_ofPred_eq] at hr
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            IsProbDist.toPMF_apply]
          congr 1
          simp [repeatedBlockDist, repeatedBlockCounterDist, hr]
      rw [hbij0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard_ne]
    rw [hgoodU_mass] at htot_E
    have hreal_E : ((ENNReal.ofReal (2 / ((ℓ + 2 : ℕ) : ℝ)) *
        (((Fintype.card α - (m + 1) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Fintype.card α : ℝ)⁻¹)).toReal) ≤ ν.real E := by
      rw [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top ν E) htot_E
    have heq_real :
        (ENNReal.ofReal (2 / ((ℓ + 2 : ℕ) : ℝ)) *
          (((Fintype.card α - (m + 1) : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (Fintype.card α : ℝ)⁻¹)).toReal =
          2 / ((ℓ + 2 : ℕ) : ℝ) -
            2 * ((m + 1 : ℕ) : ℝ) / (((ℓ + 2 : ℕ) : ℝ) * Fintype.card α) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
      have hsub_cast : ((Fintype.card α - (m + 1) : ℕ) : ℝ) =
          (Fintype.card α : ℝ) - (m + 1 : ℕ) := by
        exact_mod_cast Nat.cast_sub hn_lt_card.le
      have hℓ2 : ((ℓ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hsub_cast]
      field_simp [hℓ2, hcard_ne]
    linarith

universe u

/-- Example 1 (`example:1`): Failure of the Good–Turing estimator (`surpriseEstimator n 1`) under
temporal dependence on the stationary repeated-block process with block lengths `Unif({2..ℓ})`. -/
theorem example_good_turing_failure (α : Type u) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hn : 2 * ℓ ≤ n) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ℕ → Ω → α),
      IsStationaryProcess X μ ∧
      (∀ t, Measurable (X t)) ∧
      (∀ᵐ ω ∂μ, surpriseEstimator n 1 (trajPrefix X n ω) ≤ 2 / (n : ℝ)) ∧
      (∫ ω, surpriseEstimator n 1 (trajPrefix X n ω) ∂μ ≤ 2 / (n : ℝ)) ∧
      (2 / ((ℓ + 2 : ℕ) : ℝ) - 2 * (n : ℝ) / (((ℓ + 2 : ℕ) : ℝ) * Fintype.card α) ≤
        surpriseProb μ X n) ∧
      (2 / ((ℓ + 2 : ℕ) : ℝ) - 2 * (n : ℝ) / (((ℓ + 2 : ℕ) : ℝ) * Fintype.card α) - 2 / (n : ℝ) ≤
        surpriseProb μ X n - ∫ ω, surpriseEstimator n 1 (trajPrefix X n ω) ∂μ) := by
  classical
  have hℓ2 : 2 ≤ ℓ := by omega
  have hn1 : 1 ≤ n := by omega
  let μ := repeatedBlockLaw α ℓ hℓ2
  let X := repeatedBlockProcess α ℓ
  have hm_gt : Measurable (fun ω ↦ surpriseEstimator n 1 (trajPrefix X n ω)) :=
    Measurable.of_discrete.comp
      (measurable_trajPrefix fun k _ ↦ measurable_repeatedBlockProcess ℓ k)
  have hint_gt : Integrable (fun ω ↦ surpriseEstimator n 1 (trajPrefix X n ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono' hm_gt.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, surpriseEstimator_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : |∑ i : Fin n, surpriseLocalEstimator n 1 i (trajPrefix X n ω)| ≤ n := by
      calc |∑ i : Fin n, surpriseLocalEstimator n 1 i (trajPrefix X n ω)|
          ≤ ∑ i : Fin n, |surpriseLocalEstimator n 1 i (trajPrefix X n ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [surpriseLocalEstimator_def]; split_ifs <;> norm_num
        _ = n := by simp
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, surpriseLocalEstimator n 1 i (trajPrefix X n ω)|
        ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))
  have hint_le : ∫ ω, surpriseEstimator n 1 (trajPrefix X n ω) ∂μ ≤ 2 / (n : ℝ) :=
    calc ∫ ω, surpriseEstimator n 1 (trajPrefix X n ω) ∂μ
        ≤ ∫ _ : ℕ → α × Fin ℓ, (2 / (n : ℝ)) ∂μ :=
          integral_mono_ae hint_gt (integrable_const _) (goodTuring_ae_le_two_div α ℓ hℓ2 n hn1)
      _ = 2 / (n : ℝ) := by simp
  have hsur_ge := surpriseProb_repeatedBlock_ge α ℓ hℓ2 n hn1
  refine ⟨ℕ → α × Fin ℓ, inferInstance, μ, instIsProbabilityMeasure_repeatedBlockLaw α ℓ hℓ2, X,
    isStationaryProcess_repeatedBlockProcess α ℓ hℓ2,
    fun t ↦ measurable_repeatedBlockProcess ℓ t,
    goodTuring_ae_le_two_div α ℓ hℓ2 n hn1, hint_le, hsur_ge, by linarith⟩

end RepeatedBlockChain

end Papers.arxiv_2609_19529
