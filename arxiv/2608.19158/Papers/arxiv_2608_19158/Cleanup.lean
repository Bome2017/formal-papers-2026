module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.ImprovedBound
public import Papers.arxiv_2608_19158.QuantumAmplify
public import Papers.arxiv_2608_19158.QuantumRestrictions
public import Papers.arxiv_2608_19158.Warmup

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2608_19158.DFKO

/-!
# Incorporating `ε`-Dependence and Removing `N`-Dependence (`get-rid-of-n.tex`)

This module formalizes Section 5 (`get-rid-of-n.tex`) and the overview theorems
`lem:warmup-overview` and `thm:rsquared-overview` (`technical-overview.tex`) of `arXiv:2608.19158`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main results

* `Papers.arxiv_2608_19158.interval_to_mean`: `prop:interval-to-mean`.
* `Papers.arxiv_2608_19158.eps_dependence_heavy_variable` and `eps_dependence_regular`:
  `claim:eps-dependence`.
* `Papers.arxiv_2608_19158.rsquared_with_eps_N`: `cor:rsquared with eps dependence`.
* `Papers.arxiv_2608_19158.remove_dependence_on_N`: `claim:remove dependence on N`.
* `Papers.arxiv_2608_19158.rsquared_with_eps`: `thm:rsquared with eps`.
* `Papers.arxiv_2608_19158.rsquared_overview`: `thm:rsquared-overview`.
* `Papers.arxiv_2608_19158.warmup_overview`: `lem:warmup-overview`.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2608_19158

/-! ### `prop:interval-to-mean` (`get-rid-of-n.tex:37-55`) -/

/-- **Proposition (`prop:interval-to-mean`, `get-rid-of-n.tex:37-47`)**:
if `f : (Fin N → Bool) → ℝ` takes values in `[0, 1]`, `μ = 𝔼[f]`, `ε > 0`, and
`δ = Pr[|f(x) - μ| ≥ ε]`, then there exist thresholds `a, b` with `b - a = ε / 2` such that
`min (Pr[f(x) ≤ a]) (Pr[b ≤ f(x)]) ≥ min (ε / 2) (δ / 2)`. -/
theorem interval_to_mean {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let μ := 𝔼 x : Fin N → Bool, f x
    let δ := unifProbPred (fun x : Fin N → Bool ↦ ε ≤ |f x - μ|)
    ∃ a b : ℝ, b - a = ε / 2 ∧
      min (ε / 2) (δ / 2) ≤
        min (unifProbPred (fun x ↦ f x ≤ a)) (unifProbPred (fun x ↦ b ≤ f x)) := by
  intro μ δ
  by_cases hδ0 : δ = 0
  · refine ⟨0, ε / 2, by ring, ?_⟩
    rw [hδ0, zero_div, min_eq_right (by linarith)]
    exact le_min (unifProbPred_nonneg _) (unifProbPred_nonneg _)
  · have hδ_pos : 0 < δ := lt_of_le_of_ne (unifProbPred_nonneg _) (Ne.symm hδ0)
    have hunion : δ ≤ unifProbPred (fun x ↦ f x ≤ μ - ε) + unifProbPred (fun x ↦ μ + ε ≤ f x) := by
      have hsub : ∀ x : Fin N → Bool,
          ε ≤ |f x - μ| → f x ≤ μ - ε ∨ μ + ε ≤ f x := fun x hx ↦ by
        rcases le_abs.mp hx with h | h
        · right; linarith
        · left; linarith
      calc δ ≤ unifProbPred (fun x ↦ f x ≤ μ - ε ∨ μ + ε ≤ f x) := unifProbPred_mono hsub
        _ ≤ unifProbPred (fun x ↦ f x ≤ μ - ε) + unifProbPred (fun x ↦ μ + ε ≤ f x) :=
            unifProbPred_or_le _ _
    by_cases hleft : δ / 2 ≤ unifProbPred (fun x ↦ f x ≤ μ - ε)
    · refine ⟨μ - ε, μ - ε / 2, by ring, le_min ?_ ?_⟩
      · exact (min_le_right _ _).trans hleft
      · have hex : ∃ x : Fin N → Bool, f x ≤ μ - ε := by
          by_contra hall
          push Not at hall
          have h0 : unifProbPred (fun x ↦ f x ≤ μ - ε) = 0 := by
            classical
            rw [unifProbPred_eq_expect]
            have hz : ∀ x : Fin N → Bool, (if f x ≤ μ - ε then (1 : ℝ) else 0) = 0 := fun x ↦ by
              simp [not_le.mpr (hall x)]
            simp_rw [hz]; simp
          linarith
        obtain ⟨x₀, hx₀⟩ := hex
        have hμε0 : 0 ≤ μ - ε / 2 := by linarith [hf0 x₀]
        set δL := unifProbPred (fun x ↦ μ - ε / 2 ≤ f x)
        have hmean : μ ≤ (1 - δL) * (μ - ε / 2) + δL := by
          classical
          have hpt : ∀ x : Fin N → Bool,
              f x ≤ (μ - ε / 2) + (1 - (μ - ε / 2)) * (if μ - ε / 2 ≤ f x then (1 : ℝ) else 0) := by
            intro x
            by_cases hx : μ - ε / 2 ≤ f x
            · simp only [hx, ↓reduceIte]; linarith [hf1 x]
            · simp only [hx, ↓reduceIte, mul_zero, add_zero]; linarith
          calc μ ≤ 𝔼 x : Fin N → Bool,
                ((μ - ε / 2) + (1 - (μ - ε / 2)) * (if μ - ε / 2 ≤ f x then (1 : ℝ) else 0)) :=
                Finset.expect_le_expect fun x _ ↦ hpt x
            _ = (μ - ε / 2) + (1 - (μ - ε / 2)) * δL := by
                rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
                  ← Finset.mul_expect, ← unifProbPred_eq_expect]
            _ = (1 - δL) * (μ - ε / 2) + δL := by ring
        have hδL_ge : ε / 2 ≤ δL := by
          have hδL0 : 0 ≤ δL := unifProbPred_nonneg _
          nlinarith
        exact (min_le_left _ _).trans hδL_ge
    · have hright : δ / 2 ≤ unifProbPred (fun x ↦ μ + ε ≤ f x) := by linarith
      refine ⟨μ + ε / 2, μ + ε, by ring, le_min ?_ ?_⟩
      · have hex : ∃ x : Fin N → Bool, μ + ε ≤ f x := by
          by_contra hall
          push Not at hall
          have h0 : unifProbPred (fun x ↦ μ + ε ≤ f x) = 0 := by
            classical
            rw [unifProbPred_eq_expect]
            have hz : ∀ x : Fin N → Bool, (if μ + ε ≤ f x then (1 : ℝ) else 0) = 0 := fun x ↦ by
              simp [not_le.mpr (hall x)]
            simp_rw [hz]; simp
          linarith
        obtain ⟨x₀, hx₀⟩ := hex
        have hμε1 : μ + ε / 2 ≤ 1 := by linarith [hf1 x₀]
        set δS := unifProbPred (fun x ↦ f x ≤ μ + ε / 2)
        have hmean : (1 - δS) * (μ + ε / 2) ≤ μ := by
          classical
          have hpt : ∀ x : Fin N → Bool,
              (μ + ε / 2) - (μ + ε / 2) * (if f x ≤ μ + ε / 2 then (1 : ℝ) else 0) ≤ f x := by
            intro x
            by_cases hx : f x ≤ μ + ε / 2
            · simp only [hx, ↓reduceIte, mul_one, sub_self]; exact hf0 x
            · simp only [hx, ↓reduceIte, mul_zero, sub_zero]; linarith
          calc (1 - δS) * (μ + ε / 2)
              = (μ + ε / 2) - (μ + ε / 2) * δS := by ring
            _ = 𝔼 x : Fin N → Bool,
                  ((μ + ε / 2) - (μ + ε / 2) * (if f x ≤ μ + ε / 2 then (1 : ℝ) else 0)) := by
                rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
                  ← Finset.mul_expect, ← unifProbPred_eq_expect]
            _ ≤ μ := Finset.expect_le_expect fun x _ ↦ hpt x
        have hδS_ge : ε / 2 ≤ δS := by
          have hδS0 : 0 ≤ δS := unifProbPred_nonneg _
          nlinarith
        exact (min_le_left _ _).trans hδS_ge
      · exact (min_le_right _ _).trans hright

/-! ### Binomial Chebyshev Inequality for `binomTail` -/

private def binomWeight (k : ℕ) (p : ℝ) (c : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, if c j = true then p else 1 - p

private lemma binomWeight_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin k → Bool) : 0 ≤ binomWeight k p c :=
  Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith

private lemma sum_binomWeight (k : ℕ) (p : ℝ) :
    ∑ c : Fin k → Bool, binomWeight k p c = 1 := by
  unfold binomWeight
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) ↦ if b = true then p else 1 - p)]
  simp

private lemma binom_variance_eq (k : ℕ) (p : ℝ) :
    ∑ c : Fin k → Bool,
      (((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) - (k : ℝ) * p) ^ 2 *
        binomWeight k p c =
      (k : ℝ) * p * (1 - p) := by
  let ind : (Fin k → Bool) → Fin k → ℝ := fun c j ↦ (if c j = true then (1 : ℝ) else 0) - p
  have hdiff : ∀ c : Fin k → Bool,
      ((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) - (k : ℝ) * p =
        ∑ j : Fin k, ind c j := fun c ↦ by
    simp only [ind, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hdiff, sq, Finset.sum_mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
  have hpair : ∀ j₁ j₂ : Fin k,
      ∑ c : Fin k → Bool, ind c j₁ * ind c j₂ * binomWeight k p c =
        if j₁ = j₂ then p * (1 - p) else 0 := by
    intro j₁ j₂
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceIte]
      have hfactor : ∀ c : Fin k → Bool,
          ind c j₁ * ind c j₁ * binomWeight k p c =
            ∏ m : Fin k,
              (if m = j₁ then (if c m = true then (1 - p) ^ 2 * p else p ^ 2 * (1 - p))
              else (if c m = true then p else 1 - p)) := fun c ↦ by
        unfold binomWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
        have hrest : ∏ m ∈ Finset.univ.erase j₁,
            (if m = j₁ then (if c m = true then (1 - p) ^ 2 * p else p ^ 2 * (1 - p))
            else (if c m = true then p else 1 - p)) =
            ∏ m ∈ Finset.univ.erase j₁, (if c m = true then p else 1 - p) :=
          Finset.prod_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
        rw [hrest, ← mul_assoc]
        congr 1
        simp only [ind, ↓reduceIte]
        cases c j₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun m b ↦
        if m = j₁ then (if b = true then (1 - p) ^ 2 * p else p ^ 2 * (1 - p))
        else (if b = true then p else 1 - p))]
      rw [Finset.prod_eq_single j₁]
      · simp; ring
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [heq, ↓reduceIte]
      have hfactor : ∀ c : Fin k → Bool,
          ind c j₁ * ind c j₂ * binomWeight k p c =
            ∏ m : Fin k,
              (if m = j₁ ∨ m = j₂ then
                (if c m = true then (1 - p) * p else (-p) * (1 - p))
              else (if c m = true then p else 1 - p)) := fun c ↦ by
        unfold binomWeight
        have hj₂_mem : j₂ ∈ (Finset.univ : Finset (Fin k)).erase j₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ j₂⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
          ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin k)).erase j₁) _ hj₂_mem]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
          ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin k)).erase j₁) _ hj₂_mem]
        have hrest : ∏ m ∈ (Finset.univ.erase j₁).erase j₂,
            (if m = j₁ ∨ m = j₂ then
              (if c m = true then (1 - p) * p else (-p) * (1 - p))
            else (if c m = true then p else 1 - p)) =
            ∏ m ∈ (Finset.univ.erase j₁).erase j₂, (if c m = true then p else 1 - p) :=
          Finset.prod_congr rfl fun m hm ↦ by
            have h2 : m ≠ j₂ := (Finset.mem_erase.mp hm).1
            have h1 : m ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [h1, h2]
        rw [hrest, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        congr 1
        simp only [ind, true_or, or_true, ↓reduceIte]
        cases c j₁ <;> cases c j₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun m b ↦
        if m = j₁ ∨ m = j₂ then (if b = true then (1 - p) * p else (-p) * (1 - p))
        else (if b = true then p else 1 - p))]
      refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
      simp; ring
  simp_rw [hpair]
  have hsum_j : ∀ j₁ : Fin k, ∑ j₂ : Fin k, (if j₁ = j₂ then p * (1 - p) else 0) = p * (1 - p) :=
    fun j₁ ↦ by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma binomTail_le_of_le {k ℓ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : (k : ℝ) * p + Δ ≤ (ℓ : ℝ)) :
    binomTail k ℓ p ≤ (k : ℝ) / (4 * Δ ^ 2) := by
  have hvar : (k : ℝ) * p * (1 - p) ≤ (k : ℝ) / 4 := by
    have h1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hmarkov : Δ ^ 2 * binomTail k ℓ p ≤ (k : ℝ) * p * (1 - p) := by
    rw [← binom_variance_eq k p, binomTail_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    change Δ ^ 2 * (if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card then
        binomWeight k p c else 0) ≤ _
    by_cases h : ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card
    · simp only [h, ↓reduceIte]
      have hge : Δ ≤ ((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) - (k : ℝ) * p := by
        have hℓ : (ℓ : ℝ) ≤ ((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) := by
          exact_mod_cast h
        linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ.le hge 2) (binomWeight_nonneg hp0 hp1 c)
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg (sq_nonneg _) (binomWeight_nonneg hp0 hp1 c)
  have h1 : Δ ^ 2 * binomTail k ℓ p ≤ (k : ℝ) / 4 := hmarkov.trans hvar
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Δ ^ 2)]
  linarith

private lemma one_sub_binomTail_le_of_ge {k ℓ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : (ℓ : ℝ) + Δ ≤ (k : ℝ) * p) :
    1 - binomTail k ℓ p ≤ (k : ℝ) / (4 * Δ ^ 2) := by
  have hcomp : 1 - binomTail k ℓ p =
      ∑ c : Fin k → Bool,
        if ¬ (ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card) then
          binomWeight k p c
        else 0 := by
    rw [← sum_binomWeight k p, binomTail_eq_sum]
    change (∑ c : Fin k → Bool, binomWeight k p c) -
      (∑ c : Fin k → Bool,
        if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card then
          binomWeight k p c
        else 0) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> ring
  have hvar : (k : ℝ) * p * (1 - p) ≤ (k : ℝ) / 4 := by
    have h1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hmarkov : Δ ^ 2 * (1 - binomTail k ℓ p) ≤ (k : ℝ) * p * (1 - p) := by
    rw [hcomp, ← binom_variance_eq k p, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    by_cases h : ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card
    · simp only [h, not_true_eq_false, ↓reduceIte, mul_zero]
      exact mul_nonneg (sq_nonneg _) (binomWeight_nonneg hp0 hp1 c)
    · simp only [h, not_false_eq_true, ↓reduceIte]
      have hlt : ((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) < (ℓ : ℝ) := by
        exact_mod_cast (not_le.mp h)
      have hge : Δ ≤ (k : ℝ) * p - ((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) := by
        linarith
      have hsq : Δ ^ 2 ≤
          (((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) - (k : ℝ) * p) ^ 2 := by
        have := pow_le_pow_left₀ hΔ.le hge 2
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (binomWeight_nonneg hp0 hp1 c)
  have h1 : Δ ^ 2 * (1 - binomTail k ℓ p) ≤ (k : ℝ) / 4 := hmarkov.trans hvar
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Δ ^ 2)]
  linarith

private lemma dev_eq_zero_of_one_lt {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) {ε : ℝ} (hε : 1 < ε) :
    unifProbPred (fun x : Fin N → Bool ↦ ε ≤ |f x - 𝔼 y : Fin N → Bool, f y|) = 0 := by
  classical
  have hμ0 : 0 ≤ 𝔼 y : Fin N → Bool, f y := Finset.expect_nonneg fun y _ ↦ hf0 y
  have hμ1 : 𝔼 y : Fin N → Bool, f y ≤ 1 := by
    calc 𝔼 y : Fin N → Bool, f y ≤ 𝔼 _y : Fin N → Bool, (1 : ℝ) :=
          Finset.expect_le_expect fun y _ ↦ hf1 y
      _ = 1 := by simp
  rw [unifProbPred_eq_expect]
  have hz : ∀ x : Fin N → Bool,
      (if ε ≤ |f x - 𝔼 y : Fin N → Bool, f y| then (1 : ℝ) else 0) = 0 := fun x ↦ by
    have hlt : |f x - 𝔼 y : Fin N → Bool, f y| < ε := by
      rw [abs_lt]
      constructor <;> linarith [hf0 x, hf1 x]
    simp [not_le.mpr hlt]
  simp_rw [hz]; simp

/-- Shared amplification helper for `claim:eps-dependence`: if `Pr[|f - μ| ≥ ε] = δ > 0`, there is
a threshold `ℓ` such that `B := A.amplifyAlg ⌈128 / ε^2⌉ ℓ` satisfies
`min (Pr[Acc_B]) (Pr[Rej_B]) ≥ min (ε / 2) (δ / 2)`. -/
private lemma exists_amplifyAlg_gap {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {ε : ℝ} (hε : 0 < ε)
    (hδ_pos : 0 < unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)) :
    let δ := unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)
    let k := Nat.ceil (128 / ε ^ 2)
    ∃ ℓ : ℕ,
      min (ε / 2) (δ / 2) ≤
        min (unifProb (accSet (A.amplifyAlg k ℓ).acceptProb))
          (unifProb (rejSet (A.amplifyAlg k ℓ).acceptProb)) := by
  intro δ k
  have hε_le1 : ε ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact hδ_pos.ne' (dev_eq_zero_of_one_lt A.acceptProb_nonneg A.acceptProb_le_one hgt)
  obtain ⟨a, b, hba, hmin⟩ := interval_to_mean A.acceptProb_nonneg A.acceptProb_le_one hε
  have hδ'_pos : 0 < min (ε / 2) (δ / 2) := lt_min (by linarith) (by linarith)
  have ha0 : 0 ≤ a := by
    have hpa : 0 < unifProbPred (fun x ↦ A.acceptProb x ≤ a) :=
      hδ'_pos.trans_le (hmin.trans (min_le_left _ _))
    by_contra hlt
    push Not at hlt
    have h0 : unifProbPred (fun x ↦ A.acceptProb x ≤ a) = 0 := by
      classical
      rw [unifProbPred_eq_expect]
      have hz : ∀ x : Fin N → Bool, (if A.acceptProb x ≤ a then (1 : ℝ) else 0) = 0 := fun x ↦ by
        simp [not_le.mpr (lt_of_lt_of_le hlt (A.acceptProb_nonneg x))]
      simp_rw [hz]; simp
    linarith
  have hk_ge : 128 / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : (0 : ℝ) < (k : ℝ) := (by positivity : (0 : ℝ) < 128 / ε ^ 2).trans_le hk_ge
  let ℓ : ℕ := Nat.ceil ((k : ℝ) * (a + b) / 2)
  have hab0 : 0 ≤ a + b := by linarith
  have hℓ_ge : (k : ℝ) * (a + b) / 2 ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_lt : (ℓ : ℝ) < (k : ℝ) * (a + b) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_le : (1 : ℝ) ≤ (k : ℝ) * ε / 8 := by
    have h1 : 128 / ε ≤ (k : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hk_ge hε.le
      have heq : 128 / ε ^ 2 * ε = 128 / ε := by field_simp [hε.ne']
      linarith
    have h2 : 128 ≤ 128 / ε := by rw [le_div_iff₀ hε]; linarith
    linarith
  refine ⟨ℓ, ?_⟩
  let B := A.amplifyAlg k ℓ
  have hacc : unifProbPred (fun x ↦ b ≤ A.acceptProb x) ≤ unifProb (accSet B.acceptProb) := by
    rw [unifProb_eq_unifProbPred]
    refine unifProbPred_mono fun x hx ↦ ?_
    rw [mem_accSet]
    dsimp only [B]
    rw [A.amplifyAlg_acceptProb]
    have hgap : (ℓ : ℝ) + (k : ℝ) * ε / 8 ≤ (k : ℝ) * A.acceptProb x := by
      have hkb : (k : ℝ) * b ≤ (k : ℝ) * A.acceptProb x := mul_le_mul_of_nonneg_left hx hk_pos.le
      have hmid : (k : ℝ) * b - (k : ℝ) * (a + b) / 2 = (k : ℝ) * ε / 4 := by
        have : b - (a + b) / 2 = ε / 4 := by linarith
        nlinarith
      linarith
    have htail := one_sub_binomTail_le_of_ge (A.acceptProb_nonneg x) (A.acceptProb_le_one x)
      (by positivity : 0 < (k : ℝ) * ε / 8) hgap
    have hle13 : (k : ℝ) / (4 * ((k : ℝ) * ε / 8) ^ 2) ≤ 1 / 3 := by
      have heq : (k : ℝ) / (4 * ((k : ℝ) * ε / 8) ^ 2) = 16 / ((k : ℝ) * ε ^ 2) := by
        field_simp [hk_pos.ne', hε.ne']; ring
      rw [heq, div_le_iff₀ (by positivity)]
      have hkε : 128 ≤ (k : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hk_ge
      linarith
    linarith
  have hrej : unifProbPred (fun x ↦ A.acceptProb x ≤ a) ≤ unifProb (rejSet B.acceptProb) := by
    rw [unifProb_eq_unifProbPred]
    refine unifProbPred_mono fun x hx ↦ ?_
    rw [mem_rejSet]
    dsimp only [B]
    rw [A.amplifyAlg_acceptProb]
    have hgap : (k : ℝ) * A.acceptProb x + (k : ℝ) * ε / 4 ≤ (ℓ : ℝ) := by
      have hka : (k : ℝ) * A.acceptProb x ≤ (k : ℝ) * a := mul_le_mul_of_nonneg_left hx hk_pos.le
      have hmid : (k : ℝ) * (a + b) / 2 - (k : ℝ) * a = (k : ℝ) * ε / 4 := by
        have : (a + b) / 2 - a = ε / 4 := by linarith
        nlinarith
      linarith
    have htail := binomTail_le_of_le (A.acceptProb_nonneg x) (A.acceptProb_le_one x)
      (by positivity : 0 < (k : ℝ) * ε / 4) hgap
    have hle13 : (k : ℝ) / (4 * ((k : ℝ) * ε / 4) ^ 2) ≤ 1 / 3 := by
      have heq : (k : ℝ) / (4 * ((k : ℝ) * ε / 4) ^ 2) = 4 / ((k : ℝ) * ε ^ 2) := by
        field_simp [hk_pos.ne', hε.ne']
      rw [heq, div_le_iff₀ (by positivity)]
      have hkε : 128 ≤ (k : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hk_ge
      linarith
    exact htail.trans hle13
  exact hmin.trans (le_min ((min_le_right _ _).trans hacc) ((min_le_left _ _).trans hrej))

/-! ### `claim:eps-dependence` (`get-rid-of-n.tex:20-83`) -/

/-- **Claim (`claim:eps-dependence`, `get-rid-of-n.tex:20-35`)**:
any heavy-variable lower bound `η(d, t, δ)` for `δ = min (Pr[Acc_f]) (Pr[Rej_f])` upgrades via
`k = ⌈128 / ε^2⌉`-copy parallel amplification to an `ε`-deviation bound for
`δ = Pr[|f(x) - 𝔼[f]| ≥ ε]`. -/
theorem eps_dependence_heavy_variable.{u} {N t d : ℕ} {W : Type u} [Fintype W]
    (η_fn : ℕ → ℕ → ℝ → ℝ)
    (hbound : ∀ (t' : ℕ) (W' : Type u) [Fintype W'] (B : ParallelQuantumAlg N t' d W'),
      let δB := min (unifProb (accSet B.acceptProb)) (unifProb (rejSet B.acceptProb))
      0 < δB → ∃ i : Fin N, η_fn d t' δB ≤ 𝔼 x : Fin N → Bool, B.totalIndexWeight x i)
    (hmono : ∀ t' δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → η_fn d t' δ₁ ≤ η_fn d t' δ₂)
    (A : ParallelQuantumAlg N t d W) {ε : ℝ} (hε : 0 < ε)
    (hδ_pos : 0 < unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)) :
    let δ := unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)
    let k := Nat.ceil (128 / ε ^ 2)
    ∃ i : Fin N,
      (k : ℝ)⁻¹ * η_fn d (k * t) (min (ε / 2) (δ / 2)) ≤
        𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  intro δ k
  obtain ⟨ℓ, hgap⟩ := exists_amplifyAlg_gap A hε hδ_pos
  have hδ'_pos : 0 < min (ε / 2) (δ / 2) := lt_min (by linarith) (by linarith)
  have hδB_pos : 0 < min (unifProb (accSet (A.amplifyAlg k ℓ).acceptProb))
      (unifProb (rejSet (A.amplifyAlg k ℓ).acceptProb)) := hδ'_pos.trans_le hgap
  obtain ⟨i, hi⟩ := hbound (k * t) ((Fin k → W) × (Fin k → Bool)) (A.amplifyAlg k ℓ) hδB_pos
  refine ⟨i, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    (by positivity : (0 : ℝ) < 128 / ε ^ 2).trans_le (Nat.le_ceil _)
  have hη_le := hmono (k * t) _ _ hδ'_pos hgap
  have hB_le : 𝔼 x : Fin N → Bool, (A.amplifyAlg k ℓ).totalIndexWeight x i ≤
      (k : ℝ) * 𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
    calc 𝔼 x : Fin N → Bool, (A.amplifyAlg k ℓ).totalIndexWeight x i
        ≤ 𝔼 x : Fin N → Bool, ((k : ℝ) * A.totalIndexWeight x i) :=
          Finset.expect_le_expect fun x _ ↦ A.amplifyAlg_totalIndexWeight_le k ℓ x i
      _ = (k : ℝ) * 𝔼 x : Fin N → Bool, A.totalIndexWeight x i := (Finset.mul_expect _ _ _).symm
  have hstep : η_fn d (k * t) (min (ε / 2) (δ / 2)) ≤
      (k : ℝ) * 𝔼 x : Fin N → Bool, A.totalIndexWeight x i := (hη_le.trans hi).trans hB_le
  rw [← div_eq_inv_mul, div_le_iff₀ hk_pos]
  linarith

/-- Contrapositive regularity form of `claim:eps-dependence`. -/
theorem eps_dependence_regular.{u} {N t d : ℕ} {W : Type u} [Fintype W]
    (η_fn : ℕ → ℕ → ℝ → ℝ)
    (hreg_bound : ∀ (t' : ℕ) (W' : Type u) [Fintype W'] (B : ParallelQuantumAlg N t' d W')
      (δ' : ℝ), 0 < δ' → B.IsRegular (η_fn d t' δ') →
      min (unifProb (accSet B.acceptProb)) (unifProb (rejSet B.acceptProb)) ≤ δ')
    (A : ParallelQuantumAlg N t d W) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hreg : A.IsRegular ((Nat.ceil (128 / ε ^ 2) : ℝ)⁻¹ *
      η_fn d (Nat.ceil (128 / ε ^ 2) * t) (min (ε / 4) (δ / 2)))) :
    unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) ≤ δ := by
  by_contra hgt
  push Not at hgt
  set δA := unifProbPred (fun x : Fin N → Bool ↦
    ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)
  have hδA_pos : 0 < δA := hδ.trans hgt
  set k := Nat.ceil (128 / ε ^ 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    (by positivity : (0 : ℝ) < 128 / ε ^ 2).trans_le (Nat.le_ceil _)
  obtain ⟨ℓ, hgap⟩ := exists_amplifyAlg_gap A hε hδA_pos
  have hB_reg : (A.amplifyAlg k ℓ).IsRegular (η_fn d (k * t) (min (ε / 4) (δ / 2))) := by
    have h := A.amplifyAlg_isRegular k ℓ hreg
    rwa [mul_inv_cancel_left₀ hk_pos.ne'] at h
  have hle := hreg_bound (k * t) ((Fin k → W) × (Fin k → Bool)) (A.amplifyAlg k ℓ)
    (min (ε / 4) (δ / 2)) (lt_min (by linarith) (by linarith)) hB_reg
  have hlt : min (ε / 4) (δ / 2) < min (ε / 2) (δA / 2) :=
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  linarith

/-! ### `cor:rsquared with eps dependence` (`get-rid-of-n.tex:96-101`) -/

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private lemma max_one_log_div_two_le {δ : ℝ} (hδ : 0 < δ) :
    max 1 (Real.log (1 / (δ / 2))) ≤ 2 * max 1 (Real.log (1 / δ)) := by
  have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ.ne']
  rw [heq, Real.log_mul (by norm_num) (by positivity)]
  have h1 : 1 ≤ max 1 (Real.log (1 / δ)) := le_max_left _ _
  have h2 : Real.log (1 / δ) ≤ max 1 (Real.log (1 / δ)) := le_max_right _ _
  have h3 : Real.log 2 ≤ 1 := log_two_le_one
  exact max_le (by linarith) (by linarith)

/-- **Corollary (`cor:rsquared with eps dependence`, `get-rid-of-n.tex:96-101`)**:
if a `d`-round `t`-parallel quantum algorithm `A` on `N` variables is `η`-regular with
`η ≤ 2^{-52 d^2} · ((t · max(1, ln N)) / min(1, ε))^{-5 d} · (max(1, ln(1/δ)))^{-1}`,
then `Pr[|f(x) - 𝔼[f]| ≥ ε] ≤ δ`. -/
theorem rsquared_with_eps_N {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hη : η ≤ (2 : ℝ) ^ (-(52 * (d : ℤ) ^ 2)) *
      ((t : ℝ) * max 1 (Real.log (N : ℝ)) / min 1 ε) ^ (-(5 * (d : ℤ))) *
      (max 1 (Real.log (1 / δ)))⁻¹)
    (hreg : A.IsRegular η) :
    unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) ≤ δ := by
  by_cases hε1 : 1 < ε
  · rw [dev_eq_zero_of_one_lt A.acceptProb_nonneg A.acceptProb_le_one hε1]
    exact hδ.le
  · push Not at hε1
    have hmin_ε : min 1 ε = ε := min_eq_right hε1
    rw [hmin_ε] at hη
    let η_fn : ℕ → ℕ → ℝ → ℝ := fun d' t' δ' ↦
      (2 : ℝ) ^ (-(33 * (d' : ℤ) ^ 2)) *
        ((t' : ℝ) * max 1 (Real.log (N : ℝ))) ^ (-(d' : ℤ)) *
        (max 1 (Real.log (1 / δ')))⁻¹
    set k := Nat.ceil (128 / ε ^ 2)
    have hk_ge : 128 / ε ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
    have hk_pos : (0 : ℝ) < (k : ℝ) := (by positivity : (0 : ℝ) < 128 / ε ^ 2).trans_le hk_ge
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := by
        have h128 : (128 : ℝ) ≤ 128 / ε ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hε)]
          nlinarith
        linarith
      exact_mod_cast this.le
    have hk_le : (k : ℝ) ≤ 129 / ε ^ 2 := by
      have hlt : (k : ℝ) < 128 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
      have heq : 128 / ε ^ 2 + 1 / ε ^ 2 = 129 / ε ^ 2 := by ring
      linarith
    set L_N := max 1 (Real.log (N : ℝ))
    set L_δ := max 1 (Real.log (1 / δ))
    set δ' := min (ε / 4) (δ / 2)
    set L_δ' := max 1 (Real.log (1 / δ'))
    have hLN1 : 1 ≤ L_N := le_max_left _ _
    have hLδ1 : 1 ≤ L_δ := le_max_left _ _
    have hLδ'1 : 1 ≤ L_δ' := le_max_left _ _
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hεinv1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hLδ'_le : L_δ' ≤ (8 / ε) * L_δ := by
      have hinv_eq : 1 / δ' = max (4 / ε) (2 / δ) := by
        simp only [δ', one_div]
        have h1 : (ε / 4)⁻¹ = 4 / ε := by field_simp
        have h2 : (δ / 2)⁻¹ = 2 / δ := by field_simp
        by_cases h : ε / 4 ≤ δ / 2
        · rw [min_eq_left h]
          have hle : (δ / 2)⁻¹ ≤ (ε / 4)⁻¹ := inv_anti₀ (by linarith) h
          rw [h1, h2] at hle
          rw [h1]
          exact (max_eq_left hle).symm
        · push Not at h
          rw [min_eq_right h.le]
          have hle : (ε / 4)⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by linarith) h.le
          rw [h1, h2] at hle
          rw [h2]
          exact (max_eq_right hle).symm
      have hlog_le : Real.log (1 / δ') ≤ max (4 / ε) (2 * L_δ) := by
        rw [hinv_eq]
        by_cases h : 4 / ε ≤ 2 / δ
        · rw [max_eq_right h]
          have h1 : Real.log (2 / δ) ≤ 2 * L_δ := by
            have := max_one_log_div_two_le hδ
            rw [show 1 / (δ / 2) = 2 / δ by field_simp [hδ.ne']] at this
            exact (le_max_right _ _).trans this
          exact h1.trans (le_max_right _ _)
        · push Not at h
          rw [max_eq_left h.le]
          have h1 : Real.log (4 / ε) ≤ 4 / ε :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          exact h1.trans (le_max_left _ _)
      have h4ε : (4 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
      have h8ε : (8 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
      have hmax_le : max (4 / ε) (2 * L_δ) ≤ (8 / ε) * L_δ := by
        refine max_le ?_ ?_
        · have h1 : (4 / ε) * 1 ≤ (4 / ε) * (2 * L_δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have heq : (4 / ε) * (2 * L_δ) = (8 / ε) * L_δ := by ring
          linarith
        · have h1 : 1 * (2 * L_δ) ≤ (4 / ε) * (2 * L_δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have heq : (4 / ε) * (2 * L_δ) = (8 / ε) * L_δ := by ring
          linarith
      exact max_le (by
        have : 1 * 1 ≤ (8 / ε) * L_δ := mul_le_mul (by linarith) hLδ1 zero_le_one (by positivity)
        linarith) (hlog_le.trans hmax_le)
    have hprod_le :
        (k : ℝ) * ((2 : ℝ) ^ (33 * d ^ 2) * (((k * t : ℕ) : ℝ) * L_N) ^ d * L_δ') ≤
        (2 : ℝ) ^ (52 * d ^ 2) * ((t : ℝ) * L_N / ε) ^ (5 * d) * L_δ := by
      have hkt_le : ((k * t : ℕ) : ℝ) * L_N ≤ 129 * ((t : ℝ) * L_N / ε ^ 2) := by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ (t : ℝ) * L_N)
        have heq1 : (k : ℝ) * (t : ℝ) * L_N = (k : ℝ) * ((t : ℝ) * L_N) := by ring
        have heq2 : 129 / ε ^ 2 * ((t : ℝ) * L_N) = 129 * ((t : ℝ) * L_N / ε ^ 2) := by ring
        linarith
      have hkt_pow : (((k * t : ℕ) : ℝ) * L_N) ^ d ≤
          (129 : ℝ) ^ d * (((t : ℝ) * L_N) ^ d * (1 / ε) ^ (2 * d)) := by
        calc (((k * t : ℕ) : ℝ) * L_N) ^ d
            ≤ (129 * ((t : ℝ) * L_N / ε ^ 2)) ^ d := pow_le_pow_left₀ (by positivity) hkt_le d
          _ = (129 : ℝ) ^ d * (((t : ℝ) * L_N) ^ d * (1 / ε) ^ (2 * d)) := by
              rw [mul_pow, div_pow, div_eq_mul_inv, one_div, inv_pow, ← pow_mul, mul_comm 2 d]
      have hconst : (129 : ℝ) * 8 * (129 : ℝ) ^ d ≤ (2 : ℝ) ^ (19 * d ^ 2) := by
        have h129 : (129 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        have h1 : (129 : ℝ) ^ d ≤ (2 : ℝ) ^ (8 * d) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h129 d
        have h2 : (129 : ℝ) * 8 ≤ (2 : ℝ) ^ 11 := by norm_num
        have h3 : (129 : ℝ) * 8 * (129 : ℝ) ^ d ≤ (2 : ℝ) ^ (11 + 8 * d) := by
          rw [pow_add]; exact mul_le_mul h2 h1 (by positivity) (by positivity)
        have hexp : 11 + 8 * d ≤ 19 * d ^ 2 := by nlinarith
        exact h3.trans (pow_le_pow_right₀ (by norm_num) hexp)
      have hbase_ge1 : (1 : ℝ) ≤ (t : ℝ) * L_N / ε := by
        have h1 : (1 : ℝ) ≤ (t : ℝ) * L_N := by nlinarith
        rw [le_div_iff₀ hε]; linarith
      have hvar_le : ((t : ℝ) * L_N) ^ d * (1 / ε) ^ (2 * d + 3) ≤
          ((t : ℝ) * L_N / ε) ^ (5 * d) := by
        have htLN1 : (1 : ℝ) ≤ (t : ℝ) * L_N := by nlinarith
        have hpow1 : ((t : ℝ) * L_N) ^ d ≤ ((t : ℝ) * L_N) ^ (2 * d + 3) :=
          pow_le_pow_right₀ htLN1 (by omega)
        calc ((t : ℝ) * L_N) ^ d * (1 / ε) ^ (2 * d + 3)
            ≤ ((t : ℝ) * L_N) ^ (2 * d + 3) * (1 / ε) ^ (2 * d + 3) :=
              mul_le_mul_of_nonneg_right hpow1 (by positivity)
          _ = ((t : ℝ) * L_N / ε) ^ (2 * d + 3) := by rw [← mul_pow, mul_one_div]
          _ ≤ ((t : ℝ) * L_N / ε) ^ (5 * d) := pow_le_pow_right₀ hbase_ge1 (by omega)
      calc (k : ℝ) * ((2 : ℝ) ^ (33 * d ^ 2) * (((k * t : ℕ) : ℝ) * L_N) ^ d * L_δ')
          ≤ (129 / ε ^ 2) * ((2 : ℝ) ^ (33 * d ^ 2) *
              ((129 : ℝ) ^ d * (((t : ℝ) * L_N) ^ d * (1 / ε) ^ (2 * d))) * ((8 / ε) * L_δ)) := by
            gcongr
        _ = ((2 : ℝ) ^ (33 * d ^ 2) * ((129 : ℝ) * 8 * (129 : ℝ) ^ d)) *
              (((t : ℝ) * L_N) ^ d * (1 / ε) ^ (2 * d + 3)) * L_δ := by
            rw [show (1 / ε) ^ (2 * d + 3) = (1 / ε) ^ (2 * d) * (1 / ε ^ 2) * (1 / ε) by
              rw [pow_add, pow_succ, pow_two]; ring]
            ring
        _ ≤ ((2 : ℝ) ^ (33 * d ^ 2) * (2 : ℝ) ^ (19 * d ^ 2)) *
              ((t : ℝ) * L_N / ε) ^ (5 * d) * L_δ := by
            gcongr
        _ = (2 : ℝ) ^ (52 * d ^ 2) * ((t : ℝ) * L_N / ε) ^ (5 * d) * L_δ := by
            rw [← pow_add, show 33 * d ^ 2 + 19 * d ^ 2 = 52 * d ^ 2 by ring]
    have hη_le : η ≤ (k : ℝ)⁻¹ * η_fn d (k * t) δ' := by
      have hL : (2 : ℝ) ^ (-(52 * (d : ℤ) ^ 2)) * ((t : ℝ) * L_N / ε) ^ (-(5 * (d : ℤ))) * L_δ⁻¹ =
          ((2 : ℝ) ^ (52 * d ^ 2) * ((t : ℝ) * L_N / ε) ^ (5 * d) * L_δ)⁻¹ := by
        rw [zpow_neg, zpow_neg, mul_inv, mul_inv]
        norm_cast
      have hR : (k : ℝ)⁻¹ * η_fn d (k * t) δ' =
          ((k : ℝ) * ((2 : ℝ) ^ (33 * d ^ 2) * (((k * t : ℕ) : ℝ) * L_N) ^ d * L_δ'))⁻¹ := by
        simp only [η_fn, zpow_neg, mul_inv]
        norm_cast
      rw [hL] at hη
      rw [hR]
      exact hη.trans (inv_anti₀ (by positivity) hprod_le)
    refine eps_dependence_regular η_fn ?_ A hε hδ (hreg.mono hη_le)
    intro t' W' _ B δB hδB hBreg
    by_cases ht'0 : t' = 0
    · -- `t' = 0` cannot happen since `k ≥ 1` and `t ≥ 1`; still handle trivially:
      -- wait, `eps_dependence_regular` quantifies over ALL `t'`, so handle `t' = 0` directly!
      subst ht'0
      -- When `t' = 0`, `parallelPhase x q = 1` for every `q`, so `B.acceptProb` is constant!
      have hconst : ∀ x y : Fin N → Bool, B.acceptProb x = B.acceptProb y := by
        intro x y
        have hst : ∀ (r : ℕ) (hr : r ≤ d), B.stateAfterRounds x r hr =
          B.stateAfterRounds y r hr := by
          intro r hr
          induction r with
          | zero => rw [B.stateAfterRounds_zero, B.stateAfterRounds_zero]
          | succ r ih =>
            rw [B.stateAfterRounds_succ, B.stateAfterRounds_succ, ih (Nat.le_of_succ_le hr)]
            ext p
            rw [parallelPhaseOracle_apply, parallelPhaseOracle_apply,
              parallelPhase_eq_prod, parallelPhase_eq_prod]
            simp
        rw [B.acceptProb_eq, B.acceptProb_eq, B.finalState_eq, B.finalState_eq, hst d le_rfl]
      by_cases hacc : (fun _ : Fin N ↦ false) ∈ accSet B.acceptProb
      · have hrej : rejSet B.acceptProb = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          have h1 := mem_accSet.mp hacc
          have h2 := mem_rejSet.mp hx
          rw [hconst x (fun _ ↦ false)] at h2
          linarith
        rw [hrej, unifProb_empty]
        exact (min_le_right _ _).trans hδB.le
      · have hacc_e : accSet B.acceptProb = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          apply hacc
          rw [mem_accSet, hconst (fun _ ↦ false) x]
          exact mem_accSet.mp hx
        rw [hacc_e, unifProb_empty]
        exact (min_le_left _ _).trans hδB.le
    · exact B.rsquared_bound hd (Nat.pos_of_ne_zero ht'0) hδB le_rfl hBreg

/-! ### `claim:remove dependence on N` (`get-rid-of-n.tex:123-166`) -/

/-- **Claim (`claim:remove dependence on N`, `get-rid-of-n.tex:123-127`)**:
any `N`-dependent regularity threshold `η_fn N` (antitone in `N`) yielding
`Pr[|f - 𝔼[f]| ≥ ε] ≤ δ` upgrades via DFKO (`dfko_junta`) and `juntaMixtureAlg` to an
`N`-independent threshold `η_fn ⌊2^{26 d t + 3} / (ε^4 δ^2)⌋` yielding
`Pr[|f - 𝔼[f]| ≥ 2 ε] ≤ 2 δ`. -/
theorem remove_dependence_on_N.{u} {N t d : ℕ} {W : Type u} [Fintype W]
    (η_fn : ℕ → ℝ) (hmono : ∀ M₁ M₂, M₁ ≤ M₂ → η_fn M₂ ≤ η_fn M₁)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hbound : ∀ (M : ℕ) (W' : Type u) [Fintype W'] (B : ParallelQuantumAlg M t d W'),
      B.IsRegular (η_fn M) →
      unifProbPred (fun y : Fin M → Bool ↦
        ε ≤ |B.acceptProb y - 𝔼 z : Fin M → Bool, B.acceptProb z|) ≤ δ)
    (A : ParallelQuantumAlg N t d W)
    (hreg : A.IsRegular (η_fn (Nat.floor ((2 : ℝ) ^ (26 * d * t + 3) / (ε ^ 4 * δ ^ 2))))) :
    unifProbPred (fun x : Fin N → Bool ↦
      2 * ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) ≤ 2 * δ := by
  have hdeg := A.acceptProb_mem_lowDegree
  have hbdd : ∀ x : Fin N → Bool, |A.acceptProb x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [A.acceptProb_nonneg x], A.acceptProb_le_one x⟩
  obtain ⟨J, hJ_card, hJ_l2⟩ := dfko_junta hdeg hbdd (by positivity : 0 < ε ^ 2 * δ)
  have hJ_nat : J.card ≤ Nat.floor ((2 : ℝ) ^ (26 * d * t + 3) / (ε ^ 4 * δ ^ 2)) := by
    refine Nat.le_floor ?_
    have heq : (2 : ℝ) ^ (13 * (2 * (d * t)) + 3) / (ε ^ 2 * δ) ^ 2 =
        (2 : ℝ) ^ (26 * d * t + 3) / (ε ^ 4 * δ ^ 2) := by
      congr 1
      · ring_nf
      · ring
    rwa [heq] at hJ_card
  let e : Fin J.card ≃ {i : Fin N // i ∈ J} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let B := A.juntaMixtureAlg J e
  have hB_reg : B.IsRegular (η_fn J.card) :=
    (A.juntaMixtureAlg_isRegular J e hreg).mono (hmono J.card _ hJ_nat)
  have hB_dev : unifProbPred (fun y : Fin J.card → Bool ↦
      ε ≤ |B.acceptProb y - 𝔼 z : Fin J.card → Bool, B.acceptProb z|) ≤ δ :=
    hbound J.card ((Fin N → Bool) × W × (Fin t → Option (Fin N))) B hB_reg
  have hmean_B : 𝔼 z : Fin J.card → Bool, B.acceptProb z = 𝔼 y : Fin N → Bool, A.acceptProb y := by
    dsimp only [B]
    simp_rw [A.juntaMixtureAlg_acceptProb J e]
    exact ParallelQuantumAlg.expect_mixJuntaInput J e A.acceptProb
  have hg_dev : unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |juntaProj J A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) ≤ δ := by
    rw [← A.unifProbPred_juntaMixtureAlg J e
      (fun v ↦ ε ≤ |v - 𝔼 y : Fin N → Bool, A.acceptProb y|), ← hmean_B]
    exact hB_dev
  have hdiff_dev : unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x|) ≤ δ := by
    have hmarkov : ε ^ 2 * unifProbPred (fun x : Fin N → Bool ↦
        ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x|) ≤
        𝔼 x : Fin N → Bool, (A.acceptProb x - juntaProj J A.acceptProb x) ^ 2 := by
      classical
      rw [unifProbPred_eq_expect, Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ ↦ ?_
      by_cases hx : ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x|
      · simp only [hx, ↓reduceIte, mul_one]
        rw [← sq_abs (A.acceptProb x - juntaProj J A.acceptProb x)]
        exact pow_le_pow_left₀ hε.le hx 2
      · simp only [hx, ↓reduceIte, mul_zero]; exact sq_nonneg _
    have hle : ε ^ 2 * unifProbPred (fun x : Fin N → Bool ↦
        ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x|) ≤ ε ^ 2 * δ := hmarkov.trans hJ_l2
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    nlinarith
  have htri : ∀ x : Fin N → Bool,
      2 * ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| →
      ε ≤ |juntaProj J A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| ∨
        ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x| := fun x hx ↦ by
    have hle : |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| ≤
        |A.acceptProb x - juntaProj J A.acceptProb x| +
          |juntaProj J A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (A.acceptProb x - juntaProj J A.acceptProb x)
          (juntaProj J A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y)
    by_contra hnot
    push Not at hnot
    linarith
  calc unifProbPred (fun x : Fin N → Bool ↦
        2 * ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|)
      ≤ unifProbPred (fun x : Fin N → Bool ↦
          ε ≤ |juntaProj J A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y| ∨
            ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x|) := unifProbPred_mono htri
    _ ≤ unifProbPred (fun x : Fin N → Bool ↦
          ε ≤ |juntaProj J A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) +
        unifProbPred (fun x : Fin N → Bool ↦
          ε ≤ |A.acceptProb x - juntaProj J A.acceptProb x|) := unifProbPred_or_le _ _
    _ ≤ δ + δ := add_le_add hg_dev hdiff_dev
    _ = 2 * δ := by ring

/-! ### `thm:rsquared with eps`, `thm:rsquared-overview`, and `lem:warmup-overview` -/

private lemma rsquared_with_eps_log_N0 (d t N₀ : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hN0_fl : (N₀ : ℝ) ≤ (2 : ℝ) ^ (26 * d * t + 3) / ((ε / 2) ^ 4 * (δ / 2) ^ 2)) :
    max 1 (Real.log (N₀ : ℝ)) ≤ 41 * (d : ℝ) * (t : ℝ) * (1 / ε) * max 1 (Real.log (1 / δ)) := by
  set L_δ := max 1 (Real.log (1 / δ))
  have hLδ1 : 1 ≤ L_δ := le_max_left _ _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hεinv1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h41_ge1 : (1 : ℝ) ≤ 41 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ (1 / ε) * L_δ := by nlinarith
    nlinarith
  refine max_le h41_ge1 ?_
  by_cases hN0 : N₀ = 0
  · rw [hN0, Nat.cast_zero, Real.log_zero]; linarith
  · have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hN0_le : (N₀ : ℝ) ≤ (2 : ℝ) ^ (26 * d * t + 9) * (1 / ε) ^ 4 * (1 / δ) ^ 2 := by
      have heq : (2 : ℝ) ^ (26 * d * t + 3) / ((ε / 2) ^ 4 * (δ / 2) ^ 2) =
          (2 : ℝ) ^ (26 * d * t + 9) * (1 / ε) ^ 4 * (1 / δ) ^ 2 := by
        field_simp [hε.ne', hδ.ne']
        rw [show 26 * d * t + 9 = (26 * d * t + 3) + 6 by ring, pow_add]
        ring
      linarith
    have hlog1 : Real.log (N₀ : ℝ) ≤
        ((26 * d * t + 9 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log (1 / ε) +
          2 * Real.log (1 / δ) := by
      have h := Real.log_le_log hN0_pos hN0_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at h
      linarith
    have hlogε : Real.log (1 / ε) ≤ 1 / ε :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogδ : Real.log (1 / δ) ≤ L_δ := le_max_right _ _
    have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
    have hdt : (26 * (d : ℝ) * (t : ℝ) + 9) ≤ 35 * (d : ℝ) * (t : ℝ) := by nlinarith
    have h35 : 35 * (d : ℝ) * (t : ℝ) ≤ 35 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ := by
      have h1 : (1 : ℝ) ≤ (1 / ε) * L_δ := by nlinarith
      have h2 : (0 : ℝ) ≤ 35 * (d : ℝ) * (t : ℝ) := by positivity
      nlinarith
    have h4 : 4 * (1 / ε) ≤ 4 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) * L_δ := by
        have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
        nlinarith
      have h2 : (0 : ℝ) ≤ 4 * (1 / ε) := by positivity
      nlinarith
    have h2 : 2 * L_δ ≤ 2 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) * (1 / ε) := by
        have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
        nlinarith
      have h2' : (0 : ℝ) ≤ 2 * L_δ := by positivity
      nlinarith
    have hterm1 : ((26 * d * t + 9 : ℕ) : ℝ) * Real.log 2 ≤ 26 * (d : ℝ) * (t : ℝ) + 9 := by
      have hcast : ((26 * d * t + 9 : ℕ) : ℝ) = 26 * (d : ℝ) * (t : ℝ) + 9 := by push_cast; ring
      rw [hcast]
      nlinarith [show (0 : ℝ) ≤ 26 * (d : ℝ) * (t : ℝ) + 9 by positivity]
    linarith

private lemma rsquared_with_eps_eta_le (d t N₀ : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hN0_fl : (N₀ : ℝ) ≤ (2 : ℝ) ^ (26 * d * t + 3) / ((ε / 2) ^ 4 * (δ / 2) ^ 2)) :
    (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2)) * ((t : ℝ) * max 1 (Real.log (1 / δ)) / ε) ^ (-(11 * (d : ℤ))) ≤
      (2 : ℝ) ^ (-(52 * (d : ℤ) ^ 2)) *
        ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / min 1 (ε / 2)) ^ (-(5 * (d : ℤ))) *
        (max 1 (Real.log (1 / (δ / 2))))⁻¹ := by
  set L_δ := max 1 (Real.log (1 / δ))
  have hLδ1 : 1 ≤ L_δ := le_max_left _ _
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hLN0 : max 1 (Real.log (N₀ : ℝ)) ≤ 41 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ :=
    rsquared_with_eps_log_N0 d t N₀ hd ht hε hε1 hδ hN0_fl
  have hmin2 : min 1 (ε / 2) = ε / 2 := min_eq_right (by linarith)
  rw [hmin2]
  have hbase_ge1 : (1 : ℝ) ≤ (t : ℝ) * L_δ / ε := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) * L_δ := by nlinarith
    rw [le_div_iff₀ hε]; linarith
  have harg_le : (t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2) ≤
      (82 * (d : ℝ)) * ((t : ℝ) * L_δ / ε) ^ 2 := by
    have h1 : (t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2) ≤
        (t : ℝ) * (41 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ) / (ε / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLN0 (by positivity))
        (by positivity)
    have h2 : (t : ℝ) * (41 * (d : ℝ) * (t : ℝ) * (1 / ε) * L_δ) / (ε / 2) =
        82 * (d : ℝ) * ((t : ℝ) / ε) ^ 2 * L_δ := by field_simp [hε.ne']; ring
    have hL_sq : L_δ ≤ L_δ ^ 2 := by nlinarith
    calc (t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)
        ≤ 82 * (d : ℝ) * ((t : ℝ) / ε) ^ 2 * L_δ := h1.trans_eq h2
      _ ≤ 82 * (d : ℝ) * ((t : ℝ) / ε) ^ 2 * L_δ ^ 2 :=
          mul_le_mul_of_nonneg_left hL_sq (by positivity)
      _ = (82 * (d : ℝ)) * ((t : ℝ) * L_δ / ε) ^ 2 := by ring
  have h82d : (82 * (d : ℝ)) ^ (5 * d) ≤ (2 : ℝ) ^ (40 * d ^ 2) := by
    have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    have h82 : (82 : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (7 + d) := by
      rw [pow_add]
      have : (82 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      exact mul_le_mul this hd2 (by positivity) (by positivity)
    calc (82 * (d : ℝ)) ^ (5 * d)
        ≤ ((2 : ℝ) ^ (7 + d)) ^ (5 * d) := pow_le_pow_left₀ (by positivity) h82 _
      _ = (2 : ℝ) ^ ((7 + d) * (5 * d)) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ (40 * d ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hLδ2 : max 1 (Real.log (1 / (δ / 2))) ≤ 2 * ((t : ℝ) * L_δ / ε) ^ d := by
    have h1 := max_one_log_div_two_le hδ
    have h2 : L_δ ≤ (t : ℝ) * L_δ / ε := by
      rw [le_div_iff₀ hε]
      calc L_δ * ε ≤ L_δ * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
        _ = 1 * L_δ := by ring
        _ ≤ (t : ℝ) * L_δ := mul_le_mul_of_nonneg_right ht1 (by positivity)
    have h3 : (t : ℝ) * L_δ / ε ≤ ((t : ℝ) * L_δ / ε) ^ d :=
      le_self_pow₀ hbase_ge1 (by omega)
    linarith
  have hdenom :
      (2 : ℝ) ^ (52 * d ^ 2) * ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)) ^ (5 * d) *
        max 1 (Real.log (1 / (δ / 2))) ≤
      (2 : ℝ) ^ (93 * d ^ 2) * ((t : ℝ) * L_δ / ε) ^ (11 * d) := by
    have hpow_arg : ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)) ^ (5 * d) ≤
        ((82 * (d : ℝ)) * ((t : ℝ) * L_δ / ε) ^ 2) ^ (5 * d) := by
      have hnn : 0 ≤ (t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg t) (le_trans zero_le_one (le_max_left _ _)))
          (by linarith)
      exact pow_le_pow_left₀ hnn harg_le _
    have hLδ2_nn : 0 ≤ max 1 (Real.log (1 / (δ / 2))) := le_trans zero_le_one (le_max_left _ _)
    have hstep1 :
        (2 : ℝ) ^ (52 * d ^ 2) * ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)) ^ (5 * d) *
          max 1 (Real.log (1 / (δ / 2))) ≤
        (2 : ℝ) ^ (52 * d ^ 2) * ((82 * (d : ℝ)) * ((t : ℝ) * L_δ / ε) ^ 2) ^ (5 * d) *
          (2 * ((t : ℝ) * L_δ / ε) ^ d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_arg (by positivity)) hLδ2 hLδ2_nn
        (by positivity)
    have hstep2 :
        (2 : ℝ) ^ (52 * d ^ 2) * ((82 * (d : ℝ)) * ((t : ℝ) * L_δ / ε) ^ 2) ^ (5 * d) *
          (2 * ((t : ℝ) * L_δ / ε) ^ d) =
        ((2 : ℝ) ^ (52 * d ^ 2) * 2 * (82 * (d : ℝ)) ^ (5 * d)) *
          ((t : ℝ) * L_δ / ε) ^ (11 * d) := by
      rw [mul_pow, ← pow_mul, show 2 * (5 * d) = 10 * d by ring,
        show 11 * d = 10 * d + d by ring, pow_add]
      ring
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) := by
      have : 1 ≤ d ^ 2 := by nlinarith
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
    have hstep3 :
        ((2 : ℝ) ^ (52 * d ^ 2) * 2 * (82 * (d : ℝ)) ^ (5 * d)) *
          ((t : ℝ) * L_δ / ε) ^ (11 * d) ≤
        ((2 : ℝ) ^ (52 * d ^ 2) * (2 : ℝ) ^ (d ^ 2) * (2 : ℝ) ^ (40 * d ^ 2)) *
          ((t : ℝ) * L_δ / ε) ^ (11 * d) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h2d (by positivity)) h82d
          (by positivity) (by positivity))
        (by positivity)
    have hstep4 :
        ((2 : ℝ) ^ (52 * d ^ 2) * (2 : ℝ) ^ (d ^ 2) * (2 : ℝ) ^ (40 * d ^ 2)) *
          ((t : ℝ) * L_δ / ε) ^ (11 * d) =
        (2 : ℝ) ^ (93 * d ^ 2) * ((t : ℝ) * L_δ / ε) ^ (11 * d) := by
      rw [← pow_add, ← pow_add, show 52 * d ^ 2 + d ^ 2 + 40 * d ^ 2 = 93 * d ^ 2 by ring]
    exact (hstep1.trans_eq hstep2).trans (hstep3.trans_eq hstep4)
  have hL : (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2)) * ((t : ℝ) * L_δ / ε) ^ (-(11 * (d : ℤ))) =
      ((2 : ℝ) ^ (93 * d ^ 2) * ((t : ℝ) * L_δ / ε) ^ (11 * d))⁻¹ := by
    rw [zpow_neg, zpow_neg, mul_inv,
      show (93 * (d : ℤ) ^ 2) = ((93 * d ^ 2 : ℕ) : ℤ) by push_cast; ring,
      show (11 * (d : ℤ)) = ((11 * d : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast]
  have hR : (2 : ℝ) ^ (-(52 * (d : ℤ) ^ 2)) *
        ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)) ^ (-(5 * (d : ℤ))) *
        (max 1 (Real.log (1 / (δ / 2))))⁻¹ =
      ((2 : ℝ) ^ (52 * d ^ 2) * ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)) ^ (5 * d) *
        max 1 (Real.log (1 / (δ / 2))))⁻¹ := by
    rw [zpow_neg, zpow_neg, mul_inv, mul_inv,
      show (52 * (d : ℤ) ^ 2) = ((52 * d ^ 2 : ℕ) : ℤ) by push_cast; ring,
      show (5 * (d : ℤ)) = ((5 * d : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast]
  have hpos_lhs : 0 < (2 : ℝ) ^ (52 * d ^ 2) *
        ((t : ℝ) * max 1 (Real.log (N₀ : ℝ)) / (ε / 2)) ^ (5 * d) *
        max 1 (Real.log (1 / (δ / 2))) :=
    mul_pos (mul_pos (by positivity)
      (pow_pos (div_pos (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        (by linarith)) _))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  rw [hL, hR]
  exact inv_anti₀ hpos_lhs hdenom

/-- **Theorem (`thm:rsquared with eps`, `get-rid-of-n.tex:171-176`)**:
`N`-independent improved regularity bound with `ε`-dependence. If `A` is a `d`-round `t`-parallel
quantum algorithm (`d, t ≥ 1`) that is `η`-regular with
`η ≤ 2^{-93 d^2} · (t · max(1, ln(1/δ)) / min(1, ε))^{-11 d}`,
then `Pr[|f(x) - 𝔼[f]| ≥ ε] ≤ δ`. -/
theorem rsquared_with_eps {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hη : η ≤ (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2)) *
      ((t : ℝ) * max 1 (Real.log (1 / δ)) / min 1 ε) ^ (-(11 * (d : ℤ))))
    (hreg : A.IsRegular η) :
    unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |A.acceptProb x - 𝔼 y : Fin N → Bool, A.acceptProb y|) ≤ δ := by
  by_cases hε1 : 1 < ε
  · rw [dev_eq_zero_of_one_lt A.acceptProb_nonneg A.acceptProb_le_one hε1]
    exact hδ.le
  · push Not at hε1
    have hmin_ε : min 1 ε = ε := min_eq_right hε1
    rw [hmin_ε] at hη
    let η_fn : ℕ → ℝ := fun M ↦
      (2 : ℝ) ^ (-(52 * (d : ℤ) ^ 2)) *
        ((t : ℝ) * max 1 (Real.log (M : ℝ)) / min 1 (ε / 2)) ^ (-(5 * (d : ℤ))) *
        (max 1 (Real.log (1 / (δ / 2))))⁻¹
    have hmono : ∀ M₁ M₂, M₁ ≤ M₂ → η_fn M₂ ≤ η_fn M₁ := fun M₁ M₂ hle ↦ by
      simp only [η_fn]
      have hmin_pos : 0 < min 1 (ε / 2) := lt_min zero_lt_one (by linarith)
      have hlog : max 1 (Real.log (M₁ : ℝ)) ≤ max 1 (Real.log (M₂ : ℝ)) := by
        by_cases hM1 : M₁ = 0
        · subst hM1; simp
        · exact max_le_max_left 1 (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM1))
            (Nat.cast_le.mpr hle))
      have hL1 : 0 < (t : ℝ) * max 1 (Real.log (M₁ : ℝ)) / min 1 (ε / 2) :=
        div_pos (mul_pos (Nat.cast_pos.mpr ht) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
          hmin_pos
      have hbase : (t : ℝ) * max 1 (Real.log (M₁ : ℝ)) / min 1 (ε / 2) ≤
          (t : ℝ) * max 1 (Real.log (M₂ : ℝ)) / min 1 (ε / 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t)) hmin_pos.le
      have hpow : ((t : ℝ) * max 1 (Real.log (M₂ : ℝ)) / min 1 (ε / 2)) ^ (-(5 * (d : ℤ))) ≤
          ((t : ℝ) * max 1 (Real.log (M₁ : ℝ)) / min 1 (ε / 2)) ^ (-(5 * (d : ℤ))) := by
        rw [zpow_neg, zpow_neg,
          show (5 * (d : ℤ)) = ((5 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hL1 _) (pow_le_pow_left₀ hL1.le hbase _)
      have hinv0 : 0 ≤ (max 1 (Real.log (1 / (δ / 2))))⁻¹ :=
        inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))
      have h20 : 0 ≤ (2 : ℝ) ^ (-(52 * (d : ℤ) ^ 2)) := zpow_nonneg (by norm_num) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h20) hinv0
    set N₀ := Nat.floor ((2 : ℝ) ^ (26 * d * t + 3) / ((ε / 2) ^ 4 * (δ / 2) ^ 2))
    have hη_le : η ≤ η_fn N₀ :=
      hη.trans (rsquared_with_eps_eta_le d t N₀ hd ht hε hε1 hδ (Nat.floor_le (by positivity)))
    have hres := remove_dependence_on_N η_fn hmono (by linarith : 0 < ε / 2)
      (by linarith : 0 < δ / 2)
      (fun M W' _ B hBreg ↦
        rsquared_with_eps_N B hd ht (by linarith) (by linarith) le_rfl hBreg)
      A (hreg.mono hη_le)
    simpa [show 2 * (ε / 2) = ε by ring, show 2 * (δ / 2) = δ by ring] using hres

/-- Helper: `min (Pr[Acc_f]) (Pr[Rej_f]) ≤ Pr[|f - 𝔼[f]| ≥ 1/6]` (`get-rid-of-n.tex:10`). -/
lemma min_acc_rej_le_dev_one_sixth {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    min (unifProb (accSet f)) (unifProb (rejSet f)) ≤
      unifProbPred (fun x : Fin N → Bool ↦ 1 / 6 ≤ |f x - 𝔼 y : Fin N → Bool, f y|) := by
  by_cases hμ : 𝔼 y : Fin N → Bool, f y ≤ 1 / 2
  · refine (min_le_left _ _).trans ?_
    rw [unifProb_eq_unifProbPred]
    refine unifProbPred_mono fun x hx ↦ ?_
    have hfx : 2 / 3 ≤ f x := mem_accSet.mp hx
    rw [le_abs]
    left; linarith
  · push Not at hμ
    refine (min_le_right _ _).trans ?_
    rw [unifProb_eq_unifProbPred]
    refine unifProbPred_mono fun x hx ↦ ?_
    have hfx : f x ≤ 1 / 3 := mem_rejSet.mp hx
    rw [le_abs]
    right; linarith

/-- **Theorem (`thm:rsquared-overview`, `technical-overview.tex:145-152`)**:
for every `d`-round `t`-parallel quantum query algorithm `A` (`d, t ≥ 1`) with acceptance
probability `f`, letting `δ = min (Pr[Acc_f]) (Pr[Rej_f]) > 0`, there exists a coordinate
`i : Fin N` with expected query weight
`𝔼[W_i] ≥ 2^{-93 d^2 - 44 d} · (t · max(1, ln(1/δ)))^{-11 d}`. -/
theorem rsquared_overview {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hδ : 0 < min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))) :
    let δ := min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))
    ∃ i : Fin N,
      (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2 + 44 * (d : ℤ))) *
        ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (-(11 * (d : ℤ))) ≤
        𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  intro δ
  by_contra hall
  push Not at hall
  have hreg : A.IsRegular ((2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2 + 44 * (d : ℤ))) *
      ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (-(11 * (d : ℤ)))) :=
    A.isRegular_iff.mpr fun i ↦ (hall i).le
  have hη_le : (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2 + 44 * (d : ℤ))) *
        ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (-(11 * (d : ℤ))) ≤
      (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2)) *
        ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / min 1 (1 / 6 : ℝ)) ^ (-(11 * (d : ℤ))) := by
    rw [min_eq_right (by norm_num : (1 / 6 : ℝ) ≤ 1)]
    have hL : max 1 (Real.log (1 / (δ / 2))) ≤ 2 * max 1 (Real.log (1 / δ)) :=
      max_one_log_div_two_le hδ
    have harg : (t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6) ≤
        16 * ((t : ℝ) * max 1 (Real.log (1 / δ))) := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have h1 : (t : ℝ) * max 1 (Real.log (1 / (δ / 2))) ≤
          2 * ((t : ℝ) * max 1 (Real.log (1 / δ))) := by nlinarith
      have hpos : (0 : ℝ) ≤ (t : ℝ) * max 1 (Real.log (1 / δ)) := by positivity
      linarith
    have hpow : ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6)) ^ (11 * d) ≤
        (2 : ℝ) ^ (44 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d) := by
      calc ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6)) ^ (11 * d)
          ≤ (16 * ((t : ℝ) * max 1 (Real.log (1 / δ)))) ^ (11 * d) :=
            pow_le_pow_left₀ (by positivity) harg _
        _ = (16 : ℝ) ^ (11 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d) := mul_pow _ _ _
        _ = (2 : ℝ) ^ (44 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, show 4 * (11 * d) =
              44 * d by ring]
    have hdenom :
        (2 : ℝ) ^ (93 * d ^ 2) * ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6)) ^ (11 * d) ≤
        (2 : ℝ) ^ (93 * d ^ 2 + 44 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d) := by
      calc (2 : ℝ) ^ (93 * d ^ 2) *
            ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6)) ^ (11 * d)
          ≤ (2 : ℝ) ^ (93 * d ^ 2) *
              ((2 : ℝ) ^ (44 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d)) := by gcongr
        _ = (2 : ℝ) ^ (93 * d ^ 2 + 44 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d) := by
            rw [← mul_assoc, ← pow_add]
    have hEqL : (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2 + 44 * (d : ℤ))) *
          ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (-(11 * (d : ℤ))) =
        ((2 : ℝ) ^ (93 * d ^ 2 + 44 * d) * ((t : ℝ) * max 1 (Real.log (1 / δ))) ^ (11 * d))⁻¹ := by
      rw [zpow_neg, zpow_neg, mul_inv]; norm_cast
    have hEqR : (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2)) *
          ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6)) ^ (-(11 * (d : ℤ))) =
        ((2 : ℝ) ^ (93 * d ^ 2) *
          ((t : ℝ) * max 1 (Real.log (1 / (δ / 2))) / (1 / 6)) ^ (11 * d))⁻¹ := by
      rw [zpow_neg, zpow_neg, mul_inv]; norm_cast
    rw [hEqL, hEqR]
    exact inv_anti₀ (by positivity) hdenom
  have hdev := rsquared_with_eps A hd ht (by norm_num : (0 : ℝ) < 1 / 6) (by linarith : 0 < δ / 2)
    hη_le hreg
  have hge := min_acc_rej_le_dev_one_sixth A.acceptProb
  linarith

/-- **Lemma (`lem:warmup-overview`, `technical-overview.tex:74-81`)**:
`N`-independent doubly-exponential warm-up bound obtained by combining
`warmup_regular_implies_biased` (`lem:regular implies biased`), `claim:eps-dependence`, and
`claim:remove dependence on N` (`get-rid-of-n.tex:178`). -/
theorem warmup_overview {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hδ : 0 < min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))) :
    let δ := min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))
    ∃ i : Fin N,
      (10 ^ 13 * (d : ℝ) * (t : ℝ) * max 1 (Real.log (1 / δ))) ^ (-(6 * (2 ^ d : ℤ))) ≤
        𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  intro δ
  by_contra hall
  push Not at hall
  set L_δ := max 1 (Real.log (1 / δ))
  have hLδ1 : 1 ≤ L_δ := le_max_left _ _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  -- Apply `remove_dependence_on_N` at `(ε = 1/12, δ' = δ/4)` to `eps_dependence_regular`
  -- applied to `warmup_regular_implies_biased`.
  let k : ℕ := Nat.ceil (128 / (1 / 12 : ℝ) ^ 2)
  have hk_val : k = 18432 := by
    have heq : (128 / (1 / 12 : ℝ) ^ 2) = (18432 : ℕ) := by norm_num
    simp only [k, heq, Nat.ceil_natCast]
  let δ'' : ℝ := min ((1 / 12 : ℝ) / 4) ((δ / 4) / 2)
  have hδ''_pos : 0 < δ'' := lt_min (by norm_num) (by linarith)
  let η_w : ℕ → ℝ := fun M ↦
    (k : ℝ)⁻¹ * (40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
      max 1 (Real.log (4 * (d : ℝ) * (M : ℝ) / δ'' ^ 2))) ^ (-(2 ^ d : ℤ))
  have hmono : ∀ M₁ M₂, M₁ ≤ M₂ → η_w M₂ ≤ η_w M₁ := fun M₁ M₂ hle ↦ by
    simp only [η_w]
    have hlog : max 1 (Real.log (4 * (d : ℝ) * (M₁ : ℝ) / δ'' ^ 2)) ≤
        max 1 (Real.log (4 * (d : ℝ) * (M₂ : ℝ) / δ'' ^ 2)) := by
      by_cases hM1 : M₁ = 0
      · subst hM1; simp
      · exact max_le_max_left 1 (Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by positivity)) (sq_nonneg _)))
    have hbase_pos : 0 < 40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
        max 1 (Real.log (4 * (d : ℝ) * (M₁ : ℝ) / δ'' ^ 2)) := by
      have : (0 : ℝ) < ((k * t : ℕ) : ℝ) := by rw [hk_val]; positivity
      have : (0 : ℝ) < max 1 (Real.log (4 * (d : ℝ) * (M₁ : ℝ) / δ'' ^ 2)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    have hbase_le : 40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
        max 1 (Real.log (4 * (d : ℝ) * (M₁ : ℝ) / δ'' ^ 2)) ≤
        40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
        max 1 (Real.log (4 * (d : ℝ) * (M₂ : ℝ) / δ'' ^ 2)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [zpow_neg, zpow_neg, show (2 : ℤ) ^ d = ((2 ^ d : ℕ) : ℤ) by norm_cast,
      zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hbase_pos _) (pow_le_pow_left₀ hbase_pos.le hbase_le _)
  have hbound_M : ∀ (M : ℕ) (W' : Type _) [Fintype W'] (B : ParallelQuantumAlg M t d W'),
      B.IsRegular (η_w M) →
      unifProbPred (fun y : Fin M → Bool ↦
        (1 / 12 : ℝ) ≤ |B.acceptProb y - 𝔼 z : Fin M → Bool, B.acceptProb z|) ≤ δ / 4 := by
    intro M W' _ B hBreg
    let η_in : ℕ → ℕ → ℝ → ℝ := fun d' t' δ' ↦
      (40000 * (d' : ℝ) ^ 4 * (t' : ℝ) *
        max 1 (Real.log (4 * (d' : ℝ) * (M : ℝ) / δ' ^ 2))) ^ (-(2 ^ d' : ℤ))
    refine eps_dependence_regular η_in ?_ B (by norm_num : (0 : ℝ) < 1 / 12)
      (by linarith : 0 < δ / 4) hBreg
    intro t' W'' _ C δC hδC hCreg
    by_cases ht'0 : t' = 0
    · subst ht'0
      have hconst : ∀ x y : Fin M → Bool, C.acceptProb x = C.acceptProb y := by
        intro x y
        have hst : ∀ (r : ℕ) (hr : r ≤ d), C.stateAfterRounds x r hr =
          C.stateAfterRounds y r hr := by
          intro r hr
          induction r with
          | zero => rw [C.stateAfterRounds_zero, C.stateAfterRounds_zero]
          | succ r ih =>
            rw [C.stateAfterRounds_succ, C.stateAfterRounds_succ, ih (Nat.le_of_succ_le hr)]
            ext p
            rw [parallelPhaseOracle_apply, parallelPhaseOracle_apply,
              parallelPhase_eq_prod, parallelPhase_eq_prod]
            simp
        rw [C.acceptProb_eq, C.acceptProb_eq, C.finalState_eq, C.finalState_eq, hst d le_rfl]
      by_cases hacc : (fun _ : Fin M ↦ false) ∈ accSet C.acceptProb
      · have hrej : rejSet C.acceptProb = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          have h1 := mem_accSet.mp hacc
          have h2 := mem_rejSet.mp hx
          rw [hconst x (fun _ ↦ false)] at h2
          linarith
        rw [hrej, unifProb_empty]
        exact (min_le_right _ _).trans hδC.le
      · have hacc_e : accSet C.acceptProb = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; apply hacc
          rw [mem_accSet, hconst (fun _ ↦ false) x]; exact mem_accSet.mp hx
        rw [hacc_e, unifProb_empty]
        exact (min_le_left _ _).trans hδC.le
    · exact C.warmup_regular_implies_biased hd (Nat.pos_of_ne_zero ht'0) hδC le_rfl hCreg
  set N₀ := Nat.floor ((2 : ℝ) ^ (26 * d * t + 3) / ((1 / 12 : ℝ) ^ 4 * (δ / 4) ^ 2))
  have hreg_A : A.IsRegular (η_w N₀) := by
    have hreg0 : A.IsRegular
        ((10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (-(6 * (2 ^ d : ℤ)))) :=
      A.isRegular_iff.mpr fun i ↦ (hall i).le
    refine hreg0.mono ?_
    -- Compare `(10^13 * d * t * L_δ)^{-6 * 2^d} ≤ η_w N₀`.
    have hlog_N0 : max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2)) ≤
        100 * (d : ℝ) * (t : ℝ) * L_δ := by
      have h100 : (1 : ℝ) ≤ 100 * (d : ℝ) * (t : ℝ) * L_δ := by
        have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
        nlinarith
      refine max_le h100 ?_
      by_cases hN0 : N₀ = 0
      · rw [hN0, Nat.cast_zero]; simp; linarith
      · have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hN0_le : (N₀ : ℝ) ≤ (2 : ℝ) ^ (26 * d * t + 3) * (12 ^ 4 * 16) * (1 / δ) ^ 2 := by
          have hfl : (N₀ : ℝ) ≤ (2 : ℝ) ^ (26 * d * t + 3) / ((1 / 12 : ℝ) ^ 4 * (δ / 4) ^ 2) :=
            Nat.floor_le (by positivity)
          have heq : (2 : ℝ) ^ (26 * d * t + 3) / ((1 / 12 : ℝ) ^ 4 * (δ / 4) ^ 2) =
              (2 : ℝ) ^ (26 * d * t + 3) * (12 ^ 4 * 16) * (1 / δ) ^ 2 := by
            field_simp [hδ.ne']; norm_num
          linarith
        have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (unifProb_le_one _)
        have h1δ'' : 1 / δ'' ≤ 48 * (1 / δ) := by
          simp only [δ'']
          by_cases h : (1 / 12 : ℝ) / 4 ≤ (δ / 4) / 2
          · rw [min_eq_left h]
            have : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
            linarith
          · push Not at h
            rw [min_eq_right h.le]
            have : 1 / ((δ / 4) / 2) = 8 * (1 / δ) := by field_simp [hδ.ne']; ring
            rw [this]
            have : (0 : ℝ) < 1 / δ := by positivity
            linarith
        have hnum_le : 4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2 ≤
            (d : ℝ) * (2 : ℝ) ^ (26 * d * t + 3) * (4 * (12 ^ 4 * 16) * 48 ^ 2) * (1 / δ) ^ 4 := by
          have hinv2 : (1 / δ'') ^ 2 ≤ (48 * (1 / δ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1δ'' 2
          calc 4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2
              = 4 * (d : ℝ) * (N₀ : ℝ) * (1 / δ'') ^ 2 := by ring
            _ ≤ 4 * (d : ℝ) * ((2 : ℝ) ^ (26 * d * t + 3) * (12 ^ 4 * 16) * (1 / δ) ^ 2) *
                (48 * (1 / δ)) ^ 2 := by gcongr
            _ = (d : ℝ) * (2 : ℝ) ^ (26 * d * t + 3) * (4 * (12 ^ 4 * 16) * 48 ^ 2) *
                (1 / δ) ^ 4 := by ring
        have hlog_step : Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2) ≤
            Real.log (d : ℝ) + ((26 * d * t + 3 : ℕ) : ℝ) * Real.log 2 +
              Real.log (4 * (12 ^ 4 * 16) * 48 ^ 2) + 4 * Real.log (1 / δ) := by
          have h := Real.log_le_log (by positivity) hnum_le
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow] at h
          linarith
        have hlog_d : Real.log (d : ℝ) ≤ (d : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hlog_c : Real.log (4 * (12 ^ 4 * 16) * 48 ^ 2) ≤ 32 := by
          have hlt : (4 * (12 ^ 4 * 16) * 48 ^ 2 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
          have h1 := Real.log_le_log (by positivity) hlt
          rw [Real.log_pow, Nat.cast_ofNat] at h1
          have := log_two_le_one
          linarith
        have hterm2 : ((26 * d * t + 3 : ℕ) : ℝ) * Real.log 2 ≤ 26 * (d : ℝ) * (t : ℝ) + 3 := by
          have hcast : ((26 * d * t + 3 : ℕ) : ℝ) = 26 * (d : ℝ) * (t : ℝ) + 3 := by push_cast; ring
          rw [hcast]
          have := log_two_le_one
          nlinarith [show (0 : ℝ) ≤ 26 * (d : ℝ) * (t : ℝ) + 3 by positivity]
        have hlog_δ : Real.log (1 / δ) ≤ L_δ := le_max_right _ _
        have hdt : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
        have hd_le_dt : (d : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
        have hdt_le : (d : ℝ) * (t : ℝ) ≤ (d : ℝ) * (t : ℝ) * L_δ := by nlinarith
        have hL_le : L_δ ≤ (d : ℝ) * (t : ℝ) * L_δ := by nlinarith
        have h1_le : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) * L_δ := by nlinarith
        have hassoc1 : 26 * (d : ℝ) * (t : ℝ) = 26 * ((d : ℝ) * (t : ℝ)) := by ring
        have hassoc2 : 100 * (d : ℝ) * (t : ℝ) * L_δ = 100 * ((d : ℝ) * (t : ℝ) * L_δ) := by ring
        have hsum : Real.log (d : ℝ) + ((26 * d * t + 3 : ℕ) : ℝ) * Real.log 2 +
            Real.log (4 * (12 ^ 4 * 16) * 48 ^ 2) + 4 * Real.log (1 / δ) ≤
            (d : ℝ) + (26 * (d : ℝ) * (t : ℝ) + 3) + 32 + 4 * L_δ :=
          add_le_add (add_le_add (add_le_add hlog_d hterm2) hlog_c)
            (mul_le_mul_of_nonneg_left hlog_δ (by norm_num))
        linarith only [hlog_step, hsum, hd_le_dt, hdt_le, hL_le, h1_le, hassoc1, hassoc2]
    have hdenom :
        (k : ℝ) * (40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
          max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2))) ^ (2 ^ d) ≤
        (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (6 * 2 ^ d) := by
      have hk_r : (k : ℝ) = 18432 := by rw [hk_val]; norm_num
      have hbase_le :
          40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
            max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2)) ≤
          (10 ^ 12 * (d : ℝ) * (t : ℝ) * L_δ) ^ 5 := by
        have h1 : 40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
            max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2)) ≤
            40000 * (d : ℝ) ^ 4 * (18432 * (t : ℝ)) * (100 * (d : ℝ) * (t : ℝ) * L_δ) := by
          rw [Nat.cast_mul, hk_r]; gcongr
        have h2 : 40000 * (d : ℝ) ^ 4 * (18432 * (t : ℝ)) * (100 * (d : ℝ) * (t : ℝ) * L_δ) =
            (73728 * 10 ^ 6 : ℝ) * (d : ℝ) ^ 5 * (t : ℝ) ^ 2 * L_δ := by ring
        have h3 : (73728 * 10 ^ 6 : ℝ) ≤ (10 ^ 12 : ℝ) ^ 5 := by norm_num
        have ht5 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 5 := pow_le_pow_right₀ ht1 (by omega)
        have hL5 : L_δ ≤ L_δ ^ 5 := le_self_pow₀ hLδ1 (by omega)
        calc 40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
              max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2))
            ≤ (73728 * 10 ^ 6 : ℝ) * (d : ℝ) ^ 5 * (t : ℝ) ^ 2 * L_δ := h1.trans_eq h2
          _ ≤ (10 ^ 12 : ℝ) ^ 5 * (d : ℝ) ^ 5 * (t : ℝ) ^ 5 * L_δ ^ 5 := by gcongr
          _ = (10 ^ 12 * (d : ℝ) * (t : ℝ) * L_δ) ^ 5 := by ring
      have h10 : (10 ^ 12 * (d : ℝ) * (t : ℝ) * L_δ) ^ (5 * 2 ^ d) ≤
          (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (5 * 2 ^ d) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have : (0 : ℝ) ≤ (d : ℝ) * (t : ℝ) * L_δ := by positivity
        nlinarith
      have hk_pow : (k : ℝ) ≤ (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (2 ^ d) := by
        have h1 : (k : ℝ) ≤ 10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ := by
          rw [hk_r]
          have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) * L_δ := by
            have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
            nlinarith
          nlinarith
        have hge1 : (1 : ℝ) ≤ 10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ := by
          have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) * L_δ := by
            have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by nlinarith
            nlinarith
          nlinarith
        exact h1.trans (le_self_pow₀ hge1 (Nat.pos_iff_ne_zero.mp (by positivity)))
      calc (k : ℝ) * (40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
            max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2))) ^ (2 ^ d)
          ≤ (k : ℝ) * ((10 ^ 12 * (d : ℝ) * (t : ℝ) * L_δ) ^ 5) ^ (2 ^ d) := by gcongr
        _ = (k : ℝ) * (10 ^ 12 * (d : ℝ) * (t : ℝ) * L_δ) ^ (5 * 2 ^ d) := by rw [← pow_mul]
        _ ≤ (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (2 ^ d) *
            (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (5 * 2 ^ d) := by gcongr
        _ = (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (6 * 2 ^ d) := by
            rw [← pow_add, show 2 ^ d + 5 * 2 ^ d = 6 * 2 ^ d by ring]
    have hEqL : (10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (-(6 * (2 ^ d : ℤ))) =
        ((10 ^ 13 * (d : ℝ) * (t : ℝ) * L_δ) ^ (6 * 2 ^ d))⁻¹ := by
      rw [zpow_neg]; norm_cast
    have hEqR : η_w N₀ =
        ((k : ℝ) * (40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
          max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2))) ^ (2 ^ d))⁻¹ := by
      simp only [η_w, zpow_neg, mul_inv]; norm_cast
    rw [hEqL, hEqR]
    have hpos_rhs : 0 < (k : ℝ) * (40000 * (d : ℝ) ^ 4 * ((k * t : ℕ) : ℝ) *
        max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2))) ^ (2 ^ d) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by rw [hk_val]; positivity
      have hktpos : (0 : ℝ) < ((k * t : ℕ) : ℝ) := by rw [hk_val]; positivity
      have hmaxpos : (0 : ℝ) < max 1 (Real.log (4 * (d : ℝ) * (N₀ : ℝ) / δ'' ^ 2)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    exact inv_anti₀ hpos_rhs hdenom
  have hres := remove_dependence_on_N η_w hmono (by norm_num : (0 : ℝ) < 1 / 12)
    (by linarith : 0 < δ / 4) hbound_M A hreg_A
  rw [show 2 * (1 / 12 : ℝ) = 1 / 6 by norm_num, show 2 * (δ / 4) = δ / 2 by ring] at hres
  have hge := min_acc_rej_le_dev_one_sixth A.acceptProb
  linarith

end Papers.arxiv_2608_19158
