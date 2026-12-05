module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.CooperativeConcat

import Mathlib.Data.Fintype.BigOperators

/-!
# Shared Uniform-Shift and Markov-Averaging Utilities for Shuffle-Block Conversions

Provides the finite-measure Markov averaging lemma (`exists_good_markov_witness`) and shared
cyclic-shift / finite-product helpers used to convert between cooperative/non-cooperative block
codes and wireless MapReduce shuffle codes.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

lemma ivaJointMeasure_singleton_comb {K r B A : ℕ}
    (v : Fin K → Fin (Nat.choose K r * B) → Fin A → Bool) :
    (ivaJointMeasure K (Nat.choose K r * B) A) {v} =
      (2 : ℝ≥0∞)⁻¹ ^ (K * (Nat.choose K r * B) * A) := by
  rw [ivaJointMeasure_singleton, Fintype.card_pi, Fintype.card_pi, Fintype.card_fun]
  simp only [Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, ← pow_mul, Nat.cast_pow, ENNReal.inv_pow]
  norm_num
  ring_nf

lemma sum_measureReal_univ_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ρ : Measure α) [IsProbabilityMeasure ρ] :
    ∑ x : α, ρ.real {x} = 1 := by
  have hfin : ∑ x : α, ρ {x} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hto := congrArg ENNReal.toReal hfin
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at hto
  exact hto

/-- Simultaneous Markov averaging lemma over a finite probability space `ρ`: if nonnegative
per-node energy sums `avgE u x` satisfy `∑ x, ρ {x} * avgE u x ≤ n * P` and `avgErr x`
satisfies `∑ x, ρ {x} * avgErr x < ε`, then there exists `x` with `avgE u x ≤ 2 * K * n * P` for
all `u` and `avgErr x ≤ 2 * ε`. -/
lemma exists_good_markov_witness {K n : ℕ} (hK : 1 ≤ K) {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) (avgE : Fin K → X → ℝ) (avgErr : X → ℝ)
    (hE_nn : ∀ u x, 0 ≤ avgE u x) (hErr_nn : ∀ x, 0 ≤ avgErr x)
    (hE_zero : n = 0 → ∀ u x, avgE u x = 0)
    (hE_sum : ∀ u : Fin K, (∑ x : X, ρ.real {x} * avgE u x) ≤ (n : ℝ) * P)
    (hErr_lt : (∑ x : X, ρ.real {x} * avgErr x) < ε) :
    ∃ x : X, (∀ u : Fin K, avgE u x ≤ 2 * (K : ℝ) * (n : ℝ) * P) ∧ avgErr x ≤ 2 * ε := by
  have hsum1 : ∑ x : X, ρ.real {x} = 1 := sum_measureReal_univ_eq_one ρ
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · by_contra hnot
    push Not at hnot
    have hge : ∀ x : X, ε ≤ avgErr x := by
      intro x
      rcases le_or_gt ε (avgErr x) with hle | hlt
      · exact hle
      · have hbound : ∀ u : Fin K, avgE u x ≤ 2 * (K : ℝ) * (0 : ℕ) * P := fun u ↦ by
          simp [hE_zero rfl u x]
        exact False.elim (not_lt_of_ge (hnot x hbound).le (hlt.trans (by linarith)))
    have hsum_ge : ε ≤ ∑ x : X, ρ.real {x} * avgErr x := by
      calc
        ε = ∑ x : X, ρ.real {x} * ε := by rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ x : X, ρ.real {x} * avgErr x :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hge x) measureReal_nonneg
    linarith
  · let den : ℝ := 2 * (K : ℝ) * (n : ℝ) * P
    have hden : 0 < den := by
      have hK1 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      positivity
    let Φ : X → ℝ := fun x ↦ (∑ u : Fin K, avgE u x) / den + avgErr x / (2 * ε)
    have hΦ_lt : (∑ x : X, ρ.real {x} * Φ x) < 1 := by
      have hsum_u : (∑ x : X, ρ.real {x} * ∑ u : Fin K, avgE u x) ≤ (K : ℝ) * ((n : ℝ) * P) := by
        calc
          (∑ x : X, ρ.real {x} * ∑ u : Fin K, avgE u x)
              = ∑ u : Fin K, ∑ x : X, ρ.real {x} * avgE u x := by
                simp_rw [Finset.mul_sum]
                exact Finset.sum_comm
          _ ≤ ∑ _u : Fin K, (n : ℝ) * P := Finset.sum_le_sum fun u _ ↦ hE_sum u
          _ = (K : ℝ) * ((n : ℝ) * P) := by simp
      calc
        (∑ x : X, ρ.real {x} * Φ x)
            = (∑ x : X, ρ.real {x} * ∑ u : Fin K, avgE u x) / den +
                (∑ x : X, ρ.real {x} * avgErr x) / (2 * ε) := by
              simp_rw [Φ, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
        _ < ((K : ℝ) * ((n : ℝ) * P)) / den + ε / (2 * ε) := by
              have hle : (∑ x : X, ρ.real {x} * ∑ u : Fin K, avgE u x) / den ≤
                  ((K : ℝ) * ((n : ℝ) * P)) / den := div_le_div_of_nonneg_right hsum_u hden.le
              have hlt : (∑ x : X, ρ.real {x} * avgErr x) / (2 * ε) < ε / (2 * ε) :=
                div_lt_div_of_pos_right hErr_lt (by positivity)
              linarith
        _ = 1 := by
              have h1 : ((K : ℝ) * ((n : ℝ) * P)) / den = 1 / 2 := by
                dsimp [den]
                field_simp [hden.ne']
              have h2 : ε / (2 * ε) = 1 / 2 := by field_simp [hε.ne']
              linarith
    have hex : ∃ x : X, Φ x < 1 := by
      by_contra hnot
      push Not at hnot
      have hge : 1 ≤ ∑ x : X, ρ.real {x} * Φ x := by
        calc
          1 = ∑ x : X, ρ.real {x} * 1 := by rw [← Finset.sum_mul, hsum1, one_mul]
          _ ≤ ∑ x : X, ρ.real {x} * Φ x :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hnot x) measureReal_nonneg
      linarith
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, fun u ↦ ?_, ?_⟩
    · have h1 : (∑ u' : Fin K, avgE u' x) / den < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (hErr_nn x) (by positivity))) hx
      have h2 : avgE u x ≤ ∑ u' : Fin K, avgE u' x :=
        Finset.single_le_sum (fun u' _ ↦ hE_nn u' x) (Finset.mem_univ u)
      exact h2.trans ((div_lt_one hden).mp h1).le
    · have h1 : avgErr x / (2 * ε) < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_left
          (div_nonneg (Finset.sum_nonneg fun u' _ ↦ hE_nn u' x) hden.le)) hx
      exact ((div_lt_one (by positivity)).mp h1).le

end Papers.arxiv_2601_11844
