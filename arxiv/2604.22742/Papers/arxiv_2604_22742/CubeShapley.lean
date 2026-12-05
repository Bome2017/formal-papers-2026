module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.InfluencePreservation
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cube and Shapley Influence Preservation (Section 3.1 & Section 3.3)

This module instantiates the general Influence Preservation Lemma for the `p`-biased and
Shapley distributions, formalizing Section 3 of Demian Banakh and Katzper Michno,
*Boolean PCSPs through the lens of Fourier Analysis* (`arXiv:2604.22742`):

* **Proposition 3.3** (`biased_isUniformlyReasonable`, `biased_isReasonable`): the `p`-biased
  distribution family `μ_p` is reasonable for every `p ∈ (0, 1)`, and uniformly reasonable over
  `p ∈ (λ, 1 - λ)` for every `λ ∈ (0, 1/2)`.
* **Theorem 3.4** (`cube_influence_preservation`): Cube Influence Preservation.
* **Proposition 3.5** (`shapley_isReasonable`): the Shapley distribution family `Φ` is
  reasonable.
* **Theorem 3.6** (`shapley_influence_preservation`): Shapley Influence Preservation.
* **Theorem 3.1** (`conditional_sv_preservation`, `[Lemma 4.4]{brakensiek2021conditional}`):
  influence preservation for monotone Boolean functions under the Shapley distribution.
-/

public section

open scoped BigOperators
open Finset Cslib.BitString MeasureTheory

namespace Papers.arxiv_2604_22742

private theorem weight_le_fin {n : ℕ} (x : Fin n → Bool) : weight x ≤ n := by
  simpa using weight_le x

private theorem card_weight_eq_fin (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => weight x = k).card = n.choose k := by
  classical
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => weight x = k).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin n => x i = true)
      (fun x hx => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hx).2⟩)
      (fun x₁ _ x₂ _ h => funext fun i => by
        have hi := Finset.ext_iff.1 h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)
      (fun S hS => ⟨fun i => decide (i ∈ S),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa [weight] using (Finset.mem_powersetCard.1 hS).2⟩,
        by ext i; simp⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem biasedDistFamily_weight_fun (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (biasedDistFamily p hp0 hp1).weight n = bernoulliWeight p :=
  funext fun x => biasedDistFamily_weight p hp0 hp1 n x

private theorem shapleyDistFamily_weight_fun (n : ℕ) :
    shapleyDistFamily.weight n = shapleyWeight :=
  funext fun x => shapleyDistFamily_weight n x

/-! ### Stirling and Gibbs inequalities for binomial coefficients -/

/-- Exact Stirling representation: `n! = stirlingSeq n * √(2 * n) * (n / e)^n` for `n ≥ 1`. -/
private theorem factorial_eq_stirlingSeq {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hpos1 : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hpos2 : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  simp only [Stirling.stirlingSeq]
  field_simp [hpos1.ne', hpos2.ne']

/-- Upper bound `stirlingSeq n ≤ exp 1 / √2` for all `n ≥ 1`. -/
private theorem stirlingSeq_le_exp_div_sqrt_two {n : ℕ} (hn : n ≠ 0) :
    Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rwa [Stirling.stirlingSeq_one] at hanti

/-- Gibbs' inequality: `p^k * (1 - p)^(n - k) ≤ (k / n)^k * ((n - k) / n)^(n - k)`
for `0 < p < 1` and `1 ≤ k ≤ n - 1` (`s.cube_and_shapley.tex:28`). -/
private theorem pow_mul_one_sub_pow_le_max {n k : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk0 : 0 < k) (hkn : k < n) :
    p ^ k * (1 - p) ^ (n - k) ≤
      ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_trans hk0 hkn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hkn_sum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hkn.le
  have hlog1 : Real.log (p / ((k : ℝ) / (n : ℝ))) ≤ p / ((k : ℝ) / (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
      (1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hcomb : (k : ℝ) * Real.log (p / ((k : ℝ) / (n : ℝ))) +
      ((n - k : ℕ) : ℝ) * Real.log ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ))) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlog1 hk_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlog2 hnk_pos.le
    have hcalc : (k : ℝ) * (p / ((k : ℝ) / (n : ℝ)) - 1) +
        ((n - k : ℕ) : ℝ) * ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ)) - 1) = 0 := by
      field_simp [hk_pos.ne', hnk_pos.ne', hn_pos.ne']
      linarith
    linarith
  have hlog_lhs : Real.log (p ^ k * (1 - p) ^ (n - k)) -
      Real.log (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) =
      (k : ℝ) * Real.log (p / ((k : ℝ) / (n : ℝ))) +
        ((n - k : ℕ) : ℝ) * Real.log ((1 - p) / (((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div hp0.ne' (by positivity), Real.log_div h1p.ne' (by positivity)]
    ring
  have hlog_le : Real.log (p ^ k * (1 - p) ^ (n - k)) ≤
      Real.log (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) := by
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog_le

/-- Universal constant lower bound on `C(n, k) / C(2n, 2k)` (`s.cube_and_shapley.tex:21-25`). -/
private theorem choose_div_choose_double_ge {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (4 * Real.sqrt Real.pi ^ 3 / Real.exp 1 ^ 3) *
        (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) ≤
      (n.choose k : ℝ) / ((2 * n).choose (2 * k) : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  have h2k0 : 2 * k ≠ 0 := by omega
  have hnk0 : n - k ≠ 0 := by omega
  have h2nk0 : 2 * n - 2 * k ≠ 0 := by omega
  have hsub_eq : 2 * n - 2 * k = 2 * (n - k) := by omega
  have hchoose1 : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hkn.le
    have hR : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast h
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]; linarith
  have hchoose2 : ((2 * n).choose (2 * k) : ℝ) =
      ((2 * n).factorial : ℝ) / (((2 * k).factorial : ℝ) * ((2 * n - 2 * k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * n)
    have hR : ((2 * n).choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) *
        ((2 * n - 2 * k).factorial : ℝ) = ((2 * n).factorial : ℝ) := by exact_mod_cast h
    have h1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * n - 2 * k).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]; linarith
  rw [hchoose1, hchoose2, hsub_eq]
  have hratio_eq :
      ((n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) /
        (((2 * n).factorial : ℝ) / (((2 * k).factorial : ℝ) * ((2 * (n - k)).factorial : ℝ))) =
      (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) * Stirling.stirlingSeq (2 * (n - k))) /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n)) *
      Real.sqrt 2 *
      (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) := by
    rw [factorial_eq_stirlingSeq hn0, factorial_eq_stirlingSeq hk0.ne',
      factorial_eq_stirlingSeq hnk0, factorial_eq_stirlingSeq h2n0,
      factorial_eq_stirlingSeq h2k0, factorial_eq_stirlingSeq (by omega : 2 * (n - k) ≠ 0)]
    have hsqrt_rel :
        Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) *
          Real.sqrt (2 * ((2 * (n - k) : ℕ) : ℝ)) =
        Real.sqrt 2 * (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
          Real.sqrt (2 * ((2 * n : ℕ) : ℝ))) := by
      have hsq : ∀ (a : ℝ), 0 ≤ a → Real.sqrt (2 * (2 * a)) = Real.sqrt 2 * Real.sqrt (2 * a) := by
        intro a ha
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rw [hsq (k : ℝ) (Nat.cast_nonneg _), hsq ((n - k : ℕ) : ℝ) (Nat.cast_nonneg _),
        hsq (n : ℝ) (Nat.cast_nonneg _)]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      ring
    have hpow_rel :
        ((n : ℝ) / Real.exp 1) ^ n * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) *
          (((2 * (n - k) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (n - k)) /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
          (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) =
        ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) := by
      have hsum_k : k + (n - k) = n := Nat.add_sub_of_le hkn.le
      have h2sum : 2 * k + 2 * (n - k) = 2 * n := by omega
      push_cast
      have h2_cancel : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * (n - k)) = (2 : ℝ) ^ (2 * n) := by
        rw [← pow_add, h2sum]
      have he_cancel : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
        rw [← pow_add, hsum_k]
      have he2_cancel : Real.exp 1 ^ (2 * k) * Real.exp 1 ^ (2 * (n - k)) =
          Real.exp 1 ^ (2 * n) := by
        rw [← pow_add, h2sum]
      have hsplit_pow (x : ℝ) (m : ℕ) : (2 * x / Real.exp 1) ^ (2 * m) =
          (2 : ℝ) ^ (2 * m) * x ^ m * x ^ m / Real.exp 1 ^ (2 * m) := by
        rw [div_pow, mul_pow, two_mul, pow_add]; ring
      rw [hsplit_pow (k : ℝ) k, hsplit_pow ((n - k : ℕ) : ℝ) (n - k),
        hsplit_pow (n : ℝ) n, div_pow, div_pow, div_pow, div_pow, div_pow]
      have hne_e : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hne_n : (n : ℝ) ≠ 0 := by positivity
      have hne_k : (k : ℝ) ≠ 0 := by positivity
      have hne_nk : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
      have hn_pow : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by rw [← pow_add, hsum_k]
      field_simp [hne_e, hne_n, hne_k, hne_nk]
      rw [← h2_cancel, ← he_cancel, ← he2_cancel, ← hn_pow]
      ring
    -- Finish algebraic rearrangement of the 6 Stirling factors.
    have hs_pos : ∀ m : ℕ, m ≠ 0 → 0 < Stirling.stirlingSeq m := fun m hm =>
      lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hm)
    have hst1 := (hs_pos n hn0).ne'
    have hst2 := (hs_pos k hk0.ne').ne'
    have hst3 := (hs_pos (n - k) hnk0).ne'
    have hst4 := (hs_pos (2 * n) h2n0).ne'
    have hst5 := (hs_pos (2 * k) h2k0).ne'
    have hst6 := (hs_pos (2 * (n - k)) (by omega)).ne'
    have hne_sqrt : Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
        Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) ≠ 0 := by positivity
    have hne_pow : ((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
        (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) ≠ 0 := by positivity
    have hrearr :
        (Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
          (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
            (Stirling.stirlingSeq (n - k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
              (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) /
        (Stirling.stirlingSeq (2 * n) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) *
            (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) /
          (Stirling.stirlingSeq (2 * k) * Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) *
              (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) *
            (Stirling.stirlingSeq (2 * (n - k)) * Real.sqrt (2 * ((2 * (n - k) : ℕ) : ℝ)) *
              (((2 * (n - k) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (n - k))))) =
        (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
            Stirling.stirlingSeq (2 * (n - k))) /
          (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n)) *
        ((Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) *
            Real.sqrt (2 * ((2 * (n - k) : ℕ) : ℝ))) /
          (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
            Real.sqrt (2 * ((2 * n : ℕ) : ℝ)))) *
        (((n : ℝ) / Real.exp 1) ^ n * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) *
            (((2 * (n - k) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (n - k)) /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
            (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n))) := by
      field_simp [hst1, hst2, hst3, hst4, hst5, hst6]
    rw [hrearr, hsqrt_rel, mul_div_cancel_right₀ _ hne_sqrt, hpow_rel]
  rw [hratio_eq]
  -- Lower bound the Stirling factor by `√π^3 / (e / √2)^3` and multiply by `√2`.
  have hst_lb : 4 * Real.sqrt Real.pi ^ 3 / Real.exp 1 ^ 3 ≤
      (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
          Stirling.stirlingSeq (2 * (n - k))) /
        (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) *
          Stirling.stirlingSeq (2 * n)) * Real.sqrt 2 := by
    have hnum : Real.sqrt Real.pi ^ 3 ≤
        Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
          Stirling.stirlingSeq (2 * (n - k)) := by
      have h1 := Stirling.sqrt_pi_le_stirlingSeq hn0
      have h2 := Stirling.sqrt_pi_le_stirlingSeq h2k0
      have h3 := Stirling.sqrt_pi_le_stirlingSeq (by omega : 2 * (n - k) ≠ 0)
      have hpi : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
      have h12 : Real.sqrt Real.pi * Real.sqrt Real.pi ≤
          Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) :=
        mul_le_mul h1 h2 hpi (le_trans hpi h1)
      calc Real.sqrt Real.pi ^ 3 = (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt Real.pi := by
            ring
        _ ≤ _ := mul_le_mul h12 h3 hpi (mul_nonneg (le_trans hpi h1) (le_trans hpi h2))
    have hden : Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) *
          Stirling.stirlingSeq (2 * n) ≤ (Real.exp 1 / Real.sqrt 2) ^ 3 := by
      have h1 := stirlingSeq_le_exp_div_sqrt_two hk0.ne'
      have h2 := stirlingSeq_le_exp_div_sqrt_two hnk0
      have h3 := stirlingSeq_le_exp_div_sqrt_two h2n0
      have hp1 : 0 ≤ Stirling.stirlingSeq k :=
        le_trans (Real.sqrt_nonneg _) (Stirling.sqrt_pi_le_stirlingSeq hk0.ne')
      have hp2 : 0 ≤ Stirling.stirlingSeq (n - k) :=
        le_trans (Real.sqrt_nonneg _) (Stirling.sqrt_pi_le_stirlingSeq hnk0)
      have hp3 : 0 ≤ Stirling.stirlingSeq (2 * n) :=
        le_trans (Real.sqrt_nonneg _) (Stirling.sqrt_pi_le_stirlingSeq h2n0)
      have h12 : Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) ≤
          (Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2) :=
        mul_le_mul h1 h2 hp2 (by positivity)
      calc Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (2 * n)
          ≤ ((Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2)) *
              (Real.exp 1 / Real.sqrt 2) := mul_le_mul h12 h3 hp3 (by positivity)
        _ = (Real.exp 1 / Real.sqrt 2) ^ 3 := by ring
    have hden_pos : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) *
        Stirling.stirlingSeq (2 * n) := by
      have h1 := lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos)
        (Stirling.sqrt_pi_le_stirlingSeq hk0.ne')
      have h2 := lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hnk0)
      have h3 := lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq h2n0)
      positivity
    have hdiv : Real.sqrt Real.pi ^ 3 / (Real.exp 1 / Real.sqrt 2) ^ 3 ≤
        (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * k) *
            Stirling.stirlingSeq (2 * (n - k))) /
          (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) *
            Stirling.stirlingSeq (2 * n)) :=
      div_le_div₀ (le_trans (pow_nonneg (Real.sqrt_nonneg _) 3) hnum) hnum hden_pos hden
    have heq4 : 4 * Real.sqrt Real.pi ^ 3 / Real.exp 1 ^ 3 =
        Real.sqrt Real.pi ^ 3 / (Real.exp 1 / Real.sqrt 2) ^ 3 * Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne_e : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hne_s2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      rw [div_pow, div_div_eq_mul_div]
      field_simp [hne_e, hne_s2]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
    rw [heq4]
    exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg 2)
  exact mul_le_mul_of_nonneg_right hst_lb (by positivity)

/-- Stirling upper bound: `C(n, k) * (k/n)^k * ((n-k)/n)^(n-k) ≤ (e / (π √2)) √(n / (2k(n-k)))`. -/
private theorem choose_mul_max_prob_le {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (n.choose k : ℝ) * (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) ≤
      (Real.exp 1 / (Real.pi * Real.sqrt 2)) *
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hnk0 : n - k ≠ 0 := by omega
  have hchoose : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hkn.le
    have hR : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast h
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]; linarith
  rw [hchoose, factorial_eq_stirlingSeq hn0, factorial_eq_stirlingSeq hk0.ne',
    factorial_eq_stirlingSeq hnk0]
  have hsum_k : k + (n - k) = n := Nat.add_sub_of_le hkn.le
  have he_eq : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by rw [← pow_add, hsum_k]
  have hn_eq : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by rw [← pow_add, hsum_k]
  have hpow_cancel :
      ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
      (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) = 1 := by
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    have hne_e : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hne_n : (n : ℝ) ≠ 0 := by positivity
    have hne_k : (k : ℝ) ≠ 0 := by positivity
    have hne_nk : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne_e, hne_n, hne_k, hne_nk]
    rw [← he_eq, ← hn_eq]
    ring
  have hsqrt_eq :
      Real.sqrt (2 * (n : ℝ)) / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ))) =
        Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    have hne_k : (k : ℝ) ≠ 0 := by positivity
    have hne_nk : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne_k, hne_nk]
  have hst_ub :
      Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) ≤
        Real.exp 1 / (Real.pi * Real.sqrt 2) := by
    have h1 := stirlingSeq_le_exp_div_sqrt_two hn0
    have h2 := Stirling.sqrt_pi_le_stirlingSeq hk0.ne'
    have h3 := Stirling.sqrt_pi_le_stirlingSeq hnk0
    have hden : Real.pi ≤ Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) := by
      calc Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
            (Real.mul_self_sqrt Real.pi_pos.le).symm
        _ ≤ _ := mul_le_mul h2 h3 (Real.sqrt_nonneg _)
            (le_trans (Real.sqrt_nonneg _) h2)
    have hdiv := div_le_div₀ (by positivity) h1 Real.pi_pos hden
    rwa [div_div, mul_comm (Real.sqrt 2)] at hdiv
  have hrearr :
      (Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
        (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
          (Stirling.stirlingSeq (n - k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) *
        (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
      (Real.sqrt (2 * (n : ℝ)) / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)))) *
      (((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
        (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))) := by
    ring
  rw [hrearr, hpow_cancel, mul_one, hsqrt_eq]
  exact mul_le_mul_of_nonneg_right hst_ub (Real.sqrt_nonneg _)

/-- Variance of Hamming weight under `μ_{p, n}` is `n p (1 - p) ≤ n / 4` (for Chebyshev tail). -/
private theorem biased_weight_var_le {n : ℕ} {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    bernoulliAverage p (fun x : Fin n → Bool => ((weight x : ℝ) - (n : ℝ) * p) ^ 2) ≤
      (n : ℝ) / 4 := by
  have hw_eq (x : Fin n → Bool) :
      (weight x : ℝ) - (n : ℝ) * p = ∑ i : Fin n, (bitVal ℝ (x i) - p) := by
    have h1 : (weight x : ℝ) = ∑ i : Fin n, bitVal ℝ (x i) := by
      simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp [bitVal]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hw_eq, sq, Finset.sum_mul, Finset.mul_sum]
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_sum]
  have hsingle (i : Fin n) :
      bernoulliAverage p (fun x : Fin n → Bool => (bitVal ℝ (x i) - p) * (bitVal ℝ (x i) - p)) =
        p * (1 - p) := by
    have hconst : (fun x : Fin n → Bool => (bitVal ℝ (x i) - p) * (bitVal ℝ (x i) - p)) =
        fun x => ∏ j : Fin n, if j = i then (bitVal ℝ (x j) - p) * (bitVal ℝ (x j) - p) else 1 := by
      funext x; rw [Finset.prod_ite_eq' Finset.univ i]; simp
    rw [hconst, bernoulliAverage_prod
      (g := fun j b => if j = i then (bitVal ℝ b - p) * (bitVal ℝ b - p) else 1)]
    rw [Finset.prod_eq_single i]
    · simp only [↓reduceIte, bitVal, Bool.false_eq_true]; ring
    · intro j _ hne; simp only [hne, ↓reduceIte]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcross (i j : Fin n) (hij : i ≠ j) :
      bernoulliAverage p
        (fun x : Fin n → Bool => (bitVal ℝ (x i) - p) * (bitVal ℝ (x j) - p)) = 0 := by
    have hprod : (fun x : Fin n → Bool => (bitVal ℝ (x i) - p) * (bitVal ℝ (x j) - p)) =
        fun x => ∏ r : Fin n, if r = i then bitVal ℝ (x r) - p
          else if r = j then bitVal ℝ (x r) - p else 1 := by
      funext x
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [↓reduceIte, hij.symm]
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
          (if r = i then bitVal ℝ (x r) - p else if r = j then bitVal ℝ (x r) - p else 1) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have h1 : r ≠ j := Finset.ne_of_mem_erase hr
        have h2 : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
        simp [h1, h2]
      rw [hrest, mul_one]
    rw [hprod, bernoulliAverage_prod
      (g := fun r b => if r = i then bitVal ℝ b - p else if r = j then bitVal ℝ b - p else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte, bitVal, Bool.false_eq_true]; ring
  have hdiag : ∑ i : Fin n, ∑ j : Fin n,
      bernoulliAverage p (fun x : Fin n → Bool => (bitVal ℝ (x i) - p) * (bitVal ℝ (x j) - p)) =
      (n : ℝ) * (p * (1 - p)) := by
    have heach (i : Fin n) :
        ∑ j : Fin n, bernoulliAverage p
            (fun x : Fin n → Bool => (bitVal ℝ (x i) - p) * (bitVal ℝ (x j) - p)) =
          p * (1 - p) := by
      rw [Finset.sum_eq_single i]
      · exact hsingle i
      · intro j _ hji; exact hcross i j hji.symm
      · intro h; exact absurd (Finset.mem_univ i) h
    simp [heach]
  rw [hdiag]
  have hp14 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have := mul_le_mul_of_nonneg_left hp14 (Nat.cast_nonneg n)
  linarith

/-! ### Proposition 3.3 and Theorem 3.4: Biased distributions and Cube Influence Preservation -/

/-- Uniform version of **Proposition 3.3** (`s.cube_and_shapley.tex:5-37`):
the family `{μ_p : p ∈ (λ, 1 - λ)}` is uniformly reasonable for every `λ ∈ (0, 1 / 2)`. -/
theorem biased_isUniformlyReasonable {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    IsUniformlyReasonable
      {p : {q : ℝ // 0 ≤ q ∧ q ≤ 1} | lam < p.1 ∧ p.1 < 1 - lam}
      (fun p => biasedDistFamily p.1 p.2.1 p.2.2) := by
  classical
  refine ⟨fun p _ n x y hxy => ?_, ?_, ?_⟩
  · simp only [biasedDistFamily_weight, bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin, hxy]
  · -- Universal pull-back compatibility constant `C = min 1 (4 * (√π)^3 / e^3)`.
    let C : ℝ := min 1 (4 * Real.sqrt Real.pi ^ 3 / Real.exp 1 ^ 3)
    have hC_pos : 0 < C := by
      refine lt_min zero_lt_one ?_
      have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
      positivity
    refine ⟨C, hC_pos, fun p hp n hn x hx_even => ?_⟩
    obtain ⟨k, hk_eq⟩ := hx_even
    have hx_wt : weight x = 2 * k := by omega
    have hk_le : k ≤ n := by have := weight_le_fin x; omega
    -- Construct a witness `y : Fin n → Bool` of weight `k`.
    let y : Fin n → Bool := fun i => decide (i.1 < k)
    have hy_wt : weight y = k := by
      have : (Finset.univ.filter fun i : Fin n => decide (i.1 < k) = true) =
          Finset.univ.filter fun i : Fin n => i.1 < k := by ext i; simp
      rw [weight, this]
      trans (Finset.univ : Finset (Fin k)).card
      · exact Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk_le⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      · simp
    have hsym : (biasedDistFamily p.1 p.2.1 p.2.2).IsSymmetric := fun u v huv => by
      simp only [biasedDistFamily_weight, bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin, huv]
    rw [pullbackDist_symmetric_eq hsym hn hx_wt hy_wt]
    simp only [biasedDistFamily_weight, bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin,
      hx_wt, hy_wt]
    have hp0 : 0 < p.1 := lt_trans hlam0 hp.1
    have hp1 : p.1 < 1 := lt_trans hp.2 (by linarith)
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · -- `k = 0`: `(1 - p)^n ≥ C * (1 - p)^{2n}`.
      simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, div_one, pow_zero,
        one_mul, Nat.sub_zero]
      have h1 : (1 - p.1) ^ (2 * n) ≤ (1 - p.1) ^ n := by
        rw [two_mul, pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
      have hC1 : C ≤ 1 := min_le_left _ _
      nlinarith [pow_nonneg (sub_nonneg.2 hp1.le) n]
    · rcases eq_or_lt_of_le hk_le with hkn_eq | hkn
      · -- `k = n`: `p^n ≥ C * p^{2n}`.
        subst hkn_eq
        simp only [Nat.choose_self, Nat.cast_one, mul_one, div_one, Nat.sub_self, pow_zero]
        have h1 : p.1 ^ (2 * k) ≤ p.1 ^ k := by
          rw [two_mul, pow_add]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp0.le hp1.le)
        have hC1 : C ≤ 1 := min_le_left _ _
        nlinarith [pow_nonneg hp0.le k]
      · -- `1 ≤ k ≤ n - 1`: combine Gibbs + Stirling.
        have hgibbs := pow_mul_one_sub_pow_le_max hp0 hp1 hk0 hkn
        have hstir := choose_div_choose_double_ge hk0 hkn
        have hC_le : C ≤ 4 * Real.sqrt Real.pi ^ 3 / Real.exp 1 ^ 3 := min_le_right _ _
        have hsplit : p.1 ^ (2 * k) * (1 - p.1) ^ (2 * n - 2 * k) =
            (p.1 ^ k * (1 - p.1) ^ (n - k)) * (p.1 ^ k * (1 - p.1) ^ (n - k)) := by
          have h2k : 2 * k = k + k := by omega
          have hsub : 2 * n - 2 * k = (n - k) + (n - k) := by omega
          rw [hsub, h2k, pow_add, pow_add]; ring
        rw [hsplit, mul_div_assoc]
        have hle_ratio : C * (p.1 ^ k * (1 - p.1) ^ (n - k)) ≤
            (n.choose k : ℝ) / ((2 * n).choose (2 * k) : ℝ) := by
          calc C * (p.1 ^ k * (1 - p.1) ^ (n - k))
              ≤ (4 * Real.sqrt Real.pi ^ 3 / Real.exp 1 ^ 3) *
                  (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) :=
                mul_le_mul hC_le hgibbs (by positivity) (by positivity)
            _ ≤ _ := hstir
        calc C * ((p.1 ^ k * (1 - p.1) ^ (n - k)) * (p.1 ^ k * (1 - p.1) ^ (n - k)))
            = (p.1 ^ k * (1 - p.1) ^ (n - k)) * (C * (p.1 ^ k * (1 - p.1) ^ (n - k))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hle_ratio (by positivity)
  · -- Uniform `ε`-reasonable parameters: `α = 0, β = 1, lam' = lam / 2` (Chebyshev + Stirling).
    intro ε hε
    let lam' := lam / 2
    have hlam'_pos : 0 < lam' := by positivity
    have hlam'_lt1 : lam' < 1 := by dsimp only [lam']; linarith
    let N1 : ℕ := Nat.ceil (2 / (lam ^ 2 * ε)) + 2
    let N2 : ℕ := Nat.ceil ((Real.exp 1 / (Real.pi * lam * ε)) ^ 2) + 2
    let N : ℕ := max N1 N2
    refine ⟨0, 1, lam', N, fun p hp => ?_⟩
    have hp0 : 0 < p.1 := lt_trans hlam0 hp.1
    have hp1 : p.1 < 1 := lt_trans hp.2 (by linarith)
    refine ⟨le_rfl, zero_le_one, le_rfl, hlam'_pos, hlam'_lt1, by omega, fun n hn => ?_⟩
    have hn_pos : 0 < n := by omega
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Mass in `[0, n]` is `1 ≥ 1 - ε`.
      have huniv : (Finset.univ.filter fun x : Fin n → Bool =>
          (0 : ℝ) * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ (1 : ℝ) * (n : ℝ)) =
          Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, one_mul,
          Nat.cast_nonneg, iff_true]
        exact_mod_cast weight_le_fin x
      rw [huniv, DistFamily.prob_eq_sum, (biasedDistFamily p.1 p.2.1 p.2.2).sum_eq_one n hn_pos]
      linarith
    · -- Flatness: `μ_{p, n}(|x| = k) < ε`.
      intro k
      by_cases hkn : k ≤ n
      swap
      · have hemp : (Finset.univ.filter fun x : Fin n → Bool => weight x = k) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; have := weight_le_fin x; omega
        rw [hemp, DistFamily.prob_eq_sum, Finset.sum_empty]
        exact hε
      by_cases hmid : (lam / 2) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 - lam / 2) * (n : ℝ)
      · -- Middle range: Gibbs + Stirling give `≤ (e / (π * lam)) / √n < ε`.
        have hk0 : 0 < k := by
          have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hmid.1
          exact_mod_cast this
        have hk_lt : k < n := by
          have : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hmid.2 (by nlinarith)
          exact_mod_cast this
        have hprob_eq : (biasedDistFamily p.1 p.2.1 p.2.2).prob
            (Finset.univ.filter fun x : Fin n → Bool => weight x = k) =
            (n.choose k : ℝ) * (p.1 ^ k * (1 - p.1) ^ (n - k)) := by
          simp only [DistFamily.prob_eq_sum, biasedDistFamily_weight]
          have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => weight x = k),
              bernoulliWeight p.1 x = p.1 ^ k * (1 - p.1) ^ (n - k) := by
            intro x hx
            rw [bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin, (Finset.mem_filter.1 hx).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_weight_eq_fin]
        rw [hprob_eq]
        have hstep1 := mul_le_mul_of_nonneg_left (pow_mul_one_sub_pow_le_max hp0 hp1 hk0 hk_lt)
          (Nat.cast_nonneg (n.choose k))
        have hstep2 := choose_mul_max_prob_le hk0 hk_lt
        have hnk_pos : 0 < n - k := by omega
        have hnk_ge : (lam / 2) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hkn]; nlinarith [hmid.2]
        have hden_ge : 2 * ((lam / 2) * (n : ℝ)) * ((lam / 2) * (n : ℝ)) ≤
            2 * (k : ℝ) * ((n - k : ℕ) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid.1 zero_le_two) hnk_ge
            (by positivity) (by positivity)
        have hrad : (n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) ≤
            2 / (lam ^ 2 * (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hsqrt_le : Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) ≤
            Real.sqrt 2 / (lam * Real.sqrt (n : ℝ)) := by
          have h1 := Real.sqrt_le_sqrt hrad
          have h2 : Real.sqrt (2 / (lam ^ 2 * (n : ℝ))) =
              Real.sqrt 2 / (lam * Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hlam0.le]
          rwa [h2] at h1
        have hbound : (Real.exp 1 / (Real.pi * Real.sqrt 2)) *
              Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) ≤
            (Real.exp 1 / (Real.pi * lam)) / Real.sqrt (n : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity :
            0 ≤ Real.exp 1 / (Real.pi * Real.sqrt 2))
          have heq : (Real.exp 1 / (Real.pi * Real.sqrt 2)) *
              (Real.sqrt 2 / (lam * Real.sqrt (n : ℝ))) =
              (Real.exp 1 / (Real.pi * lam)) / Real.sqrt (n : ℝ) := by
            have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_posR).ne'
            field_simp [hs2, hpi, hlam0.ne', hsn]
          rwa [heq] at h1
        have hlt_eps : (Real.exp 1 / (Real.pi * lam)) / Real.sqrt (n : ℝ) < ε := by
          have hn_gt : (Real.exp 1 / (Real.pi * lam * ε)) ^ 2 < (n : ℝ) := by
            have hceil : (Real.exp 1 / (Real.pi * lam * ε)) ^ 2 ≤
                (Nat.ceil ((Real.exp 1 / (Real.pi * lam * ε)) ^ 2) : ℝ) := Nat.le_ceil _
            have hle : Nat.ceil ((Real.exp 1 / (Real.pi * lam * ε)) ^ 2) + 2 ≤ n := by omega
            have hleR : (Nat.ceil ((Real.exp 1 / (Real.pi * lam * ε)) ^ 2) : ℝ) + 2 ≤ (n : ℝ) := by
              exact_mod_cast hle
            linarith
          have hsq : Real.exp 1 / (Real.pi * lam * ε) < Real.sqrt (n : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp 1 / (Real.pi * lam * ε))]
            exact Real.sqrt_lt_sqrt (by positivity) hn_gt
          rw [div_lt_iff₀ (Real.sqrt_pos.2 hn_posR)]
          have hmul := (div_lt_iff₀ hε).1 (by
            have : Real.exp 1 / (Real.pi * lam) / ε = Real.exp 1 / (Real.pi * lam * ε) := by
              rw [div_div]
            rw [this]; exact hsq)
          linarith
        exact lt_of_le_of_lt (hstep1.trans (hstep2.trans hbound)) hlt_eps
      · -- Tail range: `|(k : ℝ) - n * p| ≥ (lam / 2) * n`, Chebyshev gives `≤ 1/(lam^2 n) < ε`.
        have hdev : (lam / 2) * (n : ℝ) ≤ |(k : ℝ) - (n : ℝ) * p.1| := by
          rw [not_and_or] at hmid
          rcases hmid with hlow | hhigh
          · push Not at hlow
            have h1 : (n : ℝ) * p.1 - (k : ℝ) ≥ (lam / 2) * (n : ℝ) := by nlinarith [hp.1]
            rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at hhigh
            have h1 : (k : ℝ) - (n : ℝ) * p.1 ≥ (lam / 2) * (n : ℝ) := by nlinarith [hp.2]
            rw [abs_of_nonneg (by nlinarith [h1])]; linarith
        have hsq_dev : ((lam / 2) * (n : ℝ)) ^ 2 ≤ ((k : ℝ) - (n : ℝ) * p.1) ^ 2 := by
          rw [← sq_abs ((k : ℝ) - (n : ℝ) * p.1)]
          exact pow_le_pow_left₀ (by positivity) hdev 2
        have hmarkov : ((lam / 2) * (n : ℝ)) ^ 2 *
              (biasedDistFamily p.1 p.2.1 p.2.2).prob
                (Finset.univ.filter fun x : Fin n → Bool => weight x = k) ≤ (n : ℝ) / 4 := by
          calc ((lam / 2) * (n : ℝ)) ^ 2 *
                (biasedDistFamily p.1 p.2.1 p.2.2).prob
                  (Finset.univ.filter fun x : Fin n → Bool => weight x = k)
              = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => weight x = k),
                  bernoulliWeight p.1 x * ((lam / 2) * (n : ℝ)) ^ 2 := by
                simp only [DistFamily.prob_eq_sum, biasedDistFamily_weight, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
            _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => weight x = k),
                  bernoulliWeight p.1 x * ((weight x : ℝ) - (n : ℝ) * p.1) ^ 2 := by
                refine Finset.sum_le_sum fun x hx => ?_
                rw [(Finset.mem_filter.1 hx).2]
                exact mul_le_mul_of_nonneg_left hsq_dev (bernoulliWeight_nonneg p.2.1 p.2.2 x)
            _ ≤ bernoulliAverage p.1
                  (fun x : Fin n → Bool => ((weight x : ℝ) - (n : ℝ) * p.1) ^ 2) :=
                Finset.sum_le_univ_sum_of_nonneg fun x =>
                  mul_nonneg (bernoulliWeight_nonneg p.2.1 p.2.2 x) (sq_nonneg _)
            _ ≤ (n : ℝ) / 4 := biased_weight_var_le p.2.1 p.2.2
        have hn_gt : 2 / (lam ^ 2 * ε) < (n : ℝ) := by
          have hceil : 2 / (lam ^ 2 * ε) ≤ (Nat.ceil (2 / (lam ^ 2 * ε)) : ℝ) := Nat.le_ceil _
          have hle : Nat.ceil (2 / (lam ^ 2 * ε)) + 2 ≤ n := by omega
          have hleR : (Nat.ceil (2 / (lam ^ 2 * ε)) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hle
          linarith
        have hlt_eps : 1 / (lam ^ 2 * (n : ℝ)) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ (by positivity : 0 < lam ^ 2 * ε)).1 hn_gt
          nlinarith
        have hprob_le : (biasedDistFamily p.1 p.2.1 p.2.2).prob
            (Finset.univ.filter fun x : Fin n → Bool => weight x = k) ≤
            1 / (lam ^ 2 * (n : ℝ)) := by
          have hpos : 0 < ((lam / 2) * (n : ℝ)) ^ 2 := by positivity
          have h1 := (le_div_iff₀' hpos).2 hmarkov
          have heq : (n : ℝ) / 4 / ((lam / 2) * (n : ℝ)) ^ 2 = 1 / (lam ^ 2 * (n : ℝ)) := by
            field_simp [hlam0.ne', hn_posR.ne']; ring
          rwa [heq] at h1
        exact lt_of_le_of_lt hprob_le hlt_eps
    · -- Smoothness: ratio is `p / (1 - p)` or `(1 - p) / p`, strictly inside `(lam / 2, 2 / lam)`.
      intro x x' _ _ hstep
      simp only [biasedDistFamily_weight, bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin]
      have hw_pos : 0 < p.1 ^ weight x * (1 - p.1) ^ (n - weight x) := by positivity
      have hr1 : lam' < p.1 / (1 - p.1) := by
        rw [lt_div_iff₀ (sub_pos.2 hp1)]; dsimp only [lam']; nlinarith [hp.1]
      have hr2 : p.1 / (1 - p.1) < lam'⁻¹ := by
        rw [div_lt_iff₀ (sub_pos.2 hp1)]
        have h1 : lam' * (1 - p.1) < 1 - p.1 := by nlinarith [hp1]
        have hinv : 1 < lam'⁻¹ * lam := by
          have : lam'⁻¹ * lam = 2 := by dsimp only [lam']; field_simp
          linarith
        nlinarith [hp.2]
      have hr3 : lam' < (1 - p.1) / p.1 := by
        rw [lt_div_iff₀ hp0]; dsimp only [lam']; nlinarith [hp.2]
      have hr4 : (1 - p.1) / p.1 < lam'⁻¹ := by
        rw [div_lt_iff₀ hp0]
        have : lam'⁻¹ * lam = 2 := by dsimp only [lam']; field_simp
        nlinarith [hp.1]
      rcases hstep with hup | hdn
      · have hle : weight x + 1 ≤ n := by rw [← hup]; exact weight_le_fin x'
        have heq : p.1 ^ weight x' * (1 - p.1) ^ (n - weight x') =
            (p.1 / (1 - p.1)) * (p.1 ^ weight x * (1 - p.1) ^ (n - weight x)) := by
          have hsub : n - weight x = (n - weight x') + 1 := by omega
          rw [hsub, pow_succ, hup, pow_succ]
          have hne : 1 - p.1 ≠ 0 := (sub_pos.2 hp1).ne'
          field_simp [hne]
        rw [heq]
        exact ⟨mul_lt_mul_of_pos_right hr1 hw_pos, mul_lt_mul_of_pos_right hr2 hw_pos⟩
      · have hle : weight x ≤ n := weight_le_fin x
        have heq : p.1 ^ weight x' * (1 - p.1) ^ (n - weight x') =
            ((1 - p.1) / p.1) * (p.1 ^ weight x * (1 - p.1) ^ (n - weight x)) := by
          have hsub : n - weight x' = (n - weight x) + 1 := by omega
          rw [hsub, pow_succ, ← hdn, pow_succ]
          field_simp [hp0.ne']
        rw [heq]
        exact ⟨mul_lt_mul_of_pos_right hr3 hw_pos, mul_lt_mul_of_pos_right hr4 hw_pos⟩
    · -- Consistency up: ratio is `1 - p ∈ (lam', 1 / lam')`.
      intro x y _ _ hwy
      simp only [biasedDistFamily_weight, bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin, hwy]
      have hw_pos : 0 < p.1 ^ weight x * (1 - p.1) ^ (n - weight x) := by positivity
      have hsub : n + 1 - weight x = (n - weight x) + 1 := by
        have := weight_le_fin x; omega
      rw [hsub, pow_succ]
      have heq : p.1 ^ weight x * ((1 - p.1) ^ (n - weight x) * (1 - p.1)) =
          (1 - p.1) * (p.1 ^ weight x * (1 - p.1) ^ (n - weight x)) := by ring
      rw [heq]
      have hlo : lam' < 1 - p.1 := by dsimp only [lam']; linarith [hp.2]
      have hhi : 1 - p.1 < lam'⁻¹ :=
        lt_trans (by linarith) (one_lt_inv_iff₀.2 ⟨hlam'_pos, hlam'_lt1⟩)
      exact ⟨mul_lt_mul_of_pos_right hlo hw_pos, mul_lt_mul_of_pos_right hhi hw_pos⟩
    · -- Consistency down: ratio is `(1 - p)⁻¹ ∈ (lam', 1 / lam')`.
      intro x y _ _ hwy
      simp only [biasedDistFamily_weight, bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin, hwy]
      have hw_pos : 0 < p.1 ^ weight x * (1 - p.1) ^ (n - weight x) := by positivity
      have hle : weight x ≤ n - 1 := by rw [← hwy]; exact weight_le_fin y
      have hsub : n - weight x = (n - 1 - weight x) + 1 := by omega
      have heq : p.1 ^ weight x * (1 - p.1) ^ (n - 1 - weight x) =
          (1 - p.1)⁻¹ * (p.1 ^ weight x * (1 - p.1) ^ (n - weight x)) := by
        rw [hsub, pow_succ]
        have hne : 1 - p.1 ≠ 0 := (sub_pos.2 hp1).ne'
        field_simp [hne]
      rw [heq]
      have hlo : lam' < (1 - p.1)⁻¹ :=
        lt_trans hlam'_lt1 (one_lt_inv_iff₀.2 ⟨sub_pos.2 hp1, by linarith⟩)
      have hhi : (1 - p.1)⁻¹ < lam'⁻¹ := by
        rw [inv_lt_inv₀ (sub_pos.2 hp1) hlam'_pos]; dsimp only [lam']; linarith [hp.2]
      exact ⟨mul_lt_mul_of_pos_right hlo hw_pos, mul_lt_mul_of_pos_right hhi hw_pos⟩

/-- **Proposition 3.3** (`s.cube_and_shapley.tex:5-7`):
`μ_p` is reasonable for every `p ∈ (0, 1)`. -/
theorem biased_isReasonable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsReasonable (biasedDistFamily p hp0.le hp1.le) := by
  let lam := min (p / 2) ((1 - p) / 2)
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 / 2 := by
    have : lam ≤ p / 2 := min_le_left _ _
    have : lam ≤ (1 - p) / 2 := min_le_right _ _
    linarith
  have hU := biased_isUniformlyReasonable hlam0 hlam1
  let psub : {q : ℝ // 0 ≤ q ∧ q ≤ 1} := ⟨p, hp0.le, hp1.le⟩
  have hmem : psub ∈ {q : {r : ℝ // 0 ≤ r ∧ r ≤ 1} | lam < q.1 ∧ q.1 < 1 - lam} := by
    have h1 : lam ≤ p / 2 := min_le_left _ _
    have h2 : lam ≤ (1 - p) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  refine ⟨hU.1 psub hmem, ?_, ?_⟩
  · obtain ⟨C, hC, hPB⟩ := hU.2.1
    exact ⟨C, hC, hPB psub hmem⟩
  · intro ε hε
    obtain ⟨α, β, lam', N, hP⟩ := hU.2.2 ε hε
    exact ⟨α, β, lam', N, hP psub hmem⟩

/-- **Theorem 3.4** (*Cube Influence Preservation*, `s.cube_and_shapley.tex:38-44`):
for any `λ ∈ (0, 1 / 2)` and `δ > 0`, coordinate influence `≥ δ` is preserved with constant
probability under random 2-to-1 minors uniformly over `p ∈ (λ, 1 - λ)`. -/
theorem cube_influence_preservation {lam δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hδ : 0 < δ) :
    ∃ (N : ℕ) (γ τ : ℝ), 0 < γ ∧ 0 < τ ∧
      ∀ {p : ℝ}, lam < p → p < 1 - lam → ∀ (n : ℕ), N ≤ 2 * n →
        ∀ (f : (Fin (2 * n) → Bool) → Bool),
          biasedTotalInfluence p (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) →
          ∀ i : Fin (2 * n), δ ≤ biasedInfluence p (boolReal f) i →
            τ ≤ (((twoToOneMaps n).filter fun π =>
              τ ≤ biasedInfluence p (boolReal (minor f π)) (π i)).card : ℝ) /
              ((twoToOneMaps n).card : ℝ) := by
  obtain ⟨N, γ, τ, hγ, hτ, hmain⟩ :=
    uniform_influence_preservation_lemma (biased_isUniformlyReasonable hlam0 hlam1) hδ
  refine ⟨N, γ, τ, hγ, hτ, fun {p} hp1 hp2 n hn f hI i hi => ?_⟩
  have hp0 : 0 ≤ p := (lt_trans hlam0 hp1).le
  have hp1' : p ≤ 1 := (lt_trans hp2 (by linarith)).le
  have hres := hmain ⟨p, hp0, hp1'⟩ ⟨hp1, hp2⟩ n hn f
  simp only [biasedDistFamily_weight_fun] at hres
  exact hres hI i hi

/-! ### Proposition 3.5, Theorem 3.6, and Theorem 3.1: Shapley Influence Preservation -/

/-- **Proposition 3.5** (`s.cube_and_shapley.tex:48-75`):
the Shapley distribution family `Φ` is reasonable. -/
theorem shapley_isReasonable : IsReasonable shapleyDistFamily := by
  classical
  refine ⟨fun {n} x y hxy => ?_, ?_, ?_⟩
  · simp only [shapleyDistFamily_weight, shapleyWeight_eq, hxy]
  · -- Pull-back compatibility (`C = 1`): `PB^Φ_{2n}(z) = ((2n + 1)/(n + 1)) Φ_{2n}(z) ≥ Φ_{2n}(z)`.
    refine ⟨1, one_pos, fun n hn x hx_even => ?_⟩
    obtain ⟨k, hk_eq⟩ := hx_even
    have hx_wt : weight x = 2 * k := by omega
    have hk_le : k ≤ n := by have := weight_le_fin x; omega
    let y : Fin n → Bool := fun i => decide (i.1 < k)
    have hy_wt : weight y = k := by
      have : (Finset.univ.filter fun i : Fin n => decide (i.1 < k) = true) =
          Finset.univ.filter fun i : Fin n => i.1 < k := by ext i; simp
      rw [weight, this]
      trans (Finset.univ : Finset (Fin k)).card
      · exact Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk_le⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      · simp
    have hsym : shapleyDistFamily.IsSymmetric := fun u v huv => by
      simp only [shapleyDistFamily_weight, shapleyWeight_eq, huv]
    rw [pullbackDist_symmetric_eq hsym hn hx_wt hy_wt, one_mul]
    simp only [shapleyDistFamily_weight, shapleyWeight_eq, Fintype.card_fin, hx_wt, hy_wt]
    have hc1 : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_le
    have hc2 : (0 : ℝ) < ((2 * n).choose (2 * k) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 * k ≤ 2 * n)
    have hcancel : (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ * (n.choose k : ℝ) /
        ((2 * n).choose (2 * k) : ℝ) = (((n + 1) * (2 * n).choose (2 * k) : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hc1.ne', hc2.ne']
    have hp1 : (0 : ℝ) < (((n + 1) * (2 * n).choose (2 * k) : ℕ) : ℝ) := by
      push_cast; positivity
    have hp2 : (0 : ℝ) < (((2 * n + 1) * (2 * n).choose (2 * k) : ℕ) : ℝ) := by
      push_cast; positivity
    rw [hcancel, ge_iff_le, inv_le_inv₀ hp2 hp1]
    have hnat : (n + 1) * (2 * n).choose (2 * k) ≤ (2 * n + 1) * (2 * n).choose (2 * k) :=
      Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast hnat
  · -- `ε`-reasonable parameters for `Φ`: `ε' = min ε (1 / 2)`, `α = ε' / 4`, `β = 1 - ε' / 4`.
    intro ε hε
    let ε' : ℝ := min ε (1 / 2)
    have hε'0 : 0 < ε' := lt_min hε (by norm_num)
    have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
    have hε'_le : ε' ≤ ε := min_le_left _ _
    let α : ℝ := ε' / 4
    let β : ℝ := 1 - ε' / 4
    let lam : ℝ := ε' / 8
    let N : ℕ := Nat.ceil (16 / ε') + 4
    refine ⟨α, β, lam, N, by positivity, by dsimp only [α, β]; linarith,
      by dsimp only [β]; linarith,
      by positivity, by dsimp only [lam]; linarith, by omega, fun n hn => ?_⟩
    have hn_ge : 16 / ε' < (n : ℝ) := by
      have hceil : 16 / ε' ≤ (Nat.ceil (16 / ε') : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (16 / ε') + 4 ≤ n := by omega
      have hleR : (Nat.ceil (16 / ε') : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    have hlayer (k : ℕ) (hk : k ≤ n) :
        shapleyDistFamily.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k) =
          ((n + 1 : ℕ) : ℝ)⁻¹ := by
      simp only [DistFamily.prob_eq_sum, shapleyDistFamily_weight]
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => weight x = k),
          shapleyWeight x = (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
        intro x hx; simp [shapleyWeight_eq, (Finset.mem_filter.1 hx).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_weight_eq_fin]
      have hc : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
      push_cast; field_simp [hc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Mass in `[α n, β n]` is `≥ 1 - ε`.
      let badLow := Finset.range (Nat.floor (α * (n : ℝ)) + 1)
      let badHigh := Finset.Icc (Nat.ceil (β * (n : ℝ))) n
      have hcompl_sub : Finset.univ \ (Finset.univ.filter fun x : Fin n → Bool =>
          α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ)) ⊆
          (badLow ∪ badHigh).biUnion fun k =>
            Finset.univ.filter fun x : Fin n → Bool => weight x = k := by
        intro x hx
        rw [Finset.mem_biUnion]
        refine ⟨weight x, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and_or] at hx
        rcases hx.2 with h1 | h2
        · exact False.elim (h1 (Finset.mem_univ x))
        · rw [not_and_or] at h2
          rw [Finset.mem_union]
          rcases h2 with hlo | hhi
          · left; push Not at hlo
            rw [Finset.mem_range]
            have : weight x ≤ Nat.floor (α * (n : ℝ)) := Nat.le_floor hlo.le
            omega
          · right; push Not at hhi
            rw [Finset.mem_Icc]
            exact ⟨Nat.ceil_le.2 hhi.le, weight_le_fin x⟩
      have hbad_le : shapleyDistFamily.prob
          (Finset.univ \ (Finset.univ.filter fun x : Fin n → Bool =>
          α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ))) ≤
          (((badLow ∪ badHigh).card : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have hbi_le : shapleyDistFamily.prob ((badLow ∪ badHigh).biUnion fun k =>
            Finset.univ.filter fun x : Fin n → Bool => weight x = k) ≤
            ∑ k ∈ badLow ∪ badHigh,
              shapleyDistFamily.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k) := by
          rw [DistFamily.prob_eq_sum, Finset.sum_biUnion]
          · rfl
          · intro k₁ _ k₂ _ hne
            refine Finset.disjoint_left.2 fun x hx1 hx2 => hne ?_
            exact (Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2
        calc _ ≤ ∑ k ∈ badLow ∪ badHigh,
                shapleyDistFamily.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k) :=
              (shapleyDistFamily.prob_mono hcompl_sub).trans hbi_le
          _ ≤ ∑ _k ∈ badLow ∪ badHigh, ((n + 1 : ℕ) : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : k ≤ n
              · rw [hlayer k hk]
              · have hemp : (Finset.univ.filter fun x : Fin n → Bool => weight x = k) = ∅ := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.notMem_empty, iff_false]
                  intro h; have := weight_le_fin x; omega
                rw [hemp, DistFamily.prob_eq_sum, Finset.sum_empty]; positivity
          _ = (((badLow ∪ badHigh).card : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by simp
      have hcard_bad : ((badLow ∪ badHigh).card : ℝ) ≤ (ε' / 2) * (n : ℝ) + 3 := by
        have hc1 : (badLow.card : ℝ) ≤ α * (n : ℝ) + 1 := by
          simp only [badLow, Finset.card_range, Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (by positivity : 0 ≤ α * (n : ℝ))]
        have hc2 : (badHigh.card : ℝ) ≤ (n : ℝ) - β * (n : ℝ) + 2 := by
          simp only [badHigh, Nat.card_Icc]
          have hle : n + 1 - Nat.ceil (β * (n : ℝ)) ≤ n + 1 := Nat.sub_le _ _
          by_cases hcn : Nat.ceil (β * (n : ℝ)) ≤ n + 1
          · rw [Nat.cast_sub hcn, Nat.cast_add, Nat.cast_one]
            linarith [Nat.le_ceil (β * (n : ℝ))]
          · push Not at hcn
            have h0 : n + 1 - Nat.ceil (β * (n : ℝ)) = 0 := Nat.sub_eq_zero_of_le hcn.le
            rw [h0, Nat.cast_zero]
            have : β * (n : ℝ) ≤ (n : ℝ) :=
              mul_le_of_le_one_left (Nat.cast_nonneg _) (by dsimp only [β]; linarith)
            linarith
        have hunion : ((badLow ∪ badHigh).card : ℝ) ≤ (badLow.card : ℝ) + (badHigh.card : ℝ) := by
          exact_mod_cast Finset.card_union_le badLow badHigh
        dsimp only [α, β] at hc1 hc2; linarith
      have hcompl_eq := shapleyDistFamily.prob_compl (by omega : 0 < n)
        (Finset.univ.filter fun x : Fin n → Bool =>
          α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ))
      have h16 : 16 < ε' * (n : ℝ) := by linarith [(div_lt_iff₀ hε'0).1 hn_ge]
      have hsmall : (((badLow ∪ badHigh).card : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        push_cast; nlinarith
      linarith
    · -- Flatness: each layer has mass `1 / (n + 1) < ε`.
      intro k
      by_cases hk : k ≤ n
      · rw [hlayer k hk]
        have h16 : 16 < ε' * (n : ℝ) := by linarith [(div_lt_iff₀ hε'0).1 hn_ge]
        rw [inv_lt_comm₀ (by positivity) hε]
        have : ε⁻¹ ≤ ε'⁻¹ := inv_anti₀ hε'0 hε'_le
        have h2 : 16 * ε'⁻¹ < (n : ℝ) := by rwa [div_eq_mul_inv] at hn_ge
        push_cast; nlinarith [inv_pos.2 hε'0]
      · have hemp : (Finset.univ.filter fun x : Fin n → Bool => weight x = k) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; have := weight_le_fin x; omega
        rw [hemp, DistFamily.prob_eq_sum, Finset.sum_empty]
        exact hε
    · -- Smoothness: ratios `(k + 1) / (n - k)` and `(n - k + 1) / k` lie in `(lam, 1 / lam)`.
      intro x x' hx1 hx2 hstep
      simp only [shapleyDistFamily_weight, shapleyWeight_eq, Fintype.card_fin]
      set k := weight x
      have hk_le : k ≤ n := weight_le_fin x
      have hw_pos : 0 < (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
        have := Nat.choose_pos hk_le; positivity
      have h16 : 16 < ε' * (n : ℝ) := by linarith [(div_lt_iff₀ hε'0).1 hn_ge]
      have hlam_inv : lam⁻¹ = 8 / ε' := by dsimp only [lam]; field_simp
      rcases hstep with hup | hdn
      · have hk1 : k + 1 ≤ n := by rw [← hup]; exact weight_le_fin x'
        have hratio : (((n + 1) * n.choose (weight x') : ℕ) : ℝ)⁻¹ =
            ((k + 1 : ℝ) / ((n - k : ℕ) : ℝ)) * (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
          rw [hup]
          have hbin : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
            have h2 := Nat.choose_succ_right_eq n k
            linarith
          have hbinR : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
              ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hbin
          have hc1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk_le).ne'
          have hc2 : (n.choose (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk1).ne'
          have hnk : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
          push_cast at hbinR ⊢
          field_simp [hc1, hc2, hnk]
          nlinarith [hbinR]
        rw [hratio]
        have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
        have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
        have hlo : lam < ((k : ℝ) + 1) / ((n - k : ℕ) : ℝ) := by
          rw [lt_div_iff₀ hnk_pos, hnk_cast]; dsimp only [α, lam] at hx1 ⊢; nlinarith
        have hhi : ((k : ℝ) + 1) / ((n - k : ℕ) : ℝ) < lam⁻¹ := by
          rw [div_lt_iff₀ hnk_pos, hnk_cast, hlam_inv]
          dsimp only [β] at hx2
          have hmul : (8 / ε') * ((n : ℝ) - (k : ℝ)) ≥ 2 * (n : ℝ) := by
            have h1 : (n : ℝ) - (k : ℝ) ≥ (ε' / 4) * (n : ℝ) := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / ε')
            have h3 : (8 / ε') * ((ε' / 4) * (n : ℝ)) = 2 * (n : ℝ) := by field_simp; ring
            linarith
          have : (k : ℝ) + 1 < 2 * (n : ℝ) := by
            have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
            have : (2 : ℝ) < (n : ℝ) := by nlinarith
            linarith
          linarith
        exact ⟨mul_lt_mul_of_pos_right hlo hw_pos, mul_lt_mul_of_pos_right hhi hw_pos⟩
      · have hk_pos : 0 < k := by omega
        have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have hratio : (((n + 1) * n.choose (weight x') : ℕ) : ℝ)⁻¹ =
            (((n - weight x' : ℕ) : ℝ) / (k : ℝ)) * (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
          have hbin : k * n.choose k = (n - weight x') * n.choose (weight x') := by
            have h2 := Nat.choose_succ_right_eq n (weight x')
            rw [hdn] at h2; linarith
          have hbinR : (k : ℝ) * (n.choose k : ℝ) =
              ((n - weight x' : ℕ) : ℝ) * (n.choose (weight x') : ℝ) := by exact_mod_cast hbin
          have hc1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk_le).ne'
          have hc2 : (n.choose (weight x') : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (Nat.choose_pos (weight_le_fin x')).ne'
          push_cast at hbinR ⊢
          field_simp [hc1, hc2, hk_posR.ne']
          nlinarith [hbinR]
        rw [hratio]
        have hnk_cast : ((n - weight x' : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
          rw [Nat.cast_sub (weight_le_fin x')]
          have : (weight x' : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hdn
          linarith
        have hlo : lam < ((n - weight x' : ℕ) : ℝ) / (k : ℝ) := by
          rw [lt_div_iff₀ hk_posR, hnk_cast]; dsimp only [β, lam] at hx2 ⊢; nlinarith
        have hhi : ((n - weight x' : ℕ) : ℝ) / (k : ℝ) < lam⁻¹ := by
          rw [div_lt_iff₀ hk_posR, hnk_cast, hlam_inv]
          dsimp only [α] at hx1
          have hmul : (8 / ε') * (k : ℝ) ≥ 2 * (n : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 8 / ε')
            have h3 : (8 / ε') * ((ε' / 4) * (n : ℝ)) = 2 * (n : ℝ) := by field_simp; ring
            linarith
          have : (n : ℝ) - (k : ℝ) + 1 < 2 * (n : ℝ) := by
            have : (2 : ℝ) < (n : ℝ) := by nlinarith
            linarith
          linarith
        exact ⟨mul_lt_mul_of_pos_right hlo hw_pos, mul_lt_mul_of_pos_right hhi hw_pos⟩
    · -- Consistency up: ratio is `(n - k + 1) / (n + 2) ∈ (lam, 1 / lam)`.
      intro x y hx1 hx2 hwy
      simp only [shapleyDistFamily_weight, shapleyWeight_eq, Fintype.card_fin, hwy]
      set k := weight x
      have hk_le : k ≤ n := weight_le_fin x
      have hw_pos : 0 < (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
        have := Nat.choose_pos hk_le; positivity
      have h16 : 16 < ε' * (n : ℝ) := by linarith [(div_lt_iff₀ hε'0).1 hn_ge]
      have hratio : (((n + 1 + 1) * (n + 1).choose k : ℕ) : ℝ)⁻¹ =
          (((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
        have hbin : (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hk_le
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, Nat.factorial_succ, Nat.factorial_succ] at h2
          have hfac : 0 < k.factorial * (n - k).factorial := by positivity
          have : ((n - k + 1) * (n + 1).choose k) * (k.factorial * (n - k).factorial) =
              ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by
            calc ((n - k + 1) * (n + 1).choose k) * (k.factorial * (n - k).factorial)
                = (n + 1).choose k * k.factorial * ((n - k + 1) * (n - k).factorial) := by ring
              _ = (n + 1) * n.factorial := h2
              _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [← h1]
              _ = ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hfac (by rwa [hsub])
        have hbinR : ((n + 1 - k : ℕ) : ℝ) * ((n + 1).choose k : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hbin
        have hc1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk_le).ne'
        have hc2 : ((n + 1).choose k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.choose_pos (by omega : k ≤ n + 1)).ne'
        push_cast at hbinR ⊢
        field_simp [hc1, hc2]
        nlinarith [hbinR]
      rw [hratio]
      have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
      have hlo : lam < ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
        rw [lt_div_iff₀ (by positivity), hcast]
        dsimp only [β, lam] at hx2 ⊢
        push_cast; nlinarith
      have hhi : ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) < lam⁻¹ := by
        have hle1 : ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity), hcast]; push_cast; linarith
        exact lt_of_le_of_lt hle1 (one_lt_inv_iff₀.2 ⟨by positivity, by dsimp only [lam]; linarith⟩)
      exact ⟨mul_lt_mul_of_pos_right hlo hw_pos, mul_lt_mul_of_pos_right hhi hw_pos⟩
    · -- Consistency down: ratio is `(n + 1) / (n - k) ∈ (lam, 1 / lam)`.
      intro x y hx1 hx2 hwy
      simp only [shapleyDistFamily_weight, shapleyWeight_eq, Fintype.card_fin, hwy]
      set k := weight x
      have hk_le : k ≤ n - 1 := by rw [← hwy]; exact weight_le_fin y
      have hw_pos : 0 < (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
        have := Nat.choose_pos (by omega : k ≤ n); positivity
      have h16 : 16 < ε' * (n : ℝ) := by linarith [(div_lt_iff₀ hε'0).1 hn_ge]
      have hlam_inv : lam⁻¹ = 8 / ε' := by dsimp only [lam]; field_simp
      have hratio : (((n - 1 + 1) * (n - 1).choose k : ℕ) : ℝ)⁻¹ =
          (((n + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) * (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
        have hbin : (n - k) * n.choose k = n * (n - 1).choose k := by
          have h1 := Nat.choose_mul_factorial_mul_factorial hk_le
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
          have hsub : n - k = (n - 1 - k) + 1 := by omega
          have hn1 : n = (n - 1) + 1 := by omega
          have hfac : 0 < k.factorial * (n - 1 - k).factorial := by positivity
          have : ((n - k) * n.choose k) * (k.factorial * (n - 1 - k).factorial) =
              (n * (n - 1).choose k) * (k.factorial * (n - 1 - k).factorial) := by
            calc ((n - k) * n.choose k) * (k.factorial * (n - 1 - k).factorial)
                = n.choose k * k.factorial * ((n - k) * (n - 1 - k).factorial) := by ring
              _ = n.choose k * k.factorial * (n - k).factorial := by
                  rw [hsub, Nat.factorial_succ]
              _ = n.factorial := h2
              _ = n * (n - 1).factorial := by conv_lhs => rw [hn1, Nat.factorial_succ]; rw [← hn1]
              _ = n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial) := by rw [← h1]
              _ = (n * (n - 1).choose k) * (k.factorial * (n - 1 - k).factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hfac this
        have hbinR : ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) =
            (n : ℝ) * ((n - 1).choose k : ℝ) := by exact_mod_cast hbin
        have hc1 : (n.choose k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.choose_pos (by omega : k ≤ n)).ne'
        have hc2 : ((n - 1).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk_le).ne'
        have hnk : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hsub1 : n - 1 + 1 = n := by omega
        rw [hsub1]
        push_cast at hbinR ⊢
        field_simp [hc1, hc2, hnk, hn0]
        nlinarith [hbinR]
      rw [hratio]
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have hlo : lam < ((n + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
        have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
          rw [one_le_div hnk_pos, hnk_cast]; push_cast; linarith
        exact lt_of_lt_of_le (by dsimp only [lam]; linarith) hge1
      have hhi : ((n + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) < lam⁻¹ := by
        rw [div_lt_iff₀ hnk_pos, hnk_cast, hlam_inv]
        dsimp only [β] at hx2
        have hmul : (8 / ε') * ((n : ℝ) - (k : ℝ)) ≥ 2 * (n : ℝ) := by
          have h1 : (n : ℝ) - (k : ℝ) ≥ (ε' / 4) * (n : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / ε')
          have h3 : (8 / ε') * ((ε' / 4) * (n : ℝ)) = 2 * (n : ℝ) := by field_simp; ring
          linarith
        push_cast; nlinarith
      exact ⟨mul_lt_mul_of_pos_right hlo hw_pos, mul_lt_mul_of_pos_right hhi hw_pos⟩

/-- **Theorem 3.6** (*Shapley Influence Preservation*, `s.cube_and_shapley.tex:79-85`):
for any `δ > 0`, coordinate Shapley influence `≥ δ` is preserved with constant probability under
random 2-to-1 minors whenever `I^Φ[f] ≤ γ * (2 n)`. -/
theorem shapley_influence_preservation {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (γ τ : ℝ), 0 < γ ∧ 0 < τ ∧
      ∀ (n : ℕ), N ≤ 2 * n → ∀ (f : (Fin (2 * n) → Bool) → Bool),
        shapleyTotalInfluence (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) →
        ∀ i : Fin (2 * n), δ ≤ shapleyInfluence (boolReal f) i →
          τ ≤ (((twoToOneMaps n).filter fun π =>
            τ ≤ shapleyInfluence (boolReal (minor f π)) (π i)).card : ℝ) /
            ((twoToOneMaps n).card : ℝ) := by
  have hres := influence_preservation_lemma shapley_isReasonable hδ
  simpa only [shapleyDistFamily_weight_fun] using hres

/-- For any monotone Boolean function `f`, `I^Φ[f] = E_{μ_1}[f] - E_{μ_0}[f] ≤ 1`
(by Owen's integral identity + Margulis–Russo). -/
theorem shapleyTotalInfluence_le_one_of_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : Monotone f) :
    shapleyTotalInfluence (boolReal f) ≤ 1 := by
  have hderiv (p : ℝ) :
      HasDerivAt (fun t => bernoulliAverage t (boolReal f))
        (biasedTotalInfluence p (boolReal f)) p := by
    have hMR := hasDerivAt_bernoulliAverage_bitVal_of_monotone hf p
    have hEq : biasedTotalInfluence p (boolReal f) =
        ∑ i : ι, bernoulliAverage p (fun x =>
          if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0) := by
      rw [biasedTotalInfluence_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [biasedInfluence_eq_update]
      simp only [bernoulliAverage, boolReal_eq_bitVal]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
        hf (fun j => by by_cases hj : j = i <;> simp [hj])
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp_all [bitVal]
    rw [hEq]
    exact hMR
  have hcont_i (i : ι) : Continuous (fun p : ℝ => biasedInfluence p (boolReal f) i) := by
    simp only [biasedInfluence_eq_distExpect, distExpect_eq_sum]
    have hsum : ∀ s : Finset (ι → Bool),
        Continuous (fun p : ℝ => ∑ x ∈ s, bernoulliWeight p x *
          (boolReal f x - boolReal f (flipBit x i)) ^ 2) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine Continuous.add (Continuous.mul ?_ continuous_const) ih
        have hprod : ∀ t : Finset ι,
            Continuous (fun p : ℝ => ∏ j ∈ t, if a j = true then p else 1 - p) := fun t => by
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert j t hj iht =>
            simp_rw [Finset.prod_insert hj]
            refine Continuous.mul ?_ iht
            cases a j <;> continuity
        simpa only [bernoulliWeight] using hprod Finset.univ
    exact hsum Finset.univ
  have hcont_s (s : Finset ι) :
      Continuous (fun p : ℝ => ∑ i ∈ s, biasedInfluence p (boolReal f) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hcont_i i).add ih
  have hcont : Continuous (fun p : ℝ => biasedTotalInfluence p (boolReal f)) :=
    hcont_s Finset.univ
  have hint : ∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal f) =
      bernoulliAverage 1 (boolReal f) - bernoulliAverage 0 (boolReal f) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hderiv p)
      (hcont.intervalIntegrable 0 1)
  have howen : shapleyTotalInfluence (boolReal f) =
      ∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal f) := by
    simp only [shapleyTotalInfluence_eq_sum, biasedTotalInfluence_eq_sum]
    simp_rw [shapleyInfluence_eq_integral_biasedInfluence]
    have hsum_int : ∀ s : Finset ι,
        ∑ i ∈ s, ∫ p in (0 : ℝ)..1, biasedInfluence p (boolReal f) i =
          ∫ p in (0 : ℝ)..1, ∑ i ∈ s, biasedInfluence p (boolReal f) i := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        rw [ih, ← intervalIntegral.integral_add ((hcont_i i).intervalIntegrable 0 1)
          ((hcont_s s).intervalIntegrable 0 1)]
    exact hsum_int Finset.univ
  rw [howen, hint]
  have h1 : bernoulliAverage 1 (boolReal f) ≤ 1 := by
    calc bernoulliAverage 1 (boolReal f)
        ≤ bernoulliAverage 1 (fun _ => (1 : ℝ)) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg zero_le_one le_rfl x)
          cases h : f x <;> simp [h]
      _ = 1 := by
          simp only [bernoulliAverage, mul_one]
          simpa [prodWeight_const] using sum_prodWeight (ι := ι) (fun _ => (1 : ℝ))
  have h0 : 0 ≤ bernoulliAverage 0 (boolReal f) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg le_rfl zero_le_one x)
      (by cases h : f x <;> simp [h])
  linarith

/-- **Theorem 3.1** (`infpreservation/s.intro.tex:3-9`, `[Lemma 4.4]{brakensiek2021conditional}`):
Shapley influence preservation for monotone (increasing) Boolean functions under random
2-to-1 minors. -/
theorem conditional_sv_preservation {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (τ : ℝ), 0 < τ ∧
      ∀ (n : ℕ), N ≤ 2 * n → ∀ (f : (Fin (2 * n) → Bool) → Bool),
        Monotone f →
        ∀ i : Fin (2 * n), δ ≤ shapleyInfluence (boolReal f) i →
          τ ≤ (((twoToOneMaps n).filter fun π =>
            τ ≤ shapleyInfluence (boolReal (minor f π)) (π i)).card : ℝ) /
            ((twoToOneMaps n).card : ℝ) := by
  obtain ⟨N₀, γ, τ, hγ, hτ, hmain⟩ := shapley_influence_preservation hδ
  refine ⟨max N₀ (Nat.ceil (1 / γ)), τ, hτ, fun n hn f hf i hi => ?_⟩
  have hI : shapleyTotalInfluence (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) := by
    have h1 := shapleyTotalInfluence_le_one_of_monotone hf
    have h2 : 1 / γ ≤ ((2 * n : ℕ) : ℝ) :=
      (Nat.le_ceil (1 / γ)).trans (by exact_mod_cast le_trans (le_max_right N₀ _) hn)
    have h3 : 1 ≤ γ * ((2 * n : ℕ) : ℝ) := by
      have := (div_le_iff₀ hγ).1 h2; linarith
    exact h1.trans h3
  exact hmain n (le_trans (le_max_left _ _) hn) f hI i hi

end Papers.arxiv_2604_22742
