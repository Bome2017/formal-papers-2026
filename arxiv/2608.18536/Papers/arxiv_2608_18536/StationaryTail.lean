module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2608_18536.ChainStationary

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Positivity
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Stationary Tail Bounds, Stirling Mode Bound, and Hitting-Time Reduction

This module formalizes Lemma 3.3 (`\label{lem:bound-from-stationarity}`, lines 694–729) and the
first-hit reduction (lines 731–742) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong
Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`):

1. Base-2 binary entropy expansion (`qaryEntropyBase_two_eq`) and the Stirling lower bound on the
   mode $3^{\lfloor 3n / 4 \rfloor} \binom{n}{\lfloor 3n / 4 \rfloor}$
   (`stirling_three_pow_choose_mode_lower`).
2. **Lemma 3.3**: when $|w - 3n/4| \le \delta n$ with $\delta \in (0, 1/16)$ and $n$ is
   sufficiently large and even, $P^t(w, \ell) \le 4^{\delta n} \pi(\ell)$
   (`weightChainStepProb_le_of_near_three_quarters`) and
   $P^t(w, [1, d]) \le \frac{4^{\delta n}}{4^n - 1} 3^d 2^{n H(d/n)}$
   (`weightChainLeProb_le_of_near_three_quarters`).
3. **Hitting-time reduction**: splitting trajectories at the first hitting time
   `MeasureTheory.hittingAfter` of `nearStationarySet n δ` via
   `Measure.markovChainLaw_restrict_map_shift_iterate` and `Measure.markovChainLaw_map_eval` yields
   `weightChainStepProb_le_stat_add_hittingTail` and
   `weightChainLeProb_le_entropy_add_hittingTail`.

## Main declarations

* `Papers.arxiv_2608_18536.qaryEntropyBase_two_eq`
* `Papers.arxiv_2608_18536.stirling_three_pow_choose_mode_lower`
* `Papers.arxiv_2608_18536.weightChainStepProb_le_of_near_three_quarters`
* `Papers.arxiv_2608_18536.weightChainLeProb_le_of_near_three_quarters`
* `Papers.arxiv_2608_18536.nearStationarySet`
* `Papers.arxiv_2608_18536.weightChainHittingTailProb`
* `Papers.arxiv_2608_18536.weightChainStepProb_le_stat_add_hittingTail`
* `Papers.arxiv_2608_18536.weightChainLeProb_le_entropy_add_hittingTail`

## Source correspondence

* `arxiv_ver.tex`:
  - Section 3, Lemma 3.3 (`\label{lem:bound-from-stationarity}`, lines 694–729).
  - Section 3, hitting-time reduction (lines 731–742).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Binary Entropy Helper and Stirling Mode Lower Bound -/

/-- Expansion of `Real.qaryEntropyBase 2 p` as binary entropy
$-p \log_2 p - (1 - p) \log_2(1 - p)$. -/
lemma qaryEntropyBase_two_eq (p : ℝ) :
    Real.qaryEntropyBase 2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [Real.qaryEntropyBase_eq_logb]
  norm_num

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    simpa [Function.comp_def, Nat.sub_add_cancel hn] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hanti
  refine hanti.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num) n]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2]

private lemma choose_mode_stirling_bound {n : ℕ} (hn : 4 ≤ n) :
    (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt n *
      ((n : ℝ) ^ n / ((((3 * n) / 4 : ℕ) : ℝ) ^ ((3 * n) / 4) *
        ((n - (3 * n) / 4 : ℕ) : ℝ) ^ (n - (3 * n) / 4))) ≤
      (n.choose ((3 * n) / 4) : ℝ) := by
  set k : ℕ := (3 * n) / 4
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have hnm1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hnm0 : (0 : ℝ) < (n - k : ℕ) := by positivity
  have hch_eq : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hkn.le)
    push_cast at h
    rw [eq_div_iff (by positivity)]
    linarith
  have hlo : (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
      ((Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.exp 1 * Real.sqrt (n - k : ℕ) *
          (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) ≤ (n.choose k : ℝ) := by
    rw [hch_eq]
    exact div_le_div₀ (by positivity) (Stirling.le_factorial_stirling n) (by positivity)
      (mul_le_mul (factorial_le_stirling_upper hk1) (factorial_le_stirling_upper hnm1)
        (by positivity) (by positivity))
  have hsqrt_le : Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ n := by
    have h1 : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hkn.le)
    have h2 : Real.sqrt (n - k : ℕ) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k)
    calc
      Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = n := Real.mul_self_sqrt hn0.le
  have hexp_pow : (Real.exp 1) ^ n = (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn.le]
  have hsqrt_num : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
    Real.sqrt_mul (by positivity) n
  have hsqrt_id : Real.sqrt n / (n : ℝ) = (Real.sqrt n)⁻¹ := by
    have hs : Real.sqrt n ≠ 0 := by positivity
    calc
      Real.sqrt n / (n : ℝ) = Real.sqrt n / (Real.sqrt n * Real.sqrt n) := by
        nth_rw 2 [← Real.mul_self_sqrt hn0.le]
      _ = (Real.sqrt n)⁻¹ := by field_simp [hs]
  have halg : (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt n *
      ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) ≤
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.exp 1 * Real.sqrt (n - k : ℕ) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
    have hrew : (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.exp 1 * Real.sqrt (n - k : ℕ) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) =
        (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
          (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
          ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
      rw [hsqrt_num, div_pow, div_pow, div_pow, hexp_pow]
      have hek : (Real.exp 1) ^ k ≠ 0 := by positivity
      have henmk : (Real.exp 1) ^ (n - k) ≠ 0 := by positivity
      have he1 : Real.exp 1 ≠ 0 := by positivity
      have hsk : Real.sqrt k ≠ 0 := by positivity
      have hsnmk : Real.sqrt (n - k : ℕ) ≠ 0 := by positivity
      have hkk : (k : ℝ) ^ k ≠ 0 := by positivity
      have hnmk : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by positivity
      field_simp [hek, henmk, he1, hsk, hsnmk, hkk, hnmk]
    rw [hrew]
    have hinv_le : (Real.sqrt n)⁻¹ ≤ Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
      rw [← hsqrt_id]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_le
    calc
      (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt n *
          ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)))
          = (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) * (Real.sqrt n)⁻¹ *
              ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
            rw [div_eq_mul_inv (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2)]
      _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
            (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
            ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity))
          (by positivity)
  exact halg.trans hlo

private lemma exp_neg_three_le_mode_ratio {n : ℕ} (hn : 4 ≤ n) :
    Real.exp (-3) ≤
      ((3 * (n : ℝ) / (4 * (((3 * n) / 4 : ℕ) : ℝ))) ^ ((3 * n) / 4) *
        ((n : ℝ) / (4 * ((n - (3 * n) / 4 : ℕ) : ℝ))) ^ (n - (3 * n) / 4)) := by
  set k : ℕ := (3 * n) / 4
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have h4k_le : 4 * k ≤ 3 * n := by dsimp [k]; omega
  have h4nmk_le : 4 * (n - k) ≤ n + 3 := by dsimp [k]; omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hnm0 : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hf1 : 1 ≤ (3 * (n : ℝ) / (4 * (k : ℝ))) ^ k := by
    refine one_le_pow₀ ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast h4k_le
  have hratio : (n : ℝ) / ((n : ℝ) + 3) ≤ (n : ℝ) / (4 * ((n - k : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left hn0.le (by positivity) (by exact_mod_cast h4nmk_le)
  have hbase_le_one : (n : ℝ) / ((n : ℝ) + 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hf2_pow : ((n : ℝ) / ((n : ℝ) + 3)) ^ n ≤
      ((n : ℝ) / (4 * ((n - k : ℕ) : ℝ))) ^ (n - k) := by
    have h1 : ((n : ℝ) / ((n : ℝ) + 3)) ^ n ≤ ((n : ℝ) / ((n : ℝ) + 3)) ^ (n - k) :=
      pow_le_pow_of_le_one (by positivity) hbase_le_one (Nat.sub_le n k)
    exact h1.trans (pow_le_pow_left₀ (by positivity) hratio (n - k))
  have hexp_ub : (((n : ℝ) + 3) / (n : ℝ)) ^ n ≤ Real.exp 3 := by
    have hadd : ((n : ℝ) + 3) / (n : ℝ) = 3 / (n : ℝ) + 1 := by
      field_simp [hn0.ne']
      ring
    have hexp_step : (3 / (n : ℝ) + 1) ^ n ≤ (Real.exp (3 / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (3 / (n : ℝ))) n
    rw [hadd]
    refine hexp_step.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hn0.ne']
  have hf2_exp : Real.exp (-3) ≤ ((n : ℝ) / ((n : ℝ) + 3)) ^ n := by
    rw [Real.exp_neg]
    have hinv : (((n : ℝ) + 3) / (n : ℝ)) ^ n = (((n : ℝ) / ((n : ℝ) + 3)) ^ n)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [← inv_inv (((n : ℝ) / ((n : ℝ) + 3)) ^ n), ← hinv]
    exact inv_anti₀ (by positivity) hexp_ub
  calc
    Real.exp (-3) = 1 * Real.exp (-3) := (one_mul _).symm
    _ ≤ (3 * (n : ℝ) / (4 * (k : ℝ))) ^ k * ((n : ℝ) / (4 * ((n - k : ℕ) : ℝ))) ^ (n - k) :=
      mul_le_mul hf1 (hf2_exp.trans hf2_pow) (by positivity) (by positivity)

/-- Stirling lower bound at the binomial mode $\lfloor 3n / 4 \rfloor$: there exist $C > 0$ and
$N \in \mathbb{N}$ such that $3^{\lfloor 3n / 4 \rfloor} \binom{n}{\lfloor 3n / 4 \rfloor} \ge
(C / \sqrt{n}) \cdot 4^n$ for all $n \ge N$. -/
theorem stirling_three_pow_choose_mode_lower :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N,
      (3 : ℝ) ^ ((3 * n) / 4) * (n.choose ((3 * n) / 4) : ℝ) ≥ C / Real.sqrt n * (4 : ℝ) ^ n := by
  refine ⟨Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 * Real.exp (-3), by positivity, 4, ?_⟩
  intro n hn
  set k : ℕ := (3 * n) / 4
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hnm0 : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hst := choose_mode_stirling_bound hn
  have hrat := exp_neg_three_le_mode_ratio hn
  have hpow_n : (4 : ℝ) ^ n = (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn.le]
  have hnn_split : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn.le]
  have hsplit : (3 : ℝ) ^ k * ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) =
      ((3 * (n : ℝ) / (4 * (k : ℝ))) ^ k *
        ((n : ℝ) / (4 * ((n - k : ℕ) : ℝ))) ^ (n - k)) * (4 : ℝ) ^ n := by
    rw [hpow_n, hnn_split, div_pow, div_pow, mul_pow, mul_pow]
    have hk_pow : (k : ℝ) ^ k ≠ 0 := by positivity
    have hnm_pow : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by positivity
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h4nm : (4 : ℝ) ^ (n - k) ≠ 0 := by positivity
    field_simp [hk_pow, hnm_pow, h4k, h4nm]
    ring
  calc
    Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 * Real.exp (-3) / Real.sqrt n * (4 : ℝ) ^ n
        = (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt n *
            (Real.exp (-3) * (4 : ℝ) ^ n) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt n *
          (((3 * (n : ℝ) / (4 * (k : ℝ))) ^ k *
            ((n : ℝ) / (4 * ((n - k : ℕ) : ℝ))) ^ (n - k)) * (4 : ℝ) ^ n) := by
        gcongr
    _ = (3 : ℝ) ^ k * ((Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) / Real.sqrt n *
          ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)))) := by
        rw [← hsplit]; ring
    _ ≤ (3 : ℝ) ^ k * (n.choose k : ℝ) := by gcongr

/-! ### 2. Lemma 3.3: Stationary-Distribution Comparison Near $3n/4$ -/

private noncomputable def threePowChoose (n u : ℕ) : ℝ :=
  (3 : ℝ) ^ u * (n.choose u : ℝ)

private lemma threePowChoose_nonneg (n u : ℕ) : 0 ≤ threePowChoose n u := by
  dsimp [threePowChoose]; positivity

private lemma near_three_quarters_mem_Icc {n w : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ₁ : δ < 1 / 16)
    (hw : |(w : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n) : 1 ≤ w ∧ w ≤ n := by
  have hbounds := abs_le.mp hw
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hw_lo : (11 / 16 : ℝ) * n < w := by nlinarith
  have hw_hi : (w : ℝ) < (13 / 16 : ℝ) * n := by nlinarith
  have h1 : (1 : ℝ) < w := by nlinarith
  have h2 : (w : ℝ) < n := by nlinarith
  have h1_nat : 1 < w := by exact_mod_cast h1
  exact ⟨Nat.le_of_lt h1_nat, by exact_mod_cast h2.le⟩

private lemma succ_mul_threePowChoose (n u : ℕ) :
    ((u : ℝ) + 1) * threePowChoose n (u + 1) =
      3 * ((n - u : ℕ) : ℝ) * threePowChoose n u := by
  have hch : (n.choose (u + 1) : ℝ) * ((u : ℝ) + 1) =
      (n.choose u : ℝ) * ((n - u : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n u
  dsimp [threePowChoose]
  calc
    ((u : ℝ) + 1) * ((3 : ℝ) ^ (u + 1) * (n.choose (u + 1) : ℝ))
        = (3 : ℝ) ^ u * 3 * ((n.choose (u + 1) : ℝ) * ((u : ℝ) + 1)) := by
          rw [pow_succ]; ring
    _ = (3 : ℝ) ^ u * 3 * ((n.choose u : ℝ) * ((n - u : ℕ) : ℝ)) := by rw [hch]
    _ = 3 * ((n - u : ℕ) : ℝ) * ((3 : ℝ) ^ u * (n.choose u : ℝ)) := by ring

private lemma threePowChoose_step_down {n w u : ℕ} {δ : ℝ} (hδ₁ : δ < 1 / 16)
    (hw : |(w : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n) (hwu : w ≤ u) (hun : u < n) :
    (1 - 16 * δ / 3) * threePowChoose n (u + 1) ≤ threePowChoose n u := by
  have hpos_r : 0 < 1 - 16 * δ / 3 := by linarith
  have hw_lo : (3 / 4 - δ) * n ≤ w := by linarith [(abs_le.mp hw).1]
  have hnmu : ((n - u : ℕ) : ℝ) = (n : ℝ) - u := by exact_mod_cast Nat.cast_sub hun.le
  have hu_ge : (w : ℝ) ≤ u := by exact_mod_cast hwu
  have h1 : 3 * ((n - u : ℕ) : ℝ) ≤ (3 / 4 + 3 * δ) * n := by rw [hnmu]; linarith
  have hquad : (1 - 16 * δ / 3) * ((3 / 4 + 3 * δ) * n) =
      (3 / 4 - δ) * n - 16 * δ ^ 2 * n := by ring
  have hsq : 0 ≤ 16 * δ ^ 2 * (n : ℝ) := by positivity
  have hmul : (1 - 16 * δ / 3) * (3 * ((n - u : ℕ) : ℝ)) ≤ (u : ℝ) + 1 := by
    calc
      (1 - 16 * δ / 3) * (3 * ((n - u : ℕ) : ℝ))
          ≤ (1 - 16 * δ / 3) * ((3 / 4 + 3 * δ) * n) := mul_le_mul_of_nonneg_left h1 hpos_r.le
      _ ≤ (3 / 4 - δ) * n := by linarith [hquad, hsq]
      _ ≤ (u : ℝ) + 1 := by linarith
  have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hu1
  calc
    ((u : ℝ) + 1) * ((1 - 16 * δ / 3) * threePowChoose n (u + 1))
        = (1 - 16 * δ / 3) * (((u : ℝ) + 1) * threePowChoose n (u + 1)) := by ring
    _ = ((1 - 16 * δ / 3) * (3 * ((n - u : ℕ) : ℝ))) * threePowChoose n u := by
        rw [succ_mul_threePowChoose n u]; ring
    _ ≤ ((u : ℝ) + 1) * threePowChoose n u :=
        mul_le_mul_of_nonneg_right hmul (threePowChoose_nonneg n u)

private lemma threePowChoose_step_up {n w u : ℕ} {δ : ℝ} (hδ₁ : δ < 1 / 16)
    (hw : |(w : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n) (huw : u < w) (hwn : w ≤ n) :
    (1 - 16 * δ / 3) * threePowChoose n u ≤ threePowChoose n (u + 1) := by
  have hpos_r : 0 < 1 - 16 * δ / 3 := by linarith
  have hw_hi : (w : ℝ) ≤ (3 / 4 + δ) * n := by linarith [(abs_le.mp hw).2]
  have hun : u < n := lt_of_lt_of_le huw hwn
  have hnmu : ((n - u : ℕ) : ℝ) = (n : ℝ) - u := by exact_mod_cast Nat.cast_sub hun.le
  have hu1_le : (u : ℝ) + 1 ≤ w := by exact_mod_cast huw
  have hquad : (1 - 16 * δ / 3) * ((3 / 4 + δ) * n) =
      (3 / 4 - 3 * δ) * n - (16 / 3) * δ ^ 2 * n := by ring
  have hsq : 0 ≤ (16 / 3) * δ ^ 2 * (n : ℝ) := by positivity
  have hmul : (1 - 16 * δ / 3) * ((u : ℝ) + 1) ≤ 3 * ((n - u : ℕ) : ℝ) := by
    calc
      (1 - 16 * δ / 3) * ((u : ℝ) + 1)
          ≤ (1 - 16 * δ / 3) * ((3 / 4 + δ) * n) :=
            mul_le_mul_of_nonneg_left (hu1_le.trans hw_hi) hpos_r.le
      _ ≤ (3 / 4 - 3 * δ) * n := by linarith [hquad, hsq]
      _ ≤ 3 * ((n - u : ℕ) : ℝ) := by rw [hnmu]; linarith
  have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hu1
  calc
    ((u : ℝ) + 1) * ((1 - 16 * δ / 3) * threePowChoose n u)
        = ((1 - 16 * δ / 3) * ((u : ℝ) + 1)) * threePowChoose n u := by ring
    _ ≤ (3 * ((n - u : ℕ) : ℝ)) * threePowChoose n u :=
        mul_le_mul_of_nonneg_right hmul (threePowChoose_nonneg n u)
    _ = ((u : ℝ) + 1) * threePowChoose n (u + 1) := (succ_mul_threePowChoose n u).symm

private lemma threePowChoose_ge_of_near_mode {n w : ℕ} {δ : ℝ} (hn : 4 ≤ n) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 16) (hw : |(w : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n) :
    (1 - 16 * δ / 3) * (1 - 16 * δ / 3) ^ (δ * n) * threePowChoose n ((3 * n) / 4) ≤
      threePowChoose n w := by
  set m : ℕ := (3 * n) / 4
  have hpos_r : 0 < 1 - 16 * δ / 3 := by linarith
  have hle1_r : 1 - 16 * δ / 3 ≤ 1 := by linarith
  have hwn : w ≤ n := (near_three_quarters_mem_Icc (by omega) hδ₁ hw).2
  have hm_lt : m < n := by dsimp [m]; omega
  have h4m_le : 4 * m ≤ 3 * n := by dsimp [m]; omega
  have h4m_ge : 3 * n ≤ 4 * m + 3 := by dsimp [m]; omega
  have hbounds := abs_le.mp hw
  have hpow_ge : ∀ k : ℕ, (k : ℝ) ≤ δ * n + 1 →
      (1 - 16 * δ / 3) * (1 - 16 * δ / 3) ^ (δ * n) ≤ (1 - 16 * δ / 3) ^ k := fun k hk ↦ by
    calc
      (1 - 16 * δ / 3) * (1 - 16 * δ / 3) ^ (δ * n)
          = (1 - 16 * δ / 3) ^ (1 : ℝ) * (1 - 16 * δ / 3) ^ (δ * n) := by rw [Real.rpow_one]
      _ = (1 - 16 * δ / 3) ^ (1 + δ * n) := (Real.rpow_add hpos_r _ _).symm
      _ ≤ (1 - 16 * δ / 3) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hpos_r hle1_r (by linarith)
      _ = (1 - 16 * δ / 3) ^ k := Real.rpow_natCast _ k
  rcases le_total w m with hwm | hmw
  · have hind : ∀ d : ℕ, w + d ≤ m →
        (1 - 16 * δ / 3) ^ d * threePowChoose n (w + d) ≤ threePowChoose n w := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := threePowChoose_step_down hδ₁ hw (Nat.le_add_right w d)
          (lt_of_lt_of_le (by omega) hm_lt.le)
        calc
          (1 - 16 * δ / 3) ^ (d + 1) * threePowChoose n (w + (d + 1))
              = (1 - 16 * δ / 3) ^ d * ((1 - 16 * δ / 3) * threePowChoose n (w + d + 1)) := by
                rw [pow_succ, Nat.add_assoc]; ring
          _ ≤ (1 - 16 * δ / 3) ^ d * threePowChoose n (w + d) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ threePowChoose n w := ih (by omega)
    have hdiff := hind (m - w) (by rw [Nat.add_sub_of_le hwm])
    rw [Nat.add_sub_of_le hwm] at hdiff
    have hdiff_le : ((m - w : ℕ) : ℝ) ≤ δ * n + 1 := by
      rw [Nat.cast_sub hwm]
      have hm_le : (m : ℝ) ≤ 3 * (n : ℝ) / 4 := by
        have : 4 * (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h4m_le
        linarith
      linarith [hbounds.1]
    exact (mul_le_mul_of_nonneg_right (hpow_ge (m - w) hdiff_le)
      (threePowChoose_nonneg n m)).trans hdiff
  · have hind : ∀ d : ℕ, m + d ≤ w →
        (1 - 16 * δ / 3) ^ d * threePowChoose n m ≤ threePowChoose n (m + d) := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := threePowChoose_step_up hδ₁ hw (by omega : m + d < w) hwn
        calc
          (1 - 16 * δ / 3) ^ (d + 1) * threePowChoose n m
              = (1 - 16 * δ / 3) * ((1 - 16 * δ / 3) ^ d * threePowChoose n m) := by
                rw [pow_succ]; ring
          _ ≤ (1 - 16 * δ / 3) * threePowChoose n (m + d) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) hpos_r.le
          _ ≤ threePowChoose n (m + d + 1) := hstep
    have hdiff := hind (w - m) (by rw [Nat.add_sub_of_le hmw])
    rw [Nat.add_sub_of_le hmw] at hdiff
    have hdiff_le : ((w - m : ℕ) : ℝ) ≤ δ * n + 1 := by
      rw [Nat.cast_sub hmw]
      have hm_ge : 3 * (n : ℝ) / 4 - 3 / 4 ≤ (m : ℝ) := by
        have : 3 * (n : ℝ) ≤ 4 * (m : ℝ) + 3 := by exact_mod_cast h4m_ge
        linarith
      linarith [hbounds.2]
    exact (mul_le_mul_of_nonneg_right (hpow_ge (w - m) hdiff_le)
      (threePowChoose_nonneg n m)).trans hdiff

private lemma exists_nat_threshold_four_rpow {C δ : ℝ} (hC : 0 < C) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 16) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (4 : ℝ) ^ (-δ * (n : ℝ)) ≤ C / Real.sqrt n * (1 - 16 * δ / 3) ^ (δ * (n : ℝ)) := by
  have hpos_r : 0 < 1 - 16 * δ / 3 := by linarith
  have h4r_gt : 1 < 4 * (1 - 16 * δ / 3) := by linarith
  set b : ℝ := (4 * (1 - 16 * δ / 3)) ^ δ
  have hb_gt : 1 < b := Real.one_lt_rpow h4r_gt hδ₀
  set eps : ℝ := b - 1
  have heps : 0 < eps := sub_pos.mpr hb_gt
  refine ⟨Nat.ceil ((1 / (C * eps)) ^ 2) + 1, by omega, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hceil : (1 / (C * eps)) ^ 2 ≤ (n : ℝ) := by
    have h := Nat.le_ceil ((1 / (C * eps)) ^ 2)
    have h1 : (Nat.ceil ((1 / (C * eps)) ^ 2) : ℝ) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
    exact h.trans h1
  have hsqrt_le : 1 / (C * eps) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (C * eps))]
    exact Real.sqrt_le_sqrt hceil
  have hbern : (n : ℝ) * eps ≤ b ^ n := by
    have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ eps) n
    rw [show (1 : ℝ) + eps = b by dsimp [eps]; ring] at hpow
    linarith
  have hsqrt_div : Real.sqrt n / C ≤ b ^ n := by
    have h1 : 1 / C ≤ Real.sqrt n * eps := by
      calc
        1 / C = (1 / (C * eps)) * eps := by field_simp [hC.ne', heps.ne']
        _ ≤ Real.sqrt n * eps := mul_le_mul_of_nonneg_right hsqrt_le heps.le
    have h2 : Real.sqrt n / C ≤ (n : ℝ) * eps := by
      calc
        Real.sqrt n / C = Real.sqrt n * (1 / C) := by ring
        _ ≤ Real.sqrt n * (Real.sqrt n * eps) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.sqrt n * Real.sqrt n) * eps := by ring
        _ = (n : ℝ) * eps := by rw [Real.mul_self_sqrt hn0.le]
    exact h2.trans hbern
  have hprod_pos : 0 < (4 : ℝ) ^ (δ * (n : ℝ)) := by positivity
  have hb_pow : b ^ n = (4 : ℝ) ^ (δ * (n : ℝ)) * (1 - 16 * δ / 3) ^ (δ * (n : ℝ)) := by
    dsimp [b]
    rw [← Real.rpow_natCast ((4 * (1 - 16 * δ / 3)) ^ δ) n,
      ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hpos_r.le]
  have hmain :
      1 ≤ (C / Real.sqrt n * (1 - 16 * δ / 3) ^ (δ * (n : ℝ))) * (4 : ℝ) ^ (δ * (n : ℝ)) := by
    have h1 : 1 ≤ C / Real.sqrt n * b ^ n := by
      calc
        1 = (Real.sqrt n / C) * (C / Real.sqrt n) := by field_simp [hC.ne', hn0.ne']
        _ ≤ b ^ n * (C / Real.sqrt n) := mul_le_mul_of_nonneg_right hsqrt_div (by positivity)
        _ = C / Real.sqrt n * b ^ n := by ring
    rwa [hb_pow, show C / Real.sqrt n * ((4 : ℝ) ^ (δ * (n : ℝ)) *
        (1 - 16 * δ / 3) ^ (δ * (n : ℝ))) =
        (C / Real.sqrt n * (1 - 16 * δ / 3) ^ (δ * (n : ℝ))) *
          (4 : ℝ) ^ (δ * (n : ℝ)) by ring] at h1
  rw [show -δ * (n : ℝ) = -(δ * (n : ℝ)) by ring, Real.rpow_neg (by norm_num)]
  exact (inv_le_iff_one_le_mul₀ hprod_pos).mpr hmain

/-- **Lemma 3.3 (Pointwise bound from stationarity,
lines 694–701)**: if $|w - 3n/4| \le \delta n$ with $0 < \delta < 1/16$, then for all sufficiently
large even $n$, $P^t(w, \ell) \le 4^{\delta n} \pi(\ell)$ for every $t \ge 0$ and
$1 \le \ell \le n$. -/
theorem weightChainStepProb_le_of_near_three_quarters {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 16) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ {K : (Bool × Bool) → (Bool × Bool) → ℝ},
      IsReversibleTwoBitKernel K → ∀ (t w ℓ : ℕ),
        |(w : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n → 1 ≤ ℓ → ℓ ≤ n →
        weightChainStepProb n K t w ℓ ≤ (4 : ℝ) ^ (δ * n) * weightStatDist n ℓ := by
  obtain ⟨C, hC, N₀, hmode⟩ := stirling_three_pow_choose_mode_lower
  have hpos_r : 0 < 1 - 16 * δ / 3 := by linarith
  obtain ⟨N₁, -, hasymp⟩ := exists_nat_threshold_four_rpow (mul_pos hC hpos_r) hδ₀ hδ₁
  refine ⟨max 4 (max N₀ N₁), fun n hn heven {K} hK t w ℓ hw hℓ1 hℓn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hwIcc : 1 ≤ w ∧ w ≤ n := near_three_quarters_mem_Icc (by omega) hδ₁ hw
  have hthree_lo : (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (3 : ℝ) ^ w * (n.choose w : ℝ) := by
    have hnear := threePowChoose_ge_of_near_mode hn4 hδ₀ hδ₁ hw
    have hm := hmode n hn0
    have ha := hasymp n hn1
    have hsplit : (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) = (4 : ℝ) ^ (-δ * (n : ℝ)) * (4 : ℝ) ^ n := by
      rw [← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc
      (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) = (4 : ℝ) ^ (-δ * (n : ℝ)) * (4 : ℝ) ^ n := hsplit
      _ ≤ (C * (1 - 16 * δ / 3) / Real.sqrt n * (1 - 16 * δ / 3) ^ (δ * (n : ℝ))) *
            (4 : ℝ) ^ n := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = (1 - 16 * δ / 3) * (1 - 16 * δ / 3) ^ (δ * (n : ℝ)) *
            (C / Real.sqrt n * (4 : ℝ) ^ n) := by ring
      _ ≤ (1 - 16 * δ / 3) * (1 - 16 * δ / 3) ^ (δ * (n : ℝ)) *
            threePowChoose n ((3 * n) / 4) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ threePowChoose n w := hnear
  have hstat_le : weightStatDist n w * weightChainStepProb n K t w ℓ ≤ weightStatDist n ℓ := by
    have hsum := sum_weightStatDist_mul_weightChainStepProb heven hK t ℓ
    have hmem : w ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr hwIcc
    exact (Finset.single_le_sum (fun i _ ↦ mul_nonneg (weightStatDist_nonneg n i)
      (weightChainStepProb_nonneg hK t i ℓ)) hmem).trans_eq hsum
  have h4n_gt : 0 < (4 : ℝ) ^ n - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hstat_w_pos : 0 < weightStatDist n w := by
    rw [weightStatDist_def]
    simp only [hwIcc, and_self, ↓reduceIte]
    exact div_pos (lt_of_lt_of_le (by positivity) hthree_lo) h4n_gt
  have hstat_w_ge : (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) / ((4 : ℝ) ^ n - 1) ≤ weightStatDist n w := by
    rw [weightStatDist_def]
    simp only [hwIcc, and_self, ↓reduceIte]
    exact div_le_div_of_nonneg_right hthree_lo h4n_gt.le
  have hinv_le : weightChainStepProb n K t w ℓ ≤ weightStatDist n ℓ / weightStatDist n w :=
    (le_div_iff₀' hstat_w_pos).mpr hstat_le
  have hdiv_le : weightStatDist n ℓ / weightStatDist n w ≤
      ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) * weightStatDist n ℓ := by
    rw [div_eq_mul_inv, mul_comm (weightStatDist n ℓ)]
    refine mul_le_mul_of_nonneg_right ?_ (weightStatDist_nonneg n ℓ)
    have hinv := inv_anti₀ (div_pos (by positivity) h4n_gt) hstat_w_ge
    rwa [inv_div] at hinv
  have hpow_ratio : ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (4 : ℝ) ^ (δ * n) := by
    calc
      ((4 : ℝ) ^ n - 1) / (4 : ℝ) ^ ((1 - δ) * (n : ℝ))
          ≤ (4 : ℝ) ^ n / (4 : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (4 : ℝ) ^ (δ * n) := by
          rw [← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_sub (by norm_num)]
          congr 1; ring
  exact hinv_le.trans (hdiv_le.trans (mul_le_mul_of_nonneg_right hpow_ratio
    (weightStatDist_nonneg n ℓ)))

/-- **Lemma 3.3 (Cumulative bound from stationarity,
lines 698–701)**: if $|w - 3n/4| \le \delta n$ with $0 < \delta < 1/16$, then for all sufficiently
large even $n$, $P^t(w, [1, d]) \le \frac{4^{\delta n}}{4^n - 1} 3^d 2^{n H_2(d / n)}$ for every
$t \ge 0$ and $1 \le d \le n / 2$. -/
theorem weightChainLeProb_le_of_near_three_quarters {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 16) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ {K : (Bool × Bool) → (Bool × Bool) → ℝ},
      IsReversibleTwoBitKernel K → ∀ (t w d : ℕ),
        |(w : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n → 1 ≤ d → 2 * d ≤ n →
        weightChainLeProb n K t w d ≤
          (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by
  obtain ⟨N, hN⟩ := weightChainStepProb_le_of_near_three_quarters hδ₀ hδ₁
  refine ⟨max N 2, fun n hn heven {K} hK t w d hw hd1 hd2 ↦ ?_⟩
  have hn_ge : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hdn : d ≤ n := by omega
  have h4n_gt : 0 < (4 : ℝ) ^ n - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
    linarith
  have hterm : ∀ ℓ ∈ Finset.Icc 1 d, weightChainStepProb n K t w ℓ ≤
      (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d * (n.choose ℓ : ℝ) := fun ℓ hℓ ↦ by
    rw [Finset.mem_Icc] at hℓ
    have hstep := hN n hn_ge heven hK t w ℓ hw hℓ.1 (hℓ.2.trans hdn)
    have hℓ_le_n : 1 ≤ ℓ ∧ ℓ ≤ n := ⟨hℓ.1, hℓ.2.trans hdn⟩
    rw [weightStatDist_def] at hstep
    simp only [hℓ_le_n, and_self, ↓reduceIte] at hstep
    have h3_le : (3 : ℝ) ^ ℓ ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hℓ.2
    calc
      weightChainStepProb n K t w ℓ
          ≤ (4 : ℝ) ^ (δ * n) * ((3 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) / ((4 : ℝ) ^ n - 1)) := hstep
      _ = (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) := by ring
      _ ≤ (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d * (n.choose ℓ : ℝ) := by gcongr
  have hsum_le : weightChainLeProb n K t w d ≤
      (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
        ∑ ℓ ∈ Finset.Icc 1 d, (n.choose ℓ : ℝ) := by
    rw [weightChainLeProb_def, weightChainIntervalProb_def, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hball_eq : (TauCeti.hammingBallVolume 2 n d : ℝ) =
      ∑ ℓ ∈ Finset.range (d + 1), (n.choose ℓ : ℝ) := by
    rw [TauCeti.hammingBallVolume_def]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ by norm_num
  have hchoose_le : ∑ ℓ ∈ Finset.Icc 1 d, (n.choose ℓ : ℝ) ≤
      (TauCeti.hammingBallVolume 2 n d : ℝ) := by
    rw [hball_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ.2)
  have hr : (d : ℝ) / n ≤ 1 - 1 / (2 : ℝ) := by
    have hn0 : (0 : ℝ) < n := by positivity
    rw [show 1 - 1 / (2 : ℝ) = 1 / 2 by norm_num, div_le_div_iff₀ hn0 (by norm_num)]
    exact_mod_cast (by linarith : d * 2 ≤ 1 * n)
  have hent := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn1 hr
  exact hsum_le.trans (mul_le_mul_of_nonneg_left (hchoose_le.trans hent) (by positivity))

/-! ### 3. Hitting-Time Reduction -/

/-- Near-stationary weight window $\{w \in \{0, \dots, n\} : |w - 3n/4| \le \delta n\}$
(Section 3, lines 731–742). -/
def nearStationarySet (n : ℕ) (δ : ℝ) : Set (Fin (n + 1)) :=
  {u | |(u.1 : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n}

/-- Unfolding lemma for `nearStationarySet`. -/
lemma nearStationarySet_def (n : ℕ) (δ : ℝ) :
    nearStationarySet n δ = {u | |(u.1 : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n} := rfl

/-- Membership characterization of `nearStationarySet`. -/
@[simp, grind =]
lemma mem_nearStationarySet (n : ℕ) (δ : ℝ) (u : Fin (n + 1)) :
    u ∈ nearStationarySet n δ ↔ |(u.1 : ℝ) - 3 * (n : ℝ) / 4| ≤ δ * n := Iff.rfl

/-- Hitting-time tail probability $\mathbb{P}_{w_0}[T_{\mathrm{hit}}(S) > t]$ for the weight
Markov chain `P` started from `w₀ : Fin (n + 1)`. -/
noncomputable def weightChainHittingTailProb {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t : ℕ) : ℝ :=
  (weightChainPathLaw hn hK w₀).real
    {ω | (t : WithTop ℕ) <
      MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) S 0 ω}

/-- Unfolding lemma for `weightChainHittingTailProb`. -/
lemma weightChainHittingTailProb_def {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S : Set (Fin (n + 1))) (t : ℕ) :
    weightChainHittingTailProb hn hK w₀ S t =
      (weightChainPathLaw hn hK w₀).real
        {ω | (t : WithTop ℕ) <
          MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) S 0 ω} := rfl

private lemma weightChainPathLaw_eq {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) :
    weightChainPathLaw hn hK w₀ =
      markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK) := rfl

private lemma hittingAfter_coord_eq_nat_iff {α : Type*} (S : Set α) (ω : ℕ → α) (s : ℕ) :
    MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S 0 ω = (s : WithTop ℕ) ↔
      (∀ k < s, ω k ∉ S) ∧ ω s ∈ S := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hlt : (k : WithTop ℕ) <
          MeasureTheory.hittingAfter (fun j (ω : ℕ → α) ↦ ω j) S 0 ω := by
        rw [h]; exact_mod_cast hk
      exact MeasureTheory.notMem_of_lt_hittingAfter hlt (Nat.zero_le k)
    · have hne : MeasureTheory.hittingAfter (fun j (ω : ℕ → α) ↦ ω j) S 0 ω ≠ ⊤ := by
        simp [h]
      have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
      have huntop : (MeasureTheory.hittingAfter (fun j (ω : ℕ → α) ↦ ω j) S 0 ω).untopA = s := by
        rw [h]; rfl
      rwa [huntop] at hmem
  · rintro ⟨hnot, hmem⟩
    refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le s) hmem) ?_
    rw [← not_lt]
    intro hlt
    obtain ⟨j, hj, hjS⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
    exact hnot j hj.2 hjS

private lemma prefix_hittingAfter_preimage_eq {α : Type*} (S : Set α) (s : ℕ) :
    (fun (ω : ℕ → α) (i : Fin (s + 1)) ↦ ω i.1) ⁻¹'
        {v : Fin (s + 1) → α | (∀ k : Fin (s + 1), k.1 < s → v k ∉ S) ∧ v (Fin.last s) ∈ S} =
      {ω : ℕ → α |
        MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S 0 ω = (s : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, hittingAfter_coord_eq_nat_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk ↦ h1 ⟨k, Nat.lt_succ_of_lt hk⟩ hk, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk ↦ h1 k.1 hk, h2⟩

/-- General first-hit reduction inequality on `weightChainPathLaw`: any state event `E` whose
`(t - s)`-step probability from every `u ∈ S` (for `0 ≤ s ≤ t`) is bounded by `B ≥ 0` has
time-`t` probability bounded by `B + weightChainHittingTailProb hn hK w₀ S t`. -/
theorem weightChainPathLaw_real_eval_le_of_hittingAfter {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (S E : Set (Fin (n + 1))) (t : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s ≤ t, ∀ u ∈ S,
      ((weightChainMarkovKernel hn hK ^ (t - s)) u E).toReal ≤ B) :
    (weightChainPathLaw hn hK w₀).real {ω | ω t ∈ E} ≤
      B + weightChainHittingTailProb hn hK w₀ S t := by
  rw [weightChainHittingTailProb_def, weightChainPathLaw_eq]
  set κ := weightChainMarkovKernel hn hK
  set P : Measure (ℕ → Fin (n + 1)) := markovChainLaw (Measure.dirac w₀) κ
  let τ : (ℕ → Fin (n + 1)) → WithTop ℕ :=
    MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k) S 0
  let H : ℕ → Set (ℕ → Fin (n + 1)) := fun s ↦ {ω | τ ω = (s : WithTop ℕ)}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hEt : MeasurableSet {ω : ℕ → Fin (n + 1) | ω t ∈ E} := hE.preimage (measurable_pi_apply t)
  have hH_meas : ∀ s : ℕ, MeasurableSet (H s) := fun s ↦ by
    have hpre := prefix_hittingAfter_preimage_eq S s
    change MeasurableSet {ω : ℕ → Fin (n + 1) | τ ω = (s : WithTop ℕ)}
    rw [← hpre]
    exact (Set.toFinite _).measurableSet.preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hle_union : {ω : ℕ → Fin (n + 1) | τ ω ≤ (t : WithTop ℕ)} =
      ⋃ s ∈ Finset.range (t + 1), H s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, H]
    constructor
    · intro hle
      have hne : τ ω ≠ ⊤ := fun h ↦ by simp [h] at hle
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
      have hst : s ≤ t := by
        rw [← hs] at hle
        exact WithTop.coe_le_coe.mp hle
      exact ⟨s, Nat.lt_succ_of_le hst, hs.symm⟩
    · rintro ⟨s, hs, hEq⟩
      rw [hEq]
      exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hs)
  have hdisj : (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint H := by
    intro s₁ _ s₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    exact_mod_cast h₁.symm.trans h₂
  have hstep_bound : ∀ s ∈ Finset.range (t + 1),
      P ({ω | ω t ∈ E} ∩ H s) ≤ ENNReal.ofReal B * P (H s) := fun s hs ↦ by
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let A : Set (Fin (s + 1) → Fin (n + 1)) :=
      {v | (∀ k : Fin (s + 1), k.1 < s → v k ∉ S) ∧ v (Fin.last s) ∈ S}
    have hA : MeasurableSet A := (Set.toFinite A).measurableSet
    have hHs_eq : H s = (fun (ω : ℕ → Fin (n + 1)) (i : Fin (s + 1)) ↦ ω i.1) ⁻¹' A :=
      (prefix_hittingAfter_preimage_eq S s).symm
    have hshift_eq : (shift (Fin (n + 1)))^[s] ⁻¹' {y : ℕ → Fin (n + 1) | y (t - s) ∈ E} =
        {ω : ℕ → Fin (n + 1) | ω t ∈ E} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply, Nat.sub_add_cancel hst]
    have hEt_shift : MeasurableSet {y : ℕ → Fin (n + 1) | y (t - s) ∈ E} :=
      hE.preimage (measurable_pi_apply (t - s))
    have hmarkov :=
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac w₀) κ s hA
    rw [← hHs_eq] at hmarkov
    have hLH : P ({ω | ω t ∈ E} ∩ H s) =
        markovChainLaw ((P.restrict (H s)).map fun ω ↦ ω s) κ {y | y (t - s) ∈ E} := by
      calc
        P ({ω | ω t ∈ E} ∩ H s) = (P.restrict (H s)) {ω | ω t ∈ E} :=
          (Measure.restrict_apply hEt).symm
        _ = (P.restrict (H s)) ((shift (Fin (n + 1)))^[s] ⁻¹' {y | y (t - s) ∈ E}) := by
            rw [hshift_eq]
        _ = ((P.restrict (H s)).map (shift (Fin (n + 1)))^[s]) {y | y (t - s) ∈ E} :=
            (Measure.map_apply (measurable_shift_iterate s) hEt_shift).symm
        _ = markovChainLaw ((P.restrict (H s)).map fun ω ↦ ω s) κ {y | y (t - s) ∈ E} := by
            rw [hmarkov]
    rw [hLH]
    set μs : Measure (Fin (n + 1)) := (P.restrict (H s)).map fun ω ↦ ω s
    have hpre_eq : {y : ℕ → Fin (n + 1) | y (t - s) ∈ E} = (fun y ↦ y (t - s)) ⁻¹' E := rfl
    rw [hpre_eq, ← Measure.map_apply (measurable_pi_apply (t - s)) hE,
      Measure.markovChainLaw_map_eval, Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_fintype]
    have hterm : ∀ u : Fin (n + 1), (κ ^ (t - s)) u E * μs {u} ≤ ENNReal.ofReal B * μs {u} := by
      intro u
      by_cases huS : u ∈ S
      · have hlt_top : (κ ^ (t - s)) u E ≠ ⊤ := measure_ne_top _ E
        have hle_u : (κ ^ (t - s)) u E ≤ ENNReal.ofReal B := by
          rw [← ENNReal.ofReal_toReal hlt_top]
          exact ENNReal.ofReal_le_ofReal (hbound s hst u huS)
        gcongr
      · have hzero : μs {u} = 0 := by
          dsimp [μs]
          rw [Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton u),
            Measure.restrict_apply (measurableSet_singleton u |>.preimage (measurable_pi_apply s))]
          have hempty : ((fun ω : ℕ → Fin (n + 1) ↦ ω s) ⁻¹' {u}) ∩ H s = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and, H]
            intro hωs hτ
            have hmemS : ω s ∈ S := ((hittingAfter_coord_eq_nat_iff S ω s).mp hτ).2
            exact huS (hωs ▸ hmemS)
          rw [hempty, measure_empty]
        rw [hzero, mul_zero, mul_zero]
    calc
      ∑ u : Fin (n + 1), (κ ^ (t - s)) u E * μs {u}
          ≤ ∑ u : Fin (n + 1), ENNReal.ofReal B * μs {u} := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = ENNReal.ofReal B * ∑ u : Fin (n + 1), μs {u} := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal B * μs Set.univ := by
          congr 1
          have huniv := Measure.tsum_indicator_apply_singleton μs Set.univ MeasurableSet.univ
          simp only [Set.indicator_univ, tsum_fintype] at huniv
          exact huniv
      _ = ENNReal.ofReal B * P (H s) := by
          dsimp [μs]
          rw [Measure.map_apply (measurable_pi_apply s) MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hsub : {ω : ℕ → Fin (n + 1) | ω t ∈ E} ⊆
      ({ω : ℕ → Fin (n + 1) | ω t ∈ E} ∩ {ω : ℕ → Fin (n + 1) | τ ω ≤ (t : WithTop ℕ)}) ∪
        {ω : ℕ → Fin (n + 1) | (t : WithTop ℕ) < τ ω} := fun ω hω ↦ by
    rcases le_or_gt (τ ω) (t : WithTop ℕ) with hle | hgt
    · exact Or.inl ⟨hω, hle⟩
    · exact Or.inr hgt
  have hsplit_eq :
      {ω : ℕ → Fin (n + 1) | ω t ∈ E} ∩ {ω : ℕ → Fin (n + 1) | τ ω ≤ (t : WithTop ℕ)} =
        ⋃ s ∈ Finset.range (t + 1), ({ω : ℕ → Fin (n + 1) | ω t ∈ E} ∩ H s) := by
    rw [hle_union, Set.inter_iUnion₂]
  have hdisj_inter :
      (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint
        (fun s ↦ {ω : ℕ → Fin (n + 1) | ω t ∈ E} ∩ H s) :=
    fun s₁ hs₁ s₂ hs₂ hne ↦
      (hdisj hs₁ hs₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hle_part : P ({ω | ω t ∈ E} ∩ {ω | τ ω ≤ (t : WithTop ℕ)}) ≤ ENNReal.ofReal B := by
    rw [hsplit_eq, MeasureTheory.measure_biUnion_finset hdisj_inter
      (fun s _ ↦ hEt.inter (hH_meas s))]
    calc
      ∑ s ∈ Finset.range (t + 1), P ({ω | ω t ∈ E} ∩ H s)
          ≤ ∑ s ∈ Finset.range (t + 1), ENNReal.ofReal B * P (H s) := Finset.sum_le_sum hstep_bound
      _ = ENNReal.ofReal B * ∑ s ∈ Finset.range (t + 1), P (H s) := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal B * P {ω | τ ω ≤ (t : WithTop ℕ)} := by
          rw [hle_union, MeasureTheory.measure_biUnion_finset hdisj (fun s _ ↦ hH_meas s)]
      _ ≤ ENNReal.ofReal B * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal B := mul_one _
  have henn : P {ω | ω t ∈ E} ≤ ENNReal.ofReal B + P {ω | (t : WithTop ℕ) < τ ω} := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    gcongr
  have hfin_tail : P {ω | (t : WithTop ℕ) < τ ω} ≠ ⊤ := measure_ne_top P _
  have hfin_rhs : ENNReal.ofReal B + P {ω | (t : WithTop ℕ) < τ ω} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin_tail⟩
  calc
    P.real {ω | ω t ∈ E} = (P {ω | ω t ∈ E}).toReal := rfl
    _ ≤ (ENNReal.ofReal B + P {ω | (t : WithTop ℕ) < τ ω}).toReal :=
        ENNReal.toReal_mono hfin_rhs henn
    _ = B + P.real {ω | (t : WithTop ℕ) < τ ω} := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_tail, ENNReal.toReal_ofReal hB]; rfl

private lemma weightChainMarkovKernel_pow_singleton_toReal {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (s : ℕ) (w : Fin (n + 1)) {ℓ : ℕ} (hℓn : ℓ ≤ n) :
    ((weightChainMarkovKernel hn hK ^ s) w {⟨ℓ, Nat.lt_succ_of_le hℓn⟩}).toReal =
      weightChainStepProb n K s w.1 ℓ := by
  rw [weightChainMarkovKernel_pow_apply_singleton,
    ENNReal.toReal_ofReal (weightChainStepProb_nonneg hK s w.1 ℓ)]

private lemma weightChainPathLaw_real_eval_singleton {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (w₀ : Fin (n + 1)) {ℓ : ℕ} (hℓn : ℓ ≤ n) :
    (weightChainPathLaw hn hK w₀).real
        {ω | ω t ∈ ({⟨ℓ, Nat.lt_succ_of_le hℓn⟩} : Set (Fin (n + 1)))} =
      weightChainStepProb n K t w₀.1 ℓ := by
  rw [Measure.real_def, weightChainPathLaw_eq]
  have hpre : {ω : ℕ → Fin (n + 1) | ω t ∈ ({⟨ℓ, Nat.lt_succ_of_le hℓn⟩} : Set (Fin (n + 1)))} =
      (fun ω ↦ ω t) ⁻¹' {⟨ℓ, Nat.lt_succ_of_le hℓn⟩} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _),
    Measure.markovChainLaw_map_eval,
    Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
    lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton _)),
    weightChainMarkovKernel_pow_singleton_toReal hn hK t w₀ hℓn]

private lemma weightChainMarkovKernel_pow_leSet_toReal {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (s : ℕ) (w : Fin (n + 1)) {d : ℕ} (hdn : d ≤ n) :
    ((weightChainMarkovKernel hn hK ^ s) w {u : Fin (n + 1) | 1 ≤ u.1 ∧ u.1 ≤ d}).toReal =
      weightChainLeProb n K s w.1 d := by
  let E : Set (Fin (n + 1)) := {u : Fin (n + 1) | 1 ≤ u.1 ∧ u.1 ≤ d}
  have hsum_meas : (weightChainMarkovKernel hn hK ^ s) w E =
      ∑ u ∈ E.toFinset, ENNReal.ofReal (weightChainStepProb n K s w.1 u.1) := by
    have ht := Measure.tsum_indicator_apply_singleton ((weightChainMarkovKernel hn hK ^ s) w) E
      (Set.toFinite E).measurableSet
    rw [tsum_fintype] at ht
    rw [← ht]
    simp_rw [Set.indicator_apply]
    have hfilt : Finset.univ.filter (fun u : Fin (n + 1) ↦ u ∈ E) = E.toFinset := by
      ext u; simp
    rw [← Finset.sum_filter (p := fun u : Fin (n + 1) ↦ u ∈ E), hfilt]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact weightChainMarkovKernel_pow_apply_singleton hn hK s w u
  have hsum_eq : (∑ u ∈ E.toFinset, weightChainStepProb n K s w.1 u.1) =
      weightChainLeProb n K s w.1 d := by
    rw [weightChainLeProb_def, weightChainIntervalProb_def]
    refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Set.mem_toFinset, Set.mem_ofPred_eq, E] at hu
      exact Finset.mem_Icc.mpr hu
    · intro u₁ _ u₂ _ h; exact Fin.ext h
    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
      refine ⟨⟨ℓ, Nat.lt_succ_of_le (hℓ.2.trans hdn)⟩, ?_, rfl⟩
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, E]; exact hℓ
    · intro u _; rfl
  rw [hsum_meas, ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ weightChainStepProb_nonneg hK s w.1 u.1,
    hsum_eq, ENNReal.toReal_ofReal]
  rw [weightChainLeProb_def, weightChainIntervalProb_def]
  exact Finset.sum_nonneg fun ℓ _ ↦ weightChainStepProb_nonneg hK s w.1 ℓ

private lemma weightChainPathLaw_real_eval_leSet {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (t : ℕ) (w₀ : Fin (n + 1)) {d : ℕ} (hdn : d ≤ n) :
    (weightChainPathLaw hn hK w₀).real {ω | ω t ∈ {u : Fin (n + 1) | 1 ≤ u.1 ∧ u.1 ≤ d}} =
      weightChainLeProb n K t w₀.1 d := by
  let E : Set (Fin (n + 1)) := {u : Fin (n + 1) | 1 ≤ u.1 ∧ u.1 ≤ d}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [Measure.real_def, weightChainPathLaw_eq]
  have hpre : {ω : ℕ → Fin (n + 1) | ω t ∈ E} = (fun ω ↦ ω t) ⁻¹' E := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply t) hE, Measure.markovChainLaw_map_eval,
    Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_dirac' _ (Kernel.measurable_coe _ hE),
    weightChainMarkovKernel_pow_leSet_toReal hn hK t w₀ hdn]

/-- **Hitting-time reduction (pointwise, Section 3, lines 734–739)**: for any starting weight
$w_0 \in \{0, \dots, n\}$, $t \ge 0$, and $1 \le \ell \le n$,
$P^t(w_0, \ell) \le 4^{\delta n} \pi(\ell) + \mathbb{P}_{w_0}[T_{\mathrm{hit}}(S_\delta) > t]$. -/
theorem weightChainStepProb_le_stat_add_hittingTail {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 16) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ}
      (hK : IsReversibleTwoBitKernel K) (t : ℕ) (w₀ : Fin (n + 1)) (ℓ : ℕ),
      1 ≤ ℓ → ℓ ≤ n →
      weightChainStepProb n K t w₀.1 ℓ ≤
        (4 : ℝ) ^ (δ * n) * weightStatDist n ℓ +
          weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ) t := by
  obtain ⟨N, hN⟩ := weightChainStepProb_le_of_near_three_quarters hδ₀ hδ₁
  refine ⟨N, fun n hn_ge hn {K} hK t w₀ ℓ hℓ1 hℓn ↦ ?_⟩
  let E : Set (Fin (n + 1)) := {⟨ℓ, Nat.lt_succ_of_le hℓn⟩}
  have hB : 0 ≤ (4 : ℝ) ^ (δ * n) * weightStatDist n ℓ :=
    mul_nonneg (by positivity) (weightStatDist_nonneg n ℓ)
  have hbound : ∀ s ≤ t, ∀ u ∈ nearStationarySet n δ,
      ((weightChainMarkovKernel hn hK ^ (t - s)) u E).toReal ≤
        (4 : ℝ) ^ (δ * n) * weightStatDist n ℓ := fun s _ u hu ↦ by
    rw [weightChainMarkovKernel_pow_singleton_toReal hn hK (t - s) u hℓn]
    exact hN n hn_ge hn hK (t - s) u.1 ℓ (mem_nearStationarySet n δ u |>.mp hu) hℓ1 hℓn
  rw [← weightChainPathLaw_real_eval_singleton hn hK t w₀ hℓn]
  exact weightChainPathLaw_real_eval_le_of_hittingAfter hn hK w₀ (nearStationarySet n δ) E t hB
    hbound

/-- **Hitting-time reduction (cumulative, Section 3, lines 740–742)**: for any starting weight
$w_0 \in \{0, \dots, n\}$, $t \ge 0$, and $1 \le d \le n / 2$,
$P^t(w_0, [1, d]) \le \frac{4^{\delta n}}{4^n - 1} 3^d 2^{n H_2(d / n)} +
\mathbb{P}_{w_0}[T_{\mathrm{hit}}(S_\delta) > t]$. -/
theorem weightChainLeProb_le_entropy_add_hittingTail {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 16) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (hn : Even n) {K : (Bool × Bool) → (Bool × Bool) → ℝ}
      (hK : IsReversibleTwoBitKernel K) (t : ℕ) (w₀ : Fin (n + 1)) (d : ℕ),
      1 ≤ d → 2 * d ≤ n →
      weightChainLeProb n K t w₀.1 d ≤
        (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
          (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) +
          weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ) t := by
  obtain ⟨N, hN⟩ := weightChainLeProb_le_of_near_three_quarters hδ₀ hδ₁
  refine ⟨max N 2, fun n hn_ge hn {K} hK t w₀ d hd1 hd2 ↦ ?_⟩
  have hn_N : N ≤ n := le_trans (le_max_left _ _) hn_ge
  have hdn : d ≤ n := by omega
  have h4n_gt : 0 < (4 : ℝ) ^ n - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  let E : Set (Fin (n + 1)) := {u : Fin (n + 1) | 1 ≤ u.1 ∧ u.1 ≤ d}
  have hB : 0 ≤ (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by positivity
  have hbound : ∀ s ≤ t, ∀ u ∈ nearStationarySet n δ,
      ((weightChainMarkovKernel hn hK ^ (t - s)) u E).toReal ≤
        (4 : ℝ) ^ (δ * n) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
          (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := fun s _ u hu ↦ by
    rw [weightChainMarkovKernel_pow_leSet_toReal hn hK (t - s) u hdn]
    exact hN n hn_N hn hK (t - s) u.1 d (mem_nearStationarySet n δ u |>.mp hu) hd1 hd2
  rw [← weightChainPathLaw_real_eval_leSet hn hK t w₀ hdn]
  exact weightChainPathLaw_real_eval_le_of_hittingAfter hn hK w₀ (nearStationarySet n δ) E t hB
    hbound

end Papers.arxiv_2608_18536
