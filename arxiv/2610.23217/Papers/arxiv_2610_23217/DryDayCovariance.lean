module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.DryDayDoubleGF
public import Papers.arxiv_2610_23217.DryDayModel
public import Papers.arxiv_2610_23217.ShapeTransition

import Papers.arxiv_2610_23217.ContinuousIID
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Dry-Day Record-Maximum Covariance and Generating Functions

This module formalizes the power-series expansions of the rational and logarithmic generating
function factors, the exact finite-`n` series identity `C_q(n)`, and the covariance generating
function `∑_{n=0}^∞ C_q(n) v^n` of Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`).
It also publicly re-exports `DryDayDoubleGF` (`hasSum_doubleGF_wetRecordCount_prefixMax` and
`hasDerivAt_doubleGF`).

## Main declarations

- `Papers.«arxiv-2610.23217».hasSum_inv_one_sub_mul`: geometric expansion `(1 - v g)^{-1}`
  (`\label{expansion_v1}`).
- `Papers.«arxiv-2610.23217».hasSum_log_ratio_mixed`: logarithmic expansion
  `ln((1 - q v g) / (1 - q v))` (`\label{expansion_v2}`).
- `Papers.«arxiv-2610.23217».hasSum_cauchyProduct_mixed`: Cauchy product expansion of
  `(1 - v g)^{-1} ln((1 - q v g) / (1 - q v))` (`\label{GF_product}`).
- `Papers.«arxiv-2610.23217».recordMaxCov_eq_explicitRecordMaxCov`: exact covariance identity
  `C_q(n) = ∑_{k=1}^n (q^k / k) ∫_0^∞ (g(M)^{n - k} - g(M)^n) dM` (`\label{explicit_Cq}`).
- `Papers.«arxiv-2610.23217».hasSum_recordMaxCov_mul_pow` and
  `Papers.«arxiv-2610.23217».hasSum_recordMaxCov_mul_pow'`: generating function of `C_q(n)`
  (`\label{GF_Cq_final}`).

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (`\label{GF_Cq_final}`, `\label{explicit_Cq}`, lines 157–164)
  and End Matter §1B (`\label{expansion_v1}`, `\label{expansion_v2}`, `\label{GF_product}`,
  lines 371–384).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Power-Series Expansions of the Covariance Generating Function Integrand -/

/-- Geometric series expansion `(1 - v g)^{-1} = ∑_{k=0}^∞ v^k g^k` for `|v g| < 1`
(`Draft_prl_sub.tex`, End Matter §1B, `\label{expansion_v1}`). -/
theorem hasSum_inv_one_sub_mul {v g : ℝ} (hvg : |v * g| < 1) :
    HasSum (fun k : ℕ ↦ v ^ k * g ^ k) ((1 - v * g)⁻¹) := by
  have hgeom := hasSum_geometric_of_abs_lt_one hvg
  have heq : (fun k : ℕ ↦ (v * g) ^ k) = fun k : ℕ ↦ v ^ k * g ^ k := by
    ext k; exact mul_pow v g k
  rwa [heq] at hgeom

private lemma hasSum_ite_pow_div_nat {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ if k = 0 then 0 else x ^ k / (k : ℝ)) (-Real.log (1 - x)) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have h1 := (hasSum_nat_add_iff
    (f := fun k : ℕ ↦ if k = 0 then 0 else x ^ k / (k : ℝ)) 1).mp
    (by simpa [Nat.cast_add, Nat.cast_one] using hlog)
  simpa using h1

/-- Logarithmic power-series expansion
`ln((1 - q v g) / (1 - q v)) = ∑_{k=1}^∞ (q^k v^k / k) (1 - g^k)`
(`Draft_prl_sub.tex`, End Matter §1B, `\label{expansion_v2}`). -/
theorem hasSum_log_ratio_mixed {q v g : ℝ} (hqv : |q * v| < 1) (hqvg : |q * v * g| < 1) :
    HasSum
      (fun k : ℕ ↦ if k = 0 then 0 else (q ^ k * v ^ k / (k : ℝ)) * (1 - g ^ k))
      (Real.log ((1 - q * v * g) / (1 - q * v))) := by
  have h1 := hasSum_ite_pow_div_nat hqv
  have h2 := hasSum_ite_pow_div_nat hqvg
  have hsub := h1.sub h2
  have hterm :
      (fun k : ℕ ↦
        (if k = 0 then 0 else (q * v) ^ k / (k : ℝ)) -
          (if k = 0 then 0 else (q * v * g) ^ k / (k : ℝ))) =
      fun k : ℕ ↦ if k = 0 then 0 else (q ^ k * v ^ k / (k : ℝ)) * (1 - g ^ k) := by
    ext k
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [mul_pow, mul_pow]
      ring
  have hpos1 : 1 - q * v ≠ 0 := by linarith [(abs_lt.mp hqv).2]
  have hpos2 : 1 - q * v * g ≠ 0 := by linarith [(abs_lt.mp hqvg).2]
  rw [hterm] at hsub
  rw [Real.log_div hpos2 hpos1]
  convert hsub using 1
  ring

/-- Cauchy product expansion of `(1 - v g)^{-1} ln((1 - q v g) / (1 - q v))`
(`Draft_prl_sub.tex`, End Matter §1B, `\label{GF_product}`). -/
theorem hasSum_cauchyProduct_mixed {q v g : ℝ}
    (hvg : |v * g| < 1) (hqv : |q * v| < 1) (hqvg : |q * v * g| < 1) :
    HasSum
      (fun n : ℕ ↦ v ^ n *
        ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n - k) - g ^ n))
      ((1 - v * g)⁻¹ * Real.log ((1 - q * v * g) / (1 - q * v))) := by
  let a : ℕ → ℝ := fun k ↦ v ^ k * g ^ k
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (q ^ k * v ^ k / (k : ℝ)) * (1 - g ^ k)
  have ha : HasSum a ((1 - v * g)⁻¹) := hasSum_inv_one_sub_mul hvg
  have hb : HasSum b (Real.log ((1 - q * v * g) / (1 - q * v))) :=
    hasSum_log_ratio_mixed hqv hqvg
  have ha_norm : Summable fun k ↦ ‖a k‖ := by
    have heq : (fun k ↦ ‖a k‖) = fun k ↦ |v * g| ^ k := by
      ext k
      simp only [a, Real.norm_eq_abs, abs_mul, abs_pow]
      rw [← mul_pow]
    rw [heq]
    exact summable_geometric_of_lt_one (abs_nonneg _) hvg
  have hb_norm : Summable fun k ↦ ‖b k‖ := by
    have hdom : Summable fun k : ℕ ↦ |q * v| ^ k + |q * v * g| ^ k :=
      (summable_geometric_of_lt_one (abs_nonneg _) hqv).add
        (summable_geometric_of_lt_one (abs_nonneg _) hqvg)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
    cases k with
    | zero => simp [b]
    | succ m =>
      simp only [b, Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hterm_eq :
          (q ^ (m + 1) * v ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (1 - g ^ (m + 1)) =
            ((q * v) ^ (m + 1) - (q * v * g) ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) := by
        rw [mul_pow, mul_pow]; ring
      rw [hterm_eq, abs_div, Nat.abs_cast]
      calc |((q * v) ^ (m + 1) - (q * v * g) ^ (m + 1))| / ((m + 1 : ℕ) : ℝ)
          ≤ |((q * v) ^ (m + 1) - (q * v * g) ^ (m + 1))| :=
            div_le_self (abs_nonneg _) hm1
        _ ≤ |(q * v) ^ (m + 1)| + |(q * v * g) ^ (m + 1)| := abs_sub _ _
        _ = |q * v| ^ (m + 1) + |q * v * g| ^ (m + 1) := by rw [abs_pow, abs_pow]
  have hprod := hasSum_sum_range_mul_of_summable_norm hb_norm ha_norm
  rw [hb.tsum_eq, ha.tsum_eq, mul_comm] at hprod
  have hcoeff (n : ℕ) :
      ∑ j ∈ Finset.range (n + 1), b j * a (n - j) =
        v ^ n * ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n - k) - g ^ n) := by
    rw [Finset.sum_range_succ']
    simp only [b, ↓reduceIte, zero_mul, add_zero]
    have hbij :
        ∑ k ∈ Finset.range n,
          (if k + 1 = 0 then 0 else (q ^ (k + 1) * v ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
            (1 - g ^ (k + 1))) * a (n - (k + 1)) =
        ∑ k ∈ Finset.Icc 1 n, v ^ n * ((q ^ k / (k : ℝ)) * (g ^ (n - k) - g ^ n)) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun m hm ↦ by
          have hm' := Finset.mem_Icc.mp hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k hk ↦ ?_)
      have hklt : k < n := Finset.mem_range.mp hk
      have hsub_add : (n - (k + 1)) + (k + 1) = n := Nat.sub_add_cancel hklt
      simp only [a, Nat.succ_ne_zero, ↓reduceIte]
      calc ((q ^ (k + 1) * v ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 - g ^ (k + 1))) *
              (v ^ (n - (k + 1)) * g ^ (n - (k + 1)))
          = (v ^ (n - (k + 1)) * v ^ (k + 1)) *
              ((q ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
                (g ^ (n - (k + 1)) - g ^ (n - (k + 1)) * g ^ (k + 1))) := by ring
        _ = v ^ n * ((q ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (g ^ (n - (k + 1)) - g ^ n)) := by
            rw [← pow_add, ← pow_add, hsub_add]
    rw [hbij, ← Finset.mul_sum]
  simp_rw [hcoeff] at hprod
  exact hprod

/-! ### 2. Harmonic Binomial Identity -/

private lemma add_one_mul_choose_succ (n j : ℕ) :
    (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (m + 1) (k + 1), Nat.mul_add, ih (k + 1),
        Nat.add_one_mul (k + 1), ih k, Nat.choose_succ_succ m k]
      ring

private def weightedHarmonicDiff (q F : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
      ((q + (1 - q) * F) ^ n - F ^ m)

private def seriesDiff (q F : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (q ^ k / (k : ℝ)) * ((q + (1 - q) * F) ^ (n - k) - (q + (1 - q) * F) ^ n)

private lemma weightedHarmonicDiff_succ (q F : ℝ) (n : ℕ) :
    weightedHarmonicDiff q F (n + 1) =
      (q + (1 - q) * F) * weightedHarmonicDiff q F n +
        (q ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - (q + (1 - q) * F) ^ (n + 1)) := by
  let g : ℝ := q + (1 - q) * F
  have hstart :
      weightedHarmonicDiff q F (n + 1) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (j + 1) : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
            (harmonic (j + 1) : ℝ) * (g ^ (n + 1) - F ^ (j + 1)) := by
    rw [weightedHarmonicDiff, Finset.sum_range_succ']
    simp [harmonic_zero, g]
  have hchoose_split :
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) (j + 1) : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (harmonic (j + 1) : ℝ) * (g ^ (n + 1) - F ^ (j + 1)) =
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n (j + 1) : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (harmonic (j + 1) : ℝ) * (g ^ (n + 1) - F ^ (j + 1))) +
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (harmonic (j + 1) : ℝ) * (g ^ (n + 1) - F ^ (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have hsumA :
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n (j + 1) : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (harmonic (j + 1) : ℝ) * (g ^ (n + 1) - F ^ (j + 1))) =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          (q * (g ^ (n + 1) - F ^ m)) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero]
    simp only [zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [harmonic_zero, Rat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hpowq : q ^ (n - j) = q ^ (n - (j + 1)) * q := by
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
    rw [hpowq]
    ring
  have hharm_split :
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (harmonic (j + 1) : ℝ) * (g ^ (n + 1) - F ^ (j + 1))) =
      (∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          ((1 - q) * (g ^ (n + 1) - F ^ (m + 1)))) +
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * ((j : ℝ) + 1)⁻¹ * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (g ^ (n + 1) - F ^ (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [harmonic_succ]
    push_cast
    ring
  have hcomb :
      (∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          (q * (g ^ (n + 1) - F ^ m))) +
      (∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          ((1 - q) * (g ^ (n + 1) - F ^ (m + 1)))) =
      g * weightedHarmonicDiff q F n := by
    rw [← Finset.sum_add_distrib, weightedHarmonicDiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have halg :
        q * (g ^ (n + 1) - F ^ m) + (1 - q) * (g ^ (n + 1) - F ^ (m + 1)) =
          g * (g ^ n - F ^ m) := by
      dsimp only [g]
      ring
    calc (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
            (q * (g ^ (n + 1) - F ^ m)) +
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
            ((1 - q) * (g ^ (n + 1) - F ^ (m + 1)))
        = (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
            (q * (g ^ (n + 1) - F ^ m) + (1 - q) * (g ^ (n + 1) - F ^ (m + 1))) := by ring
      _ = g * ((Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
            (g ^ n - F ^ m)) := by rw [halg]; ring
  have hsumB2 :
      (∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * ((j : ℝ) + 1)⁻¹ * (1 - q) ^ (j + 1) * q ^ (n - j) *
          (g ^ (n + 1) - F ^ (j + 1))) =
      (q ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - g ^ (n + 1)) := by
    have hchoose_id (j : ℕ) :
        (Nat.choose n j : ℝ) * ((j : ℝ) + 1)⁻¹ =
          ((n + 1 : ℕ) : ℝ)⁻¹ * (Nat.choose (n + 1) (j + 1) : ℝ) := by
      have hreal : ((j : ℝ) + 1) * (Nat.choose (n + 1) (j + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
        exact_mod_cast add_one_mul_choose_succ n j
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hj1, hn1]
      linarith
    have hrew :
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * ((j : ℝ) + 1)⁻¹ * (1 - q) ^ (j + 1) * q ^ (n - j) *
            (g ^ (n + 1) - F ^ (j + 1))) =
        ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) (j + 1) : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
              (g ^ (n + 1) - F ^ (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hchoose_id j]
      ring
    have hbinom1 :
        ∑ m ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) m : ℝ) * (1 - q) ^ m * q ^ (n + 1 - m) = 1 := by
      calc ∑ m ∈ Finset.range (n + 2),
              (Nat.choose (n + 1) m : ℝ) * (1 - q) ^ m * q ^ (n + 1 - m)
          = ∑ m ∈ Finset.range (n + 1 + 1),
              (1 - q) ^ m * q ^ (n + 1 - m) * (Nat.choose (n + 1) m : ℝ) := by
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ((1 - q) + q) ^ (n + 1) := (add_pow (1 - q) q (n + 1)).symm
        _ = 1 := by rw [sub_add_cancel, one_pow]
    have hbinom2 :
        ∑ m ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) m : ℝ) * ((1 - q) * F) ^ m * q ^ (n + 1 - m) = g ^ (n + 1) := by
      have hg : (1 - q) * F + q = g := by dsimp only [g]; ring
      calc ∑ m ∈ Finset.range (n + 2),
              (Nat.choose (n + 1) m : ℝ) * ((1 - q) * F) ^ m * q ^ (n + 1 - m)
          = ∑ m ∈ Finset.range (n + 1 + 1),
              ((1 - q) * F) ^ m * q ^ (n + 1 - m) * (Nat.choose (n + 1) m : ℝ) := by
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ((1 - q) * F + q) ^ (n + 1) := (add_pow ((1 - q) * F) q (n + 1)).symm
        _ = g ^ (n + 1) := by rw [hg]
    have hfull :
        ∑ m ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) m : ℝ) * (1 - q) ^ m * q ^ (n + 1 - m) *
            (g ^ (n + 1) - F ^ m) = 0 := by
      have hsplit :
          (∑ m ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) m : ℝ) * (1 - q) ^ m * q ^ (n + 1 - m) *
              (g ^ (n + 1) - F ^ m)) =
          g ^ (n + 1) *
            (∑ m ∈ Finset.range (n + 2),
              (Nat.choose (n + 1) m : ℝ) * (1 - q) ^ m * q ^ (n + 1 - m)) -
          (∑ m ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) m : ℝ) * ((1 - q) * F) ^ m * q ^ (n + 1 - m)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_pow]
        ring
      rw [hsplit, hbinom1, hbinom2]
      ring
    rw [Finset.sum_range_succ'] at hfull
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
      Nat.succ_sub_succ_eq_sub] at hfull
    rw [hrew]
    have htail :
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (j + 1) : ℝ) * (1 - q) ^ (j + 1) * q ^ (n - j) *
            (g ^ (n + 1) - F ^ (j + 1))) =
        q ^ (n + 1) * (1 - g ^ (n + 1)) := by
      linarith
    rw [htail]
    ring
  rw [hstart, hchoose_split, hsumA, hharm_split, ← add_assoc, hcomb, hsumB2]

private lemma seriesDiff_succ (q F : ℝ) (n : ℕ) :
    seriesDiff q F (n + 1) =
      (q + (1 - q) * F) * seriesDiff q F n +
        (q ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (1 - (q + (1 - q) * F) ^ (n + 1)) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [seriesDiff, hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, add_comm]
  congr 1
  rw [seriesDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub, pow_succ', pow_succ']
  ring

private lemma weightedHarmonicDiff_eq_seriesDiff (q F : ℝ) (n : ℕ) :
    weightedHarmonicDiff q F n = seriesDiff q F n := by
  induction n with
  | zero => simp [weightedHarmonicDiff, seriesDiff, harmonic_zero]
  | succ n ih =>
    rw [weightedHarmonicDiff_succ, seriesDiff_succ, ih]

/-! ### 3. Exact Explicit Covariance Identity -/

private lemma measurable_prefixMax_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) := by
  by_cases hn : 0 < n
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) =
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) X := by
      ext ω; rw [prefixMax_of_pos _ hn]; simp
    rw [heq]
    exact Finset.measurable_sup' _ fun j _ ↦ hmeas j
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) = fun _ ↦ 0 := by
      ext ω; rw [prefixMax_def, dite_eq_right hn]
    rw [heq]
    exact measurable_const

private lemma measurable_wetRecordCount_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ wetRecordCount (fun j ↦ X j ω) n) := by
  classical
  simp only [wetRecordCount_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hset : MeasurableSet {ω | IsWetRecord (fun r ↦ X r ω) j} := by
    have heq : {ω | IsWetRecord (fun r ↦ X r ω) j} =
        {ω | 0 < X j ω} ∩ ⋂ r : {r : ℕ // r < j}, {ω | X r.1 ω < X j ω} := by
      ext ω; simp [isWetRecord_iff, ProbabilityTheory.isStrictRecord_iff]
    rw [heq]
    exact (measurableSet_lt measurable_const (hmeas j)).inter
      (MeasurableSet.iInter fun r ↦ measurableSet_lt (hmeas r.1) (hmeas j))
  have hite : (fun ω ↦ wetRecordIndicator (fun r ↦ X r ω) j) =
      fun ω ↦ if IsWetRecord (fun r ↦ X r ω) j then 1 else 0 := by
    ext ω; rw [wetRecordIndicator_def]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private lemma dryDayMixture_Iio_zero {q : ℝ} (μf : Measure ℝ) (hμf0 : μf (Set.Iic 0) = 0) :
    dryDayMixture q μf (Set.Iio 0) = 0 := by
  have hμf_neg : μf (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hμf0
  rw [dryDayMixture_def]
  simp [hμf_neg]

private lemma dryDayMixture_Ioi_inter {q : ℝ} (μf : Measure ℝ) (hμf0 : μf (Set.Iic 0) = 0)
    (s : Set ℝ) :
    dryDayMixture q μf (Set.Ioi 0 ∩ s) = ENNReal.ofReal (1 - q) * μf s := by
  have h0 : (0 : ℝ) ∉ Set.Ioi 0 ∩ s := fun h ↦ lt_irrefl 0 h.1
  have hμf_eq : μf (Set.Ioi 0 ∩ s) = μf s := by
    refine measure_congr ?_
    have hae : ∀ᵐ x ∂μf, x ∈ Set.Ioi 0 := by
      rw [ae_iff]
      have hset : {a | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 := by ext a; simp
      rw [hset]
      exact hμf0
    filter_upwards [hae] with x hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  rw [dryDayMixture_def]
  simp [h0, hμf_eq]

private lemma isProbabilityMeasure_wetDensityMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) :
    IsProbabilityMeasure (wetDensityMeasure f) := by
  refine ⟨?_⟩
  rw [wetDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg, hf_norm, ENNReal.ofReal_one]

private lemma wetDensityMeasure_Iic_zero (f : ℝ → ℝ) :
    wetDensityMeasure f (Set.Iic 0) = 0 := by
  rw [wetDensityMeasure_def, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, Set.Iic_inter_Ioi, Set.Ioc_eq_empty_of_le le_rfl, Measure.restrict_empty,
    lintegral_zero_measure]

private lemma nullSingletonClass_wetDensityMeasure (f : ℝ → ℝ) :
    NullSingletonClass (wetDensityMeasure f) := by
  refine ⟨fun x ↦ ?_⟩
  rw [wetDensityMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_restrict (measurableSet_singleton x)]
  have hzero : volume ({x} ∩ Set.Ioi (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

private lemma wetDensityMeasure_real_Ioc_zero {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    (wetDensityMeasure f).real (Set.Ioc 0 M) = wetCdf f M := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 M)] f :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg
  rw [measureReal_def, wetDensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
    ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set Set.Ioc_subset_Ioi_self) hae,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae), wetCdf_def]

private lemma wetDensityMeasure_Ioi_eq {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {t : ℝ} (ht : 0 ≤ t) :
    wetDensityMeasure f (Set.Ioi t) = ENNReal.ofReal (wetSurvival f t) := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi t)] f :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi ht) hf_nonneg
  rw [wetDensityMeasure_def, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht),
    ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set (Set.Ioi_subset_Ioi ht)) hae,
    wetSurvival_def]

private lemma wetCdf_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    0 ≤ wetCdf f M := by
  rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  exact measureReal_nonneg

private lemma wetCdf_le_one {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) (M : ℝ) :
    wetCdf f M ≤ 1 := by
  have : IsProbabilityMeasure (wetDensityMeasure f) :=
    isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M]
  exact measureReal_le_one

private lemma wetCdf_add_wetSurvival_eq_one {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    wetCdf f M + wetSurvival f M = 1 := by
  rw [wetCdf_def, wetSurvival_def,
    ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi hM)),
    Set.Ioc_union_Ioi_eq_Ioi hM, hf_norm]

private lemma wetSurvival_nonneg {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ wetSurvival f M := by
  rw [wetSurvival_def]
  exact integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi hM) hf_nonneg)

private lemma mixedCdf_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (M : ℝ) :
    0 ≤ mixedCdf q f M := by
  rw [mixedCdf_def]
  exact add_nonneg hq0 (mul_nonneg (sub_nonneg.mpr hq1) (wetCdf_nonneg hf_nonneg hf_int M))

private lemma mixedCdf_le_one {q : ℝ} (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1) (M : ℝ) :
    mixedCdf q f M ≤ 1 := by
  rw [mixedCdf_def]
  nlinarith [sub_nonneg.mpr hq1, wetCdf_le_one hf_nonneg hf_int hf_norm M]

private lemma measurable_wetCdf {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Measurable (wetCdf f) := by
  have hmono : Monotone (wetCdf f) := by
    intro a b hab
    have hb_ne_top : wetDensityMeasure f (Set.Ioc 0 b) ≠ ⊤ := by
      have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] f :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self hf_nonneg
      rw [wetDensityMeasure_def, withDensity_apply _ measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set Set.Ioc_subset_Ioi_self) hae]
      exact ENNReal.ofReal_ne_top
    rw [← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int a,
      ← wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int b]
    exact ENNReal.toReal_mono hb_ne_top (measure_mono (Set.Ioc_subset_Ioc_right hab))
  exact hmono.measurable

private lemma measurable_mixedCdf {q : ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Measurable (mixedCdf q f) := by
  have heq : mixedCdf q f = fun M ↦ q + (1 - q) * wetCdf f M := by
    ext M; rw [mixedCdf_def]
  rw [heq]
  exact measurable_const.add (measurable_const.mul (measurable_wetCdf hf_nonneg hf_int))

private lemma one_sub_pow_le_nat_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : 1 - x ^ (k + 1) = (1 - x ^ k) + x ^ k * (1 - x) := by ring
    have htle : x ^ k * (1 - x) ≤ 1 * (1 - x) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 hx1) (sub_nonneg.mpr hx1)
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

private lemma integrableOn_one_sub_wetCdf_pow {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (m : ℕ) :
    IntegrableOn (fun M ↦ 1 - (wetCdf f M) ^ m) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun M ↦ 1 - (wetCdf f M) ^ m)
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub ((measurable_wetCdf hf_nonneg hf_int).pow_const m)).aestronglyMeasurable
  refine (hsurv_int.const_mul (m : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hF0 := wetCdf_nonneg hf_nonneg hf_int M
  have hF1 := wetCdf_le_one hf_nonneg hf_int hf_norm M
  have hsub : 1 - wetCdf f M = wetSurvival f M := by
    linarith [wetCdf_add_wetSurvival_eq_one hf_int hf_norm (le_of_lt hM)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hF0 hF1)), ← hsub]
  exact one_sub_pow_le_nat_mul hF0 hF1 m

private lemma integrableOn_one_sub_mixedCdf_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (fun M ↦ 1 - (mixedCdf q f M) ^ n) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun M ↦ 1 - (mixedCdf q f M) ^ n)
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub ((measurable_mixedCdf hf_nonneg hf_int).pow_const n)).aestronglyMeasurable
  refine (hsurv_int.const_mul (n : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  have hg0 := mixedCdf_nonneg hq0 hq1 hf_nonneg hf_int M
  have hg1 := mixedCdf_le_one hq1 hf_nonneg hf_int hf_norm M
  have h1g : 1 - mixedCdf q f M ≤ wetSurvival f M := by
    rw [mixedCdf_eq_one_sub (wetCdf_add_wetSurvival_eq_one hf_int hf_norm (le_of_lt hM))]
    have hsurv0 := wetSurvival_nonneg hf_nonneg (le_of_lt hM)
    nlinarith [sub_nonneg.mpr hq1]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hg0 hg1))]
  exact le_trans (one_sub_pow_le_nat_mul hg0 hg1 n)
    (mul_le_mul_of_nonneg_left h1g (Nat.cast_nonneg n))

private lemma integrable_coord_of_dryDayMixture
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) (j : ℕ) :
    0 ≤ᵐ[P] X j ∧ Integrable (X j) P := by
  let μf := wetDensityMeasure f
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  have hmapj : P.map (X j) = dryDayMixture q μf := (hid j).map_eq.trans hmap
  have hneg0 : P {ω | X j ω < 0} = 0 := by
    have hset : {ω | X j ω < 0} = X j ⁻¹' Set.Iio 0 := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Iio,
      hmapj, dryDayMixture_Iio_zero μf hμf0]
  have hnn : 0 ≤ᵐ[P] X j := by
    change ∀ᵐ ω ∂P, 0 ≤ X j ω
    rw [ae_iff]
    have hcompl : {a | ¬ (0 ≤ X j a)} = {ω | X j ω < 0} := by ext a; simp
    rwa [hcompl]
  refine ⟨hnn, (hid j).aemeasurable_fst.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : (fun ω ↦ (‖X j ω‖ₑ)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (X j ω) := by
    filter_upwards [hnn] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
  rw [lintegral_congr_ae henorm,
    MeasureTheory.lintegral_eq_lintegral_meas_lt P hnn (hid j).aemeasurable_fst]
  have htail : (fun t : ℝ ↦ P {ω | t < X j ω}) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ ENNReal.ofReal ((1 - q) * wetSurvival f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hset : {ω | t < X j ω} = X j ⁻¹' Set.Ioi t := rfl
    have hIoi_inter : Set.Ioi (0 : ℝ) ∩ Set.Ioi t = Set.Ioi t :=
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt ht))
    rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Ioi,
      hmapj, ← hIoi_inter, dryDayMixture_Ioi_inter μf hμf0 (Set.Ioi t),
      wetDensityMeasure_Ioi_eq hf_nonneg hf_int (le_of_lt ht),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hq1)]
  rw [lintegral_congr_ae htail,
    ← ofReal_integral_eq_lintegral_ofReal (hsurv_int.const_mul (1 - q)) ?_]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (sub_nonneg.mpr hq1) (wetSurvival_nonneg hf_nonneg (le_of_lt ht))

private lemma integrable_prefixMax_and_wetRecordCount
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) (n : ℕ) :
    (0 ≤ᵐ[P] fun ω ↦ prefixMax (fun j ↦ X j ω) n) ∧
      Integrable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) P ∧
      Integrable (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P ∧
      Integrable (fun ω ↦ prefixMax (fun j ↦ X j ω) n *
        (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P := by
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hcoord (j : ℕ) := integrable_coord_of_dryDayMixture hq0 hq1 hf_nonneg hf_int hsurv_int
    hid hmap j
  have hnn_all : ∀ᵐ ω ∂P, ∀ j < n, 0 ≤ X j ω := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro _
    exact (hcoord j).1
  have hM_nn : 0 ≤ᵐ[P] fun ω ↦ prefixMax (fun j ↦ X j ω) n := by
    filter_upwards [hnn_all] with ω hω
    exact prefixMax_nonneg hω
  have hM_aem : AEStronglyMeasurable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) P :=
    (measurable_prefixMax_of hX'meas n).aestronglyMeasurable.congr
      (hae.mono fun ω hω ↦ by simp [hω])
  have hK_aem : AEStronglyMeasurable (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_wetRecordCount_of hX'meas n)).aestronglyMeasurable.congr
      (hae.mono fun ω hω ↦ by simp [hω])
  have hsum_int : ∀ m : ℕ, Integrable (fun ω ↦ ∑ j ∈ Finset.range m, X j ω) P := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hcoord k).2
  have hM_int : Integrable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) P := by
    refine (hsum_int n).mono' hM_aem ?_
    filter_upwards [hnn_all, hM_nn] with ω hω hM0
    rw [Real.norm_of_nonneg hM0]
    by_cases hn : 0 < n
    · rw [prefixMax_of_pos _ hn]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      exact Finset.single_le_sum (fun i hi ↦ hω i (Finset.mem_range.mp hi)) hj
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      simp [prefixMax_def, hn0]
  have hKbound (x : ℕ → ℝ) : wetRecordCount x n ≤ n := by
    classical
    rw [wetRecordCount_def]
    calc ∑ j ∈ Finset.range n, wetRecordIndicator x j
        ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ ↦ by
          rw [wetRecordIndicator_def]; split_ifs <;> norm_num
      _ = n := by simp
  have hK_int : Integrable (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P := by
    refine (integrable_const (n : ℝ)).mono' hK_aem ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hKbound _
  have hMK_int : Integrable (fun ω ↦ prefixMax (fun j ↦ X j ω) n *
      (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P := by
    refine (hM_int.norm.const_mul (n : ℝ)).mono' (hM_aem.mul hK_aem) ?_
    filter_upwards with ω
    have hK0 : 0 ≤ (wetRecordCount (fun j ↦ X j ω) n : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hK0]
    calc |prefixMax (fun j ↦ X j ω) n| * (wetRecordCount (fun j ↦ X j ω) n : ℝ)
        ≤ |prefixMax (fun j ↦ X j ω) n| * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hKbound _) (abs_nonneg _)
      _ = (n : ℝ) * |prefixMax (fun j ↦ X j ω) n| := by ring
  exact ⟨hM_nn, hM_int, hK_int, hMK_int⟩

private lemma covariance_eq_integral_mul_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → ℝ} (hA : Integrable A P) (hB : Integrable B P)
    (hAB : Integrable (fun ω ↦ A ω * B ω) P) :
    ProbabilityTheory.covariance A B P =
      (∫ ω, A ω * B ω ∂P) - (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) := by
  simp_rw [ProbabilityTheory.covariance, sub_mul, mul_sub]
  repeat rw [integral_sub]
  · simp_rw [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  · exact hB.const_mul _
  · exact integrable_const _
  · exact hAB
  · exact hA.mul_const _
  · exact hAB.sub (hA.mul_const _)
  · exact (hB.const_mul _).sub (integrable_const _)

private lemma integral_prefixMax_eq_integral_one_sub_mixedCdf_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, prefixMax (fun j ↦ X j ω) n ∂P =
      ∫ M in Set.Ioi (0 : ℝ), (1 - (mixedCdf q f M) ^ n) := by
  let μf := wetDensityMeasure f
  have hprob := isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  have hmix_prob : IsProbabilityMeasure (dryDayMixture q μf) :=
    isProbabilityMeasure_dryDayMixture hq0 hq1 μf
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hindX' : iIndepFun X' P := hind.congr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hmapX' (j : ℕ) : P.map (X' j) = dryDayMixture q μf := by
    rw [← Measure.map_congr (hid j).aemeasurable_fst.ae_eq_mk, (hid j).map_eq, hmap]
  obtain ⟨hM_nn, hM_int, _, _⟩ := integrable_prefixMax_and_wetRecordCount hq0 hq1 hf_nonneg
    hf_int hsurv_int hid hmap n
  let Mfn : Ω → ℝ := fun ω ↦ prefixMax (fun j ↦ X j ω) n
  let Mfn' : Ω → ℝ := fun ω ↦ prefixMax (fun j ↦ X' j ω) n
  have hMfn'_meas : Measurable Mfn' := measurable_prefixMax_of hX'meas n
  have hM_ae : Mfn =ᵐ[P] Mfn' := hae.mono fun ω hω ↦ by simp [Mfn, Mfn', hω]
  have hM_aem : AEMeasurable Mfn P := hMfn'_meas.aemeasurable.congr hM_ae.symm
  have htail (M : ℝ) (hM : 0 < M) :
      P {ω | M < Mfn ω} = ENNReal.ofReal (1 - (mixedCdf q f M) ^ n) := by
    have hset_ae : {ω | M < Mfn ω} =ᵐ[P] {ω | M < Mfn' ω} := by
      filter_upwards [hM_ae] with ω hω
      simp [hω]
    have hcompl : {ω | M < Mfn' ω} = {ω | Mfn' ω ≤ M}ᶜ := by ext ω; simp
    have hIic : {ω | Mfn' ω ≤ M} = ⋂ j ∈ Finset.range n, X' j ⁻¹' Set.Iic M := by
      ext ω
      simp only [Mfn', prefixMax_le_iff hn, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        Set.mem_preimage, Set.mem_Iic]
    have hle_meas : P {ω | Mfn' ω ≤ M} = ENNReal.ofReal ((mixedCdf q f M) ^ n) := by
      rw [hIic, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindX' (Finset.range n)
        (sets := fun _ ↦ Set.Iic M) (fun _ _ ↦ measurableSet_Iic)]
      have hterm (j : ℕ) (_hj : j ∈ Finset.range n) :
          P (X' j ⁻¹' Set.Iic M) = ENNReal.ofReal (mixedCdf q f M) := by
        rw [← Measure.map_apply (hX'meas j) measurableSet_Iic, hmapX' j]
        have hsplit : Set.Iic M = Set.Iic 0 ∪ Set.Ioc 0 M :=
          (Set.Iic_union_Ioc_eq_Iic (le_of_lt hM)).symm
        have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 M) := Set.Iic_disjoint_Ioc le_rfl
        have hIoc_inter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 M = Set.Ioc 0 M :=
          Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
        have hreal : (dryDayMixture q μf).real (Set.Iic M) = mixedCdf q f M := by
          rw [hsplit, measureReal_union hdisj measurableSet_Ioc, measureReal_def,
            dryDayMixture_def, add_apply, smul_apply, smul_apply,
            Measure.dirac_apply' _ measurableSet_Iic,
            Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Pi.one_apply,
            smul_eq_mul, mul_one, hμf0, smul_zero, add_zero,
            ENNReal.toReal_ofReal hq0, measureReal_def, ← hIoc_inter, ← dryDayMixture_def,
            dryDayMixture_Ioi_inter μf hμf0 (Set.Ioc 0 M), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), ← measureReal_def,
            wetDensityMeasure_real_Ioc_zero hf_nonneg hf_int M, mixedCdf_def]
        rw [measureReal_def] at hreal
        have hof := congrArg ENNReal.ofReal hreal
        rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
        ENNReal.ofReal_pow (mixedCdf_nonneg hq0 hq1 hf_nonneg hf_int M)]
    have hMfn'_Iic : MeasurableSet {ω | Mfn' ω ≤ M} := hMfn'_meas measurableSet_Iic
    rw [measure_congr hset_ae, hcompl, measure_compl hMfn'_Iic (measure_ne_top P _),
      measure_univ, hle_meas, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (mixedCdf_nonneg hq0 hq1 hf_nonneg hf_int M) n)]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Mfn ω) ∂P =
      ENNReal.ofReal (∫ M in Set.Ioi (0 : ℝ), (1 - (mixedCdf q f M) ^ n)) := by
    rw [MeasureTheory.lintegral_eq_lintegral_meas_lt P hM_nn hM_aem]
    have hcongr : (fun M : ℝ ↦ P {ω | M < Mfn ω}) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun M ↦ ENNReal.ofReal (1 - (mixedCdf q f M) ^ n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
      exact htail M hM
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_one_sub_mixedCdf_pow hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int n) ?_]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M _
    exact sub_nonneg.mpr (pow_le_one₀ (mixedCdf_nonneg hq0 hq1 hf_nonneg hf_int M)
      (mixedCdf_le_one hq1 hf_nonneg hf_int hf_norm M))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hM_int, hlint,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae ?_)]
  · have hneg0 : ∫⁻ ω, ENNReal.ofReal (-Mfn ω) ∂P = 0 := by
      have hcongr0 : (fun ω ↦ ENNReal.ofReal (-Mfn ω)) =ᵐ[P] fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [hM_nn] with ω hω
        exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hω)
      rw [lintegral_congr_ae hcongr0, lintegral_zero]
    rw [hneg0, ENNReal.toReal_zero, sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M _
    exact sub_nonneg.mpr (pow_le_one₀ (mixedCdf_nonneg hq0 hq1 hf_nonneg hf_int M)
      (mixedCdf_le_one hq1 hf_nonneg hf_int hf_norm M))

private lemma integrableOn_finset_sum_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ ∑ i ∈ s, g i M) (Set.Ioi 0) ∧
      ∫ M in Set.Ioi (0 : ℝ), ∑ i ∈ s, g i M = ∑ i ∈ s, ∫ M in Set.Ioi (0 : ℝ), g i M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hint i (Finset.mem_insert.mpr (Or.inr hi))
    exact ⟨(hint a (Finset.mem_insert_self a s)).add h1,
      by rw [integral_add (hint a (Finset.mem_insert_self a s)) h1, h2]⟩

/-- **Exact finite-`n` covariance identity (`\label{explicit_Cq}`):** for `0 ≤ q ≤ 1`, a valid
wet-day density `f` with finite first tail moment, and i.i.d. observations `X` distributed as
`dryDayMixture q (wetDensityMeasure f)`, `recordMaxCov P X n = explicitRecordMaxCov q f n`. -/
theorem recordMaxCov_eq_explicitRecordMaxCov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) (n : ℕ) :
    recordMaxCov P X n = explicitRecordMaxCov q f n := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [recordMaxCov_zero, explicitRecordMaxCov_zero]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rcases eq_or_lt_of_le hq0 with rfl | hq0_pos
  · have hmix0 : dryDayMixture 0 (wetDensityMeasure f) = wetDensityMeasure f := by
      rw [dryDayMixture_def, ENNReal.ofReal_zero, zero_smul, zero_add, sub_zero,
        ENNReal.ofReal_one, one_smul]
    have hmap0 : P.map (X 0) = wetDensityMeasure f := hmap.trans hmix0
    have : NullSingletonClass (P.map (X 0)) := by
      rw [hmap0]; exact nullSingletonClass_wetDensityMeasure f
    have hpos : ∀ᵐ ω ∂P, ∀ j < n, 0 < X j ω := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro _
      rw [ae_iff]
      have hset : {a | ¬ (0 < X j a)} = X j ⁻¹' Set.Iic 0 := by ext a; simp
      rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst measurableSet_Iic,
        (hid j).map_eq, hmap0, wetDensityMeasure_Iic_zero]
    obtain ⟨_, hM_int, _, _⟩ := integrable_prefixMax_and_wetRecordCount le_rfl hq1 hf_nonneg
      hf_int hsurv_int hid hmap n
    rw [recordMaxCov_eq_zero_of_continuous hind hid hn hM_int hpos, explicitRecordMaxCov_def]
    refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
    have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [zero_pow hk1]
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have hmix1 : dryDayMixture 1 (wetDensityMeasure f) = Measure.dirac 0 := by
      rw [dryDayMixture_def, ENNReal.ofReal_one, one_smul, sub_self, ENNReal.ofReal_zero,
        zero_smul, add_zero]
    have hdry : ∀ᵐ ω ∂P, ∀ j < n, X j ω = 0 := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro _
      rw [ae_iff]
      have hset : {a | ¬ (X j a = 0)} = X j ⁻¹' ({(0 : ℝ)}ᶜ) := rfl
      rw [hset, ← Measure.map_apply_of_aemeasurable (hid j).aemeasurable_fst
          (measurableSet_singleton (0 : ℝ)).compl,
        (hid j).map_eq, hmap, hmix1,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
      simp
    have hMK0 : ∀ᵐ ω ∂P,
        prefixMax (fun j ↦ X j ω) n = 0 ∧ wetRecordCount (fun j ↦ X j ω) n = 0 := by
      filter_upwards [hdry] with ω hω
      exact (wetRecordCount_and_prefixMax_eq_zero_of_all_dry hω).symm
    have hcov0 : recordMaxCov P X n = 0 := by
      rw [recordMaxCov_def, ProbabilityTheory.covariance]
      have hmeanM : ∫ ω', prefixMax (fun j ↦ X j ω') n ∂P = 0 := by
        rw [integral_congr_ae (hMK0.mono fun _ h ↦ h.1), integral_zero]
      have hmeanK : ∫ ω', (wetRecordCount (fun j ↦ X j ω') n : ℝ) ∂P = 0 := by
        have hK0 : (fun ω' ↦ (wetRecordCount (fun j ↦ X j ω') n : ℝ)) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
          hMK0.mono fun _ h ↦ by simp [h.2]
        rw [integral_congr_ae hK0, integral_zero]
      have hint0 : (fun ω ↦
          (prefixMax (fun j ↦ X j ω) n - ∫ ω', prefixMax (fun j ↦ X j ω') n ∂P) *
            ((wetRecordCount (fun j ↦ X j ω) n : ℝ) -
              ∫ ω', (wetRecordCount (fun j ↦ X j ω') n : ℝ) ∂P)) =ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hMK0] with ω hω
        simp [hω.1, hω.2, hmeanM, hmeanK]
      rw [integral_congr_ae hint0, integral_zero]
    have hexp0 : explicitRecordMaxCov 1 f n = 0 := by
      rw [explicitRecordMaxCov_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmix_eq : ∀ M, mixedCdf 1 f M = 1 := fun M ↦ by simp [mixedCdf_def]
      simp [hmix_eq]
    rw [hcov0, hexp0]
  let μf := wetDensityMeasure f
  have hprob := isProbabilityMeasure_wetDensityMeasure hf_nonneg hf_int hf_norm
  have hμf0 : μf (Set.Iic 0) = 0 := wetDensityMeasure_Iic_zero f
  have hnull : NullSingletonClass μf := nullSingletonClass_wetDensityMeasure f
  obtain ⟨_, hM_int, hK_int, hMK_int⟩ := integrable_prefixMax_and_wetRecordCount hq0 hq1 hf_nonneg
    hf_int hsurv_int hid hmap n
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  have hM_aem : AEStronglyMeasurable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) P :=
    (measurable_prefixMax_of hX'meas n).aestronglyMeasurable.congr
      (hae.mono fun ω hω ↦ by simp [hω])
  have hK_aem : AEStronglyMeasurable (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ)) P :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_wetRecordCount_of hX'meas n)).aestronglyMeasurable.congr
      (hae.mono fun ω hω ↦ by simp [hω])
  have hMK_exp :
      ∫ ω, prefixMax (fun j ↦ X j ω) n * (wetRecordCount (fun j ↦ X j ω) n : ℝ) ∂P =
        ∑ m ∈ Finset.range (n + 1),
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
            ∫ M in Set.Ioi (0 : ℝ), (1 - (wetCdf f M) ^ m) := by
    let φ : ℕ × ℝ → ℝ := fun p ↦ p.2 * (p.1 : ℝ)
    have hφ_meas : Measurable φ := measurable_snd.mul (Measurable.of_discrete.comp measurable_fst)
    have hcomp := integral_comp_wetRecordCount_prefixMax hq0_pos hq1_lt hμf0 hind hid hmap n
      hφ_meas hMK_int
    have hcond (m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
        ∫ ω, prefixMax (fun j ↦ X j ω) n * (wetRecordCount (fun j ↦ X j ω) n : ℝ)
            ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) =
          (harmonic m : ℝ) * ∫ M in Set.Ioi (0 : ℝ), (1 - (wetCdf f M) ^ m) := by
      have hm' := Finset.mem_Icc.mp hm
      have hind_m := indepFun_wetRecordCount_prefixMax_cond_wetDayCount hq0_pos hq1_lt hμf0 hind hid
        hmap hm'.1 hm'.2
      have hind_m' : IndepFun (fun ω ↦ prefixMax (fun j ↦ X j ω) n)
          (fun ω ↦ (wetRecordCount (fun j ↦ X j ω) n : ℝ))
          (P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) :=
        hind_m.symm.comp measurable_id Measurable.of_discrete
      rw [hind_m'.integral_fun_mul_eq_mul_integral (hM_aem.mono_ac cond_absolutelyContinuous)
          (hK_aem.mono_ac cond_absolutelyContinuous),
        condExp_prefixMax_eq_integral_one_sub_wetCdf_pow hq0_pos hq1_lt hf_nonneg hf_int hf_norm
          hsurv_int hind hid hmap hm'.1 hm'.2,
        condExp_wetRecordCount_eq_harmonic hq0_pos hq1_lt hμf0 hind hid hmap hm'.1 hm'.2, mul_comm]
    dsimp only [φ] at hcomp
    rw [hcomp]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [Finset.sum_range_succ']
    simp only [harmonic_zero, Rat.cast_zero, mul_zero, zero_mul, add_zero]
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [hcond (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk'⟩)]
    simp only [Nat.succ_eq_add_one]
    ring
  have hK_exp :
      ∫ ω, (wetRecordCount (fun j ↦ X j ω) n : ℝ) ∂P =
        ∑ m ∈ Finset.range (n + 1),
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) := by
    let φ : ℕ × ℝ → ℝ := fun p ↦ (p.1 : ℝ)
    have hφ_meas : Measurable φ := Measurable.of_discrete.comp measurable_fst
    have hcomp := integral_comp_wetRecordCount_prefixMax hq0_pos hq1_lt hμf0 hind hid hmap n
      hφ_meas hK_int
    dsimp only [φ] at hcomp
    rw [hcomp]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [Finset.sum_range_succ']
    simp only [harmonic_zero, Rat.cast_zero, mul_zero, add_zero]
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [condExp_wetRecordCount_eq_harmonic hq0_pos hq1_lt hμf0 hind hid hmap (Nat.succ_pos k) hk']
  have hM_exp :
      ∫ ω, prefixMax (fun j ↦ X j ω) n ∂P =
        ∫ M in Set.Ioi (0 : ℝ), (1 - (mixedCdf q f M) ^ n) :=
    integral_prefixMax_eq_integral_one_sub_mixedCdf_pow hq0 hq1 hf_nonneg hf_int hf_norm
      hsurv_int hind hid hmap hn
  rw [recordMaxCov_def, covariance_eq_integral_mul_sub hM_int hK_int hMK_int, hMK_exp, hM_exp,
    hK_exp, mul_comm (∫ M in Set.Ioi (0 : ℝ), (1 - (mixedCdf q f M) ^ n)), Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hdiff (m : ℕ) :
      (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          (∫ M in Set.Ioi (0 : ℝ), (1 - (wetCdf f M) ^ m)) -
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          (∫ M in Set.Ioi (0 : ℝ), (1 - (mixedCdf q f M) ^ n)) =
      ∫ M in Set.Ioi (0 : ℝ),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          ((mixedCdf q f M) ^ n - (wetCdf f M) ^ m) := by
    have h1 := integrableOn_one_sub_wetCdf_pow hf_nonneg hf_int hf_norm hsurv_int m
    have h2 := integrableOn_one_sub_mixedCdf_pow hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int n
    have hsub : (∫ M in Set.Ioi (0 : ℝ), (1 - (wetCdf f M) ^ m)) -
          (∫ M in Set.Ioi (0 : ℝ), (1 - (mixedCdf q f M) ^ n)) =
        ∫ M in Set.Ioi (0 : ℝ), ((mixedCdf q f M) ^ n - (wetCdf f M) ^ m) := by
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun M _ ↦ by ring
    rw [← mul_sub, hsub, MeasureTheory.integral_const_mul]
  have hint_m (m : ℕ) :
      IntegrableOn
        (fun M ↦ (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          ((mixedCdf q f M) ^ n - (wetCdf f M) ^ m)) (Set.Ioi 0) := by
    have h1 := integrableOn_one_sub_wetCdf_pow hf_nonneg hf_int hf_norm hsurv_int m
    have h2 := integrableOn_one_sub_mixedCdf_pow hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int n
    have hdiff_int : IntegrableOn (fun M ↦ (mixedCdf q f M) ^ n - (wetCdf f M) ^ m)
        (Set.Ioi 0) := by
      refine (h1.sub h2).congr_fun (fun M _ ↦ by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioi
    exact hdiff_int.const_mul _
  simp_rw [hdiff]
  rw [← (integrableOn_finset_sum_mem (Finset.range (n + 1)) _ fun m _ ↦ hint_m m).2]
  have hcongr_harm :
      (fun M : ℝ ↦ ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
          ((mixedCdf q f M) ^ n - (wetCdf f M) ^ m)) =
      fun M : ℝ ↦ seriesDiff q (wetCdf f M) n := by
    funext M
    have hwh : weightedHarmonicDiff q (wetCdf f M) n =
        ∑ m ∈ Finset.range (n + 1),
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (harmonic m : ℝ) *
            ((mixedCdf q f M) ^ n - (wetCdf f M) ^ m) := by
      rw [weightedHarmonicDiff]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mixedCdf_def]
    rw [← hwh, weightedHarmonicDiff_eq_seriesDiff]
  rw [hcongr_harm]
  have hint_k (k : ℕ) (_hk : k ∈ Finset.Icc 1 n) :
      IntegrableOn (fun M ↦ (q ^ k / (k : ℝ)) *
        ((mixedCdf q f M) ^ (n - k) - (mixedCdf q f M) ^ n)) (Set.Ioi 0) := by
    have h1 := integrableOn_one_sub_mixedCdf_pow hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int n
    have h2 := integrableOn_one_sub_mixedCdf_pow hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int (n - k)
    have hdiff_int :
        IntegrableOn (fun M ↦ (mixedCdf q f M) ^ (n - k) - (mixedCdf q f M) ^ n) (Set.Ioi 0) := by
      refine (h1.sub h2).congr_fun (fun M _ ↦ by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioi
    exact hdiff_int.const_mul _
  have hseries_eq :
      (fun M : ℝ ↦ seriesDiff q (wetCdf f M) n) =
        fun M : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
          (q ^ k / (k : ℝ)) * ((mixedCdf q f M) ^ (n - k) - (mixedCdf q f M) ^ n) := by
    funext M
    rw [seriesDiff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mixedCdf_def]
  rw [hseries_eq, (integrableOn_finset_sum_mem (Finset.Icc 1 n) _ hint_k).2,
    explicitRecordMaxCov_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]

/-! ### 4. Covariance Generating Function -/

private lemma mixedCdf_mem_Icc_of_survival {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) :
    mixedCdf q f M = 1 - (1 - q) * wetSurvival f M ∧
      0 ≤ mixedCdf q f M ∧ mixedCdf q f M ≤ 1 := by
  have hg_eq := mixedCdf_eq_one_sub (q := q) hsum
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine ⟨hg_eq, ?_, ?_⟩ <;> rw [hg_eq] <;> nlinarith

private lemma pow_sub_pow_bounds {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ g ^ (n - k) - g ^ n ∧ g ^ (n - k) - g ^ n ≤ (k : ℝ) * (1 - g) := by
  have hdiff : g ^ (n - k) - g ^ n = g ^ (n - k) * (1 - g ^ k) := by
    rw [show g ^ n = g ^ (n - k) * g ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]; ring
  have h1gk : 0 ≤ 1 - g ^ k := sub_nonneg.mpr (pow_le_one₀ hg0 hg1)
  have hber : 1 - g ^ k ≤ (k : ℝ) * (1 - g) := by
    have h := one_sub_mul_le_pow_real (x := 1 - g) (by linarith) k
    rw [sub_sub_cancel] at h; linarith
  refine ⟨by rw [hdiff]; exact mul_nonneg (pow_nonneg hg0 _) h1gk, ?_⟩
  rw [hdiff]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hg0 hg1) h1gk) (by linarith)
where
  one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
      1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      calc
        1 - ((m + 1 : ℕ) : ℝ) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
          push_cast; nlinarith [sq_nonneg x]
        _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
        _ = (1 - x) ^ (m + 1) := (pow_succ _ _).symm

private lemma integrableOn_mixedCdf_pow_diff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) {n k : ℕ} (hkn : k ≤ n) :
    IntegrableOn (fun M ↦ mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n) (Set.Ioi 0) := by
  have heq : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      mixedCdf q f M = 1 - (1 - q) * wetSurvival f M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    exact mixedCdf_eq_one_sub (hsum M hM)
  have hmix := (aestronglyMeasurable_const.sub (hint.aestronglyMeasurable.const_mul _)).congr
    (EventuallyEq.symm heq)
  refine (hint.const_mul ((k : ℝ) * (1 - q))).mono' ((hmix.pow _).sub (hmix.pow _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
  obtain ⟨hg_eq, hg0, hg1⟩ :=
    mixedCdf_mem_Icc_of_survival hq0 hq1 (hsum M hM) (hnonneg M hM) (hle1 M hM)
  obtain ⟨hlo, hhi⟩ := pow_sub_pow_bounds hg0 hg1 hkn
  rw [Real.norm_of_nonneg hlo]
  calc
    mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n ≤ (k : ℝ) * (1 - mixedCdf q f M) := hhi
    _ = (k : ℝ) * (1 - q) * wetSurvival f M := by rw [hg_eq]; ring

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ q / (1 - q) := by
  have hid : (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k = q - q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀' (sub_pos.mpr hq1)]; linarith [pow_nonneg hq0 (n + 1)]

private def covTermSum (q : ℝ) (f : ℝ → ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)

private lemma explicitRecordMaxCov_eq_integral_covTermSum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (covTermSum q f n) (Set.Ioi 0) ∧
      explicitRecordMaxCov q f n = ∫ M in Set.Ioi 0, covTermSum q f n M := by
  obtain ⟨hi1, hi2⟩ := integrableOn_finset_sum_mem (Finset.Icc 1 n) _ fun k hk ↦
    (integrableOn_mixedCdf_pow_diff hq0 hq1 hsum hnonneg hle1 hint
      (Finset.mem_Icc.mp hk).2).const_mul _
  refine ⟨hi1, ?_⟩
  rw [explicitRecordMaxCov_def]; dsimp only [covTermSum]
  rw [hi2]
  exact Finset.sum_congr rfl fun k _ ↦ (MeasureTheory.integral_const_mul _ _).symm

private lemma covTermSum_nonneg_and_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℝ → ℝ} {M : ℝ}
    (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) (n : ℕ) :
    0 ≤ covTermSum q f n M ∧ covTermSum q f n M ≤ q * wetSurvival f M := by
  obtain ⟨hg_eq, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival hq0 (le_of_lt hq1) hsum hs0 hs1
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (le_of_lt hq1)
  refine ⟨Finset.sum_nonneg fun k hk ↦ mul_nonneg (by positivity)
    (pow_sub_pow_bounds hg0 hg1 (Finset.mem_Icc.mp hk).2).1, ?_⟩
  calc
    covTermSum q f n M
      ≤ ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * ((k : ℝ) * (1 - mixedCdf q f M)) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (pow_sub_pow_bounds hg0 hg1 (Finset.mem_Icc.mp hk).2).2 (by positivity)
    _ = (1 - q) * wetSurvival f M * ∑ k ∈ Finset.Icc 1 n, q ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        rw [hg_eq]; field_simp [hkne]; ring
    _ ≤ (1 - q) * wetSurvival f M * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_geom_Icc_le hq0 hq1 n) (mul_nonneg h1q hs0)
    _ = q * wetSurvival f M := by field_simp [sub_ne_zero.mpr (ne_of_gt hq1)]

/-- **Covariance generating function (`\label{GF_Cq_final}`):** for `0 ≤ q ≤ 1`, `|v| < 1`,
and a valid wet-day survival function `wetSurvival f` integrable on `(0, ∞)`,
`∑_{n=0}^∞ explicitRecordMaxCov q f n * v^n` equals
`∫_0^∞ (1 - v g(M))⁻¹ ln((1 - q v g(M)) / (1 - q v)) dM`. -/
theorem hasSum_recordMaxCov_mul_pow {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hv : |v| < 1)
    {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    HasSum (fun n : ℕ ↦ explicitRecordMaxCov q f n * v ^ n)
      (∫ M in Set.Ioi (0 : ℝ),
        (1 - v * mixedCdf q f M)⁻¹ *
          Real.log ((1 - q * v * mixedCdf q f M) / (1 - q * v))) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · have hmix_eq : ∀ M, mixedCdf 1 f M = 1 := fun M ↦ by simp [mixedCdf_def]
    have h1v : 1 - 1 * v ≠ 0 := by
      have : v < 1 := (abs_lt.mp hv).2
      linarith
    have hrhs0 :
        ∫ M in Set.Ioi (0 : ℝ),
          (1 - v * mixedCdf 1 f M)⁻¹ *
            Real.log ((1 - 1 * v * mixedCdf 1 f M) / (1 - 1 * v)) = 0 := by
      simp [hmix_eq]
    have hlhs0 : (fun n : ℕ ↦ explicitRecordMaxCov 1 f n * v ^ n) = fun _ ↦ 0 := by
      funext n
      rw [explicitRecordMaxCov_def]
      simp [hmix_eq]
    rw [hrhs0, hlhs0]
    exact hasSum_zero
  have hint_eq := fun n ↦ explicitRecordMaxCov_eq_integral_covTermSum hq0 hq1
    hsum hnonneg hle1 hsurv_int n
  have hterm_int (n : ℕ) :
      explicitRecordMaxCov q f n * v ^ n = ∫ M in Set.Ioi (0 : ℝ), v ^ n * covTermSum q f n M := by
    rw [(hint_eq n).2, MeasureTheory.integral_const_mul, mul_comm]
  rw [funext hterm_int]
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n M ↦ |v| ^ n * (q * wetSurvival f M))
    (fun n ↦ (hint_eq n).1.aestronglyMeasurable.const_mul (v ^ n)) ?_ ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨h0, hle⟩ := covTermSum_nonneg_and_le hq0 hq1_lt (hsum M hM) (hnonneg M hM) (hle1 M hM) n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg v) n)
  · filter_upwards with M
    exact (summable_geometric_of_lt_one (abs_nonneg v) hv).mul_right (q * wetSurvival f M)
  · have htsum : (fun M : ℝ ↦ ∑' n : ℕ, |v| ^ n * (q * wetSurvival f M)) =
        fun M ↦ (1 - |v|)⁻¹ * (q * wetSurvival f M) := by
      funext M
      rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg v) hv]
    rw [htsum]
    exact (hsurv_int.const_mul q).const_mul (1 - |v|)⁻¹
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨_, hg0, hg1⟩ := mixedCdf_mem_Icc_of_survival hq0 hq1 (hsum M hM)
      (hnonneg M hM) (hle1 M hM)
    have hvg : |v * mixedCdf q f M| < 1 := by
      rw [abs_mul, abs_of_nonneg hg0]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hg1) hv
    have hqv : |q * v| < 1 := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1_lt)) hv
    have hqvg : |q * v * mixedCdf q f M| < 1 := by
      rw [abs_mul, abs_of_nonneg hg0]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hg1) hqv
    exact hasSum_cauchyProduct_mixed hvg hqv hqvg

/-- **Covariance generating function for an i.i.d. dry-day process (`\label{GF_Cq_final}`):**
for `0 ≤ q ≤ 1`, `|v| < 1`, a valid wet-day density `f` with finite first tail moment, and
i.i.d. observations `X` distributed as `dryDayMixture q (wetDensityMeasure f)`,
`∑_{n=0}^∞ recordMaxCov P X n * v^n` equals
`∫_0^∞ (1 - v g(M))⁻¹ ln((1 - q v g(M)) / (1 - q v)) dM`. -/
theorem hasSum_recordMaxCov_mul_pow'
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hv : |v| < 1) {f : ℝ → ℝ}
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_norm : ∫ x in Set.Ioi 0, f x = 1)
    (hsurv_int : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q (wetDensityMeasure f)) :
    HasSum (fun n : ℕ ↦ recordMaxCov P X n * v ^ n)
      (∫ M in Set.Ioi (0 : ℝ),
        (1 - v * mixedCdf q f M)⁻¹ *
          Real.log ((1 - q * v * mixedCdf q f M) / (1 - q * v))) := by
  have hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1 := fun M hM ↦
    wetCdf_add_wetSurvival_eq_one hf_int hf_norm (le_of_lt hM)
  have hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M := fun M hM ↦
    wetSurvival_nonneg hf_nonneg (le_of_lt hM)
  have hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1 := fun M hM ↦ by
    have hF0 := wetCdf_nonneg hf_nonneg hf_int M
    linarith [hsum M hM]
  have heq : (fun n : ℕ ↦ recordMaxCov P X n * v ^ n) =
      fun n : ℕ ↦ explicitRecordMaxCov q f n * v ^ n := by
    funext n
    rw [recordMaxCov_eq_explicitRecordMaxCov hq0 hq1 hf_nonneg hf_int hf_norm hsurv_int
      hind hid hmap n]
  rw [heq]
  exact hasSum_recordMaxCov_mul_pow hq0 hq1 hv hsum hnonneg hle1 hsurv_int

end Papers.arxiv_2610_23217
