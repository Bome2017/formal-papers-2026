module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.Asymptotics.PowerLogSum
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Partial-Sum, Tail, and Logarithmic Cesàro Limit Laws

This module formalizes the 1-indexed partial-sum, series-tail, consecutive-ratio, and logarithmic
Cesàro limit laws from the first half of the Appendix of Oraby and Telcs (`arXiv:2609.30648`,
lines 523–696), including fractional power sums and tails, harmonic sums, Cesàro–Stolz ratio
transfer for divergent partial sums and convergent series tails, consecutive-ratio asymptotics, and
logarithmic Cesàro averages in `ℝ` and `EReal`.

## Main declarations

- `Papers.«arxiv-2609.30648».partialSum1`, `Papers.«arxiv-2609.30648».tailSum1`: 1-indexed partial
  sums $\widehat{S}_n = \sum_{k=1}^n x_k$ and series remainders
  $\widehat{R}_n = \sum_{k=n}^\infty x_k$.
- `Papers.«arxiv-2609.30648».tendsto_sum_Icc_rpow_div`,
  `Papers.«arxiv-2609.30648».summable_nat_add_one_rpow`,
  `Papers.«arxiv-2609.30648».tendsto_tsum_rpow_div`,
  `Papers.«arxiv-2609.30648».tendsto_sum_Icc_one_div_div_log`: power-sum, power-tail, and harmonic
  asymptotics.
- `Papers.«arxiv-2609.30648».tendsto_sum_Icc_div_of_tendsto_div`,
  `Papers.«arxiv-2609.30648».ae_tendsto_sum_Icc_div_of_tendsto_div`: deterministic and almost-sure
  Cesàro–Stolz ratio transfer for divergent partial sums.
- `Papers.«arxiv-2609.30648».summable_and_tendsto_tsum_div_of_tendsto_div`,
  `Papers.«arxiv-2609.30648».ae_summable_and_tendsto_tsum_div_of_tendsto_div`: deterministic and
  almost-sure ratio transfer for convergent series tails.
- `Papers.«arxiv-2609.30648».tendsto_sum_Icc_succ_div_of_one_le`,
  `Papers.«arxiv-2609.30648».tendsto_succ_div_sum_Icc_of_one_le`,
  `Papers.«arxiv-2609.30648».tendsto_div_sum_Icc_of_one_le`,
  `Papers.«arxiv-2609.30648».summable_nat_add_one_of_tendsto_ratio_lt_one`,
  `Papers.«arxiv-2609.30648».tendsto_tsum_succ_div_of_lt_one`,
  `Papers.«arxiv-2609.30648».tendsto_div_tsum_of_lt_one`,
  `Papers.«arxiv-2609.30648».tendsto_succ_div_tsum_of_lt_one`,
  `Papers.«arxiv-2609.30648».tendsto_div_tsum_succ_of_Ioo`,
  `Papers.«arxiv-2609.30648».not_tendsto_half_pow_succ_div_tsum`: consecutive-ratio partial-sum and
  tail limits together with the geometric counterexample to the unshifted tail quotient.
- `Papers.«arxiv-2609.30648».tendsto_sum_Icc_div_log_ereal`,
  `Papers.«arxiv-2609.30648».tendsto_sum_Icc_div_log`,
  `Papers.«arxiv-2609.30648».nonneg_and_tendsto_sum_Icc_div_log_ereal`,
  `Papers.«arxiv-2609.30648».tendsto_sum_Icc_log_one_add_div_log_ereal`,
  `Papers.«arxiv-2609.30648».tendsto_sum_Icc_log_one_add_div_log`: logarithmic Cesàro limits in
  `EReal` and `ℝ`.

## Source correspondence

Corresponds to the Appendix of `main__1_.tex` (`arXiv:2609.30648`,
lines 523–696):
- Equations (A.1), `\label{eq0}` (A.2), and (A.3) (`main__1_.tex:525–537`):
  `tendsto_sum_Icc_rpow_div`, `summable_nat_add_one_rpow`, `tendsto_tsum_rpow_div`,
  `tendsto_sum_Icc_one_div_div_log`.
- `\label{limitlaws2}` (`main__1_.tex:539–545`):
  `tendsto_sum_Icc_div_of_tendsto_div`, `ae_tendsto_sum_Icc_div_of_tendsto_div`.
- `\label{limitlaws21}` (`main__1_.tex:598–604`):
  `summable_and_tendsto_tsum_div_of_tendsto_div`,
  `ae_summable_and_tendsto_tsum_div_of_tendsto_div`.
- `\label{limitlaw2x}` (`main__1_.tex:639–651`):
  `tendsto_sum_Icc_succ_div_of_one_le`, `tendsto_succ_div_sum_Icc_of_one_le`,
  `tendsto_div_sum_Icc_of_one_le`, `summable_nat_add_one_of_tendsto_ratio_lt_one`,
  `tendsto_tsum_succ_div_of_lt_one`, `tendsto_div_tsum_of_lt_one`,
  `tendsto_succ_div_tsum_of_lt_one`, `tendsto_div_tsum_succ_of_Ioo`,
  `not_tendsto_half_pow_succ_div_tsum`.
- `\label{limitlawsb3}` (`main__1_.tex:658–666`):
  `tendsto_sum_Icc_div_log_ereal`, `tendsto_sum_Icc_div_log`,
  `nonneg_and_tendsto_sum_Icc_div_log_ereal`, `tendsto_sum_Icc_log_one_add_div_log_ereal`,
  `tendsto_sum_Icc_log_one_add_div_log`.

## Formalization notes

- In `\label{limitlaw2x}` part (f) (`main__1_.tex:650`), for $0 < a_n$ with
  $a_{n+1} / a_n \to L < 1$, the quotient $a_{n+1} / \sum_{k=n}^\infty a_k$ converges to
  $L(1 - L)$ (`tendsto_succ_div_tsum_of_lt_one`) rather than $(1 - L) / L$ (disproved for
  $a_n = (1 / 2)^n$ in `not_tendsto_half_pow_succ_div_tsum`), whereas $(1 - L) / L$ is the limit
  of $a_n / \sum_{k=n+1}^\infty a_k$ when $0 < L < 1$ (`tendsto_div_tsum_succ_of_Ioo`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2609_30648

/-! ### 1-indexed partial sums and series remainders -/

/-- The 1-indexed partial sum $\widehat{S}_n = \sum_{k=1}^n x_k$ of a real sequence `x : ℕ → ℝ`. -/
def partialSum1 (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, x k

/-- Function-level unfolding of `partialSum1`. -/
theorem partialSum1_def (x : ℕ → ℝ) :
    partialSum1 x = fun n ↦ ∑ k ∈ Finset.Icc 1 n, x k := by rfl

@[simp, grind =]
theorem partialSum1_apply (x : ℕ → ℝ) (n : ℕ) :
    partialSum1 x n = ∑ k ∈ Finset.Icc 1 n, x k := by rfl

/-- At `n = 0`, the 1-indexed partial sum vanishes. -/
theorem partialSum1_zero (x : ℕ → ℝ) : partialSum1 x 0 = 0 := by
  simp

/-- Step recurrence $\widehat{S}_{n+1} = \widehat{S}_n + x_{n+1}$ for `partialSum1`. -/
theorem partialSum1_succ (x : ℕ → ℝ) (n : ℕ) :
    partialSum1 x (n + 1) = partialSum1 x n + x (n + 1) := by
  simp [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- The remainder $\widehat{R}_n = \sum_{k=0}^\infty x_{k+n} = \sum_{k=n}^\infty x_k$ of a real
sequence `x : ℕ → ℝ`. -/
noncomputable def tailSum1 (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, x (k + n)

/-- Function-level unfolding of `tailSum1`. -/
theorem tailSum1_def (x : ℕ → ℝ) :
    tailSum1 x = fun n ↦ ∑' k : ℕ, x (k + n) := by rfl

@[simp, grind =]
theorem tailSum1_apply (x : ℕ → ℝ) (n : ℕ) :
    tailSum1 x n = ∑' k : ℕ, x (k + n) := by rfl

private lemma summable_shift_of_summable_add_one {x : ℕ → ℝ}
    (hs : Summable (fun k : ℕ ↦ x (k + 1))) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ x (k + n)) := by
  have hshift := (_root_.summable_nat_add_iff (n - 1)).mpr hs
  exact hshift.congr fun k ↦ congrArg x (by omega)

/-- First-term splitting $\widehat{R}_n = x_n + \widehat{R}_{n+1}$ for a summable tail. -/
theorem tailSum1_eq_add_succ {x : ℕ → ℝ} {n : ℕ}
    (hs : Summable (fun k : ℕ ↦ x (k + n))) :
    tailSum1 x n = x n + tailSum1 x (n + 1) := by
  simp only [tailSum1_apply]
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.zero_add]
  congr 1
  exact tsum_congr fun k ↦ congrArg x (by omega)

/-! ### Equations (A.1), (A.2), and (A.3): Power sums, power tails, and harmonic sums -/

/-- For $\beta > -1$, $\lim_{n \to \infty} (\sum_{k=1}^n k^\beta) / n^{\beta + 1} =
1 / (\beta + 1)$. -/
theorem tendsto_sum_Icc_rpow_div {β : ℝ} (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β) / (n : ℝ) ^ (β + 1))
      atTop (𝓝 (1 / (β + 1))) := by
  have hβ1 : 0 < β + 1 := by linarith
  have heq := (Asymptotics.isSlowlyVarying_const zero_lt_one).isEquivalent_sum_Icc_rpow_mul
    measurable_const hβ
  simp only [mul_one] at heq
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (β + 1) / (β + 1) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦
      (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hβ1).ne'
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).mul_const (1 / (β + 1))
  rw [one_mul] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Pi.div_apply]
  field_simp [hβ1.ne', (Real.rpow_pos_of_pos hn_pos (β + 1)).ne']

/-- For $\beta < -1$, the 1-shifted $p$-series $\sum_{k=0}^\infty (k + 1)^\beta$ is summable. -/
theorem summable_nat_add_one_rpow {β : ℝ} (hβ : β < -1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ β) :=
  (_root_.summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hβ)

private lemma tendsto_one_add_inv_rpow_sub_one_mul {p : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 + (n : ℝ)⁻¹) ^ p - 1)) atTop (𝓝 p) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) p 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).rpow_const (p := p)
      (Or.inl (by norm_num))
    rwa [show 1 * p * (1 + (0 : ℝ)) ^ (p - 1) = p by simp] at h0
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * ((1 + x) ^ p - 1)) (𝓝[≠] 0) (𝓝 p) := by
    simpa [sub_zero, add_zero, Real.one_rpow] using hderiv.tendsto_slope_zero
  have hinv_nhds : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))⟩
  exact (hslope.comp hinv_nhds).congr fun n ↦ by dsimp only [Function.comp_apply]; rw [inv_inv]

/-- For $\beta < -1$, $\lim_{n \to \infty} (\sum_{k=0}^\infty (k + n)^\beta) / n^{\beta + 1} =
-1 / (\beta + 1)$. -/
theorem tendsto_tsum_rpow_div {β : ℝ} (hβ : β < -1) :
    Tendsto (fun n : ℕ ↦ (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ β) / (n : ℝ) ^ (β + 1))
      atTop (𝓝 (-1 / (β + 1))) := by
  have hβ1 : β + 1 < 0 := by linarith
  let f : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ β
  have hf_sum : Summable f := summable_nat_add_one_rpow hβ
  let a : ℕ → ℝ := fun n ↦ ∑' k : ℕ, f (k + n)
  let b : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (β + 1)
  have hb_anti : StrictAnti b := fun m n hmn ↦
    Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1) hβ1
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    have hcomp := (tendsto_rpow_neg_atTop (by linarith : 0 < -(β + 1))).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact hcomp.congr fun n ↦ by dsimp only [Function.comp_apply, b]; rw [neg_neg]
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_sum_nat_add f
  have hslope_succ :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (β + 1) - 1))
        atTop (𝓝 (β + 1)) :=
    (tendsto_one_add_inv_rpow_sub_one_mul (p := β + 1)).comp (tendsto_add_atTop_nat 1)
  have hab : Tendsto (fun n ↦ (b n - b (n + 1))⁻¹ • (a n - a (n + 1)))
      atTop (𝓝 (-1 / (β + 1))) := by
    have hinv := hslope_succ.neg.inv₀ (neg_ne_zero.mpr hβ1.ne)
    rw [show (-(β + 1))⁻¹ = -1 / (β + 1) by field_simp [hβ1.ne]] at hinv
    refine hinv.congr fun n ↦ ?_
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h_a_diff : a n - a (n + 1) = ((n + 1 : ℕ) : ℝ) ^ β := by
      have hs : Summable (fun k : ℕ ↦ f (k + n)) := (_root_.summable_nat_add_iff n).mpr hf_sum
      have h0 := hs.tsum_eq_zero_add
      have hre : ∑' k : ℕ, f (k + 1 + n) = a (n + 1) :=
        tsum_congr fun k ↦ congrArg f (by omega)
      rw [Nat.zero_add, hre] at h0
      dsimp only [a, f] at h0 ⊢
      linarith
    have h_b_ratio : ((n + 1 + 1 : ℕ) : ℝ) ^ (β + 1) =
        ((n + 1 : ℕ) : ℝ) ^ (β + 1) * (1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (β + 1) := by
      rw [← Real.mul_rpow hn1.le (by positivity)]
      congr 1
      push_cast
      field_simp [hn1.ne']
    dsimp only [b, smul_eq_mul]
    set q : ℝ := (1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (β + 1)
    rw [h_a_diff, h_b_ratio,
      show ((n + 1 : ℕ) : ℝ) ^ (β + 1) = ((n + 1 : ℕ) : ℝ) ^ β * ((n + 1 : ℕ) : ℝ) from
        Real.rpow_add_one hn1.ne' β]
    have hrp : ((n + 1 : ℕ) : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn1 β).ne'
    have hsub : -(q - 1) = 1 - q := by ring
    calc (-(((n + 1 : ℕ) : ℝ) * (q - 1)))⁻¹
        = (((n + 1 : ℕ) : ℝ) * (1 - q))⁻¹ := by rw [← mul_neg, hsub]
      _ = (((n + 1 : ℕ) : ℝ) ^ β * ((n + 1 : ℕ) : ℝ) -
            ((n + 1 : ℕ) : ℝ) ^ β * ((n + 1 : ℕ) : ℝ) * q)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ β := by
          by_cases hq : 1 - q = 0
          · have hq1 : q = 1 := by linarith
            simp [hq1]
          · field_simp [hrp, hn1.ne', hq]
  have hstolz := (Filter.tendsto_stolz_cesaro_zero hb_anti hb_zero ha_zero hab).2
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hstolz.congr fun n ↦ ?_
  dsimp only [a, b, f, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1

/-- Harmonic partial-sum asymptotic:
$\lim_{n \to \infty} (\sum_{k=1}^n \frac{1}{k}) / \log n = 1$. -/
theorem tendsto_sum_Icc_one_div_div_log :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) / Real.log n) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
      have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hstep
      have hsub : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
  have hhi_sum : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hstep
      have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      linarith
  have hlim_hi : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ) + 1) atTop (𝓝 1) := by
    simpa [zero_add] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top).add
      tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    ((eventually_ge_atTop 2).mono fun n hn ↦ ?_) ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    exact (one_le_div hlog_pos).mpr (hle.trans (hlo n))
  · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hdiv := div_le_div_of_nonneg_right (hhi_sum n (by omega)) hlog_pos.le
    rwa [add_div, div_self hlog_pos.ne'] at hdiv

/-! ### Lemma 5: Cesàro–Stolz ratio transfer for divergent partial sums -/

/-- Deterministic Cesàro–Stolz ratio transfer for 1-indexed partial sums: if $y_n > 0$ eventually,
$\sum_{k=1}^n y_k \to +\infty$, and $x_n / y_n \to L$, then
$(\sum_{k=1}^n x_k) / (\sum_{k=1}^n y_k) \to L$. -/
theorem tendsto_sum_Icc_div_of_tendsto_div {x y : ℕ → ℝ} {L : ℝ}
    (hy_pos : ∀ᶠ n in atTop, 0 < y n)
    (hy_div : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, y k) atTop atTop)
    (hxy : Tendsto (fun n ↦ x n / y n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 n, x k) / (∑ k ∈ Finset.Icc 1 n, y k))
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hy_pos.and (hxy.eventually (Metric.closedBall_mem_nhds L (ε := ε / 3) (by positivity))))
  let N : ℕ := max N₀ 1
  have hN_ge : N₀ ≤ N := le_max_left N₀ 1
  let C : ℝ := |∑ k ∈ Finset.Icc 1 N, (x k - L * y k)| + (ε / 3) * |∑ k ∈ Finset.Icc 1 N, y k|
  have hrem : Tendsto (fun n ↦ C / (∑ k ∈ Finset.Icc 1 n, y k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy_div
  obtain ⟨M, hM⟩ := eventually_atTop.mp <|
    (hy_div.eventually_gt_atTop 0).and (hrem.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  obtain ⟨hSn_pos, hC_lt⟩ := hM n (le_of_max_le_right hn)
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.Icc 1 N, f k + ∑ k ∈ Finset.Ioc N n, f k :=
    fun f ↦ by
      rw [show Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Ioc N n by ext k; simp; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp at hk1 hk2; omega)]
  have htail_le : |∑ k ∈ Finset.Ioc N n, (x k - L * y k)| ≤
      (ε / 3) * ∑ k ∈ Finset.Ioc N n, y k := by
    calc |∑ k ∈ Finset.Ioc N n, (x k - L * y k)|
        ≤ ∑ k ∈ Finset.Ioc N n, |x k - L * y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc N n, (ε / 3) * y k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN₀ : N₀ ≤ k := hN_ge.trans (Finset.mem_Ioc.mp hk).1.le
          obtain ⟨hyk, hdist⟩ := hN₀ k hkN₀
          rw [Real.dist_eq] at hdist
          have hid : x k - L * y k = (x k / y k - L) * y k := by field_simp [hyk.ne']
          rw [hid, abs_mul, abs_of_pos hyk]
          exact mul_le_mul_of_nonneg_right hdist hyk.le
      _ = (ε / 3) * ∑ k ∈ Finset.Ioc N n, y k := (Finset.mul_sum _ _ _).symm
  have hnum_eq : ∑ k ∈ Finset.Icc 1 n, x k - L * ∑ k ∈ Finset.Icc 1 n, y k =
      ∑ k ∈ Finset.Icc 1 N, (x k - L * y k) + ∑ k ∈ Finset.Ioc N n, (x k - L * y k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hsplit (fun k ↦ x k - L * y k)]
  have hy_split := hsplit y
  have hnum_le : |∑ k ∈ Finset.Icc 1 n, x k - L * ∑ k ∈ Finset.Icc 1 n, y k| ≤
      C + (ε / 3) * ∑ k ∈ Finset.Icc 1 n, y k := by
    have h1 := (abs_add_le (∑ k ∈ Finset.Icc 1 N, (x k - L * y k))
      (∑ k ∈ Finset.Ioc N n, (x k - L * y k))).trans (add_le_add_right htail_le _)
    have h2 : ∑ k ∈ Finset.Ioc N n, y k ≤
        ∑ k ∈ Finset.Icc 1 n, y k + |∑ k ∈ Finset.Icc 1 N, y k| :=
      by linarith [neg_abs_le (∑ k ∈ Finset.Icc 1 N, y k)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε / 3)
    rw [hnum_eq]
    dsimp only [C]
    linarith
  rw [Real.dist_eq, div_sub' hSn_pos.ne', mul_comm _ L, abs_div, abs_of_pos hSn_pos]
  calc |∑ k ∈ Finset.Icc 1 n, x k - L * ∑ k ∈ Finset.Icc 1 n, y k| / ∑ k ∈ Finset.Icc 1 n, y k
      ≤ (C + (ε / 3) * ∑ k ∈ Finset.Icc 1 n, y k) / ∑ k ∈ Finset.Icc 1 n, y k :=
        div_le_div_of_nonneg_right hnum_le hSn_pos.le
    _ = C / ∑ k ∈ Finset.Icc 1 n, y k + ε / 3 := by field_simp [hSn_pos.ne']
    _ < ε := by linarith

/-- Almost-sure Cesàro–Stolz ratio transfer for 1-indexed partial sums of random variables: if
$Y_n > 0$ eventually a.s., $\sum_{k=1}^n Y_k \to +\infty$ a.s., and $X_n / Y_n \to L$ a.s., then
$(\sum_{k=1}^n X_k) / (\sum_{k=1}^n Y_k) \to L$ a.s. -/
theorem ae_tendsto_sum_Icc_div_of_tendsto_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {L : ℝ}
    (hY_pos : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < Y n ω)
    (hY_div : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, Y k ω) atTop atTop)
    (hXY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω / Y n ω) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 n, X k ω) / (∑ k ∈ Finset.Icc 1 n, Y k ω))
        atTop (𝓝 L) := by
  filter_upwards [hY_pos, hY_div, hXY] with ω hpos hdiv hlim
  exact tendsto_sum_Icc_div_of_tendsto_div hpos hdiv hlim

/-! ### Lemma 6: Ratio transfer for convergent series tails -/

/-- Deterministic tail-ratio transfer: if $x_n \ge 0$ for $n \ge 1$, $y_n > 0$ eventually,
$\sum_{k=0}^\infty y_{k+1}$ converges, and $x_n / y_n \to L$, then $\sum_{k=0}^\infty x_{k+1}$
converges and $(\sum_{k=0}^\infty x_{k+n}) / (\sum_{k=0}^\infty y_{k+n}) \to L$. -/
theorem summable_and_tendsto_tsum_div_of_tendsto_div {x y : ℕ → ℝ} {L : ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hy_pos : ∀ᶠ n in atTop, 0 < y n)
    (hy_sum : Summable (fun k : ℕ ↦ y (k + 1)))
    (hxy : Tendsto (fun n ↦ x n / y n) atTop (𝓝 L)) :
    Summable (fun k : ℕ ↦ x (k + 1)) ∧
      Tendsto (fun n ↦ (∑' k : ℕ, x (k + n)) / (∑' k : ℕ, y (k + n))) atTop (𝓝 L) := by
  have hx_sum : Summable (fun k : ℕ ↦ x (k + 1)) := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hy_pos.and (hxy.eventually (Metric.closedBall_mem_nhds L (ε := 1) zero_lt_one)))
    let N : ℕ := max N₀ 1
    have hyN : Summable (fun k : ℕ ↦ y (k + N)) :=
      summable_shift_of_summable_add_one hy_sum (le_max_right N₀ 1)
    have hxN : Summable (fun k : ℕ ↦ x (k + N)) := by
      refine (hyN.mul_left (|L| + 1)).of_nonneg_of_le
        (fun k ↦ hx_nonneg (k + N) (by have := le_max_right N₀ 1; omega)) fun k ↦ ?_
      obtain ⟨hyk, hdist⟩ := hN₀ (k + N) ((le_max_left N₀ 1).trans (Nat.le_add_left N k))
      rw [Real.dist_eq] at hdist
      have hle : x (k + N) / y (k + N) ≤ |L| + 1 := by
        linarith [(abs_le.mp hdist).2, le_abs_self L]
      exact (div_le_iff₀ hyk).mp hle
    have hxN' : Summable (fun k : ℕ ↦ (fun m : ℕ ↦ x (m + 1)) (k + (N - 1))) :=
      hxN.congr fun k ↦ congrArg x (by have : 1 ≤ N := le_max_right N₀ 1; omega)
    exact (_root_.summable_nat_add_iff (N - 1)).mp hxN'
  refine ⟨hx_sum, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hy_pos.and (hxy.eventually (Metric.closedBall_mem_nhds L (ε := ε / 2) (half_pos hε))))
  let N : ℕ := max N₀ 1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hsx : Summable (fun k : ℕ ↦ x (k + n)) := summable_shift_of_summable_add_one hx_sum hn1
  have hsy : Summable (fun k : ℕ ↦ y (k + n)) := summable_shift_of_summable_add_one hy_sum hn1
  have hyn_pos : 0 < y n := (hN₀ n hnN₀).1
  have htail_y_pos : 0 < ∑' k : ℕ, y (k + n) := by
    have h0 : y (0 + n) ≤ ∑' k : ℕ, y (k + n) :=
      hsy.le_tsum 0 fun k _ ↦ (hN₀ (k + n) (hnN₀.trans (Nat.le_add_left n k))).1.le
    rw [Nat.zero_add] at h0
    exact hyn_pos.trans_le h0
  have hupper : ∑' k : ℕ, x (k + n) ≤ (L + ε / 2) * ∑' k : ℕ, y (k + n) := by
    rw [← tsum_mul_left]
    refine hsx.tsum_le_tsum (fun k ↦ ?_) (hsy.mul_left _)
    obtain ⟨hyk, hdist⟩ := hN₀ (k + n) (hnN₀.trans (Nat.le_add_left n k))
    rw [Real.dist_eq] at hdist
    exact (div_le_iff₀ hyk).mp (by linarith [(abs_le.mp hdist).2])
  have hlower : (L - ε / 2) * ∑' k : ℕ, y (k + n) ≤ ∑' k : ℕ, x (k + n) := by
    rw [← tsum_mul_left]
    refine (hsy.mul_left _).tsum_le_tsum (fun k ↦ ?_) hsx
    obtain ⟨hyk, hdist⟩ := hN₀ (k + n) (hnN₀.trans (Nat.le_add_left n k))
    rw [Real.dist_eq] at hdist
    exact (le_div_iff₀ hyk).mp (by linarith [(abs_le.mp hdist).1])
  rw [Real.dist_eq]
  have hhi : (∑' k : ℕ, x (k + n)) / (∑' k : ℕ, y (k + n)) ≤ L + ε / 2 :=
    (div_le_iff₀ htail_y_pos).mpr hupper
  have hlo : L - ε / 2 ≤ (∑' k : ℕ, x (k + n)) / (∑' k : ℕ, y (k + n)) :=
    (le_div_iff₀ htail_y_pos).mpr hlower
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

/-- Almost-sure tail-ratio transfer for random variables: if $X_n \ge 0$ for $n \ge 1$ a.s.,
$Y_n > 0$ eventually a.s., $\sum_{k=0}^\infty Y_{k+1}$ converges a.s., and $X_n / Y_n \to L$ a.s.,
then $\sum_{k=0}^\infty X_{k+1}$ converges a.s. and
$(\sum_{k=0}^\infty X_{k+n}) / (\sum_{k=0}^\infty Y_{k+n}) \to L$ a.s. -/
theorem ae_summable_and_tendsto_tsum_div_of_tendsto_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {L : ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ X n ω)
    (hY_pos : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < Y n ω)
    (hY_sum : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ Y (k + 1) ω))
    (hXY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω / Y n ω) atTop (𝓝 L)) :
    (∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ X (k + 1) ω)) ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ (∑' k : ℕ, X (k + n) ω) / (∑' k : ℕ, Y (k + n) ω)) atTop (𝓝 L) := by
  have hboth : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ X (k + 1) ω) ∧
      Tendsto (fun n ↦ (∑' k : ℕ, X (k + n) ω) / (∑' k : ℕ, Y (k + n) ω)) atTop (𝓝 L) := by
    filter_upwards [hX_nonneg, hY_pos, hY_sum, hXY] with ω hXnn hYp hYs hlim
    exact summable_and_tendsto_tsum_div_of_tendsto_div hXnn hYp hYs hlim
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

/-! ### Lemma 7: Consecutive-ratio limits for partial sums and series tails -/

private lemma sum_Icc_pos_of_pos {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ k ∈ Finset.Icc 1 n, a k := by
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  exact (ha 1 le_rfl).trans_le
    (Finset.single_le_sum (fun k hk ↦ (ha k (Finset.mem_Icc.mp hk).1).le) h1)

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L \ge 1$, then
$(\sum_{k=1}^{n+1} a_k) / (\sum_{k=1}^n a_k) \to L$. -/
theorem tendsto_sum_Icc_succ_div_of_one_le {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : 1 ≤ L)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.Icc 1 (n + 1), a k) / (∑ k ∈ Finset.Icc 1 n, a k))
      atTop (𝓝 L) := by
  have hmono : Monotone (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun k hk _ ↦ (ha k (Finset.mem_Icc.mp hk).1).le
  by_cases hbdd : BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k)
  · obtain ⟨S, hS⟩ := hbdd
    have hsum : Summable (fun k : ℕ ↦ a (k + 1)) := by
      refine summable_of_sum_range_le (c := S) (fun k ↦ (ha (k + 1) (by omega)).le) fun n ↦ ?_
      have heq : ∑ k ∈ Finset.range n, a (k + 1) = ∑ k ∈ Finset.Icc 1 n, a k := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, ?_, by simp at hm; omega⟩) (fun _ _ ↦ rfl)
        · simp at hk ⊢; omega
        · simp at hm ⊢; omega
      rw [heq]
      exact hS (Set.mem_range_self n)
    have hL_le : L ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hgt))
      let N : ℕ := max N₀ 1
      have hge : ∀ d : ℕ, a N ≤ a (N + d) := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc]
          have hd := hN₀ (N + d) ((le_max_left N₀ 1).trans (Nat.le_add_right N d))
          have hpos := ha (N + d) ((le_max_right N₀ 1).trans (Nat.le_add_right N d))
          exact ih.trans ((one_lt_div hpos).mp hd).le
      have hzero : Tendsto (fun d : ℕ ↦ a (N + d)) atTop (𝓝 0) := by
        have ht := hsum.tendsto_atTop_zero
        have hcomp := ht.comp (tendsto_add_atTop_nat (N - 1))
        exact hcomp.congr fun d ↦ by
          dsimp only [Function.comp_apply]
          exact congrArg a (by have : 1 ≤ N := le_max_right N₀ 1; omega)
      linarith [ha N (le_max_right N₀ 1),
        ge_of_tendsto hzero (Eventually.of_forall hge)]
    have hL1 : L = 1 := le_antisymm hL_le hL
    subst hL1
    have hS_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop
        (𝓝 (⨆ n, ∑ k ∈ Finset.Icc 1 n, a k)) :=
      tendsto_atTop_ciSup hmono ⟨S, Set.forall_mem_range.mpr fun n ↦ hS (Set.mem_range_self n)⟩
    have hS_pos : 0 < ⨆ n, ∑ k ∈ Finset.Icc 1 n, a k :=
      (ha 1 le_rfl).trans_le <|
        (by simp : ∑ k ∈ Finset.Icc 1 1, a k = a 1) ▸
          le_ciSup ⟨S, Set.forall_mem_range.mpr fun n ↦ hS (Set.mem_range_self n)⟩ 1
    have hdiv := ((tendsto_add_atTop_iff_nat 1).mpr hS_lim).div hS_lim hS_pos.ne'
    rwa [div_self hS_pos.ne'] at hdiv
  · have htop : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hbdd b
      exact eventually_atTop.mpr ⟨n, fun m hm ↦ hn.le.trans (hmono hm)⟩
    have hces := tendsto_sum_Icc_div_of_tendsto_div
      ((eventually_ge_atTop 1).mono fun n hn ↦ ha n hn) htop hlim
    have ha1_div : Tendsto (fun n ↦ a 1 / ∑ k ∈ Finset.Icc 1 n, a k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    have hcomb := ha1_div.add hces
    rw [zero_add] at hcomb
    refine hcomb.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    dsimp only
    rw [← add_div]
    congr 1
    have hre : ∑ k ∈ Finset.Icc 1 n, a (k + 1) = ∑ k ∈ Finset.Icc 2 (n + 1), a k := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, ?_, by simp at hm; omega⟩) (fun _ _ ↦ rfl)
      · simp at hk ⊢; omega
      · simp at hm ⊢; omega
    rw [hre, show Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) by ext k; simp; omega,
      Finset.sum_insert (by simp)]

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L \ge 1$, then
$a_{n+1} / (\sum_{k=1}^n a_k) \to L - 1$. -/
theorem tendsto_succ_div_sum_Icc_of_one_le {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : 1 ≤ L)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ a (n + 1) / (∑ k ∈ Finset.Icc 1 n, a k)) atTop (𝓝 (L - 1)) := by
  have h := (tendsto_sum_Icc_succ_div_of_one_le ha hL hlim).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hpos := sum_Icc_pos_of_pos ha hn
  dsimp only
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), add_div, div_self hpos.ne',
    add_sub_cancel_left]

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L \ge 1$, then
$a_n / (\sum_{k=1}^n a_k) \to (L - 1) / L$. -/
theorem tendsto_div_sum_Icc_of_one_le {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : 1 ≤ L)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ a n / (∑ k ∈ Finset.Icc 1 n, a k)) atTop (𝓝 ((L - 1) / L)) := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hprod := (tendsto_succ_div_sum_Icc_of_one_le ha hL hlim).div hlim hL_pos.ne'
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have han : a n ≠ 0 := (ha n hn).ne'
  have han1 : a (n + 1) ≠ 0 := (ha (n + 1) (by omega)).ne'
  simp only [Pi.div_apply]
  field_simp [han, han1]

/-- Ratio convergence test: if $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L < 1$, then
$\sum_{k=0}^\infty a_{k+1}$ is summable. -/
theorem summable_nat_add_one_of_tendsto_ratio_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : L < 1)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Summable (fun k : ℕ ↦ a (k + 1)) := by
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦
      div_nonneg (ha (n + 1) (by omega)).le (ha n hn).le)
  let r : ℝ := (L + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hLr : L < r := by dsimp only [r]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hLr))
  let N : ℕ := max N₀ 1
  have hgeom : ∀ d : ℕ, a (N + d) ≤ a N * r ^ d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hd := hN₀ (N + d) ((le_max_left N₀ 1).trans (Nat.le_add_right N d))
      have hpos := ha (N + d) ((le_max_right N₀ 1).trans (Nat.le_add_right N d))
      calc a (N + d + 1) ≤ r * a (N + d) := (div_lt_iff₀ hpos).mp hd |>.le
        _ ≤ r * (a N * r ^ d) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = a N * r ^ (d + 1) := by rw [pow_succ]; ring
  have htail : Summable (fun d : ℕ ↦ a (d + N)) := by
    refine ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (a N)).of_nonneg_of_le
      (fun d ↦ (ha (d + N) (by have := le_max_right N₀ 1; omega)).le) fun d ↦ ?_
    simpa [Nat.add_comm] using hgeom d
  have htail' : Summable (fun d : ℕ ↦ (fun m : ℕ ↦ a (m + 1)) (d + (N - 1))) :=
    htail.congr fun d ↦ congrArg a (by have : 1 ≤ N := le_max_right N₀ 1; omega)
  exact (_root_.summable_nat_add_iff (N - 1)).mp htail'

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L < 1$, then
$(\sum_{k=0}^\infty a_{k+n+1}) / (\sum_{k=0}^\infty a_{k+n}) \to L$. -/
theorem tendsto_tsum_succ_div_of_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : L < 1)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (∑' k : ℕ, a (k + n + 1)) / (∑' k : ℕ, a (k + n))) atTop (𝓝 L) := by
  have hsum := summable_nat_add_one_of_tendsto_ratio_lt_one ha hL hlim
  exact (summable_and_tendsto_tsum_div_of_tendsto_div (x := fun n ↦ a (n + 1)) (y := a)
    (fun n _ ↦ (ha (n + 1) (by omega)).le)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ha n hn) hsum hlim).2

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L < 1$, then
$a_n / (\sum_{k=0}^\infty a_{k+n}) \to 1 - L$. -/
theorem tendsto_div_tsum_of_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : L < 1)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ a n / (∑' k : ℕ, a (k + n))) atTop (𝓝 (1 - L)) := by
  have hsum := summable_nat_add_one_of_tendsto_ratio_lt_one ha hL hlim
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_tsum_succ_div_of_lt_one ha hL hlim)
  refine hd.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hsn : Summable (fun k : ℕ ↦ a (k + n)) := summable_shift_of_summable_add_one hsum hn
  have hsplit : ∑' k : ℕ, a (k + n) = a n + ∑' k : ℕ, a (k + n + 1) := by
    have h0 := tailSum1_eq_add_succ hsn
    simp only [tailSum1_apply] at h0
    exact h0
  have hpos : 0 < ∑' k : ℕ, a (k + n) := by
    have hle : a (0 + n) ≤ ∑' k : ℕ, a (k + n) :=
      hsn.le_tsum 0 fun k _ ↦ (ha (k + n) (by omega)).le
    rw [Nat.zero_add] at hle
    exact (ha n hn).trans_le hle
  dsimp only
  rw [one_sub_div hpos.ne', hsplit, add_sub_cancel_right]

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L < 1$, then
$a_{n+1} / (\sum_{k=0}^\infty a_{k+n}) \to L (1 - L)$. -/
theorem tendsto_succ_div_tsum_of_lt_one {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL : L < 1)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ a (n + 1) / (∑' k : ℕ, a (k + n))) atTop (𝓝 (L * (1 - L))) := by
  have hprod := hlim.mul (tendsto_div_tsum_of_lt_one ha hL hlim)
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  field_simp [(ha n hn).ne']

/-- If $a_n > 0$ for $n \ge 1$ and $a_{n+1} / a_n \to L \in (0, 1)$, then
$a_n / (\sum_{k=0}^\infty a_{k+n+1}) \to (1 - L) / L$. -/
theorem tendsto_div_tsum_succ_of_Ioo {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n) (hL0 : 0 < L) (hL1 : L < 1)
    (hlim : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ a n / (∑' k : ℕ, a (k + n + 1))) atTop (𝓝 ((1 - L) / L)) := by
  have hsum := summable_nat_add_one_of_tendsto_ratio_lt_one ha hL1 hlim
  have hquot := (tendsto_div_tsum_of_lt_one ha hL1 hlim).div
    (tendsto_tsum_succ_div_of_lt_one ha hL1 hlim) hL0.ne'
  refine hquot.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hsn : Summable (fun k : ℕ ↦ a (k + n)) := summable_shift_of_summable_add_one hsum hn
  have hsn1 : Summable (fun k : ℕ ↦ a (k + (n + 1))) :=
    summable_shift_of_summable_add_one hsum (by omega)
  have hpos0 : 0 < ∑' k : ℕ, a (k + n) := by
    have hle := hsn.le_tsum 0 fun k _ ↦ (ha (k + n) (by omega)).le
    rw [Nat.zero_add] at hle
    exact (ha n hn).trans_le hle
  have hpos1 : 0 < ∑' k : ℕ, a (k + n + 1) := by
    have hre : (∑' k : ℕ, a (k + n + 1)) = ∑' k : ℕ, a (k + (n + 1)) :=
      tsum_congr fun k ↦ congrArg a (by omega)
    rw [hre]
    have hle := hsn1.le_tsum 0 fun k _ ↦ (ha (k + (n + 1)) (by omega)).le
    rw [Nat.zero_add] at hle
    exact (ha (n + 1) (by omega)).trans_le hle
  simp only [Pi.div_apply]
  field_simp [hpos0.ne', hpos1.ne']

/-- Counterexample showing that for $a_n = (1 / 2)^n$ ($L = 1 / 2 < 1$),
$a_{n+1} / \sum_{k=n}^\infty a_k$ converges to $1 / 4$ and not to $(1 - L) / L = 1$. -/
theorem not_tendsto_half_pow_succ_div_tsum :
    (∀ n ≥ 1, 0 < (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) / (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 / 2)) ∧
      (1 / 2 : ℝ) < 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) / ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + n))
          atTop (𝓝 ((1 - (1 / 2 : ℝ)) / (1 / 2))) := by
  have ha : ∀ n ≥ 1, 0 < (1 / 2 : ℝ) ^ n := fun _ _ ↦ by positivity
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) / (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr fun n ↦ by rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
  have hL : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨ha, hlim, hL, fun hbad ↦ ?_⟩
  have htrue := tendsto_succ_div_tsum_of_lt_one ha hL hlim
  have heq := tendsto_nhds_unique htrue hbad
  norm_num at heq

/-! ### Lemma 8: Logarithmic Cesàro limits in `EReal` and `ℝ` -/

/-- If $n a_n \to L$ in `ℝ`, then $(\sum_{k=1}^n a_k) / \log n \to L$ for any real sequence
`a : ℕ → ℝ`. -/
theorem tendsto_sum_Icc_div_log {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, a k) / Real.log n) atTop (𝓝 L) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hharm_top : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hlog_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 2,
      tendsto_sum_Icc_one_div_div_log.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn hgt
    have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (le_div_iff₀ hlp).mp hgt.le
  have hxy : Tendsto (fun n : ℕ ↦ a n / (1 / (n : ℝ))) atTop (𝓝 L) :=
    h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)])
  have hces := tendsto_sum_Icc_div_of_tendsto_div
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity)
    hharm_top hxy
  have hprod := hces.mul tendsto_sum_Icc_one_div_div_log
  rw [mul_one] at hprod
  refine hprod.congr' (hharm_top.eventually_ne_atTop 0 |>.mono fun n hne ↦ ?_)
  dsimp only at hne ⊢
  field_simp [hne]

private lemma tendsto_sum_Icc_div_log_atTop {a : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, a k) / Real.log n) atTop atTop := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop]
  intro M
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h.eventually_ge_atTop B)
  let N : ℕ := max N₀ 1
  let C : ℝ := ∑ k ∈ Finset.Icc 1 N, (a k - B * (1 / (k : ℝ)))
  have hlow_lim : Tendsto
      (fun n : ℕ ↦ C / Real.log n + B * ((∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) / Real.log n))
      atTop (𝓝 B) := by
    simpa [zero_add, mul_one] using
      (tendsto_const_nhds.div_atTop hlog_top).add (tendsto_sum_Icc_one_div_div_log.const_mul B)
  have hMB : M < B := by dsimp only [B]; linarith [le_max_left M 0]
  filter_upwards [eventually_ge_atTop (max N 2),
    hlow_lim.eventually (lt_mem_nhds hMB)] with n hn hgt
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by have := (le_max_right N 2).trans hn; omega))
  have hsum_ge : C + B * ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 n, a k := by
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.Icc 1 N, f k + ∑ k ∈ Finset.Ioc N n, f k :=
      fun f ↦ by
        rw [show Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Ioc N n by ext k; simp; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp at hk1 hk2; omega)]
    have htail : B * ∑ k ∈ Finset.Ioc N n, (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Ioc N n, a k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (le_max_right N₀ 1).trans (Finset.mem_Ioc.mp hk).1.le
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hkB := hN₀ k ((le_max_left N₀ 1).trans (Finset.mem_Ioc.mp hk).1.le)
      calc B * (1 / (k : ℝ)) = B / (k : ℝ) := mul_one_div B _
        _ ≤ ((k : ℝ) * a k) / (k : ℝ) := div_le_div_of_nonneg_right hkB hk_pos.le
        _ = a k := mul_div_cancel_left₀ _ hk_pos.ne'
    have h1 := hsplit a
    have h2 := congrArg (B * ·) (hsplit (fun k ↦ 1 / (k : ℝ)))
    rw [mul_add] at h2
    have h3 : ∑ k ∈ Finset.Icc 1 N, a k - B * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) = C := by
      dsimp only [C]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hdiv_le : C / Real.log n + B * ((∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) / Real.log n) ≤
      (∑ k ∈ Finset.Icc 1 n, a k) / Real.log n := by
    calc C / Real.log n + B * ((∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) / Real.log n)
        = (C + B * ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) / Real.log n := by
          rw [← mul_div_assoc, ← add_div]
      _ ≤ (∑ k ∈ Finset.Icc 1 n, a k) / Real.log n :=
          div_le_div_of_nonneg_right hsum_ge hlog_pos.le
  exact hgt.le.trans hdiv_le

/-- Extended-real logarithmic Cesàro limit: for any real sequence `a : ℕ → ℝ` and any
`α : EReal`, if `((n : ℝ) * a n : EReal) → α`, then
`(((∑ k ∈ Finset.Icc 1 n, a k) / Real.log n : ℝ) : EReal) → α`. -/
theorem tendsto_sum_Icc_div_log_ereal {a : ℕ → ℝ} {α : EReal}
    (h : Tendsto (fun n : ℕ ↦ (((n : ℝ) * a n : ℝ) : EReal)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, a k) / Real.log n : ℝ) : EReal))
      atTop (𝓝 α) := by
  induction α using EReal.rec with
  | bot =>
    rw [EReal.tendsto_coe_nhds_bot_iff] at h ⊢
    have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-a n)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp h |>.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
    have hres := tendsto_neg_atTop_atBot.comp (tendsto_sum_Icc_div_log_atTop hneg)
    refine hres.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_neg_distrib, neg_div, neg_neg]
  | coe L =>
    exact EReal.tendsto_coe.mpr (tendsto_sum_Icc_div_log (EReal.tendsto_coe.mp h))
  | top =>
    exact EReal.tendsto_coe_nhds_top_iff.mpr
      (tendsto_sum_Icc_div_log_atTop (EReal.tendsto_coe_nhds_top_iff.mp h))

/-- Nonnegative specialization of `tendsto_sum_Icc_div_log_ereal`: if $a_n \ge 0$ for $n \ge 1$
and `((n : ℝ) * a n : EReal) → α`, then $0 \le \alpha$ and
`(((∑ k ∈ Finset.Icc 1 n, a k) / Real.log n : ℝ) : EReal) → α`. -/
theorem nonneg_and_tendsto_sum_Icc_div_log_ereal {a : ℕ → ℝ} {α : EReal}
    (ha : ∀ n ≥ 1, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ ↦ (((n : ℝ) * a n : ℝ) : EReal)) atTop (𝓝 α)) :
    0 ≤ α ∧
      Tendsto (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, a k) / Real.log n : ℝ) : EReal))
        atTop (𝓝 α) := by
  refine ⟨ge_of_tendsto h ((eventually_ge_atTop 1).mono fun n hn ↦ ?_),
    tendsto_sum_Icc_div_log_ereal h⟩
  exact EReal.coe_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (ha n hn))

private lemma div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hsub : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [hpos.ne']; ring
  linarith

/-- If $a_n \ge 0$ for $n \ge 1$ and $n a_n \to L$ in `ℝ`, then
$(\sum_{k=1}^n \log(1 + a_k)) / \log n \to L$. -/
theorem tendsto_sum_Icc_log_one_add_div_log {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (1 + a k)) / Real.log n)
      atTop (𝓝 L) := by
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    have hdiv := h.div_atTop tendsto_natCast_atTop_atTop
    exact hdiv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
      mul_div_cancel_left₀ (a n) (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)))
  have hlow : Tendsto (fun n : ℕ ↦ ((n : ℝ) * a n) / (1 + a n)) atTop (𝓝 L) := by
    have hq := h.div (tendsto_const_nhds.add ha_zero) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at hq
    exact hq.congr fun _ ↦ rfl
  have hnlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + a n)) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    · have han := ha n hn
      calc ((n : ℝ) * a n) / (1 + a n)
          = (n : ℝ) * (a n / (1 + a n)) := mul_div_assoc _ _ _
        _ ≤ (n : ℝ) * Real.log (1 + a n) :=
            mul_le_mul_of_nonneg_left (div_one_add_le_log_one_add (by linarith))
              (Nat.cast_nonneg n)
    · have han := ha n hn
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)) (Nat.cast_nonneg n)
  exact tendsto_sum_Icc_div_log hnlog

/-- Extended-real logarithmic Cesàro limit for $\log(1 + a_k)$: if $a_n \ge 0$ for $n \ge 1$ and
`((n : ℝ) * a n : EReal) → α`, then
`(((∑ k ∈ Finset.Icc 1 n, Real.log (1 + a k)) / Real.log n : ℝ) : EReal) → α`. -/
theorem tendsto_sum_Icc_log_one_add_div_log_ereal {a : ℕ → ℝ} {α : EReal}
    (ha : ∀ n ≥ 1, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ ↦ (((n : ℝ) * a n : ℝ) : EReal)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (1 + a k)) / Real.log n : ℝ) : EReal))
      atTop (𝓝 α) := by
  have hα_nn : 0 ≤ α := (nonneg_and_tendsto_sum_Icc_div_log_ereal ha h).1
  induction α using EReal.rec with
  | bot =>
    exact absurd hα_nn (by simp)
  | coe L =>
    exact EReal.tendsto_coe.mpr (tendsto_sum_Icc_log_one_add_div_log ha (EReal.tendsto_coe.mp h))
  | top =>
    rw [EReal.tendsto_coe_nhds_top_iff] at h ⊢
    have hnlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + a n)) atTop atTop := by
      have hmin_top : Tendsto
          (fun n : ℕ ↦ min (((n : ℝ) * a n) / 2) ((n : ℝ) * Real.log 2)) atTop atTop :=
        tendsto_atTop.mpr fun M ↦
          (((h.atTop_div_const two_pos).eventually_ge_atTop M).and
            ((tendsto_natCast_atTop_atTop.atTop_mul_const
              (Real.log_pos one_lt_two)).eventually_ge_atTop M)).mono
            fun _ ⟨h1, h2⟩ ↦ le_min h1 h2
      refine tendsto_atTop_mono' atTop ?_ hmin_top
      filter_upwards [eventually_ge_atTop 1] with n hn
      have han := ha n hn
      rcases le_or_gt (a n) 1 with hle1 | hgt1
      · refine (min_le_left _ _).trans ?_
        calc ((n : ℝ) * a n) / 2
            ≤ ((n : ℝ) * a n) / (1 + a n) :=
              div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) han)
                (by linarith) (by linarith)
          _ = (n : ℝ) * (a n / (1 + a n)) := mul_div_assoc _ _ _
          _ ≤ (n : ℝ) * Real.log (1 + a n) :=
              mul_le_mul_of_nonneg_left (div_one_add_le_log_one_add (by linarith))
                (Nat.cast_nonneg n)
      · refine (min_le_right _ _).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log zero_lt_two (by linarith)) (Nat.cast_nonneg n)
    exact tendsto_sum_Icc_div_log_atTop hnlog

end Papers.arxiv_2609_30648
