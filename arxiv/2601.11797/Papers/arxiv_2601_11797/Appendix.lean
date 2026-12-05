module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2601_11797.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Appendix Combinatorial Bounds and Binomial Difference Laws (`arXiv:2601.11797v2`)

This module formalizes the three appendix lemmas (`lemma_N_choose_M`, `lemma_2N_choose_N`,
`lemma_exp`, `main.tex:1080-1121`) together with the exact PMF and integral representation of the
symmetric binomial difference `∑ j ∈ S₁, r j - ∑ j ∈ S₂, r j` under `rowBernoulliMeasure`, a
discrete Gaussian tail sum bound used by the LSE achievability proofs, and explicit counterexamples
to the literal discrete-sum and Z-channel single-row bounds in Sections 4.2.1 and 4.3.1.

## Main declarations

* `Papers.arxiv_2601_11797.lemma_N_choose_M`: $\binom{N}{M} \le (e N / M)^M$ (`lemma_N_choose_M`).
* `Papers.arxiv_2601_11797.lemma_2N_choose_N`:
  $\binom{2N}{N} \le \frac{e \cdot 4^N}{\pi \sqrt{2N}}$ (`lemma_2N_choose_N`).
* `Papers.arxiv_2601_11797.lemma_exp`, `Papers.arxiv_2601_11797.lemma_exp_int`:
  $4^{-l}\binom{2l}{l+b} \le \frac{e}{\pi \sqrt{2l}} \exp(-b^2/(2l))$ (`lemma_exp`).
* `Papers.arxiv_2601_11797.centralBinom_mul_inv_four_pow_le_half`:
  $4^{-l} \binom{2l}{l} \le \frac{1}{2}$ for $l \ge 1$.
* `Papers.arxiv_2601_11797.integral_rowBernoulliMeasure_sub`: exact finite sum formula for
  $\mathbb{E}[\varphi(\sum_{j \in S_1} r_j - \sum_{j \in S_2} r_j)]$ over $t \in [-l, l]$.
* `Papers.arxiv_2601_11797.sum_exp_neg_mul_sq_Icc_le`: Gaussian sum bound
  $\sum_{t=-l}^l \exp(-\alpha t^2) \le 1 + \sqrt{\pi / \alpha}$.
* `Papers.arxiv_2601_11797.refute_gaussian_discrete_sum_bound`,
  `Papers.arxiv_2601_11797.refute_gaussian_discrete_sum_bound_four`,
  `Papers.arxiv_2601_11797.refute_zchannel_single_row_factor`,
  `Papers.arxiv_2601_11797.refute_zchannel_single_row_factor_witness`: explicit
  counterexamples to the literal `main.tex:589-594, 892-896` discrete Gaussian sum bound and
  the `main.tex:903` Z-channel single-row base factor.

## Source correspondence

* Appendix (`main.tex:1082-1087`): `lemma_N_choose_M`.
* Appendix (`main.tex:1089-1094`): `lemma_2N_choose_N`.
* Appendix (`main.tex:1096-1121`): `lemma_exp`, `lemma_exp_int`.
* Section 4.2.1 (`main.tex:563-594`) & Section 4.3.1 (`main.tex:892-904`):
  `integral_rowBernoulliMeasure_sub`, `sum_exp_neg_mul_sq_Icc_le`,
  `refute_gaussian_discrete_sum_bound`, `refute_gaussian_discrete_sum_bound_four`,
  `refute_zchannel_single_row_factor`, `refute_zchannel_single_row_factor_witness`.

## Source notes

* In `main.tex:589-594` and `892-896`, the discrete sum $\sum_{t=-l}^l e^{-\alpha t^2}$ is bounded
  by $\frac{\sqrt{\pi}}{2\sqrt{\alpha}}$, omitting both the $t = 0$ term (`1`) and a factor of `2`
  in $2 \int_0^\infty e^{-\alpha t^2}\,dt = \sqrt{\pi / \alpha}$. `sum_exp_neg_mul_sq_Icc_le` states
  the corrected non-asymptotic bound $1 + \sqrt{\pi / \alpha}$, while
  `refute_gaussian_discrete_sum_bound` and `refute_gaussian_discrete_sum_bound_four` refute the
  omitted-`$t=0$` claims at $l = 1$.
* In `main.tex:903`, omitting the `1` term produces a Z-channel single-row factor
  $(e/\sqrt{\pi}) / \sqrt{2 C_p l / k + 1}$ that exceeds `1` at `p = 1/2` for all `1 ≤ l ≤ k`
  (`refute_zchannel_single_row_factor`, `refute_zchannel_single_row_factor_witness`).
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real Finset
open scoped Nat

section AppendixBinomial

/-- **Appendix Lemma (`lemma_N_choose_M`, `main.tex:1082-1087`)**:
for all `N : ℕ` and `1 ≤ M`, `(N.choose M : ℝ) ≤ (Real.exp 1 * N / M) ^ M`. -/
theorem lemma_N_choose_M (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (N.choose M : ℝ) ≤ (Real.exp 1 * N / M) ^ M :=
  Real.choose_le_exp_mul_div_pow N hM

/-- **Appendix Lemma (`lemma_2N_choose_N`, `main.tex:1089-1094`)**:
for all `1 ≤ N`, `(Nat.choose (2 * N) N : ℝ) ≤ Real.exp 1 * (4 : ℝ) ^ N / (Real.pi * √(2 * N))`.
-/
theorem lemma_2N_choose_N {N : ℕ} (hN : 1 ≤ N) :
    (Nat.choose (2 * N) N : ℝ) ≤ Real.exp 1 * (4 : ℝ) ^ N / (Real.pi * Real.sqrt (2 * N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2Npos : (0 : ℝ) < 2 * N := by positivity
  have hst_upper : Stirling.stirlingSeq (2 * N) ≤ Real.exp 1 / Real.sqrt 2 := by
    have h1 := Stirling.stirlingSeq'_antitone (show 0 ≤ 2 * N - 1 by omega)
    have heq : Nat.succ (2 * N - 1) = 2 * N := by omega
    have heq0 : Nat.succ 0 = 1 := rfl
    rw [Function.comp_apply, Function.comp_apply, heq, heq0, Stirling.stirlingSeq_one] at h1
    exact h1
  have hfact_2N : ((2 * N)! : ℝ) ≤
      Real.exp 1 * Real.sqrt (2 * N) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)) := by
    have hdef : ((2 * N)! : ℝ) =
        Stirling.stirlingSeq (2 * N) * Real.sqrt (2 * (2 * N)) *
          ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)) := by
      have hlog := Stirling.log_stirlingSeq_formula (2 * N)
      have hpos_st : 0 < Stirling.stirlingSeq (2 * N) := by
        have hpos' := Stirling.stirlingSeq'_pos (2 * N - 1)
        rwa [show 2 * N - 1 + 1 = 2 * N by omega] at hpos'
      have hexp := congrArg Real.exp hlog
      have hsqrt_eq : Real.exp (1 / 2 * Real.log (2 * (2 * (N : ℝ)))) =
          Real.sqrt (2 * (2 * (N : ℝ))) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
      rw [Real.exp_log hpos_st, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
        Real.exp_nat_mul, Real.exp_log (by positivity), Nat.cast_mul, Nat.cast_ofNat,
        hsqrt_eq] at hexp
      have hne1 : Real.sqrt (2 * (2 * (N : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) ≠ 0 := by positivity
      rw [hexp]
      field_simp [hne1, hne2]
    have hsqrt4 : Real.sqrt (2 * (2 * (N : ℝ))) = Real.sqrt 2 * Real.sqrt (2 * N) := by
      rw [show (2 : ℝ) * (2 * N) = 2 * (2 * N) by ring, Real.sqrt_mul (by norm_num)]
    calc ((2 * N)! : ℝ)
        = Stirling.stirlingSeq (2 * N) * (Real.sqrt 2 * Real.sqrt (2 * N)) *
            ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)) := by
          simpa [Nat.cast_mul, Nat.cast_ofNat, hsqrt4] using hdef
      _ ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt (2 * N)) *
            ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)) := by
          gcongr
      _ = Real.exp 1 * Real.sqrt (2 * N) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)) := by
          have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          field_simp [hs2]
  have hfact_N : Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N ≤ (N ! : ℝ) :=
    Stirling.le_factorial_stirling N
  have hfact_N_sq :
      2 * Real.pi * N * ((N : ℝ) / Real.exp 1) ^ (2 * N) ≤ (N ! : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hfact_N 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm N 2] at hsq
    exact hsq
  have hchoose_eq : (Nat.choose (2 * N) N : ℝ) * (N ! : ℝ) ^ 2 = ((2 * N)! : ℝ) := by
    have hnat : Nat.choose (2 * N) N * N ! * (2 * N - N)! = (2 * N)! :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [show 2 * N - N = N by omega] at hnat
    have hcast : (Nat.choose (2 * N) N : ℝ) * (N ! : ℝ) * (N ! : ℝ) = ((2 * N)! : ℝ) := by
      exact_mod_cast hnat
    linarith [show (Nat.choose (2 * N) N : ℝ) * (N ! : ℝ) ^ 2 =
      (Nat.choose (2 * N) N : ℝ) * (N ! : ℝ) * (N ! : ℝ) by ring]
  have hNfac_pos : (0 : ℝ) < (N ! : ℝ) ^ 2 := by positivity
  have hden_pos : (0 : ℝ) < 2 * Real.pi * N * ((N : ℝ) / Real.exp 1) ^ (2 * N) := by positivity
  calc (Nat.choose (2 * N) N : ℝ)
      = ((2 * N)! : ℝ) / (N ! : ℝ) ^ 2 := eq_div_of_mul_eq hNfac_pos.ne' hchoose_eq
    _ ≤ (Real.exp 1 * Real.sqrt (2 * N) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N))) /
          (2 * Real.pi * N * ((N : ℝ) / Real.exp 1) ^ (2 * N)) :=
        div_le_div₀ (by positivity) hfact_2N hden_pos hfact_N_sq
    _ = Real.exp 1 * (4 : ℝ) ^ N / (Real.pi * Real.sqrt (2 * N)) := by
        have hpow4 : (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) / ((N : ℝ) / Real.exp 1) ^ (2 * N) =
            (4 : ℝ) ^ N := by
          rw [← div_pow]
          have hne_exp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          have hdiv_eq : (2 * (N : ℝ) / Real.exp 1) / ((N : ℝ) / Real.exp 1) = 2 := by
            field_simp [hNpos.ne', hne_exp]
          rw [hdiv_eq, pow_mul]
          norm_num
        have hsqrt_div : Real.sqrt (2 * N) / (2 * N) = 1 / Real.sqrt (2 * N) := by
          have hs_ne : Real.sqrt (2 * N) ≠ 0 := (Real.sqrt_pos.mpr h2Npos).ne'
          rw [div_eq_div_iff h2Npos.ne' hs_ne, one_mul, Real.mul_self_sqrt h2Npos.le]
        calc (Real.exp 1 * Real.sqrt (2 * N) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N))) /
              (2 * Real.pi * N * ((N : ℝ) / Real.exp 1) ^ (2 * N))
            = (Real.exp 1 / Real.pi) * (Real.sqrt (2 * N) / (2 * N)) *
                ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N) / ((N : ℝ) / Real.exp 1) ^ (2 * N)) := by
              ring
          _ = (Real.exp 1 / Real.pi) * (1 / Real.sqrt (2 * N)) * (4 : ℝ) ^ N := by
              rw [hsqrt_div, hpow4]
          _ = Real.exp 1 * (4 : ℝ) ^ N / (Real.pi * Real.sqrt (2 * N)) := by ring

private lemma choose_two_mul_add_le_centralBinom_mul_exp {l : ℕ} (hl : 1 ≤ l) :
    ∀ b : ℕ, b ≤ l →
      ((Nat.choose (2 * l) (l + b) : ℝ)) ≤
        (Nat.choose (2 * l) l : ℝ) * Real.exp (-((b : ℝ) ^ 2) / (2 * l)) := by
  intro b
  induction b with
  | zero =>
    intro _
    simp
  | succ b ih =>
    intro hbl
    have hprev := ih (Nat.le_of_succ_le hbl)
    have hstep_nat : (l + b + 1) * Nat.choose (2 * l) (l + b + 1) =
        (l - b) * Nat.choose (2 * l) (l + b) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : l + b + 1 ≤ 2 * l)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : l + b ≤ 2 * l)
      have hsub1 : 2 * l - (l + b) = (2 * l - (l + b + 1)) + 1 := by omega
      have hfac1 : (l + b + 1)! = (l + b + 1) * (l + b)! := Nat.factorial_succ (l + b)
      have hfac2 : (2 * l - (l + b))! = (l - b) * (2 * l - (l + b + 1))! := by
        rw [hsub1, Nat.factorial_succ]
        congr 1
        omega
      have hEq : (l + b + 1) * Nat.choose (2 * l) (l + b + 1) *
            ((l + b)! * (2 * l - (l + b + 1))!) =
          (l - b) * Nat.choose (2 * l) (l + b) * ((l + b)! * (2 * l - (l + b + 1))!) := by
        calc (l + b + 1) * Nat.choose (2 * l) (l + b + 1) * ((l + b)! * (2 * l - (l + b + 1))!)
            = Nat.choose (2 * l) (l + b + 1) * ((l + b + 1) * (l + b)!) *
                (2 * l - (l + b + 1))! := by ring
          _ = Nat.choose (2 * l) (l + b + 1) * (l + b + 1)! * (2 * l - (l + b + 1))! := by
              rw [← hfac1]
          _ = (2 * l)! := h1
          _ = Nat.choose (2 * l) (l + b) * (l + b)! * (2 * l - (l + b))! := h2.symm
          _ = Nat.choose (2 * l) (l + b) * (l + b)! * ((l - b) * (2 * l - (l + b + 1))!) := by
              rw [hfac2]
          _ = (l - b) * Nat.choose (2 * l) (l + b) * ((l + b)! * (2 * l - (l + b + 1))!) := by
              ring
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hEq
    have hstep_real : ((l : ℝ) + b + 1) * (Nat.choose (2 * l) (l + b + 1) : ℝ) =
        ((l : ℝ) - b) * (Nat.choose (2 * l) (l + b) : ℝ) := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hstep_nat
      push_cast [Nat.cast_sub (by omega : b ≤ l)] at hcast
      exact hcast
    have hlb_pos : (0 : ℝ) < (l : ℝ) + b + 1 := by positivity
    have hratio_le : ((l : ℝ) - b) / ((l : ℝ) + b + 1) ≤
        Real.exp (-((2 * (b : ℝ) + 1) / (2 * l))) := by
      have h1sub : ((l : ℝ) - b) / ((l : ℝ) + b + 1) =
          1 - (2 * (b : ℝ) + 1) / ((l : ℝ) + b + 1) := by
        field_simp [hlb_pos.ne']
        ring
      have hexp1 : 1 - (2 * (b : ℝ) + 1) / ((l : ℝ) + b + 1) ≤
          Real.exp (-((2 * (b : ℝ) + 1) / ((l : ℝ) + b + 1))) :=
        one_sub_le_exp_neg _
      have hexp2 : -((2 * (b : ℝ) + 1) / ((l : ℝ) + b + 1)) ≤
          -((2 * (b : ℝ) + 1) / (2 * l)) := by
        rw [neg_le_neg_iff]
        apply div_le_div_of_nonneg_left (by positivity) hlb_pos
        have hb_le : (b : ℝ) + 1 ≤ l := by exact_mod_cast hbl
        linarith
      exact h1sub.symm ▸ hexp1.trans (Real.exp_le_exp.mpr hexp2)
    have hsucc : (Nat.choose (2 * l) (l + (b + 1)) : ℝ) =
        (((l : ℝ) - b) / ((l : ℝ) + b + 1)) * (Nat.choose (2 * l) (l + b) : ℝ) := by
      rw [← add_assoc]
      field_simp [hlb_pos.ne']
      linarith [hstep_real]
    rw [hsucc]
    calc (((l : ℝ) - b) / ((l : ℝ) + b + 1)) * (Nat.choose (2 * l) (l + b) : ℝ)
        ≤ Real.exp (-((2 * (b : ℝ) + 1) / (2 * l))) *
            ((Nat.choose (2 * l) l : ℝ) * Real.exp (-((b : ℝ) ^ 2) / (2 * l))) :=
          mul_le_mul hratio_le hprev (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = (Nat.choose (2 * l) l : ℝ) *
            Real.exp (-(((b + 1 : ℕ) : ℝ) ^ 2) / (2 * l)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- **Appendix Lemma (`lemma_exp`, `main.tex:1096-1121`)**:
for `1 ≤ l` and `b ≤ l`,
`4⁻¹ ^ l * ((2 * l).choose (l + b) : ℝ) ≤ exp 1 / (π * √(2 * l)) * exp (-(b^2) / (2 * l))`. -/
theorem lemma_exp {l b : ℕ} (hl : 1 ≤ l) (hbl : b ≤ l) :
    (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) (l + b) : ℝ) ≤
      Real.exp 1 / (Real.pi * Real.sqrt (2 * l)) * Real.exp (-((b : ℝ) ^ 2) / (2 * l)) := by
  have h1 := choose_two_mul_add_le_centralBinom_mul_exp hl b hbl
  have h2 := lemma_2N_choose_N hl
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ l := by positivity
  have h4inv : (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) l : ℝ) ≤
      Real.exp 1 / (Real.pi * Real.sqrt (2 * l)) := by
    calc (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) l : ℝ)
        ≤ (4 : ℝ)⁻¹ ^ l * (Real.exp 1 * (4 : ℝ) ^ l / (Real.pi * Real.sqrt (2 * l))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp 1 / (Real.pi * Real.sqrt (2 * l)) := by
          rw [inv_pow]
          field_simp [h4pos.ne']
  calc (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) (l + b) : ℝ)
      ≤ (4 : ℝ)⁻¹ ^ l *
          ((Nat.choose (2 * l) l : ℝ) * Real.exp (-((b : ℝ) ^ 2) / (2 * l))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) l : ℝ)) * Real.exp (-((b : ℝ) ^ 2) / (2 * l)) := by
        ring
    _ ≤ Real.exp 1 / (Real.pi * Real.sqrt (2 * l)) * Real.exp (-((b : ℝ) ^ 2) / (2 * l)) :=
        mul_le_mul_of_nonneg_right h4inv (Real.exp_pos _).le

/-- Integer-indexed version of `lemma_exp` covering signed offsets `t ∈ [-l, l]`. -/
theorem lemma_exp_int {l : ℕ} (hl : 1 ≤ l) {t : ℤ} (htl : t.natAbs ≤ l) :
    (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) (l + t.natAbs) : ℝ) ≤
      Real.exp 1 / (Real.pi * Real.sqrt (2 * l)) * Real.exp (-((t : ℝ) ^ 2) / (2 * l)) := by
  have h := lemma_exp hl htl
  have hsq : ((t.natAbs : ℝ) ^ 2) = (t : ℝ) ^ 2 := by simp
  rwa [hsq] at h

/-- For every `1 ≤ l`, `4⁻¹ ^ l * (2 * l).choose l ≤ 1 / 2`. -/
theorem centralBinom_mul_inv_four_pow_le_half {l : ℕ} (hl : 1 ≤ l) :
    (4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) l : ℝ) ≤ 1 / 2 := by
  have hnat : 2 * Nat.choose (2 * l) l ≤ 4 ^ l := by
    have hmul : l * Nat.choose (2 * l) l = (2 * l) * Nat.choose (2 * l - 1) (l - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * l - 1) (l - 1)
      rw [show 2 * l - 1 + 1 = 2 * l by omega, show l - 1 + 1 = l by omega] at h1
      linarith
    have hcentral : Nat.choose (2 * l) l = 2 * Nat.choose (2 * l - 1) (l - 1) := by
      have h2 : l * Nat.choose (2 * l) l = l * (2 * Nat.choose (2 * l - 1) (l - 1)) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left hl h2
    have hsymm : Nat.choose (2 * l - 1) (l - 1) = Nat.choose (2 * l - 1) l := by
      rw [← Nat.choose_symm (by omega : l ≤ 2 * l - 1), show 2 * l - 1 - l = l - 1 by omega]
    have hsum : Nat.choose (2 * l - 1) (l - 1) + Nat.choose (2 * l - 1) l ≤
        ∑ j ∈ Finset.range (2 * l), Nat.choose (2 * l - 1) j := by
      have hpair : Nat.choose (2 * l - 1) (l - 1) + Nat.choose (2 * l - 1) l =
          ∑ j ∈ ({l - 1, l} : Finset ℕ), Nat.choose (2 * l - 1) j := by
        rw [Finset.sum_pair (by omega : l - 1 ≠ l)]
      rw [hpair]
      refine Finset.sum_le_sum_of_subset ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have hpow : ∑ j ∈ Finset.range (2 * l), Nat.choose (2 * l - 1) j = 2 ^ (2 * l - 1) := by
      have hsum_rng := Nat.sum_range_choose (2 * l - 1)
      rwa [show 2 * l - 1 + 1 = 2 * l by omega] at hsum_rng
    have htwo : 2 * Nat.choose (2 * l) l ≤ 2 * 2 ^ (2 * l - 1) := by
      omega
    have hfour : 2 * 2 ^ (2 * l - 1) = 4 ^ l := by
      calc 2 * 2 ^ (2 * l - 1) = 2 ^ (2 * l - 1 + 1) := by rw [pow_succ']
        _ = 2 ^ (2 * l) := by congr 1; omega
        _ = 4 ^ l := by rw [pow_mul]; norm_num
    omega
  have hreal : (2 : ℝ) * (Nat.choose (2 * l) l : ℝ) ≤ (4 : ℝ) ^ l := by exact_mod_cast hnat
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ l := by positivity
  rw [inv_pow]
  calc ((4 : ℝ) ^ l)⁻¹ * (Nat.choose (2 * l) l : ℝ)
      = (2 * (Nat.choose (2 * l) l : ℝ)) / (2 * (4 : ℝ) ^ l) := by ring
    _ ≤ (4 : ℝ) ^ l / (2 * (4 : ℝ) ^ l) :=
        div_le_div_of_nonneg_right hreal (by positivity)
    _ = 1 / 2 := by field_simp [h4pos.ne']

end AppendixBinomial

section BinomialDifferenceLaw

private lemma map_bitToReal_bernoulli (p : unitInterval) :
    (bernoulliMeasure true false p).map (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      bernoulliMeasure (1 : ℝ) 0 p := by
  classical
  have hm : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := Measurable.of_discrete
  ext s hs
  rw [Measure.map_apply hm hs, bernoulliMeasure_apply p (hm hs), bernoulliMeasure_apply p hs]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp [h1, h0]

private lemma rowBernoulliMeasure_eq_sum_dirac (n : ℕ) (p : unitInterval) :
    rowBernoulliMeasure n p =
      Measure.sum fun b : Fin n → Bool ↦
        (∏ j : Fin n,
          if b j then (unitInterval.toNNReal p : ENNReal)
          else (unitInterval.toNNReal (unitInterval.symm p) : ENNReal)) •
            Measure.dirac (fun j ↦ if b j then (1 : ℝ) else 0) := by
  classical
  let μb : Measure Bool := bernoulliMeasure true false p
  let ν : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ μb
  let bitVec : (Fin n → Bool) → (Fin n → ℝ) := fun b j ↦ if b j then 1 else 0
  have hbit : Measurable bitVec := Measurable.of_eval fun _ ↦ Measurable.of_discrete
  have hmap : ν.map bitVec = rowBernoulliMeasure n p := by
    rw [rowBernoulliMeasure_def]
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ μb)
      (f := fun (_ : Fin n) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    dsimp [μb] at hpi
    simp_rw [map_bitToReal_bernoulli] at hpi
    exact hpi
  have hν_eq : ν = Measure.sum fun b : Fin n → Bool ↦ ν {b} • Measure.dirac b := by
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hs_eq : s = ⋃ b ∈ Finset.univ.filter (· ∈ s), ({b} : Set (Fin n → Bool)) := by
      ext x; simp
    conv_lhs => rw [hs_eq]
    rw [measure_biUnion_finset (fun b _ b' _ hbb' ↦ Set.disjoint_singleton.mpr hbb')
      (fun _ _ ↦ measurableSet_singleton _)]
  have hsingleton : ∀ b : Fin n → Bool,
      ν {b} = ∏ j : Fin n,
        if b j then (unitInterval.toNNReal p : ENNReal)
        else (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) := fun b ↦ by
    rw [show ({b} : Set (Fin n → Bool)) = Set.pi Set.univ (fun j ↦ {b j}) by
      ext x; simp [funext_iff]]
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hbj : b j
    · simp only [Bool.false_eq_true, ↓reduceIte, μb]
      rw [bernoulliMeasure_apply p (measurableSet_singleton false)]
      simp
    · simp only [↓reduceIte, μb]
      rw [bernoulliMeasure_apply p (measurableSet_singleton true)]
      simp
  rw [← hmap, hν_eq, Measure.map_sum hbit.aemeasurable]
  congr 1
  funext b
  rw [Measure.map_smul (hf := hbit.aemeasurable), Measure.map_dirac' hbit b, hsingleton b]

/-- Every real-valued function on `Fin n → ℝ` is integrable under `rowBernoulliMeasure n p`. -/
theorem integrable_rowBernoulliMeasure (n : ℕ) (p : unitInterval) (g : (Fin n → ℝ) → ℝ) :
    Integrable g (rowBernoulliMeasure n p) := by
  rw [rowBernoulliMeasure_eq_sum_dirac]
  refine integrable_sum_measure (fun b ↦ ?_) (hasSum_fintype _).summable
  refine (integrable_dirac eNorm_lt_top).smul_measure ?_
  exact (ENNReal.prod_lt_top (fun j _ ↦ by
    cases b j <;> exact ENNReal.coe_lt_top)).ne

/-- Exact finite-sum expectation formula for `rowBernoulliMeasure n p`. -/
theorem integral_rowBernoulliMeasure (n : ℕ) (p : unitInterval) (g : (Fin n → ℝ) → ℝ) :
    ∫ r : Fin n → ℝ, g r ∂rowBernoulliMeasure n p =
      ∑ b : Fin n → Bool,
        (∏ j : Fin n, if b j then (p : ℝ) else 1 - (p : ℝ)) *
          g (fun j ↦ if b j then 1 else 0) := by
  have hint := integrable_rowBernoulliMeasure n p g
  rw [rowBernoulliMeasure_eq_sum_dirac] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases b j
  · simp [unitInterval.symm]
  · simp

private lemma card_filter_sum_eq_choose {n : ℕ} (S : Finset (Fin n)) (u : ℕ) :
    ((Finset.univ : Finset (S → Bool)).filter
      (fun b ↦ (∑ j : S, if b j then (1 : ℕ) else 0) = u)).card = S.card.choose u := by
  classical
  have heqv : ((Finset.univ : Finset (S → Bool)).filter
      (fun b ↦ (∑ j : S, if b j then (1 : ℕ) else 0) = u)).card =
      (S.powersetCard u).card := by
    refine Finset.card_bij
      (fun b _ ↦ S.filter (fun j ↦ ∃ hj : j ∈ S, b ⟨j, hj⟩ = true))
      (fun b hb ↦ ?_) (fun b₁ _ b₂ _ heq ↦ ?_) (fun T hT ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ S, ?_⟩
      have hcard : (S.filter (fun j ↦ ∃ hj : j ∈ S, b ⟨j, hj⟩ = true)).card =
          ∑ j : S, if b j then 1 else 0 := by
        rw [Finset.card_filter, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.2]
      rw [hcard, hb]
    · funext j
      by_cases h1 : b₁ j = true <;> by_cases h2 : b₂ j = true
      · simp [h1, h2]
      · have hm : (j : Fin n) ∈ S.filter (fun k ↦ ∃ hk : k ∈ S, b₁ ⟨k, hk⟩ = true) :=
          Finset.mem_filter.mpr ⟨j.2, j.2, h1⟩
        rw [heq] at hm
        obtain ⟨_, h2'⟩ := (Finset.mem_filter.mp hm).2
        exact False.elim (h2 h2')
      · have hm : (j : Fin n) ∈ S.filter (fun k ↦ ∃ hk : k ∈ S, b₂ ⟨k, hk⟩ = true) :=
          Finset.mem_filter.mpr ⟨j.2, j.2, h2⟩
        rw [← heq] at hm
        obtain ⟨_, h1'⟩ := (Finset.mem_filter.mp hm).2
        exact False.elim (h1 h1')
      · simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]
    · obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
      refine ⟨fun j ↦ decide ((j : Fin n) ∈ T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsub : (S.filter fun k ↦ k ∈ T) = T := by
          ext k; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTS h, h⟩⟩
        have hsum : (∑ j : S, if decide ((j : Fin n) ∈ T) then 1 else 0) = T.card := by
          calc (∑ j : S, if decide ((j : Fin n) ∈ T) then 1 else 0)
              = ∑ j : S, if (j : Fin n) ∈ T then 1 else 0 := by simp
            _ = ∑ k ∈ S, if k ∈ T then 1 else 0 :=
                Finset.sum_coe_sort S (fun k ↦ if k ∈ T then (1 : ℕ) else 0)
            _ = ∑ k ∈ S.filter (· ∈ T), 1 := by rw [Finset.sum_filter]
            _ = T.card := by rw [hsub, Finset.card_eq_sum_ones]
        rw [hsum, hTc]
      · ext k
        simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨_, _, hkT⟩ ↦ hkT, fun hkT ↦ ⟨hTS hkT, hTS hkT, hkT⟩⟩
  rw [heqv, Finset.card_powersetCard]

private lemma sum_choose_mul_choose_sub_int {l : ℕ} (t : ℤ) (ht : t.natAbs ≤ l) :
    ∑ u ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (l + 1),
      (if (u : ℤ) - (v : ℤ) = t then (l.choose u : ℝ) * (l.choose v : ℝ) else 0) =
      (Nat.choose (2 * l) (l + t.natAbs) : ℝ) := by
  have hvan : Nat.choose (2 * l) (l + t.natAbs) =
      ∑ p ∈ Finset.antidiagonal (l + t.natAbs), l.choose p.1 * l.choose p.2 := by
    rw [show 2 * l = l + l by ring, Nat.add_choose_eq]
  have hcast : (Nat.choose (2 * l) (l + t.natAbs) : ℝ) =
      ∑ u ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (l + 1),
        (if u + v = l + t.natAbs then (l.choose u : ℝ) * (l.choose v : ℝ) else 0) := by
    have hnat : Nat.choose (2 * l) (l + t.natAbs) =
        ∑ u ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (l + 1),
          (if u + v = l + t.natAbs then l.choose u * l.choose v else 0) := by
      rw [hvan, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hl_sum : ∑ u ∈ Finset.range (l + t.natAbs + 1),
            l.choose u * l.choose (l + t.natAbs - u) =
          ∑ u ∈ Finset.range (l + 1), l.choose u * l.choose (l + t.natAbs - u) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun u hu hu_not ↦ ?_
        have hlt : l < u := by simp only [Finset.mem_range] at hu_not; omega
        rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
      rw [hl_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_le : u ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      by_cases hv : l + t.natAbs - u ≤ l
      · have heqv : ∑ v ∈ Finset.range (l + 1),
            (if u + v = l + t.natAbs then l.choose u * l.choose v else 0) =
            l.choose u * l.choose (l + t.natAbs - u) := by
          rw [Finset.sum_eq_single (l + t.natAbs - u)]
          · simp [show u + (l + t.natAbs - u) = l + t.natAbs by omega]
          · intro v _ hne
            simp [show u + v ≠ l + t.natAbs by omega]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        exact heqv.symm
      · have hgt : l < l + t.natAbs - u := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
        symm
        refine Finset.sum_eq_zero fun v hv_mem ↦ ?_
        have hv_le : v ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv_mem)
        simp [show u + v ≠ l + t.natAbs by omega]
    exact_mod_cast hnat
  rw [hcast]
  rcases le_total 0 t with ht0 | ht0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    simp only [Int.natAbs_natCast]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hflip : ∑ v ∈ Finset.range (l + 1),
          (if (u : ℤ) - (v : ℤ) = (k : ℤ) then (l.choose u : ℝ) * (l.choose v : ℝ) else 0) =
        ∑ v ∈ Finset.range (l + 1),
          (if (u : ℤ) - ((l - v : ℕ) : ℤ) = (k : ℤ) then
            (l.choose u : ℝ) * (l.choose (l - v) : ℝ) else 0) :=
      (Finset.sum_range_reflect (fun v ↦
        if (u : ℤ) - (v : ℤ) = (k : ℤ) then (l.choose u : ℝ) * (l.choose v : ℝ) else 0)
        (l + 1)).symm.trans (by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvl : v ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          rw [show l + 1 - 1 - v = l - v by omega])
    rw [hflip]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvl : v ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    rw [Nat.choose_symm hvl]
    have hiff : ((u : ℤ) - ((l - v : ℕ) : ℤ) = (k : ℤ)) ↔ (u + v = l + k) := by
      omega
    simp [hiff]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr ht0)
    have hteq : t = -(k : ℤ) := by omega
    rw [hteq, Int.natAbs_neg, Int.natAbs_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hflip : ∑ u ∈ Finset.range (l + 1),
          (if (u : ℤ) - (v : ℤ) = -(k : ℤ) then (l.choose u : ℝ) * (l.choose v : ℝ) else 0) =
        ∑ u ∈ Finset.range (l + 1),
          (if ((l - u : ℕ) : ℤ) - (v : ℤ) = -(k : ℤ) then
            (l.choose (l - u) : ℝ) * (l.choose v : ℝ) else 0) :=
      (Finset.sum_range_reflect (fun u ↦
        if (u : ℤ) - (v : ℤ) = -(k : ℤ) then (l.choose u : ℝ) * (l.choose v : ℝ) else 0)
        (l + 1)).symm.trans (by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hul : u ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          rw [show l + 1 - 1 - u = l - u by omega])
    rw [hflip]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hul : u ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [Nat.choose_symm hul]
    have hiff : (((l - u : ℕ) : ℤ) - (v : ℤ) = -(k : ℤ)) ↔ (v + u = l + k) := by
      omega
    simp only [hiff]
    split_ifs <;> ring

/-- Exact binomial-difference expectation formula under `rowBernoulliMeasure n halfUnitInterval`
for disjoint `l`-element subsets `S₁, S₂ : Finset (Fin n)`. -/
theorem integral_rowBernoulliMeasure_sub {n l : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (h1 : S₁.card = l) (h2 : S₂.card = l) (g : ℝ → ℝ) :
    ∫ r : Fin n → ℝ, g ((∑ j ∈ S₁, r j) - ∑ j ∈ S₂, r j)
        ∂rowBernoulliMeasure n halfUnitInterval =
      ∑ t ∈ Finset.Icc (-(l : ℤ)) l,
        ((4 : ℝ)⁻¹ ^ l * (Nat.choose (2 * l) (l + t.natAbs) : ℝ)) * g (t : ℝ) := by
  classical
  rw [integral_rowBernoulliMeasure]
  have hwt : ∀ b : Fin n → Bool,
      (∏ j : Fin n, if b j then (halfUnitInterval : ℝ) else 1 - (halfUnitInterval : ℝ)) =
        (2 : ℝ)⁻¹ ^ n := fun b ↦ by
    have hterm : ∀ j : Fin n,
        (if b j then (halfUnitInterval : ℝ) else 1 - (halfUnitInterval : ℝ)) = (2 : ℝ)⁻¹ :=
      fun j ↦ by cases b j <;> simp; norm_num
    simp_rw [hterm, Finset.prod_const, Finset.card_fin]
  simp_rw [hwt, ← Finset.mul_sum]
  let S₃ : Finset (Fin n) := Finset.univ \ (S₁ ∪ S₂)
  let eqv : (Fin n → Bool) ≃ ((S₁ → Bool) × (S₂ → Bool) × (S₃ → Bool)) :=
    { toFun := fun b ↦ (fun j ↦ b j.1, fun j ↦ b j.1, fun j ↦ b j.1)
      invFun := fun p j ↦
        if h₁ : j ∈ S₁ then p.1 ⟨j, h₁⟩
        else if h₂ : j ∈ S₂ then p.2.1 ⟨j, h₂⟩
        else p.2.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [h₁, h₂]⟩⟩
      left_inv := fun b ↦ by
        ext j
        dsimp
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        ext1
        · ext ⟨j, hj⟩; simp [hj]
        · ext1
          · ext ⟨j, hj⟩
            have hj1 : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
            simp [hj1, hj]
          · ext ⟨j, hj⟩
            obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hj
            rw [Finset.mem_union, not_or] at hnot
            simp [hnot.1, hnot.2] }
  have hsum_eq : (∑ b : Fin n → Bool,
        g ((∑ j ∈ S₁, if b j then (1 : ℝ) else 0) -
          ∑ j ∈ S₂, if b j then (1 : ℝ) else 0)) =
      (2 : ℝ) ^ S₃.card *
        ∑ b₁ : S₁ → Bool, ∑ b₂ : S₂ → Bool,
          g ((∑ j : S₁, if b₁ j then (1 : ℝ) else 0) -
            ∑ j : S₂, if b₂ j then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp eqv.symm]
    have harg : ∀ p : (S₁ → Bool) × (S₂ → Bool) × (S₃ → Bool),
        g ((∑ j ∈ S₁, if eqv.symm p j then (1 : ℝ) else 0) -
          ∑ j ∈ S₂, if eqv.symm p j then (1 : ℝ) else 0) =
        g ((∑ j : S₁, if p.1 j then (1 : ℝ) else 0) -
          ∑ j : S₂, if p.2.1 j then (1 : ℝ) else 0) := fun p ↦ by
      congr 2
      · rw [← Finset.sum_coe_sort S₁]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [eqv, j.2]
      · rw [← Finset.sum_coe_sort S₂]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have hj1 : j.1 ∉ S₁ := Finset.disjoint_right.mp hdisj j.2
          simp [eqv, hj1, j.2]
    simp_rw [harg]
    rw [Fintype.sum_prod_type]
    have hinner_prod : ∀ b₁ : S₁ → Bool,
        (∑ p₂ : (S₂ → Bool) × (S₃ → Bool),
          g ((∑ j : S₁, if b₁ j then (1 : ℝ) else 0) -
            ∑ j : S₂, if p₂.1 j then (1 : ℝ) else 0)) =
        (2 : ℝ) ^ S₃.card *
          ∑ b₂ : S₂ → Bool,
            g ((∑ j : S₁, if b₁ j then (1 : ℝ) else 0) -
              ∑ j : S₂, if b₂ j then (1 : ℝ) else 0) := fun b₁ ↦ by
      rw [Fintype.sum_prod_type]
      have hconst : ∀ b₂ : S₂ → Bool,
          (∑ _b₃ : S₃ → Bool,
            g ((∑ j : S₁, if b₁ j then (1 : ℝ) else 0) -
              ∑ j : S₂, if b₂ j then (1 : ℝ) else 0)) =
          (2 : ℝ) ^ S₃.card *
            g ((∑ j : S₁, if b₁ j then (1 : ℝ) else 0) -
              ∑ j : S₂, if b₂ j then (1 : ℝ) else 0) := fun b₂ ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        rfl
      simp_rw [hconst, ← Finset.mul_sum]
    simp_rw [hinner_prod, ← Finset.mul_sum]
  have hcard_sum : 2 * l + S₃.card = n := by
    have hu : (S₁ ∪ S₂).card = 2 * l := by
      rw [Finset.card_union_of_disjoint hdisj, h1, h2]; ring
    have hs3 : S₃.card = n - (S₁ ∪ S₂).card := by
      simp [S₃, Finset.card_sdiff, Finset.subset_univ]
    have hle : (S₁ ∪ S₂).card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ S₂)
    omega
  have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ S₃.card = (4 : ℝ)⁻¹ ^ l := by
    have hn_eq : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (2 * l + S₃.card) :=
      congrArg ((2 : ℝ)⁻¹ ^ ·) hcard_sum.symm
    rw [hn_eq, pow_add, mul_assoc, ← mul_pow]
    norm_num
    rw [pow_mul]
    norm_num
  rw [hsum_eq, ← mul_assoc, hpow]
  have hgroup : (∑ b₁ : S₁ → Bool, ∑ b₂ : S₂ → Bool,
        g ((∑ j : S₁, if b₁ j then (1 : ℝ) else 0) -
          ∑ j : S₂, if b₂ j then (1 : ℝ) else 0)) =
      ∑ u ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (l + 1),
        (l.choose u : ℝ) * (l.choose v : ℝ) * g ((u : ℝ) - (v : ℝ)) := by
    let c1 (b₁ : S₁ → Bool) : ℕ := ∑ j : S₁, if b₁ j then 1 else 0
    let c2 (b₂ : S₂ → Bool) : ℕ := ∑ j : S₂, if b₂ j then 1 else 0
    have hc1 : ∀ b₁, c1 b₁ ∈ Finset.range (l + 1) := fun b₁ ↦ Finset.mem_range.mpr <| by
      have hle : c1 b₁ ≤ ∑ _ : S₁, 1 := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one,
        h1] at hle
      omega
    have hc2 : ∀ b₂, c2 b₂ ∈ Finset.range (l + 1) := fun b₂ ↦ Finset.mem_range.mpr <| by
      have hle : c2 b₂ ≤ ∑ _ : S₂, 1 := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one,
        h2] at hle
      omega
    have hval1 : ∀ b₁, (∑ j : S₁, if b₁ j then (1 : ℝ) else 0) = (c1 b₁ : ℝ) := fun b₁ ↦ by
      dsimp [c1]; push_cast; rfl
    have hval2 : ∀ b₂, (∑ j : S₂, if b₂ j then (1 : ℝ) else 0) = (c2 b₂ : ℝ) := fun b₂ ↦ by
      dsimp [c2]; push_cast; rfl
    simp_rw [hval1, hval2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := c1) (fun b₁ _ ↦ hc1 b₁)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfib1 : (Finset.univ.filter (fun b₁ ↦ c1 b₁ = u)).card = l.choose u := by
      rw [← h1]
      exact card_filter_sum_eq_choose S₁ u
    calc (∑ b₁ ∈ Finset.univ.filter (fun b₁ ↦ c1 b₁ = u),
            ∑ b₂ : S₂ → Bool, g ((c1 b₁ : ℝ) - (c2 b₂ : ℝ)))
        = ∑ b₁ ∈ Finset.univ.filter (fun b₁ ↦ c1 b₁ = u),
            ∑ v ∈ Finset.range (l + 1),
              ∑ b₂ ∈ Finset.univ.filter (fun b₂ ↦ c2 b₂ = v),
                g ((c1 b₁ : ℝ) - (c2 b₂ : ℝ)) := by
            refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
            exact (Finset.sum_fiberwise_of_maps_to (g := c2) (fun b₂ _ ↦ hc2 b₂)
              (fun b₂ ↦ g ((c1 b₁ : ℝ) - (c2 b₂ : ℝ)))).symm
      _ = ∑ v ∈ Finset.range (l + 1),
            ∑ b₁ ∈ Finset.univ.filter (fun b₁ ↦ c1 b₁ = u),
              ∑ b₂ ∈ Finset.univ.filter (fun b₂ ↦ c2 b₂ = v),
                g ((c1 b₁ : ℝ) - (c2 b₂ : ℝ)) := Finset.sum_comm
      _ = ∑ v ∈ Finset.range (l + 1),
            (l.choose u : ℝ) * (l.choose v : ℝ) * g ((u : ℝ) - (v : ℝ)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hfib2 : (Finset.univ.filter (fun b₂ ↦ c2 b₂ = v)).card = l.choose v := by
            rw [← h2]
            exact card_filter_sum_eq_choose S₂ v
          have hterm : ∀ b₁ ∈ Finset.univ.filter (fun b₁ ↦ c1 b₁ = u),
              ∀ b₂ ∈ Finset.univ.filter (fun b₂ ↦ c2 b₂ = v),
                g ((c1 b₁ : ℝ) - (c2 b₂ : ℝ)) = g ((u : ℝ) - (v : ℝ)) := by
            intro b₁ hb₁ b₂ hb₂
            rw [(Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2]
          calc (∑ b₁ ∈ Finset.univ.filter (fun b₁ ↦ c1 b₁ = u),
                  ∑ b₂ ∈ Finset.univ.filter (fun b₂ ↦ c2 b₂ = v),
                    g ((c1 b₁ : ℝ) - (c2 b₂ : ℝ)))
              = ∑ b₁ ∈ Finset.univ.filter (fun b₁ ↦ c1 b₁ = u),
                  ∑ _b₂ ∈ Finset.univ.filter (fun b₂ ↦ c2 b₂ = v),
                    g ((u : ℝ) - (v : ℝ)) := by
                  refine Finset.sum_congr rfl fun b₁ hb₁ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦
                    hterm b₁ hb₁ b₂ hb₂
            _ = ((Finset.univ.filter (fun b₁ ↦ c1 b₁ = u)).card : ℝ) *
                  ((Finset.univ.filter (fun b₂ ↦ c2 b₂ = v)).card : ℝ) *
                    g ((u : ℝ) - (v : ℝ)) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]; ring
            _ = (l.choose u : ℝ) * (l.choose v : ℝ) * g ((u : ℝ) - (v : ℝ)) := by
                  rw [hfib1, hfib2]
  rw [hgroup]
  have hfib_t : (∑ u ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (l + 1),
        (l.choose u : ℝ) * (l.choose v : ℝ) * g ((u : ℝ) - (v : ℝ))) =
      ∑ t ∈ Finset.Icc (-(l : ℤ)) l,
        (Nat.choose (2 * l) (l + t.natAbs) : ℝ) * g (t : ℝ) := by
    have hrange : ∀ u ∈ Finset.range (l + 1), ∀ v ∈ Finset.range (l + 1),
        ((u : ℤ) - (v : ℤ)) ∈ Finset.Icc (-(l : ℤ)) l := fun u hu v hv ↦ by
      have hu' : u ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hv' : v ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      simp only [Finset.mem_Icc]
      omega
    have hsplit_t : (∑ t ∈ Finset.Icc (-(l : ℤ)) l,
          (Nat.choose (2 * l) (l + t.natAbs) : ℝ) * g (t : ℝ)) =
        ∑ t ∈ Finset.Icc (-(l : ℤ)) l,
          ∑ u ∈ Finset.range (l + 1), ∑ v ∈ Finset.range (l + 1),
            (if (u : ℤ) - (v : ℤ) = t then
              (l.choose u : ℝ) * (l.choose v : ℝ) * g (t : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htl : t.natAbs ≤ l := by
        simp only [Finset.mem_Icc] at ht
        omega
      have hsub := sum_choose_mul_choose_sub_int t htl
      rw [← hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit_t]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_eq_single ((u : ℤ) - (v : ℤ))]
    · simp only [↓reduceIte, Int.cast_sub, Int.cast_natCast]
    · intro t _ hne
      simp [hne.symm]
    · intro hnot
      exact False.elim (hnot (hrange u hu v hv))
  rw [hfib_t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

end BinomialDifferenceLaw

section GaussianDiscreteSum

/-- Gaussian discrete sum bound: for any `α > 0` and `l : ℕ`,
`∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) ≤ 1 + Real.sqrt (Real.pi / α)`. -/
theorem sum_exp_neg_mul_sq_Icc_le {α : ℝ} (hα : 0 < α) (l : ℕ) :
    ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) ≤
      1 + Real.sqrt (Real.pi / α) := by
  have hsplit : ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) =
      1 + 2 * ∑ k ∈ Finset.Icc 1 l, Real.exp (-α * (k : ℝ) ^ 2) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hsub1 : Finset.Icc (-(l + 1 : ℤ)) (l + 1) =
          insert (-(l + 1 : ℤ)) (insert (l + 1 : ℤ) (Finset.Icc (-(l : ℤ)) l)) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn1 : (-(l + 1 : ℤ)) ∉ insert (l + 1 : ℤ) (Finset.Icc (-(l : ℤ)) l) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hn2 : (l + 1 : ℤ) ∉ Finset.Icc (-(l : ℤ)) l := by
        simp only [Finset.mem_Icc]
        omega
      have hsub2 : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn3 : l + 1 ∉ Finset.Icc 1 l := by simp
      have hl_cast1 : -(((l + 1 : ℕ) : ℤ)) = -(l + 1 : ℤ) := by push_cast; rfl
      have hl_cast2 : (((l + 1 : ℕ) : ℤ)) = (l + 1 : ℤ) := by push_cast; rfl
      rw [hl_cast1, hl_cast2, hsub1, Finset.sum_insert hn1, Finset.sum_insert hn2, ih, hsub2,
        Finset.sum_insert hn3]
      push_cast
      simp only [neg_sq]
      ring
  have hint_pos : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x ^ 2) =
      Real.sqrt (Real.pi / α) / 2 := by
    have hfull : ∫ x : ℝ, Real.exp (-α * x ^ 2) = Real.sqrt (Real.pi / α) :=
      integral_gaussian α
    have heven : ∫ x in Set.Iic (0 : ℝ), Real.exp (-α * x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x ^ 2) := by
      have hneg := integral_comp_neg_Ioi 0 (fun x : ℝ ↦ Real.exp (-α * x ^ 2))
      simp only [neg_zero, neg_sq] at hneg
      exact hneg.symm
    have hsplit_int : ∫ x : ℝ, Real.exp (-α * x ^ 2) =
        (∫ x in Set.Iic (0 : ℝ), Real.exp (-α * x ^ 2)) +
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x ^ 2) := by
      have hint_all : Integrable (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) :=
        integrable_exp_neg_mul_sq hα
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn,
        Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    linarith
  have hsum_int : ∑ k ∈ Finset.Icc 1 l, Real.exp (-α * (k : ℝ) ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x ^ 2) := by
    have hstep : ∀ k ∈ Finset.Icc 1 l,
        Real.exp (-α * (k : ℝ) ^ 2) ≤
          ∫ x in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-α * x ^ 2) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hmono : ∀ x ∈ Set.Icc ((k : ℝ) - 1) k,
          Real.exp (-α * (k : ℝ) ^ 2) ≤ Real.exp (-α * x ^ 2) := by
        intro x hx
        rw [Real.exp_le_exp]
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have hxk : x ≤ k := hx.2
        have hsq : x ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) := by fun_prop
      have hint_ivl : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) volume
          ((k : ℝ) - 1) k := hc.intervalIntegrable _ _
      have hconst := intervalIntegral.integral_mono_on (by linarith : (k : ℝ) - 1 ≤ k)
        intervalIntegrable_const hint_ivl hmono
      simpa using hconst
    have hsum_ivl : ∑ k ∈ Finset.Icc 1 l,
          ∫ x in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-α * x ^ 2) =
        ∫ x in (0 : ℝ)..(l : ℝ), Real.exp (-α * x ^ 2) := by
      clear hstep hsplit
      induction l with
      | zero => simp
      | succ l ih =>
        have hsub2 : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub2, Finset.sum_insert (by simp), ih]
        have hc : Continuous (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) := by fun_prop
        have hcat := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) (0 : ℝ) l)
          (hc.intervalIntegrable (μ := volume) (l : ℝ) ((l + 1 : ℕ) : ℝ))
        push_cast at hcat ⊢
        simpa [add_sub_cancel_right, add_comm] using hcat
    have hivl_Ioi : ∫ x in (0 : ℝ)..(l : ℝ), Real.exp (-α * x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-α * x ^ 2) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg l)]
      exact MeasureTheory.setIntegral_mono_set
        (integrable_exp_neg_mul_sq hα).integrableOn
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
    exact (Finset.sum_le_sum hstep).trans (hsum_ivl.le.trans hivl_Ioi)
  linarith

/-- Refutation of the literal discrete Gaussian sum bound in `main.tex:589-594` and `892-896`:
for all `l : ℕ` and `α ≥ 1`, omitting the `t = 0` term and halving the Gaussian integral yields
`√π / (2 * √α) < ∑ t ∈ Finset.Icc (-(l : ℤ)) l, exp (-α * (t : ℝ) ^ 2)`. -/
theorem refute_gaussian_discrete_sum_bound (l : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    Real.sqrt Real.pi / (2 * Real.sqrt α) <
      ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) l := by simp
  have hsum1 : (1 : ℝ) ≤ ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) := by
    have hle := Finset.single_le_sum (s := Finset.Icc (-(l : ℤ)) l)
      (f := fun t : ℤ ↦ Real.exp (-α * (t : ℝ) ^ 2))
      (fun t _ ↦ (Real.exp_pos (-α * (t : ℝ) ^ 2)).le) h0
    simpa using hle
  have hpi : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hsqrt_a : 1 ≤ Real.sqrt α := Real.le_sqrt_of_sq_le (by linarith)
  have hden : 0 < 2 * Real.sqrt α := by positivity
  exact ((div_lt_one hden).mpr (by linarith)).trans_le hsum1

/-- Even after restoring the missing factor of `2` in `2 ∫₀^∞ e^{-α t^2} dt = √(π / α)`,
omitting the `t = 0` term fails for every `l : ℕ` whenever `4 ≤ α`:
`√(π / α) < ∑ t ∈ Finset.Icc (-(l : ℤ)) l, exp (-α * (t : ℝ) ^ 2)`. -/
theorem refute_gaussian_discrete_sum_bound_four (l : ℕ) {α : ℝ} (hα : 4 ≤ α) :
    Real.sqrt (Real.pi / α) <
      ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) l := by simp
  have hsum1 : (1 : ℝ) ≤ ∑ t ∈ Finset.Icc (-(l : ℤ)) l, Real.exp (-α * (t : ℝ) ^ 2) := by
    have hle := Finset.single_le_sum (s := Finset.Icc (-(l : ℤ)) l)
      (f := fun t : ℤ ↦ Real.exp (-α * (t : ℝ) ^ 2))
      (fun t _ ↦ (Real.exp_pos (-α * (t : ℝ) ^ 2)).le) h0
    simpa using hle
  have hlt1 : Real.pi / α < 1 :=
    (div_lt_one (by positivity : 0 < α)).mpr (by linarith [Real.pi_lt_d2])
  exact ((Real.sqrt_lt' zero_lt_one).mpr (by linarith)).trans_le hsum1

/-- Refutation of the Z-channel single-row base factor in `main.tex:903`: at `p = 1 / 2`
(`zChannelCp (1 / 2) = 1 / 2`), for all `1 ≤ l ≤ k`, the claimed factor exceeds `1`. -/
theorem refute_zchannel_single_row_factor {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    1 < (Real.exp 1 / Real.sqrt Real.pi) /
      Real.sqrt (2 * zChannelCp (1 / 2) * (l : ℝ) / k + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hl.trans hlk)
  have hdiv : (l : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hlk)
  have harg : 2 * zChannelCp (1 / 2) * (l : ℝ) / k + 1 ≤ 2 := by
    rw [zChannelCp_half]
    calc 2 * (1 / 2 : ℝ) * (l : ℝ) / k + 1 = (l : ℝ) / k + 1 := by ring
      _ ≤ 2 := by linarith
  have hsqrt_le : Real.sqrt (2 * zChannelCp (1 / 2) * (l : ℝ) / k + 1) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt harg
  have hsqrt_2pi : Real.sqrt 2 * Real.sqrt Real.pi < Real.exp 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine (Real.sqrt_lt' (Real.exp_pos 1)).mpr ?_
    have h2pi : 2 * Real.pi < 6.3 := by linarith [Real.pi_lt_d2]
    have he2 : (6.3 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
    linarith
  have hsqrt_2 : Real.sqrt 2 < Real.exp 1 / Real.sqrt Real.pi :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)).mpr hsqrt_2pi
  have hden_pos : 0 < Real.sqrt (2 * zChannelCp (1 / 2) * (l : ℝ) / k + 1) :=
    Real.sqrt_pos.mpr (by rw [zChannelCp_half]; positivity)
  exact (one_lt_div hden_pos).mpr (hsqrt_le.trans_lt hsqrt_2)

/-- Concrete witness (`k = 1`, `l = 1`, `p = 1 / 2`) confirming the Z-channel single-row base
factor in `main.tex:903` strictly exceeds `1`. -/
theorem refute_zchannel_single_row_factor_witness :
    ∃ (k l : ℕ) (p : ℝ), 1 ≤ l ∧ l ≤ k ∧ 0 < p ∧ p < 1 ∧
      1 < (Real.exp 1 / Real.sqrt Real.pi) /
        Real.sqrt (2 * zChannelCp p * (l : ℝ) / k + 1) :=
  ⟨1, 1, 1 / 2, le_rfl, le_rfl, by norm_num, by norm_num,
    refute_zchannel_single_row_factor le_rfl le_rfl⟩

end GaussianDiscreteSum

end Papers.arxiv_2601_11797
