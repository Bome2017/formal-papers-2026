module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Gismatullin, Patrick Tardivel, "Beta
   distribution and associated Stirling numbers of the second kind", arXiv:2601.08453,
   https://arxiv.org/abs/2601.08453, DOI: https://doi.org/10.37190/0208-4147.00156. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2601_08453.JensenBounds
public import Papers.arxiv_2601_08453.TailConvolution

import PaperLib.Combinatorics.Enumerative.Stirling
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for Stirling Numbers of the Second Kind and Bell Numbers

This module formalizes Section 4.1 and Section 4.2 of Gismatullin and Tardivel:

- **Section 4.1 (lines 215–229)**: specializing Propositions `\label{prop:bounds_Jansen}` and
  `\label{prop:asym}` at $r = 1$ yields the combined upper and lower bounds
  $$L(p, m) \le S_1(p, m) \le U(p, m)$$
  for Stirling numbers of the second kind (`Nat.stirlingSecond`) valid for all $m \in \mathbb{N}$
  and $p \in \mathbb{N}_{>0}$, together with the comparison $U(p, m) \le U_{\mathrm{rd}}(p, m)$
  for $1 \le m < p$ against the upper bound of Rennie and Dobson (1969), and the explicit
  counterexample $31 = L_{\mathrm{rd}}(6, 2) > L(6, 2) = 28.5$ showing that $L(p, m)$ is not
  uniformly larger than $L_{\mathrm{rd}}(p, m)$ for $1 \le m \le p$.
- **Section 4.2 (eq. (15), lines 257–275)**: summing $U(p, m)$ over $0 \le m \le p$ gives the
  Bell number upper bound
  $$B(p) \le U(p) = \sum_{m = 0}^{p} U(p, m) \le \sum_{m = 0}^{+\infty} \frac{m^p}{m!} = e B(p),$$
  where the final equality is Dobiński's formula.

## Main declarations

- `Papers.arxiv_2601_08453.stirlingUpperBound` and
  `Papers.arxiv_2601_08453.stirlingLowerBound`: $U(p, m)$ and $L(p, m)$ (lines 217–218).
- `Papers.arxiv_2601_08453.stirlingSecond_le_stirlingUpperBound`,
  `Papers.arxiv_2601_08453.stirlingLowerBound_le_stirlingSecond`, and
  `Papers.arxiv_2601_08453.stirlingLowerBound_zero_right`: $L(p, m) \le S_1(p, m) \le U(p, m)$
  for all $m \in \mathbb{N}$ and $p \in \mathbb{N}_{>0}$ (lines 215–218).
- `Papers.arxiv_2601_08453.rennieDobsonLower` and
  `Papers.arxiv_2601_08453.rennieDobsonUpper`: $L_{\mathrm{rd}}(p, m)$ and
  $U_{\mathrm{rd}}(p, m)$ (eq. (14), line 223).
- `Papers.arxiv_2601_08453.stirlingUpperBound_le_rennieDobsonUpper`,
  `Papers.arxiv_2601_08453.rennieDobsonLower_six_two`,
  `Papers.arxiv_2601_08453.stirlingLowerBound_six_two`,
  `Papers.arxiv_2601_08453.rennieDobsonLower_six_two_gt`, and
  `Papers.arxiv_2601_08453.not_forall_rennieDobsonLower_le_stirlingLowerBound`: Rennie--Dobson
  upper-bound dominance and $(p, m) = (6, 2)$ refutation of uniform lower-bound dominance
  (lines 225–229).
- `Papers.arxiv_2601_08453.bellUpperBound`,
  `Papers.arxiv_2601_08453.bell_le_bellUpperBound`,
  `Papers.arxiv_2601_08453.hasSum_pow_div_factorial_exp_mul_bell`,
  `Papers.arxiv_2601_08453.tsum_pow_div_factorial_eq_exp_mul_bell`, and
  `Papers.arxiv_2601_08453.bellUpperBound_le_exp_mul_bell`: eq. (15) and Dobiński's formula
  upper bound $B(p) \le U(p) \le e B(p)$ (lines 260–275).

## Source correspondence

Source file: `HAL_article.tex` (`arXiv:2601.08453v1`):

- Section 4.1, Stirling bounds $U(p, m)$ and $L(p, m)$ (lines 215–218):
  `Papers.arxiv_2601_08453.stirlingUpperBound`,
  `Papers.arxiv_2601_08453.stirlingLowerBound`,
  `Papers.arxiv_2601_08453.stirlingSecond_le_stirlingUpperBound`,
  `Papers.arxiv_2601_08453.stirlingLowerBound_le_stirlingSecond`,
  `Papers.arxiv_2601_08453.stirlingLowerBound_zero_right`.
- Section 4.1, Rennie--Dobson comparison & $(6, 2)$ counterexample (eq. (14), lines 221–229):
  `Papers.arxiv_2601_08453.rennieDobsonLower`,
  `Papers.arxiv_2601_08453.rennieDobsonUpper`,
  `Papers.arxiv_2601_08453.stirlingUpperBound_le_rennieDobsonUpper`,
  `Papers.arxiv_2601_08453.rennieDobsonLower_six_two`,
  `Papers.arxiv_2601_08453.stirlingLowerBound_six_two`,
  `Papers.arxiv_2601_08453.rennieDobsonLower_six_two_gt`,
  `Papers.arxiv_2601_08453.not_forall_rennieDobsonLower_le_stirlingLowerBound`.
- Section 4.2, Bell number upper bound and Dobiński's formula (eq. (15), lines 257–275):
  `Papers.arxiv_2601_08453.bellUpperBound`,
  `Papers.arxiv_2601_08453.bell_le_bellUpperBound`,
  `Papers.arxiv_2601_08453.hasSum_pow_div_factorial_exp_mul_bell`,
  `Papers.arxiv_2601_08453.tsum_pow_div_factorial_eq_exp_mul_bell`,
  `Papers.arxiv_2601_08453.bellUpperBound_le_exp_mul_bell`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08453

open Polynomial
open scoped Nat

/-- Upper bound $U(p, m)$ for Stirling numbers of the second kind (line 217 of `HAL_article.tex`):
$$U(p, m) = \min\left\{\frac{m^p}{m!},\, \binom{p}{m}\left(\frac{m}{2}\right)^{p - m}
\left(1 + \frac{2^{p - m} + m - p - 1}{3 m}\right)\right\}.$$ -/
noncomputable def stirlingUpperBound (p m : ℕ) : ℝ :=
  min ((m : ℝ) ^ p / (m ! : ℝ))
    ((p.choose m : ℝ) * ((m : ℝ) / 2) ^ ((p : ℤ) - (m : ℤ)) *
      (1 + ((2 : ℝ) ^ ((p : ℤ) - (m : ℤ)) + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ))))

/-- Lower bound $L(p, m)$ for Stirling numbers of the second kind (line 218 of `HAL_article.tex`):
$$L(p, m) = \max\left\{\frac{m^p}{m!} - \frac{(m - 1)^{p - m}}{m!}
\sum_{i = 1}^{m} \binom{p}{m - i}(m - 1)^i,\, \binom{p}{m}
\left(\frac{m}{2}\right)^{p - m}\right\}.$$ -/
noncomputable def stirlingLowerBound (p m : ℕ) : ℝ :=
  max ((m : ℝ) ^ p / (m ! : ℝ) -
        (((m : ℝ) - 1) ^ ((p : ℤ) - (m : ℤ)) / (m ! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 m, ((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i)
    ((p.choose m : ℝ) * ((m : ℝ) / 2) ^ ((p : ℤ) - (m : ℤ)))

/-- Rennie and Dobson's (1969) lower bound $L_{\mathrm{rd}}(p, m)$ (eq. (14), line 223):
$$L_{\mathrm{rd}}(p, m) = \frac{1}{2}(m^2 + m + 2) m^{p - m - 1} - 1.$$ -/
noncomputable def rennieDobsonLower (p m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((m : ℝ) ^ 2 + (m : ℝ) + 2) * (m : ℝ) ^ ((p : ℤ) - (m : ℤ) - 1) - 1

/-- Rennie and Dobson's (1969) upper bound $U_{\mathrm{rd}}(p, m)$ (eq. (14), line 223):
$$U_{\mathrm{rd}}(p, m) = \frac{1}{2}\binom{p}{m} m^{p - m}.$$ -/
noncomputable def rennieDobsonUpper (p m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (p.choose m : ℝ) * (m : ℝ) ^ ((p : ℤ) - (m : ℤ))

private lemma zpow_sub_natCast {a : ℝ} {p m : ℕ} (hpm : m ≤ p) :
    a ^ ((p : ℤ) - (m : ℤ)) = a ^ (p - m) := by
  have hsub : (p : ℤ) - (m : ℤ) = ((p - m : ℕ) : ℤ) := by omega
  rw [hsub, zpow_natCast]

private lemma stirlingUpperBound_of_le {p m : ℕ} (hpm : m ≤ p) :
    stirlingUpperBound p m =
      min ((m : ℝ) ^ p / (m ! : ℝ))
        ((p.choose m : ℝ) * ((m : ℝ) / 2) ^ (p - m) *
          (1 + ((2 : ℝ) ^ (p - m) + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ)))) := by
  simp only [stirlingUpperBound, zpow_sub_natCast hpm]

private lemma stirlingLowerBound_of_le {p m : ℕ} (hpm : m ≤ p) :
    stirlingLowerBound p m =
      max ((m : ℝ) ^ p / (m ! : ℝ) -
            (((m : ℝ) - 1) ^ (p - m) / (m ! : ℝ)) *
              ∑ i ∈ Finset.Icc 1 m, ((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i)
        ((p.choose m : ℝ) * ((m : ℝ) / 2) ^ (p - m)) := by
  simp only [stirlingLowerBound, zpow_sub_natCast hpm]

private lemma rennieDobsonUpper_of_le {p m : ℕ} (hpm : m ≤ p) :
    rennieDobsonUpper p m = (1 / 2 : ℝ) * (p.choose m : ℝ) * (m : ℝ) ^ (p - m) := by
  simp only [rennieDobsonUpper, zpow_sub_natCast hpm]

private lemma stirlingSecond_le_jensen_one {p m : ℕ} (hm : 1 ≤ m) (hpm : m ≤ p) :
    (p.stirlingSecond m : ℝ) ≤
      (p.choose m : ℝ) * ((m : ℝ) / 2) ^ (p - m) *
        (1 + ((2 : ℝ) ^ (p - m) + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 := associatedStirlingSecond_le_jensen hm (le_rfl : 1 ≤ 1) (by simpa using hpm)
  rw [associatedStirlingSecond_one, one_mul] at h1
  refine h1.trans_eq ?_
  have hp_cast : (p : ℝ) = (m : ℝ) + ((p - m : ℕ) : ℝ) := by
    have hnat : p = m + (p - m) := (Nat.add_sub_of_le hpm).symm
    conv_lhs => rw [hnat]
    push_cast
    ring
  rw [Nat.cast_choose ℝ hpm, hp_cast, div_pow]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
  have hden : ((m ! : ℝ) * ((p - m)! : ℝ) * ((1 : ℝ) + 1) ^ (p - m) *
      ((m : ℝ) * ((1 : ℝ) + 2)) * (2 : ℝ) ^ (p - m) * (3 * (m : ℝ))) ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma stirlingSecond_le_pow_div_factorial {p m : ℕ} (hm : 1 ≤ m) (hpm : m ≤ p) :
    (p.stirlingSecond m : ℝ) ≤ (m : ℝ) ^ p / (m ! : ℝ) := by
  have ha := associatedStirlingSecond_le_asym hm (le_rfl : 1 ≤ 1) (by simpa using hpm)
  rw [associatedStirlingSecond_one] at ha
  exact ha

/-- **Section 4.1 Upper Bound (line 217)**: for all $m \in \mathbb{N}$ and $p \in \mathbb{N}_{>0}$,
$S_1(p, m) \le U(p, m)$. -/
theorem stirlingSecond_le_stirlingUpperBound {p m : ℕ} (hp : 1 ≤ p) :
    (p.stirlingSecond m : ℝ) ≤ stirlingUpperBound p m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [stirlingUpperBound_of_le (Nat.zero_le _)]
    simp [Nat.stirlingSecond_succ_zero]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rcases le_or_gt m p with hpm | hmp
    · rw [stirlingUpperBound_of_le hpm]
      exact le_min
        (stirlingSecond_le_pow_div_factorial hm hpm)
        (stirlingSecond_le_jensen_one hm hpm)
    · have hs0 : p.stirlingSecond m = 0 := Nat.stirlingSecond_eq_zero_of_lt hmp
      have hc0 : p.choose m = 0 := Nat.choose_eq_zero_of_lt hmp
      rw [hs0, Nat.cast_zero, stirlingUpperBound]
      refine le_min (by positivity) ?_
      rw [hc0]
      simp

private lemma jensen_one_le_stirlingSecond {p m : ℕ} (hm : 1 ≤ m) (hpm : m ≤ p) :
    (p.choose m : ℝ) * ((m : ℝ) / 2) ^ (p - m) ≤ (p.stirlingSecond m : ℝ) := by
  have h1 := associatedStirlingSecond_ge_jensen hm (le_rfl : 1 ≤ 1) (by simpa using hpm)
  rw [associatedStirlingSecond_one, one_mul] at h1
  refine Eq.trans_le ?_ h1
  rw [Nat.cast_choose ℝ hpm, div_pow]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
  have hden : ((m ! : ℝ) * ((p - m)! : ℝ) * ((1 : ℝ) + 1) ^ (p - m) *
      (2 : ℝ) ^ (p - m)) ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma asym_one_le_stirlingSecond {p m : ℕ} (hm : 1 ≤ m) (hpm : m ≤ p) :
    (m : ℝ) ^ p / (m ! : ℝ) -
        (((m : ℝ) - 1) ^ (p - m) / (m ! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 m, ((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i ≤
      (p.stirlingSecond m : ℝ) := by
  have h1 := associatedStirlingSecond_ge_asym hm (le_rfl : 1 ≤ 1) (by simpa using hpm)
  rw [associatedStirlingSecond_one, one_mul] at h1
  refine Eq.trans_le ?_ h1
  norm_num
  left
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hle : m - i ≤ p := le_trans (Nat.sub_le m i) hpm
  have hidx : p - (m - i) = p - m + i := by omega
  rw [← Nat.choose_symm hle, hidx]

private lemma asym_one_sub_eq_zero_of_lt {p m : ℕ} (hp : 1 ≤ p) (hmp : p < m) :
    (m : ℝ) ^ p / (m ! : ℝ) -
        (((m : ℝ) - 1) ^ ((p : ℤ) - (m : ℤ)) / (m ! : ℝ)) *
          ∑ i ∈ Finset.Icc 1 m, ((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i = 0 := by
  have hm2 : 2 ≤ m := by omega
  have hx : (m : ℝ) - 1 ≠ 0 := by
    have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hsum :
      ((m : ℝ) - 1) ^ ((p : ℤ) - (m : ℤ)) *
          ∑ i ∈ Finset.Icc 1 m, ((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i =
        (m : ℝ) ^ p := by
    rw [Finset.mul_sum]
    have hterm :
        ∑ i ∈ Finset.Icc 1 m,
            ((m : ℝ) - 1) ^ ((p : ℤ) - (m : ℤ)) *
              (((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i) =
          ∑ i ∈ Finset.Icc 1 m,
            ((p.choose (m - i) : ℕ) : ℝ) *
              ((m : ℝ) - 1) ^ ((p : ℤ) - ((m - i : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hidx : (p : ℤ) - (m : ℤ) + (i : ℤ) = (p : ℤ) - ((m - i : ℕ) : ℤ) := by omega
      calc
        ((m : ℝ) - 1) ^ ((p : ℤ) - (m : ℤ)) *
            (((p.choose (m - i) : ℕ) : ℝ) * ((m : ℝ) - 1) ^ i) =
          ((p.choose (m - i) : ℕ) : ℝ) *
            (((m : ℝ) - 1) ^ ((p : ℤ) - (m : ℤ)) * ((m : ℝ) - 1) ^ (i : ℤ)) := by
          rw [zpow_natCast]
          ring
        _ = ((p.choose (m - i) : ℕ) : ℝ) *
              ((m : ℝ) - 1) ^ ((p : ℤ) - ((m - i : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hx, hidx]
    rw [hterm]
    have hreindex :
        ∑ i ∈ Finset.Icc 1 m,
            ((p.choose (m - i) : ℕ) : ℝ) *
              ((m : ℝ) - 1) ^ ((p : ℤ) - ((m - i : ℕ) : ℤ)) =
          ∑ j ∈ Finset.range m,
            ((p.choose j : ℕ) : ℝ) * ((m : ℝ) - 1) ^ ((p : ℤ) - (j : ℤ)) := by
      refine Finset.sum_nbij' (fun i ↦ m - i) (fun j ↦ m - j) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        omega
      · intro _ _
        rfl
    rw [hreindex]
    have hsub : Finset.range (p + 1) ⊆ Finset.range m := Finset.range_mono hmp
    have htrunc :
        ∑ j ∈ Finset.range m,
            ((p.choose j : ℕ) : ℝ) * ((m : ℝ) - 1) ^ ((p : ℤ) - (j : ℤ)) =
          ∑ j ∈ Finset.range (p + 1),
            ((p.choose j : ℕ) : ℝ) * ((m : ℝ) - 1) ^ ((p : ℤ) - (j : ℤ)) := by
      refine (Finset.sum_subset hsub ?_).symm
      intro j hj hjp
      rw [Finset.mem_range] at hj hjp
      have hj_gt : p < j := by omega
      simp [Nat.choose_eq_zero_of_lt hj_gt]
    rw [htrunc]
    have hbinom :
        ∑ j ∈ Finset.range (p + 1),
            ((p.choose j : ℕ) : ℝ) * ((m : ℝ) - 1) ^ ((p : ℤ) - (j : ℤ)) =
          ∑ j ∈ Finset.range (p + 1),
            (1 : ℝ) ^ j * ((m : ℝ) - 1) ^ (p - j) * (p.choose j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [zpow_sub_natCast hj_le, one_pow, one_mul, mul_comm]
    rw [hbinom, ← add_pow (1 : ℝ) ((m : ℝ) - 1) p]
    ring
  rw [div_mul_eq_mul_div, hsum, sub_self]

/-- **Section 4.1 Lower Bound (line 218)**: for all $m \in \mathbb{N}$ and $p \in \mathbb{N}_{>0}$,
$L(p, m) \le S_1(p, m)$. -/
theorem stirlingLowerBound_le_stirlingSecond {p m : ℕ} (hp : 1 ≤ p) :
    stirlingLowerBound p m ≤ (p.stirlingSecond m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [stirlingLowerBound_of_le (Nat.zero_le _)]
    simp [Nat.stirlingSecond_succ_zero]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rcases le_or_gt m p with hpm | hmp
    · rw [stirlingLowerBound_of_le hpm]
      exact max_le (asym_one_le_stirlingSecond hm hpm) (jensen_one_le_stirlingSecond hm hpm)
    · have hs0 : p.stirlingSecond m = 0 := Nat.stirlingSecond_eq_zero_of_lt hmp
      have hc0 : p.choose m = 0 := Nat.choose_eq_zero_of_lt hmp
      rw [hs0, Nat.cast_zero, stirlingLowerBound]
      refine max_le (asym_one_sub_eq_zero_of_lt hp hmp).le ?_
      rw [hc0]
      simp

/-- At $m = 0$ and $p \ge 1$, $L(p, 0) = 0 \le S_1(p, 0)$. -/
theorem stirlingLowerBound_zero_right {p : ℕ} (hp : 1 ≤ p) :
    stirlingLowerBound p 0 ≤ (p.stirlingSecond 0 : ℝ) :=
  stirlingLowerBound_le_stirlingSecond hp

private lemma four_le_two_pow_add_two_mul (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℝ) ≤ (2 : ℝ) ^ k + 2 * (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ]
      push_cast
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith

/-- **Section 4.1 Rennie--Dobson Upper-Bound Comparison (line 227)**: for $1 \le m < p$,
$$U(p, m) \le \binom{p}{m}\left(\frac{m}{2}\right)^{p - m}
\left(1 + \frac{2^{p - m} + m - p - 1}{3 m}\right) \le
\frac{1}{2}\binom{p}{m} m^{p - m} = U_{\mathrm{rd}}(p, m).$$ -/
theorem stirlingUpperBound_le_rennieDobsonUpper {p m : ℕ} (hm : 1 ≤ m) (hmp : m < p) :
    stirlingUpperBound p m ≤ rennieDobsonUpper p m := by
  rw [stirlingUpperBound_of_le (le_of_lt hmp), rennieDobsonUpper_of_le (le_of_lt hmp)]
  refine (min_le_right _ _).trans ?_
  set k := p - m
  have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hmp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have h2k_ge : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    have hnat : k + 1 ≤ 2 ^ k := by
      have := Nat.lt_two_pow_self (n := k)
      omega
    exact_mod_cast hnat
  have hp_sub : (m : ℝ) - (p : ℝ) = -(k : ℝ) := by
    have hnat : p = m + k := (Nat.add_sub_of_le (le_of_lt hmp)).symm
    conv_lhs => rw [hnat]
    push_cast
    ring
  have hnum_nonneg : 0 ≤ (2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1 := by
    linarith [hp_sub]
  have hfrac_le :
      ((2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ)) ≤
        ((2 : ℝ) ^ k - (k : ℝ) - 1) / 3 := by
    have hnum_eq : (2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1 = (2 : ℝ) ^ k - (k : ℝ) - 1 := by
      linarith [hp_sub]
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by linarith [hnum_eq]) (by positivity) (by linarith)
  have hbracket :
      1 + ((2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ)) ≤ (2 : ℝ) ^ k / 2 := by
    have h4 := four_le_two_pow_add_two_mul k hk1
    linarith
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  have hfactor :
      ((m : ℝ) / 2) ^ k * (1 + ((2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ))) ≤
        (1 / 2 : ℝ) * (m : ℝ) ^ k := by
    rw [div_pow]
    calc
      ((m : ℝ) ^ k / (2 : ℝ) ^ k) *
          (1 + ((2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ))) ≤
        ((m : ℝ) ^ k / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k / 2) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ = (1 / 2 : ℝ) * (m : ℝ) ^ k := by
        field_simp [h2k_pos.ne']
  calc
    (p.choose m : ℝ) * ((m : ℝ) / 2) ^ k *
        (1 + ((2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ))) =
      (p.choose m : ℝ) *
        (((m : ℝ) / 2) ^ k * (1 + ((2 : ℝ) ^ k + (m : ℝ) - (p : ℝ) - 1) / (3 * (m : ℝ)))) := by
      ring
    _ ≤ (p.choose m : ℝ) * ((1 / 2 : ℝ) * (m : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
    _ = (1 / 2 : ℝ) * (p.choose m : ℝ) * (m : ℝ) ^ k := by ring

/-- Exact evaluation $L_{\mathrm{rd}}(6, 2) = 31$ (line 229 of `HAL_article.tex`). -/
theorem rennieDobsonLower_six_two : rennieDobsonLower 6 2 = 31 := by
  dsimp [rennieDobsonLower]
  norm_num

/-- Exact evaluation $L(6, 2) = 28.5$ (line 229 of `HAL_article.tex`). -/
theorem stirlingLowerBound_six_two : stirlingLowerBound 6 2 = 57 / 2 := by
  rw [stirlingLowerBound_of_le (by decide)]
  have hc : (6 : ℕ).choose 2 = 15 := by decide
  have hsum :
      ∑ i ∈ Finset.Icc 1 2,
          (((6 : ℕ).choose (2 - i) : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ^ i = 7 := by
    have hicc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hicc, Finset.sum_pair (by decide)]
    norm_num
  rw [hsum, hc]
  norm_num

/-- **Section 4.1 Counterexample (line 229)**: $31 = L_{\mathrm{rd}}(6, 2) > L(6, 2) = 28.5$,
showing that $L(p, m)$ is not uniformly larger than $L_{\mathrm{rd}}(p, m)$. -/
theorem rennieDobsonLower_six_two_gt : stirlingLowerBound 6 2 < rennieDobsonLower 6 2 := by
  rw [stirlingLowerBound_six_two, rennieDobsonLower_six_two]
  norm_num

/-- **Section 4.1 Non-Dominance of $L(p, m)$ over $L_{\mathrm{rd}}(p, m)$ (line 229)**:
$L(p, m)$ is not uniformly larger than $L_{\mathrm{rd}}(p, m)$ for all $1 \le m \le p$,
witnessed by $(p, m) = (6, 2)$ where $L(6, 2) = 28.5 < 31 = L_{\mathrm{rd}}(6, 2)$. -/
theorem not_forall_rennieDobsonLower_le_stirlingLowerBound :
    ¬ ∀ p m : ℕ, 1 ≤ m → m ≤ p → rennieDobsonLower p m ≤ stirlingLowerBound p m := by
  intro h
  have h62 := h 6 2 (by decide) (by decide)
  linarith [rennieDobsonLower_six_two_gt]

/-- **Equation (15) (line 260 of `HAL_article.tex`)**: upper bound $U(p)$ for the $p$-th Bell
number $B(p)$ (`Nat.bell p`),
$$U(p) = \sum_{m = 0}^{p} \min\left\{\frac{m^p}{m!},\, \binom{p}{m}\left(\frac{m}{2}\right)^{p - m}
\left(1 + \frac{2^{p - m} + m - p - 1}{3 m}\right)\right\}.$$ -/
noncomputable def bellUpperBound (p : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (p + 1), stirlingUpperBound p m

/-- **Section 4.2 Upper Bound (eq. (15), line 260)**: for all $p \in \mathbb{N}_{>0}$,
$B(p) \le U(p)$. -/
theorem bell_le_bellUpperBound {p : ℕ} (hp : 1 ≤ p) :
    (p.bell : ℝ) ≤ bellUpperBound p := by
  rw [Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_le_sum fun m _ ↦ stirlingSecond_le_stirlingUpperBound hp

private lemma stirlingSecond_succ_one_eq (n : ℕ) : (n + 1).stirlingSecond 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.stirlingSecond_succ_succ, Nat.zero_add, one_mul, ih,
        Nat.stirlingSecond_succ_zero, add_zero]

private lemma hasSum_one_div_factorial :
    HasSum (fun n : ℕ ↦ (1 : ℝ) ^ n / (n ! : ℝ)) (Real.exp 1) := by
  have h1 := Real.hasSum_stirlingSecond_div_factorial 1 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  have h1_shift :
      HasSum (fun n : ℕ ↦ (Nat.stirlingSecond (n + 1) 1 : ℝ) * (1 : ℝ) ^ (n + 1) / ((n + 1)! : ℝ))
        (Real.exp 1 - 1) := by
    rw [hasSum_nat_add_iff
      (f := fun n : ℕ ↦ (Nat.stirlingSecond n 1 : ℝ) * (1 : ℝ) ^ n / (n ! : ℝ)) 1]
    simpa using h1
  have hshift :
      (fun n : ℕ ↦ (Nat.stirlingSecond (n + 1) 1 : ℝ) * (1 : ℝ) ^ (n + 1) / ((n + 1)! : ℝ)) =
        fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1)! : ℝ) := by
    ext n
    simp [stirlingSecond_succ_one_eq]
  have hr1 : ∑ i ∈ Finset.range 1, (1 : ℝ) ^ i / (i ! : ℝ) = 1 := by simp
  rw [← sub_add_cancel (Real.exp 1) (1 : ℝ)]
  nth_rw 4 [← hr1]
  rw [← hasSum_nat_add_iff 1, ← hshift]
  exact h1_shift

private lemma hasSum_descFactorial_div_factorial (k : ℕ) :
    HasSum (fun m : ℕ ↦ (m.descFactorial k : ℝ) / (m ! : ℝ)) (Real.exp 1) := by
  have hzero : ∑ m ∈ Finset.range k, (m.descFactorial k : ℝ) / (m ! : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, zero_div]
  rw [← add_zero (Real.exp 1), ← hzero, ← hasSum_nat_add_iff k]
  have hshift :
      (fun n : ℕ ↦ (((n + k).descFactorial k : ℕ) : ℝ) / (((n + k)! : ℕ) : ℝ)) =
        fun n : ℕ ↦ (1 : ℝ) ^ n / (n ! : ℝ) := by
    ext n
    have hdesc : (n + k).descFactorial k * (n !) = (n + k)! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at hch
      calc
        k ! * (n + k).choose k * n ! = (n + k).choose k * k ! * n ! := by ring
        _ = (n + k)! := hch
    have hcast := congrArg (fun x : ℕ ↦ (x : ℝ)) hdesc
    push_cast at hcast
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnk_ne : ((n + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
    rw [one_pow, div_eq_div_iff hnk_ne hn_ne, one_mul, hcast]
  rw [hshift]
  exact hasSum_one_div_factorial

/-- **Dobiński's Formula (line 275 of `HAL_article.tex`)**: for every $p \in \mathbb{N}$,
$$\sum_{m = 0}^{+\infty} \frac{m^p}{m!} = e B(p).$$ -/
theorem hasSum_pow_div_factorial_exp_mul_bell (p : ℕ) :
    HasSum (fun m : ℕ ↦ (m : ℝ) ^ p / (m ! : ℝ)) (Real.exp 1 * (p.bell : ℝ)) := by
  have hexp :
      (fun m : ℕ ↦ (m : ℝ) ^ p / (m ! : ℝ)) =
        fun m : ℕ ↦ ∑ k ∈ Finset.range (p + 1),
          (p.stirlingSecond k : ℝ) * ((m.descFactorial k : ℝ) / (m ! : ℝ)) := by
    ext m
    have hpoly : (m : ℝ) ^ p =
        (Polynomial.evalRingHom (m : ℝ))
          (∑ k ∈ Finset.range (p + 1), (p.stirlingSecond k : ℝ) • descPochhammer ℝ k) := by
      simpa only [eval_pow, eval_X, ← Polynomial.coe_evalRingHom] using
        congrArg (Polynomial.eval (m : ℝ)) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ p)
    rw [map_sum] at hpoly
    simp only [Polynomial.coe_evalRingHom, eval_smul, smul_eq_mul,
      descPochhammer_eval_eq_descFactorial] at hpoly
    rw [hpoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum, mul_comm (Real.exp 1), Finset.sum_mul]
  exact hasSum_sum fun k _ ↦
    (hasSum_descFactorial_div_factorial k).mul_left (p.stirlingSecond k : ℝ)

/-- `tsum` form of Dobiński's formula $\sum_{m=0}^{+\infty} m^p / m! = e B(p)$. -/
theorem tsum_pow_div_factorial_eq_exp_mul_bell (p : ℕ) :
    (∑' m : ℕ, (m : ℝ) ^ p / (m ! : ℝ)) = Real.exp 1 * (p.bell : ℝ) :=
  (hasSum_pow_div_factorial_exp_mul_bell p).tsum_eq

/-- **Section 4.2 Dobiński Upper Bound (line 275 of `HAL_article.tex`)**: for every
$p \in \mathbb{N}$,
$$U(p) \le \sum_{m = 0}^{+\infty} \frac{m^p}{m!} = e B(p).$$ -/
theorem bellUpperBound_le_exp_mul_bell (p : ℕ) :
    bellUpperBound p ≤ Real.exp 1 * (p.bell : ℝ) := by
  have hsum := hasSum_pow_div_factorial_exp_mul_bell p
  rw [← hsum.tsum_eq]
  calc
    bellUpperBound p ≤ ∑ m ∈ Finset.range (p + 1), (m : ℝ) ^ p / (m ! : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ min_le_left _ _
    _ ≤ ∑' m : ℕ, (m : ℝ) ^ p / (m ! : ℝ) :=
      hsum.summable.sum_le_tsum (Finset.range (p + 1)) fun m _ ↦ by positivity

end Papers.arxiv_2601_08453
