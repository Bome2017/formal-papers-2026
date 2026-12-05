module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Roy
Cerqueti, Marco Ventura, "Manipulation testing based on Benford's Law for discrete scores",
arXiv:2607.13564 (v1), https://arxiv.org/abs/2607.13564. Original paper copyright (c) 2026
Roy Cerqueti, Marco Ventura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and counterexamples formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benford's First-Digit Distribution and Mean Absolute Deviation

Formalization of Section 2 (`sec:benford`, Eq. (1)) of Cerqueti and Ventura, *"Manipulation
testing based on Benford's Law for discrete scores"* (`arXiv:2607.13564v1`):

- `Papers.arxiv_2607_13564.IsProbDist`: finite discrete probability distributions on an index
  type `ι`.
- `Papers.arxiv_2607_13564.benfordFirstDigit`: Benford's first-digit distribution
  $B_j = \log_{10}(1 + 1/j)$ for $j \in \{1, \dots, 9\}$ (Eq. (1)), positivity, strict
  antitonicity, unit sum, and rational numerical bounds for $B_1$ and $B_9$.
- `Papers.arxiv_2607_13564.benfordMAD`: Nigrini's Mean Absolute Deviation (MAD) from Benford's
  first-digit distribution, zero characterization, closed-form point-mass MAD, and the Footnote 1
  numerical bounds $\mathrm{MAD}(\mathbf{e}_1) \in (0.155326, 0.155327)$.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2607_13564

/-! ### Section 2: Benford's First-Digit Distribution and Mean Absolute Deviation -/

section BenfordDistribution

/-- A finite discrete probability distribution on an index type `ι`: nonnegative weights summing
to $1$. -/
structure IsProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop where
  /-- Nonnegativity of all probability masses. -/
  nonneg : ∀ i : ι, 0 ≤ p i
  /-- Unit total probability mass. -/
  sum_eq_one : ∑ i : ι, p i = 1

/-- Benford's first-digit probability distribution $B_j = \log_{10}(1 + 1/j)$ for
$j = d + 1 \in \{1, \dots, 9\}$ (Section 2, Eq. (1)). -/
noncomputable def benfordFirstDigit (d : Fin 9) : ℝ :=
  Real.logb 10 (1 + ((d.1 : ℝ) + 1)⁻¹)

/-- Definitional unfolding of `benfordFirstDigit` in terms of `Real.logb 10`. -/
theorem benfordFirstDigit_eq_logb (d : Fin 9) :
    benfordFirstDigit d = Real.logb 10 (1 + ((d.1 : ℝ) + 1)⁻¹) :=
  rfl

/-- Every Benford first-digit probability is strictly positive. -/
theorem benfordFirstDigit_pos (d : Fin 9) : 0 < benfordFirstDigit d := by
  rw [benfordFirstDigit_eq_logb]
  refine Real.logb_pos (by norm_num) ?_
  have hpos : (0 : ℝ) < ((d.1 : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- Benford's first-digit probabilities are strictly decreasing in the digit $d \in
\mathrm{Fin}\,9$. -/
theorem benfordFirstDigit_strictAnti : StrictAnti benfordFirstDigit := by
  intro a b hab
  rw [benfordFirstDigit_eq_logb, benfordFirstDigit_eq_logb]
  refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
  have ha : (0 : ℝ) < (a.1 : ℝ) + 1 := by positivity
  have hlt : (a.1 : ℝ) + 1 < (b.1 : ℝ) + 1 := by
    have : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have hinv : ((b.1 : ℝ) + 1)⁻¹ < ((a.1 : ℝ) + 1)⁻¹ := (inv_lt_inv₀ (ha.trans hlt) ha).mpr hlt
  linarith

/-- Benford's first-digit probabilities sum to $1$. -/
theorem sum_benfordFirstDigit : ∑ d : Fin 9, benfordFirstDigit d = 1 := by
  have hterm : ∀ d : Fin 9,
      benfordFirstDigit d = Real.logb 10 ((d.1 : ℝ) + 2) - Real.logb 10 ((d.1 : ℝ) + 1) := by
    intro d
    rw [benfordFirstDigit_eq_logb]
    have hpos1 : (0 : ℝ) < (d.1 : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (d.1 : ℝ) + 2 := by positivity
    have hfrac : 1 + ((d.1 : ℝ) + 1)⁻¹ = ((d.1 : ℝ) + 2) / ((d.1 : ℝ) + 1) := by
      have hne : ((d.1 : ℝ) + 1) ≠ 0 := hpos1.ne'
      rw [eq_div_iff hne, add_mul, one_mul, inv_mul_cancel₀ hne]
      ring
    rw [hfrac, Real.logb_div hpos2.ne' hpos1.ne']
  simp_rw [hterm]
  have h10 : Real.logb 10 10 = 1 := Real.logb_self_eq_one (by norm_num)
  have hsum :
      (∑ d : Fin 9, (Real.logb 10 ((d.1 : ℝ) + 2) - Real.logb 10 ((d.1 : ℝ) + 1))) =
        Real.logb 10 10 - Real.logb 10 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    norm_num
  rw [hsum, h10, Real.logb_one, sub_zero]

/-- Mean absolute deviation (MAD) of a $9$-bin distribution `p : Fin 9 → ℝ` from Benford's
first-digit distribution `benfordFirstDigit`. -/
noncomputable def benfordMAD (p : Fin 9 → ℝ) : ℝ :=
  (∑ j : Fin 9, |p j - benfordFirstDigit j|) / 9

@[simp, grind =]
theorem benfordMAD_apply (p : Fin 9 → ℝ) :
    benfordMAD p = (∑ j : Fin 9, |p j - benfordFirstDigit j|) / 9 :=
  rfl

/-- `benfordMAD p = 0` if and only if `p = benfordFirstDigit`. -/
theorem benfordMAD_eq_zero_iff (p : Fin 9 → ℝ) :
    benfordMAD p = 0 ↔ p = benfordFirstDigit := by
  rw [benfordMAD_apply, div_eq_zero_iff, or_iff_left (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff, sub_eq_zero]

/-- Closed-form MAD of a point mass `Pi.single i 1` on digit `i : Fin 9`. -/
theorem benfordMAD_pi_single (i : Fin 9) :
    benfordMAD (Pi.single i (1 : ℝ)) = 2 * (1 - benfordFirstDigit i) / 9 := by
  rw [benfordMAD_apply]
  have hle1 : benfordFirstDigit i ≤ 1 := by
    rw [← sum_benfordFirstDigit]
    exact Finset.single_le_sum (fun j _ ↦ (benfordFirstDigit_pos j).le) (Finset.mem_univ i)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin 9 ↦ |(Pi.single i (1 : ℝ) : Fin 9 → ℝ) j - benfordFirstDigit j|)
    (Finset.mem_univ i)
  rw [← hsplit, Pi.single_eq_same, abs_of_nonneg (sub_nonneg.mpr hle1)]
  have herase :
      ∑ j ∈ Finset.univ.erase i, |(Pi.single i (1 : ℝ) : Fin 9 → ℝ) j - benfordFirstDigit j| =
        ∑ j ∈ Finset.univ.erase i, benfordFirstDigit j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), zero_sub, abs_neg,
      abs_of_pos (benfordFirstDigit_pos j)]
  have hsum_erase :
      benfordFirstDigit i + ∑ j ∈ Finset.univ.erase i, benfordFirstDigit j = 1 := by
    rw [Finset.add_sum_erase Finset.univ benfordFirstDigit (Finset.mem_univ i),
      sum_benfordFirstDigit]
  rw [herase]
  linarith

private lemma logb_pow_nat (b x : ℝ) (n : ℕ) :
    Real.logb b (x ^ n) = (n : ℝ) * Real.logb b x := by
  rw [Real.logb, Real.logb, Real.log_pow, mul_div_assoc]

private lemma lt_logb_ten_of_pow_lt {x : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (10 : ℝ) ^ p < x ^ q) : (p : ℝ) / (q : ℝ) < Real.logb 10 x := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_lt_iff₀ hq']
  have h1 : Real.logb 10 ((10 : ℝ) ^ p) < Real.logb 10 (x ^ q) :=
    Real.logb_lt_logb (by norm_num) (by positivity) h
  rw [logb_pow_nat, logb_pow_nat, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  rwa [mul_comm] at h1

private lemma logb_ten_lt_of_pow_lt {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q)
    (h : x ^ q < (10 : ℝ) ^ p) : Real.logb 10 x < (p : ℝ) / (q : ℝ) := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [lt_div_iff₀ hq']
  have h1 : Real.logb 10 (x ^ q) < Real.logb 10 ((10 : ℝ) ^ p) :=
    Real.logb_lt_logb (by norm_num) (pow_pos hx q) h
  rw [logb_pow_nat, logb_pow_nat, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  rwa [mul_comm] at h1

private lemma benfordFirstDigit_zero_gt_351_1166 :
    (351 : ℝ) / 1166 < benfordFirstDigit 0 := by
  have h0 : (0 : Fin 9).1 = 0 := rfl
  have hval : benfordFirstDigit 0 = Real.logb 10 2 := by
    rw [benfordFirstDigit_eq_logb, h0]
    norm_num
  rw [hval]
  have h1 : (81129 : ℝ) * (10 : ℝ) ^ 27 < (2 : ℝ) ^ 106 := by norm_num
  have h2 : (10 : ℝ) ^ 54 < (81129 : ℝ) ^ 11 := by norm_num
  have hpow : (10 : ℝ) ^ 351 < (2 : ℝ) ^ 1166 := by
    calc
      (10 : ℝ) ^ 351 = (10 : ℝ) ^ 54 * ((10 : ℝ) ^ 27) ^ 11 := by rw [← pow_mul, ← pow_add]
      _ < (81129 : ℝ) ^ 11 * ((10 : ℝ) ^ 27) ^ 11 :=
        mul_lt_mul_of_pos_right h2 (by positivity)
      _ = ((81129 : ℝ) * (10 : ℝ) ^ 27) ^ 11 := by rw [mul_pow]
      _ < ((2 : ℝ) ^ 106) ^ 11 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      _ = (2 : ℝ) ^ 1166 := by rw [← pow_mul]
  simpa using lt_logb_ten_of_pow_lt (by norm_num : 0 < 1166) hpow

private lemma benfordFirstDigit_zero_lt_146_485 :
    benfordFirstDigit 0 < (146 : ℝ) / 485 := by
  have h0 : (0 : Fin 9).1 = 0 := rfl
  have hval : benfordFirstDigit 0 = Real.logb 10 2 := by
    rw [benfordFirstDigit_eq_logb, h0]
    norm_num
  rw [hval]
  have h1 : (2 : ℝ) ^ 97 < (15848 : ℝ) * (10 : ℝ) ^ 25 := by norm_num
  have h2 : (15848 : ℝ) ^ 5 < (10 : ℝ) ^ 21 := by norm_num
  have hpow : (2 : ℝ) ^ 485 < (10 : ℝ) ^ 146 := by
    calc
      (2 : ℝ) ^ 485 = ((2 : ℝ) ^ 97) ^ 5 := by rw [← pow_mul]
      _ < ((15848 : ℝ) * (10 : ℝ) ^ 25) ^ 5 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      _ = (15848 : ℝ) ^ 5 * ((10 : ℝ) ^ 25) ^ 5 := by rw [mul_pow]
      _ < (10 : ℝ) ^ 21 * ((10 : ℝ) ^ 25) ^ 5 :=
        mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (10 : ℝ) ^ 146 := by rw [← pow_mul, ← pow_add]
  simpa using logb_ten_lt_of_pow_lt (by norm_num : (0 : ℝ) < 2) (by norm_num : 0 < 485) hpow

/-- Lower bound $B_1 = \log_{10}(2) > 0.301$. -/
theorem benfordFirstDigit_zero_gt : (301 : ℝ) / 1000 < benfordFirstDigit 0 := by
  linarith [benfordFirstDigit_zero_gt_351_1166]

/-- Lower bound on the Footnote 1 point-mass collapse MAD:
$\mathrm{MAD}(\mathbf{e}_1) > 0.155326$. -/
theorem benfordMAD_pi_single_zero_gt :
    (155326 : ℝ) / 1000000 < benfordMAD (Pi.single 0 (1 : ℝ)) := by
  rw [benfordMAD_pi_single]
  linarith [benfordFirstDigit_zero_lt_146_485]

/-- Upper bound on the Footnote 1 point-mass collapse MAD:
$\mathrm{MAD}(\mathbf{e}_1) < 0.155327$. -/
theorem benfordMAD_pi_single_zero_lt :
    benfordMAD (Pi.single 0 (1 : ℝ)) < (155327 : ℝ) / 1000000 := by
  rw [benfordMAD_pi_single]
  linarith [benfordFirstDigit_zero_gt_351_1166]

/-- Lower bound $B_9 = \log_{10}(10 / 9) > 0.045$. -/
theorem benfordFirstDigit_eight_gt : (45 : ℝ) / 1000 < benfordFirstDigit 8 := by
  have h8 : (8 : Fin 9).1 = 8 := rfl
  have hval : benfordFirstDigit 8 = Real.logb 10 (10 / 9) := by
    rw [benfordFirstDigit_eq_logb, h8]
    norm_num
  rw [hval]
  have hpow : (10 : ℝ) ^ 1 < ((10 : ℝ) / 9) ^ 22 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    norm_num
  have hlt := lt_logb_ten_of_pow_lt (by norm_num : 0 < 22) hpow
  norm_num at hlt
  linarith

/-- Upper bound $B_9 = \log_{10}(10 / 9) < 0.046$. -/
theorem benfordFirstDigit_eight_lt : benfordFirstDigit 8 < (46 : ℝ) / 1000 := by
  have h8 : (8 : Fin 9).1 = 8 := rfl
  have hval : benfordFirstDigit 8 = Real.logb 10 (10 / 9) := by
    rw [benfordFirstDigit_eq_logb, h8]
    norm_num
  rw [hval]
  have h1 : (1094 : ℝ) * (10 : ℝ) ^ 17 < (9 : ℝ) ^ 21 := by norm_num
  have h2 : (10 : ℝ) ^ 19 < (1094 : ℝ) ^ 5 * (9 : ℝ) ^ 4 := by norm_num
  have h9 : (10 : ℝ) ^ 104 < (9 : ℝ) ^ 109 := by
    calc
      (10 : ℝ) ^ 104 = (10 : ℝ) ^ 19 * ((10 : ℝ) ^ 17) ^ 5 := by rw [← pow_mul, ← pow_add]
      _ < ((1094 : ℝ) ^ 5 * (9 : ℝ) ^ 4) * ((10 : ℝ) ^ 17) ^ 5 :=
        mul_lt_mul_of_pos_right h2 (by positivity)
      _ = ((1094 : ℝ) * (10 : ℝ) ^ 17) ^ 5 * (9 : ℝ) ^ 4 := by rw [mul_pow]; ring
      _ < ((9 : ℝ) ^ 21) ^ 5 * (9 : ℝ) ^ 4 :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h1 (by positivity) (by norm_num)) (by positivity)
      _ = (9 : ℝ) ^ 109 := by rw [← pow_mul, ← pow_add]
  have hpow : ((10 : ℝ) / 9) ^ 109 < (10 : ℝ) ^ 5 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    calc
      (10 : ℝ) ^ 109 = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 104 := by rw [← pow_add]
      _ < (10 : ℝ) ^ 5 * (9 : ℝ) ^ 109 := mul_lt_mul_of_pos_left h9 (by positivity)
  have hlt := logb_ten_lt_of_pow_lt (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num : 0 < 109) hpow
  norm_num at hlt
  linarith

end BenfordDistribution

end Papers.arxiv_2607_13564
