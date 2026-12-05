module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore, "Pareto-type
   finite-block optimality for source codes: a constrained Markov example", arXiv:2605.03552
   (v1), https://arxiv.org/abs/2605.03552. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03552.SavingFormula
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key Saving Bound, Uniform Pareto Dominance, and Asymptotic $n^{-1/2}$ Improvement

Formalization of the one-bit saving probability lower bounds (`\ref{lem:key}`), uniform benchmark
comparison (`\ref{cor:uniform}`), finite-block Pareto dominance over benchmark codes (Section 1),
and quantitative $n^{-1/2}$ expected-length improvement (`\ref{cor:asymp}`) for the canonical
shortlex source code on the constrained four-symbol Markov source under standard Lean axioms.

## Main declarations

- `savingProb_one`, `oddSavingMinorant`, `oddSavingMinorant_def`, `evenSavingMinorant`,
  `evenSavingMinorant_def`, `savingProb_odd_ge`, `savingProb_even_ge`, `savingProb_ge_half`,
  `savingProb_gt_half` — base case $\mathbb{P}(I_1 = 1) = 1/2$, odd- and even-block saving
  minorants $q_t D_t / (2 C_t)$ and $q_t D_t / C_t$, uniform bound $\mathbb{P}(I_n = 1) \ge 1/2$
  for $n \ge 1$, and strict bound $\mathbb{P}(I_n = 1) > 1/2$ for $n \ge 2$.
- `expectedCodeLengthBlock`, `expectedCodeLengthBlock_def`, `expectedCodeLengthBlock_eq_sum`,
  `expectedCodeLengthBlock_eq_expectedCodeLength`, `expectedCodeLengthBlock_shortlexCode`,
  `uniform_benchmark_le`, `uniform_benchmark_one`, `uniform_benchmark_lt`,
  `uniform_benchmark_eq_iff` — expected block codeword length $\mathbb{E}[|C(X_1^n)|]$,
  bridge to `InformationTheory.expectedCodeLength` on `(admissibleBlockPMF n hn).restrictSupport`,
  and uniform comparison $\mathbb{E}[|C(X_1^n)|] \le \frac{3}{2} n$ with equality iff $n = 1$.
- `ParetoDominates`, `paretoDominates_def`, `paretoDominates_iff`,
  `shortlexCode_paretoDominates_of_expectedLength_eq`,
  `exists_injectiveSourceCode_paretoDominated` — finite-block Pareto dominance relation on
  source codes, dominance of `shortlexCode` over any benchmark code with expected block length
  $\frac{3}{2} n$, and an explicit injective Pareto-dominated code witness.
- `oddSavingMinorant_isLittleO_t`, `oddSavingMinorant_isLittleO_two_mul_add_one`,
  `asymptotic_gain_odd`, `evenSavingMinorant_isLittleO_t`,
  `evenSavingMinorant_isLittleO_two_mul`, `asymptotic_gain_even`,
  `asymptotic_sqrt_improvement` — first-order $n^{-1/2}$ asymptotic expansion of the odd and even
  saving minorants and the uniform asymptotic bound
  $\mathbb{E}[|C(X_1^n)|] \le \frac{3}{2} n - c / \sqrt{n}$ for every
  $0 < c < \sqrt{2} / (18 \sqrt{\pi})$ and sufficiently large $n$.

## Source correspondence

In `arXiv:2605.03552v1` (Stefano Della Fiore, Section 1 and Section 4):
- Section 1 (Pareto-type finite-block comparison): `expectedCodeLengthBlock`,
  `expectedCodeLengthBlock_eq_expectedCodeLength`, `ParetoDominates`, `paretoDominates_def`,
  `paretoDominates_iff`, `shortlexCode_paretoDominates_of_expectedLength_eq`,
  `exists_injectiveSourceCode_paretoDominated`.
- Section 4, Key Lemma (`\ref{lem:key}`): `savingProb_one`, `oddSavingMinorant`,
  `evenSavingMinorant`, `savingProb_odd_ge`, `savingProb_even_ge`, `savingProb_ge_half`,
  `savingProb_gt_half`.
- Section 4, Uniform benchmark improvement (`\ref{cor:uniform}`): `uniform_benchmark_le`,
  `uniform_benchmark_one`, `uniform_benchmark_lt`, `uniform_benchmark_eq_iff`.
- Section 4, Asymptotic $n^{-1/2}$ improvement (`\ref{cor:asymp}`):
  `oddSavingMinorant_isLittleO_t`, `oddSavingMinorant_isLittleO_two_mul_add_one`,
  `asymptotic_gain_odd`, `evenSavingMinorant_isLittleO_t`,
  `evenSavingMinorant_isLittleO_two_mul`, `asymptotic_gain_even`,
  `asymptotic_sqrt_improvement`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Asymptotics Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_03552

/-! ### Key Saving Probability Lower Bounds -/

/-- Base case $n = 1$ of the one-bit saving probability: $\mathbb{P}(I_1 = 1) = 1 / 2$. -/
theorem savingProb_one :
    (sourcePathMeasure {ω | savingIndicator 1 ω = 1}).toReal = 1 / 2 := by
  classical
  have hadm_eq : admissibleWordsOfLength 1 = costClassWords 2 := by
    ext u
    rw [mem_admissibleWordsOfLength, mem_costClassWords, infoCostNat_def]
    have hpos := isAdmissible_length_pos u.2
    have hcd := cdCount_le_length_sub_one u.1
    omega
  have hsum_cost : ∑ u ∈ costClassWords 2, ((shortlexCode u).bits.length : ℝ) = 6 := by
    let P : AdmissibleWord → Prop := fun u => (shortlexCode u).bits.length = 1
    have hsplit : (∑ u ∈ (costClassWords 2).filter P, ((shortlexCode u).bits.length : ℝ)) +
        ∑ u ∈ (costClassWords 2).filter (fun u => ¬ P u), ((shortlexCode u).bits.length : ℝ) =
        ∑ u ∈ costClassWords 2, ((shortlexCode u).bits.length : ℝ) :=
      Finset.sum_filter_add_sum_filter_not (costClassWords 2) P _
    have h1 : ∑ u ∈ (costClassWords 2).filter P, ((shortlexCode u).bits.length : ℝ) =
        ((costClassCard 2 / 2 : ℕ) : ℝ) := by
      have hcongr : ∀ u ∈ (costClassWords 2).filter P,
          ((shortlexCode u).bits.length : ℝ) = 1 := by
        intro u hu
        rw [Finset.mem_filter] at hu
        exact_mod_cast hu.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        (length_dichotomy_counts (k := 2) (by omega)).1]
    have hflt2 : (costClassWords 2).filter (fun u => ¬ P u) =
        (costClassWords 2).filter (fun u => (shortlexCode u).bits.length = 2) := by
      refine Finset.filter_congr fun u hu => ?_
      rw [mem_costClassWords] at hu
      have hdich := length_dichotomy u
      rw [hu] at hdich
      change ¬ (shortlexCode u).bits.length = 1 ↔ (shortlexCode u).bits.length = 2
      omega
    have h2 : ∑ u ∈ (costClassWords 2).filter (fun u => ¬ P u),
        ((shortlexCode u).bits.length : ℝ) = ((costClassCard 2 / 2 : ℕ) : ℝ) * 2 := by
      rw [hflt2]
      have hcongr : ∀ u ∈ (costClassWords 2).filter (fun u => (shortlexCode u).bits.length = 2),
          ((shortlexCode u).bits.length : ℝ) = 2 := by
        intro u hu
        rw [Finset.mem_filter] at hu
        exact_mod_cast hu.2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        (length_dichotomy_counts (k := 2) (by omega)).2]
    rw [← hsplit, h1, h2, costClassCard_two]
    norm_num
  have hexp1 : ∫ ω, (shortlexLength (sourceBlock 1 ω) : ℝ) ∂sourcePathMeasure = 3 / 2 := by
    rw [integral_block_eq_sum (by omega : 1 ≤ 1) (fun u => (shortlexLength u : ℝ)), hadm_eq]
    have hterm : ∀ u ∈ costClassWords 2,
        (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * (shortlexLength u.1 : ℝ) =
          (1 / 4 : ℝ) * ((shortlexCode u).bits.length : ℝ) := by
      intro u hu
      rw [mem_costClassWords] at hu
      rw [hu, shortlexLength_of_isAdmissible u.2]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_cost]
    norm_num
  have hdecomp := expected_shortlexLength_eq_sub_savingProb (by omega : 1 ≤ 1)
  rw [hexp1, Nat.cast_one] at hdecomp
  linarith

/-- Odd-block saving minorant $q_t \frac{D_t}{2 C_t}$ appearing in the key lower bound for
$n = 2t + 1$. -/
noncomputable def oddSavingMinorant (t : ℕ) : ℝ :=
  centralBinomProb t * ((centralD t : ℝ) / (2 * (centralC t : ℝ)))

/-- Definitional unfolding of `oddSavingMinorant`. -/
lemma oddSavingMinorant_def (t : ℕ) :
    oddSavingMinorant t =
      centralBinomProb t * ((centralD t : ℝ) / (2 * (centralC t : ℝ))) := rfl

/-- Base value `oddSavingMinorant 0 = 0`. -/
@[simp, grind =]
theorem oddSavingMinorant_zero : oddSavingMinorant 0 = 0 := by
  simp [oddSavingMinorant_def]

/-- Even-block saving minorant $q_t \frac{D_t}{C_t}$ appearing in the key lower bound for
$n = 2t$. -/
noncomputable def evenSavingMinorant (t : ℕ) : ℝ :=
  centralBinomProb t * ((centralD t : ℝ) / (centralC t : ℝ))

/-- Definitional unfolding of `evenSavingMinorant`. -/
lemma evenSavingMinorant_def (t : ℕ) :
    evenSavingMinorant t =
      centralBinomProb t * ((centralD t : ℝ) / (centralC t : ℝ)) := rfl

/-- Base value `evenSavingMinorant 0 = 0`. -/
@[simp, grind =]
theorem evenSavingMinorant_zero : evenSavingMinorant 0 = 0 := by
  simp [evenSavingMinorant_def]

private lemma evenSavingMinorant_eq_two_mul_odd (t : ℕ) :
    evenSavingMinorant t = 2 * oddSavingMinorant t := by
  rw [evenSavingMinorant_def, oddSavingMinorant_def]
  ring

private lemma centralBinomProb_pos (t : ℕ) : 0 < centralBinomProb t := by
  rw [centralBinomProb_def]
  have hcb : 0 < Nat.centralBinom t := Nat.centralBinom_pos t
  positivity

private lemma oddSavingMinorant_pos {t : ℕ} (ht : 1 ≤ t) : 0 < oddSavingMinorant t := by
  rw [oddSavingMinorant_def]
  have hq : 0 < centralBinomProb t := centralBinomProb_pos t
  have hD : (0 : ℝ) < centralD t := (centralD_real_bounds t ht).1
  have hC : (0 : ℝ) < centralC t := Nat.cast_pos.mpr (centralC_pos t)
  positivity

private lemma evenSavingMinorant_pos {t : ℕ} (ht : 1 ≤ t) : 0 < evenSavingMinorant t := by
  rw [evenSavingMinorant_eq_two_mul_odd]
  linarith [oddSavingMinorant_pos ht]

private lemma binomHalfProb_nonneg (m x : ℕ) : 0 ≤ binomHalfProb m x := by
  rw [binomHalfProb_def]
  positivity

private lemma binomHalfProb_symm {m x : ℕ} (hx : x ≤ m) :
    binomHalfProb m (m - x) = binomHalfProb m x := by
  rw [binomHalfProb_def, binomHalfProb_def, Nat.choose_symm hx]

private lemma binomHalfProb_two_mul_self (t : ℕ) :
    binomHalfProb (2 * t) t = centralBinomProb t := by
  rw [binomHalfProb_def, centralBinomProb_def, ← Nat.centralBinom_eq_two_mul_choose]
  congr 1
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
  congr 1
  omega

private lemma binomHalfProb_two_mul_sub_one {t : ℕ} (ht : 1 ≤ t) :
    binomHalfProb (2 * t - 1) t = centralBinomProb t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [← binomHalfProb_two_mul_self (k + 1), binomHalfProb_def, binomHalfProb_def]
  have hchoose : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ (2 * k + 1) k,
      ← Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega), show 2 * k + 1 - k = k + 1 by omega]
    ring
  have hpow : (2 : ℝ) ^ (-((2 * (k + 1) - 1 : ℕ) : ℤ)) =
      2 * (2 : ℝ) ^ (-((2 * (k + 1) : ℕ) : ℤ)) := by
    have hne : (2 : ℝ) ≠ 0 := by norm_num
    conv_lhs =>
      rw [show (-((2 * (k + 1) - 1 : ℕ) : ℤ)) = 1 + (-((2 * (k + 1) : ℕ) : ℤ)) by omega]
    rw [zpow_add₀ hne, zpow_one]
  rw [hchoose, hpow]
  push_cast
  rw [show 2 * k.succ - 1 = 2 * k + 1 by omega]
  ring

private lemma sum_binomHalfProb_range (m : ℕ) :
    ∑ x ∈ Finset.range (m + 1), binomHalfProb m x = 1 := by
  simp_rw [binomHalfProb_def]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ hne, add_neg_cancel, zpow_zero]

private lemma sum_binomHalfProb_Ico_odd (t : ℕ) :
    ∑ y ∈ Finset.Ico (t + 1) (2 * t + 1), binomHalfProb (2 * t) y =
      1 / 2 - centralBinomProb t / 2 := by
  have hsym : ∑ x ∈ Finset.range t, binomHalfProb (2 * t) x =
      ∑ y ∈ Finset.Ico (t + 1) (2 * t + 1), binomHalfProb (2 * t) y := by
    refine Finset.sum_bij (fun x _ => 2 * t - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_range] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_Ico] at hy
      exact ⟨2 * t - y, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [Finset.mem_range] at hx
      exact (binomHalfProb_symm (by omega : x ≤ 2 * t)).symm
  have htot := sum_binomHalfProb_range (2 * t)
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : t ≤ 2 * t + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : t < 2 * t + 1),
    binomHalfProb_two_mul_self, hsym] at htot
  linarith

private lemma sum_binomHalfProb_Ico_even {t : ℕ} (ht : 1 ≤ t) :
    ∑ y ∈ Finset.Ico (t + 1) (2 * t), binomHalfProb (2 * t - 1) y =
      1 / 2 - centralBinomProb t := by
  have hsym : ∑ x ∈ Finset.range (t - 1), binomHalfProb (2 * t - 1) x =
      ∑ y ∈ Finset.Ico (t + 1) (2 * t), binomHalfProb (2 * t - 1) y := by
    refine Finset.sum_bij (fun x _ => 2 * t - 1 - x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_range] at hx₁ hx₂
      omega
    · intro y hy
      rw [Finset.mem_Ico] at hy
      exact ⟨2 * t - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [Finset.mem_range] at hx
      exact (binomHalfProb_symm (by omega : x ≤ 2 * t - 1)).symm
  have htot := sum_binomHalfProb_range (2 * t - 1)
  rw [show 2 * t - 1 + 1 = 2 * t by omega,
    ← Finset.sum_range_add_sum_Ico _ (by omega : t - 1 ≤ 2 * t),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : t - 1 < 2 * t),
    show t - 1 + 1 = t by omega,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : t < 2 * t)] at htot
  have hmid1 : binomHalfProb (2 * t - 1) (t - 1) = centralBinomProb t := by
    rw [show t - 1 = 2 * t - 1 - t by omega, binomHalfProb_symm (by omega : t ≤ 2 * t - 1),
      binomHalfProb_two_mul_sub_one ht]
  have hmid2 : binomHalfProb (2 * t - 1) t = centralBinomProb t :=
    binomHalfProb_two_mul_sub_one ht
  rw [hsym, hmid1, hmid2] at htot
  linarith

private lemma condSavingProb_odd_mid {t : ℕ} (ht : 1 ≤ t) :
    condSavingProb (2 * t + 1) t =
      1 / 2 + (centralD t : ℝ) / (2 * (centralC t : ℝ)) := by
  rw [condSavingProb_eq (by omega : 2 ≤ 2 * t + 1) (by omega : t ≤ 2 * t + 1 - 1)]
  have hk : 2 * t + 1 + 1 + t = 3 * t + 2 := by omega
  have hslice : sliceCard (3 * t + 2) (2 * t + 1) = 4 * centralC t := by
    rw [sliceCard_eq_four_mul_uCoeff (by omega) (by omega), show 3 * t + 2 - 2 = 3 * t by omega,
      show ((3 * t + 2 : ℕ) : ℤ) - ((2 * t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by omega, centralC_def]
  have hrem : remainingShortSlots (2 * t + 1) (3 * t + 2) =
      2 * ((centralC t : ℤ) + centralD t) := by
    rw [show (3 * t + 2 : ℕ) = 2 * t + 1 + 1 + t by omega,
      remainingShortSlots_eq_split (by omega : 2 ≤ 2 * t + 1) (by omega : t ≤ 2 * t + 1 - 1),
      show 2 * t + 1 + t - 1 = 3 * t by omega, show 2 * t + 1 + t = 3 * t + 1 by omega,
      ← centralC_def, add_sub_assoc, ← centralD_def]
  have hC_pos : (0 : ℝ) < centralC t := Nat.cast_pos.mpr (centralC_pos t)
  have hdiv : (remainingShortSlots (2 * t + 1) (3 * t + 2) : ℝ) /
      (sliceCard (3 * t + 2) (2 * t + 1) : ℝ) =
      1 / 2 + (centralD t : ℝ) / (2 * (centralC t : ℝ)) := by
    rw [hrem, hslice]
    push_cast
    field_simp
    ring
  have hbd := centralD_real_bounds t ht
  have h0 : 0 ≤ 1 / 2 + (centralD t : ℝ) / (2 * (centralC t : ℝ)) := by
    have hD_pos : (0 : ℝ) < centralD t := hbd.1
    positivity
  have h1 : 1 / 2 + (centralD t : ℝ) / (2 * (centralC t : ℝ)) ≤ 1 := by
    have hle : (centralD t : ℝ) / (2 * (centralC t : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hbd.2]
    linarith
  rw [hk, hdiv, max_eq_right h0, min_eq_right h1]

private lemma two_mul_uCoeff_three_mul_sub_one {t : ℕ} (ht : 1 ≤ t) :
    2 * uCoeff (3 * t - 1) t = centralC t := by
  rw [uCoeff_nat, centralC_eq]
  split_ifs with h
  · rw [show 3 * t - 1 - t = 2 * t - 1 by omega]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.centralBinom_eq_two_mul_choose,
      show 2 * (k + 1) = 2 * k + 2 by omega, Nat.choose_succ_succ (2 * k + 1) k,
      ← Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega), show 2 * k + 1 - k = k + 1 by omega,
      pow_succ]
    ring
  · omega

private lemma four_mul_uCoeff_three_mul_sub_two {t : ℕ} (ht : 1 ≤ t) :
    4 * uCoeff (3 * t - 2) (t - 1) = centralC t := by
  rw [← Nat.cast_one, ← Nat.cast_sub ht, uCoeff_nat, centralC_eq]
  split_ifs with h
  · rw [show 3 * t - 2 - (t - 1) = 2 * t - 1 by omega]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 2 by omega,
      Nat.choose_succ_succ (2 * k + 1) k, ← Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega),
      show 2 * k + 1 - k = k + 1 by omega, pow_succ]
    ring
  · omega

private lemma condSavingProb_even_hi {t : ℕ} (ht : 1 ≤ t) :
    condSavingProb (2 * t) t = 1 - (centralD t : ℝ) / (centralC t : ℝ) := by
  rw [condSavingProb_eq (by omega : 2 ≤ 2 * t) (by omega : t ≤ 2 * t - 1)]
  have hk : 2 * t + 1 + t = 3 * t + 1 := by omega
  have hC_u := two_mul_uCoeff_three_mul_sub_one ht
  have hslice : sliceCard (3 * t + 1) (2 * t) = 2 * centralC t := by
    rw [sliceCard_eq_four_mul_uCoeff (by omega) (by omega),
      show 3 * t + 1 - 2 = 3 * t - 1 by omega,
      show ((3 * t + 1 : ℕ) : ℤ) - ((2 * t : ℕ) : ℤ) - 1 = (t : ℤ) by omega]
    omega
  have hrem : remainingShortSlots (2 * t) (3 * t + 1) =
      (centralC t : ℤ) + 2 * centralB t := by
    rw [show (3 * t + 1 : ℕ) = 2 * t + 1 + t by omega,
      remainingShortSlots_eq_split (by omega : 2 ≤ 2 * t) (by omega : t ≤ 2 * t - 1),
      show 2 * t + t - 1 = 3 * t - 1 by omega, show 2 * t + t = 3 * t by omega,
      add_sub_assoc, ← centralB_def]
    have hC_uZ : (2 * uCoeff (3 * t - 1) t : ℤ) = (centralC t : ℤ) := by exact_mod_cast hC_u
    linarith
  have hC_pos : (0 : ℝ) < centralC t := Nat.cast_pos.mpr (centralC_pos t)
  have hdiv : (remainingShortSlots (2 * t) (3 * t + 1) : ℝ) /
      (sliceCard (3 * t + 1) (2 * t) : ℝ) = 1 - (centralD t : ℝ) / (centralC t : ℝ) := by
    rw [hrem, hslice, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat, centralB_eq t ht]
    field_simp
    ring
  have hbd := centralD_real_bounds t ht
  have h0 : 0 ≤ 1 - (centralD t : ℝ) / (centralC t : ℝ) := by
    have hle : (centralD t : ℝ) / (centralC t : ℝ) ≤ 1 := by
      rw [div_le_one hC_pos]
      linarith [hbd.2]
    linarith
  have h1 : 1 - (centralD t : ℝ) / (centralC t : ℝ) ≤ 1 := by
    have hnonneg : 0 ≤ (centralD t : ℝ) / (centralC t : ℝ) := div_nonneg hbd.1.le hC_pos.le
    linarith
  rw [hk, hdiv, max_eq_right h0, min_eq_right h1]

private lemma condSavingProb_even_lo {t : ℕ} (ht : 1 ≤ t) :
    condSavingProb (2 * t) (t - 1) = 2 * (centralD t : ℝ) / (centralC t : ℝ) := by
  rw [condSavingProb_eq (by omega : 2 ≤ 2 * t) (by omega : t - 1 ≤ 2 * t - 1)]
  have hk : 2 * t + 1 + (t - 1) = 3 * t := by omega
  have hC_u := four_mul_uCoeff_three_mul_sub_two ht
  rw [← Nat.cast_one, ← Nat.cast_sub ht] at hC_u
  have hslice : sliceCard (3 * t) (2 * t) = centralC t := by
    rw [sliceCard_eq_four_mul_uCoeff (by omega) (by omega),
      show ((3 * t : ℕ) : ℤ) - ((2 * t : ℕ) : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega, hC_u]
  have hrem : remainingShortSlots (2 * t) (3 * t) = 2 * centralD t := by
    have hsplit := remainingShortSlots_eq_split (n := 2 * t) (x := t - 1)
      (by omega) (by omega)
    rw [hk, show 2 * t + (t - 1) - 1 = 3 * t - 2 by omega,
      show 2 * t + (t - 1) = 3 * t - 1 by omega, show t - 1 + 1 = t by omega,
      add_sub_assoc, ← centralA_def] at hsplit
    have hC_uZ : (4 * uCoeff (3 * t - 2) ((t - 1 : ℕ) : ℤ) : ℤ) = (centralC t : ℤ) := by
      exact_mod_cast hC_u
    have hDAB := centralD_eq_two_mul_centralA_add_centralB t ht
    have hBD := two_mul_centralB_add_centralD t ht
    linarith
  have hC_pos : (0 : ℝ) < centralC t := Nat.cast_pos.mpr (centralC_pos t)
  have hdiv : (remainingShortSlots (2 * t) (3 * t) : ℝ) /
      (sliceCard (3 * t) (2 * t) : ℝ) = 2 * (centralD t : ℝ) / (centralC t : ℝ) := by
    rw [hrem, hslice]
    push_cast
    ring
  have hbd := centralD_real_bounds t ht
  have h0 : 0 ≤ 2 * (centralD t : ℝ) / (centralC t : ℝ) := by
    have hD_pos : (0 : ℝ) < centralD t := hbd.1
    positivity
  have h1 : 2 * (centralD t : ℝ) / (centralC t : ℝ) ≤ 1 := by
    rw [div_le_one hC_pos]
    linarith [hbd.2]
  rw [hk, hdiv, max_eq_right h0, min_eq_right h1]

/-- Key saving lower bound for odd block lengths $n = 2t + 1$ ($t \ge 1$):
$\mathbb{P}(I_{2t+1} = 1) \ge \frac{1}{2} + q_t \frac{D_t}{2 C_t}$. -/
theorem savingProb_odd_ge {t : ℕ} (ht : 1 ≤ t) :
    1 / 2 + oddSavingMinorant t ≤
      (sourcePathMeasure {ω | savingIndicator (2 * t + 1) ω = 1}).toReal := by
  rw [savingProb_eq_sum (by omega : 2 ≤ 2 * t + 1)]
  let f : ℕ → ℝ := fun x => binomHalfProb (2 * t) x * condSavingProb (2 * t + 1) x
  change 1 / 2 + oddSavingMinorant t ≤ ∑ x ∈ Finset.range (2 * t + 1), f x
  rw [← Finset.sum_range_add_sum_Ico f (by omega : t ≤ 2 * t + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : t < 2 * t + 1)]
  have hleft : 0 ≤ ∑ x ∈ Finset.range t, f x :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (binomHalfProb_nonneg (2 * t) x) (condSavingProb_nonneg (2 * t + 1) x)
  have hmid : f t =
      centralBinomProb t * (1 / 2 + (centralD t : ℝ) / (2 * (centralC t : ℝ))) := by
    simp only [f, binomHalfProb_two_mul_self, condSavingProb_odd_mid ht]
  have hright : ∑ y ∈ Finset.Ico (t + 1) (2 * t + 1), f y =
      1 / 2 - centralBinomProb t / 2 := by
    have hcongr : ∀ y ∈ Finset.Ico (t + 1) (2 * t + 1), f y = binomHalfProb (2 * t) y := by
      intro y hy
      rw [Finset.mem_Ico] at hy
      have hle : (2 * t + 1 : ℕ) + 1 ≤ 2 * y := by omega
      have hleR : (((2 * t + 1 : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast hle
      have htail : (((2 * t + 1 : ℕ) + 1 : ℝ) / 2) ≤ (y : ℝ) := by
        push_cast at hleR ⊢
        linarith
      have hsat : condSavingProb (2 * t + 1) y = 1 :=
        tail_saturation (n := 2 * t + 1) (x := y) (by omega) (by omega) htail
      simp only [f, hsat, mul_one]
    rw [Finset.sum_congr rfl hcongr, sum_binomHalfProb_Ico_odd t]
  rw [hmid, hright, oddSavingMinorant_def]
  linarith

/-- Key saving lower bound for even block lengths $n = 2t$ ($t \ge 1$):
$\mathbb{P}(I_{2t} = 1) \ge \frac{1}{2} + q_t \frac{D_t}{C_t}$. -/
theorem savingProb_even_ge {t : ℕ} (ht : 1 ≤ t) :
    1 / 2 + evenSavingMinorant t ≤
      (sourcePathMeasure {ω | savingIndicator (2 * t) ω = 1}).toReal := by
  rw [savingProb_eq_sum (by omega : 2 ≤ 2 * t)]
  let f : ℕ → ℝ := fun x => binomHalfProb (2 * t - 1) x * condSavingProb (2 * t) x
  change 1 / 2 + evenSavingMinorant t ≤ ∑ x ∈ Finset.range (2 * t), f x
  rw [← Finset.sum_range_add_sum_Ico f (by omega : t - 1 ≤ 2 * t),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : t - 1 < 2 * t),
    show t - 1 + 1 = t by omega,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : t < 2 * t)]
  have hleft : 0 ≤ ∑ x ∈ Finset.range (t - 1), f x :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (binomHalfProb_nonneg (2 * t - 1) x) (condSavingProb_nonneg (2 * t) x)
  have hmid1 : f (t - 1) =
      centralBinomProb t * (2 * (centralD t : ℝ) / (centralC t : ℝ)) := by
    have hbin : binomHalfProb (2 * t - 1) (t - 1) = centralBinomProb t := by
      rw [show t - 1 = 2 * t - 1 - t by omega, binomHalfProb_symm (by omega : t ≤ 2 * t - 1),
        binomHalfProb_two_mul_sub_one ht]
    simp only [f, hbin, condSavingProb_even_lo ht]
  have hmid2 : f t =
      centralBinomProb t * (1 - (centralD t : ℝ) / (centralC t : ℝ)) := by
    simp only [f, binomHalfProb_two_mul_sub_one ht, condSavingProb_even_hi ht]
  have hright : ∑ y ∈ Finset.Ico (t + 1) (2 * t), f y =
      1 / 2 - centralBinomProb t := by
    have hcongr : ∀ y ∈ Finset.Ico (t + 1) (2 * t), f y = binomHalfProb (2 * t - 1) y := by
      intro y hy
      rw [Finset.mem_Ico] at hy
      have hle : (2 * t : ℕ) + 1 ≤ 2 * y := by omega
      have hleR : (((2 * t : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast hle
      have htail : (((2 * t : ℕ) + 1 : ℝ) / 2) ≤ (y : ℝ) := by
        push_cast at hleR ⊢
        linarith
      have hsat : condSavingProb (2 * t) y = 1 :=
        tail_saturation (n := 2 * t) (x := y) (by omega) (by omega) htail
      simp only [f, hsat, mul_one]
    rw [Finset.sum_congr rfl hcongr, sum_binomHalfProb_Ico_even ht]
  rw [hmid1, hmid2, hright, evenSavingMinorant_def]
  have hmid_sum :
      centralBinomProb t * (2 * (centralD t : ℝ) / (centralC t : ℝ)) +
        (centralBinomProb t * (1 - (centralD t : ℝ) / (centralC t : ℝ)) +
          (1 / 2 - centralBinomProb t)) =
      1 / 2 + centralBinomProb t * ((centralD t : ℝ) / (centralC t : ℝ)) := by ring
  linarith

/-- Uniform one-bit saving probability lower bound: $\mathbb{P}(I_n = 1) \ge 1 / 2$ for every
$n \ge 1$. -/
theorem savingProb_ge_half {n : ℕ} (hn : 1 ≤ n) :
    1 / 2 ≤ (sourcePathMeasure {ω | savingIndicator n ω = 1}).toReal := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul]
    have ht : 1 ≤ t := by omega
    linarith [savingProb_even_ge ht, evenSavingMinorant_pos ht]
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa using savingProb_one.ge
    · linarith [savingProb_odd_ge ht, oddSavingMinorant_pos ht]

/-- Strict one-bit saving probability lower bound: $\mathbb{P}(I_n = 1) > 1 / 2$ for every
$n \ge 2$. -/
theorem savingProb_gt_half {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 < (sourcePathMeasure {ω | savingIndicator n ω = 1}).toReal := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul]
    have ht : 1 ≤ t := by omega
    linarith [savingProb_even_ge ht, evenSavingMinorant_pos ht]
  · have ht : 1 ≤ t := by omega
    linarith [savingProb_odd_ge ht, oddSavingMinorant_pos ht]

/-! ### Uniform Benchmark Improvement and Pareto Dominance -/

/-- Expected codeword length $\mathbb{E}[|C(X_1^n)|]$ of a source code $C$ on length-$n$
blocks of the constrained Markov source. -/
noncomputable def expectedCodeLengthBlock
    (C : AdmissibleWord → NonemptyBinaryWord) (n : ℕ) : ℝ :=
  ∫ ω, (codeWordLength C (sourceBlock n ω) : ℝ) ∂sourcePathMeasure

/-- Definitional unfolding of `expectedCodeLengthBlock`. -/
lemma expectedCodeLengthBlock_def
    (C : AdmissibleWord → NonemptyBinaryWord) (n : ℕ) :
    expectedCodeLengthBlock C n =
      ∫ ω, (codeWordLength C (sourceBlock n ω) : ℝ) ∂sourcePathMeasure := rfl

/-- Finite-sum formula for `expectedCodeLengthBlock C n` ($n \ge 1$) over admissible length-$n$
words. -/
theorem expectedCodeLengthBlock_eq_sum
    (C : AdmissibleWord → NonemptyBinaryWord) {n : ℕ} (hn : 1 ≤ n) :
    expectedCodeLengthBlock C n =
      ∑ u ∈ admissibleWordsOfLength n,
        (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * ((C u).bits.length : ℝ) := by
  rw [expectedCodeLengthBlock_def,
    integral_block_eq_sum hn (fun u => (codeWordLength C u : ℝ))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [codeWordLength_of_isAdmissible C u.2]

/-- Bridge between `expectedCodeLengthBlock C n` and `InformationTheory.expectedCodeLength` on the
support-restricted block PMF `(admissibleBlockPMF n hn).restrictSupport`. -/
theorem expectedCodeLengthBlock_eq_expectedCodeLength
    (C : AdmissibleWord → NonemptyBinaryWord) {n : ℕ} (hn : 1 ≤ n) :
    expectedCodeLengthBlock C n =
      InformationTheory.expectedCodeLength (admissibleBlockPMF n hn).restrictSupport
        (fun u => (C u.1).bits.length) := by
  rw [expectedCodeLengthBlock_eq_sum C hn, InformationTheory.expectedCodeLength_def]
  let e : ↥(admissibleBlockPMF n hn).support ≃ ↥(admissibleWordsOfLength n) :=
    { toFun := fun u => ⟨u.1, by
        have hu := (PMF.mem_support_iff (admissibleBlockPMF n hn) u.1).mp u.2
        rw [admissibleBlockPMF_apply] at hu
        refine (mem_admissibleWordsOfLength n u.1).mpr ?_
        by_contra hlen
        simp [hlen] at hu⟩
      invFun := fun u => ⟨u.1, by
        have hu := (mem_admissibleWordsOfLength n u.1).mp u.2
        rw [PMF.mem_support_iff, admissibleBlockPMF_apply]
        simp [hu]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_coe_sort (admissibleWordsOfLength n)]
  refine (Fintype.sum_equiv e _ _ fun u => ?_).symm
  have hlen : u.1.1.length = n := (mem_admissibleWordsOfLength n (e u)).mp (e u).2
  rw [PMF.restrictSupport_apply, admissibleBlockPMF_apply]
  split_ifs
  rw [ENNReal.toReal_pow, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    zpow_neg, zpow_natCast, inv_pow]
  rfl

/-- Evaluation of `expectedCodeLengthBlock` on the canonical `shortlexCode`. -/
@[simp, grind =]
theorem expectedCodeLengthBlock_shortlexCode (n : ℕ) :
    expectedCodeLengthBlock shortlexCode n =
      ∫ ω, (shortlexLength (sourceBlock n ω) : ℝ) ∂sourcePathMeasure := by
  rw [expectedCodeLengthBlock_def]
  simp_rw [shortlexLength_def]

/-- Uniform benchmark bound: $\mathbb{E}[|C(X_1^n)|] \le \frac{3}{2} n$ for every $n \ge 1$. -/
theorem uniform_benchmark_le {n : ℕ} (hn : 1 ≤ n) :
    expectedCodeLengthBlock shortlexCode n ≤ (3 / 2 : ℝ) * n := by
  rw [expectedCodeLengthBlock_shortlexCode, expected_shortlexLength_eq_sub_savingProb hn]
  linarith [savingProb_ge_half hn]

/-- Exact expected length at $n = 1$: $\mathbb{E}[|C(X_1)|] = 3 / 2$. -/
theorem uniform_benchmark_one :
    expectedCodeLengthBlock shortlexCode 1 = 3 / 2 := by
  rw [expectedCodeLengthBlock_shortlexCode,
    expected_shortlexLength_eq_sub_savingProb (by omega), savingProb_one]
  norm_num

/-- Strict benchmark improvement for $n \ge 2$: $\mathbb{E}[|C(X_1^n)|] < \frac{3}{2} n$. -/
theorem uniform_benchmark_lt {n : ℕ} (hn : 2 ≤ n) :
    expectedCodeLengthBlock shortlexCode n < (3 / 2 : ℝ) * n := by
  rw [expectedCodeLengthBlock_shortlexCode,
    expected_shortlexLength_eq_sub_savingProb (by omega)]
  linarith [savingProb_gt_half hn]

/-- Equality characterization in the uniform benchmark comparison:
$\mathbb{E}[|C(X_1^n)|] = \frac{3}{2} n$ if and only if $n = 1$ ($n \ge 1$). -/
theorem uniform_benchmark_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    expectedCodeLengthBlock shortlexCode n = (3 / 2 : ℝ) * n ↔ n = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    linarith [uniform_benchmark_lt hn2]
  · rintro rfl
    simpa using uniform_benchmark_one

/-- Finite-block Pareto dominance between source codes $C_1, C_2 : \mathcal A \to \{0, 1\}^+$:
$\mathbb{E}[|C_1(X_1^n)|] \le \mathbb{E}[|C_2(X_1^n)|]$ for all $n \ge 1$, with strict inequality
for at least one block length $n \ge 1$. -/
def ParetoDominates (C₁ C₂ : AdmissibleWord → NonemptyBinaryWord) : Prop :=
  (∀ n, 1 ≤ n → expectedCodeLengthBlock C₁ n ≤ expectedCodeLengthBlock C₂ n) ∧
    (∃ n, 1 ≤ n ∧ expectedCodeLengthBlock C₁ n < expectedCodeLengthBlock C₂ n)

/-- Definitional unfolding of `ParetoDominates`. -/
lemma paretoDominates_def (C₁ C₂ : AdmissibleWord → NonemptyBinaryWord) :
    ParetoDominates C₁ C₂ =
      ((∀ n, 1 ≤ n → expectedCodeLengthBlock C₁ n ≤ expectedCodeLengthBlock C₂ n) ∧
        (∃ n, 1 ≤ n ∧ expectedCodeLengthBlock C₁ n < expectedCodeLengthBlock C₂ n)) := rfl

/-- Characterization of `ParetoDominates`. -/
@[simp, grind =]
theorem paretoDominates_iff (C₁ C₂ : AdmissibleWord → NonemptyBinaryWord) :
    ParetoDominates C₁ C₂ ↔
      (∀ n, 1 ≤ n → expectedCodeLengthBlock C₁ n ≤ expectedCodeLengthBlock C₂ n) ∧
        (∃ n, 1 ≤ n ∧ expectedCodeLengthBlock C₁ n < expectedCodeLengthBlock C₂ n) :=
  Iff.rfl

/-- Any source code achieving expected length $\frac{3}{2} n$ at every block length $n \ge 1$ is
strictly Pareto-dominated by `shortlexCode`. -/
theorem shortlexCode_paretoDominates_of_expectedLength_eq
    {Ctilde : AdmissibleWord → NonemptyBinaryWord}
    (hCtilde : ∀ n, 1 ≤ n → expectedCodeLengthBlock Ctilde n = (3 / 2 : ℝ) * n) :
    ParetoDominates shortlexCode Ctilde := by
  rw [paretoDominates_iff]
  refine ⟨fun n hn => ?_, ⟨2, by omega, ?_⟩⟩
  · rw [hCtilde n hn]
    exact uniform_benchmark_le hn
  · rw [hCtilde 2 (by omega)]
    exact uniform_benchmark_lt (by omega)

/-- Concrete non-vacuity witness for `ParetoDominates` on injective source codes: prepending a
fixed bit to `shortlexCode` yields an injective code strictly Pareto-dominated by
`shortlexCode`. -/
theorem exists_injectiveSourceCode_paretoDominated :
    ∃ Ctilde : AdmissibleWord → NonemptyBinaryWord,
      IsInjectiveSourceCode Ctilde ∧ ParetoDominates shortlexCode Ctilde := by
  let Ctilde : AdmissibleWord → NonemptyBinaryWord :=
    fun u => ⟨false :: (shortlexCode u).bits, by simp⟩
  have hinj : IsInjectiveSourceCode Ctilde := by
    rw [isInjectiveSourceCode_iff]
    intro u v huv
    have hbits : (Ctilde u).bits = (Ctilde v).bits := congrArg NonemptyBinaryWord.bits huv
    simp only [Ctilde, List.cons.injEq, true_and] at hbits
    exact shortlexCode.injective (NonemptyBinaryWord.ext hbits)
  have hlen : ∀ n, 1 ≤ n →
      expectedCodeLengthBlock Ctilde n = expectedCodeLengthBlock shortlexCode n + 1 := by
    intro n hn
    rw [expectedCodeLengthBlock_eq_sum Ctilde hn, expectedCodeLengthBlock_eq_sum shortlexCode hn]
    have hterm : ∀ u ∈ admissibleWordsOfLength n,
        (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * ((Ctilde u).bits.length : ℝ) =
          (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) * ((shortlexCode u).bits.length : ℝ) +
            (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) := by
      intro u _
      simp only [Ctilde, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    have h1 := integral_block_eq_sum hn (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  refine ⟨Ctilde, hinj, (paretoDominates_iff _ _).mpr ⟨fun n hn => ?_, ⟨1, by omega, ?_⟩⟩⟩
  · rw [hlen n hn]
    linarith
  · rw [hlen 1 (by omega)]
    linarith

/-! ### Asymptotic $n^{-1/2}$ Improvement -/

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

private lemma tendsto_centralBinomProb_div_rpow :
    Filter.Tendsto (fun t : ℕ => centralBinomProb t / (t : ℝ) ^ (-1 / 2 : ℝ))
      Filter.atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have hlim : Filter.Tendsto
      (fun t : ℕ => (Real.sqrt (Real.pi * t) * centralBinomProb t) / Real.sqrt Real.pi)
      Filter.atTop (nhds (1 / Real.sqrt Real.pi)) :=
    tendsto_sqrt_pi_mul_centralBinomProb.div_const (Real.sqrt Real.pi)
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
  dsimp only
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [rpow_neg_half_eq_inv_sqrt ht_pos.le, div_inv_eq_mul,
    Real.sqrt_mul hpi_pos.le (t : ℝ), mul_assoc, mul_comm (Real.sqrt t) (centralBinomProb t),
    ← mul_assoc, mul_assoc (Real.sqrt Real.pi),
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hpi_pos).ne']

private lemma tendsto_evenSavingMinorant_div_rpow :
    Filter.Tendsto (fun t : ℕ => evenSavingMinorant t / (t : ℝ) ^ (-1 / 2 : ℝ))
      Filter.atTop (nhds (1 / (9 * Real.sqrt Real.pi))) := by
  have hlim : Filter.Tendsto
      (fun t : ℕ =>
        (centralBinomProb t / (t : ℝ) ^ (-1 / 2 : ℝ)) * ((centralD t : ℝ) / (centralC t : ℝ)))
      Filter.atTop (nhds ((1 / Real.sqrt Real.pi) * (1 / 9))) :=
    tendsto_centralBinomProb_div_rpow.mul tendsto_centralD_div_centralC
  have hlim_eq : (1 / Real.sqrt Real.pi) * (1 / 9 : ℝ) = 1 / (9 * Real.sqrt Real.pi) := by ring
  rw [hlim_eq] at hlim
  refine hlim.congr fun t => ?_
  rw [evenSavingMinorant_def]
  ring

/-- First-order asymptotic expansion of `evenSavingMinorant t` in powers of $t^{-1/2}$:
`evenSavingMinorant t - (1 / (9 * sqrt pi)) * t ^ (-1 / 2) = o(t ^ (-1 / 2))`. -/
theorem evenSavingMinorant_isLittleO_t :
    (fun t : ℕ =>
      evenSavingMinorant t - (1 / (9 * Real.sqrt Real.pi)) * (t : ℝ) ^ (-1 / 2 : ℝ))
      =o[Filter.atTop] (fun t : ℕ => (t : ℝ) ^ (-1 / 2 : ℝ)) := by
  let L : ℝ := 1 / (9 * Real.sqrt Real.pi)
  let g : ℕ → ℝ := fun t => (t : ℝ) ^ (-1 / 2 : ℝ)
  have hnz : ∀ᶠ t : ℕ in Filter.atTop, g t ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [show g t = (Real.sqrt t)⁻¹ from rpow_neg_half_eq_inv_sqrt ht_pos.le]
    positivity
  refine Asymptotics.isLittleO_of_tendsto' (hgf := hnz.mono fun _ hne h0 => False.elim (hne h0)) ?_
  have htend : Filter.Tendsto (fun t : ℕ => evenSavingMinorant t / g t - L)
      Filter.atTop (nhds (L - L)) :=
    tendsto_evenSavingMinorant_div_rpow.sub_const L
  rw [sub_self] at htend
  refine htend.congr' (hnz.mono fun t ht => ?_)
  dsimp only
  rw [sub_div, mul_div_cancel_right₀ L ht]

/-- First-order asymptotic expansion of `oddSavingMinorant t` in powers of $t^{-1/2}$:
`oddSavingMinorant t - (1 / (18 * sqrt pi)) * t ^ (-1 / 2) = o(t ^ (-1 / 2))`. -/
theorem oddSavingMinorant_isLittleO_t :
    (fun t : ℕ =>
      oddSavingMinorant t - (1 / (18 * Real.sqrt Real.pi)) * (t : ℝ) ^ (-1 / 2 : ℝ))
      =o[Filter.atTop] (fun t : ℕ => (t : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hsmul := evenSavingMinorant_isLittleO_t.const_smul_left (1 / 2 : ℝ)
  refine hsmul.congr_left fun t => ?_
  simp only [Pi.smul_apply, smul_eq_mul, evenSavingMinorant_eq_two_mul_odd]
  ring

/-- First-order asymptotic expansion of `oddSavingMinorant t` in powers of $(2t + 1)^{-1/2}$:
`oddSavingMinorant t - (sqrt 2 / (18 * sqrt pi)) * (2t + 1) ^ (-1 / 2) = o((2t + 1) ^ (-1 / 2))`. -/
theorem oddSavingMinorant_isLittleO_two_mul_add_one :
    (fun t : ℕ =>
      oddSavingMinorant t -
        (Real.sqrt 2 / (18 * Real.sqrt Real.pi)) * ((2 * t + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ))
      =o[Filter.atTop] (fun t : ℕ => ((2 * t + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by
  let L : ℝ := Real.sqrt 2 / (18 * Real.sqrt Real.pi)
  let g : ℕ → ℝ := fun t => ((2 * t + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ)
  have hnz : ∀ᶠ t : ℕ in Filter.atTop, g t ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t _ => ?_⟩
    have hpos : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) := by positivity
    rw [show g t = (Real.sqrt ((2 * t + 1 : ℕ) : ℝ))⁻¹ from rpow_neg_half_eq_inv_sqrt hpos.le]
    positivity
  refine Asymptotics.isLittleO_of_tendsto' (hgf := hnz.mono fun _ hne h0 => False.elim (hne h0)) ?_
  have hratio_sqrt : Filter.Tendsto (fun t : ℕ => Real.sqrt (2 + 1 / (t : ℝ)))
      Filter.atTop (nhds (Real.sqrt 2)) := by
    have h2 : Filter.Tendsto (fun t : ℕ => (2 : ℝ) + 1 / (t : ℝ))
        Filter.atTop (nhds (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at h2
    exact (Real.continuous_sqrt.tendsto 2).comp h2
  have hodd_div : Filter.Tendsto (fun t : ℕ => oddSavingMinorant t / (t : ℝ) ^ (-1 / 2 : ℝ))
      Filter.atTop (nhds (1 / (18 * Real.sqrt Real.pi))) := by
    have h := tendsto_evenSavingMinorant_div_rpow.const_mul (1 / 2 : ℝ)
    have hlim_eq : (1 / 2 : ℝ) * (1 / (9 * Real.sqrt Real.pi)) =
        1 / (18 * Real.sqrt Real.pi) := by ring
    rw [hlim_eq] at h
    refine h.congr fun t => ?_
    rw [evenSavingMinorant_eq_two_mul_odd]
    ring
  have hprod : Filter.Tendsto (fun t : ℕ => oddSavingMinorant t / g t)
      Filter.atTop (nhds L) := by
    have hmul := hodd_div.mul hratio_sqrt
    have hlim_eq : (1 / (18 * Real.sqrt Real.pi)) * Real.sqrt 2 = L := by
      simp only [L]
      ring
    rw [hlim_eq] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    dsimp only
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have h21_pos : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) := by positivity
    rw [show g t = (Real.sqrt ((2 * t + 1 : ℕ) : ℝ))⁻¹ from rpow_neg_half_eq_inv_sqrt h21_pos.le,
      rpow_neg_half_eq_inv_sqrt ht_pos.le, div_inv_eq_mul, div_inv_eq_mul]
    have hsqrt_div : Real.sqrt (2 + 1 / (t : ℝ)) =
        Real.sqrt ((2 * t + 1 : ℕ) : ℝ) / Real.sqrt t := by
      rw [← Real.sqrt_div h21_pos.le (t : ℝ)]
      congr 1
      push_cast
      field_simp
    rw [hsqrt_div]
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    field_simp
  have htend : Filter.Tendsto (fun t : ℕ => oddSavingMinorant t / g t - L)
      Filter.atTop (nhds (L - L)) :=
    hprod.sub_const L
  rw [sub_self] at htend
  refine htend.congr' (hnz.mono fun t ht => ?_)
  dsimp only
  rw [sub_div, mul_div_cancel_right₀ L ht]

/-- Quantitative expected-length saving for odd block lengths $n = 2t + 1$ ($t \ge 1$):
$\mathrm{oddSavingMinorant}(t) \le \frac{3}{2}(2t + 1) - \mathbb{E}[|C(X_1^{2t+1})|]$. -/
theorem asymptotic_gain_odd {t : ℕ} (ht : 1 ≤ t) :
    oddSavingMinorant t ≤
      (3 / 2 : ℝ) * ((2 * t + 1 : ℕ) : ℝ) - expectedCodeLengthBlock shortlexCode (2 * t + 1) := by
  rw [expectedCodeLengthBlock_shortlexCode,
    expected_shortlexLength_eq_sub_savingProb (by omega : 1 ≤ 2 * t + 1)]
  linarith [savingProb_odd_ge ht]

/-- First-order asymptotic expansion of `evenSavingMinorant t` in powers of $(2t)^{-1/2}$:
`evenSavingMinorant t - (sqrt 2 / (9 * sqrt pi)) * (2t) ^ (-1 / 2) = o((2t) ^ (-1 / 2))`. -/
theorem evenSavingMinorant_isLittleO_two_mul :
    (fun t : ℕ =>
      evenSavingMinorant t -
        (Real.sqrt 2 / (9 * Real.sqrt Real.pi)) * ((2 * t : ℕ) : ℝ) ^ (-1 / 2 : ℝ))
      =o[Filter.atTop] (fun t : ℕ => ((2 * t : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by
  let L : ℝ := Real.sqrt 2 / (9 * Real.sqrt Real.pi)
  let g : ℕ → ℝ := fun t => ((2 * t : ℕ) : ℝ) ^ (-1 / 2 : ℝ)
  have hnz : ∀ᶠ t : ℕ in Filter.atTop, g t ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
    have hpos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by positivity
    rw [show g t = (Real.sqrt ((2 * t : ℕ) : ℝ))⁻¹ from rpow_neg_half_eq_inv_sqrt hpos.le]
    positivity
  refine Asymptotics.isLittleO_of_tendsto' (hgf := hnz.mono fun _ hne h0 => False.elim (hne h0)) ?_
  have heven_div : Filter.Tendsto (fun t : ℕ => evenSavingMinorant t / g t)
      Filter.atTop (nhds L) := by
    have hmul := tendsto_evenSavingMinorant_div_rpow.const_mul (Real.sqrt 2)
    have hlim_eq : Real.sqrt 2 * (1 / (9 * Real.sqrt Real.pi)) = L := by
      simp only [L]
      ring
    rw [hlim_eq] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    dsimp only
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have h2_pos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by positivity
    rw [show g t = (Real.sqrt ((2 * t : ℕ) : ℝ))⁻¹ from rpow_neg_half_eq_inv_sqrt h2_pos.le,
      rpow_neg_half_eq_inv_sqrt ht_pos.le, div_inv_eq_mul, div_inv_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (t : ℝ)]
    ring
  have htend : Filter.Tendsto (fun t : ℕ => evenSavingMinorant t / g t - L)
      Filter.atTop (nhds (L - L)) :=
    heven_div.sub_const L
  rw [sub_self] at htend
  refine htend.congr' (hnz.mono fun t ht => ?_)
  dsimp only
  rw [sub_div, mul_div_cancel_right₀ L ht]

/-- Quantitative expected-length saving for even block lengths $n = 2t$ ($t \ge 1$):
$\mathrm{evenSavingMinorant}(t) \le \frac{3}{2}(2t) - \mathbb{E}[|C(X_1^{2t})|]$. -/
theorem asymptotic_gain_even {t : ℕ} (ht : 1 ≤ t) :
    evenSavingMinorant t ≤
      (3 / 2 : ℝ) * ((2 * t : ℕ) : ℝ) - expectedCodeLengthBlock shortlexCode (2 * t) := by
  rw [expectedCodeLengthBlock_shortlexCode,
    expected_shortlexLength_eq_sub_savingProb (by omega : 1 ≤ 2 * t)]
  linarith [savingProb_even_ge ht]

/-- Quantitative $n^{-1/2}$ finite-block improvement: for every fixed
$0 < c < \frac{\sqrt{2}}{18 \sqrt{\pi}}$, there exists $n_0 \in \mathbb{N}$ such that for all
$n \ge n_0$, $\mathbb{E}[|C(X_1^n)|] \le \frac{3}{2} n - \frac{c}{\sqrt{n}}$. -/
theorem asymptotic_sqrt_improvement
    {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < Real.sqrt 2 / (18 * Real.sqrt Real.pi)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      expectedCodeLengthBlock shortlexCode n ≤ (3 / 2 : ℝ) * n - c / Real.sqrt n := by
  let L₁ : ℝ := Real.sqrt 2 / (18 * Real.sqrt Real.pi)
  let L₂ : ℝ := Real.sqrt 2 / (9 * Real.sqrt Real.pi)
  have hL₁_pos : 0 < L₁ := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hL₁_lt_L₂ : L₁ < L₂ := by
    have hL₂_eq : L₂ = 2 * L₁ := by
      simp only [L₁, L₂]
      ring
    linarith
  have hodd_ev :=
    (Asymptotics.isLittleO_iff.mp oddSavingMinorant_isLittleO_two_mul_add_one
      (by linarith : 0 < L₁ - c))
  have heven_ev :=
    (Asymptotics.isLittleO_iff.mp evenSavingMinorant_isLittleO_two_mul
      (by linarith : 0 < L₂ - c))
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hodd_ev
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp heven_ev
  let T : ℕ := max (max T₁ T₂) 1
  refine ⟨2 * T, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul]
    have ht1 : 1 ≤ t := by omega
    have ht2 : T₂ ≤ t := by omega
    have hbd := hT₂ t ht2
    let w : ℝ := ((2 * t : ℕ) : ℝ) ^ (-1 / 2 : ℝ)
    have hw_pos : 0 < w := by
      have hpos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by positivity
      rw [show w = (Real.sqrt ((2 * t : ℕ) : ℝ))⁻¹ from rpow_neg_half_eq_inv_sqrt hpos.le]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw_pos] at hbd
    have hneg : -(evenSavingMinorant t - L₂ * w) ≤ (L₂ - c) * w :=
      (neg_le_abs _).trans hbd
    have hcw : c * w ≤ evenSavingMinorant t := by linarith
    have hw_eq : w = (Real.sqrt ((2 * t : ℕ) : ℝ))⁻¹ :=
      rpow_neg_half_eq_inv_sqrt (by positivity)
    have hgain := asymptotic_gain_even ht1
    rw [hw_eq, ← div_eq_mul_inv] at hcw
    linarith
  · have ht1 : 1 ≤ t := by omega
    have ht1' : T₁ ≤ t := by omega
    have hbd := hT₁ t ht1'
    let w : ℝ := ((2 * t + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ)
    have hw_pos : 0 < w := by
      have hpos : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) := by positivity
      rw [show w = (Real.sqrt ((2 * t + 1 : ℕ) : ℝ))⁻¹ from rpow_neg_half_eq_inv_sqrt hpos.le]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw_pos] at hbd
    have hneg : -(oddSavingMinorant t - L₁ * w) ≤ (L₁ - c) * w :=
      (neg_le_abs _).trans hbd
    have hcw : c * w ≤ oddSavingMinorant t := by linarith
    have hw_eq : w = (Real.sqrt ((2 * t + 1 : ℕ) : ℝ))⁻¹ :=
      rpow_neg_half_eq_inv_sqrt (by positivity)
    have hgain := asymptotic_gain_odd ht1
    rw [hw_eq, ← div_eq_mul_inv] at hcw
    linarith

end Papers.arxiv_2605_03552
