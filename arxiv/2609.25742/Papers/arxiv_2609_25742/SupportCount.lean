module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2609_25742.ModGeFive
public import Papers.arxiv_2609_25742.ModGeFiveSpectrum
public import Papers.arxiv_2609_25742.ModThree
public import Papers.arxiv_2609_25742.ModThreeSpectrum
public import Papers.arxiv_2609_25742.ModTwo
public import Papers.arxiv_2609_25742.ModTwoSpectrum
public import Papers.arxiv_2609_25742.Prelim
public import Papers.arxiv_2609_25742.ZeroRunEnumerator
public import Papers.arxiv_2609_25742.ZeroRuns

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Support Counts, Zero-Density Limits, and the `(3, 2)` Raney Record Conjecture

This module formalizes Section 6 (`\label{sec:support}`) and Section 7 (`\label{sec:conclusion}`)
of Sen-Peng Eu, Zai-Ting Huang, and Louis Kao,
*Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*, `arXiv:2609.25742`.

## Main declarations

* `Papers.arxiv_2609_25742.supportCount`: count `N_{p,m}` of indices `0 ≤ n < p^m` with
  `p ∤ tt n`, together with `supportCount_eq_card_zmod`, `supportCount_add_zeros_eq`, and
  `intCast_supportCount_add_derivative_eval_one`.
* `Papers.arxiv_2609_25742.supportCount_two`, `Papers.arxiv_2609_25742.supportCount_three`,
  `Papers.arxiv_2609_25742.supportCount_ge_five`, `Papers.arxiv_2609_25742.supportCount_eq`:
  exact formulas for `N_{p,m}` across the three regimes `p = 2`, `p = 3`, and `p ≥ 5`.
* `Papers.arxiv_2609_25742.tendsto_supportCount_div_pow_two`,
  `Papers.arxiv_2609_25742.tendsto_supportCount_div_pow_three`,
  `Papers.arxiv_2609_25742.tendsto_supportCount_div_pow_ge_five`,
  `Papers.arxiv_2609_25742.tendsto_supportCount_div_pow`: proof that
  `N_{p,m} / p^m → 0` as `m → ∞` for every prime `p`.
* `Papers.arxiv_2609_25742.tt_eq_raney_three_two`,
  `Papers.arxiv_2609_25742.nthZeroRunLength_raney_three_two_eq`,
  `Papers.arxiv_2609_25742.isLeftToRightMaxAt_raney_three_two_iff`: identification of `tt n` with
  `Nat.raney 3 2 n` and of its modular zero-run lengths and records via
  `Combinatorics.nthZeroRunLength` and `Combinatorics.IsLeftToRightMaxAt`.
* `Papers.arxiv_2609_25742.raneyZeroRunRecordConjecture_three_two_two`,
  `Papers.arxiv_2609_25742.raneyZeroRunRecordConjecture_three_two_three`,
  `Papers.arxiv_2609_25742.raneyZeroRunRecordConjecture_three_two_ge_five`,
  `Papers.arxiv_2609_25742.raneyZeroRunRecordConjecture_three_two_of_prime`: unconditional
  proof of `Combinatorics.RaneyZeroRunRecordConjecture 3 2 p` for every prime `p`, together with
  unboundedness witnesses `not_bounded_records_raney_three_two_of_prime`.

## Source correspondence

* Section 6 (`\label{sec:support}`), `\label{thm:supportcount}`: `supportCount`,
  `supportCount_two`, `supportCount_three`, `supportCount_ge_five`, `supportCount_eq`, and
  `tendsto_supportCount_div_pow`.
* Section 7 (`\label{sec:conclusion}`), `\label{conj:raney}`: `tt_eq_raney_three_two`,
  `nthZeroRunLength_raney_three_two_eq`, `isLeftToRightMaxAt_raney_three_two_iff`,
  `raneyZeroRunRecordConjecture_three_two_of_prime`, and
  `not_bounded_records_raney_three_two_of_prime`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat PaperLib

/-! ### Support Count `N_{p,m}` and Basic Properties -/

/-- The number `N_{p,m}` of indices `0 ≤ n < p^m` for which `p` does not divide `tt n`. -/
def supportCount (p m : ℕ) : ℕ :=
  ((Finset.range (p ^ m)).filter (fun n ↦ ¬ p ∣ tt n)).card

/-- Definitional expansion of `supportCount`. -/
theorem supportCount_def (p m : ℕ) :
    supportCount p m = ((Finset.range (p ^ m)).filter (fun n ↦ ¬ p ∣ tt n)).card :=
  rfl

/-- `supportCount p m` equals the count of `0 ≤ n < p^m` with `(tt n : ZMod p) ≠ 0`. -/
theorem supportCount_eq_card_zmod (p m : ℕ) :
    supportCount p m = ((Finset.range (p ^ m)).filter (fun n ↦ (tt n : ZMod p) ≠ 0)).card := by
  rw [supportCount_def]
  congr 1
  ext n
  simp [ZMod.natCast_eq_zero_iff]

/-- Partition of `[0, p^m)` into nonzero and zero entries modulo `p`. -/
theorem supportCount_add_zeros_eq (p m : ℕ) :
    supportCount p m + ((Finset.range (p ^ m)).filter (fun n ↦ (tt n : ZMod p) = 0)).card =
      p ^ m := by
  rw [supportCount_eq_card_zmod]
  have hdisj : Disjoint ((Finset.range (p ^ m)).filter (fun n ↦ (tt n : ZMod p) ≠ 0))
      ((Finset.range (p ^ m)).filter (fun n ↦ (tt n : ZMod p) = 0)) := by
    rw [Finset.disjoint_filter]
    intro n _ h1 h2
    exact h1 h2
  have hunion : (Finset.range (p ^ m)).filter (fun n ↦ (tt n : ZMod p) ≠ 0) ∪
      (Finset.range (p ^ m)).filter (fun n ↦ (tt n : ZMod p) = 0) = Finset.range (p ^ m) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-- Derivative relation `N_{p,m} + Z'_{p,m}(1) = p^m` in `ℤ`. -/
theorem intCast_supportCount_add_derivative_eval_one (p m : ℕ) :
    (supportCount p m : ℤ) +
      (zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ m)).derivative.eval 1 =
      (p ^ m : ℤ) := by
  rw [zeroRunEnumerator_derivative_eval_one]
  exact_mod_cast supportCount_add_zeros_eq p m

/-- At `m = 0`, `supportCount p 0 = 1` whenever `p ≠ 1`. -/
theorem supportCount_zero_of_ne_one {p : ℕ} (hp : p ≠ 1) : supportCount p 0 = 1 := by
  rw [supportCount_def, Nat.pow_zero, Finset.range_one]
  have hndvd : ¬ p ∣ tt 0 := by
    rw [tt_zero, Nat.dvd_one]
    exact hp
  rw [Finset.filter_true_of_mem (fun n hn ↦ by
    rw [Finset.mem_singleton] at hn
    subst hn
    exact hndvd), Finset.card_singleton]

/-! ### Exact Formulas for `N_{p,m}` (`p = 2`, `p = 3`, and `p ≥ 5`) -/

/-- For `p = 2`, `supportCount 2 m` is the cardinality of `admissibleModTwoFinset m`. -/
theorem supportCount_two_eq_card_admissibleModTwoFinset (m : ℕ) :
    supportCount 2 m = (admissibleModTwoFinset m).card := by
  rw [supportCount_def, admissibleModTwoFinset_def]

/-- Exact Fibonacci count for `p = 2`: `supportCount 2 m = Nat.fib (m + 1)`. -/
theorem supportCount_two (m : ℕ) : supportCount 2 m = Nat.fib (m + 1) := by
  rw [supportCount_two_eq_card_admissibleModTwoFinset, card_admissibleModTwoFinset]

/-- For `p = 3`, `supportCount 3 m` counts weakly increasing ternary numbers below `3 ^ m`. -/
theorem supportCount_three_eq_card_weaklyIncreasingTernary (m : ℕ) :
    supportCount 3 m = ((Finset.range (3 ^ m)).filter IsWeaklyIncreasingTernary).card := by
  rw [supportCount_def]
  congr 1
  ext n
  simp [not_three_dvd_tt_iff]

/-- Exact binomial count for `p = 3`: `supportCount 3 m = (m + 2).choose 2`. -/
theorem supportCount_three (m : ℕ) : supportCount 3 m = (m + 2).choose 2 := by
  rw [supportCount_three_eq_card_weaklyIncreasingTernary]
  induction m with
  | zero =>
    have hset : (Finset.range (3 ^ 0)).filter IsWeaklyIncreasingTernary = {0} := by
      ext n
      simp only [Nat.pow_zero, Finset.range_one, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, isWeaklyIncreasingTernary_zero⟩⟩
    rw [hset, Finset.card_singleton]
    decide
  | succ m ih =>
    set S := (Finset.range (3 ^ m)).filter IsWeaklyIncreasingTernary
    set B := (Finset.range (m + 2)).image (fun j ↦ ternaryU (m + 1) j)
    have hsplit : (Finset.range (3 ^ (m + 1))).filter IsWeaklyIncreasingTernary = S ∪ B := by
      ext n
      simp only [S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hn, hinc⟩
        obtain rfl | ⟨i, j, hi, hji, rfl⟩ :=
          (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU n).mp hinc
        · exact Or.inl ⟨Nat.pow_pos (by decide), isWeaklyIncreasingTernary_zero⟩
        · rcases le_or_gt i m with him | hmi
          · have hlt : ternaryU i j < 3 ^ m :=
              lt_of_lt_of_le (ternaryU_lt_pow hji) (Nat.pow_le_pow_right (by decide) him)
            exact Or.inl ⟨hlt, isWeaklyIncreasingTernary_ternaryU hji⟩
          · have hle_pow : 3 ^ (i - 1) ≤ ternaryU i j := pow_pred_le_ternaryU hi j
            have hlt_pow : 3 ^ (i - 1) < 3 ^ (m + 1) := lt_of_le_of_lt hle_pow hn
            have hi_lt : i - 1 < m + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt_pow
            have hi_eq : i = m + 1 := by omega
            subst hi_eq
            exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (⟨hn, hinc⟩ | ⟨j, hj, rfl⟩)
        · have hlt : 3 ^ m < 3 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
          exact ⟨lt_trans hn hlt, hinc⟩
        · exact ⟨ternaryU_lt_pow (by omega), isWeaklyIncreasingTernary_ternaryU (by omega)⟩
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro x hxS hxB
      simp only [S, Finset.mem_filter, Finset.mem_range] at hxS
      simp only [B, Finset.mem_image, Finset.mem_range] at hxB
      rcases hxB with ⟨j, _, rfl⟩
      have hge := pow_pred_le_ternaryU (by omega : 1 ≤ m + 1) j
      rw [Nat.add_sub_cancel] at hge
      omega
    have hinj : Function.Injective (fun j ↦ ternaryU (m + 1) j) := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (ternaryU_lt_of_lt (i := m + 1) hlt).ne heq
      · exact (ternaryU_lt_of_lt (i := m + 1) hlt).ne heq.symm
    have hcardB : B.card = m + 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hcardB]
    have hchoose : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 :=
      Nat.choose_succ_succ (m + 2) 1
    rw [Nat.choose_one_right] at hchoose
    have hadd : m + 1 + 2 = m + 3 := by omega
    rw [hadd]
    omega

private lemma pow_mod_six_eq_one_or_five_of_prime {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ j % 6 = 1 ∨ p ^ j % 6 = 5 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2 : p ^ j % 2 = 1 := Nat.odd_iff.mp hp_odd.pow
  have h3 : p ^ j % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero h0)
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  omega

/-- For any prime `p ≥ 5` and `j ≥ 1`, `2 * E_j'(1) = p ^ j - 3` in `ℤ`. -/
theorem scaleEPoly_derivative_eval_one_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {j : ℕ}
    (hj : 1 ≤ j) :
    2 * (scaleEPoly p j).derivative.eval 1 = (p ^ j : ℤ) - 3 := by
  rw [scaleEPoly_derivative_eval_one]
  have hite :
      (if 0 < runLenA (p ^ j) then (runLenA (p ^ j) : ℤ) else 0) = (runLenA (p ^ j) : ℤ) := by
    split_ifs with h
    · rfl
    · simp [Nat.eq_zero_of_not_pos h]
  rw [hite]
  set q := p ^ j
  have hq5 : 5 ≤ q := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have hmod := pow_mod_six_eq_one_or_five_of_prime (j := j) hp hp5
  change q % 6 = 1 ∨ q % 6 = 5 at hmod
  have hnat : 2 * (runLenA q + runLenB q) = q - 3 := by
    rcases hmod with h1 | h5
    · have hq7 : 7 ≤ q := by omega
      rw [runLenA_eq_of_mod_six_eq_one h1, runLenB_eq_of_mod_six_eq_one h1 hq7]
      omega
    · rw [runLenA_eq_of_mod_six_eq_five h5, runLenB_eq_of_mod_six_eq_five h5]
      omega
  have h3q : 3 ≤ q := by omega
  zify [h3q] at hnat
  exact hnat

/-- Base value for `p ≥ 5`: `supportCount p 1 = (p + 3) / 2`. -/
theorem supportCount_ge_five_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    supportCount p 1 = (p + 3) / 2 := by
  have hint := intCast_supportCount_add_derivative_eval_one p 1
  simp only [pow_one] at hint
  rw [zeroRunEnumerator_prime_eq_scaleEPoly hp hp5] at hint
  have hder := scaleEPoly_derivative_eval_one_of_prime hp hp5 le_rfl
  simp only [pow_one] at hder
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp3 : 2 * ((p + 3) / 2) = p + 3 := by omega
  zify at hp3
  have hN : (supportCount p 1 : ℤ) = (((p + 3) / 2 : ℕ) : ℤ) := by omega
  exact Int.ofNat.inj hN

/-- Multiplicative step for `p ≥ 5` and `m ≥ 1`:
`supportCount p (m + 1) = ((p + 1) / 2) * supportCount p m`. -/
theorem supportCount_ge_five_succ {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    supportCount p (m + 1) = ((p + 1) / 2) * supportCount p m := by
  set z : ℕ → ℤ := fun k ↦ (zeroRunEnumerator (fun n ↦ (tt n : ZMod p)) (p ^ k)).derivative.eval 1
  have hz_m : (supportCount p m : ℤ) + z m = (p ^ m : ℤ) :=
    intCast_supportCount_add_derivative_eval_one p m
  have hz_succ : (supportCount p (m + 1) : ℤ) + z (m + 1) = (p ^ (m + 1) : ℤ) :=
    intCast_supportCount_add_derivative_eval_one p (m + 1)
  have hrec_poly := zeroRunEnumerator_prime_pow_succ hp hp5 hm
  rw [Polynomial.smul_eq_C_mul] at hrec_poly
  have hrec_der := congrArg (fun P : Polynomial ℤ ↦ P.derivative.eval 1) hrec_poly
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hrec_der
  change z (m + 1) =
      (((p + 1) / 2 : ℕ) : ℤ) * z m + (scaleEPoly p (m + 1)).derivative.eval 1 -
        (scaleEPoly p m).derivative.eval 1 at hrec_der
  have hE1 := scaleEPoly_derivative_eval_one_of_prime hp hp5 hm
  have hE2 := scaleEPoly_derivative_eval_one_of_prime hp hp5 (by omega : 1 ≤ m + 1)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hhalf : 2 * (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
  have hpow : (p ^ (m + 1) : ℤ) = (p : ℤ) * (p ^ m : ℤ) :=
    _root_.pow_succ' (p : ℤ) m
  have h2z :
      2 * z (m + 1) =
        ((p : ℤ) + 1) * z m + ((p : ℤ) - 1) * (p ^ m : ℤ) := by
    calc
      2 * z (m + 1) =
          (2 * (((p + 1) / 2 : ℕ) : ℤ)) * z m +
            2 * (scaleEPoly p (m + 1)).derivative.eval 1 -
            2 * (scaleEPoly p m).derivative.eval 1 := by
        rw [hrec_der]
        ring
      _ = ((p : ℤ) + 1) * z m + ((p ^ (m + 1) : ℤ) - 3) - ((p ^ m : ℤ) - 3) := by
        rw [hhalf, hE2, hE1]
      _ = ((p : ℤ) + 1) * z m + ((p : ℤ) - 1) * (p ^ m : ℤ) := by
        rw [hpow]
        ring
  have h2N :
      2 * (supportCount p (m + 1) : ℤ) =
        2 * ((((p + 1) / 2) * supportCount p m : ℕ) : ℤ) := by
    calc
      2 * (supportCount p (m + 1) : ℤ) = 2 * ((p ^ (m + 1) : ℤ) - z (m + 1)) := by
        rw [← hz_succ]
        ring
      _ = 2 * (p : ℤ) * (p ^ m : ℤ) -
            (((p : ℤ) + 1) * z m + ((p : ℤ) - 1) * (p ^ m : ℤ)) := by
        rw [mul_sub, h2z, hpow]
        ring
      _ = ((p : ℤ) + 1) * ((p ^ m : ℤ) - z m) := by ring
      _ = 2 * ((((p + 1) / 2 : ℕ) : ℤ) * (supportCount p m : ℤ)) := by
        rw [← hz_m, add_sub_cancel_right, ← hhalf]
        ring
      _ = 2 * ((((p + 1) / 2) * supportCount p m : ℕ) : ℤ) := by
        rw [← Nat.cast_mul]
  have hN_int : (supportCount p (m + 1) : ℤ) = ((((p + 1) / 2) * supportCount p m : ℕ) : ℤ) := by
    omega
  exact Int.ofNat.inj hN_int

/-- Exact geometric count for prime `p ≥ 5` and `m ≥ 1`:
`supportCount p m = ((p + 3) / 2) * ((p + 1) / 2) ^ (m - 1)`. -/
theorem supportCount_ge_five {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    supportCount p m = ((p + 3) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp [supportCount_ge_five_one hp hp5]
  | succ m hm ih =>
    rw [supportCount_ge_five_succ hp hp5 hm, ih, Nat.add_sub_cancel, ← mul_assoc,
      mul_comm ((p + 1) / 2) ((p + 3) / 2), mul_assoc]
    congr 1
    rw [← _root_.pow_succ', Nat.sub_add_cancel hm]

/-- Unified closed-form formula for `supportCount p m` for every prime `p` and `m ≥ 1`. -/
theorem supportCount_eq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    supportCount p m =
      if p = 2 then Nat.fib (m + 1)
      else if p = 3 then (m + 2).choose 2
      else ((p + 3) / 2) * ((p + 1) / 2) ^ (m - 1) := by
  rcases hp.two_le.eq_or_lt with rfl | hp2
  · simp [supportCount_two]
  · rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | hp5
    · simp [supportCount_three]
    · exact absurd hp (by decide)
    · have hp_ne2 : p ≠ 2 := by omega
      have hp_ne3 : p ≠ 3 := by omega
      simp [hp_ne2, hp_ne3, supportCount_ge_five hp hp5 hm]

/-! ### Zero-Density Limits (`N_{p,m} / p^m → 0`) -/

private lemma cast_fib_succ_le_seven_fourths_pow (m : ℕ) :
    (Nat.fib (m + 1) : ℝ) ≤ (7 / 4 : ℝ) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
    · norm_num
    · norm_num
    · have ih1 := ih (m - 1) (by omega)
      have ih2 := ih (m - 2) (by omega)
      have hfib : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
        conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two,
          show m - 1 + 1 = m by omega]
      have hcast : (Nat.fib (m + 1) : ℝ) = (Nat.fib (m - 1) : ℝ) + (Nat.fib m : ℝ) := by
        exact_mod_cast hfib
      rw [show m - 1 + 1 = m by omega] at ih1
      rw [show m - 2 + 1 = m - 1 by omega] at ih2
      have hpow1 : (7 / 4 : ℝ) ^ (m - 1) = (7 / 4 : ℝ) ^ (m - 2) * (7 / 4 : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m - 1), _root_.pow_succ]
        rw [show m - 1 - 1 = m - 2 by omega]
      have hpowm : (7 / 4 : ℝ) ^ m = (7 / 4 : ℝ) ^ (m - 2) * (7 / 4 : ℝ) ^ 2 := by
        rw [← pow_add, show m - 2 + 2 = m by omega]
      have hpos : 0 ≤ (7 / 4 : ℝ) ^ (m - 2) := by positivity
      have hquad : (7 / 4 : ℝ) ^ (m - 2) * (1 + 7 / 4) ≤ (7 / 4 : ℝ) ^ (m - 2) * (7 / 4 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by norm_num) hpos
      linarith [hcast, ih1, ih2, hpow1, hpowm, hquad]

/-- Zero-density limit for `p = 2`: `supportCount 2 m / 2^m → 0` as `m → ∞`. -/
theorem tendsto_supportCount_div_pow_two :
    Filter.Tendsto (fun m ↦ (supportCount 2 m : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun m : ℕ ↦ (7 / 8 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom ?_ ?_
  · intro m
    positivity
  · intro m
    dsimp only
    rw [supportCount_two]
    have hle := cast_fib_succ_le_seven_fourths_pow m
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc
      (Nat.fib (m + 1) : ℝ) / (2 : ℝ) ^ m ≤ (7 / 4 : ℝ) ^ m / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hle hpow.le
      _ = (7 / 8 : ℝ) ^ m := by
        rw [← div_pow]
        norm_num

private lemma add_two_le_two_pow_succ (m : ℕ) : m + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [_root_.pow_succ']
    omega

private lemma choose_add_two_two_le_two_pow_succ (m : ℕ) : (m + 2).choose 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hrec : (m + 3).choose 2 = (m + 2).choose 1 + (m + 2).choose 2 :=
      Nat.choose_succ_succ (m + 2) 1
    rw [Nat.choose_one_right] at hrec
    have hlin := add_two_le_two_pow_succ m
    have hadd : m + 1 + 2 = m + 3 := by omega
    rw [hadd, hrec, _root_.pow_succ']
    omega

/-- Zero-density limit for `p = 3`: `supportCount 3 m / 3^m → 0` as `m → ∞`. -/
theorem tendsto_supportCount_div_pow_three :
    Filter.Tendsto (fun m ↦ (supportCount 3 m : ℝ) / (3 : ℝ) ^ m) Filter.atTop (nhds 0) := by
  have hgeom : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) * (2 / 3 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom ?_ ?_
  · intro m
    positivity
  · intro m
    dsimp only
    rw [supportCount_three]
    have hle : ((m + 2).choose 2 : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      exact_mod_cast (by simpa [_root_.pow_succ'] using choose_add_two_two_le_two_pow_succ m)
    have hpow : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    calc
      ((m + 2).choose 2 : ℝ) / (3 : ℝ) ^ m ≤ (2 * (2 : ℝ) ^ m) / (3 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hle hpow.le
      _ = 2 * (2 / 3 : ℝ) ^ m := by
        rw [mul_div_assoc, ← div_pow]

/-- Zero-density limit for prime `p ≥ 5`: `supportCount p m / p^m → 0` as `m → ∞`. -/
theorem tendsto_supportCount_div_pow_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Filter.Tendsto (fun m ↦ (supportCount p m : ℝ) / (p : ℝ) ^ m) Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let a : ℝ := (((p + 3) / 2 : ℕ) : ℝ)
  let q : ℝ := (((p + 1) / 2 : ℕ) : ℝ)
  have hq_nonneg : 0 ≤ q / (p : ℝ) := by positivity
  have hq_lt : q / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    change (((p + 1) / 2 : ℕ) : ℝ) < (p : ℝ)
    exact_mod_cast (by omega : (p + 1) / 2 < p)
  have hlim :
      Filter.Tendsto (fun m : ℕ ↦ (a / (p : ℝ)) * (q / (p : ℝ)) ^ m) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt)
  refine hlim.congr fun m ↦ ?_
  rw [supportCount_ge_five hp hp5 (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]
  dsimp only [a, q]
  push_cast
  rw [_root_.pow_succ', div_pow, _root_.div_mul_div_comm]

/-- Zero-density limit for every prime `p`: `supportCount p m / p^m → 0` as `m → ∞`. -/
theorem tendsto_supportCount_div_pow {p : ℕ} (hp : p.Prime) :
    Filter.Tendsto (fun m ↦ (supportCount p m : ℝ) / (p : ℝ) ^ m) Filter.atTop (nhds 0) := by
  rcases hp.two_le.eq_or_lt with rfl | hp2
  · exact tendsto_supportCount_div_pow_two
  · rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | hp5
    · exact tendsto_supportCount_div_pow_three
    · exact absurd hp (by decide)
    · exact tendsto_supportCount_div_pow_ge_five hp hp5

/-! ### Bridge to `PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns` and the `(3, 2)` Record
Conjecture -/

/-- The sequence `tt` equals the generalized Raney numbers `Nat.raney 3 2`. -/
theorem tt_eq_raney_three_two (n : ℕ) : tt n = Nat.raney 3 2 n := by
  rw [tt_def, Nat.raney_three_two]

/-- Exact agreement between `Combinatorics.nthZeroRunLength` of `Nat.raney 3 2` mod `p` and
`tt` mod `p`. -/
theorem nthZeroRunLength_raney_three_two_eq (p i : ℕ) :
    Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod p)) i =
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i :=
  nthZeroRunLength_congr_zero (fun n ↦ by rw [tt_eq_raney_three_two]) i

/-- Exact agreement of left-to-right maximum positions for `Nat.raney 3 2` mod `p` and
`tt` mod `p`. -/
theorem isLeftToRightMaxAt_raney_three_two_iff (p i : ℕ) :
    Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod p))) i ↔
      Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p))) i :=
  (congrArg (fun seq ↦ Combinatorics.IsLeftToRightMaxAt seq i)
    (funext (nthZeroRunLength_raney_three_two_eq p))).to_iff

/-- Proof of the Eu–Huang–Kao Raney zero-run record conjecture for `(k, r, p) = (3, 2, 2)`:
record lengths belong to `(2 ^ m - 1) / 3` (even `m`) and `(2 ^ m + 1) / 3` (odd `m`). -/
theorem raneyZeroRunRecordConjecture_three_two_two :
    Combinatorics.RaneyZeroRunRecordConjecture 3 2 2 := by
  refine ⟨2, fun _ ↦ 1, fun j ↦ match j.1 with | 0 => -1 | _ => 1, fun _ ↦ 3,
    fun _ ↦ by norm_num, fun i hi ↦ ?_⟩
  rw [nthZeroRunLength_raney_three_two_eq]
  rw [isLeftToRightMaxAt_raney_three_two_iff, isLeftToRightMaxAt_zmod_two_iff] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  rw [nthZeroRunLength_zmod_two_fib hk]
  have hjac := Nat.three_mul_cast_jacobsthal_eq ℤ (k - 1)
  rcases Nat.even_or_odd (k - 1) with hev | hod
  · refine ⟨0, k - 1, ?_⟩
    rw [hev.neg_one_pow] at hjac
    change (3 : ℤ) * (Nat.jacobsthal (k - 1) : ℤ) = 1 * (2 : ℤ) ^ (k - 1) + (-1)
    linarith
  · refine ⟨1, k - 1, ?_⟩
    rw [hod.neg_one_pow] at hjac
    change (3 : ℤ) * (Nat.jacobsthal (k - 1) : ℤ) = 1 * (2 : ℤ) ^ (k - 1) + 1
    linarith

/-- Proof of the Eu–Huang–Kao Raney zero-run record conjecture for `(k, r, p) = (3, 2, 3)`:
record lengths belong to `(3 ^ m - 1) / 2` and `3 ^ m - 1`. -/
theorem raneyZeroRunRecordConjecture_three_two_three :
    Combinatorics.RaneyZeroRunRecordConjecture 3 2 3 := by
  refine ⟨2, fun _ ↦ 1, fun _ ↦ -1, fun j ↦ match j.1 with | 0 => 2 | _ => 1,
    fun j ↦ by rcases j with ⟨_ | _, _⟩ <;> norm_num, fun i hi ↦ ?_⟩
  rw [nthZeroRunLength_raney_three_two_eq]
  rw [isLeftToRightMaxAt_raney_three_two_iff] at hi
  obtain ⟨r, hr, hval⟩ :=
    (exists_isLeftToRightMaxAt_modThree_iff _).mp ⟨i, hi, rfl⟩
  have h3_odd : Odd (3 ^ r) := (by decide : Odd 3).pow
  have h3_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  rcases hval with h1 | h2
  · refine ⟨0, r, ?_⟩
    have hmod : 2 ∣ 3 ^ r - 1 := by
      obtain ⟨t, ht⟩ := h3_odd
      exact ⟨t, by omega⟩
    have hmul : 2 * Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) i = 3 ^ r - 1 := by
      rw [h1]
      exact Nat.mul_div_cancel' hmod
    zify [h3_pos] at hmul
    change (2 : ℤ) *
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) i : ℤ) =
      1 * (3 : ℤ) ^ r + (-1)
    linarith
  · refine ⟨1, r, ?_⟩
    zify [h3_pos] at h2
    change (1 : ℤ) *
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) i : ℤ) =
      1 * (3 : ℤ) ^ r + (-1)
    linarith

/-- Proof of the Eu–Huang–Kao Raney zero-run record conjecture for `(k, r) = (3, 2)` and any
prime `p ≥ 5`: record lengths lie in at most four families `(p ^ m - b) / c` with
`(b, c) ∈ {(1, 6), (4, 3), (5, 6), (2, 3)}`. -/
theorem raneyZeroRunRecordConjecture_three_two_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Combinatorics.RaneyZeroRunRecordConjecture 3 2 p := by
  refine ⟨4, fun _ ↦ 1,
    fun j ↦ match j.1 with | 0 => -1 | 1 => -4 | 2 => -5 | _ => -2,
    fun j ↦ match j.1 with | 0 => 6 | 1 => 3 | 2 => 6 | _ => 3,
    fun j ↦ by rcases j with ⟨_ | _ | _ | _, _⟩ <;> norm_num, fun i hi ↦ ?_⟩
  rw [nthZeroRunLength_raney_three_two_eq]
  rw [isLeftToRightMaxAt_raney_three_two_iff] at hi
  have hp3_ne : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp3 | hp3
  · obtain ⟨r, hr, hmul⟩ :=
      (record_values_mod_three_eq_one_mul_iff hp hp5 hp3 _).mp ⟨i, hi, rfl⟩
    have hp7 : 7 ≤ p := by omega
    have hpow7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
    rcases hmul with hA | hB
    · refine ⟨0, r, ?_⟩
      zify [show 1 ≤ p ^ r by omega] at hA
      change (6 : ℤ) *
          (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i : ℤ) =
        1 * (p : ℤ) ^ r + (-1)
      linarith
    · refine ⟨1, r, ?_⟩
      zify [show 4 ≤ p ^ r by omega] at hB
      change (3 : ℤ) *
          (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i : ℤ) =
        1 * (p : ℤ) ^ r + (-4)
      linarith
  · obtain ⟨_, r, hr, ⟨_, hA | hB⟩ | ⟨_, hA | hB⟩⟩ :=
      (record_values_mod_three_eq_two_mul_iff hp hp5 hp3 _).mp ⟨i, hi, rfl⟩
    · have hpow5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      refine ⟨2, r, ?_⟩
      zify [hpow5] at hA
      change (6 : ℤ) *
          (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i : ℤ) =
        1 * (p : ℤ) ^ r + (-5)
      linarith
    · have hpow5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      refine ⟨3, r, ?_⟩
      zify [show 2 ≤ p ^ r by omega] at hB
      change (3 : ℤ) *
          (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i : ℤ) =
        1 * (p : ℤ) ^ r + (-2)
      linarith
    · have hpow5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      refine ⟨0, r, ?_⟩
      zify [show 1 ≤ p ^ r by omega] at hA
      change (6 : ℤ) *
          (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i : ℤ) =
        1 * (p : ℤ) ^ r + (-1)
      linarith
    · have hpow5 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      refine ⟨1, r, ?_⟩
      zify [show 4 ≤ p ^ r by omega] at hB
      change (3 : ℤ) *
          (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod p)) i : ℤ) =
        1 * (p : ℤ) ^ r + (-4)
      linarith

/-- Complete proof of the Eu–Huang–Kao Raney zero-run record conjecture for `(k, r) = (3, 2)` and
every prime `p`. -/
theorem raneyZeroRunRecordConjecture_three_two_of_prime {p : ℕ} (hp : p.Prime) :
    Combinatorics.RaneyZeroRunRecordConjecture 3 2 p := by
  rcases hp.two_le.eq_or_lt with rfl | hp2
  · exact raneyZeroRunRecordConjecture_three_two_two
  · rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | hp5
    · exact raneyZeroRunRecordConjecture_three_two_three
    · exact absurd hp (by decide)
    · exact raneyZeroRunRecordConjecture_three_two_ge_five hp hp5

/-! ### Unboundedness Witnesses for Modular Record Zero Runs -/

private lemma four_mul_succ_lt_two_pow_add_three (M : ℕ) : 4 * M + 4 ≤ 2 ^ (M + 3) := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [_root_.pow_succ']
    omega

/-- Unboundedness of left-to-right maximum zero-run lengths for `Nat.raney 3 2 n mod 2`. -/
theorem not_bounded_records_raney_three_two_two (M : ℕ) :
    ∃ i : ℕ,
      Combinatorics.IsLeftToRightMaxAt
          (Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod 2))) i ∧
        M < Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod 2)) i := by
  refine ⟨Nat.fib (M + 4), ?_, ?_⟩
  · rw [isLeftToRightMaxAt_raney_three_two_iff, isLeftToRightMaxAt_zmod_two_iff]
    exact ⟨M + 4, by omega, rfl⟩
  · rw [nthZeroRunLength_raney_three_two_eq, nthZeroRunLength_zmod_two_fib (by omega : 2 ≤ M + 4)]
    have hsub : M + 4 - 1 = M + 3 := by omega
    rw [hsub]
    have hjac := Nat.three_mul_cast_jacobsthal_eq ℤ (M + 3)
    have hpow := four_mul_succ_lt_two_pow_add_three M
    have hpow_z : ((4 * M + 4 : ℕ) : ℤ) ≤ (2 : ℤ) ^ (M + 3) := by exact_mod_cast hpow
    have hneg : (-1 : ℤ) ^ (M + 3) ≤ 1 := by
      rcases neg_one_pow_eq_or ℤ (M + 3) with h | h <;> omega
    omega

/-- Unboundedness of left-to-right maximum zero-run lengths for `Nat.raney 3 2 n mod 3`. -/
theorem not_bounded_records_raney_three_two_three (M : ℕ) :
    ∃ i : ℕ,
      Combinatorics.IsLeftToRightMaxAt
          (Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod 3))) i ∧
        M < Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod 3)) i := by
  have hrec := nthZeroRunLength_modThree_internal_record (r := M + 1) (by omega)
  refine ⟨(M + 1) * (M + 4) / 2, ?_, ?_⟩
  · rw [isLeftToRightMaxAt_raney_three_two_iff]
    simpa [show M + 1 + 3 = M + 4 by omega] using hrec.2
  · rw [nthZeroRunLength_raney_three_two_eq]
    have hlen :
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) ((M + 1) * (M + 4) / 2) =
          3 ^ (M + 1) - 1 := by
      simpa [show M + 1 + 3 = M + 4 by omega] using hrec.1
    rw [hlen]
    have hlt := Nat.lt_pow_self (n := M + 1) (by decide : 1 < 3)
    omega

private lemma three_mul_add_four_lt_five_pow_succ (M : ℕ) : 3 * M + 4 < 5 ^ (M + 1) := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [_root_.pow_succ']
    omega

/-- Unboundedness of left-to-right maximum zero-run lengths for `Nat.raney 3 2 n mod p`
(`p ≥ 5` prime). -/
theorem not_bounded_records_raney_three_two_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (M : ℕ) :
    ∃ i : ℕ,
      Combinatorics.IsLeftToRightMaxAt
          (Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod p))) i ∧
        M < Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod p)) i := by
  obtain ⟨k, hrec, hlen⟩ :=
    exists_isLeftToRightMaxAt_eq_runLenB hp hp5 (r := M + 1) (by omega)
  refine ⟨k, (isLeftToRightMaxAt_raney_three_two_iff p k).mpr hrec, ?_⟩
  rw [nthZeroRunLength_raney_three_two_eq, hlen]
  have h5_le : 5 ^ (M + 1) ≤ p ^ (M + 1) := Nat.pow_le_pow_left hp5 (M + 1)
  have h5_lt := three_mul_add_four_lt_five_pow_succ M
  rcases pow_mod_six_eq_one_or_five_of_prime (j := M + 1) hp hp5 with h1 | h5
  · rw [runLenB_eq_of_mod_six_eq_one h1 (by omega)]
    omega
  · rw [runLenB_eq_of_mod_six_eq_five h5]
    omega

/-- Unboundedness of left-to-right maximum zero-run lengths for `Nat.raney 3 2 n mod p` for
every prime `p`. -/
theorem not_bounded_records_raney_three_two_of_prime {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∃ i : ℕ,
      Combinatorics.IsLeftToRightMaxAt
          (Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod p))) i ∧
        M < Combinatorics.nthZeroRunLength (fun n ↦ (Nat.raney 3 2 n : ZMod p)) i := by
  rcases hp.two_le.eq_or_lt with rfl | hp2
  · exact not_bounded_records_raney_three_two_two M
  · rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | hp5
    · exact not_bounded_records_raney_three_two_three M
    · exact absurd hp (by decide)
    · exact not_bounded_records_raney_three_two_ge_five hp hp5 M

/-! ### Benchmark Evaluations -/

example :
    supportCount 2 3 = 3 ∧
      supportCount 3 3 = 10 ∧
      supportCount 5 3 = 36 ∧
      supportCount 7 3 = 80 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [supportCount_two]
    decide
  · rw [supportCount_three]
    decide
  · rw [supportCount_ge_five (by decide) (by omega) (by decide)]
    decide
  · rw [supportCount_ge_five (by decide) (by omega) (by decide)]
    decide

example :
    supportCount 2 1 = 1 ∧
      supportCount 2 2 = 2 ∧
      supportCount 3 1 = 3 ∧
      supportCount 3 2 = 6 ∧
      supportCount 5 1 = 4 ∧
      supportCount 7 1 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [supportCount_two]
    decide
  · rw [supportCount_two]
    decide
  · rw [supportCount_three]
    decide
  · rw [supportCount_three]
    decide
  · rw [supportCount_ge_five_one (by decide) (by omega)]
  · rw [supportCount_ge_five_one (by decide) (by omega)]

end Papers.arxiv_2609_25742
