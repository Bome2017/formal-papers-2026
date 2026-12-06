module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Morse momentum
   wavefunctions and rational functions", arXiv:2606.24401 (v1),
   https://arxiv.org/abs/2606.24401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24401.Defs
public import PaperLib.Analysis.SpecialFunctions.VerticalGammaProduct

import PaperLib.Analysis.MellinTransform.Plancherel
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Koepf--Masjed-Jamei Biorthogonality and Momentum-Space Morse Orthogonality

This module formalizes Section 4 of Vinet and Zhedanov's paper on the momentum-space bound
states of the Morse potential, proved under standard Lean axioms.

## Main declarations

* Identification and finite sum expansion: `Papers.«arxiv-2606.24401».kmjRational_eq_sum`,
  `Papers.«arxiv-2606.24401».le_morseBoundCount_of_lt_sub_half`,
  `Papers.«arxiv-2606.24401».lt_sub_half_of_lt_morseBoundCount`,
  `Papers.«arxiv-2606.24401».morseMomPsi_eq_kmjRational`.
* Finite Koepf--Masjed-Jamei (KMJ) biorthogonality:
  `Papers.«arxiv-2606.24401».integrable_kmj_product`,
  `Papers.«arxiv-2606.24401».kmjRational_integral_eq`,
  `Papers.«arxiv-2606.24401».kmjRational_biorthogonal`,
  `Papers.«arxiv-2606.24401».kmjRational_normSq`.
* Physical orthogonality on the real momentum axis:
  `Papers.«arxiv-2606.24401».conj_morseRationalR_real`,
  `Papers.«arxiv-2606.24401».morseWeight_eq_normSq_morseGroundMomPsi`,
  `Papers.«arxiv-2606.24401».morseNormSq`, `Papers.«arxiv-2606.24401».morseNormSq_def`,
  `Papers.«arxiv-2606.24401».morseNormSq_apply`, `Papers.«arxiv-2606.24401».morseNormSq_pos`,
  `Papers.«arxiv-2606.24401».morseRationalR_integrable`,
  `Papers.«arxiv-2606.24401».morseRationalR_orthogonal`,
  `Papers.«arxiv-2606.24401».morseMomPsi_integrable`,
  `Papers.«arxiv-2606.24401».morseMomPsi_orthonormal`,
  `Papers.«arxiv-2606.24401».morseBoundState_kmj_realization`.
* Non-vacuity and sharpness witnesses:
  `Papers.«arxiv-2606.24401».morseMomPsi_canonical_orthonormal`,
  `Papers.«arxiv-2606.24401».kmjRational_biorthogonal_sharpness_quarter_ten`,
  `Papers.«arxiv-2606.24401».not_integrable_morseRationalR_threshold`.
-/

public section

namespace Papers.arxiv_2606_24401

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

/-! ### 1. KMJ Finite Sum Expansion and Bound-State Identification -/

/-- Finite sum expansion of the Koepf--Masjed-Jamei rational function `kmjRational n x a b`
over `k ∈ Finset.range (n + 1)` in terms of ascending Pochhammer symbols. -/
theorem kmjRational_eq_sum (n : ℕ) (x a b : ℂ) :
    kmjRational n x a b =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℂ k).eval (-(n : ℂ)) *
            (ascPochhammer ℂ k).eval ((n : ℂ) - a - b) /
          ((k ! : ℂ) * (ascPochhammer ℂ k).eval (1 - a - x)) * (1 / 2 : ℂ) ^ k := by
  rw [kmjRational_apply,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer]

/-- Any nonnegative integer `n < g - 1 / 2` lies in the bound-state index range
`n ≤ morseBoundCount g`. -/
theorem le_morseBoundCount_of_lt_sub_half {g : ℝ} {n : ℕ} (hn : (n : ℝ) < g - 1 / 2) :
    n ≤ morseBoundCount g := by
  have hg : 1 / 2 ≤ g := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  exact (le_morseBoundCount_iff hg n).mpr hn.le

/-- Any strict bound-state index `n < morseBoundCount g` satisfies `(n : ℝ) < g - 1 / 2`. -/
theorem lt_sub_half_of_lt_morseBoundCount {g : ℝ} {n : ℕ} (hn : n < morseBoundCount g) :
    (n : ℝ) < g - 1 / 2 := by
  have hpos : 0 < morseBoundCount g := Nat.zero_lt_of_lt hn
  have hg : 1 / 2 ≤ g := by
    by_contra hlt; rw [not_le] at hlt
    rw [morseBoundCount_eq_zero_of_lt_half hlt] at hpos; exact Nat.lt_irrefl 0 hpos
  have hle : (n + 1 : ℝ) ≤ g - 1 / 2 := by
    exact_mod_cast (le_morseBoundCount_iff hg (n + 1)).mp hn
  linarith

/-- Momentum-space Morse wavefunction expressed in terms of the ground state and the symmetric
Koepf--Masjed-Jamei rational function `kmjRational`. -/
theorem morseMomPsi_eq_kmjRational (g κ : ℂ) (n : ℕ) (p : ℂ) :
    morseMomPsi g κ n p =
      κ * morseGroundMomPsi g p * kmjRational n (Complex.I * p) (g - 1 / 2) (g - 1 / 2) := by
  rw [morseMomPsi_apply, morseRationalR_eq_kmjRational]

/-! ### 2. Finite KMJ Biorthogonality -/

private lemma ascPochhammer_eval_succ_left_complex (n : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval z = z * (ascPochhammer ℂ n).eval (z + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_add_nat_complex (m n : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (m + n)).eval z =
      (ascPochhammer ℂ m).eval z * (ascPochhammer ℂ n).eval (z + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero_complex {c : ℂ} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩; exact hc k hk (by linear_combination hkc)

private lemma one_sub_add_ne_zero_of_lt_re {w : ℂ} {M : ℕ} (hM : (M : ℝ) < w.re)
    {j : ℕ} (hj : j ≤ M) {r : ℕ} (hr : r < j) : 1 - w + (r : ℂ) ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re,
    Complex.zero_re] at hre
  have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.succ_le_of_lt hr) hj
  push_cast at hr1; linarith

private lemma one_sub_add_nat_add_ne_zero {w : ℂ} {n m l : ℕ}
    (hnm : ((n + m : ℕ) : ℝ) < w.re) (hl : l ≤ m) {k : ℕ} (hk : k < n) :
    (1 - w + (l : ℂ)) + (k : ℂ) ≠ 0 := by
  rw [add_assoc, show (l : ℂ) + (k : ℂ) = ((k + l : ℕ) : ℂ) by push_cast; ring]
  exact one_sub_add_ne_zero_of_lt_re hnm le_rfl (Nat.add_lt_add_of_lt_of_le hk hl)

private lemma kmj_integrand_eq_sum (a b : ℂ) (n m : ℕ) (x : ℝ) :
    Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
        kmjRational n (Complex.I * (x : ℂ)) a b * kmjRational m (-Complex.I * (x : ℂ)) b a =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        (((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval ((n : ℂ) - a - b) /
              (k ! : ℂ) * (1 / 2 : ℂ) ^ k) *
            ((ascPochhammer ℂ l).eval (-(m : ℂ)) * (ascPochhammer ℂ l).eval ((m : ℂ) - b - a) /
              (l ! : ℂ) * (1 / 2 : ℂ) ^ l)) *
          (Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) /
            ((ascPochhammer ℂ k).eval (1 - a - (x : ℂ) * Complex.I) *
              (ascPochhammer ℂ l).eval (1 - b + (x : ℂ) * Complex.I))) := by
  rw [kmjRational_eq_sum n, kmjRational_eq_sum m, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show 1 - a - Complex.I * (x : ℂ) = 1 - a - (x : ℂ) * Complex.I by ring,
    show 1 - b - -Complex.I * (x : ℂ) = 1 - b + (x : ℂ) * Complex.I by ring]
  ring

/-- Lebesgue integrability of the Koepf--Masjed-Jamei biorthogonality integrand along the
real line whenever `(n : ℝ) < a.re` and `(m : ℝ) < b.re`. -/
theorem integrable_kmj_product {a b : ℂ} {n m : ℕ}
    (hn : (n : ℝ) < a.re) (hm : (m : ℝ) < b.re) :
    Integrable (fun x : ℝ ↦
      Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
        kmjRational n (Complex.I * (x : ℂ)) a b *
        kmjRational m (-Complex.I * (x : ℂ)) b a) := by
  simp_rw [kmj_integrand_eq_sum a b n m]
  refine MeasureTheory.integrable_finsetSum _ fun k hk ↦
    MeasureTheory.integrable_finsetSum _ fun l hl ↦ ?_
  exact (Complex.integrable_Gamma_mul_Gamma_div_ascPochhammer
    (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)) hn)
    (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)) hm)).const_mul _

private lemma gamma_div_poch_zero {w : ℂ} {M j : ℕ} (hM : (M : ℝ) < w.re) (hj : j ≤ M) :
    Complex.Gamma w / (ascPochhammer ℂ j).eval (1 - w) =
      (-1 : ℂ) ^ j * Complex.Gamma (w - (j : ℂ)) := by
  have hne : ∀ r < j, w + 0 - (r + 1 : ℕ) ≠ 0 := fun r hr h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.zero_re, Complex.natCast_re] at hre
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.succ_le_of_lt hr) hj
    push_cast at hre hr1; linarith
  simpa only [add_zero, sub_zero] using
    Complex.Gamma_div_ascPochhammer_one_sub (a := w) (z := 0) hne

private lemma half_pow_mul_div_two_cpow (w : ℂ) (k l : ℕ) :
    (1 / 2 : ℂ) ^ k * (1 / 2 : ℂ) ^ l / (2 : ℂ) ^ (w - (k : ℂ) - (l : ℂ)) =
      ((2 : ℂ) ^ w)⁻¹ := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hcpow : (2 : ℂ) ^ (w - (k : ℂ) - (l : ℂ)) =
      (2 : ℂ) ^ w / ((2 : ℂ) ^ k * (2 : ℂ) ^ l) := by
    rw [show w - (k : ℂ) - (l : ℂ) = w - ((k : ℂ) + (l : ℂ)) by ring,
      Complex.cpow_sub _ _ h2, Complex.cpow_add _ _ h2, Complex.cpow_natCast, Complex.cpow_natCast]
  have h2w : (2 : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2)
  rw [hcpow, one_div, inv_pow, inv_pow]
  field_simp [pow_ne_zero k h2, pow_ne_zero l h2, h2w]

private lemma kmj_integral_eq_sum {a b : ℂ} {n m : ℕ}
    (hn : (n : ℝ) < a.re) (hm : (m : ℝ) < b.re) :
    ∫ x : ℝ,
        Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
          kmjRational n (Complex.I * (x : ℂ)) a b *
          kmjRational m (-Complex.I * (x : ℂ)) b a =
      ((2 * Real.pi : ℂ) * Complex.Gamma (a + b) / (2 : ℂ) ^ (a + b)) *
        ∑ l ∈ Finset.range (m + 1),
          ((ascPochhammer ℂ l).eval (-(m : ℂ)) * (ascPochhammer ℂ l).eval ((m : ℂ) - a - b) /
              ((l ! : ℂ) * (ascPochhammer ℂ l).eval (1 - a - b))) *
            ((ascPochhammer ℂ n).eval (1 + (l : ℂ) - n) /
              (ascPochhammer ℂ n).eval (1 - a - b + l)) := by
  have hre_ab : ((n + m : ℕ) : ℝ) < (a + b).re := by push_cast; rw [Complex.add_re]; linarith
  simp_rw [kmj_integrand_eq_sum a b n m]
  rw [MeasureTheory.integral_finsetSum _ fun k hk ↦ MeasureTheory.integrable_finsetSum _ fun l hl ↦
    (Complex.integrable_Gamma_mul_Gamma_div_ascPochhammer
      (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)) hn)
      (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)) hm)).const_mul _]
  trans ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
      ((2 * Real.pi : ℂ) * Complex.Gamma (a + b) / (2 : ℂ) ^ (a + b)) *
        (((ascPochhammer ℂ l).eval (-(m : ℂ)) * (ascPochhammer ℂ l).eval ((m : ℂ) - a - b) /
            ((l ! : ℂ) * (ascPochhammer ℂ l).eval (1 - a - b))) *
          (((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval ((n : ℂ) - a - b)) /
            ((k ! : ℂ) * (ascPochhammer ℂ k).eval (1 - a - b + l)) * (1 : ℂ) ^ k))
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hk_lt : (k : ℝ) < a.re := lt_of_le_of_lt (by exact_mod_cast hk_le) hn
    rw [MeasureTheory.integral_finsetSum _ fun l hl ↦
      (Complex.integrable_Gamma_mul_Gamma_div_ascPochhammer hk_lt
        (lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)) hm)).const_mul _]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have hl_lt : (l : ℝ) < b.re := lt_of_le_of_lt (by exact_mod_cast hl_le) hm
    rw [MeasureTheory.integral_const_mul,
      Complex.integral_Gamma_mul_Gamma_div_ascPochhammer hk_lt hl_lt]
    have hkl_le : k + l ≤ n + m := add_le_add hk_le hl_le
    have hgamma_mul :
        (-1 : ℂ) ^ (k + l) * Complex.Gamma (a + b - (k : ℂ) - (l : ℂ)) =
          Complex.Gamma (a + b) / (ascPochhammer ℂ (k + l)).eval (1 - a - b) := by
      have hg := gamma_div_poch_zero hre_ab hkl_le
      rw [show (1 : ℂ) - (a + b) = 1 - a - b by ring,
        show a + b - ((k + l : ℕ) : ℂ) = a + b - (k : ℂ) - (l : ℂ) by push_cast; ring] at hg
      exact hg.symm
    have hpoch_ne : (ascPochhammer ℂ (k + l)).eval (1 - a - b) ≠ 0 :=
      ascPochhammer_eval_ne_zero_complex fun r hr ↦ by
        rw [show (1 : ℂ) - a - b + (r : ℂ) = 1 - (a + b) + (r : ℂ) by ring]
        exact one_sub_add_ne_zero_of_lt_re hre_ab hkl_le hr
    have hpoch_split : (ascPochhammer ℂ (k + l)).eval (1 - a - b) =
        (ascPochhammer ℂ l).eval (1 - a - b) * (ascPochhammer ℂ k).eval (1 - a - b + l) := by
      rw [add_comm k l, ascPochhammer_eval_add_nat_complex]
    have hpoch_l_ne : (ascPochhammer ℂ l).eval (1 - a - b) ≠ 0 :=
      fun h0 ↦ hpoch_ne (by rw [hpoch_split, h0, zero_mul])
    have hpoch_kl_ne : (ascPochhammer ℂ k).eval (1 - a - b + l) ≠ 0 :=
      fun h0 ↦ hpoch_ne (by rw [hpoch_split, h0, mul_zero])
    have h2w : (2 : ℂ) ^ (a + b) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    rw [show (m : ℂ) - b - a = (m : ℂ) - a - b by ring]
    trans (2 * Real.pi : ℂ) *
        ((-1 : ℂ) ^ (k + l) * Complex.Gamma (a + b - (k : ℂ) - (l : ℂ))) *
        ((1 / 2 : ℂ) ^ k * (1 / 2 : ℂ) ^ l / (2 : ℂ) ^ (a + b - (k : ℂ) - (l : ℂ))) *
        (((ascPochhammer ℂ l).eval (-(m : ℂ)) * (ascPochhammer ℂ l).eval ((m : ℂ) - a - b) /
            (l ! : ℂ)) *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval ((n : ℂ) - a - b) /
            (k ! : ℂ)))
    · ring
    · rw [hgamma_mul, half_pow_mul_div_two_cpow, hpoch_split]
      simp only [one_pow, mul_one]
      field_simp [hpoch_l_ne, hpoch_kl_ne, h2w,
        Nat.cast_ne_zero.mpr k.factorial_ne_zero, Nat.cast_ne_zero.mpr l.factorial_ne_zero]
  · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [← Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer,
      ordinaryHypergeometric_neg_natCast_one n ((n : ℂ) - a - b) (fun k hk ↦ by
        rw [show (1 : ℂ) - a - b + (l : ℂ) + (k : ℂ) = (1 - (a + b) + (l : ℂ)) + (k : ℂ) by
          ring]
        exact one_sub_add_nat_add_ne_zero hre_ab hl_le hk),
      show 1 - a - b + (l : ℂ) - ((n : ℂ) - a - b) = 1 + (l : ℂ) - n by ring]

private lemma kmj_inner_eq_zero_of_lt {n l : ℕ} (hl : l < n) :
    (ascPochhammer ℂ n).eval (1 + (l : ℂ) - n) = 0 := by
  rw [show 1 + (l : ℂ) - (n : ℂ) = -((n - (l + 1) : ℕ) : ℂ) by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hl)]; push_cast; ring]
  exact ascPochhammer_eval_neg_natCast_of_lt (by omega)

private lemma kmj_integral_eq_zero_of_lt {a b : ℂ} {n m : ℕ}
    (hn : (n : ℝ) < a.re) (hm : (m : ℝ) < b.re) (hmn : m < n) :
    ∫ x : ℝ,
        Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
          kmjRational n (Complex.I * (x : ℂ)) a b *
          kmjRational m (-Complex.I * (x : ℂ)) b a = 0 := by
  rw [kmj_integral_eq_sum hn hm, Finset.sum_eq_zero fun l hl ↦ ?_, mul_zero]
  rw [kmj_inner_eq_zero_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hl)) hmn),
    zero_div, mul_zero]

/-- Finite Koepf--Masjed-Jamei biorthogonality: when `(n : ℝ) < a.re`, `(m : ℝ) < b.re`, and
`n ≠ m`, the weighted vertical-line integral of `kmjRational n (I * x) a b` and
`kmjRational m (-I * x) b a` vanishes. -/
theorem kmjRational_biorthogonal {a b : ℂ} {n m : ℕ}
    (hn : (n : ℝ) < a.re) (hm : (m : ℝ) < b.re) (hnm : n ≠ m) :
    ∫ x : ℝ,
        Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
          kmjRational n (Complex.I * (x : ℂ)) a b *
          kmjRational m (-Complex.I * (x : ℂ)) b a = 0 := by
  rcases lt_trichotomy m n with hmn | rfl | hlt
  · exact kmj_integral_eq_zero_of_lt hn hm hmn
  · exact absurd rfl hnm
  · rw [← MeasureTheory.integral_neg_eq_self]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      (kmj_integral_eq_zero_of_lt hm hn hlt)
    push_cast
    simp only [mul_neg, neg_mul, sub_neg_eq_add, neg_neg, ← sub_eq_add_neg]
    ring

/-- Exact squared-norm evaluation for the Koepf--Masjed-Jamei rational functions when `m = n`,
`(n : ℝ) < a.re`, and `(n : ℝ) < b.re`. -/
theorem kmjRational_normSq {a b : ℂ} {n : ℕ}
    (hn : (n : ℝ) < a.re) (hb : (n : ℝ) < b.re) :
    ∫ x : ℝ,
        Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
          kmjRational n (Complex.I * (x : ℂ)) a b *
          kmjRational n (-Complex.I * (x : ℂ)) b a =
      (2 * Real.pi : ℂ) * (n ! : ℂ) * Complex.Gamma (a + b - (n : ℂ) + 1) /
        ((2 : ℂ) ^ (a + b) * (a + b - 2 * (n : ℂ))) := by
  rw [kmj_integral_eq_sum hn hb, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun l hl ↦ by
      rw [kmj_inner_eq_zero_of_lt (mem_range.mp hl), zero_div, mul_zero]),
    zero_add, show (1 : ℂ) + (n : ℂ) - n = 1 by ring, ascPochhammer_eval_one]
  have hre_2n : ((n + n : ℕ) : ℝ) < (a + b).re := by push_cast; rw [Complex.add_re]; linarith
  have hneg_n : (ascPochhammer ℂ n).eval (-(n : ℂ)) = (-1 : ℂ) ^ n * (n ! : ℂ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℂ (n : ℂ) n,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  have hshift_poch : ((n : ℂ) - a - b) * (ascPochhammer ℂ n).eval (1 - a - b + n) =
      (ascPochhammer ℂ n).eval ((n : ℂ) - a - b) * (2 * (n : ℂ) - a - b) := by
    have h1 := ascPochhammer_eval_succ_left_complex n ((n : ℂ) - a - b)
    have h2 := ascPochhammer_succ_eval n ((n : ℂ) - a - b)
    rw [show ((n : ℂ) - a - b) + 1 = 1 - a - b + n by ring] at h1
    rw [show ((n : ℂ) - a - b) + (n : ℂ) = 2 * (n : ℂ) - a - b by ring] at h2
    exact h1.symm.trans h2
  have hgamma_sub := gamma_div_poch_zero hre_2n (Nat.le_add_left n n)
  rw [show (1 : ℂ) - (a + b) = 1 - a - b by ring] at hgamma_sub
  have habn_ne : a + b - (n : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hgamma_succ := Complex.Gamma_add_one _ habn_ne
  have hpoch_1 : (ascPochhammer ℂ n).eval (1 - a - b) ≠ 0 :=
    ascPochhammer_eval_ne_zero_complex fun r hr ↦ by
      rw [show (1 : ℂ) - a - b + (r : ℂ) = 1 - (a + b) + (r : ℂ) by ring]
      exact one_sub_add_ne_zero_of_lt_re hre_2n (Nat.le_add_left n n) hr
  have hpoch_2 : (ascPochhammer ℂ n).eval (1 - a - b + n) ≠ 0 :=
    ascPochhammer_eval_ne_zero_complex fun k hk ↦ by
      rw [show (1 : ℂ) - a - b + (n : ℂ) + (k : ℂ) = (1 - (a + b) + (n : ℂ)) + (k : ℂ) by ring]
      exact one_sub_add_nat_add_ne_zero hre_2n le_rfl hk
  have hab2n_ne : a + b - 2 * (n : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  have h2w : (2 : ℂ) ^ (a + b) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hgam_eq : Complex.Gamma (a + b) =
      (-1 : ℂ) ^ n * Complex.Gamma (a + b - (n : ℂ)) * (ascPochhammer ℂ n).eval (1 - a - b) := by
    rw [← hgamma_sub, div_mul_cancel₀ _ hpoch_1]
  have hpoch_eq : (ascPochhammer ℂ n).eval ((n : ℂ) - a - b) =
      (a + b - (n : ℂ)) * (ascPochhammer ℂ n).eval (1 - a - b + n) / (a + b - 2 * (n : ℂ)) := by
    rw [eq_div_iff hab2n_ne]; linear_combination hshift_poch
  trans (2 * Real.pi : ℂ) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (n ! : ℂ) *
      ((a + b - (n : ℂ)) * Complex.Gamma (a + b - (n : ℂ))) /
      ((2 : ℂ) ^ (a + b) * (a + b - 2 * (n : ℂ)))
  · rw [hneg_n, hgam_eq, hpoch_eq]; field_simp [hpoch_1, hpoch_2, hn_fac, h2w, hab2n_ne]
  · rw [show (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 by rw [← mul_pow]; simp, mul_one, ← hgamma_succ]

/-- Exact closed-form evaluation of the Koepf--Masjed-Jamei biorthogonality integral for all
`(n : ℝ) < a.re` and `(m : ℝ) < b.re`. -/
theorem kmjRational_integral_eq {a b : ℂ} {n m : ℕ}
    (hn : (n : ℝ) < a.re) (hm : (m : ℝ) < b.re) :
    ∫ x : ℝ,
        Complex.Gamma (a + (x : ℂ) * Complex.I) * Complex.Gamma (b - (x : ℂ) * Complex.I) *
          kmjRational n (Complex.I * (x : ℂ)) a b *
          kmjRational m (-Complex.I * (x : ℂ)) b a =
      if n = m then
        (2 * Real.pi : ℂ) * (n ! : ℂ) * Complex.Gamma (a + b - (n : ℂ) + 1) /
          ((2 : ℂ) ^ (a + b) * (a + b - 2 * (n : ℂ)))
      else 0 := by
  by_cases hnm : n = m
  · subst hnm; simp only [↓reduceIte]; exact kmjRational_normSq hn hm
  · simp only [hnm, ↓reduceIte]; exact kmjRational_biorthogonal hn hm hnm

/-! ### 3. Conjugation Symmetry and Physical Orthogonality -/

private lemma conj_ascPochhammer_eval (k : ℕ) (z : ℂ) :
    starRingEnd ℂ ((ascPochhammer ℂ k).eval z) =
      (ascPochhammer ℂ k).eval (starRingEnd ℂ z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, map_mul, ih, map_add, map_natCast]

/-- Conjugation symmetry on the real momentum axis: for `g p : ℝ`,
`starRingEnd ℂ (morseRationalR (g : ℂ) n (p : ℂ)) = morseRationalR (g : ℂ) n (-(p : ℂ))`. -/
theorem conj_morseRationalR_real (g : ℝ) (n : ℕ) (p : ℝ) :
    starRingEnd ℂ (morseRationalR (g : ℂ) n (p : ℂ)) =
      morseRationalR (g : ℂ) n (-(p : ℂ)) := by
  rw [morseRationalR_eq_sum_chiBasis, morseRationalR_eq_sum_chiBasis, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hA : starRingEnd ℂ (morseCoeffA (g : ℂ) n k) = morseCoeffA (g : ℂ) n k := by
    simp only [morseCoeffA_apply, map_mul, map_div₀, map_pow, map_natCast, map_one, map_ofNat,
      conj_ascPochhammer_eval, map_neg, map_add, map_sub, Complex.conj_ofReal]
  have hchi : starRingEnd ℂ (chiBasis (g : ℂ) k (p : ℂ)) = chiBasis (g : ℂ) k (-(p : ℂ)) := by
    simp only [chiBasis_apply, map_inv₀, conj_ascPochhammer_eval, map_add, map_sub, map_mul,
      map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
    congr 2; ring
  rw [map_mul, hA, hchi]

/-- Identification of the Morse orthogonality weight with the squared modulus of the ground-state
momentum wavefunction: `morseWeight g p = ‖morseGroundMomPsi (g : ℂ) (p : ℂ)‖ ^ 2` for `0 < g`.
-/
theorem morseWeight_eq_normSq_morseGroundMomPsi {g : ℝ} (hg : 0 < g) (p : ℝ) :
    morseWeight g p = ‖morseGroundMomPsi (g : ℂ) (p : ℂ)‖ ^ 2 := by
  rw [morseWeight_apply, morseGroundMomPsi_apply, norm_mul, mul_pow]
  have hnorm : ‖(g : ℂ) ^ (-Complex.I * (p : ℂ))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hg, show (-Complex.I * (p : ℂ)).re = 0 by simp,
      Real.rpow_zero]
  rw [hnorm, one_pow, one_mul]

/-- Squared $L^2(\mathbb{R})$ norm constant $h_n$ of the rational factor $R_n(p)$ with respect to
the Morse weight `morseWeight g`. -/
@[nolint defsWithUnderscore]
def morseNormSq (g : ℝ) (n : ℕ) : ℝ :=
  2 * Real.pi * (n ! : ℝ) * Real.Gamma (2 * g - 1 - (n : ℝ) + 1) /
    ((2 : ℝ) ^ (2 * g - 1) * (2 * g - 1 - 2 * (n : ℝ)))

/-- Function-level unfolding of `morseNormSq`. -/
theorem morseNormSq_def :
    morseNormSq = fun (g : ℝ) (n : ℕ) ↦
      2 * Real.pi * (n ! : ℝ) * Real.Gamma (2 * g - 1 - (n : ℝ) + 1) /
        ((2 : ℝ) ^ (2 * g - 1) * (2 * g - 1 - 2 * (n : ℝ))) := by rfl

/-- Pointwise evaluation formula for `morseNormSq`. -/
@[simp]
theorem morseNormSq_apply (g : ℝ) (n : ℕ) :
    morseNormSq g n =
      2 * Real.pi * (n ! : ℝ) * Real.Gamma (2 * g - 1 - (n : ℝ) + 1) /
        ((2 : ℝ) ^ (2 * g - 1) * (2 * g - 1 - 2 * (n : ℝ))) := by rfl

/-- Strict positivity of the norm-squared constant `morseNormSq g n` for every bound-state index
`(n : ℝ) < g - 1 / 2`. -/
theorem morseNormSq_pos {g : ℝ} {n : ℕ} (hn : (n : ℝ) < g - 1 / 2) : 0 < morseNormSq g n := by
  rw [morseNormSq_apply]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden1 : 0 < 2 * g - 1 - 2 * (n : ℝ) := by linarith
  have hgamma : 0 < Real.Gamma (2 * g - 1 - (n : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma morse_integrand_eq_kmj (g : ℝ) (n m : ℕ) (p : ℝ) :
    (morseWeight g p : ℂ) * morseRationalR (g : ℂ) n (p : ℂ) *
        starRingEnd ℂ (morseRationalR (g : ℂ) m (p : ℂ)) =
      Complex.Gamma (((g : ℂ) - 1 / 2) + (p : ℂ) * Complex.I) *
        Complex.Gamma (((g : ℂ) - 1 / 2) - (p : ℂ) * Complex.I) *
        kmjRational n (Complex.I * (p : ℂ)) ((g : ℂ) - 1 / 2) ((g : ℂ) - 1 / 2) *
        kmjRational m (-Complex.I * (p : ℂ)) ((g : ℂ) - 1 / 2) ((g : ℂ) - 1 / 2) := by
  have hconj_gamma : (g : ℂ) - 1 / 2 - (p : ℂ) * Complex.I =
      starRingEnd ℂ ((g : ℂ) - 1 / 2 + Complex.I * (p : ℂ)) := by apply Complex.ext <;> simp
  have hw : (morseWeight g p : ℂ) = Complex.Gamma (((g : ℂ) - 1 / 2) + (p : ℂ) * Complex.I) *
      Complex.Gamma (((g : ℂ) - 1 / 2) - (p : ℂ) * Complex.I) := by
    rw [morseWeight_apply, hconj_gamma, Complex.Gamma_conj,
      show (g : ℂ) - 1 / 2 + (p : ℂ) * Complex.I = (g : ℂ) - 1 / 2 + Complex.I * (p : ℂ) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hw, morseRationalR_eq_kmjRational, conj_morseRationalR_real, morseRationalR_eq_kmjRational,
    show Complex.I * -(p : ℂ) = -Complex.I * (p : ℂ) by ring]

/-- Weighted Lebesgue integrability of `p ↦ w(p) * R_n(p) * conj (R_m(p))` on `ℝ` whenever
`(n : ℝ) < g - 1 / 2` and `(m : ℝ) < g - 1 / 2`. -/
theorem morseRationalR_integrable {g : ℝ} {n m : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (hm : (m : ℝ) < g - 1 / 2) :
    Integrable (fun p : ℝ ↦
      (morseWeight g p : ℂ) * morseRationalR (g : ℂ) n (p : ℂ) *
        starRingEnd ℂ (morseRationalR (g : ℂ) m (p : ℂ))) := by
  simp_rw [morse_integrand_eq_kmj g n m]
  exact integrable_kmj_product (by simpa using hn) (by simpa using hm)

private lemma ofReal_morseNormSq (g : ℝ) (n : ℕ) :
    (morseNormSq g n : ℂ) =
      (2 * Real.pi : ℂ) * (n ! : ℂ) *
          Complex.Gamma (((g : ℂ) - 1 / 2) + ((g : ℂ) - 1 / 2) - (n : ℂ) + 1) /
        ((2 : ℂ) ^ (((g : ℂ) - 1 / 2) + ((g : ℂ) - 1 / 2)) *
          (((g : ℂ) - 1 / 2) + ((g : ℂ) - 1 / 2) - 2 * (n : ℂ))) := by
  rw [morseNormSq_apply,
    show ((g : ℂ) - 1 / 2) + ((g : ℂ) - 1 / 2) - (n : ℂ) + 1 =
      ((2 * g - 1 - (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((g : ℂ) - 1 / 2) + ((g : ℂ) - 1 / 2) = ((2 * g - 1 : ℝ) : ℂ) by push_cast; ring,
    show ((2 * g - 1 : ℝ) : ℂ) - 2 * (n : ℂ) =
      ((2 * g - 1 - 2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_cpow zero_le_two]
  push_cast; rfl

/-- Physical orthogonality of the rational factors `morseRationalR` on the real momentum axis
with respect to `morseWeight g` for `(n : ℝ) < g - 1 / 2` and `(m : ℝ) < g - 1 / 2`. -/
theorem morseRationalR_orthogonal {g : ℝ} {n m : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (hm : (m : ℝ) < g - 1 / 2) :
    ∫ p : ℝ,
        (morseWeight g p : ℂ) * morseRationalR (g : ℂ) n (p : ℂ) *
          starRingEnd ℂ (morseRationalR (g : ℂ) m (p : ℂ)) =
      if n = m then (morseNormSq g n : ℂ) else 0 := by
  simp_rw [morse_integrand_eq_kmj g n m]
  rw [kmjRational_integral_eq (by simpa using hn) (by simpa using hm)]
  split_ifs
  · exact (ofReal_morseNormSq g n).symm
  · rfl

private lemma morseMomPsi_conj_mul_eq (g : ℝ) (hg : 0 < g) (κ₁ κ₂ : ℂ) (n m : ℕ) (p : ℝ) :
    starRingEnd ℂ (morseMomPsi (g : ℂ) κ₂ m (p : ℂ)) * morseMomPsi (g : ℂ) κ₁ n (p : ℂ) =
      (starRingEnd ℂ κ₂ * κ₁) *
        ((morseWeight g p : ℂ) * morseRationalR (g : ℂ) n (p : ℂ) *
          starRingEnd ℂ (morseRationalR (g : ℂ) m (p : ℂ))) := by
  rw [morseMomPsi_apply, morseMomPsi_apply, map_mul, map_mul]
  have hground :
      starRingEnd ℂ (morseGroundMomPsi (g : ℂ) (p : ℂ)) * morseGroundMomPsi (g : ℂ) (p : ℂ) =
        (morseWeight g p : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← morseWeight_eq_normSq_morseGroundMomPsi hg p]
  rw [← hground]; ring

/-- Lebesgue integrability of the momentum-space bound-state inner-product integrand
`p ↦ starRingEnd ℂ (morseMomPsi g κ₂ m p) * morseMomPsi g κ₁ n p` for `0 < g`,
`(n : ℝ) < g - 1 / 2`, and `(m : ℝ) < g - 1 / 2`. -/
theorem morseMomPsi_integrable {g : ℝ} (hg : 0 < g) (κ₁ κ₂ : ℂ) {n m : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (hm : (m : ℝ) < g - 1 / 2) :
    Integrable (fun p : ℝ ↦
      starRingEnd ℂ (morseMomPsi (g : ℂ) κ₂ m (p : ℂ)) *
        morseMomPsi (g : ℂ) κ₁ n (p : ℂ)) := by
  simp_rw [morseMomPsi_conj_mul_eq g hg κ₁ κ₂ n m]
  exact (morseRationalR_integrable hn hm).const_mul _

/-- Orthonormality of the normalized momentum-space Morse wavefunctions `morseMomPsi` on `ℝ`
whenever `‖κ k‖ ^ 2 = (morseNormSq g k)⁻¹` for every bound-state index `(k : ℝ) < g - 1 / 2`. -/
theorem morseMomPsi_orthonormal {g : ℝ} (hg : 0 < g) {κ : ℕ → ℂ}
    (hκ : ∀ k : ℕ, (k : ℝ) < g - 1 / 2 → ‖κ k‖ ^ 2 = (morseNormSq g k)⁻¹)
    {n m : ℕ} (hn : (n : ℝ) < g - 1 / 2) (hm : (m : ℝ) < g - 1 / 2) :
    ∫ p : ℝ,
        starRingEnd ℂ (morseMomPsi (g : ℂ) (κ m) m (p : ℂ)) *
          morseMomPsi (g : ℂ) (κ n) n (p : ℂ) =
      if m = n then 1 else 0 := by
  simp_rw [morseMomPsi_conj_mul_eq g hg (κ n) (κ m) n m]
  rw [MeasureTheory.integral_const_mul, morseRationalR_orthogonal hn hm]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hnorm : starRingEnd ℂ (κ m) * κ m = ((morseNormSq g m)⁻¹ : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, hκ m hm, Complex.ofReal_inv]
    rw [hnorm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (morseNormSq_pos hm).ne')]
  · simp only [hmn, Ne.symm hmn, ↓reduceIte, mul_zero]

/-- Physical realization of the symmetric Koepf--Masjed-Jamei finite orthogonal rational
functions by the momentum-space Morse bound states (`n, m ≤ morseBoundCount g` with strict
bound-state indices `(n : ℝ) < g - 1 / 2` and `(m : ℝ) < g - 1 / 2`). -/
theorem morseBoundState_kmj_realization {g : ℝ} {n m : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (hm : (m : ℝ) < g - 1 / 2) :
    n ≤ morseBoundCount g ∧ m ≤ morseBoundCount g ∧
      (∀ p : ℂ, morseRationalR (g : ℂ) n p =
        kmjRational n (Complex.I * p) ((g : ℂ) - 1 / 2) ((g : ℂ) - 1 / 2)) ∧
      ∫ p : ℝ, (morseWeight g p : ℂ) * morseRationalR (g : ℂ) n (p : ℂ) *
          starRingEnd ℂ (morseRationalR (g : ℂ) m (p : ℂ)) =
        if n = m then (morseNormSq g n : ℂ) else 0 :=
  ⟨le_morseBoundCount_of_lt_sub_half hn, le_morseBoundCount_of_lt_sub_half hm,
    fun p ↦ morseRationalR_eq_kmjRational (g : ℂ) n p, morseRationalR_orthogonal hn hm⟩

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Canonical real normalization yields orthonormal momentum-space wavefunctions for all `1 / 2 < g`
and bound-state indices `(n : ℝ), (m : ℝ) < g - 1 / 2`. -/
theorem morseMomPsi_canonical_orthonormal {g : ℝ} (hg : 1 / 2 < g) {n m : ℕ}
    (hn : (n : ℝ) < g - 1 / 2) (hm : (m : ℝ) < g - 1 / 2) :
    ∫ p : ℝ,
        starRingEnd ℂ
            (morseMomPsi (g : ℂ) ((Real.sqrt (morseNormSq g m))⁻¹ : ℂ) m (p : ℂ)) *
          morseMomPsi (g : ℂ) ((Real.sqrt (morseNormSq g n))⁻¹ : ℂ) n (p : ℂ) =
      if m = n then 1 else 0 := by
  refine morseMomPsi_orthonormal (κ := fun k ↦ ((Real.sqrt (morseNormSq g k))⁻¹ : ℂ))
    (by linarith) (fun k hk ↦ ?_) hn hm
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (morseNormSq_pos hk).le]

private lemma one_sub_exp_neg_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ 1 ∧ 1 - Real.exp (-t) ≤ t :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)),
    sub_le_self _ (Real.exp_pos _).le, by linarith [Real.add_one_le_exp (-t)]⟩

private lemma norm_one_sub_exp_neg_div_le {t : ℝ} (ht : 0 < t) :
    ‖((1 - Real.exp (-t)) / t : ℂ)‖ ≤ 1 ∧ ‖((1 - Real.exp (-t)) / t : ℂ)‖ ≤ t⁻¹ := by
  have hb := one_sub_exp_neg_bounds ht
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hb.1 ht.le)]
  exact ⟨(div_le_one ht).mpr hb.2.2,
    by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le) hb.2.1⟩

private lemma integrableOn_Ioi_of_rpow_bounds {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    {p q : ℝ} (hp : -1 < p) (hq : q < -1)
    (hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioi 0)))
    (h0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖F t‖ ≤ t ^ p)
    (h1 : ∀ t ∈ Set.Ioi (1 : ℝ), ‖F t‖ ≤ t ^ q) : IntegrableOn F (Set.Ioi 0) := by
  have hA : IntegrableOn F (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).1.mono'
      (hmeas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact h0 t ht)
  have hB : IntegrableOn F (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact h1 t ht)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hA.union hB

private lemma measurable_one_sub_exp_neg_div :
    Measurable (fun t : ℝ ↦ ((1 - Real.exp (-t)) / t : ℂ)) :=
  ((measurable_const : Measurable (fun _ : ℝ ↦ (1 : ℂ))).sub
    (Complex.measurable_ofReal.comp measurable_id.neg.exp)).div Complex.measurable_ofReal

private lemma mellinConvergent_one_sub_exp_neg_div :
    MellinConvergent (fun t : ℝ ↦ ((1 - Real.exp (-t)) / t : ℂ)) (1 / 4 : ℂ) := by
  refine integrableOn_Ioi_of_rpow_bounds (hp := show (-1 : ℝ) < -3 / 4 by norm_num)
    (hq := show (-7 / 4 : ℝ) < -1 by norm_num)
    ((Complex.measurable_ofReal.pow_const _).smul
      measurable_one_sub_exp_neg_div).aestronglyMeasurable
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
      show ((1 / 4 : ℂ) - 1).re = -3 / 4 by norm_num]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) (norm_one_sub_exp_neg_div_le ht.1).1
  · have ht0 : 0 < t := zero_lt_one.trans ht
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      show ((1 / 4 : ℂ) - 1).re = -3 / 4 by norm_num]
    exact (mul_le_mul_of_nonneg_left (norm_one_sub_exp_neg_div_le ht0).2
      (Real.rpow_nonneg ht0.le _)).trans_eq
      (by rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num)

private lemma memLp_two_mellinMeasure_one_sub_exp_neg_div :
    MemLp (fun t : ℝ ↦ ((1 - Real.exp (-t)) / t : ℂ)) 2 (mellinMeasure (1 / 4)) := by
  let f : ℝ → ℂ := fun t ↦ ((1 - Real.exp (-t)) / t : ℂ)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (1 / 4 - 1 / 2 : ℝ) • f t)
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const _).smul measurable_one_sub_exp_neg_div).aestronglyMeasurable
  rw [memLp_two_mellinMeasure_iff_rpow_smul, memLp_two_iff_integrable_sq_norm hmeas]
  refine integrableOn_Ioi_of_rpow_bounds (hp := show (-1 : ℝ) < -1 / 2 by norm_num)
    (hq := show (-5 / 2 : ℝ) < -1 by norm_num) (hmeas.norm.pow 2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ht.1.le]
    norm_num
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (by have := (norm_one_sub_exp_neg_div_le ht.1).1; nlinarith [norm_nonneg (f t)])
  · have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ht0.le]
    norm_num
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_exp_neg_div_le ht0).2 2)
      (Real.rpow_nonneg ht0.le _)).trans_eq
      (by rw [inv_pow, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
          congr 1; norm_num)

private lemma mellin_one_sub_exp_neg_div (y : ℝ) :
    mellin (fun t : ℝ ↦ ((1 - Real.exp (-t)) / t : ℂ)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I) =
      Complex.Gamma ((1 / 4 : ℂ) + (y : ℂ) * Complex.I) /
        ((3 / 4 : ℂ) - (y : ℂ) * Complex.I) := by
  let f : ℝ → ℂ := fun t ↦ ((1 - Real.exp (-t)) / t : ℂ)
  let s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I
  have hs1 : s - 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp [s] at this; norm_num at this
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) / (s - 1) * (1 - (Real.exp (-t) : ℂ))
  have hf_conv : MellinConvergent f s := MellinConvergent.of_re
    (by rw [show (s.re : ℂ) = 1 / 4 by simp [s]]; exact mellinConvergent_one_sub_exp_neg_div)
  have hg_conv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-t) : ℂ))
      (Set.Ioi 0) :=
    (Complex.GammaIntegral_convergent (by simp [s] : 0 < s.re)).congr_fun
      (fun t _ ↦ by simp [mul_comm]) measurableSet_Ioi
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← Set.insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt, hF0]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ (1 / 4 : ℝ) / ‖s - 1‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hb := one_sub_exp_neg_bounds ht
      have h1 : ‖1 - (Real.exp (-t) : ℂ)‖ ≤ t := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg hb.1]; exact hb.2.2
      have hrpow : t ^ (-3 / 4 : ℝ) * t = t ^ (1 / 4 : ℝ) := by
        conv_lhs => enter [2]; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; congr 1; norm_num
      dsimp only [F]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        show (s - 1).re = -3 / 4 by simp [s]; norm_num]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by rw [div_mul_eq_mul_div, hrpow])
    · simpa only [id_eq, ContinuousWithinAt, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0),
        zero_div] using ((continuous_id.continuousWithinAt (s := Set.Ioi (0 : ℝ))
          (x := 0)).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).div_const ‖s - 1‖
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F
      ((t : ℂ) ^ (s - 1) • f t + (s - 1)⁻¹ * ((t : ℂ) ^ (s - 1) * (Real.exp (-t) : ℂ))) t := by
    intro t (ht : 0 < t)
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) / (s - 1)) ((t : ℂ) ^ (s - 2)) t := by
      refine (((hasDerivAt_id (t : ℂ)).cpow_const
        (Complex.ofReal_mem_slitPlane.mpr ht)).comp_ofReal.div_const (s - 1)).congr_deriv ?_
      rw [id_eq, mul_one, mul_div_cancel_left₀ _ hs1, show s - 1 - 1 = s - 2 by ring]
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - (Real.exp (-x) : ℂ)) (Real.exp (-t) : ℂ) t := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
        (by simpa using (hasDerivAt_neg t).exp.const_sub 1 :
          HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t).ofReal_comp
    refine (hd1.mul hd2).congr_deriv ?_
    have hcpow : (t : ℂ) ^ (s - 2) = (t : ℂ) ^ (s - 1) / (t : ℂ) := by
      rw [show s - 2 = (s - 1) - 1 by ring,
        Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
    simp only [f, smul_eq_mul]; rw [hcpow]; ring
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ (-(3 / 4) : ℝ) / ‖s - 1‖) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hb := one_sub_exp_neg_bounds ht0
      have h1 : ‖1 - (Real.exp (-t) : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg hb.1]; exact hb.2.1
      dsimp only [F]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        show (s - 1).re = -(3 / 4) by simp [s]; norm_num]
      exact mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _)) h1
    · simpa only [zero_div] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).div_const ‖s - 1‖
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (hf_conv.add (hg_conv.const_mul (s - 1)⁻¹)) htop
  rw [hF0, sub_self, MeasureTheory.integral_add hf_conv (hg_conv.const_mul (s - 1)⁻¹),
    MeasureTheory.integral_const_mul] at hftc
  have hgamma : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * (Real.exp (-t) : ℂ)) =
      Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral (by simp [s] : 0 < s.re), Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
  rw [hgamma] at hftc
  change mellin f s + (s - 1)⁻¹ * Complex.Gamma s = 0 at hftc
  rw [eq_neg_of_add_eq_zero_left hftc,
    show (3 / 4 : ℂ) - (y : ℂ) * Complex.I = -(s - 1) by dsimp only [s]; ring,
    div_neg, div_eq_inv_mul]

/-- Sharpness witness for `kmjRational_biorthogonal` at `a = 1 / 4, b = 10, n = 1, m = 0`:
even though `0 < a.re`, `(m : ℝ) < b.re`, and `(n + m : ℝ) < (a + b).re`, violating `(n : ℝ) < a.re`
produces a convergent integral that evaluates to the nonzero value
`(37 * Real.pi / 4 : ℂ) * Complex.Gamma (37 / 4)`. -/
theorem kmjRational_biorthogonal_sharpness_quarter_ten :
    Integrable (fun x : ℝ ↦
      Complex.Gamma ((1 / 4 : ℂ) + (x : ℂ) * Complex.I) *
        Complex.Gamma ((10 : ℂ) - (x : ℂ) * Complex.I) *
        kmjRational 1 (Complex.I * (x : ℂ)) (1 / 4) 10 *
        kmjRational 0 (-Complex.I * (x : ℂ)) 10 (1 / 4)) ∧
      ∫ x : ℝ,
          Complex.Gamma ((1 / 4 : ℂ) + (x : ℂ) * Complex.I) *
            Complex.Gamma ((10 : ℂ) - (x : ℂ) * Complex.I) *
            kmjRational 1 (Complex.I * (x : ℂ)) (1 / 4) 10 *
            kmjRational 0 (-Complex.I * (x : ℂ)) 10 (1 / 4) =
        (37 * Real.pi / 4 : ℂ) * Complex.Gamma (37 / 4) ∧
      ∫ x : ℝ,
          Complex.Gamma ((1 / 4 : ℂ) + (x : ℂ) * Complex.I) *
            Complex.Gamma ((10 : ℂ) - (x : ℂ) * Complex.I) *
            kmjRational 1 (Complex.I * (x : ℂ)) (1 / 4) 10 *
            kmjRational 0 (-Complex.I * (x : ℂ)) 10 (1 / 4) ≠ 0 := by
  let f : ℝ → ℂ := fun t ↦ ((1 - Real.exp (-t)) / t : ℂ)
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  let K : ℝ → ℂ := fun x ↦
    Complex.Gamma ((1 / 4 : ℂ) + (x : ℂ) * Complex.I) *
      Complex.Gamma ((10 : ℂ) - (x : ℂ) * Complex.I)
  have hf1 : MellinConvergent f ((1 / 4 : ℝ) : ℂ) := by
    simpa [f] using mellinConvergent_one_sub_exp_neg_div
  have hf2 : MemLp f 2 (mellinMeasure (1 / 4)) := memLp_two_mellinMeasure_one_sub_exp_neg_div
  have hg1 : MellinConvergent g (((41 / 4 : ℂ).re : ℂ) - (1 / 4 : ℝ)) :=
    (Complex.GammaIntegral_convergent (by norm_num : (0 : ℝ) < (10 : ℂ).re)).congr_fun
      (fun t _ ↦ by dsimp only [g]; rw [smul_eq_mul, mul_comm]; congr 2; norm_num)
      measurableSet_Ioi
  have hg2 : MemLp g 2 (mellinMeasure ((41 / 4 : ℂ).re - (1 / 4 : ℝ))) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ t ^ (((41 / 4 : ℂ).re - (1 / 4 : ℝ)) - 1 / 2) • g t)
        (volume.restrict (Set.Ioi 0)) :=
      ((measurable_id.pow_const _).smul
        (Complex.measurable_ofReal.comp measurable_id.neg.exp)).aestronglyMeasurable
    rw [memLp_two_mellinMeasure_iff_rpow_smul, memLp_two_iff_integrable_sq_norm hmeas]
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 20) (r := 2)
      (by norm_num) two_pos).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ht.le, ← Real.exp_nat_mul]
    congr 2 <;> norm_num
  have hmellin_shift (x : ℝ) :
      mellin f ((1 / 4 : ℝ) + (x : ℂ) * Complex.I) *
          mellin g (41 / 4 - ((1 / 4 : ℝ) + (x : ℂ) * Complex.I)) =
        K x / ((3 / 4 : ℂ) - (x : ℂ) * Complex.I) := by
    have hg_eq : mellin g ((10 : ℂ) - (x : ℂ) * Complex.I) =
        Complex.Gamma ((10 : ℂ) - (x : ℂ) * Complex.I) := by
      rw [Complex.Gamma_eq_integral (by simp : (0 : ℝ) < ((10 : ℂ) - (x : ℂ) * Complex.I).re),
        Complex.GammaIntegral, mellin]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [g, smul_eq_mul, mul_comm]
    rw [show ((1 / 4 : ℝ) : ℂ) + (x : ℂ) * Complex.I = 1 / 4 + (x : ℂ) * Complex.I by norm_num,
      show (41 / 4 : ℂ) - (1 / 4 + (x : ℂ) * Complex.I) = 10 - (x : ℂ) * Complex.I by ring,
      mellin_one_sub_exp_neg_div x, hg_eq, div_mul_eq_mul_div]
  have hint_quot : Integrable (fun x : ℝ ↦ K x / ((3 / 4 : ℂ) - (x : ℂ) * Complex.I)) :=
    (integrable_mellin_mul_mellin_sub (w := 41 / 4) (σ := 1 / 4) hf1 hf2 hg1 hg2).congr
      (.of_forall hmellin_shift)
  have hparseval := integral_cpow_mul_eq_mellin_parseval (w := 41 / 4) (σ := 1 / 4) hf1 hf2 hg1 hg2
  have hlhs : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ ((41 / 4 : ℂ) - 1) * f t * g t) =
      Complex.Gamma (37 / 4 : ℂ) - Complex.Gamma (37 / 4 : ℂ) / (2 : ℂ) ^ (37 / 4 : ℂ) := by
    have heq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((41 / 4 : ℂ) - 1) * f t * g t)
        (fun t : ℝ ↦ (t : ℂ) ^ ((37 / 4 : ℂ) - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * (t : ℂ))) -
          (t : ℂ) ^ ((37 / 4 : ℂ) - 1) * Complex.exp (-(((2 : ℝ) : ℂ) * (t : ℂ))))
        (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      dsimp only [f, g]
      rw [show (41 / 4 : ℂ) - 1 = ((37 / 4 : ℂ) - 1) + 1 by ring,
        Complex.cpow_add _ _ htc, Complex.cpow_one]
      push_cast
      rw [show Complex.exp (-(2 * (t : ℂ))) = Complex.exp (-(t : ℂ)) * Complex.exp (-(t : ℂ)) by
        rw [← Complex.exp_add]; congr 1; ring, one_mul]
      field_simp [htc]
    have hc1 : IntegrableOn (fun t : ℝ ↦
        (t : ℂ) ^ ((37 / 4 : ℂ) - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * (t : ℂ)))) (Set.Ioi 0) :=
      (Complex.GammaIntegral_convergent (by norm_num : (0 : ℝ) < (37 / 4 : ℂ).re)).congr_fun
        (fun t _ ↦ by simp [mul_comm, Complex.ofReal_exp]) measurableSet_Ioi
    have hc2 : IntegrableOn (fun t : ℝ ↦
        (t : ℂ) ^ ((37 / 4 : ℂ) - 1) * Complex.exp (-(((2 : ℝ) : ℂ) * (t : ℂ)))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        (Complex.ofRealCLM.integrable_comp (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
          (a := 37 / 4) (r := 2) (by norm_num) two_pos))
        (fun t (ht : 0 < t) ↦ by
          rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_cpow ht.le,
            Complex.ofReal_exp, show ((37 / 4 - 1 : ℝ) : ℂ) = (37 / 4 : ℂ) - 1 by norm_num,
            show ((-(2 * t) : ℝ) : ℂ) = -(((2 : ℝ) : ℂ) * (t : ℂ)) by push_cast; ring])
        measurableSet_Ioi
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_sub hc1 hc2,
      Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (37 / 4 : ℂ)) (r := 1) (by norm_num) one_pos,
      Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (37 / 4 : ℂ)) (r := 2) (by norm_num) two_pos]
    have harg : (2 : ℂ).arg ≠ Real.pi := by
      rw [← Complex.ofReal_ofNat 2, Complex.arg_ofReal_of_nonneg zero_le_two]
      exact Real.pi_ne_zero.symm
    rw [Complex.ofReal_one, div_one, Complex.one_cpow, one_mul, one_div, Complex.ofReal_ofNat,
      Complex.inv_cpow _ _ harg, inv_mul_eq_div]
  have hrhs_val : ∫ x : ℝ, K x / ((3 / 4 : ℂ) - (x : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) *
        (Complex.Gamma (37 / 4 : ℂ) - Complex.Gamma (37 / 4 : ℂ) / (2 : ℂ) ^ (37 / 4 : ℂ)) := by
    simp_rw [← hmellin_shift]; rw [hlhs] at hparseval
    have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hparseval
    rwa [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul, eq_comm] at hmul
  have hbase_int : Integrable K := Complex.integrable_Gamma_add_I_mul_Gamma_sub_I
    (a := (1 / 4 : ℂ)) (b := (10 : ℂ)) (by norm_num) (by norm_num)
  have hbase_val : ∫ x : ℝ, K x =
      (2 * Real.pi : ℂ) * Complex.Gamma ((1 / 4 : ℂ) + 10) / (2 : ℂ) ^ ((1 / 4 : ℂ) + 10) :=
    Complex.integral_Gamma_add_I_mul_Gamma_sub_I (a := (1 / 4 : ℂ)) (b := (10 : ℂ))
      (by norm_num) (by norm_num)
  have heq_fn :
      (fun x : ℝ ↦ K x * kmjRational 1 (Complex.I * (x : ℂ)) (1 / 4) 10 *
          kmjRational 0 (-Complex.I * (x : ℂ)) 10 (1 / 4)) =
        fun x : ℝ ↦ K x + (37 / 8 : ℂ) * (K x / ((3 / 4 : ℂ) - (x : ℂ) * Complex.I)) := by
    ext x
    rw [kmjRational_eq_sum 1, kmjRational_eq_sum 0, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_one]
    simp [ascPochhammer_one, ascPochhammer_zero]; ring
  have hval_full :
      ∫ x : ℝ, K x * kmjRational 1 (Complex.I * (x : ℂ)) (1 / 4) 10 *
          kmjRational 0 (-Complex.I * (x : ℂ)) 10 (1 / 4) =
        (37 * Real.pi / 4 : ℂ) * Complex.Gamma (37 / 4) := by
    rw [heq_fn, MeasureTheory.integral_add hbase_int (hint_quot.const_mul _),
      MeasureTheory.integral_const_mul, hbase_val, hrhs_val,
      show (1 / 4 : ℂ) + 10 = (37 / 4 : ℂ) + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      show (37 / 4 : ℂ) + 1 = 1 + (37 / 4 : ℂ) by ring, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one]
    have h2p : (2 : ℂ) ^ (37 / 4 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    field_simp [h2p]; ring
  refine ⟨by rw [heq_fn]; exact hbase_int.add (hint_quot.const_mul _), hval_full, ?_⟩
  rw [hval_full]
  have hgam_ne : Complex.Gamma (37 / 4) ≠ 0 := by
    rw [show (37 / 4 : ℂ) = ((37 / 4 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (by norm_num)) hgam_ne

/-- Threshold sharpness for `morseRationalR_integrable`: at `g = 3 / 2`,
`1 ≤ morseBoundCount g`, yet `¬ ((1 : ℝ) < g - 1 / 2)`, and the weighted integrand fails to be
Lebesgue integrable on `ℝ`. -/
theorem not_integrable_morseRationalR_threshold :
    1 ≤ morseBoundCount (3 / 2) ∧ ¬ ((1 : ℝ) < 3 / 2 - 1 / 2) ∧
      ¬ Integrable (fun p : ℝ ↦
        (morseWeight (3 / 2) p : ℂ) * morseRationalR (3 / 2 : ℂ) 1 (p : ℂ) *
          starRingEnd ℂ (morseRationalR (3 / 2 : ℂ) 0 (p : ℂ))) := by
  refine ⟨by rw [le_morseBoundCount_iff (by norm_num)]; norm_num, by norm_num, fun hint ↦ ?_⟩
  have hbase := Complex.integrable_Gamma_add_I_mul_Gamma_sub_I (a := (1 : ℂ)) (b := (1 : ℂ))
    (by norm_num) (by norm_num)
  refine Complex.not_integrable_Gamma_one_mul_Gamma_one_div_ascPochhammer
    (((hint.sub hbase).const_mul (2 : ℂ)).congr (.of_forall fun p ↦ ?_))
  simp only [Pi.sub_apply]
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    morse_integrand_eq_kmj (3 / 2) 1 0 p,
    show ((3 / 2 : ℝ) : ℂ) - 1 / 2 = (1 : ℂ) by push_cast; norm_num,
    kmjRational_eq_sum 1, kmjRational_eq_sum 0]
  simp [Finset.sum_range_succ, ascPochhammer_one, ascPochhammer_zero, div_eq_mul_inv]
  ring

end

end Papers.arxiv_2606_24401
