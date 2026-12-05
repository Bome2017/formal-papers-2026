module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, Biswajyoti Saha,
   "Ramaswami Type translation formulae for the polylogarithm functions", arXiv:2601.02921,
   https://arxiv.org/abs/2601.02921, DOI: https://doi.org/10.1007/s11139-026-01436-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02921.Defs
public import Papers.arxiv_2601_02921.MobiusTranslations
public import Papers.arxiv_2601_02921.PolylogTranslations
public import Papers.arxiv_2601_02921.TangentNumbers

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Applications: Odd-Zeta Series, Bernoulli Recurrences, and Tangent Congruences

This module formalizes the number-theoretic and series applications of the polylogarithm
translation formulae in `arXiv:2601.02921` under standard Lean axioms:

* Alternating polylogarithm translation formulae at $z = -1$ for odd integers $k \ge 3$ across all
  $s \in \mathbb{C}$, and their finite truncations at negative integers $s = -2n$ and
  $s = 1 - 2n$.
* The odd-zeta series representation $-3/16 = \sum_{m \ge 1} \frac{m}{3^{2m+1}} \zeta(2m+1)
  (2^{2m-1} - 1)(2^{-2m} - 1)$ and the corollary that every rational number admits an
  odd-$\zeta$-series representation (and hence a $\zeta$-series representation).
* Recurrence relations for even-indexed Bernoulli numbers $B_{2n}$ at general odd $k \ge 3$ and
  specializations at $k = 3$ and $k = 5$.
* Integer recurrences for signed tangent numbers $t_n = (-1)^n T_n$, parity and non-divisibility
  by $3$, explicit congruences $T_n \bmod 3$ and $T_n \bmod 5$, and the base-$10$ last-digit
  congruence $T_n \equiv 6 \text{ or } 2 \pmod{10}$ for $n \ge 2$.

## Main declarations

* `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_neg_one_trans_even`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_neg_one_trans_even`,
  `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_neg_one_trans_odd`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_neg_one_trans_odd`: $z = -1$ translation
  formulae for odd $k \ge 3$.
* `Papers.arxiv_2601_02921.hasSum_odd_riemannZeta_three_sixteenths_complex`,
  `Papers.arxiv_2601_02921.tsum_odd_riemannZeta_three_sixteenths_complex`,
  `Papers.arxiv_2601_02921.hasSum_odd_riemannZeta_three_sixteenths`,
  `Papers.arxiv_2601_02921.tsum_odd_riemannZeta_three_sixteenths`,
  `Papers.arxiv_2601_02921.rat_hasOddZetaSeriesRep`,
  `Papers.arxiv_2601_02921.rat_hasZetaSeriesRep`: odd-$\zeta$ series for $-3/16$ and rational
  $\zeta$-series representations.
* `Papers.arxiv_2601_02921.polylogMeromorphic_neg_one_trans_even_neg_two_mul`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_neg_one_trans_odd_sub_two_mul`: truncated
  translations at $s = -2n$ and $s = 1 - 2n$.
* `Papers.arxiv_2601_02921.bernoulli_even_recurrence_first`,
  `Papers.arxiv_2601_02921.bernoulli_even_recurrence_second`,
  `Papers.arxiv_2601_02921.bernoulli_even_recurrence_three_first`,
  `Papers.arxiv_2601_02921.bernoulli_even_recurrence_three_second`,
  `Papers.arxiv_2601_02921.bernoulli_even_recurrence_five`: Bernoulli number recurrences.
* `Papers.arxiv_2601_02921.signedTangentNumber_recurrence_three`,
  `Papers.arxiv_2601_02921.tangentNumber_even`,
  `Papers.arxiv_2601_02921.tangentNumber_mod_three`,
  `Papers.arxiv_2601_02921.not_three_dvd_tangentNumber`,
  `Papers.arxiv_2601_02921.signedTangentNumber_recurrence_five`,
  `Papers.arxiv_2601_02921.tangentNumber_mod_five`,
  `Papers.arxiv_2601_02921.tangentNumber_mod_ten`,
  `Papers.arxiv_2601_02921.tangentNumber_natAbs_mod_ten`: tangent number recurrences and
  congruences modulo $2$, $3$, $5$, and $10$.

## Source correspondence

* `Ramaswami-type-submission.tex` (`arXiv:2601.02921`):
  - Odd-$\zeta$ series `\eqref{zeta-series}` and rational $\zeta$-series representations
    (Section 1 and Remark 3): `hasSum_odd_riemannZeta_three_sixteenths_complex`,
    `tsum_odd_riemannZeta_three_sixteenths_complex`, `hasSum_odd_riemannZeta_three_sixteenths`,
    `tsum_odd_riemannZeta_three_sixteenths`, `rat_hasOddZetaSeriesRep`, `rat_hasZetaSeriesRep`.
  - Alternating translation formulae `\eqref{trans-1}` and `\eqref{trans-2}`:
    `{hasSum_,}polylogMeromorphic_neg_one_trans_even`,
    `{hasSum_,}polylogMeromorphic_neg_one_trans_odd`.
  - Negative-integer truncated translations `\eqref{special-trans-formula}` and
    `\eqref{trans-formula-2}`: `polylogMeromorphic_neg_one_trans_even_neg_two_mul`,
    `polylogMeromorphic_neg_one_trans_odd_sub_two_mul`.
  - Theorem 4 (, `\eqref{Bernoulli-recurrence}`,
    `\eqref{Bernoulli-recurrence-2}`): `bernoulli_even_recurrence_first`,
    `bernoulli_even_recurrence_second`.
  - Corollary 2 (, `\eqref{Bernoulli-recurrence-3}`, and Section 1 display):
    `bernoulli_even_recurrence_three_first`, `bernoulli_even_recurrence_three_second`.
  - Corollary 3 and `\eqref{2n-multiple}`:
    `signedTangentNumber_recurrence_three`, `tangentNumber_even`, `tangentNumber_mod_three`,
    `not_three_dvd_tangentNumber`.
  - Corollary 4 and `\eqref{k=5}`: `bernoulli_even_recurrence_five`,
    `signedTangentNumber_recurrence_five`, `tangentNumber_mod_five`, `tangentNumber_mod_ten`,
    `tangentNumber_natAbs_mod_ten`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2601_02921

/-! ### Private Helpers -/

private lemma isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℂ) 2 := by
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by omega⟩
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hl
    norm_num at hl

private lemma hasSum_of_odd_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : ℕ → α) {a : α} (heven : ∀ j : ℕ, f (2 * j) = 0)
    (hodd : HasSum (fun m : ℕ ↦ f (2 * m + 1)) a) : HasSum f a := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp hodd
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega]
    exact heven j
  · exact absurd ⟨j, rfl⟩ hn

/-! ### Alternating Polylogarithm Translation Formulae at $z = -1$ -/

/-- `HasSum` form of the even-step alternating polylogarithm translation formula
(`\eqref{trans-1}`) at $z = -1$ for odd integers $k \ge 3$ and all $s \in \mathbb{C}$. -/
theorem hasSum_polylogMeromorphic_neg_one_trans_even (s : ℂ) {k : ℕ} (hk_ge : 3 ≤ k)
    (hk_odd : Odd k) :
    HasSum
      (fun m : ℕ ↦
        2 * (pochhammerCoeff (2 * (m + 1)) s *
          polylogMeromorphic (s + (2 * (m + 1) : ℂ)) (-1) /
          (k : ℂ) ^ (s + (2 * (m + 1) : ℂ)) * altPowerSum (2 * (m + 1)) k))
      (2 * polylogMeromorphic s (-1) * (1 - (k : ℂ) ^ (-s)) - altPowerSum (-s) k) := by
  obtain ⟨b, rfl⟩ := hk_odd
  have hb : 1 ≤ b := by omega
  have hbase := hasSum_polylogMeromorphic_translation_add_all s le_rfl
    isPrimitiveRoot_neg_one_two hb (by omega : 2 * b + 1 = b * 2 + 1)
  rw [← altPowerSum_def (-s) (2 * b + 1)] at hbase
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hbase).congr_fun fun m ↦ ?_
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hzero : (∑ h ∈ Finset.Icc 1 (2 * b + 1 - 1),
          ((-1 : ℂ) ^ h * (-1 : ℂ) ^ (j + j + 1) + (-1 : ℂ)⁻¹ ^ h) * (h : ℂ) ^ (j + j + 1)) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by
          have hev : (-1 : ℂ) ^ (j + j + 1) = -1 := by
            rw [show j + j + 1 = 2 * j + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
              pow_one, one_mul]
          rw [inv_neg, inv_one, hev]
          ring
      rw [hzero, mul_zero]
    · exact absurd ⟨j, rfl⟩ hn
  · simp only [Function.comp_apply]
    have hsum_h : (∑ h ∈ Finset.Icc 1 (2 * b + 1 - 1),
        ((-1 : ℂ) ^ h * (-1 : ℂ) ^ (2 * m + 1 + 1) + (-1 : ℂ)⁻¹ ^ h) *
          (h : ℂ) ^ (2 * m + 1 + 1)) =
        2 * altPowerSum (2 * (m + 1)) (2 * b + 1) := by
      rw [altPowerSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hev : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
      have hcpow : (h : ℂ) ^ (2 * (m + 1 : ℂ)) = (h : ℂ) ^ (2 * m + 1 + 1) := by
        rw [show 2 * ((m : ℂ) + 1) = ((2 * m + 1 + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.cpow_natCast]
      rw [inv_neg, inv_one, hev, mul_one, hcpow]
      ring
    have hidx : (2 * m + 1 + 1 : ℕ) = 2 * (m + 1) := by omega
    rw [hsum_h, hidx]
    push_cast
    ring

/-- Even-step alternating polylogarithm translation formula (`\eqref{trans-1}`) at $z = -1$ for
odd integers $k \ge 3$ and all $s \in \mathbb{C}$. -/
theorem polylogMeromorphic_neg_one_trans_even (s : ℂ) {k : ℕ} (hk_ge : 3 ≤ k)
    (hk_odd : Odd k) :
    2 * polylogMeromorphic s (-1) * (1 - (k : ℂ) ^ (-s)) =
      altPowerSum (-s) k +
        2 * ∑' m : ℕ,
          pochhammerCoeff (2 * (m + 1)) s *
            polylogMeromorphic (s + (2 * (m + 1) : ℂ)) (-1) /
            (k : ℂ) ^ (s + (2 * (m + 1) : ℂ)) * altPowerSum (2 * (m + 1)) k := by
  have ht := (hasSum_polylogMeromorphic_neg_one_trans_even s hk_ge hk_odd).tsum_eq
  rw [tsum_mul_left] at ht
  linear_combination -ht

/-- `HasSum` form of the odd-step alternating polylogarithm translation formula
(`\eqref{trans-2}`) at $z = -1$ for odd integers $k \ge 3$ and all $s \in \mathbb{C}$. -/
theorem hasSum_polylogMeromorphic_neg_one_trans_odd (s : ℂ) {k : ℕ} (hk_ge : 3 ≤ k)
    (hk_odd : Odd k) :
    HasSum
      (fun m : ℕ ↦
        2 * (pochhammerCoeff (2 * m + 1) s *
          polylogMeromorphic (s + (2 * m + 1 : ℂ)) (-1) /
          (k : ℂ) ^ (s + (2 * m + 1 : ℂ)) * altPowerSum (2 * m + 1) k))
      (altPowerSum (-s) k) := by
  obtain ⟨b, rfl⟩ := hk_odd
  have hb : 1 ≤ b := by omega
  have hbase := (hasSum_polylogMeromorphic_translation_sub_all s le_rfl
    isPrimitiveRoot_neg_one_two hb (by omega : 2 * b + 1 = b * 2 + 1)).neg
  rw [neg_neg, ← altPowerSum_def (-s) (2 * b + 1)] at hbase
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
  refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hbase).congr_fun fun m ↦ ?_
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd ⟨j, by dsimp; omega⟩ hn
    · have hzero : (∑ h ∈ Finset.Icc 1 (2 * b + 1 - 1),
          ((-1 : ℂ) ^ h * (-1 : ℂ) ^ (2 * j + 1 + 1) - (-1 : ℂ)⁻¹ ^ h) *
            (h : ℂ) ^ (2 * j + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by
          have hev : (-1 : ℂ) ^ (2 * j + 1 + 1) = 1 := by
            rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul, neg_one_sq, one_pow]
          rw [inv_neg, inv_one, hev]
          ring
      rw [hzero, mul_zero, neg_zero]
  · simp only [Function.comp_apply]
    have hsum_h : (∑ h ∈ Finset.Icc 1 (2 * b + 1 - 1),
        ((-1 : ℂ) ^ h * (-1 : ℂ) ^ (2 * m + 1) - (-1 : ℂ)⁻¹ ^ h) * (h : ℂ) ^ (2 * m + 1)) =
        -2 * altPowerSum (2 * m + 1) (2 * b + 1) := by
      rw [altPowerSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hodd : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      have hcpow : (h : ℂ) ^ (2 * (m : ℂ) + 1) = (h : ℂ) ^ (2 * m + 1) := by
        rw [show 2 * (m : ℂ) + 1 = ((2 * m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
      rw [inv_neg, inv_one, hodd, hcpow]
      ring
    have hcast : ((2 * m + 1 : ℕ) : ℂ) = 2 * (m : ℂ) + 1 := by push_cast; ring
    rw [hsum_h, hcast]
    ring

/-- Odd-step alternating polylogarithm translation formula (`\eqref{trans-2}`) at $z = -1$ for
odd integers $k \ge 3$ and all $s \in \mathbb{C}$. -/
theorem polylogMeromorphic_neg_one_trans_odd (s : ℂ) {k : ℕ} (hk_ge : 3 ≤ k)
    (hk_odd : Odd k) :
    altPowerSum (-s) k =
      2 * ∑' m : ℕ,
        pochhammerCoeff (2 * m + 1) s *
          polylogMeromorphic (s + (2 * m + 1 : ℂ)) (-1) /
          (k : ℂ) ^ (s + (2 * m + 1 : ℂ)) * altPowerSum (2 * m + 1) k := by
  have ht := (hasSum_polylogMeromorphic_neg_one_trans_odd s hk_ge hk_odd).tsum_eq
  rw [tsum_mul_left] at ht
  exact ht.symm

/-! ### Odd-Zeta Series `\eqref{zeta-series}` and Rational $\zeta$-Series Representations -/

/-- The Riemann zeta function takes real values along the real axis. -/
theorem riemannZeta_ofReal_im (x : ℝ) : (riemannZeta (x : ℂ)).im = 0 := by
  have h := riemannZeta_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Complex `HasSum` form of the odd-zeta series `\eqref{zeta-series}`:
$\sum_{m \ge 1} \frac{m}{3^{2m+1}} \zeta(2m+1) (2^{2m-1} - 1)(2^{-2m} - 1) = -\frac{3}{16}$. -/
theorem hasSum_odd_riemannZeta_three_sixteenths_complex :
    HasSum
      (fun m : ℕ ↦
        (((m + 1 : ℕ) : ℂ) / (3 : ℂ) ^ (2 * (m + 1) + 1)) *
          riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ) *
          ((2 : ℂ) ^ (2 * (m + 1) - 1) - 1) *
          ((2 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) - 1))
      (-(3 : ℂ) / 16) := by
  have hbase := (hasSum_polylogMeromorphic_neg_one_trans_odd 2 (by decide : 3 ≤ 3)
    (by decide : Odd 3)).div_const (4 : ℂ)
  have hlhs : altPowerSum (-(2 : ℂ)) 3 / 4 = -(3 : ℂ) / 16 := by
    rw [altPowerSum_three, show -(2 : ℂ) = (-2 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [hlhs] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hs_eq : (2 : ℂ) + (2 * (m : ℂ) + 1) = ((2 * (m + 1) + 1 : ℕ) : ℂ) := by
    push_cast; ring
  have hs_ne : (2 : ℂ) + (2 * (m : ℂ) + 1) ≠ 1 := by
    rw [hs_eq]
    exact_mod_cast (by omega : 2 * (m + 1) + 1 ≠ 1)
  have hexp_zeta : (1 : ℂ) - ((2 * (m + 1) + 1 : ℕ) : ℂ) =
      ((-(2 * ((m + 1 : ℕ) : ℤ)) : ℤ) : ℂ) := by
    push_cast; ring
  have hpow2 : (2 : ℂ) ^ (2 * (m : ℂ) + 1) = (2 : ℂ) ^ (2 * (m + 1) - 1) := by
    rw [show 2 * (m : ℂ) + 1 = ((2 * (m + 1) - 1 : ℕ) : ℂ) by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring,
      Complex.cpow_natCast]
  rw [pochhammerCoeff_two_right, altPowerSum_three, polylogMeromorphic_neg_one_eq_zeta hs_ne,
    hs_eq, hexp_zeta, Complex.cpow_intCast, hpow2, Nat.cast_ofNat,
    Complex.cpow_natCast (3 : ℂ) (2 * (m + 1) + 1)]
  push_cast
  ring

/-- Complex `tsum` form of the odd-zeta series `\eqref{zeta-series}`. -/
theorem tsum_odd_riemannZeta_three_sixteenths_complex :
    (∑' m : ℕ,
      (((m + 1 : ℕ) : ℂ) / (3 : ℂ) ^ (2 * (m + 1) + 1)) *
        riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ) *
        ((2 : ℂ) ^ (2 * (m + 1) - 1) - 1) *
        ((2 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) - 1)) =
      -(3 : ℂ) / 16 :=
  hasSum_odd_riemannZeta_three_sixteenths_complex.tsum_eq

/-- Real `HasSum` form of the odd-zeta series `\eqref{zeta-series}`:
$\sum_{m \ge 1} \frac{m}{3^{2m+1}} \zeta(2m+1) (2^{2m-1} - 1)(2^{-2m} - 1) = -\frac{3}{16}$. -/
theorem hasSum_odd_riemannZeta_three_sixteenths :
    HasSum
      (fun m : ℕ ↦
        (((m + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (2 * (m + 1) + 1)) *
          (riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ)).re *
          ((2 : ℝ) ^ (2 * (m + 1) - 1) - 1) *
          ((2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) - 1))
      (-(3 : ℝ) / 16) := by
  have hre := Complex.reCLM.hasSum hasSum_odd_riemannZeta_three_sixteenths_complex
  have hrhs : Complex.reCLM (-(3 : ℂ) / 16) = -(3 : ℝ) / 16 := by simp
  rw [hrhs] at hre
  refine hre.congr_fun fun m ↦ ?_
  dsimp only [Complex.reCLM_apply]
  have hcast :
      (((m + 1 : ℕ) : ℂ) / (3 : ℂ) ^ (2 * (m + 1) + 1)) *
          riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ) *
          ((2 : ℂ) ^ (2 * (m + 1) - 1) - 1) *
          ((2 : ℂ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) - 1) =
        (((((m + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (2 * (m + 1) + 1)) *
            ((2 : ℝ) ^ (2 * (m + 1) - 1) - 1) *
            ((2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) - 1) : ℝ) : ℂ) *
          riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.re_ofReal_mul]
  ring

/-- Real `tsum` form of the odd-zeta series `\eqref{zeta-series}`. -/
theorem tsum_odd_riemannZeta_three_sixteenths :
    (∑' m : ℕ,
      (((m + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (2 * (m + 1) + 1)) *
        (riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ)).re *
        ((2 : ℝ) ^ (2 * (m + 1) - 1) - 1) *
        ((2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℤ))) - 1)) =
      -(3 : ℝ) / 16 :=
  hasSum_odd_riemannZeta_three_sixteenths.tsum_eq

/-- Every rational number admits an odd-$\zeta$-series representation. -/
theorem rat_hasOddZetaSeriesRep (q : ℚ) : HasOddZetaSeriesRep (q : ℝ) := by
  rw [hasOddZetaSeriesRep_iff]
  let c : ℚ := -(16 / 3) * q
  let r : ℕ → ℚ := fun n ↦
    if 3 ≤ n ∧ Odd n then
      let k := (n - 3) / 2
      c * (((k + 1 : ℕ) : ℚ) / (3 : ℚ) ^ (2 * (k + 1) + 1) *
        ((2 : ℚ) ^ (2 * (k + 1) - 1) - 1) *
        ((2 : ℚ) ^ (-(2 * ((k + 1 : ℕ) : ℤ))) - 1))
    else 0
  refine ⟨r, fun m hm ↦ ?_, ?_⟩
  · dsimp only [r]
    rw [ite_eq_right_iff]
    rintro ⟨-, hodd⟩
    exact absurd hodd (Nat.not_odd_iff_even.mpr hm)
  · have hscaled := hasSum_odd_riemannZeta_three_sixteenths.mul_left (c : ℝ)
    have htarget : (c : ℝ) * (-(3 : ℝ) / 16) = (q : ℝ) := by
      dsimp only [c]
      push_cast
      ring
    rw [htarget] at hscaled
    refine hasSum_of_odd_zero
      (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re)
      (fun j ↦ ?_) ?_
    · dsimp only [r]
      have hnot : ¬ (3 ≤ 2 * j + 2 ∧ Odd (2 * j + 2)) := by
        rintro ⟨-, hodd⟩
        exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨j + 1, by omega⟩)
      rw [ite_eq_right hnot, Rat.cast_zero, zero_mul]
    · refine hscaled.congr_fun fun k ↦ ?_
      dsimp only [r]
      have hcond : 3 ≤ (2 * k + 1) + 2 ∧ Odd ((2 * k + 1) + 2) :=
        ⟨by omega, ⟨k + 1, by omega⟩⟩
      rw [ite_eq_left hcond]
      have hk_id : ((2 * k + 1) + 2 - 3) / 2 = k := by omega
      have hidx : ((2 * k + 1) + 2) = 2 * (k + 1) + 1 := by omega
      rw [hk_id, hidx]
      push_cast
      ring

/-- Every rational number admits a $\zeta$-series representation. -/
theorem rat_hasZetaSeriesRep (q : ℚ) : HasZetaSeriesRep (q : ℝ) :=
  (rat_hasOddZetaSeriesRep q).hasZetaSeriesRep

/-- Truncated alternating polylogarithm translation formula at $s = -2n$ for $n \ge 1$ and odd
$k \ge 3$. -/
theorem polylogMeromorphic_neg_one_trans_even_neg_two_mul {k n : ℕ} (hk_ge : 3 ≤ k)
    (hk_odd : Odd k) (hn : 1 ≤ n) :
    altPowerSum (2 * n) k +
      2 * ∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * m - 1) : ℂ) *
          polylogMeromorphic (-2 * (n : ℂ) + 2 * (m : ℂ) - 1) (-1) /
          (k : ℂ) ^ (-2 * (n : ℂ) + 2 * (m : ℂ) - 1) *
          altPowerSum (2 * m - 1) k = 0 := by
  have hn2 : 2 ≤ 2 * n := by omega
  have htr := polylogMeromorphic_neg_one_trans_odd (-((2 * n : ℕ) : ℂ)) hk_ge hk_odd
  rw [neg_neg] at htr
  have htrunc :
      (∑' m : ℕ,
        pochhammerCoeff (2 * m + 1) (-((2 * n : ℕ) : ℂ)) *
          polylogMeromorphic (-((2 * n : ℕ) : ℂ) + (2 * m + 1 : ℂ)) (-1) /
          (k : ℂ) ^ (-((2 * n : ℕ) : ℂ) + (2 * m + 1 : ℂ)) * altPowerSum (2 * m + 1) k) =
      ∑ m ∈ Finset.range n,
        pochhammerCoeff (2 * m + 1) (-((2 * n : ℕ) : ℂ)) *
          polylogMeromorphic (-((2 * n : ℕ) : ℂ) + (2 * m + 1 : ℂ)) (-1) /
          (k : ℂ) ^ (-((2 * n : ℕ) : ℂ) + (2 * m + 1 : ℂ)) * altPowerSum (2 * m + 1) k := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [pochhammerCoeff_neg_nat_of_lt (by omega : 2 * n < 2 * m + 1), zero_mul, zero_div,
      zero_mul]
  rw [htrunc] at htr
  have hbij :
      (∑ m ∈ Finset.range n,
        pochhammerCoeff (2 * m + 1) (-((2 * n : ℕ) : ℂ)) *
          polylogMeromorphic (-((2 * n : ℕ) : ℂ) + (2 * m + 1 : ℂ)) (-1) /
          (k : ℂ) ^ (-((2 * n : ℕ) : ℂ) + (2 * m + 1 : ℂ)) * altPowerSum (2 * m + 1) k) =
      -(∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * m - 1) : ℂ) *
          polylogMeromorphic (-2 * (n : ℂ) + 2 * (m : ℂ) - 1) (-1) /
          (k : ℂ) ^ (-2 * (n : ℂ) + 2 * (m : ℂ) - 1) *
          altPowerSum (2 * m - 1) k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun m _ ↦ ?_)
    rw [pochhammerCoeff_neg_nat]
    have hodd_pow : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have hexp : -((2 * n : ℕ) : ℂ) + (2 * (m : ℂ) + 1) =
        -2 * (n : ℂ) + 2 * ((m + 1 : ℕ) : ℂ) - 1 := by
      push_cast; ring
    have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hidxC : 2 * ((m + 1 : ℕ) : ℂ) - 1 = 2 * (m : ℂ) + 1 := by push_cast; ring
    rw [hodd_pow, hexp, hidx, hidxC]
    ring
  rw [hbij] at htr
  have hcast : ((2 * n : ℕ) : ℂ) = 2 * (n : ℂ) := by push_cast; ring
  rw [hcast] at htr
  linear_combination htr

/-- Truncated alternating polylogarithm translation formula at $s = 1 - 2n$ for $n \ge 1$ and odd
$k \ge 3$. -/
theorem polylogMeromorphic_neg_one_trans_odd_sub_two_mul {k n : ℕ} (hk_ge : 3 ≤ k)
    (hk_odd : Odd k) (hn : 1 ≤ n) :
    2 * polylogMeromorphic (1 - 2 * (n : ℂ)) (-1) * (1 - (k : ℂ) ^ (2 * n - 1)) =
      altPowerSum (2 * n - 1) k +
        2 * ∑ m ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * m) : ℂ) *
            polylogMeromorphic (1 - 2 * (n : ℂ) + 2 * (m : ℂ)) (-1) /
            (k : ℂ) ^ (1 - 2 * (n : ℂ) + 2 * (m : ℂ)) *
            altPowerSum (2 * m) k := by
  have hs_eq : (1 : ℂ) - 2 * (n : ℂ) = -((2 * n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    ring
  have htr := polylogMeromorphic_neg_one_trans_even (1 - 2 * (n : ℂ)) hk_ge hk_odd
  have hneg_s : -((1 : ℂ) - 2 * (n : ℂ)) = 2 * (n : ℂ) - 1 := by ring
  have hpow_k : (k : ℂ) ^ (-((1 : ℂ) - 2 * (n : ℂ))) = (k : ℂ) ^ (2 * n - 1) := by
    rw [hneg_s, show 2 * (n : ℂ) - 1 = ((2 * n - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring, Complex.cpow_natCast]
  rw [hpow_k, hneg_s] at htr
  have htrunc :
      (∑' m : ℕ,
        pochhammerCoeff (2 * (m + 1)) (1 - 2 * (n : ℂ)) *
          polylogMeromorphic (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) (-1) /
          (k : ℂ) ^ (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) * altPowerSum (2 * (m + 1)) k) =
      ∑ m ∈ Finset.range (n - 1),
        pochhammerCoeff (2 * (m + 1)) (1 - 2 * (n : ℂ)) *
          polylogMeromorphic (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) (-1) /
          (k : ℂ) ^ (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) * altPowerSum (2 * (m + 1)) k := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [hs_eq, pochhammerCoeff_neg_nat_of_lt (by omega : 2 * n - 1 < 2 * (m + 1)), zero_mul,
      zero_div, zero_mul]
  rw [htrunc] at htr
  rw [htr]
  congr 1
  congr 1
  refine Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun m _ ↦ ?_)
  rw [hs_eq, pochhammerCoeff_neg_nat]
  have hev_pow : (-1 : ℂ) ^ (2 * (m + 1)) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have hcast : (2 * (m + 1) : ℂ) = 2 * ((m + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hev_pow, one_mul, hcast]

/-- First recurrence relation for even-indexed Bernoulli numbers at odd $k \ge 3$ and $n \ge 1$. -/
theorem bernoulli_even_recurrence_first {k n : ℕ} (hk_ge : 3 ≤ k) (hk_odd : Odd k) (hn : 1 ≤ n) :
    altPowerSumRat (2 * (n : ℤ)) k =
      2 * ∑ i ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
          ((2 : ℚ) ^ (2 * i) - 1) * (k : ℚ) ^ (2 * i - 1) *
          altPowerSumRat (2 * (n : ℤ) - 2 * (i : ℤ) + 1) k := by
  refine Rat.cast_injective (α := ℂ) ?_
  have htr := polylogMeromorphic_neg_one_trans_even_neg_two_mul hk_ge hk_odd hn
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * m - 1) : ℂ) *
          polylogMeromorphic (-2 * (n : ℂ) + 2 * (m : ℂ) - 1) (-1) /
          (k : ℂ) ^ (-2 * (n : ℂ) + 2 * (m : ℂ) - 1) *
          altPowerSum (2 * m - 1) k) =
      -(∑ i ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * i - 1) : ℂ) * ((bernoulli (2 * i) : ℂ) / (2 * (i : ℂ))) *
          ((2 : ℂ) ^ (2 * i) - 1) * (k : ℂ) ^ (2 * i - 1) *
          altPowerSum ((2 * (n : ℤ) - 2 * (i : ℤ) + 1 : ℤ) : ℂ) k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ n + 1 - m)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun i hi ↦ ⟨n + 1 - i, by rw [Finset.mem_Icc] at hi ⊢; omega,
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    set d : ℕ := 2 * n - 2 * m + 1
    have hd : 1 ≤ d := by omega
    have harg : -2 * (n : ℂ) + 2 * (m : ℂ) - 1 = -(d : ℂ) := by
      have hd_cast : (d : ℂ) = 2 * (n : ℂ) - 2 * (m : ℂ) + 1 := by
        dsimp only [d]
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * m ≤ 2 * n)]
        push_cast
        ring
      rw [hd_cast]
      ring
    have hd_succ : d + 1 = 2 * (n + 1 - m) := by omega
    have hd_succ_cast : (d : ℂ) + 1 = 2 * ((n + 1 - m : ℕ) : ℂ) := by
      exact_mod_cast hd_succ
    have hk_div : ∀ x : ℂ, x / (k : ℂ) ^ (-(d : ℂ)) = x * (k : ℂ) ^ d := fun x ↦ by
      rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul]
    have hd_eq : d = 2 * (n + 1 - m) - 1 := by omega
    have hchoose : (2 * n).choose (2 * m - 1) = (2 * n).choose (2 * (n + 1 - m) - 1) := by
      rw [← Nat.choose_symm (by omega : 2 * m - 1 ≤ 2 * n)]
      congr 1
      omega
    have halt : (2 * (m : ℂ) - 1) =
        ((2 * (n : ℤ) - 2 * ((n + 1 - m : ℕ) : ℤ) + 1 : ℤ) : ℂ) := by
      rw [Nat.cast_sub (by omega : m ≤ n + 1)]
      push_cast
      ring
    rw [harg, polylogMeromorphic_neg_nat_neg_one hd, hd_succ_cast, hd_succ, hk_div, hd_eq,
      hchoose, halt]
    ring
  rw [hsum_eq] at htr
  have hcomplex : altPowerSum (2 * (n : ℂ)) k =
      2 * ∑ i ∈ Finset.Icc 1 n,
        ((2 * n).choose (2 * i - 1) : ℂ) * ((bernoulli (2 * i) : ℂ) / (2 * (i : ℂ))) *
          ((2 : ℂ) ^ (2 * i) - 1) * (k : ℂ) ^ (2 * i - 1) *
          altPowerSum ((2 * (n : ℤ) - 2 * (i : ℤ) + 1 : ℤ) : ℂ) k := by
    linear_combination htr
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_sub, Rat.cast_pow, Rat.cast_one, cast_altPowerSumRat]
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hcomplex

/-- Second recurrence relation for even-indexed Bernoulli numbers at odd $k \ge 3$ and $n \ge 1$. -/
theorem bernoulli_even_recurrence_second {k n : ℕ} (hk_ge : 3 ≤ k) (hk_odd : Odd k) (hn : 1 ≤ n) :
    (1 - (2 : ℚ) ^ (2 * n)) * (1 - (k : ℚ) ^ (2 * n - 1)) * (bernoulli (2 * n) / (2 * (n : ℚ))) =
      altPowerSumRat (2 * (n : ℤ) - 1) k / 2 +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
            (k : ℚ) ^ (2 * i - 1) * (1 - (2 : ℚ) ^ (2 * i)) *
            altPowerSumRat (2 * (n : ℤ) - 2 * (i : ℤ)) k := by
  refine Rat.cast_injective (α := ℂ) ?_
  have htr := polylogMeromorphic_neg_one_trans_odd_sub_two_mul hk_ge hk_odd hn
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * m) : ℂ) *
          polylogMeromorphic (1 - 2 * (n : ℂ) + 2 * (m : ℂ)) (-1) /
          (k : ℂ) ^ (1 - 2 * (n : ℂ) + 2 * (m : ℂ)) *
          altPowerSum (2 * m) k) =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℂ) * ((bernoulli (2 * i) : ℂ) / (2 * (i : ℂ))) *
          (k : ℂ) ^ (2 * i - 1) * (1 - (2 : ℂ) ^ (2 * i)) *
          altPowerSum ((2 * (n : ℤ) - 2 * (i : ℤ) : ℤ) : ℂ) k := by
    refine Finset.sum_bij (fun m _ ↦ n - m)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun i hi ↦ ⟨n - i, by rw [Finset.mem_Icc] at hi ⊢; omega,
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm
    set d : ℕ := 2 * n - 2 * m - 1
    have hd : 1 ≤ d := by omega
    have harg : 1 - 2 * (n : ℂ) + 2 * (m : ℂ) = -(d : ℂ) := by
      have hd_cast : (d : ℂ) = 2 * (n : ℂ) - 2 * (m : ℂ) - 1 := by
        dsimp only [d]
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - 2 * m),
          Nat.cast_sub (by omega : 2 * m ≤ 2 * n)]
        push_cast
        ring
      rw [hd_cast]
      ring
    have hd_succ : d + 1 = 2 * (n - m) := by omega
    have hd_succ_cast : (d : ℂ) + 1 = 2 * ((n - m : ℕ) : ℂ) := by
      exact_mod_cast hd_succ
    have hk_div : ∀ x : ℂ, x / (k : ℂ) ^ (-(d : ℂ)) = x * (k : ℂ) ^ d := fun x ↦ by
      rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul]
    have hd_eq : d = 2 * (n - m) - 1 := by omega
    have hchoose : (2 * n - 1).choose (2 * m) = (2 * n - 1).choose (2 * (n - m) - 1) := by
      rw [← Nat.choose_symm (by omega : 2 * m ≤ 2 * n - 1)]
      congr 1
      omega
    have halt : 2 * (m : ℂ) = ((2 * (n : ℤ) - 2 * ((n - m : ℕ) : ℤ) : ℤ) : ℂ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      push_cast
      ring
    rw [harg, polylogMeromorphic_neg_nat_neg_one hd, hd_succ_cast, hd_succ, hk_div, hd_eq,
      hchoose, halt]
    ring
  rw [hsum_eq] at htr
  have hlhs_arg : (1 : ℂ) - 2 * (n : ℂ) = -((2 * n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    ring
  have hlhs_succ : (2 * n - 1) + 1 = 2 * n := by omega
  have hlhs_succ_cast : ((2 * n - 1 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) := by
    exact_mod_cast hlhs_succ
  rw [hlhs_arg, polylogMeromorphic_neg_nat_neg_one (by omega : 1 ≤ 2 * n - 1),
    hlhs_succ_cast, hlhs_succ] at htr
  have hcomplex :
      (1 - (2 : ℂ) ^ (2 * n)) * (1 - (k : ℂ) ^ (2 * n - 1)) *
          ((bernoulli (2 * n) : ℂ) / (2 * (n : ℂ))) =
        altPowerSum (2 * (n : ℂ) - 1) k / 2 +
          ∑ i ∈ Finset.Icc 1 (n - 1),
            ((2 * n - 1).choose (2 * i - 1) : ℂ) * ((bernoulli (2 * i) : ℂ) / (2 * (i : ℂ))) *
              (k : ℂ) ^ (2 * i - 1) * (1 - (2 : ℂ) ^ (2 * i)) *
              altPowerSum ((2 * (n : ℤ) - 2 * (i : ℤ) : ℤ) : ℂ) k := by
    linear_combination htr / 2
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_sum, cast_altPowerSumRat]
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
    using hcomplex

/-! ### Bernoulli Specializations ($k = 3, 5$) and Tangent Number Congruences -/

/-- First recurrence relation for even-indexed Bernoulli numbers at $k = 3$ for all $n \ge 1$. -/
theorem bernoulli_even_recurrence_three_first {n : ℕ} (hn : 1 ≤ n) :
    bernoulli (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) * (3 : ℚ) ^ (2 * n - 1) =
      ((2 : ℚ) ^ (2 * n) - 1) / 2 +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
            (1 - (2 : ℚ) ^ (2 * i)) * (3 : ℚ) ^ (2 * i - 1) *
            ((2 : ℚ) ^ (2 * n - 2 * i + 1) - 1) := by
  have h := bernoulli_even_recurrence_first (k := 3) (n := n) (by decide) (by decide) hn
  simp only [Nat.cast_ofNat] at h
  rw [altPowerSumRat_three, show (2 : ℚ) ^ (2 * (n : ℤ)) = (2 : ℚ) ^ (2 * n) by
    rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]] at h
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn_not_mem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  rw [hsplit, Finset.sum_insert hn_not_mem] at h
  have htop :
      ((2 * n).choose (2 * n - 1) : ℚ) * (bernoulli (2 * n) / (2 * (n : ℚ))) *
        ((2 : ℚ) ^ (2 * n) - 1) * (3 : ℚ) ^ (2 * n - 1) *
        altPowerSumRat (2 * (n : ℤ) - 2 * (n : ℤ) + 1) 3 =
      bernoulli (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) * (3 : ℚ) ^ (2 * n - 1) := by
    have hch : (2 * n).choose (2 * n - 1) = 2 * n := by
      rw [← Nat.choose_symm (by omega : 2 * n - 1 ≤ 2 * n),
        show 2 * n - (2 * n - 1) = 1 by omega, Nat.choose_one_right]
    have halt1 : altPowerSumRat (2 * (n : ℤ) - 2 * (n : ℤ) + 1) 3 = 1 := by
      rw [show 2 * (n : ℤ) - 2 * (n : ℤ) + 1 = 1 by ring, altPowerSumRat_three]
      norm_num
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hch, halt1]
    push_cast
    field_simp [hn_ne]
  rw [htop] at h
  have hsum :
      (∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
          ((2 : ℚ) ^ (2 * i) - 1) * (3 : ℚ) ^ (2 * i - 1) *
          altPowerSumRat (2 * (n : ℤ) - 2 * (i : ℤ) + 1) 3) =
      -(∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
          (1 - (2 : ℚ) ^ (2 * i)) * (3 : ℚ) ^ (2 * i - 1) *
          ((2 : ℚ) ^ (2 * n - 2 * i + 1) - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [altPowerSumRat_three, show 2 * (n : ℤ) - 2 * (i : ℤ) + 1 =
      ((2 * n - 2 * i + 1 : ℕ) : ℤ) by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * i ≤ 2 * n)]; push_cast; ring,
      zpow_natCast]
    ring
  rw [hsum] at h
  linarith

/-- Second recurrence relation for even-indexed Bernoulli numbers at $k = 3$ for all $n \ge 1$. -/
theorem bernoulli_even_recurrence_three_second {n : ℕ} (hn : 1 ≤ n) :
    (1 - (2 : ℚ) ^ (2 * n)) * (1 - (3 : ℚ) ^ (2 * n - 1)) * (bernoulli (2 * n) / (2 * (n : ℚ))) =
      ((2 : ℚ) ^ (2 * n - 1) - 1) / 2 +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
            (3 : ℚ) ^ (2 * i - 1) * (1 - (2 : ℚ) ^ (2 * i)) *
            ((2 : ℚ) ^ (2 * n - 2 * i) - 1) := by
  have h := bernoulli_even_recurrence_second (k := 3) (n := n) (by decide) (by decide) hn
  simp only [Nat.cast_ofNat] at h
  rw [altPowerSumRat_three, show 2 * (n : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring, zpow_natCast] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [altPowerSumRat_three, show 2 * (n : ℤ) - 2 * (i : ℤ) = ((2 * n - 2 * i : ℕ) : ℤ) by
    rw [Nat.cast_sub (by omega : 2 * i ≤ 2 * n)]; push_cast; ring, zpow_natCast]

private lemma neg_one_pow_mul_cast_tangentNumber {i : ℕ} (hi : 1 ≤ i) :
    (-1 : ℚ) ^ i * (tangentNumber i : ℚ) =
      (2 : ℚ) ^ (2 * i) * (1 - (2 : ℚ) ^ (2 * i)) * (bernoulli (2 * i) / (2 * (i : ℚ))) := by
  rw [cast_tangentNumber, tangentNumberRat_of_one_le hi]
  have hsign : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℚ) ^ i * ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * i) * (1 - (2 : ℚ) ^ (2 * i)) *
        bernoulli (2 * i) / (2 * (i : ℚ)))
        = ((-1 : ℚ) ^ i * (-1 : ℚ) ^ i) *
            ((2 : ℚ) ^ (2 * i) * (1 - (2 : ℚ) ^ (2 * i)) *
              (bernoulli (2 * i) / (2 * (i : ℚ)))) := by
          ring
    _ = (2 : ℚ) ^ (2 * i) * (1 - (2 : ℚ) ^ (2 * i)) * (bernoulli (2 * i) / (2 * (i : ℚ))) := by
          rw [hsign, one_mul]

/-- Integer recurrence for signed tangent numbers $t_n = (-1)^n T_n$ ($n \ge 1$) with base $3$. -/
theorem signedTangentNumber_recurrence_three {n : ℕ} (hn : 1 ≤ n) :
    (1 - (3 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^ n * tangentNumber n) =
      (2 : ℤ) ^ (2 * n - 1) * ((2 : ℤ) ^ (2 * n - 1) - 1) +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℤ) * (3 : ℤ) ^ (2 * i - 1) *
            (2 : ℤ) ^ (2 * n - 2 * i) * ((2 : ℤ) ^ (2 * n - 2 * i) - 1) *
            ((-1 : ℤ) ^ i * tangentNumber i) := by
  refine Int.cast_injective (α := ℚ) ?_
  have hmul := congrArg ((2 : ℚ) ^ (2 * n) * ·) (bernoulli_even_recurrence_three_second hn)
  have hlhs :
      (2 : ℚ) ^ (2 * n) *
        ((1 - (2 : ℚ) ^ (2 * n)) * (1 - (3 : ℚ) ^ (2 * n - 1)) *
          (bernoulli (2 * n) / (2 * (n : ℚ)))) =
      (1 - (3 : ℚ) ^ (2 * n - 1)) * ((-1 : ℚ) ^ n * (tangentNumber n : ℚ)) := by
    rw [neg_one_pow_mul_cast_tangentNumber hn]
    ring
  have hfirst :
      (2 : ℚ) ^ (2 * n) * (((2 : ℚ) ^ (2 * n - 1) - 1) / 2) =
        (2 : ℚ) ^ (2 * n - 1) * ((2 : ℚ) ^ (2 * n - 1) - 1) := by
    have hpow : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ (2 * n - 1) * 2 := by
      nth_rw 1 [show 2 * n = (2 * n - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    ring
  have hsum :
      (2 : ℚ) ^ (2 * n) *
        (∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
            (3 : ℚ) ^ (2 * i - 1) * (1 - (2 : ℚ) ^ (2 * i)) *
            ((2 : ℚ) ^ (2 * n - 2 * i) - 1)) =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℚ) * (3 : ℚ) ^ (2 * i - 1) *
          (2 : ℚ) ^ (2 * n - 2 * i) * ((2 : ℚ) ^ (2 * n - 2 * i) - 1) *
          ((-1 : ℚ) ^ i * (tangentNumber i : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hpow : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ (2 * n - 2 * i) * (2 : ℚ) ^ (2 * i) := by
      rw [← pow_add, show 2 * n - 2 * i + 2 * i = 2 * n by omega]
    rw [neg_one_pow_mul_cast_tangentNumber hi.1, hpow]
    ring
  rw [hlhs, mul_add, hfirst, hsum] at hmul
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
    Int.cast_ofNat, Int.cast_neg, Int.cast_sum, Int.cast_natCast] using hmul

private lemma three_pow_two_mul_add_one_mod_four (m : ℕ) :
    (3 : ℤ) ^ (2 * m + 1) % 4 = 3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Int.mul_emod, ih]
    norm_num

private lemma two_pow_two_mul_add_one_mod_three (m : ℕ) :
    (2 : ℤ) ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Int.mul_emod, ih]
    norm_num

/-- Every tangent number $T_n$ with $n \ge 2$ is even. -/
theorem tangentNumber_even {n : ℕ} (hn : 2 ≤ n) : Even (tangentNumber n) := by
  have hrec := signedTangentNumber_recurrence_three (by omega : 1 ≤ n)
  have hdvd_first : (4 : ℤ) ∣ (2 : ℤ) ^ (2 * n - 1) * ((2 : ℤ) ^ (2 * n - 1) - 1) := by
    have hpow : (2 : ℤ) ^ (2 * n - 1) = 4 * (2 : ℤ) ^ (2 * n - 3) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
        show 2 + (2 * n - 3) = 2 * n - 1 by omega]
    rw [hpow]
    exact dvd_mul_of_dvd_left (dvd_mul_right 4 _) _
  have hdvd_sum :
      (4 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℤ) * (3 : ℤ) ^ (2 * i - 1) *
          (2 : ℤ) ^ (2 * n - 2 * i) * ((2 : ℤ) ^ (2 * n - 2 * i) - 1) *
          ((-1 : ℤ) ^ i * tangentNumber i) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hpow : (2 : ℤ) ^ (2 * n - 2 * i) = 4 * (2 : ℤ) ^ (2 * n - 2 * i - 2) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
        show 2 + (2 * n - 2 * i - 2) = 2 * n - 2 * i by omega]
    rw [hpow]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _) _) _
  have hdvd_lhs : (4 : ℤ) ∣ (1 - (3 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^ n * tangentNumber n) := by
    rw [hrec]
    exact dvd_add hdvd_first hdvd_sum
  have hmod4 : (1 - (3 : ℤ) ^ (2 * n - 1)) % 4 = 2 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, Int.sub_emod,
      three_pow_two_mul_add_one_mod_four]
    norm_num
  have hmod_prod : ((1 - (3 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^ n * tangentNumber n)) % 4 = 0 :=
    Int.emod_eq_zero_of_dvd hdvd_lhs
  rw [Int.mul_emod, hmod4] at hmod_prod
  have ht_even : (2 : ℤ) ∣ (-1 : ℤ) ^ n * tangentNumber n := by
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  rw [even_iff_two_dvd]
  rcases Nat.even_or_odd n with hev | hodd
  · rwa [hev.neg_one_pow, one_mul] at ht_even
  · rwa [hodd.neg_one_pow, neg_one_mul, dvd_neg] at ht_even

/-- Explicit congruence for tangent numbers modulo $3$: for all $n \ge 1$,
$T_n \equiv 1 \pmod 3$ if $n$ is odd and $T_n \equiv 2 \pmod 3$ if $n$ is even. -/
theorem tangentNumber_mod_three {n : ℕ} (hn : 1 ≤ n) :
    tangentNumber n % 3 = if Odd n then 1 else 2 := by
  have hrec := signedTangentNumber_recurrence_three hn
  have hdvd_sum :
      (3 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℤ) * (3 : ℤ) ^ (2 * i - 1) *
          (2 : ℤ) ^ (2 * n - 2 * i) * ((2 : ℤ) ^ (2 * n - 2 * i) - 1) *
          ((-1 : ℤ) ^ i * tangentNumber i) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hpow : (3 : ℤ) ^ (2 * i - 1) = 3 * (3 : ℤ) ^ (2 * i - 2) := by
      rw [show 2 * i - 1 = (2 * i - 2) + 1 by omega, pow_succ']
    rw [hpow]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 3 _) _) _) _) _
  have hmod_lhs : ((1 - (3 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^ n * tangentNumber n)) % 3 =
      (2 : ℤ) ^ (2 * n - 1) * ((2 : ℤ) ^ (2 * n - 1) - 1) % 3 := by
    rw [hrec, Int.add_emod, Int.emod_eq_zero_of_dvd hdvd_sum, add_zero, Int.emod_emod]
  have h3_mod : (1 - (3 : ℤ) ^ (2 * n - 1)) % 3 = 1 := by
    have hpow3 : (3 : ℤ) ^ (2 * n - 1) = 3 * (3 : ℤ) ^ (2 * n - 2) := by
      rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ']
    rw [hpow3, Int.sub_emod, Int.mul_emod_right]
    norm_num
  have h2_mod : (2 : ℤ) ^ (2 * n - 1) * ((2 : ℤ) ^ (2 * n - 1) - 1) % 3 = 2 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, Int.mul_emod,
      two_pow_two_mul_add_one_mod_three, Int.sub_emod, two_pow_two_mul_add_one_mod_three]
    norm_num
  rw [Int.mul_emod, h3_mod, one_mul, Int.emod_emod, h2_mod] at hmod_lhs
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, one_mul] at hmod_lhs
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), hmod_lhs]
  · rw [hodd.neg_one_pow, neg_one_mul] at hmod_lhs
    rw [ite_eq_left hodd]
    omega

/-- No tangent number $T_n$ ($n \ge 1$) is divisible by $3$. -/
theorem not_three_dvd_tangentNumber {n : ℕ} (hn : 1 ≤ n) : ¬ (3 : ℤ) ∣ tangentNumber n := by
  rw [Int.dvd_iff_emod_eq_zero, tangentNumber_mod_three hn]
  split_ifs <;> norm_num

/-- Rational Bernoulli recurrence relation at $k = 5$ for all $n \ge 1$. -/
theorem bernoulli_even_recurrence_five {n : ℕ} (hn : 1 ≤ n) :
    (1 - (5 : ℚ) ^ (2 * n - 1)) * (1 - (2 : ℚ) ^ (2 * n)) *
        (bernoulli (2 * n) / (2 * (n : ℚ))) =
      ((2 : ℚ) ^ (2 * n - 1) - 1) +
        2 * ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
            (5 : ℚ) ^ (2 * i - 1) * (1 - (2 : ℚ) ^ (2 * i)) *
            ((2 : ℚ) ^ (2 * n - 2 * i) - 1) := by
  refine Rat.cast_injective (α := ℂ) ?_
  have hs_arg : (1 : ℂ) - 2 * (n : ℂ) = -((2 * n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    ring
  have htr := polylogMeromorphic_neg_one_five_all (1 - 2 * (n : ℂ))
  have hneg_s : -((1 : ℂ) - 2 * (n : ℂ)) = 2 * (n : ℂ) - 1 := by ring
  have hpow5 : (5 : ℂ) ^ (-((1 : ℂ) - 2 * (n : ℂ))) = (5 : ℂ) ^ (2 * n - 1) := by
    rw [hneg_s, show 2 * (n : ℂ) - 1 = ((2 * n - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring, Complex.cpow_natCast]
  have hpow2 : (2 : ℂ) ^ (-((1 : ℂ) - 2 * (n : ℂ))) = (2 : ℂ) ^ (2 * n - 1) := by
    rw [hneg_s, show 2 * (n : ℂ) - 1 = ((2 * n - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring, Complex.cpow_natCast]
  rw [hpow5, hpow2] at htr
  have htrunc :
      (∑' m : ℕ,
        pochhammerCoeff (2 * (m + 1)) (1 - 2 * (n : ℂ)) *
          polylogMeromorphic (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) (-1) /
          (5 : ℂ) ^ (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) * ((2 : ℂ) ^ (2 * (m + 1)) - 1)) =
      ∑ m ∈ Finset.range (n - 1),
        pochhammerCoeff (2 * (m + 1)) (1 - 2 * (n : ℂ)) *
          polylogMeromorphic (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) (-1) /
          (5 : ℂ) ^ (1 - 2 * (n : ℂ) + (2 * (m + 1) : ℂ)) * ((2 : ℂ) ^ (2 * (m + 1)) - 1) := by
    refine tsum_eq_sum fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [hs_arg, pochhammerCoeff_neg_nat_of_lt (by omega : 2 * n - 1 < 2 * (m + 1)), zero_mul,
      zero_div, zero_mul]
  rw [htrunc] at htr
  have hlhs_succ : (2 * n - 1) + 1 = 2 * n := by omega
  have hlhs_succ_cast : ((2 * n - 1 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) := by
    exact_mod_cast hlhs_succ
  rw [hs_arg, polylogMeromorphic_neg_nat_neg_one (by omega : 1 ≤ 2 * n - 1),
    hlhs_succ_cast, hlhs_succ] at htr
  have hsum_eq :
      (∑ m ∈ Finset.range (n - 1),
        pochhammerCoeff (2 * (m + 1)) (-((2 * n - 1 : ℕ) : ℂ)) *
          polylogMeromorphic (-((2 * n - 1 : ℕ) : ℂ) + (2 * (m + 1) : ℂ)) (-1) /
          (5 : ℂ) ^ (-((2 * n - 1 : ℕ) : ℂ) + (2 * (m + 1) : ℂ)) *
          ((2 : ℂ) ^ (2 * (m + 1)) - 1)) =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℂ) * ((bernoulli (2 * i) : ℂ) / (2 * (i : ℂ))) *
          (5 : ℂ) ^ (2 * i - 1) * (1 - (2 : ℂ) ^ (2 * i)) *
          ((2 : ℂ) ^ (2 * n - 2 * i) - 1) := by
    refine Finset.sum_bij (fun m _ ↦ n - (m + 1))
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hm; omega, by omega⟩)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_range] at hm₁ hm₂; omega)
      (fun i hi ↦ ⟨n - 1 - i, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm
    set d : ℕ := 2 * n - 2 * (m + 1) - 1
    have hd : 1 ≤ d := by omega
    have harg : -((2 * n - 1 : ℕ) : ℂ) + (2 * (m + 1) : ℂ) = -(d : ℂ) := by
      have hd_sub : d = (2 * n - 1) - 2 * (m + 1) := by omega
      have hd_cast : (d : ℂ) = ((2 * n - 1 : ℕ) : ℂ) - (2 * (m + 1) : ℂ) := by
        rw [hd_sub, Nat.cast_sub (by omega : 2 * (m + 1) ≤ 2 * n - 1)]
        push_cast
        ring
      rw [hd_cast]
      ring
    have hd_succ : d + 1 = 2 * (n - (m + 1)) := by omega
    have hd_succ_cast : (d : ℂ) + 1 = 2 * ((n - (m + 1) : ℕ) : ℂ) := by
      exact_mod_cast hd_succ
    have h5_div : ∀ x : ℂ, x / (5 : ℂ) ^ (-(d : ℂ)) = x * (5 : ℂ) ^ d := fun x ↦ by
      rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul]
    have hd_eq : d = 2 * (n - (m + 1)) - 1 := by omega
    have hev_pow : (-1 : ℂ) ^ (2 * (m + 1)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have hchoose : (2 * n - 1).choose (2 * (m + 1)) =
        (2 * n - 1).choose (2 * (n - (m + 1)) - 1) := by
      rw [← Nat.choose_symm (by omega : 2 * (m + 1) ≤ 2 * n - 1)]
      congr 1
      omega
    have h2_eq : 2 * (m + 1) = 2 * n - 2 * (n - (m + 1)) := by omega
    rw [pochhammerCoeff_neg_nat, hev_pow, one_mul, harg, polylogMeromorphic_neg_nat_neg_one hd,
      hd_succ_cast, hd_succ, h5_div, hd_eq, hchoose, h2_eq]
    ring
  rw [hsum_eq] at htr
  have hcomplex :
      (1 - (5 : ℂ) ^ (2 * n - 1)) * (1 - (2 : ℂ) ^ (2 * n)) *
          ((bernoulli (2 * n) : ℂ) / (2 * (n : ℂ))) =
        ((2 : ℂ) ^ (2 * n - 1) - 1) +
          2 * ∑ i ∈ Finset.Icc 1 (n - 1),
            ((2 * n - 1).choose (2 * i - 1) : ℂ) * ((bernoulli (2 * i) : ℂ) / (2 * (i : ℂ))) *
              (5 : ℂ) ^ (2 * i - 1) * (1 - (2 : ℂ) ^ (2 * i)) *
              ((2 : ℂ) ^ (2 * n - 2 * i) - 1) := by
    linear_combination htr
  simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_sum] using hcomplex

/-- Integer recurrence for signed tangent numbers $t_n = (-1)^n T_n$ ($n \ge 1$) with base $5$. -/
theorem signedTangentNumber_recurrence_five {n : ℕ} (hn : 1 ≤ n) :
    (1 - (5 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^ n * tangentNumber n) =
      (2 : ℤ) ^ (2 * n) * ((2 : ℤ) ^ (2 * n - 1) - 1) +
        2 * ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℤ) * (5 : ℤ) ^ (2 * i - 1) *
            (2 : ℤ) ^ (2 * n - 2 * i) * ((2 : ℤ) ^ (2 * n - 2 * i) - 1) *
            ((-1 : ℤ) ^ i * tangentNumber i) := by
  refine Int.cast_injective (α := ℚ) ?_
  have hmul := congrArg ((2 : ℚ) ^ (2 * n) * ·) (bernoulli_even_recurrence_five hn)
  have hlhs :
      (2 : ℚ) ^ (2 * n) *
        ((1 - (5 : ℚ) ^ (2 * n - 1)) * (1 - (2 : ℚ) ^ (2 * n)) *
          (bernoulli (2 * n) / (2 * (n : ℚ)))) =
      (1 - (5 : ℚ) ^ (2 * n - 1)) * ((-1 : ℚ) ^ n * (tangentNumber n : ℚ)) := by
    rw [neg_one_pow_mul_cast_tangentNumber hn]
    ring
  have hsum :
      (2 : ℚ) ^ (2 * n) *
        (2 * ∑ i ∈ Finset.Icc 1 (n - 1),
          ((2 * n - 1).choose (2 * i - 1) : ℚ) * (bernoulli (2 * i) / (2 * (i : ℚ))) *
            (5 : ℚ) ^ (2 * i - 1) * (1 - (2 : ℚ) ^ (2 * i)) *
            ((2 : ℚ) ^ (2 * n - 2 * i) - 1)) =
      2 * ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℚ) * (5 : ℚ) ^ (2 * i - 1) *
          (2 : ℚ) ^ (2 * n - 2 * i) * ((2 : ℚ) ^ (2 * n - 2 * i) - 1) *
          ((-1 : ℚ) ^ i * (tangentNumber i : ℚ)) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hpow : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ (2 * n - 2 * i) * (2 : ℚ) ^ (2 * i) := by
      rw [← pow_add, show 2 * n - 2 * i + 2 * i = 2 * n by omega]
    rw [neg_one_pow_mul_cast_tangentNumber hi.1, hpow]
    ring
  rw [hlhs, mul_add, hsum] at hmul
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
    Int.cast_ofNat, Int.cast_neg, Int.cast_sum, Int.cast_natCast] using hmul

private lemma two_pow_four_mul_mod_five (k : ℕ) : (2 : ℤ) ^ (4 * k) % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, Int.mul_emod, ih]
    norm_num

/-- Explicit congruence for tangent numbers modulo $5$: for all $n \ge 1$,
$T_n \equiv 1 \pmod 5$ if $n$ is odd and $T_n \equiv 2 \pmod 5$ if $n$ is even. -/
theorem tangentNumber_mod_five {n : ℕ} (hn : 1 ≤ n) :
    tangentNumber n % 5 = if Odd n then 1 else 2 := by
  have hrec := signedTangentNumber_recurrence_five hn
  have hdvd_sum :
      (5 : ℤ) ∣ 2 * ∑ i ∈ Finset.Icc 1 (n - 1),
        ((2 * n - 1).choose (2 * i - 1) : ℤ) * (5 : ℤ) ^ (2 * i - 1) *
          (2 : ℤ) ^ (2 * n - 2 * i) * ((2 : ℤ) ^ (2 * n - 2 * i) - 1) *
          ((-1 : ℤ) ^ i * tangentNumber i) := by
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i hi ↦ ?_) 2
    rw [Finset.mem_Icc] at hi
    have hpow : (5 : ℤ) ^ (2 * i - 1) = 5 * (5 : ℤ) ^ (2 * i - 2) := by
      rw [show 2 * i - 1 = (2 * i - 2) + 1 by omega, pow_succ']
    rw [hpow]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right 5 _) _) _) _) _
  have hmod_lhs : ((1 - (5 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^ n * tangentNumber n)) % 5 =
      ((2 : ℤ) ^ (2 * n) * ((2 : ℤ) ^ (2 * n - 1) - 1)) % 5 := by
    rw [hrec, Int.add_emod, Int.emod_eq_zero_of_dvd hdvd_sum, add_zero, Int.emod_emod]
  have h5_mod : (1 - (5 : ℤ) ^ (2 * n - 1)) % 5 = 1 := by
    have hpow5 : (5 : ℤ) ^ (2 * n - 1) = 5 * (5 : ℤ) ^ (2 * n - 2) := by
      rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ']
    rw [hpow5, Int.sub_emod, Int.mul_emod_right]
    norm_num
  rw [Int.mul_emod, h5_mod, one_mul, Int.emod_emod] at hmod_lhs
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have h2n : (2 : ℤ) ^ (2 * (k + k)) % 5 = 1 := by
      rw [show 2 * (k + k) = 4 * k by omega, two_pow_four_mul_mod_five]
    have h2n1 : (2 : ℤ) ^ (2 * (k + k) - 1) % 5 = 3 := by
      rw [show 2 * (k + k) - 1 = 4 * (k - 1) + 3 by omega, pow_add, Int.mul_emod,
        two_pow_four_mul_mod_five]
      norm_num
    have hrhs : ((2 : ℤ) ^ (2 * (k + k)) * ((2 : ℤ) ^ (2 * (k + k) - 1) - 1)) % 5 = 2 := by
      rw [Int.mul_emod, h2n, Int.sub_emod, h2n1]
      norm_num
    have hev : Even (k + k) := ⟨k, rfl⟩
    rw [hrhs, hev.neg_one_pow, one_mul] at hmod_lhs
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), hmod_lhs]
  · have h2n : (2 : ℤ) ^ (2 * (2 * k + 1)) % 5 = 4 := by
      rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega, pow_add, Int.mul_emod,
        two_pow_four_mul_mod_five]
      norm_num
    have h2n1 : (2 : ℤ) ^ (2 * (2 * k + 1) - 1) % 5 = 2 := by
      rw [show 2 * (2 * k + 1) - 1 = 4 * k + 1 by omega, pow_add, Int.mul_emod,
        two_pow_four_mul_mod_five]
      norm_num
    have hrhs :
        ((2 : ℤ) ^ (2 * (2 * k + 1)) * ((2 : ℤ) ^ (2 * (2 * k + 1) - 1) - 1)) % 5 = 4 := by
      rw [Int.mul_emod, h2n, Int.sub_emod, h2n1]
      norm_num
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hrhs, hodd.neg_one_pow, neg_one_mul] at hmod_lhs
    rw [ite_eq_left hodd]
    omega

/-- Base-$10$ last-digit congruence for tangent numbers $T_n$ ($n \ge 2$):
$T_n \equiv 6 \pmod{10}$ if $n$ is odd and $T_n \equiv 2 \pmod{10}$ if $n$ is even. -/
theorem tangentNumber_mod_ten {n : ℕ} (hn : 2 ≤ n) :
    tangentNumber n % 10 = if Odd n then 6 else 2 := by
  have hev : tangentNumber n % 2 = 0 :=
    Int.emod_eq_zero_of_dvd (even_iff_two_dvd.mp (tangentNumber_even hn))
  have hmod5 := tangentNumber_mod_five (by omega : 1 ≤ n)
  split_ifs at hmod5 ⊢ <;> omega

/-- Base-$10$ last digit of the positive integer `(tangentNumber n).natAbs` for $n \ge 2$: $6$ if
$n$ is odd and $2$ if $n$ is even. -/
theorem tangentNumber_natAbs_mod_ten {n : ℕ} (hn : 2 ≤ n) :
    (tangentNumber n).natAbs % 10 = if Odd n then 6 else 2 := by
  have hpos : 0 ≤ tangentNumber n := (tangentNumber_pos (by omega : 1 ≤ n)).le
  have hcast : ((tangentNumber n).natAbs : ℤ) = tangentNumber n := Int.natAbs_of_nonneg hpos
  have hmod := tangentNumber_mod_ten hn
  rw [← hcast] at hmod
  exact_mod_cast hmod

end Papers.arxiv_2601_02921
