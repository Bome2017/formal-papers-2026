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
public import Papers.arxiv_2601_02921.GeneralizedEuler
public import Papers.arxiv_2601_02921.LerchSeries
public import Papers.arxiv_2601_02921.TangentNumbers

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# Ramaswami and Apostol Type Translation Formulae for the Polylogarithm

This module establishes the translation formulae for the polylogarithm $\mathrm{Li}_z(s)$ at
primitive $q$-th roots of unity ($q \ge 1$) and their entire analytic continuation across
$\mathbb{C}$ ($q \ge 2$) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_02921.hasSum_polylog_translation`,
  `Papers.arxiv_2601_02921.polylog_translation`: main translation formula for
  $\mathrm{Li}_z(s)(1 - k^{\delta_q - s})$ on $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2601_02921.hasSum_riemannZeta_translation`,
  `Papers.arxiv_2601_02921.riemannZeta_translation`,
  `Papers.arxiv_2601_02921.hasSum_riemannZeta_translation_two`,
  `Papers.arxiv_2601_02921.riemannZeta_translation_two`: specializations at $z = 1$ ($q = 1$)
  recovering Apostol's and Ramaswami's translation formulae for $\zeta(s)$.
- `Papers.arxiv_2601_02921.hasSum_polylog_translation_generalizedEuler`,
  `Papers.arxiv_2601_02921.polylog_translation_generalizedEuler`: generalized Euler polynomial
  translation formula for $q \ge 2$ and $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2601_02921.hasSum_polylog_translation_alt`,
  `Papers.arxiv_2601_02921.polylog_translation_alt`,
  `Papers.arxiv_2601_02921.hasSum_polylog_translation_add`,
  `Papers.arxiv_2601_02921.polylog_translation_add`,
  `Papers.arxiv_2601_02921.hasSum_polylog_translation_sub`,
  `Papers.arxiv_2601_02921.polylog_translation_sub`: alternating, sum, and difference
  translation identities on $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_translation_all`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_translation_all`,
  `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_translation_delta_all`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_translation_delta_all`,
  `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_translation_generalizedEuler_all`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_translation_generalizedEuler_all`,
  `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_translation_alt_all`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_translation_alt_all`,
  `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_translation_add_all`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_translation_add_all`,
  `Papers.arxiv_2601_02921.hasSum_polylogMeromorphic_translation_sub_all`,
  `Papers.arxiv_2601_02921.polylogMeromorphic_translation_sub_all`: entire analytic continuation
  of all translation formulae to every $s \in \mathbb{C}$ for $q \ge 2$.

## Source correspondence

- `Ramaswami-type-submission.tex` (`arXiv:2601.02921`):
  - `\eqref{Ramaswami-2}`, `\eqref{Apostol-trans-1}` (lines 102–124, 200–205):
    `{hasSum_,}riemannZeta_translation`, `{hasSum_,}riemannZeta_translation_two`.
  - , `\eqref{trans-formula-1}` (lines 192–198, 388–414):
    `{hasSum_,}polylog_translation`.
  - , `\eqref{Apostol-type-trans-1}` (lines 218–223, 417–420):
    `{hasSum_,}polylog_translation_generalizedEuler`.
  - , `\eqref{rmk-trans-mobius-alter}`, `\eqref{trans-add}`,
    `\eqref{trans-sub}` (lines 225–244, 463–469): `{hasSum_,}polylog_translation_alt`,
    `{hasSum_,}polylog_translation_add`, `{hasSum_,}polylog_translation_sub`.
  - Global continuation to $s \in \mathbb{C}$ for $q \ge 2$ (line 587): the
    `{hasSum_,}polylogMeromorphic_translation_*_all` family.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped BigOperators Nat Topology NNReal ENNReal

namespace Papers.arxiv_2601_02921

/-! ### Private Algebraic and Root-of-Unity Helpers -/

private lemma norm_eq_one_of_isPrimitiveRoot {z : ℂ} {q : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) : ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ q = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hpow

private lemma pow_eq_self_of_isPrimitiveRoot {z : ℂ} {q b k : ℕ} (hz : IsPrimitiveRoot z q)
    (hk : k = b * q + 1) : z ^ k = z := by
  rw [hk, pow_add, pow_one, mul_comm b q, pow_mul, hz.pow_eq_one, one_pow, one_mul]

private lemma inv_pow_sub_of_isPrimitiveRoot {z : ℂ} {q b k : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) {i : ℕ} (hi : i < k) :
    z⁻¹ ^ (k - 1 - i) = z ^ i := by
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hpow : z ^ (k - 1) = 1 := by
    rw [hk, Nat.add_sub_cancel, mul_comm b q, pow_mul, hz.pow_eq_one, one_pow]
  have hmul : z ^ i * z ^ (k - 1 - i) = 1 := by
    rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega, hpow]
  have hinv : z⁻¹ ^ (k - 1 - i) * z ^ (k - 1 - i) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
  exact mul_right_cancel₀ (pow_ne_zero _ hz0) (hinv.trans hmul.symm)

private lemma ofReal_div_cpow_neg (h k : ℕ) (hk : 1 ≤ k) (s : ℂ) :
    (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ (-s) = (k : ℂ) ^ s * (h : ℂ) ^ (-s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmul : (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ (-s) * (k : ℂ) ^ (-s) = (h : ℂ) ^ (-s) := by
    rw [← Complex.ofReal_natCast k,
      ← Complex.mul_cpow_ofReal_nonneg (by positivity) hk_pos.le, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hk_pos.ne', Complex.ofReal_natCast]
  calc
    (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ (-s)
        = (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) ^ (-s) * ((k : ℂ) ^ (-s) * (k : ℂ) ^ s) := by
          rw [← Complex.cpow_add _ _ hk_ne, neg_add_cancel, Complex.cpow_zero, mul_one]
    _ = (k : ℂ) ^ s * (h : ℂ) ^ (-s) := by
          rw [← mul_assoc, hmul, mul_comm]

private lemma cpow_neg_mul_cpow_diff (k : ℕ) (hk : 1 ≤ k) (s w : ℂ) :
    (k : ℂ) ^ (-s) * ((k : ℂ) ^ s - (k : ℂ) ^ w) = 1 - (k : ℂ) ^ (w - s) := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [mul_sub, ← Complex.cpow_add _ _ hk_ne, ← Complex.cpow_add _ _ hk_ne,
    neg_add_cancel, Complex.cpow_zero, show -s + w = w - s by ring]

private lemma cpow_neg_mul_div_pow (k : ℕ) (hk : 1 ≤ k) (s : ℂ) (m : ℕ) (C : ℂ) :
    (k : ℂ) ^ (-s) * (C / (k : ℂ) ^ m) = C / (k : ℂ) ^ (s + (m : ℂ)) := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [mul_div_assoc', div_eq_mul_inv, mul_comm ((k : ℂ) ^ (-s)) C, mul_assoc,
    ← Complex.cpow_natCast (k : ℂ) m, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hk_ne,
    show -s + -(m : ℂ) = -(s + (m : ℂ)) by ring, Complex.cpow_neg, ← div_eq_mul_inv]

private lemma lerchPhi_nat_mul_sum_Icc_add_one {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re)
    (hq : 1 ≤ q) (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (hk1 : 1 ≤ k) :
    ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z =
      ((k : ℂ) ^ s - 1) * Complex.polylog s z := by
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hzk : z ^ k = z := pow_eq_self_of_isPrimitiveRoot hz hk
  have hmul := lerchPhi_nat_mul (s := s) (z := z) (a := 1 / (k : ℝ)) (k := k) hs
    (by positivity) hz_norm.le hk1
  rw [mul_one_div_cancel hk_pos.ne', hzk] at hmul
  have hpoly : (k : ℂ) ^ s * Complex.polylog s z =
      ∑ i ∈ Finset.range k, z ^ (i + 1) * lerchPhi s (((i + 1 : ℕ) : ℝ) / (k : ℝ)) z := by
    rw [← mul_lerchPhi_one s z, show (k : ℂ) ^ s * (z * lerchPhi s 1 z) =
        z * ((k : ℂ) ^ s * ((k : ℂ) ^ (-s) * ∑ i ∈ Finset.range k,
          z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + 1 / (k : ℝ)) z)) by rw [← hmul]; ring,
      ← mul_assoc ((k : ℂ) ^ s), ← Complex.cpow_add _ _ hk_ne, add_neg_cancel,
      Complex.cpow_zero, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (i : ℝ) / (k : ℝ) + 1 / (k : ℝ) = ((i + 1 : ℕ) : ℝ) / (k : ℝ) by
      push_cast; ring, pow_succ']
    ring
  have hbij :
      ∑ i ∈ Finset.range k, z ^ (i + 1) * lerchPhi s (((i + 1 : ℕ) : ℝ) / (k : ℝ)) z =
        ∑ h ∈ Finset.Icc 1 k, z ^ h * lerchPhi s ((h : ℝ) / (k : ℝ)) z := by
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun h hh ↦ ⟨h - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hh; omega),
        by rw [Finset.mem_Icc] at hh; omega⟩)
      (fun _ _ ↦ rfl)
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hbij, hsplit, Finset.sum_insert (by simp; omega), hzk,
    div_self hk_pos.ne', mul_lerchPhi_one s z] at hpoly
  linear_combination -hpoly

private lemma sum_Icc_add_mul_pow (z : ℂ) (k m : ℕ) :
    (∑ h ∈ Finset.Icc 1 (k - 1), (z ^ h * (-1 : ℂ) ^ (m + 1) + z⁻¹ ^ h) * (h : ℂ) ^ (m + 1)) =
      (-1 : ℂ) ^ (m + 1) * (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1)) +
        ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by ring

private lemma sum_Icc_sub_mul_pow (z : ℂ) (k m : ℕ) :
    (∑ h ∈ Finset.Icc 1 (k - 1), (z ^ h * (-1 : ℂ) ^ (m + 1) - z⁻¹ ^ h) * (h : ℂ) ^ (m + 1)) =
      (-1 : ℂ) ^ (m + 1) * (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1)) -
        ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by ring

/-! ### Primary Polylogarithm Translation Formula and Zeta Cases ($\mathrm{Re}(s) > 1$) -/

/-- Ramaswami-Apostol type translation formula for $\mathrm{Li}_z(s)$ at a primitive $q$-th root
of unity $z$ ($q \ge 1$) and $k = bq + 1 \ge 2$, in `HasSum` form for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1))
      (Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s))) := by
  have hk2 : 2 ≤ k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hzk : z ^ k = z := pow_eq_self_of_isPrimitiveRoot hz hk
  have hterm_sum : ∀ h ∈ Finset.range k,
      HasSum
        (fun m : ℕ ↦
          z⁻¹ ^ h * ((h : ℂ) ^ m / (k : ℂ) ^ m * pochhammerCoeff m s *
            Complex.polylog (s + (m : ℂ)) z))
        (z⁻¹ ^ h * (z * lerchPhi s (-(h : ℝ) / (k : ℝ) + 1) z)) := by
    intro h hh
    have hh_lt : h < k := Finset.mem_range.mp hh
    have ha_mem : -(h : ℝ) / (k : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
      refine ⟨by rw [neg_div, neg_lt_neg_iff, div_lt_one hk_pos]; exact_mod_cast hh_lt, ?_⟩
      have hle : -((h : ℝ) / (k : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
      rw [← neg_div] at hle; linarith
    refine ((hasSum_mul_lerchPhi_add_one hs hz_norm ha_mem).mul_left (z⁻¹ ^ h)).congr_fun
      fun m ↦ ?_
    rw [show (-((-(h : ℝ) / (k : ℝ) : ℝ) : ℂ)) = (h : ℂ) / (k : ℂ) by push_cast; ring, div_pow]
  have htot := hasSum_sum hterm_sum
  have hlim :
      (∑ h ∈ Finset.range k, z⁻¹ ^ h * (z * lerchPhi s (-(h : ℝ) / (k : ℝ) + 1) z)) =
        (k : ℂ) ^ s * Complex.polylog s z := by
    have hbij :
        (∑ h ∈ Finset.range k, z⁻¹ ^ h * (z * lerchPhi s (-(h : ℝ) / (k : ℝ) + 1) z)) =
          z * ∑ i ∈ Finset.range k,
            z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + 1 / (k : ℝ)) (z ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun h _ ↦ k - 1 - h)
        (fun h hh ↦ by rw [Finset.mem_range] at hh ⊢; omega)
        (fun h₁ hh₁ h₂ hh₂ h ↦ by rw [Finset.mem_range] at hh₁ hh₂; omega)
        (fun i hi ↦ ⟨k - 1 - i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega),
          by rw [Finset.mem_range] at hi; omega⟩)
        (fun h hh ↦ ?_)
      rw [Finset.mem_range] at hh
      have hinv : z⁻¹ ^ h = z ^ (k - 1 - h) := by
        have := inv_pow_sub_of_isPrimitiveRoot hq hz hk (i := k - 1 - h) (by omega)
        rwa [show k - 1 - (k - 1 - h) = h by omega] at this
      have harg : -(h : ℝ) / (k : ℝ) + 1 = ((k - 1 - h : ℕ) : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hk1, Nat.cast_one]
        field_simp [hk_pos.ne']; ring
      rw [hinv, harg, hzk]; ring
    have hmul := lerchPhi_nat_mul (s := s) (z := z) (a := 1 / (k : ℝ)) (k := k) hs
      (by positivity) hz_norm.le hk1
    rw [mul_one_div_cancel hk_pos.ne'] at hmul
    rw [hbij, ← mul_lerchPhi_one s z]
    calc
      z * ∑ i ∈ Finset.range k, z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + 1 / (k : ℝ)) (z ^ k)
          = z * ((k : ℂ) ^ s * ((k : ℂ) ^ (-s) * ∑ i ∈ Finset.range k,
              z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + 1 / (k : ℝ)) (z ^ k))) := by
            rw [← mul_assoc _ ((k : ℂ) ^ (-s)), ← Complex.cpow_add _ _ hk_ne, add_neg_cancel,
              Complex.cpow_zero, one_mul]
      _ = (k : ℂ) ^ s * (z * lerchPhi s 1 z) := by rw [← hmul]; ring
  rw [hlim] at htot
  have hshift := (hasSum_nat_add_iff' 1).mpr htot
  simp only [Finset.sum_range_one, pow_zero, mul_one, one_mul, pochhammerCoeff_zero,
    add_zero, Nat.cast_zero, div_one] at hshift
  rw [show (∑ h ∈ Finset.range k, z⁻¹ ^ h * Complex.polylog s z) =
      Complex.polylog s z * (k : ℂ) ^ (deltaIntPart q : ℂ) by
    rw [← Finset.sum_mul, sum_range_inv_pow_eq_cpow_deltaIntPart hq hz hk, mul_comm]] at hshift
  have hlim_eq :
      (k : ℂ) ^ (-s) *
          ((k : ℂ) ^ s * Complex.polylog s z -
            Complex.polylog s z * (k : ℂ) ^ (deltaIntPart q : ℂ)) =
        Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) := by
    rw [show (k : ℂ) ^ s * Complex.polylog s z -
        Complex.polylog s z * (k : ℂ) ^ (deltaIntPart q : ℂ) =
        Complex.polylog s z * ((k : ℂ) ^ s - (k : ℂ) ^ (deltaIntPart q : ℂ)) by ring,
      ← mul_assoc, mul_comm ((k : ℂ) ^ (-s)), mul_assoc,
      cpow_neg_mul_cpow_diff k hk1 s (deltaIntPart q : ℂ)]
  rw [← hlim_eq]
  refine (hshift.mul_left ((k : ℂ) ^ (-s))).congr_fun fun m ↦ ?_
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hfactor :
      (∑ h ∈ Finset.range k,
        z⁻¹ ^ h * ((h : ℂ) ^ (m + 1) / (k : ℂ) ^ (m + 1) * pochhammerCoeff (m + 1) s *
          Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z)) =
        (pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (m + 1)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1) := by
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (Nat.succ_ne_zero m),
      zero_div, zero_mul, zero_mul, mul_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hfactor, ← mul_assoc, cpow_neg_mul_div_pow k hk1 s (m + 1)]

/-- Ramaswami-Apostol type translation formula for $\mathrm{Li}_z(s)$ at a primitive $q$-th root
of unity $z$ ($q \ge 1$) and $k = bq + 1 \ge 2$, for $\mathrm{Re}(s) > 1$. -/
theorem polylog_translation {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) =
      ∑' m : ℕ,
        pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1) :=
  (hasSum_polylog_translation hs hq hz hb hk).tsum_eq.symm

/-- Apostol's translation formula for the Riemann zeta function in `HasSum` form for $k \ge 2$
and $\mathrm{Re}(s) > 1$. -/
theorem hasSum_riemannZeta_translation {s : ℂ} {k : ℕ} (hs : 1 < s.re) (hk : 2 ≤ k) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * riemannZeta (s + ((m + 1 : ℕ) : ℂ)) /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ((((Polynomial.bernoulli (m + 2)).eval (k : ℚ) - bernoulli (m + 2)) /
            ((m : ℚ) + 2) : ℚ) : ℂ))
      (riemannZeta s * (1 - (k : ℂ) ^ (1 - s))) := by
  have hmain := hasSum_polylog_translation (s := s) (z := 1) (q := 1) (b := k - 1) (k := k)
    hs le_rfl (IsPrimitiveRoot.one_right_iff.mpr rfl) (by omega) (by omega)
  rw [polylog_one_eq_riemannZeta hs, deltaIntPart_one, Int.cast_one] at hmain
  refine hmain.congr_fun fun m ↦ ?_
  have hsm : 1 < (s + ((m + 1 : ℕ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  rw [polylog_one_eq_riemannZeta hsm]
  congr 1
  have hpow : ∑ h ∈ Finset.Icc 1 (k - 1), (1 : ℂ)⁻¹ ^ h * (h : ℂ) ^ (m + 1) =
      ((∑ h ∈ Finset.Icc 1 (k - 1), (h : ℚ) ^ (m + 1) : ℚ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun h _ ↦ by simp
  rw [hpow, sum_Icc_pow_eq_bernoulli_sub (by omega) (by omega)]
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  norm_num

/-- Apostol's translation formula for the Riemann zeta function for $k \ge 2$ and
$\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_translation {s : ℂ} {k : ℕ} (hs : 1 < s.re) (hk : 2 ≤ k) :
    riemannZeta s * (1 - (k : ℂ) ^ (1 - s)) =
      ∑' m : ℕ,
        pochhammerCoeff (m + 1) s * riemannZeta (s + ((m + 1 : ℕ) : ℂ)) /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ((((Polynomial.bernoulli (m + 2)).eval (k : ℚ) - bernoulli (m + 2)) /
            ((m : ℚ) + 2) : ℚ) : ℂ) :=
  (hasSum_riemannZeta_translation hs hk).tsum_eq.symm

/-- Ramaswami's translation formula for the Riemann zeta function in `HasSum` form at $k = 2$
for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_riemannZeta_translation_two {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * riemannZeta (s + ((m + 1 : ℕ) : ℂ)) /
          (2 : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)))
      (riemannZeta s * (1 - (2 : ℂ) ^ (1 - s))) := by
  refine (hasSum_riemannZeta_translation (s := s) (k := 2) hs le_rfl).congr_fun fun m ↦ ?_
  have hber := sum_Icc_pow_eq_bernoulli_sub (k := 2) (m := m + 1) (by omega) (by omega)
  have hsum1 : ∑ h ∈ Finset.Icc (1 : ℕ) (2 - 1), (h : ℚ) ^ (m + 1) = 1 := by simp
  rw [hsum1] at hber
  have hber' :
      ((Polynomial.bernoulli (m + 2)).eval ((2 : ℕ) : ℚ) - bernoulli (m + 2)) /
        ((m : ℚ) + 2) = 1 := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hber.symm
  rw [hber', Rat.cast_one, mul_one]; norm_num

/-- Ramaswami's translation formula for the Riemann zeta function at $k = 2$ for
$\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_translation_two {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (1 - (2 : ℂ) ^ (1 - s)) =
      ∑' m : ℕ,
        pochhammerCoeff (m + 1) s * riemannZeta (s + ((m + 1 : ℕ) : ℂ)) /
          (2 : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) :=
  (hasSum_riemannZeta_translation_two hs).tsum_eq.symm

/-! ### Generalized Euler Polynomial Translation Formula ($\mathrm{Re}(s) > 1$) -/

/-- Generalized Euler polynomial form of the translation formula for $\mathrm{Li}_z(s)$ at a
primitive $q$-th root of unity ($q \ge 2$) and $k = bq + 1 \ge 2$ in `HasSum` form for
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_translation_generalizedEuler {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re)
    (hq : 2 ≤ q) (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        (1 / (q : ℂ)) *
          (pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ j ∈ Finset.Icc 1 (q - 1),
              ((z ^ j - 1) / (z ^ j * (z - 1))) *
                (Polynomial.aeval (j : ℂ) (generalizedEulerPoly q (m + 1)) -
                  Polynomial.aeval ((k + j - 1 : ℕ) : ℂ) (generalizedEulerPoly q (m + 1)))))
      (Complex.polylog s z * (1 - (k : ℂ) ^ (-s))) := by
  have hmain := hasSum_polylog_translation hs (by omega : 1 ≤ q) hz hb hk
  rw [deltaIntPart_of_two_le hq, Int.cast_zero, zero_sub] at hmain
  refine hmain.congr_fun fun m ↦ ?_
  rw [sum_Icc_inv_pow_mul_pow_eq_generalizedEulerPoly hq hz hk (m + 1)]
  ring

/-- Generalized Euler polynomial form of the translation formula for $\mathrm{Li}_z(s)$ at a
primitive $q$-th root of unity ($q \ge 2$) and $k = bq + 1 \ge 2$, for $\mathrm{Re}(s) > 1$. -/
theorem polylog_translation_generalizedEuler {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re)
    (hq : 2 ≤ q) (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    Complex.polylog s z * (1 - (k : ℂ) ^ (-s)) =
      (1 / (q : ℂ)) *
        ∑' m : ℕ,
          pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ j ∈ Finset.Icc 1 (q - 1),
              ((z ^ j - 1) / (z ^ j * (z - 1))) *
                (Polynomial.aeval (j : ℂ) (generalizedEulerPoly q (m + 1)) -
                  Polynomial.aeval ((k + j - 1 : ℕ) : ℂ) (generalizedEulerPoly q (m + 1))) := by
  have h := (hasSum_polylog_translation_generalizedEuler hs hq hz hb hk).tsum_eq.symm
  rwa [tsum_mul_left] at h

/-! ### Alternating, Sum, and Difference Translation Formulae ($\mathrm{Re}(s) > 1$) -/

/-- Alternating translation formula for $\mathrm{Li}_z(s)$ at a primitive $q$-th root of unity
($q \ge 1$) and $k = bq + 1 \ge 2$, in `HasSum` form for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_translation_alt {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 1) * pochhammerCoeff (m + 1) s *
            Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z / (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1))
      (Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) -
        ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) := by
  have hk2 : 2 ≤ k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot hq hz
  have hterm_sum : ∀ h ∈ Finset.Icc 1 (k - 1),
      HasSum
        (fun m : ℕ ↦
          z ^ h * (((-1 : ℂ) ^ m * (h : ℂ) ^ m / (k : ℂ) ^ m) * pochhammerCoeff m s *
            Complex.polylog (s + (m : ℂ)) z))
        (z ^ h * (lerchPhi s ((h : ℝ) / (k : ℝ)) z - (k : ℂ) ^ s * (h : ℂ) ^ (-s))) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
    have ha_mem : (h : ℝ) / (k : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [div_pos hh_pos hk_pos],
        (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : h < k))⟩
    have hphi := lerchPhi_sub_mul_add_one (z := z) hs (div_pos hh_pos hk_pos) hz_norm.le
    have hval : z * lerchPhi s ((h : ℝ) / (k : ℝ) + 1) z =
        lerchPhi s ((h : ℝ) / (k : ℝ)) z - (k : ℂ) ^ s * (h : ℂ) ^ (-s) := by
      rw [← ofReal_div_cpow_neg h k hk1 s]; linear_combination -hphi
    rw [← hval]
    refine ((hasSum_mul_lerchPhi_add_one hs hz_norm ha_mem).mul_left (z ^ h)).congr_fun
      fun m ↦ ?_
    rw [show (-(((h : ℝ) / (k : ℝ) : ℝ) : ℂ)) ^ m = (-1 : ℂ) ^ m * (h : ℂ) ^ m / (k : ℂ) ^ m by
      rw [show (-(((h : ℝ) / (k : ℝ) : ℝ) : ℂ)) = (-1 : ℂ) * ((h : ℂ) / (k : ℂ)) by
        push_cast; ring, mul_pow, div_pow]; ring]
  have htot := hasSum_sum hterm_sum
  have hlim_sum :
      (∑ h ∈ Finset.Icc 1 (k - 1),
          z ^ h * (lerchPhi s ((h : ℝ) / (k : ℝ)) z - (k : ℂ) ^ s * (h : ℂ) ^ (-s))) =
        ((k : ℂ) ^ s - 1) * Complex.polylog s z -
          (k : ℂ) ^ s * ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, lerchPhi_nat_mul_sum_Icc_add_one hs hq hz hk hk1]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hlim_sum] at htot
  have hshift := (hasSum_nat_add_iff' 1).mpr htot
  simp only [Finset.sum_range_one, pow_zero, one_mul, div_one, pochhammerCoeff_zero, mul_one,
    add_zero, Nat.cast_zero] at hshift
  rw [show (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * Complex.polylog s z) =
      Complex.polylog s z * ((k : ℂ) ^ (deltaIntPart q : ℂ) - 1) by
    rw [← Finset.sum_mul, sum_Icc_pow_eq_cpow_deltaIntPart_sub_one hq hz hk, mul_comm]] at hshift
  have hlim_eq :
      (k : ℂ) ^ (-s) *
          (((k : ℂ) ^ s - 1) * Complex.polylog s z -
            (k : ℂ) ^ s * (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) -
            Complex.polylog s z * ((k : ℂ) ^ (deltaIntPart q : ℂ) - 1)) =
        Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) -
          ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s) := by
    rw [show ((k : ℂ) ^ s - 1) * Complex.polylog s z -
        (k : ℂ) ^ s * (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) -
        Complex.polylog s z * ((k : ℂ) ^ (deltaIntPart q : ℂ) - 1) =
        Complex.polylog s z * ((k : ℂ) ^ s - (k : ℂ) ^ (deltaIntPart q : ℂ)) -
          (k : ℂ) ^ s * ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s) by ring,
      mul_sub, ← mul_assoc, mul_comm ((k : ℂ) ^ (-s)) (Complex.polylog s z), mul_assoc,
      cpow_neg_mul_cpow_diff k hk1 s (deltaIntPart q : ℂ), ← mul_assoc,
      ← Complex.cpow_add _ _ hk_ne, neg_add_cancel, Complex.cpow_zero, one_mul]
  rw [← hlim_eq]
  refine (hshift.mul_left ((k : ℂ) ^ (-s))).congr_fun fun m ↦ ?_
  have hfactor :
      (∑ h ∈ Finset.Icc 1 (k - 1),
        z ^ h * ((-1 : ℂ) ^ (m + 1) * (h : ℂ) ^ (m + 1) / (k : ℂ) ^ (m + 1) *
          pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z)) =
        ((-1 : ℂ) ^ (m + 1) * pochhammerCoeff (m + 1) s *
            Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z / (k : ℂ) ^ (m + 1)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hfactor, ← mul_assoc, cpow_neg_mul_div_pow k hk1 s (m + 1)]

/-- Alternating translation formula for $\mathrm{Li}_z(s)$ at a primitive $q$-th root of unity
($q \ge 1$) and $k = bq + 1 \ge 2$, for $\mathrm{Re}(s) > 1$. -/
theorem polylog_translation_alt {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) =
      (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          (-1 : ℂ) ^ (m + 1) * pochhammerCoeff (m + 1) s *
              Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z / (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1) := by
  have h := (hasSum_polylog_translation_alt hs hq hz hb hk).tsum_eq
  linear_combination -h

/-- Sum translation formula for $\mathrm{Li}_z(s)$ obtained by adding the primary and alternating
translation formulae in `HasSum` form for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_translation_add {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), (z ^ h * (-1 : ℂ) ^ (m + 1) + z⁻¹ ^ h) * (h : ℂ) ^ (m + 1))
      (2 * Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) -
        ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) := by
  have h := (hasSum_polylog_translation_alt hs hq hz hb hk).add
    (hasSum_polylog_translation hs hq hz hb hk)
  rw [show (Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
      Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) =
    2 * Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s) by ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [sum_Icc_add_mul_pow]; ring

/-- Sum translation formula for $\mathrm{Li}_z(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem polylog_translation_add {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    2 * Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) =
      (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k - 1),
              (z ^ h * (-1 : ℂ) ^ (m + 1) + z⁻¹ ^ h) * (h : ℂ) ^ (m + 1) := by
  have h := (hasSum_polylog_translation_add hs hq hz hb hk).tsum_eq
  linear_combination -h

/-- Difference translation formula for $\mathrm{Li}_z(s)$ obtained by subtracting the primary
translation formula from the alternating one in `HasSum` form for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_polylog_translation_sub {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), (z ^ h * (-1 : ℂ) ^ (m + 1) - z⁻¹ ^ h) * (h : ℂ) ^ (m + 1))
      (-(∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s))) := by
  have h := (hasSum_polylog_translation_alt hs hq hz hb hk).sub
    (hasSum_polylog_translation hs hq hz hb hk)
  rw [show (Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) -
      Complex.polylog s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) =
    -(∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) by ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [sum_Icc_sub_mul_pow]; ring

/-- Difference translation formula for $\mathrm{Li}_z(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem polylog_translation_sub {s z : ℂ} {q b k : ℕ} (hs : 1 < s.re) (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    (0 : ℂ) =
      (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff (m + 1) s * Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k - 1),
              (z ^ h * (-1 : ℂ) ^ (m + 1) - z⁻¹ ^ h) * (h : ℂ) ^ (m + 1) := by
  have h := (hasSum_polylog_translation_sub hs hq hz hb hk).tsum_eq
  linear_combination -h

/-! ### Analytic Continuation of Translation Formulae to $\mathbb{C}$ ($q \ge 2$) -/

private lemma summable_one_div_nat_add_one_sq :
    Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

private lemma norm_polylog_le_two {w z : ℂ} (hw : 2 ≤ w.re) (hz : ‖z‖ ≤ 1) :
    ‖Complex.polylog w z‖ ≤ 2 := by
  have hsum := summable_one_div_nat_add_one_sq
  have hle2 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [hsum.tsum_eq_zero_add]
    have htail : (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
      refine le_of_tendsto ((summable_nat_add_iff 1).2 hsum).hasSum.tendsto_sum_nat
        (Eventually.of_forall fun N ↦ ?_)
      have hterm : ∀ n : ℕ,
          (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        intro n
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [show (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by field_simp [hn1.ne', hn2.ne']; ring,
          show (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 by push_cast; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have htele : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N
      exact (Finset.sum_le_sum fun n _ ↦ hterm n).trans (htele ▸ sub_le_self 1 (by positivity))
    norm_num at *; linarith
  have hterm : ∀ n : ℕ, ‖z ^ (n + 1) / ((n + 1 : ℂ) ^ w)‖ ≤ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_div, norm_pow, show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    refine div_le_div₀ (by positivity) (pow_le_one₀ (norm_nonneg z) hz) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by exact_mod_cast hw)
  have hnorm_sum : Summable fun n : ℕ ↦ ‖z ^ (n + 1) / ((n + 1 : ℂ) ^ w)‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [Complex.polylog_def]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum hterm hsum).trans hle2)

private lemma norm_pochhammerCoeff_le_natCast {n K : ℕ} {s : ℂ} (hs : ‖s‖ ≤ (K : ℝ)) :
    ‖pochhammerCoeff n s‖ ≤ ‖pochhammerCoeff n (K : ℂ)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerCoeff_succ, pochhammerCoeff_succ, norm_div, norm_div, norm_mul, norm_mul,
      show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (K : ℂ) + (n : ℂ) = (((K : ℝ) + (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hnum_s : ‖s + (n : ℂ)‖ ≤ (K : ℝ) + (n : ℝ) :=
      (norm_add_le s (n : ℂ)).trans (by rw [Complex.norm_natCast]; exact add_le_add hs le_rfl)
    gcongr

private lemma ring_choose_neg_eq (m : ℕ) (s : ℂ) :
    Ring.choose (-s) m = (-1 : ℂ) ^ m * pochhammerCoeff m s := by
  rw [Ring.choose_neg', pochhammerCoeff_def, Units.smul_def, Int.negOnePow_def]
  have hmul : (m.factorial : ℂ) * Ring.multichoose s m = (ascPochhammer ℂ m).eval s := by
    rw [← Polynomial.ascPochhammer_smeval_eq_eval,
      ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]
  rw [← hmul, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)]
  simp [Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma summable_pochhammerCoeff_mul_pow (s : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ‖pochhammerCoeff m s‖ * r ^ m := by
  have hball : (r : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (-s)).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real]
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
      Real.norm_of_nonneg hr0]
    exact hr1
  refine ((binomialSeries ℂ (-s)).summable_norm_apply hball).congr fun m ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ring_choose_neg_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

private lemma norm_sum_Icc_unit_pow_mul_pow_le {u : ℂ} (hu : ‖u‖ = 1) (k m : ℕ) :
    ‖∑ h ∈ Finset.Icc 1 (k - 1), u ^ h * (h : ℂ) ^ (m + 1)‖ ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ h ∈ Finset.Icc 1 (k - 1), ‖u ^ h * (h : ℂ) ^ (m + 1)‖
        ≤ ∑ _h ∈ Finset.Icc 1 (k - 1), ((k - 1 : ℕ) : ℝ) ^ (m + 1) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          rw [Finset.mem_Icc] at hh
          rw [norm_mul, norm_pow, hu, one_pow, one_mul, norm_pow, Complex.norm_natCast]
          exact pow_le_pow_left₀ (Nat.cast_nonneg h) (by exact_mod_cast hh.2) (m + 1)
    _ = ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := by simp [Nat.card_Icc]
    _ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := by gcongr; exact_mod_cast (Nat.sub_le k 1)

private noncomputable def translationTerm (z : ℂ) (k : ℕ) (A : ℕ → ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
      (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) * A m

private lemma differentiable_translationTerm {z : ℂ} {q k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : 1 ≤ k) (A : ℕ → ℂ) (m : ℕ) :
    Differentiable ℂ (translationTerm z k A m) := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hpoch : Differentiable ℂ (fun s : ℂ ↦ pochhammerCoeff (m + 1) s) := by
    rw [show (fun s : ℂ ↦ pochhammerCoeff (m + 1) s) = fun s : ℂ ↦
        (ascPochhammer ℂ (m + 1)).eval s / (((m + 1).factorial : ℕ) : ℂ) from
      funext fun s ↦ pochhammerCoeff_def (m + 1) s]
    exact (Polynomial.differentiable (p := ascPochhammer ℂ (m + 1))).div_const _
  have hpoly : Differentiable ℂ (fun s : ℂ ↦ polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z) :=
    (differentiable_polylogMeromorphic hq hz).comp (differentiable_id.add_const _)
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) :=
    (differentiable_id.add_const _).const_cpow (Or.inl hk_ne)
  have hne : ∀ s : ℂ, (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) ≠ 0 := fun s ↦ by
    rw [Complex.cpow_def_of_ne_zero hk_ne]; exact Complex.exp_ne_zero _
  exact ((hpoch.mul hpoly).div hpow hne).mul_const (A m)

private lemma summable_and_differentiable_tsum_translationTerm {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) (A : ℕ → ℂ) (C_A : ℝ)
    (hA : ∀ m : ℕ, ‖A m‖ ≤ C_A * ((k - 1 : ℕ) : ℝ) ^ (m + 1)) :
    (∀ s : ℂ, Summable fun m : ℕ ↦ translationTerm z k A m s) ∧
      Differentiable ℂ (fun s : ℂ ↦ ∑' m : ℕ, translationTerm z k A m s) := by
  have hk2 : 2 ≤ k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot (by omega) hz
  let q₀ : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  have hq₀_lt : q₀ < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : k - 1 < k))
  have hball_bound : ∀ R : ℝ, 0 < R →
      ∃ u : ℕ → ℝ, Summable u ∧
        ∀ (m : ℕ) (s : ℂ), s ∈ Metric.ball (0 : ℂ) R → ‖translationTerm z k A m s‖ ≤ u m := by
    intro R hR
    let K : ℕ := Nat.ceil R
    let M : ℕ := K + 2
    let B : ℕ → ℝ := fun m ↦
      sSup ((fun s : ℂ ↦ ‖translationTerm z k A m s‖) '' Metric.closedBall (0 : ℂ) R)
    let u₀ : ℕ → ℝ := fun m ↦
      2 * (k : ℝ) ^ R * C_A * (‖pochhammerCoeff (m + 1) (K : ℂ)‖ * q₀ ^ (m + 1))
    let u : ℕ → ℝ := fun m ↦ if m < M then B m else u₀ m
    refine ⟨u, ?_, ?_⟩
    · have hu₀ : Summable u₀ :=
        ((summable_nat_add_iff 1).2 (summable_pochhammerCoeff_mul_pow (K : ℂ) (by positivity)
          hq₀_lt)).mul_left (2 * (k : ℝ) ^ R * C_A)
      rw [← summable_nat_add_iff M]
      exact ((summable_nat_add_iff M).2 hu₀).congr fun m ↦
        (ite_eq_right (by omega : ¬ (m + M < M))).symm
    · intro m s hs
      have hs_norm : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs
      by_cases hm : m < M
      · rw [show u m = B m from ite_eq_left hm]
        exact le_csSup ((isCompact_closedBall (0 : ℂ) R).bddAbove_image
          (differentiable_translationTerm hq hz hk1 A m).continuous.norm.continuousOn)
          ⟨s, Metric.ball_subset_closedBall hs, rfl⟩
      · rw [show u m = u₀ m from ite_eq_right hm]
        have hm_ge : M ≤ m := Nat.le_of_not_lt hm
        have hs_re : -R < s.re := (abs_lt.mp ((Complex.abs_re_le_norm s).trans_lt hs_norm)).1
        have hre_ge : (2 : ℝ) ≤ (s + ((m + 1 : ℕ) : ℂ)).re := by
          simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
            Complex.one_re]
          have hKR : R ≤ (K : ℝ) := Nat.le_ceil R
          have hmK : (K : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
          linarith
        have hpoly_le : ‖polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z‖ ≤ 2 := by
          rw [polylogMeromorphic_eq_polylog (by omega) hz (by linarith)]
          exact norm_polylog_le_two hre_ge hz_norm.le
        have hpoch_le :=
          norm_pochhammerCoeff_le_natCast (n := m + 1) (hs_norm.le.trans (Nat.le_ceil R))
        have hden_inv :
            (‖(k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))‖)⁻¹ ≤
              (k : ℝ) ^ R * ((k : ℝ)⁻¹) ^ (m + 1) := by
          rw [← Complex.ofReal_natCast k, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
            Complex.add_re, Complex.natCast_re, Real.rpow_add hk_pos, Real.rpow_natCast, mul_inv,
            ← Real.rpow_neg hk_pos.le, ← inv_pow]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)) (by positivity)
        have hq_pow : ((k : ℝ)⁻¹) ^ (m + 1) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) = q₀ ^ (m + 1) := by
          rw [← mul_pow, inv_mul_eq_div]
        dsimp only [translationTerm, u₀]
        rw [norm_mul, norm_div, norm_mul, div_eq_mul_inv]
        calc
          ‖pochhammerCoeff (m + 1) s‖ * ‖polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z‖ *
              (‖(k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))‖)⁻¹ * ‖A m‖
              ≤ ‖pochhammerCoeff (m + 1) (K : ℂ)‖ * 2 * ((k : ℝ) ^ R * ((k : ℝ)⁻¹) ^ (m + 1)) *
                  (C_A * ((k - 1 : ℕ) : ℝ) ^ (m + 1)) := by gcongr; exact hA m
          _ = 2 * (k : ℝ) ^ R * C_A * (‖pochhammerCoeff (m + 1) (K : ℂ)‖ * q₀ ^ (m + 1)) := by
                rw [← hq_pow]; ring
  refine ⟨fun s ↦ ?_, fun s₀ ↦ ?_⟩
  · obtain ⟨u, hu, hbound⟩ := hball_bound (‖s‖ + 1) (by positivity)
    exact (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ hbound m s (by simp [Metric.mem_ball, dist_zero_right])).of_norm
  · obtain ⟨u, hu, hbound⟩ := hball_bound (‖s₀‖ + 1) (by positivity)
    exact (Complex.differentiableOn_tsum_of_summable_norm hu
      (fun m ↦ (differentiable_translationTerm hq hz hk1 A m).differentiableOn)
      Metric.isOpen_ball hbound).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_zero_right]))

private lemma hasSum_translationTerm_of_eq_on_re_gt_one {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (A : ℕ → ℂ) (C_A : ℝ)
    (hA : ∀ m : ℕ, ‖A m‖ ≤ C_A * ((k - 1 : ℕ) : ℝ) ^ (m + 1))
    (heq : ∀ ⦃s : ℂ⦄, 1 < s.re → F s = ∑' m : ℕ, translationTerm z k A m s) :
    ∀ s : ℂ, HasSum (fun m : ℕ ↦ translationTerm z k A m s) (F s) := by
  have ⟨hsum, hG_diff⟩ := summable_and_differentiable_tsum_translationTerm hq hz hb hk A C_A hA
  have hglobal : F = fun s : ℂ ↦ ∑' m : ℕ, translationTerm z k A m s :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG_diff)
      (eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : 1 < (2 : ℂ).re)) fun _ hs ↦ heq hs)
  intro s
  rw [congr_fun hglobal s]
  exact (hsum s).hasSum

private lemma differentiable_polylogMeromorphic_mul_sub {z : ℂ} {q k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : 1 ≤ k) :
    Differentiable ℂ (fun w : ℂ ↦ polylogMeromorphic w z * (1 - (k : ℂ) ^ (-w))) :=
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  (differentiable_polylogMeromorphic hq hz).mul
    ((differentiable_const 1).sub (differentiable_neg.const_cpow (Or.inl hk_ne)))

/-- Entire analytic continuation of the primary polylogarithm translation formula to all
$s \in \mathbb{C}$ for $q \ge 2$ in `HasSum` form. -/
theorem hasSum_polylogMeromorphic_translation_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1))
      (polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s))) := by
  have hk2 : 2 ≤ k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot (by omega) hz
  let A : ℕ → ℂ := fun m ↦ ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1)
  have hA : ∀ m : ℕ, ‖A m‖ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := fun m ↦
    norm_sum_Icc_unit_pow_mul_pow_le (by rw [norm_inv, hz_norm, inv_one]) k m
  refine hasSum_translationTerm_of_eq_on_re_gt_one hq hz hb hk
    (fun w ↦ polylogMeromorphic w z * (1 - (k : ℂ) ^ (-w)))
    (differentiable_polylogMeromorphic_mul_sub hq hz hk1) A (k : ℝ) hA (fun w hw ↦ ?_) s
  dsimp only [translationTerm]
  rw [polylogMeromorphic_eq_polylog (by omega) hz hw]
  have htr := polylog_translation hw (by omega : 1 ≤ q) hz hb hk
  rw [deltaIntPart_of_two_le hq, Int.cast_zero, zero_sub] at htr
  rw [htr]
  refine tsum_congr fun m ↦ ?_
  have hwm : 1 < (w + ((m + 1 : ℕ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  rw [polylogMeromorphic_eq_polylog (by omega) hz hwm]

/-- Entire analytic continuation of the primary polylogarithm translation formula to all
$s \in \mathbb{C}$ for $q \ge 2$. -/
theorem polylogMeromorphic_translation_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) =
      ∑' m : ℕ,
        pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1) :=
  (hasSum_polylogMeromorphic_translation_all s hq hz hb hk).tsum_eq.symm

/-- Analytic continuation of the primary translation formula in explicit $\delta_q$ exponent
notation to all $s \in \mathbb{C}$ for $q \ge 2$ in `HasSum` form. -/
theorem hasSum_polylogMeromorphic_translation_delta_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1))
      (polylogMeromorphic s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s))) := by
  simpa [deltaIntPart_of_two_le hq] using hasSum_polylogMeromorphic_translation_all s hq hz hb hk

/-- Analytic continuation of the primary translation formula in explicit $\delta_q$ exponent
notation to all $s \in \mathbb{C}$ for $q \ge 2$. -/
theorem polylogMeromorphic_translation_delta_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    polylogMeromorphic s z * (1 - (k : ℂ) ^ ((deltaIntPart q : ℂ) - s)) =
      ∑' m : ℕ,
        pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ (m + 1) :=
  (hasSum_polylogMeromorphic_translation_delta_all s hq hz hb hk).tsum_eq.symm

/-- Entire analytic continuation of the generalized Euler polynomial translation formula to all
$s \in \mathbb{C}$ for $q \ge 2$ in `HasSum` form. -/
theorem hasSum_polylogMeromorphic_translation_generalizedEuler_all (s : ℂ) {z : ℂ} {q b k : ℕ}
    (hq : 2 ≤ q) (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        (1 / (q : ℂ)) *
          (pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ j ∈ Finset.Icc 1 (q - 1),
              ((z ^ j - 1) / (z ^ j * (z - 1))) *
                (Polynomial.aeval (j : ℂ) (generalizedEulerPoly q (m + 1)) -
                  Polynomial.aeval ((k + j - 1 : ℕ) : ℂ) (generalizedEulerPoly q (m + 1)))))
      (polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s))) := by
  refine (hasSum_polylogMeromorphic_translation_all s hq hz hb hk).congr_fun fun m ↦ ?_
  rw [sum_Icc_inv_pow_mul_pow_eq_generalizedEulerPoly hq hz hk (m + 1)]
  ring

/-- Entire analytic continuation of the generalized Euler polynomial translation formula to all
$s \in \mathbb{C}$ for $q \ge 2$. -/
theorem polylogMeromorphic_translation_generalizedEuler_all (s : ℂ) {z : ℂ} {q b k : ℕ}
    (hq : 2 ≤ q) (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) =
      (1 / (q : ℂ)) *
        ∑' m : ℕ,
          pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ j ∈ Finset.Icc 1 (q - 1),
              ((z ^ j - 1) / (z ^ j * (z - 1))) *
                (Polynomial.aeval (j : ℂ) (generalizedEulerPoly q (m + 1)) -
                  Polynomial.aeval ((k + j - 1 : ℕ) : ℂ) (generalizedEulerPoly q (m + 1))) := by
  have h :=
    (hasSum_polylogMeromorphic_translation_generalizedEuler_all s hq hz hb hk).tsum_eq.symm
  rwa [tsum_mul_left] at h

/-- Entire analytic continuation of the alternating translation formula to all $s \in \mathbb{C}$
for $q \ge 2$ in `HasSum` form. -/
theorem hasSum_polylogMeromorphic_translation_alt_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 1) * pochhammerCoeff (m + 1) s *
            polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z / (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1))
      (polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) -
        ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) := by
  have hk2 : 2 ≤ k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hz_norm : ‖z‖ = 1 := norm_eq_one_of_isPrimitiveRoot (by omega) hz
  let A : ℕ → ℂ := fun m ↦
    (-1 : ℂ) ^ (m + 1) * ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1)
  have hA : ∀ m : ℕ, ‖A m‖ ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := fun m ↦ by
    dsimp only [A]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_sum_Icc_unit_pow_mul_pow_le hz_norm k m
  let F : ℂ → ℂ := fun w ↦
    polylogMeromorphic w z * (1 - (k : ℂ) ^ (-w)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-w)
  have hF : Differentiable ℂ F :=
    (differentiable_polylogMeromorphic_mul_sub hq hz hk1).sub (Differentiable.fun_sum fun h hh ↦
      have hh_ne : (h : ℂ) ≠ 0 := by rw [Finset.mem_Icc] at hh; exact_mod_cast (by omega : h ≠ 0)
      (differentiable_neg.const_cpow (Or.inl hh_ne)).const_mul (z ^ h))
  have heq : ∀ ⦃w : ℂ⦄, 1 < w.re → F w = ∑' m : ℕ, translationTerm z k A m w := by
    intro w hw
    dsimp only [F, translationTerm, A]
    rw [polylogMeromorphic_eq_polylog (by omega) hz hw]
    have htr := (hasSum_polylog_translation_alt hw (by omega : 1 ≤ q) hz hb hk).tsum_eq
    rw [deltaIntPart_of_two_le hq, Int.cast_zero, zero_sub] at htr
    rw [← htr]
    refine tsum_congr fun m ↦ ?_
    have hwm : 1 < (w + ((m + 1 : ℕ) : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    rw [polylogMeromorphic_eq_polylog (by omega) hz hwm]; ring
  refine (hasSum_translationTerm_of_eq_on_re_gt_one hq hz hb hk F hF A (k : ℝ)
    hA heq s).congr_fun fun m ↦ ?_
  dsimp only [translationTerm, A]; ring

/-- Entire analytic continuation of the alternating translation formula to all $s \in \mathbb{C}$
for $q \ge 2$. -/
theorem polylogMeromorphic_translation_alt_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) =
      (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          (-1 : ℂ) ^ (m + 1) * pochhammerCoeff (m + 1) s *
              polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z / (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (m + 1) := by
  have h := (hasSum_polylogMeromorphic_translation_alt_all s hq hz hb hk).tsum_eq
  linear_combination -h

/-- Entire analytic continuation of the sum translation formula to all $s \in \mathbb{C}$ for
$q \ge 2$ in `HasSum` form. -/
theorem hasSum_polylogMeromorphic_translation_add_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), (z ^ h * (-1 : ℂ) ^ (m + 1) + z⁻¹ ^ h) * (h : ℂ) ^ (m + 1))
      (2 * polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) -
        ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) := by
  have h := (hasSum_polylogMeromorphic_translation_alt_all s hq hz hb hk).add
    (hasSum_polylogMeromorphic_translation_all s hq hz hb hk)
  rw [show (polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
      polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) =
    2 * polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s) by ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [sum_Icc_add_mul_pow]; ring

/-- Entire analytic continuation of the sum translation formula to all $s \in \mathbb{C}$ for
$q \ge 2$. -/
theorem polylogMeromorphic_translation_add_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    2 * polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) =
      (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k - 1),
              (z ^ h * (-1 : ℂ) ^ (m + 1) + z⁻¹ ^ h) * (h : ℂ) ^ (m + 1) := by
  have h := (hasSum_polylogMeromorphic_translation_add_all s hq hz hb hk).tsum_eq
  linear_combination -h

/-- Entire analytic continuation of the difference translation formula to all $s \in \mathbb{C}$
for $q \ge 2$ in `HasSum` form. -/
theorem hasSum_polylogMeromorphic_translation_sub_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    HasSum
      (fun m : ℕ ↦
        pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
            (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
          ∑ h ∈ Finset.Icc 1 (k - 1), (z ^ h * (-1 : ℂ) ^ (m + 1) - z⁻¹ ^ h) * (h : ℂ) ^ (m + 1))
      (-(∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s))) := by
  have h := (hasSum_polylogMeromorphic_translation_alt_all s hq hz hb hk).sub
    (hasSum_polylogMeromorphic_translation_all s hq hz hb hk)
  rw [show (polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) -
      ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) -
      polylogMeromorphic s z * (1 - (k : ℂ) ^ (-s)) =
    -(∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) by ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [sum_Icc_sub_mul_pow]; ring

/-- Entire analytic continuation of the difference translation formula to all $s \in \mathbb{C}$
for $q \ge 2$. -/
theorem polylogMeromorphic_translation_sub_all (s : ℂ) {z : ℂ} {q b k : ℕ} (hq : 2 ≤ q)
    (hz : IsPrimitiveRoot z q) (hb : 1 ≤ b) (hk : k = b * q + 1) :
    (0 : ℂ) =
      (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ (-s)) +
        ∑' m : ℕ,
          pochhammerCoeff (m + 1) s * polylogMeromorphic (s + ((m + 1 : ℕ) : ℂ)) z /
              (k : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) *
            ∑ h ∈ Finset.Icc 1 (k - 1),
              (z ^ h * (-1 : ℂ) ^ (m + 1) - z⁻¹ ^ h) * (h : ℂ) ^ (m + 1) := by
  have h := (hasSum_polylogMeromorphic_translation_sub_all s hq hz hb hk).tsum_eq
  linear_combination -h

end Papers.arxiv_2601_02921
