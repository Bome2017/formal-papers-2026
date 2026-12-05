module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Liu, "Two Legendre-symbol determinants
   of Sun and Bernoulli numbers", arXiv:2609.23684, https://arxiv.org/abs/2609.23684. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23684.BernoulliMatrix

import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution

/-!
# Entrywise Congruences Modulo $p$ for the $2 \times 2$ Stirling Matrices $A_p^{\pm}$

This module completes the generating-series proof of the congruences modulo $p$ for the $2 \times 2$
unsigned Stirling matrices `stirlingMatrixPlus p` and `stirlingMatrixMinus p` (`A_p^{\pm}`) in terms
of `bernoulliMatrixPlus ((p - 1) / 2)` and `bernoulliMatrixMinus ((p - 1) / 2)`, in Lean with
standard axioms:

1. **Power-series coefficient representations**: expresses every entry of $A_p^{\pm}$ as a scaled
   power-series coefficient of products involving $(F_{-\varepsilon} F_{-1})^{n+1}$, using
   `stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli` and the Euler operator
   `eulerOp`.
2. **Low-order differential identities and main congruences**: computes the required low-order
   Bernoulli-series coefficients and combines them with the modulo-$(p, X^{n+2})$ reductions from
   `Papers.arxiv_2609_23684.BernoulliMatrix` to obtain `stirlingMatrixPlus_qModEq`,
   `stirlingMatrixMinus_qModEq`, `stirlingMatrixPlus_map_zmod`, and
   `stirlingMatrixMinus_map_zmod`.

## Main declarations

* `Papers.arxiv_2609_23684.stirlingMatrixPlus_qModEq`,
  `Papers.arxiv_2609_23684.stirlingMatrixMinus_qModEq`
* `Papers.arxiv_2609_23684.stirlingMatrixPlus_map_zmod`,
  `Papers.arxiv_2609_23684.stirlingMatrixMinus_map_zmod`

## Source correspondence

* `article.tex`, `\label{lem:entries-Apm}` (lines 516–848):
  `stirlingMatrixPlus_qModEq`, `stirlingMatrixMinus_qModEq`,
  `stirlingMatrixPlus_map_zmod`, `stirlingMatrixMinus_map_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_23684

open Finset
open scoped Polynomial PowerSeries

/-! ### 1. Power-Series Coefficient Representations of $A_p^{\pm}$ -/

private lemma coeff_mul_eq_sum_range (f g : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff r f * PowerSeries.coeff (n - r) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma choose_ratio_diag {n r : ℕ} (hr : r ≤ n) :
    ((n.choose r : ℚ) * (n.choose (n - r) : ℚ)) / ((n + 1).choose r : ℚ) =
      (n.factorial : ℚ) / ((n : ℚ) + 1) *
        (1 + ((n - r : ℕ) : ℚ)) / ((r.factorial : ℚ) * ((n - r).factorial : ℚ)) := by
  have hr1 : r ≤ n + 1 := by omega
  have hch1 : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hch2 : ((n + 1).choose r : ℚ) * (r.factorial : ℚ) * ((n + 1 - r).factorial : ℚ) =
      ((n + 1).factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hr1
  have hfac_nr : ((n + 1 - r).factorial : ℚ) =
      (1 + ((n - r : ℕ) : ℚ)) * ((n - r).factorial : ℚ) := by
    rw [show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hfac_n : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hrfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hnrfac : ((n - r).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hchPos : (((n + 1).choose r : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hr1).ne'
  rw [Nat.choose_symm hr]
  field_simp [hrfac, hnrfac, hn1, hchPos]
  calc (n.choose r : ℚ) ^ 2 * ((n : ℚ) + 1) * (r.factorial : ℚ) * ((n - r).factorial : ℚ)
      = (n.choose r : ℚ) * ((n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ)) *
          ((n : ℚ) + 1) := by ring
    _ = (n.choose r : ℚ) * ((n + 1).factorial : ℚ) := by rw [hch1, hfac_n]; ring
    _ = (n.choose r : ℚ) *
          (((n + 1).choose r : ℚ) * (r.factorial : ℚ) * ((n + 1 - r).factorial : ℚ)) := by
        rw [hch2]
    _ = ((n + 1).choose r : ℚ) *
          ((n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ)) *
          (1 + ((n - r : ℕ) : ℚ)) := by rw [hfac_nr]; ring
    _ = ((n + 1).choose r : ℚ) * (n.factorial : ℚ) * (1 + ((n - r : ℕ) : ℚ)) := by rw [hch1]

private lemma choose_ratio_diag_shift {n s : ℕ} (hs : s ≤ n) :
    ((n.choose s : ℚ) * (n.choose (n - s) : ℚ)) / ((n + 1).choose (s + 1) : ℚ) =
      (n.factorial : ℚ) / ((n : ℚ) + 1) *
        (1 + (s : ℚ)) / ((s.factorial : ℚ) * ((n - s).factorial : ℚ)) := by
  have hsymm : (n + 1).choose (s + 1) = (n + 1).choose (n - s) := by
    rw [← Nat.choose_symm (by omega : s + 1 ≤ n + 1), show n + 1 - (s + 1) = n - s by omega]
  have h := choose_ratio_diag (Nat.sub_le n s)
  rw [Nat.sub_sub_self hs, mul_comm (n.choose (n - s) : ℚ),
    mul_comm ((n - s).factorial : ℚ)] at h
  rw [hsymm, h]

private lemma choose_ratio_upper {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((n.choose r : ℚ) * (n.choose (n + 1 - r) : ℚ)) / ((n + 1).choose r : ℚ) =
      ((n + 1).factorial : ℚ) / ((n : ℚ) + 1) ^ 2 * ((r : ℚ) * ((n + 1 - r : ℕ) : ℚ)) /
        ((r.factorial : ℚ) * ((n + 1 - r).factorial : ℚ)) := by
  have hch_r : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hrn
  have hch_q : (n.choose (n + 1 - r) : ℚ) * ((n + 1 - r).factorial : ℚ) *
      ((r - 1).factorial : ℚ) = (n.factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 - r ≤ n)
    rw [show n - (n + 1 - r) = r - 1 by omega] at h; exact_mod_cast h
  have hch_d : ((n + 1).choose r : ℚ) * (r.factorial : ℚ) * ((n + 1 - r).factorial : ℚ) =
      ((n + 1).factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac_r : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); simp [Nat.factorial_succ]
  have hfac_q : ((n + 1 - r).factorial : ℚ) =
      ((n + 1 - r : ℕ) : ℚ) * ((n - r).factorial : ℚ) := by
    rw [show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hfac_n : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hrfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hqfac : ((n + 1 - r).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - r))
  have hr1fac : ((r - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
  have hnrfac : ((n - r).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hchPos : (((n + 1).choose r : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hrfac, hqfac, hn1, hchPos]
  apply mul_right_cancel₀ (mul_ne_zero hr1fac hnrfac)
  calc (n.choose r : ℚ) * (n.choose (n + 1 - r) : ℚ) * ((n : ℚ) + 1) ^ 2 *
        (r.factorial : ℚ) * ((n + 1 - r).factorial : ℚ) *
        (((r - 1).factorial : ℚ) * ((n - r).factorial : ℚ))
      = ((n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ)) *
          ((n.choose (n + 1 - r) : ℚ) * ((n + 1 - r).factorial : ℚ) *
            ((r - 1).factorial : ℚ)) * ((n : ℚ) + 1) ^ 2 := by ring
    _ = ((n + 1).factorial : ℚ) * ((n + 1).factorial : ℚ) := by rw [hch_r, hch_q, hfac_n]; ring
    _ = ((n + 1).factorial : ℚ) *
          (((n + 1).choose r : ℚ) * (r.factorial : ℚ) * ((n + 1 - r).factorial : ℚ)) := by
        rw [hch_d]
    _ = ((n + 1).choose r : ℚ) * ((n + 1).factorial : ℚ) * (r : ℚ) * ((n + 1 - r : ℕ) : ℚ) *
          (((r - 1).factorial : ℚ) * ((n - r).factorial : ℚ)) := by
        rw [hfac_r, hfac_q]; ring

private lemma choose_ratio_lower {n s : ℕ} (hn1 : 1 ≤ n) (hs : s ≤ n - 1) :
    ((n.choose s : ℚ) * (n.choose (n - 1 - s) : ℚ)) / ((n + 1).choose (s + 1) : ℚ) =
      ((n : ℚ) / ((n : ℚ) + 1)) * ((n - 1).factorial : ℚ) /
        ((s.factorial : ℚ) * ((n - 1 - s).factorial : ℚ)) := by
  have hch_s : (n.choose s : ℚ) * (s.factorial : ℚ) * ((n - s).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n)
  have hch_q : (n.choose (n - 1 - s) : ℚ) * ((n - 1 - s).factorial : ℚ) *
      ((s + 1).factorial : ℚ) = (n.factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 - s ≤ n)
    rw [show n - (n - 1 - s) = s + 1 by omega] at h; exact_mod_cast h
  have hch_d : ((n + 1).choose (s + 1) : ℚ) * ((s + 1).factorial : ℚ) *
      ((n - s).factorial : ℚ) = ((n + 1).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : s + 1 ≤ n + 1)
    rw [show n + 1 - (s + 1) = n - s by omega] at h; exact_mod_cast h
  have hfac_n1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp [Nat.factorial_succ]
  have hsfac : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hqfac : ((n - 1 - s).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - s))
  have hs1fac : ((s + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + 1))
  have hnsfac : ((n - s).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s))
  have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hchPos : (((n + 1).choose (s + 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hsfac, hqfac, hn1_ne, hchPos]
  apply mul_right_cancel₀ (mul_ne_zero hs1fac hnsfac)
  calc (n.choose s : ℚ) * (n.choose (n - 1 - s) : ℚ) * ((n : ℚ) + 1) *
        (s.factorial : ℚ) * ((n - 1 - s).factorial : ℚ) *
        (((s + 1).factorial : ℚ) * ((n - s).factorial : ℚ))
      = ((n.choose s : ℚ) * (s.factorial : ℚ) * ((n - s).factorial : ℚ)) *
          ((n.choose (n - 1 - s) : ℚ) * ((n - 1 - s).factorial : ℚ) *
            ((s + 1).factorial : ℚ)) * ((n : ℚ) + 1) := by ring
    _ = ((n + 1).factorial : ℚ) * (n.factorial : ℚ) := by rw [hch_s, hch_q, hfac_n1]; ring
    _ = (((n + 1).choose (s + 1) : ℚ) * ((s + 1).factorial : ℚ) * ((n - s).factorial : ℚ)) *
          ((n : ℚ) * ((n - 1).factorial : ℚ)) := by rw [hch_d, hfac_n]
    _ = ((n + 1).choose (s + 1) : ℚ) * (n : ℚ) * ((n - 1).factorial : ℚ) *
          (((s + 1).factorial : ℚ) * ((n - s).factorial : ℚ)) := by ring

private lemma one_add_eulerOp_pow_of_ode {f g : ℚ⟦X⟧} (hf : eulerOp f = f * (1 - g)) (n : ℕ) :
    f ^ (n + 1) + eulerOp (f ^ (n + 1)) =
      PowerSeries.C ((n : ℚ) + 1) * (PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - g) * f ^ (n + 1) := by
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hC : PowerSeries.C ((n : ℚ) + 1) * PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) =
      1 + PowerSeries.C ((n : ℚ) + 1) := by
    rw [← map_mul, ← map_one (PowerSeries.C (R := ℚ)), ← map_add]
    congr 1; field_simp [hn1]; ring
  have hcast : ((n + 1 : ℕ) : ℚ⟦X⟧) = PowerSeries.C ((n : ℚ) + 1) := by
    rw [← map_natCast (PowerSeries.C (R := ℚ)), Nat.cast_add, Nat.cast_one]
  rw [eulerOp_pow, Nat.add_sub_cancel, hf, hcast, pow_succ]
  linear_combination f ^ n * f * hC.symm

private noncomputable def stirlingRaw (p : ℕ) (i j : Fin 2) (ε : ℚ) : ℚ :=
  let n := (p - 1) / 2
  ∑ r ∈ Finset.range (n + 2),
    (ε ^ ((r : ℤ) - (i : ℤ)) *
      (stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + (i : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) ((r : ℤ) - (j : ℤ) + 1) : ℚ)) / ((n + 1).choose r : ℚ)

private lemma stirlingMatrixPlus_eq_raw (p : ℕ) (i j : Fin 2) :
    stirlingMatrixPlus p i j = stirlingRaw p i j 1 := by
  simp [stirlingMatrixPlus_apply, stirlingRaw]

private lemma stirlingMatrixMinus_eq_raw (p : ℕ) (i j : Fin 2) :
    stirlingMatrixMinus p i j = stirlingRaw p i j (-1) := rfl

private lemma stirlingRaw_zero_zero_eq_coeff (p : ℕ) (ε : ℚ) :
    let n := (p - 1) / 2
    stirlingRaw p 0 0 ε =
      (n.factorial : ℚ) *
        PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
            (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)) := by
  dsimp only [stirlingRaw]
  set n := (p - 1) / 2
  rw [Finset.sum_range_succ]
  have htop : (ε ^ (((n + 1 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ)) *
      (stirlingFirstInt (n + 1) ((n : ℤ) - ((n + 1 : ℕ) : ℤ) + ((0 : Fin 2) : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) (((n + 1 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ) + 1) : ℚ)) /
      (((n + 1).choose (n + 1) : ℕ) : ℚ) = 0 := by
    have h0 : (n : ℤ) - ((n + 1 : ℕ) : ℤ) + ((0 : Fin 2) : ℤ) + 1 ≤ 0 := by
      change (n : ℤ) - ((n + 1 : ℕ) : ℤ) + 0 + 1 ≤ 0; omega
    rw [stirlingFirstInt_succ_of_nonpos h0, Nat.cast_zero, mul_zero, zero_mul, zero_div]
  rw [htop, add_zero]
  have hsum : ∑ r ∈ Finset.range (n + 1),
      (ε ^ ((r : ℤ) - ((0 : Fin 2) : ℤ)) *
        (stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + ((0 : Fin 2) : ℤ) + 1) : ℚ) *
        (stirlingFirstInt (n + 1) ((r : ℤ) - ((0 : Fin 2) : ℤ) + 1) : ℚ)) /
        (((n + 1).choose r : ℕ) : ℚ) =
      ((n.factorial : ℚ) / ((n : ℚ) + 1)) *
        ∑ r ∈ Finset.range (n + 1),
          PowerSeries.coeff r (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) ^ (n + 1)) *
            PowerSeries.coeff (n - r)
              (bernoulliNeg ^ (n + 1) + eulerOp (bernoulliNeg ^ (n + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h0z : (r : ℤ) - ((0 : Fin 2) : ℤ) = (r : ℤ) := sub_zero _
    have h1 : (n : ℤ) - (r : ℤ) + ((0 : Fin 2) : ℤ) + 1 = ((n - r + 1 : ℕ) : ℤ) := by
      change (n : ℤ) - (r : ℤ) + 0 + 1 = _; omega
    have h2 : (r : ℤ) - ((0 : Fin 2) : ℤ) + 1 = ((n - (n - r) + 1 : ℕ) : ℤ) := by
      change (r : ℤ) - 0 + 1 = _; omega
    rw [h1, h2, h0z, zpow_natCast, stirlingFirstInt_natCast, stirlingFirstInt_natCast,
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli hrn,
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli (Nat.sub_le n r)]
    have hmul_eq : (ε ^ r *
        ((-1 : ℚ) ^ r * (n.choose r : ℚ) * higherOrderBernoulli (n + 1) r) *
        ((-1 : ℚ) ^ (n - r) * (n.choose (n - r) : ℚ) *
          higherOrderBernoulli (n + 1) (n - r))) / (((n + 1).choose r : ℕ) : ℚ) =
        (-ε) ^ r * (((n.choose r : ℚ) * (n.choose (n - r) : ℚ)) / ((n + 1).choose r : ℚ)) *
          higherOrderBernoulli (n + 1) r *
          ((-1 : ℚ) ^ (n - r) * higherOrderBernoulli (n + 1) (n - r)) := by
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hmul_eq, choose_ratio_diag hrn, map_add, coeff_eulerOp,
      coeff_rescale_bernoulli_pow (-ε)]
    have hbn : PowerSeries.coeff (n - r) (bernoulliNeg ^ (n + 1)) =
        (-1 : ℚ) ^ (n - r) * higherOrderBernoulli (n + 1) (n - r) /
          ((n - r).factorial : ℚ) :=
      coeff_rescale_bernoulli_pow (-1 : ℚ) (n + 1) (n - r)
    rw [hbn]
    ring
  rw [hsum, ← coeff_mul_eq_sum_range, one_add_eulerOp_pow_of_ode eulerOp_bernoulliNeg]
  have hprod : PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) ^ (n + 1) *
      (PowerSeries.C ((n : ℚ) + 1) *
        (PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
        bernoulliNeg ^ (n + 1)) =
      PowerSeries.C ((n : ℚ) + 1) *
        ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
          (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)) := by
    rw [mul_pow]; ring
  rw [hprod, PowerSeries.coeff_C_mul]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hn1]

private lemma stirlingRaw_zero_one_eq_coeff (p : ℕ) {ε : ℚ} (hε : ε = 1 ∨ ε = -1) :
    let n := (p - 1) / 2
    stirlingRaw p 0 1 ε =
      ((n + 1).factorial : ℚ) *
        PowerSeries.coeff (n + 1)
          ((1 - PowerSeries.rescale ε (bernoulliPowerSeries ℚ)) * (1 - bernoulliPowerSeries ℚ) *
            (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)) := by
  dsimp only [stirlingRaw]
  set n := (p - 1) / 2
  have hsum : ∑ r ∈ Finset.range (n + 2),
      (ε ^ ((r : ℤ) - ((0 : Fin 2) : ℤ)) *
        (stirlingFirstInt (n + 1) ((n : ℤ) - (r : ℤ) + ((0 : Fin 2) : ℤ) + 1) : ℚ) *
        (stirlingFirstInt (n + 1) ((r : ℤ) - ((1 : Fin 2) : ℤ) + 1) : ℚ)) /
        (((n + 1).choose r : ℕ) : ℚ) =
      (((n + 1).factorial : ℚ) / ((n : ℚ) + 1) ^ 2) *
        ∑ r ∈ Finset.range (n + 2),
          PowerSeries.coeff r
              (eulerOp (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) ^ (n + 1))) *
            PowerSeries.coeff (n + 1 - r) (eulerOp (bernoulliNeg ^ (n + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases eq_or_ne r 0 with rfl | hr0
    · have h0 : ((0 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) + 1 ≤ 0 := by
        change (0 : ℤ) - 1 + 1 ≤ 0; omega
      rw [stirlingFirstInt_succ_of_nonpos h0, coeff_eulerOp _ 0]; simp
    rcases eq_or_ne r (n + 1) with rfl | hrtop
    · have h1 : (n : ℤ) - ((n + 1 : ℕ) : ℤ) + ((0 : Fin 2) : ℤ) + 1 = 0 := by
        change (n : ℤ) - ((n + 1 : ℕ) : ℤ) + 0 + 1 = 0; omega
      rw [h1, stirlingFirstInt_succ_of_nonpos le_rfl, Nat.sub_self, coeff_eulerOp _ 0]; simp
    have h0z : (r : ℤ) - ((0 : Fin 2) : ℤ) = (r : ℤ) := sub_zero _
    have h1 : (n : ℤ) - (r : ℤ) + ((0 : Fin 2) : ℤ) + 1 = ((n - r + 1 : ℕ) : ℤ) := by
      change (n : ℤ) - (r : ℤ) + 0 + 1 = _; omega
    have h2 : (r : ℤ) - ((1 : Fin 2) : ℤ) + 1 = ((n - (n + 1 - r) + 1 : ℕ) : ℤ) := by
      change (r : ℤ) - 1 + 1 = _; omega
    rw [h1, h2, h0z, zpow_natCast, stirlingFirstInt_natCast, stirlingFirstInt_natCast,
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli (by omega : r ≤ n),
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli (by omega : n + 1 - r ≤ n)]
    have hmul_eq : (ε ^ r *
        ((-1 : ℚ) ^ r * (n.choose r : ℚ) * higherOrderBernoulli (n + 1) r) *
        ((-1 : ℚ) ^ (n + 1 - r) * (n.choose (n + 1 - r) : ℚ) *
          higherOrderBernoulli (n + 1) (n + 1 - r))) / (((n + 1).choose r : ℕ) : ℚ) =
        (-ε) ^ r *
          (((n.choose r : ℚ) * (n.choose (n + 1 - r) : ℚ)) / ((n + 1).choose r : ℚ)) *
          higherOrderBernoulli (n + 1) r *
          ((-1 : ℚ) ^ (n + 1 - r) * higherOrderBernoulli (n + 1) (n + 1 - r)) := by
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hmul_eq, choose_ratio_upper (by omega : 1 ≤ r) (by omega : r ≤ n),
      coeff_eulerOp, coeff_eulerOp, coeff_rescale_bernoulli_pow (-ε)]
    have hbn : PowerSeries.coeff (n + 1 - r) (bernoulliNeg ^ (n + 1)) =
        (-1 : ℚ) ^ (n + 1 - r) * higherOrderBernoulli (n + 1) (n + 1 - r) /
          ((n + 1 - r).factorial : ℚ) :=
      coeff_rescale_bernoulli_pow (-1 : ℚ) (n + 1) (n + 1 - r)
    rw [hbn]
    ring
  rw [hsum, show n + 2 = (n + 1) + 1 from rfl, ← coeff_mul_eq_sum_range, eulerOp_pow, eulerOp_pow,
    Nat.add_sub_cancel, eulerOp_rescale_bernoulli hε, eulerOp_bernoulliNeg]
  have hcast : ((n + 1 : ℕ) : ℚ⟦X⟧) = PowerSeries.C ((n : ℚ) + 1) := by
    rw [← map_natCast (PowerSeries.C (R := ℚ)), Nat.cast_add, Nat.cast_one]
  have hprod : (PowerSeries.C ((n : ℚ) + 1) *
        PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) ^ n *
        (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) *
          (1 - PowerSeries.rescale ε (bernoulliPowerSeries ℚ)))) *
      (PowerSeries.C ((n : ℚ) + 1) * bernoulliNeg ^ n *
        (bernoulliNeg * (1 - bernoulliPowerSeries ℚ))) =
      PowerSeries.C (((n : ℚ) + 1) ^ 2) *
        ((1 - PowerSeries.rescale ε (bernoulliPowerSeries ℚ)) * (1 - bernoulliPowerSeries ℚ) *
          (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)) := by
    rw [map_pow, mul_pow, pow_succ, pow_succ]; ring
  rw [hcast, hprod, PowerSeries.coeff_C_mul]
  have hn1 : ((n : ℚ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  field_simp [hn1]

private lemma stirlingRaw_one_zero_eq_coeff {p : ℕ} (hp : 3 < p) (ε : ℚ) :
    let n := (p - 1) / 2
    stirlingRaw p 1 0 ε =
      ((n : ℚ) / ((n : ℚ) + 1)) * ((n - 1).factorial : ℚ) *
        PowerSeries.coeff (n - 1)
          ((PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)) := by
  dsimp only [stirlingRaw]
  set n := (p - 1) / 2
  have hn1 : 1 ≤ n := by omega
  rw [Finset.sum_range_succ' _ (n + 1)]
  have hbot : (ε ^ (((0 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ)) *
      (stirlingFirstInt (n + 1) ((n : ℤ) - ((0 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) (((0 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ) + 1) : ℚ)) /
      (((n + 1).choose 0 : ℕ) : ℚ) = 0 := by
    have hgt : ((n + 1 : ℕ) : ℤ) < (n : ℤ) - ((0 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1 := by
      change ((n + 1 : ℕ) : ℤ) < (n : ℤ) - 0 + 1 + 1; omega
    rw [stirlingFirstInt_of_gt hgt]; simp
  rw [hbot, add_zero, Finset.sum_range_succ]
  have htop : (ε ^ (((n + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ)) *
      (stirlingFirstInt (n + 1) ((n : ℤ) - ((n + 1 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) (((n + 1 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ) + 1) : ℚ)) /
      (((n + 1).choose (n + 1) : ℕ) : ℚ) = 0 := by
    have hgt : ((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ) + 1 := by
      change ((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) - 0 + 1; omega
    rw [stirlingFirstInt_of_gt hgt]; simp
  rw [htop, add_zero]
  have hsum : ∑ s ∈ Finset.range n,
      (ε ^ (((s + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ)) *
        (stirlingFirstInt (n + 1) ((n : ℤ) - ((s + 1 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1) : ℚ) *
        (stirlingFirstInt (n + 1) (((s + 1 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ) + 1) : ℚ)) /
        (((n + 1).choose (s + 1) : ℕ) : ℚ) =
      ((n : ℚ) / ((n : ℚ) + 1)) * ((n - 1).factorial : ℚ) *
        ∑ s ∈ Finset.range n,
          PowerSeries.coeff s (PowerSeries.rescale (-ε) (bernoulliPowerSeries ℚ) ^ (n + 1)) *
            PowerSeries.coeff (n - 1 - s) (bernoulliNeg ^ (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsle : s ≤ n - 1 := by have := Finset.mem_range.mp hs; omega
    have h0z : ((s + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) = (s : ℤ) := by
      change ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ); omega
    have h1 : (n : ℤ) - ((s + 1 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1 =
        ((n - s + 1 : ℕ) : ℤ) := by
      change (n : ℤ) - ((s + 1 : ℕ) : ℤ) + 1 + 1 = _; omega
    have h2 : ((s + 1 : ℕ) : ℤ) - ((0 : Fin 2) : ℤ) + 1 =
        ((n - (n - 1 - s) + 1 : ℕ) : ℤ) := by
      change ((s + 1 : ℕ) : ℤ) - 0 + 1 = _; omega
    rw [h1, h2, h0z, zpow_natCast, stirlingFirstInt_natCast, stirlingFirstInt_natCast,
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli (by omega : s ≤ n),
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli (by omega : n - 1 - s ≤ n)]
    have hmul_eq : (ε ^ s *
        ((-1 : ℚ) ^ s * (n.choose s : ℚ) * higherOrderBernoulli (n + 1) s) *
        ((-1 : ℚ) ^ (n - 1 - s) * (n.choose (n - 1 - s) : ℚ) *
          higherOrderBernoulli (n + 1) (n - 1 - s))) / (((n + 1).choose (s + 1) : ℕ) : ℚ) =
        (-ε) ^ s *
          (((n.choose s : ℚ) * (n.choose (n - 1 - s) : ℚ)) / ((n + 1).choose (s + 1) : ℚ)) *
          higherOrderBernoulli (n + 1) s *
          ((-1 : ℚ) ^ (n - 1 - s) * higherOrderBernoulli (n + 1) (n - 1 - s)) := by
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hmul_eq, choose_ratio_lower hn1 hsle, coeff_rescale_bernoulli_pow (-ε)]
    have hbn : PowerSeries.coeff (n - 1 - s) (bernoulliNeg ^ (n + 1)) =
        (-1 : ℚ) ^ (n - 1 - s) * higherOrderBernoulli (n + 1) (n - 1 - s) /
          ((n - 1 - s).factorial : ℚ) :=
      coeff_rescale_bernoulli_pow (-1 : ℚ) (n + 1) (n - 1 - s)
    rw [hbn]
    ring
  rw [hsum, show range n = range ((n - 1) + 1) by congr 1; omega,
    ← coeff_mul_eq_sum_range, mul_pow]

private lemma stirlingMatrixPlus_one_one_eq_zero_zero (p : ℕ) :
    stirlingMatrixPlus p 1 1 = stirlingMatrixPlus p 0 0 := by
  rw [stirlingMatrixPlus_apply, stirlingMatrixPlus_apply]
  set n := (p - 1) / 2
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show n + 2 - 1 - r = n + 1 - r by omega, Nat.choose_symm hrle]
  have h1 : (n : ℤ) - ((n + 1 - r : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1 =
      (r : ℤ) - ((0 : Fin 2) : ℤ) + 1 := by
    change (n : ℤ) - ((n + 1 - r : ℕ) : ℤ) + 1 + 1 = (r : ℤ) - 0 + 1; omega
  have h2 : ((n + 1 - r : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) + 1 =
      (n : ℤ) - (r : ℤ) + ((0 : Fin 2) : ℤ) + 1 := by
    change ((n + 1 - r : ℕ) : ℤ) - 1 + 1 = (n : ℤ) - (r : ℤ) + 0 + 1; omega
  rw [h1, h2, mul_comm]

private lemma stirlingMatrixMinus_one_one_eq_coeff (p : ℕ) :
    let n := (p - 1) / 2
    stirlingMatrixMinus p 1 1 =
      (n.factorial : ℚ) *
        PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliNeg) *
            (bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1)) := by
  dsimp only
  rw [stirlingMatrixMinus_apply]
  set n := (p - 1) / 2
  rw [Finset.sum_range_succ' _ (n + 1)]
  have hbot : ((-1 : ℚ) ^ (((0 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ)) *
      (stirlingFirstInt (n + 1) ((n : ℤ) - ((0 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1) : ℚ) *
      (stirlingFirstInt (n + 1) (((0 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) + 1) : ℚ)) /
      (((n + 1).choose 0 : ℕ) : ℚ) = 0 := by
    have hgt : ((n + 1 : ℕ) : ℤ) < (n : ℤ) - ((0 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1 := by
      change ((n + 1 : ℕ) : ℤ) < (n : ℤ) - 0 + 1 + 1; omega
    rw [stirlingFirstInt_of_gt hgt]; simp
  rw [hbot, add_zero]
  have hsum : ∑ s ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (((s + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ)) *
        (stirlingFirstInt (n + 1) ((n : ℤ) - ((s + 1 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1) : ℚ) *
        (stirlingFirstInt (n + 1) (((s + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) + 1) : ℚ)) /
        (((n + 1).choose (s + 1) : ℕ) : ℚ) =
      ((n.factorial : ℚ) / ((n : ℚ) + 1)) *
        ∑ s ∈ Finset.range (n + 1),
          PowerSeries.coeff s
            (bernoulliPowerSeries ℚ ^ (n + 1) + eulerOp (bernoulliPowerSeries ℚ ^ (n + 1))) *
            PowerSeries.coeff (n - s) (bernoulliNeg ^ (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h0z : ((s + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) = (s : ℤ) := by
      change ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ); omega
    have h1 : (n : ℤ) - ((s + 1 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) + 1 =
        ((n - s + 1 : ℕ) : ℤ) := by
      change (n : ℤ) - ((s + 1 : ℕ) : ℤ) + 1 + 1 = _; omega
    have h2 : ((s + 1 : ℕ) : ℤ) - ((1 : Fin 2) : ℤ) + 1 =
        ((n - (n - s) + 1 : ℕ) : ℤ) := by
      change ((s + 1 : ℕ) : ℤ) - 1 + 1 = _; omega
    rw [h1, h2, h0z, zpow_natCast, stirlingFirstInt_natCast, stirlingFirstInt_natCast,
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli hsn,
      stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli (Nat.sub_le n s)]
    have hsign : (-1 : ℚ) ^ s * (-1 : ℚ) ^ s = 1 := by rw [← mul_pow]; norm_num
    have hmul_eq : ((-1 : ℚ) ^ s *
        ((-1 : ℚ) ^ s * (n.choose s : ℚ) * higherOrderBernoulli (n + 1) s) *
        ((-1 : ℚ) ^ (n - s) * (n.choose (n - s) : ℚ) *
          higherOrderBernoulli (n + 1) (n - s))) / (((n + 1).choose (s + 1) : ℕ) : ℚ) =
        ((-1 : ℚ) ^ s * (-1 : ℚ) ^ s) *
          (((n.choose s : ℚ) * (n.choose (n - s) : ℚ)) / ((n + 1).choose (s + 1) : ℚ)) *
          higherOrderBernoulli (n + 1) s *
          ((-1 : ℚ) ^ (n - s) * higherOrderBernoulli (n + 1) (n - s)) := by ring
    rw [hmul_eq, hsign, one_mul, choose_ratio_diag_shift hsn, map_add, coeff_eulerOp,
      ← higherOrderBernoulli_div_factorial]
    have hbn : PowerSeries.coeff (n - s) (bernoulliNeg ^ (n + 1)) =
        (-1 : ℚ) ^ (n - s) * higherOrderBernoulli (n + 1) (n - s) / ((n - s).factorial : ℚ) :=
      coeff_rescale_bernoulli_pow (-1 : ℚ) (n + 1) (n - s)
    rw [hbn]
    ring
  rw [hsum, ← coeff_mul_eq_sum_range, one_add_eulerOp_pow_of_ode eulerOp_bernoulliPowerSeries]
  have hprod : (PowerSeries.C ((n : ℚ) + 1) *
        (PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliNeg) *
        bernoulliPowerSeries ℚ ^ (n + 1)) * bernoulliNeg ^ (n + 1) =
      PowerSeries.C ((n : ℚ) + 1) *
        ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliNeg) *
          (bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1)) := by
    rw [mul_pow]; ring
  rw [hprod, PowerSeries.coeff_C_mul]
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hn1]

/-! ### 2. Low-Order Coefficient Identities and Main Congruences -/

private lemma factorial_mul_coeff_bernoulliPowerSeries (k : ℕ) :
    (k.factorial : ℚ) * PowerSeries.coeff k (bernoulliPowerSeries ℚ) = _root_.bernoulli k := by
  rw [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private lemma factorial_mul_coeff_bernoulliNeg (k : ℕ) :
    (k.factorial : ℚ) * PowerSeries.coeff k bernoulliNeg = (-1 : ℚ) ^ k * _root_.bernoulli k := by
  rw [bernoulliNeg_def, PowerSeries.coeff_rescale, mul_left_comm,
    factorial_mul_coeff_bernoulliPowerSeries]

private lemma factorial_mul_coeff_bernoulli_mul_neg (k : ℕ) :
    (k.factorial : ℚ) * PowerSeries.coeff k (bernoulliPowerSeries ℚ * bernoulliNeg) =
      (1 - (k : ℚ)) * _root_.bernoulli k := by
  have hid : bernoulliPowerSeries ℚ * bernoulliNeg =
      bernoulliPowerSeries ℚ - eulerOp (bernoulliPowerSeries ℚ) := by
    rw [eulerOp_bernoulliPowerSeries]; ring
  rw [hid, map_sub, coeff_eulerOp, mul_sub, ← mul_assoc (k.factorial : ℚ) (k : ℚ),
    mul_comm (k.factorial : ℚ) (k : ℚ), mul_assoc, factorial_mul_coeff_bernoulliPowerSeries]
  ring

private lemma neg_one_pow_mul_bernoulli_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (-1 : ℚ) ^ m * _root_.bernoulli m = _root_.bernoulli m := by
  rcases m.even_or_odd with heven | hodd
  · rw [heven.neg_one_pow, one_mul]
  · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]

private lemma coeff_one_sub_F_sq_mul_neg {n : ℕ} (hn : 2 ≤ n) :
    ((n + 1).factorial : ℚ) *
      PowerSeries.coeff (n + 1) ((1 - bernoulliPowerSeries ℚ) ^ 2 * bernoulliNeg) =
      (((n : ℚ) + 1) / 2) * (((n : ℚ) + 2) * _root_.bernoulli (n + 1) +
        ((n : ℚ) - 1) * _root_.bernoulli n) := by
  have hid : (2 : ℚ⟦X⟧) * ((1 - bernoulliNeg) ^ 2 * bernoulliPowerSeries ℚ) =
      eulerOp (eulerOp (bernoulliPowerSeries ℚ)) + eulerOp (bernoulliPowerSeries ℚ) -
        PowerSeries.X * eulerOp (bernoulliPowerSeries ℚ) +
        PowerSeries.X * bernoulliPowerSeries ℚ := by
    let F := bernoulliPowerSeries ℚ
    have h1 : eulerOp F = F * (1 - bernoulliNeg) := eulerOp_bernoulliPowerSeries
    have h2 : eulerOp (eulerOp F) =
        eulerOp F * (1 - bernoulliNeg) - F * eulerOp bernoulliNeg := by
      conv_lhs => rw [h1]
      rw [eulerOp_mul, eulerOp_sub, eulerOp_one, zero_sub, mul_neg, ← sub_eq_add_neg]
    rw [h2, eulerOp_bernoulliNeg]
    have hX : PowerSeries.X = bernoulliNeg - F := by linear_combination -bernoulliNeg_eq_add_X
    rw [hX, h1]; change 2 * ((1 - bernoulliNeg) ^ 2 * F) = _; ring
  have hc := congrArg (fun S : ℚ⟦X⟧ ↦ ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) S) hid
  change ((n + 1).factorial : ℚ) *
      PowerSeries.coeff (n + 1) (PowerSeries.C 2 *
        ((1 - bernoulliNeg) ^ 2 * bernoulliPowerSeries ℚ)) = _ at hc
  rw [PowerSeries.coeff_C_mul, map_add, map_sub, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, coeff_eulerOp, coeff_eulerOp, coeff_eulerOp] at hc
  have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 := factorial_mul_coeff_bernoulliPowerSeries (n + 1)
  have h0 := factorial_mul_coeff_bernoulliPowerSeries n
  have hval : ((n + 1).factorial : ℚ) *
      PowerSeries.coeff (n + 1) ((1 - bernoulliNeg) ^ 2 * bernoulliPowerSeries ℚ) =
      (((n : ℚ) + 1) / 2) * (((n : ℚ) + 2) * _root_.bernoulli (n + 1) +
        (1 - (n : ℚ)) * _root_.bernoulli n) := by
    have h1' : ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (bernoulliPowerSeries ℚ) =
        _root_.bernoulli (n + 1) := h1
    have h0' : ((n + 1).factorial : ℚ) * PowerSeries.coeff n (bernoulliPowerSeries ℚ) =
        ((n : ℚ) + 1) * _root_.bernoulli n := by
      rw [hfac, mul_assoc, h0]
    push_cast at hc
    rw [show ((n + 1).factorial : ℚ) *
          (2 * PowerSeries.coeff (n + 1) ((1 - bernoulliNeg) ^ 2 * bernoulliPowerSeries ℚ)) =
          2 * (((n + 1).factorial : ℚ) *
            PowerSeries.coeff (n + 1) ((1 - bernoulliNeg) ^ 2 * bernoulliPowerSeries ℚ)) by ring,
      show ((n + 1).factorial : ℚ) *
          (((n : ℚ) + 1) * (((n : ℚ) + 1) * PowerSeries.coeff (n + 1) (bernoulliPowerSeries ℚ)) +
            ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) (bernoulliPowerSeries ℚ) -
            (n : ℚ) * PowerSeries.coeff n (bernoulliPowerSeries ℚ) +
            PowerSeries.coeff n (bernoulliPowerSeries ℚ)) =
          ((n : ℚ) + 1) * ((n : ℚ) + 2) *
            (((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) (bernoulliPowerSeries ℚ)) +
          (1 - (n : ℚ)) *
            (((n + 1).factorial : ℚ) * PowerSeries.coeff n (bernoulliPowerSeries ℚ)) by ring,
      h1', h0'] at hc
    linarith
  have hres : (1 - bernoulliPowerSeries ℚ) ^ 2 * bernoulliNeg =
      PowerSeries.rescale (-1 : ℚ) ((1 - bernoulliNeg) ^ 2 * bernoulliPowerSeries ℚ) := by
    rw [map_mul, map_pow, map_sub, map_one, rescale_neg_one_bernoulliNeg]; rfl
  rw [hres, PowerSeries.coeff_rescale, mul_left_comm, hval]
  have hb1 : (-1 : ℚ) ^ (n + 1) * _root_.bernoulli (n + 1) = _root_.bernoulli (n + 1) :=
    neg_one_pow_mul_bernoulli_of_two_le (by omega)
  have hb0 : (-1 : ℚ) ^ (n + 1) * _root_.bernoulli n = -_root_.bernoulli n := by
    rw [pow_succ, mul_right_comm, neg_one_pow_mul_bernoulli_of_two_le hn]; ring
  linear_combination (((n : ℚ) + 1) / 2) * ((n : ℚ) + 2) * hb1 +
    (((n : ℚ) + 1) / 2) * (1 - (n : ℚ)) * hb0

private lemma factorial_mul_coeff_bernoulliPoly_half (k : ℕ) :
    (k.factorial : ℚ) *
      PowerSeries.coeff k (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (Polynomial.bernoulli k).eval (1 / 2 : ℚ) := by
  rw [PowerSeries.coeff_higherOrderBernoulliPoly, Polynomial.higherOrderBernoulli_one_left,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

private lemma eulerOp_bernoulliPoly_half :
    2 * eulerOp (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (2 - 2 * bernoulliNeg + PowerSeries.X) *
        PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ) := by
  have hH : PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ) =
      bernoulliPowerSeries ℚ * PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, pow_one]
  have hC2 : (2 : ℚ⟦X⟧) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_mul]; norm_num
  rw [hH, eulerOp_mul, eulerOp_bernoulliPowerSeries, eulerOp_rescale_exp]
  linear_combination PowerSeries.X * bernoulliPowerSeries ℚ *
    PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) * hC2

private lemma two_mul_bernoulliNeg_mul_half :
    2 * (bernoulliNeg * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (2 + PowerSeries.X) * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ) -
        2 * eulerOp (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) := by
  rw [eulerOp_bernoulliPoly_half]; ring

private lemma two_mul_bernoulli_mul_half :
    2 * (bernoulliPowerSeries ℚ * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (2 - PowerSeries.X) * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ) -
        2 * eulerOp (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) := by
  have hX : bernoulliPowerSeries ℚ = bernoulliNeg - PowerSeries.X := by
    linear_combination -bernoulliNeg_eq_add_X
  rw [hX, sub_mul, mul_sub, two_mul_bernoulliNeg_mul_half]; ring

private lemma factorial_mul_coeff_bernoulliNeg_mul_half {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℚ) *
      PowerSeries.coeff n (bernoulliNeg * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (1 - (n : ℚ)) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) +
        ((n : ℚ) / 2) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hc := congrArg (fun S : ℚ⟦X⟧ ↦ ((m + 1).factorial : ℚ) * PowerSeries.coeff (m + 1) S)
      two_mul_bernoulliNeg_mul_half
    change ((m + 1).factorial : ℚ) *
        PowerSeries.coeff (m + 1) (PowerSeries.C 2 *
          (bernoulliNeg * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ))) = _ at hc
    rw [PowerSeries.coeff_C_mul, add_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul] at hc
    change ((m + 1).factorial : ℚ) * _ = ((m + 1).factorial : ℚ) * _ at hc
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, coeff_eulerOp] at hc
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 := factorial_mul_coeff_bernoulliPoly_half (m + 1)
    have h0 := factorial_mul_coeff_bernoulliPoly_half m
    rw [Nat.succ_sub_one]; push_cast at hc h1 ⊢
    linear_combination (1 / 2 : ℚ) * hc - (m : ℚ) * h1 +
      ((1 : ℚ) / 2) * (hfac *
        PowerSeries.coeff m (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) +
        ((m : ℚ) + 1) * h0)

private lemma factorial_mul_coeff_bernoulli_mul_half {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℚ) *
      PowerSeries.coeff n
        (bernoulliPowerSeries ℚ * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (1 - (n : ℚ)) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) -
        ((n : ℚ) / 2) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hc := congrArg (fun S : ℚ⟦X⟧ ↦ ((m + 1).factorial : ℚ) * PowerSeries.coeff (m + 1) S)
      two_mul_bernoulli_mul_half
    change ((m + 1).factorial : ℚ) *
        PowerSeries.coeff (m + 1) (PowerSeries.C 2 *
          (bernoulliPowerSeries ℚ * PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ))) = _ at hc
    rw [PowerSeries.coeff_C_mul, sub_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul] at hc
    change ((m + 1).factorial : ℚ) * _ = ((m + 1).factorial : ℚ) * _ at hc
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, coeff_eulerOp] at hc
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 := factorial_mul_coeff_bernoulliPoly_half (m + 1)
    have h0 := factorial_mul_coeff_bernoulliPoly_half m
    rw [Nat.succ_sub_one]; push_cast at hc h1 ⊢
    linear_combination (1 / 2 : ℚ) * hc - (m : ℚ) * h1 -
      ((1 : ℚ) / 2) * (hfac *
        PowerSeries.coeff m (PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) +
        ((m : ℚ) + 1) * h0)

private lemma coeff_cross_bernoulliPoly_half {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1).factorial : ℚ) *
      PowerSeries.coeff (n + 1)
        ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) *
          PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
      (((n : ℚ) + 1) * ((n : ℚ) + 2) / 2) *
        (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) -
      ((n : ℚ) * ((n : ℚ) + 1) / 8) *
        (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := by
  let H := PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)
  have hid : 8 * ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) * H) =
      4 * eulerOp (eulerOp H) + 4 * eulerOp H - PowerSeries.X ^ 2 * H := by
    have h2θH : 2 * eulerOp H = (2 - 2 * bernoulliNeg + PowerSeries.X) * H :=
      eulerOp_bernoulliPoly_half
    have h2θ2H : 2 * eulerOp (eulerOp H) =
        (PowerSeries.X - 2 * eulerOp bernoulliNeg) * H +
          (2 - 2 * bernoulliNeg + PowerSeries.X) * eulerOp H := by
      have hderiv := congrArg eulerOp h2θH
      change eulerOp (PowerSeries.C 2 * eulerOp H) =
        eulerOp ((PowerSeries.C 2 - PowerSeries.C 2 * bernoulliNeg + PowerSeries.X) * H) at hderiv
      rw [eulerOp_C_mul, eulerOp_mul, eulerOp_add, eulerOp_sub, eulerOp_C,
        eulerOp_C_mul, eulerOp_X] at hderiv
      change 2 * eulerOp (eulerOp H) = _ at hderiv
      rw [hderiv]
      change (0 - 2 * eulerOp bernoulliNeg + PowerSeries.X) * H +
        (2 - 2 * bernoulliNeg + PowerSeries.X) * eulerOp H = _
      ring
    have h4θ2H : 4 * eulerOp (eulerOp H) =
        2 * (PowerSeries.X - 2 * eulerOp bernoulliNeg) * H +
          (2 - 2 * bernoulliNeg + PowerSeries.X) * (2 * eulerOp H) := by
      linear_combination 2 * h2θ2H
    have hX : PowerSeries.X = bernoulliNeg - bernoulliPowerSeries ℚ := by
      linear_combination -bernoulliNeg_eq_add_X
    rw [h4θ2H, show 4 * eulerOp H = 2 * (2 * eulerOp H) by ring, h2θH, eulerOp_bernoulliNeg]
    calc 8 * ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) * H)
        = (8 - 8 * bernoulliPowerSeries ℚ - 8 * bernoulliNeg +
            8 * bernoulliPowerSeries ℚ * bernoulliNeg) * H := by ring
      _ = 2 * (PowerSeries.X - 2 * (bernoulliNeg * (1 - bernoulliPowerSeries ℚ))) * H +
            (2 - 2 * bernoulliNeg + PowerSeries.X) *
              ((2 - 2 * bernoulliNeg + PowerSeries.X) * H) +
            2 * ((2 - 2 * bernoulliNeg + PowerSeries.X) * H) - PowerSeries.X ^ 2 * H := by
          rw [hX]; ring
  cases n with
  | zero => omega
  | succ m =>
    have hc := congrArg (fun S : ℚ⟦X⟧ ↦ ((m + 2).factorial : ℚ) * PowerSeries.coeff (m + 2) S) hid
    change ((m + 2).factorial : ℚ) *
        PowerSeries.coeff (m + 2) (PowerSeries.C 8 *
          ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) * H)) =
        ((m + 2).factorial : ℚ) *
        PowerSeries.coeff (m + 2) (PowerSeries.C 4 * eulerOp (eulerOp H) +
          PowerSeries.C 4 * eulerOp H - PowerSeries.X ^ 2 * H) at hc
    rw [PowerSeries.coeff_C_mul, map_sub, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, coeff_eulerOp, coeff_eulerOp,
      show m + 2 = 2 + m by omega, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (Nat.le_add_right 2 m), show 2 + m - 2 = m by omega] at hc
    have hfac2 : ((m + 2).factorial : ℚ) =
        ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
    have h2 : ((m + 2).factorial : ℚ) * PowerSeries.coeff (m + 2) H =
        (Polynomial.bernoulli (m + 2)).eval (1 / 2 : ℚ) :=
      factorial_mul_coeff_bernoulliPoly_half (m + 2)
    have h0 : ((m + 2).factorial : ℚ) * PowerSeries.coeff m H =
        ((m : ℚ) + 2) * ((m : ℚ) + 1) * (Polynomial.bernoulli m).eval (1 / 2 : ℚ) := by
      rw [hfac2, mul_assoc, factorial_mul_coeff_bernoulliPoly_half m]
    rw [show 2 + m = m + 2 by omega] at hc
    rw [show m.succ + 1 = m + 2 from rfl, Nat.succ_sub_one]
    push_cast at hc ⊢
    rw [show ((m + 2).factorial : ℚ) *
          (8 * PowerSeries.coeff (m + 2)
            ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) * H)) =
          8 * (((m + 2).factorial : ℚ) *
            PowerSeries.coeff (m + 2)
              ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) * H)) by ring,
      show ((m + 2).factorial : ℚ) *
          (4 * (((m : ℚ) + 2) * (((m : ℚ) + 2) * PowerSeries.coeff (m + 2) H)) +
            4 * (((m : ℚ) + 2) * PowerSeries.coeff (m + 2) H) - PowerSeries.coeff m H) =
          4 * (((m : ℚ) + 2) * ((m : ℚ) + 3)) *
            (((m + 2).factorial : ℚ) * PowerSeries.coeff (m + 2) H) -
          ((m + 2).factorial : ℚ) * PowerSeries.coeff m H by ring,
      h2, h0] at hc
    linarith

/-- Entrywise congruence modulo $p$ for the $2 \times 2$ unsigned Stirling matrix $A_p^+$: for
every prime $p > 3$ and $n = (p - 1) / 2$, `stirlingMatrixPlus p` is entrywise congruent modulo $p$
to `bernoulliMatrixPlus n`. -/
theorem stirlingMatrixPlus_qModEq {p : ℕ} [Fact p.Prime] (hp : 3 < p) (i j : Fin 2) :
    Rat.QModEq p (stirlingMatrixPlus p i j) (bernoulliMatrixPlus ((p - 1) / 2) i j) := by
  set n := (p - 1) / 2
  obtain ⟨_, hn2⟩ := prime_gt_three_two_mul_half_add_one hp
  have hpow := psModEqUpTo_bernoulliNeg_pow hp
  have hn_mod : Rat.QModEq p (n : ℚ) (-1 / 2 : ℚ) := qModEq_half_sub_one hp
  have hn_int : Rat.IsModIntegral p (n : ℚ) := Rat.isModIntegral_natCast p n
  have hn1_inv_mod : Rat.QModEq p (1 / ((n : ℚ) + 1)) (2 : ℚ) := qModEq_inv_half_add_one hp
  have hn1_inv_int : Rat.IsModIntegral p (1 / ((n : ℚ) + 1)) :=
    hn1_inv_mod.isModIntegral_left (Rat.isModIntegral_natCast p 2)
  have hc_int (a : ℤ) (e : ℕ) : Rat.IsModIntegral p ((a : ℚ) / (2 : ℚ) ^ e) :=
    isModIntegral_const_div_two_pow hp a e
  have hb_int {k : ℕ} (hk : k ≤ n + 1) : Rat.IsModIntegral p (_root_.bernoulli k) :=
    isModIntegral_bernoulli_of_le_half_succ hp hk
  have hhalf_int : Rat.IsModIntegral p (1 / 2 : ℚ) := by
    rw [show (1 / 2 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 1 by norm_num]; exact hc_int 1 1
  have h00 : Rat.QModEq p (stirlingMatrixPlus p 0 0) (bernoulliMatrixPlus n 0 0) := by
    rw [stirlingMatrixPlus_eq_raw, stirlingRaw_zero_zero_eq_coeff p 1,
      bernoulliMatrixPlus_zero_zero]
    have hcoeff : Rat.QModEq p
        (PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
            (PowerSeries.rescale (-1 : ℚ) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)))
        (PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) * bernoulliNeg)) :=
      psModEqUpTo_mul_left
        (psIntUpTo_sub (psIntUpTo_C ((Rat.isModIntegral_one p).add hn1_inv_int))
          (psIntUpTo_bernoulliPowerSeries hp))
        hpow n (by omega)
    have hmul := hcoeff.mul_left (Rat.isModIntegral_natCast p n.factorial)
    have hexact : (n.factorial : ℚ) *
        PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) * bernoulliNeg) =
        ((n : ℚ) + 1 / ((n : ℚ) + 1)) * _root_.bernoulli n := by
      rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_sub, ← mul_assoc,
        mul_comm (n.factorial : ℚ) (1 + _), mul_assoc, factorial_mul_coeff_bernoulliNeg,
        factorial_mul_coeff_bernoulli_mul_neg]
      have hb := neg_one_pow_mul_bernoulli_of_two_le hn2
      linear_combination (1 + 1 / ((n : ℚ) + 1)) * hb
    rw [hexact] at hmul
    have hcoef : Rat.QModEq p ((n : ℚ) + 1 / ((n : ℚ) + 1)) (3 / 2 : ℚ) := by
      simpa [show (-1 / 2 : ℚ) + 2 = 3 / 2 by norm_num] using hn_mod.add hn1_inv_mod
    exact hmul.trans (hcoef.mul_right (hb_int (by omega)))
  have h01 : Rat.QModEq p (stirlingMatrixPlus p 0 1) (bernoulliMatrixPlus n 0 1) := by
    rw [stirlingMatrixPlus_eq_raw, stirlingRaw_zero_one_eq_coeff p (Or.inl rfl),
      bernoulliMatrixPlus_zero_one]
    have hres : PowerSeries.rescale (1 : ℚ) (bernoulliPowerSeries ℚ) =
        bernoulliPowerSeries ℚ := by
      rw [PowerSeries.rescale_one, RingHom.id_apply]
    have hcoeff : Rat.QModEq p
        (PowerSeries.coeff (n + 1)
          ((1 - PowerSeries.rescale 1 (bernoulliPowerSeries ℚ)) * (1 - bernoulliPowerSeries ℚ) *
            (PowerSeries.rescale (-1 : ℚ) (bernoulliPowerSeries ℚ) * bernoulliNeg) ^ (n + 1)))
        (PowerSeries.coeff (n + 1) ((1 - bernoulliPowerSeries ℚ) ^ 2 * bernoulliNeg)) := by
      rw [hres, ← sq]
      exact psModEqUpTo_mul_left
        (psIntUpTo_pow (psIntUpTo_sub (psIntUpTo_one p (n + 2))
          (psIntUpTo_bernoulliPowerSeries hp)) 2)
        hpow (n + 1) (by omega)
    have hmul := hcoeff.mul_left (Rat.isModIntegral_natCast p (n + 1).factorial)
    rw [coeff_one_sub_F_sq_mul_neg hn2] at hmul
    have hc1 : Rat.QModEq p (((n : ℚ) + 1) / 2) (1 / 4 : ℚ) := by
      rw [div_eq_mul_inv]
      simpa [show ((-1 / 2 : ℚ) + 1) * 2⁻¹ = 1 / 4 by norm_num] using
        (hn_mod.add (Rat.QModEq.refl p 1)).mul_right hhalf_int
    have hc2 : Rat.QModEq p ((n : ℚ) + 2) (3 / 2 : ℚ) := by
      simpa [show (-1 / 2 : ℚ) + 2 = 3 / 2 by norm_num] using hn_mod.add (Rat.QModEq.refl p 2)
    have hc3 : Rat.QModEq p ((n : ℚ) - 1) (-3 / 2 : ℚ) := by
      simpa [show (-1 / 2 : ℚ) - 1 = -3 / 2 by norm_num] using hn_mod.sub (Rat.QModEq.refl p 1)
    have h32_int : Rat.IsModIntegral p (3 / 2 : ℚ) := by
      rw [show (3 / 2 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 1 by norm_num]; exact hc_int 3 1
    have hm32_int : Rat.IsModIntegral p (-3 / 2 : ℚ) := by
      rw [show (-3 / 2 : ℚ) = (-3 : ℤ) / (2 : ℚ) ^ 1 by norm_num]; exact hc_int (-3) 1
    have hinner := (hc2.mul_right (hb_int (by omega : n + 1 ≤ n + 1))).add
      (hc3.mul_right (hb_int (by omega : n ≤ n + 1)))
    have hprod := hc1.mul ((hn_int.add (Rat.isModIntegral_one p)).div_natCast two_ne_zero
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 hd; omega))
      ((h32_int.mul (hb_int le_rfl)).add (hm32_int.mul (hb_int (by omega : n ≤ n + 1)))) hinner
    rw [show (1 / 4 : ℚ) * ((3 / 2 : ℚ) * _root_.bernoulli (n + 1) +
        (-3 / 2 : ℚ) * _root_.bernoulli n) =
        (3 / 8 : ℚ) * (_root_.bernoulli (n + 1) - _root_.bernoulli n) by ring] at hprod
    exact hmul.trans hprod
  have h10 : Rat.QModEq p (stirlingMatrixPlus p 1 0) (bernoulliMatrixPlus n 1 0) := by
    rw [stirlingMatrixPlus_eq_raw, stirlingRaw_one_zero_eq_coeff hp 1,
      bernoulliMatrixPlus_one_zero]
    have hdiv_int : Rat.IsModIntegral p ((n : ℚ) / ((n : ℚ) + 1)) := by
      rw [div_eq_mul_inv, ← one_div]; exact hn_int.mul hn1_inv_int
    have hmul := ((hpow (n - 1) (by omega)).mul_left
      (Rat.isModIntegral_natCast p (n - 1).factorial)).mul_left hdiv_int
    rw [factorial_mul_coeff_bernoulliNeg, ← mul_assoc] at hmul
    have hrat : Rat.QModEq p ((n : ℚ) / ((n : ℚ) + 1)) (-1 : ℚ) := by
      rw [div_eq_mul_inv, ← one_div]
      simpa [show (-1 / 2 : ℚ) * 2 = -1 by norm_num] using
        hn_mod.mul hn_int (Rat.isModIntegral_natCast p 2) hn1_inv_mod
    have hsign : (-1 : ℚ) * ((-1 : ℚ) ^ (n - 1) * _root_.bernoulli (n - 1)) =
        (-1 : ℚ) ^ n * _root_.bernoulli (n - 1) := by
      rw [← mul_assoc, mul_comm (-1 : ℚ) ((-1 : ℚ) ^ (n - 1)), ← pow_succ,
        show n - 1 + 1 = n by omega]
    rw [← hsign]
    exact hmul.trans (hrat.mul_right (((Rat.isModIntegral_one p).neg.pow (n - 1)).mul
      (hb_int (by omega))))
  have h11 : Rat.QModEq p (stirlingMatrixPlus p 1 1) (bernoulliMatrixPlus n 1 1) := by
    rw [stirlingMatrixPlus_one_one_eq_zero_zero, bernoulliMatrixPlus_one_one,
      ← bernoulliMatrixPlus_zero_zero]
    exact h00
  fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11]

/-- Entrywise congruence modulo $p$ for the $2 \times 2$ signed Stirling matrix $A_p^-$: for
every prime $p > 3$ and $n = (p - 1) / 2$, `stirlingMatrixMinus p` is entrywise congruent modulo $p$
to `bernoulliMatrixMinus n`. -/
theorem stirlingMatrixMinus_qModEq {p : ℕ} [Fact p.Prime] (hp : 3 < p) (i j : Fin 2) :
    Rat.QModEq p (stirlingMatrixMinus p i j) (bernoulliMatrixMinus ((p - 1) / 2) i j) := by
  set n := (p - 1) / 2
  obtain ⟨_, hn2⟩ := prime_gt_three_two_mul_half_add_one hp
  have hn1 : 1 ≤ n := by omega
  have hpair := psModEqUpTo_bernoulliPair_pow hp
  have hn_mod : Rat.QModEq p (n : ℚ) (-1 / 2 : ℚ) := qModEq_half_sub_one hp
  have hn_int : Rat.IsModIntegral p (n : ℚ) := Rat.isModIntegral_natCast p n
  have hn1_inv_mod : Rat.QModEq p (1 / ((n : ℚ) + 1)) (2 : ℚ) := qModEq_inv_half_add_one hp
  have hn1_inv_int : Rat.IsModIntegral p (1 / ((n : ℚ) + 1)) :=
    hn1_inv_mod.isModIntegral_left (Rat.isModIntegral_natCast p 2)
  have hc_int (a : ℤ) (e : ℕ) : Rat.IsModIntegral p ((a : ℚ) / (2 : ℚ) ^ e) :=
    isModIntegral_const_div_two_pow hp a e
  have hb_int {k : ℕ} (hk : k ≤ n + 1) :
      Rat.IsModIntegral p ((Polynomial.bernoulli k).eval (1 / 2 : ℚ)) :=
    isModIntegral_bernoulli_eval_one_half hp hk
  have hhalf_int : Rat.IsModIntegral p (1 / 2 : ℚ) := by
    rw [show (1 / 2 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 1 by norm_num]; exact hc_int 1 1
  have hc_diag : Rat.QModEq p ((n : ℚ) + 1 / ((n : ℚ) + 1)) (3 / 2 : ℚ) := by
    simpa [show (-1 / 2 : ℚ) + 2 = 3 / 2 by norm_num] using hn_mod.add hn1_inv_mod
  have hc_nhalf : Rat.QModEq p ((n : ℚ) / 2) (-1 / 4 : ℚ) := by
    rw [div_eq_mul_inv]
    simpa [show (-1 / 2 : ℚ) * 2⁻¹ = -1 / 4 by norm_num] using hn_mod.mul_right hhalf_int
  have hres1 : PowerSeries.rescale (-(-1 : ℚ)) (bernoulliPowerSeries ℚ) =
      bernoulliPowerSeries ℚ := by
    rw [neg_neg, PowerSeries.rescale_one, RingHom.id_apply]
  have h00 : Rat.QModEq p (stirlingMatrixMinus p 0 0) (bernoulliMatrixMinus n 0 0) := by
    rw [stirlingMatrixMinus_eq_raw, stirlingRaw_zero_zero_eq_coeff p (-1),
      bernoulliMatrixMinus_zero_zero, hres1]
    have hcoeff : Rat.QModEq p
        (PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
            (bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1)))
        (PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
            PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ))) :=
      psModEqUpTo_mul_left
        (psIntUpTo_sub (psIntUpTo_C ((Rat.isModIntegral_one p).add hn1_inv_int))
          (psIntUpTo_bernoulliPowerSeries hp))
        hpair n (by omega)
    have hmul := hcoeff.mul_left (Rat.isModIntegral_natCast p n.factorial)
    have hexact : (n.factorial : ℚ) *
        PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliPowerSeries ℚ) *
            PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
        ((n : ℚ) + 1 / ((n : ℚ) + 1)) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) +
          ((n : ℚ) / 2) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := by
      rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_sub, ← mul_assoc,
        mul_comm (n.factorial : ℚ) (1 + _), mul_assoc,
        factorial_mul_coeff_bernoulliPoly_half, factorial_mul_coeff_bernoulli_mul_half hn1]
      ring
    rw [hexact] at hmul
    have hrhs := (hc_diag.mul_right (hb_int (by omega : n ≤ n + 1))).add
      (hc_nhalf.mul_right (hb_int (by omega : n - 1 ≤ n + 1)))
    rw [show (3 / 2 : ℚ) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) +
        (-1 / 4 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) =
        (3 / 2 : ℚ) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) -
        (1 / 4 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) by ring] at hrhs
    exact hmul.trans hrhs
  have h01 : Rat.QModEq p (stirlingMatrixMinus p 0 1) (bernoulliMatrixMinus n 0 1) := by
    rw [stirlingMatrixMinus_eq_raw, stirlingRaw_zero_one_eq_coeff p (Or.inr rfl),
      bernoulliMatrixMinus_zero_one, hres1]
    have hcoeff : Rat.QModEq p
        (PowerSeries.coeff (n + 1)
          ((1 - bernoulliNeg) * (1 - bernoulliPowerSeries ℚ) *
            (bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1)))
        (PowerSeries.coeff (n + 1)
          ((1 - bernoulliPowerSeries ℚ) * (1 - bernoulliNeg) *
            PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ))) := by
      rw [mul_comm (1 - bernoulliNeg) (1 - bernoulliPowerSeries ℚ)]
      exact psModEqUpTo_mul_left
        (psIntUpTo_mul
          (psIntUpTo_sub (psIntUpTo_one p (n + 2)) (psIntUpTo_bernoulliPowerSeries hp))
          (psIntUpTo_sub (psIntUpTo_one p (n + 2)) (psIntUpTo_bernoulliNeg hp)))
        hpair (n + 1) (by omega)
    have hmul := hcoeff.mul_left (Rat.isModIntegral_natCast p (n + 1).factorial)
    rw [coeff_cross_bernoulliPoly_half hn1] at hmul
    have h32_int : Rat.IsModIntegral p (3 / 2 : ℚ) := by
      rw [show (3 / 2 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 1 by norm_num]; exact hc_int 3 1
    have h18_int : Rat.IsModIntegral p (1 / 8 : ℚ) := by
      rw [show (1 / 8 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 3 by norm_num]; exact hc_int 1 3
    have hc1 : Rat.QModEq p (((n : ℚ) + 1) * ((n : ℚ) + 2) / 2) (3 / 8 : ℚ) := by
      have ha : Rat.QModEq p ((n : ℚ) + 1) (1 / 2 : ℚ) := by
        simpa [show (-1 / 2 : ℚ) + 1 = 1 / 2 by norm_num] using hn_mod.add (Rat.QModEq.refl p 1)
      have hb : Rat.QModEq p ((n : ℚ) + 2) (3 / 2 : ℚ) := by
        simpa [show (-1 / 2 : ℚ) + 2 = 3 / 2 by norm_num] using hn_mod.add (Rat.QModEq.refl p 2)
      have hab : Rat.QModEq p (((n : ℚ) + 1) * ((n : ℚ) + 2)) (3 / 4 : ℚ) := by
        have h := ha.mul (hn_int.add (Rat.isModIntegral_one p)) h32_int hb
        rwa [show (1 / 2 : ℚ) * (3 / 2 : ℚ) = 3 / 4 by norm_num] at h
      have h := hab.mul_right hhalf_int
      rw [show (3 / 4 : ℚ) * (1 / 2 : ℚ) = 3 / 8 by norm_num] at h
      simpa [div_eq_mul_inv] using h
    have hc2 : Rat.QModEq p ((n : ℚ) * ((n : ℚ) + 1) / 8) (-1 / 32 : ℚ) := by
      have hb : Rat.QModEq p ((n : ℚ) + 1) (1 / 2 : ℚ) := by
        simpa [show (-1 / 2 : ℚ) + 1 = 1 / 2 by norm_num] using hn_mod.add (Rat.QModEq.refl p 1)
      have hab : Rat.QModEq p ((n : ℚ) * ((n : ℚ) + 1)) (-1 / 4 : ℚ) := by
        have h := hn_mod.mul hn_int hhalf_int hb
        rwa [show (-1 / 2 : ℚ) * (1 / 2 : ℚ) = -1 / 4 by norm_num] at h
      have h := hab.mul_right h18_int
      rw [show (-1 / 4 : ℚ) * (1 / 8 : ℚ) = -1 / 32 by norm_num] at h
      simpa [div_eq_mul_inv] using h
    have hrhs := (hc1.mul_right (hb_int le_rfl)).sub
      (hc2.mul_right (hb_int (by omega : n - 1 ≤ n + 1)))
    rw [show (3 / 8 : ℚ) * (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) -
        (-1 / 32 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) =
        (1 / 32 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) +
        (3 / 8 : ℚ) * (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) by ring] at hrhs
    exact hmul.trans hrhs
  have h10 : Rat.QModEq p (stirlingMatrixMinus p 1 0) (bernoulliMatrixMinus n 1 0) := by
    rw [stirlingMatrixMinus_eq_raw, stirlingRaw_one_zero_eq_coeff hp (-1),
      bernoulliMatrixMinus_one_zero, hres1]
    have hdiv_int : Rat.IsModIntegral p ((n : ℚ) / ((n : ℚ) + 1)) := by
      rw [div_eq_mul_inv, ← one_div]; exact hn_int.mul hn1_inv_int
    have hmul := ((hpair (n - 1) (by omega)).mul_left
      (Rat.isModIntegral_natCast p (n - 1).factorial)).mul_left hdiv_int
    rw [factorial_mul_coeff_bernoulliPoly_half, ← mul_assoc] at hmul
    have hrat : Rat.QModEq p ((n : ℚ) / ((n : ℚ) + 1)) (-1 : ℚ) := by
      rw [div_eq_mul_inv, ← one_div]
      simpa [show (-1 / 2 : ℚ) * 2 = -1 by norm_num] using
        hn_mod.mul hn_int (Rat.isModIntegral_natCast p 2) hn1_inv_mod
    have hrhs := hrat.mul_right (hb_int (by omega : n - 1 ≤ n + 1))
    rw [neg_one_mul] at hrhs
    exact hmul.trans hrhs
  have h11 : Rat.QModEq p (stirlingMatrixMinus p 1 1) (bernoulliMatrixMinus n 1 1) := by
    rw [stirlingMatrixMinus_one_one_eq_coeff, bernoulliMatrixMinus_one_one]
    have hcoeff : Rat.QModEq p
        (PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliNeg) *
            (bernoulliPowerSeries ℚ * bernoulliNeg) ^ (n + 1)))
        (PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliNeg) *
            PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ))) :=
      psModEqUpTo_mul_left
        (psIntUpTo_sub (psIntUpTo_C ((Rat.isModIntegral_one p).add hn1_inv_int))
          (psIntUpTo_bernoulliNeg hp))
        hpair n (by omega)
    have hmul := hcoeff.mul_left (Rat.isModIntegral_natCast p n.factorial)
    have hexact : (n.factorial : ℚ) *
        PowerSeries.coeff n
          ((PowerSeries.C (1 + 1 / ((n : ℚ) + 1)) - bernoulliNeg) *
            PowerSeries.higherOrderBernoulliPoly 1 (1 / 2 : ℚ)) =
        ((n : ℚ) + 1 / ((n : ℚ) + 1)) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) -
          ((n : ℚ) / 2) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) := by
      rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_sub, ← mul_assoc,
        mul_comm (n.factorial : ℚ) (1 + _), mul_assoc,
        factorial_mul_coeff_bernoulliPoly_half, factorial_mul_coeff_bernoulliNeg_mul_half hn1]
      ring
    rw [hexact] at hmul
    have hrhs := (hc_diag.mul_right (hb_int (by omega : n ≤ n + 1))).sub
      (hc_nhalf.mul_right (hb_int (by omega : n - 1 ≤ n + 1)))
    rw [show (3 / 2 : ℚ) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) -
        (-1 / 4 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) =
        (3 / 2 : ℚ) * (Polynomial.bernoulli n).eval (1 / 2 : ℚ) +
        (1 / 4 : ℚ) * (Polynomial.bernoulli (n - 1)).eval (1 / 2 : ℚ) by ring] at hrhs
    exact hmul.trans hrhs
  fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11]

private lemma ratCast_zmod_eq_zmodOf {p : ℕ} [Fact p.Prime] (x : ℚ) :
    (x : ZMod p) = Rat.zmodOf p x := by
  rw [Rat.cast_def, div_eq_mul_inv, Rat.zmodOf_def]

/-- Matrix identity over `ZMod p` for $A_p^+$: for every prime $p > 3$, mapping
`stirlingMatrixPlus p` to `ZMod p` equals mapping `bernoulliMatrixPlus ((p - 1) / 2)` to
`ZMod p`. -/
theorem stirlingMatrixPlus_map_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (stirlingMatrixPlus p).map (Rat.cast : ℚ → ZMod p) =
      (bernoulliMatrixPlus ((p - 1) / 2)).map (Rat.cast : ℚ → ZMod p) := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, ratCast_zmod_eq_zmodOf, ratCast_zmod_eq_zmodOf]
  exact (Rat.qModEq_iff_zmodOf_eq (isModIntegral_stirlingMatrixPlus hp i j)
    (isModIntegral_bernoulliMatrixPlus hp i j)).mp (stirlingMatrixPlus_qModEq hp i j)

/-- Matrix identity over `ZMod p` for $A_p^-$: for every prime $p > 3$, mapping
`stirlingMatrixMinus p` to `ZMod p` equals mapping `bernoulliMatrixMinus ((p - 1) / 2)` to
`ZMod p`. -/
theorem stirlingMatrixMinus_map_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (stirlingMatrixMinus p).map (Rat.cast : ℚ → ZMod p) =
      (bernoulliMatrixMinus ((p - 1) / 2)).map (Rat.cast : ℚ → ZMod p) := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, ratCast_zmod_eq_zmodOf, ratCast_zmod_eq_zmodOf]
  exact (Rat.qModEq_iff_zmodOf_eq (isModIntegral_stirlingMatrixMinus hp i j)
    (isModIntegral_bernoulliMatrixMinus hp i j)).mp (stirlingMatrixMinus_qModEq hp i j)

end Papers.arxiv_2609_23684
