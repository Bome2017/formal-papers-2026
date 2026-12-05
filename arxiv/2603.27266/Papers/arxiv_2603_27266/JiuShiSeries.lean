module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPartition
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2603_27266.BellPolynomials

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Papers.arxiv_2603_27266.BellProperties
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Jiu–Shi Bell–Bernoulli Identities, Hyperbolic Convolutions, and Merca Sums

This module formalizes the formal power-series hyperbolic identities, the Jiu–Shi Bell–Bernoulli
evaluations from Remark `\label{rmk-value-2}`, and Merca's partition-sum formulas for $\zeta(2k)$
from Section 1 of Pawan Singh Mehta, *A note on the multiple zeta functions and their variants at
identical arguments* (`arXiv:2603.27266`):
* formal power-series identities relating even-indexed series, hyperbolic sine/cosine series,
  and rescaled Bernoulli and Euler power series;
* the Jiu–Shi complete Bell–Bernoulli evaluations (`expCompleteBellPoly_bernoulli_div_rat`,
  `expCompleteBellPoly_neg_bernoulli_div_rat`);
* exact rational Bernoulli–Euler convolution identities used to evaluate $t_r(2)$ and
  $t_r^\star(2)$ (`sum_inv_two_mul_add_one_factorial_mul_bernoulliInv`,
  `sum_half_inv_factorial_mul_bernoulliInv`);
* Merca's logarithmic and inverse partition-sum expansions for $\zeta(2k)$ ($k \ge 1$)
  (`riemannZeta_two_mul_nat_eq_sum_weightPartitions_log`,
  `riemannZeta_two_mul_nat_eq_sum_weightPartitions_inv`).

## Main declarations

- `Papers.arxiv_2603_27266.expCompleteBellPoly_bernoulli_div_rat`,
  `Papers.arxiv_2603_27266.expCompleteBellPoly_neg_bernoulli_div_rat`: Jiu–Shi complete
  Bell–Bernoulli evaluations.
- `Papers.arxiv_2603_27266.sum_inv_two_mul_add_one_factorial_mul_bernoulliInv`,
  `Papers.arxiv_2603_27266.sum_half_inv_factorial_mul_bernoulliInv`: rational Bernoulli–Euler
  convolution identities.
- `Papers.arxiv_2603_27266.riemannZeta_two_mul_nat_eq_sum_weightPartitions_log`,
  `Papers.arxiv_2603_27266.riemannZeta_two_mul_nat_eq_sum_weightPartitions_inv`: Merca's
  partition-sum formulas for $\zeta(2k)$.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Section 1, lines 262–274: `riemannZeta_two_mul_nat_eq_sum_weightPartitions_log`,
  `riemannZeta_two_mul_nat_eq_sum_weightPartitions_inv`.
- Remark `\label{rmk-value-2}` (lines 531–544): `expCompleteBellPoly_bernoulli_div_rat`,
  `expCompleteBellPoly_neg_bernoulli_div_rat`, `sum_inv_two_mul_add_one_factorial_mul_bernoulliInv`,
  `sum_half_inv_factorial_mul_bernoulliInv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset PaperLib
open scoped PowerSeries

namespace Papers.arxiv_2603_27266

/-! ### Even Power Series and Jiu–Shi Bell–Bernoulli Identities -/

section JiuShiHyperbolic

private noncomputable def evenSeries (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if Even n then a (n / 2) else 0

private lemma coeff_evenSeries_two_mul (a : ℕ → ℚ) (r : ℕ) :
    PowerSeries.coeff (2 * r) (evenSeries a) = a r := by simp [evenSeries]

private lemma coeff_evenSeries_two_mul_add_one (a : ℕ → ℚ) (r : ℕ) :
    PowerSeries.coeff (2 * r + 1) (evenSeries a) = 0 := by simp [evenSeries]

private lemma evenSeries_mul (a b : ℕ → ℚ) :
    evenSeries a * evenSeries b =
      evenSeries (fun r ↦ PowerSeries.coeff r (PowerSeries.mk a * PowerSeries.mk b)) := by
  have hsum_even : ∀ (g : ℕ → ℚ) (_ : ∀ m, g (2 * m + 1) = 0) (r : ℕ),
      ∑ k ∈ Finset.range (2 * r + 1), g k = ∑ m ∈ Finset.range (r + 1), g (2 * m) := by
    intro g hg r; induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
        Finset.sum_range_succ _ (2 * r + 1 + 1), Finset.sum_range_succ _ (2 * r + 1),
        hg r, add_zero, ih, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
        Finset.sum_range_succ (fun m ↦ g (2 * m)) (r + 1)]
  ext n; rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul, coeff_evenSeries_two_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      hsum_even _ (fun m ↦ by rw [coeff_evenSeries_two_mul_add_one, zero_mul]) r]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_evenSeries_two_mul, show 2 * r - 2 * m = 2 * (r - m) by omega,
      coeff_evenSeries_two_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  · rw [coeff_evenSeries_two_mul_add_one, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ 2 * r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show 2 * r + 1 - (m + m) = 2 * (r - m) + 1 by omega,
        coeff_evenSeries_two_mul_add_one, mul_zero]
    · rw [coeff_evenSeries_two_mul_add_one, zero_mul]

private lemma rescale_evenSeries (c : ℚ) (a : ℕ → ℚ) :
    PowerSeries.rescale c (evenSeries a) = evenSeries (fun r ↦ c ^ (2 * r) * a r) := by
  ext n; rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul, PowerSeries.coeff_rescale, coeff_evenSeries_two_mul, coeff_evenSeries_two_mul]
  · rw [PowerSeries.coeff_rescale, coeff_evenSeries_two_mul_add_one,
      coeff_evenSeries_two_mul_add_one, mul_zero]

private lemma cancel_X_left {f g : PowerSeries ℚ} (h : PowerSeries.X * f = PowerSeries.X * g) :
    f = g := by
  ext n; simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h

private lemma C_half_mul_two : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl; rw [h2, ← map_mul]; norm_num

private noncomputable def sinhDivSeq (r : ℕ) : ℚ := 1 / ((2 * r + 1).factorial : ℚ)
private noncomputable def bernoulliInvSeq (r : ℕ) : ℚ :=
  ((2 : ℚ) ^ (1 - (2 * r : ℤ)) - 1) * bernoulli (2 * r) / ((2 * r).factorial : ℚ)
private noncomputable def halfBernoulliLogSeq (m : ℕ) : ℚ :=
  bernoulli (2 * m) / (2 * ((2 * m).factorial : ℚ))

private lemma X_mul_evenSeries_sinhDivSeq :
    PowerSeries.X * evenSeries sinhDivSeq = PowerSeries.sinh ℚ := by
  ext (_ | n)
  · simp
  · rw [PowerSeries.coeff_succ_X_mul]
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, coeff_evenSeries_two_mul, PowerSeries.coeff_sinh_two_mul_add_one, sinhDivSeq]
      simp
    · rw [coeff_evenSeries_two_mul_add_one, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
        PowerSeries.coeff_sinh_two_mul]

private lemma X_mul_rescale_half_sinhDivSeq :
    PowerSeries.X * PowerSeries.rescale (1 / 2 : ℚ) (evenSeries sinhDivSeq) =
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
        PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) := by
  ext (_ | n)
  · rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]; simp
  · rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hp : (-(1 / 2 : ℚ)) ^ (2 * r + 1) = -((1 / 2 : ℚ) ^ (2 * r + 1)) := by
        rw [pow_succ, pow_mul (-(1 / 2 : ℚ)), neg_sq, ← pow_mul, pow_succ]; ring
      simp only [show r + r = 2 * r by omega]
      rw [coeff_evenSeries_two_mul, sinhDivSeq, hp, pow_succ' (1 / 2 : ℚ) (2 * r)]; ring
    · rw [coeff_evenSeries_two_mul_add_one, mul_zero,
        show (-(1 / 2 : ℚ)) ^ (2 * r + 1 + 1) = (1 / 2 : ℚ) ^ (2 * r + 1 + 1) by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul (-(1 / 2 : ℚ)), neg_sq,
            ← pow_mul], sub_self]

private lemma evenSeries_bernoulliInvSeq_eq :
    evenSeries bernoulliInvSeq =
      (2 : PowerSeries ℚ) * PowerSeries.rescale (1 / 2 : ℚ) (bernoulliPowerSeries ℚ) -
        bernoulliPowerSeries ℚ := by
  ext n
  rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul, coeff_evenSeries_two_mul, bernoulliInvSeq, ← mul_assoc,
      show 2 * (1 / 2 : ℚ) ^ (2 * r) = (2 : ℚ) ^ (1 - (2 * r : ℤ)) by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, sub_eq_add_neg,
          zpow_add₀ two_ne_zero, zpow_one]; simp]; ring
  · rw [coeff_evenSeries_two_mul_add_one]
    rcases eq_or_ne r 0 with rfl | _
    · norm_num [bernoulli_one]
    · rw [bernoulli_eq_zero_of_odd (odd_two_mul_add_one r) (by omega)]; ring

private lemma rescale_half_exp_rel :
    PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) ^ 2 = PowerSeries.exp ℚ ∧
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) = 1 ∧
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
        PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) =
        (PowerSeries.exp ℚ - 1) * PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) ∧
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) +
        PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) =
        (PowerSeries.exp ℚ + 1) * PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) := by
  have h1 := PowerSeries.exp_mul_exp_eq_exp_add (1 / 2 : ℚ) (1 / 2 : ℚ)
  have h2 := PowerSeries.exp_mul_exp_eq_exp_add (1 / 2 : ℚ) (-(1 / 2 : ℚ))
  norm_num at h1 h2
  have hsq : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) ^ 2 = PowerSeries.exp ℚ := by
    rw [sq, h1]
  refine ⟨hsq, h2, ?_, ?_⟩
  · calc PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
          PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ)
        = (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) ^ 2 - 1) *
            PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) := by
          rw [sq, sub_mul, one_mul, mul_assoc, h2, mul_one]
      _ = _ := by rw [hsq]
  · calc PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) +
          PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ)
        = (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) ^ 2 + 1) *
            PowerSeries.rescale (-(1 / 2 : ℚ)) (PowerSeries.exp ℚ) := by
          rw [sq, add_mul, one_mul, mul_assoc, h2, mul_one]
      _ = _ := by rw [hsq]

private lemma rescale_half_sinhDivSeq_mul_inv :
    PowerSeries.rescale (1 / 2 : ℚ) (evenSeries sinhDivSeq) * evenSeries bernoulliInvSeq = 1 := by
  let E := PowerSeries.exp ℚ; let Eh := PowerSeries.rescale (1 / 2 : ℚ) E
  let Emh := PowerSeries.rescale (-(1 / 2 : ℚ)) E; let B := bernoulliPowerSeries ℚ
  let Bh := PowerSeries.rescale (1 / 2 : ℚ) B
  obtain ⟨_, hunit, hdiff1, _⟩ := rescale_half_exp_rel
  have hB : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hBh : Bh * (Eh - 1) = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
    simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale (1 / 2 : ℚ)) hB
  have hdiff2 : Eh - Emh = (Eh - 1) * (1 + Emh) := by linear_combination -hunit
  apply cancel_X_left
  rw [← mul_assoc, X_mul_rescale_half_sinhDivSeq, evenSeries_bernoulliInvSeq_eq]
  calc (Eh - Emh) * ((2 : PowerSeries ℚ) * Bh - B)
      = 2 * ((Eh - Emh) * Bh) - (Eh - Emh) * B := by ring
    _ = 2 * ((1 + Emh) * (Bh * (Eh - 1))) - Emh * (B * (E - 1)) := by
        nth_rw 1 [hdiff2]; rw [hdiff1]; ring
    _ = (PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ)) * (1 + Emh) * PowerSeries.X -
          Emh * PowerSeries.X := by rw [hBh, hB]; ring
    _ = PowerSeries.X * 1 := by rw [C_half_mul_two]; ring

private lemma sinhDivHalf_mul_bernoulliInv :
    (PowerSeries.mk fun r ↦ 1 / ((2 : ℚ) ^ (2 * r) * ((2 * r + 1).factorial : ℚ))) *
      PowerSeries.mk bernoulliInvSeq = 1 := by
  ext r
  have hcoeff := congrArg (PowerSeries.coeff (2 * r)) rescale_half_sinhDivSeq_mul_inv
  rw [rescale_evenSeries, evenSeries_mul, coeff_evenSeries_two_mul, PowerSeries.coeff_one,
    show (if 2 * r = 0 then (1 : ℚ) else 0) = if r = 0 then 1 else 0 by cases r <;> simp] at hcoeff
  rw [PowerSeries.coeff_one, ← hcoeff]; congr 2; ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, sinhDivSeq, one_div_pow, one_div_mul_one_div]

private lemma bernoulliTail_mul_sinhDivHalf_eq_derivative :
    (PowerSeries.mk fun n ↦ halfBernoulliLogSeq (n + 1)) *
      (PowerSeries.mk fun r ↦ 1 / ((2 : ℚ) ^ (2 * r) * ((2 * r + 1).factorial : ℚ))) =
      d⁄dX (PowerSeries.mk fun r ↦ 1 / ((2 : ℚ) ^ (2 * r) * ((2 * r + 1).factorial : ℚ))) := by
  let E := PowerSeries.exp ℚ; let Eh := PowerSeries.rescale (1 / 2 : ℚ) E
  let Emh := PowerSeries.rescale (-(1 / 2 : ℚ)) E; let B := bernoulliPowerSeries ℚ
  let S_half := PowerSeries.rescale (1 / 2 : ℚ) (evenSeries sinhDivSeq)
  let tailE := PowerSeries.mk fun k ↦ if k < 2 then 0 else bernoulli k / (k.factorial : ℚ)
  have hP : B + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X - 1 = tailE := by
    ext (_ | _ | k)
    · norm_num [B, bernoulliPowerSeries, tailE]
    · norm_num [B, bernoulliPowerSeries, tailE, bernoulli_one]
    · simp only [B, bernoulliPowerSeries, tailE, PowerSeries.coeff_mk, map_sub, map_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one]; norm_num
  have htail_even : tailE = PowerSeries.X ^ 2 *
      evenSeries (fun k ↦ bernoulli (2 * k + 2) / ((2 * k + 2).factorial : ℚ)) := by
    ext (_ | _ | k)
    · simp [tailE]
    · simp [tailE, PowerSeries.coeff_X_pow_mul']
    · rw [PowerSeries.coeff_X_pow_mul', show k + 1 + 1 = k + 2 by omega]
      simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, tailE,
        PowerSeries.coeff_mk, show ¬(k + 2 < 2) by omega]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, coeff_evenSeries_two_mul]
      · rw [coeff_evenSeries_two_mul_add_one]
        exact div_eq_zero_iff.mpr (Or.inl (bernoulli_eq_zero_of_odd (odd_two_mul_add_one (m + 1))
          (by omega)))
  obtain ⟨_, _, hdiff, hsum⟩ := rescale_half_exp_rel
  have hderiv_res : ∀ c : ℚ, d⁄dX (PowerSeries.rescale c E) =
      PowerSeries.C c * PowerSeries.rescale c E := fun c ↦ by
    ext n; dsimp only [E]
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ]
    push_cast; field_simp [show (n.factorial : ℚ) ≠ 0 by positivity]; ring
  have hdiff_eq : PowerSeries.X * d⁄dX (PowerSeries.X * S_half) - PowerSeries.X * S_half =
      tailE * (PowerSeries.X * S_half) := by
    have hXS : d⁄dX (PowerSeries.X * S_half) = PowerSeries.C (1 / 2 : ℚ) * (Eh + Emh) := by
      change d⁄dX (PowerSeries.X * PowerSeries.rescale (1 / 2 : ℚ) (evenSeries sinhDivSeq)) = _
      rw [X_mul_rescale_half_sinhDivSeq, map_sub, hderiv_res, hderiv_res, map_neg]; ring
    rw [hXS, X_mul_rescale_half_sinhDivSeq, ← hP]
    calc PowerSeries.X * (PowerSeries.C (1 / 2 : ℚ) * (Eh + Emh)) - (Eh - Emh)
        = (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E - 1) +
            (PowerSeries.C (1 / 2 : ℚ) * 2) * PowerSeries.X - (E - 1)) * Emh := by
          rw [hsum, hdiff]; ring
      _ = (B + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X - 1) * (Eh - Emh) := by
          rw [C_half_mul_two, one_mul, ← bernoulliPowerSeries_mul_exp_sub_one ℚ, hdiff]; ring
  have hleib : d⁄dX (PowerSeries.X * S_half) = S_half + PowerSeries.X * d⁄dX S_half := by
    rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
      mul_one, add_comm]
  rw [hleib, htail_even] at hdiff_eq
  have hmain : PowerSeries.X ^ 2 * d⁄dX S_half = PowerSeries.X ^ 3 *
      (evenSeries (fun k ↦ bernoulli (2 * k + 2) / ((2 * k + 2).factorial : ℚ)) * S_half) := by
    linear_combination hdiff_eq
  ext n
  have hcoeff := congrArg (PowerSeries.coeff (2 * n + 3)) hmain
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hcoeff
  simp only [show 2 ≤ 2 * n + 3 by omega, ↓reduceIte, show 3 ≤ 2 * n + 3 by omega,
    show 2 * n + 3 - 2 = 2 * n + 1 by omega, show 2 * n + 3 - 3 = 2 * n by omega,
    PowerSeries.coeff_derivative] at hcoeff
  have hS_half : S_half =
      evenSeries (fun r ↦ 1 / ((2 : ℚ) ^ (2 * r) * ((2 * r + 1).factorial : ℚ))) := by
    dsimp only [S_half]; rw [rescale_evenSeries]; congr 1; ext m
    rw [sinhDivSeq, one_div_pow, one_div_mul_one_div]
  rw [hS_half, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, coeff_evenSeries_two_mul, evenSeries_mul,
    coeff_evenSeries_two_mul] at hcoeff
  have hprod : PowerSeries.coeff n
        ((PowerSeries.mk fun k ↦ bernoulli (2 * k + 2) / ((2 * k + 2).factorial : ℚ)) *
          PowerSeries.mk fun r ↦ 1 / ((2 : ℚ) ^ (2 * r) * ((2 * r + 1).factorial : ℚ))) =
      2 * PowerSeries.coeff n ((PowerSeries.mk fun k ↦ halfBernoulliLogSeq (k + 1)) *
        PowerSeries.mk fun r ↦ 1 / ((2 : ℚ) ^ (2 * r) * ((2 * r + 1).factorial : ℚ))) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PowerSeries.coeff_mk, halfBernoulliLogSeq, show 2 * (j + 1) = 2 * j + 2 by omega]
    ring
  rw [hprod] at hcoeff; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  push_cast at hcoeff ⊢; linarith

private lemma coeff_logOf_sinhDivHalf (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℚ) * PowerSeries.coeff m (PowerSeries.logOf
      (PowerSeries.mk fun n ↦ 1 / ((2 : ℚ) ^ (2 * n) * ((2 * n + 1).factorial : ℚ)))) =
      ((m - 1).factorial : ℚ) * (bernoulli (2 * m) / (2 * ((2 * m).factorial : ℚ))) := by
  rw [(PowerSeries.logOf_eq_mk_iff (by simp) halfBernoulliLogSeq).mpr
    bernoulliTail_mul_sinhDivHalf_eq_derivative]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [PowerSeries.coeff_mk, smul_eq_mul, halfBernoulliLogSeq, Nat.add_sub_cancel,
    Nat.factorial_succ]
  push_cast; field_simp [show (m' : ℚ) + 1 ≠ 0 by positivity]

/-- Jiu–Shi complete Bell–Bernoulli identity (first identity in Remark `\label{rmk-value-2}`):
$Y_r\bigl(0!\frac{B_2}{2\cdot 2!}, 1!\frac{B_4}{2\cdot 4!}, \dots,
(r-1)!\frac{B_{2r}}{2\cdot (2r)!}\bigr) = \frac{r!}{2^{2r}(2r+1)!}$. -/
theorem expCompleteBellPoly_bernoulli_div_rat (r : ℕ) :
    expCompleteBellPoly r
        (fun m ↦ ((m - 1).factorial : ℚ) * (bernoulli (2 * m) / (2 * ((2 * m).factorial : ℚ)))) =
      (r.factorial : ℚ) / (2 ^ (2 * r) * ((2 * r + 1).factorial : ℚ)) := by
  let S : PowerSeries ℚ :=
    PowerSeries.mk fun n ↦ 1 / ((2 : ℚ) ^ (2 * n) * ((2 * n + 1).factorial : ℚ))
  have hS0 : PowerSeries.constantCoeff S = 1 := by simp [S]
  have hcoeff := congrArg (PowerSeries.coeff r) (PowerSeries.subst_exp_logOf hS0).symm
  rw [coeff_subst_exp_eq_inv_factorial_mul_expCompleteBellPoly
      (PowerSeries.constantCoeff_logOf hS0) r,
    expCompleteBellPoly_congr fun m hm _ ↦ coeff_logOf_sinhDivHalf m hm,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mk] at hcoeff
  have hmul := congrArg ((r.factorial : ℚ) * ·) hcoeff
  rw [← mul_assoc, mul_one_div_cancel (by positivity : (r.factorial : ℚ) ≠ 0), one_mul] at hmul
  rw [← hmul]; ring

/-- Jiu–Shi complete Bell–Bernoulli identity (second identity in Remark `\label{rmk-value-2}`):
$Y_r\bigl(-0!\frac{B_2}{2\cdot 2!}, -1!\frac{B_4}{2\cdot 4!}, \dots,
-(r-1)!\frac{B_{2r}}{2\cdot (2r)!}\bigr) = \frac{r!(2^{1-2r} - 1) B_{2r}}{(2r)!}$. -/
theorem expCompleteBellPoly_neg_bernoulli_div_rat (r : ℕ) :
    expCompleteBellPoly r
        (fun m ↦ -(((m - 1).factorial : ℚ) *
          (bernoulli (2 * m) / (2 * ((2 * m).factorial : ℚ))))) =
      (r.factorial : ℚ) * ((2 : ℚ) ^ (1 - (2 * r : ℤ)) - 1) * bernoulli (2 * r) /
        ((2 * r).factorial : ℚ) := by
  let S : PowerSeries ℚ :=
    PowerSeries.mk fun n ↦ 1 / ((2 : ℚ) ^ (2 * n) * ((2 * n + 1).factorial : ℚ))
  let H : PowerSeries ℚ := PowerSeries.mk bernoulliInvSeq
  have hS0 : PowerSeries.constantCoeff S = 1 := by simp [S]
  have hH0 : PowerSeries.constantCoeff H = 1 := by norm_num [H, bernoulliInvSeq]
  have hlog_H : PowerSeries.logOf H = -PowerSeries.logOf S := by
    have hmul := PowerSeries.logOf_mul hS0 hH0
    rw [sinhDivHalf_mul_bernoulliInv, PowerSeries.logOf_one] at hmul
    exact eq_neg_of_add_eq_zero_right hmul.symm
  have hcoeff := congrArg (PowerSeries.coeff r)
    (by rw [← hlog_H, PowerSeries.subst_exp_logOf hH0] :
      H = (PowerSeries.exp ℚ).subst (-PowerSeries.logOf S))
  rw [coeff_subst_exp_eq_inv_factorial_mul_expCompleteBellPoly
      (by simp [PowerSeries.constantCoeff_logOf hS0]) r,
    expCompleteBellPoly_congr (y := fun m ↦
      -(((m - 1).factorial : ℚ) * (bernoulli (2 * m) / (2 * ((2 * m).factorial : ℚ)))))
      fun m hm _ ↦ by rw [map_neg, mul_neg, coeff_logOf_sinhDivHalf m hm],
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mk] at hcoeff
  have hmul := congrArg ((r.factorial : ℚ) * ·) hcoeff
  rw [← mul_assoc, mul_one_div_cancel (by positivity : (r.factorial : ℚ) ≠ 0), one_mul] at hmul
  rw [← hmul]; simp only [bernoulliInvSeq]; ring

private lemma evenSeries_sinhDiv_mul_cosh :
    evenSeries sinhDivSeq * PowerSeries.cosh ℚ =
      PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq) := by
  let E := PowerSeries.exp ℚ; let Em := PowerSeries.rescale (-1 : ℚ) E
  have hcs1 : PowerSeries.cosh ℚ + PowerSeries.sinh ℚ = E := by
    ext n; rw [map_add, PowerSeries.coeff_cosh, PowerSeries.coeff_sinh, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd n with hev | hod
    · simp [hev, Nat.not_odd_iff_even.mpr hev]
    · simp [hod, Nat.not_even_iff_odd.mpr hod]
  have hcs2 : PowerSeries.cosh ℚ - PowerSeries.sinh ℚ = Em := by
    ext n; rw [map_sub, PowerSeries.coeff_cosh, PowerSeries.coeff_sinh, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    rcases Nat.even_or_odd n with hev | hod
    · simp [hev, Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
    · simp [hod, Nat.not_even_iff_odd.mpr hod, hod.neg_one_pow]
  have h4sc : (4 : PowerSeries ℚ) * PowerSeries.sinh ℚ * PowerSeries.cosh ℚ =
      PowerSeries.rescale (2 : ℚ) (E - Em) := by
    have hsq1 : (PowerSeries.cosh ℚ + PowerSeries.sinh ℚ) ^ 2 = PowerSeries.rescale (2 : ℚ) E := by
      rw [hcs1, PowerSeries.exp_pow_eq_rescale_exp 2]; simp only [Nat.cast_ofNat]; rfl
    have hsq2 : (PowerSeries.cosh ℚ - PowerSeries.sinh ℚ) ^ 2 = PowerSeries.rescale (-2 : ℚ) E := by
      have h := PowerSeries.exp_mul_exp_eq_exp_add (-1 : ℚ) (-1 : ℚ)
      norm_num at h; rw [hcs2, sq]; exact h
    have hEm2 : PowerSeries.rescale (2 : ℚ) Em = PowerSeries.rescale (-2 : ℚ) E := by
      rw [PowerSeries.rescale_rescale]; congr 1; norm_num
    rw [map_sub, hEm2, ← hsq1, ← hsq2]; ring
  have h2sc : (2 : PowerSeries ℚ) * (PowerSeries.sinh ℚ * PowerSeries.cosh ℚ) =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.sinh ℚ) := by
    have hsinh2 : (2 : PowerSeries ℚ) * PowerSeries.sinh ℚ = E - Em := by rw [← hcs1, ← hcs2]; ring
    have h4 : (2 : PowerSeries ℚ) *
          ((2 : PowerSeries ℚ) * (PowerSeries.sinh ℚ * PowerSeries.cosh ℚ)) =
        (2 : PowerSeries ℚ) * PowerSeries.rescale (2 : ℚ) (PowerSeries.sinh ℚ) := by
      rw [show (2 : PowerSeries ℚ) * (2 * (PowerSeries.sinh ℚ * PowerSeries.cosh ℚ)) =
          4 * PowerSeries.sinh ℚ * PowerSeries.cosh ℚ by ring, h4sc, ← hsinh2, map_mul,
        show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
        show PowerSeries.rescale (2 : ℚ) (PowerSeries.C 2) = PowerSeries.C 2 from by
          ext (_ | n) <;> simp]
    linear_combination congrArg (PowerSeries.C (1 / 2 : ℚ) * ·) h4 -
      (2 : PowerSeries ℚ) * (PowerSeries.sinh ℚ * PowerSeries.cosh ℚ) * C_half_mul_two +
      PowerSeries.rescale (2 : ℚ) (PowerSeries.sinh ℚ) * C_half_mul_two
  apply cancel_X_left
  have hres : PowerSeries.C (2 : ℚ) * PowerSeries.X *
      PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq) =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.sinh ℚ) := by
    simpa only [map_mul, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale (2 : ℚ)) X_mul_evenSeries_sinhDivSeq
  have hlhs : (2 : PowerSeries ℚ) *
        (PowerSeries.X * (evenSeries sinhDivSeq * PowerSeries.cosh ℚ)) =
      (2 : PowerSeries ℚ) *
        (PowerSeries.X * PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq)) := by
    calc (2 : PowerSeries ℚ) * (PowerSeries.X * (evenSeries sinhDivSeq * PowerSeries.cosh ℚ))
        = (2 : PowerSeries ℚ) *
            ((PowerSeries.X * evenSeries sinhDivSeq) * PowerSeries.cosh ℚ) := by ring
      _ = PowerSeries.C (2 : ℚ) * PowerSeries.X *
            PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq) := by
          rw [X_mul_evenSeries_sinhDivSeq, h2sc, hres]
      _ = _ := by rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl]; ring
  linear_combination congrArg (PowerSeries.C (1 / 2 : ℚ) * ·) hlhs -
    PowerSeries.X * (evenSeries sinhDivSeq * PowerSeries.cosh ℚ) * C_half_mul_two +
    PowerSeries.X * PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq) * C_half_mul_two

/-- Convolution identity linking $\frac{1}{(2j+1)!}$ and
$\frac{(2^{1-2(r-j)} - 1) B_{2(r-j)}}{(2(r-j))!}$ to $\frac{1}{2^{2r}(2r)!}$. -/
theorem sum_inv_two_mul_add_one_factorial_mul_bernoulliInv (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1),
        (1 / ((2 * j + 1).factorial : ℚ)) *
          (((2 : ℚ) ^ (1 - (2 * (r - j) : ℤ)) - 1) * bernoulli (2 * (r - j)) /
            ((2 * (r - j)).factorial : ℚ))) =
      1 / ((2 : ℚ) ^ (2 * r) * ((2 * r).factorial : ℚ)) := by
  have hcosh_half : evenSeries sinhDivSeq * evenSeries bernoulliInvSeq =
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.cosh ℚ) := by
    have hinv2 : evenSeries sinhDivSeq * PowerSeries.rescale (2 : ℚ) (evenSeries bernoulliInvSeq) =
        1 := by
      have h := congrArg (PowerSeries.rescale (2 : ℚ)) rescale_half_sinhDivSeq_mul_inv
      rw [map_mul, map_one, PowerSeries.rescale_rescale, show (1 / 2 : ℚ) * 2 = 1 by norm_num,
        PowerSeries.rescale_one, RingHom.id_apply] at h; exact h
    have hcosh2 : PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq) *
        PowerSeries.rescale (2 : ℚ) (evenSeries bernoulliInvSeq) = PowerSeries.cosh ℚ := by
      rw [← evenSeries_sinhDiv_mul_cosh, mul_comm (evenSeries sinhDivSeq), mul_assoc, hinv2,
        mul_one]
    have h := congrArg (PowerSeries.rescale (1 / 2 : ℚ)) hcosh2
    rw [map_mul, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale,
      show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, PowerSeries.rescale_one, RingHom.id_apply] at h
    exact h
  have hcoeff := congrArg (PowerSeries.coeff (2 * r)) hcosh_half
  rw [evenSeries_mul, coeff_evenSeries_two_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_rescale,
    PowerSeries.coeff_cosh_two_mul, Algebra.algebraMap_self, RingHom.id_apply,
    one_div_pow, one_div_mul_one_div] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [PowerSeries.coeff_mk, sinhDivSeq, bernoulliInvSeq]
  rw [Nat.cast_sub hj_le]

/-- Convolution identity linking $2^{-2(r-j)} \frac{1}{(2(r-j)+1)!}$ and
$2^{2j} \frac{(2^{1-2j} - 1) B_{2j}}{(2j)!}$ to $\frac{E_{2r}}{2^{2r}(2r)!}$. -/
theorem sum_half_inv_factorial_mul_bernoulliInv (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1),
        ((1 / 2 : ℚ) ^ (2 * (r - j)) * (1 / ((2 * (r - j) + 1).factorial : ℚ))) *
          ((2 : ℚ) ^ (2 * j) * (((2 : ℚ) ^ (1 - (2 * j : ℤ)) - 1) * bernoulli (2 * j) /
            ((2 * j).factorial : ℚ)))) =
      eulerNumber (2 * r) / ((2 : ℚ) ^ (2 * r) * ((2 * r).factorial : ℚ)) := by
  have heuler_half : PowerSeries.rescale (1 / 2 : ℚ) (evenSeries sinhDivSeq) *
      PowerSeries.rescale (2 : ℚ) (evenSeries bernoulliInvSeq) =
        PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.euler ℚ) := by
    have hinv4 : PowerSeries.rescale (2 : ℚ) (evenSeries sinhDivSeq) *
        PowerSeries.rescale (4 : ℚ) (evenSeries bernoulliInvSeq) = 1 := by
      have h := congrArg (PowerSeries.rescale (4 : ℚ)) rescale_half_sinhDivSeq_mul_inv
      rw [map_mul, map_one] at h; nth_rw 1 [PowerSeries.rescale_rescale] at h
      rw [show (1 / 2 : ℚ) * 4 = 2 by norm_num] at h; exact h
    have heuler : evenSeries sinhDivSeq * PowerSeries.rescale (4 : ℚ) (evenSeries bernoulliInvSeq) =
        PowerSeries.euler ℚ := by
      have hcosh_eq : PowerSeries.cosh ℚ * (evenSeries sinhDivSeq *
            PowerSeries.rescale (4 : ℚ) (evenSeries bernoulliInvSeq)) = 1 := by
        rw [← mul_assoc, mul_comm (PowerSeries.cosh ℚ), evenSeries_sinhDiv_mul_cosh, hinv4]
      rw [← mul_one (PowerSeries.euler ℚ), ← hcosh_eq, ← mul_assoc, PowerSeries.euler_mul_cosh ℚ,
        one_mul]
    have h := congrArg (PowerSeries.rescale (1 / 2 : ℚ)) heuler
    rw [map_mul, PowerSeries.rescale_rescale, show (4 : ℚ) * (1 / 2 : ℚ) = 2 by norm_num] at h
    exact h
  have hcoeff := congrArg (PowerSeries.coeff (2 * r)) heuler_half
  rw [rescale_evenSeries, rescale_evenSeries, evenSeries_mul, coeff_evenSeries_two_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_rescale, PowerSeries.coeff_euler, Algebra.algebraMap_self,
    RingHom.id_apply, one_div_pow] at hcoeff
  rw [show eulerNumber (2 * r) / ((2 : ℚ) ^ (2 * r) * ((2 * r).factorial : ℚ)) =
      1 / (2 : ℚ) ^ (2 * r) * (eulerNumber (2 * r) / ((2 * r).factorial : ℚ)) by ring, ← hcoeff,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [PowerSeries.coeff_mk, sinhDivSeq, bernoulliInvSeq]
  rw [show r.succ - 1 - j = r - j by omega, show r - (r - j) = j by omega]

end JiuShiHyperbolic

/-! ### Merca's Partition-Sum Formulas for $\zeta(2k)$ -/

section MercaPartitionSums

private noncomputable def altSineSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (-1 : ℚ) ^ n / ((2 * n + 1).factorial : ℚ)

private lemma altSineSeries_eq_rescale :
    altSineSeries = PowerSeries.rescale (-4 : ℚ)
      (PowerSeries.mk fun n ↦ 1 / ((2 : ℚ) ^ (2 * n) * ((2 * n + 1).factorial : ℚ))) := by
  ext n; rw [altSineSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    show (-4 : ℚ) ^ n = (-1 : ℚ) ^ n * (2 : ℚ) ^ (2 * n) by
      rw [show (-4 : ℚ) = -1 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul]]
  field_simp [show (2 : ℚ) ^ (2 * n) ≠ 0 by positivity]

private lemma prod_coeff_altSine {k : ℕ} {c : Fin k → ℕ}
    (hc : c ∈ Combinatorics.weightPartitions k) :
    ∏ i : Fin k, PowerSeries.coeff (i.1 + 1) altSineSeries ^ c i =
      (-1 : ℚ) ^ k / ∏ i : Fin k, ((2 * (i.1 + 1) + 1).factorial : ℚ) ^ c i := by
  simp_rw [altSineSeries, PowerSeries.coeff_mk, div_pow, Finset.prod_div_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, Combinatorics.mem_weightPartitions_iff.mp hc]

private lemma coeff_logOf_altSine (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.logOf altSineSeries) =
      (-4 : ℚ) ^ k * halfBernoulliLogSeq k / (k : ℚ) := by
  rcases eq_or_ne k 0 with rfl | _
  · simp [altSineSeries, PowerSeries.constantCoeff_logOf]
  let S : PowerSeries ℚ :=
    PowerSeries.mk fun n ↦ 1 / ((2 : ℚ) ^ (2 * n) * ((2 * n + 1).factorial : ℚ))
  let t : ℕ → ℚ := fun m ↦ (-4 : ℚ) ^ m * halfBernoulliLogSeq m
  have hderiv_res : d⁄dX (PowerSeries.rescale (-4 : ℚ) S) = PowerSeries.C (-4 : ℚ) *
      PowerSeries.rescale (-4 : ℚ) (d⁄dX S) := by
    ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']; ring
  have hres_tail : PowerSeries.C (-4 : ℚ) * PowerSeries.rescale (-4 : ℚ)
      (PowerSeries.mk fun n ↦ halfBernoulliLogSeq (n + 1)) = PowerSeries.mk fun n ↦ t (n + 1) := by
    ext n; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]; simp only [t, pow_succ']; ring
  have hmul : (PowerSeries.mk fun n ↦ t (n + 1)) * altSineSeries = d⁄dX altSineSeries := by
    rw [altSineSeries_eq_rescale, ← hres_tail, hderiv_res]
    have hrec := congrArg (PowerSeries.rescale (-4 : ℚ)) bernoulliTail_mul_sinhDivHalf_eq_derivative
    rw [map_mul] at hrec
    change PowerSeries.C (-4 : ℚ) * PowerSeries.rescale (-4 : ℚ)
        (PowerSeries.mk fun n ↦ halfBernoulliLogSeq (n + 1)) * PowerSeries.rescale (-4 : ℚ) S = _
    rw [mul_assoc, hrec]
  rw [(PowerSeries.logOf_eq_mk_iff (by simp [altSineSeries]) t).mpr hmul, PowerSeries.coeff_mk]
  simp only [t, smul_eq_mul, div_eq_inv_mul]

private lemma coeff_inv_altSine (k : ℕ) :
    PowerSeries.coeff k altSineSeries⁻¹ = (-4 : ℚ) ^ k * bernoulliInvSeq k := by
  have hinv_eq : altSineSeries *
      PowerSeries.rescale (-4 : ℚ) (PowerSeries.mk bernoulliInvSeq) = 1 := by
    rw [altSineSeries_eq_rescale, ← map_mul, sinhDivHalf_mul_bernoulliInv, map_one]
  have hunit : IsUnit altSineSeries :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [altSineSeries])
  have hf_inv : altSineSeries⁻¹ =
      PowerSeries.rescale (-4 : ℚ) (PowerSeries.mk bernoulliInvSeq) :=
    hunit.mul_left_cancel (by rw [altSineSeries.mul_inv_cancel (by simp [altSineSeries]), hinv_eq])
  rw [hf_inv, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]

/-- Merca's logarithmic partition-sum formula for $\zeta(2k)$ ($k \ge 1$):
$\zeta(2k) = k \pi^{2k} \sum_{\sum (i+1) c_i = k}
\frac{(-1)^{k + \sum c_i} (\sum c_i - 1)!}{\prod_{i=0}^{k-1} (2(i+1)+1)!^{c_i} c_i!}$. -/
theorem riemannZeta_two_mul_nat_eq_sum_weightPartitions_log {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * k : ℕ) =
      (k : ℂ) * (Real.pi : ℂ) ^ (2 * k) *
        ∑ c ∈ Combinatorics.weightPartitions k,
          (-1 : ℂ) ^ (k + ∑ i : Fin k, c i) *
            (((∑ i : Fin k, c i - 1).factorial : ℂ) /
              ∏ i : Fin k,
                (((2 * (i.1 + 1) + 1).factorial : ℂ) ^ c i * ((c i).factorial : ℂ))) := by
  have hlog := PowerSeries.coeff_logOf_eq_sum_weightPartitions
    (by simp [altSineSeries] : PowerSeries.constantCoeff altSineSeries = 1) hk
  rw [coeff_logOf_altSine k] at hlog
  have hrat : (-4 : ℚ) ^ k * halfBernoulliLogSeq k / (k : ℚ) =
      ∑ c ∈ Combinatorics.weightPartitions k, (-1 : ℚ) ^ (∑ i : Fin k, c i - 1 + k) *
        (((∑ i : Fin k, c i - 1).factorial : ℚ) /
          ∏ i : Fin k, (((2 * (i.1 + 1) + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ))) := by
    rw [hlog]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [prod_coeff_altSine hc, Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_mul_distrib,
      pow_add]; ring
  have hC := congrArg (algebraMap ℚ ℂ) hrat
  simp only [eq_ratCast] at hC; push_cast at hC
  have hk_ne : k ≠ 0 := by omega
  rw [show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring, riemannZeta_two_mul_nat hk_ne]
  have hmul : (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
      (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) =
      -(k : ℂ) * (Real.pi : ℂ) ^ (2 * k) *
        ((-4 : ℂ) ^ k * ((bernoulli (2 * k) : ℂ) / (2 * ((2 * k).factorial : ℂ))) / (k : ℂ)) := by
    rw [show (-4 : ℂ) ^ k = (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) by
        rw [show (-4 : ℂ) = -1 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul],
      show (2 : ℂ) ^ (2 * k) = 2 * (2 : ℂ) ^ (2 * k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)], pow_succ]
    field_simp [Nat.cast_ne_zero.mpr hk_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))]
  have hhalf : ((halfBernoulliLogSeq k : ℚ) : ℂ) =
      (bernoulli (2 * k) : ℂ) / (2 * ((2 * k).factorial : ℂ)) := by
    simp only [halfBernoulliLogSeq]; push_cast; rfl
  rw [hmul, ← hhalf, hC, show -(k : ℂ) * (Real.pi : ℂ) ^ (2 * k) *
      ∑ c ∈ Combinatorics.weightPartitions k, (-1 : ℂ) ^ (∑ i : Fin k, c i - 1 + k) *
        (((∑ i : Fin k, c i - 1).factorial : ℂ) / ∏ i : Fin k,
          (((2 * (i.1 + 1) + 1).factorial : ℂ) ^ c i * ((c i).factorial : ℂ))) =
      ∑ c ∈ Combinatorics.weightPartitions k, -((k : ℂ) * (Real.pi : ℂ) ^ (2 * k) *
        ((-1 : ℂ) ^ (∑ i : Fin k, c i - 1 + k) * (((∑ i : Fin k, c i - 1).factorial : ℂ) /
          ∏ i : Fin k, (((2 * (i.1 + 1) + 1).factorial : ℂ) ^ c i * ((c i).factorial : ℂ))))) by
      rw [neg_mul, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hsum_pos : 1 ≤ ∑ i : Fin k, c i := by
    by_contra h0
    have hci : ∀ i : Fin k, c i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega))
    have hwt := Combinatorics.mem_weightPartitions_iff.mp hc
    simp only [hci, mul_zero, Finset.sum_const_zero] at hwt; omega
  have hsign : -((-1 : ℂ) ^ (∑ i : Fin k, c i - 1 + k)) = (-1 : ℂ) ^ (k + ∑ i : Fin k, c i) := by
    rw [show k + ∑ i : Fin k, c i = (∑ i : Fin k, c i - 1 + k) + 1 by omega, pow_succ]; ring
  rw [← hsign]; ring

/-- Merca's inverse partition-sum formula for $\zeta(2k)$ ($k \ge 1$):
$\zeta(2k) = \frac{(2\pi)^{2k}}{2(2^{2k}-2)} \sum_{\sum (i+1) c_i = k}
\frac{(-1)^{k + \sum c_i} (\sum c_i)!}{\prod_{i=0}^{k-1} (2(i+1)+1)!^{c_i} c_i!}$. -/
theorem riemannZeta_two_mul_nat_eq_sum_weightPartitions_inv {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * k : ℕ) =
      ((2 * (Real.pi : ℂ)) ^ (2 * k) / (2 * ((2 : ℂ) ^ (2 * k) - 2))) *
        ∑ c ∈ Combinatorics.weightPartitions k,
          (-1 : ℂ) ^ (k + ∑ i : Fin k, c i) *
            (((∑ i : Fin k, c i).factorial : ℂ) /
              ∏ i : Fin k,
                (((2 * (i.1 + 1) + 1).factorial : ℂ) ^ c i * ((c i).factorial : ℂ))) := by
  have hinv := PowerSeries.coeff_inv_eq_sum_weightPartitions
    (by simp [altSineSeries] : PowerSeries.constantCoeff altSineSeries = 1) k
  rw [coeff_inv_altSine k] at hinv
  have hrat : (-4 : ℚ) ^ k * bernoulliInvSeq k =
      ∑ c ∈ Combinatorics.weightPartitions k, (-1 : ℚ) ^ (k + ∑ i : Fin k, c i) *
        (((∑ i : Fin k, c i).factorial : ℚ) /
          ∏ i : Fin k, (((2 * (i.1 + 1) + 1).factorial : ℚ) ^ c i * ((c i).factorial : ℚ))) := by
    rw [hinv]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hmult : (Nat.multinomial Finset.univ c : ℚ) =
        ((∑ i : Fin k, c i).factorial : ℚ) / ∏ i : Fin k, ((c i).factorial : ℚ) := by
      have hq : (∏ i : Fin k, ((c i).factorial : ℚ)) * (Nat.multinomial Finset.univ c : ℚ) =
          ((∑ i : Fin k, c i).factorial : ℚ) := by exact_mod_cast Nat.multinomial_spec Finset.univ c
      field_simp [Finset.prod_ne_zero_iff.mpr fun i _ ↦ (by positivity : ((c i).factorial : ℚ) ≠ 0)]
      linarith
    rw [prod_coeff_altSine hc, hmult, Finset.prod_mul_distrib, pow_add]; ring
  have hC := congrArg (algebraMap ℚ ℂ) hrat
  simp only [eq_ratCast] at hC; push_cast at hC
  have hk_ne : k ≠ 0 := by omega
  rw [show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; ring, riemannZeta_two_mul_nat hk_ne]
  have hzpow : (2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ (1 - (2 * k : ℤ)) = 2 := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ two_ne_zero]
    push_cast; norm_num
  have hden_ne : (2 : ℂ) ^ (2 * k) - 2 ≠ 0 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) :=
      calc (4 : ℝ) = (2 : ℝ) ^ (2 * 1) := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℂ) ^ (2 * k) - 2 = (((2 : ℝ) ^ (2 * k) - 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  rw [← hC, show ((bernoulliInvSeq k : ℚ) : ℂ) =
        ((2 : ℂ) ^ (1 - (2 * k : ℤ)) - 1) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) by
      simp only [bernoulliInvSeq]; push_cast; rfl,
    show (-4 : ℂ) ^ k = (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) by
      rw [show (-4 : ℂ) = -1 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul],
    show (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) *
        (((2 : ℂ) ^ (1 - (2 * k : ℤ)) - 1) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
      (-1 : ℂ) ^ k * ((2 : ℂ) ^ (2 * k) * ((2 : ℂ) ^ (1 - (2 * k : ℤ)) - 1)) *
        (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) by ring,
    mul_sub ((2 : ℂ) ^ (2 * k)) _ 1, mul_one ((2 : ℂ) ^ (2 * k)), hzpow, mul_pow]
  field_simp [hden_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))]
  rw [show (2 : ℂ) ^ (2 * k) = 2 * (2 : ℂ) ^ (2 * k - 1) by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)], pow_succ]; ring

end MercaPartitionSums

end Papers.arxiv_2603_27266
