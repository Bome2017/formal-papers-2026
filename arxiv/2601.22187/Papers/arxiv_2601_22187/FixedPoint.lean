module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A root finding method with
   arbitrary order of convergence", arXiv:2601.22187 (v2), https://arxiv.org/abs/2601.22187.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2601_22187.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fixed-Point Property at `a ^ (1 / M)` (Section 2.1, Theorem (a))

Proves the root-equation equivalences for `baseFun` (`t ^ M - a = 0 ↔ 1 - t ^ M / a = 0`) and
that `a ^ ((1 : ℝ) / M)` is a fixed point of `fixedPointFun a M P` for every `a > 0`, `0 < M`,
and `P : ℕ`:

1. `baseFun_eq_zero_iff` and `baseFun_eq_zero_iff_of_nonneg`: equivalence between
   `baseFun a M t = 0`, `t ^ M - a = 0`, and (for `a > 0`, `M > 0`, `0 ≤ t`)
   `t = a ^ ((1 : ℝ) / M)`.
2. `integral_baseFun_pow_eq_beta`: substitution `u = t ^ M / a` transforming
   `∫ t in 0..a ^ (1 / M), (1 - t ^ M / a) ^ P` into
   `(a ^ (1 / M) / M) * ∫ u in 0..1, u ^ (1 / M - 1) * (1 - u) ^ P`.
3. `integral_rpow_mul_one_sub_pow_eq_gamma`: Beta–Gamma evaluation of the unit-interval integral
   in terms of `Real.Gamma (1 / M)`, `P !`, and `Real.Gamma (P + 1 + 1 / M)`.
4. `gamma_nat_add_one_add_inv`: inductive recurrence
   `Real.Gamma (P + 1 + 1 / M) = normFactor M P * (P ! * Real.Gamma (1 / M) / M)`.
5. `fixedPointFun_root`: Theorem (a), `fixedPointFun a M P (a ^ ((1 : ℝ) / M)) = a ^ ((1 : ℝ) / M)`.

## Main declarations

- `Papers.arxiv_2601_22187.baseFun_eq_zero_iff`
- `Papers.arxiv_2601_22187.baseFun_eq_zero_iff_of_nonneg`
- `Papers.arxiv_2601_22187.integral_baseFun_pow_eq_beta`
- `Papers.arxiv_2601_22187.integral_rpow_mul_one_sub_pow_eq_gamma`
- `Papers.arxiv_2601_22187.gamma_nat_add_one_add_inv`
- `Papers.arxiv_2601_22187.integral_baseFun_pow_root`
- `Papers.arxiv_2601_22187.fixedPointFun_root`

## Source correspondence

- `fp_rootfinding_by_integral.tex` (Abstract, Section 1 Theorem (a),
  and Section 2.1).

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_22187

open scoped Nat
open Finset intervalIntegral MeasureTheory Set

/-- Raising the positive `M`-th root `a ^ (1 / M)` to the `M`-th power recovers `a`. -/
lemma rpow_inv_nat_pow {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 0 < M) :
    (a ^ ((1 : ℝ) / M)) ^ M = a := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_cancel hM_ne, Real.rpow_one]

/-- For `a ≠ 0`, the zeros of `baseFun a M` coincide with the roots of `t ^ M - a = 0`. -/
lemma baseFun_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (M : ℕ) (t : ℝ) :
    baseFun a M t = 0 ↔ t ^ M - a = 0 := by
  rw [baseFun_def, sub_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq ha]

/-- For `a > 0`, `0 < M`, and `0 ≤ t`, `a ^ (1 / M)` is the unique nonnegative zero of
`baseFun a M`. -/
lemma baseFun_eq_zero_iff_of_nonneg {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) {t : ℝ}
    (ht : 0 ≤ t) : baseFun a M t = 0 ↔ t = a ^ ((1 : ℝ) / M) := by
  rw [baseFun_eq_zero_iff ha.ne' M t, sub_eq_zero]
  have hr_nonneg : 0 ≤ a ^ ((1 : ℝ) / M) := Real.rpow_nonneg ha.le _
  have hr_pow : (a ^ ((1 : ℝ) / M)) ^ M = a := rpow_inv_nat_pow ha.le hM
  calc
    t ^ M = a ↔ t ^ M = (a ^ ((1 : ℝ) / M)) ^ M := by rw [hr_pow]
    _ ↔ t = a ^ ((1 : ℝ) / M) := pow_left_inj₀ ht hr_nonneg hM.ne'

/-- Change of variables `t = a ^ (1 / M) * u ^ (1 / M)` reducing the definite integral on
`[0, a ^ (1 / M)]` to the Beta integral on `[0, 1]`. -/
theorem integral_baseFun_pow_eq_beta {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    (∫ t in (0 : ℝ)..a ^ ((1 : ℝ) / M), baseFun a M t ^ P) =
      (a ^ ((1 : ℝ) / M) / M) *
        ∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) / M - 1) * (1 - u) ^ P := by
  set r : ℝ := a ^ ((1 : ℝ) / M)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hr_pow : r ^ M = a := rpow_inv_nat_pow ha.le hM
  let psi : ℝ → ℝ := fun u ↦ r * u ^ ((1 : ℝ) / M)
  let psi' : ℝ → ℝ := fun u ↦ r * ((1 : ℝ) / M) * u ^ ((1 : ℝ) / M - 1)
  have hpsi0 : psi 0 = 0 := by
    simp [psi, hM_ne]
  have hpsi1 : psi 1 = r := by
    simp [psi]
  have hpsi_cont : ContinuousOn psi (uIcc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have hpsi_deriv : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt psi (psi' u) u := by
    intro u hu
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / M))
        (((1 : ℝ) / M) * u ^ ((1 : ℝ) / M - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    simpa [psi, psi', mul_assoc] using hd.const_mul r
  have hpsi'_nonneg : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ psi' u := by
    intro u hu
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    have hr_pos : 0 < r := Real.rpow_pos_of_pos ha _
    have hu_pos : 0 < u ^ ((1 : ℝ) / M - 1) := Real.rpow_pos_of_pos hu.1 _
    positivity
  have hsub := integral_comp_mul_deriv_of_deriv_nonneg (g := fun t ↦ baseFun a M t ^ P)
    hpsi_cont hpsi_deriv hpsi'_nonneg
  rw [hpsi0, hpsi1] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun u hu ↦ ?_
  rw [uIoc_of_le zero_le_one] at hu
  have hbase : baseFun a M (psi u) = 1 - u := by
    rw [baseFun_def]
    dsimp only [psi]
    rw [mul_pow, hr_pow, rpow_inv_nat_pow hu.1.le hM, mul_div_cancel_left₀ u ha.ne']
  dsimp [Function.comp_def, psi']
  rw [hbase]
  ring

/-- Evaluation of `∫ u in 0..1, u ^ (1 / M - 1) * (1 - u) ^ P` via the Beta and Gamma functions. -/
theorem integral_rpow_mul_one_sub_pow_eq_gamma {M : ℕ} (hM : 0 < M) (P : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) / M - 1) * (1 - u) ^ P) =
      Real.Gamma ((1 : ℝ) / M) * (P ! : ℝ) / Real.Gamma ((P : ℝ) + 1 + (1 : ℝ) / M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hs_re : 0 < ((1 : ℝ) / M : ℂ).re := by
    norm_cast
    positivity
  have ht_re : 0 < ((P : ℂ) + 1).re := by
    norm_cast
    positivity
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hs_re ht_re
  have hGamma_sum_ne : Complex.Gamma (((1 : ℝ) / M : ℂ) + ((P : ℂ) + 1)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (add_pos hs_re ht_re)
  have hbeta_eq : Complex.betaIntegral ((1 : ℝ) / M : ℂ) ((P : ℂ) + 1) =
      Complex.Gamma ((1 : ℝ) / M : ℂ) * Complex.Gamma ((P : ℂ) + 1) /
        Complex.Gamma (((1 : ℝ) / M : ℂ) + ((P : ℂ) + 1)) := by
    rw [eq_div_iff hGamma_sum_ne, mul_comm]
    exact hbeta.symm
  have hbeta_int : Complex.betaIntegral ((1 : ℝ) / M : ℂ) ((P : ℂ) + 1) =
      ((∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) / M - 1) * (1 - u) ^ P : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hcp1 : ((u : ℂ) ^ (((1 : ℝ) / M : ℂ) - 1)) = ((u ^ ((1 : ℝ) / M - 1) : ℝ) : ℂ) := by
      have h1 : (((1 : ℝ) / M : ℂ) - 1) = (((1 : ℝ) / M - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.ofReal_cpow hu.1.le]
    have hcp2 : ((1 - (u : ℂ)) ^ ((P : ℂ) + 1 - 1)) = (((1 - u) ^ P : ℝ) : ℂ) := by
      have h2 : ((P : ℂ) + 1 - 1) = (P : ℂ) := by ring
      rw [h2, Complex.cpow_natCast]
      push_cast
      ring
    rw [hcp1, hcp2]
    push_cast
    rfl
  rw [hbeta_int] at hbeta_eq
  have hGamma_P : Complex.Gamma ((P : ℂ) + 1) = ((P ! : ℝ) : ℂ) := by
    simpa [add_comm] using Complex.Gamma_nat_eq_factorial P
  have hsum_eq : (((1 : ℝ) / M : ℂ) + ((P : ℂ) + 1)) = (((P : ℝ) + 1 + (1 : ℝ) / M : ℝ) : ℂ) := by
    push_cast
    ring
  have hGamma_1M : Complex.Gamma ((1 : ℝ) / M : ℂ) = ((Real.Gamma ((1 : ℝ) / M) : ℝ) : ℂ) := by
    simpa using Complex.Gamma_ofReal ((1 : ℝ) / M)
  have hGamma_denom : Complex.Gamma (((1 : ℝ) / M : ℂ) + ((P : ℂ) + 1)) =
      ((Real.Gamma ((P : ℝ) + 1 + (1 : ℝ) / M) : ℝ) : ℂ) := by
    rw [hsum_eq]
    exact Complex.Gamma_ofReal ((P : ℝ) + 1 + (1 : ℝ) / M)
  rw [hGamma_1M, hGamma_P, hGamma_denom] at hbeta_eq
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_div] using hbeta_eq)

/-- Inductive Gamma-function identity `Γ(P + 1 + 1 / M) = normFactor M P * (P ! * Γ(1 / M) / M)`. -/
theorem gamma_nat_add_one_add_inv {M : ℕ} (hM : 0 < M) (P : ℕ) :
    Real.Gamma ((P : ℝ) + 1 + (1 : ℝ) / M) =
      normFactor M P * ((P ! : ℝ) * Real.Gamma ((1 : ℝ) / M) / M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  induction P with
  | zero =>
    simp only [Nat.cast_zero, zero_add, normFactor_zero_right, Nat.factorial_zero, Nat.cast_one,
      one_mul]
    rw [add_comm 1 ((1 : ℝ) / M), Real.Gamma_add_one (one_div_ne_zero hM_ne)]
    ring
  | succ P ih =>
    have harg_ne : (P : ℝ) + 1 + (1 : ℝ) / M ≠ 0 := by positivity
    have h1 : ((P + 1 : ℕ) : ℝ) + 1 + (1 : ℝ) / M = ((P : ℝ) + 1 + (1 : ℝ) / M) + 1 := by
      push_cast
      ring
    rw [h1, Real.Gamma_add_one harg_ne, ih, normFactor_succ, Nat.factorial_succ]
    push_cast
    have hfac : ((P : ℝ) + 1 + (1 : ℝ) / M) =
        ((P : ℝ) + 1) * (1 + 1 / (((P : ℝ) + 1) * M)) := by
      field_simp
    rw [hfac]
    ring

/-- Explicit evaluation of `∫ t in 0..a ^ (1 / M), (1 - t ^ M / a) ^ P`. -/
theorem integral_baseFun_pow_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    (∫ t in (0 : ℝ)..a ^ ((1 : ℝ) / M), baseFun a M t ^ P) =
      a ^ ((1 : ℝ) / M) / normFactor M P := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hGamma_pos : 0 < Real.Gamma ((1 : ℝ) / M) := Real.Gamma_pos_of_pos (by positivity)
  have hGamma_ne : Real.Gamma ((1 : ℝ) / M) ≠ 0 := hGamma_pos.ne'
  have hfact_ne : (P ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero P)
  have hnorm_ne : normFactor M P ≠ 0 := normFactor_ne_zero hM P
  rw [integral_baseFun_pow_eq_beta ha hM P, integral_rpow_mul_one_sub_pow_eq_gamma hM P,
    gamma_nat_add_one_add_inv hM P]
  field_simp

/-- For `a > 0`, `0 < M`, and `P : ℕ`, `a ^ (1 / M)` is a fixed point of `fixedPointFun a M P`. -/
theorem fixedPointFun_root {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) (P : ℕ) :
    fixedPointFun a M P (a ^ ((1 : ℝ) / M)) = a ^ ((1 : ℝ) / M) := by
  rw [fixedPointFun_def, integral_baseFun_pow_root ha hM P,
    mul_div_cancel₀ _ (normFactor_ne_zero hM P)]

end Papers.arxiv_2601_22187
