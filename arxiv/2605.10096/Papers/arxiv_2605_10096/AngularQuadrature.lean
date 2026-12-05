module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10096.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Angular Quadrature Estimate

Formalization of Section 3 (Lemma `\label{lem:angular}` and the scaled chord estimate) of
Samuel Korsky's paper *Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy*
(`arXiv:2605.10096`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_10096.abs_cos_hasSum_fourier`: pointwise Fourier cosine series of
  `|Real.cos u|`.
* `Papers.arxiv_2605_10096.sum_cos_sub_div_eq`: root-of-unity / Dirichlet cosine sum over
  `k : Fin n`.
* `Papers.arxiv_2605_10096.angular_quadrature`: Lemma `\label{lem:angular}`, uniform `O(1/n)`
  angular quadrature estimate for `∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ|`.
* `Papers.arxiv_2605_10096.angular_quadrature_chord_scaled`: scaled chord estimate
  `|(h / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * n / (π * ε) * h| ≤ C * D / (ε * n)`.

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 3 (The Angular Quadrature Estimate, lines 202–274), Lemma `\label{lem:angular}`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_10096

/-! ### 1. Fourier series of `|cos u|` -/

private lemma absCos_periodic :
    Function.Periodic (fun u : ℝ ↦ ((|Real.cos u| : ℝ) : ℂ)) Real.pi := by
  intro u
  dsimp only
  rw [Real.cos_add_pi, abs_neg]

private noncomputable def absCosCircle : C(AddCircle Real.pi, ℂ) where
  toFun := absCos_periodic.lift
  continuous_toFun :=
    Continuous.quotient_lift
      (Complex.continuous_ofReal.comp (continuous_abs.comp Real.continuous_cos)) _

private lemma absCosCircle_coe (u : ℝ) :
    absCosCircle (u : AddCircle Real.pi) = ((|Real.cos u| : ℝ) : ℂ) :=
  absCos_periodic.lift_coe u

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma odd_one_sub_two_mul_ne_zero (k : ℤ) : (1 - 2 * (k : ℂ)) ≠ 0 := by
  have h : (1 - 2 * k : ℤ) ≠ 0 := by omega
  exact_mod_cast h

private lemma odd_one_add_two_mul_ne_zero (k : ℤ) : (1 + 2 * (k : ℂ)) ≠ 0 := by
  have h : (1 + 2 * k : ℤ) ≠ 0 := by omega
  exact_mod_cast h

private lemma fourierCoeff_absCosCircle (k : ℤ) :
    fourierCoeff (hT := ⟨Real.pi_pos⟩) (absCosCircle : AddCircle Real.pi → ℂ) k =
      2 * (-1 : ℂ) ^ k / ((Real.pi : ℂ) * (1 - 4 * (k : ℂ) ^ 2)) := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [fourierCoeff_eq_intervalIntegral absCosCircle k (-Real.pi / 2)]
  have h_end : -Real.pi / 2 + Real.pi = Real.pi / 2 := by ring
  rw [h_end]
  let c₁ : ℂ := (1 - 2 * (k : ℂ)) * Complex.I
  let c₂ : ℂ := (-1 - 2 * (k : ℂ)) * Complex.I
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (odd_one_sub_two_mul_ne_zero k) Complex.I_ne_zero
  have hc₂ : c₂ ≠ 0 := by
    have h2 : (-1 - 2 * (k : ℂ)) ≠ 0 := by
      have h : (-1 - 2 * k : ℤ) ≠ 0 := by omega
      exact_mod_cast h
    exact mul_ne_zero h2 Complex.I_ne_zero
  have h_congr :
      (∫ x in (-Real.pi / 2)..(Real.pi / 2),
          @fourier Real.pi (-k) (x : AddCircle Real.pi) •
            absCosCircle (x : AddCircle Real.pi)) =
        ∫ x in (-Real.pi / 2)..(Real.pi / 2),
          (Complex.exp (c₁ * (x : ℂ)) + Complex.exp (c₂ * (x : ℂ))) / 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hcos_nonneg : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc (by simpa [neg_div] using hx)
    rw [smul_eq_mul, absCosCircle_coe, abs_of_nonneg hcos_nonneg, fourier_coe_apply]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h_exp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / (Real.pi : ℂ)) =
          Complex.exp ((-2 * (k : ℂ) * Complex.I) * (x : ℂ)) := by
      congr 1
      push_cast
      field_simp [hpi_ne]
    rw [h_exp, Complex.ofReal_cos, Complex.cos]
    have h1 :
        Complex.exp ((-2 * (k : ℂ) * Complex.I) * (x : ℂ)) * Complex.exp ((x : ℂ) * Complex.I) =
          Complex.exp (c₁ * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c₁]
      ring
    have h2 :
        Complex.exp ((-2 * (k : ℂ) * Complex.I) * (x : ℂ)) *
            Complex.exp (-(x : ℂ) * Complex.I) =
          Complex.exp (c₂ * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c₂]
      ring
    rw [mul_div_assoc', mul_add, h2, h1, add_comm]
  rw [h_congr]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c₁ * (x : ℂ)))
      MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c₂ * (x : ℂ)))
      MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
    integral_exp_mul_complex hc₁, integral_exp_mul_complex hc₂]
  have hexp_k : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hexp_neg_k : Complex.exp (-(k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k := by
    have hcast : -(k : ℂ) * ((Real.pi : ℂ) * Complex.I) =
        ((-k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      push_cast; rfl
    rw [hcast, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_neg]
  have hexp_half : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
    Complex.exp_pi_div_two_mul_I
  have hexp_neg_half : Complex.exp (-((Real.pi : ℂ) / 2) * Complex.I) = -Complex.I := by
    rw [neg_mul, Complex.exp_neg, hexp_half, Complex.inv_I]
  have hc₁_top :
      Complex.exp (c₁ * ((Real.pi : ℂ) / 2)) = Complex.I * (-1 : ℂ) ^ k := by
    have hsplit : c₁ * ((Real.pi : ℂ) / 2) =
        (Real.pi : ℂ) / 2 * Complex.I + -(k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [c₁]
      ring
    rw [hsplit, Complex.exp_add, hexp_half, hexp_neg_k]
  have hc₁_bot :
      Complex.exp (c₁ * (-(Real.pi : ℂ) / 2)) = -Complex.I * (-1 : ℂ) ^ k := by
    have hsplit : c₁ * (-(Real.pi : ℂ) / 2) =
        -((Real.pi : ℂ) / 2) * Complex.I + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [c₁]
      ring
    rw [hsplit, Complex.exp_add, hexp_neg_half, hexp_k]
  have hc₂_top :
      Complex.exp (c₂ * ((Real.pi : ℂ) / 2)) = -Complex.I * (-1 : ℂ) ^ k := by
    have hsplit : c₂ * ((Real.pi : ℂ) / 2) =
        -((Real.pi : ℂ) / 2) * Complex.I + -(k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [c₂]
      ring
    rw [hsplit, Complex.exp_add, hexp_neg_half, hexp_neg_k]
  have hc₂_bot :
      Complex.exp (c₂ * (-(Real.pi : ℂ) / 2)) = Complex.I * (-1 : ℂ) ^ k := by
    have hsplit : c₂ * (-(Real.pi : ℂ) / 2) =
        (Real.pi : ℂ) / 2 * Complex.I + (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [c₂]
      ring
    rw [hsplit, Complex.exp_add, hexp_half, hexp_k]
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr_top : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; rfl
  have hr_bot : ((-Real.pi / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 := by push_cast; rfl
  rw [hr_top, hr_bot, hc₁_top, hc₁_bot, hc₂_top, hc₂_bot, Complex.real_smul]
  dsimp [c₁, c₂]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1m : 1 - 2 * (k : ℂ) ≠ 0 := odd_one_sub_two_mul_ne_zero k
  have h1p : 1 + 2 * (k : ℂ) ≠ 0 := odd_one_add_two_mul_ne_zero k
  have h2m : -1 - 2 * (k : ℂ) ≠ 0 := by
    have h : (-1 - 2 * k : ℤ) ≠ 0 := by omega
    exact_mod_cast h
  have h_diff_eq : 1 - 4 * (k : ℂ) ^ 2 = (1 - 2 * (k : ℂ)) * (1 + 2 * (k : ℂ)) := by ring
  push_cast
  rw [h_diff_eq]
  field_simp [hpi_c, hI, h1m, h1p, h2m]
  ring

private lemma summable_fourierCoeff_absCosCircle :
    Summable (fourierCoeff (hT := ⟨Real.pi_pos⟩) (absCosCircle : AddCircle Real.pi → ℂ)) := by
  have h_bound_sum : Summable (fun k : ℤ ↦ (2 / (3 * Real.pi)) * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left (2 / (3 * Real.pi))
  refine Summable.of_norm_bounded_eventually h_bound_sum ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset ?_
  intro k hk
  simp only [Set.mem_singleton_iff]
  by_contra hk0
  apply hk
  rw [fourierCoeff_absCosCircle k]
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk_int : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast hk_int
  have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
    simpa [sq_abs] using h1
  have hden : 3 * (k : ℝ) ^ 2 ≤ |1 - 4 * (k : ℝ) ^ 2| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hpos_den : 0 < 3 * (k : ℝ) ^ 2 := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_norm :
      ‖2 * (-1 : ℂ) ^ k / ((Real.pi : ℂ) * (1 - 4 * (k : ℂ) ^ 2))‖ =
        2 / (Real.pi * |1 - 4 * (k : ℝ) ^ 2|) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_zpow, norm_neg, norm_one, one_zpow,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
    have hcast : ((1 - 4 * (k : ℂ) ^ 2) : ℂ) = ((1 - 4 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  calc
    2 / (Real.pi * |1 - 4 * (k : ℝ) ^ 2|)
        ≤ 2 / (Real.pi * (3 * (k : ℝ) ^ 2)) := by
          gcongr
    _ = (2 / (3 * Real.pi)) * (1 / (k : ℝ) ^ 2) := by ring

/-- Pointwise Fourier cosine expansion of `|Real.cos u|`:
`|cos u| = 2/π + (4/π) * ∑_{r=1}^∞ ((-1)^r / (1 - 4r^2)) cos(2ru)`. -/
theorem abs_cos_hasSum_fourier (u : ℝ) :
    HasSum
      (fun r : ℕ ↦
        if r = 0 then 2 / Real.pi
        else 4 / Real.pi * ((-1 : ℝ) ^ r / (1 - 4 * (r : ℝ) ^ 2)) * Real.cos (2 * (r : ℝ) * u))
      |Real.cos u| := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let f : ℤ → ℂ := fun k ↦
    fourierCoeff (hT := ⟨Real.pi_pos⟩) (absCosCircle : AddCircle Real.pi → ℂ) k •
      (@fourier Real.pi k (u : AddCircle Real.pi))
  have h_int : HasSum f ((|Real.cos u| : ℝ) : ℂ) := by
    simpa [f, absCosCircle_coe] using
      has_pointwise_sum_fourier_series_of_summable summable_fourierCoeff_absCosCircle
        (u : AddCircle Real.pi)
  have h_nat_neg : HasSum (fun r : ℕ ↦ f r + f (-r)) (((|Real.cos u| : ℝ) : ℂ) + f 0) :=
    h_int.nat_add_neg
  have h_zero : HasSum (fun r : ℕ ↦ if r = 0 then -f 0 else 0) (-f 0) :=
    hasSum_ite_eq 0 (-f 0)
  have h_comb :
      HasSum (fun r : ℕ ↦ (f r + f (-r)) + (if r = 0 then -f 0 else 0))
        ((|Real.cos u| : ℝ) : ℂ) := by
    simpa using h_nat_neg.add h_zero
  have h_simp :
      (fun r : ℕ ↦ (f r + f (-r)) + (if r = 0 then -f 0 else 0)) =
        fun r : ℕ ↦
          ((if r = 0 then 2 / Real.pi
            else 4 / Real.pi * ((-1 : ℝ) ^ r / (1 - 4 * (r : ℝ) ^ 2)) *
              Real.cos (2 * (r : ℝ) * u) : ℝ) : ℂ) := by
    ext r
    by_cases hr : r = 0
    · subst hr
      simp [f, fourierCoeff_absCosCircle]
    · simp only [hr, ↓reduceIte, add_zero, f, smul_eq_mul, fourierCoeff_absCosCircle]
      have h_coeff_eq :
          2 * (-1 : ℂ) ^ (-(r : ℤ)) / ((Real.pi : ℂ) * (1 - 4 * ((-(r : ℤ) : ℤ) : ℂ) ^ 2)) =
            2 * (-1 : ℂ) ^ (r : ℤ) / ((Real.pi : ℂ) * (1 - 4 * ((r : ℤ) : ℂ) ^ 2)) := by
        rw [neg_one_zpow_neg]
        have hsq : ((-(r : ℤ) : ℤ) : ℂ) ^ 2 = ((r : ℤ) : ℂ) ^ 2 := by push_cast; ring
        rw [hsq]
      rw [h_coeff_eq, ← mul_add]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h_fourier_sum :
          @fourier Real.pi (r : ℤ) (u : AddCircle Real.pi) +
              @fourier Real.pi (-(r : ℤ)) (u : AddCircle Real.pi) =
            2 * (Real.cos (2 * (r : ℝ) * u) : ℂ) := by
        rw [fourier_coe_apply, fourier_coe_apply]
        simp only [Int.cast_neg, Int.cast_natCast]
        have h1 :
            2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (u : ℂ) / (Real.pi : ℂ) =
              ((2 * (r : ℝ) * u : ℝ) : ℂ) * Complex.I := by
          push_cast
          field_simp [hpi_ne]
        have h2 :
            2 * (Real.pi : ℂ) * Complex.I * -(r : ℂ) * (u : ℂ) / (Real.pi : ℂ) =
              -((2 * (r : ℝ) * u : ℝ) : ℂ) * Complex.I := by
          push_cast
          field_simp [hpi_ne]
        rw [h1, h2, Complex.ofReal_cos, Complex.cos, add_comm (Complex.exp _)]
        ring
      rw [h_fourier_sum]
      have hzpow : (-1 : ℂ) ^ (r : ℤ) = ((-1 : ℝ) ^ r : ℂ) := by push_cast; rfl
      rw [hzpow]
      have h1m : 1 - 2 * (r : ℂ) ≠ 0 := odd_one_sub_two_mul_ne_zero r
      have h1p : 1 + 2 * (r : ℂ) ≠ 0 := odd_one_add_two_mul_ne_zero r
      have h_diff_eq : 1 - 4 * (r : ℂ) ^ 2 = (1 - 2 * (r : ℂ)) * (1 + 2 * (r : ℂ)) := by ring
      push_cast
      rw [h_diff_eq]
      field_simp [hpi_ne, h1m, h1p]
      ring
  rw [h_simp] at h_comb
  simpa [Function.comp_def] using h_comb.map Complex.reCLM Complex.reCLM.continuous

/-! ### 2. Dirichlet / root-of-unity cosine sum -/

/-- Root-of-unity cancellation for evenly spaced angles:
`∑ k : Fin n, cos (2 * r * (θ - π k / n)) = if n ∣ r then n * cos (2 * r * θ) else 0`. -/
theorem sum_cos_sub_div_eq {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (θ : ℝ) :
    ∑ k : Fin n, Real.cos (2 * (r : ℝ) * (θ - Real.pi * (k : ℝ) / (n : ℝ))) =
      if n ∣ r then (n : ℝ) * Real.cos (2 * (r : ℝ) * θ) else 0 := by
  let w : ℂ := Complex.exp (2 * (r : ℂ) * (θ : ℂ) * Complex.I)
  let ζ : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * (r : ℂ) / (n : ℂ) * Complex.I)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_re_term : ∀ k : Fin n,
      Real.cos (2 * (r : ℝ) * (θ - Real.pi * (k : ℝ) / (n : ℝ))) = (w * ζ ^ (k : ℕ)).re := by
    intro k
    have hexp :
        w * ζ ^ (k : ℕ) =
          Complex.exp
            (((2 * (r : ℝ) * (θ - Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp [w, ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have h_sum_re :
      ∑ k : Fin n, Real.cos (2 * (r : ℝ) * (θ - Real.pi * (k : ℝ) / (n : ℝ))) =
        (w * ∑ k ∈ Finset.range n, ζ ^ k).re := by
    simp_rw [h_re_term, ← Complex.re_sum, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ζ ^ k),
      Finset.mul_sum]
  rw [h_sum_re]
  have hζ_iff : ζ = 1 ↔ n ∣ r := by
    have hinv : ζ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (n : ℂ)))⁻¹ := by
      dsimp [ζ]
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [hinv, inv_eq_one, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega : n ≠ 0)]
  by_cases hdvd : n ∣ r
  · have hζ1 : ζ = 1 := hζ_iff.mpr hdvd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, hζ1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hw_re : w.re = Real.cos (2 * (r : ℝ) * θ) := by
      dsimp [w]
      have hcast :
          2 * (r : ℂ) * (θ : ℂ) * Complex.I = ((2 * (r : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [hcast, Complex.exp_ofReal_mul_I_re]
    rw [mul_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, hw_re]
  · have hζne : ζ ≠ 1 := fun h ↦ hdvd (hζ_iff.mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, geom_sum_eq hζne n]
    have hζn : ζ ^ n = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (-2 * (Real.pi : ℂ) * (r : ℂ) / (n : ℂ) * Complex.I) =
          ((-(r : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hn0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζn]

/-! ### 3. Angular quadrature estimate -/

private lemma exists_angle_of_norm_eq_one (t : EuclideanSpace ℝ (Fin 2)) (ht : ‖t‖ = 1) :
    ∃ θ : ℝ, t = polarUnitVec θ := by
  let s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨t, mem_sphere_zero_iff_norm.mpr ht⟩
  let a : AddCircle (2 * Real.pi) := TauCeti.circleSphereHomeomorph.symm s
  obtain ⟨θ, hθ⟩ := Quotient.exists_rep a
  refine ⟨θ, ?_⟩
  have hs : (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) :
      EuclideanSpace ℝ (Fin 2)) = t := by
    have hquot : (θ : AddCircle (2 * Real.pi)) = a := hθ
    rw [hquot]
    exact congrArg Subtype.val (TauCeti.circleSphereHomeomorph.apply_symm_apply s)
  rw [polarUnitVec_eq_circleSphereHomeomorph]
  exact hs.symm

private lemma inner_polarUnitVec_dirVec (θ : ℝ) (n : ℕ) (k : Fin n) :
    ⟪polarUnitVec θ, dirVec n k⟫_ℝ = Real.cos (θ - Real.pi * (k : ℝ) / (n : ℝ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, polarUnitVec_apply_zero, polarUnitVec_apply_one,
    dirVec_apply_zero, dirVec_apply_one]
  rw [← Real.cos_sub, ← Real.cos_neg, neg_sub]

/-- **Lemma (`\label{lem:angular}`, Angular quadrature)**: uniformly for every `n ≥ 1` and
unit vector `t ∈ S¹`, `|∑_{k=0}^{n-1} |t · ν_k| - 2n / π| ≤ C / n`. -/
theorem angular_quadrature :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ t : EuclideanSpace ℝ (Fin 2), ‖t‖ = 1 →
        |(∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ|) - 2 * (n : ℝ) / Real.pi| ≤ C / (n : ℝ) := by
  refine ⟨2 * Real.pi / 9, by positivity, fun n hn t ht ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := exists_angle_of_norm_eq_one t ht
  simp_rw [inner_polarUnitVec_dirVec]
  let g : Fin n → ℕ → ℝ := fun k r ↦
    if r = 0 then 2 / Real.pi
    else 4 / Real.pi * ((-1 : ℝ) ^ r / (1 - 4 * (r : ℝ) ^ 2)) *
      Real.cos (2 * (r : ℝ) * (θ - Real.pi * (k : ℝ) / (n : ℝ)))
  have hg_sum : HasSum (fun r : ℕ ↦ ∑ k : Fin n, g k r)
      (∑ k : Fin n, |Real.cos (θ - Real.pi * (k : ℝ) / (n : ℝ))|) :=
    hasSum_sum fun k _ ↦ abs_cos_hasSum_fourier (θ - Real.pi * (k : ℝ) / (n : ℝ))
  have hg0 : (∑ r ∈ Finset.range 1, ∑ k : Fin n, g k r) = 2 * (n : ℝ) / Real.pi := by
    simp [g]
    ring
  have hg_shift : HasSum (fun r : ℕ ↦ ∑ k : Fin n, g k (r + 1))
      ((∑ k : Fin n, |Real.cos (θ - Real.pi * (k : ℝ) / (n : ℝ))|) - 2 * (n : ℝ) / Real.pi) := by
    rw [← hg0]
    exact (hasSum_nat_add_iff' 1).mpr hg_sum
  let h : ℕ → ℝ := fun r ↦ ∑ k : Fin n, g k (r + 1)
  have hh_eval : ∀ r : ℕ,
      h r = if n ∣ (r + 1) then
          4 / Real.pi * ((-1 : ℝ) ^ (r + 1) / (1 - 4 * ((r + 1 : ℕ) : ℝ) ^ 2)) *
            ((n : ℝ) * Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ))
        else 0 := by
    intro r
    dsimp [h, g]
    rw [← Finset.mul_sum, sum_cos_sub_div_eq hn (r + 1) θ]
    split_ifs <;> ring
  let φ : ℕ → ℕ := fun j ↦ (j + 1) * n - 1
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h_eq
    have h1 : 1 ≤ (j₁ + 1) * n := Nat.mul_pos (Nat.succ_pos j₁) hn
    have h2 : 1 ≤ (j₂ + 1) * n := Nat.mul_pos (Nat.succ_pos j₂) hn
    dsimp [φ] at h_eq
    have hmul : (j₁ + 1) * n = (j₂ + 1) * n := by omega
    have hsucc : j₁ + 1 = j₂ + 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hmul
    omega
  have hh_zero : ∀ r ∉ Set.range φ, h r = 0 := by
    intro r hr
    rw [hh_eval r, ite_eq_right_iff]
    intro hdvd
    exfalso
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq
      · omega
    apply hr
    refine ⟨q - 1, ?_⟩
    dsimp [φ]
    have hmul : (q - 1 + 1) * n = r + 1 := by
      rw [Nat.sub_add_cancel hq_pos, mul_comm, hq]
    omega
  have hg_sub : HasSum (fun j : ℕ ↦ h (φ j))
      ((∑ k : Fin n, |Real.cos (θ - Real.pi * (k : ℝ) / (n : ℝ))|) - 2 * (n : ℝ) / Real.pi) :=
    (hφ_inj.hasSum_iff hh_zero).mpr hg_shift
  let bound : ℕ → ℝ := fun j ↦
    (4 / (3 * Real.pi * (n : ℝ))) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)
  have h_zeta_shift : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)
        (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range 1, (1 : ℝ) / (j : ℝ) ^ 2) :=
      (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using hz
  have h_bound_sum : HasSum bound ((4 / (3 * Real.pi * (n : ℝ))) * (Real.pi ^ 2 / 6)) :=
    h_zeta_shift.mul_left (4 / (3 * Real.pi * (n : ℝ)))
  have h_term_le : ∀ j : ℕ, ‖h (φ j)‖ ≤ bound j := by
    intro j
    have h_add : φ j + 1 = (j + 1) * n := by
      dsimp [φ]
      exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos j) hn)
    have hdvd : n ∣ (φ j + 1) := by
      rw [h_add]
      exact dvd_mul_left n (j + 1)
    rw [hh_eval (φ j), ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, h_add, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hm_ge : (1 : ℝ) ≤ (((j + 1) * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos j) hn
    have hm_sq_ge : (1 : ℝ) ≤ (((j + 1) * n : ℕ) : ℝ) ^ 2 := by nlinarith
    have hden_ge : 3 * (((j + 1) * n : ℕ) : ℝ) ^ 2 ≤
        |1 - 4 * (((j + 1) * n : ℕ) : ℝ) ^ 2| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have h_abs4 : |4| / |Real.pi| = 4 / Real.pi := by
      rw [abs_of_pos (by positivity), abs_of_pos hpi_pos]
    have h_absn : |(n : ℝ)| = (n : ℝ) := abs_of_pos hn_pos
    have h_cos : |Real.cos (2 * (((j + 1) * n : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    rw [h_abs4, h_absn]
    have h1 :
        4 / Real.pi * (1 / |1 - 4 * (((j + 1) * n : ℕ) : ℝ) ^ 2|) *
            ((n : ℝ) * |Real.cos (2 * (((j + 1) * n : ℕ) : ℝ) * θ)|) ≤
          4 / Real.pi * (1 / (3 * (((j + 1) * n : ℕ) : ℝ) ^ 2)) * ((n : ℝ) * 1) := by
      have hpos_m : 0 < 3 * (((j + 1) * n : ℕ) : ℝ) ^ 2 := by positivity
      gcongr
    refine h1.trans_eq ?_
    dsimp [bound]
    push_cast
    field_simp [hpi_pos.ne', hn_pos.ne']
  have h_norm_summable : Summable (fun j : ℕ ↦ ‖h (φ j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_le h_bound_sum.summable
  have h_le : ‖∑' j : ℕ, h (φ j)‖ ≤ ∑' j : ℕ, bound j :=
    (norm_tsum_le_tsum_norm h_norm_summable).trans
      (h_norm_summable.tsum_le_tsum h_term_le h_bound_sum.summable)
  rw [hg_sub.tsum_eq, h_bound_sum.tsum_eq, Real.norm_eq_abs] at h_le
  refine h_le.trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hpi_ne, hn_ne]
  ring

/-- Scaled chord estimate (Section 3, lines 266–274):
`|(h / ε) * ∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ| - 2 * n / (π * ε) * h| ≤ C * D / (ε * n)`. -/
theorem angular_quadrature_chord_scaled :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h ε D : ℝ), 0 ≤ h → h ≤ D → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n → ∀ t : EuclideanSpace ℝ (Fin 2), ‖t‖ = 1 →
          |(h / ε) * (∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ|) -
              2 * (n : ℝ) / (Real.pi * ε) * h| ≤
            C * D / (ε * (n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := angular_quadrature
  refine ⟨C, hC_pos, fun h ε D hh hD hε n hn t ht ↦ ?_⟩
  have h_eq :
      (h / ε) * (∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ|) - 2 * (n : ℝ) / (Real.pi * ε) * h =
        (h / ε) * ((∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ|) - 2 * (n : ℝ) / Real.pi) := by
    ring
  rw [h_eq, abs_mul, abs_of_nonneg (div_nonneg hh hε.le)]
  have h_quad := hC n hn t ht
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc
    (h / ε) * |(∑ k : Fin n, |⟪t, dirVec n k⟫_ℝ|) - 2 * (n : ℝ) / Real.pi|
        ≤ (h / ε) * (C / (n : ℝ)) := by gcongr
    _ = C * h / (ε * (n : ℝ)) := by ring
    _ ≤ C * D / (ε * (n : ℝ)) := by gcongr

end Papers.arxiv_2605_10096
