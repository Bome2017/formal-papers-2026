/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2610_05396.FormalSeries
public import Papers.arxiv_2610_05396.Recurrence

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Analytic Generating Functions and Main Enumeration Theorems for `\mathbb{B}_n`

Formalization of the Section 4 analytic generating function theorems, closed-form rank and total
counts, Laguerre polynomial representations, and order-3 pure recursion directly on the upper
triangular symplectic Renner monoids `\mathbb{B}_n` (`upperTriangularSymplecticMonoid n`), their
rank strata `\mathbb{B}_{n,r}` (`upperTriangularSymplecticRank n r`), and their canonical counts
`sympTotalCount` and `sympRankCount` from Reginald Koo and Zhenheng Li, *Enumeration of Upper
Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Bridges between combinatorial strata counts and Section 4 recursive arrays**:
  `sympRankCount_eq_recBCount`, `sympRankCountInt_natCast_eq_recBCount`,
  `sympRankCountInt_sub_eq_recSCount`, `sympRankCount_sub_eq_recSCount`,
  `sympRankCount_add_eq_recSCount`, `card_upperTriangularSymplecticRank_eq_recBCount`,
  `card_upperTriangularSymplecticRank_sub_eq_recSCount`, `sympTotalCount_eq_recBTotal`,
  `sympTotalCount_sub_one_eq_recSTotal`, `card_upperTriangularSymplecticMonoid_eq_recBTotal`.
- **Exponential generating function of `b_n`**:
  `hasSum_sympTotalCount_complex`, `hasSum_sympTotalCount_real`,
  `hasSum_sympTotalCount_sub_one_real`, `hasSum_card_upperTriangularSymplecticMonoid_real`.
- **Closed formula and Laguerre representation**:
  `sympTotalCount_closed_formula_rat`, `sympTotalCount_closed_formula_real`,
  `card_upperTriangularSymplecticMonoid_closed_formula_rat`,
  `card_upperTriangularSymplecticMonoid_closed_formula_real`,
  `sympTotalCount_eq_laguerre_rat`, `sympTotalCount_eq_laguerre_real`,
  `card_upperTriangularSymplecticMonoid_eq_laguerre_rat`,
  `card_upperTriangularSymplecticMonoid_eq_laguerre_real`.
- **Order-3 pure recursion**:
  `sympTotalCount_pure_recursion`, `sympTotalCount_pure_recursion_nat`,
  `card_upperTriangularSymplecticMonoid_pure_recursion`.
- **Column exponential generating functions and closed rank formula**:
  `hasSum_sympRankCountInt_complex`, `hasSum_sympRankCountInt_real`,
  `hasSum_sympRankCount_shift_real`, `hasSum_sympRankCount_Ici_real`,
  `hasSum_card_upperTriangularSymplecticRank_shift_real`,
  `sympRankCount_closed_formula_rat`, `sympRankCount_closed_formula_real`,
  `card_upperTriangularSymplecticRank_closed_formula_rat`,
  `card_upperTriangularSymplecticRank_closed_formula_real`.

## Source correspondence

- Theorem `\label{generatingBn}` (lines 1167–1285): `hasSum_sympTotalCount_complex`,
  `hasSum_sympTotalCount_real`, `hasSum_sympTotalCount_sub_one_real`,
  `hasSum_card_upperTriangularSymplecticMonoid_real`.
- Theorem `\label{formula:bn}` (lines 1292–1327): `sympTotalCount_closed_formula_rat`,
  `sympTotalCount_closed_formula_real`, `card_upperTriangularSymplecticMonoid_closed_formula_rat`,
  `card_upperTriangularSymplecticMonoid_closed_formula_real`.
- Corollary `\label{coro:LaguerrePolynomial}` (lines 1330–1338): `sympTotalCount_eq_laguerre_rat`,
  `sympTotalCount_eq_laguerre_real`, `card_upperTriangularSymplecticMonoid_eq_laguerre_rat`,
  `card_upperTriangularSymplecticMonoid_eq_laguerre_real`.
- Theorem `\label{th:pureRecursion}` (lines 1341–1391): `sympTotalCount_pure_recursion`,
  `sympTotalCount_pure_recursion_nat`, `card_upperTriangularSymplecticMonoid_pure_recursion`.
- Theorem `\label{generatingBnr}` (lines 1399–1436): `hasSum_sympRankCountInt_complex`,
  `hasSum_sympRankCountInt_real`, `hasSum_sympRankCount_shift_real`,
  `hasSum_sympRankCount_Ici_real`, `hasSum_card_upperTriangularSymplecticRank_shift_real`.
- Theorem `\label{formula:bnr}` (lines 1441–1481): `sympRankCount_closed_formula_rat`,
  `sympRankCount_closed_formula_real`, `card_upperTriangularSymplecticRank_closed_formula_rat`,
  `card_upperTriangularSymplecticRank_closed_formula_real`.

## Formalization Notes

None (all Section 4 theorem statements hold unconditionally and are formalized without extra
hypotheses; editorial proof notes are documented in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open PaperLib
open scoped Nat PowerSeries RookMonoid Topology

/-! ### 1. Analytic Taylor series convergence on `{‖z‖ < 1 / 2}` -/

section Analytic

private lemma one_sub_two_mul_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 2) : 1 - 2 * z ≠ 0 := by
  intro h
  have h2 : (2 : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(2 : ℂ) * z‖ = 1 := by rw [h2, norm_one]
  rw [norm_mul, Complex.norm_ofNat] at hn
  linarith

private lemma analyticAt_one_sub_two_mul (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ 1 - 2 * w) z :=
  analyticAt_const.sub (analyticAt_const.mul analyticAt_id)

private lemma analyticAt_inv_one_sub_two {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    AnalyticAt ℂ (fun w : ℂ ↦ (1 - 2 * w)⁻¹) z :=
  (analyticAt_one_sub_two_mul z).inv (one_sub_two_mul_ne_zero hz)

private lemma factorial_mul_coeff_taylorSeries {f : ℂ → ℂ} {a : ℂ}
    (hf : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ f z) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (TauCeti.taylorSeries f a) = iteratedDeriv n f a := by
  induction n generalizing f with
  | zero => simp [TauCeti.coeff_taylorSeries]
  | succ n ih =>
    have hdf : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ (deriv f) z := hf.mono fun _ hz ↦ hz.deriv
    rw [iteratedDeriv_succ', ← ih hdf, ← TauCeti.derivative_taylorSeries_of_eventually hf,
      PowerSeries.coeff_derivative, Nat.factorial_succ]
    push_cast; ring

private lemma taylorSeries_cexp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hid : iteratedDeriv n Complex.exp 0 = 1 := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
  have hcoeff := factorial_mul_coeff_taylorSeries (a := 0)
    (Filter.Eventually.of_forall fun _ ↦ analyticAt_cexp) n
  rw [hid] at hcoeff
  rw [PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  apply mul_left_cancel₀ hfac
  rw [hcoeff, mul_one_div_cancel hfac]

private lemma analyticAt_sub_zero : AnalyticAt ℂ (fun z : ℂ ↦ z - 0) 0 :=
  analyticAt_id.sub analyticAt_const

private lemma taylorSeries_one_sub_two_mul_zero :
    TauCeti.taylorSeries (fun z : ℂ ↦ 1 - 2 * z) 0 =
      1 - PowerSeries.C (2 : ℂ) * PowerSeries.X := by
  have hfn : (fun z : ℂ ↦ 1 - 2 * z) = (fun _ ↦ (1 : ℂ)) - (fun _ ↦ (2 : ℂ)) * (· - 0) := by
    ext z; simp
  rw [hfn, TauCeti.taylorSeries_sub analyticAt_const (analyticAt_const.mul analyticAt_sub_zero),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_const analyticAt_sub_zero,
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const, map_one]

private lemma taylorSeries_inv_one_sub_two_zero :
    TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0 =
      PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ 1).val := by
  have hu : AnalyticAt ℂ (fun z : ℂ ↦ 1 - 2 * z) 0 := analyticAt_one_sub_two_mul 0
  have hmul_inv :
      (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) *
          TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0 = 1 := by
    have h := hu.mul_taylorSeries_inv (by norm_num : (1 - 2 * (0 : ℂ)) ≠ 0)
    rw [taylorSeries_one_sub_two_mul_zero] at h
    exact h
  have hres :
      PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ 1).val *
          (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) = 1 := by
    have hrel : (1 - PowerSeries.X) * (PowerSeries.invOneSubPow ℂ 1).val = 1 := by
      simpa [PowerSeries.invOneSubPow_zero] using
        PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℂ 0 1
    have h := congrArg (PowerSeries.rescale (2 : ℂ)) hrel
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, mul_comm] at h
    exact h
  calc
    TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0
        = 1 * TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0 := (one_mul _).symm
    _ = (PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ 1).val *
            (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X)) *
          TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0 := by rw [hres]
    _ = PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ 1).val *
          ((1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) *
            TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0) := mul_assoc _ _ _
    _ = PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ 1).val := by rw [hmul_inv, mul_one]

private noncomputable def colFun (k : ℕ) (z : ℂ) : ℂ :=
  ((k.factorial : ℂ)⁻¹) * z ^ k * Complex.exp z * ((1 - 2 * z)⁻¹) ^ (k + 1)

private lemma analyticAt_colFun (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    AnalyticAt ℂ (colFun k) z :=
  ((analyticAt_const.mul (analyticAt_id.pow k)).mul analyticAt_cexp).mul
    ((analyticAt_inv_one_sub_two hz).pow (k + 1))

private lemma differentiableOn_colFun (k : ℕ) :
    DifferentiableOn ℂ (colFun k) (Metric.ball 0 (1 / 2)) := fun _ hz ↦
  (analyticAt_colFun k (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

private lemma eventually_analyticAt_colFun (k : ℕ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (colFun k) z :=
  Filter.Eventually.mono
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
    fun _ hz ↦ analyticAt_colFun k (mem_ball_zero_iff.mp hz)

private lemma pow_invOneSubPow_one (S : Type*) [CommRing S] (k : ℕ) :
    (PowerSeries.invOneSubPow S 1).val ^ k = (PowerSeries.invOneSubPow S k).val := by
  induction k with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih => rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

private lemma map_egf_rat_complex (a : ℕ → ℚ) :
    PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.egf a) =
      PowerSeries.egf (fun n ↦ algebraMap ℚ ℂ (a n)) := by
  ext n; simp

private lemma map_colTargetEGF (k : ℕ) :
    PowerSeries.map (algebraMap ℚ ℂ) (colTargetEGF k) =
      PowerSeries.C ((k.factorial : ℂ)⁻¹) * PowerSeries.X ^ k * PowerSeries.exp ℂ *
        PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ (k + 1)).val := by
  rw [colTargetEGF_def, map_mul, map_mul, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
  have hexp : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.exp ℚ) = PowerSeries.exp ℂ := by
    ext n; simp
  have hres :
      PowerSeries.map (algebraMap ℚ ℂ)
          (PowerSeries.rescale (2 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val) =
        PowerSeries.rescale (2 : ℂ) (PowerSeries.invOneSubPow ℂ (k + 1)).val := by
    ext n
    simp [PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have hc : algebraMap ℚ ℂ (1 / (k.factorial : ℚ)) = (k.factorial : ℂ)⁻¹ := by simp
  rw [hexp, hres, hc]

private lemma taylorSeries_colFun_zero (k : ℕ) :
    TauCeti.taylorSeries (colFun k) 0 = PowerSeries.map (algebraMap ℚ ℂ) (colTargetEGF k) := by
  have hfn :
      colFun k =
        (((fun _ ↦ ((k.factorial : ℂ)⁻¹)) * ((fun z : ℂ ↦ z - 0) ^ k)) * Complex.exp) *
          ((fun z : ℂ ↦ (1 - 2 * z)⁻¹) ^ (k + 1)) := by
    ext z; simp [colFun]
  have h01 : AnalyticAt ℂ (fun _ : ℂ ↦ (k.factorial : ℂ)⁻¹) 0 := analyticAt_const
  have h02 : AnalyticAt ℂ (fun z : ℂ ↦ z - 0) 0 := analyticAt_sub_zero
  have h03 : AnalyticAt ℂ (fun z : ℂ ↦ (1 - 2 * z)⁻¹) 0 :=
    analyticAt_inv_one_sub_two (by norm_num)
  rw [hfn, TauCeti.taylorSeries_mul (((h01.mul (h02.pow k)).mul analyticAt_cexp))
      (h03.pow (k + 1)),
    TauCeti.taylorSeries_mul (h01.mul (h02.pow k)) analyticAt_cexp,
    TauCeti.taylorSeries_mul h01 (h02.pow k),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow h02 k, TauCeti.taylorSeries_sub_const,
    taylorSeries_cexp_zero, TauCeti.taylorSeries_pow h03 (k + 1), taylorSeries_inv_one_sub_two_zero,
    ← map_pow, pow_invOneSubPow_one, map_colTargetEGF]

private lemma hasSum_recSCount_complex (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((recSCount n k : ℂ) / (n.factorial : ℂ)) * z ^ n)
      (((k.factorial : ℂ)⁻¹) * z ^ k * Complex.exp z * ((1 - 2 * z)⁻¹) ^ (k + 1)) := by
  have hts := Complex.hasSum_taylorSeries_on_ball (differentiableOn_colFun k)
    (mem_ball_zero_iff.mpr hz)
  refine hts.congr_fun fun n ↦ ?_
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff := factorial_mul_coeff_taylorSeries (eventually_analyticAt_colFun k) n
  rw [taylorSeries_colFun_zero, ← egf_recSCount_eq, map_egf_rat_complex, PowerSeries.coeff_egf]
    at hcoeff
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, map_natCast] at hcoeff
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← hcoeff]
  field_simp

private lemma hasSum_recSCount_real (k : ℕ) {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((recSCount n k : ℝ) / (n.factorial : ℝ)) * t ^ n)
      (t ^ k * Real.exp t / ((k.factorial : ℝ) * (1 - 2 * t) ^ (k + 1))) := by
  have hz : ‖(t : ℂ)‖ < 1 / 2 := by simpa [Complex.norm_real] using ht
  have hc := hasSum_recSCount_complex k hz
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1t : (1 : ℂ) - 2 * t ≠ 0 := one_sub_two_mul_ne_zero hz
  have hsum_eq :
      ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k * Complex.exp t * ((1 - 2 * (t : ℂ))⁻¹) ^ (k + 1)) =
        (((t ^ k * Real.exp t / ((k.factorial : ℝ) * (1 - 2 * t) ^ (k + 1)) : ℝ) : ℂ)) := by
    push_cast [← Complex.ofReal_exp]
    rw [inv_pow]
    field_simp
  rw [hsum_eq] at hc
  refine Complex.hasSum_ofReal.mp (hc.congr_fun fun n ↦ ?_)
  push_cast; rfl

private noncomputable def sFun (z : ℂ) : ℂ :=
  Complex.exp z * Complex.exp (z / (1 - 2 * z)) / (1 - 2 * z)

private lemma analyticAt_sFun {z : ℂ} (hz : ‖z‖ < 1 / 2) : AnalyticAt ℂ sFun z := by
  have hne : 1 - 2 * z ≠ 0 := one_sub_two_mul_ne_zero hz
  exact (analyticAt_cexp.mul
    ((analyticAt_id.div (analyticAt_one_sub_two_mul z) hne).cexp')).div
    (analyticAt_one_sub_two_mul z) hne

private lemma differentiableOn_sFun : DifferentiableOn ℂ sFun (Metric.ball 0 (1 / 2)) :=
  fun _ hz ↦
    (analyticAt_sFun (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

private lemma eventually_analyticAt_sFun : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ sFun z :=
  Filter.Eventually.mono
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
    fun _ hz ↦ analyticAt_sFun (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_sFun {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasDerivAt sFun (4 * (1 - z) ^ 2 / (1 - 2 * z) ^ 2 * sFun z) z := by
  have hne : 1 - 2 * z ≠ 0 := one_sub_two_mul_ne_zero hz
  have hd_lin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - 2 * w) (-2) z := by
    have h := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id' z).const_mul (2 : ℂ))
    exact h.congr_deriv (by ring)
  have hd_div : HasDerivAt (fun w : ℂ ↦ w / (1 - 2 * w))
      ((1 * (1 - 2 * z) - z * (-2)) / (1 - 2 * z) ^ 2) z :=
    (hasDerivAt_id' z).div hd_lin hne
  have hd_num : HasDerivAt (fun w : ℂ ↦ Complex.exp w * Complex.exp (w / (1 - 2 * w)))
      (Complex.exp z * Complex.exp (z / (1 - 2 * z)) +
        Complex.exp z * (Complex.exp (z / (1 - 2 * z)) *
          ((1 * (1 - 2 * z) - z * (-2)) / (1 - 2 * z) ^ 2))) z :=
    (Complex.hasDerivAt_exp z).mul hd_div.cexp
  have hd_all : HasDerivAt sFun
      (((Complex.exp z * Complex.exp (z / (1 - 2 * z)) +
            Complex.exp z * (Complex.exp (z / (1 - 2 * z)) *
              ((1 * (1 - 2 * z) - z * (-2)) / (1 - 2 * z) ^ 2))) *
          (1 - 2 * z) -
        Complex.exp z * Complex.exp (z / (1 - 2 * z)) * (-2)) /
      (1 - 2 * z) ^ 2) z := hd_num.div hd_lin hne
  refine hd_all.congr_deriv ?_
  set u : ℂ := 1 - 2 * z with hu_def
  set E : ℂ := Complex.exp z * Complex.exp (z / u)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hne
  change ((E + Complex.exp z * (Complex.exp (z / u) * ((1 * u - z * (-2)) / u ^ 2))) * u -
      E * (-2)) / u ^ 2 = 4 * (1 - z) ^ 2 / u ^ 2 * (E / u)
  have hexp : Complex.exp z * (Complex.exp (z / u) * ((1 * u - z * (-2)) / u ^ 2)) =
      E * ((1 * u - z * (-2)) / u ^ 2) := by simp [E, mul_assoc]
  rw [hexp]
  have hz_eq : 1 * u - z * (-2) = 1 := by rw [hu_def]; ring
  rw [hz_eq]
  have h1z : 4 * (1 - z) ^ 2 = u ^ 2 + 2 * u + 1 := by rw [hu_def]; ring
  rw [h1z]
  field_simp [hne, hu2]
  ring

private lemma deriv_sFun_eq_on_ball {z : ℂ} (hz : z ∈ Metric.ball 0 (1 / 2)) :
    (1 - 2 * z) ^ 2 * deriv sFun z = 4 * (1 - z) ^ 2 * sFun z := by
  have hz' : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  have hne : 1 - 2 * z ≠ 0 := one_sub_two_mul_ne_zero hz'
  rw [(hasDerivAt_sFun hz').deriv]
  field_simp

private lemma ode_powerSeries_unique {F G : PowerSeries ℂ}
    (hFG0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX F =
      PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * F)
    (hG : (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX G =
      PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * G) :
    F = G := by
  set H : PowerSeries ℂ := F - G
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hFG0, sub_self]
  have hH : (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX H =
      PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * H := by
    have hdiff : (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX F -
        (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX G =
        PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * F -
          PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * G := by rw [hF, hG]
    simpa [H, mul_sub, map_sub] using hdiff
  have hsq1 : (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 =
      1 - PowerSeries.C 4 * PowerSeries.X + PowerSeries.C 4 * PowerSeries.X ^ 2 := by
    rw [map_ofNat PowerSeries.C 2, map_ofNat PowerSeries.C 4]; ring
  have hsq2 : PowerSeries.C (4 : ℂ) * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.C 4 - PowerSeries.C 8 * PowerSeries.X + PowerSeries.C 4 * PowerSeries.X ^ 2 := by
    rw [map_ofNat PowerSeries.C 4, map_ofNat PowerSeries.C 8]; ring
  have hexp :
      (d⁄dX H - PowerSeries.C 4 * (PowerSeries.X * d⁄dX H)) +
          PowerSeries.C 4 * (PowerSeries.X ^ 2 * d⁄dX H) =
        (PowerSeries.C 4 * H - PowerSeries.C 8 * (PowerSeries.X * H)) +
          PowerSeries.C 4 * (PowerSeries.X ^ 2 * H) := by
    rw [hsq1, hsq2] at hH
    simpa only [add_mul, sub_mul, one_mul, mul_assoc] using hH
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n H = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact hH0
      | succ m =>
        have hm := congrArg (PowerSeries.coeff m) hexp
        simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at hm
        cases m with
        | zero =>
          simp only [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul',
            show ¬(2 ≤ 0) by omega, ↓reduceIte, zero_add, Nat.cast_zero, mul_one, mul_zero,
            sub_zero, add_zero, ih 0 (by omega)] at hm
          exact hm
        | succ k =>
          have ih0 : PowerSeries.coeff k H = 0 := ih k (by omega)
          have ih1 : PowerSeries.coeff (k + 1) H = 0 := ih (k + 1) (by omega)
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hm
          cases k with
          | zero =>
            simp only [show ¬(2 ≤ 0 + 1) by omega, ↓reduceIte, PowerSeries.coeff_derivative,
              ih0, ih1, Nat.cast_zero, mul_zero, sub_zero, add_zero] at hm
            exact mul_right_cancel₀ (by norm_num : ((0 : ℂ) + 1 + 1) ≠ 0) (by simpa using hm)
          | succ j =>
            have ihj : PowerSeries.coeff j H = 0 := ih j (by omega)
            have hsub : j + 1 + 1 - 2 = j := by omega
            simp only [show 2 ≤ j + 1 + 1 by omega, ↓reduceIte, hsub,
              PowerSeries.coeff_derivative, ihj, ih0, ih1, mul_zero, sub_zero, add_zero] at hm
            have hne : ((j : ℂ) + 1 + 1 + 1) ≠ 0 := by
              exact_mod_cast (by omega : j + 1 + 1 + 1 ≠ 0)
            exact mul_right_cancel₀ hne (by simpa using hm)
  exact sub_eq_zero.mp (PowerSeries.ext fun n ↦ by rw [hcoeff n, map_zero])

private lemma taylorSeries_sFun_zero :
    TauCeti.taylorSeries sFun 0 =
      PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.egf (fun n ↦ (recSTotal n : ℚ))) := by
  have hcongr :
      (fun z : ℂ ↦ (1 - 2 * z) ^ 2 * deriv sFun z) =ᶠ[𝓝 0]
        fun z : ℂ ↦ 4 * (1 - z) ^ 2 * sFun z :=
    Filter.Eventually.mono
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
      fun _ hz ↦ deriv_sFun_eq_on_ball hz
  have hts_eq := TauCeti.taylorSeries_congr hcongr
  have hts_1sub :
      TauCeti.taylorSeries (fun z : ℂ ↦ 1 - z) 0 = 1 - PowerSeries.X := by
    have hfn : (fun z : ℂ ↦ (1 : ℂ) - z) = (fun _ ↦ (1 : ℂ)) - (· - 0) := by ext z; simp
    rw [hfn, TauCeti.taylorSeries_sub analyticAt_const analyticAt_sub_zero,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const, map_one]
  have ha_deriv : AnalyticAt ℂ (deriv sFun) 0 := (analyticAt_sFun (by norm_num)).deriv
  have ha_1sub : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) 0 := analyticAt_const.sub analyticAt_id
  have ha_1sub2 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - 2 * z) 0 := analyticAt_one_sub_two_mul 0
  have hL :
      TauCeti.taylorSeries (fun z : ℂ ↦ (1 - 2 * z) ^ 2 * deriv sFun z) 0 =
        (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX (TauCeti.taylorSeries sFun 0) := by
    have hfn : (fun z : ℂ ↦ (1 - 2 * z) ^ 2 * deriv sFun z) =
        ((fun z : ℂ ↦ 1 - 2 * z) ^ 2) * deriv sFun := rfl
    rw [hfn, TauCeti.taylorSeries_mul (ha_1sub2.pow 2) ha_deriv,
      TauCeti.taylorSeries_pow ha_1sub2 2, taylorSeries_one_sub_two_mul_zero,
      ← (analyticAt_sFun (by norm_num)).derivative_taylorSeries]
  have hR :
      TauCeti.taylorSeries (fun z : ℂ ↦ 4 * (1 - z) ^ 2 * sFun z) 0 =
        PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * TauCeti.taylorSeries sFun 0 := by
    have hfn : (fun z : ℂ ↦ 4 * (1 - z) ^ 2 * sFun z) =
        ((fun _ ↦ (4 : ℂ)) * ((fun z : ℂ ↦ 1 - z) ^ 2)) * sFun := rfl
    rw [hfn, TauCeti.taylorSeries_mul (analyticAt_const.mul (ha_1sub.pow 2))
        (analyticAt_sFun (by norm_num)),
      TauCeti.taylorSeries_mul analyticAt_const (ha_1sub.pow 2), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow ha_1sub 2, hts_1sub]
  have hode_s :
      (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 * d⁄dX (TauCeti.taylorSeries sFun 0) =
        PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 * TauCeti.taylorSeries sFun 0 := by
    rw [← hL, ← hR, hts_eq]
  have hmap_deriv : ∀ p : PowerSeries ℚ,
      PowerSeries.map (algebraMap ℚ ℂ) (d⁄dX p) = d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) p) := by
    intro p; ext n
    simp [PowerSeries.coeff_derivative]
  have hode_egf :
      (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) ^ 2 *
          d⁄dX (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)))) =
        PowerSeries.C 4 * (1 - PowerSeries.X) ^ 2 *
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.egf (fun n ↦ (recSTotal n : ℚ))) := by
    have hm := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) ode_egf_recSTotal
    simpa [map_mul, map_sub, map_pow, PowerSeries.map_C, PowerSeries.map_X, hmap_deriv] using hm
  have hc0 : PowerSeries.constantCoeff (TauCeti.taylorSeries sFun 0) =
      PowerSeries.constantCoeff
        (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.egf (fun n ↦ (recSTotal n : ℚ)))) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries,
      map_egf_rat_complex, PowerSeries.constantCoeff_egf]
    simp [sFun]
  exact ode_powerSeries_unique hc0 hode_s hode_egf

private lemma hasSum_recSTotal_complex {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((recSTotal n : ℂ) / (n.factorial : ℂ)) * z ^ n)
      (Complex.exp z * Complex.exp (z / (1 - 2 * z)) / (1 - 2 * z)) := by
  have hts := Complex.hasSum_taylorSeries_on_ball differentiableOn_sFun
    (mem_ball_zero_iff.mpr hz)
  refine hts.congr_fun fun n ↦ ?_
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff := factorial_mul_coeff_taylorSeries eventually_analyticAt_sFun n
  rw [taylorSeries_sFun_zero, map_egf_rat_complex, PowerSeries.coeff_egf] at hcoeff
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, map_natCast] at hcoeff
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← hcoeff]
  field_simp

private lemma hasSum_recSTotal_real {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((recSTotal n : ℝ) / (n.factorial : ℝ)) * t ^ n)
      (Real.exp t * Real.exp (t / (1 - 2 * t)) / (1 - 2 * t)) := by
  have hz : ‖(t : ℂ)‖ < 1 / 2 := by simpa [Complex.norm_real] using ht
  have hc := hasSum_recSTotal_complex hz
  have hsum_eq :
      Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) / (1 - 2 * (t : ℂ))) / (1 - 2 * (t : ℂ)) =
        (((Real.exp t * Real.exp (t / (1 - 2 * t)) / (1 - 2 * t) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hsum_eq] at hc
  refine Complex.hasSum_ofReal.mp (hc.congr_fun fun n ↦ ?_)
  push_cast; rfl

end Analytic

/-! ### 2. Combinatorial bridges to Section 4 recursive arrays -/

/-- Exact coincidence `sympRankCount n r = recBCount n r` for all `n, r : ℕ`. -/
theorem sympRankCount_eq_recBCount (n r : ℕ) : sympRankCount n r = recBCount n r :=
  eq_recBCount_of_recurrence' sympRankCount (sympRankCount_zero_right 0)
    (fun _ _ h ↦ sympRankCount_eq_zero_of_lt h)
    (fun _ _ hn hr ↦ mainTheorem_part1 hn hr) n r

/-- Exact coincidence `sympRankCountInt n r = recBCount n r` for all `n, r : ℕ`. -/
theorem sympRankCountInt_natCast_eq_recBCount (n r : ℕ) :
    sympRankCountInt n (r : ℤ) = recBCount n r := by
  rw [sympRankCountInt_natCast, sympRankCount_eq_recBCount]

/-- Integer-indexed column identity `sympRankCountInt n (n - r) = recSCount n r` for all
`n, r : ℕ` (vanishing automatically when `n < r`). -/
theorem sympRankCountInt_sub_eq_recSCount (n r : ℕ) :
    sympRankCountInt n ((n : ℤ) - r) = recSCount n r := by
  rcases le_or_gt r n with hrn | hnr
  · rw [← Int.ofNat_sub hrn, sympRankCountInt_natCast_eq_recBCount,
      recBCount_of_le (Nat.sub_le n r), Nat.sub_sub_self hrn]
  · rw [sympRankCountInt_eq_zero_of_neg_or_lt (Or.inl (by omega)), recSCount_eq_zero_of_lt hnr]

/-- Natural-number column identity `sympRankCount n (n - r) = recSCount n r` for `r ≤ n`. -/
theorem sympRankCount_sub_eq_recSCount {n r : ℕ} (hr : r ≤ n) :
    sympRankCount n (n - r) = recSCount n r := by
  rw [← sympRankCountInt_natCast, Int.ofNat_sub hr, sympRankCountInt_sub_eq_recSCount]

/-- Shifted column identity `sympRankCount (r + k) k = recSCount (r + k) r` for all `r, k : ℕ`. -/
theorem sympRankCount_add_eq_recSCount (r k : ℕ) :
    sympRankCount (r + k) k = recSCount (r + k) r := by
  simpa [Nat.add_sub_cancel_left] using
    sympRankCount_sub_eq_recSCount (Nat.le_add_right r k)

/-- Stratum cardinality `(upperTriangularSymplecticRank n r).card = recBCount n r` for `r ≤ n`. -/
theorem card_upperTriangularSymplecticRank_eq_recBCount {n r : ℕ} (hr : r ≤ n) :
    (upperTriangularSymplecticRank n r).card = recBCount n r := by
  rw [← sympRankCount_of_le hr, sympRankCount_eq_recBCount]

/-- Shifted stratum cardinality `(upperTriangularSymplecticRank n (n - r)).card = recSCount n r`
for `r ≤ n`. -/
theorem card_upperTriangularSymplecticRank_sub_eq_recSCount {n r : ℕ} (hr : r ≤ n) :
    (upperTriangularSymplecticRank n (n - r)).card = recSCount n r := by
  rw [← sympRankCount_of_le (Nat.sub_le n r), sympRankCount_sub_eq_recSCount hr]

/-- Exact coincidence `sympTotalCount n = recBTotal n` for all `n : ℕ`. -/
theorem sympTotalCount_eq_recBTotal (n : ℕ) : sympTotalCount n = recBTotal n := by
  rw [sympTotalCount_eq_one_add_sum, recBTotal_def, recSTotal_def]
  simp_rw [sympRankCount_eq_recBCount]

/-- Exact coincidence `sympTotalCount n - 1 = recSTotal n` for all `n : ℕ`. -/
theorem sympTotalCount_sub_one_eq_recSTotal (n : ℕ) : sympTotalCount n - 1 = recSTotal n := by
  rw [sympTotalCount_eq_recBTotal, recBTotal_def, Nat.add_sub_cancel_left]

/-- Exact coincidence `Fintype.card (upperTriangularSymplecticMonoid n) = recBTotal n` for
`1 ≤ n`. -/
theorem card_upperTriangularSymplecticMonoid_eq_recBTotal {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (upperTriangularSymplecticMonoid n) = recBTotal n := by
  rw [← sympTotalCount_eq_card hn, sympTotalCount_eq_recBTotal]

/-! ### 3. Section 4 main theorems on `\mathbb{B}_n` and `\mathbb{B}_{n,r}` -/

/-- Theorem `\label{generatingBn}` over `ℂ`: for `‖z‖ < 1 / 2`, the exponential generating series
of `b_n` (`sympTotalCount n`) converges to `exp z * (1 + exp (z / (1 - 2z)) / (1 - 2z))`. -/
theorem hasSum_sympTotalCount_complex {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((sympTotalCount n : ℂ) / (n.factorial : ℂ)) * z ^ n)
      (Complex.exp z * (1 + Complex.exp (z / (1 - 2 * z)) / (1 - 2 * z))) := by
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  have hs := hasSum_recSTotal_complex hz
  have hadd := hexp.add hs
  have hrhs :
      Complex.exp z + Complex.exp z * Complex.exp (z / (1 - 2 * z)) / (1 - 2 * z) =
        Complex.exp z * (1 + Complex.exp (z / (1 - 2 * z)) / (1 - 2 * z)) := by ring
  rw [hrhs] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  rw [sympTotalCount_eq_recBTotal, recBTotal_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Theorem `\label{generatingBn}` over `ℝ`: for `|t| < 1 / 2`, the exponential generating series
of `b_n` (`sympTotalCount n`) converges to `exp t * (1 + exp (t / (1 - 2t)) / (1 - 2t))`. -/
theorem hasSum_sympTotalCount_real {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((sympTotalCount n : ℝ) / (n.factorial : ℝ)) * t ^ n)
      (Real.exp t * (1 + Real.exp (t / (1 - 2 * t)) / (1 - 2 * t))) := by
  have hz : ‖(t : ℂ)‖ < 1 / 2 := by simpa [Complex.norm_real] using ht
  have hc := hasSum_sympTotalCount_complex hz
  have hsum_eq :
      Complex.exp (t : ℂ) * (1 + Complex.exp ((t : ℂ) / (1 - 2 * (t : ℂ))) / (1 - 2 * (t : ℂ))) =
        (((Real.exp t * (1 + Real.exp (t / (1 - 2 * t)) / (1 - 2 * t)) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hsum_eq] at hc
  refine Complex.hasSum_ofReal.mp (hc.congr_fun fun n ↦ ?_)
  push_cast; rfl

/-- Claim in `\label{generatingBn}` (`l.1184–1185`): for `|t| < 1 / 2`, the exponential
generating series of `s_n = b_n - 1` converges to `exp t * exp (t / (1 - 2t)) / (1 - 2t)`. -/
theorem hasSum_sympTotalCount_sub_one_real {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (((sympTotalCount n - 1 : ℕ) : ℝ) / (n.factorial : ℝ)) * t ^ n)
      (Real.exp t * Real.exp (t / (1 - 2 * t)) / (1 - 2 * t)) := by
  simpa only [sympTotalCount_sub_one_eq_recSTotal] using hasSum_recSTotal_real ht

/-- Theorem `\label{generatingBn}` stated directly on
`Fintype.card (upperTriangularSymplecticMonoid n)` for `n ≥ 1` with `b_0 = 2`. -/
theorem hasSum_card_upperTriangularSymplecticMonoid_real {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        ((if n = 0 then (2 : ℝ) else (Fintype.card (upperTriangularSymplecticMonoid n) : ℝ)) /
          (n.factorial : ℝ)) * t ^ n)
      (Real.exp t * (1 + Real.exp (t / (1 - 2 * t)) / (1 - 2 * t))) := by
  refine (hasSum_sympTotalCount_real ht).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [sympTotalCount_zero]
  | succ m => simp

/-- Theorem `\label{formula:bn}` over `ℚ` for `sympTotalCount n`. -/
theorem sympTotalCount_closed_formula_rat (n : ℕ) :
    (sympTotalCount n : ℚ) =
      1 + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℚ) * (k.choose l : ℚ) *
          ((2 : ℚ) ^ k * (k.factorial : ℚ) / ((2 : ℚ) ^ l * (l.factorial : ℚ))) := by
  rw [sympTotalCount_eq_recBTotal, recBTotal_closed_formula_rat]

/-- Theorem `\label{formula:bn}` over `ℝ` for `sympTotalCount n`. -/
theorem sympTotalCount_closed_formula_real (n : ℕ) :
    (sympTotalCount n : ℝ) =
      1 + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℝ) * (k.choose l : ℝ) *
          ((2 : ℝ) ^ k * (k.factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ))) := by
  rw [sympTotalCount_eq_recBTotal, recBTotal_closed_formula_real]

/-- Theorem `\label{formula:bn}` over `ℚ` directly for
`Fintype.card (upperTriangularSymplecticMonoid n)` (`1 ≤ n`). -/
theorem card_upperTriangularSymplecticMonoid_closed_formula_rat {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (upperTriangularSymplecticMonoid n) : ℚ) =
      1 + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℚ) * (k.choose l : ℚ) *
          ((2 : ℚ) ^ k * (k.factorial : ℚ) / ((2 : ℚ) ^ l * (l.factorial : ℚ))) := by
  rw [← sympTotalCount_eq_card hn, sympTotalCount_closed_formula_rat]

/-- Theorem `\label{formula:bn}` over `ℝ` directly for
`Fintype.card (upperTriangularSymplecticMonoid n)` (`1 ≤ n`). -/
theorem card_upperTriangularSymplecticMonoid_closed_formula_real {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (upperTriangularSymplecticMonoid n) : ℝ) =
      1 + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℝ) * (k.choose l : ℝ) *
          ((2 : ℝ) ^ k * (k.factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ))) := by
  rw [← sympTotalCount_eq_card hn, sympTotalCount_closed_formula_real]

/-- Corollary `\label{coro:LaguerrePolynomial}` over `ℚ` for `sympTotalCount n`. -/
theorem sympTotalCount_eq_laguerre_rat (n : ℕ) :
    (sympTotalCount n : ℚ) =
      1 + (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℚ) ^ k / ((n - k).factorial : ℚ) * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) := by
  rw [sympTotalCount_eq_recBTotal, recBTotal_eq_laguerre_rat]

/-- Corollary `\label{coro:LaguerrePolynomial}` over `ℝ` for `sympTotalCount n`. -/
theorem sympTotalCount_eq_laguerre_real (n : ℕ) :
    (sympTotalCount n : ℝ) =
      1 + (n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ k / ((n - k).factorial : ℝ) *
            Polynomial.aeval (-1 / 2 : ℝ) (Polynomial.laguerre k) := by
  rw [sympTotalCount_eq_recBTotal, recBTotal_eq_laguerre_real]

/-- Corollary `\label{coro:LaguerrePolynomial}` over `ℚ` directly for
`Fintype.card (upperTriangularSymplecticMonoid n)` (`1 ≤ n`). -/
theorem card_upperTriangularSymplecticMonoid_eq_laguerre_rat {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (upperTriangularSymplecticMonoid n) : ℚ) =
      1 + (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℚ) ^ k / ((n - k).factorial : ℚ) * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) := by
  rw [← sympTotalCount_eq_card hn, sympTotalCount_eq_laguerre_rat]

/-- Corollary `\label{coro:LaguerrePolynomial}` over `ℝ` directly for
`Fintype.card (upperTriangularSymplecticMonoid n)` (`1 ≤ n`). -/
theorem card_upperTriangularSymplecticMonoid_eq_laguerre_real {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (upperTriangularSymplecticMonoid n) : ℝ) =
      1 + (n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ k / ((n - k).factorial : ℝ) *
            Polynomial.aeval (-1 / 2 : ℝ) (Polynomial.laguerre k) := by
  rw [← sympTotalCount_eq_card hn, sympTotalCount_eq_laguerre_real]

/-- Theorem `\label{th:pureRecursion}` over `ℤ`: for `n ≥ 3`,
`b_n = 4n b_{n-1} - 4n(n-1) b_{n-2} + 4(n-1)(n-2) b_{n-3} + 4n - 7`
(with `b_0 = 2`, `b_1 = 5`, `b_2 = 25` via `sympTotalCount_zero`, `sympTotalCount_one_eq`,
`sympTotalCount_two_eq`). -/
theorem sympTotalCount_pure_recursion {n : ℕ} (hn : 3 ≤ n) :
    (sympTotalCount n : ℤ) =
      4 * (n : ℤ) * sympTotalCount (n - 1) - 4 * (n : ℤ) * (n - 1) * sympTotalCount (n - 2) +
        4 * ((n : ℤ) - 1) * (n - 2) * sympTotalCount (n - 3) + 4 * (n : ℤ) - 7 := by
  simp only [sympTotalCount_eq_recBTotal]
  exact recBTotal_pure_recursion hn

/-- Subtraction-free `ℕ` version of Theorem `\label{th:pureRecursion}` for `3 ≤ n`. -/
theorem sympTotalCount_pure_recursion_nat {n : ℕ} (hn : 3 ≤ n) :
    sympTotalCount n + 4 * n * (n - 1) * sympTotalCount (n - 2) + 7 =
      4 * n * sympTotalCount (n - 1) + 4 * (n - 1) * (n - 2) * sympTotalCount (n - 3) + 4 * n := by
  have hz := sympTotalCount_pure_recursion hn
  have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
  have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Int.ofNat_sub (by omega)
  zify
  rw [h1, h2]
  linarith

/-- Theorem `\label{th:pureRecursion}` directly on
`Fintype.card (upperTriangularSymplecticMonoid n)` for `4 ≤ n`. -/
theorem card_upperTriangularSymplecticMonoid_pure_recursion {n : ℕ} (hn : 4 ≤ n) :
    (Fintype.card (upperTriangularSymplecticMonoid n) : ℤ) =
      4 * (n : ℤ) * Fintype.card (upperTriangularSymplecticMonoid (n - 1)) -
        4 * (n : ℤ) * (n - 1) * Fintype.card (upperTriangularSymplecticMonoid (n - 2)) +
        4 * ((n : ℤ) - 1) * (n - 2) * Fintype.card (upperTriangularSymplecticMonoid (n - 3)) +
        4 * (n : ℤ) - 7 := by
  rw [← sympTotalCount_eq_card (by omega : 1 ≤ n),
    ← sympTotalCount_eq_card (by omega : 1 ≤ n - 1),
    ← sympTotalCount_eq_card (by omega : 1 ≤ n - 2),
    ← sympTotalCount_eq_card (by omega : 1 ≤ n - 3)]
  exact sympTotalCount_pure_recursion (by omega)

/-- Theorem `\label{generatingBnr}` over `ℂ` (full integer-indexed sum with `b_{n, n - r} = 0`
when `n < r`). -/
theorem hasSum_sympRankCountInt_complex (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((sympRankCountInt n ((n : ℤ) - r) : ℂ) / (n.factorial : ℂ)) * z ^ n)
      (z ^ r * Complex.exp z / ((r.factorial : ℂ) * (1 - 2 * z) ^ (r + 1))) := by
  have hc := hasSum_recSCount_complex r hz
  have hne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h1z : 1 - 2 * z ≠ 0 := one_sub_two_mul_ne_zero hz
  have hrhs :
      ((r.factorial : ℂ)⁻¹) * z ^ r * Complex.exp z * ((1 - 2 * z)⁻¹) ^ (r + 1) =
        z ^ r * Complex.exp z / ((r.factorial : ℂ) * (1 - 2 * z) ^ (r + 1)) := by
    rw [inv_pow]
    field_simp
  rw [hrhs] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [sympRankCountInt_sub_eq_recSCount]

/-- Theorem `\label{generatingBnr}` over `ℝ` (full integer-indexed sum with `b_{n, n - r} = 0`
when `n < r`). -/
theorem hasSum_sympRankCountInt_real (r : ℕ) {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ ((sympRankCountInt n ((n : ℤ) - r) : ℝ) / (n.factorial : ℝ)) * t ^ n)
      (t ^ r * Real.exp t / ((r.factorial : ℝ) * (1 - 2 * t) ^ (r + 1))) := by
  simpa only [sympRankCountInt_sub_eq_recSCount] using hasSum_recSCount_real r ht

/-- Theorem `\label{generatingBnr}` over `ℝ` in the paper's exact shifted index `n = r + k`
(`∑_{n=r}^∞ (b_{n, n - r} / n!) t^n = t^r e^t / (r! (1 - 2t)^{r+1})`). -/
theorem hasSum_sympRankCount_shift_real (r : ℕ) {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun k : ℕ ↦ ((sympRankCount (r + k) k : ℝ) / ((r + k).factorial : ℝ)) * t ^ (r + k))
      (t ^ r * Real.exp t / ((r.factorial : ℝ) * (1 - 2 * t) ^ (r + 1))) := by
  have hfull := hasSum_sympRankCountInt_real r ht
  have hinj : Function.Injective (fun k : ℕ ↦ r + k) := add_right_injective r
  have hsub :
      HasSum (fun k : ℕ ↦
          ((sympRankCountInt (r + k) (((r + k : ℕ) : ℤ) - r) : ℝ) / ((r + k).factorial : ℝ)) *
            t ^ (r + k))
        (t ^ r * Real.exp t / ((r.factorial : ℝ) * (1 - 2 * t) ^ (r + 1))) := by
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mpr hfull
    have hlt : n < r := by
      by_contra hle
      exact hn ⟨n - r, Nat.add_sub_of_le (not_lt.mp hle)⟩
    rw [sympRankCountInt_eq_zero_of_neg_or_lt (Or.inl (by omega))]
    simp
  refine hsub.congr_fun fun k ↦ ?_
  rw [sympRankCountInt_sub_eq_recSCount, sympRankCount_add_eq_recSCount]

/-- Theorem `\label{generatingBnr}` over `ℝ` summed over `n : Set.Ici r`. -/
theorem hasSum_sympRankCount_Ici_real (r : ℕ) {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum
      (fun n : Set.Ici r ↦ ((sympRankCount n.1 (n.1 - r) : ℝ) / (n.1.factorial : ℝ)) * t ^ n.1)
      (t ^ r * Real.exp t / ((r.factorial : ℝ) * (1 - 2 * t) ^ (r + 1))) := by
  let e : ℕ ≃ Set.Ici r :=
    { toFun := fun k ↦ ⟨r + k, Nat.le_add_right r k⟩
      invFun := fun n ↦ n.1 - r
      left_inv := fun k ↦ Nat.add_sub_cancel_left r k
      right_inv := fun n ↦ Subtype.ext (Nat.add_sub_of_le n.2) }
  rw [← e.hasSum_iff]
  refine (hasSum_sympRankCount_shift_real r ht).congr_fun fun k ↦ ?_
  dsimp [e]
  rw [Nat.add_sub_cancel_left]

/-- Theorem `\label{generatingBnr}` over `ℝ` directly on
`(upperTriangularSymplecticRank (r + k) k).card`. -/
theorem hasSum_card_upperTriangularSymplecticRank_shift_real (r : ℕ) {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum
      (fun k : ℕ ↦
        (((upperTriangularSymplecticRank (r + k) k).card : ℝ) / ((r + k).factorial : ℝ)) *
          t ^ (r + k))
      (t ^ r * Real.exp t / ((r.factorial : ℝ) * (1 - 2 * t) ^ (r + 1))) := by
  refine (hasSum_sympRankCount_shift_real r ht).congr_fun fun k ↦ ?_
  rw [sympRankCount_of_le (Nat.le_add_left k r)]

/-- Theorem `\label{formula:bnr}` over `ℚ` for `sympRankCount n r` (`r ≤ n`). -/
theorem sympRankCount_closed_formula_rat {n r : ℕ} (hr : r ≤ n) :
    (sympRankCount n r : ℚ) =
      ∑ k ∈ Finset.range (r + 1),
        (n.factorial : ℚ) * (2 : ℚ) ^ k / (((n - r).factorial : ℚ) * ((r - k).factorial : ℚ)) *
          ((n - r + k).choose k : ℚ) := by
  rw [sympRankCount_eq_recBCount, recBCount_closed_formula_rat hr]

/-- Theorem `\label{formula:bnr}` over `ℝ` for `sympRankCount n r` (`r ≤ n`). -/
theorem sympRankCount_closed_formula_real {n r : ℕ} (hr : r ≤ n) :
    (sympRankCount n r : ℝ) =
      ∑ k ∈ Finset.range (r + 1),
        (n.factorial : ℝ) * (2 : ℝ) ^ k / (((n - r).factorial : ℝ) * ((r - k).factorial : ℝ)) *
          ((n - r + k).choose k : ℝ) := by
  rw [sympRankCount_eq_recBCount, recBCount_closed_formula_real hr]

/-- Theorem `\label{formula:bnr}` over `ℚ` directly for `(upperTriangularSymplecticRank n r).card`
(`r ≤ n`). -/
theorem card_upperTriangularSymplecticRank_closed_formula_rat {n r : ℕ} (hr : r ≤ n) :
    ((upperTriangularSymplecticRank n r).card : ℚ) =
      ∑ k ∈ Finset.range (r + 1),
        (n.factorial : ℚ) * (2 : ℚ) ^ k / (((n - r).factorial : ℚ) * ((r - k).factorial : ℚ)) *
          ((n - r + k).choose k : ℚ) := by
  rw [← sympRankCount_of_le hr, sympRankCount_closed_formula_rat hr]

/-- Theorem `\label{formula:bnr}` over `ℝ` directly for `(upperTriangularSymplecticRank n r).card`
(`r ≤ n`). -/
theorem card_upperTriangularSymplecticRank_closed_formula_real {n r : ℕ} (hr : r ≤ n) :
    ((upperTriangularSymplecticRank n r).card : ℝ) =
      ∑ k ∈ Finset.range (r + 1),
        (n.factorial : ℝ) * (2 : ℝ) ^ k / (((n - r).factorial : ℝ) * ((r - k).factorial : ℝ)) *
          ((n - r + k).choose k : ℝ) := by
  rw [← sympRankCount_of_le hr, sympRankCount_closed_formula_real hr]

/-! ### 4. Numerical table for `n = 1, …, 7` (Section 3, lines 1145–1161) -/

private lemma sympRankCount_eval {n r v : ℕ} (h : recBCount n r = v) :
    sympRankCount n r = v :=
  (sympRankCount_eq_recBCount n r).trans h

private lemma sympTotalCount_eval {n v : ℕ} (hn : 1 ≤ n) (h : recBTotal n = v) :
    sympTotalCount n = v ∧ Fintype.card (upperTriangularSymplecticMonoid n) = v :=
  ⟨(sympTotalCount_eq_recBTotal n).trans h,
   (card_upperTriangularSymplecticMonoid_eq_recBTotal hn).trans h⟩

/-- Row `n = 1` of the rank count table (`b_{1, 0} = 1`, `b_{1, 1} = 3`,
`|\mathbb{B}_{1,2}| = 1`). -/
theorem sympRankCount_one_row :
    sympRankCount 1 0 = 1 ∧ sympRankCount 1 1 = 3 ∧
      (upperTriangularSymplecticRank 1 2).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, card_upperTriangularSymplecticRank_two_mul 1⟩

/-- Total order `b_1 = 5`. -/
theorem sympTotalCount_one_eq : sympTotalCount 1 = 5 :=
  (sympTotalCount_eq_recBTotal 1).trans rfl

/-- Row `n = 2` of the rank count table (`1, 10, 13`, plus `|\mathbb{B}_{2,4}| = 1`). -/
theorem sympRankCount_two_row :
    sympRankCount 2 0 = 1 ∧ sympRankCount 2 1 = 10 ∧ sympRankCount 2 2 = 13 ∧
      (upperTriangularSymplecticRank 2 4).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   card_upperTriangularSymplecticRank_two_mul 2⟩

/-- Total order `b_2 = 25`. -/
theorem sympTotalCount_two_eq : sympTotalCount 2 = 25 :=
  (sympTotalCount_eq_recBTotal 2).trans rfl

/-- Row `n = 3` of the rank count table (`1, 21, 99, 79`, plus `|\mathbb{B}_{3,6}| = 1`). -/
theorem sympRankCount_three_row :
    sympRankCount 3 0 = 1 ∧ sympRankCount 3 1 = 21 ∧ sympRankCount 3 2 = 99 ∧
      sympRankCount 3 3 = 79 ∧ (upperTriangularSymplecticRank 3 6).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   card_upperTriangularSymplecticRank_two_mul 3⟩

/-- Total order `b_3 = |\mathbb{B}_3| = 201`. -/
theorem sympTotalCount_three_eq :
    sympTotalCount 3 = 201 ∧ Fintype.card (upperTriangularSymplecticMonoid 3) = 201 :=
  sympTotalCount_eval (by decide) rfl

/-- Row `n = 4` of the rank count table (`1, 36, 366, 1108, 633`, plus `|\mathbb{B}_{4,8}| = 1`). -/
theorem sympRankCount_four_row :
    sympRankCount 4 0 = 1 ∧ sympRankCount 4 1 = 36 ∧ sympRankCount 4 2 = 366 ∧
      sympRankCount 4 3 = 1108 ∧ sympRankCount 4 4 = 633 ∧
      (upperTriangularSymplecticRank 4 8).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   sympRankCount_eval rfl, card_upperTriangularSymplecticRank_two_mul 4⟩

/-- Total order `b_4 = |\mathbb{B}_4| = 2145`. -/
theorem sympTotalCount_four_eq :
    sympTotalCount 4 = 2145 ∧ Fintype.card (upperTriangularSymplecticMonoid 4) = 2145 :=
  sympTotalCount_eval (by decide) rfl

/-- Row `n = 5` of the rank count table (`1, 55, 970, 6430, 14245, 6331`, plus
`|\mathbb{B}_{5,10}| = 1`). -/
theorem sympRankCount_five_row :
    sympRankCount 5 0 = 1 ∧ sympRankCount 5 1 = 55 ∧ sympRankCount 5 2 = 970 ∧
      sympRankCount 5 3 = 6430 ∧ sympRankCount 5 4 = 14245 ∧ sympRankCount 5 5 = 6331 ∧
      (upperTriangularSymplecticRank 5 10).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   sympRankCount_eval rfl, sympRankCount_eval rfl, card_upperTriangularSymplecticRank_two_mul 5⟩

/-- Total order `b_5 = |\mathbb{B}_5| = 28033`. -/
theorem sympTotalCount_five_eq :
    sympTotalCount 5 = 28033 ∧ Fintype.card (upperTriangularSymplecticMonoid 5) = 28033 :=
  sympTotalCount_eval (by decide) rfl

/-- Row `n = 6` of the rank count table (`1, 78, 2115, 24500, 119895, 208926, 75973`, plus
`|\mathbb{B}_{6,12}| = 1`). -/
theorem sympRankCount_six_row :
    sympRankCount 6 0 = 1 ∧ sympRankCount 6 1 = 78 ∧ sympRankCount 6 2 = 2115 ∧
      sympRankCount 6 3 = 24500 ∧ sympRankCount 6 4 = 119895 ∧ sympRankCount 6 5 = 208926 ∧
      sympRankCount 6 6 = 75973 ∧ (upperTriangularSymplecticRank 6 12).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   card_upperTriangularSymplecticRank_two_mul 6⟩

/-- Total order `b_6 = |\mathbb{B}_6| = 431489`. -/
theorem sympTotalCount_six_eq :
    sympTotalCount 6 = 431489 ∧ Fintype.card (upperTriangularSymplecticMonoid 6) = 431489 :=
  sympTotalCount_eval (by decide) rfl

/-- Row `n = 7` of the rank count table
(`1, 105, 4053, 72485, 622755, 2409771, 3456775, 1063623`, plus `|\mathbb{B}_{7,14}| = 1`). -/
theorem sympRankCount_seven_row :
    sympRankCount 7 0 = 1 ∧ sympRankCount 7 1 = 105 ∧ sympRankCount 7 2 = 4053 ∧
      sympRankCount 7 3 = 72485 ∧ sympRankCount 7 4 = 622755 ∧ sympRankCount 7 5 = 2409771 ∧
      sympRankCount 7 6 = 3456775 ∧ sympRankCount 7 7 = 1063623 ∧
      (upperTriangularSymplecticRank 7 14).card = 1 :=
  ⟨sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl, sympRankCount_eval rfl,
   card_upperTriangularSymplecticRank_two_mul 7⟩

/-- Total order `b_7 = |\mathbb{B}_7| = 7629569`. -/
theorem sympTotalCount_seven_eq :
    sympTotalCount 7 = 7629569 ∧ Fintype.card (upperTriangularSymplecticMonoid 7) = 7629569 :=
  sympTotalCount_eval (by decide) rfl

end Papers.arxiv_2610_05396
