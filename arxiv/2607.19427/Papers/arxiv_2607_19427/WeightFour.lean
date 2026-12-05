module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2607_19427.Dictionary

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# The Integral Primitive of $C_4$

Formalization of Section 3 of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM
theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), under standard Lean axioms.

## Main declarations
* `xSeriesInt`, `xFun`, `PcalC4SeriesRat`, `uBinom`, `PcalInXSeriesRat`: coordinate `x`, rational
  primitive of `C₄`, binomial sequence `u_m = C(4m, 2m) C(2m, m)`, and `x`-series primitive.
* `derivative_PcalInXSeriesRat`, `hasDerivAt_PcalAnalytic`, `PcalC4SeriesRat_eq_subst`:
  hypergeometric ODE `dP/dx = ₂F₁(1/4, 3/4; 1; 64x)²` (formally and on `‖z‖ < 1/64`).
* `pairwise_uBinom_dvd`, `PcalInXSeriesInt`, `PcalC4SeriesInt`, `DSeries_PcalC4SeriesInt`,
  `dvd_C4SeriesInt_coeff`, `exists_int_c4Coeff_eq_mul`: `r + s + 1 ∣ u_r u_s` and `n ∣ c₄(n)`.

## Source correspondence
* Coordinate `x` & primitive `P` (`\label{eq:x}`): `xSeriesInt`, `xFun`, `qExpansion_xFun_eq_map`,
  `PcalC4SeriesRat`, `DSeries_PcalC4SeriesRat`, `eq_PcalC4SeriesRat_of_DSeries_eq`.
* Proposition 3.1 (`\label{prop:C4primitive}`, `\label{eq:dPdx}`, `\label{eq:um}`,
  `\label{eq:Pexplicit}`): `uBinom`, `uBinom_cast_rat_eq_pochhammer`, `HSeriesRat_eq_pfaff`,
  `derivative_PcalInXSeriesRat`, `hasDerivAt_PcalAnalytic`, `PcalC4SeriesRat_eq_subst`.
* Lemma 3.2 (`\label{lem:pairwise}`, `\label{eq:pairwise}`): `pairwise_uBinom_dvd`.
* Corollary 3.3 (`\label{cor:C4done}`): `PcalInXSeriesInt`, `PcalC4SeriesInt`,
  `DSeries_PcalC4SeriesInt`, `dvd_C4SeriesInt_coeff`, `exists_int_c4Coeff_eq_mul`,
  `existsUnique_int_c4Coeff_eq_mul`.

## Formalization notes
None.
-/
namespace Papers.arxiv_2607_19427
open Complex Filter Finset Function ModularForm Polynomial Topology
open UpperHalfPlane hiding I
open scoped BigOperators Nat Pointwise Real
public section

/-! ### 1. The Coordinate `x = t / (1 + 64 t)` and Formal Primitive of `C₄` -/
/-- Integral formal power series `x(q) = t(q) / (1 + 64 t(q)) ∈ q ℤ⟦q⟧`. -/
noncomputable def xSeriesInt : PowerSeries ℤ :=
  tSeriesInt * ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
theorem xSeriesInt_def : xSeriesInt =
    tSeriesInt * ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by rfl
@[simp] theorem constantCoeff_xSeriesInt : PowerSeries.constantCoeff xSeriesInt = 0 := by
  simp [xSeriesInt]
@[simp] theorem coeff_zero_xSeriesInt : xSeriesInt.coeff 0 = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_xSeriesInt]
theorem hasSubst_xSeriesInt : PowerSeries.HasSubst xSeriesInt :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_xSeriesInt
theorem hasSubst_xSeriesRat : PowerSeries.HasSubst (xSeriesInt.map (Int.castRingHom ℚ)) :=
  .of_constantCoeff_zero' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp)
theorem hasSubst_xSeriesComplex : PowerSeries.HasSubst (xSeriesInt.map (Int.castRingHom ℂ)) :=
  .of_constantCoeff_zero' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp)
/-- Clearing the denominator of `xSeriesInt`: `x (1 + u) = t` in `ℤ⟦q⟧`. -/
theorem xSeriesInt_mul_one_add_uSeriesInt : xSeriesInt * (1 + uSeriesInt) = tSeriesInt := by
  rw [xSeriesInt_def, mul_assoc, isUnit_one_add_uSeriesInt.val_inv_mul, mul_one]
/-- Differential identity `(D x) (1 + u)² = t J` in `ℤ⟦q⟧`. -/
theorem DSeries_xSeriesInt_mul_sq :
    DSeries xSeriesInt * (1 + uSeriesInt) ^ 2 = tSeriesInt * JSeriesInt := by
  have hD := congrArg DSeries xSeriesInt_mul_one_add_uSeriesInt
  have hDu : DSeries uSeriesInt = PowerSeries.C 64 * DSeries tSeriesInt := by
    rw [uSeriesInt_def, show (64 : PowerSeries ℤ) = PowerSeries.C 64 from
      (map_ofNat PowerSeries.C 64).symm, DSeries_mul, DSeries_C, zero_mul, zero_add]
  rw [DSeries_mul, DSeries_add, DSeries_one, zero_add, hDu] at hD
  have hmul := congrArg (· * (1 + uSeriesInt)) hD
  let cDt := PowerSeries.C 64 * DSeries tSeriesInt
  calc DSeries xSeriesInt * (1 + uSeriesInt) ^ 2
      = (DSeries xSeriesInt * (1 + uSeriesInt) + xSeriesInt * cDt) * (1 + uSeriesInt) -
          (xSeriesInt * (1 + uSeriesInt)) * cDt := by ring
    _ = DSeries tSeriesInt * (1 + uSeriesInt) - tSeriesInt * cDt := by
          dsimp [cDt]; rw [hmul, xSeriesInt_mul_one_add_uSeriesInt]
    _ = DSeries tSeriesInt := by dsimp [cDt]; rw [map_ofNat, uSeriesInt_def]; ring
    _ = tSeriesInt * JSeriesInt := DSeries_tSeriesInt
/-- Analytic coordinate `x(τ) = t(τ) / (1 + 64 t(τ))` on the upper half-plane. -/
noncomputable def xFun (τ : ℍ) : ℂ := tFun τ / (1 + 64 * tFun τ)
theorem xFun_def (τ : ℍ) : xFun τ = tFun τ / (1 + 64 * tFun τ) := by rfl
theorem periodic_xFun : Periodic (xFun ∘ ofComplex) 1 := fun z ↦ by
  have ht := periodic_tFun z; simp only [comp_apply, xFun_def] at ht ⊢; rw [ht]
theorem analyticAt_cuspFunction_xFun : AnalyticAt ℂ (cuspFunction 1 xFun) 0 := by
  have ht := analyticAt_cuspFunction_tFun
  have ht0 : cuspFunction 1 tFun 0 = 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff] using qExpansion_tFun_coeff_zero
  have hg : AnalyticAt ℂ (fun q ↦ cuspFunction 1 tFun q / (1 + 64 * cuspFunction 1 tFun q)) 0 :=
    by fun_prop (disch := simp [ht0])
  refine hg.congr (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_
    hg.continuousAt).symm
  exact eventually_nhdsWithin_of_forall fun q hq ↦ by
    simp [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq),
      xFun_def]
/-- The `q`-expansion of `xFun` at `∞` is the image of `xSeriesInt` in `ℂ⟦q⟧`. -/
theorem qExpansion_xFun_eq_map : qExpansion 1 xFun = xSeriesInt.map (Int.castRingHom ℂ) := by
  let ι : ℤ →+* ℂ := Int.castRingHom ℂ; let g : ℍ → ℂ := (1 : ℍ → ℂ) + uFun
  have h1 : AnalyticAt ℂ (cuspFunction 1 (1 : ℍ → ℂ)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_one]; exact analyticAt_const
  have hu : AnalyticAt ℂ (cuspFunction 1 uFun) 0 := by
    rw [show uFun = (64 : ℂ) • tFun from funext fun τ ↦ by simp [uFun_def],
      UpperHalfPlane.cuspFunction_smul analyticAt_cuspFunction_tFun.continuousAt]
    exact analyticAt_const.mul analyticAt_cuspFunction_tFun
  have hg_an : AnalyticAt ℂ (cuspFunction 1 g) 0 := by
    rw [UpperHalfPlane.cuspFunction_add h1.continuousAt hu.continuousAt]; exact h1.add hu
  have hqg : qExpansion 1 g = (1 + uSeriesInt).map ι := by
    rw [qExpansion_add h1 hu, UpperHalfPlane.qExpansion_one, qExpansion_uFun_eq_map, map_add,
      map_one]
  have hg0 : cuspFunction 1 g 0 ≠ 0 := by
    have hc := congrArg (PowerSeries.coeff 0) hqg
    have hZ : (1 + uSeriesInt).coeff 0 = 1 := by simp [-PowerSeries.coeff_zero_eq_constantCoeff]
    rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map, hZ] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero,
      map_one] at hc; exact hc ▸ one_ne_zero
  have hmul : qExpansion 1 xFun * qExpansion 1 g = qExpansion 1 tFun := by
    rw [← qExpansion_mul analyticAt_cuspFunction_xFun hg_an]
    refine TauCeti.UpperHalfPlane.qExpansion_congr ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := {0}ᶜ) (hg_an.continuousAt.eventually_ne hg0)] with q hq hqg'
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0] at hqg'
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, Pi.mul_apply, xFun_def]
    let τq : ℍ := ofComplex (Periodic.invQParam 1 q)
    simpa [τq, g, uFun_def] using
      div_mul_cancel₀ (tFun τq) (by simpa [τq, g, uFun_def] using hqg')
  let v : PowerSeries ℤ := ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hv : (1 + uSeriesInt).map ι * v.map ι = 1 := by
    rw [← map_mul, isUnit_one_add_uSeriesInt.mul_val_inv, map_one]
  exact (by rw [hqg, hv, mul_one] : qExpansion 1 xFun =
    qExpansion 1 xFun * (qExpansion 1 g * v.map ι)).trans
    (by rw [← mul_assoc, hmul, qExpansion_tFun_eq_map, ← map_mul, xSeriesInt_def])
/-- Rational formal primitive `P(q) = ∑_{n ≥ 1} (c₄(n) / n) qⁿ ∈ ℚ⟦q⟧` of `C₄`. -/
noncomputable def PcalC4SeriesRat : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (C4SeriesInt.coeff n : ℚ) / (n : ℚ)
theorem PcalC4SeriesRat_def : PcalC4SeriesRat =
    PowerSeries.mk fun n ↦ if n = 0 then 0 else (C4SeriesInt.coeff n : ℚ) / (n : ℚ) := by rfl
@[simp] theorem coeff_PcalC4SeriesRat (n : ℕ) :
    PcalC4SeriesRat.coeff n = if n = 0 then 0 else (C4SeriesInt.coeff n : ℚ) / (n : ℚ) := by
  rw [PcalC4SeriesRat_def, PowerSeries.coeff_mk]
theorem PcalC4SeriesRat_coeff_zero : PcalC4SeriesRat.coeff 0 = 0 := by
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]
/-- Differential equation `D PcalC4SeriesRat = C₄` in `ℚ⟦q⟧`. -/
theorem DSeries_PcalC4SeriesRat :
    DSeries PcalC4SeriesRat = C4SeriesInt.map (Int.castRingHom ℚ) := by
  ext n; rw [coeff_DSeries, coeff_PcalC4SeriesRat, PowerSeries.coeff_map]
  rcases eq_or_ne n 0 with rfl | hn; · simp [coeff_zero_C4SeriesInt]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, mul_div_cancel₀ _ (by positivity)]; rfl
/-- Uniqueness of the constant-term-zero formal series in `ℚ⟦q⟧` satisfying `D P = C₄`. -/
theorem eq_PcalC4SeriesRat_of_DSeries_eq {P : PowerSeries ℚ} (h0 : P.coeff 0 = 0)
    (hD : DSeries P = C4SeriesInt.map (Int.castRingHom ℚ)) : P = PcalC4SeriesRat := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · rw [h0, PcalC4SeriesRat_coeff_zero]
  · have hcoeff := congrArg (PowerSeries.coeff n) (hD.trans DSeries_PcalC4SeriesRat.symm)
    rw [coeff_DSeries, coeff_DSeries] at hcoeff
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hcoeff

/-! ### 2. Hypergeometric Binomial Sequence `u_m` and Pfaff's Transformation -/

/-- The hypergeometric binomial sequence `u_m = C(4m, 2m) C(2m, m)`. -/
def uBinom (m : ℕ) : ℕ := (4 * m).choose (2 * m) * (2 * m).choose m
theorem uBinom_def (m : ℕ) : uBinom m = (4 * m).choose (2 * m) * (2 * m).choose m := by rfl
@[simp] theorem uBinom_zero : uBinom 0 = 1 := by rfl
/-- Factorial clearing identity `u_m (m!)² (2m)! = (4m)!`. -/
theorem uBinom_mul_factorial (m : ℕ) :
    uBinom m * (m.factorial ^ 2 * (2 * m).factorial) = (4 * m).factorial := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (2 * m) (2 * m)
  have h2 := Nat.add_choose_mul_factorial_mul_factorial m m
  rw [show 2 * m + 2 * m = 4 * m by omega] at h1; rw [show m + m = 2 * m by omega] at h2
  calc uBinom m * (m.factorial ^ 2 * (2 * m).factorial)
      = (4 * m).choose (2 * m) * ((2 * m).choose m * m.factorial * m.factorial) *
          (2 * m).factorial := by rw [uBinom_def]; ring
    _ = (4 * m).factorial := by rw [h2, h1]
theorem uBinom_pos (m : ℕ) : 0 < uBinom m := by
  rw [uBinom_def, show 4 * m = 2 * (2 * m) by omega, ← Nat.centralBinom_eq_two_mul_choose,
    ← Nat.centralBinom_eq_two_mul_choose]
  exact mul_pos (Nat.centralBinom_pos _) (Nat.centralBinom_pos _)
theorem uBinom_le_sixtyFour_pow (m : ℕ) : uBinom m ≤ 64 ^ m := by
  have hpow : 4 ^ (2 * m) * 4 ^ m = 64 ^ m := by
    rw [pow_mul, show 4 ^ 2 = 16 by norm_num, ← mul_pow]; norm_num
  rw [uBinom_def, show 4 * m = 2 * (2 * m) by omega, ← Nat.centralBinom_eq_two_mul_choose,
    ← Nat.centralBinom_eq_two_mul_choose, ← hpow]
  exact Nat.mul_le_mul (Nat.centralBinom_le_four_pow _) (Nat.centralBinom_le_four_pow _)
private lemma uBinom_succ_mul_sq (m : ℕ) :
    uBinom (m + 1) * (m + 1) ^ 2 = 4 * (4 * m + 3) * (4 * m + 1) * uBinom m := by
  let F : ℕ := m.factorial ^ 2 * (2 * (m + 1)).factorial
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < F) ?_
  have hm1 := uBinom_mul_factorial (m + 1); have hm0 := uBinom_mul_factorial m
  have hf2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf4 : (4 * (m + 1)).factorial =
      4 * (4 * m + 3) * (4 * m + 1) * ((2 * m + 2) * (2 * m + 1)) * (4 * m).factorial := by
    rw [show 4 * (m + 1) = (4 * m + 3) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]; ring
  calc uBinom (m + 1) * (m + 1) ^ 2 * F
      = uBinom (m + 1) * ((m + 1).factorial ^ 2 * (2 * (m + 1)).factorial) := by
          dsimp [F]; rw [Nat.factorial_succ]; ring
    _ = 4 * (4 * m + 3) * (4 * m + 1) * uBinom m * F := by
          dsimp [F]; rw [hm1, hf4, hf2, ← hm0]; ring
/-- Rising-factorial formula `u_m = 64^m (1/4)_m (3/4)_m / (m!)²` in `ℚ`. -/
theorem uBinom_cast_rat_eq_pochhammer (m : ℕ) :
    (uBinom m : ℚ) = 64 ^ m * ((ascPochhammer ℚ m).eval (1 / 4) *
      (ascPochhammer ℚ m).eval (3 / 4) / (m.factorial : ℚ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : (uBinom (m + 1) : ℚ) * ((m : ℚ) + 1) ^ 2 =
        4 * (4 * (m : ℚ) + 3) * (4 * (m : ℚ) + 1) * (uBinom m : ℚ) := by
      exact_mod_cast uBinom_succ_mul_sq m
    have hm1 : ((m : ℚ) + 1) ^ 2 ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    calc (uBinom (m + 1) : ℚ)
        = 4 * (4 * (m : ℚ) + 3) * (4 * (m : ℚ) + 1) * (uBinom m : ℚ) / ((m : ℚ) + 1) ^ 2 := by
            rw [← hrec, mul_div_cancel_right₀ _ hm1]
      _ = _ := by rw [ih]; field_simp [hm1, hmf]; ring
/-- Hypergeometric coefficient formula `u_m = 64^m [X^m] ₂F₁(1/4, 3/4; 1; X)` in `ℚ`. -/
theorem uBinom_cast_rat_eq_hypergeometric (m : ℕ) :
    (uBinom m : ℚ) = 64 ^ m * ordinaryHypergeometricCoefficient (1 / 4 : ℚ) (3 / 4) 1 m := by
  rw [uBinom_cast_rat_eq_pochhammer, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
/-- Hypergeometric coefficient formula `u_m = 64^m [X^m] ₂F₁(1/4, 3/4; 1; X)` in `ℂ`. -/
theorem uBinom_cast_complex_eq_hypergeometric (m : ℕ) :
    (uBinom m : ℂ) = 64 ^ m * ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (3 / 4) 1 m := by
  have hcast : ∀ (q : ℚ) (k : ℕ),
      (((ascPochhammer ℚ k).eval q : ℚ) : ℂ) = (ascPochhammer ℂ k).eval (q : ℂ) := fun q k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  simpa [ordinaryHypergeometricCoefficient, hcast] using
    congrArg (algebraMap ℚ ℂ) (uBinom_cast_rat_eq_hypergeometric m)
/-- Formal power series `F14_34(X) = ∑_{m ≥ 0} u_m X^m = ₂F₁(1/4, 3/4; 1; 64 X) ∈ ℚ⟦X⟧`. -/
def F14_34SeriesRat : PowerSeries ℚ := PowerSeries.mk fun m ↦ (uBinom m : ℚ)
theorem F14_34SeriesRat_def : F14_34SeriesRat = PowerSeries.mk fun m ↦ (uBinom m : ℚ) := by rfl
@[simp] theorem coeff_F14_34SeriesRat (m : ℕ) : F14_34SeriesRat.coeff m = (uBinom m : ℚ) := by
  rw [F14_34SeriesRat_def, PowerSeries.coeff_mk]
/-- Generalized binomial series `(1 + X)^(-a) = ∑_{k ≥ 0} (-1)^k ((a)_k / k!) X^k ∈ ℚ⟦X⟧`. -/
noncomputable def binomNegSeries (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval a / (k.factorial : ℚ)
theorem binomNegSeries_def (a : ℚ) : binomNegSeries a =
    PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval a / (k.factorial : ℚ) := by rfl
@[simp] theorem coeff_binomNegSeries (a : ℚ) (k : ℕ) : (binomNegSeries a).coeff k =
    (-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval a / (k.factorial : ℚ) := by
  rw [binomNegSeries_def, PowerSeries.coeff_mk]
private lemma ascPochhammer_eval_mul_shift {R : Type*} [CommSemiring R] (a : R) (m k : ℕ) :
    (ascPochhammer R m).eval a * (ascPochhammer R k).eval (a + (m : R)) =
      (ascPochhammer R (m + k)).eval a := by
  simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast] using congrArg (Polynomial.eval a) (ascPochhammer_mul (S := R) m k)
private lemma binomNegSeries_mul (a b : ℚ) :
    binomNegSeries a * binomNegSeries b = binomNegSeries (a + b) := by
  ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (binomNegSeries a).coeff i * (binomNegSeries b).coeff j), coeff_binomNegSeries,
    ascPochhammer_eval_add_eq_sum, mul_sum, Finset.sum_div]
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hsgn : (-1 : ℚ) ^ n = (-1 : ℚ) ^ k * (-1 : ℚ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [coeff_binomNegSeries, coeff_binomNegSeries, hsgn, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hkf hnkf) hnf, ← hch]; ring
private lemma binomNegSeries_zero : binomNegSeries 0 = 1 := by
  ext (_ | k) <;> simp [PowerSeries.coeff_one, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, -PowerSeries.coeff_zero_eq_constantCoeff]
private lemma one_add_X_mul_binomNegSeries_one : (1 + PowerSeries.X) * binomNegSeries 1 = 1 := by
  ext (_ | m)
  · rw [PowerSeries.coeff_mul]; simp [-PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, coeff_binomNegSeries,
      coeff_binomNegSeries, ascPochhammer_eval_one, ascPochhammer_eval_one, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero), pow_succ]; ring
private lemma binomNegSeries_one_pow (m : ℕ) : binomNegSeries 1 ^ m = binomNegSeries (m : ℚ) := by
  induction m with
  | zero => simp [binomNegSeries_zero]
  | succ m ih => rw [pow_succ, ih, binomNegSeries_mul, Nat.cast_add, Nat.cast_one]

private lemma pfaff_identity_formal_X :
    let G : PowerSeries ℚ := PowerSeries.mk
      (ordinaryHypergeometricCoefficient (1 / 4 : ℚ) (3 / 4) 1)
    binomNegSeries (1 / 4) * G.subst (PowerSeries.X * binomNegSeries 1) =
      hypergeometricQuarterSeries.subst (-PowerSeries.X) := by
  intro G; let Y : PowerSeries ℚ := PowerSeries.X * binomNegSeries 1
  let B := binomNegSeries (1 / 4)
  have hY0 : PowerSeries.constantCoeff Y = 0 := by simp [Y]
  have hsubY : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero' hY0
  have hsubNegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsubst_trunc : ∀ j n : ℕ, j ≤ n → PowerSeries.coeff j (G.subst Y) =
      ∑ m ∈ Finset.range (n + 1), G.coeff m * (Y ^ m).coeff j := fun j n _ ↦ by
    rw [PowerSeries.coeff_subst' hsubY,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) (fun d hd ↦ by
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
        by_contra hdn; apply hd
        have hlt : (j : ℕ∞) < (Y ^ d).order := lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hY0)
        rw [PowerSeries.coeff_of_lt_order j hlt, smul_zero])]; simp [smul_eq_mul]
  ext n
  have hlhs : (B * G.subst Y).coeff n =
      ∑ m ∈ Finset.range (n + 1), G.coeff m * (B * Y ^ m).coeff n := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ B.coeff i * PowerSeries.coeff j (G.subst Y))]
    calc ∑ i ∈ Finset.range (n + 1), B.coeff i * PowerSeries.coeff (n - i) (G.subst Y)
        = ∑ i ∈ Finset.range (n + 1), B.coeff i *
            ∑ m ∈ Finset.range (n + 1), G.coeff m * (Y ^ m).coeff (n - i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hsubst_trunc (n - i) n (Nat.sub_le n i)]
      _ = ∑ m ∈ Finset.range (n + 1), G.coeff m *
            ∑ i ∈ Finset.range (n + 1), B.coeff i * (Y ^ m).coeff (n - i) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun m _ ↦ by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ B.coeff i * (Y ^ m).coeff j)]
  have hnegX_pow : ∀ d : ℕ, (-PowerSeries.X : PowerSeries ℚ) ^ d =
      (-1 : ℚ) ^ d • PowerSeries.X ^ d := fun d ↦ by
    rw [PowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  have hrhs : PowerSeries.coeff n (hypergeometricQuarterSeries.subst (-PowerSeries.X)) =
      (-1 : ℚ) ^ n * hypergeometricQuarterSeries.coeff n := by
    rw [PowerSeries.coeff_subst' hsubNegX, finsum_eq_single _ n (fun d hd ↦ by
      rw [hnegX_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hd.symm, smul_zero, smul_zero]), hnegX_pow]
    simp [PowerSeries.coeff_X_pow, mul_comm]
  change (B * G.subst Y).coeff n = _
  rw [hlhs, hrhs, coeff_hypergeometricQuarterSeries, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one]
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hterm : ∀ m ∈ Finset.range (n + 1), G.coeff m * (B * Y ^ m).coeff n =
      ((-1 : ℚ) ^ n * (ascPochhammer ℚ n).eval (1 / 4) / ((n.factorial : ℚ) ^ 2)) *
        ((n.choose m : ℚ) * (-1 : ℚ) ^ m * (ascPochhammer ℚ m).eval (3 / 4) *
          (ascPochhammer ℚ (n - m)).eval (1 + (m : ℚ))) := by
    intro m hm; have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hYm : B * Y ^ m = PowerSeries.X ^ m * binomNegSeries (1 / 4 + (m : ℚ)) :=
      (by dsimp [B, Y]; ring : B * Y ^ m = PowerSeries.X ^ m * (B * binomNegSeries 1 ^ m)).trans
        (by dsimp [B]; rw [binomNegSeries_one_pow, binomNegSeries_mul])
    rw [hYm, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hmn h,
      coeff_binomNegSeries]
    simp only [G, PowerSeries.coeff_mk, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    have hp14 := ascPochhammer_eval_mul_shift (1 / 4 : ℚ) m (n - m)
    have hp1 := ascPochhammer_eval_mul_shift (1 : ℚ) m (n - m)
    rw [Nat.add_sub_of_le hmn] at hp14 hp1
    rw [ascPochhammer_eval_one, ascPochhammer_eval_one] at hp1
    have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hnmf : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have hsign : (-1 : ℚ) ^ (n - m) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ m := by
      rw [show (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - m) * (-1 : ℚ) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hmn], mul_assoc, ← pow_add,
        show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow, mul_one]
    let P1 := (ascPochhammer ℚ (n - m)).eval (1 + (m : ℚ))
    have hden_eq : ((m.factorial : ℚ) ^ 2 * ((n - m).factorial : ℚ)) * ((n.choose m : ℚ) * P1) =
        (n.factorial : ℚ) ^ 2 := by
      calc ((m.factorial : ℚ) ^ 2 * ((n - m).factorial : ℚ)) * ((n.choose m : ℚ) * P1)
          = ((n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ)) *
              ((m.factorial : ℚ) * P1) := by ring
        _ = (n.factorial : ℚ) ^ 2 := by dsimp [P1]; rw [hch, hp1, sq]
    change _ = _ * (_ * P1)
    generalize (ascPochhammer ℚ (n - m)).eval (1 / 4 + (m : ℚ)) = A, P1 = C at hp14 hden_eq ⊢
    rw [hsign]; field_simp [hnf, hmf, hnmf]; rw [← hp14, ← hden_eq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hkummer := sum_choose_neg_one_pow_ascPochhammer (1 / 4 : ℚ) 1 n
  norm_num at hkummer; rw [hkummer]; field_simp [hnf]
/-- Pfaff's transformation `H(q) = (1 + u(q))^(-1/4) ₂F₁(1/4, 3/4; 1; 64 x(q))` in `ℚ⟦q⟧`. -/
theorem HSeriesRat_eq_pfaff : HSeriesInt.map (Int.castRingHom ℚ) =
    (binomNegSeries (1 / 4)).subst (uSeriesInt.map (Int.castRingHom ℚ)) *
      F14_34SeriesRat.subst (xSeriesInt.map (Int.castRingHom ℚ)) := by
  let ι : ℤ →+* ℚ := Int.castRingHom ℚ
  let tQ := tSeriesInt.map ι; let uQ := uSeriesInt.map ι; let xQ := xSeriesInt.map ι
  have huQ0 : PowerSeries.constantCoeff uQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [uQ, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hsubU : PowerSeries.HasSubst uQ := PowerSeries.HasSubst.of_constantCoeff_zero' huQ0
  let G := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℚ) (3 / 4) 1)
  have hsub64 : PowerSeries.HasSubst (64 * PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hF_eq : F14_34SeriesRat = G.subst (64 * PowerSeries.X : PowerSeries ℚ) := by
    ext m; rw [coeff_F14_34SeriesRat, uBinom_cast_rat_eq_hypergeometric,
      PowerSeries.coeff_subst' hsub64, finsum_eq_single _ m (fun d hd ↦ by
        rw [mul_pow, show (64 : PowerSeries ℚ) ^ d = PowerSeries.C ((64 : ℚ) ^ d) by
          simp [map_ofNat], PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hd.symm, mul_zero, smul_zero]),
      mul_pow, show (64 : PowerSeries ℚ) ^ m = PowerSeries.C ((64 : ℚ) ^ m) by simp [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      mul_one]; simp [G, mul_comm]
  have h64x : (64 * PowerSeries.X : PowerSeries ℚ).subst xQ =
      (PowerSeries.X * binomNegSeries 1).subst uQ := by
    have h1 := congrArg (PowerSeries.substAlgHom hsubU) one_add_X_mul_binomNegSeries_one
    simp only [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.substAlgHom_X] at h1
    let invU := (((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ).map ι)
    have hinv : (1 + uQ) * invU = 1 := by
      simpa only [uQ, invU, map_mul, map_add, map_one] using
        congrArg (PowerSeries.map ι) isUnit_one_add_uSeriesInt.mul_val_inv
    have hB1 : (binomNegSeries 1).subst uQ = invU := by
      linear_combination h1 * invU - (binomNegSeries 1).subst uQ * hinv
    rw [← PowerSeries.coe_substAlgHom hasSubst_xSeriesRat, ← PowerSeries.coe_substAlgHom hsubU]
    simp only [map_mul, map_ofNat, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, hB1]
    dsimp [xQ, uQ, invU, ι]; rw [xSeriesInt_def, map_mul, ← mul_assoc]
    congr 1; simp [uSeriesInt_def, map_mul, map_ofNat]
  have hpf := congrArg (PowerSeries.substAlgHom hsubU) pfaff_identity_formal_X
  simp only [map_mul, PowerSeries.coe_substAlgHom] at hpf
  have hsubY : PowerSeries.HasSubst (PowerSeries.X * binomNegSeries 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsubNegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.subst_comp_subst_apply hsubY hsubU,
    PowerSeries.subst_comp_subst_apply hsubNegX hsubU] at hpf
  have hneg : (-PowerSeries.X : PowerSeries ℚ).subst uQ = -64 * tQ := by
    rw [← PowerSeries.coe_substAlgHom hsubU, map_neg, PowerSeries.substAlgHom_X]
    simp [uQ, tQ, uSeriesInt_def, map_mul, map_ofNat]
  rw [← h64x, ← PowerSeries.subst_comp_subst_apply hsub64 hasSubst_xSeriesRat, ← hF_eq, hneg,
    ← HSeriesRat_eq_hypergeometric] at hpf; exact hpf.symm
/-- Square identity `₂F₁(1/4, 3/4; 1; 64 x(q))² = J(q)` in `ℚ⟦q⟧`. -/
theorem F14_34SeriesRat_subst_sq_eq_JSeriesRat :
    (F14_34SeriesRat.subst (xSeriesInt.map (Int.castRingHom ℚ))) ^ 2 =
      JSeriesInt.map (Int.castRingHom ℚ) := by
  let ι : ℤ →+* ℚ := Int.castRingHom ℚ
  let uQ := uSeriesInt.map ι; let HQ := HSeriesInt.map ι; let JQ := JSeriesInt.map ι
  let FQ := F14_34SeriesRat.subst (xSeriesInt.map ι)
  have huQ0 : PowerSeries.constantCoeff uQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [uQ, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hsubU : PowerSeries.HasSubst uQ := PowerSeries.HasSubst.of_constantCoeff_zero' huQ0
  let B14 : PowerSeries ℚ := (binomNegSeries (1 / 4)).subst uQ; let B2 : PowerSeries ℚ := B14 ^ 2
  have hB4 : B2 ^ 2 * (1 + uQ) = 1 := by
    have h4 : binomNegSeries (1 / 4) ^ 4 * (1 + PowerSeries.X) = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, binomNegSeries_mul, binomNegSeries_mul,
        show (1 / 4 : ℚ) + 1 / 4 + (1 / 4 + 1 / 4) = 1 by norm_num, mul_comm,
        one_add_X_mul_binomNegSeries_one]
    have hs := congrArg (PowerSeries.substAlgHom hsubU) h4
    simp only [map_mul, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.substAlgHom_X] at hs
    exact (by dsimp [B2]; ring : B2 ^ 2 * (1 + uQ) = B14 ^ 4 * (1 + uQ)).trans hs
  have hJQ2 : JQ ^ 2 = HQ ^ 4 * (1 + uQ) := by
    simpa [HQ, JQ, uQ, uSeriesInt_def, map_pow, map_mul, map_add, map_one, map_ofNat] using
      congrArg (PowerSeries.map ι) JSeriesInt_sq
  have hdiff : (B2 * JQ - HQ ^ 2) * (B2 * JQ + HQ ^ 2) = 0 :=
    (by linear_combination B2 ^ 2 * hJQ2 :
      (B2 * JQ - HQ ^ 2) * (B2 * JQ + HQ ^ 2) = (B2 ^ 2 * (1 + uQ)) * HQ ^ 4 - HQ ^ 4).trans
      (by rw [hB4, one_mul, sub_self])
  have hB14_0 : PowerSeries.constantCoeff B14 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsubU,
      finsum_eq_single _ 0 (fun d hd ↦ by
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, huQ0, hd])]; simp
  have hHQ0 : PowerSeries.constantCoeff HQ = 1 := by
    have hc := qExpansion_HFun_coeff_zero
    rw [qExpansion_HFun_eq_map, PowerSeries.coeff_map] at hc
    have hZ : HSeriesInt.coeff 0 = 1 := by
      simpa [-PowerSeries.coeff_zero_eq_constantCoeff] using hc
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [HQ, hZ, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hJQ0 : PowerSeries.constantCoeff JQ = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [JQ, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hsum_unit : IsUnit (B2 * JQ + HQ ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, map_pow, map_pow, hB14_0, hJQ0,
      hHQ0]; norm_num
  have hB2_unit : IsUnit B2 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, hB14_0]; norm_num
  let vB2 : PowerSeries ℚ := ((hB2_unit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
  have hBJ : B2 * JQ = HQ ^ 2 := sub_eq_zero.mp <| by
    let vSum : PowerSeries ℚ := ((hsum_unit.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
    exact (by dsimp [vSum]; rw [hsum_unit.mul_val_inv, mul_one] :
      B2 * JQ - HQ ^ 2 = (B2 * JQ - HQ ^ 2) * ((B2 * JQ + HQ ^ 2) * vSum)).trans
      (by rw [← mul_assoc, hdiff, zero_mul])
  have hBF : B2 * FQ ^ 2 = HQ ^ 2 := by
    have hsq := congrArg (· ^ 2) HSeriesRat_eq_pfaff; dsimp [HQ, B2, B14, FQ, uQ]; rw [hsq]; ring
  have heq : B2 * FQ ^ 2 = B2 * JQ := hBF.trans hBJ.symm
  calc FQ ^ 2 = (vB2 * B2) * FQ ^ 2 := by dsimp [vB2]; rw [hB2_unit.val_inv_mul, one_mul]
    _ = (vB2 * B2) * JQ := by rw [mul_assoc, heq, mul_assoc]
    _ = JQ := by dsimp [vB2]; rw [hB2_unit.val_inv_mul, one_mul]

/-! ### 3. Explicit Hypergeometric Primitive in `x` -/

/-- Rational `x`-series primitive of `₂F₁(1/4, 3/4; 1; 64 X)²` in `ℚ⟦X⟧`. -/
noncomputable def PcalInXSeriesRat : PowerSeries ℚ := PowerSeries.mk fun N ↦
  if N = 0 then 0 else (1 / (N : ℚ)) * ∑ r ∈ Finset.range N, (uBinom r * uBinom (N - 1 - r) : ℚ)
theorem PcalInXSeriesRat_def : PcalInXSeriesRat = PowerSeries.mk fun N ↦ if N = 0 then 0
    else (1 / (N : ℚ)) * ∑ r ∈ Finset.range N, (uBinom r * uBinom (N - 1 - r) : ℚ) := by rfl
@[simp] theorem coeff_PcalInXSeriesRat (N : ℕ) : PcalInXSeriesRat.coeff N = if N = 0 then 0
    else (1 / (N : ℚ)) * ∑ r ∈ Finset.range N, (uBinom r * uBinom (N - 1 - r) : ℚ) := by
  rw [PcalInXSeriesRat_def, PowerSeries.coeff_mk]
theorem coeff_zero_PcalInXSeriesRat : PcalInXSeriesRat.coeff 0 = 0 := by
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]
/-- Formal `X`-derivative identity `d/dX PcalInXSeriesRat = ₂F₁(1/4, 3/4; 1; 64 X)²` in `ℚ⟦X⟧`. -/
theorem derivative_PcalInXSeriesRat :
    PowerSeries.derivative PcalInXSeriesRat = F14_34SeriesRat ^ 2 := by
  ext m; have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [PowerSeries.coeff_derivative, coeff_PcalInXSeriesRat,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ F14_34SeriesRat.coeff i * F14_34SeriesRat.coeff j)]
  simp only [coeff_F14_34SeriesRat, Nat.add_sub_cancel]; push_cast; field_simp [h1]
/-- Analytic primitive `PcalAnalytic(z) = ∑_{N ≥ 1} (PcalInXSeriesRat.coeff N) z^N` on `ℂ`. -/
noncomputable def PcalAnalytic (z : ℂ) : ℂ :=
  ∑' N : ℕ, ((PcalInXSeriesRat.coeff (N + 1) : ℚ) : ℂ) * z ^ (N + 1)
theorem PcalAnalytic_def (z : ℂ) :
    PcalAnalytic z = ∑' N : ℕ, ((PcalInXSeriesRat.coeff (N + 1) : ℚ) : ℂ) * z ^ (N + 1) := by rfl
/-- Analytic ODE `PcalAnalytic'(z) = ₂F₁(1/4, 3/4; 1; 64 z)²` on `‖z‖ < 1 / 64`. -/
theorem hasDerivAt_PcalAnalytic {z : ℂ} (hz : ‖z‖ < 1 / 64) :
    HasDerivAt PcalAnalytic (ordinaryHypergeometric (1 / 4 : ℂ) (3 / 4) 1 (64 * z) ^ 2) z := by
  let R : ℝ := (‖z‖ + 1 / 64) / 2
  have hzR : ‖z‖ < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  have h64R_lt : 64 * R < 1 := by dsimp [R]; linarith
  have h64z_lt : 64 * ‖z‖ < 1 := by linarith
  let a : ℕ → ℂ := fun N ↦ ((PcalInXSeriesRat.coeff (N + 1) : ℚ) : ℂ)
  let c : ℕ → ℂ := fun N ↦ ∑ r ∈ Finset.range (N + 1), (uBinom r * uBinom (N - r) : ℂ)
  have hc_coeff : ∀ N : ℕ, ((N + 1 : ℕ) : ℂ) * a N = c N := fun N ↦ by
    have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    dsimp [a]; rw [coeff_PcalInXSeriesRat,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero N), Nat.add_sub_cancel]
    push_cast; field_simp [hN1]; rfl
  have hc_bound : ∀ N : ℕ, ‖c N‖ ≤ ((N + 1 : ℕ) : ℝ) * 64 ^ N := fun N ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (64 : ℝ) ^ N) fun r hr ↦
      ?_).trans (by simp))
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hub : uBinom r * uBinom (N - r) ≤ 64 ^ N :=
      (Nat.mul_le_mul (uBinom_le_sixtyFour_pow r) (uBinom_le_sixtyFour_pow (N - r))).trans_eq
        (by rw [← pow_add, Nat.add_sub_of_le hrN])
    rw [← Nat.cast_mul, Complex.norm_natCast]; exact_mod_cast hub
  have hu_sum : Summable (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * (64 * R) ^ N) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := 64 * R)
      (by rw [Real.norm_of_nonneg (by positivity)]; exact h64R_lt)
    exact (h1.add (summable_geometric_of_lt_one (by positivity) h64R_lt)).congr fun N ↦ by
      push_cast; ring
  have hderiv_sum : HasDerivAt PcalAnalytic (∑' N : ℕ, c N * z ^ N) z := by
    rw [show PcalAnalytic = fun w ↦ ∑' N : ℕ, a N * w ^ (N + 1) from funext PcalAnalytic_def]
    refine hasDerivAt_tsum_of_isPreconnected (F := ℂ) (g := fun N w ↦ a N * w ^ (N + 1))
      (g' := fun N w ↦ c N * w ^ N) (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hu_sum
      Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (fun N w _ ↦ ?_) (fun N w hw ↦ ?_)
      (Metric.mem_ball_self hR_pos) ?_ (mem_ball_zero_iff.mpr hzR)
    · refine ((hasDerivAt_pow (N + 1) w).const_mul (a N)).congr_deriv ?_
      rw [← mul_assoc, mul_comm (a N), hc_coeff N, Nat.add_sub_cancel]
    · have hwR : ‖w‖ ≤ R := le_of_lt (mem_ball_zero_iff.mp hw)
      calc ‖c N * w ^ N‖ = ‖c N‖ * ‖w‖ ^ N := by rw [norm_mul, norm_pow]
        _ ≤ (((N + 1 : ℕ) : ℝ) * 64 ^ N) * R ^ N := mul_le_mul (hc_bound N)
            (pow_le_pow_left₀ (norm_nonneg w) hwR N) (pow_nonneg (norm_nonneg w) N)
            (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) * (64 * R) ^ N := by rw [mul_pow]; ring
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
  have hf_eq : ordinaryHypergeometric (1 / 4 : ℂ) (3 / 4) 1 (64 * z) =
      ∑' m : ℕ, (uBinom m : ℂ) * z ^ m := by
    rw [ordinaryHypergeometric_eq_tsum]; refine tsum_congr fun m ↦ ?_
    rw [smul_eq_mul, mul_pow, uBinom_cast_complex_eq_hypergeometric,
      ordinaryHypergeometricCoefficient]; ring
  have hf_norm : Summable (fun m : ℕ ↦ ‖(uBinom m : ℂ) * z ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) h64z_lt)
    rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast uBinom_le_sixtyFour_pow m)
      (pow_nonneg (norm_nonneg z) m)
  have hsq : ordinaryHypergeometric (1 / 4 : ℂ) (3 / 4) 1 (64 * z) ^ 2 =
      ∑' N : ℕ, c N * z ^ N := by
    rw [sq, hf_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hf_norm]
    refine tsum_congr fun N ↦ ?_; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    calc (uBinom r : ℂ) * z ^ r * ((uBinom (N - r) : ℂ) * z ^ (N - r))
        = ((uBinom r * uBinom (N - r) : ℕ) : ℂ) * (z ^ r * z ^ (N - r)) := by push_cast; ring
      _ = (uBinom r * uBinom (N - r) : ℂ) * z ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hrN, Nat.cast_mul]
  exact hsq ▸ hderiv_sum
private lemma DSeries_subst_rat {f g : PowerSeries ℚ} (hg : PowerSeries.HasSubst g) :
    DSeries (f.subst g) = (PowerSeries.derivative f).subst g * DSeries g := by
  have hDX : ∀ h : PowerSeries ℚ, DSeries h = PowerSeries.X * PowerSeries.derivative h :=
    fun h ↦ by
      ext (_ | m); · simp
      · rw [coeff_DSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast; ring
  rw [hDX, PowerSeries.derivative_subst hg, hDX]; ring
/-- Differential equation `D (PcalInXSeriesRat(x(q))) = C₄(q)` in `ℚ⟦q⟧`. -/
theorem DSeries_PcalInXSeriesRat_subst :
    DSeries (PcalInXSeriesRat.subst (xSeriesInt.map (Int.castRingHom ℚ))) =
      C4SeriesInt.map (Int.castRingHom ℚ) := by
  let ι : ℤ →+* ℚ := Int.castRingHom ℚ
  let tQ := tSeriesInt.map ι; let uQ := uSeriesInt.map ι; let xQ := xSeriesInt.map ι
  let HQ := HSeriesInt.map ι; let JQ := JSeriesInt.map ι
  let invU := (((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ).map ι)
  have hinvU : (1 + uQ) * invU = 1 := by
    simpa only [uQ, invU, map_mul, map_add, map_one] using
      congrArg (PowerSeries.map ι) isUnit_one_add_uSeriesInt.mul_val_inv
  have hDx : DSeries xQ * (1 + uQ) ^ 2 = tQ * JQ := by
    simpa [xQ, uQ, tQ, JQ, DSeries_map, map_mul, map_pow, map_add, map_one] using
      congrArg (PowerSeries.map ι) DSeries_xSeriesInt_mul_sq
  have hJ2 : JQ ^ 2 = HQ ^ 4 * (1 + uQ) := by
    simpa [HQ, JQ, uQ, uSeriesInt_def, map_pow, map_mul, map_add, map_one, map_ofNat] using
      congrArg (PowerSeries.map ι) JSeriesInt_sq
  have hsub_pow : (F14_34SeriesRat ^ 2).subst xQ = (F14_34SeriesRat.subst xQ) ^ 2 := by
    simpa only [PowerSeries.coe_substAlgHom] using
      map_pow (PowerSeries.substAlgHom hasSubst_xSeriesRat) F14_34SeriesRat 2
  rw [DSeries_subst_rat hasSubst_xSeriesRat, derivative_PcalInXSeriesRat, hsub_pow,
    F14_34SeriesRat_subst_sq_eq_JSeriesRat]
  have hmul : (JQ * DSeries xQ) * (1 + uQ) ^ 2 = (tQ * HQ ^ 4) * (1 + uQ) :=
    (by ring : (JQ * DSeries xQ) * (1 + uQ) ^ 2 = JQ * (DSeries xQ * (1 + uQ) ^ 2)).trans
      ((by rw [hDx]; ring : JQ * (DSeries xQ * (1 + uQ) ^ 2) = tQ * JQ ^ 2).trans
        (by rw [hJ2]; ring))
  calc JQ * DSeries xQ
      = JQ * DSeries xQ * ((1 + uQ) * invU) ^ 2 := by rw [hinvU, one_pow, mul_one]
    _ = ((JQ * DSeries xQ) * (1 + uQ) ^ 2) * invU ^ 2 := by ring
    _ = (tQ * HQ ^ 4) * ((1 + uQ) * invU) * invU := by rw [hmul]; ring
    _ = C4SeriesInt.map ι := by rw [hinvU, mul_one, C4SeriesInt_def, map_mul, map_mul, map_pow]
/-- Explicit expansion `PcalC4SeriesRat = PcalInXSeriesRat(x(q))` in `ℚ⟦q⟧`. -/
theorem PcalC4SeriesRat_eq_subst :
    PcalC4SeriesRat = PcalInXSeriesRat.subst (xSeriesInt.map (Int.castRingHom ℚ)) := by
  refine (eq_PcalC4SeriesRat_of_DSeries_eq ?_ DSeries_PcalInXSeriesRat_subst).symm
  rw [PowerSeries.coeff_subst' hasSubst_xSeriesRat, finsum_eq_single _ 0 (fun d hd ↦ by
    have hx0 : PowerSeries.constantCoeff (xSeriesInt.map (Int.castRingHom ℚ)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [-PowerSeries.coeff_zero_eq_constantCoeff]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hx0, hd])]
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]

/-! ### 4. Pairwise Binomial Divisibility -/

private def legendreDelta (q n : ℕ) : ℕ := (4 * n) / q - (2 * n) / q - 2 * (n / q)
private lemma legendreDelta_mod {q : ℕ} (hq : 0 < q) (n : ℕ) :
    legendreDelta q n = (4 * (n % q)) / q - (2 * (n % q)) / q ∧
      legendreDelta q n + (2 * (n / q) + (2 * n) / q) = (4 * n) / q := by
  have hn : n % q + q * (n / q) = n := Nat.mod_add_div n q
  have h2n : (2 * n) / q = (2 * (n % q)) / q + 2 * (n / q) := by
    rw [show 2 * n = 2 * (n % q) + q * (2 * (n / q)) by linear_combination 2 * hn.symm,
      Nat.add_mul_div_left _ _ hq]
  have h4n : (4 * n) / q = (4 * (n % q)) / q + 4 * (n / q) := by
    rw [show 4 * n = 4 * (n % q) + q * (4 * (n / q)) by linear_combination 4 * hn.symm,
      Nat.add_mul_div_left _ _ hq]
  have hle : (2 * (n % q)) / q ≤ (4 * (n % q)) / q := Nat.div_le_div_right (by omega)
  dsimp [legendreDelta]; rw [h4n, h2n]; omega
private lemma one_le_legendreDelta_of_le {q n : ℕ} (hq : 0 < q) (h4 : q ≤ 4 * (n % q)) :
    1 ≤ legendreDelta q n := by
  rw [(legendreDelta_mod hq n).1]; have hmod : n % q < q := Nat.mod_lt n hq
  by_cases h2 : 2 * (n % q) < q
  · have hdiv2 := Nat.div_eq_of_lt h2
    have hdiv4 : 1 ≤ (4 * (n % q)) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega); omega
  · have hdiv2_lt : (2 * (n % q)) / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have hdiv4 : 2 ≤ (4 * (n % q)) / q := (Nat.le_div_iff_mul_le hq).mpr (by omega); omega
private lemma multiplicity_uBinom_eq_sum {p : ℕ} (hp : p.Prime) {n b : ℕ} (hb0 : 0 < b)
    (hb : 4 * n < p ^ b) :
    multiplicity p (uBinom n) = ∑ i ∈ Finset.Ico 1 b, legendreDelta (p ^ i) n := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac := congrArg (multiplicity p) (uBinom_mul_factorial n)
  rw [Nat.multiplicity_mul (uBinom_pos n).ne' (by positivity),
    Nat.multiplicity_mul (by positivity) (Nat.factorial_ne_zero _),
    Nat.multiplicity_pow n.factorial 2] at hfac
  have hleg : ∀ m : ℕ, m ≤ 4 * n → multiplicity p m.factorial = ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
    fun m hm ↦ multiplicity_factorial (by
      rcases eq_or_ne m 0 with rfl | hm0 <;> [simpa using hb0;
        exact Nat.log_lt_of_lt_pow hm0 (lt_of_le_of_lt hm hb)])
  rw [hleg (4 * n) le_rfl, hleg (2 * n) (by omega), hleg n (by omega)] at hfac
  have hsum : (∑ i ∈ Finset.Ico 1 b, legendreDelta (p ^ i) n) +
      (2 * ∑ i ∈ Finset.Ico 1 b, n / p ^ i + ∑ i ∈ Finset.Ico 1 b, (2 * n) / p ^ i) =
      ∑ i ∈ Finset.Ico 1 b, (4 * n) / p ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (legendreDelta_mod (pow_pos hp.pos i) n).2
  omega

/-- **Pairwise binomial divisibility**: for all `r, s ≥ 0`, `r + s + 1 ∣ u_r u_s`. -/
theorem pairwise_uBinom_dvd (r s : ℕ) : r + s + 1 ∣ uBinom r * uBinom s := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (mul_pos (uBinom_pos r) (uBinom_pos s)).ne']
  intro p; by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      Nat.multiplicity_mul (uBinom_pos r).ne' (uBinom_pos s).ne']
    let α : ℕ := multiplicity p (r + s + 1); let b : ℕ := α + 4 * (r + s) + 1
    have hb0 : 0 < b := by dsimp [b]; omega
    have hpb : ∀ m : ℕ, m ≤ 4 * (r + s) → m < p ^ b := fun m hm ↦
      lt_of_le_of_lt hm (lt_of_lt_of_le (by dsimp [b]; omega : 4 * (r + s) < b)
        (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)))
    rw [multiplicity_uBinom_eq_sum hp hb0 (hpb (4 * r) (by omega)),
      multiplicity_uBinom_eq_sum hp hb0 (hpb (4 * s) (by omega)), ← Finset.sum_add_distrib]
    have hstep : ∀ i ∈ Finset.Ico 1 (α + 1),
        1 ≤ legendreDelta (p ^ i) r + legendreDelta (p ^ i) s := by
      intro i hi; obtain ⟨hi1, hiα⟩ := Finset.mem_Ico.mp hi; let q : ℕ := p ^ i
      have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hq_pos : 0 < q := by omega
      have hq_dvd : q ∣ r + s + 1 :=
        dvd_trans (pow_dvd_pow p (by omega : i ≤ α)) (pow_multiplicity_dvd p (r + s + 1))
      have hmod_r : r % q < q := Nat.mod_lt r hq_pos
      have hmod_s : s % q < q := Nat.mod_lt s hq_pos
      obtain ⟨c, hc⟩ : q ∣ r % q + s % q + 1 := by
        obtain ⟨m, hm⟩ := hq_dvd; refine ⟨m - (r / q + s / q), ?_⟩
        have hr := Nat.mod_add_div r q; have hs := Nat.mod_add_div s q
        have hle_m : r / q + s / q ≤ m := by
          by_contra hgt
          have hlt := Nat.mul_lt_mul_of_pos_left (by omega : m < r / q + s / q) hq_pos
          rw [Nat.mul_add] at hlt; omega
        rw [Nat.mul_sub_left_distrib, Nat.mul_add]; omega
      have hc1 : c = 1 := by
        have hc_pos : 0 < c := by rcases eq_or_ne c 0 with rfl | hc0 <;> [simp at hc; omega]
        have hlt_c : c < 2 := (Nat.mul_lt_mul_left hq_pos).mp (by omega : q * c < q * 2); omega
      rw [hc1, mul_one] at hc
      by_cases h4r : q ≤ 4 * (r % q)
      · exact le_trans (one_le_legendreDelta_of_le hq_pos h4r) (Nat.le_add_right _ _)
      · exact le_trans (one_le_legendreDelta_of_le hq_pos (by omega)) (Nat.le_add_left _ _)
    exact (by simp [α] : α = ∑ _i ∈ Finset.Ico 1 (α + 1), 1).trans_le
      ((Finset.sum_le_sum hstep).trans
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by dsimp [b]; omega))))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### 5. Integral Primitive of `C₄` and Coefficient Divisibility -/

private lemma dvd_sum_uBinom_conv (N : ℕ) :
    N ∣ ∑ r ∈ Finset.range N, uBinom r * uBinom (N - 1 - r) :=
  Finset.dvd_sum fun r hr ↦ by
    have hrN : r < N := Finset.mem_range.mp hr
    simpa [show r + (N - 1 - r) + 1 = N by omega] using pairwise_uBinom_dvd r (N - 1 - r)
/-- Integral `x`-series primitive of `₂F₁(1/4, 3/4; 1; 64 X)²` in `X ℤ⟦X⟧`. -/
def PcalInXSeriesInt : PowerSeries ℤ := PowerSeries.mk fun N ↦
  if N = 0 then 0 else (((∑ r ∈ Finset.range N, uBinom r * uBinom (N - 1 - r)) / N : ℕ) : ℤ)
theorem PcalInXSeriesInt_def : PcalInXSeriesInt = PowerSeries.mk fun N ↦ if N = 0 then 0
    else (((∑ r ∈ Finset.range N, uBinom r * uBinom (N - 1 - r)) / N : ℕ) : ℤ) := by rfl
@[simp] theorem coeff_PcalInXSeriesInt (N : ℕ) : PcalInXSeriesInt.coeff N = if N = 0 then 0
    else (((∑ r ∈ Finset.range N, uBinom r * uBinom (N - 1 - r)) / N : ℕ) : ℤ) := by
  rw [PcalInXSeriesInt_def, PowerSeries.coeff_mk]
theorem coeff_zero_PcalInXSeriesInt : PcalInXSeriesInt.coeff 0 = 0 := by
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]
/-- Image of `PcalInXSeriesInt` in `ℚ⟦X⟧` equals `PcalInXSeriesRat`. -/
theorem PcalInXSeriesInt_map_rat :
    PcalInXSeriesInt.map (Int.castRingHom ℚ) = PcalInXSeriesRat := by
  ext N; rw [PowerSeries.coeff_map, coeff_PcalInXSeriesInt, coeff_PcalInXSeriesRat]
  rcases eq_or_ne N 0 with rfl | hN; · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN, ite_eq_right_iff.mpr fun h ↦ absurd h hN]
    let S : ℕ := ∑ r ∈ Finset.range N, uBinom r * uBinom (N - 1 - r)
    have hdvd : S / N * N = S := Nat.div_mul_cancel (dvd_sum_uBinom_conv N)
    have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hcast : ((S / N : ℕ) : ℚ) * (N : ℚ) =
        ∑ r ∈ Finset.range N, (uBinom r * uBinom (N - 1 - r) : ℚ) := by exact_mod_cast hdvd
    change (((S / N : ℕ) : ℤ) : ℚ) = _
    rw [Int.cast_natCast, ← mul_div_cancel_right₀ ((S / N : ℕ) : ℚ) hNQ, hcast, one_div,
      inv_mul_eq_div]
/-- Integral `q`-series primitive `PcalC4SeriesInt = PcalInXSeriesInt(x(q)) ∈ q ℤ⟦q⟧` of `C₄`. -/
noncomputable def PcalC4SeriesInt : PowerSeries ℤ := PcalInXSeriesInt.subst xSeriesInt
theorem PcalC4SeriesInt_def : PcalC4SeriesInt = PcalInXSeriesInt.subst xSeriesInt := by rfl
@[simp] theorem coeff_zero_PcalC4SeriesInt : PcalC4SeriesInt.coeff 0 = 0 := by
  rw [PcalC4SeriesInt_def, PowerSeries.coeff_subst' hasSubst_xSeriesInt,
    finsum_eq_single _ 0 (fun d hd ↦ by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_xSeriesInt, hd])]
  simp [-PowerSeries.coeff_zero_eq_constantCoeff]
/-- Image of `PcalC4SeriesInt` in `ℚ⟦q⟧` equals `PcalC4SeriesRat`. -/
theorem PcalC4SeriesInt_map_rat :
    PcalC4SeriesInt.map (Int.castRingHom ℚ) = PcalC4SeriesRat := by
  let ι : ℤ →+* ℚ := Int.castRingHom ℚ
  rw [PcalC4SeriesRat_eq_subst, ← PcalInXSeriesInt_map_rat, PcalC4SeriesInt_def]; ext n
  have hfin : Function.HasFiniteSupport fun d ↦
      PcalInXSeriesInt.coeff d • (xSeriesInt ^ d).coeff n :=
    PowerSeries.coeff_subst_finite hasSubst_xSeriesInt PcalInXSeriesInt (Finsupp.single () n)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' hasSubst_xSeriesInt, map_finsum ι hfin,
    PowerSeries.coeff_subst' hasSubst_xSeriesRat]
  refine finsum_congr fun d ↦ ?_
  rw [zsmul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map, ← PowerSeries.coeff_map, map_pow]
  rfl
/-- Exact differential equation `D PcalC4SeriesInt = C4SeriesInt` in `ℤ⟦q⟧`. -/
theorem DSeries_PcalC4SeriesInt : DSeries PcalC4SeriesInt = C4SeriesInt := by
  have hQ : (DSeries PcalC4SeriesInt).map (Int.castRingHom ℚ) =
      C4SeriesInt.map (Int.castRingHom ℚ) := by
    rw [← DSeries_map, PcalC4SeriesInt_map_rat, DSeries_PcalC4SeriesRat]
  ext n; have hn := congrArg (PowerSeries.coeff n) hQ
  simp only [PowerSeries.coeff_map] at hn; exact Int.cast_injective hn
/-- Coefficient divisibility `n ∣ [qⁿ] C4SeriesInt` in `ℤ` for all `n : ℕ`. -/
theorem dvd_C4SeriesInt_coeff (n : ℕ) : (n : ℤ) ∣ C4SeriesInt.coeff n :=
  ⟨PcalC4SeriesInt.coeff n, by
    simpa [coeff_DSeries] using congrArg (PowerSeries.coeff n) DSeries_PcalC4SeriesInt.symm⟩
/-- Every Fourier coefficient `c₄(n)` of `C₄` is an integer multiple of `n`. -/
theorem exists_int_c4Coeff_eq_mul (n : ℕ) : ∃ k : ℤ, c4Coeff n = (n : ℂ) * (k : ℂ) :=
  let ⟨k, hk⟩ := dvd_C4SeriesInt_coeff n
  ⟨k, by rw [c4Coeff_eq_intCast, hk, Int.cast_mul, Int.cast_natCast]⟩
/-- For every `n ≥ 1`, there is a unique integer `k` with `c₄(n) = n k`. -/
theorem existsUnique_int_c4Coeff_eq_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃! k : ℤ, c4Coeff n = (n : ℂ) * (k : ℂ) := by
  have h1 : c4Coeff n = (n : ℂ) * (PcalC4SeriesInt.coeff n : ℂ) := by
    have h := congrArg (PowerSeries.coeff n) DSeries_PcalC4SeriesInt.symm
    rw [coeff_DSeries] at h; rw [c4Coeff_eq_intCast, h, Int.cast_mul, Int.cast_natCast]
  exact ⟨PcalC4SeriesInt.coeff n, h1, fun k hk ↦
    Int.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) (hk.symm.trans h1))⟩

end
end Papers.arxiv_2607_19427
