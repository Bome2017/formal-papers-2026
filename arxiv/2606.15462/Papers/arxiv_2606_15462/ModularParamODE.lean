module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2606_15462.CuspLaurent
public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.FrickeIdentities
public import Papers.arxiv_2606_15462.HypergeomGrowth
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import PaperLib.NumberTheory.ModularForms.EtaPartition
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Logarithmic Derivative `D t / t`, Newman Eta Quotients, and Ramanujan `E_2` ODEs

This module identifies `D t / t` with a weight-two modular form `uMF` on `Γ₀(3)`, constructs the
Newman weight-six eta quotients `Θ^2` and `t Θ^2` and weight-four level-raised Eisenstein forms
`E_4(τ)`, `E_4(3τ)`, proves periodicity, boundedness, and `q`-expansions for `b(τ)`, computes the
initial `q`-coefficients of `Θ`, and establishes the formal differential operator `psD = X d/dX`
calculus and Ramanujan `E_2` ODEs.

## Main results

* `Papers.«arxiv-2606.15462».normalizedDeriv_hauptmodulT_div`: `D t(τ) / t(τ) = uMF(τ)`.
* `Papers.«arxiv-2606.15462».normalizedDeriv_etaQuotientB_eq`: `D b(τ) = b(τ) w(τ)`.
* `Papers.«arxiv-2606.15462».yHyperSeries_ode`: second-order hypergeometric ODE for
  `₂F₁(1/3, 1/3; 1; -27 X)`.
* `Papers.«arxiv-2606.15462».psD_e2_1SeriesQ`, `psD_e2_3SeriesQ`: Ramanujan differential
  identities for `E_2(q)` and `E_2(q^3)`.

## Source correspondence

* Section 2 (`a395287_full_p4r_tower_arxiv_v1_3.tex`,
  `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries PowerSeries Filter
open scoped Manifold MatrixGroups ModularForm LaurentSeries Topology ArithmeticFunction

namespace Papers.arxiv_2606_15462

/-- The congruence subgroup `Γ₀(3)` embedded in `GL₂(ℝ)`. -/
abbrev gamma0Three : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- The congruence subgroup `Γ₁(3)` embedded in `GL₂(ℝ)`. -/
abbrev gamma1Three : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma1 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- The weight-two modular form `u(τ) = -(1/2)(E_2(τ) - 3 E_2(3τ))` on `Γ₀(3)`. -/
noncomputable def uMF : ModularForm gamma0Three 2 :=
  -(1 / 2 : ℂ) • TauCeti.EisensteinSeries.correctedE2 3

/-- Evaluation formula for `uMF`. -/
theorem uMF_apply (τ : ℍ) :
    uMF τ = -(1 / 2 : ℂ) *
      (EisensteinSeries.E2 τ - 3 * EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ)) := by
  simp [uMF, TauCeti.EisensteinSeries.correctedE2_apply]

private theorem im_three_mul_pos (τ : ℍ) : 0 < ((3 : ℂ) * (τ : ℂ)).im := by
  have him : ((3 : ℂ) * (τ : ℂ)).im = 3 * τ.im := by simp
  linarith [τ.im_pos]

private theorem deriv_eta_three_mul (τ : ℍ) :
    deriv (fun z : ℂ ↦ η (3 * z)) (τ : ℂ) =
      3 * (η (3 * (τ : ℂ)) * ((Real.pi * Complex.I / 12) *
        EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ))) := by
  have hd3 : DifferentiableAt ℂ η ((3 : ℂ) * (τ : ℂ)) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (im_three_mul_pos τ)
  have he3 : η ((3 : ℂ) * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (im_three_mul_pos τ)
  have h3τ : ((TauCeti.scaleGL 3 • τ : ℍ) : ℂ) = 3 * (τ : ℂ) := by simp
  have hlog3 := ModularForm.logDeriv_eta_eq_E2 (TauCeti.scaleGL 3 • τ)
  rw [logDeriv_apply, h3τ, div_eq_iff he3] at hlog3
  have hc : deriv (fun z : ℂ ↦ η (3 * z)) (τ : ℂ) =
      deriv η ((3 : ℂ) * (τ : ℂ)) * deriv (fun z : ℂ ↦ (3 : ℂ) * z) (τ : ℂ) :=
    deriv_comp (τ : ℂ) hd3 (differentiableAt_id.const_mul 3)
  rw [hc, hlog3, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  ring

/-- Logarithmic derivative identity `D t(τ) / t(τ) = uMF(τ)`. -/
theorem normalizedDeriv_hauptmodulT_div (τ : ℍ) :
    Derivative.normalizedDerivOfComplex hauptmodulT τ / hauptmodulT τ = uMF τ := by
  have hev : hauptmodulT ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun z ↦ η (3 * z) ^ 12 / η z ^ 12 := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, hauptmodulT_eq]
    norm_cast
  have hd1 : DifferentiableAt ℂ η (τ : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2
  have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ η (3 * z)) (τ : ℂ) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (im_three_mul_pos τ)).comp
      (τ : ℂ) (differentiableAt_id.const_mul 3)
  have he1 : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  have he3 : η ((3 : ℂ) * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (im_three_mul_pos τ)
  have hlog1 := ModularForm.logDeriv_eta_eq_E2 τ
  rw [logDeriv_apply, div_eq_iff he1] at hlog1
  have hderiv_div : deriv (fun z : ℂ ↦ η (3 * z) ^ 12 / η z ^ 12) (τ : ℂ) =
      (deriv (fun z : ℂ ↦ η (3 * z) ^ 12) (τ : ℂ) * η (τ : ℂ) ^ 12 -
        η (3 * (τ : ℂ)) ^ 12 * deriv (fun z : ℂ ↦ η z ^ 12) (τ : ℂ)) /
        (η (τ : ℂ) ^ 12) ^ 2 :=
    deriv_fun_div (hd3.pow 12) (hd1.pow 12) (pow_ne_zero 12 he1)
  have hdp3 : deriv (fun z : ℂ ↦ η (3 * z) ^ 12) (τ : ℂ) =
      12 * η (3 * (τ : ℂ)) ^ 11 * deriv (fun z : ℂ ↦ η (3 * z)) (τ : ℂ) := by
    simpa using deriv_fun_pow hd3 12
  have hdp1 : deriv (fun z : ℂ ↦ η z ^ 12) (τ : ℂ) =
      12 * η (τ : ℂ) ^ 11 * deriv η (τ : ℂ) := by
    simpa using deriv_fun_pow hd1 12
  have ht_eq : hauptmodulT τ = η (3 * (τ : ℂ)) ^ 12 / η (τ : ℂ) ^ 12 := by
    rw [hauptmodulT_eq]; norm_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have he1_pow : η (τ : ℂ) ^ 12 ≠ 0 := pow_ne_zero 12 he1
  have he3_pow : η (3 * (τ : ℂ)) ^ 12 ≠ 0 := pow_ne_zero 12 he3
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq, hderiv_div, hdp3, hdp1,
    deriv_eta_three_mul, hlog1, ht_eq, uMF_apply]
  have h11_1 : η (τ : ℂ) ^ 11 * η (τ : ℂ) = η (τ : ℂ) ^ 12 := by ring
  have h11_3 : η (3 * (τ : ℂ)) ^ 11 * η (3 * (τ : ℂ)) = η (3 * (τ : ℂ)) ^ 12 := by ring
  field_simp [he1_pow, he3_pow, hpi, hI]
  linear_combination
    (36 * η (τ : ℂ) ^ 12 * (Real.pi * Complex.I / 12 *
      EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ))) * h11_3 -
    (12 * η (3 * (τ : ℂ)) ^ 12 * (Real.pi * Complex.I / 12 * EisensteinSeries.E2 τ)) * h11_1

private theorem qExpansion_uMF_coeff (n : ℕ) :
    (qExpansion 1 uMF).coeff n =
      if n = 0 then 1
      else 12 * ((ArithmeticFunction.sigma 1 n : ℂ) -
        if 3 ∣ n then 3 * (ArithmeticFunction.sigma 1 (n / 3) : ℂ) else 0) := by
  have h1 : (1 : ℝ) ∈ gamma0Three.strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma0_map 3
  have hsmul : qExpansion 1 ⇑uMF =
      -(1 / 2 : ℂ) • qExpansion 1 ⇑(TauCeti.EisensteinSeries.correctedE2 3) := by
    rw [uMF]
    exact ModularForm.qExpansion_smul one_pos h1 (-(1 / 2 : ℂ))
      (TauCeti.EisensteinSeries.correctedE2 3)
  rw [hsmul, PowerSeries.coeff_smul,
    TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2 3 n]
  simp only [smul_eq_mul]
  split_ifs <;> ring

private def expThetaSq (d : ℕ) : ℤ := if d = 1 then 18 else if d = 3 then -6 else 0
private def expTThetaSq (d : ℕ) : ℤ := if d = 1 then 6 else if d = 3 then 6 else 0

private theorem sum_divisors_three (g : ℕ → ℤ) :
    ∑ d ∈ (3 : ℕ).divisors, g d = g 1 + g 3 := by
  rw [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by decide)]

private theorem isNewman_three {r : ℕ → ℤ} {k : ℤ}
    (hsum : r 1 + r 3 = 2 * k)
    (hmul : (24 : ℤ) ∣ r 1 + 3 * r 3)
    (hdiv : (24 : ℤ) ∣ 3 * r 1 + r 3) :
    ModularForm.IsNewmanEtaQuotient r 3 k where
  level_ne_zero := by decide
  sum_eq := by simpa [sum_divisors_three] using hsum
  dvd_sum_mul := by simpa [sum_divisors_three] using hmul
  dvd_sum_div := by simpa [sum_divisors_three] using hdiv

private theorem isNewman_expThetaSq : ModularForm.IsNewmanEtaQuotient expThetaSq 3 6 :=
  isNewman_three (by decide) (by decide) (by decide)

private theorem isNewman_expTThetaSq : ModularForm.IsNewmanEtaQuotient expTThetaSq 3 6 :=
  isNewman_three (by decide) (by decide) (by decide)

/-- Newman eta-quotient conditions for `Θ(τ)`. -/
theorem isNewman_expTheta : ModularForm.IsNewmanEtaQuotient expTheta 3 3 :=
  isNewman_three (by simp [expTheta_def]) (by simp [expTheta_def]) (by simp [expTheta_def])

private theorem ligozatCuspOrder_three_nonneg (r : ℕ → ℤ)
    (h1 : 0 ≤ (1 / 24 : ℚ) * r 1 + (1 / 72 : ℚ) * r 3)
    (h3 : 0 ≤ (1 / 24 : ℚ) * r 1 + (1 / 8 : ℚ) * r 3) :
    ∀ c ∈ (3 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder r 3 c := by
  intro c hc
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hdiv] at hc
  rw [ModularForm.ligozatCuspOrder_def, hdiv, Finset.sum_pair (by decide)]
  fin_cases hc <;> norm_num <;> linarith

private theorem cuspOrder_expThetaSq :
    ∀ c ∈ (3 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder expThetaSq 3 c :=
  ligozatCuspOrder_three_nonneg _ (by simp [expThetaSq]; norm_num) (by simp [expThetaSq]; norm_num)

private theorem cuspOrder_expTThetaSq :
    ∀ c ∈ (3 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder expTThetaSq 3 c :=
  ligozatCuspOrder_three_nonneg _
    (by simp [expTThetaSq]; norm_num) (by simp [expTThetaSq]; norm_num)

/-- Nonnegativity of Ligozat cusp orders for `Θ(τ)`. -/
theorem cuspOrder_expTheta :
    ∀ c ∈ (3 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder expTheta 3 c :=
  ligozatCuspOrder_three_nonneg _
    (by simp [expTheta_def]; norm_num) (by simp [expTheta_def]; norm_num)

private noncomputable def etaQuotientGamma0ThreeMF {r : ℕ → ℤ} {k : ℤ}
    (hN : ModularForm.IsNewmanEtaQuotient r 3 k)
    (hsq : IsSquare (ModularForm.etaQuotientDisc r 3 k))
    (hord : ∀ c ∈ (3 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder r 3 c) :
    ModularForm gamma0Three k where
  toFun := ModularForm.etaQuotient r 3
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ModularForm.etaQuotient_slash_Gamma0_of_isSquare hN hsq hγ
  holo' := ModularForm.etaQuotient_mdifferentiable r 3
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hord hc

/-- Criterion for the eta-quotient discriminant at level `3` to be a square. -/
theorem isSquare_disc_three {r : ℕ → ℤ} {k : ℤ}
    (h : (-1 : ℤ) ^ k.natAbs * (if r 1 % 2 = 1 then 1 else 1) *
      (if r 3 % 2 = 1 then 3 else 1) = 1) :
    IsSquare (ModularForm.etaQuotientDisc r 3 k) := by
  refine ⟨1, ?_⟩
  rw [ModularForm.etaQuotientDisc_def, show (3 : ℕ).divisors = {1, 3} from by decide,
    Finset.prod_pair (by decide), ← mul_assoc]
  simpa using h

/-- Weight-six modular form `Θ(τ)^2` on `Γ₀(3)`. -/
noncomputable def etaThetaSqMF : ModularForm gamma0Three 6 :=
  etaQuotientGamma0ThreeMF isNewman_expThetaSq
    (isSquare_disc_three (by decide)) cuspOrder_expThetaSq

/-- Weight-six modular form `t(τ) Θ(τ)^2` on `Γ₀(3)`. -/
noncomputable def etaTThetaSqMF : ModularForm gamma0Three 6 :=
  etaQuotientGamma0ThreeMF isNewman_expTThetaSq
    (isSquare_disc_three (by decide)) cuspOrder_expTThetaSq

/-- Evaluation formula for `etaThetaSqMF`. -/
theorem etaThetaSqMF_apply (τ : ℍ) :
    etaThetaSqMF τ = weightThreeTheta τ ^ 2 := by
  change ModularForm.etaQuotient expThetaSq 3 τ = weightThreeTheta τ ^ 2
  rw [ModularForm.etaQuotient_def, weightThreeTheta_eq,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp only [expThetaSq, Nat.cast_one, one_mul, Nat.cast_ofNat]
  norm_num; rw [div_pow, div_eq_mul_inv]; norm_cast; ring

/-- Evaluation formula for `etaTThetaSqMF`. -/
theorem etaTThetaSqMF_apply (τ : ℍ) :
    etaTThetaSqMF τ = hauptmodulT τ * weightThreeTheta τ ^ 2 := by
  change ModularForm.etaQuotient expTThetaSq 3 τ = hauptmodulT τ * weightThreeTheta τ ^ 2
  rw [ModularForm.etaQuotient_def, hauptmodulT_eq, weightThreeTheta_eq,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp only [expTThetaSq, Nat.cast_one, one_mul, Nat.cast_ofNat]
  norm_num
  have h1 : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  have h3 : η ((3 : ℂ) * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (im_three_mul_pos τ)
  rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; norm_cast; field_simp [h1, h3]

private theorem analyticAt_cuspFunction_etaQuotient {r : ℕ → ℤ} {k : ℤ}
    (hN : ModularForm.IsNewmanEtaQuotient r 3 k)
    (hord : ∀ c ∈ (3 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder r 3 c) :
    AnalyticAt ℂ (cuspFunction 1 (ModularForm.etaQuotient r 3)) 0 := by
  have hper : Function.Periodic ((ModularForm.etaQuotient r 3) ∘ UpperHalfPlane.ofComplex) 1 := by
    refine periodic_one_of_slash_T (k := k) ?_
    rw [detSlash_mapGL]
    exact ModularForm.etaQuotient_slash_T hN
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (ModularForm.etaQuotient r 3) := by
    rw [← OnePoint.isBoundedAt_infty_iff]
    exact ModularForm.etaQuotient_isBoundedAt_cusps hN.sum_eq hord
      TauCeti.Subgroup.isCusp_infty_of_finiteRelIndex
  exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper
    (ModularForm.etaQuotient_mdifferentiable r 3) hbdd

/-- Expression of `weightThreeTheta` as a level-three eta quotient. -/
theorem weightThreeTheta_eq_etaQuotient :
    weightThreeTheta = ModularForm.etaQuotient expTheta 3 := by
  ext τ
  rw [weightThreeTheta_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expTheta_def, div_eq_mul_inv, zpow_neg]

/-- Expression of `hauptmodulT` as a level-three eta quotient. -/
theorem hauptmodulT_eq_etaQuotient :
    hauptmodulT = ModularForm.etaQuotient expT 3 := by
  ext τ
  rw [hauptmodulT_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expT_def, div_eq_mul_inv, mul_comm, zpow_neg]

/-- Expression of `etaQuotientB` as a level-three eta quotient. -/
theorem etaQuotientB_eq_etaQuotient :
    etaQuotientB = ModularForm.etaQuotient expB 3 := by
  ext τ
  rw [etaQuotientB_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expB_def, div_eq_mul_inv]

/-- `b ∘ ofComplex` is `1`-periodic. -/
theorem etaQuotientB_periodic : Function.Periodic (etaQuotientB ∘ UpperHalfPlane.ofComplex) 1 := by
  have hv : ∑ d ∈ (3 : ℕ).divisors, (d : ℤ) * expB d = 24 * (0 : ℤ) := by
    simp [sum_divisors_three, expB_def]
  intro z
  simp only [Function.comp_apply]
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    let τ : ℍ := ⟨z, hz⟩
    let τ₁ : ℍ := ⟨z + 1, hz1⟩
    have hq : Function.Periodic.qParam 1 τ₁ = Function.Periodic.qParam 1 τ := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, τ₁, τ]
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz1, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      etaQuotientB_eq_etaQuotient, ModularForm.etaQuotient_eq_qParam_zpow_mul_tprod hv τ₁,
      ModularForm.etaQuotient_eq_qParam_zpow_mul_tprod hv τ, hq]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]

private theorem isBoundedAtImInfty_etaQuotient_of_nonneg {r : ℕ → ℤ} {N : ℕ} {k : ℤ}
    (hsum : ∑ d ∈ N.divisors, r d = 2 * k) (hord : 0 ≤ ModularForm.ligozatCuspOrder r N 0) :
    UpperHalfPlane.IsBoundedAtImInfty (ModularForm.etaQuotient r N) := by
  obtain ⟨C, _, htend⟩ := ModularForm.tendsto_norm_etaQuotient_slash_SL hsum (1 : SL(2, ℤ))
  have h10 : ((1 : SL(2, ℤ)) 1 0).natAbs = 0 := by simp
  have hslash1 : (ModularForm.etaQuotient r N ∣[k] (1 : SL(2, ℤ))) =
      ModularForm.etaQuotient r N := by ext τ; simp
  rw [h10, hslash1] at htend
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp
    ((tendsto_order.mp htend).2 (C + 1) (lt_add_one C))
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨max (C + 1) 0, max A 0, fun τ hτ ↦ ?_⟩
  have h0τ : 0 ≤ τ.im := le_trans (le_max_right A 0) hτ
  have hexp_le :
      Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r N 0 : ℝ) * τ.im) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hprod : 0 ≤ (ModularForm.ligozatCuspOrder r N 0 : ℝ) * τ.im :=
      mul_nonneg (by exact_mod_cast hord) h0τ
    nlinarith [Real.pi_pos]
  have hmul := le_of_lt ((div_lt_iff₀ (Real.exp_pos _)).mp (hA τ (le_trans (le_max_left A 0) hτ)))
  calc ‖ModularForm.etaQuotient r N τ‖
      ≤ (C + 1) * Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r N 0 : ℝ) * τ.im) :=
        hmul
    _ ≤ (C + 1) * 1 := mul_le_mul_of_nonneg_left hexp_le (by linarith)
    _ ≤ max (C + 1) 0 := by rw [mul_one]; exact le_max_left _ _

/-- `b` is bounded as `Im(τ) → ∞`. -/
theorem etaQuotientB_isBoundedAtImInfty : UpperHalfPlane.IsBoundedAtImInfty etaQuotientB := by
  rw [etaQuotientB_eq_etaQuotient]
  refine isBoundedAtImInfty_etaQuotient_of_nonneg (k := 1)
    (by simp [sum_divisors_three, expB_def]) ?_
  rw [ModularForm.ligozatCuspOrder_def, show (3 : ℕ).divisors = {1, 3} from by decide,
    Finset.sum_pair (by decide)]
  simp [expB_def]; norm_num

/-- Identification of the `q`-expansion of `Θ` with `thetaSeriesQ`. -/
theorem qExpansion_thetaSeriesQ_eq :
    qExpansion 1 weightThreeTheta = thetaSeriesQ.map (Int.castRingHom ℂ) :=
  weightThreeTheta_qExpansion

/-- Identification of the `q`-expansion of `t` with `tSeries`. -/
theorem qExpansion_tSeries_eq :
    qExpansion 1 hauptmodulT = tSeries.map (Int.castRingHom ℂ) :=
  hauptmodulT_qExpansion

/-- Identification of the `q`-expansion of `b` with `bSeries`. -/
theorem qExpansion_bSeries_eq :
    qExpansion 1 etaQuotientB = bSeries.map (Int.castRingHom ℂ) := by
  rw [etaQuotientB_eq_etaQuotient, bSeries_def]
  exact ModularForm.etaQuotient_qExpansion_eq (v := 0) (by simp [sum_divisors_three, expB_def])

/-- Analyticity of the cusp function of `Θ` at `q = 0`. -/
theorem analyticAt_cuspFunction_theta : AnalyticAt ℂ (cuspFunction 1 weightThreeTheta) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos weightThreeTheta_periodic
    weightThreeTheta_mdifferentiable weightThreeTheta_isBoundedAtImInfty

/-- Analyticity of the cusp function of `t` at `q = 0`. -/
theorem analyticAt_cuspFunction_t : AnalyticAt ℂ (cuspFunction 1 hauptmodulT) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hauptmodulT_periodic
    hauptmodulT_mdifferentiable hauptmodulT_isBoundedAtImInfty

/-- Analyticity of the cusp function of `b` at `q = 0`. -/
theorem analyticAt_cuspFunction_b : AnalyticAt ℂ (cuspFunction 1 etaQuotientB) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos etaQuotientB_periodic
    etaQuotientB_mdifferentiable etaQuotientB_isBoundedAtImInfty

/-- Analyticity of the cusp function of `etaThetaSqMF` at `q = 0`. -/
theorem analyticAt_cuspFunction_etaThetaSq : AnalyticAt ℂ (cuspFunction 1 ⇑etaThetaSqMF) 0 :=
  analyticAt_cuspFunction_etaQuotient isNewman_expThetaSq cuspOrder_expThetaSq

/-- Analyticity of the cusp function of `etaTThetaSqMF` at `q = 0`. -/
theorem analyticAt_cuspFunction_etaTThetaSq : AnalyticAt ℂ (cuspFunction 1 ⇑etaTThetaSqMF) 0 :=
  analyticAt_cuspFunction_etaQuotient isNewman_expTThetaSq cuspOrder_expTThetaSq

/-- Identification of the `q`-expansion of `etaThetaSqMF` with `thetaSeriesQ^2`. -/
theorem qExpansion_etaThetaSqMF_eq :
    qExpansion 1 ⇑etaThetaSqMF = (thetaSeriesQ.map (Int.castRingHom ℂ)) ^ 2 := by
  have heq : (⇑etaThetaSqMF : ℍ → ℂ) = weightThreeTheta * weightThreeTheta := by
    ext τ; simp [etaThetaSqMF_apply, sq]
  rw [heq,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_theta analyticAt_cuspFunction_theta,
    qExpansion_thetaSeriesQ_eq, sq]

/-- Identification of the `q`-expansion of `etaTThetaSqMF` with `tSeries * thetaSeriesQ^2`. -/
theorem qExpansion_etaTThetaSqMF_eq :
    qExpansion 1 ⇑etaTThetaSqMF =
      (tSeries.map (Int.castRingHom ℂ)) * (thetaSeriesQ.map (Int.castRingHom ℂ)) ^ 2 := by
  have heq : (⇑etaTThetaSqMF : ℍ → ℂ) = hauptmodulT * ⇑etaThetaSqMF := by
    ext τ; simp [etaTThetaSqMF_apply, etaThetaSqMF_apply]
  rw [heq, UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_t
    analyticAt_cuspFunction_etaThetaSq, qExpansion_tSeries_eq, qExpansion_etaThetaSqMF_eq]

private theorem eulerProductSeries_coeff_initial :
    (ModularForm.eulerProductSeries ℤ).coeff 0 = 1 ∧
      (ModularForm.eulerProductSeries ℤ).coeff 1 = -1 ∧
      (ModularForm.eulerProductSeries ℤ).coeff 2 = -1 ∧
      (ModularForm.eulerProductSeries ℤ).coeff 3 = 0 := by
  have h3 : ∀ m ≤ 3, (ModularForm.eulerProductSeries ℤ).coeff m =
      PowerSeries.coeff m
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 4 +
          PowerSeries.X ^ 5 - PowerSeries.X ^ 6 : ℤ⟦X⟧) := by
    intro m hm
    rw [ModularForm.coeff_eulerProductSeries_eq_finset (M := 3) hm]
    congr 1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    ring
  refine ⟨by rw [h3 0 (by omega)]; simp,
    by rw [h3 1 (by omega)]; simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow],
    by rw [h3 2 (by omega)]; simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow],
    by rw [h3 3 (by omega)]; simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]⟩

/-- Initial `q`-expansion coefficients `1, -9, 27, -9` of `Θ`. -/
theorem thetaSeriesQ_coeff_initial :
    thetaSeriesQ.coeff 0 = 1 ∧ thetaSeriesQ.coeff 1 = -9 ∧
      thetaSeriesQ.coeff 2 = 27 ∧ thetaSeriesQ.coeff 3 = -9 := by
  let u₁ : (PowerSeries ℤ)ˣ := ModularForm.eulerProductUnit 1 (by decide)
  let u₃ : (PowerSeries ℤ)ˣ := ModularForm.eulerProductUnit 3 (by decide)
  have hE₁ : u₁.val = ModularForm.eulerProductSeries ℤ := by
    simp [u₁, ModularForm.eulerProductUnit_val, PowerSeries.expand_one]
  have hE₃ : u₃.val = PowerSeries.expand 3 (by decide) (ModularForm.eulerProductSeries ℤ) := by
    simp [u₃, ModularForm.eulerProductUnit_val]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := eulerProductSeries_coeff_initial
  have hE₃_c : u₃.val.coeff 0 = 1 ∧ u₃.val.coeff 1 = 0 ∧
      u₃.val.coeff 2 = 0 ∧ u₃.val.coeff 3 = -1 := by
    rw [hE₃]
    refine ⟨by simp, by simp [PowerSeries.coeff_expand_of_not_dvd],
      by simp [PowerSeries.coeff_expand_of_not_dvd], ?_⟩
    change (PowerSeries.expand 3 (by decide) (ModularForm.eulerProductSeries ℤ)).coeff (3 * 1) = -1
    rw [PowerSeries.coeff_expand_mul]; exact hc1
  have hrel : thetaSeriesQ * u₃.val ^ 3 = u₁.val ^ 9 := by
    rw [thetaSeriesQ_def, ModularForm.etaQuotientSeries_def,
      show (3 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨3, by decide⟩} from by decide,
      Finset.prod_pair (by decide)]
    simp only [pow_zero, one_mul, expTheta_def, ↓reduceIte]
    change (u₁ ^ (9 : ℤ)).val * (u₃ ^ (-3 : ℤ)).val * u₃.val ^ 3 = u₁.val ^ 9
    have hu3 : (u₃ ^ (-3 : ℤ)).val * u₃.val ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val u₃ 3, ← Units.val_mul, ← zpow_natCast u₃ 3, ← zpow_add,
        show (-3 : ℤ) + ((3 : ℕ) : ℤ) = 0 by norm_num, zpow_zero, Units.val_one]
    have hu1 : (u₁ ^ (9 : ℤ)).val = u₁.val ^ 9 := by
      rw [show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hu1, mul_assoc, hu3, mul_one]
  have hE₃_3 : (u₃.val ^ 3).coeff 0 = 1 ∧ (u₃.val ^ 3).coeff 1 = 0 ∧
      (u₃.val ^ 3).coeff 2 = 0 ∧ (u₃.val ^ 3).coeff 3 = -3 := by
    rw [show u₃.val ^ 3 = u₃.val * u₃.val * u₃.val by ring]
    obtain ⟨a0, a1, a2, a3⟩ := hE₃_c
    refine ⟨by simp [PowerSeries.coeff_mul, a0], ?_, ?_, ?_⟩
    · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, a0, a1]; ring
    · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, a0, a1, a2]; ring
    · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, a0, a1, a2, a3]; ring
  have hE₁_9 : (u₁.val ^ 9).coeff 0 = 1 ∧ (u₁.val ^ 9).coeff 1 = -9 ∧
      (u₁.val ^ 9).coeff 2 = 27 ∧ (u₁.val ^ 9).coeff 3 = -12 := by
    rw [show u₁.val ^ 9 = ((u₁.val * u₁.val * u₁.val) * (u₁.val * u₁.val * u₁.val)) *
      (u₁.val * u₁.val * u₁.val) by ring, hE₁]
    refine ⟨by simp [PowerSeries.coeff_mul, hc0], ?_, ?_, ?_⟩
    · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc0, hc1]; ring
    · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc0, hc1, hc2]; ring
    · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc0, hc1, hc2, hc3]; ring
  obtain ⟨b0, b1, b2, b3⟩ := hE₃_3
  obtain ⟨c0, c1, c2, c3⟩ := hE₁_9
  have h0 : thetaSeriesQ.coeff 0 = 1 := coeff_thetaSeriesQ_zero
  have h1 : thetaSeriesQ.coeff 1 = -9 := by
    have e1 := congrArg (PowerSeries.coeff 1) hrel
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, b0, b1, c1] at e1; linarith
  have h2 : thetaSeriesQ.coeff 2 = 27 := by
    have e2 := congrArg (PowerSeries.coeff 2) hrel
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1, b0, b1, b2, c2] at e2
    linarith
  have h3 : thetaSeriesQ.coeff 3 = -9 := by
    have e3 := congrArg (PowerSeries.coeff 3) hrel
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1, h2, b0, b1, b2, b3, c3]
      at e3
    linarith
  exact ⟨h0, h1, h2, h3⟩

/-- The logarithmic derivation `X d/dX` on formal power series. -/
noncomputable def psD {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative f

/-- Unfolded definition of `psD`. -/
theorem psD_def {R : Type*} [CommRing R] (f : PowerSeries R) :
    psD f = PowerSeries.X * PowerSeries.derivative f := by
  rw [psD]

/-- Coefficient formula `(psD f).coeff n = n * f.coeff n`. -/
@[simp]
theorem coeff_psD {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    (psD f).coeff n = (n : R) * f.coeff n := by
  cases n with
  | zero => simp [psD]
  | succ m =>
    simp only [psD, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Additivity of `psD`. -/
theorem psD_add {R : Type*} [CommRing R] (f g : PowerSeries R) : psD (f + g) = psD f + psD g := by
  ext n; simp [mul_add]

/-- Subtractivity of `psD`. -/
theorem psD_sub {R : Type*} [CommRing R] (f g : PowerSeries R) : psD (f - g) = psD f - psD g := by
  ext n; simp [mul_sub]

/-- Scalar linearity of `psD`. -/
theorem psD_smul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    psD (c • f) = c • psD f := by
  ext n; simp; ring

/-- Leibniz rule for `psD`. -/
theorem psD_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psD (f * g) = psD f * g + f * psD g := by
  rw [psD, PowerSeries.derivative.leibniz, psD, psD, smul_eq_mul, smul_eq_mul]
  ring

/-- Chain rule for `psD` under power-series substitution:
`X * ((d/dX f).subst g) * (d/dX g)`. -/
theorem psD_subst {R : Type*} [CommRing R] {f g : PowerSeries R} (hg : HasSubst g) :
    psD (f.subst g) =
      PowerSeries.X * (PowerSeries.derivative f).subst g * PowerSeries.derivative g := by
  rw [psD, PowerSeries.derivative_subst hg]
  ring

/-- Logarithmic chain rule for `psD`: `g * psD (f.subst g) = (psD f).subst g * psD g`. -/
theorem psD_subst_mul {R : Type*} [CommRing R] {f g : PowerSeries R} (hg : HasSubst g) :
    g * psD (f.subst g) = (psD f).subst g * psD g := by
  rw [psD_subst hg, psD, psD, PowerSeries.subst_mul hg, PowerSeries.subst_X hg]
  ring

/-- The hypergeometric power series `₂F₁(1/3, 1/3; 1; -27 X) ∈ ℚ⟦X⟧`. -/
noncomputable def yHyperSeries : PowerSeries ℚ :=
  PowerSeries.mk hypAltScaledCoeff

/-- Unfolded definition of `yHyperSeries`. -/
theorem yHyperSeries_def : yHyperSeries = PowerSeries.mk hypAltScaledCoeff := by
  rw [yHyperSeries]

/-- Coefficient evaluation for `yHyperSeries`. -/
@[simp]
theorem coeff_yHyperSeries (n : ℕ) : yHyperSeries.coeff n = hypAltScaledCoeff n := by
  rw [yHyperSeries, PowerSeries.coeff_mk]

/-- Second-order hypergeometric ODE satisfied by `yHyperSeries`. -/
theorem yHyperSeries_ode :
    (1 + PowerSeries.C (27 : ℚ) * PowerSeries.X) * psD (psD yHyperSeries) +
      PowerSeries.C (18 : ℚ) * (PowerSeries.X * psD yHyperSeries) +
      PowerSeries.C (3 : ℚ) * (PowerSeries.X * yHyperSeries) = 0 := by
  ext n
  cases n with
  | zero =>
    simp only [add_mul, one_mul, mul_assoc, map_add, map_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, coeff_psD, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  | succ m =>
    simp only [add_mul, one_mul, mul_assoc, map_add, map_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_psD]
    have hrec : ((m + 1 : ℚ) ^ 2) * yHyperSeries.coeff (m + 1) =
        -3 * (3 * (m : ℚ) + 1) ^ 2 * yHyperSeries.coeff m := by
      simpa [coeff_yHyperSeries] using hypAltScaledCoeff_succ m
    push_cast
    linear_combination hrec

/-- `q`-expansion of `D hauptmodulT`. -/
theorem qExpansion_normalizedDeriv_hauptmodulT :
    qExpansion 1 (Derivative.normalizedDerivOfComplex hauptmodulT) =
      psD (tSeries.map (Int.castRingHom ℂ)) := by
  rw [ModularForm.qExpansion_normalizedDerivOfComplex hauptmodulT_periodic
    hauptmodulT_mdifferentiable hauptmodulT_isBoundedAtImInfty,
    qExpansion_tSeries_eq, psD_def]

/-- `q`-expansion of `D etaQuotientB`. -/
theorem qExpansion_normalizedDeriv_etaQuotientB :
    qExpansion 1 (Derivative.normalizedDerivOfComplex etaQuotientB) =
      psD (bSeries.map (Int.castRingHom ℂ)) := by
  rw [ModularForm.qExpansion_normalizedDerivOfComplex etaQuotientB_periodic
    etaQuotientB_mdifferentiable etaQuotientB_isBoundedAtImInfty,
    qExpansion_bSeries_eq, psD_def]

/-- Logarithmic derivative identity `D b(τ) = b(τ) w(τ)`. -/
theorem normalizedDeriv_etaQuotientB_eq (τ : ℍ) :
    Derivative.normalizedDerivOfComplex etaQuotientB τ =
      etaQuotientB τ * ((1 / 8 : ℂ) *
        (EisensteinSeries.E2 τ - EisensteinSeries.E2 (TauCeti.scaleGL 3 • τ))) := by
  have hev : etaQuotientB ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun z ↦ η z ^ 3 / η (3 * z) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, etaQuotientB_eq]
    norm_cast
  have hd1 : DifferentiableAt ℂ η (τ : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2
  have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ η (3 * z)) (τ : ℂ) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (im_three_mul_pos τ)).comp
      (τ : ℂ) (differentiableAt_id.const_mul 3)
  have he1 : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  have he3 : η ((3 : ℂ) * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (im_three_mul_pos τ)
  have hlog1 := ModularForm.logDeriv_eta_eq_E2 τ
  rw [logDeriv_apply, div_eq_iff he1] at hlog1
  have hderiv_div : deriv (fun z : ℂ ↦ η z ^ 3 / η (3 * z)) (τ : ℂ) =
      (deriv (fun z : ℂ ↦ η z ^ 3) (τ : ℂ) * η (3 * (τ : ℂ)) -
        η (τ : ℂ) ^ 3 * deriv (fun z : ℂ ↦ η (3 * z)) (τ : ℂ)) /
        (η (3 * (τ : ℂ))) ^ 2 :=
    deriv_fun_div (hd1.pow 3) hd3 he3
  have hdp1 : deriv (fun z : ℂ ↦ η z ^ 3) (τ : ℂ) =
      3 * η (τ : ℂ) ^ 2 * deriv η (τ : ℂ) := by
    simpa using deriv_fun_pow hd1 3
  have hb_eq : etaQuotientB τ = η (τ : ℂ) ^ 3 / η (3 * (τ : ℂ)) := by
    rw [etaQuotientB_eq]; norm_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq, hderiv_div, hdp1,
    deriv_eta_three_mul, hlog1, hb_eq]
  field_simp [he1, he3, hpi, hI]
  ring

/-- Rational `q`-series of `E_2(τ)`. -/
noncomputable def e2_1SeriesQ : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℚ)

/-- Unfolded definition of `e2_1SeriesQ`. -/
theorem e2_1SeriesQ_def :
    e2_1SeriesQ =
      PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℚ) := by
  rw [e2_1SeriesQ]

/-- Coefficient evaluation for `e2_1SeriesQ`. -/
@[simp]
theorem coeff_e2_1SeriesQ (n : ℕ) :
    e2_1SeriesQ.coeff n = if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℚ) := by
  rw [e2_1SeriesQ, PowerSeries.coeff_mk]

/-- Rational `q`-series of `E_2(3τ)`. -/
noncomputable def e2_3SeriesQ : PowerSeries ℚ :=
  e2_1SeriesQ.subst (PowerSeries.X ^ 3)

/-- Rational `q`-series of `E_4(τ)`. -/
noncomputable def e4_1SeriesQ : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ)

/-- Unfolded definition of `e4_1SeriesQ`. -/
theorem e4_1SeriesQ_def :
    e4_1SeriesQ =
      PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ) := by
  rw [e4_1SeriesQ]

/-- Coefficient evaluation for `e4_1SeriesQ`. -/
@[simp]
theorem coeff_e4_1SeriesQ (n : ℕ) :
    e4_1SeriesQ.coeff n = if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ) := by
  rw [e4_1SeriesQ, PowerSeries.coeff_mk]

/-- Rational `q`-series of `E_4(3τ)`. -/
noncomputable def e4_3SeriesQ : PowerSeries ℚ :=
  e4_1SeriesQ.subst (PowerSeries.X ^ 3)

/-- Rational `q`-series of `u(τ) = -(1/2)(E_2(τ) - 3 E_2(3τ))`. -/
noncomputable def uSeriesQ : PowerSeries ℚ :=
  -(1 / 2 : ℚ) • (e2_1SeriesQ - (3 : ℚ) • e2_3SeriesQ)

/-- Unfolded definition of `uSeriesQ`. -/
theorem uSeriesQ_def : uSeriesQ = -(1 / 2 : ℚ) • (e2_1SeriesQ - (3 : ℚ) • e2_3SeriesQ) := by
  rw [uSeriesQ]

/-- Rational `q`-series of `w(τ) = (1/8)(E_2(τ) - E_2(3τ))`. -/
noncomputable def wSeriesQ : PowerSeries ℚ :=
  (1 / 8 : ℚ) • (e2_1SeriesQ - e2_3SeriesQ)

/-- Unfolded definition of `wSeriesQ`. -/
theorem wSeriesQ_def : wSeriesQ = (1 / 8 : ℚ) • (e2_1SeriesQ - e2_3SeriesQ) := by
  rw [wSeriesQ]

/-- Coefficient formula for `e2_3SeriesQ`. -/
theorem e2_3SeriesQ_coeff (n : ℕ) :
    e2_3SeriesQ.coeff n =
      if n = 0 then 1
      else if 3 ∣ n then -24 * (ArithmeticFunction.sigma 1 (n / 3) : ℚ) else 0 := by
  rw [e2_3SeriesQ, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0)]
  simp only [coeff_e2_1SeriesQ]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn3 : 3 ∣ n
    · have hdiv0 : n / 3 ≠ 0 := by omega
      simp [hn0, hn3, hdiv0]
    · simp [hn0, hn3]

/-- Coefficient formula for `e4_3SeriesQ`. -/
theorem e4_3SeriesQ_coeff (n : ℕ) :
    e4_3SeriesQ.coeff n =
      if n = 0 then 1
      else if 3 ∣ n then 240 * (ArithmeticFunction.sigma 3 (n / 3) : ℚ) else 0 := by
  rw [e4_3SeriesQ, PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0)]
  simp only [coeff_e4_1SeriesQ]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn3 : 3 ∣ n
    · have hdiv0 : n / 3 ≠ 0 := by omega
      simp [hn0, hn3, hdiv0]
    · simp [hn0, hn3]

/-- Identification of the `q`-expansion of `uMF` with `uSeriesQ`. -/
theorem qExpansion_uMF_eq :
    qExpansion 1 ⇑uMF = uSeriesQ.map (algebraMap ℚ ℂ) := by
  ext n
  rw [qExpansion_uMF_coeff, PowerSeries.coeff_map, uSeriesQ]
  simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  by_cases hn0 : n = 0
  · subst hn0; simp [e2_3SeriesQ_coeff]; norm_num
  · by_cases hn3 : 3 ∣ n
    · simp [hn0, hn3, e2_3SeriesQ_coeff]; ring
    · simp [hn0, hn3, e2_3SeriesQ_coeff]; ring

/-- Level-one Eisenstein series `E_4(τ)` restricted to `Γ₀(3)`. -/
noncomputable def e4Level1MF : ModularForm gamma0Three 4 :=
  (ModularForm.E₄).restrict
    (Subgroup.map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 3))

/-- Level-three raised Eisenstein series `E_4(3τ)` on `Γ₀(3)`. -/
noncomputable def e4Level3MF : ModularForm gamma0Three 4 :=
  TauCeti.ModularForm.levelRaise 3 (TauCeti.Gamma0_map_le_conjAct_scaleGL 1 3)
    ((ModularForm.E₄).restrict
      (Subgroup.map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 1)))

private theorem qExpansion_E4_coeff_zero : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_divisorSumSeries]
  simp

/-- Identification of the `q`-expansion of `e4Level1MF` with `e4_1SeriesQ`. -/
theorem qExpansion_e4Level1MF_eq :
    qExpansion 1 ⇑e4Level1MF = e4_1SeriesQ.map (algebraMap ℚ ℂ) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_e4_1SeriesQ]
  change (qExpansion 1 ModularForm.E₄).coeff n = _
  by_cases hn0 : n = 0
  · subst hn0; simp [qExpansion_E4_coeff_zero]
  · simp [hn0, TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn0]

/-- Identification of the `q`-expansion of `e4Level3MF` with `e4_3SeriesQ`. -/
theorem qExpansion_e4Level3MF_eq :
    qExpansion 1 ⇑e4Level3MF = e4_3SeriesQ.map (algebraMap ℚ ℂ) := by
  have h1 : (1 : ℝ) ∈ gamma0Three.strictPeriods := TauCeti.one_mem_strictPeriods_Gamma0_map 3
  have hau : AnalyticAt ℂ (cuspFunction 1 ⇑e4Level3MF) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero e4Level3MF one_pos h1
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map]
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique
    (c := fun m ↦ algebraMap ℚ ℂ (e4_3SeriesQ.coeff m)) one_pos hau (fun τ ↦ ?_) n
  rw [e4Level3MF, TauCeti.ModularForm.levelRaise_apply]
  have hper4 : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 := by
    refine periodic_one_of_slash_T (k := 4) ?_
    rw [detSlash_mapGL]
    exact ModularForm.E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hbdd4 : UpperHalfPlane.IsBoundedAtImInfty (ModularForm.E₄ : ℍ → ℂ) :=
    OnePoint.isBoundedAt_infty_iff.mp
      (ModularForm.E₄.bdd_at_cusps' TauCeti.Subgroup.isCusp_infty_of_finiteRelIndex)
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos hper4 ModularForm.E₄.holo' hbdd4
    (TauCeti.scaleGL 3 • τ)
  have hq3 : Function.Periodic.qParam 1 ((TauCeti.scaleGL 3 • τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ 3 := by
    have h3τ : ((TauCeti.scaleGL 3 • τ : ℍ) : ℂ) = 3 * (τ : ℂ) := by simp
    rw [Function.Periodic.qParam, h3τ, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hq3] at hsum
  have hinj : Function.Injective (fun m : ℕ ↦ 3 * m) := fun m₁ m₂ h ↦ by
    dsimp at h; omega
  refine (hinj.hasSum_iff ?_).mp (hsum.congr_fun fun m ↦ ?_)
  · intro m hm
    have hm3 : ¬ 3 ∣ m := fun h ↦ hm ⟨m / 3, Nat.mul_div_cancel' h⟩
    have hm0 : m ≠ 0 := fun h ↦ hm3 (h ▸ dvd_zero 3)
    simp [e4_3SeriesQ_coeff, hm0, hm3]
  · dsimp only [Function.comp_apply]
    symm
    rw [← pow_mul, e4_3SeriesQ_coeff]
    by_cases hm0 : m = 0
    · subst hm0; simp [qExpansion_E4_coeff_zero]
    · have hm30 : 3 * m ≠ 0 := by omega
      have hdvd : 3 ∣ 3 * m := ⟨m, rfl⟩
      simp [hm30, hdvd, TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hm0,
        Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

/-- Ramanujan differential identity `D E_2(q) = (1/12)(E_2(q)^2 - E_4(q))`. -/
theorem psD_e2_1SeriesQ :
    psD e2_1SeriesQ = (1 / 12 : ℚ) • (e2_1SeriesQ ^ 2 - e4_1SeriesQ) := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  have he2C : qExpansion 1 EisensteinSeries.E2 = e2_1SeriesQ.map (algebraMap ℚ ℂ) := by
    ext n
    rw [ModularForm.qExpansion_E2_coeff, PowerSeries.coeff_map, coeff_e2_1SeriesQ]
    split_ifs <;> simp
  have he4C : qExpansion 1 ModularForm.E₄ = e4_1SeriesQ.map (algebraMap ℚ ℂ) := by
    ext n
    rw [PowerSeries.coeff_map, coeff_e4_1SeriesQ]
    by_cases hn0 : n = 0
    · subst hn0; simp [qExpansion_E4_coeff_zero]
    · simp [hn0, TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn0]
  have hper : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) 1 :=
    EisensteinSeries.E2_periodic
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty EisensteinSeries.E2 := by
    simpa using TauCeti.EisensteinSeries.isBoundedAtImInfty_E2_slash 1
  have ha2 : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper _root_.E2_mdifferentiable hbdd
  have hper2 : Function.Periodic ((EisensteinSeries.E2 ^ 2) ∘ ofComplex) 1 := fun z ↦ by
    simp only [Function.comp_apply, Pi.pow_apply]
    have hpz := hper z
    simp only [Function.comp_apply] at hpz
    rw [hpz]
  have hbdd2 : UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.E2 ^ 2) := by
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hbdd ⊢
    obtain ⟨C, A, hCA⟩ := hbdd
    exact ⟨max C 0 ^ 2, A, fun τ hτ ↦ by
      calc ‖(EisensteinSeries.E2 ^ 2) τ‖ = ‖EisensteinSeries.E2 τ‖ ^ 2 := by simp
        _ ≤ (max C 0) ^ 2 := by gcongr; exact (hCA τ hτ).trans (le_max_left _ _)⟩
  have ha2sq : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 ^ 2)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper2
      (_root_.E2_mdifferentiable.pow 2) hbdd2
  have hper4 : Function.Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 := by
    refine periodic_one_of_slash_T (k := 4) ?_
    rw [detSlash_mapGL]
    exact ModularForm.E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hbdd4 : UpperHalfPlane.IsBoundedAtImInfty (ModularForm.E₄ : ℍ → ℂ) :=
    OnePoint.isBoundedAt_infty_iff.mp
      (ModularForm.E₄.bdd_at_cusps' TauCeti.Subgroup.isCusp_infty_of_finiteRelIndex)
  have ha4 : AnalyticAt ℂ (cuspFunction 1 ⇑ModularForm.E₄) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero e4Level1MF one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 3)
  have hper_sub : Function.Periodic ((EisensteinSeries.E2 ^ 2 - ⇑ModularForm.E₄) ∘ ofComplex) 1 :=
    fun z ↦ by
      simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply]
      have hp2 := hper z; have hp4 := hper4 z
      simp only [Function.comp_apply] at hp2 hp4
      rw [hp2, hp4]
  have hbdd_sub :
      UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.E2 ^ 2 - ⇑ModularForm.E₄) := by
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hbdd2 hbdd4 ⊢
    obtain ⟨C2, A2, h2⟩ := hbdd2
    obtain ⟨C4, A4, h4⟩ := hbdd4
    exact ⟨C2 + C4, max A2 A4, fun τ hτ ↦ (norm_sub_le _ _).trans
      (add_le_add (h2 τ ((le_max_left _ _).trans hτ)) (h4 τ ((le_max_right _ _).trans hτ)))⟩
  have ha_sub : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 ^ 2 - ⇑ModularForm.E₄)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper_sub
      ((_root_.E2_mdifferentiable.pow 2).sub ModularForm.E₄.holo') hbdd_sub
  have hD := congrArg (qExpansion 1) Derivative.normalizedDerivOfComplex_E₂
  rw [ModularForm.qExpansion_normalizedDerivOfComplex hper _root_.E2_mdifferentiable hbdd,
    he2C] at hD
  have hR : qExpansion 1 ((12⁻¹ : ℂ) • (EisensteinSeries.E2 ^ 2 - ⇑ModularForm.E₄)) =
      ((1 / 12 : ℚ) • (e2_1SeriesQ ^ 2 - e4_1SeriesQ)).map (algebraMap ℚ ℂ) := by
    rw [UpperHalfPlane.qExpansion_smul ha_sub (12⁻¹ : ℂ),
      UpperHalfPlane.qExpansion_sub ha2sq ha4,
      TauCeti.UpperHalfPlane.qExpansion_pow ha2 2, he2C, he4C,
      ← map_pow (PowerSeries.map (algebraMap ℚ ℂ)),
      ← map_sub (PowerSeries.map (algebraMap ℚ ℂ))]
    ext n
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, map_mul, eq_ratCast]
    push_cast; ring
  rw [hR] at hD
  convert hD using 1
  ext n; simp [psD]

private theorem psD_subst_X_cube (f : PowerSeries ℚ) :
    psD (f.subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) =
      (3 : ℚ) • ((psD f).subst (PowerSeries.X ^ 3 : PowerSeries ℚ)) := by
  ext n
  simp only [coeff_psD, PowerSeries.coeff_smul,
    PowerSeries.coeff_subst_X_pow (by decide : 3 ≠ 0), Algebra.algebraMap_self,
    RingHom.id_apply, smul_eq_mul]
  split_ifs with h3
  · obtain ⟨m, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    push_cast; ring
  · ring

/-- Ramanujan differential identity `D E_2(q^3) = (1/4)(E_2(q^3)^2 - E_4(q^3))`. -/
theorem psD_e2_3SeriesQ :
    psD e2_3SeriesQ = (1 / 4 : ℚ) • (e2_3SeriesQ ^ 2 - e4_3SeriesQ) := by
  have hx3 : HasSubst (PowerSeries.X ^ 3 : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow (by decide : 3 ≠ 0)
  rw [e2_3SeriesQ, psD_subst_X_cube, psD_e2_1SeriesQ, PowerSeries.subst_smul hx3,
    PowerSeries.subst_sub hx3, PowerSeries.subst_pow hx3, ← e2_3SeriesQ, ← e4_3SeriesQ]
  ext n; simp; ring

end Papers.arxiv_2606_15462
