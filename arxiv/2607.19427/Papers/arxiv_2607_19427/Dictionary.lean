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
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2607_19427.Defs

import PaperLib.NumberTheory.ModularForms.EtaPartition
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Level-Two Modular Dictionary, Hypergeometric Identity, Collapses, and Fricke Data

Formalization of Section 2 of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM
theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.19427».normalizedDeriv_tFun`, `DSeries_tSeriesInt`: the differential identity
  `D t = t J` on `ℍ` and in `ℤ⟦q⟧`.
* `Papers.«arxiv-2607.19427».JMod_sq_eq`, `E4Level2_eq`, `E6Level2_eq`: Sturm-bound modular-form
  identities `J² = H⁴(1 + 64 t)`, `E₄ = H⁴(1 + 256 t)`, and `E₆ = T(1 - 512 t)` on `Γ₀(2)`.
* `Papers.«arxiv-2607.19427».HSeriesRat_eq_hypergeometric`, `HFun_eq_hypergeometric_atImInfty`:
  the Gauss hypergeometric identity `H = ₂F₁(1/4, 1/4; 1; -64 t)` formally and near `i∞`.
* `Papers.«arxiv-2607.19427».C4Fun_eq_collapse`, `C6aFun_eq_collapse`, `C6bFun_eq_collapse`,
  `C4SeriesInt`, `C6aSeriesInt`, `C6bSeriesInt`: simultaneous collapse formulas and `ℤ⟦q⟧`
  integrality of `C₄`, `C₆ₐ`, and `C₆_b`.
* `Papers.«arxiv-2607.19427».frickeSlash_zero_tFun`, `frickeSlash_one_HFun`, `frickeSlash_two_JFun`,
  `uFun_fricke`, `frickeSlash_six_TcalFun`: determinant-normalized Fricke involution formulas.

## Source correspondence

* Proposition 2.1 (`\label{prop:dictionary}`, `\label{eq:Dt}`, `\label{eq:J2}`, `\label{eq:E4}`,
  `\label{eq:E6}`, `\label{eq:Hhyper}`): `normalizedDeriv_tFun`, `DSeries_tSeriesInt`,
  `JMod_sq_eq`, `JFun_sq`, `JSeriesInt_sq`, `E4Level2_eq`, `E4_eq_H4_mul_t`, `E4SeriesInt_eq`,
  `E6Level2_eq`, `E6_eq_Tcal_mul_t`, `E6SeriesInt_eq`, `HSeriesRat_eq_hypergeometric`,
  `qExpansion_HFun_eq_hypergeometricSeries`, `cuspFunction_HFun_eventuallyEq_hypergeometric`,
  `HFun_eq_hypergeometric_atImInfty`.
* Corollary 2.2 (`\label{cor:collapse}`, `\label{eq:C4collapse}`, `\label{eq:C6acollapse}`,
  `\label{eq:C6bcollapse}`): `C4Fun_eq_collapse`, `C6aFun_eq_collapse`, `C6bFun_eq_collapse`,
  `qExpansion_C4Fun_eq_map`, `qExpansion_C6aFun_eq_map`, `qExpansion_C6bFun_eq_map`,
  `c4Coeff_mem_int`, `c6aCoeff_mem_int`, `c6bCoeff_mem_int`.
* Fricke data (`\label{eq:fricke}`, `\label{eq:uTfricke}`): `frickeSlash_zero_tFun`,
  `frickeSlash_one_HFun`, `frickeSlash_four_H4Fun`, `frickeSlash_two_JFun`, `uFun_fricke`,
  `frickeSlash_six_TcalFun`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Function Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma CongruenceSubgroup Manifold MatrixGroups ModularForm
open scoped Pointwise Real

public noncomputable section

/-! ### 1. Differential Identity `D t = t J` and Sturm-Bound Relations -/

private lemma hasDerivAt_eta_coe (τ : ℍ) : HasDerivAt ModularForm.eta
    ((Real.pi * I / 12) * EisensteinSeries.E2 τ * ModularForm.eta (τ : ℂ)) (τ : ℂ) := by
  have hlog := ModularForm.logDeriv_eta_eq_E2 τ
  rw [logDeriv_apply, div_eq_iff (eta_ne_zero τ)] at hlog
  exact hlog ▸ (differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos).hasDerivAt

private lemma hasDerivAt_eta_two_mul (τ : ℍ) :
    HasDerivAt (fun w : ℂ ↦ ModularForm.eta (2 * w)) (2 * ((Real.pi * I / 12) *
      EisensteinSeries.E2 (scaleTwo τ) * ModularForm.eta (2 * (τ : ℂ)))) (τ : ℂ) := by
  have h1 := hasDerivAt_eta_coe (scaleTwo τ); rw [coe_scaleTwo] at h1
  simpa [comp_def, mul_assoc, mul_left_comm, mul_comm] using
    h1.comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_mul 2)

private lemma deriv_comp_ofComplex_eq {f : ℍ → ℂ} (τ : ℍ) {g : ℂ → ℂ} {d : ℂ}
    (heq : ∀ w : ℂ, 0 < w.im → f (ofComplex w) = g w) (hg : HasDerivAt g d (τ : ℂ)) :
    Derivative.normalizedDerivOfComplex f τ = (2 * Real.pi * I)⁻¹ * d := by
  have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] g :=
    eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos) heq
  rw [Derivative.normalizedDerivOfComplex, (hg.congr_of_eventuallyEq hev).deriv]

/-- Differential equation `D t = t J` on the upper half-plane. -/
theorem normalizedDeriv_tFun :
    Derivative.normalizedDerivOfComplex tFun = fun τ ↦ tFun τ * JFun τ := by
  ext τ
  have hq : HasDerivAt (fun w : ℂ ↦ ModularForm.eta (2 * w) / ModularForm.eta w) ((Real.pi *
      I / 12) * JFun τ * (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ))) (τ : ℂ) := by
    refine ((hasDerivAt_eta_two_mul τ).div (hasDerivAt_eta_coe τ) (eta_ne_zero τ)).congr_deriv ?_
    rw [JFun_def]; field_simp [eta_ne_zero τ]
  have hpow := (hq.pow 24).congr_deriv (show 24 *
      (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ)) ^ 23 *
      ((Real.pi * I / 12) * JFun τ * (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ))) =
      (2 * Real.pi * I) * (tFun τ * JFun τ) by rw [tFun_def]; ring)
  rw [deriv_comp_ofComplex_eq τ (fun w hw ↦ by simp [tFun_def, ofComplex_apply_of_im_pos hw]) hpow]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma isBoundedAtImInfty_of_analyticAt_cuspFunction {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) 1) (hfan : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    IsBoundedAtImInfty f :=
  ((hfan.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    fun τ ↦ eq_cuspFunction τ one_ne_zero hfper).isBigO_one ℝ

private lemma DSeries_eq_X_mul_derivative {R : Type*} [CommRing R] (f : PowerSeries R) :
    DSeries f = PowerSeries.X * PowerSeries.derivative f := by
  ext n; rcases n with _ | m
  · simp
  · rw [coeff_DSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma intSeries_eq_of_map {A B : PowerSeries ℤ}
    (h : A.map (Int.castRingHom ℂ) = B.map (Int.castRingHom ℂ)) : A = B := by
  ext n; simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) h

private lemma transfer_DSeries_int {f : ℍ → ℂ} {P Q : PowerSeries ℤ}
    (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    (hP : qExpansion 1 f = P.map (Int.castRingHom ℂ))
    (hQ : qExpansion 1 (Derivative.normalizedDerivOfComplex f) = Q.map (Int.castRingHom ℂ)) :
    DSeries P = Q := by
  have hq := ModularForm.qExpansion_normalizedDerivOfComplex hfper hfhol hfbdd
  rw [hQ, hP, ← DSeries_eq_X_mul_derivative, DSeries_map] at hq
  exact intSeries_eq_of_map hq.symm

/-- Formal differential identity `D t = t J` in `ℤ⟦q⟧`. -/
theorem DSeries_tSeriesInt : DSeries tSeriesInt = tSeriesInt * JSeriesInt := by
  refine transfer_DSeries_int periodic_tFun mdifferentiable_tFun
    (isBoundedAtImInfty_of_analyticAt_cuspFunction periodic_tFun analyticAt_cuspFunction_tFun)
    qExpansion_tFun_eq_map ?_
  rw [normalizedDeriv_tFun, show (fun τ ↦ tFun τ * JFun τ) = tFun * ⇑JMod from funext fun τ ↦ by
      simp [JMod_apply],
    qExpansion_mul analyticAt_cuspFunction_tFun (ModularFormClass.analyticAt_cuspFunction_zero JMod
      one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)),
    qExpansion_tFun_eq_map, qExpansion_JMod_eq_map, ← map_mul]

private lemma coeff_mul_zero_one {R : Type*} [CommRing R] (f g : PowerSeries R) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 ∧
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 :=
  ⟨by simp [PowerSeries.coeff_mul], by simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]⟩

private lemma qExpansion_H4_add_smul (c : ℂ) :
    qExpansion 1 ⇑(H4Mod + c • H4tMod) = qExpansion 1 H4Mod + c • qExpansion 1 H4tMod := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero H4Mod one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hb := ModularFormClass.analyticAt_cuspFunction_zero H4tMod one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hbc : AnalyticAt ℂ (cuspFunction 1 (c • ⇑H4tMod)) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hb.continuousAt]; exact hb.const_smul (c := c)
  rw [FunLike.coe_add, FunLike.coe_smul, qExpansion_add ha hbc, qExpansion_smul hb]

private lemma qExpansion_H4_add_smul_int (c : ℤ) :
    qExpansion 1 ⇑(H4Mod + (c : ℂ) • H4tMod) =
      (HSeriesInt ^ 4 * (1 + (c : PowerSeries ℤ) * tSeriesInt)).map (Int.castRingHom ℂ) := by
  rw [qExpansion_H4_add_smul, qExpansion_H4tMod_eq, qExpansion_H4Mod_eq, qExpansion_HFun_eq_map,
    qExpansion_tFun_eq_map]
  have hc : (c : ℂ) • (HSeriesInt.map (Int.castRingHom ℂ) ^ 4 *
      tSeriesInt.map (Int.castRingHom ℂ)) =
      ((c : PowerSeries ℤ) * (HSeriesInt ^ 4 * tSeriesInt)).map (Int.castRingHom ℂ) := by
    rw [← zsmul_eq_mul, ← map_pow, ← map_mul]; ext n; simp
  rw [hc, ← map_pow, ← map_add]; congr 1; ring

/-- Modular-form identity `J² = H⁴ (1 + 64 t)` on `Γ₀(2)`. -/
theorem JMod_sq_eq :
    ModularForm.mcast (by decide : (2 + 2 : ℤ) = 4) (JMod.mul JMod) =
      H4Mod + (64 : ℂ) • H4tMod := by
  refine sturm_bound_Gamma0_two fun i hi ↦ ?_
  have h1 : qExpansion 1 (ModularForm.mcast (by decide : (2 + 2 : ℤ) = 4) (JMod.mul JMod)) =
      qExpansion 1 JMod * qExpansion 1 JMod := by
    rw [ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)]
  have hJ := coeff_mul_zero_one (qExpansion 1 JMod) (qExpansion 1 JMod)
  rw [h1, qExpansion_H4_add_smul, map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [hJ.1, qExpansion_JMod_coeff_zero, qExpansion_H4Mod_coeff_zero, qExpansion_H4tMod_coeff_zero]
    norm_num
  · rw [hJ.2, qExpansion_JMod_coeff_zero, qExpansion_JMod_coeff_one, qExpansion_H4Mod_coeff_one,
      qExpansion_H4tMod_coeff_one]; norm_num

/-- Pointwise identity `J(τ)² = H(τ)⁴ (1 + 64 t(τ))` for all `τ : ℍ`. -/
theorem JFun_sq (τ : ℍ) : JFun τ ^ 2 = HFun τ ^ 4 * (1 + 64 * tFun τ) := by
  have h := congrArg (fun f : ModularForm Γ₀2 4 ↦ f τ) JMod_sq_eq
  rw [ModularForm.mcast_apply, ModularForm.coe_mul, Pi.mul_apply, add_apply, smul_apply,
    smul_eq_mul, JMod_apply, H4Mod_apply, H4tMod_apply] at h; linear_combination h

/-- Formal power-series identity `J² = H⁴ (1 + 64 t)` in `ℤ⟦q⟧`. -/
theorem JSeriesInt_sq : JSeriesInt ^ 2 = HSeriesInt ^ 4 * (1 + 64 * tSeriesInt) := by
  have h := congrArg (fun f : ModularForm Γ₀2 4 ↦ qExpansion 1 f) JMod_sq_eq
  rw [ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    qExpansion_JMod_eq_map, ← map_mul, ← sq, show (64 : ℂ) = ((64 : ℤ) : ℂ) from rfl,
    qExpansion_H4_add_smul_int 64] at h
  exact (intSeries_eq_of_map h).trans (by norm_num)

private lemma qExpansion_E4_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩
private lemma qExpansion_E4_coeff_one : (qExpansion 1 E₄).coeff 1 = 240 := by
  simpa [ArithmeticFunction.sigma_apply] using
    TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero one_ne_zero
private lemma qExpansion_E6_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨3, rfl⟩
private lemma qExpansion_E6_coeff_one : (qExpansion 1 E₆).coeff 1 = -504 := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

/-- Integral formal power series `E₄(q) = 1 + 240 ∑_{n ≥ 1} σ₃(n) qⁿ ∈ ℤ⟦q⟧`. -/
@[expose] def E4SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℤ)

theorem E4SeriesInt_def :
    E4SeriesInt = PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℤ) := rfl

/-- Integral formal power series `E₆(q) = 1 - 504 ∑_{n ≥ 1} σ₅(n) qⁿ ∈ ℤ⟦q⟧`. -/
@[expose] def E6SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -504 * (σ 5 n : ℤ)

theorem E6SeriesInt_def :
    E6SeriesInt = PowerSeries.mk fun n ↦ if n = 0 then 1 else -504 * (σ 5 n : ℤ) := rfl

/-- The `q`-expansion of `E₄` is the image of `E4SeriesInt` in `ℂ⟦q⟧`. -/
theorem qExpansion_E4_eq_map : qExpansion 1 E₄ = E4SeriesInt.map (Int.castRingHom ℂ) := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq]
  congr 1; ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [E4SeriesInt, *]

/-- The `q`-expansion of `E₆` is the image of `E6SeriesInt` in `ℂ⟦q⟧`. -/
theorem qExpansion_E6_eq_map : qExpansion 1 E₆ = E6SeriesInt.map (Int.castRingHom ℂ) := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq]
  congr 1; ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [E6SeriesInt, *]

/-- Modular-form identity `E₄ = H⁴ (1 + 256 t)` on `Γ₀(2)`. -/
theorem E4Level2_eq : E4Level2 = H4Mod + (256 : ℂ) • H4tMod := by
  refine sturm_bound_Gamma0_two fun i hi ↦ ?_
  rw [qExpansion_E4Level2, qExpansion_H4_add_smul, map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [qExpansion_E4_coeff_zero, qExpansion_H4Mod_coeff_zero, qExpansion_H4tMod_coeff_zero]
    norm_num
  · rw [qExpansion_E4_coeff_one, qExpansion_H4Mod_coeff_one, qExpansion_H4tMod_coeff_one]; norm_num

/-- Pointwise identity `E₄(τ) = H(τ)⁴ (1 + 256 t(τ))` for all `τ : ℍ`. -/
theorem E4_eq_H4_mul_t (τ : ℍ) : E₄ τ = HFun τ ^ 4 * (1 + 256 * tFun τ) := by
  have h := congrArg (fun f : ModularForm Γ₀2 4 ↦ f τ) E4Level2_eq
  rw [E4Level2_apply, add_apply, smul_apply, smul_eq_mul, H4Mod_apply, H4tMod_apply] at h
  linear_combination h

/-- Formal power-series identity `E₄ = H⁴ (1 + 256 t)` in `ℤ⟦q⟧`. -/
theorem E4SeriesInt_eq : E4SeriesInt = HSeriesInt ^ 4 * (1 + 256 * tSeriesInt) := by
  have h := congrArg (fun f : ModularForm Γ₀2 4 ↦ qExpansion 1 f) E4Level2_eq
  rw [qExpansion_E4Level2, qExpansion_E4_eq_map, show (256 : ℂ) = ((256 : ℤ) : ℂ) from rfl,
    qExpansion_H4_add_smul_int 256] at h
  exact (intSeries_eq_of_map h).trans (by norm_num)

private lemma qExpansion_Tcal_sub_smul (c : ℂ) :
    qExpansion 1 ⇑(TcalMod - c • (ModularForm.mcast (by decide : (4 + 2 : ℤ) = 6)
      (H4tMod.mul JMod) : ModularForm Γ₀2 6)) =
      qExpansion 1 TcalMod - c • (qExpansion 1 H4tMod * qExpansion 1 JMod) := by
  let P : ModularForm Γ₀2 6 := ModularForm.mcast (by decide : (4 + 2 : ℤ) = 6) (H4tMod.mul JMod)
  have hT := ModularFormClass.analyticAt_cuspFunction_zero TcalMod one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hP := ModularFormClass.analyticAt_cuspFunction_zero P one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hPc : AnalyticAt ℂ (cuspFunction 1 (c • ⇑P)) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hP.continuousAt]; exact hP.const_smul (c := c)
  rw [FunLike.coe_sub, FunLike.coe_smul, qExpansion_sub hT hPc, qExpansion_smul hP,
    ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)]

/-- Modular-form identity `E₆ = T - 512 H⁴ t J` on `Γ₀(2)`. -/
theorem E6Level2_eq : E6Level2 = TcalMod -
    (512 : ℂ) • ModularForm.mcast (by decide : (4 + 2 : ℤ) = 6) (H4tMod.mul JMod) := by
  refine sturm_bound_Gamma0_two fun i hi ↦ ?_
  have hT : qExpansion 1 TcalMod = qExpansion 1 H4Mod * qExpansion 1 JMod := by
    rw [qExpansion_TcalMod_eq_map, TcalSeriesInt_def, map_mul, map_pow, ← qExpansion_HFun_eq_map,
      ← qExpansion_H4Mod_eq, ← qExpansion_JMod_eq_map]
  have hmT := coeff_mul_zero_one (qExpansion 1 H4Mod) (qExpansion 1 JMod)
  have hmP := coeff_mul_zero_one (qExpansion 1 H4tMod) (qExpansion 1 JMod)
  rw [qExpansion_E6Level2, qExpansion_Tcal_sub_smul, hT, map_sub, PowerSeries.coeff_smul,
    smul_eq_mul]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [hmT.1, hmP.1, qExpansion_E6_coeff_zero, qExpansion_JMod_coeff_zero,
      qExpansion_H4Mod_coeff_zero, qExpansion_H4tMod_coeff_zero]; norm_num
  · rw [hmT.2, hmP.2, qExpansion_E6_coeff_one, qExpansion_JMod_coeff_zero,
      qExpansion_JMod_coeff_one, qExpansion_H4Mod_coeff_zero, qExpansion_H4Mod_coeff_one,
      qExpansion_H4tMod_coeff_zero, qExpansion_H4tMod_coeff_one]; norm_num

/-- Pointwise identity `E₆(τ) = T(τ) (1 - 512 t(τ))` for all `τ : ℍ`. -/
theorem E6_eq_Tcal_mul_t (τ : ℍ) : E₆ τ = TcalFun τ * (1 - 512 * tFun τ) := by
  have h := congrArg (fun f : ModularForm Γ₀2 6 ↦ f τ) E6Level2_eq
  rw [E6Level2_apply, sub_apply, smul_apply, smul_eq_mul, ModularForm.mcast_apply,
    ModularForm.coe_mul, Pi.mul_apply, TcalMod_apply, H4tMod_apply, JMod_apply] at h
  rw [h, TcalFun_def]; ring

/-- Formal power-series identity `E₆ = T (1 - 512 t)` in `ℤ⟦q⟧`. -/
theorem E6SeriesInt_eq : E6SeriesInt = TcalSeriesInt * (1 - 512 * tSeriesInt) := by
  have h := congrArg (fun f : ModularForm Γ₀2 6 ↦ qExpansion 1 f) E6Level2_eq
  rw [qExpansion_E6Level2, qExpansion_E6_eq_map, qExpansion_Tcal_sub_smul (512 : ℂ),
    qExpansion_TcalMod_eq_map, qExpansion_H4tMod_eq, qExpansion_H4Mod_eq, qExpansion_HFun_eq_map,
    qExpansion_tFun_eq_map, qExpansion_JMod_eq_map] at h
  have hsm : ((512 : ℂ) • ((HSeriesInt.map (Int.castRingHom ℂ) ^ 4 *
      tSeriesInt.map (Int.castRingHom ℂ)) * JSeriesInt.map (Int.castRingHom ℂ))) =
      ((512 : PowerSeries ℤ) * (HSeriesInt ^ 4 * tSeriesInt * JSeriesInt)).map
        (Int.castRingHom ℂ) := by
    rw [map_mul, map_ofNat, ← map_pow, ← map_mul, ← map_mul]
    ext n; simp [PowerSeries.coeff_ofNat_mul]
  rw [hsm, ← map_sub] at h
  refine (intSeries_eq_of_map h).trans ?_
  rw [TcalSeriesInt_def]; ring

/-- Level-raised `E₄` identity `E₄(2τ) = H(τ)⁴ (1 + 16 t(τ))` for all `τ : ℍ`. -/
theorem E4_scaleTwo_eq (τ : ℍ) : E₄ (scaleTwo τ) = HFun τ ^ 4 * (1 + 16 * tFun τ) := by
  have hSL : (CongruenceSubgroup.Gamma0 1).map (mapGL ℝ) = 𝒮ℒ := by
    rw [CongruenceSubgroup.Gamma0_one_top, ← MonoidHom.range_eq_map]
  have h1SL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr ⟨ModularGroup.T, by
      simpa using TauCeti.ModularGroup.mapGL_T_pow_eq_upperRightHom (S := ℝ) 1⟩
  have hle : Γ₀2 ≤ ConjAct.toConjAct (TauCeti.scaleGL 2)⁻¹ • 𝒮ℒ := hSL ▸
    TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := 2) (N := 2) dvd_rfl
  let E4_2 : ModularForm Γ₀2 4 := TauCeti.ModularForm.levelRaise 2 hle E₄
  have heq : E4_2 = H4Mod + (16 : ℂ) • H4tMod := by
    refine sturm_bound_Gamma0_two fun i hi ↦ ?_
    rw [TauCeti.ModularForm.qExpansion_levelRaise h1SL hle E₄, qExpansion_H4_add_smul, map_add,
      PowerSeries.coeff_smul, smul_eq_mul]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show (0 : ℕ) = 2 * 0 from rfl, PowerSeries.coeff_expand_mul 2 two_ne_zero,
        qExpansion_E4_coeff_zero, qExpansion_H4Mod_coeff_zero, qExpansion_H4tMod_coeff_zero]
      norm_num
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by decide),
        qExpansion_H4Mod_coeff_one, qExpansion_H4tMod_coeff_one]
      norm_num
  have hτ := congrArg (fun f : ModularForm Γ₀2 4 ↦ f τ) heq
  rw [TauCeti.ModularForm.levelRaise_apply, add_apply, smul_apply, smul_eq_mul, H4Mod_apply,
    H4tMod_apply] at hτ
  rw [scaleTwo_def, hτ]; ring

/-! ### 2. Picard–Fuchs ODE and Hypergeometric Identity for `H` -/

private def LFun (τ : ℍ) : ℂ := (EisensteinSeries.E2 τ - EisensteinSeries.E2 (scaleTwo τ)) / 6

private lemma LFun_eq_E2_sub_JMod : LFun = (12 : ℂ)⁻¹ • (EisensteinSeries.E2 - ⇑JMod) := by
  ext τ; simp [LFun, JMod_apply, JFun_def]; ring

private lemma normalizedDerivOfComplex_comp_scaleTwo {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex (fun z ↦ f (scaleTwo z)) τ =
      2 * Derivative.normalizedDerivOfComplex f (scaleTwo τ) := by
  have hd : HasDerivAt (f ∘ ofComplex) (deriv (f ∘ ofComplex) ((scaleTwo τ : ℍ) : ℂ))
      (2 * (τ : ℂ)) := by
    rw [← coe_scaleTwo]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hf (scaleTwo τ))).hasDerivAt
  have h2 := hd.comp (τ : ℂ) ((hasDerivAt_id (τ : ℂ)).const_mul 2)
  rw [deriv_comp_ofComplex_eq τ (fun w hw ↦ by
    have h2im : 0 < (2 * w).im := by simpa using mul_pos two_pos hw
    dsimp only [comp_apply]; congr 1; apply UpperHalfPlane.ext
    simp [coe_scaleTwo, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos h2im]) h2,
    Derivative.normalizedDerivOfComplex, coe_scaleTwo]; ring

private lemma mdifferentiable_LFun : MDiff LFun := by
  rw [LFun_eq_E2_sub_JMod]; exact (E2_mdifferentiable.sub JMod.holo').const_smul _
private lemma periodic_LFun : Periodic (LFun ∘ ofComplex) 1 := by
  rw [LFun_eq_E2_sub_JMod]; intro z
  have h1 := EisensteinSeries.E2_periodic z; have h2 := periodic_JFun z
  simp only [comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, JMod_apply] at h1 h2 ⊢
  rw [h1, h2]
private lemma isBoundedAtImInfty_LFun : IsBoundedAtImInfty LFun := by
  rw [LFun_eq_E2_sub_JMod]; exact (EisensteinSeries.isBoundedAtImInfty_E2.sub
    (ModularFormClass.bdd_at_infty JMod)).const_smul_left _

private lemma normalizedDeriv_HFun (τ : ℍ) :
    Derivative.normalizedDerivOfComplex HFun τ = HFun τ * LFun τ := by
  have hq : HasDerivAt (fun w : ℂ ↦ ModularForm.eta w ^ 4 / ModularForm.eta (2 * w) ^ 2)
      ((2 * Real.pi * I) * (HFun τ * LFun τ)) (τ : ℂ) := by
    refine (((hasDerivAt_eta_coe τ).pow 4).div ((hasDerivAt_eta_two_mul τ).pow 2)
      (pow_ne_zero 2 (eta_two_mul_ne_zero τ))).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
    rw [HFun_def, LFun]; field_simp [eta_ne_zero τ, eta_two_mul_ne_zero τ]; ring
  rw [deriv_comp_ofComplex_eq τ (fun w hw ↦ by simp [HFun_def, ofComplex_apply_of_im_pos hw]) hq]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma normalizedDeriv_LFun (τ : ℍ) :
    Derivative.normalizedDerivOfComplex LFun τ - LFun τ ^ 2 = -4 * HFun τ ^ 4 * tFun τ := by
  have hE1 : Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
      (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12 := by
    simpa [div_eq_inv_mul] using congrFun Derivative.normalizedDerivOfComplex_E₂ τ
  have hE2 : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∘ scaleTwo) τ =
      (EisensteinSeries.E2 (scaleTwo τ) ^ 2 - E₄ (scaleTwo τ)) / 6 := by
    change Derivative.normalizedDerivOfComplex (fun z ↦ EisensteinSeries.E2 (scaleTwo z)) τ = _
    rw [normalizedDerivOfComplex_comp_scaleTwo E2_mdifferentiable τ]
    have h := congrFun Derivative.normalizedDerivOfComplex_E₂ (scaleTwo τ)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.pow_apply] at h; rw [h]; ring
  have hfun : LFun = (6 : ℂ)⁻¹ • (EisensteinSeries.E2 - EisensteinSeries.E2 ∘ scaleTwo) :=
    funext fun z ↦ by simp [LFun, div_eq_inv_mul]
  have hDL : Derivative.normalizedDerivOfComplex LFun τ =
      (Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ -
        Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∘ scaleTwo) τ) / 6 := by
    rw [hfun, Derivative.normalizedDerivOfComplex_smul _ _
      (E2_mdifferentiable.sub (E2_mdifferentiable.comp mdifferentiable_scaleTwo)),
      Derivative.normalizedDerivOfComplex_sub _ _ E2_mdifferentiable
        (E2_mdifferentiable.comp mdifferentiable_scaleTwo)]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hDL, hE1, hE2, LFun]
  have hJ := JFun_sq τ; have h4 := E4_eq_H4_mul_t τ; have h4s := E4_scaleTwo_eq τ
  rw [JFun_def] at hJ; linear_combination (-hJ - h4 + 2 * h4s) / 72

/-- Formal hypergeometric series `₂F₁(1/4, 1/4; 1; X) ∈ ℚ⟦X⟧`. -/
@[expose] def hypergeometricQuarterSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ordinaryHypergeometricCoefficient (1 / 4 : ℚ) (1 / 4) 1 n

theorem hypergeometricQuarterSeries_def : hypergeometricQuarterSeries =
    PowerSeries.mk fun n ↦ ordinaryHypergeometricCoefficient (1 / 4 : ℚ) (1 / 4) 1 n := rfl

/-- Coefficient formula for `hypergeometricQuarterSeries`. -/
@[simp] theorem coeff_hypergeometricQuarterSeries (n : ℕ) :
    hypergeometricQuarterSeries.coeff n =
      ordinaryHypergeometricCoefficient (1 / 4 : ℚ) (1 / 4) 1 n := by
  rw [hypergeometricQuarterSeries, PowerSeries.coeff_mk]

private lemma hypergeometricQuarterSeries_ode :
    (PowerSeries.X - PowerSeries.X ^ 2) *
        PowerSeries.derivative (PowerSeries.derivative hypergeometricQuarterSeries) +
      (1 - PowerSeries.C (3 / 2 : ℚ) * PowerSeries.X) *
        PowerSeries.derivative hypergeometricQuarterSeries -
      PowerSeries.C (1 / 16 : ℚ) * hypergeometricQuarterSeries = 0 := by
  ext n
  have hrec : ∀ k : ℕ, ((k : ℚ) + 1) ^ 2 * hypergeometricQuarterSeries.coeff (k + 1) =
      ((k : ℚ) + 1 / 4) ^ 2 * hypergeometricQuarterSeries.coeff k := fun k ↦ by
    simp only [coeff_hypergeometricQuarterSeries, ordinaryHypergeometricCoefficient,
      ascPochhammer_succ_eval, ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk1, hkf]; ring
  rw [sub_mul, sub_mul, one_mul, map_zero, map_sub, map_add, map_sub, map_sub,
    mul_assoc (PowerSeries.C (3 / 2 : ℚ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    show PowerSeries.X ^ 2 = PowerSeries.X * PowerSeries.X from sq _, mul_assoc]
  rcases n with _ | m
  · simp only [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative, sub_zero, zero_add,
      mul_zero]
    have h0 := hrec 0; push_cast at h0 ⊢; linear_combination h0
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_derivative]
    rcases m with _ | k
    · simp only [PowerSeries.coeff_zero_X_mul, sub_zero]
      have h1 := hrec 1; push_cast at h1 ⊢; linear_combination h1
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      have hk2 := hrec (k + 2); push_cast at hk2 ⊢; linear_combination hk2

private lemma DSeries_subst {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hg : PowerSeries.HasSubst g) :
    DSeries (f.subst g) = (PowerSeries.derivative f).subst g * DSeries g := by
  rw [DSeries_eq_X_mul_derivative, PowerSeries.derivative_subst hg,
    DSeries_eq_X_mul_derivative]; ring

private lemma powerSeries_ode_alg {R : Type*} [CommRing R]
    (F0 F1 F2 HQ JQ LQ tQ c32 c116 : R) (h32 : 2 * c32 = 3) (h116 : 16 * c116 = 1)
    (hJ : JQ ^ 2 = HQ ^ 4 * (1 + 64 * tQ))
    (hs : (-64 * tQ - (-64 * tQ) ^ 2) * F2 + (1 - c32 * (-64 * tQ)) * F1 - c116 * F0 = 0) :
    (F2 * (-64 * tQ * JQ) ^ 2 + F1 * (-64 * tQ * (JQ ^ 2 + 2 * JQ * LQ + 32 * HQ ^ 4 * tQ))) -
      2 * LQ * (F1 * (-64 * tQ * JQ)) + 4 * tQ * HQ ^ 4 * F0 = 0 := by
  linear_combination (-64 * tQ * HQ ^ 4) * hs + (F2 * (-64 * tQ) ^ 2 + F1 * (-64 * tQ)) * hJ +
    (2048 * tQ ^ 2 * HQ ^ 4 * F1) * h32 + (-4 * tQ * HQ ^ 4 * F0) * h116

/-- Formal `ℚ⟦q⟧` hypergeometric identity `H(q) = ₂F₁(1/4, 1/4; 1; -64 t(q))`. -/
theorem HSeriesRat_eq_hypergeometric :
    HSeriesInt.map (Int.castRingHom ℚ) =
      hypergeometricQuarterSeries.subst (-64 * tSeriesInt.map (Int.castRingHom ℚ)) := by
  let LSeriesInt : PowerSeries ℤ := PowerSeries.mk fun n ↦
    if n = 0 then 0 else -4 * ((σ 1 n : ℤ) - if 2 ∣ n then (σ 1 (n / 2) : ℤ) else 0)
  have hE2an : AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
    analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic E2_mdifferentiable
      EisensteinSeries.isBoundedAtImInfty_E2
  have hJan : AnalyticAt ℂ (cuspFunction 1 ⇑JMod) 0 := ModularFormClass.analyticAt_cuspFunction_zero
    JMod one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hqL : qExpansion 1 LFun = LSeriesInt.map (Int.castRingHom ℂ) := by
    have hsubE : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 - ⇑JMod)) 0 := by
      rw [UpperHalfPlane.cuspFunction_sub hE2an.continuousAt hJan.continuousAt]
      exact hE2an.sub hJan
    rw [LFun_eq_E2_sub_JMod, qExpansion_smul hsubE, qExpansion_sub hE2an hJan,
      ModularForm.qExpansion_E2, qExpansion_JMod_eq_map]
    ext n; rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeriesInt, -PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries, PowerSeries.coeff_map,
        coeff_JSeriesInt, ite_eq_right hn, smul_eq_mul, eq_intCast]
      simp [LSeriesInt, hn]; split_ifs <;> ring
  have ht_an := analyticAt_cuspFunction_tFun; have hh_an := analyticAt_cuspFunction_HFun
  have hl_an : AnalyticAt ℂ (cuspFunction 1 LFun) 0 :=
    analyticAt_cuspFunction_zero one_pos periodic_LFun mdifferentiable_LFun isBoundedAtImInfty_LFun
  have hDH_Z : DSeries HSeriesInt = HSeriesInt * LSeriesInt := by
    refine transfer_DSeries_int periodic_HFun mdifferentiable_HFun
      (isBoundedAtImInfty_of_analyticAt_cuspFunction periodic_HFun hh_an) qExpansion_HFun_eq_map ?_
    rw [show Derivative.normalizedDerivOfComplex HFun = HFun * LFun from
        funext normalizedDeriv_HFun,
      qExpansion_mul hh_an hl_an, qExpansion_HFun_eq_map, hqL, ← map_mul]
  have hDL_Z : DSeries LSeriesInt = LSeriesInt ^ 2 - 4 * HSeriesInt ^ 4 * tSeriesInt := by
    refine transfer_DSeries_int periodic_LFun mdifferentiable_LFun isBoundedAtImInfty_LFun hqL ?_
    have hfun : Derivative.normalizedDerivOfComplex LFun = LFun ^ 2 - (4 : ℂ) • (HFun ^ 4 * tFun) :=
      funext fun τ ↦ by have h := normalizedDeriv_LFun τ; simp only [Pi.sub_apply, Pi.pow_apply,
        Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; linear_combination h
    have hl2 : AnalyticAt ℂ (cuspFunction 1 (LFun ^ 2)) 0 := by
      rw [TauCeti.UpperHalfPlane.cuspFunction_pow hl_an.continuousAt 2]; exact hl_an.pow 2
    have hH4 : AnalyticAt ℂ (cuspFunction 1 (HFun ^ 4)) 0 := by
      rw [TauCeti.UpperHalfPlane.cuspFunction_pow hh_an.continuousAt 4]; exact hh_an.pow 4
    have hh4t : AnalyticAt ℂ (cuspFunction 1 (HFun ^ 4 * tFun)) 0 := by
      rw [UpperHalfPlane.cuspFunction_mul hH4.continuousAt ht_an.continuousAt]; exact hH4.mul ht_an
    have hh4ts : AnalyticAt ℂ (cuspFunction 1 ((4 : ℂ) • (HFun ^ 4 * tFun))) 0 := by
      rw [UpperHalfPlane.cuspFunction_smul hh4t.continuousAt]; exact hh4t.const_smul (c := (4 : ℂ))
    rw [hfun, qExpansion_sub hl2 hh4ts, TauCeti.UpperHalfPlane.qExpansion_pow hl_an 2,
      qExpansion_smul hh4t, qExpansion_mul hH4 ht_an, TauCeti.UpperHalfPlane.qExpansion_pow hh_an 4,
      hqL, qExpansion_HFun_eq_map, qExpansion_tFun_eq_map]
    have h4sm : (4 : ℂ) • (HSeriesInt.map (Int.castRingHom ℂ) ^ 4 *
        tSeriesInt.map (Int.castRingHom ℂ)) =
        (4 * HSeriesInt ^ 4 * tSeriesInt).map (Int.castRingHom ℂ) := by
      rw [mul_assoc, map_mul, map_ofNat, ← map_pow, ← map_mul]
      ext n; simp [PowerSeries.coeff_ofNat_mul]
    rw [h4sm, ← map_pow, ← map_sub]
  have hDJ_Z : DSeries JSeriesInt =
      2 * JSeriesInt * LSeriesInt + 32 * HSeriesInt ^ 4 * tSeriesInt := by
    have hD2 := congrArg DSeries JSeriesInt_sq
    rw [DSeries_pow JSeriesInt 2, DSeries_mul, DSeries_pow HSeriesInt 4, DSeries_add, DSeries_one,
      zero_add, show (64 : PowerSeries ℤ) = PowerSeries.C 64 from (map_ofNat PowerSeries.C 64).symm,
      DSeries_mul, DSeries_C, zero_mul, zero_add, DSeries_tSeriesInt, hDH_Z, map_ofNat] at hD2
    simp only [Nat.cast_ofNat, PowerSeries.smul_eq_C_mul, map_ofNat] at hD2
    have hring : 4 * (HSeriesInt ^ (4 - 1) * (HSeriesInt * LSeriesInt)) * (1 + 64 * tSeriesInt) +
          HSeriesInt ^ 4 * (64 * (tSeriesInt * JSeriesInt)) =
        2 * (HSeriesInt ^ 4 * (1 + 64 * tSeriesInt)) * (2 * LSeriesInt) +
          2 * JSeriesInt * (32 * HSeriesInt ^ 4 * tSeriesInt) := by ring
    rw [hring, ← JSeriesInt_sq] at hD2
    have hmul0 : 2 * JSeriesInt * (DSeries JSeriesInt -
        (2 * JSeriesInt * LSeriesInt + 32 * HSeriesInt ^ 4 * tSeriesInt)) = 0 := by
      linear_combination hD2
    have h2J : 2 * JSeriesInt ≠ 0 := fun h ↦ by
      have h0 := congrArg (PowerSeries.coeff 0) h
      simp [PowerSeries.coeff_ofNat_mul, -PowerSeries.coeff_zero_eq_constantCoeff] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left h2J)
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  let tQ := tSeriesInt.map φ; let HQ := HSeriesInt.map φ
  let JQ := JSeriesInt.map φ; let LQ := LSeriesInt.map φ
  have hDtQ : DSeries tQ = tQ * JQ := by
    dsimp [tQ, JQ]; rw [DSeries_map, DSeries_tSeriesInt, map_mul]
  have hDHQ : DSeries HQ = HQ * LQ := by dsimp [HQ, LQ]; rw [DSeries_map, hDH_Z, map_mul]
  have hDLQ : DSeries LQ = LQ ^ 2 - 4 * HQ ^ 4 * tQ := by
    dsimp [tQ, HQ, LQ]; rw [DSeries_map, hDL_Z]; simp [map_sub, map_mul, map_pow, map_ofNat]
  have hDJQ : DSeries JQ = 2 * JQ * LQ + 32 * HQ ^ 4 * tQ := by
    dsimp [tQ, HQ, JQ, LQ]; rw [DSeries_map, hDJ_Z]; simp [map_add, map_mul, map_pow, map_ofNat]
  have hJQ2 : JQ ^ 2 = HQ ^ 4 * (1 + 64 * tQ) := by
    simpa [tQ, HQ, JQ, map_pow, map_mul, map_add, map_one, map_ofNat] using
      congrArg (PowerSeries.map φ) JSeriesInt_sq
  let uQ : PowerSeries ℚ := -64 * tQ
  have huQ0 : PowerSeries.constantCoeff uQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [uQ, tQ, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hsub : PowerSeries.HasSubst uQ := PowerSeries.HasSubst.of_constantCoeff_zero' huQ0
  let S : PowerSeries ℚ := hypergeometricQuarterSeries.subst uQ
  have hDuQ : DSeries uQ = uQ * JQ := by
    have hc : (-64 : PowerSeries ℚ) = PowerSeries.C (-64 : ℚ) := by simp [map_ofNat]
    dsimp [uQ]; rw [hc, DSeries_mul, DSeries_C, zero_mul, zero_add, hDtQ, mul_assoc]
  have hDS : DSeries S =
      (PowerSeries.derivative hypergeometricQuarterSeries).subst uQ * (uQ * JQ) := by
    rw [DSeries_subst hsub, hDuQ]
  have hDDS : DSeries (DSeries S) =
      (PowerSeries.derivative (PowerSeries.derivative hypergeometricQuarterSeries)).subst uQ *
        (uQ * JQ) ^ 2 + (PowerSeries.derivative hypergeometricQuarterSeries).subst uQ *
        (uQ * (JQ ^ 2 + 2 * JQ * LQ + 32 * HQ ^ 4 * tQ)) := by
    rw [hDS, DSeries_mul, DSeries_subst hsub, hDuQ, DSeries_mul, hDuQ, hDJQ]; ring
  have hHQ_ode : DSeries (DSeries HQ) - 2 * LQ * DSeries HQ + 4 * tQ * HQ ^ 4 * HQ = 0 := by
    rw [hDHQ, DSeries_mul, hDHQ, hDLQ]; ring
  have hS_ode : DSeries (DSeries S) - 2 * LQ * DSeries S + 4 * tQ * HQ ^ 4 * S = 0 := by
    have hs := congrArg (PowerSeries.substAlgHom hsub) hypergeometricQuarterSeries_ode
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero,
      PowerSeries.coe_substAlgHom, PowerSeries.substAlgHom_X, PowerSeries.subst_C] at hs
    have h32 : 2 * PowerSeries.C (3 / 2 : ℚ) = 3 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat PowerSeries.C 3]; congr 1; norm_num
    have h116 : 16 * PowerSeries.C (1 / 16 : ℚ) = 1 := by
      rw [← map_ofNat PowerSeries.C 16, ← map_mul, ← map_one PowerSeries.C]; congr 1; norm_num
    rw [hDDS, hDS]
    exact powerSeries_ode_alg S _ _ HQ JQ LQ tQ (PowerSeries.C (3 / 2 : ℚ))
      (PowerSeries.C (1 / 16 : ℚ)) h32 h116 hJQ2 hs
  let Δ : PowerSeries ℚ := HQ - S
  have hΔ_ode : DSeries (DSeries Δ) - 2 * LQ * DSeries Δ + 4 * tQ * HQ ^ 4 * Δ = 0 := by
    dsimp only [Δ]; rw [DSeries_sub, DSeries_sub]; linear_combination hHQ_ode - hS_ode
  have hΔ_coeff : ∀ n : ℕ, Δ.coeff n = 0 := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | m
      · have hS0 : S.coeff 0 = 1 := by
          rw [PowerSeries.coeff_subst' hsub, finsum_eq_single _ 0 (fun d hd ↦ by
            simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, huQ0, hd])]
          simp [ordinaryHypergeometricCoefficient]
        have hHQ0 : HQ.coeff 0 = 1 := by
          have hc := qExpansion_HFun_coeff_zero
          rw [qExpansion_HFun_eq_map, PowerSeries.coeff_map] at hc
          have hZ : HSeriesInt.coeff 0 = 1 := by
            simpa [-PowerSeries.coeff_zero_eq_constantCoeff] using hc
          rw [PowerSeries.coeff_map, hZ, map_one]
        dsimp only [Δ]; rw [map_sub, hHQ0, hS0, sub_self]
      · have h0 := congrArg (PowerSeries.coeff (m + 1)) hΔ_ode
        have hmul0 : ∀ A B : PowerSeries ℚ, A.coeff 0 = 0 →
            (∀ k < m + 1, B.coeff k = 0) → (A * B).coeff (m + 1) = 0 := fun A B hA hB ↦ by
          rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * B.coeff j)]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rcases eq_or_ne i 0 with rfl | hi0
          · rw [hA, zero_mul]
          · rw [hB (m + 1 - i) (by omega), mul_zero]
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        have hL0 : (2 * LQ).coeff 0 = 0 := by
          simp [LQ, LSeriesInt, -PowerSeries.coeff_zero_eq_constantCoeff]
        have ht0 : (4 * tQ * HQ ^ 4).coeff 0 = 0 := by
          simp [tQ, PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff]
        rw [map_zero, map_add, map_sub, hmul0 (2 * LQ) (DSeries Δ) hL0 (fun k hk ↦ by
            simp [ih k hk]), hmul0 (4 * tQ * HQ ^ 4) Δ ht0 ih, sub_zero, add_zero,
          coeff_DSeries, coeff_DSeries] at h0
        push_cast at h0
        exact mul_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_left hm1) |>.resolve_left hm1
  ext n; exact sub_eq_zero.mp (hΔ_coeff n)

/-- `q`-expansion hypergeometric identity
`qExpansion 1 HFun = ₂F₁(1/4, 1/4; 1; -64 qExpansion 1 tFun)`. -/
theorem qExpansion_HFun_eq_hypergeometricSeries :
    qExpansion 1 HFun = hypergeometricQuarterSeries.subst (-64 * qExpansion 1 tFun) := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  let ψ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have h1 := congrArg (PowerSeries.map ψ) HSeriesRat_eq_hypergeometric
  have ht0 : PowerSeries.constantCoeff (-64 * tSeriesInt.map φ) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [-PowerSeries.coeff_zero_eq_constantCoeff]
  have hsubQ := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  have hb : PowerSeries.HasSubst (-64 * qExpansion 1 tFun) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        show (-64 : PowerSeries ℂ) = PowerSeries.C (-64) by simp [map_ofNat],
        PowerSeries.coeff_C_mul, qExpansion_tFun_coeff_zero, mul_zero])
  ext n
  have hn := congrArg (PowerSeries.coeff n) h1
  simp only [PowerSeries.coeff_map] at hn
  have hfin : Function.HasFiniteSupport fun d ↦
      hypergeometricQuarterSeries.coeff d • ((-64 * tSeriesInt.map φ) ^ d).coeff n :=
    PowerSeries.coeff_subst_finite hsubQ hypergeometricQuarterSeries (Finsupp.single () n)
  rw [PowerSeries.coeff_subst' hsubQ, map_finsum ψ hfin] at hn
  rw [show qExpansion 1 HFun = (HSeriesInt.map φ).map ψ from by
      rw [qExpansion_HFun_eq_map]; ext k; simp [φ, ψ],
    PowerSeries.coeff_map, PowerSeries.coeff_map]
  dsimp only [φ] at hn ⊢
  rw [hn, PowerSeries.coeff_subst' hb]
  refine finsum_congr fun d ↦ ?_
  have hpow : ((-64 * tSeriesInt.map (Int.castRingHom ℚ)) ^ d).map ψ =
      (-64 * qExpansion 1 tFun) ^ d := by
    rw [map_pow, map_mul, map_neg, map_ofNat, qExpansion_tFun_eq_map]
    congr 1
  rw [smul_eq_mul, Algebra.smul_def, map_mul,
    ← PowerSeries.coeff_map ψ n ((-64 * tSeriesInt.map (Int.castRingHom ℚ)) ^ d), hpow]

private lemma cast_ascPochhammer_eval (q : ℚ) (k : ℕ) :
    (((ascPochhammer ℚ k).eval q : ℚ) : ℂ) = (ascPochhammer ℂ k).eval (q : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [ascPochhammer_succ_eval, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, ih]

/-- Near `q = 0`, `cuspFunction 1 HFun q = ₂F₁(1/4, 1/4; 1; -64 * cuspFunction 1 tFun q)`. -/
theorem cuspFunction_HFun_eventuallyEq_hypergeometric :
    cuspFunction 1 HFun =ᶠ[𝓝 0]
      fun q ↦ ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) 1 (-64 * cuspFunction 1 tFun q) := by
  let tc := cuspFunction 1 tFun
  let hc := cuspFunction 1 HFun
  let g : ℂ → ℂ := fun q ↦ -64 * tc q
  let F : ℂ → ℂ := ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) 1
  have ht_an := analyticAt_cuspFunction_tFun
  have hh_an := analyticAt_cuspFunction_HFun
  have ht0 : tc 0 = 0 := by
    simpa [tc, UpperHalfPlane.qExpansion_coeff] using qExpansion_tFun_coeff_zero
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_const.mul ht_an
  have hg0 : g 0 = 0 := by simp [g, ht0]
  have hF_an : AnalyticAt ℂ F 0 :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 4 : ℂ) (1 / 4) 1 0
      (Metric.mem_ball_self one_pos)
  have hG_an : AnalyticAt ℂ (fun q ↦ F (g q)) 0 := hF_an.comp_of_eq hg_an hg0
  have hcF : ∀ k : ℕ, iteratedDeriv k F 0 =
      (k.factorial : ℂ) * ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (1 / 4) 1 k := fun k ↦ by
    have hpr := (ordinaryHypergeometricSeries ℂ (1 / 4 : ℂ) (1 / 4) 1).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (1 / 4 : ℂ)
        (1 / 4) 1))
    have hsm := hpr.factorial_smul 1 k
    rw [ordinaryHypergeometricSeries_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
      ← iteratedDeriv_eq_iteratedFDeriv] at hsm
    exact hsm.symm
  have hderiv : ∀ n : ℕ, iteratedDeriv n hc 0 = iteratedDeriv n (fun q ↦ F (g q)) 0 := fun n ↦ by
    obtain ⟨R, hR_an, hR_eq⟩ := hF_an.exists_eventuallyEq_sum_add_pow_mul (n + 1)
    have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg_an.continuousAt.tendsto
    have hFg : (fun q ↦ F (g q)) =ᶠ[𝓝 0]
        (fun q ↦ ∑ i ∈ Finset.range (n + 1),
          ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (1 / 4) 1 i * g q ^ i) +
          fun q ↦ g q ^ (n + 1) * R (g q) := by
      filter_upwards [hgt.eventually hR_eq] with q hq
      simp only [Pi.add_apply, smul_eq_mul, hq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcF i]; have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      field_simp [hi]
    have hrem_an : AnalyticAt ℂ (fun q ↦ g q ^ (n + 1) * R (g q)) 0 :=
      (hg_an.pow (n + 1)).mul (hR_an.comp_of_eq hg_an hg0)
    have hsum_an : AnalyticAt ℂ (fun q ↦ ∑ i ∈ Finset.range (n + 1),
        ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (1 / 4) 1 i * g q ^ i) 0 :=
      Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hg_an.pow i)
    have hord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun q ↦ g q ^ (n + 1) * R (g q)) 0 := by
      have hord1 : (1 : ℕ∞) ≤ analyticOrderAt g 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg_an).mpr fun i hi ↦ by
          obtain rfl : i = 0 := by omega
          simpa using hg0
      change ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt ((g ^ (n + 1)) * (R ∘ g)) 0
      rw [analyticOrderAt_mul (hg_an.pow (n + 1)) (hR_an.comp_of_eq hg_an hg0),
        analyticOrderAt_pow hg_an (n + 1)]
      exact le_trans (by simpa using nsmul_le_nsmul_right hord1 (n + 1)) le_self_add
    have hrem0 : iteratedDeriv n (fun q ↦ g q ^ (n + 1) * R (g q)) 0 = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hrem_an).mp hord n (Nat.lt_succ_self n)
    have hpow : ∀ i : ℕ, iteratedDeriv n (fun q ↦ g q ^ i) 0 =
        (n.factorial : ℂ) * ((-64 * qExpansion 1 tFun) ^ i).coeff n := fun i ↦ by
      have hsm : AnalyticAt ℂ (cuspFunction 1 ((-64 : ℂ) • tFun)) 0 := by
        rw [UpperHalfPlane.cuspFunction_smul ht_an.continuousAt (-64 : ℂ)]; exact hg_an
      have hcusp : cuspFunction 1 (((-64 : ℂ) • tFun) ^ i) = fun q ↦ g q ^ i := by
        rw [TauCeti.UpperHalfPlane.cuspFunction_pow hsm.continuousAt i,
          UpperHalfPlane.cuspFunction_smul ht_an.continuousAt (-64 : ℂ)]
        ext q; simp [g, tc, smul_eq_mul]
      have hqpow : qExpansion 1 (((-64 : ℂ) • tFun) ^ i) = (-64 * qExpansion 1 tFun) ^ i := by
        rw [TauCeti.UpperHalfPlane.qExpansion_pow hsm i, qExpansion_smul ht_an (-64 : ℂ),
          PowerSeries.smul_eq_C_mul, show PowerSeries.C (-64 : ℂ) = -64 by simp [map_ofNat]]
      have hqn := congrArg (PowerSeries.coeff n) hqpow
      rw [UpperHalfPlane.qExpansion_coeff, hcusp] at hqn
      rw [← hqn, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    have hb0 : PowerSeries.constantCoeff (-64 * qExpansion 1 tFun) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        show (-64 : PowerSeries ℂ) = PowerSeries.C (-64) by simp [map_ofNat],
        PowerSeries.coeff_C_mul, qExpansion_tFun_coeff_zero, mul_zero]
    have hb : PowerSeries.HasSubst (-64 * qExpansion 1 tFun) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' hb0
    have hqcoeff := congrArg (PowerSeries.coeff n) qExpansion_HFun_eq_hypergeometricSeries
    rw [PowerSeries.coeff_subst' hb, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))
      (fun d hd ↦ by
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
        by_contra hdn; apply hd
        have hlt : (n : ℕ∞) < ((-64 * qExpansion 1 tFun) ^ d).order :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (not_lt.mp hdn)))
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hb0)
        rw [PowerSeries.coeff_of_lt_order n hlt, smul_zero])] at hqcoeff
    have hcd : ∀ i ∈ Finset.range (n + 1), ContDiffAt ℂ (↑n)
        (fun q ↦ ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (1 / 4) 1 i * g q ^ i) 0 :=
      fun i _ ↦ (analyticAt_const.fun_mul (hg_an.fun_pow i)).contDiffAt.of_le le_top
    rw [hFg.iteratedDeriv_eq, iteratedDeriv_add (hsum_an.contDiffAt.of_le le_top)
        (hrem_an.contDiffAt.of_le le_top), hrem0, add_zero, iteratedDeriv_fun_sum hcd]
    have hlhs : iteratedDeriv n hc 0 = (n.factorial : ℂ) * (qExpansion 1 HFun).coeff n := by
      rw [UpperHalfPlane.qExpansion_coeff,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    rw [hlhs, hqcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul _ ((hg_an.fun_pow i).contDiffAt.of_le le_top), hpow i,
      Algebra.smul_def, eq_ratCast]
    have hcast : (hypergeometricQuarterSeries.coeff i : ℂ) =
        ordinaryHypergeometricCoefficient (1 / 4 : ℂ) (1 / 4) 1 i := by
      simp [coeff_hypergeometricQuarterSeries, ordinaryHypergeometricCoefficient,
        cast_ascPochhammer_eval]
    rw [hcast]; ring
  have hzero := analyticOrderAt_eq_top.mp (ENat.eq_top_iff_forall_ge.mpr fun n ↦
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hh_an.sub hG_an)).mpr fun i _ ↦ by
      rw [iteratedDeriv_sub (hh_an.contDiffAt.of_le le_top) (hG_an.contDiffAt.of_le le_top),
        hderiv i, sub_self])
  exact hzero.mono fun q hq ↦ sub_eq_zero.mp hq

/-- Asymptotically near `i∞`, `H(τ) = ₂F₁(1/4, 1/4; 1; -64 t(τ))`. -/
theorem HFun_eq_hypergeometric_atImInfty :
    ∀ᶠ τ in atImInfty,
      HFun τ = ordinaryHypergeometric (1 / 4 : ℂ) (1 / 4) 1 (-64 * tFun τ) := by
  filter_upwards [(qParam_tendsto_atImInfty one_pos).eventually
    cuspFunction_HFun_eventuallyEq_hypergeometric] with τ hτ
  simpa [eq_cuspFunction τ one_ne_zero periodic_HFun,
    eq_cuspFunction τ one_ne_zero periodic_tFun] using hτ

/-! ### 3. Simultaneous Collapses and Integrality -/

private lemma eight_J_cube_add_E6 (τ : ℍ) : 8 * JFun τ ^ 3 + E₆ τ = 9 * TcalFun τ := by
  have h8 : JFun τ ^ 3 = JFun τ * (HFun τ ^ 4 * (1 + 64 * tFun τ)) := by rw [pow_succ', JFun_sq τ]
  rw [h8, E6_eq_Tcal_mul_t τ, TcalFun_def]; ring

/-- Collapse formula `C₄ = t H⁴ / (1 + u)`. -/
theorem C4Fun_eq_collapse (τ : ℍ) : C4Fun τ = tFun τ * HFun τ ^ 4 / (1 + uFun τ) := by
  rw [C4Fun_def, uFun_def, JFun_sq τ, E4_eq_H4_mul_t τ]
  by_cases h : 1 + 64 * tFun τ = 0
  · simp [h]
  · field_simp [h]; ring

/-- Collapse formula `C₆ₐ = T t (5 + 22 u + 5 u²) / (1 - u)³`. -/
theorem C6aFun_eq_collapse (τ : ℍ) :
    C6aFun τ = TcalFun τ * tFun τ * (5 + 22 * uFun τ + 5 * uFun τ ^ 2) / (1 - uFun τ) ^ 3 := by
  rw [C6aFun_def, uFun_def, eight_J_cube_add_E6]
  by_cases h : 1 - 64 * tFun τ = 0
  · simp [h]
  · field_simp [h]; ring

/-- Collapse formula `C₆_b = T t (1 - u) / (1 + u)²`. -/
theorem C6bFun_eq_collapse (τ : ℍ) :
    C6bFun τ = TcalFun τ * tFun τ * (1 - uFun τ) / (1 + uFun τ) ^ 2 := by
  rw [C6bFun_def, uFun_def, eight_J_cube_add_E6]
  by_cases h : 1 + 64 * tFun τ = 0
  · simp [h]
  · field_simp [h]

/-- `1 + uSeriesInt` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_one_add_uSeriesInt : IsUnit (1 + uSeriesInt) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- `1 - uSeriesInt` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_one_sub_uSeriesInt : IsUnit (1 - uSeriesInt) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- Integral formal power series for `C₄ ∈ ℤ⟦q⟧`. -/
@[expose] def C4SeriesInt : PowerSeries ℤ :=
  tSeriesInt * HSeriesInt ^ 4 *
    ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

theorem C4SeriesInt_def : C4SeriesInt = tSeriesInt * HSeriesInt ^ 4 *
    ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := rfl

/-- Integral formal power series for `C₆ₐ ∈ ℤ⟦q⟧`. -/
@[expose] def C6aSeriesInt : PowerSeries ℤ :=
  TcalSeriesInt * tSeriesInt * (5 + 22 * uSeriesInt + 5 * uSeriesInt ^ 2) *
    ((isUnit_one_sub_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 3

theorem C6aSeriesInt_def : C6aSeriesInt =
    TcalSeriesInt * tSeriesInt * (5 + 22 * uSeriesInt + 5 * uSeriesInt ^ 2) *
      ((isUnit_one_sub_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 3 := rfl

/-- Integral formal power series for `C₆_b ∈ ℤ⟦q⟧`. -/
@[expose] def C6bSeriesInt : PowerSeries ℤ :=
  TcalSeriesInt * tSeriesInt * (1 - uSeriesInt) *
    ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2

theorem C6bSeriesInt_def : C6bSeriesInt = TcalSeriesInt * tSeriesInt * (1 - uSeriesInt) *
    ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 := rfl

@[simp] theorem constantCoeff_C4SeriesInt : PowerSeries.constantCoeff C4SeriesInt = 0 := by
  rw [C4SeriesInt]; simp

theorem coeff_zero_C4SeriesInt : C4SeriesInt.coeff 0 = 0 := by simp

@[simp] theorem constantCoeff_C6aSeriesInt : PowerSeries.constantCoeff C6aSeriesInt = 0 := by
  rw [C6aSeriesInt]; simp

theorem coeff_zero_C6aSeriesInt : C6aSeriesInt.coeff 0 = 0 := by simp

@[simp] theorem constantCoeff_C6bSeriesInt : PowerSeries.constantCoeff C6bSeriesInt = 0 := by
  rw [C6bSeriesInt]; simp

theorem coeff_zero_C6bSeriesInt : C6bSeriesInt.coeff 0 = 0 := by simp

private lemma analyticAt_cuspFunction_uFun : AnalyticAt ℂ (cuspFunction 1 uFun) 0 := by
  rw [show uFun = (64 : ℂ) • tFun from funext fun τ ↦ by simp [uFun_def],
    UpperHalfPlane.cuspFunction_smul analyticAt_cuspFunction_tFun.continuousAt]
  exact analyticAt_const.mul analyticAt_cuspFunction_tFun

private lemma analyticAt_qExpansion_quad_uFun (a b c : ℤ) :
    let f : ℍ → ℂ := fun τ ↦ (a : ℂ) + (b : ℂ) * uFun τ + (c : ℂ) * uFun τ ^ 2
    AnalyticAt ℂ (cuspFunction 1 f) 0 ∧ cuspFunction 1 f 0 = a ∧
      qExpansion 1 f = (PowerSeries.C a + PowerSeries.C b * uSeriesInt +
        PowerSeries.C c * uSeriesInt ^ 2).map (Int.castRingHom ℂ) := by
  intro f
  have hu := analyticAt_cuspFunction_uFun
  have h1 : AnalyticAt ℂ (cuspFunction 1 (1 : ℍ → ℂ)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_one]; exact analyticAt_const
  have hu2 : AnalyticAt ℂ (cuspFunction 1 (uFun ^ 2)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hu.continuousAt 2]; exact hu.pow 2
  have ha : AnalyticAt ℂ (cuspFunction 1 ((a : ℂ) • (1 : ℍ → ℂ))) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul h1.continuousAt]; exact h1.const_smul (c := (a : ℂ))
  have hb : AnalyticAt ℂ (cuspFunction 1 ((b : ℂ) • uFun)) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hu.continuousAt]; exact hu.const_smul (c := (b : ℂ))
  have hc : AnalyticAt ℂ (cuspFunction 1 ((c : ℂ) • (uFun ^ 2))) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hu2.continuousAt]; exact hu2.const_smul (c := (c : ℂ))
  have hfun : f = ((a : ℂ) • (1 : ℍ → ℂ) + (b : ℂ) • uFun) + (c : ℂ) • uFun ^ 2 := by
    ext τ; simp [f, smul_eq_mul]
  have hadd : AnalyticAt ℂ (cuspFunction 1 ((a : ℂ) • (1 : ℍ → ℂ) + (b : ℂ) • uFun)) 0 := by
    rw [UpperHalfPlane.cuspFunction_add ha.continuousAt hb.continuousAt]; exact ha.add hb
  have hfan : AnalyticAt ℂ (cuspFunction 1 f) 0 := by
    rw [hfun, UpperHalfPlane.cuspFunction_add hadd.continuousAt hc.continuousAt]; exact hadd.add hc
  have hq : qExpansion 1 f = (PowerSeries.C a + PowerSeries.C b * uSeriesInt +
      PowerSeries.C c * uSeriesInt ^ 2).map (Int.castRingHom ℂ) := by
    rw [hfun, qExpansion_add hadd hc, qExpansion_add ha hb, qExpansion_smul h1,
      qExpansion_smul hu, qExpansion_smul hu2, UpperHalfPlane.qExpansion_one,
      TauCeti.UpperHalfPlane.qExpansion_pow hu 2, qExpansion_uFun_eq_map]
    ext n; simp [PowerSeries.smul_eq_C_mul, PowerSeries.coeff_map]
  have hf0 : cuspFunction 1 f 0 = a := by
    have h0 := congrArg (PowerSeries.coeff 0) hq
    rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map] at h0
    simpa using h0
  exact ⟨hfan, hf0, hq⟩

private lemma qExpansion_eq_map_of_mul {f g h : ℍ → ℂ} {D N v : PowerSeries ℤ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0)
    (hg0 : cuspFunction 1 g 0 ≠ 0) (hDv : D * v = 1)
    (hqg : qExpansion 1 g = D.map (Int.castRingHom ℂ))
    (hqh : qExpansion 1 h = N.map (Int.castRingHom ℂ))
    (hfg : ∀ τ : ℍ, g τ ≠ 0 → f τ * g τ = h τ) :
    qExpansion 1 f = (N * v).map (Int.castRingHom ℂ) := by
  have hmul : qExpansion 1 f * qExpansion 1 g = qExpansion 1 h := by
    rw [← qExpansion_mul hf hg]
    refine TauCeti.UpperHalfPlane.qExpansion_congr ?_
    have hne := nhdsWithin_le_nhds (s := {0}ᶜ) (hg.continuousAt.eventually_ne hg0)
    filter_upwards [self_mem_nhdsWithin, hne] with q hq hqg'
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq] at hqg'
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
      TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, Pi.mul_apply]
    exact hfg _ hqg'
  have hv : D.map (Int.castRingHom ℂ) * v.map (Int.castRingHom ℂ) = 1 := by
    rw [← map_mul, hDv, map_one]
  calc qExpansion 1 f = qExpansion 1 f * (qExpansion 1 g * v.map (Int.castRingHom ℂ)) := by
        rw [hqg, hv, mul_one]
    _ = (N * v).map (Int.castRingHom ℂ) := by rw [← mul_assoc, hmul, hqh, map_mul]

private lemma analyticAt_cuspFunction_Tcal_mul_t :
    AnalyticAt ℂ (cuspFunction 1 (⇑TcalMod * tFun)) 0 ∧
      qExpansion 1 (⇑TcalMod * tFun) = (TcalSeriesInt * tSeriesInt).map (Int.castRingHom ℂ) := by
  have hT := ModularFormClass.analyticAt_cuspFunction_zero TcalMod one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
  have hTt : AnalyticAt ℂ (cuspFunction 1 (⇑TcalMod * tFun)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hT.continuousAt analyticAt_cuspFunction_tFun.continuousAt]
    exact hT.mul analyticAt_cuspFunction_tFun
  exact ⟨hTt, by rw [qExpansion_mul hT analyticAt_cuspFunction_tFun, qExpansion_TcalMod_eq_map,
    qExpansion_tFun_eq_map, map_mul]⟩

/-- The `q`-expansion of `C₄` is the image of `C4SeriesInt` in `ℂ⟦q⟧`. -/
theorem qExpansion_C4Fun_eq_map : qExpansion 1 C4Fun = C4SeriesInt.map (Int.castRingHom ℂ) := by
  obtain ⟨hg_an, hg0, hqg⟩ := analyticAt_qExpansion_quad_uFun 1 1 0
  have hH4 : AnalyticAt ℂ (cuspFunction 1 (HFun ^ 4)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow analyticAt_cuspFunction_HFun.continuousAt 4]
    exact analyticAt_cuspFunction_HFun.pow 4
  have hqnum : qExpansion 1 (tFun * HFun ^ 4) =
      (tSeriesInt * HSeriesInt ^ 4).map (Int.castRingHom ℂ) := by
    rw [qExpansion_mul analyticAt_cuspFunction_tFun hH4,
      TauCeti.UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_HFun 4,
      qExpansion_tFun_eq_map, qExpansion_HFun_eq_map, map_mul, map_pow]
  exact qExpansion_eq_map_of_mul analyticAt_cuspFunction_C4Fun hg_an (by rw [hg0]; norm_num)
    isUnit_one_add_uSeriesInt.mul_val_inv (by simpa [map_add, map_one] using hqg) hqnum
    fun τ hτ ↦ by
      have h' : 1 + uFun τ ≠ 0 := by simpa using hτ
      have hτ' : (1 : ℤ) + (1 : ℤ) * uFun τ + (0 : ℤ) * uFun τ ^ 2 = 1 + uFun τ := by simp
      rw [C4Fun_eq_collapse, hτ', div_mul_cancel₀ _ h', Pi.mul_apply, Pi.pow_apply]

/-- The `q`-expansion of `C₆ₐ` is the image of `C6aSeriesInt` in `ℂ⟦q⟧`. -/
theorem qExpansion_C6aFun_eq_map : qExpansion 1 C6aFun = C6aSeriesInt.map (Int.castRingHom ℂ) := by
  obtain ⟨h1u_an, h1u0, hq1u⟩ := analyticAt_qExpansion_quad_uFun 1 (-1) 0
  obtain ⟨h5_an, _, hq5⟩ := analyticAt_qExpansion_quad_uFun 5 22 5
  obtain ⟨hTt_an, hqTt⟩ := analyticAt_cuspFunction_Tcal_mul_t
  let g1 : ℍ → ℂ := fun τ ↦ (1 : ℤ) + (-1 : ℤ) * uFun τ + (0 : ℤ) * uFun τ ^ 2
  have hg_an : AnalyticAt ℂ (cuspFunction 1 (g1 ^ 3)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h1u_an.continuousAt 3]; exact h1u_an.pow 3
  have hg0 : cuspFunction 1 (g1 ^ 3) 0 ≠ 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h1u_an.continuousAt 3]
    dsimp [g1]; rw [h1u0]; norm_num
  have hqg : qExpansion 1 (g1 ^ 3) = ((1 - uSeriesInt) ^ 3).map (Int.castRingHom ℂ) := by
    rw [TauCeti.UpperHalfPlane.qExpansion_pow h1u_an 3, hq1u]
    simp [sub_eq_add_neg, map_pow, map_add, map_neg, map_one]
  have hqh : qExpansion 1 (⇑TcalMod * tFun * fun τ ↦ 5 + 22 * uFun τ + 5 * uFun τ ^ 2) =
      (TcalSeriesInt * tSeriesInt * (5 + 22 * uSeriesInt + 5 * uSeriesInt ^ 2)).map
        (Int.castRingHom ℂ) := by
    rw [qExpansion_mul hTt_an (by simpa using h5_an), hqTt, show qExpansion 1
        (fun τ ↦ 5 + 22 * uFun τ + 5 * uFun τ ^ 2) = _ from by simpa using hq5]
    simp [map_mul, map_add, map_ofNat]
  have hDv : (1 - uSeriesInt) ^ 3 *
      ((isUnit_one_sub_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 3 = 1 := by
    rw [← mul_pow, isUnit_one_sub_uSeriesInt.mul_val_inv, one_pow]
  exact qExpansion_eq_map_of_mul analyticAt_cuspFunction_C6aFun hg_an hg0 hDv hqg hqh fun τ hτ ↦ by
    have h' : (1 - uFun τ) ^ 3 ≠ 0 := by simpa [g1, sub_eq_add_neg] using hτ
    have hgτ : (g1 ^ 3) τ = (1 - uFun τ) ^ 3 := by simp [g1, sub_eq_add_neg]
    rw [Pi.mul_apply, Pi.mul_apply, TcalMod_apply, C6aFun_eq_collapse, hgτ, div_mul_cancel₀ _ h']

/-- The `q`-expansion of `C₆_b` is the image of `C6bSeriesInt` in `ℂ⟦q⟧`. -/
theorem qExpansion_C6bFun_eq_map : qExpansion 1 C6bFun = C6bSeriesInt.map (Int.castRingHom ℂ) := by
  obtain ⟨h1u_an, h1u0, hq1u⟩ := analyticAt_qExpansion_quad_uFun 1 1 0
  obtain ⟨h1m_an, _, hq1m⟩ := analyticAt_qExpansion_quad_uFun 1 (-1) 0
  obtain ⟨hTt_an, hqTt⟩ := analyticAt_cuspFunction_Tcal_mul_t
  let g1 : ℍ → ℂ := fun τ ↦ (1 : ℤ) + (1 : ℤ) * uFun τ + (0 : ℤ) * uFun τ ^ 2
  have hg_an : AnalyticAt ℂ (cuspFunction 1 (g1 ^ 2)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h1u_an.continuousAt 2]; exact h1u_an.pow 2
  have hg0 : cuspFunction 1 (g1 ^ 2) 0 ≠ 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow h1u_an.continuousAt 2]
    dsimp [g1]; rw [h1u0]; norm_num
  have hqg : qExpansion 1 (g1 ^ 2) = ((1 + uSeriesInt) ^ 2).map (Int.castRingHom ℂ) := by
    rw [TauCeti.UpperHalfPlane.qExpansion_pow h1u_an 2, hq1u]; simp [map_pow, map_add, map_one]
  have hqh : qExpansion 1 (⇑TcalMod * tFun * fun τ ↦ 1 - uFun τ) =
      (TcalSeriesInt * tSeriesInt * (1 - uSeriesInt)).map (Int.castRingHom ℂ) := by
    rw [qExpansion_mul hTt_an (by simpa [sub_eq_add_neg] using h1m_an), hqTt, show qExpansion 1
        (fun τ ↦ 1 - uFun τ) = (1 - uSeriesInt).map (Int.castRingHom ℂ) by
          simpa [sub_eq_add_neg, map_add, map_neg, map_one] using hq1m]
    simp [map_mul]
  have hDv : (1 + uSeriesInt) ^ 2 *
      ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 = 1 := by
    rw [← mul_pow, isUnit_one_add_uSeriesInt.mul_val_inv, one_pow]
  exact qExpansion_eq_map_of_mul analyticAt_cuspFunction_C6bFun hg_an hg0 hDv hqg hqh fun τ hτ ↦ by
    have h' : (1 + uFun τ) ^ 2 ≠ 0 := by simpa [g1] using hτ
    have hgτ : (g1 ^ 2) τ = (1 + uFun τ) ^ 2 := by simp [g1]
    rw [Pi.mul_apply, Pi.mul_apply, TcalMod_apply, C6bFun_eq_collapse, hgτ, div_mul_cancel₀ _ h']

/-- Integer-cast formula `c₄(n) = [qⁿ] C4SeriesInt` in `ℂ`. -/
theorem c4Coeff_eq_intCast (n : ℕ) : c4Coeff n = (C4SeriesInt.coeff n : ℂ) := by
  rw [c4Coeff_def, qExpansion_C4Fun_eq_map, PowerSeries.coeff_map]; rfl

/-- Integer-cast formula `c₆ₐ(n) = [qⁿ] C6aSeriesInt` in `ℂ`. -/
theorem c6aCoeff_eq_intCast (n : ℕ) : c6aCoeff n = (C6aSeriesInt.coeff n : ℂ) := by
  rw [c6aCoeff_def, qExpansion_C6aFun_eq_map, PowerSeries.coeff_map]; rfl

/-- Integer-cast formula `c₆_b(n) = [qⁿ] C6bSeriesInt` in `ℂ`. -/
theorem c6bCoeff_eq_intCast (n : ℕ) : c6bCoeff n = (C6bSeriesInt.coeff n : ℂ) := by
  rw [c6bCoeff_def, qExpansion_C6bFun_eq_map, PowerSeries.coeff_map]; rfl

/-- Every `q`-expansion coefficient `c₄(n)` of `C₄` is an integer. -/
theorem c4Coeff_mem_int (n : ℕ) : ∃ z : ℤ, c4Coeff n = z :=
  ⟨C4SeriesInt.coeff n, c4Coeff_eq_intCast n⟩
/-- Every `q`-expansion coefficient `c₆ₐ(n)` of `C₆ₐ` is an integer. -/
theorem c6aCoeff_mem_int (n : ℕ) : ∃ z : ℤ, c6aCoeff n = z :=
  ⟨C6aSeriesInt.coeff n, c6aCoeff_eq_intCast n⟩
/-- Every `q`-expansion coefficient `c₆_b(n)` of `C₆_b` is an integer. -/
theorem c6bCoeff_mem_int (n : ℕ) : ∃ z : ℤ, c6bCoeff n = z :=
  ⟨C6bSeriesInt.coeff n, c6bCoeff_eq_intCast n⟩

/-- Vanishing constant coefficient `c₄(0) = 0`. -/
@[simp] theorem c4Coeff_zero : c4Coeff 0 = 0 := by
  rw [c4Coeff_eq_intCast, coeff_zero_C4SeriesInt, Int.cast_zero]
/-- Vanishing constant coefficient `c₆ₐ(0) = 0`. -/
@[simp] theorem c6aCoeff_zero : c6aCoeff 0 = 0 := by
  rw [c6aCoeff_eq_intCast, coeff_zero_C6aSeriesInt, Int.cast_zero]
/-- Vanishing constant coefficient `c₆_b(0) = 0`. -/
@[simp] theorem c6bCoeff_zero : c6bCoeff 0 = 0 := by
  rw [c6bCoeff_eq_intCast, coeff_zero_C6bSeriesInt, Int.cast_zero]

/-! ### 4. Fricke Involution Data -/

private lemma sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ (2 : ℤ) = 2 := by
  rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_cube : ((Real.sqrt 2 : ℝ) : ℂ) ^ (3 : ℤ) = ((Real.sqrt 2 : ℝ) : ℂ) * 2 := by
  rw [show (3 : ℤ) = 1 + 2 by decide, zpow_add₀
    (by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'), zpow_one, sqrt_two_sq]

/-- Fricke action on `t`: `(t |_0 W₂)(τ) = 2⁻¹² t(τ)⁻¹`. -/
theorem frickeSlash_zero_tFun (τ : ℍ) :
    frickeSlash 0 tFun τ = (2 : ℂ) ^ (-12 : ℤ) * (tFun τ)⁻¹ := by
  have heta := TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul two_pos τ.im_pos
  have h2τ : 0 < (2 * (τ : ℂ)).im := by rw [← coe_scaleTwo]; exact (scaleTwo τ).im_pos
  have hne1 : ModularForm.eta (-1 / (2 * (τ : ℂ))) ≠ 0 := ModularForm.eta_ne_zero
    (by simpa [coe_scaleTwo, neg_div, one_div] using im_inv_neg_coe_pos (scaleTwo τ))
  have hne2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv : ModularForm.eta (-1 / (τ : ℂ)) / ModularForm.eta (-1 / (2 * (τ : ℂ))) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ModularForm.eta (τ : ℂ) / ModularForm.eta (2 * (τ : ℂ))) := by
    rw [inv_mul_eq_div, div_div,
      div_eq_div_iff hne1 (mul_ne_zero (ModularForm.eta_ne_zero h2τ) hne2)]
    push_cast at heta; linear_combination -heta
  rw [frickeSlash_def, zpow_zero, neg_zero, zpow_zero, one_mul, one_mul, tFun_def,
    coe_frickeGL_two_smul,
    show 2 * (-1 / (2 * (τ : ℂ))) = -1 / (τ : ℂ) by field_simp [τ.ne_zero], hdiv, mul_pow,
    inv_pow, show ((Real.sqrt 2 : ℝ) : ℂ) ^ 24 = (2 : ℂ) ^ 12 by
      rw [show (24 : ℕ) = 2 * 12 from rfl, pow_mul]
      exact congrArg (· ^ 12) (by simpa using sqrt_two_sq)]
  rw [tFun_def, ← inv_div (ModularForm.eta (2 * (τ : ℂ))) (ModularForm.eta (τ : ℂ)), inv_pow,
    show ((2 : ℂ) ^ 12)⁻¹ = (2 : ℂ) ^ (-12 : ℤ) by rw [zpow_neg, zpow_ofNat]]

/-- Fricke action on `H`: `(H |_1 W₂)(τ) = -i 2^{3/2} (η(2τ)/η(τ))⁶ H(τ)`. -/
theorem frickeSlash_one_HFun (τ : ℍ) :
    frickeSlash 1 HFun τ = -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) ^ (3 : ℤ) *
      (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ)) ^ 6 * HFun τ := by
  have heta := TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul two_pos τ.im_pos
  have h2τ : 0 < (2 * (τ : ℂ)).im := by rw [← coe_scaleTwo]; exact (scaleTwo τ).im_pos
  have hneS : ModularForm.eta (-1 / (τ : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa [neg_div, one_div] using im_inv_neg_coe_pos τ)
  have hquot : (ModularForm.eta (-1 / (2 * (τ : ℂ))) / ModularForm.eta (-1 / (τ : ℂ))) ^ 2 =
      2 * (ModularForm.eta (2 * (τ : ℂ)) / ModularForm.eta (τ : ℂ)) ^ 2 := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 hneS)
      (pow_ne_zero 2 (eta_ne_zero τ))]
    have heta2 := congrArg (· ^ 2) heta; push_cast at heta2
    rw [mul_pow, mul_pow, mul_pow, show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 by
      simpa using sqrt_two_sq] at heta2
    linear_combination heta2
  rw [frickeSlash_def, zpow_one, zpow_neg, zpow_one, HFun_def, coe_frickeGL_two_smul,
    show 2 * (-1 / (2 * (τ : ℂ))) = -1 / (τ : ℂ) by field_simp [τ.ne_zero],
    show ModularForm.eta (-1 / (2 * (τ : ℂ))) ^ 4 / ModularForm.eta (-1 / (τ : ℂ)) ^ 2 =
      (ModularForm.eta (-1 / (2 * (τ : ℂ))) / ModularForm.eta (-1 / (τ : ℂ))) ^ 2 *
        ModularForm.eta (-1 / (2 * (τ : ℂ))) ^ 2 by ring,
    hquot, TauCeti.ModularForm.eta_neg_one_div_sq h2τ, HFun_def, sqrt_two_cube]
  field_simp [τ.ne_zero, eta_ne_zero τ, eta_two_mul_ne_zero τ]

/-- Fricke action on `H⁴`: `(H⁴ |_4 W₂)(τ) = u(τ) H(τ)⁴`. -/
theorem frickeSlash_four_H4Fun (τ : ℍ) :
    frickeSlash 4 (fun z ↦ HFun z ^ 4) τ = uFun τ * HFun τ ^ 4 := by
  have h1 := congrArg (· ^ 4) (frickeSlash_one_HFun τ)
  rw [frickeSlash_def, zpow_one, zpow_neg, zpow_one, sqrt_two_cube] at h1
  rw [frickeSlash_def, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, zpow_natCast]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by simpa using sqrt_two_sq
  have hs24 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
  have hI4 : (-Complex.I) ^ 4 = 1 := by
    rw [neg_pow, Even.neg_one_pow (by decide), one_mul, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, Complex.I_sq]; norm_num
  rw [mul_pow, mul_pow, inv_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    hs24, hI4, ← pow_mul] at h1
  rw [mul_pow, hs24, uFun_def, tFun_def]; linear_combination h1

private lemma E2_S_smul (z : ℍ) : EisensteinSeries.E2 (ModularGroup.S • z) =
    (z : ℂ) ^ 2 * EisensteinSeries.E2 z - 6 * I * (z : ℂ) / Real.pi := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) z
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, SL_slash_apply, ModularGroup.denom_S,
    EisensteinSeries.D2_S, riemannZeta_two, zpow_neg, zpow_ofNat] at h
  have hmul := congrArg ((z : ℂ) ^ 2 * ·) h
  field_simp [z.ne_zero, Real.pi_ne_zero] at hmul ⊢
  linear_combination hmul

/-- Fricke action on `J`: `(J |_2 W₂)(τ) = -J(τ)`. -/
theorem frickeSlash_two_JFun (τ : ℍ) : frickeSlash 2 JFun τ = -JFun τ := by
  have hS1 : scaleTwo (TauCeti.frickeGL ℝ 2 • τ) = ModularGroup.S • τ := by
    apply UpperHalfPlane.ext; rw [modular_S_smul]
    simp [coe_scaleTwo, coe_frickeGL_two_smul, neg_div, one_div]; field_simp [τ.ne_zero]
  have hS2 : TauCeti.frickeGL ℝ 2 • τ = ModularGroup.S • scaleTwo τ := by
    apply UpperHalfPlane.ext; rw [modular_S_smul]
    simp [coe_frickeGL_two_smul, coe_scaleTwo, neg_div, one_div]
  rw [show (2 : ℤ) = 2 * 1 from rfl, frickeSlash_even 1 JFun τ, show -(2 * (1 : ℤ)) = -2 by decide,
    zpow_one, zpow_neg, zpow_ofNat, JFun_def, hS1, hS2, E2_S_smul τ, E2_S_smul (scaleTwo τ),
    coe_scaleTwo, JFun_def]
  field_simp [τ.ne_zero, Real.pi_ne_zero]; ring

/-- Fricke inversion on `u`: `u(-1 / (2τ)) = u(τ)⁻¹`. -/
theorem uFun_fricke (τ : ℍ) : uFun (TauCeti.frickeGL ℝ 2 • τ) = (uFun τ)⁻¹ := by
  have h := frickeSlash_zero_tFun τ
  rw [frickeSlash_def, zpow_zero, neg_zero, zpow_zero, one_mul, one_mul] at h
  rw [uFun_def, uFun_def, h, mul_inv_rev]; norm_num [zpow_neg]; ring

/-- Fricke action on `T`: `(T |_6 W₂)(τ) = -u(τ) T(τ)`. -/
theorem frickeSlash_six_TcalFun (τ : ℍ) :
    frickeSlash 6 TcalFun τ = -uFun τ * TcalFun τ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hmul : frickeSlash 6 TcalFun τ =
      frickeSlash 4 (fun z ↦ HFun z ^ 4) τ * frickeSlash 2 JFun τ := by
    simp only [frickeSlash_def, TcalFun_def]
    rw [show (6 : ℤ) = 4 + 2 by decide, zpow_add₀ hs2, neg_add,
      zpow_add₀ (mul_ne_zero two_ne_zero τ.ne_zero)]; ring
  rw [hmul, frickeSlash_four_H4Fun τ, frickeSlash_two_JFun τ, TcalFun_def]; ring

end

end Papers.arxiv_2607_19427
