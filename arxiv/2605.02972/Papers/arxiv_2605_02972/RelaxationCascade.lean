module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Erez, "Non-Monotone Response Modules
   and Cascades from the EML Operator for Reduced Models of Biological Dynamics",
   arXiv:2605.02972, https://arxiv.org/abs/2605.02972. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_02972.EMLModule
public import Papers.arxiv_2605_02972.SymbolicGrammar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# First-Order Relaxation ODEs, LaCroix Linker Dynamics, and EML Cascades

Formalizes the dynamical relaxation theory from Amir Erez (arXiv:2605.02972): scalar relaxation
ODEs, depth-one Hill vs EML overshoot, the LaCroix stoichiometric linker model and EML-ODE
embedding, and higher-order centered EML cascades with vector ODE equivalence on
`EuclideanSpace ℝ (Fin K)`.

## Main declarations

- `IsRelaxationSol`, `relaxationConv`: scalar relaxation ODE $\tau \dot y = -y + F(t)$ on
  $[0, \infty)$, existence, uniqueness, monotonicity, non-overshoot, boundedness, convergence.
- `oneGateRelaxationSol`, `centeredGateRelaxationSol`, `hillRelaxationSol`: Hill non-overshoot
  vs one-gate and centered EML transient overshoot.
- `linkerPhi`, `linkerPhiOpt`, `lacroixLinkerSol`, `lacroixEMLOdeSol`: LaCroix occupancy
  $\Phi_N(S)$, unimodality ($N \ge 2$), linker ODE, and EML-ODE embedding.
- `emlCascadeSol`, `emlCascadeReadout`, `emlCascadeVectorField`, `emlCascadeVecSol`: centered
  EML cascade, linear readout, sequential well-posedness, and coupled vector ODE equivalence.

## Source correspondence

From `main.tex`: Sections 2, 2.1, 2.2, 2.5, and Appendices B, D.

## Formalization Notes

None.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2605_02972

/-! ### 1. General Scalar First-Order Relaxation ODE -/

private lemma icc_mem_nhdsWithin_Ici {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma continuous_exp_sub_div (τ t : ℝ) :
    Continuous (fun s : ℝ ↦ Real.exp (-(t - s) / τ)) :=
  Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const τ)

private lemma continuous_recruitmentInput (Rinf kR : ℝ) :
    Continuous (recruitmentInput Rinf kR) := by
  rw [show recruitmentInput Rinf kR = fun t ↦ Rinf * (1 - Real.exp (-kR * t)) from
    funext (recruitmentInput_def Rinf kR)]
  exact continuous_const.mul (continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Global solution predicate on `[0, ∞)` for `τ * y' = -y + F t` with `y 0 = yInit`. -/
def IsRelaxationSol (τ : ℝ) (F : ℝ → ℝ) (yInit : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Ici 0) ∧ y 0 = yInit ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt y ((-y t + F t) / τ) (Ici 0) t

/-- Defining equality for `IsRelaxationSol`. -/
theorem isRelaxationSol_def (τ : ℝ) (F : ℝ → ℝ) (yInit : ℝ) (y : ℝ → ℝ) :
    IsRelaxationSol τ F yInit y = (ContinuousOn y (Ici 0) ∧ y 0 = yInit ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt y ((-y t + F t) / τ) (Ici 0) t) := rfl

/-- Characterization of `IsRelaxationSol`. -/
@[grind =] theorem isRelaxationSol_iff {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ} :
    IsRelaxationSol τ F yInit y ↔ ContinuousOn y (Ici 0) ∧ y 0 = yInit ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt y ((-y t + F t) / τ) (Ici 0) t := Iff.rfl

/-- Equivalence between `IsRelaxationSol` and `ODE.IsGlobalODESolutionIci`. -/
theorem isRelaxationSol_iff_isGlobalODESolutionIci {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ} :
    IsRelaxationSol τ F yInit y ↔
      ODE.IsGlobalODESolutionIci (fun t u ↦ (-u + F t) / τ) yInit y := by
  rw [isRelaxationSol_iff, ODE.isGlobalODESolutionIci_iff]

/-- Continuity on `[0, ∞)` of a relaxation solution. -/
theorem IsRelaxationSol.continuousOn {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F yInit y) : ContinuousOn y (Ici 0) := hy.1

/-- Initial value `y 0 = yInit` of a relaxation solution. -/
theorem IsRelaxationSol.apply_zero {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F yInit y) : y 0 = yInit := hy.2.1

/-- Forward derivative within `[0, ∞)` at `t ≥ 0`. -/
theorem IsRelaxationSol.hasDerivWithinAt {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F yInit y) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt y ((-y t + F t) / τ) (Ici 0) t := hy.2.2 t ht

/-- Two-sided derivative at every `t > 0`. -/
theorem IsRelaxationSol.hasDerivAt {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F yInit y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt y ((-y t + F t) / τ) t := (hy.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Conversion from `IsRelaxationSol` to `ODE.IsGlobalODESolutionIci`. -/
theorem IsRelaxationSol.toIsGlobalODESolutionIci {τ : ℝ} {F : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F yInit y) :
    ODE.IsGlobalODESolutionIci (fun t u ↦ (-u + F t) / τ) yInit y :=
  isRelaxationSol_iff_isGlobalODESolutionIci.mp hy

/-- Congruence of `IsRelaxationSol` under drives agreeing on `[0, ∞)`. -/
theorem IsRelaxationSol.congr_drive {τ : ℝ} {F₁ F₂ : ℝ → ℝ} {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F₁ yInit y) (hF : EqOn F₁ F₂ (Ici 0)) :
    IsRelaxationSol τ F₂ yInit y :=
  ⟨hy.continuousOn, hy.apply_zero, fun t ht ↦ by rw [← hF ht]; exact hy.hasDerivWithinAt ht⟩

/-- Convolution formula `yInit * exp (-t / τ) + (1 / τ) * ∫ s in 0..t, exp (-(t - s) / τ) * F s`. -/
noncomputable def relaxationConv (τ : ℝ) (F : ℝ → ℝ) (yInit t : ℝ) : ℝ :=
  yInit * Real.exp (-t / τ) + (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * F s

/-- Defining equality for `relaxationConv`. -/
theorem relaxationConv_def (τ : ℝ) (F : ℝ → ℝ) (yInit t : ℝ) : relaxationConv τ F yInit t =
    yInit * Real.exp (-t / τ) + (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * F s := rfl

/-- Pointwise evaluation formula for `relaxationConv`. -/
@[grind =] theorem relaxationConv_apply (τ : ℝ) (F : ℝ → ℝ) (yInit t : ℝ) :
    relaxationConv τ F yInit t = yInit * Real.exp (-t / τ) +
      (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * F s := rfl

/-- Initial value `relaxationConv τ F yInit 0 = yInit`. -/
@[simp, grind =] theorem relaxationConv_zero (τ : ℝ) (F : ℝ → ℝ) (yInit : ℝ) :
    relaxationConv τ F yInit 0 = yInit := by simp [relaxationConv_def]

/-- Integrating-factor factorization of `relaxationConv`. -/
theorem relaxationConv_eq_exp_mul (τ : ℝ) (F : ℝ → ℝ) (yInit t : ℝ) :
    relaxationConv τ F yInit t =
      Real.exp (-t / τ) * (yInit + (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (s / τ) * F s) := by
  rw [relaxationConv_def]
  simp_rw [show ∀ s : ℝ, Real.exp (-(t - s) / τ) * F s =
    Real.exp (-t / τ) * (Real.exp (s / τ) * F s) from fun s ↦ by
      rw [show -(t - s) / τ = -t / τ + s / τ by ring, Real.exp_add, mul_assoc],
    intervalIntegral.integral_const_mul]; ring

private lemma one_div_mul_integral_exp_sub_div {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) = 1 - Real.exp (-t / τ) := by
  simp_rw [show ∀ s : ℝ, Real.exp (-(t - s) / τ) = Real.exp (-t / τ) * Real.exp (s / τ) from
    fun s ↦ by rw [show -(t - s) / τ = -t / τ + s / τ by ring, Real.exp_add],
    intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ τ * Real.exp (x / τ)) (Real.exp (s / τ)) s := fun s _ ↦
    (((hasDerivAt_id' s).div_const τ).exp.const_mul τ).congr_deriv (by field_simp [hτ])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.div_const τ)).intervalIntegrable _ _),
    zero_div, Real.exp_zero]
  have hexp : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
    rw [← Real.exp_add, show -t / τ + t / τ = 0 by ring, Real.exp_zero]
  calc (1 / τ) * (Real.exp (-t / τ) * (τ * Real.exp (t / τ) - τ * 1))
    _ = (1 / τ) * τ * (Real.exp (-t / τ) * Real.exp (t / τ) - Real.exp (-t / τ)) := by ring
    _ = 1 - Real.exp (-t / τ) := by rw [hexp, one_div_mul_cancel hτ, one_mul]

private lemma one_div_mul_integral_exp_sub_div_mul_const {τ : ℝ} (hτ : τ ≠ 0) (t c : ℝ) :
    (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * c = c * (1 - Real.exp (-t / τ)) := by
  rw [intervalIntegral.integral_mul_const, show (1 / τ) * ((∫ s in (0 : ℝ)..t,
    Real.exp (-(t - s) / τ)) * c) = c * ((1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ))
    by ring, one_div_mul_integral_exp_sub_div hτ t]

private lemma relaxationConv_neg_drive (τ : ℝ) (F : ℝ → ℝ) (yInit t : ℝ) :
    relaxationConv τ (fun s ↦ -F s) (-yInit) t = -relaxationConv τ F yInit t := by
  simp only [relaxationConv_def, mul_neg, intervalIntegral.integral_neg]; ring

/-- **Existence and exact formula for the scalar relaxation ODE** on `[0, ∞)`. -/
theorem isRelaxationSol_relaxationConv {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (yInit : ℝ) :
    IsRelaxationSol τ F yInit (relaxationConv τ F yInit) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / τ) * F s
  have hg : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp (continuous_id.div_const τ)).continuousOn.mul hF
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hI_cont : ContinuousOn I (Ici 0) := fun t ht ↦ by
    have hle : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.mp ht]
    have hInt : IntegrableOn g (uIcc 0 (t + 1)) := by
      rw [uIcc_of_le hle]; exact (hg.mono Icc_subset_Ici_self).integrableOn_Icc
    exact ((by simpa only [I, uIcc_of_le hle] using continuousOn_primitive_interval hInt :
      ContinuousOn I (Icc 0 (t + 1))) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (icc_mem_nhdsWithin_Ici (by linarith))
  have hconv_eq : ∀ t : ℝ, relaxationConv τ F yInit t =
      (1 / τ) * (Real.exp (-t / τ) * (τ * yInit + I t)) := fun t ↦ by
    rw [relaxationConv_eq_exp_mul, show (1 / τ) * (Real.exp (-t / τ) * (τ * yInit + I t)) =
      Real.exp (-t / τ) * (((1 / τ) * τ) * yInit + (1 / τ) * I t) by ring,
      one_div_mul_cancel hτ.ne', one_mul]
  refine ⟨(continuousOn_const.mul ((Real.continuous_exp.comp
      (continuous_neg.div_const τ)).continuousOn.mul (continuousOn_const.add hI_cont))).congr
      fun t _ ↦ hconv_eq t, relaxationConv_zero τ F yInit, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := mem_Ici.mp ht; have ht_mem : t ∈ Icc 0 (t + 1) := ⟨ht0, by linarith⟩
  have : Fact (t ∈ Icc 0 (t + 1)) := ⟨ht_mem⟩
  have hI_deriv : HasDerivWithinAt I (g t) (Ici 0) t := (integral_hasDerivWithinAt_right
    ((hg.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Ici_self)).intervalIntegrable)
    ((hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    ((hg.mono Icc_subset_Ici_self) t ht_mem)).mono_of_mem_nhdsWithin
    (icc_mem_nhdsWithin_Ici (lt_add_one t))
  have hexp_deriv : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s / τ))
      ((-1 / τ) * Real.exp (-t / τ)) (Ici 0) t :=
    ((by simpa only [neg_div, one_div] using (hasDerivAt_id' t).fun_neg.div_const τ :
      HasDerivAt (fun s : ℝ ↦ -s / τ) (-1 / τ) t).exp.hasDerivWithinAt).congr_deriv (by ring)
  refine (((hexp_deriv.mul (hI_deriv.const_add (τ * yInit))).const_mul (1 / τ)).congr
    (fun s _ ↦ hconv_eq s) (hconv_eq t)).congr_deriv ?_
  have hexp : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
    rw [← Real.exp_add, show -t / τ + t / τ = 0 by ring, Real.exp_zero]
  dsimp only [g]; rw [hconv_eq t]
  have hr : (1 / τ) * ((-1 / τ) * Real.exp (-t / τ) * (τ * yInit + I t) + Real.exp (-t / τ) *
      (Real.exp (t / τ) * F t)) = -((1 / τ) * (Real.exp (-t / τ) * (τ * yInit + I t))) / τ +
      (Real.exp (-t / τ) * Real.exp (t / τ)) * F t / τ := by ring
  rw [hr, hexp, one_mul]; ring

/-- **Uniqueness on `[0, ∞)`** for `IsRelaxationSol τ F yInit y`. -/
theorem eqOn_relaxationConv_of_isRelaxationSol {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) {yInit : ℝ} {y : ℝ → ℝ} (hy : IsRelaxationSol τ F yInit y) :
    EqOn y (relaxationConv τ F yInit) (Ici 0) := by
  have hf_lip : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ,
      ‖(-u + F t) / τ - (-v + F t) / τ‖ ≤ (1 / τ) * ‖u - v‖ := fun t _ u v ↦ by
    rw [show (-u + F t) / τ - (-v + F t) / τ = (v - u) / τ by ring, Real.norm_eq_abs,
      Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hτ), abs_sub_comm,
      one_div, mul_comm]
  exact ODE.eqOn_of_isGlobalODESolutionIci continuousOn_const hf_lip hy.toIsGlobalODESolutionIci
    (isRelaxationSol_relaxationConv hτ hF yInit).toIsGlobalODESolutionIci

/-- **Existence and uniqueness on `[0, ∞)`** for the scalar first-order relaxation ODE. -/
theorem existsUnique_isRelaxationSol {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (yInit : ℝ) :
    ∃ y : ℝ → ℝ, IsRelaxationSol τ F yInit y ∧
      ∀ z : ℝ → ℝ, IsRelaxationSol τ F yInit z → EqOn z y (Ici 0) :=
  ⟨relaxationConv τ F yInit, isRelaxationSol_relaxationConv hτ hF yInit,
    fun _ hz ↦ eqOn_relaxationConv_of_isRelaxationSol hτ hF hz⟩

/-- Exact discrepancy representation `F t - relaxationConv τ F yInit t`. -/
theorem sub_relaxationConv_eq {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0))
    (yInit : ℝ) {t : ℝ} (ht : 0 ≤ t) : F t - relaxationConv τ F yInit t =
      (F t - yInit) * Real.exp (-t / τ) +
        (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * (F t - F s) := by
  have hint_exp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t - s) / τ) * F t) volume 0 t :=
    ((continuous_exp_sub_div τ t).mul continuous_const).intervalIntegrable 0 t
  have hint_F : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t - s) / τ) * F s) volume 0 t :=
    ((continuous_exp_sub_div τ t).continuousOn.mul
      (hF.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))).intervalIntegrable
  rw [show (fun s : ℝ ↦ Real.exp (-(t - s) / τ) * (F t - F s)) = fun s ↦
    Real.exp (-(t - s) / τ) * F t - Real.exp (-(t - s) / τ) * F s from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub hint_exp hint_F, mul_sub,
    one_div_mul_integral_exp_sub_div_mul_const hτ.ne' t (F t), relaxationConv_def]; ring

/-- If `F` is monotone on `[0, ∞)` and `yInit ≤ F 0`, then `relaxationConv τ F yInit t ≤ F t`. -/
theorem relaxationConv_le_of_monotoneOn {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hmono : MonotoneOn F (Ici 0)) {yInit : ℝ}
    (hy0 : yInit ≤ F 0) {t : ℝ} (ht : 0 ≤ t) : relaxationConv τ F yInit t ≤ F t := by
  rw [← sub_nonneg, sub_relaxationConv_eq hτ hF yInit ht]
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr (hy0.trans (hmono (mem_Ici.mpr le_rfl) ht ht)))
    (Real.exp_pos _).le) (mul_nonneg (one_div_nonneg.mpr hτ.le)
    (intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hmono hs.1 ht hs.2))))

/-- If `F` is antitone on `[0, ∞)` and `F 0 ≤ yInit`, then `F t ≤ relaxationConv τ F yInit t`. -/
theorem le_relaxationConv_of_antitoneOn {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hanti : AntitoneOn F (Ici 0)) {yInit : ℝ}
    (hy0 : F 0 ≤ yInit) {t : ℝ} (ht : 0 ≤ t) : F t ≤ relaxationConv τ F yInit t := by
  have h := relaxationConv_le_of_monotoneOn hτ (continuous_neg.comp_continuousOn hF)
    (fun _ ha _ hb hab ↦ neg_le_neg (hanti ha hb hab)) (neg_le_neg hy0) ht
  dsimp only [Function.comp_def] at h; rw [relaxationConv_neg_drive] at h; linarith

/-- **Monotonicity preservation** on `[0, ∞)` when `yInit ≤ F 0`. -/
theorem monotoneOn_relaxationConv {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hmono : MonotoneOn F (Ici 0)) {yInit : ℝ}
    (hy0 : yInit ≤ F 0) : MonotoneOn (relaxationConv τ F yInit) (Ici 0) := by
  have hsol := isRelaxationSol_relaxationConv hτ hF yInit
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (f' := fun t ↦ (-relaxationConv τ F yInit t + F t) / τ) hsol.continuousOn
    (fun t ht ↦ (hsol.hasDerivWithinAt (interior_subset ht)).mono interior_subset) fun t ht ↦
      div_nonneg
        (by linarith [relaxationConv_le_of_monotoneOn hτ hF hmono hy0 (interior_subset ht)]) hτ.le

/-- **Antitonicity preservation** on `[0, ∞)` when `F 0 ≤ yInit`. -/
theorem antitoneOn_relaxationConv {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hanti : AntitoneOn F (Ici 0)) {yInit : ℝ}
    (hy0 : F 0 ≤ yInit) : AntitoneOn (relaxationConv τ F yInit) (Ici 0) := by
  have hmono := monotoneOn_relaxationConv hτ (continuous_neg.comp_continuousOn hF)
    (fun _ ha _ hb hab ↦ neg_le_neg (hanti ha hb hab)) (neg_le_neg hy0)
  intro t₁ ht₁ t₂ ht₂ hle; have h := hmono ht₁ ht₂ hle
  dsimp only [Function.comp_def] at h
  rw [relaxationConv_neg_drive, relaxationConv_neg_drive] at h; linarith

/-- **Universal non-overshoot under monotone drives**: for `0 < τ`, any monotone drive `F` on
`[0, ∞)`, and ANY `yInit : ℝ`, no solution of `IsRelaxationSol τ F yInit y` can rise and fall. -/
theorem not_hasRiseThenFall_of_isRelaxationSol_of_monotoneOn {τ : ℝ} (hτ : 0 < τ)
    {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici 0)) {yInit : ℝ} {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ F yInit y) : ¬ HasRiseThenFall y (Ici 0) := fun h ↦ by
  rcases (hasRiseThenFall_iff y (Ici 0)).mp h with ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h23, hy12, hy32⟩
  obtain ⟨tMax, htMax_mem, hIsMax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₂, h12.le, h23.le⟩
    (hy.continuousOn.mono fun s hs ↦ (mem_Ici.mp ht₁).trans hs.1)
  have hy2_le : y t₂ ≤ y tMax := hIsMax ⟨h12.le, h23.le⟩
  have htMax_Ioo : tMax ∈ Ioo t₁ t₃ :=
    ⟨lt_of_le_of_ne htMax_mem.1 fun heq ↦ by rw [← heq] at hy2_le; linarith,
     lt_of_le_of_ne htMax_mem.2 fun heq ↦ by rw [heq] at hy2_le; linarith⟩
  have htMax_pos : 0 < tMax := (mem_Ici.mp ht₁).trans_lt htMax_Ioo.1
  have hd_eq : (-y tMax + F tMax) / τ = 0 :=
    (hIsMax.isLocalMax (Icc_mem_nhds htMax_Ioo.1 htMax_Ioo.2)).hasDerivAt_eq_zero
      (hy.hasDerivAt htMax_pos)
  have hF_eq : F tMax = y tMax := by linarith [(div_eq_zero_iff.mp hd_eq).resolve_right hτ.ne']
  have hineq : ∀ t ∈ Ioo tMax t₃, 0 ≤ (-y t + F t) / τ + (1 / τ) * (y t - y tMax) := fun t ht ↦ by
    rw [show (-y t + F t) / τ + (1 / τ) * (y t - y tMax) = (F t - F tMax) / τ by
      rw [hF_eq]; ring]
    exact div_nonneg (sub_nonneg.mpr (hmono htMax_pos.le (htMax_pos.le.trans ht.1.le) ht.1.le))
      hτ.le
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg htMax_mem.2
    ((hy.continuousOn.mono fun (s : ℝ) (hs : s ∈ Icc tMax t₃) ↦
      htMax_pos.le.trans hs.1).sub continuousOn_const)
    continuousOn_const intervalIntegrable_const
    (fun t ht ↦ (hy.hasDerivAt (htMax_pos.trans ht.1)).sub_const (y tMax)) hineq
  simp only [Pi.sub_apply, sub_self, zero_mul] at hcomp; linarith [sub_nonneg.mp hcomp]

/-- Specialization of `not_hasRiseThenFall_of_isRelaxationSol_of_monotoneOn` to
`relaxationConv τ F yInit` for any initial condition `yInit : ℝ`. -/
theorem not_hasRiseThenFall_relaxationConv_of_monotoneOn {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hmono : MonotoneOn F (Ici 0)) (yInit : ℝ) :
    ¬ HasRiseThenFall (relaxationConv τ F yInit) (Ici 0) :=
  not_hasRiseThenFall_of_isRelaxationSol_of_monotoneOn hτ hmono
    (isRelaxationSol_relaxationConv hτ hF yInit)

/-- **Interval boundedness** on `[0, t]`. -/
theorem relaxationConv_mem_Icc_of_Icc {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ} {t m M : ℝ}
    (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) (hFm : ∀ s ∈ Icc 0 t, m ≤ F s ∧ F s ≤ M)
    {yInit : ℝ} (hy0 : m ≤ yInit ∧ yInit ≤ M) :
    m ≤ relaxationConv τ F yInit t ∧ relaxationConv τ F yInit t ≤ M := by
  have hint_exp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t - s) / τ)) volume 0 t :=
    (continuous_exp_sub_div τ t).intervalIntegrable 0 t
  have hint_F : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(t - s) / τ) * F s) volume 0 t :=
    ((continuous_exp_sub_div τ t).continuousOn.mul
      (by rw [uIcc_of_le ht]; exact hF)).intervalIntegrable
  have hlow_int : m * (1 - Real.exp (-t / τ)) ≤
      (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * F s := by
    rw [← one_div_mul_integral_exp_sub_div_mul_const hτ.ne' t m]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht (hint_exp.mul_const m)
      hint_F fun s hs ↦ mul_le_mul_of_nonneg_left (hFm s hs).1 (Real.exp_pos _).le)
      (one_div_nonneg.mpr hτ.le)
  have hupp_int : (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * F s ≤
      M * (1 - Real.exp (-t / τ)) := by
    rw [← one_div_mul_integral_exp_sub_div_mul_const hτ.ne' t M]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht hint_F
      (hint_exp.mul_const M) fun s hs ↦ mul_le_mul_of_nonneg_left (hFm s hs).2
        (Real.exp_pos _).le) (one_div_nonneg.mpr hτ.le)
  have hexp_pos : 0 ≤ Real.exp (-t / τ) := (Real.exp_pos _).le
  rw [relaxationConv_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- **Global boundedness on `[0, ∞)`** for drives taking values in `[m, M]`. -/
theorem relaxationConv_mem_Icc {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ} {m M : ℝ}
    (hF : ContinuousOn F (Ici 0)) (hFm : ∀ t ∈ Ici (0 : ℝ), m ≤ F t ∧ F t ≤ M)
    {yInit : ℝ} (hy0 : m ≤ yInit ∧ yInit ≤ M) :
    ∀ t ∈ Ici (0 : ℝ), m ≤ relaxationConv τ F yInit t ∧ relaxationConv τ F yInit t ≤ M :=
  fun _ ht ↦ relaxationConv_mem_Icc_of_Icc hτ ht (hF.mono Icc_subset_Ici_self)
    (fun s hs ↦ hFm s hs.1) hy0

/-- **Asymptotic convergence**: if `0 < τ`, `ContinuousOn F (Ici 0)`, and `F t → F_inf`, then
`relaxationConv τ F yInit t → F_inf` as `t → +∞` for every `yInit : ℝ`. -/
theorem tendsto_relaxationConv_atTop {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) {F_inf : ℝ} (hlim : Tendsto F atTop (𝓝 F_inf)) (yInit : ℝ) :
    Tendsto (relaxationConv τ F yInit) atTop (𝓝 F_inf) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀_raw, hT₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
  let T₀ : ℝ := max 0 T₀_raw
  have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp_continuousOn ((hF.mono Icc_subset_Ici_self).sub continuousOn_const) :
      ContinuousOn (fun s : ℝ ↦ |F s - F_inf|) (Icc 0 T₀))
  let M : ℝ := max M₀ 0
  have hM_bound : ∀ s ∈ Icc 0 T₀, |F s - F_inf| ≤ M := fun s hs ↦
    (by simpa only [Real.norm_eq_abs, abs_abs, Function.comp_def] using hM₀ s hs :
      |F s - F_inf| ≤ M₀).trans (le_max_left _ _)
  let C : ℝ := |yInit - F_inf| + (1 / τ) * M * ∫ s in (0 : ℝ)..T₀, Real.exp (s / τ)
  have hexp_lim : Tendsto (fun t : ℝ ↦ C * Real.exp (-t / τ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t / τ) atTop atBot := (tendsto_id.const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hτ)).congr fun t ↦ by dsimp; ring
    exact (by simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C :
      Tendsto (fun t : ℝ ↦ C * (Real.exp ∘ fun s ↦ -s / τ) t) atTop (𝓝 0)).congr fun _ ↦ rfl
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hexp_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := (le_max_left T₀ T₁).trans ht
  have ht0 : 0 ≤ t := hT₀_nn.trans htT₀
  have hsub_eq : relaxationConv τ F yInit t - F_inf = (yInit - F_inf) * Real.exp (-t / τ) +
      (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * (F s - F_inf) := by
    have hint_F : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ) * F s) volume 0 t :=
      ((continuous_exp_sub_div τ t).continuousOn.mul
        (hF.mono (by rw [uIcc_of_le ht0]; exact Icc_subset_Ici_self))).intervalIntegrable
    have hint_c : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ) * F_inf) volume 0 t :=
      ((continuous_exp_sub_div τ t).mul continuous_const).intervalIntegrable 0 t
    rw [show (fun s ↦ Real.exp (-(t - s) / τ) * (F s - F_inf)) =
      fun s ↦ Real.exp (-(t - s) / τ) * F s - Real.exp (-(t - s) / τ) * F_inf from
        funext fun _ ↦ by ring, intervalIntegral.integral_sub hint_F hint_c, mul_sub,
      one_div_mul_integral_exp_sub_div_mul_const hτ.ne' t F_inf, relaxationConv_def]; ring
  have hint_g0 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ) * (F s - F_inf)) volume 0 T₀ :=
    ((continuous_exp_sub_div τ t).continuousOn.mul ((hF.mono
      (by rw [uIcc_of_le hT₀_nn]; exact Icc_subset_Ici_self)).sub continuousOn_const)
      ).intervalIntegrable
  have hint_gt : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ) * (F s - F_inf)) volume T₀ t :=
    ((continuous_exp_sub_div τ t).continuousOn.mul ((hF.mono (by
      rw [uIcc_of_le htT₀]; exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₀_nn))).sub
      continuousOn_const)).intervalIntegrable
  have hint_e0 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ)) volume 0 T₀ :=
    (continuous_exp_sub_div τ t).intervalIntegrable 0 T₀
  have hint_et : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ)) volume T₀ t :=
    (continuous_exp_sub_div τ t).intervalIntegrable T₀ t
  have hhead_le : |∫ s in (0 : ℝ)..T₀, Real.exp (-(t - s) / τ) * (F s - F_inf)| ≤
      Real.exp (-t / τ) * (M * ∫ s in (0 : ℝ)..T₀, Real.exp (s / τ)) := by
    have hn0 : |∫ s in (0 : ℝ)..T₀, Real.exp (-(t - s) / τ) * (F s - F_inf)| ≤
        ∫ s in (0 : ℝ)..T₀, |Real.exp (-(t - s) / τ) * (F s - F_inf)| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ Real.exp (-(t - s) / τ) * (F s - F_inf)) hT₀_nn
    have hn1 := intervalIntegral.integral_mono_on hT₀_nn hint_g0.abs (hint_e0.mul_const M)
      fun s hs ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact
        mul_le_mul_of_nonneg_left (hM_bound s hs) (Real.exp_pos _).le
    simp_rw [show ∀ s : ℝ, Real.exp (-(t - s) / τ) * M = Real.exp (-t / τ) * M * Real.exp (s / τ)
      from fun s ↦ by rw [show -(t - s) / τ = -t / τ + s / τ by ring, Real.exp_add]; ring,
      intervalIntegral.integral_const_mul] at hn1
    exact hn0.trans (hn1.trans_eq (by ring))
  have htail_le : |∫ s in T₀..t, Real.exp (-(t - s) / τ) * (F s - F_inf)| ≤
      (ε / 3) * ∫ s in T₀..t, Real.exp (-(t - s) / τ) := by
    have hn0 : |∫ s in T₀..t, Real.exp (-(t - s) / τ) * (F s - F_inf)| ≤
        ∫ s in T₀..t, |Real.exp (-(t - s) / τ) * (F s - F_inf)| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ Real.exp (-(t - s) / τ) * (F s - F_inf)) htT₀
    have hn1 := intervalIntegral.integral_mono_on htT₀ hint_gt.abs (hint_et.mul_const (ε / 3))
      fun s hs ↦ by
        have hdist : |F s - F_inf| < ε / 3 := by
          simpa only [Real.dist_eq] using hT₀ s ((le_max_right 0 T₀_raw).trans hs.1)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hdist.le (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const] at hn1; exact hn0.trans (hn1.trans_eq (mul_comm _ _))
  have hker_tail : (1 / τ) * ∫ s in T₀..t, Real.exp (-(t - s) / τ) ≤ 1 := by
    have h0_nn : 0 ≤ ∫ s in (0 : ℝ)..T₀, Real.exp (-(t - s) / τ) :=
      intervalIntegral.integral_nonneg hT₀_nn fun s _ ↦ (Real.exp_pos _).le
    have hsp := intervalIntegral.integral_add_adjacent_intervals hint_e0 hint_et
    have h1 := mul_le_mul_of_nonneg_left (show ∫ s in T₀..t, Real.exp (-(t - s) / τ) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) by linarith) (one_div_nonneg.mpr hτ.le)
    rw [one_div_mul_integral_exp_sub_div hτ.ne' t] at h1
    exact h1.trans (sub_le_self 1 (Real.exp_pos _).le)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_g0 hint_gt).symm
  rw [Real.dist_eq, hsub_eq, hsplit]
  have h1 := abs_add_le ((yInit - F_inf) * Real.exp (-t / τ))
    ((1 / τ) * ((∫ s in (0 : ℝ)..T₀, Real.exp (-(t - s) / τ) * (F s - F_inf)) +
      (∫ s in T₀..t, Real.exp (-(t - s) / τ) * (F s - F_inf))))
  rw [abs_mul, abs_of_pos (Real.exp_pos (-t / τ)), abs_mul, abs_of_pos (one_div_pos.mpr hτ)] at h1
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le
    (∫ s in (0 : ℝ)..T₀, Real.exp (-(t - s) / τ) * (F s - F_inf))
    (∫ s in T₀..t, Real.exp (-(t - s) / τ) * (F s - F_inf))) (one_div_nonneg.mpr hτ.le)
  have hb1 := mul_le_mul_of_nonneg_left hhead_le (one_div_nonneg.mpr hτ.le)
  have hb2 := mul_le_mul_of_nonneg_left htail_le (one_div_nonneg.mpr hτ.le)
  have hC : |yInit - F_inf| * Real.exp (-t / τ) +
      (1 / τ) * (Real.exp (-t / τ) * (M * ∫ s in (0 : ℝ)..T₀, Real.exp (s / τ))) =
      C * Real.exp (-t / τ) := by dsimp only [C]; ring
  nlinarith [hT₁ t ((le_max_right T₀ T₁).trans ht)]

/-! ### 2. One-Gate EML vs Hill Relaxation ODE -/

/-- Instantaneous drive `y₀ + B * M₁(R(t))` for the one-gate EML relaxation ODE. -/
noncomputable def oneGateRelaxationDrive (y₀ B α β Rinf kR t : ℝ) : ℝ :=
  y₀ + B * oneGateM α β (recruitmentInput Rinf kR t)

/-- Defining equality for `oneGateRelaxationDrive`. -/
theorem oneGateRelaxationDrive_def (y₀ B α β Rinf kR t : ℝ) :
    oneGateRelaxationDrive y₀ B α β Rinf kR t =
      y₀ + B * oneGateM α β (recruitmentInput Rinf kR t) := rfl

/-- Convolution solution of `τ * y' = -y + y₀ + B * M₁(R(t))` with `y(0) = yInit`. -/
noncomputable def oneGateRelaxationSol (τ y₀ B α β Rinf kR yInit t : ℝ) : ℝ :=
  relaxationConv τ (oneGateRelaxationDrive y₀ B α β Rinf kR) yInit t

/-- Defining equality for `oneGateRelaxationSol`. -/
theorem oneGateRelaxationSol_def (τ y₀ B α β Rinf kR yInit t : ℝ) :
    oneGateRelaxationSol τ y₀ B α β Rinf kR yInit t =
      relaxationConv τ (oneGateRelaxationDrive y₀ B α β Rinf kR) yInit t := rfl

/-- Initial value `oneGateRelaxationSol τ y₀ B α β Rinf kR yInit 0 = yInit`. -/
@[simp, grind =] theorem oneGateRelaxationSol_zero (τ y₀ B α β Rinf kR yInit : ℝ) :
    oneGateRelaxationSol τ y₀ B α β Rinf kR yInit 0 = yInit := relaxationConv_zero τ _ yInit

private lemma continuous_oneGateRelaxationDrive (y₀ B : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (β Rinf kR : ℝ) : Continuous (oneGateRelaxationDrive y₀ B α β Rinf kR) := by
  have hfun : oneGateRelaxationDrive y₀ B α β Rinf kR =
      fun t ↦ y₀ + B * oneGateM α β (recruitmentInput Rinf kR t) :=
    funext (oneGateRelaxationDrive_def y₀ B α β Rinf kR)
  rw [hfun]; exact continuous_const.add (continuous_const.mul
    ((continuous_oneGateM hα β).comp (continuous_recruitmentInput Rinf kR)))

/-- Well-posedness of the one-gate EML relaxation ODE on `[0, ∞)` when `0 < τ`, `0 ≤ α`. -/
theorem isRelaxationSol_oneGateRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ B : ℝ)
    {α : ℝ} (hα : 0 ≤ α) (β Rinf kR yInit : ℝ) :
    IsRelaxationSol τ (oneGateRelaxationDrive y₀ B α β Rinf kR) yInit
      (oneGateRelaxationSol τ y₀ B α β Rinf kR yInit) :=
  isRelaxationSol_relaxationConv hτ
    (continuous_oneGateRelaxationDrive y₀ B hα β Rinf kR).continuousOn yInit

/-- Uniqueness on `[0, ∞)` for the one-gate EML relaxation ODE. -/
theorem eqOn_oneGateRelaxationSol_of_isRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ B : ℝ)
    {α : ℝ} (hα : 0 ≤ α) (β Rinf kR yInit : ℝ) {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ (oneGateRelaxationDrive y₀ B α β Rinf kR) yInit y) :
    EqOn y (oneGateRelaxationSol τ y₀ B α β Rinf kR yInit) (Ici 0) :=
  eqOn_relaxationConv_of_isRelaxationSol hτ
    (continuous_oneGateRelaxationDrive y₀ B hα β Rinf kR).continuousOn hy

/-- Instantaneous drive `y₀ + H(R(t))` for the Hill relaxation ODE with unit recruitment. -/
noncomputable def hillRelaxationDrive (y₀ A Kd h kR t : ℝ) : ℝ :=
  y₀ + hillStatic A Kd h (unitRecruitment kR t)

/-- Defining equality for `hillRelaxationDrive`. -/
theorem hillRelaxationDrive_def (y₀ A Kd h kR t : ℝ) :
    hillRelaxationDrive y₀ A Kd h kR t = y₀ + hillStatic A Kd h (unitRecruitment kR t) := rfl

/-- Convolution solution of `τ * y' = -y + y₀ + H(R(t))` with `y(0) = yInit`. -/
noncomputable def hillRelaxationSol (τ y₀ A Kd h kR yInit t : ℝ) : ℝ :=
  relaxationConv τ (hillRelaxationDrive y₀ A Kd h kR) yInit t

/-- Defining equality for `hillRelaxationSol`. -/
theorem hillRelaxationSol_def (τ y₀ A Kd h kR yInit t : ℝ) :
    hillRelaxationSol τ y₀ A Kd h kR yInit t =
      relaxationConv τ (hillRelaxationDrive y₀ A Kd h kR) yInit t := rfl

/-- Initial value `hillRelaxationSol τ y₀ A Kd h kR yInit 0 = yInit`. -/
@[simp, grind =] theorem hillRelaxationSol_zero (τ y₀ A Kd h kR yInit : ℝ) :
    hillRelaxationSol τ y₀ A Kd h kR yInit 0 = yInit := relaxationConv_zero τ _ yInit

private lemma continuousOn_hillRelaxationDrive (y₀ A : ℝ) {Kd h kR : ℝ} (hKd : 0 < Kd)
    (hh : 0 ≤ h) (hk : 0 ≤ kR) : ContinuousOn (hillRelaxationDrive y₀ A Kd h kR) (Ici 0) := by
  have hfun : hillRelaxationDrive y₀ A Kd h kR =
      fun t ↦ y₀ + hillStatic A Kd h (unitRecruitment kR t) :=
    funext (hillRelaxationDrive_def y₀ A Kd h kR)
  rw [hfun]
  have hR_cont : Continuous (unitRecruitment kR) := by
    have hfun' : unitRecruitment kR = recruitmentInput 1 kR := funext (unitRecruitment_def kR)
    rw [hfun']; exact continuous_recruitmentInput 1 kR
  exact continuousOn_const.add ((continuousOn_hillStatic A hKd hh).comp hR_cont.continuousOn
    fun _ ht ↦ unitRecruitment_nonneg hk ht)

private lemma monotoneOn_hillRelaxationDrive (y₀ : ℝ) {A Kd h kR : ℝ} (hA : 0 ≤ A)
    (hKd : 0 < Kd) (hh : 0 < h) (hk : 0 ≤ kR) :
    MonotoneOn (hillRelaxationDrive y₀ A Kd h kR) (Ici 0) := by
  have hcomp := monotoneOn_hillStatic_comp ((unitRecruitment_monotone hk).monotoneOn (Ici 0))
    (fun _ ht ↦ unitRecruitment_nonneg hk ht) hA hKd hh
  intro t₁ ht₁ t₂ ht₂ hle; rw [hillRelaxationDrive_def, hillRelaxationDrive_def]
  linarith [hcomp ht₁ ht₂ hle]

/-- Well-posedness of the Hill relaxation ODE on `[0, ∞)` (`0 < τ`, `0 < Kd`, `0 ≤ h`, `0 ≤ kR`). -/
theorem isRelaxationSol_hillRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ A : ℝ) {Kd h kR : ℝ}
    (hKd : 0 < Kd) (hh : 0 ≤ h) (hk : 0 ≤ kR) (yInit : ℝ) :
    IsRelaxationSol τ (hillRelaxationDrive y₀ A Kd h kR) yInit
      (hillRelaxationSol τ y₀ A Kd h kR yInit) :=
  isRelaxationSol_relaxationConv hτ (continuousOn_hillRelaxationDrive y₀ A hKd hh hk) yInit

/-- Uniqueness on `[0, ∞)` for the Hill relaxation ODE. -/
theorem eqOn_hillRelaxationSol_of_isRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ A : ℝ)
    {Kd h kR : ℝ} (hKd : 0 < Kd) (hh : 0 ≤ h) (hk : 0 ≤ kR) (yInit : ℝ) {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ (hillRelaxationDrive y₀ A Kd h kR) yInit y) :
    EqOn y (hillRelaxationSol τ y₀ A Kd h kR yInit) (Ici 0) :=
  eqOn_relaxationConv_of_isRelaxationSol hτ (continuousOn_hillRelaxationDrive y₀ A hKd hh hk) hy

/-- Monotonicity of `hillRelaxationSol` on `[0, ∞)` when `0 ≤ A` and `yInit ≤ y₀`. -/
theorem monotoneOn_hillRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ) {A Kd h kR yInit : ℝ}
    (hA : 0 ≤ A) (hKd : 0 < Kd) (hh : 0 < h) (hk : 0 ≤ kR) (hy0 : yInit ≤ y₀) :
    MonotoneOn (hillRelaxationSol τ y₀ A Kd h kR yInit) (Ici 0) :=
  monotoneOn_relaxationConv hτ (continuousOn_hillRelaxationDrive y₀ A hKd hh.le hk)
    (monotoneOn_hillRelaxationDrive y₀ hA hKd hh hk) (by
      rw [hillRelaxationDrive_def, unitRecruitment_zero, hillStatic_zero A Kd hh, add_zero]
      exact hy0)

/-- Antitonicity of `hillRelaxationSol` on `[0, ∞)` when `A ≤ 0` and `y₀ ≤ yInit`. -/
theorem antitoneOn_hillRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ) {A Kd h kR yInit : ℝ}
    (hA : A ≤ 0) (hKd : 0 < Kd) (hh : 0 < h) (hk : 0 ≤ kR) (hy0 : y₀ ≤ yInit) :
    AntitoneOn (hillRelaxationSol τ y₀ A Kd h kR yInit) (Ici 0) := by
  have hcomp := antitoneOn_hillStatic_comp ((unitRecruitment_monotone hk).monotoneOn (Ici 0))
    (fun _ ht ↦ unitRecruitment_nonneg hk ht) hA hKd hh
  refine antitoneOn_relaxationConv hτ (continuousOn_hillRelaxationDrive y₀ A hKd hh.le hk)
    (fun t₁ ht₁ t₂ ht₂ hle ↦ by
      rw [hillRelaxationDrive_def, hillRelaxationDrive_def]; linarith [hcomp ht₁ ht₂ hle])
    (by rw [hillRelaxationDrive_def, unitRecruitment_zero, hillStatic_zero A Kd hh, add_zero]
        exact hy0)

/-- **Hill ODE non-overshoot (any `yInit` when `0 ≤ A`)**: `hillRelaxationSol` cannot rise and
then fall on `[0, ∞)`. -/
theorem hillRelaxation_not_hasRiseThenFall_of_nonneg {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ)
    {A Kd h kR : ℝ} (hA : 0 ≤ A) (hKd : 0 < Kd) (hh : 0 < h) (hk : 0 ≤ kR) (yInit : ℝ) :
    ¬ HasRiseThenFall (hillRelaxationSol τ y₀ A Kd h kR yInit) (Ici 0) :=
  not_hasRiseThenFall_relaxationConv_of_monotoneOn hτ
    (continuousOn_hillRelaxationDrive y₀ A hKd hh.le hk)
    (monotoneOn_hillRelaxationDrive y₀ hA hKd hh hk) yInit

/-- **Hill ODE non-overshoot at baseline `yInit = y₀`**: for ANY amplitude `A : ℝ`,
`hillRelaxationSol` starting at `y₀` cannot rise and then fall on `[0, ∞)`. -/
theorem hillRelaxation_not_hasRiseThenFall {τ : ℝ} (hτ : 0 < τ) (y₀ A : ℝ) {Kd h kR : ℝ}
    (hKd : 0 < Kd) (hh : 0 < h) (hk : 0 ≤ kR) :
    ¬ HasRiseThenFall (hillRelaxationSol τ y₀ A Kd h kR y₀) (Ici 0) := by
  rcases le_total 0 A with hA | hA
  · exact hillRelaxation_not_hasRiseThenFall_of_nonneg hτ y₀ hA hKd hh hk y₀
  · exact not_hasRiseThenFall_of_antitoneOn (antitoneOn_hillRelaxationSol hτ y₀ hA hKd hh hk le_rfl)

private lemma hasRiseThenFall_relaxationConv_drive {τ y₀ B g_inf t₂ : ℝ} (hτ : 0 < τ)
    (hB : 0 < B) (ht₂ : 0 < t₂) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ s ∈ Ioo 0 t₂, 0 < g s) (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (hg_neg : g_inf < 0) :
    HasRiseThenFall (relaxationConv τ (fun s ↦ y₀ + B * g s) y₀) (Ici 0) := by
  have hy_sub : ∀ t : ℝ, relaxationConv τ (fun s ↦ y₀ + B * g s) y₀ t - y₀ =
      (B / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * g s := fun t ↦ by
    have hint_y0 : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ) * y₀) volume 0 t :=
      ((continuous_exp_sub_div τ t).mul continuous_const).intervalIntegrable 0 t
    have hint_g : IntervalIntegrable (fun s ↦ Real.exp (-(t - s) / τ) * (B * g s)) volume 0 t :=
      ((continuous_exp_sub_div τ t).mul (continuous_const.mul hg_cont)).intervalIntegrable 0 t
    have hpull : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * (B * g s) =
        B * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * g s := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    rw [relaxationConv_def, show (fun s ↦ Real.exp (-(t - s) / τ) * (y₀ + B * g s)) =
      fun s ↦ Real.exp (-(t - s) / τ) * y₀ + Real.exp (-(t - s) / τ) * (B * g s) from
        funext fun s ↦ by ring,
      intervalIntegral.integral_add hint_y0 hint_g, mul_add,
      one_div_mul_integral_exp_sub_div_mul_const hτ.ne' t y₀, hpull]; ring
  have hy2_gt : y₀ < relaxationConv τ (fun s ↦ y₀ + B * g s) y₀ t₂ := by
    rw [← sub_pos, hy_sub t₂]
    exact mul_pos (div_pos hB hτ) (intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_exp_sub_div τ t₂).mul hg_cont).intervalIntegrable 0 t₂)
      (fun s hs ↦ mul_pos (Real.exp_pos _) (hg_pos s hs)) ht₂)
  have hy_lim : Tendsto (relaxationConv τ (fun s ↦ y₀ + B * g s) y₀) atTop
      (𝓝 (y₀ + B * g_inf)) := tendsto_relaxationConv_atTop hτ
    ((continuous_const.add (continuous_const.mul hg_cont)).continuousOn)
    (tendsto_const_nhds.add (hg_lim.const_mul B)) y₀
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
    (hy_lim.eventually (Iio_mem_nhds (show y₀ + B * g_inf < y₀ by nlinarith)))
  let t₃ : ℝ := max (t₂ + 1) T₃
  have ht₂₃ : t₂ < t₃ := lt_of_lt_of_le (lt_add_one t₂) (le_max_left _ _)
  exact ⟨0, mem_Ici.mpr le_rfl, t₂, mem_Ici.mpr ht₂.le, t₃, mem_Ici.mpr (ht₂.trans ht₂₃).le,
    ht₂, ht₂₃, by simpa only [relaxationConv_zero] using hy2_gt,
    by linarith [hT₃ t₃ (le_max_right _ _)]⟩

/-- **One-gate EML ODE overshoot**: for every `τ > 0`, `B > 0`, `kR > 0`, and `y₀ : ℝ`, choosing
`(α, β, Rinf) = (1 / 2, 1, 4)` produces rise-then-fall overshoot on `[0, ∞)`. -/
theorem oneGateRelaxation_hasRiseThenFall {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ) {B kR : ℝ}
    (hB : 0 < B) (hk : 0 < kR) :
    HasRiseThenFall (oneGateRelaxationSol τ y₀ B (1 / 2) 1 4 kR y₀) (Ici 0) := by
  let t₂ : ℝ := Real.log (16 / 15) / kR
  have ht₂_pos : 0 < t₂ := div_pos (Real.log_pos (by norm_num)) hk
  have hR_t₂ : recruitmentInput 4 kR t₂ = 1 / 4 := by
    rw [recruitmentInput_def, show -kR * t₂ = -Real.log (16 / 15) by
      dsimp only [t₂]; field_simp [hk.ne'], Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hM_pos : ∀ s ∈ Ioo 0 t₂, 0 < oneGateM (1 / 2) 1 (recruitmentInput 4 kR s) := fun s hs ↦ by
    have hRs0 : 0 < recruitmentInput 4 kR s := by
      rw [← recruitmentInput_zero 4 kR]; exact strictMono_recruitmentInput (by norm_num) hk hs.1
    have hRs1 : recruitmentInput 4 kR s < 1 := by
      have hlt := strictMono_recruitmentInput (by norm_num : (0 : ℝ) < 4) hk hs.2; rw [hR_t₂] at hlt
      linarith
    have hsqrt_gt : recruitmentInput 4 kR s < Real.sqrt (recruitmentInput 4 kR s) :=
      (Real.sqrt_sq hRs0.le).symm.trans_lt
        (Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq]; nlinarith [hRs0, hRs1]))
    rw [oneGateM_def, one_mul, ← Real.sqrt_eq_rpow]; linarith
  have hM_lim : Tendsto (fun t ↦ oneGateM (1 / 2) 1 (recruitmentInput 4 kR t)) atTop (𝓝 (-2)) := by
    rw [← show oneGateM (1 / 2) 1 4 = -2 by
      rw [oneGateM_def, one_mul, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num]
    exact ((continuous_oneGateM (by norm_num) 1).continuousAt).tendsto.comp
      (tendsto_recruitmentInput_atTop 4 hk)
  exact hasRiseThenFall_relaxationConv_drive (y₀ := y₀) hτ hB ht₂_pos
    ((continuous_oneGateM (by norm_num) 1).comp (continuous_recruitmentInput 4 kR))
    hM_pos hM_lim (by norm_num)

/-- Instantaneous drive `y₀ + B * G_p(R(t))` for the centered EML gate relaxation ODE. -/
noncomputable def centeredGateRelaxationDrive (y₀ B : ℝ) (p : GateParam) (Rinf kR t : ℝ) : ℝ :=
  y₀ + B * p.eval (recruitmentInput Rinf kR t)

/-- Defining equality for `centeredGateRelaxationDrive`. -/
theorem centeredGateRelaxationDrive_def (y₀ B : ℝ) (p : GateParam) (Rinf kR t : ℝ) :
    centeredGateRelaxationDrive y₀ B p Rinf kR t =
      y₀ + B * p.eval (recruitmentInput Rinf kR t) := rfl

/-- Convolution solution of `τ * y' = -y + y₀ + B * G_p(R(t))` with `y(0) = yInit`. -/
noncomputable def centeredGateRelaxationSol (τ y₀ B : ℝ) (p : GateParam)
    (Rinf kR yInit t : ℝ) : ℝ :=
  relaxationConv τ (centeredGateRelaxationDrive y₀ B p Rinf kR) yInit t

/-- Defining equality for `centeredGateRelaxationSol`. -/
theorem centeredGateRelaxationSol_def (τ y₀ B : ℝ) (p : GateParam) (Rinf kR yInit t : ℝ) :
    centeredGateRelaxationSol τ y₀ B p Rinf kR yInit t =
      relaxationConv τ (centeredGateRelaxationDrive y₀ B p Rinf kR) yInit t := rfl

/-- Initial value `centeredGateRelaxationSol τ y₀ B p Rinf kR yInit 0 = yInit`. -/
@[simp, grind =] theorem centeredGateRelaxationSol_zero (τ y₀ B : ℝ) (p : GateParam)
    (Rinf kR yInit : ℝ) : centeredGateRelaxationSol τ y₀ B p Rinf kR yInit 0 = yInit :=
  relaxationConv_zero τ _ yInit

private lemma continuous_gateParam_eval {p : GateParam} (ha : 0 ≤ p.a) : Continuous p.eval := by
  rw [show p.eval = fun x ↦ oneGateM p.a p.b (p.c + x) + (p.b * p.c - p.c ^ p.a) from
    funext fun x ↦ by rw [GateParam.eval_eq_centeredGate, centeredGate_eq_oneGateM]]
  exact ((continuous_oneGateM ha p.b).comp (continuous_const.add continuous_id)).add
    continuous_const

/-- Well-posedness of the centered EML gate relaxation ODE on `[0, ∞)` when `0 < τ`, `0 ≤ p.a`. -/
theorem isRelaxationSol_centeredGateRelaxationSol {τ : ℝ} (hτ : 0 < τ) (y₀ B : ℝ)
    {p : GateParam} (ha : 0 ≤ p.a) (Rinf kR yInit : ℝ) :
    IsRelaxationSol τ (centeredGateRelaxationDrive y₀ B p Rinf kR) yInit
      (centeredGateRelaxationSol τ y₀ B p Rinf kR yInit) := by
  refine isRelaxationSol_relaxationConv hτ ?_ yInit
  rw [show centeredGateRelaxationDrive y₀ B p Rinf kR = fun t ↦ y₀ + B * p.eval
    (recruitmentInput Rinf kR t) from funext (centeredGateRelaxationDrive_def y₀ B p Rinf kR)]
  exact (continuous_const.add (continuous_const.mul
    ((continuous_gateParam_eval ha).comp (continuous_recruitmentInput Rinf kR)))).continuousOn

/-- **Centered EML gate ODE overshoot**: for every `τ > 0`, `B > 0`, `kR > 0`, and `y₀ : ℝ`, there
exists an explicit centered gate `p` (`0 < p.a < 1`, `0 < p.b`, `0 < p.c`) whose solution exhibits
a rise-then-fall overshoot on `[0, ∞)`. -/
theorem centeredGateRelaxation_hasRiseThenFall {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ) {B kR : ℝ}
    (hB : 0 < B) (hk : 0 < kR) : ∃ p : GateParam, 0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ 0 < p.c ∧
      HasRiseThenFall (centeredGateRelaxationSol τ y₀ B p 1 kR y₀) (Ici 0) := by
  let p : GateParam := ⟨1 / 2, 1, 1 / 16⟩
  refine ⟨p, by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p], ?_⟩
  let t₂ : ℝ := Real.log (16 / 13) / kR
  have ht₂_pos : 0 < t₂ := div_pos (Real.log_pos (by norm_num)) hk
  have hR_t₂ : recruitmentInput 1 kR t₂ = 3 / 16 := by
    rw [recruitmentInput_def, show -kR * t₂ = -Real.log (16 / 13) by
      dsimp only [t₂]; field_simp [hk.ne'], Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hopt_eq : centeredGateOpt p.a p.b p.c = 3 / 16 := by
    dsimp only [p]; rw [centeredGateOpt_def]; norm_num
  have hG_pos : ∀ s ∈ Ioo 0 t₂, 0 < p.eval (recruitmentInput 1 kR s) := fun s hs ↦ by
    have hRs0 : 0 < recruitmentInput 1 kR s := by
      rw [← recruitmentInput_zero 1 kR]; exact strictMono_recruitmentInput one_pos hk hs.1
    have hRs_lt : recruitmentInput 1 kR s < centeredGateOpt p.a p.b p.c := by
      have hlt := strictMono_recruitmentInput one_pos hk hs.2
      rw [hR_t₂, ← hopt_eq] at hlt; exact hlt
    rw [← p.eval_zero, GateParam.eval_eq_centeredGate, GateParam.eval_eq_centeredGate]
    refine strictMonoOn_centeredGate_Icc (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) p.c
      ⟨by norm_num [p], by rw [hopt_eq]; norm_num⟩ ⟨by dsimp only [p]; linarith, hRs_lt.le⟩ hRs0
  have hp1_neg : p.eval 1 < 0 := by
    rw [GateParam.eval_def]; dsimp only [p]
    rw [show (1 / 16 + 1 : ℝ) = 17 / 16 by norm_num, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    linarith [show Real.sqrt (17 / 16) < 5 / 4 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  exact hasRiseThenFall_relaxationConv_drive (y₀ := y₀) hτ hB ht₂_pos
    ((continuous_gateParam_eval (by norm_num [p])).comp (continuous_recruitmentInput 1 kR)) hG_pos
    (((continuous_gateParam_eval (by norm_num [p])).continuousAt).tendsto.comp
      (tendsto_recruitmentInput_atTop 1 hk)) hp1_neg

/-! ### 3. LaCroix Linker Model and EML-ODE Embedding -/

/-- LaCroix stoichiometric linker denominator `D_N(S) = S^N + ∑_{n=1}^N n * S^(N - n)`. -/
noncomputable def linkerDenom (N : ℕ) (S : ℝ) : ℝ :=
  S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n)

/-- Defining equality for `linkerDenom`. -/
theorem linkerDenom_def (N : ℕ) (S : ℝ) :
    linkerDenom N S = S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n) := rfl

/-- LaCroix fully occupied linker response `Φ_N(S) = S / (S^N + ∑_{n=1}^N n * S^(N - n))`. -/
noncomputable def linkerPhi (N : ℕ) (S : ℝ) : ℝ :=
  S / (S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n))

/-- Defining equality for `linkerPhi`. -/
theorem linkerPhi_def (N : ℕ) (S : ℝ) :
    linkerPhi N S = S / (S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n)) := rfl

/-- Pointwise evaluation formula for `linkerPhi`. -/
@[grind =] theorem linkerPhi_apply (N : ℕ) (S : ℝ) :
    linkerPhi N S = S / (S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n)) := rfl

/-- Relation between `linkerPhi` and `linkerDenom`. -/
theorem linkerPhi_eq_div_linkerDenom (N : ℕ) (S : ℝ) :
    linkerPhi N S = S / linkerDenom N S := rfl

/-- Value at `S = 0`: `linkerPhi N 0 = 0`. -/
@[simp, grind =] theorem linkerPhi_zero (N : ℕ) : linkerPhi N 0 = 0 := by simp [linkerPhi_def]

/-- Strict positivity of the linker denominator for `1 ≤ N` and `0 ≤ S`. -/
theorem linkerPhi_denom_pos {N : ℕ} (hN : 1 ≤ N) {S : ℝ} (hS : 0 ≤ S) :
    0 < S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n) := by
  have hterm : (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n) :=
    (by simp : (N : ℝ) = (N : ℝ) * S ^ (N - N)).trans_le (Finset.single_le_sum
      (fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hS _))
      (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩))
  linarith [pow_nonneg hS N, show (0 : ℝ) < N from Nat.cast_pos.mpr hN]

/-- Nonnegativity of `linkerPhi N S` for `1 ≤ N` and `0 ≤ S`. -/
theorem linkerPhi_nonneg {N : ℕ} (hN : 1 ≤ N) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ linkerPhi N S :=
  div_nonneg hS (linkerPhi_denom_pos hN hS).le

/-- Explicit formula `linkerPhi 1 S = S / (S + 1)`. -/
theorem linkerPhi_one (S : ℝ) : linkerPhi 1 S = S / (S + 1) := by rw [linkerPhi_def]; simp

/-- Explicit formula `linkerPhi 2 S = S / (S ^ 2 + S + 2)`. -/
theorem linkerPhi_two (S : ℝ) : linkerPhi 2 S = S / (S ^ 2 + S + 2) := by
  rw [linkerPhi_def, Finset.sum_Icc_succ_top (by norm_num),
    Finset.sum_Icc_succ_top (by norm_num)]; simp; ring

/-- Explicit formula `linkerPhi 4 S = S / (S ^ 4 + S ^ 3 + 2 * S ^ 2 + 3 * S + 4)`. -/
theorem linkerPhi_four (S : ℝ) :
    linkerPhi 4 S = S / (S ^ 4 + S ^ 3 + 2 * S ^ 2 + 3 * S + 4) := by
  rw [linkerPhi_def, Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num)]; simp; ring

/-- Strict monotonicity of `linkerPhi 1` on `[0, ∞)`. -/
theorem strictMonoOn_linkerPhi_one : StrictMonoOn (linkerPhi 1) (Ici 0) := by
  intro x hx y hy hxy
  rw [linkerPhi_one, linkerPhi_one, div_lt_div_iff₀ (by linarith [mem_Ici.mp hx])
    (by linarith [mem_Ici.mp hy])]
  nlinarith

/-- Monotonicity of `linkerPhi 1` on `[0, ∞)`. -/
theorem monotoneOn_linkerPhi_one : MonotoneOn (linkerPhi 1) (Ici 0) :=
  strictMonoOn_linkerPhi_one.monotoneOn

/-- `linkerPhi 1` cannot rise and then fall on `[0, ∞)`. -/
theorem not_hasRiseThenFall_linkerPhi_one : ¬ HasRiseThenFall (linkerPhi 1) (Ici 0) :=
  not_hasRiseThenFall_of_monotoneOn monotoneOn_linkerPhi_one

/-- Derivative numerator `N - (N - 1) * S^N - ∑_{n=1}^{N-2} n * (N - n - 1) * S^(N - n)`. -/
noncomputable def linkerPhiNumDeriv (N : ℕ) (S : ℝ) : ℝ :=
  (N : ℝ) - ((N - 1 : ℕ) : ℝ) * S ^ N -
    ∑ n ∈ Finset.Icc 1 (N - 2), (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * S ^ (N - n)

/-- Defining equality for `linkerPhiNumDeriv`. -/
theorem linkerPhiNumDeriv_def (N : ℕ) (S : ℝ) :
    linkerPhiNumDeriv N S = (N : ℝ) - ((N - 1 : ℕ) : ℝ) * S ^ N -
      ∑ n ∈ Finset.Icc 1 (N - 2), (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * S ^ (N - n) := rfl

private lemma hasDerivAt_linkerDenom (N : ℕ) (S : ℝ) :
    HasDerivAt (linkerDenom N) ((N : ℝ) * S ^ (N - 1) +
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (((N - n : ℕ) : ℝ) * S ^ (N - n - 1))) S := by
  rw [show linkerDenom N = fun x ↦ x ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * x ^ (N - n) from
    funext (linkerDenom_def N)]
  exact (hasDerivAt_pow N S).add (HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_pow (N - n) S).const_mul (n : ℝ))

private lemma linkerDenom_sub_mul_deriv {N : ℕ} (hN : 1 ≤ N) (S : ℝ) :
    linkerDenom N S - S * ((N : ℝ) * S ^ (N - 1) +
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (((N - n : ℕ) : ℝ) * S ^ (N - n - 1))) =
      linkerPhiNumDeriv N S := by
  rcases N with _ | _ | k
  · omega
  · rw [linkerDenom_def, linkerPhiNumDeriv_def]; simp
  have hpowN : S * ((↑(k + 2) : ℝ) * S ^ (k + 1)) = (↑(k + 2) : ℝ) * S ^ (k + 2) := by
    rw [← mul_left_comm, ← pow_succ']
  have hsum_denom : ∑ n ∈ Finset.Icc 1 (k + 2), (n : ℝ) * S ^ (k + 2 - n) =
      (∑ n ∈ Finset.Icc 1 k, (n : ℝ) * S ^ (k + 2 - n)) + (↑(k + 1) : ℝ) * S + ↑(k + 2) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp [show k + 2 - (k + 1) = 1 by omega]; ring
  have hsum_deriv :
      ∑ n ∈ Finset.Icc 1 (k + 2), (n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * S ^ (k + 2 - n - 1)) =
        (∑ n ∈ Finset.Icc 1 k, (n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * S ^ (k + 2 - n - 1))) +
          (↑(k + 1) : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp [show k + 2 - (k + 1) = 1 by omega]
  have hsum_comb : (∑ n ∈ Finset.Icc 1 k, (n : ℝ) * S ^ (k + 2 - n)) -
        S * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * S ^ (k + 2 - n - 1)) =
      -(∑ n ∈ Finset.Icc 1 k, (n : ℝ) * ((k + 2 - n - 1 : ℕ) : ℝ) * S ^ (k + 2 - n)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ k := (Finset.mem_Icc.mp hn).2
    have hpow : S * S ^ (k + 2 - n - 1) = S ^ (k + 2 - n) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcast : ((k + 2 - n - 1 : ℕ) : ℝ) = ((k + 2 - n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k + 2 - n)]; simp
    calc (n : ℝ) * S ^ (k + 2 - n) -
          S * ((n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * S ^ (k + 2 - n - 1)))
      _ = (n : ℝ) * S ^ (k + 2 - n) -
            (n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * (S * S ^ (k + 2 - n - 1))) := by ring
      _ = -((n : ℝ) * ((k + 2 - n - 1 : ℕ) : ℝ) * S ^ (k + 2 - n)) := by rw [hpow, hcast]; ring
  rw [linkerDenom_def, linkerPhiNumDeriv_def]
  simp only [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl, show k + 2 - 1 = k + 1 from rfl]
  rw [hsum_denom, hsum_deriv, mul_add, mul_add, hpowN]
  have hcastk : (↑(k + 2) : ℝ) = (↑(k + 1) : ℝ) + 1 := by push_cast; ring
  have hr : S ^ (k + 2) + ((∑ n ∈ Finset.Icc 1 k, (n : ℝ) * S ^ (k + 2 - n)) +
      (↑(k + 1) : ℝ) * S + ↑(k + 2)) - ((↑(k + 2) : ℝ) * S ^ (k + 2) +
      (S * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * S ^ (k + 2 - n - 1)) +
        S * ↑(k + 1))) = ↑(k + 2) + (1 - (↑(k + 2) : ℝ)) * S ^ (k + 2) +
      ((∑ n ∈ Finset.Icc 1 k, (n : ℝ) * S ^ (k + 2 - n)) - S *
        ∑ n ∈ Finset.Icc 1 k, (n : ℝ) * (((k + 2 - n : ℕ) : ℝ) * S ^ (k + 2 - n - 1))) := by
    ring
  rw [hr, hsum_comb, hcastk]; ring

/-- **Exact derivative of `linkerPhi N`**:
`(linkerPhi N)'(S) = linkerPhiNumDeriv N S / (linkerDenom N S) ^ 2`. -/
theorem hasDerivAt_linkerPhi {N : ℕ} (hN : 1 ≤ N) {S : ℝ} (hS : 0 ≤ S) :
    HasDerivAt (linkerPhi N) (linkerPhiNumDeriv N S / (linkerDenom N S) ^ 2) S := by
  rw [show linkerPhi N = fun x ↦ x / linkerDenom N x from funext (linkerPhi_eq_div_linkerDenom N)]
  refine ((hasDerivAt_id' S).div (hasDerivAt_linkerDenom N S)
    (linkerPhi_denom_pos hN hS).ne').congr_deriv ?_
  rw [one_mul, linkerDenom_sub_mul_deriv hN S]

/-- Continuity of `linkerPhi N` on `[0, ∞)` for `1 ≤ N`. -/
theorem continuousOn_linkerPhi {N : ℕ} (hN : 1 ≤ N) : ContinuousOn (linkerPhi N) (Ici 0) :=
  fun _ hS ↦ (hasDerivAt_linkerPhi hN hS).continuousAt.continuousWithinAt

/-- Value at `S = 0` for `2 ≤ N`: `linkerPhiNumDeriv N 0 = N`. -/
theorem linkerPhiNumDeriv_zero {N : ℕ} (hN : 2 ≤ N) : linkerPhiNumDeriv N 0 = (N : ℝ) := by
  rw [linkerPhiNumDeriv_def, zero_pow (by omega : N ≠ 0), mul_zero, sub_zero]
  have hzero : ∑ n ∈ Finset.Icc 1 (N - 2),
      (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * (0 : ℝ) ^ (N - n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hn).2; omega : N - n ≠ 0), mul_zero]
  rw [hzero, sub_zero]

/-- Continuity of `linkerPhiNumDeriv N`. -/
theorem continuous_linkerPhiNumDeriv (N : ℕ) : Continuous (linkerPhiNumDeriv N) := by
  rw [show linkerPhiNumDeriv N = fun S ↦ (N : ℝ) - ((N - 1 : ℕ) : ℝ) * S ^ N -
    ∑ n ∈ Finset.Icc 1 (N - 2), (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * S ^ (N - n) from
      funext (linkerPhiNumDeriv_def N)]
  exact (continuous_const.sub (continuous_const.mul (continuous_pow N))).sub
    (continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_pow (N - n)))

/-- For `2 ≤ N`, `linkerPhiNumDeriv N` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_linkerPhiNumDeriv {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (linkerPhiNumDeriv N) (Ici 0) := by
  intro x hx y hy hxy; rw [linkerPhiNumDeriv_def, linkerPhiNumDeriv_def]
  have hmain_lt : ((N - 1 : ℕ) : ℝ) * x ^ N < ((N - 1 : ℕ) : ℝ) * y ^ N :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy (mem_Ici.mp hx) (by omega))
      (Nat.cast_pos.mpr (by omega))
  have hsum_le : ∑ n ∈ Finset.Icc 1 (N - 2), (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * x ^ (N - n) ≤
      ∑ n ∈ Finset.Icc 1 (N - 2), (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * y ^ (N - n) :=
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mem_Ici.mp hx) hxy.le _) (mul_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg _))
  linarith

/-- At `S = 2` with `2 ≤ N`, `linkerPhiNumDeriv N 2 < 0`. -/
theorem linkerPhiNumDeriv_two_neg {N : ℕ} (hN : 2 ≤ N) : linkerPhiNumDeriv N 2 < 0 := by
  rw [linkerPhiNumDeriv_def]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 (N - 2),
      (n : ℝ) * ((N - n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N - n) := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  have hpow_real : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hcoeff_ge : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]

/-- Existence and uniqueness of the positive root of `linkerPhiNumDeriv N` in `(0, 2)`. -/
theorem existsUnique_linkerPhiNumDeriv_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∃! S : ℝ, 0 ≤ S ∧ linkerPhiNumDeriv N S = 0 := by
  have h0 : 0 < linkerPhiNumDeriv N 0 := by
    rw [linkerPhiNumDeriv_zero hN]; exact Nat.cast_pos.mpr (by omega)
  obtain ⟨S, hS_mem, hS_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2)
    (continuous_linkerPhiNumDeriv N).continuousOn ⟨(linkerPhiNumDeriv_two_neg hN).le, h0.le⟩
  refine ⟨S, ⟨hS_mem.1, hS_eq⟩, fun S' ⟨hS'_nn, hS'_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictAntiOn_linkerPhiNumDeriv hN hS'_nn hS_mem.1 hlt]
  · linarith [strictAntiOn_linkerPhiNumDeriv hN hS_mem.1 hS'_nn hgt]

/-- Unique positive maximizer `S_* ∈ (0, 2)` of `linkerPhi N` on `[0, ∞)` for `N ≥ 2`. -/
noncomputable def linkerPhiOpt (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then Classical.choose (existsUnique_linkerPhiNumDeriv_eq_zero hN).exists else 0

/-- For `2 ≤ N`, `linkerPhiNumDeriv N (linkerPhiOpt N) = 0`. -/
theorem linkerPhiNumDeriv_linkerPhiOpt {N : ℕ} (hN : 2 ≤ N) :
    linkerPhiNumDeriv N (linkerPhiOpt N) = 0 := by
  rw [linkerPhiOpt, dite_eq_left hN]
  exact (Classical.choose_spec (existsUnique_linkerPhiNumDeriv_eq_zero hN).exists).2

/-- For `2 ≤ N`, `0 ≤ linkerPhiOpt N`. -/
theorem linkerPhiOpt_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ linkerPhiOpt N := by
  rw [linkerPhiOpt, dite_eq_left hN]
  exact (Classical.choose_spec (existsUnique_linkerPhiNumDeriv_eq_zero hN).exists).1

/-- For `2 ≤ N`, `0 < linkerPhiOpt N`. -/
theorem linkerPhiOpt_pos {N : ℕ} (hN : 2 ≤ N) : 0 < linkerPhiOpt N := by
  refine lt_of_le_of_ne (linkerPhiOpt_nonneg hN) fun heq ↦ ?_
  have h0 := linkerPhiNumDeriv_linkerPhiOpt hN; rw [← heq, linkerPhiNumDeriv_zero hN] at h0
  linarith [show (0 : ℝ) < N from Nat.cast_pos.mpr (by omega)]

/-- For `2 ≤ N`, `linkerPhiOpt N < 2`. -/
theorem linkerPhiOpt_lt_two {N : ℕ} (hN : 2 ≤ N) : linkerPhiOpt N < 2 := by
  by_contra hge
  have hanti := (strictAntiOn_linkerPhiNumDeriv hN).antitoneOn (by norm_num : (2 : ℝ) ∈ Ici 0)
    (linkerPhiOpt_nonneg hN) (not_lt.mp hge)
  linarith [linkerPhiNumDeriv_two_neg hN, linkerPhiNumDeriv_linkerPhiOpt hN]

/-- Characterization of the unique positive critical point of `linkerPhi N` for `2 ≤ N`. -/
theorem linkerPhiNumDeriv_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) {S : ℝ} (hS : 0 ≤ S) :
    linkerPhiNumDeriv N S = 0 ↔ S = linkerPhiOpt N :=
  ⟨fun h ↦ (existsUnique_linkerPhiNumDeriv_eq_zero hN).unique ⟨hS, h⟩
    ⟨linkerPhiOpt_nonneg hN, linkerPhiNumDeriv_linkerPhiOpt hN⟩,
    by rintro rfl; exact linkerPhiNumDeriv_linkerPhiOpt hN⟩

/-- Explicit maximizer `linkerPhiOpt 2 = Real.sqrt 2`. -/
theorem linkerPhiOpt_two : linkerPhiOpt 2 = Real.sqrt 2 := by
  symm; refine (linkerPhiNumDeriv_eq_zero_iff (by norm_num) (Real.sqrt_nonneg 2)).mp ?_
  rw [linkerPhiNumDeriv_def]; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Unimodality (rising branch): `linkerPhi N` is strictly increasing on `[0, linkerPhiOpt N]`. -/
theorem strictMonoOn_linkerPhi_Icc {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (linkerPhi N) (Icc 0 (linkerPhiOpt N)) := by
  have hN1 : 1 ≤ N := by omega
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (linkerPhiOpt N))
    (f' := fun S ↦ linkerPhiNumDeriv N S / (linkerDenom N S) ^ 2)
    ((continuousOn_linkerPhi hN1).mono Icc_subset_Ici_self)
    (fun S hS ↦ by
      rw [interior_Icc] at hS; exact (hasDerivAt_linkerPhi hN1 hS.1.le).hasDerivWithinAt)
    fun S hS ↦ ?_
  rw [interior_Icc] at hS
  have hnum : 0 < linkerPhiNumDeriv N S := by
    rw [← linkerPhiNumDeriv_linkerPhiOpt hN]
    exact strictAntiOn_linkerPhiNumDeriv hN hS.1.le (linkerPhiOpt_nonneg hN) hS.2
  exact div_pos hnum (pow_pos (linkerPhi_denom_pos hN1 hS.1.le) 2)

/-- Unimodality (falling branch): `linkerPhi N` is strictly decreasing on `[linkerPhiOpt N, ∞)`. -/
theorem strictAntiOn_linkerPhi_Ici {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (linkerPhi N) (Ici (linkerPhiOpt N)) := by
  have hN1 : 1 ≤ N := by omega
  have hopt_nn := linkerPhiOpt_nonneg hN
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (linkerPhiOpt N))
    (f' := fun S ↦ linkerPhiNumDeriv N S / (linkerDenom N S) ^ 2)
    ((continuousOn_linkerPhi hN1).mono (Ici_subset_Ici.mpr hopt_nn))
    (fun S hS ↦ by
      rw [interior_Ici] at hS
      exact (hasDerivAt_linkerPhi hN1 (hopt_nn.trans hS.le)).hasDerivWithinAt)
    fun S hS ↦ ?_
  rw [interior_Ici] at hS
  have hnum : linkerPhiNumDeriv N S < 0 := by
    rw [← linkerPhiNumDeriv_linkerPhiOpt hN]
    exact strictAntiOn_linkerPhiNumDeriv hN hopt_nn (hopt_nn.trans hS.le) hS
  exact div_neg_of_neg_of_pos hnum (pow_pos (linkerPhi_denom_pos hN1 (hopt_nn.trans hS.le)) 2)

/-- Strict global maximum of `linkerPhi N` on `[0, ∞)` at `linkerPhiOpt N` for `2 ≤ N`. -/
theorem linkerPhi_lt_linkerPhiOpt {N : ℕ} (hN : 2 ≤ N) {S : ℝ} (hS : 0 ≤ S)
    (hne : S ≠ linkerPhiOpt N) : linkerPhi N S < linkerPhi N (linkerPhiOpt N) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_linkerPhi_Icc hN ⟨hS, hlt.le⟩ ⟨linkerPhiOpt_nonneg hN, le_rfl⟩ hlt
  · exact strictAntiOn_linkerPhi_Ici hN (mem_Ici.mpr le_rfl) hgt.le hgt

/-- Global maximum bound `linkerPhi N S ≤ linkerPhi N (linkerPhiOpt N)` for `2 ≤ N`, `0 ≤ S`. -/
theorem linkerPhi_le_linkerPhiOpt {N : ℕ} (hN : 2 ≤ N) {S : ℝ} (hS : 0 ≤ S) :
    linkerPhi N S ≤ linkerPhi N (linkerPhiOpt N) := by
  rcases eq_or_ne S (linkerPhiOpt N) with rfl | hne
  · exact le_rfl
  · exact (linkerPhi_lt_linkerPhiOpt hN hS hne).le

/-- **Non-monotonicity and overshoot of `linkerPhi N` for all `N ≥ 2`**. -/
theorem linkerPhi_hasRiseThenFall {N : ℕ} (hN : 2 ≤ N) : HasRiseThenFall (linkerPhi N) (Ici 0) := by
  have hN1 : 1 ≤ N := by omega
  let S₃ : ℝ := (N : ℝ) ^ 2 + 2
  have hS3_gt_one : 1 < S₃ := by
    have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    dsimp only [S₃]; nlinarith
  have hden1_le : (1 : ℝ) + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (1 : ℝ) ^ (N - n) ≤
      (N : ℝ) ^ 2 + 1 := by
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (1 : ℝ) ^ (N - n) ≤ (N : ℝ) ^ 2 := by
      calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (1 : ℝ) ^ (N - n) = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) := by
            simp
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) :=
            Finset.sum_le_sum fun _ hn ↦ Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
        _ = (N : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]; ring
    linarith
  have hphi1_ge : 1 / ((N : ℝ) ^ 2 + 1) ≤ linkerPhi N 1 := by
    rw [linkerPhi_def, one_pow]
    exact div_le_div_of_nonneg_left zero_le_one
      (by simpa using linkerPhi_denom_pos hN1 zero_le_one) hden1_le
  have hphi3_le : linkerPhi N S₃ ≤ 1 / S₃ := by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S₃ ^ (N - n) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by positivity) _)
    have hden3_ge : S₃ * S₃ ≤ S₃ ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S₃ ^ (N - n) := by
      linarith [pow_le_pow_right₀ hS3_gt_one.le hN, show S₃ ^ 2 = S₃ * S₃ by ring]
    rw [linkerPhi_def]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden3_ge).trans_eq
      (by field_simp)
  have hfrac : 1 / S₃ < 1 / ((N : ℝ) ^ 2 + 1) := by
    dsimp [S₃]; exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hphi1_pos : 0 < linkerPhi N 1 := by
    rw [linkerPhi_def]; exact div_pos one_pos (linkerPhi_denom_pos hN1 zero_le_one)
  exact ⟨0, mem_Ici.mpr le_rfl, 1, mem_Ici.mpr zero_le_one, S₃, mem_Ici.mpr (by positivity),
    zero_lt_one, hS3_gt_one, by linarith [linkerPhi_zero N], by linarith⟩

/-- For all `N ≥ 2`, `linkerPhi N` is not monotone on `[0, ∞)`. -/
theorem linkerPhi_not_monotoneOn {N : ℕ} (hN : 2 ≤ N) : ¬ MonotoneOn (linkerPhi N) (Ici 0) :=
  fun hm ↦ not_hasRiseThenFall_of_monotoneOn hm (linkerPhi_hasRiseThenFall hN)

/-- For all `N ≥ 2`, `linkerPhi N` is not antitone on `[0, ∞)`. -/
theorem linkerPhi_not_antitoneOn {N : ℕ} (hN : 2 ≤ N) : ¬ AntitoneOn (linkerPhi N) (Ici 0) :=
  fun ha ↦ not_hasRiseThenFall_of_antitoneOn ha (linkerPhi_hasRiseThenFall hN)

/-- Asymptotic decay `linkerPhi N S → 0` as `S → +∞` for `N ≥ 2`. -/
theorem tendsto_linkerPhi_atTop {N : ℕ} (hN : 2 ≤ N) : Tendsto (linkerPhi N) atTop (𝓝 0) := by
  have hinv : Tendsto (fun S : ℝ ↦ 1 / S) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun S hS ↦
      linkerPhi_nonneg (by omega) (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) _)
  have hden_ge : S * S ≤ S ^ N + ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * S ^ (N - n) := by
    linarith [pow_le_pow_right₀ hS hN, show S ^ 2 = S * S by ring]
  rw [linkerPhi_def]
  exact (div_le_div_of_nonneg_left (by linarith) (by nlinarith) hden_ge).trans_eq
    (by field_simp [show S ≠ 0 by linarith])

/-- Instantaneous drive `1 + A * (Φ_N(S_D(t)) - Φ_N(S₀))` of the LaCroix linker ODE. -/
noncomputable def lacroixLinkerDrive (A S₀ q D kR : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  1 + A * (linkerPhi N (S₀ + recruitmentInput (q * D) kR t) - linkerPhi N S₀)

/-- Defining equality for `lacroixLinkerDrive`. -/
theorem lacroixLinkerDrive_def (A S₀ q D kR : ℝ) (N : ℕ) (t : ℝ) :
    lacroixLinkerDrive A S₀ q D kR N t =
      1 + A * (linkerPhi N (S₀ + recruitmentInput (q * D) kR t) - linkerPhi N S₀) := rfl

/-- Initial value `lacroixLinkerDrive A S₀ q D kR N 0 = 1`. -/
@[simp, grind =] theorem lacroixLinkerDrive_zero (A S₀ q D kR : ℝ) (N : ℕ) :
    lacroixLinkerDrive A S₀ q D kR N 0 = 1 := by simp [lacroixLinkerDrive_def]

/-- Convolution solution of the LaCroix linker ODE with normalized baseline `y_D(0) = 1`. -/
noncomputable def lacroixLinkerSol (τ A S₀ q D kR : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  relaxationConv τ (lacroixLinkerDrive A S₀ q D kR N) 1 t

/-- Defining equality for `lacroixLinkerSol`. -/
theorem lacroixLinkerSol_def (τ A S₀ q D kR : ℝ) (N : ℕ) (t : ℝ) :
    lacroixLinkerSol τ A S₀ q D kR N t =
      relaxationConv τ (lacroixLinkerDrive A S₀ q D kR N) 1 t := rfl

/-- Normalized initial condition `y_D(0) = 1` of `lacroixLinkerSol`. -/
@[simp, grind =] theorem lacroixLinkerSol_zero (τ A S₀ q D kR : ℝ) (N : ℕ) :
    lacroixLinkerSol τ A S₀ q D kR N 0 = 1 := relaxationConv_zero τ _ 1

private lemma continuousOn_lacroixLinkerDrive (A : ℝ) {S₀ q D kR : ℝ} (hS₀ : 0 ≤ S₀)
    (hq : 0 ≤ q) (hD : 0 ≤ D) (hk : 0 ≤ kR) {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (lacroixLinkerDrive A S₀ q D kR N) (Ici 0) := by
  rw [show lacroixLinkerDrive A S₀ q D kR N = fun t ↦ 1 + A * (linkerPhi N
    (S₀ + recruitmentInput (q * D) kR t) - linkerPhi N S₀) from funext
      (lacroixLinkerDrive_def A S₀ q D kR N)]
  exact continuousOn_const.add (continuousOn_const.mul (((continuousOn_linkerPhi hN).comp
    (continuous_const.add (continuous_recruitmentInput (q * D) kR)).continuousOn fun _ ht ↦
      add_nonneg hS₀ (recruitmentInput_nonneg (mul_nonneg hq hD) hk ht)).sub continuousOn_const))

/-- Well-posedness of the LaCroix linker ODE on `[0, ∞)` with normalized initial value `1`. -/
theorem isRelaxationSol_lacroixLinkerSol {τ : ℝ} (hτ : 0 < τ) (A : ℝ) {S₀ q D kR : ℝ}
    (hS₀ : 0 ≤ S₀) (hq : 0 ≤ q) (hD : 0 ≤ D) (hk : 0 ≤ kR) {N : ℕ} (hN : 1 ≤ N) :
    IsRelaxationSol τ (lacroixLinkerDrive A S₀ q D kR N) 1 (lacroixLinkerSol τ A S₀ q D kR N) :=
  isRelaxationSol_relaxationConv hτ (continuousOn_lacroixLinkerDrive A hS₀ hq hD hk hN) 1

/-- Uniqueness on `[0, ∞)` for the LaCroix linker ODE. -/
theorem eqOn_lacroixLinkerSol_of_isRelaxationSol {τ : ℝ} (hτ : 0 < τ) (A : ℝ) {S₀ q D kR : ℝ}
    (hS₀ : 0 ≤ S₀) (hq : 0 ≤ q) (hD : 0 ≤ D) (hk : 0 ≤ kR) {N : ℕ} (hN : 1 ≤ N)
    {y : ℝ → ℝ} (hy : IsRelaxationSol τ (lacroixLinkerDrive A S₀ q D kR N) 1 y) :
    EqOn y (lacroixLinkerSol τ A S₀ q D kR N) (Ici 0) :=
  eqOn_relaxationConv_of_isRelaxationSol hτ (continuousOn_lacroixLinkerDrive A hS₀ hq hD hk hN) hy

/-- Pre-stimulus stationary normalization: `(lacroixLinkerSol)'(0) = 0`. -/
theorem hasDerivWithinAt_lacroixLinkerSol_zero {τ : ℝ} (hτ : 0 < τ) (A : ℝ) {S₀ q D kR : ℝ}
    (hS₀ : 0 ≤ S₀) (hq : 0 ≤ q) (hD : 0 ≤ D) (hk : 0 ≤ kR) {N : ℕ} (hN : 1 ≤ N) :
    HasDerivWithinAt (lacroixLinkerSol τ A S₀ q D kR N) 0 (Ici 0) 0 := by
  have hd := (isRelaxationSol_lacroixLinkerSol hτ A hS₀ hq hD hk hN).hasDerivWithinAt
    (mem_Ici.mpr le_rfl)
  rw [lacroixLinkerSol_zero, lacroixLinkerDrive_zero] at hd; simpa using hd

/-- Continuity of `EMLExpr.eval params` on `ℝ` whenever `0 ≤ (params i).a` for all `i`. -/
theorem continuous_emlExpr_eval : ∀ (e : EMLExpr) (params : Fin e.gateCount → GateParam),
    (∀ i, 0 ≤ (params i).a) → Continuous (e.eval params)
  | .varR, _, _ => continuous_id
  | .gate e, params, hp => by
      rw [show (EMLExpr.gate e).eval params = fun x ↦ (params ⟨0, Nat.succ_pos _⟩).eval
        (e.eval (fun i ↦ params i.succ) x) from funext (EMLExpr.eval_gate e params)]
      exact (continuous_gateParam_eval (hp ⟨0, Nat.succ_pos _⟩)).comp
        (continuous_emlExpr_eval e (fun i ↦ params i.succ) (fun i ↦ hp i.succ))
  | .add e₁ e₂, params, hp => by
      rw [show (EMLExpr.add e₁ e₂).eval params = fun x ↦ e₁.eval (fun i ↦ params
        (Fin.castAdd e₂.gateCount i)) x + e₂.eval (fun i ↦ params
        (Fin.natAdd e₁.gateCount i)) x from funext (EMLExpr.eval_add e₁ e₂ params)]
      exact (continuous_emlExpr_eval e₁ _ fun i ↦ hp _).add
        (continuous_emlExpr_eval e₂ _ fun i ↦ hp _)

/-- Convolution solution of `τ * y_D' = -y_D + 1 + B * e.eval params (D * (1 - exp (-k * t)))`. -/
noncomputable def lacroixEMLOdeSol (τ B k D : ℝ) (e : EMLExpr)
    (params : Fin e.gateCount → GateParam) (t : ℝ) : ℝ :=
  relaxationConv τ (fun s ↦ 1 + B * e.eval params (recruitmentInput D k s)) 1 t

/-- Defining equality for `lacroixEMLOdeSol`. -/
theorem lacroixEMLOdeSol_def (τ B k D : ℝ) (e : EMLExpr)
    (params : Fin e.gateCount → GateParam) (t : ℝ) : lacroixEMLOdeSol τ B k D e params t =
      relaxationConv τ (fun s ↦ 1 + B * e.eval params (recruitmentInput D k s)) 1 t := rfl

/-- Initial normalization `y_D(0) = 1` for `lacroixEMLOdeSol`. -/
@[simp, grind =] theorem lacroixEMLOdeSol_zero (τ B k D : ℝ) (e : EMLExpr)
    (params : Fin e.gateCount → GateParam) :
    lacroixEMLOdeSol τ B k D e params 0 = 1 := relaxationConv_zero τ _ 1

private lemma continuous_lacroixEMLDrive (B k D : ℝ) (e : EMLExpr)
    {params : Fin e.gateCount → GateParam} (hp : ∀ i, 0 ≤ (params i).a) :
    Continuous (fun s ↦ 1 + B * e.eval params (recruitmentInput D k s)) :=
  continuous_const.add (continuous_const.mul
    ((continuous_emlExpr_eval e params hp).comp (continuous_recruitmentInput D k)))

/-- Well-posedness of the kinetic EML-grammar ODE on `[0, ∞)` (`0 < τ`, `0 ≤ (params i).a`). -/
theorem isRelaxationSol_lacroixEMLOdeSol {τ : ℝ} (hτ : 0 < τ) (B k D : ℝ) (e : EMLExpr)
    {params : Fin e.gateCount → GateParam} (hp : ∀ i, 0 ≤ (params i).a) :
    IsRelaxationSol τ (fun s ↦ 1 + B * e.eval params (recruitmentInput D k s)) 1
      (lacroixEMLOdeSol τ B k D e params) :=
  isRelaxationSol_relaxationConv hτ (continuous_lacroixEMLDrive B k D e hp).continuousOn 1

/-- Uniqueness on `[0, ∞)` for the kinetic EML-grammar ODE. -/
theorem eqOn_lacroixEMLOdeSol_of_isRelaxationSol {τ : ℝ} (hτ : 0 < τ) (B k D : ℝ) (e : EMLExpr)
    {params : Fin e.gateCount → GateParam} (hp : ∀ i, 0 ≤ (params i).a) {y : ℝ → ℝ}
    (hy : IsRelaxationSol τ (fun s ↦ 1 + B * e.eval params (recruitmentInput D k s)) 1 y) :
    EqOn y (lacroixEMLOdeSol τ B k D e params) (Ici 0) :=
  eqOn_relaxationConv_of_isRelaxationSol hτ
    (continuous_lacroixEMLDrive B k D e hp).continuousOn hy

/-- Pre-stimulus stationary normalization at `t = 0` for `lacroixEMLOdeSol`. -/
theorem hasDerivWithinAt_lacroixEMLOdeSol_zero {τ : ℝ} (hτ : 0 < τ) (B k D : ℝ) (e : EMLExpr)
    {params : Fin e.gateCount → GateParam} (hp : ∀ i, 0 ≤ (params i).a)
    (he0 : e.eval params 0 = 0) :
    HasDerivWithinAt (lacroixEMLOdeSol τ B k D e params) 0 (Ici 0) 0 := by
  have hd := (isRelaxationSol_lacroixEMLOdeSol hτ B k D e hp).hasDerivWithinAt (mem_Ici.mpr le_rfl)
  rw [lacroixEMLOdeSol_zero, recruitmentInput_zero, he0] at hd; simpa using hd

/-- Selected two-gate LaCroix EML-ODE solution (`emlTwoGateSum`, `G₁(R) + G₂(R)`). -/
noncomputable def lacroixSelectedEMLSol (τ B k D : ℝ) (params : Fin 2 → GateParam) (t : ℝ) : ℝ :=
  lacroixEMLOdeSol τ B k D emlTwoGateSum params t

/-- Expanded evaluation of `lacroixSelectedEMLSol` matching `G₁(R) + G₂(R)`. -/
theorem lacroixSelectedEMLSol_eq (τ B k D : ℝ) (params : Fin 2 → GateParam) (t : ℝ) :
    lacroixSelectedEMLSol τ B k D params t = relaxationConv τ
      (fun s ↦ 1 + B * ((params 0).eval (recruitmentInput D k s) +
        (params 1).eval (recruitmentInput D k s))) 1 t := by
  dsimp only [lacroixSelectedEMLSol, lacroixEMLOdeSol]; simp_rw [emlTwoGateSum_eval]

/-- Instantiation of `lacroixSelectedEMLSol` on `lacroixGateParams` (`t = 0` stationary). -/
theorem isRelaxationSol_lacroixSelectedEMLSol_lacroixGateParams {τ : ℝ} (hτ : 0 < τ)
    (B k D : ℝ) : IsRelaxationSol τ
      (fun s ↦ 1 + B * emlTwoGateSum.eval lacroixGateParams (recruitmentInput D k s)) 1
      (lacroixSelectedEMLSol τ B k D lacroixGateParams) ∧
    HasDerivWithinAt (lacroixSelectedEMLSol τ B k D lacroixGateParams) 0 (Ici 0) 0 := by
  have hp : ∀ i : Fin 2, 0 ≤ (lacroixGateParams i).a := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) ≤ 102 / 100; norm_num
    · change (0 : ℝ) ≤ 808 / 1000; norm_num
  exact ⟨isRelaxationSol_lacroixEMLOdeSol hτ B k D emlTwoGateSum hp,
    hasDerivWithinAt_lacroixEMLOdeSol_zero hτ B k D emlTwoGateSum hp
      (by simp [emlTwoGateSum_eval])⟩

/-! ### 4. Higher-Order Centered EML Cascade and Linear Readout -/

/-- Recursive exact convolution solution of the centered higher-order EML cascade. -/
noncomputable def emlCascadeSol (R : ℝ → ℝ) (gates : ℕ → GateParam)
    (τ zInit : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => R
  | k + 1 => relaxationConv (τ (k + 1))
      (fun s ↦ (gates (k + 1)).eval (emlCascadeSol R gates τ zInit k s)) (zInit (k + 1))

/-- Base layer `k = 0` of `emlCascadeSol`. -/
@[simp, grind =] theorem emlCascadeSol_zero (R : ℝ → ℝ) (gates : ℕ → GateParam)
    (τ zInit : ℕ → ℝ) : emlCascadeSol R gates τ zInit 0 = R := rfl

/-- Inductive layer `k + 1` of `emlCascadeSol`. -/
theorem emlCascadeSol_succ (R : ℝ → ℝ) (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) (k : ℕ) :
    emlCascadeSol R gates τ zInit (k + 1) = relaxationConv (τ (k + 1))
      (fun s ↦ (gates (k + 1)).eval (emlCascadeSol R gates τ zInit k s)) (zInit (k + 1)) := rfl

/-- Initial value at `t = 0` for positive cascade layers `1 ≤ k`. -/
@[simp, grind =] theorem emlCascadeSol_apply_zero (R : ℝ → ℝ) (gates : ℕ → GateParam)
    (τ zInit : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) : emlCascadeSol R gates τ zInit k 0 = zInit k := by
  cases k with | zero => omega | succ m => simp [emlCascadeSol_succ]

/-- Linear readout `y_K(t) = β₀ + ∑_{j=1}^K β_j * z_j(t)` of a depth-`K` cascade. -/
noncomputable def emlCascadeReadout (β₀ : ℝ) (β : ℕ → ℝ) (K : ℕ)
    (z : ℕ → ℝ → ℝ) (t : ℝ) : ℝ := β₀ + ∑ j ∈ Finset.Icc 1 K, β j * z j t

/-- Defining equality for `emlCascadeReadout`. -/
theorem emlCascadeReadout_def (β₀ : ℝ) (β : ℕ → ℝ) (K : ℕ) (z : ℕ → ℝ → ℝ) (t : ℝ) :
    emlCascadeReadout β₀ β K z t = β₀ + ∑ j ∈ Finset.Icc 1 K, β j * z j t := rfl

/-- Pointwise evaluation formula for `emlCascadeReadout`. -/
@[grind =] theorem emlCascadeReadout_apply (β₀ : ℝ) (β : ℕ → ℝ) (K : ℕ) (z : ℕ → ℝ → ℝ)
    (t : ℝ) : emlCascadeReadout β₀ β K z t = β₀ + ∑ j ∈ Finset.Icc 1 K, β j * z j t := rfl

/-- Initial value at `t = 0` of `emlCascadeReadout` along `emlCascadeSol`. -/
@[simp] theorem emlCascadeReadout_emlCascadeSol_zero (R : ℝ → ℝ) (gates : ℕ → GateParam)
    (τ zInit : ℕ → ℝ) (β₀ : ℝ) (β : ℕ → ℝ) (K : ℕ) :
    emlCascadeReadout β₀ β K (emlCascadeSol R gates τ zInit) 0 =
      β₀ + ∑ j ∈ Finset.Icc 1 K, β j * zInit j := by
  rw [emlCascadeReadout_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [emlCascadeSol_apply_zero R gates τ zInit (Finset.mem_Icc.mp hj).1]

/-- **Cascade continuity and sequential ODE solvability** on `[0, ∞)`. -/
theorem isRelaxationSol_emlCascadeSol {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) {K : ℕ}
    (hpar : ∀ k ∈ Finset.Icc 1 K, 0 < τ k ∧ 0 ≤ (gates k).a) :
    (∀ k ≤ K, ContinuousOn (emlCascadeSol R gates τ zInit k) (Ici 0)) ∧
      (∀ k ∈ Finset.Icc 1 K,
        IsRelaxationSol (τ k) (fun s ↦ (gates k).eval (emlCascadeSol R gates τ zInit (k - 1) s))
          (zInit k) (emlCascadeSol R gates τ zInit k)) := by
  have hcont : ∀ k ≤ K, ContinuousOn (emlCascadeSol R gates τ zInit k) (Ici 0) := by
    intro k hk; induction k with
    | zero => exact hR
    | succ m ih =>
        obtain ⟨hτ, ha⟩ := hpar (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩)
        exact (isRelaxationSol_relaxationConv hτ ((continuous_gateParam_eval ha).comp_continuousOn
          (ih (Nat.le_of_succ_le hk))) (zInit (m + 1))).continuousOn
  refine ⟨hcont, fun k hk ↦ ?_⟩
  rcases Finset.mem_Icc.mp hk with ⟨_, hkK⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨hτ, ha⟩ := hpar m.succ hk
  rw [Nat.succ_sub_one, emlCascadeSol_succ]
  exact isRelaxationSol_relaxationConv hτ ((continuous_gateParam_eval ha).comp_continuousOn
    (hcont m (Nat.le_of_succ_le hkK))) (zInit m.succ)

/-- **Sequential uniqueness of the EML cascade** on `[0, ∞)` for every `k ≤ K`. -/
theorem eqOn_emlCascadeSol_of_isRelaxationSol {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) {K : ℕ}
    (hpar : ∀ k ∈ Finset.Icc 1 K, 0 < τ k ∧ 0 ≤ (gates k).a)
    {z : ℕ → ℝ → ℝ} (hz0 : EqOn (z 0) R (Ici 0)) (hz : ∀ k ∈ Finset.Icc 1 K,
      IsRelaxationSol (τ k) (fun s ↦ (gates k).eval (z (k - 1) s)) (zInit k) (z k)) :
    ∀ k ≤ K, EqOn (z k) (emlCascadeSol R gates τ zInit k) (Ici 0) := by
  have hcont := (isRelaxationSol_emlCascadeSol hR gates τ zInit hpar).1
  intro k hk; induction k with
  | zero => exact hz0
  | succ m ih =>
      have hmK : m ≤ K := Nat.le_of_succ_le hk
      have hmem : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩
      obtain ⟨hτ, ha⟩ := hpar (m + 1) hmem
      rw [emlCascadeSol_succ]
      exact eqOn_relaxationConv_of_isRelaxationSol hτ
        ((continuous_gateParam_eval ha).comp_continuousOn (hcont m hmK))
        ((hz (m + 1) hmem).congr_drive fun s hs ↦ congrArg (gates (m + 1)).eval (ih hmK hs))

/-- Continuity on `[0, ∞)` of `emlCascadeReadout` along `emlCascadeSol`. -/
theorem continuousOn_emlCascadeReadout {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) (β₀ : ℝ) (β : ℕ → ℝ) {K : ℕ}
    (hpar : ∀ k ∈ Finset.Icc 1 K, 0 < τ k ∧ 0 ≤ (gates k).a) :
    ContinuousOn (emlCascadeReadout β₀ β K (emlCascadeSol R gates τ zInit)) (Ici 0) := by
  rw [show emlCascadeReadout β₀ β K (emlCascadeSol R gates τ zInit) = fun t ↦
    β₀ + ∑ j ∈ Finset.Icc 1 K, β j * emlCascadeSol R gates τ zInit j t from
      funext (emlCascadeReadout_def _ _ _ _)]
  exact continuousOn_const.add (continuousOn_finsetSum _ fun j hj ↦ continuousOn_const.mul
    ((isRelaxationSol_emlCascadeSol hR gates τ zInit hpar).1 j (Finset.mem_Icc.mp hj).2))

/-- Forward derivative of `emlCascadeReadout` along `emlCascadeSol` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_emlCascadeReadout {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) (β₀ : ℝ) (β : ℕ → ℝ) {K : ℕ}
    (hpar : ∀ k ∈ Finset.Icc 1 K, 0 < τ k ∧ 0 ≤ (gates k).a) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (emlCascadeReadout β₀ β K (emlCascadeSol R gates τ zInit))
      (∑ j ∈ Finset.Icc 1 K, β j * ((-emlCascadeSol R gates τ zInit j t +
        (gates j).eval (emlCascadeSol R gates τ zInit (j - 1) t)) / τ j)) (Ici 0) t := by
  rw [show emlCascadeReadout β₀ β K (emlCascadeSol R gates τ zInit) = fun s ↦
    β₀ + ∑ j ∈ Finset.Icc 1 K, β j * emlCascadeSol R gates τ zInit j s from
      funext (emlCascadeReadout_def _ _ _ _)]
  exact (HasDerivWithinAt.fun_sum fun j hj ↦ (((isRelaxationSol_emlCascadeSol hR gates τ
    zInit hpar).2 j hj).hasDerivWithinAt ht).const_mul (β j)).const_add β₀

/-- Upstream coordinate selector for the coupled `K`-layer cascade vector ODE on
`EuclideanSpace ℝ (Fin K)`. -/
noncomputable def cascadeUpstream (R : ℝ → ℝ) (t : ℝ) {K : ℕ}
    (u : EuclideanSpace ℝ (Fin K)) (j : Fin K) : ℝ :=
  if hj : j.1 = 0 then R t else u ⟨j.1 - 1, by omega⟩

/-- Triangular vector field on `EuclideanSpace ℝ (Fin K)` for the `K`-layer EML cascade ODE. -/
noncomputable def emlCascadeVectorField (R : ℝ → ℝ) (gates : ℕ → GateParam) (τ : ℕ → ℝ) (K : ℕ)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun j : Fin K ↦
    (-u j + (gates (j.1 + 1)).eval (cascadeUpstream R t u j)) / τ (j.1 + 1)

/-- Initial state vector in `EuclideanSpace ℝ (Fin K)` for the `K`-layer EML cascade. -/
noncomputable def emlCascadeInitVec (zInit : ℕ → ℝ) (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun j : Fin K ↦ zInit (j.1 + 1)

/-- Vector-valued cascade trajectory in `EuclideanSpace ℝ (Fin K)` built from `emlCascadeSol`. -/
noncomputable def emlCascadeVecSol (R : ℝ → ℝ) (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) (K : ℕ)
    (t : ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun j : Fin K ↦ emlCascadeSol R gates τ zInit (j.1 + 1) t

private lemma euclideanSpace_eq_sum_single {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    v = ∑ j : Fin K, v j • EuclideanSpace.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]

/-- **Vector ODE equivalence**: `u : ℝ → EuclideanSpace ℝ (Fin K)` solves
`emlCascadeVectorField` iff each coordinate `s ↦ u s j` solves its scalar relaxation ODE. -/
theorem isGlobalODESolutionIci_emlCascadeVectorField_iff (R : ℝ → ℝ) (gates : ℕ → GateParam)
    (τ zInit : ℕ → ℝ) (K : ℕ) (u : ℝ → EuclideanSpace ℝ (Fin K)) :
    ODE.IsGlobalODESolutionIci (emlCascadeVectorField R gates τ K)
        (emlCascadeInitVec zInit K) u ↔
      ∀ j : Fin K, IsRelaxationSol (τ (j.1 + 1))
        (fun s ↦ (gates (j.1 + 1)).eval (cascadeUpstream R s (u s) j))
        (zInit (j.1 + 1)) (fun s ↦ u s j) := by
  rw [ODE.isGlobalODESolutionIci_iff]; constructor
  · rintro ⟨hcont, hu0, hderiv⟩ j
    let projJ : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ := EuclideanSpace.proj j
    refine ⟨projJ.continuous.comp_continuousOn hcont, ?_, fun t ht ↦ ?_⟩
    · simpa only [emlCascadeInitVec, PiLp.toLp_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v j) hu0
    · simpa only [projJ, EuclideanSpace.coe_proj, Function.comp_def, emlCascadeVectorField,
        PiLp.toLp_apply] using projJ.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
  · intro hcoord
    have hu_eq : ∀ s : ℝ, u s = ∑ j : Fin K, (u s j) • EuclideanSpace.single j (1 : ℝ) :=
      fun s ↦ euclideanSpace_eq_sum_single (u s)
    refine ⟨(continuousOn_finsetSum _ fun j _ ↦
        (hcoord j).continuousOn.smul continuousOn_const).congr fun s _ ↦ hu_eq s,
      by ext j; rw [(hcoord j).apply_zero]; simp [emlCascadeInitVec], fun t ht ↦ ?_⟩
    have hvf_eq : emlCascadeVectorField R gates τ K t (u t) =
        ∑ j : Fin K, ((-u t j + (gates (j.1 + 1)).eval (cascadeUpstream R t (u t) j)) /
          τ (j.1 + 1)) • EuclideanSpace.single j (1 : ℝ) := by
      rw [euclideanSpace_eq_sum_single (emlCascadeVectorField R gates τ K t (u t))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [emlCascadeVectorField]
    rw [hvf_eq]
    exact (HasDerivWithinAt.fun_sum fun j _ ↦
      ((hcoord j).hasDerivWithinAt ht).smul_const (EuclideanSpace.single j (1 : ℝ))).congr
      (fun s _ ↦ hu_eq s) (hu_eq t)

/-- **Global vector ODE solution** for `emlCascadeVecSol` on `[0, ∞)`. -/
theorem isGlobalODESolutionIci_emlCascadeVecSol {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) {K : ℕ}
    (hpar : ∀ k ∈ Finset.Icc 1 K, 0 < τ k ∧ 0 ≤ (gates k).a) :
    ODE.IsGlobalODESolutionIci (emlCascadeVectorField R gates τ K)
      (emlCascadeInitVec zInit K) (emlCascadeVecSol R gates τ zInit K) := by
  rw [isGlobalODESolutionIci_emlCascadeVectorField_iff]
  have hseq := (isRelaxationSol_emlCascadeSol hR gates τ zInit hpar).2
  intro j
  have hdrive_eq : EqOn (fun s ↦ (gates (j.1 + 1)).eval (emlCascadeSol R gates τ zInit j.1 s))
      (fun s ↦ (gates (j.1 + 1)).eval
        (cascadeUpstream R s (emlCascadeVecSol R gates τ zInit K s) j)) (Ici 0) := fun s _ ↦ by
    dsimp only [cascadeUpstream, emlCascadeVecSol]; split_ifs with hj0
    · rw [hj0, emlCascadeSol_zero]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0; simp [hm]
  simpa only [emlCascadeVecSol, PiLp.toLp_apply, Nat.add_sub_cancel] using
    (hseq (j.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)).congr_drive hdrive_eq

/-- **Global vector ODE uniqueness on `[0, ∞)`** (even when `0 < a < 1` lacks global Lipschitz
bounds). -/
theorem eqOn_emlCascadeVecSol_of_isGlobalODESolutionIci {R : ℝ → ℝ} (hR : ContinuousOn R (Ici 0))
    (gates : ℕ → GateParam) (τ zInit : ℕ → ℝ) {K : ℕ}
    (hpar : ∀ k ∈ Finset.Icc 1 K, 0 < τ k ∧ 0 ≤ (gates k).a)
    {u : ℝ → EuclideanSpace ℝ (Fin K)} (hu : ODE.IsGlobalODESolutionIci
      (emlCascadeVectorField R gates τ K) (emlCascadeInitVec zInit K) u) :
    EqOn u (emlCascadeVecSol R gates τ zInit K) (Ici 0) := by
  rw [isGlobalODESolutionIci_emlCascadeVectorField_iff] at hu
  let z : ℕ → ℝ → ℝ := fun k t ↦ if hk : 1 ≤ k ∧ k ≤ K then u t ⟨k - 1, by omega⟩ else R t
  have hz0 : EqOn (z 0) R (Ici 0) := fun t _ ↦ by dsimp only [z]; split_ifs with h <;> [omega; rfl]
  have hz : ∀ k ∈ Finset.Icc 1 K,
      IsRelaxationSol (τ k) (fun s ↦ (gates k).eval (z (k - 1) s)) (zInit k) (z k) := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
    let j : Fin K := ⟨k - 1, by omega⟩
    have hj_add : j.1 + 1 = k := by dsimp only [j]; omega
    have hz_eq : ∀ s, z k s = u s j := fun s ↦ by
      dsimp only [z, j]; split_ifs with h <;> [rfl; omega]
    have hprev_eq : ∀ s, cascadeUpstream R s (u s) j = z (k - 1) s := fun s ↦ by
      dsimp only [cascadeUpstream, z, j]; split_ifs <;> first | rfl | omega
    have hsol_drive := (hu j).congr_drive fun s _ ↦ by
      change (gates (j.1 + 1)).eval (cascadeUpstream R s (u s) j) = (gates k).eval (z (k - 1) s)
      rw [hj_add, hprev_eq s]
    rw [hj_add] at hsol_drive
    refine ⟨hsol_drive.continuousOn.congr fun s _ ↦ hz_eq s,
      by rw [hz_eq 0, hsol_drive.apply_zero], fun t ht ↦ ?_⟩
    exact ((hsol_drive.hasDerivWithinAt ht).congr (fun s _ ↦ hz_eq s) (hz_eq t)).congr_deriv
      (by change (-u t j + (gates k).eval (z (k - 1) t)) / τ k = _; rw [hz_eq t])
  have heq := eqOn_emlCascadeSol_of_isRelaxationSol hR gates τ zInit hpar hz0 hz
  intro t ht; ext j
  have hzk := heq (j.1 + 1) j.isLt ht; dsimp only [z] at hzk
  split_ifs at hzk with h
  · simpa only [emlCascadeVecSol, PiLp.toLp_apply, Nat.add_sub_cancel] using hzk
  · exact absurd ⟨Nat.succ_pos _, j.isLt⟩ h

/-- Explicit non-vacuous benchmark witness: a depth-`2` centered EML cascade with
`0 < a_k < 1` driven by `unitRecruitment (45 / 100)`. -/
theorem emlCascade_depthTwo_witness :
    let R := unitRecruitment (45 / 100)
    let gates : ℕ → GateParam := fun k ↦
      if k = 1 then ⟨45 / 100, 1, 1 / 1000000⟩ else ⟨485 / 1000, 405 / 1000, 8 / 100⟩
    let τ : ℕ → ℝ := fun k ↦ 1 + 55 / 100 * ((k : ℝ) - 1)
    let zInit : ℕ → ℝ := fun _ ↦ 0
    (∀ k ∈ Finset.Icc 1 2,
      IsRelaxationSol (τ k) (fun s ↦ (gates k).eval (emlCascadeSol R gates τ zInit (k - 1) s))
        (zInit k) (emlCascadeSol R gates τ zInit k)) ∧
    ODE.IsGlobalODESolutionIci (emlCascadeVectorField R gates τ 2)
      (emlCascadeInitVec zInit 2) (emlCascadeVecSol R gates τ zInit 2) := by
  intro R gates τ zInit
  have hR : ContinuousOn R (Ici 0) := by
    rw [show R = fun t ↦ 1 - Real.exp (-(45 / 100) * t) from funext (unitRecruitment_apply _)]
    exact (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hpar : ∀ k ∈ Finset.Icc 1 2, 0 < τ k ∧ 0 ≤ (gates k).a := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; interval_cases k <;> norm_num [τ, gates]
  exact ⟨(isRelaxationSol_emlCascadeSol hR gates τ zInit hpar).2,
    isGlobalODESolutionIci_emlCascadeVecSol hR gates τ zInit hpar⟩

end Papers.arxiv_2605_02972
