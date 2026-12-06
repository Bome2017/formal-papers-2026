module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13164.CompletenessKernel
public import Papers.arxiv_2608_13164.PulseInitial
import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modal Time Evolution and Initial-Condition Coefficients of the MCV Problem

This module formalizes the modal time evolution (`ftf`, `eq:MCV-dimless-sol`) and concrete
initial-condition expansion coefficients (Subsections III.A and III.B) of Mátyás Szücs and Tamás
Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`), under standard Lean axioms:

* Exponential modal time coefficient `modeTimeCoeff` and its exact first-order ODE characterization
  `modeTimeCoeff_iff_ode`.
* Single-mode (`singleModeField`, `specialModeField`), finite-sum (`finiteModeSum`), and
  infinite-series (`mcvModalSeries`) solutions to `SolvesDimensionlessMCV`, together with termwise
  differentiation via `hasDerivAt_tsum_of_isPreconnected` and Hilbert-space coefficient extraction
  `mcvModalSeries_coeff_eq_initialCoeff`.
* Homogeneous cooling (`homInitialTemp`, `homInitialFlux`, `initialCoeff_hom`, reality of
  single-mode fields for real and purely imaginary roots) and flash penetration (`flashInitialTemp`,
  `flashInitialFlux`, `initialCoeff_flash`) expansion formulas.

## Main declarations

* `Papers.arxiv_2608_13164.modeTimeCoeff`, `modeTimeCoeff_iff_ode`, `singleModeField`,
  `specialModeField`, `finiteModeSum`, `mcvModalSeries`
* `Papers.arxiv_2608_13164.singleModeField_solvesDimensionlessMCV`,
  `specialModeField_solvesDimensionlessMCV`, `finiteModeSum_solvesDimensionlessMCV`,
  `mcvModalSeries_solvesDimensionlessMCV`, `mcvModalSeries_coeff_eq_initialCoeff`
* `Papers.arxiv_2608_13164.homInitialTemp`, `homInitialFlux`, `initialCoeff_hom`,
  `initialCoeff_hom_im_eq_zero`, `initialCoeff_hom_re_eq_zero_of_re_eq_zero`,
  `singleModeField_hom_im_eq_zero`, `flashInitialTemp`, `flashInitialFlux`, `initialCoeff_flash`

## Source correspondence

* `mcv-dual.tex`, Subsection II.D (`ftf`–`eq:MCV-dimless-sol`, lines 976–1086)
* `mcv-dual.tex`, Subsection III.A (`eq:IC-T-hom`–`eq:MCV-c_n(0)-hom`, lines 1114–1139)
* `mcv-dual.tex`, Subsection III.B (`eq:IC-T-flash`–`eq:MCV-c_n(0)-flash`, lines 1502–1513)

## Formalization Notes

* `mcvModalSeries_solvesDimensionlessMCV` makes explicit the paper's formal termwise-differentiation
  assumption (`mcv-dual.tex`, lines 642–646, *"assuming that the involved formal steps are
  mathematically allowed"*) via a standard Weierstrass M-test summability hypothesis `hM`.
* For purely imaginary roots `ν = i β`, `c_n(0)` is purely imaginary while `c_n(0) Ψ_n(x)` is real.
-/

public section

namespace Papers.arxiv_2608_13164

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Single-mode, finite-sum, and infinite-series time evolution -/

/-- Exponential modal time-evolution coefficient `c₀ e^{μ t}` (`mcv-dual.tex`, line 989). -/
@[nolint defsWithUnderscore]
noncomputable def modeTimeCoeff (c₀ μ : ℂ) (t : ℝ) : ℂ :=
  c₀ * Complex.exp (μ * t)

theorem modeTimeCoeff_def (c₀ μ : ℂ) :
    modeTimeCoeff c₀ μ = fun t : ℝ ↦ c₀ * Complex.exp (μ * t) := by
  rfl

@[simp]
theorem modeTimeCoeff_apply (c₀ μ : ℂ) (t : ℝ) :
    modeTimeCoeff c₀ μ t = c₀ * Complex.exp (μ * t) := by
  rfl

theorem modeTimeCoeff_zero (c₀ μ : ℂ) : modeTimeCoeff c₀ μ 0 = c₀ := by
  simp [modeTimeCoeff_apply]

/-- Derivative of `modeTimeCoeff c₀ μ` at `t : ℝ`. -/
theorem modeTimeCoeff_hasDerivAt (c₀ μ : ℂ) (t : ℝ) :
    HasDerivAt (modeTimeCoeff c₀ μ) (μ * modeTimeCoeff c₀ μ t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * s)) (Complex.exp (μ * t) * μ) t :=
    (((hasDerivAt_id (t : ℂ)).const_mul μ).congr_deriv (mul_one μ)).cexp.comp_ofReal
  exact (hexp.const_mul c₀).congr_deriv (by rw [modeTimeCoeff_apply]; ring)

/-- Exact ODE characterization `c'(t) = μ c(t)` and `c(0) = c₀` on `[0, ∞)` (`mcv-dual.tex`,
line 988). -/
theorem modeTimeCoeff_iff_ode (c₀ μ : ℂ) (c : ℝ → ℂ) :
    (DifferentiableOn ℝ c (Ici 0) ∧ c 0 = c₀ ∧
      ∀ t ∈ Ici (0 : ℝ), derivWithin c (Ici 0) t = μ * c t) ↔
      ∀ t ∈ Ici (0 : ℝ), c t = modeTimeCoeff c₀ μ t := by
  constructor
  · rintro ⟨hdc, hc0, hode⟩ t ht
    let g : ℝ → ℂ := fun s ↦ Complex.exp (-μ * s) * c s
    have hexp : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp (-μ * r))
        (Complex.exp (-μ * s) * (-μ)) s := fun s ↦
      (((hasDerivAt_id (s : ℂ)).const_mul (-μ)).congr_deriv (mul_one (-μ))).cexp.comp_ofReal
    have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs ↦ by
      have hprod := (hexp s).hasDerivWithinAt.mul (hdc s hs).hasDerivWithinAt
      refine hprod.congr_deriv ?_
      rw [hode s hs]
      ring
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (-μ * r))).mul hdc.continuousOn
    have hg_diff : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g 0 s := fun s hs ↦
      (hg_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hg_cont.mono Icc_subset_Ici_self) hg_diff intervalIntegrable_const
    simp only [intervalIntegral.integral_const, sub_zero, smul_zero] at hftc
    have hgt : g t = c₀ := by
      have hg0 : g 0 = c₀ := by simp [g, hc0]
      linear_combination -hftc + hg0
    calc c t = Complex.exp (μ * t) * g t := by
          simp only [g, ← mul_assoc, ← Complex.exp_add]
          have h0 : μ * (t : ℂ) + -μ * (t : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero, one_mul]
      _ = modeTimeCoeff c₀ μ t := by rw [hgt, modeTimeCoeff_apply, mul_comm]
  · intro heq
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt c (μ * modeTimeCoeff c₀ μ t) (Ici 0) t := fun t ht ↦
      (modeTimeCoeff_hasDerivAt c₀ μ t).hasDerivWithinAt.congr (fun s hs ↦ heq s hs) (heq t ht)
    refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
      by rw [heq 0 le_rfl, modeTimeCoeff_zero], fun t ht ↦ ?_⟩
    rw [(hderiv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), heq t ht]

/-- Generic single-mode MCV solution field `c₀ e^{μ(ν) t} Ψ_ν(x)` (`eq:MCV-dimless-sol`). -/
@[nolint defsWithUnderscore]
noncomputable def singleModeField (Bi : ℝ) (ν c₀ : ℂ) (t x : ℝ) : ℂ × ℂ :=
  modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t • rightEigenfn Bi ν x

theorem singleModeField_def (Bi : ℝ) (ν c₀ : ℂ) :
    singleModeField Bi ν c₀ =
      fun t x ↦ modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t • rightEigenfn Bi ν x := by
  rfl

theorem singleModeField_apply (Bi : ℝ) (ν c₀ : ℂ) (t x : ℝ) :
    singleModeField Bi ν c₀ t x =
      modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t • rightEigenfn Bi ν x := by
  rfl

@[simp]
theorem singleModeField_fst (Bi : ℝ) (ν c₀ : ℂ) (t x : ℝ) :
    (singleModeField Bi ν c₀ t x).1 =
      modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t * (rightEigenfn Bi ν x).1 := by
  rfl

@[simp]
theorem singleModeField_snd (Bi : ℝ) (ν c₀ : ℂ) (t x : ℝ) :
    (singleModeField Bi ν c₀ t x).2 =
      modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t * (rightEigenfn Bi ν x).2 := by
  rfl

@[simp]
theorem singleModeField_zero (Bi : ℝ) (ν c₀ : ℂ) (x : ℝ) :
    singleModeField Bi ν c₀ 0 x = c₀ • rightEigenfn Bi ν x := by
  simp [singleModeField_apply]

/-- Special affine-mode MCV solution field `c₀ e^{-t / \hat{τ}} (1, x / \hat{τ})` at
`\hat{τ} Bi = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def specialModeField (τHat : ℝ) (c₀ : ℂ) (t x : ℝ) : ℂ × ℂ :=
  modeTimeCoeff c₀ (-1 / (τHat : ℂ)) t • specialRightEigenfn τHat x

theorem specialModeField_def (τHat : ℝ) (c₀ : ℂ) :
    specialModeField τHat c₀ =
      fun t x ↦ modeTimeCoeff c₀ (-1 / (τHat : ℂ)) t • specialRightEigenfn τHat x := by
  rfl

theorem specialModeField_apply (τHat : ℝ) (c₀ : ℂ) (t x : ℝ) :
    specialModeField τHat c₀ t x =
      modeTimeCoeff c₀ (-1 / (τHat : ℂ)) t • specialRightEigenfn τHat x := by
  rfl

@[simp]
theorem specialModeField_fst (τHat : ℝ) (c₀ : ℂ) (t x : ℝ) :
    (specialModeField τHat c₀ t x).1 =
      modeTimeCoeff c₀ (-1 / (τHat : ℂ)) t * (specialRightEigenfn τHat x).1 := by
  rfl

@[simp]
theorem specialModeField_snd (τHat : ℝ) (c₀ : ℂ) (t x : ℝ) :
    (specialModeField τHat c₀ t x).2 =
      modeTimeCoeff c₀ (-1 / (τHat : ℂ)) t * (specialRightEigenfn τHat x).2 := by
  rfl

@[simp]
theorem specialModeField_zero (τHat : ℝ) (c₀ : ℂ) (x : ℝ) :
    specialModeField τHat c₀ 0 x = c₀ • specialRightEigenfn τHat x := by
  simp [specialModeField_apply]

private theorem isRightEigenpair_solvesDimensionlessMCV {τHat Bi : ℝ} {μ : ℂ} {Ψ : ℝ → ℂ × ℂ}
    (hτ : 0 < τHat) (h : IsRightEigenpair τHat Bi μ Ψ) (c₀ : ℂ) :
    SolvesDimensionlessMCV τHat Bi
      (fun x ↦ (c₀ • Ψ x).1) (fun x ↦ (c₀ • Ψ x).2)
      (fun t x ↦ (modeTimeCoeff c₀ μ t • Ψ x).1)
      (fun t x ↦ (modeTimeCoeff c₀ μ t • Ψ x).2) := by
  have hcomp : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x = -μ * (Ψ x).1 ∧
      derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x = -(1 + (τHat : ℂ) * μ) * (Ψ x).2 :=
    fun x hx ↦ rightEigenpair_componentwise hτ.ne' h hx
  rw [isRightEigenpair_iff, diffOnUnitInterval_iff, rightBC_iff] at h
  rcases h with ⟨⟨hd1, hd2⟩, ⟨hbc0, hbc1⟩, -⟩
  rw [solvesDimensionlessMCV_iff]
  refine ⟨fun t ht x hx ↦ ?_, fun t _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hdt1 : HasDerivWithinAt (fun s ↦ (modeTimeCoeff c₀ μ s • Ψ x).1)
        (μ * modeTimeCoeff c₀ μ t * (Ψ x).1) (Ici 0) t := by
      simpa using ((modeTimeCoeff_hasDerivAt c₀ μ t).mul_const (Ψ x).1).hasDerivWithinAt
    have hdt2 : HasDerivWithinAt (fun s ↦ (modeTimeCoeff c₀ μ s • Ψ x).2)
        (μ * modeTimeCoeff c₀ μ t * (Ψ x).2) (Ici 0) t := by
      simpa using ((modeTimeCoeff_hasDerivAt c₀ μ t).mul_const (Ψ x).2).hasDerivWithinAt
    have hdx1 : HasDerivWithinAt (fun y ↦ (modeTimeCoeff c₀ μ t • Ψ y).1)
        (modeTimeCoeff c₀ μ t * derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x) (Icc 0 1) x := by
      simpa using ((hd1 x hx).hasDerivWithinAt.const_mul (modeTimeCoeff c₀ μ t))
    have hdx2 : HasDerivWithinAt (fun y ↦ (modeTimeCoeff c₀ μ t • Ψ y).2)
        (modeTimeCoeff c₀ μ t * derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x) (Icc 0 1) x := by
      simpa using ((hd2 x hx).hasDerivWithinAt.const_mul (modeTimeCoeff c₀ μ t))
    have hut := uniqueDiffOn_Ici 0 t ht
    have hux := uniqueDiffOn_Icc zero_lt_one x hx
    refine ⟨hdt1.differentiableWithinAt, hdt2.differentiableWithinAt,
      hdx1.differentiableWithinAt, hdx2.differentiableWithinAt, ?_, ?_⟩
    · rw [hdt1.derivWithin hut, hdx2.derivWithin hux, (hcomp x hx).1]; ring
    · rw [hdt2.derivWithin hut, hdx1.derivWithin hux, (hcomp x hx).2]
      simp only [Prod.smul_snd, smul_eq_mul, Complex.coe_algebraMap]; ring
  · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hbc0, mul_zero, hbc1,
      Complex.coe_algebraMap, true_and]; ring
  · simp

/-- Every generic right mode `singleModeField Bi ν c₀` solves `SolvesDimensionlessMCV τHat Bi`. -/
theorem singleModeField_solvesDimensionlessMCV {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ν : ℂ} (hν : ν ≠ 0) (htr : transcendentalEq τHat Bi ν = 0) (c₀ : ℂ) :
    SolvesDimensionlessMCV τHat Bi
      (fun x ↦ (c₀ • rightEigenfn Bi ν x).1) (fun x ↦ (c₀ • rightEigenfn Bi ν x).2)
      (fun t x ↦ (singleModeField Bi ν c₀ t x).1)
      (fun t x ↦ (singleModeField Bi ν c₀ t x).2) := by
  simpa only [singleModeField_apply] using
    isRightEigenpair_solvesDimensionlessMCV hτ (isRightEigenpair_rightEigenfn hτ hBi hν htr) c₀

/-- The special affine mode `specialModeField τHat c₀` solves `SolvesDimensionlessMCV τHat Bi`
when `\hat{τ} Bi = 1`. -/
theorem specialModeField_solvesDimensionlessMCV {τHat Bi : ℝ} (hτ : 0 < τHat) (_hBi : 0 < Bi)
    (hcrit : τHat * Bi = 1) (c₀ : ℂ) :
    SolvesDimensionlessMCV τHat Bi
      (fun x ↦ (c₀ • specialRightEigenfn τHat x).1)
      (fun x ↦ (c₀ • specialRightEigenfn τHat x).2)
      (fun t x ↦ (specialModeField τHat c₀ t x).1)
      (fun t x ↦ (specialModeField τHat c₀ t x).2) := by
  have hpair : IsRightEigenpair τHat Bi (-1 / (τHat : ℂ)) (specialRightEigenfn τHat) :=
    (isRightEigenpair_neg_inv_tauHat_iff hτ).mpr
      ⟨hcrit, 1, one_ne_zero, fun x _ ↦ by simp⟩
  simpa only [specialModeField_apply] using
    isRightEigenpair_solvesDimensionlessMCV hτ hpair c₀

/-- Finite modal superposition `∑_{n ∈ s} c_n(0) e^{μ_n t} Ψ_n(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteModeSum (Bi : ℝ) {ι : Type*} (s : Finset ι) (ν c₀ : ι → ℂ)
    (t x : ℝ) : ℂ × ℂ :=
  ∑ n ∈ s, singleModeField Bi (ν n) (c₀ n) t x

theorem finiteModeSum_def (Bi : ℝ) {ι : Type*} (s : Finset ι) (ν c₀ : ι → ℂ) :
    finiteModeSum Bi s ν c₀ = fun t x ↦ ∑ n ∈ s, singleModeField Bi (ν n) (c₀ n) t x := by
  rfl

theorem finiteModeSum_apply (Bi : ℝ) {ι : Type*} (s : Finset ι) (ν c₀ : ι → ℂ) (t x : ℝ) :
    finiteModeSum Bi s ν c₀ t x = ∑ n ∈ s, singleModeField Bi (ν n) (c₀ n) t x := by
  rfl

@[simp]
theorem finiteModeSum_fst (Bi : ℝ) {ι : Type*} (s : Finset ι) (ν c₀ : ι → ℂ) (t x : ℝ) :
    (finiteModeSum Bi s ν c₀ t x).1 = ∑ n ∈ s, (singleModeField Bi (ν n) (c₀ n) t x).1 := by
  simp [finiteModeSum_apply, Prod.fst_sum]

@[simp]
theorem finiteModeSum_snd (Bi : ℝ) {ι : Type*} (s : Finset ι) (ν c₀ : ι → ℂ) (t x : ℝ) :
    (finiteModeSum Bi s ν c₀ t x).2 = ∑ n ∈ s, (singleModeField Bi (ν n) (c₀ n) t x).2 := by
  simp [finiteModeSum_apply, Prod.snd_sum]

@[simp]
theorem finiteModeSum_zero (Bi : ℝ) {ι : Type*} (s : Finset ι) (ν c₀ : ι → ℂ) (x : ℝ) :
    finiteModeSum Bi s ν c₀ 0 x = ∑ n ∈ s, c₀ n • rightEigenfn Bi (ν n) x := by
  simp [finiteModeSum_apply]

private theorem solvesDimensionlessMCV_zero (τHat Bi : ℝ) :
    SolvesDimensionlessMCV τHat Bi (fun _ ↦ (0 : ℂ)) (fun _ ↦ 0)
      (fun _ _ ↦ (0 : ℂ)) (fun _ _ ↦ 0) := by
  rw [solvesDimensionlessMCV_iff]
  refine ⟨fun _ _ _ _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  refine ⟨differentiableWithinAt_const _, differentiableWithinAt_const _,
    differentiableWithinAt_const _, differentiableWithinAt_const _, ?_, ?_⟩
  · simp [Function.const_def]
  · simp [Function.const_def]

private theorem solvesDimensionlessMCV_add {τHat Bi : ℝ}
    {ϑ₀ χ₀ ϑ₀' χ₀' : ℝ → ℂ} {ϑ χ ϑ' χ' : ℝ → ℝ → ℂ}
    (h1 : SolvesDimensionlessMCV τHat Bi ϑ₀ χ₀ ϑ χ)
    (h2 : SolvesDimensionlessMCV τHat Bi ϑ₀' χ₀' ϑ' χ') :
    SolvesDimensionlessMCV τHat Bi (fun x ↦ ϑ₀ x + ϑ₀' x) (fun x ↦ χ₀ x + χ₀' x)
      (fun t x ↦ ϑ t x + ϑ' t x) (fun t x ↦ χ t x + χ' t x) := by
  rw [solvesDimensionlessMCV_iff] at h1 h2 ⊢
  rcases h1 with ⟨hp1, hb1, hi1⟩
  rcases h2 with ⟨hp2, hb2, hi2⟩
  refine ⟨fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hp1 t ht x hx with ⟨d1, d2, d3, d4, e1, e2⟩
    rcases hp2 t ht x hx with ⟨d1', d2', d3', d4', e1', e2'⟩
    have hut := uniqueDiffOn_Ici 0 t ht
    have hux := uniqueDiffOn_Icc zero_lt_one x hx
    have ha1 : derivWithin (fun s ↦ ϑ s x + ϑ' s x) (Ici 0) t =
        derivWithin (fun s ↦ ϑ s x) (Ici 0) t + derivWithin (fun s ↦ ϑ' s x) (Ici 0) t :=
      (d1.hasDerivWithinAt.add d1'.hasDerivWithinAt).derivWithin hut
    have ha2 : derivWithin (fun s ↦ χ s x + χ' s x) (Ici 0) t =
        derivWithin (fun s ↦ χ s x) (Ici 0) t + derivWithin (fun s ↦ χ' s x) (Ici 0) t :=
      (d2.hasDerivWithinAt.add d2'.hasDerivWithinAt).derivWithin hut
    have ha3 : derivWithin (fun y ↦ ϑ t y + ϑ' t y) (Icc 0 1) x =
        derivWithin (fun y ↦ ϑ t y) (Icc 0 1) x + derivWithin (fun y ↦ ϑ' t y) (Icc 0 1) x :=
      (d3.hasDerivWithinAt.add d3'.hasDerivWithinAt).derivWithin hux
    have ha4 : derivWithin (fun y ↦ χ t y + χ' t y) (Icc 0 1) x =
        derivWithin (fun y ↦ χ t y) (Icc 0 1) x + derivWithin (fun y ↦ χ' t y) (Icc 0 1) x :=
      (d4.hasDerivWithinAt.add d4'.hasDerivWithinAt).derivWithin hux
    refine ⟨d1.add d1', d2.add d2', d3.add d3', d4.add d4', ?_, ?_⟩
    · rw [ha1, ha4, e1, e1']; ring
    · rw [ha2, ha3]; linear_combination e2 + e2'
  · rcases hb1 t ht with ⟨b1, b2⟩
    rcases hb2 t ht with ⟨b1', b2'⟩
    exact ⟨by rw [b1, b1', add_zero], by rw [b2, b2']; ring⟩
  · rcases hi1 x hx with ⟨i1, i2⟩
    rcases hi2 x hx with ⟨i1', i2'⟩
    exact ⟨by rw [i1, i1'], by rw [i2, i2']⟩

/-- Every finite modal superposition `finiteModeSum Bi s ν c₀` solves
`SolvesDimensionlessMCV τHat Bi`. -/
theorem finiteModeSum_solvesDimensionlessMCV {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ι : Type*} (s : Finset ι) {ν c₀ : ι → ℂ}
    (hroots : ∀ n ∈ s, ν n ≠ 0 ∧ transcendentalEq τHat Bi (ν n) = 0) :
    SolvesDimensionlessMCV τHat Bi
      (fun x ↦ (∑ n ∈ s, c₀ n • rightEigenfn Bi (ν n) x).1)
      (fun x ↦ (∑ n ∈ s, c₀ n • rightEigenfn Bi (ν n) x).2)
      (fun t x ↦ (finiteModeSum Bi s ν c₀ t x).1)
      (fun t x ↦ (finiteModeSum Bi s ν c₀ t x).2) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa [finiteModeSum_apply] using solvesDimensionlessMCV_zero τHat Bi
  | @insert k s hk ih =>
    have hsingle := singleModeField_solvesDimensionlessMCV hτ hBi
      (hroots k (Finset.mem_insert_self k s)).1 (hroots k (Finset.mem_insert_self k s)).2 (c₀ k)
    have hrest := ih fun n hn ↦ hroots n (Finset.mem_insert_of_mem hn)
    simpa only [Finset.sum_insert hk, Prod.fst_add, Prod.snd_add, finiteModeSum_fst,
      finiteModeSum_snd] using solvesDimensionlessMCV_add hsingle hrest

/-- Infinite eigenmode series solution `(ϑ, χ)(t, x) = ∑_{n=0}^∞ c_n(0) e^{μ_n t} Ψ_n(x)`
(`eq:MCV-dimless-sol`, line 1080). -/
@[nolint defsWithUnderscore]
noncomputable def mcvModalSeries (Bi : ℝ) (ν c₀ : ℕ → ℂ) (t x : ℝ) : ℂ × ℂ :=
  (∑' n, (singleModeField Bi (ν n) (c₀ n) t x).1,
   ∑' n, (singleModeField Bi (ν n) (c₀ n) t x).2)

theorem mcvModalSeries_def (Bi : ℝ) (ν c₀ : ℕ → ℂ) :
    mcvModalSeries Bi ν c₀ = fun t x ↦
      (∑' n, (singleModeField Bi (ν n) (c₀ n) t x).1,
       ∑' n, (singleModeField Bi (ν n) (c₀ n) t x).2) := by
  rfl

theorem mcvModalSeries_apply (Bi : ℝ) (ν c₀ : ℕ → ℂ) (t x : ℝ) :
    mcvModalSeries Bi ν c₀ t x =
      (∑' n, (singleModeField Bi (ν n) (c₀ n) t x).1,
       ∑' n, (singleModeField Bi (ν n) (c₀ n) t x).2) := by
  rfl

@[simp]
theorem mcvModalSeries_fst (Bi : ℝ) (ν c₀ : ℕ → ℂ) (t x : ℝ) :
    (mcvModalSeries Bi ν c₀ t x).1 = ∑' n, (singleModeField Bi (ν n) (c₀ n) t x).1 := by
  rfl

@[simp]
theorem mcvModalSeries_snd (Bi : ℝ) (ν c₀ : ℕ → ℂ) (t x : ℝ) :
    (mcvModalSeries Bi ν c₀ t x).2 = ∑' n, (singleModeField Bi (ν n) (c₀ n) t x).2 := by
  rfl

@[simp]
theorem mcvModalSeries_zero (Bi : ℝ) (ν c₀ : ℕ → ℂ) (x : ℝ) :
    mcvModalSeries Bi ν c₀ 0 x =
      (∑' n, (c₀ n • rightEigenfn Bi (ν n) x).1, ∑' n, (c₀ n • rightEigenfn Bi (ν n) x).2) := by
  simp [mcvModalSeries_apply]

private theorem norm_exp_eigenvalue_le {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ν : ℂ} (hν : InRootHalfPlane ν) (htr : transcendentalEq τHat Bi ν = 0)
    {t : ℝ} (ht : t ∈ Ioi (-1 : ℝ)) :
    ‖Complex.exp (eigenvalueOfRoot Bi ν * t)‖ ≤ Real.exp (-(eigenvalueOfRoot Bi ν).re) := by
  have hre : (eigenvalueOfRoot Bi ν).re < 0 :=
    rightEigenpair_re_lt_zero hτ hBi (isRightEigenpair_rightEigenfn hτ hBi hν.ne_zero htr)
  rw [Complex.norm_exp, show (eigenvalueOfRoot Bi ν * (t : ℂ)).re =
      (eigenvalueOfRoot Bi ν).re * t by simp]
  exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht])

private theorem cosh_im_mul_le {ν : ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2) :
    Real.cosh (ν * (x : ℂ)).im ≤ Real.cosh (2 * |ν.im|) := by
  have habsx : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have him : |(ν * (x : ℂ)).im| ≤ 2 * |ν.im| := by
    rw [show (ν * (x : ℂ)).im = ν.im * x by simp, abs_mul, mul_comm |ν.im| |x|]
    exact mul_le_mul_of_nonneg_right habsx (abs_nonneg _)
  exact Real.cosh_le_cosh.mpr (him.trans_eq (abs_of_nonneg (by positivity)).symm)

private theorem singleMode_majorant_bounds {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ν c₀ : ℂ} (hν : InRootHalfPlane ν) (htr : transcendentalEq τHat Bi ν = 0)
    {t : ℝ} (ht : t ∈ Ioi (-1 : ℝ)) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2) :
    let M : ℝ := ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) *
      (1 + ‖eigenvalueOfRoot Bi ν‖) * (1 + ‖Complex.tan ν‖ / Bi) *
      (1 + ‖ν‖) * Real.cosh (2 * |ν.im|)
    ‖(singleModeField Bi ν c₀ t x).1‖ ≤ M ∧
      ‖(singleModeField Bi ν c₀ t x).2‖ ≤ M ∧
      ‖eigenvalueOfRoot Bi ν * (singleModeField Bi ν c₀ t x).1‖ ≤ M ∧
      ‖eigenvalueOfRoot Bi ν * (singleModeField Bi ν c₀ t x).2‖ ≤ M ∧
      ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t *
        (-(Complex.tan ν / (Bi : ℂ)) * Complex.sin (ν * x) * ν)‖ ≤ M ∧
      ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t * (Complex.cos (ν * x) * ν)‖ ≤ M := by
  intro M
  have hexp : ‖Complex.exp (eigenvalueOfRoot Bi ν * t)‖ ≤
      Real.exp (-(eigenvalueOfRoot Bi ν).re) := norm_exp_eigenvalue_le hτ hBi hν htr ht
  have hcos : ‖Complex.cos (ν * x)‖ ≤ Real.cosh (2 * |ν.im|) :=
    (PaperLib.Complex.norm_cos_le_cosh_im _).trans (cosh_im_mul_le hx)
  have hsin : ‖Complex.sin (ν * x)‖ ≤ Real.cosh (2 * |ν.im|) :=
    (PaperLib.Complex.norm_sin_le_cosh_im _).trans (cosh_im_mul_le hx)
  have htan : ‖Complex.tan ν / (Bi : ℂ)‖ = ‖Complex.tan ν‖ / Bi := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hBi.le]
  have hmt : ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t‖ ≤
      ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) := by
    rw [modeTimeCoeff_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
  have h1μ : 1 ≤ 1 + ‖eigenvalueOfRoot Bi ν‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hμ_le : ‖eigenvalueOfRoot Bi ν‖ ≤ 1 + ‖eigenvalueOfRoot Bi ν‖ := by linarith
  have htan_le : ‖Complex.tan ν‖ / Bi ≤ 1 + ‖Complex.tan ν‖ / Bi := by linarith
  have h1tan : 1 ≤ 1 + ‖Complex.tan ν‖ / Bi := by
    linarith [div_nonneg (norm_nonneg (Complex.tan ν)) hBi.le]
  have hν_le : ‖ν‖ ≤ 1 + ‖ν‖ := by linarith
  have h1ν : 1 ≤ 1 + ‖ν‖ := by linarith [norm_nonneg ν]
  have hcosh_nn : 0 ≤ Real.cosh (2 * |ν.im|) := (Real.cosh_pos _).le
  have hM1 : ‖(singleModeField Bi ν c₀ t x).1‖ ≤
      ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * 1 *
        (1 + ‖Complex.tan ν‖ / Bi) * 1 * Real.cosh (2 * |ν.im|) := by
    rw [singleModeField_fst, norm_mul, rightEigenfn_fst, norm_mul, htan]
    calc ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t‖ *
          (‖Complex.tan ν‖ / Bi * ‖Complex.cos (ν * x)‖)
        ≤ (‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re)) *
            ((1 + ‖Complex.tan ν‖ / Bi) * Real.cosh (2 * |ν.im|)) := by gcongr
      _ = _ := by ring
  have hM2 : ‖(singleModeField Bi ν c₀ t x).2‖ ≤
      ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * 1 * 1 * 1 * Real.cosh (2 * |ν.im|) := by
    rw [singleModeField_snd, norm_mul, rightEigenfn_snd]
    calc ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t‖ * ‖Complex.sin (ν * x)‖
        ≤ (‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re)) * Real.cosh (2 * |ν.im|) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hM1.trans (by dsimp only [M]; gcongr)
  · exact hM2.trans (by dsimp only [M]; gcongr)
  · rw [norm_mul]
    calc ‖eigenvalueOfRoot Bi ν‖ * ‖(singleModeField Bi ν c₀ t x).1‖
        ≤ (1 + ‖eigenvalueOfRoot Bi ν‖) *
            (‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * 1 *
              (1 + ‖Complex.tan ν‖ / Bi) * 1 * Real.cosh (2 * |ν.im|)) := by gcongr
      _ = ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * (1 + ‖eigenvalueOfRoot Bi ν‖) *
            (1 + ‖Complex.tan ν‖ / Bi) * 1 * Real.cosh (2 * |ν.im|) := by ring
      _ ≤ M := by dsimp only [M]; gcongr
  · rw [norm_mul]
    calc ‖eigenvalueOfRoot Bi ν‖ * ‖(singleModeField Bi ν c₀ t x).2‖
        ≤ (1 + ‖eigenvalueOfRoot Bi ν‖) *
            (‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * 1 * 1 * 1 *
              Real.cosh (2 * |ν.im|)) := by gcongr
      _ = ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * (1 + ‖eigenvalueOfRoot Bi ν‖) *
            1 * 1 * Real.cosh (2 * |ν.im|) := by ring
      _ ≤ M := by dsimp only [M]; gcongr
  · rw [norm_mul, norm_mul, norm_mul, norm_neg, htan]
    calc ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t‖ *
          (‖Complex.tan ν‖ / Bi * ‖Complex.sin (ν * x)‖ * ‖ν‖)
        ≤ (‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re)) *
            ((1 + ‖Complex.tan ν‖ / Bi) * Real.cosh (2 * |ν.im|) * (1 + ‖ν‖)) := by gcongr
      _ = ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * 1 * (1 + ‖Complex.tan ν‖ / Bi) *
            (1 + ‖ν‖) * Real.cosh (2 * |ν.im|) := by ring
      _ ≤ M := by dsimp only [M]; gcongr
  · rw [norm_mul, norm_mul]
    calc ‖modeTimeCoeff c₀ (eigenvalueOfRoot Bi ν) t‖ * (‖Complex.cos (ν * x)‖ * ‖ν‖)
        ≤ (‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re)) *
            (Real.cosh (2 * |ν.im|) * (1 + ‖ν‖)) := by gcongr
      _ = ‖c₀‖ * Real.exp (-(eigenvalueOfRoot Bi ν).re) * 1 * 1 * (1 + ‖ν‖) *
            Real.cosh (2 * |ν.im|) := by ring
      _ ≤ M := by dsimp only [M]; gcongr

/-- Infinite-series solution theorem (`mcv-dual.tex`, eqs. `ftf`, `eq:MCV-dimless-sol`, lines
979–1086): under the Weierstrass M-test summability bound, termwise differentiation via
`hasDerivAt_tsum_of_isPreconnected` proves `mcvModalSeries` satisfies `SolvesDimensionlessMCV`. -/
theorem mcvModalSeries_solvesDimensionlessMCV {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ν c₀ : ℕ → ℂ} (hroots : ∀ n, InRootHalfPlane (ν n) ∧ transcendentalEq τHat Bi (ν n) = 0)
    (hM : Summable (fun n : ℕ ↦ ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot Bi (ν n)).re) *
      (1 + ‖eigenvalueOfRoot Bi (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / Bi) *
      (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|))) :
    SolvesDimensionlessMCV τHat Bi
      (fun x ↦ ∑' n, (c₀ n • rightEigenfn Bi (ν n) x).1)
      (fun x ↦ ∑' n, (c₀ n • rightEigenfn Bi (ν n) x).2)
      (fun t x ↦ (mcvModalSeries Bi ν c₀ t x).1)
      (fun t x ↦ (mcvModalSeries Bi ν c₀ t x).2) := by
  have hBic : (Bi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBi.ne'
  let M : ℕ → ℝ := fun n ↦ ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot Bi (ν n)).re) *
    (1 + ‖eigenvalueOfRoot Bi (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / Bi) *
    (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|)
  have h0_t : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  have h0_x : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  rw [solvesDimensionlessMCV_iff]
  refine ⟨fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun x _ ↦ ?_⟩
  · have ht_o : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ici.mp ht])
    have hx_o : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs10 : Summable fun n ↦ (singleModeField Bi (ν n) (c₀ n) 0 x).1 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 h0_t hx_o).1
    have hs20 : Summable fun n ↦ (singleModeField Bi (ν n) (c₀ n) 0 x).2 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 h0_t hx_o).2.1
    have hs1x0 : Summable fun n ↦ (singleModeField Bi (ν n) (c₀ n) t 0).1 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o h0_x).1
    have hs2x0 : Summable fun n ↦ (singleModeField Bi (ν n) (c₀ n) t 0).2 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o h0_x).2.1
    have hdt1 : HasDerivAt (fun s ↦ (mcvModalSeries Bi ν c₀ s x).1)
        (∑' n, eigenvalueOfRoot Bi (ν n) * (singleModeField Bi (ν n) (c₀ n) t x).1) t :=
      (hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioi isPreconnected_Ioi
        (fun n s _ ↦ ((modeTimeCoeff_hasDerivAt (c₀ n) (eigenvalueOfRoot Bi (ν n)) s).mul_const
          (rightEigenfn Bi (ν n) x).1).congr_deriv (by rw [singleModeField_fst]; ring))
        (fun n s hs ↦
          (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 hs hx_o).2.2.1)
        h0_t hs10 ht_o).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp)
    have hdt2 : HasDerivAt (fun s ↦ (mcvModalSeries Bi ν c₀ s x).2)
        (∑' n, eigenvalueOfRoot Bi (ν n) * (singleModeField Bi (ν n) (c₀ n) t x).2) t :=
      (hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioi isPreconnected_Ioi
        (fun n s _ ↦ ((modeTimeCoeff_hasDerivAt (c₀ n) (eigenvalueOfRoot Bi (ν n)) s).mul_const
          (rightEigenfn Bi (ν n) x).2).congr_deriv (by rw [singleModeField_snd]; ring))
        (fun n s hs ↦
          (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 hs hx_o).2.2.2.1)
        h0_t hs20 ht_o).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp)
    have hd_cos : ∀ (n : ℕ) (y : ℝ),
        HasDerivAt (fun z : ℝ ↦ (singleModeField Bi (ν n) (c₀ n) t z).1)
          (modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
            (-(Complex.tan (ν n) / (Bi : ℂ)) * Complex.sin (ν n * y) * ν n)) y := fun n y ↦ by
      have hc : HasDerivAt (fun z : ℝ ↦ Complex.cos (ν n * z))
          (-Complex.sin (ν n * y) * ν n) y :=
        (((hasDerivAt_id (y : ℂ)).const_mul (ν n)).congr_deriv (mul_one _)).ccos.comp_ofReal
      exact ((hc.const_mul (modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
        (Complex.tan (ν n) / (Bi : ℂ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          simp [rightEigenfn_fst]; ring)).congr_deriv (by ring)
    have hd_sin : ∀ (n : ℕ) (y : ℝ),
        HasDerivAt (fun z : ℝ ↦ (singleModeField Bi (ν n) (c₀ n) t z).2)
          (modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
            (Complex.cos (ν n * y) * ν n)) y := fun n y ↦ by
      have hs : HasDerivAt (fun z : ℝ ↦ Complex.sin (ν n * z))
          (Complex.cos (ν n * y) * ν n) y :=
        (((hasDerivAt_id (y : ℂ)).const_mul (ν n)).congr_deriv (mul_one _)).csin.comp_ofReal
      exact (hs.const_mul
        (modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [rightEigenfn_snd])
    have hdx1 : HasDerivAt (fun y ↦ (mcvModalSeries Bi ν c₀ t y).1)
        (∑' n, modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
          (-(Complex.tan (ν n) / (Bi : ℂ)) * Complex.sin (ν n * x) * ν n)) x :=
      (hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo
        (fun n (y : ℝ) _ ↦ hd_cos n y)
        (fun n y hy ↦
          (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o hy).2.2.2.2.1)
        h0_x hs1x0 hx_o).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp)
    have hdx2 : HasDerivAt (fun y ↦ (mcvModalSeries Bi ν c₀ t y).2)
        (∑' n, modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
          (Complex.cos (ν n * x) * ν n)) x :=
      (hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo
        (fun n (y : ℝ) _ ↦ hd_sin n y)
        (fun n y hy ↦
          (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o hy).2.2.2.2.2)
        h0_x hs2x0 hx_o).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp)
    have hut := uniqueDiffOn_Ici 0 t ht
    have hux := uniqueDiffOn_Icc zero_lt_one x hx
    have hs_t2 : Summable fun n ↦ eigenvalueOfRoot Bi (ν n) *
        (singleModeField Bi (ν n) (c₀ n) t x).2 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o hx_o).2.2.2.1
    have hs_x2 : Summable fun n ↦ (singleModeField Bi (ν n) (c₀ n) t x).2 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o hx_o).2.1
    refine ⟨hdt1.hasDerivWithinAt.differentiableWithinAt,
      hdt2.hasDerivWithinAt.differentiableWithinAt,
      hdx1.hasDerivWithinAt.differentiableWithinAt,
      hdx2.hasDerivWithinAt.differentiableWithinAt, ?_, ?_⟩
    · rw [hdt1.hasDerivWithinAt.derivWithin hut, hdx2.hasDerivWithinAt.derivWithin hux, ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      have hcos : Complex.cos (ν n) ≠ 0 :=
        cos_ne_zero_of_transcendentalEq (hroots n).1.ne_zero (hroots n).2
      have hsin : Complex.sin (ν n) ≠ 0 :=
        sin_ne_zero_of_transcendentalEq hτ hBi (hroots n).1.ne_zero (hroots n).2
      have htan : Complex.tan (ν n) ≠ 0 := by
        rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
      simp only [singleModeField_fst, rightEigenfn_fst, eigenvalueOfRoot_apply]
      field_simp
    · rw [hdt2.hasDerivWithinAt.derivWithin hut, hdx1.hasDerivWithinAt.derivWithin hux,
        mcvModalSeries_snd, RCLike.ofReal_eq_complex_ofReal, ← tsum_mul_left,
        ← (hs_t2.mul_left (τHat : ℂ)).tsum_add hs_x2, ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      have hsin : Complex.sin (ν n) ≠ 0 :=
        sin_ne_zero_of_transcendentalEq hτ hBi (hroots n).1.ne_zero (hroots n).2
      have hcos : Complex.cos (ν n) ≠ 0 :=
        cos_ne_zero_of_transcendentalEq (hroots n).1.ne_zero (hroots n).2
      have htan : Complex.tan (ν n) ≠ 0 := by
        rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hsin hcos
      have hquad := (neg_sq_eq_eigenvalueOfRoot_quad_iff (hroots n).1.ne_zero hsin).mpr
        (hroots n).2
      have hμ_ne : eigenvalueOfRoot Bi (ν n) ≠ 0 := by
        rw [eigenvalueOfRoot_apply]
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hBic) (hroots n).1.ne_zero) htan
      have hid : 1 + (τHat : ℂ) * eigenvalueOfRoot Bi (ν n) =
          ν n * Complex.tan (ν n) / (Bi : ℂ) := by
        have h1 : eigenvalueOfRoot Bi (ν n) * (1 + (τHat : ℂ) * eigenvalueOfRoot Bi (ν n)) =
            eigenvalueOfRoot Bi (ν n) * (ν n * Complex.tan (ν n) / (Bi : ℂ)) := by
          rw [← hquad, eigenvalueOfRoot_apply]; field_simp
        exact mul_left_cancel₀ hμ_ne h1
      simp only [singleModeField_snd, rightEigenfn_snd]
      calc (τHat : ℂ) * (eigenvalueOfRoot Bi (ν n) *
              (modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t * Complex.sin (ν n * x))) +
            modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t * Complex.sin (ν n * x)
          = modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
              (1 + (τHat : ℂ) * eigenvalueOfRoot Bi (ν n)) * Complex.sin (ν n * x) := by ring
        _ = modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
              (ν n * Complex.tan (ν n) / (Bi : ℂ)) * Complex.sin (ν n * x) := by rw [hid]
        _ = -(modeTimeCoeff (c₀ n) (eigenvalueOfRoot Bi (ν n)) t *
              (-(Complex.tan (ν n) / (Bi : ℂ)) * Complex.sin (ν n * x) * ν n)) := by ring
  · refine ⟨by simp, ?_⟩
    have ht_o : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ici.mp ht])
    have h1_o : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
    have hs1 : Summable fun n ↦ (singleModeField Bi (ν n) (c₀ n) t 1).1 :=
      .of_norm_bounded hM fun n ↦
        (singleMode_majorant_bounds hτ hBi (hroots n).1 (hroots n).2 ht_o h1_o).1
    rw [mcvModalSeries_snd, mcvModalSeries_fst, RCLike.ofReal_eq_complex_ofReal,
      ← hs1.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hcos : Complex.cos (ν n) ≠ 0 :=
      cos_ne_zero_of_transcendentalEq (hroots n).1.ne_zero (hroots n).2
    simp only [singleModeField_snd, singleModeField_fst, rightEigenfn_snd, rightEigenfn_fst,
      Complex.ofReal_one, mul_one, Complex.tan_eq_sin_div_cos]
    field_simp
  · simp

private theorem mcvHilbert_ext {τHat : ℝ} {x y : MCVHilbert τHat}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  apply WithLp.ofLp_injective
  ext1 <;> [exact h1; exact h2]

private theorem toMCVHilbert_smul (τHat : ℝ) (c : ℂ) (Ψ : ℝ → ℂ × ℂ)
    (h₁ : MemLp (fun x ↦ (Ψ x).1) 2 unitIntervalMeasure)
    (h₂ : MemLp (fun x ↦ (Ψ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    c • toMCVHilbert τHat Ψ h₁ h₂ =
      toMCVHilbert τHat (fun x ↦ c • Ψ x) (h₁.const_smul c) (h₂.const_smul c) := by
  refine mcvHilbert_ext ?_ ?_
  · rw [WithLp.smul_fst, toMCVHilbert_fst, toMCVHilbert_fst]
    refine Lp.ext ((Lp.coeFn_smul c _).trans ?_)
    refine EventuallyEq.trans ?_ (h₁.const_smul c).coeFn_toLp.symm
    filter_upwards [h₁.coeFn_toLp] with x hx
    simp [hx]
  · rw [WithLp.smul_snd, toMCVHilbert_snd, toMCVHilbert_snd]
    refine Lp.ext ((Lp.coeFn_smul c _).trans ?_)
    refine EventuallyEq.trans ?_ (h₂.const_smul c).coeFn_toLp.symm
    filter_upwards [h₂.coeFn_toLp] with x hx
    simp [hx]

private theorem toMCVHilbert_add (τHat : ℝ) (Ψ₁ Ψ₂ : ℝ → ℂ × ℂ)
    (h₁₁ : MemLp (fun x ↦ (Ψ₁ x).1) 2 unitIntervalMeasure)
    (h₁₂ : MemLp (fun x ↦ (Ψ₁ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (h₂₁ : MemLp (fun x ↦ (Ψ₂ x).1) 2 unitIntervalMeasure)
    (h₂₂ : MemLp (fun x ↦ (Ψ₂ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    toMCVHilbert τHat Ψ₁ h₁₁ h₁₂ + toMCVHilbert τHat Ψ₂ h₂₁ h₂₂ =
      toMCVHilbert τHat (fun x ↦ Ψ₁ x + Ψ₂ x) (h₁₁.add h₂₁) (h₁₂.add h₂₂) := by
  refine mcvHilbert_ext ?_ ?_
  · rw [WithLp.add_fst, toMCVHilbert_fst, toMCVHilbert_fst, toMCVHilbert_fst]
    exact (h₁₁.toLp_add h₂₁).symm
  · rw [WithLp.add_snd, toMCVHilbert_snd, toMCVHilbert_snd, toMCVHilbert_snd]
    exact (h₁₂.toLp_add h₂₂).symm

private theorem toMCVHilbert_sub (τHat : ℝ) (Ψ₁ Ψ₂ : ℝ → ℂ × ℂ)
    (h₁₁ : MemLp (fun x ↦ (Ψ₁ x).1) 2 unitIntervalMeasure)
    (h₁₂ : MemLp (fun x ↦ (Ψ₁ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (h₂₁ : MemLp (fun x ↦ (Ψ₂ x).1) 2 unitIntervalMeasure)
    (h₂₂ : MemLp (fun x ↦ (Ψ₂ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    toMCVHilbert τHat Ψ₁ h₁₁ h₁₂ - toMCVHilbert τHat Ψ₂ h₂₁ h₂₂ =
      toMCVHilbert τHat (fun x ↦ Ψ₁ x - Ψ₂ x) (h₁₁.sub h₂₁) (h₁₂.sub h₂₂) := by
  refine mcvHilbert_ext ?_ ?_
  · rw [WithLp.sub_fst, toMCVHilbert_fst, toMCVHilbert_fst, toMCVHilbert_fst]
    refine Lp.ext ((Lp.coeFn_sub _ _).trans ?_)
    refine EventuallyEq.trans ?_ (h₁₁.sub h₂₁).coeFn_toLp.symm
    filter_upwards [h₁₁.coeFn_toLp, h₂₁.coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2]
  · rw [WithLp.sub_snd, toMCVHilbert_snd, toMCVHilbert_snd, toMCVHilbert_snd]
    refine Lp.ext ((Lp.coeFn_sub _ _).trans ?_)
    refine EventuallyEq.trans ?_ (h₁₂.sub h₂₂).coeFn_toLp.symm
    filter_upwards [h₁₂.coeFn_toLp, h₂₂.coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2]

private theorem toMCVHilbert_zero (τHat : ℝ) :
    (0 : MCVHilbert τHat) =
      toMCVHilbert τHat (fun _ ↦ 0) MemLp.zero MemLp.zero := by
  refine mcvHilbert_ext ?_ ?_
  · rw [WithLp.zero_fst, toMCVHilbert_fst]
    exact Lp.ext ((Lp.coeFn_zero ℂ 2 _).trans MemLp.zero.coeFn_toLp.symm)
  · rw [WithLp.zero_snd, toMCVHilbert_snd]
    exact Lp.ext ((Lp.coeFn_zero ℂ 2 _).trans MemLp.zero.coeFn_toLp.symm)

private theorem toMCVHilbert_congr_ae {τHat : ℝ} {Ψ₁ Ψ₂ : ℝ → ℂ × ℂ}
    (hae : ∀ᵐ x ∂unitIntervalMeasure, Ψ₁ x = Ψ₂ x)
    (h₁₁ : MemLp (fun x ↦ (Ψ₁ x).1) 2 unitIntervalMeasure)
    (h₁₂ : MemLp (fun x ↦ (Ψ₁ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (h₂₁ : MemLp (fun x ↦ (Ψ₂ x).1) 2 unitIntervalMeasure)
    (h₂₂ : MemLp (fun x ↦ (Ψ₂ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    toMCVHilbert τHat Ψ₁ h₁₁ h₁₂ = toMCVHilbert τHat Ψ₂ h₂₁ h₂₂ := by
  refine mcvHilbert_ext ?_ ?_
  · rw [toMCVHilbert_fst, toMCVHilbert_fst]
    refine Lp.ext (h₁₁.coeFn_toLp.trans ?_)
    exact EventuallyEq.trans (hae.mono fun x hx ↦ congrArg Prod.fst hx) h₂₁.coeFn_toLp.symm
  · rw [toMCVHilbert_snd, toMCVHilbert_snd]
    refine Lp.ext (h₁₂.coeFn_toLp.trans ?_)
    exact EventuallyEq.trans (Measure.ae_smul_measure (hae.mono fun x hx ↦ congrArg Prod.snd hx) _)
      h₂₂.coeFn_toLp.symm

private theorem norm_toMCVHilbert_le {τHat C : ℝ} (hτ : 0 ≤ τHat) (hC : 0 ≤ C)
    {Ψ : ℝ → ℂ × ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1))
    (h1 : MemLp (fun x ↦ (Ψ x).1) 2 unitIntervalMeasure)
    (h2 : MemLp (fun x ↦ (Ψ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, ‖(Ψ x).1‖ ≤ C ∧ ‖(Ψ x).2‖ ≤ C) :
    ‖toMCVHilbert τHat Ψ h1 h2‖ ≤ Real.sqrt (1 + τHat) * C := by
  have hsq : ‖toMCVHilbert τHat Ψ h1 h2‖ ^ 2 = (mcvInner τHat Ψ Ψ).re := by
    have hs := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toMCVHilbert τHat Ψ h1 h2))
    rw [inner_toMCVHilbert_eq_mcvInner hτ] at hs
    rw [← map_pow, Complex.coe_algebraMap, Complex.ofReal_re] at hs
    exact hs.symm
  have hre : (mcvInner τHat Ψ Ψ).re =
      ∫ x in (0 : ℝ)..1, (‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2) := by
    rw [mcvInner_def]
    have hcast : (fun x : ℝ ↦ star (Ψ x).1 * (Ψ x).1 + (τHat : ℂ) * star (Ψ x).2 * (Ψ x).2) =
        fun x : ℝ ↦ (((‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2 : ℝ)) : ℂ) := by
      ext x
      have hn1 : star (Ψ x).1 * (Ψ x).1 = (‖(Ψ x).1‖ : ℂ) ^ 2 := by
        rw [RCLike.star_def, Complex.conj_mul']
      have hn2 : star (Ψ x).2 * (Ψ x).2 = (‖(Ψ x).2‖ : ℂ) ^ 2 := by
        rw [RCLike.star_def, Complex.conj_mul']
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        mul_assoc (τHat : ℂ), hn1, hn2]
    rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hc : ContinuousOn (fun x : ℝ ↦ ‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2) (Icc 0 1) :=
    ((continuous_fst.comp_continuousOn hΨ).norm.pow 2).add
      (continuous_const.continuousOn.mul ((continuous_snd.comp_continuousOn hΨ).norm.pow 2))
  have hle : ∫ x in (0 : ℝ)..1, (‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2) ≤
      (1 + τHat) * C ^ 2 := by
    have hi : ∫ x in (0 : ℝ)..1, (‖(Ψ x).1‖ ^ 2 + τHat * ‖(Ψ x).2‖ ^ 2) ≤
        ∫ _ in (0 : ℝ)..1, (1 + τHat) * C ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun x hx ↦ by
          have h1sq : ‖(Ψ x).1‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd x hx).1 2
          have h2sq : ‖(Ψ x).2‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd x hx).2 2
          nlinarith
    simpa [intervalIntegral.integral_const] using hi
  have hsq_le : ‖toMCVHilbert τHat Ψ h1 h2‖ ^ 2 ≤ (Real.sqrt (1 + τHat) * C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith [hsq, hre, hle]
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) hC)

private theorem continuous_range_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (f : ℕ → ℝ → α) (hf : ∀ n, Continuous (f n)) (N : ℕ) :
    Continuous fun x ↦ ∑ n ∈ Finset.range N, f n x := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih =>
    have hsum : (fun x ↦ ∑ n ∈ Finset.range (N + 1), f n x) =
        (fun x ↦ ∑ n ∈ Finset.range N, f n x) + f N :=
      funext fun x ↦ Finset.sum_range_succ _ N
    rw [hsum]
    exact ih.add (hf N)

/-- Connecting the `t = 0` modal series expansion in `MCVHilbert τHat` to `initialCoeff` via
`coeff_eq_initialCoeff_of_tsum_MCVHilbert` (`mcv-dual.tex`, lines 998–1037). -/
theorem mcvModalSeries_coeff_eq_initialCoeff {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi)
    {ν c₀ : ℕ → ℂ} (hinj : Function.Injective ν)
    (hroots : ∀ n, InRootHalfPlane (ν n) ∧ transcendentalEq τHat Bi (ν n) = 0)
    (hden : ∀ n, leftNormDenom τHat Bi (star (ν n)) ≠ 0)
    (hM : Summable (fun n : ℕ ↦ ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot Bi (ν n)).re) *
      (1 + ‖eigenvalueOfRoot Bi (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / Bi) *
      (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|)))
    {ϑ₀ χ₀ : ℝ → ℂ}
    (h₁ : MemLp ϑ₀ 2 unitIntervalMeasure)
    (h₂ : MemLp χ₀ 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (hinit : ∀ᵐ x ∂unitIntervalMeasure, mcvModalSeries Bi ν c₀ 0 x = (ϑ₀ x, χ₀ x))
    (m : ℕ) :
    c₀ m = initialCoeff τHat Bi (star (ν m)) ϑ₀ χ₀ := by
  let M : ℕ → ℝ := fun n ↦ ‖c₀ n‖ * Real.exp (-(eigenvalueOfRoot Bi (ν n)).re) *
    (1 + ‖eigenvalueOfRoot Bi (ν n)‖) * (1 + ‖Complex.tan (ν n)‖ / Bi) *
    (1 + ‖ν n‖) * Real.cosh (2 * |(ν n).im|)
  have hsol := mcvModalSeries_solvesDimensionlessMCV hτ hBi hroots hM
  rw [solvesDimensionlessMCV_iff] at hsol
  have hΨ₀_cont : ContinuousOn (fun x ↦ mcvModalSeries Bi ν c₀ 0 x) (Icc 0 1) :=
    (show DifferentiableOn ℝ (fun x ↦ (mcvModalSeries Bi ν c₀ 0 x).1) (Icc 0 1) from
      fun x hx ↦ (hsol.1 0 le_rfl x hx).2.2.1).continuousOn.prodMk
      (show DifferentiableOn ℝ (fun x ↦ (mcvModalSeries Bi ν c₀ 0 x).2) (Icc 0 1) from
        fun x hx ↦ (hsol.1 0 le_rfl x hx).2.2.2.1).continuousOn
  have hΨ₀_mem := memLp_of_continuousOn τHat hΨ₀_cont
  let φ : ℕ → MCVHilbert τHat := fun n ↦
    toMCVHilbert τHat (rightEigenfn Bi (ν n))
      (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).1
      (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).2
  have h0_t : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  have hbd0 : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖(c₀ n • rightEigenfn Bi (ν n) x).1‖ ≤ M n ∧
      ‖(c₀ n • rightEigenfn Bi (ν n) x).2‖ ≤ M n := fun n x hx ↦ by
    have hx_o : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb := singleMode_majorant_bounds (c₀ := c₀ n) hτ hBi (hroots n).1 (hroots n).2 h0_t hx_o
    rw [singleModeField_zero] at hb
    exact ⟨hb.1, hb.2.1⟩
  have hMn_nn : ∀ n, 0 ≤ M n := fun n ↦
    le_trans (norm_nonneg _) (hbd0 n 0 ⟨le_rfl, zero_le_one⟩).1
  have hnorm_φ : ∀ n, ‖c₀ n • φ n‖ ≤ Real.sqrt (1 + τHat) * M n := fun n ↦ by
    have hmem := memLp_of_continuousOn τHat
      ((continuous_rightEigenfn Bi (ν n)).const_smul (c₀ n)).continuousOn
    have hsm : c₀ n • φ n = toMCVHilbert τHat (fun x ↦ c₀ n • rightEigenfn Bi (ν n) x)
        hmem.1 hmem.2 := by
      refine (toMCVHilbert_smul τHat (c₀ n) (rightEigenfn Bi (ν n)) _ _).trans ?_
      exact toMCVHilbert_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl) _ _ _ _
    rw [hsm]
    exact norm_toMCVHilbert_le hτ.le (hMn_nn n)
      ((continuous_rightEigenfn Bi (ν n)).const_smul (c₀ n)).continuousOn hmem.1 hmem.2 (hbd0 n)
  have hsummable : Summable fun n ↦ c₀ n • φ n :=
    .of_norm_bounded (hM.mul_left (Real.sqrt (1 + τHat))) hnorm_φ
  let ψ₀ : MCVHilbert τHat :=
    toMCVHilbert τHat (fun x ↦ mcvModalSeries Bi ν c₀ 0 x) hΨ₀_mem.1 hΨ₀_mem.2
  have hfin_eq : ∀ (N : ℕ)
      (h1N : MemLp (fun x ↦ (∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x).1)
        2 unitIntervalMeasure)
      (h2N : MemLp (fun x ↦ (∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x).2)
        2 (ENNReal.ofReal τHat • unitIntervalMeasure)),
      ∑ n ∈ Finset.range N, c₀ n • φ n =
        toMCVHilbert τHat (fun x ↦ ∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x)
          h1N h2N := by
    intro N
    induction N with
    | zero =>
      intro h1Z h2Z
      simpa using (toMCVHilbert_zero τHat).trans
        (toMCVHilbert_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl) _ _ h1Z h2Z)
    | succ N ih =>
      intro h1S h2S
      have hcontN := continuous_range_sum (fun n x ↦ c₀ n • rightEigenfn Bi (ν n) x)
        (fun n ↦ (continuous_rightEigenfn Bi (ν n)).const_smul (c₀ n)) N
      have hmemN := memLp_of_continuousOn τHat hcontN.continuousOn
      rw [Finset.sum_range_succ, ih hmemN.1 hmemN.2,
        toMCVHilbert_smul τHat (c₀ N) (rightEigenfn Bi (ν N)), toMCVHilbert_add]
      exact toMCVHilbert_congr_ae (Filter.Eventually.of_forall fun x ↦
        (Finset.sum_range_succ _ N).symm) _ _ h1S h2S
  have hrem_norm : ∀ N : ℕ, ‖ψ₀ - ∑ n ∈ Finset.range N, c₀ n • φ n‖ ≤
      Real.sqrt (1 + τHat) * (∑' k, M (k + N)) := fun N ↦ by
    have hcontN : ContinuousOn (fun x ↦ ∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x)
        (Icc 0 1) :=
      (continuous_range_sum (fun n x ↦ c₀ n • rightEigenfn Bi (ν n) x)
        (fun n ↦ (continuous_rightEigenfn Bi (ν n)).const_smul (c₀ n)) N).continuousOn
    have hmemN := memLp_of_continuousOn τHat hcontN
    have hR_nn : 0 ≤ ∑' k, M (k + N) := tsum_nonneg fun k ↦ hMn_nn (k + N)
    have hrem_bd : ∀ x ∈ Icc (0 : ℝ) 1,
        ‖(mcvModalSeries Bi ν c₀ 0 x -
          ∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x).1‖ ≤ ∑' k, M (k + N) ∧
        ‖(mcvModalSeries Bi ν c₀ 0 x -
          ∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x).2‖ ≤ ∑' k, M (k + N) := by
      intro x hx
      have hs1 : Summable fun n ↦ (c₀ n • rightEigenfn Bi (ν n) x).1 :=
        .of_norm_bounded hM fun n ↦ (hbd0 n x hx).1
      have hs2 : Summable fun n ↦ (c₀ n • rightEigenfn Bi (ν n) x).2 :=
        .of_norm_bounded hM fun n ↦ (hbd0 n x hx).2
      have hM_shift : Summable fun k ↦ M (k + N) := hM.comp_injective (add_left_injective N)
      have hs1_shift : Summable fun k ↦ (c₀ (k + N) • rightEigenfn Bi (ν (k + N)) x).1 :=
        hs1.comp_injective (add_left_injective N)
      have hs2_shift : Summable fun k ↦ (c₀ (k + N) • rightEigenfn Bi (ν (k + N)) x).2 :=
        hs2.comp_injective (add_left_injective N)
      have he1 : (mcvModalSeries Bi ν c₀ 0 x -
          ∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x).1 =
          ∑' k, (c₀ (k + N) • rightEigenfn Bi (ν (k + N)) x).1 := by
        rw [Prod.fst_sub, mcvModalSeries_zero, Prod.fst_sum]
        exact sub_eq_iff_eq_add'.mpr (hs1.sum_add_tsum_nat_add N).symm
      have he2 : (mcvModalSeries Bi ν c₀ 0 x -
          ∑ n ∈ Finset.range N, c₀ n • rightEigenfn Bi (ν n) x).2 =
          ∑' k, (c₀ (k + N) • rightEigenfn Bi (ν (k + N)) x).2 := by
        rw [Prod.snd_sub, mcvModalSeries_zero, Prod.snd_sum]
        exact sub_eq_iff_eq_add'.mpr (hs2.sum_add_tsum_nat_add N).symm
      refine ⟨?_, ?_⟩
      · rw [he1]
        exact (norm_tsum_le_tsum_norm hs1_shift.norm).trans
          (hs1_shift.norm.tsum_le_tsum (fun k ↦ (hbd0 (k + N) x hx).1) hM_shift)
      · rw [he2]
        exact (norm_tsum_le_tsum_norm hs2_shift.norm).trans
          (hs2_shift.norm.tsum_le_tsum (fun k ↦ (hbd0 (k + N) x hx).2) hM_shift)
    rw [hfin_eq N hmemN.1 hmemN.2, show ψ₀ = toMCVHilbert τHat (fun x ↦ mcvModalSeries Bi ν c₀ 0 x)
        hΨ₀_mem.1 hΨ₀_mem.2 from rfl, toMCVHilbert_sub]
    exact norm_toMCVHilbert_le hτ.le hR_nn (hΨ₀_cont.sub hcontN) _ _ hrem_bd
  have htend_tail : Tendsto (fun N : ℕ ↦ Real.sqrt (1 + τHat) * ∑' k, M (k + N)) atTop (𝓝 0) := by
    have htail : ∀ N, ∑' k, M (k + N) = ∑' n, M n - ∑ n ∈ Finset.range N, M n :=
      fun N ↦ eq_sub_of_add_eq' (hM.sum_add_tsum_nat_add N)
    simp_rw [htail]
    have h0 := (tendsto_const_nhds (x := ∑' n, M n)).sub hM.hasSum.tendsto_sum_nat
    rw [sub_self] at h0
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt (1 + τHat))).mul h0
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖ψ₀ - ∑ n ∈ Finset.range N, c₀ n • φ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hrem_norm htend_tail
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c₀ n • φ n) atTop (𝓝 ψ₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [norm_sub_rev] using htend_norm)
  have htsum_eq : ∑' n, c₀ n • φ n = toMCVHilbert τHat (fun x ↦ (ϑ₀ x, χ₀ x)) h₁ h₂ :=
    (tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat htend_sum).trans
      (toMCVHilbert_congr_ae hinit hΨ₀_mem.1 hΨ₀_mem.2 h₁ h₂)
  exact coeff_eq_initialCoeff_of_tsum_MCVHilbert hτ hBi hinj (fun n ↦ (hroots n).1)
    (fun n ↦ (hroots n).2) hden h₁ h₂ hsummable htsum_eq m

/-! ### Concrete initial condition applications (Subsections III.A and III.B) -/

/-- Dimensionless homogeneous initial temperature `ϑ₀(x) = 1` (`eq:IC-T-hom`). -/
@[nolint defsWithUnderscore]
def homInitialTemp : ℝ → ℂ :=
  fun _ ↦ 1

theorem homInitialTemp_def : homInitialTemp = fun _ : ℝ ↦ (1 : ℂ) := by rfl

@[simp]
theorem homInitialTemp_apply (x : ℝ) : homInitialTemp x = 1 := by rfl

/-- Dimensionless homogeneous initial heat current density `χ₀(x) = 0` (`eq:IC-q-hom`). -/
@[nolint defsWithUnderscore]
def homInitialFlux : ℝ → ℂ :=
  fun _ ↦ 0

theorem homInitialFlux_def : homInitialFlux = fun _ : ℝ ↦ (0 : ℂ) := by rfl

@[simp]
theorem homInitialFlux_apply (x : ℝ) : homInitialFlux x = 0 := by rfl

private theorem initialCoeff_hom_eq (τHat Bi : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux =
      -leftNormFactor τHat Bi ν * (Complex.tan ν / (Bi : ℂ)) * (Complex.sin ν / ν) := by
  rw [initialCoeff_eq_integral]
  have hcongr : (∫ x in (0 : ℝ)..1,
      (Complex.tan (star (star ν)) / (Bi : ℂ) * Complex.cos (star (star ν) * x) *
        homInitialTemp x -
       (τHat : ℂ) * Complex.sin (star (star ν) * x) * homInitialFlux x)) =
      (Complex.tan ν / (Bi : ℂ)) * ∫ x in (0 : ℝ)..1, Complex.cos (ν * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [homInitialTemp_apply, homInitialFlux_apply]
  rw [hcongr, _root_.integral_cos_mul_complex hν, ← leftNormFactor_star, star_star]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.sin_zero,
    zero_div, sub_zero]
  ring

/-- Exact expansion coefficient `c_n(0)` for homogeneous initial conditions (`eq:MCV-c_n(0)-hom`,
lines 1122–1123). -/
theorem initialCoeff_hom (τHat : ℝ) {Bi : ℝ} (_hBi : Bi ≠ 0) {ν : ℂ} (hν : ν ≠ 0) :
    initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux =
      -leftNormFactor τHat Bi ν * (Complex.tan ν / (Bi : ℂ)) * (Complex.sin ν / ν) :=
  initialCoeff_hom_eq τHat Bi hν

private theorem leftNormDenom_neg_local (τHat Bi : ℝ) (ν : ℂ) :
    leftNormDenom τHat Bi (-ν) = leftNormDenom τHat Bi ν := by
  rw [leftNormDenom_def, leftNormDenom_def, Complex.tan_neg]
  simp [Complex.sin_neg, neg_div_neg_eq]

private theorem leftNormFactor_neg_local (τHat Bi : ℝ) (ν : ℂ) :
    leftNormFactor τHat Bi (-ν) = leftNormFactor τHat Bi ν := by
  rw [leftNormFactor_def, leftNormFactor_def, leftNormDenom_neg_local]

/-- Real roots `ν` (`\mathrm{Im}\,\nu = 0`) yield strictly real eigenvalues and homogeneous
expansion coefficients `c_n(0)` (`mcv-dual.tex`, line 1138). -/
theorem initialCoeff_hom_im_eq_zero (τHat Bi : ℝ) {ν : ℂ} (hν : ν.im = 0) :
    (eigenvalueOfRoot Bi ν).im = 0 ∧
      (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux).im = 0 := by
  refine ⟨eigenvalueOfRoot_im_eq_zero_of_im_eq_zero hν, ?_⟩
  by_cases h0 : ν = 0
  · subst h0; rw [initialCoeff_eq_integral]; simp
  · have hconj_ν : (starRingEnd ℂ) ν = ν := Complex.conj_eq_iff_im.mpr hν
    have hconj_eq : (starRingEnd ℂ) (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux) =
        initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux := by
      rw [initialCoeff_hom_eq τHat Bi h0, map_mul, map_mul, map_neg, map_div₀,
        map_div₀, ← RCLike.star_def, ← leftNormFactor_star, RCLike.star_def,
        ← Complex.tan_conj, ← Complex.sin_conj, Complex.conj_ofReal, hconj_ν]
    exact Complex.conj_eq_iff_im.mp hconj_eq

/-- Purely imaginary roots `ν` (`\mathrm{Re}\,\nu = 0`) yield strictly real eigenvalues and purely
imaginary homogeneous expansion coefficients `c_n(0)` (`\mathrm{Re}\,c_n(0) = 0`), pairing with
the purely imaginary right eigenfunction to produce a real mode field. -/
theorem initialCoeff_hom_re_eq_zero_of_re_eq_zero (τHat Bi : ℝ) {ν : ℂ} (hν : ν.re = 0) :
    (eigenvalueOfRoot Bi ν).im = 0 ∧
      (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux).re = 0 := by
  refine ⟨eigenvalueOfRoot_im_eq_zero_of_re_eq_zero hν, ?_⟩
  by_cases h0 : ν = 0
  · subst h0; rw [initialCoeff_eq_integral]; simp
  · have hconj_ν : (starRingEnd ℂ) ν = -ν := Complex.ext (by simp [hν]) (by simp)
    have hconj_eq : (starRingEnd ℂ) (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux) =
        -initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux := by
      rw [initialCoeff_hom_eq τHat Bi h0, map_mul, map_mul, map_neg, map_div₀,
        map_div₀, ← RCLike.star_def, ← leftNormFactor_star, RCLike.star_def,
        ← Complex.tan_conj, ← Complex.sin_conj, Complex.conj_ofReal, hconj_ν,
        show leftNormFactor τHat Bi (-ν) = leftNormFactor τHat Bi ν from
          leftNormFactor_neg_local τHat Bi ν, Complex.tan_neg, Complex.sin_neg]
      ring
    have hre := congrArg Complex.re hconj_eq
    simp only [Complex.conj_re, Complex.neg_re] at hre
    linarith

/-- Whenever `ν.im = 0 ∨ ν.re = 0`, the single-mode field generated by `homInitialTemp`/`Flux`
remains real-valued (`\mathrm{Im} = 0`) in both temperature and heat flux at all `(t, x)`. -/
theorem singleModeField_hom_im_eq_zero (τHat Bi : ℝ) {ν : ℂ} (hν : ν.im = 0 ∨ ν.re = 0)
    (t x : ℝ) :
    (singleModeField Bi ν (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux) t x).1.im =
        0 ∧
      (singleModeField Bi ν
        (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux) t x).2.im = 0 := by
  have hre_field : ∀ {c₀ : ℂ},
      (starRingEnd ℂ) (singleModeField Bi ν c₀ t x).1 = (singleModeField Bi ν c₀ t x).1 →
      (starRingEnd ℂ) (singleModeField Bi ν c₀ t x).2 = (singleModeField Bi ν c₀ t x).2 →
        (singleModeField Bi ν c₀ t x).1.im = 0 ∧ (singleModeField Bi ν c₀ t x).2.im = 0 :=
    fun h1 h2 ↦ ⟨Complex.conj_eq_iff_im.mp h1, Complex.conj_eq_iff_im.mp h2⟩
  rcases hν with him | hre
  · have hconj_ν : (starRingEnd ℂ) ν = ν := Complex.conj_eq_iff_im.mpr him
    have hcs : (starRingEnd ℂ) (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux) =
        initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux :=
      Complex.conj_eq_iff_im.mpr (initialCoeff_hom_im_eq_zero τHat Bi him).2
    have hμs : (starRingEnd ℂ) (eigenvalueOfRoot Bi ν) = eigenvalueOfRoot Bi ν := by
      rw [← RCLike.star_def, ← eigenvalueOfRoot_star, RCLike.star_def, hconj_ν]
    refine hre_field ?_ ?_
    · simp only [singleModeField_fst, modeTimeCoeff_apply, rightEigenfn_fst, map_mul, map_div₀,
        ← Complex.exp_conj, ← Complex.tan_conj, ← Complex.cos_conj, Complex.conj_ofReal,
        hcs, hμs, hconj_ν]
    · simp only [singleModeField_snd, modeTimeCoeff_apply, rightEigenfn_snd, map_mul,
        ← Complex.exp_conj, ← Complex.sin_conj, Complex.conj_ofReal, hcs, hμs, hconj_ν]
  · have hconj_ν : (starRingEnd ℂ) ν = -ν := Complex.ext (by simp [hre]) (by simp)
    have hc := (initialCoeff_hom_re_eq_zero_of_re_eq_zero τHat Bi hre).2
    have hcs : (starRingEnd ℂ) (initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux) =
        -initialCoeff τHat Bi (star ν) homInitialTemp homInitialFlux := by
      apply Complex.ext
      · rw [Complex.conj_re, Complex.neg_re, hc, neg_zero]
      · simp
    have hμs : (starRingEnd ℂ) (eigenvalueOfRoot Bi ν) = eigenvalueOfRoot Bi ν := by
      rw [← RCLike.star_def, ← eigenvalueOfRoot_star, RCLike.star_def, hconj_ν,
        eigenvalueOfRoot_neg]
    refine hre_field ?_ ?_
    · simp only [singleModeField_fst, modeTimeCoeff_apply, rightEigenfn_fst, map_mul, map_div₀,
        ← Complex.exp_conj, ← Complex.tan_conj, ← Complex.cos_conj, Complex.conj_ofReal,
        hcs, hμs, hconj_ν, Complex.tan_neg, neg_mul, Complex.cos_neg]
      ring
    · simp only [singleModeField_snd, modeTimeCoeff_apply, rightEigenfn_snd, map_mul,
        ← Complex.exp_conj, ← Complex.sin_conj, Complex.conj_ofReal,
        hcs, hμs, hconj_ν, neg_mul, Complex.sin_neg]
      ring

/-- Dimensionless flash-method initial temperature `(1 / \hat{X}_p)(1 - H(x - \hat{X}_p))`
(`eq:IC-T-flash`). -/
@[nolint defsWithUnderscore]
noncomputable def flashInitialTemp (xHatP : ℝ) (x : ℝ) : ℂ :=
  (((1 / xHatP) * (1 - heavisideStep (x - xHatP)) : ℝ) : ℂ)

theorem flashInitialTemp_def (xHatP : ℝ) :
    flashInitialTemp xHatP =
      fun x : ℝ ↦ (((1 / xHatP) * (1 - heavisideStep (x - xHatP)) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem flashInitialTemp_apply (xHatP x : ℝ) :
    flashInitialTemp xHatP x = (((1 / xHatP) * (1 - heavisideStep (x - xHatP)) : ℝ) : ℂ) := by
  rfl

/-- Dimensionless flash-method initial heat current density `χ₀(x) = 0` (`eq:IC-q-flash`). -/
@[nolint defsWithUnderscore]
def flashInitialFlux : ℝ → ℂ :=
  fun _ ↦ 0

theorem flashInitialFlux_def : flashInitialFlux = fun _ : ℝ ↦ (0 : ℂ) := by rfl

@[simp]
theorem flashInitialFlux_apply (x : ℝ) : flashInitialFlux x = 0 := by rfl

/-- Exact expansion coefficient `c_n(0)` for the flash-experiment initial condition
(`eq:MCV-c_n(0)-flash`, lines 1511–1512). -/
theorem initialCoeff_flash (τHat : ℝ) {Bi xHatP : ℝ} (hxP0 : 0 < xHatP) (hxP1 : xHatP ≤ 1)
    (_hBi : Bi ≠ 0) {ν : ℂ} (hν : ν ≠ 0) :
    initialCoeff τHat Bi (star ν) (flashInitialTemp xHatP) flashInitialFlux =
      -leftNormFactor τHat Bi ν * (Complex.tan ν / (Bi : ℂ)) *
        (Complex.sin ((xHatP : ℂ) * ν) / ((xHatP : ℂ) * ν)) := by
  rw [initialCoeff_eq_integral]
  let g : ℝ → ℂ := fun x ↦ Complex.cos (ν * x) * flashInitialTemp xHatP x
  have hcongr : (∫ x in (0 : ℝ)..1,
      (Complex.tan (star (star ν)) / (Bi : ℂ) * Complex.cos (star (star ν) * x) *
        flashInitialTemp xHatP x -
       (τHat : ℂ) * Complex.sin (star (star ν) * x) * flashInitialFlux x)) =
      (Complex.tan ν / (Bi : ℂ)) * ∫ x in (0 : ℝ)..1, g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [g, flashInitialFlux_apply, mul_assoc]
  have hi1 : IntervalIntegrable g volume 0 xHatP := by
    have hc : IntervalIntegrable (fun x : ℝ ↦ Complex.cos (ν * x) * (1 / (xHatP : ℂ)))
        volume 0 xHatP := Continuous.intervalIntegrable (by fun_prop) 0 xHatP
    refine hc.congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le hxP0.le] at hx
    have hstep : heavisideStep (x - xHatP) = 0 := heavisideStep_of_nonpos (by linarith [hx.2])
    simp [g, flashInitialTemp_apply, hstep]
  have hi2 : IntervalIntegrable g volume xHatP 1 := by
    have hc : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume xHatP 1 := intervalIntegrable_const
    refine hc.congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le hxP1] at hx
    have hstep : heavisideStep (x - xHatP) = 1 := heavisideStep_of_pos (by linarith [hx.1])
    simp [g, flashInitialTemp_apply, hstep]
  have hint1 : ∫ x in (0 : ℝ)..xHatP, g x =
      Complex.sin ((xHatP : ℂ) * ν) / ((xHatP : ℂ) * ν) := by
    have hc : ∫ x in (0 : ℝ)..xHatP, g x =
        (1 / (xHatP : ℂ)) * ∫ x in (0 : ℝ)..xHatP, Complex.cos (ν * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hxP0.le] at hx
      have hstep : heavisideStep (x - xHatP) = 0 := heavisideStep_of_nonpos (by linarith [hx.2])
      simp [g, flashInitialTemp_apply, hstep]; ring
    rw [hc, _root_.integral_cos_mul_complex hν]
    simp only [Complex.ofReal_zero, mul_zero, Complex.sin_zero, zero_div, sub_zero]
    rw [mul_comm ν (xHatP : ℂ)]
    ring
  have hint2 : ∫ x in xHatP..1, g x = 0 := by
    rw [intervalIntegral.integral_of_le hxP1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hstep : heavisideStep (x - xHatP) = 1 := heavisideStep_of_pos (by linarith [hx.1])
    simp [g, flashInitialTemp_apply, hstep]
  have hsplit : ∫ x in (0 : ℝ)..1, g x =
      Complex.sin ((xHatP : ℂ) * ν) / ((xHatP : ℂ) * ν) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, add_zero]
  rw [hcongr, hsplit, ← leftNormFactor_star, star_star]
  ring

end Papers.arxiv_2608_13164

end
