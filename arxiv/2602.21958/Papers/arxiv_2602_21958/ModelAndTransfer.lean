module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pietro Benedusi, Simone Riva, Luca Belluzzi,
and Stefano Serra-Capizzano, "Analysis of eigenvalue clustering leads to optimal scaling in
numerical radiative transfer", arXiv:2602.21958 (v1), https://arxiv.org/abs/2602.21958.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MatrixSequence.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Radiative Transfer Model, Permuted Orderings, and Implicit Euler Transfer Operator

This module formalizes the continuous linear radiative transfer model, the space-ordered versus
ray-ordered discrete collocation algebra, and the implicit Euler discrete transfer operator `Λ_N`
for `arXiv:2602.21958v1` (Sections 2, 3.1, and 3.2).

## Main declarations

- **Continuous model & optical-depth ODE**: `opticalDepth`, `formalSolution`,
  `hasDerivAt_formalSolution`, `eq_formalSolution_of_hasDerivAt`,
  `hasDerivAt_iff_eq_formalSolution`, `emissivityField`, `sourceFunction`,
  `hasDerivAt_planeParallel_iff`, `opticalDepthFormalSolution`,
  `hasDerivAt_opticalDepthFormalSolution`, `eq_opticalDepthFormalSolution_of_hasDerivAt`.
- **Space-based vs ray-based ordering & coupled algebraic system**: `spaceToRayEquiv`,
  `rayPermMatrix`, `rayPermGL`, `rayPermUnitary`, `rtOperatorMatrix`, `rtRhsVector`,
  `coupled_algebraic_iff_rtOperatorMatrix`, `exists_source_coupled_iff_rtOperatorMatrix`.
- **Implicit Euler transfer operator `Λ_N` & spectral / Schatten / operator-norm bounds**:
  `opticalDepthStep`, `fWeight`, `fBoundary`, `hWeight`, `hBoundary`, `lambdaDown`, `lambdaUp`,
  `lambdaRayBlock`, `lambdaTilde`, `lambdaTransfer`, `implicitEuler_down_iff_lambdaDown`,
  `implicitEuler_up_iff_lambdaUp`, `fBoundary_add_sum_fWeight`, `hBoundary_add_sum_hWeight`,
  `eigenvalueMultiset_lambdaDown`, `eigenvalueMultiset_lambdaUp`,
  `eigenvalueMultiset_lambdaUp_eq_lambdaDown`, `eigenvalueMultiset_lambdaTransfer`,
  `eigenvalueCountOut_zero_lambdaTransfer_eq_zero`, `schattenNorm_two_sq_lambdaDown_le`,
  `schattenNorm_two_sq_lambdaUp_le`, `schattenNorm_two_sq_lambdaTransfer_lambdaRayBlock_le`,
  `l2_opNorm_lambdaDown_const_le_one`, `l2_opNorm_lambdaUp_const_le_one`,
  `l2_opNorm_lambdaDown_le_sqrt_div`, `l2_opNorm_lambdaUp_le_sqrt_div`,
  `l2_opNorm_lambdaTransfer_const_step_le_one`.

## Source correspondence

- `main.tex`:
  - `\label{eq:RTs}`, `\label{eq:rt_integral}`: `opticalDepth`, `formalSolution`,
    `hasDerivAt_formalSolution`, `eq_formalSolution_of_hasDerivAt`.
  - `\label{eq:emissivity}`, `\label{RT_tau}`: `emissivityField`, `sourceFunction`,
    `hasDerivAt_planeParallel_iff`, `opticalDepthFormalSolution`.
  - `\label{eq:RT_algebraic_form1}`,
    `\label{eq:RT_sys_algebraic}`: `spaceToRayEquiv`, `rayPermMatrix`, `rtOperatorMatrix`,
    `rtRhsVector`, `coupled_algebraic_iff_rtOperatorMatrix`,
    `exists_source_coupled_iff_rtOperatorMatrix`.
  - `\label{ie_1}`–`\label{ie_mono4}`, `\label{eq:perm_L}`: `fWeight`, `fBoundary`, `hWeight`,
    `hBoundary`,
    `lambdaDown`, `lambdaUp`, `lambdaRayBlock`, `lambdaTilde`, `lambdaTransfer`, and their
    spectral/norm theorems.

## Formalization Notes

- On line 439 of `main.tex` (`arXiv:2602.21958v1`), the prose introducing the downward incoming
  matrix writes "with positive $\mu$", whereas the displayed formula comes from `\eqref{ie_mono1}`
  (`\mu < 0`) and concludes on line 473 (`\eqref{eq:lamda_down}`) with `for \mu < 0` (`\mu > 0`
  follows in `\eqref{eq:lamda_up}`). We align `lambdaDown` with `\mu < 0` (`(k : ℕ) < N_r / 2`)
  and `lambdaUp` with `\mu > 0`, matching `\eqref{ie_1}`–`\eqref{eq:lambda_block}`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_21958

/-! ### 1. Continuous Radiative Transfer Model and Optical-Depth Change of Variables -/

section ContinuousModel

/-- Optical depth `τ(s₀, s) = -∫_{s₀}^s χ(t) dt` along a one-dimensional ray segment from `s₀` to
`s` for extinction coefficient `χ : ℝ → ℝ`. -/
def opticalDepth (χ : ℝ → ℝ) (s₀ s : ℝ) : ℝ := -∫ t in s₀..s, χ t
theorem opticalDepth_def (χ : ℝ → ℝ) (s₀ s : ℝ) :
    opticalDepth χ s₀ s = -∫ t in s₀..s, χ t := rfl
@[simp, grind =]
theorem opticalDepth_self (χ : ℝ → ℝ) (s : ℝ) : opticalDepth χ s s = 0 := by simp [opticalDepth_def]
/-- Reversing the endpoints negates `opticalDepth`. -/
theorem opticalDepth_swap (χ : ℝ → ℝ) (s₀ s : ℝ) :
    opticalDepth χ s s₀ = -opticalDepth χ s₀ s := by
  rw [opticalDepth_def, opticalDepth_def, intervalIntegral.integral_symm, neg_neg]
/-- Interval additivity of `opticalDepth` across adjacent ray segments. -/
theorem opticalDepth_add_adjacent {χ : ℝ → ℝ} {a b c : ℝ}
    (hab : IntervalIntegrable χ volume a b) (hbc : IntervalIntegrable χ volume b c) :
    opticalDepth χ a b + opticalDepth χ b c = opticalDepth χ a c := by
  rw [opticalDepth_def, opticalDepth_def, opticalDepth_def, ← neg_add,
    intervalIntegral.integral_add_adjacent_intervals hab hbc]
/-- Interval additivity of `opticalDepth` for a continuous extinction coefficient `χ`. -/
theorem opticalDepth_add_adjacent_of_continuous {χ : ℝ → ℝ} (hχ : Continuous χ) (a b c : ℝ) :
    opticalDepth χ a b + opticalDepth χ b c = opticalDepth χ a c :=
  opticalDepth_add_adjacent (hχ.intervalIntegrable a b) (hχ.intervalIntegrable b c)
/-- Nonnegative extinction `χ` on `[s₀, s]` (`s₀ ≤ s`) yields `opticalDepth χ s₀ s ≤ 0`. -/
theorem opticalDepth_nonpos_of_nonneg {χ : ℝ → ℝ} {s₀ s : ℝ} (hs : s₀ ≤ s)
    (hχ : ∀ t ∈ Set.Icc s₀ s, 0 ≤ χ t) : opticalDepth χ s₀ s ≤ 0 := by
  rw [opticalDepth_def, neg_nonpos]; exact intervalIntegral.integral_nonneg hs hχ
/-- Derivative of `s ↦ opticalDepth χ s₀ s` equals `-χ s` when `χ` is continuous. -/
theorem hasDerivAt_opticalDepth {χ : ℝ → ℝ} (hχ : Continuous χ) (s₀ s : ℝ) :
    HasDerivAt (opticalDepth χ s₀) (-χ s) s :=
  (intervalIntegral.integral_hasDerivAt_right (hχ.intervalIntegrable s₀ s)
    hχ.aestronglyMeasurable.stronglyMeasurableAtFilter hχ.continuousAt).fun_neg

/-- Continuous formal solution of the one-dimensional characteristic radiative transfer equation
`I'(s) = -χ(s) I(s) + ε(s)` with incoming boundary value `I(0) = I_in`. -/
def formalSolution (χ ε : ℝ → ℝ) (I_in : ℝ) (s : ℝ) : ℝ :=
  (∫ s' in (0 : ℝ)..s, Real.exp (opticalDepth χ s' s) * ε s') + I_in * Real.exp (opticalDepth χ 0 s)
theorem formalSolution_def (χ ε : ℝ → ℝ) (I_in : ℝ) (s : ℝ) :
    formalSolution χ ε I_in s =
      (∫ s' in (0 : ℝ)..s, Real.exp (opticalDepth χ s' s) * ε s') +
        I_in * Real.exp (opticalDepth χ 0 s) := rfl
@[simp, grind =]
theorem formalSolution_zero (χ ε : ℝ → ℝ) (I_in : ℝ) : formalSolution χ ε I_in 0 = I_in := by
  simp [formalSolution_def]

/-- Integrating-factor factorization of `formalSolution` separating `Real.exp (opticalDepth χ 0 s)`
from the `s'`-integrand. -/
theorem formalSolution_eq_exp_mul {χ : ℝ → ℝ} (hχ : Continuous χ) (ε : ℝ → ℝ) (I_in s : ℝ) :
    formalSolution χ ε I_in s =
      Real.exp (opticalDepth χ 0 s) *
        ((∫ s' in (0 : ℝ)..s, Real.exp (-opticalDepth χ 0 s') * ε s') + I_in) := by
  rw [formalSolution_def]
  have hcongr : (∫ s' in (0 : ℝ)..s, Real.exp (opticalDepth χ s' s) * ε s') =
      Real.exp (opticalDepth χ 0 s) *
        ∫ s' in (0 : ℝ)..s, Real.exp (-opticalDepth χ 0 s') * ε s' := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s' _ ↦ ?_
    have hadj := opticalDepth_add_adjacent_of_continuous hχ 0 s' s
    rw [show opticalDepth χ s' s = opticalDepth χ 0 s + -opticalDepth χ 0 s' by linarith,
      Real.exp_add, mul_assoc]
  rw [hcongr, mul_add, mul_comm I_in]

/-- For continuous extinction `χ` and continuous emission `ε`, `formalSolution χ ε I_in` solves
the characteristic radiative transfer ODE `I'(s) = -χ(s) I(s) + ε(s)` everywhere on `ℝ`. -/
theorem hasDerivAt_formalSolution {χ ε : ℝ → ℝ} (hχ : Continuous χ) (hε : Continuous ε)
    (I_in s : ℝ) :
    HasDerivAt (formalSolution χ ε I_in) (-χ s * formalSolution χ ε I_in s + ε s) s := by
  have hτ_diff : Differentiable ℝ (opticalDepth χ 0) :=
    fun u ↦ (hasDerivAt_opticalDepth hχ 0 u).differentiableAt
  let g : ℝ → ℝ := fun s' ↦ Real.exp (-opticalDepth χ 0 s') * ε s'
  have hg : Continuous g := (Real.continuous_exp.comp hτ_diff.continuous.neg).mul hε
  have hu := (hasDerivAt_opticalDepth hχ 0 s).exp
  have hv_int : HasDerivAt (fun u ↦ ∫ s' in (0 : ℝ)..u, g s') (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hv : HasDerivAt (fun u ↦ (∫ s' in (0 : ℝ)..u, g s') + I_in) (g s) s := by
    simpa using hv_int.add_const I_in
  rw [funext (formalSolution_eq_exp_mul hχ ε I_in)]; refine (hu.fun_mul hv).congr_deriv ?_
  have hexp : Real.exp (opticalDepth χ 0 s) * Real.exp (-opticalDepth χ 0 s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change Real.exp (opticalDepth χ 0 s) * -χ s * ((∫ s' in (0 : ℝ)..s, g s') + I_in) +
      Real.exp (opticalDepth χ 0 s) * (Real.exp (-opticalDepth χ 0 s) * ε s) =
    -χ s * (Real.exp (opticalDepth χ 0 s) * ((∫ s' in (0 : ℝ)..s, g s') + I_in)) + ε s
  linear_combination ε s * hexp

/-- Uniqueness of the initial-value problem `I'(s) = -χ(s) I(s) + ε(s)` with `I(0) = I_in`: any
everywhere-differentiable solution equals `formalSolution χ ε I_in`. -/
theorem eq_formalSolution_of_hasDerivAt {χ ε I : ℝ → ℝ} {I_in : ℝ}
    (hχ : Continuous χ) (hε : Continuous ε) (h0 : I 0 = I_in)
    (hI : ∀ s, HasDerivAt I (-χ s * I s + ε s) s) : I = formalSolution χ ε I_in := by
  let d : ℝ → ℝ := fun s ↦ I s - formalSolution χ ε I_in s
  let w : ℝ → ℝ := fun s ↦ d s * Real.exp (-opticalDepth χ 0 s)
  have hw_deriv (s : ℝ) : HasDerivAt w 0 s := by
    have hd : HasDerivAt d (-χ s * d s) s :=
      ((hI s).fun_sub (hasDerivAt_formalSolution hχ hε I_in s)).congr_deriv (by simp [d]; ring)
    have he : HasDerivAt (fun u ↦ Real.exp (-opticalDepth χ 0 u))
        (Real.exp (-opticalDepth χ 0 s) * χ s) s := by
      simpa using ((hasDerivAt_opticalDepth hχ 0 s).fun_neg).exp
    exact (hd.fun_mul he).congr_deriv (by ring)
  ext s
  have hconst : w s = w 0 := is_const_of_deriv_eq_zero
    (fun u ↦ (hw_deriv u).differentiableAt) (fun u ↦ (hw_deriv u).deriv) s 0
  rw [show w 0 = 0 by simp [w, d, h0]] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero _))

/-- Characterization of `formalSolution χ ε I_in` as the unique global solution of the radiative
transfer initial-value problem `I(0) = I_in`, `I'(s) = -χ(s) I(s) + ε(s)`. -/
theorem hasDerivAt_iff_eq_formalSolution {χ ε I : ℝ → ℝ} {I_in : ℝ}
    (hχ : Continuous χ) (hε : Continuous ε) :
    (I 0 = I_in ∧ ∀ s, HasDerivAt I (-χ s * I s + ε s) s) ↔ I = formalSolution χ ε I_in :=
  ⟨fun ⟨h0, hI⟩ ↦ eq_formalSolution_of_hasDerivAt hχ hε h0 hI,
   fun h ↦ h ▸ ⟨formalSolution_zero χ ε I_in, hasDerivAt_formalSolution hχ hε I_in⟩⟩

/-- Continuous scattering-plus-thermal emissivity field
`ε(x, ω, ν) = (σ(x) / μ_Ω(univ)) ∫ ∫ Φ(x, ω, ω', ν, ν') I(x, ω', ν') dν' dω' + ε_t(x, ω, ν)`. -/
def emissivityField {X Ω_dir F : Type*} [MeasurableSpace Ω_dir] [MeasurableSpace F]
    (μ_Ω : Measure Ω_dir) (μ_F : Measure F)
    (σ : X → ℝ) (Φ : X → Ω_dir → Ω_dir → F → F → ℝ) (ε_t I : X → Ω_dir → F → ℝ)
    (x : X) (ω : Ω_dir) (ν : F) : ℝ :=
  (σ x / μ_Ω.real Set.univ) *
    (∫ ω', (∫ ν', Φ x ω ω' ν ν' * I x ω' ν' ∂μ_F) ∂μ_Ω) + ε_t x ω ν
theorem emissivityField_def {X Ω_dir F : Type*} [MeasurableSpace Ω_dir] [MeasurableSpace F]
    (μ_Ω : Measure Ω_dir) (μ_F : Measure F)
    (σ : X → ℝ) (Φ : X → Ω_dir → Ω_dir → F → F → ℝ) (ε_t I : X → Ω_dir → F → ℝ)
    (x : X) (ω : Ω_dir) (ν : F) :
    emissivityField μ_Ω μ_F σ Φ ε_t I x ω ν =
      (σ x / μ_Ω.real Set.univ) *
        (∫ ω', (∫ ν', Φ x ω ω' ν ν' * I x ω' ν' ∂μ_F) ∂μ_Ω) + ε_t x ω ν := rfl
@[simp, grind =]
theorem emissivityField_zero_scattering {X Ω_dir F : Type*} [MeasurableSpace Ω_dir]
    [MeasurableSpace F] (μ_Ω : Measure Ω_dir) (μ_F : Measure F)
    (Φ : X → Ω_dir → Ω_dir → F → F → ℝ) (ε_t I : X → Ω_dir → F → ℝ)
    (x : X) (ω : Ω_dir) (ν : F) :
    emissivityField μ_Ω μ_F (fun _ ↦ 0) Φ ε_t I x ω ν = ε_t x ω ν := by simp [emissivityField_def]
/-- Additivity of `emissivityField` in `(I, ε_t)` under Bochner integrability. -/
theorem emissivityField_add {X Ω_dir F : Type*} [MeasurableSpace Ω_dir] [MeasurableSpace F]
    (μ_Ω : Measure Ω_dir) (μ_F : Measure F)
    (σ : X → ℝ) (Φ : X → Ω_dir → Ω_dir → F → F → ℝ)
    (ε₁ ε₂ I₁ I₂ : X → Ω_dir → F → ℝ) (x : X) (ω : Ω_dir) (ν : F)
    (hν₁ : ∀ ω', Integrable (fun ν' ↦ Φ x ω ω' ν ν' * I₁ x ω' ν') μ_F)
    (hν₂ : ∀ ω', Integrable (fun ν' ↦ Φ x ω ω' ν ν' * I₂ x ω' ν') μ_F)
    (hω₁ : Integrable (fun ω' ↦ ∫ ν', Φ x ω ω' ν ν' * I₁ x ω' ν' ∂μ_F) μ_Ω)
    (hω₂ : Integrable (fun ω' ↦ ∫ ν', Φ x ω ω' ν ν' * I₂ x ω' ν' ∂μ_F) μ_Ω) :
    emissivityField μ_Ω μ_F σ Φ (fun x' ω' ν' ↦ ε₁ x' ω' ν' + ε₂ x' ω' ν')
        (fun x' ω' ν' ↦ I₁ x' ω' ν' + I₂ x' ω' ν') x ω ν =
      emissivityField μ_Ω μ_F σ Φ ε₁ I₁ x ω ν + emissivityField μ_Ω μ_F σ Φ ε₂ I₂ x ω ν := by
  simp only [emissivityField_def]
  have hinner : (fun ω' ↦ ∫ ν', Φ x ω ω' ν ν' * (I₁ x ω' ν' + I₂ x ω' ν') ∂μ_F) =
      fun ω' ↦ (∫ ν', Φ x ω ω' ν ν' * I₁ x ω' ν' ∂μ_F) +
        (∫ ν', Φ x ω ω' ν ν' * I₂ x ω' ν' ∂μ_F) := by
    ext ω'; simp_rw [mul_add]; exact integral_add (hν₁ ω') (hν₂ ω')
  rw [hinner, integral_add hω₁ hω₂]; ring

/-- Radiative transfer source function `S = ε / χ`. -/
def sourceFunction {α : Type*} (ε χ : α → ℝ) (x : α) : ℝ := ε x / χ x

theorem sourceFunction_def {α : Type*} (ε χ : α → ℝ) (x : α) :
    sourceFunction ε χ x = ε x / χ x := rfl

@[simp, grind =]
theorem sourceFunction_apply {α : Type*} (ε χ : α → ℝ) (x : α) :
    sourceFunction ε χ x = ε x / χ x := rfl

/-- Recovery of emission `ε x = χ x * sourceFunction ε χ x` when `χ x ≠ 0`. -/
theorem mul_sourceFunction {α : Type*} {ε χ : α → ℝ} {x : α} (hχ : χ x ≠ 0) :
    χ x * sourceFunction ε χ x = ε x :=
  mul_div_cancel₀ (ε x) hχ

/-- Expression of the source function `S = ε / χ` in terms of the scattering integral and thermal
term when `χ(x, ω, ν) ≠ 0` and `0 < μ_Ω(univ) < ∞`. -/
theorem sourceFunction_emissivityField {X Ω_dir F : Type*} [MeasurableSpace Ω_dir]
    [MeasurableSpace F] (μ_Ω : Measure Ω_dir) (μ_F : Measure F)
    (σ : X → ℝ) (χ : X × Ω_dir × F → ℝ) (Φ : X → Ω_dir → Ω_dir → F → F → ℝ)
    (ε_t I : X → Ω_dir → F → ℝ) (x : X) (ω : Ω_dir) (ν : F)
    (hΩ_pos : 0 < μ_Ω Set.univ) (hΩ_fin : μ_Ω Set.univ ≠ ⊤) (hχ : χ (x, ω, ν) ≠ 0) :
    sourceFunction (fun p : X × Ω_dir × F ↦ emissivityField μ_Ω μ_F σ Φ ε_t I p.1 p.2.1 p.2.2)
        χ (x, ω, ν) =
      (σ x / (μ_Ω.real Set.univ * χ (x, ω, ν))) *
        (∫ ω', (∫ ν', Φ x ω ω' ν ν' * I x ω' ν' ∂μ_F) ∂μ_Ω) +
        ε_t x ω ν / χ (x, ω, ν) := by
  have hΩ_ne : μ_Ω.real Set.univ ≠ 0 := (ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin).ne'
  rw [sourceFunction_def, emissivityField_def, add_div]; congr 1; field_simp [hΩ_ne, hχ]

/-- Plane-parallel optical-depth coordinate change: along a ray with direction cosine `μ ≠ 0`,
nonzero extinction `χ z ≠ 0`, and optical-depth scale `τ'(z) = -χ(z) / μ`, a differentiable
intensity profile `I_tau` satisfies `dI_tau / dτ = I_tau - S` at `τ(z)` if and only if the spatial
intensity `z ↦ I_tau(τ(z))` satisfies `μ dI / dz = -χ(z) I + ε(z)`. -/
theorem hasDerivAt_planeParallel_iff {χ ε τ I_tau : ℝ → ℝ} {z μ : ℝ}
    (hμ : μ ≠ 0) (hχ : χ z ≠ 0) (hτ : HasDerivAt τ (-χ z / μ) z)
    (hIdiff : DifferentiableAt ℝ I_tau (τ z)) :
    HasDerivAt I_tau (I_tau (τ z) - sourceFunction ε χ z) (τ z) ↔
      HasDerivAt (I_tau ∘ τ) ((-χ z * I_tau (τ z) + ε z) / μ) z := by
  have hd : HasDerivAt I_tau (deriv I_tau (τ z)) (τ z) := hIdiff.hasDerivAt
  have hcomp : HasDerivAt (I_tau ∘ τ) (deriv I_tau (τ z) * (-χ z / μ)) z := hd.comp z hτ
  have hscale_ne : -χ z / μ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hχ) hμ
  have halg : (-χ z * I_tau (τ z) + ε z) / μ =
      (I_tau (τ z) - sourceFunction ε χ z) * (-χ z / μ) := by
    rw [sourceFunction_def]; field_simp [hμ, hχ]; ring
  refine ⟨fun h ↦ hcomp.congr_deriv (by rw [hd.unique h, halg]), fun h ↦ ?_⟩
  have heq := hcomp.unique h; rw [halg] at heq
  exact hd.congr_deriv (mul_right_cancel₀ hscale_ne heq)

/-- Exact formal solution of the plane-parallel optical-depth ODE `dI / dτ = I(τ) - S(τ)` with
boundary value `I(τ₀) = I_in`. -/
def opticalDepthFormalSolution (S : ℝ → ℝ) (τ₀ I_in τ : ℝ) : ℝ :=
  Real.exp (τ - τ₀) * I_in - ∫ τ' in τ₀..τ, Real.exp (τ - τ') * S τ'

theorem opticalDepthFormalSolution_def (S : ℝ → ℝ) (τ₀ I_in τ : ℝ) :
    opticalDepthFormalSolution S τ₀ I_in τ =
      Real.exp (τ - τ₀) * I_in - ∫ τ' in τ₀..τ, Real.exp (τ - τ') * S τ' := rfl

@[simp, grind =]
theorem opticalDepthFormalSolution_self (S : ℝ → ℝ) (τ₀ I_in : ℝ) :
    opticalDepthFormalSolution S τ₀ I_in τ₀ = I_in := by
  simp [opticalDepthFormalSolution_def]

/-- For continuous source function `S`, `opticalDepthFormalSolution S τ₀ I_in` solves
`dI / dτ = I(τ) - S(τ)` everywhere on `ℝ`. -/
theorem hasDerivAt_opticalDepthFormalSolution {S : ℝ → ℝ} (hS : Continuous S) (τ₀ I_in τ : ℝ) :
    HasDerivAt (opticalDepthFormalSolution S τ₀ I_in)
      (opticalDepthFormalSolution S τ₀ I_in τ - S τ) τ := by
  let g : ℝ → ℝ := fun τ' ↦ Real.exp (-τ') * S τ'
  have hg : Continuous g := (Real.continuous_exp.comp continuous_neg).mul hS
  have hfac (u : ℝ) : opticalDepthFormalSolution S τ₀ I_in u =
      Real.exp u * (Real.exp (-τ₀) * I_in - ∫ τ' in τ₀..u, g τ') := by
    rw [opticalDepthFormalSolution_def]
    have hint : (∫ τ' in τ₀..u, Real.exp (u - τ') * S τ') = Real.exp u * ∫ τ' in τ₀..u, g τ' := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ' _ ↦ by
        simp [g, sub_eq_add_neg, Real.exp_add, mul_assoc]
    rw [hint, sub_eq_add_neg u τ₀, Real.exp_add]; ring
  have hv_int : HasDerivAt (fun u ↦ ∫ τ' in τ₀..u, g τ') (g τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable τ₀ τ)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hv : HasDerivAt (fun u ↦ Real.exp (-τ₀) * I_in - ∫ τ' in τ₀..u, g τ') (-g τ) τ := by
    simpa using (hasDerivAt_const τ (Real.exp (-τ₀) * I_in)).fun_sub hv_int
  rw [funext hfac]
  refine ((Real.hasDerivAt_exp τ).fun_mul hv).congr_deriv ?_
  have hexp : Real.exp τ * Real.exp (-τ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change Real.exp τ * (Real.exp (-τ₀) * I_in - ∫ τ' in τ₀..τ, g τ') +
      Real.exp τ * -(Real.exp (-τ) * S τ) =
    Real.exp τ * (Real.exp (-τ₀) * I_in - ∫ τ' in τ₀..τ, g τ') - S τ
  linear_combination -S τ * hexp

/-- Uniqueness of the plane-parallel optical-depth initial-value problem `dI / dτ = I(τ) - S(τ)`,
`I(τ₀) = I_in`. -/
theorem eq_opticalDepthFormalSolution_of_hasDerivAt {S I : ℝ → ℝ} {τ₀ I_in : ℝ}
    (hS : Continuous S) (h0 : I τ₀ = I_in) (hI : ∀ τ, HasDerivAt I (I τ - S τ) τ) :
    I = opticalDepthFormalSolution S τ₀ I_in := by
  let d : ℝ → ℝ := fun τ ↦ I τ - opticalDepthFormalSolution S τ₀ I_in τ
  let w : ℝ → ℝ := fun τ ↦ d τ * Real.exp (-τ)
  have hw_deriv (τ : ℝ) : HasDerivAt w 0 τ := by
    have hd : HasDerivAt d (d τ) τ :=
      ((hI τ).fun_sub (hasDerivAt_opticalDepthFormalSolution hS τ₀ I_in τ)).congr_deriv
        (by simp only [d]; ring)
    exact (hd.fun_mul (hasDerivAt_id τ).fun_neg.exp).congr_deriv (by ring)
  ext τ
  have hconst : w τ = w τ₀ := is_const_of_deriv_eq_zero
    (fun u ↦ (hw_deriv u).differentiableAt) (fun u ↦ (hw_deriv u).deriv) τ τ₀
  rw [show w τ₀ = 0 by simp [w, d, h0]] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero _))

end ContinuousModel

/-! ### 2. Space-Based vs Ray-Based Ordering and Coupled Algebraic Reduction -/

section SpaceAndRayOrdering

/-- Bijection on `Fin (N_s * N_r)` mapping the space-major lexicographic index of `(i, k)`
(`i : Fin N_s`, `k : Fin N_r`) to its ray-major lexicographic index. -/
def spaceToRayEquiv (N_s N_r : ℕ) : Fin (N_s * N_r) ≃ Fin (N_s * N_r) :=
  ((finProdFinEquiv.symm.trans (Equiv.prodComm (Fin N_s) (Fin N_r))).trans
    finProdFinEquiv).trans (finCongr (Nat.mul_comm N_r N_s))
theorem spaceToRayEquiv_def (N_s N_r : ℕ) :
    spaceToRayEquiv N_s N_r =
      ((finProdFinEquiv.symm.trans (Equiv.prodComm (Fin N_s) (Fin N_r))).trans
        finProdFinEquiv).trans (finCongr (Nat.mul_comm N_r N_s)) := rfl
@[simp, grind =]
theorem spaceToRayEquiv_finProdFinEquiv {N_s N_r : ℕ} (i : Fin N_s) (k : Fin N_r) :
    spaceToRayEquiv N_s N_r (finProdFinEquiv (i, k)) =
      finCongr (Nat.mul_comm N_r N_s) (finProdFinEquiv (k, i)) := by simp [spaceToRayEquiv_def]
@[simp, grind =]
theorem spaceToRayEquiv_symm_finCongr_finProdFinEquiv {N_s N_r : ℕ} (k : Fin N_r) (i : Fin N_s) :
    (spaceToRayEquiv N_s N_r).symm (Fin.cast (Nat.mul_comm N_r N_s) (finProdFinEquiv (k, i))) =
      finProdFinEquiv (i, k) := by simp [spaceToRayEquiv_def]

/-- Permutation matrix `P : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ` converting a space-ordered
collocation vector `X` into its ray-ordered permutation `X̃ = P *ᵥ X`. -/
def rayPermMatrix (N_s N_r : ℕ) : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  Matrix.of fun i j ↦ if spaceToRayEquiv N_s N_r j = i then 1 else 0
theorem rayPermMatrix_def (N_s N_r : ℕ) :
    rayPermMatrix N_s N_r =
      Matrix.of fun i j ↦ if spaceToRayEquiv N_s N_r j = i then 1 else 0 := rfl
@[simp, grind =]
theorem rayPermMatrix_apply {N_s N_r : ℕ} (i j : Fin (N_s * N_r)) :
    rayPermMatrix N_s N_r i j = if spaceToRayEquiv N_s N_r j = i then 1 else 0 := rfl

@[simp]
theorem rayPermMatrix_mulVec {N_s N_r : ℕ} (X : Fin (N_s * N_r) → ℝ) (i : Fin (N_s * N_r)) :
    (rayPermMatrix N_s N_r *ᵥ X) i = X ((spaceToRayEquiv N_s N_r).symm i) := by
  simp only [Matrix.mulVec, dotProduct, rayPermMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((spaceToRayEquiv N_s N_r).symm i)]
  · simp
  · intro j _ hj
    simp [show spaceToRayEquiv N_s N_r j ≠ i from fun h ↦
      hj ((spaceToRayEquiv N_s N_r).eq_symm_apply.mpr h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Evaluating `rayPermMatrix N_s N_r *ᵥ X` at `spaceToRayEquiv N_s N_r p` recovers `X p`. -/
theorem rayPermMatrix_mulVec_spaceToRayEquiv {N_s N_r : ℕ} (X : Fin (N_s * N_r) → ℝ)
    (p : Fin (N_s * N_r)) :
    (rayPermMatrix N_s N_r *ᵥ X) (spaceToRayEquiv N_s N_r p) = X p := by simp

@[simp]
theorem rayPermMatrix_transpose_mulVec {N_s N_r : ℕ} (Y : Fin (N_s * N_r) → ℝ)
    (p : Fin (N_s * N_r)) :
    ((rayPermMatrix N_s N_r)ᵀ *ᵥ Y) p = Y (spaceToRayEquiv N_s N_r p) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rayPermMatrix_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (spaceToRayEquiv N_s N_r p)]
  · simp
  · intro i _ hi; simp [hi.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Orthogonality identity `Pᵀ * P = 1` for `rayPermMatrix`. -/
@[simp]
theorem rayPermMatrix_transpose_mul_self (N_s N_r : ℕ) :
    (rayPermMatrix N_s N_r)ᵀ * rayPermMatrix N_s N_r = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rayPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (spaceToRayEquiv N_s N_r i)]
  · simp [(spaceToRayEquiv N_s N_r).injective.eq_iff, eq_comm]
  · intro a _ ha; simp [ha.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Orthogonality identity `P * Pᵀ = 1` for `rayPermMatrix`. -/
@[simp]
theorem rayPermMatrix_mul_transpose_self (N_s N_r : ℕ) :
    rayPermMatrix N_s N_r * (rayPermMatrix N_s N_r)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rayPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((spaceToRayEquiv N_s N_r).symm i)]
  · by_cases hij : i = j <;> simp [hij]
  · intro a _ ha
    simp [show spaceToRayEquiv N_s N_r a ≠ i from fun h ↦
      ha ((spaceToRayEquiv N_s N_r).eq_symm_apply.mpr h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Invertible linear-group bundling `GL (Fin (N_s * N_r)) ℝ` of `rayPermMatrix N_s N_r`. -/
def rayPermGL (N_s N_r : ℕ) : GL (Fin (N_s * N_r)) ℝ :=
  ⟨rayPermMatrix N_s N_r, (rayPermMatrix N_s N_r)ᵀ,
    rayPermMatrix_mul_transpose_self N_s N_r, rayPermMatrix_transpose_mul_self N_s N_r⟩
@[simp]
theorem rayPermGL_coe (N_s N_r : ℕ) :
    ((rayPermGL N_s N_r : GL (Fin (N_s * N_r)) ℝ) :
      Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) = rayPermMatrix N_s N_r := rfl
@[simp]
theorem rayPermGL_inv_coe (N_s N_r : ℕ) :
    (((rayPermGL N_s N_r)⁻¹ : GL (Fin (N_s * N_r)) ℝ) :
      Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) = (rayPermMatrix N_s N_r)ᵀ := rfl

/-- Orthogonal / unitary group bundling `Matrix.unitaryGroup (Fin (N_s * N_r)) ℝ` of
`rayPermMatrix N_s N_r`. -/
def rayPermUnitary (N_s N_r : ℕ) : Matrix.unitaryGroup (Fin (N_s * N_r)) ℝ :=
  ⟨rayPermMatrix N_s N_r, Unitary.mem_iff.mpr
    ⟨by simp [Matrix.star_eq_conjTranspose], by simp [Matrix.star_eq_conjTranspose]⟩⟩
@[simp]
theorem rayPermUnitary_coe (N_s N_r : ℕ) :
    (rayPermUnitary N_s N_r : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) =
      rayPermMatrix N_s N_r := rfl

/-- Entrywise evaluation of `Pᵀ * M * P`. -/
theorem rayPermMatrix_transpose_mul_mul_self {N_s N_r : ℕ}
    (M : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) (p q : Fin (N_s * N_r)) :
    ((rayPermMatrix N_s N_r)ᵀ * M * rayPermMatrix N_s N_r) p q =
      M (spaceToRayEquiv N_s N_r p) (spaceToRayEquiv N_s N_r q) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rayPermMatrix_apply]
  rw [Finset.sum_eq_single (spaceToRayEquiv N_s N_r q)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (spaceToRayEquiv N_s N_r p)]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro b _ hb; simp [hb.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma rayPermMatrix_transpose_eq_star_unitary (N_s N_r : ℕ) :
    (rayPermMatrix N_s N_r)ᵀ =
      ((star (rayPermUnitary N_s N_r) : Matrix.unitaryGroup (Fin (N_s * N_r)) ℝ) :
        Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) := by
  simp [Unitary.coe_star, Matrix.star_eq_conjTranspose]

/-- Conjugation `Pᵀ * M * P` preserves the complex eigenvalue multiset. -/
theorem eigenvalueMultiset_rayPerm_conj {N_s N_r : ℕ}
    (M : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) :
    Matrix.eigenvalueMultiset ((rayPermMatrix N_s N_r)ᵀ * M * rayPermMatrix N_s N_r) =
      Matrix.eigenvalueMultiset M := by
  have h := Matrix.eigenvalueMultiset_conj (rayPermGL N_s N_r)⁻¹ M
  rwa [rayPermGL_inv_coe, inv_inv, rayPermGL_coe] at h

/-- Conjugation `Pᵀ * M * P` preserves every Schatten `p`-quasinorm. -/
theorem schattenNorm_rayPerm_conj {N_s N_r : ℕ} (p : ℝ)
    (M : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) :
    Matrix.schattenNorm p ((rayPermMatrix N_s N_r)ᵀ * M * rayPermMatrix N_s N_r) =
      Matrix.schattenNorm p M := by
  rw [rayPermMatrix_transpose_eq_star_unitary, ← rayPermUnitary_coe,
    Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]

/-- Conjugation `Pᵀ * M * P` preserves the Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_rayPerm_conj {N_s N_r : ℕ}
    (M : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) :
    ‖(rayPermMatrix N_s N_r)ᵀ * M * rayPermMatrix N_s N_r‖ = ‖M‖ := by
  rw [rayPermMatrix_transpose_eq_star_unitary, ← rayPermUnitary_coe,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Conjugation `Pᵀ * M * P` preserves eigenvalue test averages `Matrix.eigMean`. -/
theorem eigMean_rayPerm_conj {N_s N_r : ℕ} (F : ℂ → ℝ)
    (M : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) :
    Matrix.eigMean F ((rayPermMatrix N_s N_r)ᵀ * M * rayPermMatrix N_s N_r) =
      Matrix.eigMean F M := by
  have h := Matrix.eigMean_conj F (rayPermGL N_s N_r)⁻¹ M
  rwa [rayPermGL_inv_coe, inv_inv, rayPermGL_coe] at h

/-- Conjugation `Pᵀ * M * P` preserves singular-value test averages `Matrix.svMean`. -/
theorem svMean_rayPerm_conj {N_s N_r : ℕ} (F : ℝ → ℝ)
    (M : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ) :
    Matrix.svMean F ((rayPermMatrix N_s N_r)ᵀ * M * rayPermMatrix N_s N_r) =
      Matrix.svMean F M := by
  rw [rayPermMatrix_transpose_eq_star_unitary, ← rayPermUnitary_coe,
    Matrix.svMean_mul_unitary, Matrix.svMean_unitary_mul]

/-- Global eliminated radiative transfer matrix `A_N = I_N - L_mat * S_mat`. -/
def rtOperatorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (L_mat S_mat : Matrix n n ℝ) : Matrix n n ℝ := 1 - L_mat * S_mat
theorem rtOperatorMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (L_mat S_mat : Matrix n n ℝ) : rtOperatorMatrix L_mat S_mat = 1 - L_mat * S_mat := rfl

/-- Right-hand side vector `b = L_mat *ᵥ t + I_in` of the eliminated radiative transfer problem. -/
def rtRhsVector {n : Type*} [Fintype n] (L_mat : Matrix n n ℝ) (t I_in : n → ℝ) : n → ℝ :=
  L_mat *ᵥ t + I_in
theorem rtRhsVector_def {n : Type*} [Fintype n] (L_mat : Matrix n n ℝ) (t I_in : n → ℝ) :
    rtRhsVector L_mat t I_in = L_mat *ᵥ t + I_in := rfl

/-- Exact equivalence between the coupled discrete radiative transfer equations
`I = L_mat *ᵥ S + I_in`, `S = S_mat *ᵥ I + t` and the eliminated second-kind Fredholm equation
`(1 - L_mat * S_mat) *ᵥ I = L_mat *ᵥ t + I_in` paired with `S = S_mat *ᵥ I + t`. -/
theorem coupled_algebraic_iff_rtOperatorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (L_mat S_mat : Matrix n n ℝ) (I S t I_in : n → ℝ) :
    (I = L_mat *ᵥ S + I_in ∧ S = S_mat *ᵥ I + t) ↔
      (rtOperatorMatrix L_mat S_mat *ᵥ I = rtRhsVector L_mat t I_in ∧ S = S_mat *ᵥ I + t) := by
  rw [rtOperatorMatrix_def, rtRhsVector_def]; constructor
  · rintro ⟨hI, rfl⟩; refine ⟨?_, rfl⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]; rw [Matrix.mulVec_add] at hI
    ext i; have hi := congrFun hI i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  · rintro ⟨hA, rfl⟩; refine ⟨?_, rfl⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hA; rw [Matrix.mulVec_add]
    ext i; have hi := congrFun hA i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith

/-- Eliminating `S`: there exists a discrete source vector `S` solving the coupled algebraic
radiative transfer equations with `I` if and only if
`(1 - L_mat * S_mat) *ᵥ I = L_mat *ᵥ t + I_in`. -/
theorem exists_source_coupled_iff_rtOperatorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (L_mat S_mat : Matrix n n ℝ) (I t I_in : n → ℝ) :
    (∃ S, I = L_mat *ᵥ S + I_in ∧ S = S_mat *ᵥ I + t) ↔
      rtOperatorMatrix L_mat S_mat *ᵥ I = rtRhsVector L_mat t I_in :=
  ⟨fun ⟨S, hS⟩ ↦ ((coupled_algebraic_iff_rtOperatorMatrix L_mat S_mat I S t I_in).mp hS).1,
   fun hA ↦ ⟨S_mat *ᵥ I + t,
     (coupled_algebraic_iff_rtOperatorMatrix L_mat S_mat I (S_mat *ᵥ I + t) t I_in).mpr ⟨hA, rfl⟩⟩⟩

end SpaceAndRayOrdering

/-! ### 3. Implicit Euler Transfer Operator `Λ_N` and Spectral / Norm Bounds -/

section ImplicitEulerTransfer

/-- Optical-depth step `Δτ_l = τ_{l+1} - τ_l` on a spatial grid `τ : Fin N_s → ℝ`. -/
def opticalDepthStep {N_s : ℕ} (τ : Fin N_s → ℝ) (l : Fin (N_s - 1)) : ℝ :=
  τ ⟨(l : ℕ) + 1, by omega⟩ - τ ⟨(l : ℕ), by omega⟩

theorem opticalDepthStep_def {N_s : ℕ} (τ : Fin N_s → ℝ) (l : Fin (N_s - 1)) :
    opticalDepthStep τ l = τ ⟨(l : ℕ) + 1, by omega⟩ - τ ⟨(l : ℕ), by omega⟩ := rfl
/-- For strictly increasing `τ`, every step `opticalDepthStep τ l` is strictly positive. -/
theorem opticalDepthStep_pos_of_strictMono {N_s : ℕ} {τ : Fin N_s → ℝ} (hτ : StrictMono τ)
    (l : Fin (N_s - 1)) : 0 < opticalDepthStep τ l :=
  sub_pos.mpr (hτ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))

/-- Downward (`μ < 0`) implicit Euler source weight `f_{i, j}` on `Fin N_s`, equal to
`δ_{j-1} / ∏_{l = j-1}^{i-1} (1 + δ_l)` for `1 ≤ j ≤ i` (`0`-indexed) and `0` otherwise. -/
def fWeight (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) : ℝ :=
  if hj : 0 < (j : ℕ) ∧ j ≤ i then
    δ ⟨(j : ℕ) - 1, by have := i.isLt; have : (j : ℕ) ≤ (i : ℕ) := hj.2; omega⟩ /
      ∏ l ∈ Finset.univ.filter
        (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)), (1 + δ l)
  else 0
theorem fWeight_def (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) :
    fWeight N_s δ i j =
      if hj : 0 < (j : ℕ) ∧ j ≤ i then
        δ ⟨(j : ℕ) - 1, by have := i.isLt; have : (j : ℕ) ≤ (i : ℕ) := hj.2; omega⟩ /
          ∏ l ∈ Finset.univ.filter
            (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)), (1 + δ l)
      else 0 := rfl
/-- Explicit product formula for `fWeight` when `0 < j` and `j ≤ i`. -/
theorem fWeight_of_pos_of_le {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i j : Fin N_s}
    (hj : 0 < (j : ℕ)) (hji : j ≤ i) :
    fWeight N_s δ i j =
      δ ⟨(j : ℕ) - 1, by have := i.isLt; have : (j : ℕ) ≤ (i : ℕ) := hji; omega⟩ /
        ∏ l ∈ Finset.univ.filter
          (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)), (1 + δ l) := by
  simp only [fWeight_def, hj, hji, and_self, ↓reduceDIte]
theorem fWeight_eq_zero_of_zero {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s)
    {j : Fin N_s} (hj : (j : ℕ) = 0) : fWeight N_s δ i j = 0 := by
  have h : ¬(0 < (j : ℕ) ∧ j ≤ i) := by omega
  simp only [fWeight_def, h, ↓reduceDIte]
theorem fWeight_eq_zero_of_lt {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i j : Fin N_s} (hij : i < j) :
    fWeight N_s δ i j = 0 := by
  have h : ¬(0 < (j : ℕ) ∧ j ≤ i) := fun hc ↦ not_le_of_gt hij hc.2
  simp only [fWeight_def, h, ↓reduceDIte]
/-- Diagonal value `fWeight N_s δ i i = δ_{i-1} / (1 + δ_{i-1})` for `0 < i`. -/
theorem fWeight_diag_of_pos {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i : Fin N_s} (hi : 0 < (i : ℕ)) :
    fWeight N_s δ i i =
      δ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ /
        (1 + δ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) := by
  rw [fWeight_of_pos_of_le δ hi le_rfl]
  let idx : Fin (N_s - 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  have hfilt : Finset.univ.filter
      (fun l : Fin (N_s - 1) ↦ (i : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)) = {idx} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, idx]
    omega
  rw [hfilt, Finset.prod_singleton]
/-- Nonnegativity of `fWeight` when all step sizes are nonnegative. -/
theorem fWeight_nonneg {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 0 ≤ δ l) (i j : Fin N_s) :
    0 ≤ fWeight N_s δ i j := by
  rw [fWeight_def]; split_ifs
  · exact div_nonneg (hδ _) (Finset.prod_nonneg fun l _ ↦ by linarith [hδ l])
  · exact le_rfl

/-- Downward (`μ < 0`) implicit Euler boundary attenuation `f_i = 1 / ∏_{l = 0}^{i - 1} (1 + δ_l)`.
-/
def fBoundary (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s) : ℝ :=
  1 / ∏ l ∈ Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (l : ℕ) < (i : ℕ)), (1 + δ l)
theorem fBoundary_def (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s) :
    fBoundary N_s δ i =
      1 / ∏ l ∈ Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (l : ℕ) < (i : ℕ)), (1 + δ l) := rfl
@[simp]
theorem fBoundary_zero {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i : Fin N_s} (hi : (i : ℕ) = 0) :
    fBoundary N_s δ i = 1 := by
  rw [fBoundary_def, hi]
  rw [show Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (l : ℕ) < 0) = ∅ by ext l; simp,
    Finset.prod_empty, div_one]
/-- Strict positivity of `fBoundary` when `∀ l, 0 ≤ δ l`. -/
theorem fBoundary_pos {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 0 ≤ δ l) (i : Fin N_s) :
    0 < fBoundary N_s δ i := div_pos zero_lt_one (Finset.prod_pos fun l _ ↦ by linarith [hδ l])

/-- Upward (`μ > 0`) implicit Euler source weight `h_{i, j}` on `Fin N_s`, equal to
`δ_j / ∏_{l = i}^j (1 + δ_l)` for `i ≤ j < N_s - 1` and `0` otherwise. -/
def hWeight (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) : ℝ :=
  if hj : i ≤ j ∧ (j : ℕ) < N_s - 1 then
    δ ⟨(j : ℕ), hj.2⟩ /
      ∏ l ∈ Finset.univ.filter
        (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ)), (1 + δ l)
  else 0
theorem hWeight_def (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) :
    hWeight N_s δ i j =
      if hj : i ≤ j ∧ (j : ℕ) < N_s - 1 then
        δ ⟨(j : ℕ), hj.2⟩ /
          ∏ l ∈ Finset.univ.filter
            (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ)), (1 + δ l)
      else 0 := rfl
/-- Explicit product formula for `hWeight` when `i ≤ j` and `j < N_s - 1`. -/
theorem hWeight_of_le_of_lt {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i j : Fin N_s}
    (hij : i ≤ j) (hj : (j : ℕ) < N_s - 1) :
    hWeight N_s δ i j =
      δ ⟨(j : ℕ), hj⟩ /
        ∏ l ∈ Finset.univ.filter
          (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (j : ℕ)), (1 + δ l) := by
  simp only [hWeight_def, hij, hj, and_self, ↓reduceDIte]
theorem hWeight_eq_zero_of_lt {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i j : Fin N_s} (hji : j < i) :
    hWeight N_s δ i j = 0 := by
  have h : ¬(i ≤ j ∧ (j : ℕ) < N_s - 1) := fun hc ↦ not_le_of_gt hji hc.1
  simp only [hWeight_def, h, ↓reduceDIte]
theorem hWeight_eq_zero_of_last {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s)
    {j : Fin N_s} (hj : N_s - 1 ≤ (j : ℕ)) : hWeight N_s δ i j = 0 := by
  have h : ¬(i ≤ j ∧ (j : ℕ) < N_s - 1) := fun hc ↦ not_lt_of_ge hj hc.2
  simp only [hWeight_def, h, ↓reduceDIte]

/-- Upward (`μ > 0`) implicit Euler boundary attenuation `h_i = 1 / ∏_{l = i}^{N_s - 2} (1 + δ_l)`.
-/
def hBoundary (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s) : ℝ :=
  1 / ∏ l ∈ Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ)), (1 + δ l)
theorem hBoundary_def (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s) :
    hBoundary N_s δ i =
      1 / ∏ l ∈ Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ)), (1 + δ l) := rfl
@[simp]
theorem hBoundary_last {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) {i : Fin N_s} (hi : N_s - 1 ≤ (i : ℕ)) :
    hBoundary N_s δ i = 1 := by
  rw [hBoundary_def]
  have hemp : Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ)) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := l.isLt; omega
  rw [hemp, Finset.prod_empty, div_one]

/-- Reversal duality between `hBoundary` and `fBoundary` under `Fin.rev`. -/
theorem hBoundary_eq_fBoundary_rev {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (i : Fin N_s) :
    hBoundary N_s δ i = fBoundary N_s (δ ∘ Fin.rev) i.rev := by
  rw [hBoundary_def, fBoundary_def]; congr 1
  refine Finset.prod_bij (fun l _ ↦ l.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
    (fun l _ ↦ by simp [Function.comp_apply])
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have := i.isLt; have := l.isLt; rw [Fin.val_rev, Fin.val_rev]; omega
  · intro b hb; refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have := i.isLt; have := b.isLt; rw [Fin.val_rev] at hb; rw [Fin.val_rev]; omega

/-- Reversal duality between `hWeight` and `fWeight` under `Fin.rev`. -/
theorem hWeight_eq_fWeight_rev {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) :
    hWeight N_s δ i j = fWeight N_s (δ ∘ Fin.rev) i.rev j.rev := by
  have hi := i.isLt; have hj := j.isLt
  by_cases hcond : i ≤ j ∧ (j : ℕ) < N_s - 1
  · obtain ⟨hij, hjlt⟩ := hcond
    have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
    have hjrev_pos : 0 < (j.rev : ℕ) := by rw [Fin.val_rev]; omega
    have hjirev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    rw [hWeight_of_le_of_lt δ hij hjlt, fWeight_of_pos_of_le (δ ∘ Fin.rev) hjrev_pos hjirev]
    have hnum : δ ⟨(j : ℕ), hjlt⟩ =
        (δ ∘ Fin.rev) ⟨(j.rev : ℕ) - 1,
          by have := i.rev.isLt; have : (j.rev : ℕ) ≤ (i.rev : ℕ) := hjirev; omega⟩ := by
      simp only [Function.comp_apply]; congr 1; ext; simp only [Fin.val_rev]; omega
    rw [hnum]; congr 1
    refine Finset.prod_bij (fun l _ ↦ l.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
      (fun l _ ↦ by simp [Function.comp_apply])
    · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := l.isLt; rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]; omega
    · intro b hb; refine ⟨b.rev, ?_, Fin.rev_rev b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have := b.isLt; rw [Fin.val_rev, Fin.val_rev] at hb; rw [Fin.val_rev]; omega
  · have hcond' : ¬(0 < (j.rev : ℕ) ∧ j.rev ≤ i.rev) := by
      rintro ⟨hpos, hle⟩; apply hcond; rw [Fin.val_rev] at hpos
      exact ⟨Fin.rev_le_rev.mp hle, by omega⟩
    simp only [hWeight_def, fWeight_def, hcond, hcond', ↓reduceDIte]

/-- Nonnegativity of `hWeight` when all step sizes are nonnegative. -/
theorem hWeight_nonneg {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 0 ≤ δ l) (i j : Fin N_s) :
    0 ≤ hWeight N_s δ i j :=
  hWeight_eq_fWeight_rev δ i j ▸ fWeight_nonneg (fun l ↦ hδ l.rev) i.rev j.rev
/-- Strict positivity of `hBoundary` when `∀ l, 0 ≤ δ l`. -/
theorem hBoundary_pos {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 0 ≤ δ l) (i : Fin N_s) :
    0 < hBoundary N_s δ i :=
  hBoundary_eq_fBoundary_rev δ i ▸ fBoundary_pos (fun l ↦ hδ l.rev) i.rev

/-- Downward (incoming-ray, `μ < 0`) implicit Euler transfer matrix
`Λ^↓ : Matrix (Fin N_s) (Fin N_s) ℝ`. -/
def lambdaDown (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) : Matrix (Fin N_s) (Fin N_s) ℝ :=
  Matrix.of (fWeight N_s δ)
theorem lambdaDown_def (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    lambdaDown N_s δ = Matrix.of (fWeight N_s δ) := rfl
@[simp, grind =]
theorem lambdaDown_apply {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) :
    lambdaDown N_s δ i j = fWeight N_s δ i j := rfl
/-- `lambdaDown N_s δ` is lower triangular. -/
theorem isLowerTriangular_lambdaDown (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    (lambdaDown N_s δ).IsLowerTriangular := fun _ _ hij ↦ fWeight_eq_zero_of_lt δ hij

/-- Upward (outgoing-ray, `μ > 0`) implicit Euler transfer matrix
`Λ^↑ : Matrix (Fin N_s) (Fin N_s) ℝ`. -/
def lambdaUp (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) : Matrix (Fin N_s) (Fin N_s) ℝ :=
  Matrix.of (hWeight N_s δ)
theorem lambdaUp_def (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    lambdaUp N_s δ = Matrix.of (hWeight N_s δ) := rfl
@[simp, grind =]
theorem lambdaUp_apply {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (i j : Fin N_s) :
    lambdaUp N_s δ i j = hWeight N_s δ i j := rfl
/-- `lambdaUp N_s δ` is upper triangular. -/
theorem isUpperTriangular_lambdaUp (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    (lambdaUp N_s δ).IsUpperTriangular := fun _ _ hji ↦ hWeight_eq_zero_of_lt δ hji
/-- Spatial order-reversal identity
`lambdaUp N_s δ = Matrix.reindex Fin.revPerm Fin.revPerm (lambdaDown N_s (δ ∘ Fin.rev))`. -/
theorem lambdaUp_eq_reindex_rev (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    lambdaUp N_s δ = Matrix.reindex Fin.revPerm Fin.revPerm (lambdaDown N_s (δ ∘ Fin.rev)) := by
  ext i j; simp [hWeight_eq_fWeight_rev]

private lemma fBoundary_step {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (m : Fin (N_s - 1)) :
    fBoundary N_s δ ⟨(m : ℕ) + 1, by omega⟩ =
      fBoundary N_s δ ⟨(m : ℕ), by omega⟩ / (1 + δ m) := by
  rw [fBoundary_def, fBoundary_def]
  have hfilt : Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (l : ℕ) < (m : ℕ) + 1) =
      insert m (Finset.univ.filter (fun l : Fin (N_s - 1) ↦ (l : ℕ) < (m : ℕ))) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.prod_insert (by simp), mul_comm (1 + δ m), div_mul_eq_div_div]

private lemma fWeight_step_lt {N_s : ℕ} (δ : Fin (N_s - 1) → ℝ) (m : Fin (N_s - 1))
    {j : Fin N_s} (hj : 0 < (j : ℕ)) (hjm : (j : ℕ) ≤ (m : ℕ)) :
    fWeight N_s δ ⟨(m : ℕ) + 1, by omega⟩ j =
      fWeight N_s δ ⟨(m : ℕ), by omega⟩ j / (1 + δ m) := by
  have hle1 : j ≤ ⟨(m : ℕ) + 1, by omega⟩ := Fin.le_iff_val_le_val.mpr (by simp; omega)
  have hle0 : j ≤ ⟨(m : ℕ), by omega⟩ := Fin.le_iff_val_le_val.mpr hjm
  rw [fWeight_of_pos_of_le δ hj hle1, fWeight_of_pos_of_le δ hj hle0]
  have hfilt : Finset.univ.filter
      (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (m : ℕ) + 1) =
      insert m (Finset.univ.filter
        (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (m : ℕ))) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.prod_insert (by simp), mul_comm (1 + δ m), div_mul_eq_div_div]

/-- Exact equivalence between the downward implicit Euler recurrence
`(1 + δ_l) I_{l+1} = I_l + δ_l S_{l+1}` with incoming boundary condition `I_0 = I_in` and the
closed-form matrix equation `I = Λ^↓ S + I_in fBoundary`. -/
theorem implicitEuler_down_iff_lambdaDown {N_s : ℕ} (hN : 0 < N_s)
    {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 1 + δ l ≠ 0) (I S : Fin N_s → ℝ) (I_in : ℝ) :
    (I ⟨0, hN⟩ = I_in ∧
      ∀ l : Fin (N_s - 1),
        I ⟨(l : ℕ) + 1, by omega⟩ =
          (I ⟨(l : ℕ), by omega⟩ + δ l * S ⟨(l : ℕ) + 1, by omega⟩) / (1 + δ l)) ↔
      I = lambdaDown N_s δ *ᵥ S + I_in • fBoundary N_s δ := by
  let Isol : Fin N_s → ℝ := lambdaDown N_s δ *ᵥ S + I_in • fBoundary N_s δ
  have hsol_zero : Isol ⟨0, hN⟩ = I_in := by
    change (∑ j : Fin N_s, fWeight N_s δ ⟨0, hN⟩ j * S j) + I_in * fBoundary N_s δ ⟨0, hN⟩ = I_in
    have hsum : (∑ j : Fin N_s, fWeight N_s δ ⟨0, hN⟩ j * S j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · rw [fWeight_eq_zero_of_zero δ _ hj0, zero_mul]
      · rw [fWeight_eq_zero_of_lt δ (Fin.mk_lt_mk.mpr hjpos), zero_mul]
    rw [hsum, fBoundary_zero δ rfl, mul_one, zero_add]
  have hsol_step (l : Fin (N_s - 1)) :
      Isol ⟨(l : ℕ) + 1, by omega⟩ =
        (Isol ⟨(l : ℕ), by omega⟩ + δ l * S ⟨(l : ℕ) + 1, by omega⟩) / (1 + δ l) := by
    have hden := hδ l
    let i0 : Fin N_s := ⟨(l : ℕ), by omega⟩
    let i1 : Fin N_s := ⟨(l : ℕ) + 1, by omega⟩
    have hsplit : (∑ j : Fin N_s, fWeight N_s δ i1 j * S j) =
        (∑ j : Fin N_s, fWeight N_s δ i0 j * S j) / (1 + δ l) + (δ l / (1 + δ l)) * S i1 := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun j ↦ fWeight N_s δ i1 j * S j)
        (Finset.mem_univ i1)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun j ↦ fWeight N_s δ i0 j * S j)
        (Finset.mem_univ i1)).symm
      have hi01 : fWeight N_s δ i0 i1 = 0 :=
        fWeight_eq_zero_of_lt δ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have hi11 : fWeight N_s δ i1 i1 = δ l / (1 + δ l) := by
        simpa [i1] using fWeight_diag_of_pos δ (i := i1) (Nat.succ_pos _)
      have herase : (∑ j ∈ Finset.univ.erase i1, fWeight N_s δ i1 j * S j) =
          (∑ j ∈ Finset.univ.erase i1, fWeight N_s δ i0 j * S j) / (1 + δ l) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ne : (j : ℕ) ≠ (l : ℕ) + 1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
        · rw [fWeight_eq_zero_of_zero δ _ hj0, fWeight_eq_zero_of_zero δ _ hj0]; simp
        · rcases lt_or_gt_of_ne hj_ne with hjlt | hjgt
          · rw [show fWeight N_s δ i1 j = fWeight N_s δ i0 j / (1 + δ l) from
                fWeight_step_lt δ l hjpos (Nat.le_of_lt_succ hjlt), div_mul_eq_mul_div]
          · rw [fWeight_eq_zero_of_lt δ (Fin.mk_lt_mk.mpr hjgt : i1 < j),
              fWeight_eq_zero_of_lt δ
                (Fin.mk_lt_mk.mpr (Nat.lt_trans (Nat.lt_succ_self _) hjgt) : i0 < j)]; simp
      rw [h1, h2, hi01, zero_mul, zero_add, hi11, herase]; ring
    change (∑ j : Fin N_s, fWeight N_s δ i1 j * S j) + I_in * fBoundary N_s δ i1 =
      (((∑ j : Fin N_s, fWeight N_s δ i0 j * S j) + I_in * fBoundary N_s δ i0) +
        δ l * S i1) / (1 + δ l)
    rw [hsplit, show fBoundary N_s δ i1 = fBoundary N_s δ i0 / (1 + δ l) from fBoundary_step δ l]
    field_simp [hden]; ring
  constructor
  · rintro ⟨h0, hrec⟩; ext ⟨k, hk⟩
    induction k with
    | zero => exact h0.trans hsol_zero.symm
    | succ k ih =>
      let l : Fin (N_s - 1) := ⟨k, by omega⟩
      have hk' : k < N_s := by omega
      rw [hrec l, ih hk', ← hsol_step l]
  · rintro rfl; exact ⟨hsol_zero, hsol_step⟩

/-- Exact equivalence between the upward implicit Euler recurrence
`(1 + δ_l) I_l = I_{l+1} + δ_l S_l` with deep incoming boundary condition `I_{N_s - 1} = I_in`
and the closed-form matrix equation `I = Λ^↑ S + I_in hBoundary`. -/
theorem implicitEuler_up_iff_lambdaUp {N_s : ℕ} (hN : 0 < N_s)
    {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 1 + δ l ≠ 0) (I S : Fin N_s → ℝ) (I_in : ℝ) :
    (I ⟨N_s - 1, by omega⟩ = I_in ∧
      ∀ l : Fin (N_s - 1),
        I ⟨(l : ℕ), by omega⟩ =
          (I ⟨(l : ℕ) + 1, by omega⟩ + δ l * S ⟨(l : ℕ), by omega⟩) / (1 + δ l)) ↔
      I = lambdaUp N_s δ *ᵥ S + I_in • hBoundary N_s δ := by
  have hδ_rev : ∀ l : Fin (N_s - 1), 1 + (δ ∘ Fin.rev) l ≠ 0 := fun l ↦ hδ l.rev
  have hdown := implicitEuler_down_iff_lambdaDown hN hδ_rev (I ∘ Fin.rev) (S ∘ Fin.rev) I_in
  have h0_eq : (⟨0, hN⟩ : Fin N_s).rev = ⟨N_s - 1, by omega⟩ := by ext; simp [Fin.val_rev]
  have hrec_iff :
      (∀ l : Fin (N_s - 1),
        (I ∘ Fin.rev) ⟨(l : ℕ) + 1, by omega⟩ =
          ((I ∘ Fin.rev) ⟨(l : ℕ), by omega⟩ +
            (δ ∘ Fin.rev) l * (S ∘ Fin.rev) ⟨(l : ℕ) + 1, by omega⟩) /
            (1 + (δ ∘ Fin.rev) l)) ↔
      (∀ l : Fin (N_s - 1),
        I ⟨(l : ℕ), by omega⟩ =
          (I ⟨(l : ℕ) + 1, by omega⟩ + δ l * S ⟨(l : ℕ), by omega⟩) / (1 + δ l)) := by
    constructor
    · intro h l; have hl := h l.rev
      dsimp only [Function.comp_apply] at hl
      have hr1 : (⟨(l.rev : ℕ) + 1, by have := l.rev.isLt; omega⟩ : Fin N_s).rev =
          ⟨(l : ℕ), by omega⟩ := by ext; simp only [Fin.val_rev]; have := l.isLt; omega
      have hr0 : (⟨(l.rev : ℕ), by have := l.rev.isLt; omega⟩ : Fin N_s).rev =
          ⟨(l : ℕ) + 1, by omega⟩ := by ext; simp only [Fin.val_rev]; have := l.isLt; omega
      rwa [Fin.rev_rev, hr1, hr0] at hl
    · intro h l; have hl := h l.rev
      have hr1 : (⟨(l : ℕ) + 1, by omega⟩ : Fin N_s).rev =
          ⟨(l.rev : ℕ), by have := l.rev.isLt; omega⟩ := by
        ext; simp only [Fin.val_rev]; have := l.isLt; omega
      have hr0 : (⟨(l : ℕ), by omega⟩ : Fin N_s).rev =
          ⟨(l.rev : ℕ) + 1, by have := l.rev.isLt; omega⟩ := by
        ext; simp only [Fin.val_rev]; have := l.isLt; omega
      dsimp only [Function.comp_apply]; rwa [hr1, hr0]
  have hmat_iff :
      (I ∘ Fin.rev =
        lambdaDown N_s (δ ∘ Fin.rev) *ᵥ (S ∘ Fin.rev) + I_in • fBoundary N_s (δ ∘ Fin.rev)) ↔
      (I = lambdaUp N_s δ *ᵥ S + I_in • hBoundary N_s δ) := by
    have hmul (i : Fin N_s) :
        (lambdaDown N_s (δ ∘ Fin.rev) *ᵥ (S ∘ Fin.rev)) i.rev = (lambdaUp N_s δ *ᵥ S) i := by
      simp only [Matrix.mulVec, dotProduct, lambdaDown_apply, lambdaUp_apply, Function.comp_apply]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp [hWeight_eq_fWeight_rev]
    constructor
    · intro h; ext i; have hi := congrFun h i.rev
      dsimp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rwa [Fin.rev_rev, hmul i, ← hBoundary_eq_fBoundary_rev] at hi
    · intro h; ext i; have hi := congrFun h i.rev
      dsimp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmi := hmul i.rev; rw [Fin.rev_rev] at hmi
      rwa [← hmi, hBoundary_eq_fBoundary_rev, Fin.rev_rev] at hi
  rw [← hmat_iff, ← hdown, ← hrec_iff]; simp [Function.comp_apply, h0_eq]

/-- Partition-of-unity identity for downward implicit Euler weights:
`fBoundary N_s δ i + ∑ j, fWeight N_s δ i j = 1` whenever `∀ l, 1 + δ l ≠ 0`. -/
theorem fBoundary_add_sum_fWeight {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ}
    (hδ : ∀ l, 1 + δ l ≠ 0) (i : Fin N_s) :
    fBoundary N_s δ i + ∑ j : Fin N_s, fWeight N_s δ i j = 1 := by
  have hN : 0 < N_s := (Nat.zero_le (i : ℕ)).trans_lt i.isLt
  have hi := congrFun ((implicitEuler_down_iff_lambdaDown hN hδ (fun _ ↦ 1) (fun _ ↦ 1) 1).mp
    ⟨rfl, fun l ↦ by rw [mul_one, div_self (hδ l)]⟩) i
  simp only [Pi.add_apply, one_smul, Matrix.mulVec, dotProduct, mul_one, lambdaDown_apply] at hi
  linarith

/-- Partition-of-unity identity for upward implicit Euler weights:
`hBoundary N_s δ i + ∑ j, hWeight N_s δ i j = 1` whenever `∀ l, 1 + δ l ≠ 0`. -/
theorem hBoundary_add_sum_hWeight {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ}
    (hδ : ∀ l, 1 + δ l ≠ 0) (i : Fin N_s) :
    hBoundary N_s δ i + ∑ j : Fin N_s, hWeight N_s δ i j = 1 := by
  have hN : 0 < N_s := (Nat.zero_le (i : ℕ)).trans_lt i.isLt
  have hi := congrFun ((implicitEuler_up_iff_lambdaUp hN hδ (fun _ ↦ 1) (fun _ ↦ 1) 1).mp
    ⟨rfl, fun l ↦ by rw [mul_one, div_self (hδ l)]⟩) i
  simp only [Pi.add_apply, one_smul, Matrix.mulVec, dotProduct, mul_one, lambdaUp_apply] at hi
  linarith

/-- Every row sum of `lambdaDown N_s δ` is at most `1` when all step sizes are nonnegative. -/
theorem row_sum_lambdaDown_le_one {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 0 ≤ δ l)
    (i : Fin N_s) : ∑ j : Fin N_s, lambdaDown N_s δ i j ≤ 1 := by
  have h1 := fBoundary_add_sum_fWeight (fun l ↦ by linarith [hδ l]) i
  have hpos := (fBoundary_pos hδ i).le; simp only [lambdaDown_apply]; linarith

/-- Every row sum of `lambdaUp N_s δ` is at most `1` when all step sizes are nonnegative. -/
theorem row_sum_lambdaUp_le_one {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} (hδ : ∀ l, 0 ≤ δ l)
    (i : Fin N_s) : ∑ j : Fin N_s, lambdaUp N_s δ i j ≤ 1 := by
  have h1 := hBoundary_add_sum_hWeight (fun l ↦ by linarith [hδ l]) i
  have hpos := (hBoundary_pos hδ i).le; simp only [lambdaUp_apply]; linarith

/-- Implicit Euler per-ray spatial block `Λ_{[k]}`: selects `lambdaDown` for incoming rays
`(k : ℕ) < N_r / 2` and `lambdaUp` for outgoing rays `N_r / 2 ≤ (k : ℕ)`. -/
def lambdaRayBlock (N_s N_r : ℕ) (δ : Fin N_r → Fin (N_s - 1) → ℝ) (k : Fin N_r) :
    Matrix (Fin N_s) (Fin N_s) ℝ :=
  if (k : ℕ) < N_r / 2 then lambdaDown N_s (δ k) else lambdaUp N_s (δ k)
theorem lambdaRayBlock_def (N_s N_r : ℕ) (δ : Fin N_r → Fin (N_s - 1) → ℝ) (k : Fin N_r) :
    lambdaRayBlock N_s N_r δ k =
      if (k : ℕ) < N_r / 2 then lambdaDown N_s (δ k) else lambdaUp N_s (δ k) := rfl
theorem lambdaRayBlock_of_lt {N_s N_r : ℕ} (δ : Fin N_r → Fin (N_s - 1) → ℝ) {k : Fin N_r}
    (hk : (k : ℕ) < N_r / 2) : lambdaRayBlock N_s N_r δ k = lambdaDown N_s (δ k) := by
  simp only [lambdaRayBlock_def, hk, ↓reduceIte]
theorem lambdaRayBlock_of_ge {N_s N_r : ℕ} (δ : Fin N_r → Fin (N_s - 1) → ℝ) {k : Fin N_r}
    (hk : N_r / 2 ≤ (k : ℕ)) : lambdaRayBlock N_s N_r δ k = lambdaUp N_s (δ k) := by
  simp only [lambdaRayBlock_def, not_lt.mpr hk, ↓reduceIte]

/-- Ray-ordered block-diagonal transfer matrix `Λ̃_N : Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ`
assembled from per-ray spatial transfer blocks `block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ`. -/
def lambdaTilde {N_s N_r : ℕ} (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  Matrix.reindex (finProdFinEquiv.trans (spaceToRayEquiv N_s N_r))
    (finProdFinEquiv.trans (spaceToRayEquiv N_s N_r)) (Matrix.blockDiagonal block)
theorem lambdaTilde_def {N_s N_r : ℕ} (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    lambdaTilde block =
      Matrix.reindex (finProdFinEquiv.trans (spaceToRayEquiv N_s N_r))
        (finProdFinEquiv.trans (spaceToRayEquiv N_s N_r)) (Matrix.blockDiagonal block) := rfl

@[simp, grind =]
theorem lambdaTilde_apply_ray {N_s N_r : ℕ} (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ)
    (k k' : Fin N_r) (i j : Fin N_s) :
    lambdaTilde block
        (Fin.cast (Nat.mul_comm N_r N_s) (finProdFinEquiv (k, i)))
        (Fin.cast (Nat.mul_comm N_r N_s) (finProdFinEquiv (k', j))) =
      if k = k' then block k i j else 0 := by
  have h1 := (finProdFinEquiv.trans (spaceToRayEquiv N_s N_r)).symm_apply_eq.mpr
    ((spaceToRayEquiv_finProdFinEquiv i k).trans (finCongr_apply _ _)).symm
  have h2 := (finProdFinEquiv.trans (spaceToRayEquiv N_s N_r)).symm_apply_eq.mpr
    ((spaceToRayEquiv_finProdFinEquiv j k').trans (finCongr_apply _ _)).symm
  simp only [lambdaTilde_def, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
  by_cases hkk : k = k'
  · subst hkk; simp [Matrix.blockDiagonal_apply_eq]
  · simp [Matrix.blockDiagonal_apply_ne _ _ _ hkk, hkk]

/-- Space-ordered transfer matrix `Λ_N = Pᵀ * Λ̃_N * P` obtained by conjugating `lambdaTilde block`
with `rayPermMatrix N_s N_r`. -/
def lambdaTransfer {N_s N_r : ℕ} (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    Matrix (Fin (N_s * N_r)) (Fin (N_s * N_r)) ℝ :=
  (rayPermMatrix N_s N_r)ᵀ * lambdaTilde block * rayPermMatrix N_s N_r
theorem lambdaTransfer_def {N_s N_r : ℕ} (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    lambdaTransfer block =
      (rayPermMatrix N_s N_r)ᵀ * lambdaTilde block * rayPermMatrix N_s N_r := rfl

/-- `lambdaTransfer block` equals `Matrix.blockDiagonal block` reindexed along `finProdFinEquiv`. -/
theorem lambdaTransfer_eq_reindex_blockDiagonal {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    lambdaTransfer block =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal block) := by
  ext p q; rw [lambdaTransfer_def, rayPermMatrix_transpose_mul_mul_self]; simp [lambdaTilde_def]

/-- Explicit entry formula for `lambdaTransfer` in space-major coordinates: rays are decoupled
(`k = k'`) and spatial indices `(i, j)` act via `block k i j`. -/
@[simp, grind =]
theorem lambdaTransfer_finProdFinEquiv {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) (i j : Fin N_s) (k k' : Fin N_r) :
    lambdaTransfer block (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      if k = k' then block k i j else 0 := by
  rw [lambdaTransfer_eq_reindex_blockDiagonal]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  by_cases hkk : k = k'
  · subst hkk; simp [Matrix.blockDiagonal_apply_eq]
  · simp [Matrix.blockDiagonal_apply_ne _ _ _ hkk, hkk]

/-- Inverse permutation relation `P * lambdaTransfer block * Pᵀ = lambdaTilde block`. -/
theorem rayPermMatrix_conj_lambdaTransfer {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    rayPermMatrix N_s N_r * lambdaTransfer block * (rayPermMatrix N_s N_r)ᵀ =
      lambdaTilde block := by
  rw [lambdaTransfer_def]
  calc rayPermMatrix N_s N_r * ((rayPermMatrix N_s N_r)ᵀ * lambdaTilde block *
        rayPermMatrix N_s N_r) * (rayPermMatrix N_s N_r)ᵀ
      = (rayPermMatrix N_s N_r * (rayPermMatrix N_s N_r)ᵀ) * lambdaTilde block *
          (rayPermMatrix N_s N_r * (rayPermMatrix N_s N_r)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = lambdaTilde block := by simp

/-- Equivalence between the space-ordered transfer relation `I = Λ_N S + I_in` and its ray-permuted
form `P I = Λ̃_N (P S) + P I_in`. -/
theorem space_transfer_eq_iff_ray_transfer_eq {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) (I S I_in : Fin (N_s * N_r) → ℝ) :
    I = lambdaTransfer block *ᵥ S + I_in ↔
      rayPermMatrix N_s N_r *ᵥ I =
        lambdaTilde block *ᵥ (rayPermMatrix N_s N_r *ᵥ S) + rayPermMatrix N_s N_r *ᵥ I_in := by
  let P := rayPermMatrix N_s N_r; constructor
  · rintro rfl; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, lambdaTransfer_def]; congr 1
    calc (P * (Pᵀ * lambdaTilde block * P)) *ᵥ S
        = ((P * Pᵀ) * lambdaTilde block * P) *ᵥ S := by simp only [Matrix.mul_assoc]
      _ = (lambdaTilde block * P) *ᵥ S := by simp [P]
      _ = lambdaTilde block *ᵥ (P *ᵥ S) := (Matrix.mulVec_mulVec _ _ _).symm
  · intro h; have hPT := congrArg (Pᵀ *ᵥ ·) h
    have hI : Pᵀ *ᵥ (P *ᵥ I) = I := by
      rw [Matrix.mulVec_mulVec, rayPermMatrix_transpose_mul_self, Matrix.one_mulVec]
    have hIin : Pᵀ *ᵥ (P *ᵥ I_in) = I_in := by
      rw [Matrix.mulVec_mulVec, rayPermMatrix_transpose_mul_self, Matrix.one_mulVec]
    rw [hI, Matrix.mulVec_add, hIin, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hPT
    simpa [lambdaTransfer_def, P, Matrix.mul_assoc] using hPT

/-! ### 4. Exact Eigenvalue Multisets, Telescoping Schatten Bounds, and `ℓ²` Operator Norms -/

/-- Complex eigenvalue multiset of `lambdaDown N_s δ`: the diagonal entries `0` (at `i = 0`) and
`δ_{i-1} / (1 + δ_{i-1})` (for `1 ≤ i < N_s`). -/
theorem eigenvalueMultiset_lambdaDown (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    Matrix.eigenvalueMultiset (lambdaDown N_s δ) =
      Finset.univ.val.map fun i : Fin N_s ↦
        if hi : 0 < (i : ℕ) then
          (((δ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ /
            (1 + δ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩)) : ℝ) : ℂ)
        else 0 := by
  rw [Matrix.eigenvalueMultiset_isLowerTriangular (isLowerTriangular_lambdaDown N_s δ)]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  rw [lambdaDown_apply]; split_ifs with hi
  · rw [fWeight_diag_of_pos δ hi]; rfl
  · rw [fWeight_eq_zero_of_zero δ i (by omega), map_zero]

/-- Complex eigenvalue multiset of `lambdaUp N_s δ`: the diagonal entries `δ_i / (1 + δ_i)` for
`i < N_s - 1` and `0` at `i = N_s - 1`. -/
theorem eigenvalueMultiset_lambdaUp (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    Matrix.eigenvalueMultiset (lambdaUp N_s δ) =
      Finset.univ.val.map fun i : Fin N_s ↦
        if hi : (i : ℕ) < N_s - 1 then
          (((δ ⟨(i : ℕ), hi⟩ / (1 + δ ⟨(i : ℕ), hi⟩)) : ℝ) : ℂ)
        else 0 := by
  rw [Matrix.eigenvalueMultiset_isUpperTriangular (isUpperTriangular_lambdaUp N_s δ)]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  rw [lambdaUp_apply]; split_ifs with hi
  · rw [hWeight_of_le_of_lt δ le_rfl hi]
    let idx : Fin (N_s - 1) := ⟨(i : ℕ), hi⟩
    have hfilt : Finset.univ.filter
        (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (i : ℕ)) = {idx} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, idx]; omega
    rw [hfilt, Finset.prod_singleton]; rfl
  · rw [hWeight_eq_zero_of_last δ i (not_lt.mp hi), map_zero]

/-- `lambdaUp N_s δ` and `lambdaDown N_s δ` have the exact same complex eigenvalue multiset. -/
theorem eigenvalueMultiset_lambdaUp_eq_lambdaDown (N_s : ℕ) (δ : Fin (N_s - 1) → ℝ) :
    Matrix.eigenvalueMultiset (lambdaUp N_s δ) =
      Matrix.eigenvalueMultiset (lambdaDown N_s δ) := by
  rcases Nat.eq_zero_or_pos N_s with rfl | hN
  · simp [eigenvalueMultiset_lambdaUp, eigenvalueMultiset_lambdaDown]
  · obtain ⟨m, rfl⟩ : ∃ m, N_s = m + 1 := ⟨N_s - 1, by omega⟩
    rw [eigenvalueMultiset_lambdaUp, eigenvalueMultiset_lambdaDown]
    have hbij : (Finset.univ : Finset (Fin (m + 1))).val.map (finRotate (m + 1)) =
        Finset.univ.val := congrArg Finset.val (Finset.map_univ_equiv (finRotate (m + 1)))
    conv_rhs => rw [← hbij, Multiset.map_map]
    refine Multiset.map_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    by_cases hkm : k < m
    · rw [Function.comp_apply, finRotate_of_lt hkm]
      simp [hkm]
    · have hlast : (⟨k, hk⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
      rw [Function.comp_apply, hlast, finRotate_last]
      simp [Fin.last]

/-- Eigenvalue multiset of `lambdaTilde block` equals the sum of block eigenvalue multisets. -/
theorem eigenvalueMultiset_lambdaTilde {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    Matrix.eigenvalueMultiset (lambdaTilde block) =
      ∑ k : Fin N_r, Matrix.eigenvalueMultiset (block k) := by
  rw [lambdaTilde_def, Matrix.eigenvalueMultiset_reindex, Matrix.eigenvalueMultiset_blockDiagonal]

/-- Eigenvalue multiset of `lambdaTransfer block` equals the sum of block eigenvalue multisets. -/
theorem eigenvalueMultiset_lambdaTransfer {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    Matrix.eigenvalueMultiset (lambdaTransfer block) =
      ∑ k : Fin N_r, Matrix.eigenvalueMultiset (block k) := by
  rw [lambdaTransfer_def, eigenvalueMultiset_rayPerm_conj, eigenvalueMultiset_lambdaTilde]

/-- Every eigenvalue of `lambdaTransfer (lambdaRayBlock N_s N_r δ)` lies strictly inside `B(0, ε)`
whenever `δ_max < ε` and `∀ k l, 0 ≤ δ k l ≤ δ_max`. -/
theorem eigenvalueCountOut_zero_lambdaTransfer_eq_zero {N_s N_r : ℕ}
    {δ : Fin N_r → Fin (N_s - 1) → ℝ} {δ_max ε : ℝ} (hδ_max : 0 ≤ δ_max)
    (hδ : ∀ k l, 0 ≤ δ k l ∧ δ k l ≤ δ_max) (hε : δ_max < ε) :
    Matrix.eigenvalueCountOut 0 ε (lambdaTransfer (lambdaRayBlock N_s N_r δ)) = 0 := by
  rw [Matrix.eigenvalueCountOut_def, eigenvalueMultiset_lambdaTransfer, Multiset.countP_eq_zero]
  intro z hz; rw [not_not, dist_zero_right]
  have hmem : ∃ k : Fin N_r, z ∈ Matrix.eigenvalueMultiset (lambdaRayBlock N_s N_r δ k) := by
    by_contra! hnone
    have hzero : ((Finset.univ : Finset (Fin N_r)).sum
        fun k ↦ Matrix.eigenvalueMultiset (lambdaRayBlock N_s N_r δ k)).count z = 0 := by
      rw [Multiset.count_sum']
      exact Finset.sum_eq_zero fun k _ ↦ Multiset.count_eq_zero.mpr (hnone k)
    exact Multiset.count_eq_zero.mp hzero hz
  obtain ⟨k, hk⟩ := hmem
  have hk' : z ∈ Matrix.eigenvalueMultiset (lambdaDown N_s (δ k)) := by
    rw [lambdaRayBlock_def] at hk; split_ifs at hk
    · exact hk
    · rwa [eigenvalueMultiset_lambdaUp_eq_lambdaDown] at hk
  rw [eigenvalueMultiset_lambdaDown, Multiset.mem_map] at hk'
  obtain ⟨i, -, rfl⟩ := hk'
  split_ifs with hi
  · let l : Fin (N_s - 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    obtain ⟨hl0, hlm⟩ := hδ k l
    have hdiv_nonneg : 0 ≤ δ k l / (1 + δ k l) := div_nonneg hl0 (by linarith)
    have hdiv_le : δ k l / (1 + δ k l) ≤ δ_max := (div_le_self hl0 (by linarith)).trans hlm
    rw [Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg]; exact hdiv_le.trans_lt hε
  · simpa using hδ_max.trans_lt hε

private lemma sq_div_one_add_le_mul_one_sub {a δ_max : ℝ} (ha0 : 0 ≤ a) (ham : a ≤ δ_max) :
    (a / (1 + a)) ^ 2 ≤ δ_max * (1 - 1 / (1 + a) ^ 2) := by
  have hpos : 0 < (1 + a) ^ 2 := by positivity
  rw [div_pow, one_sub_div hpos.ne', mul_div_assoc', div_le_div_iff_of_pos_right hpos]; nlinarith

/-- Telescoping squared-entry bound on each row of `lambdaDown N_s δ`: if `0 ≤ δ_max` and
`∀ l, 0 ≤ δ l ∧ δ l ≤ δ_max`, then `∑ j, (lambdaDown N_s δ i j)^2 ≤ δ_max`. -/
theorem sum_sq_lambdaDown_row_le {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} {δ_max : ℝ}
    (hδ_max : 0 ≤ δ_max) (hδ : ∀ l, 0 ≤ δ l ∧ δ l ≤ δ_max) (i : Fin N_s) :
    ∑ j : Fin N_s, (lambdaDown N_s δ i j) ^ 2 ≤ δ_max := by
  have hi_lt := i.isLt
  let P : ℕ → ℝ := fun m ↦
    1 / ∏ l ∈ Finset.univ.filter (fun l : Fin (N_s - 1) ↦ m ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)),
      (1 + δ l) ^ 2
  have hP_nonneg (m : ℕ) : 0 ≤ P m :=
    div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hP_top : P (i : ℕ) = 1 := by
    simp only [P]
    have hemp : Finset.univ.filter
        (fun l : Fin (N_s - 1) ↦ (i : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.prod_empty, div_one]
  have hP_step {m : ℕ} (hm : m < (i : ℕ)) : P m = P (m + 1) / (1 + δ ⟨m, by omega⟩) ^ 2 := by
    simp only [P]; let lm : Fin (N_s - 1) := ⟨m, by omega⟩
    have hfilt : Finset.univ.filter (fun l : Fin (N_s - 1) ↦ m ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)) =
        insert lm (Finset.univ.filter
          (fun l : Fin (N_s - 1) ↦ m + 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ))) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, lm]
      omega
    rw [hfilt, Finset.prod_insert (by simp [lm]), mul_comm ((1 + δ lm) ^ 2), div_mul_eq_div_div]
  let S_act := Finset.univ.filter (fun j : Fin N_s ↦ 0 < (j : ℕ) ∧ j ≤ i)
  have hsub : ∑ j : Fin N_s, (lambdaDown N_s δ i j) ^ 2 =
      ∑ j ∈ S_act, (lambdaDown N_s δ i j) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ S_act) fun j _ hj ↦ ?_).symm
    have hj' : ¬(0 < (j : ℕ) ∧ j ≤ i) := by simpa [S_act] using hj
    simp only [lambdaDown_apply, fWeight_def, hj', ↓reduceDIte, sq, mul_zero]
  have hbij : ∑ j ∈ S_act, (lambdaDown N_s δ i j) ^ 2 =
      ∑ m ∈ Finset.range (i : ℕ),
        (if hm : m < (i : ℕ) then (lambdaDown N_s δ i ⟨m + 1, by omega⟩) ^ 2 else 0) := by
    symm
    refine Finset.sum_bij
      (fun m hm ↦ (⟨m + 1, by have := Finset.mem_range.mp hm; omega⟩ : Fin N_s))
      ?_ (fun a _ b _ hab ↦ Nat.succ.inj (Fin.mk.inj hab)) ?_ ?_
    · intro m hm; have := Finset.mem_range.mp hm
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
    · intro j hj
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
      exact ⟨(j : ℕ) - 1, Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
    · intro m hm; simp only [Finset.mem_range.mp hm, ↓reduceDIte]
  rw [hsub, hbij]
  calc ∑ m ∈ Finset.range (i : ℕ),
        (if hm : m < (i : ℕ) then (lambdaDown N_s δ i ⟨m + 1, by omega⟩) ^ 2 else 0)
      ≤ ∑ m ∈ Finset.range (i : ℕ), δ_max * (P (m + 1) - P m) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmi : m < (i : ℕ) := Finset.mem_range.mp hm
        simp only [hmi, ↓reduceDIte]
        let j : Fin N_s := ⟨m + 1, by omega⟩; let lm : Fin (N_s - 1) := ⟨m, by omega⟩
        have hj_le : j ≤ i := Fin.le_iff_val_le_val.mpr hmi
        rw [lambdaDown_apply, fWeight_of_pos_of_le δ (Nat.succ_pos m) hj_le]
        have hfilt : Finset.univ.filter
            (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)) =
            insert lm (Finset.univ.filter
              (fun l : Fin (N_s - 1) ↦ m + 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ))) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j, lm]; omega
        have hnum_eq :
            (⟨(j : ℕ) - 1, by have : (j : ℕ) ≤ (i : ℕ) := hj_le; omega⟩ : Fin (N_s - 1)) = lm := by
          ext; simp [j, lm]
        rw [hnum_eq, hfilt, Finset.prod_insert (by simp [lm]), div_pow, mul_pow, ← Finset.prod_pow]
        have hprod_eq : (δ lm) ^ 2 /
            ((1 + δ lm) ^ 2 *
              ∏ x ∈ Finset.univ.filter
                (fun l : Fin (N_s - 1) ↦ m + 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ)), (1 + δ x) ^ 2) =
            (δ lm / (1 + δ lm)) ^ 2 * P (m + 1) := by
          rw [div_mul_eq_div_div, div_eq_mul_one_div, ← div_pow]
        rw [hprod_eq]
        obtain ⟨hl0, hlm⟩ := hδ lm
        calc (δ lm / (1 + δ lm)) ^ 2 * P (m + 1)
            ≤ (δ_max * (1 - 1 / (1 + δ lm) ^ 2)) * P (m + 1) :=
              mul_le_mul_of_nonneg_right (sq_div_one_add_le_mul_one_sub hl0 hlm) (hP_nonneg _)
          _ = δ_max * (P (m + 1) - P (m + 1) / (1 + δ lm) ^ 2) := by ring
          _ = δ_max * (P (m + 1) - P m) := by rw [← hP_step hmi]
    _ = δ_max * ∑ m ∈ Finset.range (i : ℕ), (P (m + 1) - P m) := (Finset.mul_sum _ _ _).symm
    _ = δ_max * (P (i : ℕ) - P 0) := by rw [Finset.sum_range_sub]
    _ = δ_max * (1 - P 0) := by rw [hP_top]
    _ ≤ δ_max * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 (hP_nonneg 0)) hδ_max
    _ = δ_max := mul_one δ_max

private lemma schattenNorm_two_sq_real_eq_sum_sq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Matrix.schattenNorm 2 M ^ 2 = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Hilbert–Schmidt (`schattenNorm 2`) bound for `lambdaDown N_s δ`: whenever `0 ≤ δ_max` and
`∀ l, 0 ≤ δ l ∧ δ l ≤ δ_max`, `schattenNorm 2 (lambdaDown N_s δ) ^ 2 ≤ N_s * δ_max`. -/
theorem schattenNorm_two_sq_lambdaDown_le {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} {δ_max : ℝ}
    (hδ_max : 0 ≤ δ_max) (hδ : ∀ l, 0 ≤ δ l ∧ δ l ≤ δ_max) :
    Matrix.schattenNorm 2 (lambdaDown N_s δ) ^ 2 ≤ (N_s : ℝ) * δ_max := by
  rw [schattenNorm_two_sq_real_eq_sum_sq]
  calc ∑ i : Fin N_s, ∑ j : Fin N_s, (lambdaDown N_s δ i j) ^ 2
      ≤ ∑ _i : Fin N_s, δ_max := Finset.sum_le_sum fun i _ ↦ sum_sq_lambdaDown_row_le hδ_max hδ i
    _ = (N_s : ℝ) * δ_max := by simp

/-- Hilbert–Schmidt (`schattenNorm 2`) bound for `lambdaUp N_s δ`: whenever `0 ≤ δ_max` and
`∀ l, 0 ≤ δ l ∧ δ l ≤ δ_max`, `schattenNorm 2 (lambdaUp N_s δ) ^ 2 ≤ N_s * δ_max`. -/
theorem schattenNorm_two_sq_lambdaUp_le {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} {δ_max : ℝ}
    (hδ_max : 0 ≤ δ_max) (hδ : ∀ l, 0 ≤ δ l ∧ δ l ≤ δ_max) :
    Matrix.schattenNorm 2 (lambdaUp N_s δ) ^ 2 ≤ (N_s : ℝ) * δ_max := by
  rw [lambdaUp_eq_reindex_rev, Matrix.schattenNorm_reindex]
  exact schattenNorm_two_sq_lambdaDown_le hδ_max (fun l ↦ hδ l.rev)

/-- Squared Schatten `2`-norm of `lambdaTilde block` equals the sum of block squared Schatten
`2`-norms. -/
theorem schattenNorm_two_sq_lambdaTilde {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    Matrix.schattenNorm 2 (lambdaTilde block) ^ 2 =
      ∑ k : Fin N_r, Matrix.schattenNorm 2 (block k) ^ 2 := by
  rw [lambdaTilde_def, Matrix.schattenNorm_reindex, Matrix.schattenNorm_two_sq_blockDiagonal]

/-- Squared Schatten `2`-norm of `lambdaTransfer block` equals the sum of block squared Schatten
`2`-norms. -/
theorem schattenNorm_two_sq_lambdaTransfer {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) :
    Matrix.schattenNorm 2 (lambdaTransfer block) ^ 2 =
      ∑ k : Fin N_r, Matrix.schattenNorm 2 (block k) ^ 2 := by
  rw [lambdaTransfer_def, schattenNorm_rayPerm_conj, schattenNorm_two_sq_lambdaTilde]

/-- Global Hilbert–Schmidt bound for the implicit Euler transfer operator: if `0 ≤ δ_max` and
`∀ k l, 0 ≤ δ k l ∧ δ k l ≤ δ_max`, then
`schattenNorm 2 (lambdaTransfer (lambdaRayBlock N_s N_r δ)) ^ 2 ≤ (N_s * N_r) * δ_max`. -/
theorem schattenNorm_two_sq_lambdaTransfer_lambdaRayBlock_le {N_s N_r : ℕ}
    {δ : Fin N_r → Fin (N_s - 1) → ℝ} {δ_max : ℝ} (hδ_max : 0 ≤ δ_max)
    (hδ : ∀ k l, 0 ≤ δ k l ∧ δ k l ≤ δ_max) :
    Matrix.schattenNorm 2 (lambdaTransfer (lambdaRayBlock N_s N_r δ)) ^ 2 ≤
      ((N_s * N_r : ℕ) : ℝ) * δ_max := by
  rw [schattenNorm_two_sq_lambdaTransfer]
  calc ∑ k : Fin N_r, Matrix.schattenNorm 2 (lambdaRayBlock N_s N_r δ k) ^ 2
      ≤ ∑ _k : Fin N_r, (N_s : ℝ) * δ_max := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [lambdaRayBlock_def]; split_ifs
        · exact schattenNorm_two_sq_lambdaDown_le hδ_max (hδ k)
        · exact schattenNorm_two_sq_lambdaUp_le hδ_max (hδ k)
    _ = ((N_s * N_r : ℕ) : ℝ) * δ_max := by simp [Nat.cast_mul]; ring

private lemma l2_opNorm_le_sqrt_of_row_col_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j : n, A i j ≤ R) (hcol : ∀ j, ∑ i : n, A i j ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hC), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have hrow_cs (i : n) :
      ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x).ofLp i‖ ^ 2 ≤
        R * ∑ j : n, A i j * ‖x.ofLp j‖ ^ 2 := by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [show ∑ j : n, A i j * x.ofLp j =
        ∑ j : n, Real.sqrt (A i j) * (Real.sqrt (A i j) * x.ofLp j) from
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hA i j)]]
    calc (∑ j : n, Real.sqrt (A i j) * (Real.sqrt (A i j) * x.ofLp j)) ^ 2
        ≤ (∑ j : n, Real.sqrt (A i j) ^ 2) * (∑ j : n, (Real.sqrt (A i j) * x.ofLp j) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ j : n, A i j) * (∑ j : n, A i j * x.ofLp j ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hA i j)
          · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hA i j)]
      _ ≤ R * ∑ j : n, A i j * x.ofLp j ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (sq_nonneg _))
  calc ∑ i : n, ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A) x).ofLp i‖ ^ 2
      ≤ ∑ i : n, R * ∑ j : n, A i j * ‖x.ofLp j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_cs i
    _ = R * ∑ j : n, (∑ i : n, A i j) * ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ R * ∑ j : n, C * ‖x.ofLp j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = R * C * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

private lemma l2_opNorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]; simp only [LinearEquiv.trans_apply]
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    Matrix.singularValues_toEuclideanLin_reindex]

/-- Column sum bound for `lambdaDown` with constant optical-depth step `Δτ ≥ 0`: every column sum
is at most `1` via geometric-series telescoping. -/
theorem col_sum_lambdaDown_const_le_one (N_s : ℕ) {Δτ : ℝ} (hΔ : 0 ≤ Δτ) (j : Fin N_s) :
    ∑ i : Fin N_s, lambdaDown N_s (fun _ ↦ Δτ) i j ≤ 1 := by
  have hj_lt := j.isLt
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
      show lambdaDown N_s (fun _ ↦ Δτ) i j = 0 by
        rw [lambdaDown_apply, fWeight_eq_zero_of_zero _ i hj0]]
  · let S_col := Finset.univ.filter (fun i : Fin N_s ↦ j ≤ i)
    have hsub : ∑ i : Fin N_s, lambdaDown N_s (fun _ ↦ Δτ) i j =
        ∑ i ∈ S_col, lambdaDown N_s (fun _ ↦ Δτ) i j :=
      (Finset.sum_subset (Finset.subset_univ S_col) fun i _ hi ↦ by
        rw [lambdaDown_apply, fWeight_eq_zero_of_lt _ (not_le.mp (by simpa [S_col] using hi))]).symm
    have hbij : ∑ i ∈ S_col, lambdaDown N_s (fun _ ↦ Δτ) i j =
        ∑ m ∈ Finset.range (N_s - (j : ℕ)), Δτ / (1 + Δτ) ^ (m + 1) := by
      symm
      refine Finset.sum_bij
        (fun m hm ↦ (⟨(j : ℕ) + m, by have := Finset.mem_range.mp hm; omega⟩ : Fin N_s))
        (fun m _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)⟩)
        (fun _ _ _ _ hab ↦ Nat.add_left_cancel (Fin.mk.inj hab)) ?_ ?_
      · intro i hi
        have hji : (j : ℕ) ≤ (i : ℕ) := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hi).2
        exact ⟨(i : ℕ) - (j : ℕ), Finset.mem_range.mpr (by have := i.isLt; omega),
          Fin.ext (by simp; omega)⟩
      · intro m hm; have hm_lt := Finset.mem_range.mp hm
        let im : Fin N_s := ⟨(j : ℕ) + m, by omega⟩
        rw [lambdaDown_apply, fWeight_of_pos_of_le _ hjpos
          (Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _))]
        have hcard : #(Finset.univ.filter
            (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (im : ℕ))) = m + 1 := by
          rw [← Finset.card_range (m + 1)]
          refine Finset.card_bij (fun l _ ↦ (l : ℕ) - ((j : ℕ) - 1)) ?_ ?_ ?_
          · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and, im] at hl
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
          · intro k hk; have hk_lt := Finset.mem_range.mp hk
            refine ⟨⟨(j : ℕ) - 1 + k, by omega⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, im]; omega
        rw [Finset.prod_const, hcard]
    rw [hsub, hbij]
    have hpos1 : 0 < 1 + Δτ := by linarith
    have htel (m : ℕ) :
        Δτ / (1 + Δτ) ^ (m + 1) = 1 / (1 + Δτ) ^ m - 1 / (1 + Δτ) ^ (m + 1) := by
      have hp0 : (1 + Δτ) ^ m ≠ 0 := pow_ne_zero m hpos1.ne'
      rw [div_sub_div _ _ hp0 (pow_ne_zero (m + 1) hpos1.ne'), pow_succ]; field_simp [hp0]; ring
    simp_rw [htel]
    rw [show ∑ m ∈ Finset.range (N_s - (j : ℕ)), (1 / (1 + Δτ) ^ m - 1 / (1 + Δτ) ^ (m + 1)) =
        1 - 1 / (1 + Δτ) ^ (N_s - (j : ℕ)) by
      simpa [pow_zero] using Finset.sum_range_sub' (fun m ↦ 1 / (1 + Δτ) ^ m) (N_s - (j : ℕ))]
    exact sub_le_self 1 (by positivity)

/-- Contraction bound `‖lambdaDown N_s (fun _ ↦ Δτ)‖ ≤ 1` for any uniform step `Δτ ≥ 0`. -/
theorem l2_opNorm_lambdaDown_const_le_one (N_s : ℕ) {Δτ : ℝ} (hΔ : 0 ≤ Δτ) :
    ‖lambdaDown N_s (fun _ ↦ Δτ)‖ ≤ 1 := by
  have h := l2_opNorm_le_sqrt_of_row_col_sum zero_le_one zero_le_one
    (fun i j ↦ fWeight_nonneg (fun _ ↦ hΔ) i j)
    (row_sum_lambdaDown_le_one (fun _ ↦ hΔ)) (col_sum_lambdaDown_const_le_one N_s hΔ)
  rwa [one_mul, Real.sqrt_one] at h

/-- Contraction bound `‖lambdaUp N_s (fun _ ↦ Δτ)‖ ≤ 1` for any uniform step `Δτ ≥ 0`. -/
theorem l2_opNorm_lambdaUp_const_le_one (N_s : ℕ) {Δτ : ℝ} (hΔ : 0 ≤ Δτ) :
    ‖lambdaUp N_s (fun _ ↦ Δτ)‖ ≤ 1 := by
  rw [lambdaUp_eq_reindex_rev, l2_opNorm_reindex]
  exact l2_opNorm_lambdaDown_const_le_one N_s hΔ

/-- Quasi-uniform mesh `ℓ²` operator-norm bound for `lambdaDown`: if `0 < δ_min` and
`∀ l, δ_min ≤ δ l ∧ δ l ≤ δ_max`, then `‖lambdaDown N_s δ‖ ≤ √(δ_max / δ_min)`. -/
theorem l2_opNorm_lambdaDown_le_sqrt_div {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} {δ_min δ_max : ℝ}
    (hmin : 0 < δ_min) (hδ : ∀ l, δ_min ≤ δ l ∧ δ l ≤ δ_max) :
    ‖lambdaDown N_s δ‖ ≤ Real.sqrt (δ_max / δ_min) := by
  by_cases hN2 : 2 ≤ N_s
  · have hδ_max : 0 ≤ δ_max :=
      hmin.le.trans ((hδ ⟨0, by omega⟩).1.trans (hδ ⟨0, by omega⟩).2)
    have hnonneg : ∀ l, 0 ≤ δ l := fun l ↦ hmin.le.trans (hδ l).1
    have hcol (j : Fin N_s) : ∑ i : Fin N_s, lambdaDown N_s δ i j ≤ δ_max / δ_min := by
      calc ∑ i : Fin N_s, lambdaDown N_s δ i j
          ≤ ∑ i : Fin N_s, (δ_max / δ_min) * lambdaDown N_s (fun _ ↦ δ_min) i j := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hj : 0 < (j : ℕ) ∧ j ≤ i
            · rw [lambdaDown_apply, lambdaDown_apply, fWeight_of_pos_of_le δ hj.1 hj.2,
                fWeight_of_pos_of_le _ hj.1 hj.2]
              let lj : Fin (N_s - 1) :=
                ⟨(j : ℕ) - 1, by have := i.isLt; have : (j : ℕ) ≤ (i : ℕ) := hj.2; omega⟩
              let S_f := Finset.univ.filter
                (fun l : Fin (N_s - 1) ↦ (j : ℕ) - 1 ≤ (l : ℕ) ∧ (l : ℕ) < (i : ℕ))
              have hprod_le : ∏ _l ∈ S_f, (1 + δ_min) ≤ ∏ l ∈ S_f, (1 + δ l) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun l _ ↦ by linarith [(hδ l).1]
              calc δ lj / ∏ l ∈ S_f, (1 + δ l)
                  ≤ δ_max / ∏ l ∈ S_f, (1 + δ l) := div_le_div_of_nonneg_right (hδ lj).2
                    (Finset.prod_nonneg fun l _ ↦ by linarith [(hδ l).1])
                _ ≤ δ_max / ∏ _l ∈ S_f, (1 + δ_min) := div_le_div_of_nonneg_left hδ_max
                    (Finset.prod_pos fun _ _ ↦ by linarith) hprod_le
                _ = (δ_max / δ_min) * (δ_min / ∏ _l ∈ S_f, (1 + δ_min)) := by field_simp [hmin.ne']
            · simp [lambdaDown_apply, fWeight_def, hj]
        _ = (δ_max / δ_min) * ∑ i : Fin N_s, lambdaDown N_s (fun _ ↦ δ_min) i j :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (δ_max / δ_min) * 1 := mul_le_mul_of_nonneg_left
            (col_sum_lambdaDown_const_le_one N_s hmin.le j) (div_nonneg hδ_max hmin.le)
        _ = δ_max / δ_min := mul_one _
    have h := l2_opNorm_le_sqrt_of_row_col_sum zero_le_one (div_nonneg hδ_max hmin.le)
      (fun i j ↦ fWeight_nonneg hnonneg i j) (row_sum_lambdaDown_le_one hnonneg) hcol
    rwa [one_mul] at h
  · have hzero : lambdaDown N_s δ = 0 := by
      ext i j; rw [lambdaDown_apply, Matrix.zero_apply]
      exact fWeight_eq_zero_of_zero δ i (by have := j.isLt; omega)
    rw [hzero, norm_zero]; exact Real.sqrt_nonneg _

/-- Quasi-uniform mesh `ℓ²` operator-norm bound for `lambdaUp`. -/
theorem l2_opNorm_lambdaUp_le_sqrt_div {N_s : ℕ} {δ : Fin (N_s - 1) → ℝ} {δ_min δ_max : ℝ}
    (hmin : 0 < δ_min) (hδ : ∀ l, δ_min ≤ δ l ∧ δ l ≤ δ_max) :
    ‖lambdaUp N_s δ‖ ≤ Real.sqrt (δ_max / δ_min) := by
  rw [lambdaUp_eq_reindex_rev, l2_opNorm_reindex]
  exact l2_opNorm_lambdaDown_le_sqrt_div hmin (fun l ↦ hδ l.rev)

/-- Uniform block operator-norm bound for `lambdaTilde block`. -/
theorem l2_opNorm_lambdaTilde_le {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ k, ‖block k‖ ≤ C) : ‖lambdaTilde block‖ ≤ C := by
  rw [lambdaTilde_def, l2_opNorm_reindex]; exact Matrix.l2_opNorm_blockDiagonal_le block hC hblock

/-- Uniform block operator-norm bound for `lambdaTransfer block`. -/
theorem l2_opNorm_lambdaTransfer_le {N_s N_r : ℕ}
    (block : Fin N_r → Matrix (Fin N_s) (Fin N_s) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ k, ‖block k‖ ≤ C) : ‖lambdaTransfer block‖ ≤ C := by
  rw [lambdaTransfer_def, l2_opNorm_rayPerm_conj]; exact l2_opNorm_lambdaTilde_le block hC hblock

/-- For any per-ray spatially uniform step family `Δτ : Fin N_r → ℝ` with `∀ k, 0 ≤ Δτ k`, the
space-ordered implicit Euler transfer operator `lambdaTransfer` satisfies `‖Λ_N‖ ≤ 1`
independently of `N_s`, `N_r`, and the magnitude of `Δτ k`. -/
theorem l2_opNorm_lambdaTransfer_const_step_le_one {N_s N_r : ℕ} {Δτ : Fin N_r → ℝ}
    (hΔ : ∀ k, 0 ≤ Δτ k) :
    ‖lambdaTransfer (lambdaRayBlock N_s N_r (fun k _ ↦ Δτ k))‖ ≤ 1 := by
  refine l2_opNorm_lambdaTransfer_le _ zero_le_one fun k ↦ ?_
  rw [lambdaRayBlock_def]; split_ifs
  · exact l2_opNorm_lambdaDown_const_le_one N_s (hΔ k)
  · exact l2_opNorm_lambdaUp_const_le_one N_s (hΔ k)

end ImplicitEulerTransfer

end Papers.arxiv_2602_21958
