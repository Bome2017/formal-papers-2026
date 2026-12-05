module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.FullSpaceBandEstimates
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.FullSpaceSetup
public import Papers.arxiv_2609_37584.HalfSpaceKernel

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half-Space Erratum 2 Disproofs, Stress Operator, Energy Change, and Cascades

This module formalizes the Erratum 2 disproofs of the preprint's unreflected half-space
displacement candidate, the half-space stress operator and reflection unfolding (`\eqref{eq:7}`),
the repaired energy-change functional `\Fcal_p` and minimizer characterizations
(`\eqref{eq:fprplus}`, `\eqref{eq:mincharplus}`), and the cascade sets `\Bcal_k(p)` and
`\Acal_k(p)` for Section 5 (`\label{sec:half-space}`) of Olbermann and Schönberger, *Formation of
shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.HalfSpace.halfSpaceDispTeX`, `ShearBand.HalfSpace.halfSpaceGradTeX`,
  `ShearBand.HalfSpace.not_weakNeumann_halfSpaceDispTeX`,
  `ShearBand.HalfSpace.halfSpaceJ0_lt_texFormula`: Erratum 2 counterexamples showing that omitting
  the reflected shear direction `R ν` violates the homogeneous Neumann BC at `ν = e₁` and yields
  the wrong boundary energy.
- `ShearBand.HalfSpace.halfSpaceStress`, `ShearBand.HalfSpace.halfSpaceStress_sum`,
  `ShearBand.HalfSpace.halfSpaceBandPlasticity`, `ShearBand.HalfSpace.halfSpaceStress_band_eq`,
  `ShearBand.HalfSpace.halfSpaceStress_band_one_eq_fullSpaceStress`: half-space stress operator,
  reflection unfolding (`\eqref{eq:7}`), and reduction to a `2k`-zone full-space square band.
- `ShearBand.HalfSpace.halfSpaceEnergyChange`,
  `ShearBand.HalfSpace.halfSpaceEnergyChange_ballIncHalfSpace`,
  `ShearBand.HalfSpace.halfSpaceArgmin`,
  `ShearBand.HalfSpace.zero_mem_argmin_halfSpaceEnergyChange_iff`,
  `ShearBand.HalfSpace.mem_argmin_halfSpaceEnergyChange_iff`, `ShearBand.HalfSpace.halfSpaceBcal`,
  `ShearBand.HalfSpace.halfSpaceAcal`: repaired energy change, minimizer characterization, and
  permissible cascade sets.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:half-space}`):

- `\eqref{eq:fprplus}`, `\eqref{eq:mincharplus}` (repaired): `halfSpaceEnergyChange`,
  `halfSpaceEnergyChange_ballIncHalfSpace`, `mem_argmin_halfSpaceEnergyChange_iff`.
- `\eqref{eq:7}`: `halfSpaceStress_band_eq`.

## Formalization notes

In Section 5 (`\label{sec:half-space}`), the preprint defines the half-space displacement update
without reflecting the shear direction across `{0} × ℝ` (`v_ν(x₁ + y₁, x₂ - y₂)` in place of
`v_{R ν}(x₁ + y₁, x₂ - y₂)` with `R ν = (-ν₁, ν₂)`), which violates the homogeneous Neumann
boundary condition `∂₁ w(0, x₂) = 0` at `ν = e₁` (`not_weakNeumann_halfSpaceDispTeX`) and yields a
spurious `(ν₁² - ν₂²)` boundary-energy sign (`halfSpaceJ0_lt_texFormula`).

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.HalfSpace

open ShearBand.FullSpace

/-! ### 1. Erratum 2 (Section 5) compiling disproofs -/

/-- The preprint's unreflected half-space displacement candidate `v_ν(x - y) + v_ν(x - R y)`
(Section 5), omitting the reflection `R ν` of the shear direction. -/
@[expose] def halfSpaceDispTeX (δ : ℝ) (ν y x : Plane) : ℝ :=
  eshelbyDisp δ ν (x - y) + eshelbyDisp δ ν (x - reflX₁ y)

/-- Definitional expansion of `halfSpaceDispTeX`. -/
theorem halfSpaceDispTeX_def (δ : ℝ) (ν y x : Plane) :
    halfSpaceDispTeX δ ν y x = eshelbyDisp δ ν (x - y) + eshelbyDisp δ ν (x - reflX₁ y) :=
  rfl

/-- Gradient of the preprint's unreflected displacement candidate `halfSpaceDispTeX`. -/
@[expose] def halfSpaceGradTeX (δ : ℝ) (ν y x : Plane) : Plane :=
  eshelbyGrad δ ν (x - y) + eshelbyGrad δ ν (x - reflX₁ y)

/-- Definitional expansion of `halfSpaceGradTeX`. -/
theorem halfSpaceGradTeX_def (δ : ℝ) (ν y x : Plane) :
    halfSpaceGradTeX δ ν y x = eshelbyGrad δ ν (x - y) + eshelbyGrad δ ν (x - reflX₁ y) :=
  rfl

/-- **Erratum 2 (Weak Neumann BC disproof):** at `ν = e₁`, `y = δ • e₁` (`0 < δ`), the
unreflected candidate `halfSpaceDispTeX` violates the homogeneous Neumann condition on `∂ℝ²₊`. -/
theorem not_weakNeumann_halfSpaceDispTeX {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : 𝓓((⊤ : Opens Plane), ℝ),
      ∫ x in (halfSpaceOpen : Set Plane),
        ⟪halfSpaceGradTeX δ e₁ (δ • e₁) x - (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x,
          ∇ (φ : Plane → ℝ) x⟫_ℝ ≠ 0 := by
  let raw : Plane → ℝ := fun x ↦ Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2)
  have hraw_cd : ContDiff ℝ (⊤ : ℕ∞) raw :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have hraw_supp : HasCompactSupport raw := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) δ) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact Real.smoothTransition.zero_of_nonpos (by
      have hsq : 1 < ‖x‖ ^ 2 / δ ^ 2 := (one_lt_div (sq_pos_of_pos hδ)).mpr (by
        nlinarith [norm_nonneg x])
      linarith)
  let φ : 𝓓((⊤ : Opens Plane), ℝ) := ⟨raw, hraw_cd, hraw_supp, by simp⟩
  refine ⟨φ, ?_⟩
  have hy_fst : δ ≤ (δ • e₁) 0 := by simp
  have hrep := weakNeumann_halfSpaceDisp hδ hy_fst e₁ φ
  have hg_mem_top : MemLp (∇ (φ : Plane → ℝ)) 2 volume := by
    have h : MemLp (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) :
        Plane → Plane) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
    exact h.ae_eq (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
  have hg_mem : MemLp (∇ (φ : Plane → ℝ)) 2 (volume.restrict (halfSpaceOpen : Set Plane)) :=
    hg_mem_top.restrict _
  have hF_rep := memLp_halfSpaceGrad_sub_indicator hδ e₁ (δ • e₁)
  have hrefl_y : reflX₁ (δ • e₁) = -(δ • e₁) := by simp
  have hneg_grad : ∀ x : Plane, eshelbyGrad δ (reflX₁ e₁) (x - reflX₁ (δ • e₁)) =
      -eshelbyGrad δ e₁ (x + δ • e₁) := fun x ↦ by
    rw [hrefl_y, sub_neg_eq_add, reflX₁_e₁, show (-e₁ : Plane) = (-1 : ℝ) • e₁ by module,
      eshelbyGrad_smul_dir]
    module
  have hF_diff : ∀ x : Plane, halfSpaceGradTeX δ e₁ (δ • e₁) x -
        (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x =
      (halfSpaceGrad δ e₁ (δ • e₁) x - (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x) +
        (2 : ℝ) • eshelbyGrad δ e₁ (x + δ • e₁) := fun x ↦ by
    rw [halfSpaceGradTeX_def, halfSpaceGrad_def, hneg_grad, hrefl_y, sub_neg_eq_add]
    module
  have hE_mem : MemLp (fun x : Plane ↦ eshelbyGrad δ e₁ (x + δ • e₁)) 2
      (volume.restrict (halfSpaceOpen : Set Plane)) := by
    have h1 := (memLp_and_integral_norm_eshelbyGrad_sub_indicator_sq hδ (-(δ • e₁)) norm_e₁).1
    have h2 : MemLp ((ball (-(δ • e₁)) δ).indicator (fun _ : Plane ↦ e₁)) 2 volume :=
      (Lp.memLp (indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne e₁)).ae_eq
        indicatorConstLp_coeFn
    exact ((h1.add h2).ae_eq (Eventually.of_forall fun x ↦ by
      simp [sub_neg_eq_add])).restrict _
  have hE_int : Integrable (fun x ↦ ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ)
      (volume.restrict (halfSpaceOpen : Set Plane)) :=
    memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1 hE_mem hg_mem
  have hint_split : ∫ x in (halfSpaceOpen : Set Plane),
        ⟪halfSpaceGradTeX δ e₁ (δ • e₁) x - (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x,
          ∇ (φ : Plane → ℝ) x⟫_ℝ =
      2 * ∫ x in (halfSpaceOpen : Set Plane),
        ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ := by
    have heq_in : ∀ x : Plane, ⟪halfSpaceGradTeX δ e₁ (δ • e₁) x -
          (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x, ∇ (φ : Plane → ℝ) x⟫_ℝ =
        ⟪halfSpaceGrad δ e₁ (δ • e₁) x - (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x,
            ∇ (φ : Plane → ℝ) x⟫_ℝ +
          2 * ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ := fun x ↦ by
      rw [hF_diff x, inner_add_left, real_inner_smul_left]
    have hint_add : ∫ x in (halfSpaceOpen : Set Plane),
          (⟪halfSpaceGrad δ e₁ (δ • e₁) x - (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x,
              ∇ (φ : Plane → ℝ) x⟫_ℝ +
            2 * ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ) =
        (∫ x in (halfSpaceOpen : Set Plane),
          ⟪halfSpaceGrad δ e₁ (δ • e₁) x - (ball (δ • e₁) δ).indicator (fun _ ↦ e₁) x,
            ∇ (φ : Plane → ℝ) x⟫_ℝ) +
        ∫ x in (halfSpaceOpen : Set Plane),
          2 * ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ :=
      integral_add (memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1 hF_rep hg_mem)
        (hE_int.const_mul 2)
    rw [setIntegral_congr_fun halfSpaceOpen.isOpen.measurableSet (fun x _ ↦ heq_in x),
      hint_add, hrep, zero_add, integral_const_mul]
  let g : Plane → ℝ := fun x ↦ (1 / ‖x + δ • e₁‖ ^ 4) *
    deriv Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2) *
    ((x 0 + δ) ^ 2 * x 0 + (x 0 + 2 * δ) * x 1 ^ 2)
  have hgrad_φ : ∀ x : Plane, ∇ (φ : Plane → ℝ) x =
      (-(2 / δ ^ 2) * deriv Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2)) • x := fun x ↦ by
    have hnsq : HasFDerivAt (fun y : Plane ↦ 1 - ‖y‖ ^ 2 / δ ^ 2)
        ((-(2 / δ ^ 2)) • innerSL ℝ x) x := by
      have h1 : HasFDerivAt (fun y : Plane ↦ 1 - (δ ^ 2)⁻¹ * ‖y‖ ^ 2)
          (-((δ ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x))) x :=
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (δ ^ 2)⁻¹).const_sub 1
      have heq : (fun y : Plane ↦ 1 - (δ ^ 2)⁻¹ * ‖y‖ ^ 2) = fun y ↦ 1 - ‖y‖ ^ 2 / δ ^ 2 := by
        ext y; ring
      rw [heq] at h1
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [neg_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
        smul_eq_mul]
      ring
    apply (InnerProductSpace.toDual ℝ Plane).injective
    rw [toDual_gradient]
    have hcoe : (φ : Plane → ℝ) = fun y ↦ Real.smoothTransition (1 - ‖y‖ ^ 2 / δ ^ 2) := rfl
    rw [hcoe, hnsq.smoothTransition.fderiv]
    ext v
    change (deriv Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2) •
        ((-(2 / δ ^ 2)) • innerSL ℝ x)) v =
      ⟪(-(2 / δ ^ 2) * deriv Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2)) • x, v⟫_ℝ
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    ring
  have hform : ∀ x ∈ (halfSpaceOpen : Set Plane),
      ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ = g x := by
    intro x hx
    rw [mem_halfSpaceOpen_iff] at hx
    have hx_norm : δ < ‖x + δ • e₁‖ := by
      have hle : |x 0 + δ| ≤ ‖x + δ • e₁‖ := by
        simpa [PiLp.add_apply] using PiLp.norm_apply_le (x + δ • e₁) 0
      rw [abs_of_pos (by linarith)] at hle; linarith
    have hnot : x + δ • e₁ ∉ ball (0 : Plane) δ := by
      rw [mem_ball_zero_iff, not_lt]; exact hx_norm.le
    have hnorm_sq : ‖x + δ • e₁‖ ^ 2 = (x 0 + δ) ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hin_xz : ⟪x + δ • e₁, x⟫_ℝ = (x 0 + δ) * x 0 + x 1 ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    dsimp only [g]
    rw [eshelbyGrad_notMem_ball hnot, hgrad_φ, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_e₁_left, inner_e₁_left,
      PiLp.add_apply, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one, hin_xz, hnorm_sq]
    have hzn : (x 0 + δ) ^ 2 + x 1 ^ 2 ≠ 0 := by positivity
    rw [show ‖x + δ • e₁‖ ^ 4 = ((x 0 + δ) ^ 2 + x 1 ^ 2) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnorm_sq]]
    field_simp [hzn]
    ring
  have hg_nonneg : ∀ x ∈ (halfSpaceOpen : Set Plane), 0 ≤ g x := fun x hx ↦ by
    rw [mem_halfSpaceOpen_iff] at hx
    have hder : 0 ≤ deriv Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hpoly : 0 ≤ (x 0 + δ) ^ 2 * x 0 + (x 0 + 2 * δ) * x 1 ^ 2 := by positivity
    dsimp only [g]; positivity
  have hg_cont : ContinuousOn g (halfSpaceOpen : Set Plane) := by
    have hd_cont : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have h1 : ContinuousOn (fun x : Plane ↦ 1 / ‖x + δ • e₁‖ ^ 4) (halfSpaceOpen : Set Plane) := by
      refine continuousOn_const.div ((continuous_norm.comp (continuous_id.add continuous_const)).pow
        4).continuousOn fun x hx ↦ ?_
      rw [mem_halfSpaceOpen_iff] at hx
      have hle : |x 0 + δ| ≤ ‖x + δ • e₁‖ := by
        simpa [PiLp.add_apply] using PiLp.norm_apply_le (x + δ • e₁) 0
      rw [abs_of_pos (by linarith)] at hle
      exact pow_ne_zero 4 (by linarith)
    have h2 : Continuous (fun x : Plane ↦ deriv Real.smoothTransition (1 - ‖x‖ ^ 2 / δ ^ 2)) :=
      hd_cont.comp (continuous_const.sub ((continuous_norm.pow 2).div_const _))
    have h3 : Continuous (fun x : Plane ↦ (x 0 + δ) ^ 2 * x 0 + (x 0 + 2 * δ) * x 1 ^ 2) := by
      have c0 : Continuous (fun x : Plane ↦ x 0) := PiLp.continuous_apply 2 _ 0
      have c1 : Continuous (fun x : Plane ↦ x 1) := PiLp.continuous_apply 2 _ 1
      fun_prop
    exact (h1.mul h2.continuousOn).mul h3.continuousOn
  obtain ⟨t₀, ht₀, ht₀_pos⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, 0 < deriv Real.smoothTransition t₀ := by
    by_contra h
    push Not at h
    have hzero : ∀ t ∈ Ioo (0 : ℝ) 1, deriv Real.smoothTransition t = 0 := fun t ht ↦
      le_antisymm (h t ht) Real.smoothTransition.monotone.deriv_nonneg
    have hint1 := Real.smoothTransition.setIntegral_Icc_deriv (a := 0) (b := 1) le_rfl le_rfl
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm,
      setIntegral_congr_fun measurableSet_Ioo hzero] at hint1
    simp at hint1
  let x₀ : Plane := (δ * √(1 - t₀)) • e₁
  have hx₀_mem : x₀ ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff]
    simp only [x₀, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]
    exact mul_pos hδ (Real.sqrt_pos.mpr (by linarith [ht₀.2]))
  have hx₀_pos : 0 < g x₀ := by
    have harg : 1 - ‖x₀‖ ^ 2 / δ ^ 2 = t₀ := by
      have hsq : ‖x₀‖ ^ 2 = δ ^ 2 * (1 - t₀) := by
        simp only [x₀, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
          Real.sq_sqrt (by linarith [ht₀.2] : 0 ≤ 1 - t₀)]
      rw [hsq]; field_simp [hδ.ne']; ring
    have hnz : 0 < ‖x₀ + δ • e₁‖ := by
      have hle : |x₀ 0 + δ| ≤ ‖x₀ + δ • e₁‖ := by
        simpa [PiLp.add_apply] using PiLp.norm_apply_le (x₀ + δ • e₁) 0
      rw [mem_halfSpaceOpen_iff] at hx₀_mem
      rw [abs_of_pos (by linarith)] at hle; linarith
    have hpoly : 0 < (x₀ 0 + δ) ^ 2 * x₀ 0 + (x₀ 0 + 2 * δ) * x₀ 1 ^ 2 := by
      rw [mem_halfSpaceOpen_iff] at hx₀_mem; positivity
    dsimp only [g]; rw [harg]; positivity
  have hca : ContinuousAt g x₀ := hg_cont.continuousAt (halfSpaceOpen.isOpen.mem_nhds hx₀_mem)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    ((hca.eventually (lt_mem_nhds (half_lt_self hx₀_pos))).and
      (halfSpaceOpen.isOpen.mem_nhds hx₀_mem))
  have hg_int : IntegrableOn g (halfSpaceOpen : Set Plane) volume :=
    IntegrableOn.congr_fun hE_int hform halfSpaceOpen.isOpen.measurableSet
  have hball_sub : ball x₀ r ⊆ (halfSpaceOpen : Set Plane) := fun x hx ↦ (hr_sub hx).2
  have hball_pos : 0 < ∫ x in ball x₀ r, g x := by
    have hvol_pos : 0 < (volume (ball x₀ r)).toReal := by
      rw [Measure.addHaar_ball_center]; exact volume_ball_fin_two_pos hr_pos 0
    have hle_ball : (volume (ball x₀ r)).toReal * (g x₀ / 2) ≤ ∫ x in ball x₀ r, g x := by
      have hconst : (volume (ball x₀ r)).toReal * (g x₀ / 2) =
          ∫ _ in ball x₀ r, (g x₀ / 2) := by
        simp [Measure.real, smul_eq_mul]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hg_int.mono_set hball_sub) measurableSet_ball fun x hx ↦ (hr_sub hx).1.le
    exact lt_of_lt_of_le (mul_pos hvol_pos (half_pos hx₀_pos)) hle_ball
  have hint_pos : 0 < ∫ x in (halfSpaceOpen : Set Plane),
      ⟪eshelbyGrad δ e₁ (x + δ • e₁), ∇ (φ : Plane → ℝ) x⟫_ℝ := by
    rw [setIntegral_congr_fun halfSpaceOpen.isOpen.measurableSet hform]
    exact lt_of_lt_of_le hball_pos (setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem halfSpaceOpen.isOpen.measurableSet hg_nonneg)
      hball_sub.eventuallySubset)
  rw [hint_split]
  linarith

/-- **Erratum 2 (Boundary energy sign disproof):** at `ν = e₁`, `y = δ • e₁` (`0 < δ`, `0 < μ`),
the repaired energy `halfSpaceJ0 μ δ (δ • e₁) e₁` is `(3 / 16) μ |B_δ(0)| < (1 / 4) μ |B_δ(0)|`,
whereas the TeX formula `\eqref{eq:fprplus}` evaluates to
`(5 / 16) μ |B_δ(0)| > (1 / 4) μ |B_δ(0)|`. -/
theorem halfSpaceJ0_lt_texFormula {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    halfSpaceJ0 μ δ (δ • e₁) e₁ < (μ / 4) * (volume (ball (0 : Plane) δ)).toReal ∧
      (μ / 4) * (volume (ball (0 : Plane) δ)).toReal <
        (μ / 2) * (volume (ball (0 : Plane) δ)).toReal *
          (1 / 2 + (δ ^ 2 / (8 * ((δ • e₁) 0) ^ 2)) * ((e₁ 0) ^ 2 - (e₁ 1) ^ 2)) := by
  have hy0 : (δ • e₁) 0 = δ := by simp
  have hJ0 := halfSpaceJ0_eq μ hδ (by rw [hy0] : δ ≤ (δ • e₁) 0) norm_e₁
  rw [hy0] at hJ0 ⊢
  have hpos : 0 < μ * (volume (ball (0 : Plane) δ)).toReal :=
    mul_pos hμ (volume_ball_fin_two_pos hδ 0)
  rw [hJ0]
  simp only [e₁_apply_zero, e₁_apply_one]
  rw [show δ ^ 2 / (8 * δ ^ 2) = 1 / 8 by field_simp [hδ.ne']]
  constructor <;> nlinarith

/-! ### 2. Half-space stress operator and reflection unfolding (`\eqref{eq:7}`) -/

/-- Half-space stress field `σ(p)(x)` associated to the boundary condition `g(x) = γ x₂` and
lattice-localized plastic increments on `δ • halfSpaceLattice`. -/
@[expose] def halfSpaceStress (μ γ δ : ℝ) (p : HalfSpacePlasticity) (x : Plane) : Plane :=
  μ • (γ • e₂ +
    ∑ᶠ y : ↑(δ • halfSpaceLattice),
      (halfSpaceGrad δ (halfSpaceCellAvg δ p y) (y : Plane) x -
        (ball (y : Plane) δ).indicator (fun _ ↦ halfSpaceCellAvg δ p y) x))

/-- Stress at zero plastic strain equals the uniform applied shear stress `μ • (γ • e₂)`. -/
@[simp]
theorem halfSpaceStress_zero (μ γ δ : ℝ) (x : Plane) :
    halfSpaceStress μ γ δ 0 x = μ • (γ • e₂) := by
  simp [halfSpaceStress, halfSpaceGrad_zero_dir]

/-- Explicit Eshelby superposition formula for `halfSpaceStress` on any finite sum of localized
increments centered in `δ • halfSpaceLattice`. -/
theorem halfSpaceStress_sum (μ γ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset Plane) (hS : (S : Set Plane) ⊆ δ • halfSpaceLattice)
    (ν : Plane → Plane) (c : Plane → ℝ) (x : Plane) :
    halfSpaceStress μ γ δ (∑ y ∈ S, ballIncHalfSpace y (ν y) (c y) δ) x =
      μ • (γ • e₂ +
        ∑ y ∈ S, (halfSpaceGrad δ (c y • ν y) y x -
          (ball y δ).indicator (fun _ ↦ c y • ν y) x)) := by
  classical
  let p : HalfSpacePlasticity := ∑ y ∈ S, ballIncHalfSpace y (ν y) (c y) δ
  have havg_mem : ∀ y ∈ S, halfSpaceCellAvg δ p y = c y • ν y := by
    intro y hy
    rw [show p = ∑ s ∈ S, ballIncHalfSpace s (ν s) (c s) δ from rfl, halfSpaceCellAvg_sum,
      ← Finset.add_sum_erase S _ hy,
      halfSpaceCellAvg_ballIncHalfSpace_self hδ (ball_subset_halfSpaceOpen_of_mem_smul hδ (hS hy))]
    have hrest : ∑ s ∈ S.erase y, halfSpaceCellAvg δ (ballIncHalfSpace s (ν s) (c s) δ) y = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_erase] at hs
      exact halfSpaceCellAvg_ballIncHalfSpace_of_disjoint δ
        (disjoint_ball_of_mem_smul_halfSpaceLattice hδ (hS hs.2) (hS hy) hs.1) _ _
    rw [hrest, add_zero]
  have havg_notMem : ∀ y ∈ δ • halfSpaceLattice, y ∉ S → halfSpaceCellAvg δ p y = 0 := by
    intro y hy hynot
    rw [show p = ∑ s ∈ S, ballIncHalfSpace s (ν s) (c s) δ from rfl, halfSpaceCellAvg_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    exact halfSpaceCellAvg_ballIncHalfSpace_of_disjoint δ
      (disjoint_ball_of_mem_smul_halfSpaceLattice hδ (hS hs) hy fun h ↦ hynot (h ▸ hs)) _ _
  let F : ↑(δ • halfSpaceLattice) → Plane := fun y ↦
    halfSpaceGrad δ (halfSpaceCellAvg δ p y) (y : Plane) x -
      (ball (y : Plane) δ).indicator (fun _ ↦ halfSpaceCellAvg δ p y) x
  let T : Finset ↑(δ • halfSpaceLattice) := S.preimage Subtype.val Subtype.val_injective.injOn
  have hsupp : Function.support F ⊆ (T : Set ↑(δ • halfSpaceLattice)) := by
    intro y hy
    rw [Function.mem_support] at hy
    rw [Finset.mem_coe, Finset.mem_preimage]
    by_contra hnot
    apply hy
    simp [F, havg_notMem y.1 y.2 hnot]
  have hfin : ∑ᶠ y : ↑(δ • halfSpaceLattice), F y = ∑ y ∈ T, F y :=
    finsum_eq_sum_of_support_subset F hsupp
  have hsum_eq : ∑ y ∈ T, F y =
      ∑ y ∈ S, (halfSpaceGrad δ (c y • ν y) y x - (ball y δ).indicator (fun _ ↦ c y • ν y) x) := by
    refine Finset.sum_bij (fun y _ ↦ y.1)
      (fun y hy ↦ by simpa [T] using hy)
      (fun y₁ _ y₂ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, hS hy⟩, by simpa [T] using hy, rfl⟩)
      (fun y hy ↦ ?_)
    have hyS : (y : Plane) ∈ S := by simpa [T] using hy
    simp [F, havg_mem y.1 hyS]
  rw [halfSpaceStress, show (∑ y ∈ S, ballIncHalfSpace y (ν y) (c y) δ) = p from rfl]
  change μ • (γ • e₂ + ∑ᶠ y : ↑(δ • halfSpaceLattice), F y) = _
  rw [hfin, hsum_eq]

/-- Canonical boundary-initiated horizontal shear band of length `k` on `δ • halfSpaceLattice`
starting at `δ • e₁` with spacing `2 * δ` and shear direction `e₂`. -/
@[expose] def halfSpaceBandPlasticity (k : ℕ) (γ₀ δ : ℝ) : HalfSpacePlasticity :=
  ∑ j ∈ Finset.range k, ballIncHalfSpace (((2 * (j : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ

/-- Definitional expansion of `halfSpaceBandPlasticity`. -/
theorem halfSpaceBandPlasticity_def (k : ℕ) (γ₀ δ : ℝ) :
    halfSpaceBandPlasticity k γ₀ δ =
      ∑ j ∈ Finset.range k, ballIncHalfSpace (((2 * (j : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ :=
  rfl

/-- Membership of shifted band centers `(1, 2n) + (2j) e₁` in `halfSpaceLattice`. -/
theorem halfSpace_step_mem_smul {δ : ℝ} (n : ℤ) (j : ℕ) :
    δ • !₂[1, 2 * (n : ℝ)] + (2 * (j : ℝ) * δ) • e₁ ∈ δ • halfSpaceLattice := by
  rw [show δ • !₂[1, 2 * (n : ℝ)] + (2 * (j : ℝ) * δ) • e₁ =
      δ • !₂[2 * (j : ℝ) + 1, 2 * (n : ℝ)] by
    ext i; fin_cases i
    · simp; ring
    · simp]
  exact Set.smul_mem_smul_set ⟨j, n, rfl⟩

/-- **Reflection unfolding (`\eqref{eq:7}`):** for `x ∈ halfSpaceOpen`, the half-space stress of
the boundary band unfolds into the symmetric full-space sum over `j ∈ Ico (-k) k` of Eshelby
perturbations centered at `δ • !₂[0, 2 n₀] + ((2j + 1) δ) • e₁`. -/
theorem halfSpaceStress_band_eq (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {n₀ : ℤ} {x : Plane} (hx : x ∈ (halfSpaceOpen : Set Plane)) :
    halfSpaceStress μ γ δ
        (∑ j ∈ Finset.range k,
          ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) x =
      μ • (γ • e₂ +
        γ₀ • ∑ j ∈ Finset.Ico (-(k : ℤ)) (k : ℤ),
          (eshelbyGrad δ e₂ (x - (δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁)) -
            (ball (δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁) δ).indicator
              (fun _ ↦ e₂) x)) := by
  classical
  let f : ℕ → Plane := fun j ↦ δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁
  have hinj : Function.Injective f := by
    intro j₁ j₂ h
    have h0 := congrArg (fun v : Plane ↦ (v - δ • !₂[1, 2 * (n₀ : ℝ)]) 0) h
    simp only [f, add_sub_cancel_left, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0
    exact Nat.cast_injective (mul_right_cancel₀ (by positivity : 2 * δ ≠ 0) (by linarith))
  let S : Finset Plane := (Finset.range k).image f
  have hS : (S : Set Plane) ⊆ δ • halfSpaceLattice := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    exact halfSpace_step_mem_smul n₀ j
  have hp : (∑ j ∈ Finset.range k, ballIncHalfSpace (f j) e₂ γ₀ δ) =
      ∑ y ∈ S, ballIncHalfSpace y e₂ γ₀ δ := by
    dsimp only [S]; rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
  have hstress := halfSpaceStress_sum μ γ hδ S hS (fun _ ↦ e₂) (fun _ ↦ γ₀) x
  rw [hp, hstress]
  congr 2
  rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
  have hfold : ∀ (j : ℕ), halfSpaceGrad δ (γ₀ • e₂) (f j) x -
        (ball (f j) δ).indicator (fun _ ↦ γ₀ • e₂) x =
      γ₀ • (eshelbyGrad δ e₂ (x - f j) - (ball (f j) δ).indicator (fun _ ↦ e₂) x +
        eshelbyGrad δ e₂ (x - reflX₁ (f j))) := fun j ↦ by
    simp only [halfSpaceGrad_def, map_smul, reflX₁_e₂, eshelbyGrad_smul_dir]
    by_cases hmem : x ∈ ball (f j) δ
    · simp only [hmem, indicator_of_mem]; module
    · simp only [hmem, indicator_of_notMem, not_false_eq_true]; module
  have hsplit_ico : Finset.Ico (-(k : ℤ)) (k : ℤ) =
      Finset.Ico (-(k : ℤ)) 0 ∪ Finset.Ico 0 (k : ℤ) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj_ico : Disjoint (Finset.Ico (-(k : ℤ)) 0) (Finset.Ico 0 (k : ℤ)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  let g_term : ℤ → Plane := fun j ↦
    eshelbyGrad δ e₂ (x - (δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁)) -
      (ball (δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁) δ).indicator (fun _ ↦ e₂) x
  have hpos_part : ∑ j ∈ Finset.Ico 0 (k : ℤ), g_term j =
      ∑ j ∈ Finset.range k, (eshelbyGrad δ e₂ (x - f j) -
        (ball (f j) δ).indicator (fun _ ↦ e₂) x) :=
    Finset.sum_bij (fun j _ ↦ j.toNat)
      (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨(j : ℤ), by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega,
        by simp⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj
        have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj.1
        have hf_eq : δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁ = f j.toNat := by
          ext i; fin_cases i
          · simp [f, hcast]; ring
          · simp [f]
        simp only [g_term, hf_eq])
  have hneg_part : ∑ j ∈ Finset.Ico (-(k : ℤ)) 0, g_term j =
      ∑ j ∈ Finset.range k, eshelbyGrad δ e₂ (x - reflX₁ (f j)) :=
    Finset.sum_bij (fun j _ ↦ (-1 - j).toNat)
      (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨-1 - (j : ℤ), by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega,
        by omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj
        have hrf_eq : δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁ =
            reflX₁ (f (-1 - j).toNat) := by
          have hcast : (((-1 - j).toNat : ℕ) : ℝ) = -1 - (j : ℝ) := by
            have : ((-1 - j).toNat : ℤ) = -1 - j := by omega
            exact_mod_cast this
          ext i; fin_cases i
          · simp [f, hcast]; ring
          · simp [f]
        have hnot : x ∉ ball (reflX₁ (f (-1 - j).toNat)) δ := by
          refine Set.disjoint_right.mp (disjoint_ball_reflX₁_halfSpaceOpen ?_) hx
          exact le_fst_of_mem_smul_halfSpaceLattice hδ (halfSpace_step_mem_smul n₀ _)
        simp only [g_term, hrf_eq, indicator_of_notMem hnot, sub_zero])
  rw [Finset.sum_congr rfl (fun j _ ↦ hfold j), ← Finset.smul_sum, hsplit_ico,
    Finset.sum_union hdisj_ico, hneg_part, hpos_part, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  abel

/-- Vertical translation and `δ`-scaling for half-space bands. -/
theorem halfSpaceStress_band_translate_scale (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (n₀ : ℤ) (x' : Plane) (hx' : x' ∈ halfSpaceOpen) :
    halfSpaceStress μ γ δ
        (∑ j ∈ Finset.range k,
          ballIncHalfSpace (δ • !₂[1, 2 * (n₀ : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ)
        (δ • x') =
      halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) (x' - !₂[0, 2 * (n₀ : ℝ)]) := by
  have hxδ : δ • x' ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos hδ (mem_halfSpaceOpen_iff.mp hx')
  have hx_tr : x' - !₂[0, 2 * (n₀ : ℝ)] ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.sub_apply]
    simpa using mem_halfSpaceOpen_iff.mp hx'
  have hband1 : halfSpaceBandPlasticity k γ₀ 1 =
      ∑ j ∈ Finset.range k,
        ballIncHalfSpace ((1 : ℝ) • !₂[1, 2 * ((0 : ℤ) : ℝ)] + (2 * (j : ℝ) * 1) • e₁) e₂ γ₀ 1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext i; fin_cases i
    · simp; ring
    · simp
  conv_lhs => rw [halfSpaceStress_band_eq μ γ γ₀ hδ k hxδ]
  conv_rhs => rw [hband1, halfSpaceStress_band_eq (n₀ := 0) μ γ γ₀ one_pos k hx_tr]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : δ • x' - (δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁) =
      δ • (x' - !₂[0, 2 * (n₀ : ℝ)] - ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] +
        ((2 * (j : ℝ) + 1) * 1) • e₁)) := by
    ext i; fin_cases i
    · simp; ring
    · simp; ring
  have hmem : δ • x' ∈ ball (δ • !₂[0, 2 * (n₀ : ℝ)] + ((2 * (j : ℝ) + 1) * δ) • e₁) δ ↔
      x' - !₂[0, 2 * (n₀ : ℝ)] ∈
        ball ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] + ((2 * (j : ℝ) + 1) * 1) • e₁) 1 := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, harg, norm_smul,
      Real.norm_of_nonneg hδ.le]
    constructor <;> intro h <;> nlinarith
  rw [harg, eshelbyGrad_smul_arg hδ]
  congr 1
  by_cases h : x' - !₂[0, 2 * (n₀ : ℝ)] ∈
      ball ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] + ((2 * (j : ℝ) + 1) * 1) • e₁) 1
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

/-- Bridge identity (`\eqref{eq:7}`): on `halfSpaceOpen`, the normalized half-space band stress
for `halfSpaceBandPlasticity k γ₀ 1` equals the full-space stress of `bandPlasticity (2 * k) γ₀ 1`
on `squareLattice`, shifted by `(2 * k - 1) • e₁`. -/
theorem halfSpaceStress_band_one_eq_fullSpaceStress (μ γ γ₀ : ℝ) (k : ℕ)
    {x : Plane} (hx : x ∈ (halfSpaceOpen : Set Plane)) :
    halfSpaceStress μ γ 1 (halfSpaceBandPlasticity k γ₀ 1) x =
      fullSpaceStress squareLattice μ γ 1 (bandPlasticity (2 * k) γ₀ 1)
        (x + (2 * (k : ℝ) - 1) • e₁) := by
  have hband1 : halfSpaceBandPlasticity k γ₀ 1 =
      ∑ j ∈ Finset.range k,
        ballIncHalfSpace ((1 : ℝ) • !₂[1, 2 * ((0 : ℤ) : ℝ)] + (2 * (j : ℝ) * 1) • e₁) e₂ γ₀ 1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext i; fin_cases i
    · simp; ring
    · simp
  have hstep : ∀ s : ℕ, 0 + (2 * (s : ℝ) * 1) • e₁ ∈ (1 : ℝ) • squareLattice := fun s ↦ by
    simpa using two_mul_int_smul_e₁_mem_squareLattice s
  have hband2 : bandPlasticity (2 * k) γ₀ 1 =
      ∑ s ∈ Finset.range (2 * k), ballIncR2 (0 + (2 * (s : ℝ) * 1) • e₁) e₂ γ₀ 1 := by
    rw [bandPlasticity_def]; refine Finset.sum_congr rfl fun s _ ↦ by simp
  conv_lhs => rw [hband1, halfSpaceStress_band_eq (n₀ := 0) μ γ γ₀ one_pos k hx]
  conv_rhs => rw [hband2, fullSpaceStress_band_eq (Or.inl rfl) μ γ γ₀ one_pos hstep (2 * k)]
  have hsum :
      (∑ j ∈ Finset.Ico (-(k : ℤ)) (k : ℤ),
        (eshelbyGrad 1 e₂ (x - ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] +
            ((2 * (j : ℝ) + 1) * 1) • e₁)) -
          (ball ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] + ((2 * (j : ℝ) + 1) * 1) • e₁) 1).indicator
            (fun _ ↦ e₂) x)) =
      ∑ s ∈ Finset.range (2 * k),
        (eshelbyGrad 1 e₂ (x + (2 * (k : ℝ) - 1) • e₁ - (0 + (2 * (s : ℝ) * 1) • e₁)) -
          (ball (0 + (2 * (s : ℝ) * 1) • e₁) 1).indicator (fun _ ↦ e₂)
            (x + (2 * (k : ℝ) - 1) • e₁)) := by
    refine Finset.sum_bij (fun j _ ↦ (j + (k : ℤ)).toNat)
      (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun s hs ↦ ⟨(s : ℤ) - (k : ℤ),
        by simp only [Finset.mem_range, Finset.mem_Ico] at hs ⊢; omega, by omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_Ico] at hj
        have hcast : ((j + (k : ℤ)).toNat : ℝ) = (j : ℝ) + k := by
          have : ((j + (k : ℤ)).toNat : ℤ) = j + (k : ℤ) := by omega
          exact_mod_cast this
        have hdiff :
            x - ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] + ((2 * (j : ℝ) + 1) * 1) • e₁) =
            x + (2 * (k : ℝ) - 1) • e₁ -
              (0 + (2 * ((j + (k : ℤ)).toNat : ℝ) * 1) • e₁) := by
          rw [hcast]; ext i; fin_cases i
          · simp; ring
          · simp
        have hmem : x ∈
            ball ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] + ((2 * (j : ℝ) + 1) * 1) • e₁) 1 ↔
            x + (2 * (k : ℝ) - 1) • e₁ ∈
              ball (0 + (2 * ((j + (k : ℤ)).toNat : ℝ) * 1) • e₁) 1 := by
          rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hdiff]
        rw [hdiff]
        congr 1
        by_cases hm : x ∈
            ball ((1 : ℝ) • !₂[0, 2 * ((0 : ℤ) : ℝ)] + ((2 * (j : ℝ) + 1) * 1) • e₁) 1
        · rw [indicator_of_mem hm, indicator_of_mem (hmem.mp hm)]
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem.mpr hm)])
  simp only [one_smul] at hsum ⊢
  rw [hsum]

/-! ### 3. Repaired energy change (`\eqref{eq:fprplus}`), minimizer characterization, cascades -/

/-- Repaired half-space energy-change functional `\Fcal_p(q)` (`\eqref{eq:fprplus}`), equal to
`0` at `0`, the repaired isotropic Eshelby energy change on `halfSpaceIncrements`, and `⊤` outside
`I`. -/
@[expose] def halfSpaceEnergyChange (μ σ_c γ γ₀ δ : ℝ) (p q : HalfSpacePlasticity) : EReal :=
  @ite _ (q = 0) (Classical.propDecidable _) 0
    (@dite _ (∃ y ∈ δ • halfSpaceLattice, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncHalfSpace y ν γ₀ δ)
      (Classical.propDecidable _)
      (fun h ↦
        let y := h.choose
        let ν := h.choose_spec.2.choose
        (((-γ₀ * (volume (ball (0 : Plane) δ)).toReal *
          (⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ - σ_c -
            γ₀ * μ * (1 / 4 - δ ^ 2 / (16 * (y 0) ^ 2)))) : ℝ) : EReal))
      (fun _ ↦ ⊤))

/-- Energy change of the zero increment is `0`. -/
@[simp]
theorem halfSpaceEnergyChange_zero (μ σ_c γ γ₀ δ : ℝ) (p : HalfSpacePlasticity) :
    halfSpaceEnergyChange μ σ_c γ γ₀ δ p 0 = 0 := by
  simp [halfSpaceEnergyChange]

/-- Explicit repaired energy change evaluated at a localized increment `ballIncHalfSpace y ν γ₀ δ`
(`\eqref{eq:fprplus}`). -/
theorem halfSpaceEnergyChange_ballIncHalfSpace (μ σ_c γ : ℝ) {γ₀ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (p : HalfSpacePlasticity)
    {y ν : Plane} (hy : y ∈ δ • halfSpaceLattice) (hν : ‖ν‖ = 1) :
    halfSpaceEnergyChange μ σ_c γ γ₀ δ p (ballIncHalfSpace y ν γ₀ δ) =
      (((-γ₀ * (volume (ball (0 : Plane) δ)).toReal *
        (⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ - σ_c -
          γ₀ * μ * (1 / 4 - δ ^ 2 / (16 * (y 0) ^ 2)))) : ℝ) : EReal) := by
  have hy0 : δ ≤ y 0 := le_fst_of_mem_smul_halfSpaceLattice hδ hy
  have hne : ballIncHalfSpace y ν γ₀ δ ≠ 0 := ballIncHalfSpace_ne_zero hδ hy0 hν hγ₀.ne'
  have hex : ∃ y' ∈ δ • halfSpaceLattice, ∃ ν', ‖ν'‖ = 1 ∧
      ballIncHalfSpace y ν γ₀ δ = ballIncHalfSpace y' ν' γ₀ δ := ⟨y, hy, ν, hν, rfl⟩
  simp only [halfSpaceEnergyChange, hne, ↓reduceIte, hex, ↓reduceDIte]
  have hinj := ballIncHalfSpace_inj hγ₀.ne' hδ hex.choose_spec.1 hy
    hex.choose_spec.2.choose_spec.1 hex.choose_spec.2.choose_spec.2.symm
  congr 2
  rw [hinj.2, hinj.1]

/-- Set of global minimizers `argmin_P \Fcal_p` of the half-space energy-change functional. -/
@[expose] def halfSpaceArgmin (μ σ_c γ γ₀ δ : ℝ) (p : HalfSpacePlasticity) :
    Set HalfSpacePlasticity :=
  { q | ∀ q' : HalfSpacePlasticity,
    halfSpaceEnergyChange μ σ_c γ γ₀ δ p q ≤ halfSpaceEnergyChange μ σ_c γ γ₀ δ p q' }

/-- Every minimizer of `halfSpaceEnergyChange` belongs to `halfSpaceIncrements`. -/
theorem mem_halfSpaceIncrements_of_mem_argmin {μ σ_c γ γ₀ δ : ℝ} {p q : HalfSpacePlasticity}
    (hq : q ∈ halfSpaceArgmin μ σ_c γ γ₀ δ p) :
    q ∈ halfSpaceIncrements γ₀ δ := by
  by_cases hq0 : q = 0
  · subst hq0; exact Or.inl rfl
  · by_cases hex : ∃ y ∈ δ • halfSpaceLattice, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncHalfSpace y ν γ₀ δ
    · rcases hex with ⟨y, hy, ν, hν, rfl⟩
      exact Or.inr ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have htop : halfSpaceEnergyChange μ σ_c γ γ₀ δ p q = ⊤ := by
        simp only [halfSpaceEnergyChange, hq0, ↓reduceIte, hex, ↓reduceDIte]
      have h0 := hq 0
      rw [htop, halfSpaceEnergyChange_zero] at h0
      exact not_lt_of_ge h0 (EReal.coe_lt_top 0)

/-- Repaired characterization of `0 ∈ argmin \Fcal_p` (`\eqref{eq:mincharplus}`). -/
theorem zero_mem_argmin_halfSpaceEnergyChange_iff {μ σ_c γ γ₀ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (p : HalfSpacePlasticity) :
    0 ∈ halfSpaceArgmin μ σ_c γ γ₀ δ p ↔
      ∀ y' ∈ δ • halfSpaceLattice,
        ‖halfSpaceStress μ γ δ p y'‖ + γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) ≤
          σ_c + γ₀ * μ / 4 := by
  have hK : 0 < γ₀ * (volume (ball (0 : Plane) δ)).toReal :=
    mul_pos hγ₀ (volume_ball_fin_two_pos hδ 0)
  have halg : ∀ s y0 : ℝ, s - σ_c - γ₀ * μ * (1 / 4 - δ ^ 2 / (16 * y0 ^ 2)) =
      (s + γ₀ * μ * δ ^ 2 / (16 * y0 ^ 2)) - (σ_c + γ₀ * μ / 4) := fun s y0 ↦ by ring
  constructor
  · intro h0 y' hy'
    by_cases hs : halfSpaceStress μ γ δ p y' = 0
    · have hle := h0 (ballIncHalfSpace y' e₁ γ₀ δ)
      rw [halfSpaceEnergyChange_zero,
        halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy' norm_e₁, hs, inner_zero_left,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, halg] at hle
      rw [hs, norm_zero]
      nlinarith
    · set ν' : Plane := ‖halfSpaceStress μ γ δ p y'‖⁻¹ • halfSpaceStress μ γ δ p y'
      have hν' : ‖ν'‖ = 1 := by
        simp only [ν', norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)
      have hle := h0 (ballIncHalfSpace y' ν' γ₀ δ)
      rw [halfSpaceEnergyChange_zero,
        halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy' hν', ← EReal.coe_zero,
        EReal.coe_le_coe_iff, halg] at hle
      have hin : ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ = ‖halfSpaceStress μ γ δ p y'‖ := by
        simp only [ν', real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hsn : ‖halfSpaceStress μ γ δ p y'‖ ≠ 0 := norm_ne_zero_iff.mpr hs
        field_simp [hsn]
      rw [hin] at hle
      nlinarith
  · intro hbound q'
    by_cases hq0 : q' = 0
    · subst hq0; simp
    · by_cases hex : ∃ y' ∈ δ • halfSpaceLattice, ∃ ν', ‖ν'‖ = 1 ∧ q' = ballIncHalfSpace y' ν' γ₀ δ
      · rcases hex with ⟨y', hy', ν', hν', rfl⟩
        rw [halfSpaceEnergyChange_zero,
          halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy' hν', ← EReal.coe_zero,
          EReal.coe_le_coe_iff, halg]
        have hcs : ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ ≤ ‖halfSpaceStress μ γ δ p y'‖ := by
          calc ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ
              ≤ ‖halfSpaceStress μ γ δ p y'‖ * ‖ν'‖ := real_inner_le_norm _ _
            _ = ‖halfSpaceStress μ γ δ p y'‖ := by rw [hν', mul_one]
        have hle0 : ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ + γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) -
            (σ_c + γ₀ * μ / 4) ≤ 0 := by linarith [hcs, hbound y' hy']
        rw [neg_mul]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hK.le) hle0
      · have htop : halfSpaceEnergyChange μ σ_c γ γ₀ δ p q' = ⊤ := by
          simp only [halfSpaceEnergyChange, hq0, ↓reduceIte, hex, ↓reduceDIte]
        rw [htop]
        exact le_top

/-- Repaired characterization of nonzero minimizers `ballIncHalfSpace y ν γ₀ δ ∈ argmin \Fcal_p`
(`\eqref{eq:mincharplus}`). -/
theorem mem_argmin_halfSpaceEnergyChange_iff {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (p : HalfSpacePlasticity) {y ν : Plane} (hy : y ∈ δ • halfSpaceLattice) (hν : ‖ν‖ = 1) :
    ballIncHalfSpace y ν γ₀ δ ∈ halfSpaceArgmin μ σ_c γ γ₀ δ p ↔
      ν = ‖halfSpaceStress μ γ δ p y‖⁻¹ • halfSpaceStress μ γ δ p y ∧
        (∀ y' ∈ δ • halfSpaceLattice,
          ‖halfSpaceStress μ γ δ p y'‖ + γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) ≤
            ‖halfSpaceStress μ γ δ p y‖ + γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2)) ∧
        σ_c + γ₀ * μ / 4 ≤
          ‖halfSpaceStress μ γ δ p y‖ + γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2) := by
  have hK : 0 < γ₀ * (volume (ball (0 : Plane) δ)).toReal :=
    mul_pos hγ₀ (volume_ball_fin_two_pos hδ 0)
  have halg : ∀ s y0 : ℝ, s - σ_c - γ₀ * μ * (1 / 4 - δ ^ 2 / (16 * y0 ^ 2)) =
      (s + γ₀ * μ * δ ^ 2 / (16 * y0 ^ 2)) - (σ_c + γ₀ * μ / 4) := fun s y0 ↦ by ring
  have hbd_le : ∀ y' ∈ δ • halfSpaceLattice,
      γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) ≤ γ₀ * μ / 16 := fun y' hy' ↦ by
    have h1 : δ ≤ y' 0 := le_fst_of_mem_smul_halfSpaceLattice hδ hy'
    have hy0_pos : 0 < y' 0 := lt_of_lt_of_le hδ h1
    have hsq : δ ^ 2 ≤ (y' 0) ^ 2 := by nlinarith
    have hpos : 0 < 16 * (y' 0) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [mul_pos hγ₀ hμ]
  have hthr_strict_bd : ∀ y' ∈ δ • halfSpaceLattice,
      γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) < σ_c + γ₀ * μ / 4 := fun y' hy' ↦ by
    linarith [hbd_le y' hy', mul_pos hγ₀ hμ]
  constructor
  · intro hmin
    have h0 := hmin 0
    rw [halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy hν,
      halfSpaceEnergyChange_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff, halg] at h0
    have hT_le_in : σ_c + γ₀ * μ / 4 ≤
        ⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ + γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2) := by nlinarith
    have hin_le_norm : ⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ ≤ ‖halfSpaceStress μ γ δ p y‖ := by
      calc ⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ
          ≤ ‖halfSpaceStress μ γ δ p y‖ * ‖ν‖ := real_inner_le_norm _ _
        _ = ‖halfSpaceStress μ γ δ p y‖ := by rw [hν, mul_one]
    have hT_le_norm : σ_c + γ₀ * μ / 4 ≤
        ‖halfSpaceStress μ γ δ p y‖ + γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2) := by linarith
    have hs_pos : 0 < ‖halfSpaceStress μ γ δ p y‖ := by linarith [hthr_strict_bd y hy]
    set ν₀ : Plane := ‖halfSpaceStress μ γ δ p y‖⁻¹ • halfSpaceStress μ γ δ p y
    have hν₀ : ‖ν₀‖ = 1 := by
      simp only [ν₀, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hin_ν₀ : ⟪halfSpaceStress μ γ δ p y, ν₀⟫_ℝ = ‖halfSpaceStress μ γ δ p y‖ := by
      simp only [ν₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hs_pos.ne']
    have hself := hmin (ballIncHalfSpace y ν₀ γ₀ δ)
    rw [halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy hν,
      halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy hν₀,
      EReal.coe_le_coe_iff, halg, halg, hin_ν₀] at hself
    have hnorm_le_in : ‖halfSpaceStress μ γ δ p y‖ ≤ ⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ := by
      nlinarith
    have hin_eq : ⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ = ‖halfSpaceStress μ γ δ p y‖ :=
      le_antisymm hin_le_norm hnorm_le_in
    have hν_eq : ν = ν₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      have hsq : ‖ν - ν₀‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hν, hν₀, real_inner_comm]
        have hin' : ⟪ν₀, ν⟫_ℝ = 1 := by
          simp only [ν₀, real_inner_smul_left, hin_eq]
          field_simp [hs_pos.ne']
        rw [hin']; ring
      nlinarith [norm_nonneg (ν - ν₀)]
    refine ⟨hν_eq, ?_, hT_le_norm⟩
    intro y' hy'
    by_cases hs' : halfSpaceStress μ γ δ p y' = 0
    · rw [hs', norm_zero, zero_add]
      exact (hthr_strict_bd y' hy').le.trans hT_le_norm
    · set ν' : Plane := ‖halfSpaceStress μ γ δ p y'‖⁻¹ • halfSpaceStress μ γ δ p y'
      have hν' : ‖ν'‖ = 1 := by
        simp only [ν', norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs')
      have hcomp := hmin (ballIncHalfSpace y' ν' γ₀ δ)
      rw [halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy hν,
        halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy' hν',
        EReal.coe_le_coe_iff, halg, halg, hin_eq] at hcomp
      have hin' : ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ = ‖halfSpaceStress μ γ δ p y'‖ := by
        simp only [ν', real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hsn' : ‖halfSpaceStress μ γ δ p y'‖ ≠ 0 := norm_ne_zero_iff.mpr hs'
        field_simp [hsn']
      rw [hin'] at hcomp
      nlinarith
  · rintro ⟨hν_eq, hmax, hthr⟩ q'
    have hs_pos : 0 < ‖halfSpaceStress μ γ δ p y‖ := by linarith [hthr_strict_bd y hy]
    have hin_eq : ⟪halfSpaceStress μ γ δ p y, ν⟫_ℝ = ‖halfSpaceStress μ γ δ p y‖ := by
      rw [hν_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hs_pos.ne']
    by_cases hq0 : q' = 0
    · subst hq0
      rw [halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy hν,
        halfSpaceEnergyChange_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff, halg, hin_eq]
      nlinarith
    · by_cases hex : ∃ y' ∈ δ • halfSpaceLattice, ∃ ν', ‖ν'‖ = 1 ∧ q' = ballIncHalfSpace y' ν' γ₀ δ
      · rcases hex with ⟨y', hy', ν', hν', rfl⟩
        rw [halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy hν,
          halfSpaceEnergyChange_ballIncHalfSpace μ σ_c γ hγ₀ hδ p hy' hν',
          EReal.coe_le_coe_iff, halg, halg, hin_eq]
        have hcs : ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ ≤ ‖halfSpaceStress μ γ δ p y'‖ := by
          calc ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ
              ≤ ‖halfSpaceStress μ γ δ p y'‖ * ‖ν'‖ := real_inner_le_norm _ _
            _ = ‖halfSpaceStress μ γ δ p y'‖ := by rw [hν', mul_one]
        have hsub : ⟪halfSpaceStress μ γ δ p y', ν'⟫_ℝ + γ₀ * μ * δ ^ 2 / (16 * (y' 0) ^ 2) -
            (σ_c + γ₀ * μ / 4) ≤
            ‖halfSpaceStress μ γ δ p y‖ + γ₀ * μ * δ ^ 2 / (16 * (y 0) ^ 2) -
              (σ_c + γ₀ * μ / 4) := by linarith [hcs, hmax y' hy']
        exact mul_le_mul_of_nonpos_left hsub (by linarith [hK])
      · have htop : halfSpaceEnergyChange μ σ_c γ γ₀ δ p q' = ⊤ := by
          simp only [halfSpaceEnergyChange, hq0, ↓reduceIte, hex, ↓reduceDIte]
        rw [htop]
        exact le_top

/-- The set `\Bcal_k(p)` of half-space states reachable from `p` in `k` strictly nontrivial
minimizing steps (`\eqref{eq:12}`). -/
@[expose] def halfSpaceBcal (μ σ_c γ γ₀ δ : ℝ) :
    ℕ → HalfSpacePlasticity → Set HalfSpacePlasticity
  | 0, p => {p}
  | k + 1, p =>
      ⋃ ptilde ∈ halfSpaceBcal μ σ_c γ γ₀ δ k p,
        ((fun q ↦ ptilde + q) '' halfSpaceArgmin μ σ_c γ γ₀ δ ptilde) \ {ptilde}

/-- Base case of `\Bcal_k(p)` at `k = 0`. -/
@[simp]
theorem halfSpaceBcal_zero (μ σ_c γ γ₀ δ : ℝ) (p : HalfSpacePlasticity) :
    halfSpaceBcal μ σ_c γ γ₀ δ 0 p = {p} := rfl

/-- Recursive step of `\Bcal_k(p)` at `k + 1`. -/
@[simp]
theorem halfSpaceBcal_succ (μ σ_c γ γ₀ δ : ℝ) (k : ℕ) (p : HalfSpacePlasticity) :
    halfSpaceBcal μ σ_c γ γ₀ δ (k + 1) p =
      ⋃ ptilde ∈ halfSpaceBcal μ σ_c γ γ₀ δ k p,
        ((fun q ↦ ptilde + q) '' halfSpaceArgmin μ σ_c γ γ₀ δ ptilde) \ {ptilde} := rfl

/-- The set `\Acal_k(p)` of half-space states reachable from `p` in at most `k` steps
(`\eqref{eq:Acal}`). -/
@[expose] def halfSpaceAcal (μ σ_c γ γ₀ δ : ℝ) :
    ℕ → HalfSpacePlasticity → Set HalfSpacePlasticity
  | 0, p => {p}
  | k + 1, p =>
      halfSpaceBcal μ σ_c γ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ halfSpaceAcal μ σ_c γ γ₀ δ k p,
          ((fun q ↦ ptilde + q) '' halfSpaceArgmin μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}

/-- Base case of `\Acal_k(p)` at `k = 0`. -/
@[simp]
theorem halfSpaceAcal_zero (μ σ_c γ γ₀ δ : ℝ) (p : HalfSpacePlasticity) :
    halfSpaceAcal μ σ_c γ γ₀ δ 0 p = {p} := rfl

/-- Recursive step of `\Acal_k(p)` at `k + 1`. -/
@[simp]
theorem halfSpaceAcal_succ (μ σ_c γ γ₀ δ : ℝ) (k : ℕ) (p : HalfSpacePlasticity) :
    halfSpaceAcal μ σ_c γ γ₀ δ (k + 1) p =
      halfSpaceBcal μ σ_c γ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ halfSpaceAcal μ σ_c γ γ₀ δ k p,
          ((fun q ↦ ptilde + q) '' halfSpaceArgmin μ σ_c γ γ₀ δ ptilde) ∩ {ptilde} := rfl

end Papers.arxiv_2609_37584.ShearBand.HalfSpace

end
