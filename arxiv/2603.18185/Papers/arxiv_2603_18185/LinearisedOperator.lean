/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.ComplexMoments
public import Papers.arxiv_2603_18185.StationaryBranch
public import Papers.arxiv_2603_18185.StationaryExpansion
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_18185.HomogeneousBessel
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Linearisation Around the Stationary Branch `ρ_h` and Fourier Multiplier Operators

Formalization of the complexified stationary branch density, alignment operator, and Sobolev
multiplier-derivative operators for Section 4.1 (`eq:rho-h-expansion`), Section 4.2
(`subsec:linearisation-h`), and Remark `rem:general-kappa` of Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».branchDensityCℂ`, `branchDensityCℂ_def`, `analyticAt_branchDensityCℂ`,
  `branchDensityCℂ_deriv_h_zero`, `branchDensity_sub_linear_isBigO`: complex-analytic stationary
  density branch in `C(AddCircle (2π), ℂ)`, its `h`-derivative `ρ₁` at `h = 0`, and the `O(h²)`
  expansion `ρ_h = (2π)⁻¹ + h ρ₁ + O(h²)` in `C(AddCircle (2π), ℝ)`.
* `Papers.«arxiv-2603.18185».branchDriftCℂ`, `branchDriftDerivCℂ`, `branchDensityDerivCℂ`,
  `branchDensityDerivCℂ_def`: complex-analytic angular drift and first derivatives.
* `Papers.«arxiv-2603.18185».homogAlignOp`: angular alignment operator `I[·]` on `CircleSobolev`.
* `Papers.«arxiv-2603.18185».derivMulC1Op`, `deriv2Circle20`: weak multiplier-derivative `∂_θ(f ·)`
  and second-derivative `∂_θ²` operators `CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`.

## Source correspondence

* `main_draft.tex` (lines 584–586, 627–656), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosLinOp : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Complex-analytic stationary branch density in `C(AddCircle (2 * π), ℂ)` -/

/-- Complex-valued `2π`-periodic cosine harmonic `θ ↦ (circleCos k θ : ℂ)` on
`AddCircle (2 * π)`. -/
def circleCosℂ (k : ℤ) : C(AddCircle (2 * π), ℂ) where
  toFun θ := (circleCos k θ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (circleCos k).continuous

@[simp]
theorem circleCosℂ_apply (k : ℤ) (θ : AddCircle (2 * π)) :
    circleCosℂ k θ = (circleCos k θ : ℂ) := by
  rfl

theorem circleCosℂ_coe (k : ℤ) (θ : ℝ) :
    circleCosℂ k (θ : AddCircle (2 * π)) = Complex.cos ((k : ℂ) * θ) := by
  rw [circleCosℂ_apply, circleCos_coe, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    Complex.ofReal_cos]

/-- Complex-valued `2π`-periodic sine harmonic `θ ↦ (circleSin k θ : ℂ)` on
`AddCircle (2 * π)`. -/
def circleSinℂ (k : ℤ) : C(AddCircle (2 * π), ℂ) where
  toFun θ := (circleSin k θ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (circleSin k).continuous

@[simp]
theorem circleSinℂ_apply (k : ℤ) (θ : AddCircle (2 * π)) :
    circleSinℂ k θ = (circleSin k θ : ℂ) := by
  rfl

theorem circleSinℂ_coe (k : ℤ) (θ : ℝ) :
    circleSinℂ k (θ : AddCircle (2 * π)) = Complex.sin ((k : ℂ) * θ) := by
  rw [circleSinℂ_apply, circleSin_coe, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    Complex.ofReal_sin]

/-- Complexified first-order stationary density correction `ρ₁` in `C(AddCircle (2 * π), ℂ)`. -/
def branchRho1C (F Γ κ γ : ℝ) : C(AddCircle (2 * π), ℂ) where
  toFun θ := (branchRho1 F Γ κ γ θ : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (branchRho1 F Γ κ γ).continuous

@[simp]
theorem branchRho1C_apply (F Γ κ γ : ℝ) (θ : AddCircle (2 * π)) :
    branchRho1C F Γ κ γ θ = (branchRho1 F Γ κ γ θ : ℂ) := by
  rfl

theorem branchRho1C_def (F Γ κ γ : ℝ) :
    branchRho1C F Γ κ γ =
      (branchAGen F Γ κ γ : ℂ) • circleCosℂ 1 + (branchBGen F Γ κ γ : ℂ) • circleSinℂ 1 := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  simp [branchRho1_coe, circleCos_coe, circleSin_coe]

private theorem eval_exp_continuousMap (f : C(AddCircle (2 * π), ℂ)) (θ : AddCircle (2 * π)) :
    (NormedSpace.exp f) θ = Complex.exp (f θ) := by
  let ev : C(AddCircle (2 * π), ℂ) →+* ℂ :=
    { toFun := fun g ↦ g θ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hm : ev (NormedSpace.exp f) = NormedSpace.exp (ev f) :=
    NormedSpace.map_exp ev (continuous_eval_const θ) f
  rw [Complex.exp_eq_exp_ℂ]
  exact hm

private def cosShiftC (t : ℂ) : C(AddCircle (2 * π), ℂ) :=
  Complex.cos t • circleCosℂ 1 - Complex.sin t • circleSinℂ 1

private def sinShiftC (t : ℂ) : C(AddCircle (2 * π), ℂ) :=
  Complex.sin t • circleCosℂ 1 + Complex.cos t • circleSinℂ 1

private theorem cosShiftC_coe (t : ℂ) (θ : ℝ) :
    cosShiftC t (θ : AddCircle (2 * π)) = Complex.cos (t + θ) := by
  simp only [cosShiftC, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    circleCosℂ_coe, circleSinℂ_coe, Int.cast_one, one_mul]
  exact (Complex.cos_add t θ).symm

private theorem sinShiftC_coe (t : ℂ) (θ : ℝ) :
    sinShiftC t (θ : AddCircle (2 * π)) = Complex.sin (t + θ) := by
  simp only [sinShiftC, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    circleCosℂ_coe, circleSinℂ_coe, Int.cast_one, one_mul]
  exact (Complex.sin_add t θ).symm

/-- Complexified unnormalised stationary kernel `K_{h, γ, r_c, r_s} ∈ C(AddCircle (2 * π), ℂ)`. -/
def kernelCℂ (F Γ κ : ℝ) (h γ rc rs : ℂ) : C(AddCircle (2 * π), ℂ) :=
  NormedSpace.exp (-((Γ⁻¹ : ℝ) : ℂ) • (-h • circleCosℂ 1 -
    (γ * (κ : ℂ)) • (rc • circleCosℂ 1 + rs • circleSinℂ 1))) *
  ∫ t in (0 : ℝ)..(2 * π),
    NormedSpace.exp (-((Γ⁻¹ : ℝ) : ℂ) •
      (((F : ℂ) * (t : ℂ)) • (1 : C(AddCircle (2 * π), ℂ)) +
        h • cosShiftC t +
        (γ * (κ : ℂ)) • (rc • cosShiftC t + rs • sinShiftC t)))

@[simp]
theorem kernelCℂ_coe (F Γ κ : ℝ) (h γ rc rs : ℂ) (θ : ℝ) :
    kernelCℂ F Γ κ h γ rc rs (θ : AddCircle (2 * π)) =
      kernelℂ F Γ κ h γ rc rs (θ : ℂ) := by
  rw [kernelCℂ, ContinuousMap.mul_apply, eval_exp_continuousMap]
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    smul_eq_mul, circleCosℂ_coe, circleSinℂ_coe, Int.cast_one, one_mul]
  have hcs_cont : Continuous fun t : ℝ ↦ cosShiftC (t : ℂ) :=
    ((Complex.continuous_cos.comp Complex.continuous_ofReal).smul continuous_const).sub
      ((Complex.continuous_sin.comp Complex.continuous_ofReal).smul continuous_const)
  have hss_cont : Continuous fun t : ℝ ↦ sinShiftC (t : ℂ) :=
    ((Complex.continuous_sin.comp Complex.continuous_ofReal).smul continuous_const).add
      ((Complex.continuous_cos.comp Complex.continuous_ofReal).smul continuous_const)
  have hint : IntervalIntegrable (fun t : ℝ ↦
      NormedSpace.exp (-((Γ⁻¹ : ℝ) : ℂ) •
        (((F : ℂ) * (t : ℂ)) • (1 : C(AddCircle (2 * π), ℂ)) +
          h • cosShiftC t +
          (γ * (κ : ℂ)) • (rc • cosShiftC t + rs • sinShiftC t)))) volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable (NormedSpace.exp_continuous.comp ?_) 0 (2 * π)
    exact (((((continuous_const.mul Complex.continuous_ofReal).smul
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : C(AddCircle (2 * π), ℂ)))).add
        (hcs_cont.const_smul h)).add
      (((hcs_cont.const_smul rc).add (hss_cont.const_smul rs)).const_smul
        (γ * (κ : ℂ)))).const_smul (-((Γ⁻¹ : ℝ) : ℂ)))
  have hint_eq : (∫ t in (0 : ℝ)..(2 * π),
        NormedSpace.exp (-((Γ⁻¹ : ℝ) : ℂ) •
          (((F : ℂ) * (t : ℂ)) • (1 : C(AddCircle (2 * π), ℂ)) +
            h • cosShiftC t +
            (γ * (κ : ℂ)) • (rc • cosShiftC t + rs • sinShiftC t))))
        (θ : AddCircle (2 * π)) =
      calIℂ F Γ κ h γ rc rs (θ : ℂ) := by
    have heval := (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * π))).intervalIntegral_comp_comm
      hint
    rw [← ContinuousMap.evalCLM_apply ℂ (θ : AddCircle (2 * π)), ← heval, calIℂ_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [ContinuousMap.evalCLM_apply, eval_exp_continuousMap]
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
      smul_eq_mul, cosShiftC_coe, sinShiftC_coe]
    congr 1; ring
  rw [hint_eq, ← kernelℂ_def]

private theorem analyticAt_kernelCℂ (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ kernelCℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) u := by
  let V := (ℂ × ℂ) × (ℂ × ℂ)
  let E := C(AddCircle (2 * π), ℂ)
  have hp1 : ∀ z : V, AnalyticAt ℂ (fun v : V ↦ v.1.1) z := fun z ↦
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ))).analyticAt z
  have hp2 : ∀ z : V, AnalyticAt ℂ (fun v : V ↦ v.1.2) z := fun z ↦
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ))).analyticAt z
  have hp3 : ∀ z : V, AnalyticAt ℂ (fun v : V ↦ v.2.1) z := fun z ↦
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ))).analyticAt z
  have hp4 : ∀ z : V, AnalyticAt ℂ (fun v : V ↦ v.2.2) z := fun z ↦
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ))).analyticAt z
  let F1 : V → E := fun v ↦
    NormedSpace.exp (-((Γ⁻¹ : ℝ) : ℂ) • (-v.1.1 • circleCosℂ 1 -
      (v.1.2 * (κ : ℂ)) • (v.2.1 • circleCosℂ 1 + v.2.2 • circleSinℂ 1)))
  have hexp1 : AnalyticAt ℂ F1 u := by
    refine (NormedSpace.exp_analytic _).comp ?_
    exact (analyticAt_const (v := -((Γ⁻¹ : ℝ) : ℂ))).smul
      (((hp1 u).neg.smul (analyticAt_const (v := circleCosℂ 1))).sub
        (((hp2 u).mul (analyticAt_const (v := (κ : ℂ)))).smul
          (((hp3 u).smul (analyticAt_const (v := circleCosℂ 1))).add
            ((hp4 u).smul (analyticAt_const (v := circleSinℂ 1))))))
  let G : V × ℂ → E := fun q ↦
    NormedSpace.exp (-((Γ⁻¹ : ℝ) : ℂ) •
      (((F : ℂ) * q.2) • (1 : E) + q.1.1.1 • cosShiftC q.2 +
        (q.1.1.2 * (κ : ℂ)) • (q.1.2.1 • cosShiftC q.2 + q.1.2.2 • sinShiftC q.2)))
  have hG : ∀ z : V × ℂ, AnalyticAt ℂ G z := fun z ↦ by
    have hfst : AnalyticAt ℂ (fun q : V × ℂ ↦ q.1) z :=
      (ContinuousLinearMap.fst ℂ V ℂ).analyticAt z
    have hsnd : AnalyticAt ℂ (fun q : V × ℂ ↦ q.2) z :=
      (ContinuousLinearMap.snd ℂ V ℂ).analyticAt z
    have hcos_t : AnalyticAt ℂ (fun q : V × ℂ ↦ Complex.cos q.2) z :=
      (Complex.analyticOnNhd_cos _ (Set.mem_univ _)).comp hsnd
    have hsin_t : AnalyticAt ℂ (fun q : V × ℂ ↦ Complex.sin q.2) z :=
      (Complex.analyticOnNhd_sin _ (Set.mem_univ _)).comp hsnd
    have hcs : AnalyticAt ℂ (fun q : V × ℂ ↦ cosShiftC q.2) z :=
      (hcos_t.smul (analyticAt_const (v := circleCosℂ 1))).sub
        (hsin_t.smul (analyticAt_const (v := circleSinℂ 1)))
    have hss : AnalyticAt ℂ (fun q : V × ℂ ↦ sinShiftC q.2) z :=
      (hsin_t.smul (analyticAt_const (v := circleCosℂ 1))).add
        (hcos_t.smul (analyticAt_const (v := circleSinℂ 1)))
    have q1 : AnalyticAt ℂ (fun q : V × ℂ ↦ q.1.1.1) z := (hp1 z.1).comp hfst
    have q2 : AnalyticAt ℂ (fun q : V × ℂ ↦ q.1.1.2) z := (hp2 z.1).comp hfst
    have q3 : AnalyticAt ℂ (fun q : V × ℂ ↦ q.1.2.1) z := (hp3 z.1).comp hfst
    have q4 : AnalyticAt ℂ (fun q : V × ℂ ↦ q.1.2.2) z := (hp4 z.1).comp hfst
    refine (NormedSpace.exp_analytic _).comp ?_
    exact (analyticAt_const (v := -((Γ⁻¹ : ℝ) : ℂ))).smul
      (((((analyticAt_const (v := (F : ℂ))).mul hsnd).smul (analyticAt_const (v := (1 : E)))).add
          (q1.smul hcs)).add
        ((q2.mul (analyticAt_const (v := (κ : ℂ)))).smul ((q3.smul hcs).add (q4.smul hss))))
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) (2 * π)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let φ : ℝ → ℂ := fun t ↦ ((max (0 : ℝ) (min (2 * π) t) : ℝ) : ℂ)
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ t : ℝ, φ t ∈ K := fun t ↦
    ⟨max 0 (min (2 * π) t), ⟨le_max_left _ _, max_le Real.two_pi_pos.le (min_le_left _ _)⟩, rfl⟩
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioc 0 (2 * π))) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_an : AnalyticAt ℂ (fun v : V ↦ ∫ t in (0 : ℝ)..(2 * π), G (v, (t : ℂ))) u := by
    have han := TauCeti.analyticAt_integral_smul
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) (g := fun _ ↦ (1 : ℂ))
      hK hφ hφK (fun y _ ↦ hG (u, y)) hg
    refine han.congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [φ]
    rw [min_eq_right ht.2, max_eq_right ht.1.le, one_smul]
  have hmul := (ContinuousLinearMap.mul ℂ E).analyticAt_bilinear
    (F1 u, ∫ t in (0 : ℝ)..(2 * π), G (u, (t : ℂ)))
  exact hmul.comp_of_eq (hexp1.prod hint_an) rfl

/-- Complex-analytic stationary branch density `ρ_{h, γ} ∈ C(AddCircle (2 * π), ℂ)` near
`(0, γ₀)`. -/
def branchDensityCℂ (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    C(AddCircle (2 * π), ℂ) :=
  let m := branchMomentsℂ F hF hΓ κ γ₀ p
  (normZℂ F Γ κ p.1 p.2 m.1 m.2)⁻¹ • kernelCℂ F Γ κ p.1 p.2 m.1 m.2

theorem branchDensityCℂ_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    branchDensityCℂ F hF hΓ κ γ₀ p =
      (normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
          (branchMomentsℂ F hF hΓ κ γ₀ p).2)⁻¹ •
        kernelCℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 := by
  rfl

@[simp]
theorem branchDensityCℂ_coe (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (θ : ℝ) :
    branchDensityCℂ F hF hΓ κ γ₀ p (θ : AddCircle (2 * π)) =
      (normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
          (branchMomentsℂ F hF hΓ κ γ₀ p).2)⁻¹ *
        kernelℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 (θ : ℂ) := by
  rw [branchDensityCℂ_def, ContinuousMap.smul_apply, smul_eq_mul, kernelCℂ_coe]

theorem analyticAt_branchDensityCℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (branchDensityCℂ F hF hΓ κ γ₀) (0, (γ₀ : ℂ)) := by
  let pairMap : ℂ × ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun p ↦ (p, branchMomentsℂ F hF hΓ κ γ₀ p)
  have hpair_an : AnalyticAt ℂ pairMap (0, (γ₀ : ℂ)) :=
    analyticAt_id.prod (branchMomentsℂ_analyticAt hF hΓ κ γ₀)
  have hZ_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
      normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
        (branchMomentsℂ F hF hΓ κ γ₀ p).2) (0, (γ₀ : ℂ)) :=
    (analyticAt_normZℂ F Γ κ (pairMap (0, (γ₀ : ℂ)))).comp hpair_an
  have hZ_ne : normZℂ F Γ κ (0 : ℂ) (γ₀ : ℂ)
      (branchMomentsℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ))).1
      (branchMomentsℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ))).2 ≠ 0 := by
    rw [branchMomentsℂ_zero]
    exact normZℂ_zero_ne_zero F Γ κ γ₀
  have hK_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
      kernelCℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
        (branchMomentsℂ F hF hΓ κ γ₀ p).2) (0, (γ₀ : ℂ)) :=
    (analyticAt_kernelCℂ F Γ κ (pairMap (0, (γ₀ : ℂ)))).comp hpair_an
  exact (hZ_an.inv hZ_ne).smul hK_an

private theorem branchNormZ_eventually_ne_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0, (γ₀ : ℂ)),
      normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
        (branchMomentsℂ F hF hΓ κ γ₀ p).2 ≠ 0 := by
  let pairMap : ℂ × ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun p ↦ (p, branchMomentsℂ F hF hΓ κ γ₀ p)
  have hcont : ContinuousAt (fun p : ℂ × ℂ ↦
      normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
        (branchMomentsℂ F hF hΓ κ γ₀ p).2) (0, (γ₀ : ℂ)) :=
    ((analyticAt_normZℂ F Γ κ (pairMap (0, (γ₀ : ℂ)))).comp
      (analyticAt_id.prod (branchMomentsℂ_analyticAt hF hΓ κ γ₀))).continuousAt
  refine hcont.eventually_ne ?_
  rw [branchMomentsℂ_zero]
  exact normZℂ_zero_ne_zero F Γ κ γ₀

theorem branchDensityCℂ_ofReal {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), ∀ θ : AddCircle (2 * π),
      branchDensityCℂ F hF hΓ κ γ₀ ((p.1 : ℂ), (p.2 : ℂ)) θ =
        (branchDensity F hF hΓ κ γ₀ p.1 p.2 θ : ℂ) := by
  filter_upwards [branchMoments_real hF hΓ κ γ₀] with p hreal θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [branchDensityCℂ_coe, branchDensity_coe, hreal, normZℂ_ofReal, kernelℂ_ofReal,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]

theorem branchDensityCℂ_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ in 𝓝 (γ₀ : ℂ),
      branchDensityCℂ F hF hΓ κ γ₀ (0, γ) =
        ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹) := by
  filter_upwards [branchMomentsℂ_zero_h hF hΓ κ γ₀] with γ h0
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [branchDensityCℂ_coe, h0, ContinuousMap.const_apply, normZℂ_zero]
  have hker : kernelℂ F Γ κ 0 γ 0 0 (x : ℂ) = ((baseExpIntegral F Γ : ℝ) : ℂ) := by
    rw [kernelℂ_def, calIℂ_def]
    have hex0 : -((Γ⁻¹ : ℝ) : ℂ) * (-(0 : ℂ) * Complex.cos (x : ℂ) -
        γ * (κ : ℂ) * ((0 : ℂ) * Complex.cos (x : ℂ) + (0 : ℂ) * Complex.sin (x : ℂ))) = 0 := by
      ring
    rw [hex0, Complex.exp_zero, one_mul, baseExpIntegral_def, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have he : -((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ) + 0 * Complex.cos ((t : ℂ) + (x : ℂ)) +
        γ * (κ : ℂ) * (0 * Complex.cos ((t : ℂ) + (x : ℂ)) +
          0 * Complex.sin ((t : ℂ) + (x : ℂ)))) = ((-Γ⁻¹ * F * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [he, Complex.ofReal_exp]
  rw [hker]
  have hI : ((baseExpIntegral F Γ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (baseExpIntegral_pos F Γ).ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hI, hpi]

theorem branchDensityCℂ_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∀ θ : AddCircle (2 * π),
      branchDensityCℂ F hF hΓ κ γ₀ (-p.1, p.2) θ =
        branchDensityCℂ F hF hΓ κ γ₀ p (θ + (π : AddCircle (2 * π))) := by
  filter_upwards [branchMomentsℂ_neg_h hF hΓ κ γ₀] with p hneg θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_add, branchDensityCℂ_coe, branchDensityCℂ_coe, hneg]
  simp only [Prod.fst_neg, Prod.snd_neg, normZℂ_neg]
  push_cast
  have hk := kernelℂ_neg_add_pi F Γ κ (-p.1) p.2
    (-(branchMomentsℂ F hF hΓ κ γ₀ p).1) (-(branchMomentsℂ F hF hΓ κ γ₀ p).2) (x : ℂ)
  simp only [neg_neg] at hk
  rw [← hk]

theorem branchDensityCℂ_star {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∀ θ : AddCircle (2 * π),
      branchDensityCℂ F hF hΓ κ γ₀ (star p) θ =
        star (branchDensityCℂ F hF hΓ κ γ₀ p θ) := by
  filter_upwards [branchMomentsℂ_star hF hΓ κ γ₀] with p hst θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [branchDensityCℂ_coe, branchDensityCℂ_coe, hst]
  simp only [Prod.fst_star, Prod.snd_star, normZℂ_conj]
  rw [RCLike.star_def, map_mul, map_inv₀, ← RCLike.star_def]
  congr 1
  simpa only [RCLike.star_def, Complex.conj_ofReal] using
    kernelℂ_conj F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
      (branchMomentsℂ F hF hΓ κ γ₀ p).2 (x : ℂ)

private def fourierCoeffCLM (n : ℤ) : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
  (CircleSobolev.coeffCLM n).comp (CircleSobolev.ofContinuousMap (2 * π))

private theorem fourierCoeffCLM_apply (n : ℤ) (f : C(AddCircle (2 * π), ℂ)) :
    fourierCoeffCLM n f = fourierCoeff f n :=
  (CircleSobolev.coeffCLM_apply n _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f n)

private theorem eq_of_forall_fourierCoeff_eq {f g : C(AddCircle (2 * π), ℂ)}
    (h : ∀ n : ℤ, fourierCoeff f n = fourierCoeff g n) : f = g := by
  have hf : Integrable f AddCircle.haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g AddCircle.haarAddCircle :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ContinuousMap.coe_injective
    ((f.continuous.ae_eq_iff_eq AddCircle.haarAddCircle g.continuous).mp
      (hf.ae_eq_of_forall_fourierCoeff_eq hg h))

private theorem fourierCoeff_fourier_two_pi (m n : ℤ) :
    fourierCoeff (fourier (T := 2 * π) m) n = if n = m then 1 else 0 := by
  have h1 := CircleSobolev.fourierCoeff_toContinuousMap (T := 2 * π)
    (show (1 : ℝ) / 2 < 1 by norm_num) (CircleSobolev.single (s := 1) m (1 : ℂ)) n
  have h2 := CircleSobolev.toContinuousMap_single (T := 2 * π)
    (show (1 : ℝ) / 2 < 1 by norm_num) m (1 : ℂ)
  have h3 : fourier (T := 2 * π) m • ContinuousMap.const (AddCircle (2 * π)) (1 : ℂ) =
      fourier (T := 2 * π) m := by
    ext x; simp
  rw [h2, h3, CircleSobolev.coeff_single, Pi.single_apply] at h1
  exact h1

private theorem fourierCoeff_const_two_pi (c : ℂ) (n : ℤ) :
    fourierCoeff (ContinuousMap.const (AddCircle (2 * π)) c) n = if n = 0 then c else 0 := by
  have hc : ContinuousMap.const (AddCircle (2 * π)) c = c • fourier (T := 2 * π) 0 := by
    ext x; simp
  rw [hc, ← fourierCoeffCLM_apply, map_smul, fourierCoeffCLM_apply,
    fourierCoeff_fourier_two_pi, smul_eq_mul]
  split_ifs <;> ring

private theorem circleCosℂ_one_eq_fourier :
    circleCosℂ 1 = (2⁻¹ : ℂ) • fourier (T := 2 * π) 1 + (2⁻¹ : ℂ) • fourier (T := 2 * π) (-1) := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    fourier_two_pi_eq 1, fourier_two_pi_eq (-1), circleCosℂ_apply, circleCos_coe, circleSin_coe,
    Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem circleSinℂ_one_eq_fourier :
    circleSinℂ 1 =
      ((2 * Complex.I)⁻¹ : ℂ) • fourier (T := 2 * π) 1 -
        ((2 * Complex.I)⁻¹ : ℂ) • fourier (T := 2 * π) (-1) := by
  ext θ
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    circleSinℂ_apply, circleSin_one_eq_fourier]
  simp only [smul_eq_mul]
  ring

private theorem fourierCoeff_circleCosℂ_one (n : ℤ) :
    fourierCoeff (circleCosℂ 1) n =
      if n = 1 then (2⁻¹ : ℂ) else if n = -1 then (2⁻¹ : ℂ) else 0 := by
  rw [circleCosℂ_one_eq_fourier, ← fourierCoeffCLM_apply, map_add, map_smul, map_smul,
    fourierCoeffCLM_apply, fourierCoeffCLM_apply, fourierCoeff_fourier_two_pi,
    fourierCoeff_fourier_two_pi]
  simp only [smul_eq_mul]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp
    · simp [hn1, hnn1]

private theorem fourierCoeff_circleSinℂ_one (n : ℤ) :
    fourierCoeff (circleSinℂ 1) n =
      if n = 1 then (2 * Complex.I)⁻¹ else if n = -1 then -(2 * Complex.I)⁻¹ else 0 := by
  rw [circleSinℂ_one_eq_fourier, ← fourierCoeffCLM_apply, map_sub, map_smul, map_smul,
    fourierCoeffCLM_apply, fourierCoeffCLM_apply, fourierCoeff_fourier_two_pi,
    fourierCoeff_fourier_two_pi]
  simp only [smul_eq_mul]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp
    · simp [hn1, hnn1]

private theorem branchRho1C_eq_fourier (F Γ κ γ : ℝ) :
    branchRho1C F Γ κ γ =
      branchC1 F Γ κ γ • fourier (T := 2 * π) 1 +
        branchCNeg1 F Γ κ γ • fourier (T := 2 * π) (-1) := by
  ext θ
  simpa [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] using
    branchRho1_complex_fourier F Γ κ γ θ

theorem fourierCoeff_branchRho1C (F Γ κ γ : ℝ) (n : ℤ) :
    fourierCoeff (branchRho1C F Γ κ γ) n =
      if n = 1 then branchC1 F Γ κ γ else if n = -1 then branchCNeg1 F Γ κ γ else 0 := by
  rw [branchRho1C_eq_fourier, ← fourierCoeffCLM_apply, map_add, map_smul, map_smul,
    fourierCoeffCLM_apply, fourierCoeffCLM_apply, fourierCoeff_fourier_two_pi,
    fourierCoeff_fourier_two_pi]
  simp only [smul_eq_mul]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp
    · simp [hn1, hnn1]

theorem branchDensityCℂ_fourierCoeff_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) 0 = (2 * π : ℂ)⁻¹ := by
  filter_upwards [branchNormZ_eventually_ne_zero hF hΓ κ γ₀] with p hZ
  rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add]
  simp only [neg_zero, fourier_zero, one_smul, branchDensityCℂ_coe,
    intervalIntegral.integral_const_mul, ← normZℂ_def, Complex.real_smul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hZ, hpi]

/-- Complexified stationary branch drift `b_{h, γ}(θ) = F - h sin θ - γ κ (r_c sin θ - r_s cos θ)`
in `C(AddCircle (2 * π), ℂ)`. -/
def branchDriftCℂ (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    C(AddCircle (2 * π), ℂ) :=
  let m := branchMomentsℂ F hF hΓ κ γ₀ p
  ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) - p.1 • circleSinℂ 1 -
    (p.2 * (κ : ℂ)) • (m.1 • circleSinℂ 1 - m.2 • circleCosℂ 1)

theorem branchDriftCℂ_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    branchDriftCℂ F hF hΓ κ γ₀ p =
      ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) - p.1 • circleSinℂ 1 -
        (p.2 * (κ : ℂ)) • ((branchMomentsℂ F hF hΓ κ γ₀ p).1 • circleSinℂ 1 -
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 • circleCosℂ 1) := by
  rfl

/-- Angular derivative `∂_θ b_{h, γ}(θ) = -h cos θ - γ κ (r_c cos θ + r_s sin θ)` in
`C(AddCircle (2 * π), ℂ)`. -/
def branchDriftDerivCℂ (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    C(AddCircle (2 * π), ℂ) :=
  let m := branchMomentsℂ F hF hΓ κ γ₀ p
  (-p.1) • circleCosℂ 1 - (p.2 * (κ : ℂ)) • (m.1 • circleCosℂ 1 + m.2 • circleSinℂ 1)

theorem branchDriftDerivCℂ_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) :
    branchDriftDerivCℂ F hF hΓ κ γ₀ p =
      (-p.1) • circleCosℂ 1 -
        (p.2 * (κ : ℂ)) • ((branchMomentsℂ F hF hΓ κ γ₀ p).1 • circleCosℂ 1 +
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 • circleSinℂ 1) := by
  rfl

/-- Angular derivative `∂_θ ρ_{h, γ} ∈ C(AddCircle (2 * π), ℂ)` of `branchDensityCℂ` via the
exact first-order Fokker–Planck flux identity. -/
def branchDensityDerivCℂ (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    C(AddCircle (2 * π), ℂ) :=
  let m := branchMomentsℂ F hF hΓ κ γ₀ p
  ((Γ⁻¹ : ℝ) : ℂ) • (branchDriftCℂ F hF hΓ κ γ₀ p * branchDensityCℂ F hF hΓ κ γ₀ p) +
    ((normZℂ F Γ κ p.1 p.2 m.1 m.2)⁻¹ *
      (Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1)) •
      (1 : C(AddCircle (2 * π), ℂ))

theorem branchDensityDerivCℂ_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) :
    branchDensityDerivCℂ F hF hΓ κ γ₀ p =
      ((Γ⁻¹ : ℝ) : ℂ) • (branchDriftCℂ F hF hΓ κ γ₀ p * branchDensityCℂ F hF hΓ κ γ₀ p) +
        ((normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
            (branchMomentsℂ F hF hΓ κ γ₀ p).2)⁻¹ *
          (Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1)) •
          (1 : C(AddCircle (2 * π), ℂ)) := by
  rfl

theorem analyticAt_branchDriftCℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (branchDriftCℂ F hF hΓ κ γ₀) (0, (γ₀ : ℂ)) := by
  have hm := branchMomentsℂ_analyticAt hF hΓ κ γ₀
  have hrc : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ p).1) (0, (γ₀ : ℂ)) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hm
  have hrs : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ p).2) (0, (γ₀ : ℂ)) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hm
  have hp1 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1) (0, (γ₀ : ℂ)) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hp2 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2) (0, (γ₀ : ℂ)) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  exact ((analyticAt_const (v := ContinuousMap.const (AddCircle (2 * π)) (F : ℂ))).sub
    (hp1.smul (analyticAt_const (v := circleSinℂ 1)))).sub
    ((hp2.mul (analyticAt_const (v := (κ : ℂ)))).smul
      ((hrc.smul (analyticAt_const (v := circleSinℂ 1))).sub
        (hrs.smul (analyticAt_const (v := circleCosℂ 1)))))

theorem analyticAt_branchDriftDerivCℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (branchDriftDerivCℂ F hF hΓ κ γ₀) (0, (γ₀ : ℂ)) := by
  have hm := branchMomentsℂ_analyticAt hF hΓ κ γ₀
  have hrc : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ p).1) (0, (γ₀ : ℂ)) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hm
  have hrs : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ p).2) (0, (γ₀ : ℂ)) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hm
  have hp1 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1) (0, (γ₀ : ℂ)) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hp2 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2) (0, (γ₀ : ℂ)) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  exact (hp1.neg.smul (analyticAt_const (v := circleCosℂ 1))).sub
    ((hp2.mul (analyticAt_const (v := (κ : ℂ)))).smul
      ((hrc.smul (analyticAt_const (v := circleCosℂ 1))).add
        (hrs.smul (analyticAt_const (v := circleSinℂ 1)))))

theorem analyticAt_branchDensityDerivCℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (branchDensityDerivCℂ F hF hΓ κ γ₀) (0, (γ₀ : ℂ)) := by
  let E := C(AddCircle (2 * π), ℂ)
  let pairMap : ℂ × ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun p ↦ (p, branchMomentsℂ F hF hΓ κ γ₀ p)
  have hZ_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
      normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
        (branchMomentsℂ F hF hΓ κ γ₀ p).2) (0, (γ₀ : ℂ)) :=
    (analyticAt_normZℂ F Γ κ (pairMap (0, (γ₀ : ℂ)))).comp
      (analyticAt_id.prod (branchMomentsℂ_analyticAt hF hΓ κ γ₀))
  have hZ_ne : normZℂ F Γ κ (0 : ℂ) (γ₀ : ℂ)
      (branchMomentsℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ))).1
      (branchMomentsℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ))).2 ≠ 0 := by
    rw [branchMomentsℂ_zero]
    exact normZℂ_zero_ne_zero F Γ κ γ₀
  have hmul := (ContinuousLinearMap.mul ℂ E).analyticAt_bilinear
    (branchDriftCℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ)), branchDensityCℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ)))
  have hprod : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
      branchDriftCℂ F hF hΓ κ γ₀ p * branchDensityCℂ F hF hΓ κ γ₀ p) (0, (γ₀ : ℂ)) :=
    hmul.comp_of_eq ((analyticAt_branchDriftCℂ hF hΓ κ γ₀).prod
      (analyticAt_branchDensityCℂ hF hΓ κ γ₀)) rfl
  exact ((analyticAt_const (v := ((Γ⁻¹ : ℝ) : ℂ))).smul hprod).add
    (((hZ_an.inv hZ_ne).mul
      (analyticAt_const (v := Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1))).smul
      (analyticAt_const (v := (1 : E))))

private theorem hasDerivAt_kernelℂ_theta (F Γ κ : ℝ) (h γ rc rs : ℂ) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ kernelℂ F Γ κ h γ rc rs (φ : ℂ))
      (((Γ⁻¹ : ℝ) : ℂ) *
          ((F : ℂ) - h * Complex.sin (θ : ℂ) -
            γ * (κ : ℂ) * (rc * Complex.sin (θ : ℂ) - rs * Complex.cos (θ : ℂ))) *
          kernelℂ F Γ κ h γ rc rs (θ : ℂ) +
        (Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1)) θ := by
  let W : ℝ → ℂ := fun φ ↦
    ((Γ⁻¹ : ℝ) : ℂ) * (-(F : ℂ) * (φ : ℂ) - h * Complex.cos (φ : ℂ) -
      γ * (κ : ℂ) * (rc * Complex.cos (φ : ℂ) + rs * Complex.sin (φ : ℂ)))
  let b : ℝ → ℂ := fun φ ↦
    (F : ℂ) - h * Complex.sin (φ : ℂ) -
      γ * (κ : ℂ) * (rc * Complex.sin (φ : ℂ) - rs * Complex.cos (φ : ℂ))
  have hker_eq : ∀ φ : ℝ, kernelℂ F Γ κ h γ rc rs (φ : ℂ) =
      Complex.exp (-W φ) * ∫ u in φ..(φ + 2 * π), Complex.exp (W u) := fun φ ↦ by
    rw [kernelℂ_def, calIℂ_def]
    have hsh := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ Complex.exp (W u)) φ
      (a := 0) (b := 2 * π)
    rw [zero_add, add_comm (2 * π) φ] at hsh
    rw [← hsh]
    have hcongr : (∫ t in (0 : ℝ)..(2 * π),
        Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ) + h * Complex.cos ((t : ℂ) + (φ : ℂ)) +
          γ * (κ : ℂ) * (rc * Complex.cos ((t : ℂ) + (φ : ℂ)) +
            rs * Complex.sin ((t : ℂ) + (φ : ℂ)))))) =
        Complex.exp (((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (φ : ℂ)) *
          ∫ t in (0 : ℝ)..(2 * π), Complex.exp (W (t + φ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [W]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcongr, ← mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only [W]; ring
  have hcos_der : ∀ φ : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.cos (x : ℂ)) (-Complex.sin (φ : ℂ)) φ :=
    fun φ ↦ ((Complex.hasDerivAt_cos (φ : ℂ)).comp φ Complex.ofRealCLM.hasDerivAt).congr_deriv
      (by simp)
  have hsin_der : ∀ φ : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.sin (x : ℂ)) (Complex.cos (φ : ℂ)) φ :=
    fun φ ↦ ((Complex.hasDerivAt_sin (φ : ℂ)).comp φ Complex.ofRealCLM.hasDerivAt).congr_deriv
      (by simp)
  have hW_der : ∀ φ : ℝ, HasDerivAt W (-((Γ⁻¹ : ℝ) : ℂ) * b φ) φ := fun φ ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 φ := (hasDerivAt_id' φ).ofReal_comp
    exact (((((hid.const_mul (-(F : ℂ))).sub ((hcos_der φ).const_mul h)).sub
      (((hcos_der φ).const_mul rc).add ((hsin_der φ).const_mul rs) |>.const_mul
        (γ * (κ : ℂ)))).const_mul ((Γ⁻¹ : ℝ) : ℂ))).congr_deriv (by dsimp only [b]; ring)
  have hexpW_cont : Continuous (fun u : ℝ ↦ Complex.exp (W u)) := by
    refine Complex.continuous_exp.comp ?_
    exact continuous_iff_continuousAt.mpr fun φ ↦ (hW_der φ).continuousAt
  have hint_der : HasDerivAt (fun φ : ℝ ↦ ∫ u in φ..(φ + 2 * π), Complex.exp (W u))
      (Complex.exp (W (θ + 2 * π)) - Complex.exp (W θ)) θ := by
    have hsplit : ∀ φ : ℝ, (∫ u in φ..(φ + 2 * π), Complex.exp (W u)) =
        (∫ u in (0 : ℝ)..(φ + 2 * π), Complex.exp (W u)) -
          ∫ u in (0 : ℝ)..φ, Complex.exp (W u) := fun φ ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hexpW_cont.intervalIntegrable 0 φ) (hexpW_cont.intervalIntegrable φ (φ + 2 * π)))
    have hd1 : HasDerivAt (fun φ : ℝ ↦ ∫ u in (0 : ℝ)..(φ + 2 * π), Complex.exp (W u))
        (Complex.exp (W (θ + 2 * π))) θ := by
      have hr := intervalIntegral.integral_hasDerivAt_right
        (hexpW_cont.intervalIntegrable 0 (θ + 2 * π))
        (hexpW_cont.stronglyMeasurableAtFilter _ _) hexpW_cont.continuousAt
      exact (HasDerivAt.scomp θ hr ((hasDerivAt_id' θ).add_const (2 * π))).congr_deriv
        (by rw [one_smul])
    have hd2 : HasDerivAt (fun φ : ℝ ↦ ∫ u in (0 : ℝ)..φ, Complex.exp (W u))
        (Complex.exp (W θ)) θ :=
      intervalIntegral.integral_hasDerivAt_right (hexpW_cont.intervalIntegrable 0 θ)
        (hexpW_cont.stronglyMeasurableAtFilter _ _) hexpW_cont.continuousAt
    exact (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hexp_neg_der : HasDerivAt (fun φ : ℝ ↦ Complex.exp (-W φ))
      (Complex.exp (-W θ) * (((Γ⁻¹ : ℝ) : ℂ) * b θ)) θ := by
    have hn : HasDerivAt (fun φ : ℝ ↦ -W φ) (((Γ⁻¹ : ℝ) : ℂ) * b θ) θ :=
      (hW_der θ).neg.congr_deriv (by ring)
    exact hn.cexp
  have hW_per : W (θ + 2 * π) = W θ - ((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π) := by
    dsimp only [W]
    have h2pi : ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + 2 * π := by push_cast; ring
    have hc : Complex.cos ((θ : ℂ) + 2 * π) = Complex.cos (θ : ℂ) := by
      simpa using Complex.cos_add_int_mul_two_pi (θ : ℂ) 1
    have hs : Complex.sin ((θ : ℂ) + 2 * π) = Complex.sin (θ : ℂ) := by
      simpa using Complex.sin_add_int_mul_two_pi (θ : ℂ) 1
    rw [h2pi, hc, hs]; ring
  refine (hexp_neg_der.mul hint_der).congr_of_eventuallyEq
    (Eventually.of_forall hker_eq) |>.congr_deriv ?_
  have hexp_sub : Complex.exp (-W θ) * (Complex.exp (W (θ + 2 * π)) - Complex.exp (W θ)) =
      Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1 := by
    rw [hW_per, mul_sub, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    congr 2; ring
  rw [hexp_sub, hker_eq θ]
  dsimp only [b]; ring

theorem hasDerivAt_branchDriftCℂ_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ branchDriftCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π)))
      (branchDriftDerivCℂ F hF hΓ κ γ₀ p (θ : AddCircle (2 * π))) θ := by
  have hcos_der : HasDerivAt (fun x : ℝ ↦ Complex.cos (x : ℂ)) (-Complex.sin (θ : ℂ)) θ :=
    ((Complex.hasDerivAt_cos (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
  have hsin_der : HasDerivAt (fun x : ℝ ↦ Complex.sin (x : ℂ)) (Complex.cos (θ : ℂ)) θ :=
    ((Complex.hasDerivAt_sin (θ : ℂ)).comp θ Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
  have hfun : (fun φ : ℝ ↦ branchDriftCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ (F : ℂ) - p.1 * Complex.sin (φ : ℂ) -
        (p.2 * (κ : ℂ)) * ((branchMomentsℂ F hF hΓ κ γ₀ p).1 * Complex.sin (φ : ℂ) -
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 * Complex.cos (φ : ℂ)) := by
    ext φ
    rw [branchDriftCℂ_def]
    simp
  rw [hfun, branchDriftDerivCℂ_def]
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, circleCosℂ_coe, circleSinℂ_coe, Int.cast_one, one_mul]
  exact (((hasDerivAt_const θ (F : ℂ)).sub (hsin_der.const_mul p.1)).sub
    (((hsin_der.const_mul (branchMomentsℂ F hF hΓ κ γ₀ p).1).sub
      (hcos_der.const_mul (branchMomentsℂ F hF hΓ κ γ₀ p).2)).const_mul
      (p.2 * (κ : ℂ)))).congr_deriv (by ring)

theorem hasDerivAt_branchDensityCℂ_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ branchDensityCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π)))
      (branchDensityDerivCℂ F hF hΓ κ γ₀ p (θ : AddCircle (2 * π))) θ := by
  let m := branchMomentsℂ F hF hΓ κ γ₀ p
  let Z := normZℂ F Γ κ p.1 p.2 m.1 m.2
  have hfun : (fun φ : ℝ ↦ branchDensityCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ Z⁻¹ * kernelℂ F Γ κ p.1 p.2 m.1 m.2 (φ : ℂ) :=
    funext (branchDensityCℂ_coe F hF hΓ κ γ₀ p)
  rw [hfun, branchDensityDerivCℂ_def]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    ContinuousMap.one_apply, smul_eq_mul, branchDensityCℂ_coe, branchDriftCℂ_def,
    ContinuousMap.sub_apply, ContinuousMap.const_apply, circleSinℂ_coe, circleCosℂ_coe,
    Int.cast_one, one_mul]
  exact ((hasDerivAt_kernelℂ_theta F Γ κ p.1 p.2 m.1 m.2 θ).const_mul Z⁻¹).congr_deriv (by
    dsimp only [Z, m]; ring)

theorem branchDensityCℂ_deriv_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      HasDerivAt (fun h : ℂ ↦ branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
        (branchRho1C F Γ κ γ) 0 := by
  let E := C(AddCircle (2 * π), ℂ)
  have han_ρ := (analyticAt_branchDensityCℂ hF hΓ κ γ₀).eventually_analyticAt
  have han_ρ' := (analyticAt_branchDensityDerivCℂ hF hΓ κ γ₀).eventually_analyticAt
  have han_b := (analyticAt_branchDriftCℂ hF hΓ κ γ₀).eventually_analyticAt
  have hZ_ne := (branchNormZ_eventually_ne_zero hF hΓ κ γ₀).eventually_nhds
  have hfc0 := (branchDensityCℂ_fourierCoeff_zero hF hΓ κ γ₀).eventually_nhds
  have h0h := branchDensityCℂ_zero_h hF hΓ κ γ₀
  have h0m := branchMomentsℂ_zero_h hF hΓ κ γ₀
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  have hmap_c : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  filter_upwards [hasDerivAt_branchMomentsℂ_h hF hΓ κ γ₀,
    hmap.eventually han_ρ, hmap.eventually han_ρ', hmap.eventually han_b,
    hmap.eventually hZ_ne, hmap.eventually hfc0,
    hmap_c.eventually h0h, hmap_c.eventually h0m]
    with γ hmom_der hρ_an hρ'_an hb_an hZγ hfc0γ hρ0 hm0
  let ρ : ℂ → E := fun h ↦ branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))
  let ρ' : ℂ → E := fun h ↦ branchDensityDerivCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))
  let b : ℂ → E := fun h ↦ branchDriftCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))
  let slice : ℂ → ℂ × ℂ := fun h ↦ (h, (γ : ℂ))
  have hsl : HasDerivAt slice (1, 0) 0 :=
    (HasFDerivAt.hasDerivAt ((hasDerivAt_id' (0 : ℂ)).hasFDerivAt.prodMk
      (hasDerivAt_const (0 : ℂ) (γ : ℂ)).hasFDerivAt)).congr_deriv (by ext <;> simp)
  have hρ_diff : DifferentiableAt ℂ ρ 0 := by
    change DifferentiableAt ℂ (branchDensityCℂ F hF hΓ κ γ₀ ∘ slice) 0
    exact hρ_an.differentiableAt.comp (0 : ℂ) hsl.differentiableAt
  let cand : E := deriv ρ 0
  have hρ_der : HasDerivAt ρ cand 0 := hρ_diff.hasDerivAt
  suffices hcand : cand = branchRho1C F Γ κ γ by rwa [← hcand]
  refine eq_of_forall_fourierCoeff_eq fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hconst0 : ∀ᶠ h : ℂ in 𝓝 0, fourierCoeffCLM 0 (ρ h) = (2 * π : ℂ)⁻¹ := by
      filter_upwards [hsl.continuousAt.tendsto.eventually hfc0γ] with h hh
      simpa only [fourierCoeffCLM_apply] using hh
    have hd1 : HasDerivAt (fun h : ℂ ↦ fourierCoeffCLM 0 (ρ h)) (fourierCoeffCLM 0 cand) 0 :=
      (fourierCoeffCLM 0).hasFDerivAt.comp_hasDerivAt 0 hρ_der
    have hd2 : HasDerivAt (fun h : ℂ ↦ fourierCoeffCLM 0 (ρ h)) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (2 * π : ℂ)⁻¹).congr_of_eventuallyEq hconst0
    rw [← fourierCoeffCLM_apply, hd1.unique hd2, fourierCoeff_branchRho1C]
    simp
  · let b1 : E := -circleSinℂ 1 - ((γ : ℂ) * (κ : ℂ)) •
      ((branchMoments1ℂ F Γ κ (γ : ℂ)).1 • circleSinℂ 1 -
        (branchMoments1ℂ F Γ κ (γ : ℂ)).2 • circleCosℂ 1)
    have hb_der : HasDerivAt b b1 0 := by
      have hrc1 : HasDerivAt (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).1)
          (branchMoments1ℂ F Γ κ (γ : ℂ)).1 0 :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hmom_der
      have hrs1 : HasDerivAt (fun h : ℂ ↦ (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).2)
          (branchMoments1ℂ F Γ κ (γ : ℂ)).2 0 :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hmom_der
      have hd := ((hasDerivAt_const (0 : ℂ)
          (ContinuousMap.const (AddCircle (2 * π)) (F : ℂ))).sub
        ((hasDerivAt_id' (0 : ℂ)).smul_const (circleSinℂ 1))).sub
        (((hrc1.smul_const (circleSinℂ 1)).sub (hrs1.smul_const (circleCosℂ 1))).const_smul
          ((γ : ℂ) * (κ : ℂ)))
      exact hd.congr_of_eventuallyEq
        (Eventually.of_forall fun h ↦ (branchDriftCℂ_def _ _ _ _ _ _).symm)
        |>.congr_deriv (by dsimp only [b1]; simp [sub_eq_add_neg])
    have hb0 : b 0 = ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) := by
      change branchDriftCℂ F hF hΓ κ γ₀ (0, (γ : ℂ)) = _
      rw [branchDriftCℂ_def, hm0]
      ext θ; simp
    have hρ0' : ρ 0 = ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹) := hρ0
    have hprod_der : HasDerivAt (fun h : ℂ ↦ b h * ρ h) (b1 * ρ 0 + b 0 * cand) 0 := by
      have hm1 : HasDerivAt (fun h : ℂ ↦ ContinuousLinearMap.mul ℂ E (b h))
          (ContinuousLinearMap.mul ℂ E b1) 0 :=
        (ContinuousLinearMap.mul ℂ E).hasFDerivAt.comp_hasDerivAt 0 hb_der
      simpa only [ContinuousLinearMap.mul_apply'] using hm1.clm_apply hρ_der
    let zInv : ℂ → ℂ := fun h ↦
      (normZℂ F Γ κ h (γ : ℂ) (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).1
        (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).2)⁻¹ *
        (Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1)
    have hzInv_diff : DifferentiableAt ℂ zInv 0 := by
      have hZ0 : normZℂ F Γ κ (0 : ℂ) (γ : ℂ)
          (branchMomentsℂ F hF hΓ κ γ₀ (0, (γ : ℂ))).1
          (branchMomentsℂ F hF hΓ κ γ₀ (0, (γ : ℂ))).2 ≠ 0 := by
        rw [hm0]; exact normZℂ_zero_ne_zero F Γ κ (γ : ℂ)
      have hZ_diff : DifferentiableAt ℂ (fun h : ℂ ↦
          normZℂ F Γ κ h (γ : ℂ) (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).1
            (branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ))).2) 0 := by
        change DifferentiableAt ℂ ((fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦
          normZℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) ∘
          fun h : ℂ ↦ (slice h, branchMomentsℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))) 0
        exact (analyticAt_normZℂ F Γ κ (((0 : ℂ), (γ : ℂ)),
          branchMomentsℂ F hF hΓ κ γ₀ (0, (γ : ℂ)))).differentiableAt.comp (0 : ℂ)
          (hsl.differentiableAt.prodMk hmom_der.differentiableAt)
      exact (hZ_diff.inv hZ0).mul_const _
    let dρ'0 : E := ((Γ⁻¹ : ℝ) : ℂ) • (b1 * ρ 0 + b 0 * cand) +
      deriv zInv 0 • (1 : E)
    have hρ'_der : HasDerivAt ρ' dρ'0 0 :=
      (((hprod_der.const_smul ((Γ⁻¹ : ℝ) : ℂ)).add
        (hzInv_diff.hasDerivAt.smul_const (1 : E)))).congr_of_eventuallyEq
        (Eventually.of_forall fun h ↦ (branchDensityDerivCℂ_def F hF hΓ κ γ₀ (h, (γ : ℂ))).symm)
    have hfc_rel : ∀ h : ℂ, fourierCoeffCLM n (ρ' h) =
        (Complex.I * (n : ℂ)) * fourierCoeffCLM n (ρ h) := fun h ↦ by
      rw [fourierCoeffCLM_apply, fourierCoeffCLM_apply]
      have hf := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π)
        (hasDerivAt_branchDensityCℂ_theta F hF hΓ κ γ₀ (h, (γ : ℂ))) (ρ' h).continuous n
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hfac : 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = Complex.I * (n : ℂ) := by
        push_cast; field_simp [hpi]
      rw [hfac, smul_eq_mul] at hf
      exact hf
    have hdf1 : HasDerivAt (fun h : ℂ ↦ fourierCoeffCLM n (ρ' h))
        (fourierCoeffCLM n dρ'0) 0 :=
      (fourierCoeffCLM n).hasFDerivAt.comp_hasDerivAt 0 hρ'_der
    have hdf2 : HasDerivAt (fun h : ℂ ↦ fourierCoeffCLM n (ρ' h))
        ((Complex.I * (n : ℂ)) * fourierCoeffCLM n cand) 0 :=
      (((fourierCoeffCLM n).hasFDerivAt.comp_hasDerivAt 0 hρ_der).const_mul
        (Complex.I * (n : ℂ))).congr_of_eventuallyEq (Eventually.of_forall hfc_rel)
    have heq_fc : fourierCoeff dρ'0 n = (Complex.I * (n : ℂ)) * fourierCoeff cand n := by
      simpa only [fourierCoeffCLM_apply] using hdf1.unique hdf2
    have hmul_const_left (c : ℂ) (g : E) :
        ContinuousMap.const (AddCircle (2 * π)) c * g = c • g := by
      ext θ
      rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hmul_const_right (g : E) (c : ℂ) :
        g * ContinuousMap.const (AddCircle (2 * π)) c = c • g := by
      ext θ
      rw [ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul,
        mul_comm]
    have h1_eq : (1 : E) = ContinuousMap.const (AddCircle (2 * π)) 1 := rfl
    have hfc_dρ' : fourierCoeff dρ'0 n =
        ((Γ⁻¹ : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ * fourierCoeff b1 n + (F : ℂ) * fourierCoeff cand n) := by
      dsimp only [dρ'0]
      rw [hρ0', hb0, hmul_const_right, hmul_const_left, h1_eq,
        ← fourierCoeffCLM_apply, map_add, map_smul, map_add, map_smul, map_smul, map_smul,
        fourierCoeffCLM_apply, fourierCoeffCLM_apply, fourierCoeffCLM_apply,
        fourierCoeff_const_two_pi 1 n, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
      simp only [smul_eq_mul, mul_zero, add_zero]
    rw [hfc_dρ'] at heq_fc
    have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
    have hlin_cand : ((Γ : ℂ) * Complex.I * (n : ℂ) - (F : ℂ)) * fourierCoeff cand n =
        (2 * π : ℂ)⁻¹ * fourierCoeff b1 n := by
      have hm := congrArg ((Γ : ℂ) * ·) heq_fc
      push_cast at hm ⊢
      have hinv : (Γ : ℂ) * (Γ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hΓc
      linear_combination -hm +
        ((2 * π : ℂ)⁻¹ * fourierCoeff b1 n + (F : ℂ) * fourierCoeff cand n) * hinv
    have hcoef_ne : (Γ : ℂ) * Complex.I * (n : ℂ) - (F : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        mul_zero, zero_mul, sub_zero, zero_sub, Complex.zero_re] at hre
      exact hF (neg_eq_zero.mp hre)
    have hfc_b1 : fourierCoeff b1 n =
        -(fourierCoeff (circleSinℂ 1) n) - ((γ : ℂ) * (κ : ℂ)) *
          ((branchMoments1ℂ F Γ κ (γ : ℂ)).1 * fourierCoeff (circleSinℂ 1) n -
            (branchMoments1ℂ F Γ κ (γ : ℂ)).2 * fourierCoeff (circleCosℂ 1) n) := by
      dsimp only [b1]
      rw [← fourierCoeffCLM_apply, map_sub, map_neg, map_smul, map_sub, map_smul, map_smul,
        fourierCoeffCLM_apply, fourierCoeffCLM_apply]
      simp only [smul_eq_mul]
    have hlin_rho1 : ((Γ : ℂ) * Complex.I * (n : ℂ) - (F : ℂ)) *
        fourierCoeff (branchRho1C F Γ κ γ) n = (2 * π : ℂ)⁻¹ * fourierCoeff b1 n := by
      rw [fourierCoeff_branchRho1C, hfc_b1, fourierCoeff_circleSinℂ_one,
        fourierCoeff_circleCosℂ_one, branchMoments1ℂ_ofReal, cosMoment_branchRho1,
        sinMoment_branchRho1]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hden : (branchAlphaGen Γ κ γ : ℂ) ^ 2 + (F : ℂ) ^ 2 ≠ 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hγκ : (γ : ℂ) * (κ : ℂ) = 2 * ((branchAlphaGen Γ κ γ : ℂ) + (Γ : ℂ)) := by
        rw [branchAlphaGen_def]; push_cast; ring
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      rcases eq_or_ne n 1 with rfl | hn1
      · simp only [↓reduceIte, Int.cast_one, mul_one, branchC1_def, branchAGen_def,
          branchBGen_def]
        push_cast
        rw [hγκ]
        field_simp [hpi, hden, Complex.I_ne_zero]
        ring_nf
        rw [hI3, Complex.I_sq]
        ring
      · rcases eq_or_ne n (-1) with rfl | hnn1
        · simp only [hn1, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
            branchCNeg1_def, branchAGen_def, branchBGen_def]
          push_cast
          rw [hγκ]
          field_simp [hpi, hden, Complex.I_ne_zero]
          ring_nf
          rw [hI3, Complex.I_sq]
          ring
        · simp [hn1, hnn1]
    exact mul_left_cancel₀ hcoef_ne (hlin_cand.trans hlin_rho1.symm)

private theorem contDiffAt_taylor_two_banach_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {c : E} (hf : ContDiffAt ℝ (2 : ℕ) f 0)
    (hfd : HasDerivAt f c 0) :
    (fun h : ℝ ↦ f h - (f 0 + h • c)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
  obtain ⟨u, huo, h0u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp huo 0 h0u
  have hfb : ContDiffOn ℝ (2 : ℕ) f (Metric.ball (0 : ℝ) δ) := hfu.mono hball
  have hlo := (taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) hfb).isBigO
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at hlo
  simp only [sub_zero] at hlo
  have hpoly : ∀ h : ℝ, taylorWithinEval f 2 (Metric.ball (0 : ℝ) δ) 0 h =
      (f 0 + h • c) + ((2 : ℝ)⁻¹ * h ^ 2) • iteratedDeriv 2 f 0 := fun h ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have heq : ∀ k ≤ 2, iteratedDerivWithin k f (Metric.ball (0 : ℝ) δ) 0 =
        iteratedDeriv k f 0 := fun k hk ↦
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hf.of_le (mod_cast hk)) (Metric.mem_ball_self hδ)
    rw [heq 0 (by decide), heq 1 (by decide), heq 2 (by decide)]
    simp only [iteratedDeriv_zero, iteratedDeriv_one, hfd.deriv, sub_zero, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, inv_one, one_mul, one_smul]
    norm_num
  have h2 : (fun h : ℝ ↦ ((2 : ℝ)⁻¹ * h ^ 2) • iteratedDeriv 2 f 0) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ)⁻¹ * ‖iteratedDeriv 2 f 0‖)
      (Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (sq_nonneg h), Real.norm_of_nonneg (sq_nonneg h)]
    ring_nf
    rfl
  refine (hlo.add h2).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [hpoly h]
  abel

/-- `O(h²)` asymptotic expansion of the stationary branch `ρ_h = (2π)⁻¹ + h ρ₁ + O(h²)` in
`C(AddCircle (2 * π), ℝ)` (`eq:rho-h-expansion`). -/
theorem branchDensity_sub_linear_isBigO {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      (fun h : ℝ ↦
        branchDensity F hF hΓ κ γ₀ h γ -
          (ContinuousMap.const (AddCircle (2 * π)) uniformDensity +
            h • branchRho1 F Γ κ γ)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
  have han := (analyticAt_branchDensityCℂ hF hΓ κ γ₀).eventually_analyticAt
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 ((0 : ℂ), (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  have hmap_c : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (branchDensityCℂ_ofReal hF hΓ κ γ₀)
  filter_upwards [hmap.eventually han, hmap_c.eventually (branchDensityCℂ_zero_h hF hΓ κ γ₀),
    branchDensityCℂ_deriv_h_zero hF hΓ κ γ₀, Metric.ball_mem_nhds γ₀ hδ]
    with γ hanγ h0 hder hγ_ball
  let E := C(AddCircle (2 * π), ℂ)
  let gℂ : ℂ → E := fun h ↦ branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ))
  let g : ℝ → E := fun h ↦ gℂ (h : ℂ)
  have hgℂ_an : AnalyticAt ℂ gℂ 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have hg_cd : ContDiffAt ℝ (2 : ℕ) g 0 := by
    have hcd := ContDiffAt.comp (0 : ℝ) (f := ⇑Complex.ofRealCLM)
      ((hgℂ_an.contDiffAt (n := (2 : ℕ))).restrict_scalars ℝ)
      (Complex.ofRealCLM.contDiff.contDiffAt (x := (0 : ℝ)))
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hcd
  have hg_der : HasDerivAt g (branchRho1C F Γ κ γ) 0 := by
    have hfd := (HasFDerivAt.comp (0 : ℝ) (f := ⇑Complex.ofRealCLM)
      (hder.hasFDerivAt.restrictScalars ℝ)
      (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ)))).hasDerivAt
    exact hfd.congr_deriv (by simp)
  have hbigOℂ : (fun h : ℝ ↦ g h - (g 0 + h • branchRho1C F Γ κ γ)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 2 :=
    contDiffAt_taylor_two_banach_isBigO hg_cd hg_der
  have hle : ∀ᶠ h : ℝ in 𝓝 0,
      ‖branchDensity F hF hΓ κ γ₀ h γ -
          (ContinuousMap.const (AddCircle (2 * π)) uniformDensity +
            h • branchRho1 F Γ κ γ)‖ ≤
        ‖g h - (g 0 + h • branchRho1C F Γ κ γ)‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh_ball
    have hdist : dist (h, γ) (0, γ₀) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using hh_ball)
        (by simpa [Real.dist_eq] using hγ_ball)
    have hofReal := hball hdist
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun θ ↦ ?_
    have hre : (branchDensity F hF hΓ κ γ₀ h γ -
        (ContinuousMap.const (AddCircle (2 * π)) uniformDensity +
          h • branchRho1 F Γ κ γ)) θ =
        ((g h - (g 0 + h • branchRho1C F Γ κ γ)) θ).re := by
      change branchDensity F hF hΓ κ γ₀ h γ θ -
          (uniformDensity + h * branchRho1 F Γ κ γ θ) =
        (branchDensityCℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ)) θ -
          (branchDensityCℂ F hF hΓ κ γ₀ (0, (γ : ℂ)) θ +
            (h : ℂ) * branchRho1C F Γ κ γ θ)).re
      rw [hofReal θ, h0, ContinuousMap.const_apply, branchRho1C_apply]
      simp [uniformDensity_def]
    rw [Real.norm_eq_abs, hre]
    exact (Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ θ)
  exact (Asymptotics.IsBigO.of_bound 1 (by simpa only [one_mul] using hle)).trans hbigOℂ

/-! ### Part 2: Homogeneous alignment operator `I[·]` on `CircleSobolev` -/

/-- Homogeneous angular alignment operator `I[η](θ) = ∫_0^{2π} sin(θ - θ') η(θ') dθ'` on
`CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ` (`eq:I-on-en`). -/
def homogAlignOp (s t : ℝ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ :=
  (-Complex.I * π) • (CircleSobolev.single (s := t) 1).comp (CircleSobolev.coeffCLM 1) +
    (Complex.I * π) • (CircleSobolev.single (s := t) (-1)).comp (CircleSobolev.coeffCLM (-1))

theorem homogAlignOp_def (s t : ℝ) :
    homogAlignOp s t =
      (-Complex.I * π) • (CircleSobolev.single (s := t) 1).comp (CircleSobolev.coeffCLM 1) +
        (Complex.I * π) •
          (CircleSobolev.single (s := t) (-1)).comp (CircleSobolev.coeffCLM (-1)) := by
  rfl

@[simp]
theorem coeff_homogAlignOp (s t : ℝ) (η : CircleSobolev s ℂ) (n : ℤ) :
    (homogAlignOp s t η).coeff n =
      if n = 1 then (-Complex.I * π) * η.coeff 1
      else if n = -1 then (Complex.I * π) * η.coeff (-1) else 0 := by
  rw [homogAlignOp_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, CircleSobolev.coeff_add,
    CircleSobolev.coeff_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    CircleSobolev.coeff_single, CircleSobolev.coeffCLM_apply, Pi.single_apply]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp
    · simp [hn1, hnn1]

theorem homogAlignOp_single (s t : ℝ) (n : ℤ) (c : ℂ) :
    homogAlignOp s t (CircleSobolev.single n c) =
      if n = 1 then ((-Complex.I * π) * c) • CircleSobolev.single 1 1
      else if n = -1 then ((Complex.I * π) * c) • CircleSobolev.single (-1) 1 else 0 := by
  refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
  rw [coeff_homogAlignOp]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [↓reduceIte, CircleSobolev.coeff_smul, CircleSobolev.coeff_single, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · rcases eq_or_ne m (-1) with rfl | hmn1
      · simp
      · simp [hm1, hmn1]
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp only [hn1, ↓reduceIte, CircleSobolev.coeff_smul, CircleSobolev.coeff_single,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · rcases eq_or_ne m (-1) with rfl | hmn1
        · simp
        · simp [hm1, hmn1]
    · simp [hn1, hnn1, CircleSobolev.coeff_single]

@[simp]
theorem homogAlignOp_single_one (s t : ℝ) :
    homogAlignOp s t (CircleSobolev.single 1 1) = (-Complex.I * π) • CircleSobolev.single 1 1 := by
  rw [homogAlignOp_single]; simp

@[simp]
theorem homogAlignOp_single_neg_one (s t : ℝ) :
    homogAlignOp s t (CircleSobolev.single (-1) 1) =
      (Complex.I * π) • CircleSobolev.single (-1) 1 := by
  rw [homogAlignOp_single]; simp

theorem homogAlignOp_single_of_ne (s t : ℝ) {n : ℤ} (hn1 : n ≠ 1) (hnn1 : n ≠ -1) (c : ℂ) :
    homogAlignOp s t (CircleSobolev.single n c) = 0 := by
  rw [homogAlignOp_single, ite_eq_right_iff.mpr fun h ↦ (hn1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnn1 h).elim]

private theorem integral_volume_fourier_neg_mul (f : C(AddCircle (2 * π), ℂ)) (m : ℤ) :
    (∫ θ' : AddCircle (2 * π), fourier (T := 2 * π) (-m) θ' * f θ') =
      (2 * π : ℂ) * fourierCoeff f m := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, fourierCoeff_eq_intervalIntegral f m 0]
  simp only [zero_add, smul_eq_mul, Complex.real_smul, one_div]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

theorem toContinuousMap_homogAlignOp_ofContinuousMap {t : ℝ} (ht : 1 / 2 < t)
    (f : C(AddCircle (2 * π), ℂ)) (θ : AddCircle (2 * π)) :
    CircleSobolev.toContinuousMap (2 * π) ht
        (homogAlignOp 0 t (CircleSobolev.ofContinuousMap (2 * π) f)) θ =
      ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * f θ' := by
  have hsub : ∀ θ' : AddCircle (2 * π),
      (circleSin 1 (θ - θ') : ℂ) * f θ' =
        (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) * (fourier (T := 2 * π) (-1) θ' * f θ') -
          (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) *
            (fourier (T := 2 * π) 1 θ' * f θ') := fun θ' ↦ by
    rw [circleSin_one_eq_fourier (θ - θ')]
    have hf1 : ∀ n : ℤ, fourier (T := 2 * π) n (θ - θ') =
        fourier (T := 2 * π) n θ * fourier (T := 2 * π) (-n) θ' := fun n ↦ by
      induction θ using QuotientAddGroup.induction_on with | H x =>
      induction θ' using QuotientAddGroup.induction_on with | H y =>
      rw [← QuotientAddGroup.mk_sub, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply,
        fourier_two_pi_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hf1 1, hf1 (-1), neg_neg]
    ring
  simp_rw [hsub]
  have hint1 : Integrable (fun θ' : AddCircle (2 * π) ↦
      (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) *
        (fourier (T := 2 * π) (-1) θ' * f θ')) volume :=
    (((fourier (-1)).continuous.mul f.continuous).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun θ' : AddCircle (2 * π) ↦
      (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) *
        (fourier (T := 2 * π) 1 θ' * f θ')) volume :=
    (((fourier 1).continuous.mul f.continuous).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_volume_fourier_neg_mul f 1,
    show (fourier (T := 2 * π) 1 : AddCircle (2 * π) → ℂ) = fourier (T := 2 * π) (-(-1)) by
      rw [neg_neg],
    integral_volume_fourier_neg_mul f (-1)]
  rw [homogAlignOp_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
    CircleSobolev.toContinuousMap_single, CircleSobolev.coeffCLM_apply,
    CircleSobolev.coeff_ofContinuousMap, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, smul_eq_mul]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem toContinuousMap_homogAlignOp {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t)
    (η : CircleSobolev s ℂ) (θ : AddCircle (2 * π)) :
    CircleSobolev.toContinuousMap (2 * π) ht (homogAlignOp s t η) θ =
      ∫ θ' : AddCircle (2 * π),
        (circleSin 1 (θ - θ') : ℂ) * CircleSobolev.toContinuousMap (2 * π) hs η θ' := by
  have heq : homogAlignOp s t η =
      homogAlignOp 0 t (CircleSobolev.ofContinuousMap (2 * π)
        (CircleSobolev.toContinuousMap (2 * π) hs η)) := by
    rw [CircleSobolev.ofContinuousMap_toContinuousMap]
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    simp [coeff_homogAlignOp, CircleSobolev.coeff_inclusion]
  rw [heq, toContinuousMap_homogAlignOp_ofContinuousMap ht]

theorem homogAlignOp_rotate_pi (s t : ℝ) :
    (homogAlignOp s t).comp
        (CircleSobolev.rotate
          (π : AddCircle (2 * π))).toContinuousLinearEquiv.toContinuousLinearMap =
      (CircleSobolev.rotate
        (π : AddCircle (2 * π))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (homogAlignOp s t) := by
  refine ContinuousLinearMap.ext fun η ↦ CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, coeff_homogAlignOp,
    CircleSobolev.coeff_rotate, smul_eq_mul]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp; ring
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp; ring
    · simp [hn1, hnn1]

theorem branchDriftCℂ_eq_integral {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∀ θ : AddCircle (2 * π),
      branchDriftCℂ F hF hΓ κ γ₀ p θ =
        (F : ℂ) - p.1 * circleSinℂ 1 θ -
          p.2 * (κ : ℂ) *
            ∫ θ' : AddCircle (2 * π),
              (circleSin 1 (θ - θ') : ℂ) * branchDensityCℂ F hF hΓ κ γ₀ p θ' := by
  filter_upwards [branchMomentsℂ_eventually_zero hF hΓ κ γ₀,
    branchNormZ_eventually_ne_zero hF hΓ κ γ₀] with p hres hZ θ
  rw [momResidualℂ_def, Prod.mk.injEq, sub_eq_zero, sub_eq_zero] at hres
  let ρ := branchDensityCℂ F hF hΓ κ γ₀ p
  have hrc : ∫ θ' : AddCircle (2 * π), (circleCos 1 θ' : ℂ) * ρ θ' =
      (branchMomentsℂ F hF hΓ κ γ₀ p).1 := by
    rw [← hres.1, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
    simp_rw [circleCos_coe, Int.cast_one, one_mul, Complex.ofReal_cos, ρ, branchDensityCℂ_coe,
      mul_left_comm (Complex.cos _), intervalIntegral.integral_const_mul, ← momCosℂ_def]
    field_simp [hZ]
  have hrs : ∫ θ' : AddCircle (2 * π), (circleSin 1 θ' : ℂ) * ρ θ' =
      (branchMomentsℂ F hF hΓ κ γ₀ p).2 := by
    rw [← hres.2, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
    simp_rw [circleSin_coe, Int.cast_one, one_mul, Complex.ofReal_sin, ρ, branchDensityCℂ_coe,
      mul_left_comm (Complex.sin _), intervalIntegral.integral_const_mul, ← momSinℂ_def]
    field_simp [hZ]
  have hint_eq : (∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * ρ θ') =
      (branchMomentsℂ F hF hΓ κ γ₀ p).1 * circleSinℂ 1 θ -
        (branchMomentsℂ F hF hΓ κ γ₀ p).2 * circleCosℂ 1 θ := by
    have hcon : ∀ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * ρ θ' =
        circleSinℂ 1 θ * ((circleCos 1 θ' : ℂ) * ρ θ') -
          circleCosℂ 1 θ * ((circleSin 1 θ' : ℂ) * ρ θ') := fun θ' ↦ by
      rw [circleSin_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
        circleSinℂ_apply, circleCosℂ_apply]
      ring
    simp_rw [hcon]
    have hi1 : Integrable (fun θ' : AddCircle (2 * π) ↦
        circleSinℂ 1 θ * ((circleCos 1 θ' : ℂ) * ρ θ')) volume :=
      (((circleCosℂ 1).continuous.mul ρ.continuous).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun θ' : AddCircle (2 * π) ↦
        circleCosℂ 1 θ * ((circleSin 1 θ' : ℂ) * ρ θ')) volume :=
      (((circleSinℂ 1).continuous.mul ρ.continuous).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hrc, hrs]
    ring
  rw [hint_eq, branchDriftCℂ_def]
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
    smul_eq_mul]

/-! ### Part 3a: Multiplier-derivative and second-derivative operators on `CircleSobolev` -/

/-- Bounded bilinear multiplication map `C(AddCircle (2 * π), ℂ) →L[ℂ] (H¹ →L[ℂ] H⁰)`. -/
def mulContToH0 : C(AddCircle (2 * π), ℂ) →L[ℂ] (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
  ((ContinuousLinearMap.compL ℂ (CircleSobolev 1 ℂ) C(AddCircle (2 * π), ℂ)
      (CircleSobolev 0 ℂ)).flip
    (CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1))).comp
    ((ContinuousLinearMap.compL ℂ C(AddCircle (2 * π), ℂ) C(AddCircle (2 * π), ℂ)
        (CircleSobolev 0 ℂ) (CircleSobolev.ofContinuousMap (2 * π))).comp
      (ContinuousLinearMap.mul ℂ C(AddCircle (2 * π), ℂ)))

@[simp]
theorem mulContToH0_apply (f : C(AddCircle (2 * π), ℂ)) (u : CircleSobolev 1 ℂ) :
    mulContToH0 f u =
      CircleSobolev.ofContinuousMap (2 * π)
        (f * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) u) := by
  rfl

/-- Product-rule weak-derivative operator `η ↦ f' · η + f · ∂_θ η` (`H² →L[ℂ] H⁰`), equal to
`∂_θ (f · η)` whenever `∂_θ f = f'`. -/
def derivMulC1Op (f f' : C(AddCircle (2 * π), ℂ)) :
    CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (mulContToH0 f').comp (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)) +
    (mulContToH0 f).comp (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2))

theorem derivMulC1Op_def (f f' : C(AddCircle (2 * π), ℂ)) :
    derivMulC1Op f f' =
      (mulContToH0 f').comp (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)) +
        (mulContToH0 f).comp
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)) := by
  rfl

theorem coeff_derivMulC1Op_of_hasDerivAt {f f' : C(AddCircle (2 * π), ℂ)}
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f (y : AddCircle (2 * π)))
      (f' (x : AddCircle (2 * π))) x)
    (η : CircleSobolev 2 ℂ) (n : ℤ) :
    (derivMulC1Op f f' η).coeff n =
      (Complex.I * (n : ℂ)) *
        fourierCoeff
          (f * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) η) n := by
  let u : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) η
  let u' : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) η)
  have hu_eq : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) η) = u :=
    CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num) (by norm_num) η
  have hprod_der : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ (f * u) (y : AddCircle (2 * π)))
      ((f' * u + f * u') (x : AddCircle (2 * π))) x := fun x ↦ by
    have hu_der : HasDerivAt (fun y : ℝ ↦ u (y : AddCircle (2 * π)))
        (u' (x : AddCircle (2 * π))) x :=
      CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) η x
    exact ((hf x).mul hu_der).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hfc := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * π) hprod_der
    (f' * u + f * u').continuous n
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = Complex.I * (n : ℂ) := by
    push_cast; field_simp [hpi]
  rw [hfac, smul_eq_mul] at hfc
  rw [derivMulC1Op_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, mulContToH0_apply, mulContToH0_apply, hu_eq,
    ← map_add, CircleSobolev.coeff_ofContinuousMap]
  exact hfc

theorem coeff_derivMulC1Op_single {f f' : C(AddCircle (2 * π), ℂ)}
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f (y : AddCircle (2 * π)))
      (f' (x : AddCircle (2 * π))) x)
    (m : ℤ) (c : ℂ) (n : ℤ) :
    (derivMulC1Op f f' (CircleSobolev.single m c)).coeff n =
      (Complex.I * (n : ℂ)) * fourierCoeff f (n - m) * c := by
  rw [coeff_derivMulC1Op_of_hasDerivAt hf, CircleSobolev.toContinuousMap_single]
  have hfc : fourierCoeff (f * (fourier (T := 2 * π) m •
      ContinuousMap.const (AddCircle (2 * π)) c)) n = fourierCoeff f (n - m) * c := by
    rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeff_eq_intervalIntegral f (n - m) 0]
    simp only [zero_add, ContinuousMap.mul_apply, ContinuousMap.const_apply, smul_eq_mul,
      Complex.real_smul, one_div]
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_two_pi_coe_apply, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply]
    have hex : Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) *
        (f (x : AddCircle (2 * π)) * (Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) * c)) =
        (Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) * f (x : AddCircle (2 * π)) * c := by
      ring
    rw [hex, ← Complex.exp_add]
    congr 2; congr 1; push_cast; ring
  rw [hfc]
  ring

/-- Second angular derivative operator `∂_θ² : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`. -/
def deriv2Circle20 : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
    (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2))

theorem deriv2Circle20_def :
    deriv2Circle20 =
      (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)) := by
  rfl

@[simp]
theorem coeff_deriv2Circle20 (η : CircleSobolev 2 ℂ) (n : ℤ) :
    (deriv2Circle20 η).coeff n = -((n : ℂ) ^ 2) * η.coeff n := by
  rw [deriv2Circle20_def, ContinuousLinearMap.comp_apply, CircleSobolev.coeff_derivative,
    CircleSobolev.coeff_derivative]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = Complex.I * (n : ℂ) := by
    push_cast; field_simp [hpi]
  rw [hfac, smul_eq_mul, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

end Papers.arxiv_2603_18185
