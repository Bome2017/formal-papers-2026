module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Yoneda, "Vortex Stretching in the
   Navier-Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from
   a Partial Differential Equation Viewpoint", arXiv:2602.01071,
   https://arxiv.org/abs/2602.01071. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Short-Time Weak Expansion, Frozen-Coefficient Kernel, and Local Score for Fokker-Planck

This module formalizes the one-dimensional Fokker-Planck generator and spatial adjoint operator
with reaction terms, integration by parts against compactly supported test functions,
differentiation under the integral sign for the weak Fokker-Planck equation, the first-order
short-time weak Taylor expansion, the explicit fundamental solution of the frozen-coefficient
Fokker-Planck equation, its Gaussian change-of-variables representation, Dirac-delta initial-data
limit, and short-time expansion of order `3 / 2`, the discrete Euler-Maruyama Lagrangian update
and its pushforward Gaussian law, the local Gaussian score and discrete backward drift, and the
discrete Lagrangian flow for the viscous axisymmetric vorticity equation together with a
state-consistency counterexample for the raw increment formula, in Lean with standard axioms.

## Main declarations

- `fpGenerator`, `fpSpatialOp`, `integral_fpSpatialOp_mul_eq_integral_mul_fpGenerator`,
  `hasDerivAt_integral_mul_of_fpSpatialOp`:
  Fokker-Planck generator, spatial operator with reaction term, weak integration by parts,
  and differentiation under the integral sign (Eq. (8)).
- `weakPairing_shortTime_isLittleO`, `fokkerPlanck_weakExpansion`:
  first-order short-time weak Taylor expansion `I(dt) = I(0) + dt * J(0) + o(dt)` as `dt → 0⁺`
  (Eq. (9)).
- `frozenFokkerPlanckKernel`, `frozenFokkerPlanckKernel_pos`,
  `frozenFokkerPlanckKernel_solves_pde`, `frozenFokkerPlanckKernel_solves_fpSpatialOp`:
  explicit fundamental solution of the frozen-coefficient Fokker-Planck PDE.
- `integral_frozenKernel_eq_gaussianReal`, `tendsto_integral_frozenKernel_zero`,
  `integral_frozenKernel_shortTime_isBigO`,
  `integral_frozenKernel_shortTime_isBigO_of_hasCompactSupport`:
  Gaussian expectation representation, Dirac-delta initial-datum limit, and `O(dt^(3/2))`
  short-time Taylor expansion (Eq. (11)).
- `discreteUpdate1D`, `hasLaw_discreteUpdate1D`:
  discrete Euler-Maruyama Lagrangian update and pushforward Gaussian law (Eq. (12)).
- `localGaussianDensity`, `deriv_log_localGaussianDensity`, `discreteBackwardDrift1D`,
  `discreteBackwardDrift1D_eq_score`, `discreteBackwardDrift1D_eq_noise`:
  local Gaussian score and discrete backward drift identities.
- `axisymmetricDiscreteStep`, `paperRawAxiDiscreteStep`,
  `tendsto_axisymmetricDiscreteStep_deriv`, `exists_counterexample_remark2_axiDiscreteStep`:
  corrected viscous axisymmetric discrete Lagrangian update and Burgers-vortex counterexample
  for the unshifted increment formula.

## Source correspondence

- Formalized from `arXiv:2602.01071v1` (Sections 1, 2, and 3, including the one-dimensional
  Fokker-Planck short-time weak expansion, frozen-coefficient parametrix kernel, score-based
  discrete backward drift, and viscous axisymmetric discrete Lagrangian step in Remark 2).

## Formalization Notes

- In Remark 2 of `arXiv:2602.01071v1`, the discrete Lagrangian update for the viscous
  axisymmetric vorticity equation is written without the base position `(r, z)` on the
  right-hand side (`paperRawAxiDiscreteStep`). As shown in
  `exists_counterexample_remark2_axiDiscreteStep` on the Burgers vortex
  `(Ur(r, z), Uz(r, z)) = (-r, 2z)` at `(r, z) = (e^4, 1)` with `ν = 1`, the unshifted
  update converges to `(0, 0) ≠ (r, z)` as `dt → 0⁺`, whereas adding the base position
  (`axisymmetricDiscreteStep`) restores both state consistency and the required derivative
  `(Ur - ν / r, Uz)` (`tendsto_axisymmetricDiscreteStep_deriv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology NNReal

namespace Papers.arxiv_2602_01071

/-! ### 1. Fokker-Planck Generator, Spatial Operator, and Weak Integration by Parts -/

/-- The infinitesimal generator `(L φ)(y) = b(y) φ'(y) + (1/2) a(y) φ''(y) + S(y) φ(y)` of a
one-dimensional diffusion with drift `b`, diffusion coefficient `a`, and reaction rate `S`. -/
def fpGenerator (b a S φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  b y * deriv φ y + (1 / 2) * a y * deriv (deriv φ) y + S y * φ y

/-- Function-level unfolding equation for `fpGenerator`. -/
theorem fpGenerator_def (b a S φ : ℝ → ℝ) :
    fpGenerator b a S φ = fun y ↦
      b y * deriv φ y + (1 / 2) * a y * deriv (deriv φ) y + S y * φ y := rfl

/-- Pointwise evaluation equation for `fpGenerator`. -/
@[simp, grind =]
theorem fpGenerator_apply (b a S φ : ℝ → ℝ) (y : ℝ) :
    fpGenerator b a S φ y =
      b y * deriv φ y + (1 / 2) * a y * deriv (deriv φ) y + S y * φ y := rfl

/-- The formal spatial Fokker-Planck operator with reaction term:
`-(b p)'(y) + (1/2) (a p)''(y) + S(y) p(y)`. -/
def fpSpatialOp (b a S p : ℝ → ℝ) (y : ℝ) : ℝ :=
  -deriv (fun z ↦ b z * p z) y + (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y + S y * p y

/-- Function-level unfolding equation for `fpSpatialOp`. -/
theorem fpSpatialOp_def (b a S p : ℝ → ℝ) :
    fpSpatialOp b a S p = fun y ↦
      -deriv (fun z ↦ b z * p z) y +
        (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y + S y * p y := rfl

/-- Pointwise evaluation equation for `fpSpatialOp`. -/
@[simp, grind =]
theorem fpSpatialOp_apply (b a S p : ℝ → ℝ) (y : ℝ) :
    fpSpatialOp b a S p y =
      -deriv (fun z ↦ b z * p z) y +
        (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y + S y * p y := rfl

private lemma exists_pos_tsupport_subset_Ioo {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Set.Ioo (-R) R := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨bmax, hbmax⟩ := hφ.isCompact.bddAbove
    obtain ⟨bmin, hbmin⟩ := hφ.isCompact.bddBelow
    refine ⟨max |bmax| |bmin| + 1, by positivity, fun y hy ↦ ?_⟩
    have hy1 : bmin ≤ y := hbmin hy
    have hy2 : y ≤ bmax := hbmax hy
    have hlow : -max |bmax| |bmin| ≤ y := by
      linarith [neg_abs_le bmin, le_max_right |bmax| |bmin|]
    have hhigh : y ≤ max |bmax| |bmin| := by
      linarith [le_abs_self bmax, le_max_left |bmax| |bmin|]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, by simp [hne]⟩

private lemma deriv_eq_zero_of_notMem_Ioo {φ : ℝ → ℝ} {R y : ℝ}
    (htsupp : tsupport φ ⊆ Set.Ioo (-R) R) (hy : y ∉ Set.Ioo (-R) R) :
    φ y = 0 ∧ deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hy_compl : y ∈ (tsupport φ)ᶜ := fun h ↦ hy (htsupp h)
  have hφ_zero : ∀ z ∈ (tsupport φ)ᶜ, φ z = 0 :=
    fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hd_zero : ∀ z ∈ (tsupport φ)ᶜ, deriv φ z = 0 := by
    intro z hz
    have hev : φ =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) hφ_zero
    simpa using hev.deriv_eq
  have hd2_zero : deriv (deriv φ) y = 0 := by
    have hev : deriv φ =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hy_compl) hd_zero
    simpa using hev.deriv_eq
  exact ⟨hφ_zero y hy_compl, hd_zero y hy_compl, hd2_zero⟩

private lemma integral_eq_intervalIntegral_of_support_subset_Ioo {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hf_supp : ∀ y ∉ Set.Ioo (-R) R, f y = 0) :
    ∫ y, f y = ∫ y in -R..R, f y := by
  have hcompl : ∀ y ∉ Set.Icc (-R) R, f y = 0 :=
    fun y hy ↦ hf_supp y fun h ↦ hy ⟨h.1.le, h.2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

private lemma contDiff_one_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

/-- Weak formulation integration by parts on `ℝ` for the spatial Fokker-Planck operator
against a compactly supported `C^2` test function. -/
theorem integral_fpSpatialOp_mul_eq_integral_mul_fpGenerator
    {p b a S φ : ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a)
    (hS : Continuous S) (hφ_supp : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ) :
    ∫ y, fpSpatialOp b a S p y * φ y = ∫ y, p y * fpGenerator b a S φ y := by
  obtain ⟨R, hR, htsupp⟩ := exists_pos_tsupport_subset_Ioo hφ_supp
  have hle : -R ≤ R := by linarith
  have hp1 : ContDiff ℝ 1 p := hp.of_le one_le_two
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hφ_d1 : ContDiff ℝ 1 (deriv φ) := contDiff_one_deriv_of_contDiff_two hφ
  have hbp : ContDiff ℝ 1 (fun z ↦ b z * p z) := hb.mul hp1
  have hap : ContDiff ℝ 2 (fun z ↦ a z * p z) := ha.mul hp
  have hap1 : ContDiff ℝ 1 (fun z ↦ a z * p z) := hap.of_le one_le_two
  have hap_d1 : ContDiff ℝ 1 (deriv (fun z ↦ a z * p z)) :=
    contDiff_one_deriv_of_contDiff_two hap
  have h_lhs_eq :
      ∫ y, fpSpatialOp b a S p y * φ y = ∫ y in -R..R, fpSpatialOp b a S p y * φ y := by
    refine integral_eq_intervalIntegral_of_support_subset_Ioo hR fun y hy ↦ ?_
    obtain ⟨h1, _, _⟩ := deriv_eq_zero_of_notMem_Ioo htsupp hy
    simp [h1]
  have h_rhs_eq :
      ∫ y, p y * fpGenerator b a S φ y = ∫ y in -R..R, p y * fpGenerator b a S φ y := by
    refine integral_eq_intervalIntegral_of_support_subset_Ioo hR fun y hy ↦ ?_
    obtain ⟨h1, h2, h3⟩ := deriv_eq_zero_of_notMem_Ioo htsupp hy
    simp [fpGenerator_apply, h1, h2, h3]
  rw [h_lhs_eq, h_rhs_eq]
  have hφ_R : φ R = 0 := (deriv_eq_zero_of_notMem_Ioo htsupp (by simp)).1
  have hφ_negR : φ (-R) = 0 := (deriv_eq_zero_of_notMem_Ioo htsupp (by simp)).1
  have hdφ_R : deriv φ R = 0 := (deriv_eq_zero_of_notMem_Ioo htsupp (by simp)).2.1
  have hdφ_negR : deriv φ (-R) = 0 := (deriv_eq_zero_of_notMem_Ioo htsupp (by simp)).2.1
  have hibp1 :
      ∫ y in -R..R, deriv (fun z ↦ b z * p z) y * φ y =
        -∫ y in -R..R, (b y * p y) * deriv φ y := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub
      (fun y _ ↦ (hbp.differentiable one_ne_zero y).hasDerivAt)
      (fun y _ ↦ (hφ1.differentiable one_ne_zero y).hasDerivAt)
      ((hbp.continuous_deriv le_rfl).intervalIntegrable (-R) R)
      ((hφ1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
    rw [hφ_R, hφ_negR, mul_zero, mul_zero, sub_zero] at h
    have hadd :
        ∫ x in -R..R, deriv (fun z ↦ b z * p z) x * φ x + b x * p x * deriv φ x =
          (∫ x in -R..R, deriv (fun z ↦ b z * p z) x * φ x) +
            (∫ x in -R..R, b x * p x * deriv φ x) :=
      intervalIntegral.integral_add
        ((hbp.continuous_deriv le_rfl).mul hφ1.continuous |>.intervalIntegrable (-R) R)
        ((hbp.continuous.mul (hφ1.continuous_deriv le_rfl)).intervalIntegrable (-R) R)
    rw [hadd] at h
    exact eq_neg_of_add_eq_zero_left h
  have hibp2_first :
      ∫ y in -R..R, deriv (deriv (fun z ↦ a z * p z)) y * φ y =
        -∫ y in -R..R, deriv (fun z ↦ a z * p z) y * deriv φ y := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub
      (fun y _ ↦ (hap_d1.differentiable one_ne_zero y).hasDerivAt)
      (fun y _ ↦ (hφ1.differentiable one_ne_zero y).hasDerivAt)
      ((hap_d1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
      ((hφ1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
    rw [hφ_R, hφ_negR, mul_zero, mul_zero, sub_zero] at h
    have hadd :
        ∫ x in -R..R, deriv (deriv (fun z ↦ a z * p z)) x * φ x +
            deriv (fun z ↦ a z * p z) x * deriv φ x =
          (∫ x in -R..R, deriv (deriv (fun z ↦ a z * p z)) x * φ x) +
            (∫ x in -R..R, deriv (fun z ↦ a z * p z) x * deriv φ x) :=
      intervalIntegral.integral_add
        ((hap_d1.continuous_deriv le_rfl).mul hφ1.continuous |>.intervalIntegrable (-R) R)
        (((hap1.continuous_deriv le_rfl).mul
          (hφ1.continuous_deriv le_rfl)).intervalIntegrable (-R) R)
    rw [hadd] at h
    exact eq_neg_of_add_eq_zero_left h
  have hibp2_second :
      ∫ y in -R..R, deriv (fun z ↦ a z * p z) y * deriv φ y =
        -∫ y in -R..R, (a y * p y) * deriv (deriv φ) y := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub
      (fun y _ ↦ (hap1.differentiable one_ne_zero y).hasDerivAt)
      (fun y _ ↦ (hφ_d1.differentiable one_ne_zero y).hasDerivAt)
      ((hap1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
      ((hφ_d1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
    rw [hdφ_R, hdφ_negR, mul_zero, mul_zero, sub_zero] at h
    have hadd :
        ∫ x in -R..R, deriv (fun z ↦ a z * p z) x * deriv φ x +
            a x * p x * deriv (deriv φ) x =
          (∫ x in -R..R, deriv (fun z ↦ a z * p z) x * deriv φ x) +
            (∫ x in -R..R, a x * p x * deriv (deriv φ) x) :=
      intervalIntegral.integral_add
        ((hap1.continuous_deriv le_rfl).mul hφ_d1.continuous |>.intervalIntegrable (-R) R)
        ((hap1.continuous.mul (hφ_d1.continuous_deriv le_rfl)).intervalIntegrable (-R) R)
    rw [hadd] at h
    exact eq_neg_of_add_eq_zero_left h
  have hibp2 :
      ∫ y in -R..R, deriv (deriv (fun z ↦ a z * p z)) y * φ y =
        ∫ y in -R..R, (a y * p y) * deriv (deriv φ) y := by
    rw [hibp2_first, hibp2_second, neg_neg]
  have hi1_lhs : IntervalIntegrable
      (fun y ↦ -deriv (fun z ↦ b z * p z) y * φ y) volume (-R) R :=
    ((hbp.continuous_deriv le_rfl).neg.mul hφ1.continuous).intervalIntegrable (-R) R
  have hi2_lhs : IntervalIntegrable
      (fun y ↦ (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y * φ y) volume (-R) R :=
    ((continuous_const.mul (hap_d1.continuous_deriv le_rfl)).mul
      hφ1.continuous).intervalIntegrable (-R) R
  have hi3_lhs : IntervalIntegrable (fun y ↦ S y * p y * φ y) volume (-R) R :=
    ((hS.mul hp1.continuous).mul hφ1.continuous).intervalIntegrable (-R) R
  have hi1_rhs : IntervalIntegrable (fun y ↦ p y * (b y * deriv φ y)) volume (-R) R :=
    (hp1.continuous.mul (hb.continuous.mul (hφ1.continuous_deriv le_rfl))).intervalIntegrable (-R) R
  have hi2_rhs : IntervalIntegrable
      (fun y ↦ p y * ((1 / 2) * a y * deriv (deriv φ) y)) volume (-R) R :=
    (hp1.continuous.mul
      ((continuous_const.mul ha.continuous).mul
        (hφ_d1.continuous_deriv le_rfl))).intervalIntegrable (-R) R
  have hi3_rhs : IntervalIntegrable (fun y ↦ p y * (S y * φ y)) volume (-R) R :=
    (hp1.continuous.mul (hS.mul hφ1.continuous)).intervalIntegrable (-R) R
  have hlhs_split :
      ∫ y in -R..R, fpSpatialOp b a S p y * φ y =
        (∫ y in -R..R, -deriv (fun z ↦ b z * p z) y * φ y) +
          (∫ y in -R..R, (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y * φ y) +
          (∫ y in -R..R, S y * p y * φ y) := by
    have hcongr :
        ∫ y in -R..R, fpSpatialOp b a S p y * φ y =
          ∫ y in -R..R, (-deriv (fun z ↦ b z * p z) y * φ y +
            (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y * φ y) +
            S y * p y * φ y := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [fpSpatialOp_apply]
      ring
    rw [hcongr, intervalIntegral.integral_add (hi1_lhs.add hi2_lhs) hi3_lhs,
      intervalIntegral.integral_add hi1_lhs hi2_lhs]
  have hrhs_split :
      ∫ y in -R..R, p y * fpGenerator b a S φ y =
        (∫ y in -R..R, p y * (b y * deriv φ y)) +
          (∫ y in -R..R, p y * ((1 / 2) * a y * deriv (deriv φ) y)) +
          (∫ y in -R..R, p y * (S y * φ y)) := by
    have hcongr :
        ∫ y in -R..R, p y * fpGenerator b a S φ y =
          ∫ y in -R..R, (p y * (b y * deriv φ y) +
            p y * ((1 / 2) * a y * deriv (deriv φ) y)) +
            p y * (S y * φ y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [fpGenerator_apply]
      ring
    rw [hcongr, intervalIntegral.integral_add (hi1_rhs.add hi2_rhs) hi3_rhs,
      intervalIntegral.integral_add hi1_rhs hi2_rhs]
  rw [hlhs_split, hrhs_split]
  have ht1 :
      ∫ y in -R..R, -deriv (fun z ↦ b z * p z) y * φ y =
        ∫ y in -R..R, p y * (b y * deriv φ y) := by
    have hcongr1 :
        ∫ y in -R..R, -deriv (fun z ↦ b z * p z) y * φ y =
          -∫ y in -R..R, deriv (fun z ↦ b z * p z) y * φ y := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    have hcongr2 :
        ∫ y in -R..R, (b y * p y) * deriv φ y =
          ∫ y in -R..R, p y * (b y * deriv φ y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [hcongr1, hibp1, neg_neg, hcongr2]
  have ht2 :
      ∫ y in -R..R, (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y * φ y =
        ∫ y in -R..R, p y * ((1 / 2) * a y * deriv (deriv φ) y) := by
    have hcongr1 :
        ∫ y in -R..R, (1 / 2) * deriv (deriv (fun z ↦ a z * p z)) y * φ y =
          (1 / 2) * ∫ y in -R..R, deriv (deriv (fun z ↦ a z * p z)) y * φ y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    have hcongr2 :
        (1 / 2) * ∫ y in -R..R, (a y * p y) * deriv (deriv φ) y =
          ∫ y in -R..R, p y * ((1 / 2) * a y * deriv (deriv φ) y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [hcongr1, hibp2, hcongr2]
  have ht3 :
      ∫ y in -R..R, S y * p y * φ y = ∫ y in -R..R, p y * (S y * φ y) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [ht1, ht2, ht3]

/-- Differentiating the weak Fokker-Planck pairing `s ↦ ∫ y, p(s, x, y) φ(y) dy` under the
integral sign on `(0, T)` and integrating by parts against a compactly supported `C^2` test
function `φ`. -/
theorem hasDerivAt_integral_mul_of_fpSpatialOp
    {p : ℝ → ℝ → ℝ → ℝ} {b a S φ : ℝ → ℝ} {x t T : ℝ}
    (ht : t ∈ Set.Ioo 0 T)
    (hp_deriv : ∀ s ∈ Set.Ioo 0 T, ∀ y,
      HasDerivAt (fun u ↦ p u x y) (fpSpatialOp b a S (p s x) y) s)
    (hp_contDiff : ∀ s ∈ Set.Ioo 0 T, ContDiff ℝ 2 (p s x))
    (hp_op_cont : ContinuousOn (fun q : ℝ × ℝ ↦ fpSpatialOp b a S (p q.1 x) q.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    (hb : ContDiff ℝ 1 b) (ha : ContDiff ℝ 2 a) (hS : Continuous S)
    (hφ_supp : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ) :
    HasDerivAt (fun s ↦ ∫ y, p s x y * φ y) (∫ y, p t x y * fpGenerator b a S φ y) t := by
  obtain ⟨R, _, htsupp⟩ := exists_pos_tsupport_subset_Ioo hφ_supp
  let μ : Measure ℝ := volume.restrict (Set.Icc (-R) R)
  have hμ_fin : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hφ_compl : ∀ y ∉ Set.Icc (-R) R, φ y = 0 := fun y hy ↦
    (deriv_eq_zero_of_notMem_Ioo htsupp fun h ↦ hy ⟨h.1.le, h.2.le⟩).1
  have hint_eq : ∀ s : ℝ, ∫ y, p s x y * φ y = ∫ y, p s x y * φ y ∂μ := fun s ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hφ_compl y hy]).symm
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds ht)
  let F : ℝ → ℝ → ℝ := fun s y ↦ p s x y * φ y
  let F' : ℝ → ℝ → ℝ := fun s y ↦ fpSpatialOp b a S (p s x) y * φ y
  have hF'_contOn : ContinuousOn (fun q : ℝ × ℝ ↦ ‖F' q.1 q.2‖)
      (Metric.closedBall t δ ×ˢ Set.Icc (-R) R) :=
    ((hp_op_cont.mono (Set.prod_mono hδ_sub (Set.subset_univ _))).mul
      (hφ.continuous.comp continuous_snd).continuousOn).norm
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall t δ).prod isCompact_Icc).exists_bound_of_continuousOn hF'_contOn
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((hp_contDiff s hs).continuous.mul hφ.continuous).aestronglyMeasurable
  have hF_int : Integrable (F t) μ :=
    ((hp_contDiff t ht).continuous.mul hφ.continuous).integrableOn_Icc
  have hF'_meas : AEStronglyMeasurable (F' t) μ := by
    have hmap : Set.MapsTo (fun y : ℝ ↦ (t, y)) (Set.Icc (-R) R) (Set.Ioo 0 T ×ˢ Set.univ) :=
      fun _ _ ↦ ⟨ht, trivial⟩
    exact ((hp_op_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmap).mul
      hφ.continuous.continuousOn).aestronglyMeasurable measurableSet_Icc
  have h_bound : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t δ, ‖F' s y‖ ≤ max C 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy s hs
    have h1 : ‖‖F' s y‖‖ ≤ C := hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩
    rw [Real.norm_eq_abs, abs_norm] at h1
    exact h1.trans (le_max_left C 0)
  have h_diff : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t δ, HasDerivAt (F · y) (F' s y) s := by
    filter_upwards with y s hs
    exact (hp_deriv s (hδ_sub (Metric.ball_subset_closedBall hs)) y).mul_const (φ y)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hδ_pos) hF_meas hF_int hF'_meas h_bound
    (integrable_const (max C 0)) h_diff).2
  have hderiv_eq : ∫ y, F' t y ∂μ = ∫ y, p t x y * fpGenerator b a S φ y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [F', hφ_compl y hy]]
    exact integral_fpSpatialOp_mul_eq_integral_mul_fpGenerator
      (hp_contDiff t ht) hb ha hS hφ_supp hφ
  rw [show (fun s ↦ ∫ y, F s y ∂μ) = fun s ↦ ∫ y, p s x y * φ y from
    funext fun s ↦ (hint_eq s).symm, hderiv_eq] at hmain
  exact hmain

/-! ### 2. Short-Time Weak Taylor Expansion -/

/-- Abstract first-order short-time Taylor expansion `I(dt) = I(0) + dt * J(0) + o(dt)` as
`dt → 0⁺` for a weak pairing `I` whose time derivative on `(0, T)` is `J`. -/
theorem weakPairing_shortTime_isLittleO
    {I J : ℝ → ℝ} {c T : ℝ} (hT : 0 < T)
    (hI_cont : ContinuousWithinAt I (Set.Ici 0) 0)
    (hI_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt I (J t) t)
    (hJ_cont : ContinuousWithinAt J (Set.Ici 0) 0)
    (hI0 : I 0 = c) :
    (fun dt ↦ I dt - (c + dt * J 0)) =o[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hJ_ball⟩ := Metric.continuousWithinAt_iff.mp hJ_cont ε hε
  set δ : ℝ := min T δ₁
  have hδ : 0 < δ := lt_min hT hδ₁
  have hmem : Set.Ioo 0 δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio δ, isOpen_Iio, mem_Iio.mpr hδ, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
  filter_upwards [hmem] with dt hdt
  have hdt_pos : 0 < dt := hdt.1
  have hdt_T : dt < T := lt_of_lt_of_le hdt.2 (min_le_left T δ₁)
  have hdt_δ₁ : dt < δ₁ := lt_of_lt_of_le hdt.2 (min_le_right T δ₁)
  have hI_contOn : ContinuousOn I (Set.Icc 0 dt) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hI_cont.mono Set.Icc_subset_Ici_self
    · exact (hI_deriv t ⟨ht_pos, lt_of_le_of_lt ht.2 hdt_T⟩).continuousAt.continuousWithinAt
  have hI_diffOn : ∀ t ∈ Set.Ioo 0 dt, HasDerivAt I (J t) t :=
    fun t ht ↦ hI_deriv t ⟨ht.1, lt_trans ht.2 hdt_T⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope I J hdt_pos hI_contOn hI_diffOn
  have hdt_ne : dt ≠ 0 := hdt_pos.ne'
  have hdiff : I dt - (c + dt * J 0) = dt * (J ξ - J 0) := by
    rw [sub_zero] at hslope
    have h1 : I dt - c = dt * J ξ := by
      rw [← hI0, hslope]
      field_simp
    linarith
  have hξ_mem : ξ ∈ Set.Ici (0 : ℝ) := hξ.1.le
  have hξ_dist : dist ξ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact lt_trans hξ.2 hdt_δ₁
  have hJ_bound : |J ξ - J 0| ≤ ε := le_of_lt (by simpa [Real.dist_eq] using hJ_ball hξ_mem hξ_dist)
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |dt|]
  exact mul_le_mul_of_nonneg_right hJ_bound (abs_nonneg dt)

/-- Short-time weak Taylor expansion for solutions of the Fokker-Planck equation against a
test function `φ`. -/
theorem fokkerPlanck_weakExpansion
    {p : ℝ → ℝ → ℝ → ℝ} {b a S φ : ℝ → ℝ} {x T : ℝ} (hT : 0 < T)
    (hI_lim : Filter.Tendsto (fun dt ↦ ∫ y, p dt x y * φ y)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (φ x)))
    (hI_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ∫ y, p s x y * φ y)
        (∫ y, p t x y * fpGenerator b a S φ y) t)
    (hJ_lim : Filter.Tendsto (fun dt ↦ ∫ y, p dt x y * fpGenerator b a S φ y)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (fpGenerator b a S φ x))) :
    (fun dt ↦ (∫ y, p dt x y * φ y) - (φ x + dt * fpGenerator b a S φ x))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt) := by
  let I : ℝ → ℝ := fun dt ↦ if dt = 0 then φ x else ∫ y, p dt x y * φ y
  let J : ℝ → ℝ := fun dt ↦
    if dt = 0 then fpGenerator b a S φ x else ∫ y, p dt x y * fpGenerator b a S φ y
  have hI0_eq : I 0 = φ x := by simp [I]
  have hJ0_eq : J 0 = fpGenerator b a S φ x := by simp [J]
  have hIci_eq : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext z
    simp [le_iff_eq_or_lt, eq_comm]
  have hI_cont : ContinuousWithinAt I (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, hI0_eq, hIci_eq, nhdsWithin_insert, tendsto_sup]
    refine ⟨by simpa [hI0_eq] using tendsto_pure_nhds I 0, ?_⟩
    refine hI_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    simp [I, ne_of_gt hdt]
  have hJ_cont : ContinuousWithinAt J (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, hJ0_eq, hIci_eq, nhdsWithin_insert, tendsto_sup]
    refine ⟨by simpa [hJ0_eq] using tendsto_pure_nhds J 0, ?_⟩
    refine hJ_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    simp [J, ne_of_gt hdt]
  have hI_deriv' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt I (J t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hev : (fun s ↦ ∫ y, p s x y * φ y) =ᶠ[𝓝 t] I := by
      filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
      simp [I, ne_of_gt hs]
    simpa [J, ht_ne] using (hI_deriv t ht).congr_of_eventuallyEq hev.symm
  have hmain := weakPairing_shortTime_isLittleO hT hI_cont hI_deriv' hJ_cont hI0_eq
  rw [hJ0_eq] at hmain
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  simp [I, ne_of_gt hdt]

/-! ### 3. Frozen-Coefficient Fokker-Planck Kernel and PDE -/

/-- Explicit fundamental solution of the frozen-coefficient Fokker-Planck equation
`∂_t q = -β ∂_y q + (1/2) α ∂_y^2 q + γ q` with initial datum `δ(y)`. -/
def frozenFokkerPlanckKernel (β α γ t y : ℝ) : ℝ :=
  Real.exp (γ * t) * (1 / Real.sqrt (2 * Real.pi * α * t)) *
    Real.exp (-(y - β * t) ^ 2 / (2 * α * t))

/-- Unfolding equation for `frozenFokkerPlanckKernel`. -/
theorem frozenFokkerPlanckKernel_def (β α γ t y : ℝ) :
    frozenFokkerPlanckKernel β α γ t y =
      Real.exp (γ * t) * (1 / Real.sqrt (2 * Real.pi * α * t)) *
        Real.exp (-(y - β * t) ^ 2 / (2 * α * t)) := rfl

/-- Positivity of `frozenFokkerPlanckKernel` for positive diffusivity `α` and positive time `t`. -/
theorem frozenFokkerPlanckKernel_pos {β α γ t y : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < frozenFokkerPlanckKernel β α γ t y := by
  rw [frozenFokkerPlanckKernel_def]
  have hpi : 0 < 2 * Real.pi * α * t := by positivity
  exact mul_pos (mul_pos (Real.exp_pos _) (one_div_pos.mpr (Real.sqrt_pos.mpr hpi)))
    (Real.exp_pos _)

private lemma hasDerivAt_frozenFokkerPlanckKernel_time
    (β α γ t y : ℝ) (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun s ↦ frozenFokkerPlanckKernel β α γ s y)
      (frozenFokkerPlanckKernel β α γ t y *
        (γ - 1 / (2 * t) + β * (y - β * t) / (α * t) +
          (y - β * t) ^ 2 / (2 * α * t ^ 2))) t := by
  have h2αt_ne : 2 * α * t ≠ 0 := by positivity
  have hpi_pos : 0 < 2 * Real.pi * α * t := by positivity
  have hsqrt_ne : Real.sqrt (2 * Real.pi * α * t) ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
  have h1 : HasDerivAt (fun s ↦ Real.exp (γ * s)) (Real.exp (γ * t) * γ) t := by
    simpa using ((hasDerivAt_id t).const_mul γ).exp
  have h2_sqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.pi * α * s))
      ((2 * Real.pi * α) / (2 * Real.sqrt (2 * Real.pi * α * t))) t :=
    (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * α) :
      HasDerivAt (fun s ↦ 2 * Real.pi * α * s) (2 * Real.pi * α) t).sqrt hpi_pos.ne'
  have h2 : HasDerivAt (fun s ↦ 1 / Real.sqrt (2 * Real.pi * α * s))
      (-((2 * Real.pi * α) / (2 * Real.sqrt (2 * Real.pi * α * t))) /
        Real.sqrt (2 * Real.pi * α * t) ^ 2) t := by
    have h2_inv := h2_sqrt.inv hsqrt_ne
    simp_rw [one_div]; exact h2_inv
  have h3_num : HasDerivAt (fun s ↦ -(y - β * s) ^ 2)
      (-((2 : ℕ) * (y - β * t) ^ (2 - 1) * (-β))) t := by
    have hlin : HasDerivAt (fun s ↦ y - β * s) (-β) t := by
      convert ((hasDerivAt_id t).const_mul (-β)).const_add y using 1
      · ext s; simp only [id_eq]; ring
      · ring
    exact (hlin.pow 2).neg
  have h3_arg : HasDerivAt (fun s ↦ -(y - β * s) ^ 2 / (2 * α * s))
      ((-((2 : ℕ) * (y - β * t) ^ (2 - 1) * (-β)) * (2 * α * t) -
        (-(y - β * t) ^ 2) * (2 * α)) / (2 * α * t) ^ 2) t :=
    h3_num.div (by simpa using (hasDerivAt_id t).const_mul (2 * α)) h2αt_ne
  refine ((h1.mul h2).mul h3_arg.exp).congr_deriv ?_
  simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [frozenFokkerPlanckKernel_def]
  field_simp [hsqrt_ne, h2αt_ne]
  rw [Real.sq_sqrt (by positivity)]; ring

private lemma hasDerivAt_frozenFokkerPlanckKernel_space
    (β α γ t z : ℝ) (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun w ↦ frozenFokkerPlanckKernel β α γ t w)
      (-(z - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t z) z := by
  have h2αt_ne : 2 * α * t ≠ 0 := by positivity
  have hlin : HasDerivAt (fun w ↦ w - β * t) 1 z := by
    simpa using (hasDerivAt_id z).sub_const (β * t)
  have harg : HasDerivAt (fun w ↦ -(w - β * t) ^ 2 / (2 * α * t))
      (-((2 : ℕ) * (z - β * t) ^ (2 - 1) * 1) / (2 * α * t)) z :=
    (hlin.pow 2).neg.div_const (2 * α * t)
  refine (harg.exp.const_mul
    (Real.exp (γ * t) * (1 / Real.sqrt (2 * Real.pi * α * t)))).congr_deriv ?_
  rw [frozenFokkerPlanckKernel_def]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [h2αt_ne]

/-- The frozen-coefficient Gaussian kernel solves the constant-coefficient Fokker-Planck PDE
`∂_t q = -β ∂_y q + (1/2) α ∂_y^2 q + γ q` for all `α > 0`, `t > 0`, and `y ∈ ℝ`. -/
theorem frozenFokkerPlanckKernel_solves_pde
    {β α γ t y : ℝ} (hα : 0 < α) (ht : 0 < t) :
    deriv (fun s ↦ frozenFokkerPlanckKernel β α γ s y) t =
      -β * deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z) y +
        (1 / 2) * α * deriv (deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z)) y +
        γ * frozenFokkerPlanckKernel β α γ t y := by
  have ht_deriv := (hasDerivAt_frozenFokkerPlanckKernel_time β α γ t y hα ht).deriv
  have hy_deriv :
      deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z) y =
        -(y - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t y :=
    (hasDerivAt_frozenFokkerPlanckKernel_space β α γ t y hα ht).deriv
  have hderiv_fun :
      deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z) =
        fun z ↦ -(z - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t z :=
    funext fun z ↦ (hasDerivAt_frozenFokkerPlanckKernel_space β α γ t z hα ht).deriv
  have hlin : HasDerivAt (fun z ↦ -(z - β * t) / (α * t)) (-1 / (α * t)) y := by
    have h1 : HasDerivAt (fun z ↦ -(z - β * t)) (-1) y := by
      convert (hasDerivAt_id y).neg.add_const (β * t) using 1
      ext z; simp only [Pi.neg_apply, id_eq]; ring
    exact h1.div_const (α * t)
  have h2_deriv :
      HasDerivAt (fun z ↦ -(z - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t z)
        ((-1 / (α * t)) * frozenFokkerPlanckKernel β α γ t y +
          (-(y - β * t) / (α * t)) *
            (-(y - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t y)) y :=
    hlin.mul (hasDerivAt_frozenFokkerPlanckKernel_space β α γ t y hα ht)
  have hy2_deriv :
      deriv (deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z)) y =
        ((-1 / (α * t)) * frozenFokkerPlanckKernel β α γ t y +
          (-(y - β * t) / (α * t)) *
            (-(y - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t y)) := by
    rw [hderiv_fun]; exact h2_deriv.deriv
  rw [ht_deriv, hy_deriv, hy2_deriv]
  have hαt_ne : α * t ≠ 0 := by positivity
  field_simp [hαt_ne]; ring

/-- Operator-level PDE identity: `frozenFokkerPlanckKernel` solves
`∂_t q = fpSpatialOp (fun _ ↦ β) (fun _ ↦ α) (fun _ ↦ γ) q`. -/
theorem frozenFokkerPlanckKernel_solves_fpSpatialOp
    {β α γ t y : ℝ} (hα : 0 < α) (ht : 0 < t) :
    deriv (fun s ↦ frozenFokkerPlanckKernel β α γ s y) t =
      fpSpatialOp (fun _ ↦ β) (fun _ ↦ α) (fun _ ↦ γ)
        (frozenFokkerPlanckKernel β α γ t) y := by
  have hd : ∀ z, DifferentiableAt ℝ (fun w ↦ frozenFokkerPlanckKernel β α γ t w) z :=
    fun z ↦ (hasDerivAt_frozenFokkerPlanckKernel_space β α γ t z hα ht).differentiableAt
  have h1 : deriv (fun z ↦ β * frozenFokkerPlanckKernel β α γ t z) y =
      β * deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z) y :=
    deriv_const_mul β (hd y)
  have h2_fun :
      deriv (fun z ↦ α * frozenFokkerPlanckKernel β α γ t z) =
        fun z ↦ α * deriv (fun w ↦ frozenFokkerPlanckKernel β α γ t w) z :=
    funext fun z ↦ deriv_const_mul α (hd z)
  have hd2 : DifferentiableAt ℝ
      (fun z ↦ deriv (fun w ↦ frozenFokkerPlanckKernel β α γ t w) z) y := by
    have hfun : (fun z ↦ deriv (fun w ↦ frozenFokkerPlanckKernel β α γ t w) z) =
        fun z ↦ -(z - β * t) / (α * t) * frozenFokkerPlanckKernel β α γ t z :=
      funext fun z ↦ (hasDerivAt_frozenFokkerPlanckKernel_space β α γ t z hα ht).deriv
    rw [hfun]
    have hlin : DifferentiableAt ℝ (fun z ↦ -(z - β * t) / (α * t)) y := by fun_prop
    exact hlin.mul (hd y)
  have h2 : deriv (deriv (fun z ↦ α * frozenFokkerPlanckKernel β α γ t z)) y =
      α * deriv (deriv (fun z ↦ frozenFokkerPlanckKernel β α γ t z)) y := by
    rw [h2_fun]; exact deriv_const_mul α hd2
  rw [fpSpatialOp_apply, h1, h2, frozenFokkerPlanckKernel_solves_pde hα ht]; ring

/-! ### 4. Gaussian Change of Variables and O(Δt^(3/2)) Short-Time Expansion -/

private lemma integral_frozenKernel_eq_gaussianReal_aux
    {β α γ dt x : ℝ} (hα : 0 < α) (hdt : 0 < dt) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ volume) :
    ∫ y, frozenFokkerPlanckKernel β α γ dt (y - x) * φ y =
      Real.exp (γ * dt) *
        ∫ z, φ (x + β * dt + Real.sqrt (α * dt) * z) ∂(gaussianReal 0 1) := by
  let v : ℝ≥0 := ⟨α * dt, (mul_pos hα hdt).le⟩
  have hv_ne : v ≠ 0 := by
    intro h
    exact (mul_pos hα hdt).ne' (congrArg NNReal.toReal h)
  have hmap :
      (gaussianReal 0 1).map (fun z ↦ (x + β * dt) + Real.sqrt (α * dt) * z) =
        gaussianReal (x + β * dt) v := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · exact Subtype.ext (by simp [v, Real.sq_sqrt (mul_pos hα hdt).le])
  have hmeas_g : AEStronglyMeasurable φ (gaussianReal (x + β * dt) v) := by
    rw [gaussianReal_of_var_ne_zero (x + β * dt) hv_ne]
    exact hφ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hint_map :
      ∫ z, φ (x + β * dt + Real.sqrt (α * dt) * z) ∂(gaussianReal 0 1) =
        ∫ y, φ y ∂(gaussianReal (x + β * dt) v) := by
    rw [← hmap, integral_map (by fun_prop) (by simpa [hmap] using hmeas_g)]
  rw [hint_map, integral_gaussianReal_eq_integral_smul hv_ne, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [frozenFokkerPlanckKernel_def, gaussianPDFReal]
  have hv_coe : (v : ℝ) = α * dt := rfl
  have harg1 : 2 * Real.pi * α * dt = 2 * Real.pi * (α * dt) := by ring
  have harg2 : -(y - x - β * dt) ^ 2 / (2 * α * dt) =
      -(y - (x + β * dt)) ^ 2 / (2 * (α * dt)) := by ring
  rw [hv_coe, harg1, harg2]
  simp only [smul_eq_mul, one_div]; ring

/-- Gaussian expectation representation for integration against the frozen-coefficient kernel. -/
theorem integral_frozenKernel_eq_gaussianReal
    {β α γ dt x : ℝ} (hα : 0 < α) (hdt : 0 < dt) {φ : ℝ → ℝ} (hφ : Integrable φ) :
    ∫ y, frozenFokkerPlanckKernel β α γ dt (y - x) * φ y =
      Real.exp (γ * dt) *
        ∫ z, φ (x + β * dt + Real.sqrt (α * dt) * z) ∂(gaussianReal 0 1) :=
  integral_frozenKernel_eq_gaussianReal_aux hα hdt hφ.aestronglyMeasurable

/-- Dirac-delta initial-datum limit `∫ y, frozenFokkerPlanckKernel β α γ dt (y - x) * ψ y → ψ x`
as `dt → 0⁺` for any continuous compactly supported test function `ψ` and diffusivity `α > 0`. -/
theorem tendsto_integral_frozenKernel_zero
    {β α γ x : ℝ} (hα : 0 < α) {ψ : ℝ → ℝ}
    (hψ_supp : HasCompactSupport ψ) (hψ_cont : Continuous ψ) :
    Filter.Tendsto (fun dt ↦ ∫ y, frozenFokkerPlanckKernel β α γ dt (y - x) * ψ y)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (ψ x)) := by
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  obtain ⟨M, hM⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨hu_zero, hu_pos⟩ := tendsto_nhdsWithin_iff.mp hu
  let dt : ℕ → ℝ := fun n ↦ if 0 < u n then u n else 1
  have hdt_pos : ∀ n : ℕ, 0 < dt n := fun n ↦ by
    dsimp [dt]; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hdt_ev : dt =ᶠ[atTop] u := by
    filter_upwards [hu_pos] with n hn
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot
  have hdt_zero : Tendsto dt atTop (𝓝 0) := hu_zero.congr' hdt_ev.symm
  let μ : Measure ℝ := gaussianReal 0 1
  let F : ℕ → ℝ → ℝ := fun n z ↦ ψ (x + β * dt n + Real.sqrt (α * dt n) * z)
  have hF_lim : ∀ᵐ z ∂μ, Tendsto (fun n ↦ F n z) atTop (𝓝 (ψ x)) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have harg : Tendsto (fun n ↦ x + β * dt n + Real.sqrt (α * dt n) * z) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hdt_zero)).add
        ((Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul hdt_zero)).mul tendsto_const_nhds)
    exact hψ_cont.continuousAt.tendsto.comp harg
  have hint_tend : Tendsto (fun n ↦ ∫ z, F n z ∂μ) atTop (𝓝 (ψ x)) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ max M 0)
      (fun n ↦ (hψ_cont.comp (by fun_prop)).aestronglyMeasurable) (integrable_const (max M 0))
      (fun n ↦ Filter.Eventually.of_forall fun z ↦ (hM _).trans (le_max_left M 0)) hF_lim
    simpa [μ, integral_const, measureReal_def] using h
  have hexp_tend : Tendsto (fun n ↦ Real.exp (γ * dt n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hdt_zero)
  have hprod : Tendsto (fun n ↦ Real.exp (γ * dt n) * ∫ z, F n z ∂μ) atTop (𝓝 (ψ x)) := by
    simpa using hexp_tend.mul hint_tend
  refine hprod.congr' ?_
  filter_upwards [hdt_ev] with n hn
  dsimp only [Function.comp_def]
  rw [← hn, integral_frozenKernel_eq_gaussianReal hα (hdt_pos n) hψ_int]

private lemma taylor_cubic_remainder_bound
    {φ : ℝ → ℝ} {M : ℝ} (hφ : ContDiff ℝ 3 φ) (hM : ∀ y, |iteratedDeriv 3 φ y| ≤ M)
    (x h : ℝ) :
    |φ (x + h) - (φ x + h * deriv φ x + (h ^ 2 / 2) * deriv (deriv φ) x)| ≤
      (M / 6) * |h| ^ 3 := by
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM x)
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hne : x ≠ x + h := fun heq ↦ hh (by linarith)
  have hcont : ContDiffOn ℝ (2 + 1) φ (uIcc x (x + h)) := hφ.contDiffOn
  obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcont
  have hu : UniqueDiffOn ℝ (uIcc x (x + h)) := uniqueDiffOn_uIcc hne
  have hx_mem : x ∈ uIcc x (x + h) := left_mem_uIcc
  have hid0 : iteratedDerivWithin 0 φ (uIcc x (x + h)) x = φ x := by
    simp only [iteratedDerivWithin_zero]
  have hid1 : iteratedDerivWithin 1 φ (uIcc x (x + h)) x = deriv φ x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.of_le (by norm_num)).contDiffAt hx_mem,
      iteratedDeriv_one]
  have hid2 : iteratedDerivWithin 2 φ (uIcc x (x + h)) x = deriv (deriv φ) x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.of_le (by norm_num)).contDiffAt hx_mem,
      iteratedDeriv_succ, iteratedDeriv_one]
  have htay :
      taylorWithinEval φ 2 (uIcc x (x + h)) x (x + h) =
        φ x + h * deriv φ x + (h ^ 2 / 2) * deriv (deriv φ) x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left, smul_eq_mul, hid0, hid1, hid2, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [← htay, hrem]
  have hfact : ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 := by norm_num
  rw [add_sub_cancel_left, hfact, abs_div, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hbound : |iteratedDeriv 3 φ ξ| * |h| ^ 3 / 6 ≤ M * |h| ^ 3 / 6 := by
    gcongr
    exact hM ξ
  linarith

private lemma abs_add_cube_le (u v : ℝ) : |u + v| ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
  have h1 : |u + v| ^ 3 ≤ (|u| + |v|) ^ 3 := by
    gcongr
    exact abs_add_le u v
  have h2 : (|u| + |v|) ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
    have hnonneg : 0 ≤ 3 * (|u| - |v|) ^ 2 * (|u| + |v|) := by positivity
    linarith
  exact h1.trans h2

private lemma integrable_pow_gaussianReal (n : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ n) (gaussianReal 0 1) := by
  exact ((memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow').mono
    (by fun_prop) (Filter.Eventually.of_forall fun z ↦ by simp)

private lemma integrable_abs_pow_gaussianReal (n : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ n) (gaussianReal 0 1) := by
  simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow'

private lemma integral_id_stdGaussian :
    ∫ z : ℝ, z ∂(gaussianReal 0 1) = 0 := by
  simp

private lemma integral_sq_stdGaussian :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := TauCeti.Probability.integral_sq_gaussianReal 0 1
  simpa using h

private lemma exp_sub_linear_bound {γ dt : ℝ} (hdt : |γ * dt| ≤ 1) :
    |Real.exp (γ * dt) - (1 + γ * dt)| ≤ γ ^ 2 * dt ^ 2 := by
  have h := Real.exp_bound (x := γ * dt) (n := 2) hdt (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  refine h.trans ?_
  have hmul : |γ * dt| ^ 2 = γ ^ 2 * dt ^ 2 := by
    rw [sq_abs, mul_pow]
  rw [hmul]
  have hcoeff : ((Nat.succ 2 : ℕ) : ℝ) / (2 * 2) ≤ 1 := by norm_num
  calc
    γ ^ 2 * dt ^ 2 * (((Nat.succ 2 : ℕ) : ℝ) / (2 * 2))
        ≤ γ ^ 2 * dt ^ 2 * 1 := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = γ ^ 2 * dt ^ 2 := mul_one _

/-- Short-time asymptotic expansion of order `3 / 2` for the frozen-coefficient Fokker-Planck
kernel integrated against a `C^3` function with bounded third derivative. -/
theorem integral_frozenKernel_shortTime_isBigO
    {b a S φ : ℝ → ℝ} {x : ℝ} (ha : 0 < a x)
    (hφ : ContDiff ℝ 3 φ) (hM : ∃ M, ∀ y, |iteratedDeriv 3 φ y| ≤ M) :
    (fun dt ↦
      (∫ y, frozenFokkerPlanckKernel (b x) (a x) (S x) dt (y - x) * φ y) -
        (φ x + dt * fpGenerator b a S φ x))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ (3 / 2 : ℝ)) := by
  obtain ⟨M, hM⟩ := hM
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM x)
  set β : ℝ := b x
  set α : ℝ := a x
  set γ : ℝ := S x
  set μ : Measure ℝ := gaussianReal 0 1
  have hμ_univ : μ.real Set.univ = 1 := by
    simp [μ, measureReal_def]
  set C₃ : ℝ := ∫ z : ℝ, |z| ^ 3 ∂μ
  have hC₃_nonneg : 0 ≤ C₃ := integral_nonneg fun z ↦ by positivity
  set C₁ : ℝ := (2 * M / 3) * (|β| ^ 3 + α ^ (3 / 2 : ℝ) * C₃)
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  set D₀ : ℝ := |φ x| + |β * deriv φ x| + (1 / 2) * (β ^ 2 + α) * |deriv (deriv φ) x|
  have hD₀_nonneg : 0 ≤ D₀ := by positivity
  set C : ℝ := γ ^ 2 * (D₀ + C₁) + (1 + |γ|) * (C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) +
    |γ| * |β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x|
  have hC_nonneg : 0 ≤ C := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  set δ : ℝ := min 1 ((|γ| + 1)⁻¹)
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hmem : Set.Ioo 0 δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio δ, isOpen_Iio, mem_Iio.mpr hδ, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
  filter_upwards [hmem] with dt hdt
  have hdt_pos : 0 < dt := hdt.1
  have hdt_le_one : dt ≤ 1 := le_trans hdt.2.le (min_le_left _ _)
  have hγdt_le_one : |γ * dt| ≤ 1 := by
    rw [abs_mul, abs_of_pos hdt_pos]
    have h1 : dt ≤ (|γ| + 1)⁻¹ := le_trans hdt.2.le (min_le_right _ _)
    calc
      |γ| * dt ≤ |γ| * (|γ| + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 (abs_nonneg γ)
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith
  have hdt_pow_le : ∀ k : ℕ, 2 ≤ k → dt ^ k ≤ dt ^ (3 / 2 : ℝ) := by
    intro k hk
    have hk_r : (3 / 2 : ℝ) ≤ (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hdt_pos hdt_le_one hk_r
  have hcov := @integral_frozenKernel_eq_gaussianReal_aux β α γ dt x ha hdt_pos φ
    hφ.continuous.aestronglyMeasurable
  change
    ‖(∫ y, frozenFokkerPlanckKernel β α γ dt (y - x) * φ y) -
      (φ x + dt * fpGenerator b a S φ x)‖ ≤ C * ‖dt ^ (3 / 2 : ℝ)‖
  rw [hcov]
  let hfn : ℝ → ℝ := fun z ↦ β * dt + Real.sqrt (α * dt) * z
  let P : ℝ → ℝ := fun z ↦
    φ x + hfn z * deriv φ x + (hfn z ^ 2 / 2) * deriv (deriv φ) x
  have hP_expand : ∀ z : ℝ,
      P z = (φ x + dt * β * deriv φ x + (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x) +
        (Real.sqrt (α * dt) * (deriv φ x + dt * β * deriv (deriv φ) x)) * z +
        ((1 / 2) * α * dt * deriv (deriv φ) x) * z ^ 2 := by
    intro z
    have hsq : Real.sqrt (α * dt) ^ 2 = α * dt := Real.sq_sqrt (mul_pos ha hdt_pos).le
    dsimp only [P, hfn]
    linear_combination (1 / 2) * deriv (deriv φ) x * z ^ 2 * hsq
  let P₀ : ℝ → ℝ := fun _ ↦
    φ x + dt * β * deriv φ x + (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x
  let P₁ : ℝ → ℝ := fun z ↦
    (Real.sqrt (α * dt) * (deriv φ x + dt * β * deriv (deriv φ) x)) * z
  let P₂ : ℝ → ℝ := fun z ↦ ((1 / 2) * α * dt * deriv (deriv φ) x) * z ^ 2
  have hP_eq : P = fun z ↦ P₀ z + P₁ z + P₂ z := funext hP_expand
  have hint_0 : Integrable P₀ μ := integrable_const _
  have hint_1 : Integrable P₁ μ :=
    ((integrable_pow_gaussianReal 1).const_mul
      (Real.sqrt (α * dt) * (deriv φ x + dt * β * deriv (deriv φ) x))).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [P₁])
  have hint_2 : Integrable P₂ μ := (integrable_pow_gaussianReal 2).const_mul _
  have hint_P : Integrable P μ :=
    ((hint_0.add hint_1).add hint_2).congr (Filter.Eventually.of_forall fun z ↦ (hP_expand z).symm)
  have hint_bound : Integrable (fun z : ℝ ↦
      (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3)) μ :=
    ((integrable_const _).add ((integrable_abs_pow_gaussianReal 3).const_mul _)).const_mul _
  have hrem_pt : ∀ z : ℝ,
      |φ (x + hfn z) - P z| ≤
        (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) := by
    intro z
    have htay := taylor_cubic_remainder_bound hφ hM x (hfn z)
    have hcube := abs_add_cube_le (β * dt) (Real.sqrt (α * dt) * z)
    have habs_β : |β * dt| ^ 3 = |β| ^ 3 * dt ^ 3 := by
      rw [abs_mul, abs_of_pos hdt_pos, mul_pow]
    have habs_α : |Real.sqrt (α * dt) * z| ^ 3 = α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3 := by
      rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul (mul_pos ha hdt_pos).le,
        Real.mul_rpow ha.le hdt_pos.le]
      norm_num
    rw [habs_β, habs_α] at hcube
    have hmul : (M / 6) * |hfn z| ^ 3 ≤
        (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) := by
      calc
        (M / 6) * |hfn z| ^ 3 ≤
            (M / 6) * (4 * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3)) :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) := by
          ring
    exact htay.trans hmul
  have hint_φ : Integrable (fun z : ℝ ↦ φ (x + hfn z)) μ := by
    refine Integrable.mono' (hint_P.norm.add hint_bound)
      (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have h1 : ‖φ (x + hfn z)‖ ≤ ‖P z‖ + ‖φ (x + hfn z) - P z‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (P z) (φ (x + hfn z) - P z)
    change ‖φ (x + hfn z)‖ ≤
      ‖P z‖ + (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3)
    have h2 : ‖P z‖ + |φ (x + hfn z) - P z| ≤
        ‖P z‖ +
          (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) := by
      gcongr
      exact hrem_pt z
    exact h1.trans h2
  have hint_P_val :
      ∫ z : ℝ, P z ∂μ =
        φ x + dt * (β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x) +
          (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x := by
    have hint_01 : Integrable (fun z ↦ P₀ z + P₁ z) μ := hint_0.add hint_1
    have hadd1 : ∫ z : ℝ, (P₀ z + P₁ z + P₂ z) ∂μ =
        (∫ z : ℝ, (P₀ z + P₁ z) ∂μ) + (∫ z : ℝ, P₂ z ∂μ) := integral_add hint_01 hint_2
    have hadd2 : ∫ z : ℝ, (P₀ z + P₁ z) ∂μ =
        (∫ z : ℝ, P₀ z ∂μ) + (∫ z : ℝ, P₁ z ∂μ) := integral_add hint_0 hint_1
    rw [hP_eq, hadd1, hadd2]
    dsimp only [P₀, P₁, P₂]
    rw [integral_const, integral_const_mul, integral_const_mul,
      integral_id_stdGaussian, integral_sq_stdGaussian, hμ_univ]
    simp only [smul_eq_mul, one_mul, mul_zero, add_zero, mul_one]
    ring
  set I₀ : ℝ := ∫ z : ℝ, φ (x + hfn z) ∂μ
  have hI₀_rem : |I₀ - ∫ z : ℝ, P z ∂μ| ≤ C₁ * dt ^ (3 / 2 : ℝ) := by
    have hsub : I₀ - ∫ z : ℝ, P z ∂μ = ∫ z : ℝ, (φ (x + hfn z) - P z) ∂μ :=
      (integral_sub hint_φ hint_P).symm
    rw [hsub]
    have h1 : |∫ z : ℝ, (φ (x + hfn z) - P z) ∂μ| ≤
        ∫ z : ℝ, |φ (x + hfn z) - P z| ∂μ :=
      abs_integral_le_integral_abs
    have h2 : ∫ z : ℝ, |φ (x + hfn z) - P z| ∂μ ≤
        ∫ z : ℝ,
          (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) ∂μ :=
      integral_mono (hint_φ.sub hint_P).abs hint_bound hrem_pt
    have h3 :
        ∫ z : ℝ,
            (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) ∂μ =
          (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * C₃) := by
      let B₁ : ℝ → ℝ := fun _ ↦ |β| ^ 3 * dt ^ 3
      let B₂ : ℝ → ℝ := fun z ↦ (α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ)) * |z| ^ 3
      have hB1 : Integrable B₁ μ := integrable_const _
      have hB2 : Integrable B₂ μ := (integrable_abs_pow_gaussianReal 3).const_mul _
      have hB_eq : (fun z : ℝ ↦ |β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * |z| ^ 3) =
          fun z ↦ B₁ z + B₂ z := by
        funext z
        simp [B₁, B₂, mul_assoc]
      have hadd : ∫ z : ℝ, (B₁ z + B₂ z) ∂μ =
          (∫ z : ℝ, B₁ z ∂μ) + (∫ z : ℝ, B₂ z ∂μ) := integral_add hB1 hB2
      rw [integral_const_mul, hB_eq, hadd]
      dsimp only [B₁, B₂]
      rw [integral_const, integral_const_mul, hμ_univ]
      simp only [smul_eq_mul, one_mul]
      rfl
    have h4 : (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * C₃) ≤
        C₁ * dt ^ (3 / 2 : ℝ) := by
      have hdt3 : dt ^ 3 ≤ dt ^ (3 / 2 : ℝ) := hdt_pow_le 3 (by norm_num)
      calc
        (2 * M / 3) * (|β| ^ 3 * dt ^ 3 + α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * C₃)
            ≤ (2 * M / 3) * (|β| ^ 3 * dt ^ (3 / 2 : ℝ) +
                α ^ (3 / 2 : ℝ) * dt ^ (3 / 2 : ℝ) * C₃) := by gcongr
        _ = C₁ * dt ^ (3 / 2 : ℝ) := by simp only [C₁]; ring
    exact (h1.trans h2).trans (h3.trans_le h4)
  have hP_bound : |∫ z : ℝ, P z ∂μ| ≤ D₀ := by
    rw [hint_P_val]
    have hb1 : |dt * (β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x)| ≤
        |β * deriv φ x| + (1 / 2) * α * |deriv (deriv φ) x| := by
      rw [abs_mul, abs_of_pos hdt_pos]
      calc
        dt * |β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x|
            ≤ 1 * |β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x| :=
          mul_le_mul_of_nonneg_right hdt_le_one (abs_nonneg _)
        _ ≤ |β * deriv φ x| + |(1 / 2) * α * deriv (deriv φ) x| := by
          simpa only [one_mul] using
            abs_add_le (β * deriv φ x) ((1 / 2) * α * deriv (deriv φ) x)
        _ = |β * deriv φ x| + (1 / 2) * α * |deriv (deriv φ) x| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos ha]
    have hb2 : |(1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x| ≤
        (1 / 2) * β ^ 2 * |deriv (deriv φ) x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg dt), abs_of_nonneg (sq_nonneg β)]
      have hdt2_le : dt ^ 2 ≤ 1 := pow_le_one₀ hdt_pos.le hdt_le_one
      calc
        (1 / 2) * dt ^ 2 * β ^ 2 * |deriv (deriv φ) x|
            ≤ (1 / 2) * 1 * β ^ 2 * |deriv (deriv φ) x| := by gcongr
        _ = (1 / 2) * β ^ 2 * |deriv (deriv φ) x| := by ring
    calc
      |φ x + dt * (β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x) +
          (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x|
          ≤ |φ x + dt * (β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x)| +
              |(1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x| := abs_add_le _ _
      _ ≤ |φ x| + |dt * (β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x)| +
            |(1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x| := by gcongr; exact abs_add_le _ _
      _ ≤ |φ x| + (|β * deriv φ x| + (1 / 2) * α * |deriv (deriv φ) x|) +
            (1 / 2) * β ^ 2 * |deriv (deriv φ) x| := by linarith
      _ = D₀ := by simp only [D₀]; ring
  have hI₀_bound : |I₀| ≤ D₀ + C₁ := by
    have hdt_rpow_le : dt ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hdt_pos.le hdt_le_one (by norm_num)
    calc
      |I₀| = |(I₀ - ∫ z : ℝ, P z ∂μ) + ∫ z : ℝ, P z ∂μ| := by ring_nf
      _ ≤ |I₀ - ∫ z : ℝ, P z ∂μ| + |∫ z : ℝ, P z ∂μ| := abs_add_le _ _
      _ ≤ C₁ * dt ^ (3 / 2 : ℝ) + D₀ := add_le_add hI₀_rem hP_bound
      _ ≤ C₁ * 1 + D₀ := by gcongr
      _ = D₀ + C₁ := by ring
  set L₀ : ℝ := β * deriv φ x + (1 / 2) * α * deriv (deriv φ) x
  have hfp_eq : fpGenerator b a S φ x = L₀ + γ * φ x := by
    simp only [fpGenerator_apply, β, α, γ, L₀]
  have hsplit :
      Real.exp (γ * dt) * I₀ - (φ x + dt * fpGenerator b a S φ x) =
        (Real.exp (γ * dt) - (1 + γ * dt)) * I₀ +
          (1 + γ * dt) * ((I₀ - ∫ z : ℝ, P z ∂μ) +
            (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x) +
          γ * dt ^ 2 * L₀ := by rw [hfp_eq, hint_P_val]; ring
  have hI₀_eq :
      (∫ z : ℝ, φ (x + β * dt + Real.sqrt (α * dt) * z) ∂gaussianReal 0 1) = I₀ := by
    simp only [I₀, hfn, μ, add_assoc]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hdt_pos _),
    hI₀_eq, hsplit]
  have hdt2_rpow : dt ^ 2 ≤ dt ^ (3 / 2 : ℝ) := hdt_pow_le 2 le_rfl
  have hexp_b := exp_sub_linear_bound hγdt_le_one
  have hterm1 : |(Real.exp (γ * dt) - (1 + γ * dt)) * I₀| ≤
      γ ^ 2 * (D₀ + C₁) * dt ^ (3 / 2 : ℝ) := by
    rw [abs_mul]
    calc
      |Real.exp (γ * dt) - (1 + γ * dt)| * |I₀|
          ≤ (γ ^ 2 * dt ^ 2) * (D₀ + C₁) :=
        mul_le_mul hexp_b hI₀_bound (abs_nonneg _) (by positivity)
      _ ≤ (γ ^ 2 * dt ^ (3 / 2 : ℝ)) * (D₀ + C₁) := by gcongr
      _ = γ ^ 2 * (D₀ + C₁) * dt ^ (3 / 2 : ℝ) := by ring
  have h1γdt : |1 + γ * dt| ≤ 1 + |γ| := by
    calc
      |1 + γ * dt| ≤ |(1 : ℝ)| + |γ * dt| := abs_add_le 1 (γ * dt)
      _ = 1 + |γ| * dt := by rw [abs_one, abs_mul, abs_of_pos hdt_pos]
      _ ≤ 1 + |γ| * 1 := by gcongr
      _ = 1 + |γ| := by ring
  have hterm2 :
      |(1 + γ * dt) * ((I₀ - ∫ z : ℝ, P z ∂μ) +
          (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x)| ≤
        (1 + |γ|) * (C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) * dt ^ (3 / 2 : ℝ) := by
    rw [abs_mul]
    have hinner :
        |(I₀ - ∫ z : ℝ, P z ∂μ) + (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x| ≤
          (C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) * dt ^ (3 / 2 : ℝ) := by
      calc
        |(I₀ - ∫ z : ℝ, P z ∂μ) + (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x|
            ≤ |I₀ - ∫ z : ℝ, P z ∂μ| + |(1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x| :=
          abs_add_le _ _
        _ ≤ C₁ * dt ^ (3 / 2 : ℝ) + (1 / 2) * dt ^ 2 * β ^ 2 * |deriv (deriv φ) x| := by
          refine add_le_add hI₀_rem ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (sq_nonneg dt), abs_of_nonneg (sq_nonneg β)]
        _ ≤ C₁ * dt ^ (3 / 2 : ℝ) +
              (1 / 2) * dt ^ (3 / 2 : ℝ) * β ^ 2 * |deriv (deriv φ) x| := by gcongr
        _ = (C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) * dt ^ (3 / 2 : ℝ) := by ring
    calc
      |1 + γ * dt| * |(I₀ - ∫ z : ℝ, P z ∂μ) + (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x|
          ≤ (1 + |γ|) * ((C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) * dt ^ (3 / 2 : ℝ)) :=
        mul_le_mul h1γdt hinner (abs_nonneg _) (by positivity)
      _ = (1 + |γ|) * (C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) * dt ^ (3 / 2 : ℝ) := by ring
  have hterm3 : |γ * dt ^ 2 * L₀| ≤ |γ| * |L₀| * dt ^ (3 / 2 : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dt)]
    calc
      |γ| * dt ^ 2 * |L₀| ≤ |γ| * dt ^ (3 / 2 : ℝ) * |L₀| := by gcongr
      _ = |γ| * |L₀| * dt ^ (3 / 2 : ℝ) := by ring
  calc
    |(Real.exp (γ * dt) - (1 + γ * dt)) * I₀ +
        (1 + γ * dt) * ((I₀ - ∫ z : ℝ, P z ∂μ) +
          (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x) +
        γ * dt ^ 2 * L₀|
        ≤ |(Real.exp (γ * dt) - (1 + γ * dt)) * I₀ +
            (1 + γ * dt) * ((I₀ - ∫ z : ℝ, P z ∂μ) +
              (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x)| +
            |γ * dt ^ 2 * L₀| := abs_add_le _ _
    _ ≤ |(Real.exp (γ * dt) - (1 + γ * dt)) * I₀| +
          |(1 + γ * dt) * ((I₀ - ∫ z : ℝ, P z ∂μ) +
            (1 / 2) * dt ^ 2 * β ^ 2 * deriv (deriv φ) x)| +
          |γ * dt ^ 2 * L₀| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ γ ^ 2 * (D₀ + C₁) * dt ^ (3 / 2 : ℝ) +
          (1 + |γ|) * (C₁ + (1 / 2) * β ^ 2 * |deriv (deriv φ) x|) * dt ^ (3 / 2 : ℝ) +
          |γ| * |L₀| * dt ^ (3 / 2 : ℝ) := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = C * dt ^ (3 / 2 : ℝ) := by
      simp only [C, L₀]
      ring

/-- A compactly supported `C^3` function on `ℝ` has globally bounded third derivative. -/
theorem exists_bound_iteratedDeriv_three_of_hasCompactSupport
    {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) (hφ : ContDiff ℝ 3 φ) :
    ∃ M : ℝ, ∀ y : ℝ, |iteratedDeriv 3 φ y| ≤ M := by
  obtain ⟨R, _, htsupp⟩ := exists_pos_tsupport_subset_Ioo hφ_supp
  have hcont : Continuous (fun y ↦ |iteratedDeriv 3 φ y|) :=
    continuous_abs.comp (hφ.continuous_iteratedDeriv 3 le_rfl)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, fun y ↦ ?_⟩
  by_cases hy : y ∈ Set.Icc (-R) R
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM y hy) (le_max_left M 0)
  · have hy_not_ioo : y ∉ Set.Ioo (-R) R := fun h ↦ hy ⟨h.1.le, h.2.le⟩
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hy_compl : y ∈ (tsupport φ)ᶜ := fun h ↦ hy_not_ioo (htsupp h)
    have hev : φ =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hy_compl)
      fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
    have hzero : iteratedDeriv 3 φ y = 0 := by
      rw [hev.iteratedDeriv_eq 3]
      simp
    rw [hzero, abs_zero]
    exact le_max_right M 0

/-- Short-time asymptotic expansion of order `3 / 2` for the frozen-coefficient Fokker-Planck
kernel integrated against any compactly supported `C^3` test function. -/
theorem integral_frozenKernel_shortTime_isBigO_of_hasCompactSupport
    {b a S φ : ℝ → ℝ} {x : ℝ} (ha : 0 < a x)
    (hφ_supp : HasCompactSupport φ) (hφ : ContDiff ℝ 3 φ) :
    (fun dt ↦
      (∫ y, frozenFokkerPlanckKernel (b x) (a x) (S x) dt (y - x) * φ y) -
        (φ x + dt * fpGenerator b a S φ x))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ (3 / 2 : ℝ)) :=
  integral_frozenKernel_shortTime_isBigO ha hφ
    (exists_bound_iteratedDeriv_three_of_hasCompactSupport hφ_supp hφ)

/-! ### 5. Discrete Euler-Maruyama Update, Local Gaussian Score, and Backward Drift -/

/-- Discrete one-dimensional Euler-Maruyama Lagrangian update
`xTilde = x + b(x) dt + sqrt(a(x) dt) ε`. -/
def discreteUpdate1D (x : ℝ) (b a : ℝ → ℝ) (dt ε : ℝ) : ℝ :=
  x + b x * dt + Real.sqrt (a x * dt) * ε

/-- Function-level unfolding equation for `discreteUpdate1D`. -/
theorem discreteUpdate1D_def (x : ℝ) (b a : ℝ → ℝ) (dt : ℝ) :
    discreteUpdate1D x b a dt = fun ε ↦ x + b x * dt + Real.sqrt (a x * dt) * ε := rfl

/-- Pointwise evaluation equation for `discreteUpdate1D`. -/
@[simp, grind =]
theorem discreteUpdate1D_apply (x : ℝ) (b a : ℝ → ℝ) (dt ε : ℝ) :
    discreteUpdate1D x b a dt ε = x + b x * dt + Real.sqrt (a x * dt) * ε := rfl

/-- Pushforward Gaussian law of the discrete Euler-Maruyama Lagrangian update: when
`ε ~ N(0, 1)`, `a(x) ≥ 0`, and `dt ≥ 0`, the updated state `discreteUpdate1D x b a dt ε` has law
`N(x + b(x) dt, a(x) dt)`. -/
theorem hasLaw_discreteUpdate1D
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → ℝ}
    (hε : HasLaw ε (gaussianReal 0 1) P)
    {x dt : ℝ} {b a : ℝ → ℝ} (ha : 0 ≤ a x) (hdt : 0 ≤ dt) :
    HasLaw (fun ω ↦ discreteUpdate1D x b a dt (ε ω))
      (gaussianReal (x + b x * dt) ⟨a x * dt, mul_nonneg ha hdt⟩) P := by
  let f : ℝ → ℝ := discreteUpdate1D x b a dt
  have hf_meas : Measurable f := by unfold f discreteUpdate1D; fun_prop
  have hmap :
      (gaussianReal 0 1).map f =
        gaussianReal (x + b x * dt) ⟨a x * dt, mul_nonneg ha hdt⟩ := by
    rw [show f = fun z ↦ (x + b x * dt) + Real.sqrt (a x * dt) * z from rfl,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · exact Subtype.ext (by simp [Real.sq_sqrt (mul_nonneg ha hdt)])
  exact ({ aemeasurable := hf_meas.aemeasurable, map_eq := hmap } :
    HasLaw f _ (gaussianReal 0 1)).fun_comp hε

/-- Local Gaussian transition density at position `xTilde` starting from `x` over time step
`dt` with noise amplitude `σ`, drift `b`, and reaction rate `S`. -/
def localGaussianDensity (σ : ℝ) (b S : ℝ → ℝ) (dt x xTilde : ℝ) : ℝ :=
  frozenFokkerPlanckKernel (b x) (σ ^ 2) (S x) dt (xTilde - x)

/-- Unfolding equation for `localGaussianDensity`. -/
theorem localGaussianDensity_def (σ : ℝ) (b S : ℝ → ℝ) (dt x xTilde : ℝ) :
    localGaussianDensity σ b S dt x xTilde =
      frozenFokkerPlanckKernel (b x) (σ ^ 2) (S x) dt (xTilde - x) := rfl

/-- Spatial score function `∂_{xTilde} log p(dt, x, xTilde)` of the local Gaussian transition
density. -/
theorem deriv_log_localGaussianDensity
    {σ : ℝ} (hσ : σ ≠ 0) {b S : ℝ → ℝ} {dt : ℝ} (hdt : 0 < dt) (x xTilde : ℝ) :
    deriv (fun y ↦ Real.log (localGaussianDensity σ b S dt x y)) xTilde =
      -(xTilde - x - b x * dt) / (σ ^ 2 * dt) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpi : 0 < 2 * Real.pi * σ ^ 2 * dt := by positivity
  have hpref : 0 < Real.exp (S x * dt) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * dt)) :=
    mul_pos (Real.exp_pos _) (one_div_pos.mpr (Real.sqrt_pos.mpr hpi))
  have hlog_eq :
      (fun y ↦ Real.log (localGaussianDensity σ b S dt x y)) =
        fun y ↦ Real.log (Real.exp (S x * dt) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * dt))) -
          (y - x - b x * dt) ^ 2 / (2 * σ ^ 2 * dt) := by
    funext y
    rw [localGaussianDensity_def, frozenFokkerPlanckKernel_def,
      Real.log_mul hpref.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [hlog_eq]
  have hlin : HasDerivAt (fun y ↦ y - x - b x * dt) 1 xTilde := by
    simpa using ((hasDerivAt_id xTilde).sub_const x).sub_const (b x * dt)
  have hquad : HasDerivAt (fun y ↦ (y - x - b x * dt) ^ 2 / (2 * σ ^ 2 * dt))
      (((2 : ℕ) * (xTilde - x - b x * dt) ^ (2 - 1) * 1) / (2 * σ ^ 2 * dt)) xTilde :=
    (hlin.pow 2).div_const (2 * σ ^ 2 * dt)
  have hsub := hquad.const_sub
    (Real.log (Real.exp (S x * dt) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * dt))))
  rw [hsub.deriv]
  have hden : σ ^ 2 * dt ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hden]

/-- Discrete backward drift `(x - xTilde) / dt` between forward step states `x` and `xTilde`. -/
def discreteBackwardDrift1D (dt x xTilde : ℝ) : ℝ :=
  (x - xTilde) / dt

/-- Unfolding equation for `discreteBackwardDrift1D`. -/
theorem discreteBackwardDrift1D_def (dt x xTilde : ℝ) :
    discreteBackwardDrift1D dt x xTilde = (x - xTilde) / dt := rfl

/-- Score-function representation of the discrete backward drift. -/
theorem discreteBackwardDrift1D_eq_score
    {σ : ℝ} (hσ : σ ≠ 0) {b S : ℝ → ℝ} {dt : ℝ} (hdt : 0 < dt) (x xTilde : ℝ) :
    discreteBackwardDrift1D dt x xTilde =
      -b x + σ ^ 2 * deriv (fun y ↦ Real.log (localGaussianDensity σ b S dt x y)) xTilde := by
  rw [discreteBackwardDrift1D_def, deriv_log_localGaussianDensity hσ hdt x xTilde]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hdt_ne : dt ≠ 0 := hdt.ne'
  field_simp [hσ2, hdt_ne]; ring

/-- Noise representation of the discrete backward drift along the Euler-Maruyama update
`xTilde = x + b x * dt + σ * Real.sqrt dt * ε`. -/
theorem discreteBackwardDrift1D_eq_noise
    {b : ℝ → ℝ} {σ : ℝ} {dt : ℝ} (hdt : 0 < dt) {x xTilde ε : ℝ}
    (hx : xTilde = x + b x * dt + σ * Real.sqrt dt * ε) :
    discreteBackwardDrift1D dt x xTilde = -b x - (σ / Real.sqrt dt) * ε := by
  rw [discreteBackwardDrift1D_def, hx]
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hsqrt_ne : Real.sqrt dt ≠ 0 := Real.sqrt_ne_zero'.mpr hdt
  field_simp [hdt_ne, hsqrt_ne]
  linear_combination -σ * ε * Real.mul_self_sqrt hdt.le

/-! ### 6. Viscous Axisymmetric Discrete Lagrangian Flow and State-Consistency Gap -/

/-- Corrected Euler-Maruyama step for the viscous axisymmetric vorticity equation with diffusion
coefficient `2 * ν`, including the base state `(r, z)`. -/
def axisymmetricDiscreteStep (Ur Uz : ℝ → ℝ → ℝ) (ν dt r z εr εz : ℝ) : ℝ × ℝ :=
  (r + (Ur r z - ν / r) * dt + Real.sqrt (2 * ν * dt) * εr,
    z + Uz r z * dt + Real.sqrt (2 * ν * dt) * εz)

/-- Unfolding equation for `axisymmetricDiscreteStep`. -/
theorem axisymmetricDiscreteStep_def (Ur Uz : ℝ → ℝ → ℝ) (ν dt r z εr εz : ℝ) :
    axisymmetricDiscreteStep Ur Uz ν dt r z εr εz =
      (r + (Ur r z - ν / r) * dt + Real.sqrt (2 * ν * dt) * εr,
        z + Uz r z * dt + Real.sqrt (2 * ν * dt) * εz) := rfl

/-- Raw increment formula omitting the base position `(r, z)` in the discrete axisymmetric
Lagrangian update. -/
def paperRawAxiDiscreteStep (Ur Uz : ℝ → ℝ → ℝ) (ν dt r z εr εz : ℝ) : ℝ × ℝ :=
  ((Ur r z - ν / r) * dt + Real.sqrt (2 * ν * dt) * εr,
    Uz r z * dt + Real.sqrt (2 * ν * dt) * εz)

/-- Unfolding equation for `paperRawAxiDiscreteStep`. -/
theorem paperRawAxiDiscreteStep_def (Ur Uz : ℝ → ℝ → ℝ) (ν dt r z εr εz : ℝ) :
    paperRawAxiDiscreteStep Ur Uz ν dt r z εr εz =
      ((Ur r z - ν / r) * dt + Real.sqrt (2 * ν * dt) * εr,
        Uz r z * dt + Real.sqrt (2 * ν * dt) * εz) := rfl

/-- Deterministic difference quotient of `axisymmetricDiscreteStep` away from the axis `r = 0`,
and its `dt → 0⁺` limit `(Ur r z - ν / r, Uz r z)`. -/
theorem tendsto_axisymmetricDiscreteStep_deriv
    (Ur Uz : ℝ → ℝ → ℝ) (ν r z : ℝ) (hr : r ≠ 0) :
    (∀ dt : ℝ, dt ≠ 0 →
      dt⁻¹ • (axisymmetricDiscreteStep Ur Uz ν dt r z 0 0 - (r, z)) =
        (Ur r z - ν / r, Uz r z)) ∧
    Filter.Tendsto
      (fun dt : ℝ ↦ dt⁻¹ • (axisymmetricDiscreteStep Ur Uz ν dt r z 0 0 - (r, z)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Ur r z - ν / r, Uz r z)) := by
  have hquot : ∀ dt : ℝ, dt ≠ 0 →
      dt⁻¹ • (axisymmetricDiscreteStep Ur Uz ν dt r z 0 0 - (r, z)) =
        (Ur r z - ν / r, Uz r z) := by
    intro dt hdt
    ext <;> simp only [axisymmetricDiscreteStep_def, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    · field_simp [hdt, hr]; ring
    · field_simp [hdt]; ring
  refine ⟨hquot, ?_⟩
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  exact (hquot dt (ne_of_gt hdt)).symm

/-- Burgers-vortex counterexample showing that omitting the base state `(r, z)` in
`paperRawAxiDiscreteStep` violates state consistency `Z_{k+1} → Z_k` as `dt → 0⁺`, whereas
`axisymmetricDiscreteStep` converges to `(r, z)`. -/
theorem exists_counterexample_remark2_axiDiscreteStep :
    ∃ (Ur Uz : ℝ → ℝ → ℝ) (ν r z : ℝ),
      r ≠ 0 ∧ 0 < ν ∧
      Filter.Tendsto
        (fun dt ↦ (paperRawAxiDiscreteStep Ur Uz ν dt r z 0 0).2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
      (0 : ℝ) ≠ z ∧
      Filter.Tendsto
        (fun dt ↦ axisymmetricDiscreteStep Ur Uz ν dt r z 0 0)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (r, z)) := by
  refine ⟨fun r _ ↦ -r, fun _ z ↦ 2 * z, 1, Real.exp 4, 1,
    Real.exp_ne_zero 4, one_pos, ?_, zero_ne_one, ?_⟩
  · have hraw :
        (fun dt ↦ (paperRawAxiDiscreteStep (fun r _ ↦ -r) (fun _ z ↦ 2 * z) 1 dt
          (Real.exp 4) 1 0 0).2) = fun dt : ℝ ↦ 2 * dt :=
      funext fun dt ↦ by simp [paperRawAxiDiscreteStep_def]
    rw [hraw]
    have htend : Filter.Tendsto (fun dt : ℝ ↦ 2 * dt)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * (0 : ℝ))) :=
      (continuous_const.mul continuous_id).continuousWithinAt.tendsto
    simpa using htend
  · have hstep :
        (fun dt ↦ axisymmetricDiscreteStep (fun r _ ↦ -r) (fun _ z ↦ 2 * z) 1 dt
          (Real.exp 4) 1 0 0) =
          fun dt : ℝ ↦ (Real.exp 4 + (-Real.exp 4 - 1 / Real.exp 4) * dt, 1 + 2 * dt) :=
      funext fun dt ↦ by simp [axisymmetricDiscreteStep_def]
    rw [hstep]
    have hcont : Continuous
        (fun dt : ℝ ↦ (Real.exp 4 + (-Real.exp 4 - 1 / Real.exp 4) * dt, 1 + 2 * dt)) := by
      fun_prop
    simpa using (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))).tendsto

/-- Non-vacuity witness instantiating the weak integration-by-parts identity
`integral_fpSpatialOp_mul_eq_integral_mul_fpGenerator`, the `O(dt^(3/2))` frozen-kernel
expansion `integral_frozenKernel_shortTime_isBigO_of_hasCompactSupport`, and the first-order
short-time weak Taylor expansion `fokkerPlanck_weakExpansion` on the unit-diffusivity heat
kernel `frozenFokkerPlanckKernel 0 1 0` and a smooth compactly supported bump function. -/
theorem witness_weakExpansion_bump :
    ∃ φ : ℝ → ℝ,
      HasCompactSupport φ ∧
      ContDiff ℝ 3 φ ∧
      φ 0 = 1 ∧
      (∫ y, fpSpatialOp 0 1 0 (frozenFokkerPlanckKernel 0 1 0 1) y * φ y =
        ∫ y, frozenFokkerPlanckKernel 0 1 0 1 y * fpGenerator 0 1 0 φ y) ∧
      (fun dt ↦
        (∫ y, frozenFokkerPlanckKernel 0 1 0 dt (y - 0) * φ y) -
          (φ 0 + dt * fpGenerator 0 1 0 φ 0))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ (3 / 2 : ℝ)) ∧
      (fun dt ↦
        (∫ y, frozenFokkerPlanckKernel 0 1 0 dt (y - 0) * φ y) -
          (φ 0 + dt * fpGenerator 0 1 0 φ 0))
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt) := by
  let bBump : ContDiffBump (0 : ℝ) := default
  let pHeat : ℝ → ℝ → ℝ → ℝ := fun dt x y ↦ frozenFokkerPlanckKernel 0 1 0 dt (y - x)
  have hb3 : ContDiff ℝ 3 bBump := bBump.contDiff
  have hp : ContDiff ℝ 2 (frozenFokkerPlanckKernel 0 1 0 1) := by
    unfold frozenFokkerPlanckKernel; fun_prop
  have hp_time : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ y : ℝ,
      HasDerivAt (fun u ↦ pHeat u 0 y) (fpSpatialOp 0 1 0 (pHeat s 0) y) s := by
    intro s hs y
    have h1 := (hasDerivAt_frozenFokkerPlanckKernel_time 0 1 0 s (y - 0)
      zero_lt_one hs.1).differentiableAt.hasDerivAt
    have h2 := frozenFokkerPlanckKernel_solves_fpSpatialOp (β := 0) (α := 1) (γ := 0)
      (y := y - 0) zero_lt_one hs.1
    have hslice : pHeat s 0 = frozenFokkerPlanckKernel 0 1 0 s := funext fun z ↦ by simp [pHeat]
    rw [h2] at h1; simpa [pHeat, hslice] using h1
  have hp_cd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ContDiff ℝ 2 (pHeat s 0) := fun s _ ↦ by
    unfold pHeat frozenFokkerPlanckKernel; fun_prop
  have hp_op_cont : ContinuousOn (fun q : ℝ × ℝ ↦ fpSpatialOp 0 1 0 (pHeat q.1 0) q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
    refine ContinuousOn.congr (f := fun q : ℝ × ℝ ↦ frozenFokkerPlanckKernel 0 1 0 q.1 q.2 *
        (-(1 / (2 * q.1)) + q.2 ^ 2 / (2 * q.1 ^ 2))) ?_ fun q hq ↦ ?_
    · unfold frozenFokkerPlanckKernel
      intro q hq
      have hq1 : q.1 ≠ 0 := hq.1.1.ne'
      have h2q1 : 2 * q.1 ≠ 0 := by have := hq.1.1; positivity
      have h21q1 : 2 * 1 * q.1 ≠ 0 := by have := hq.1.1; positivity
      have h2q1sq : 2 * q.1 ^ 2 ≠ 0 := by have := hq.1.1; positivity
      have hsqrt : Real.sqrt (2 * Real.pi * 1 * q.1) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by have := hq.1.1; positivity)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    · have hslice : pHeat q.1 0 = frozenFokkerPlanckKernel 0 1 0 q.1 :=
        funext fun z ↦ by simp [pHeat]
      have h2 := frozenFokkerPlanckKernel_solves_fpSpatialOp (β := 0) (α := 1) (γ := 0)
        (y := q.2) zero_lt_one hq.1.1
      have h3 := (hasDerivAt_frozenFokkerPlanckKernel_time 0 1 0 q.1 q.2
        zero_lt_one hq.1.1).deriv
      change fpSpatialOp (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (pHeat q.1 0) q.2 = _
      rw [hslice, ← h2, h3]; ring
  have hI_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∫ y, pHeat s 0 y * bBump y)
        (∫ y, pHeat t 0 y * fpGenerator 0 1 0 bBump y) t :=
    fun t ht ↦ hasDerivAt_integral_mul_of_fpSpatialOp ht hp_time hp_cd hp_op_cont
      contDiff_const contDiff_const continuous_zero bBump.hasCompactSupport bBump.contDiff
  have hgen_cont : Continuous (fpGenerator 0 1 0 bBump) := by
    have hb_d1 : ContDiff ℝ 2 (deriv bBump) :=
      (contDiff_succ_iff_deriv.mp (hb3 : ContDiff ℝ (2 + 1) bBump)).2.2
    have hfun : fpGenerator 0 1 0 bBump = fun y ↦ (1 / 2 : ℝ) * deriv (deriv bBump) y :=
      funext fun y ↦ by simp [fpGenerator_apply]
    rw [hfun]
    exact continuous_const.mul (contDiff_one_deriv_of_contDiff_two hb_d1).continuous
  have hgen_supp : HasCompactSupport (fpGenerator 0 1 0 bBump) := by
    obtain ⟨R, _, htsupp⟩ := exists_pos_tsupport_subset_Ioo bBump.hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      fun y hy ↦ ?_
    by_contra hnot
    obtain ⟨h1, h2, h3⟩ := deriv_eq_zero_of_notMem_Ioo htsupp fun h ↦ hnot ⟨h.1.le, h.2.le⟩
    exact hy (by simp [fpGenerator_apply, h1, h2, h3])
  have hweak_exp :
      (fun dt ↦
        (∫ y, frozenFokkerPlanckKernel 0 1 0 dt (y - 0) * bBump y) -
          (bBump 0 + dt * fpGenerator 0 1 0 bBump 0))
        =o[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt) :=
    fokkerPlanck_weakExpansion (p := pHeat) (b := 0) (a := 1) (S := 0) (φ := bBump)
      (x := 0) (T := 1) zero_lt_one
      (tendsto_integral_frozenKernel_zero zero_lt_one bBump.hasCompactSupport bBump.continuous)
      hI_deriv (tendsto_integral_frozenKernel_zero zero_lt_one hgen_supp hgen_cont)
  refine ⟨bBump, bBump.hasCompactSupport, hb3,
    bBump.one_of_mem_closedBall (Metric.mem_closedBall_self bBump.rIn_pos.le),
    integral_fpSpatialOp_mul_eq_integral_mul_fpGenerator hp contDiff_const contDiff_const
      continuous_zero bBump.hasCompactSupport bBump.contDiff,
    integral_frozenKernel_shortTime_isBigO_of_hasCompactSupport (b := 0) (a := 1) (S := 0)
      (by norm_num : (0 : ℝ) < (1 : ℝ → ℝ) 0) bBump.hasCompactSupport hb3,
    hweak_exp⟩

end Papers.arxiv_2602_01071
