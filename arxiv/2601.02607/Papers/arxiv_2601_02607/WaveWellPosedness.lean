module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.Backstepping
public import Papers.arxiv_2601_02607.LyapunovStability
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Sobolev Well-Posedness and Exponential Stability of the Closed-Loop Wave-PDE Error System

Complete constructive formalization under standard Lean axioms of the well-posedness and
exponential stability parts of Lemma 2 (`\label{Lema:2}`, `\eqref{eq:30}`–`\eqref{eq:35}`) of
Muchave, Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`), *Extremum Seeking Control for
Wave-PDE Actuation with Distributed Effects*, on the canonical Sobolev carriers
`TauCeti.W1p volume ⟨Ioo 0 D, isOpen_Ioo⟩ 2` ($H^1(0, D)$) and
`MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo 0 D))` ($L^2(0, D)$):
- Canonical Sobolev state energy `sobolevEnergyOmega` (`\eqref{eq:35}`), transformed scalar
  state `sobolevBacksteppingZ` (`\eqref{eq:31}`), ideal boundary feedback law
  `sobolevIdealControlLaw` (`\eqref{eq:30}`), zero-order Dirichlet compatibility
  `IsCompatibleH1InitialData`, and genuine PDE weak solution structure
  `IsWeakClosedLoopErrorSolution` (`\eqref{eq:20}`–`\eqref{eq:23}`, `\eqref{eq:30}`).
- Compatibility bridge from smooth classical closed-loop solutions (`IsDistributedErrorSystem`)
  to `IsWeakClosedLoopErrorSolution` with `sobolevEnergyOmega = stateEnergyOmega`.
- Uniqueness of weak solutions via an elementary triple-time-integral passive wave energy
  argument (`weakClosedLoopErrorSolution_unique`).

## Main declarations

- `Papers.arxiv_2601_02607.sobolevEnergyOmega`,
  `Papers.arxiv_2601_02607.sobolevBacksteppingZ`,
  `Papers.arxiv_2601_02607.sobolevIdealControlLaw`,
  `Papers.arxiv_2601_02607.IsCompatibleH1InitialData`,
  `Papers.arxiv_2601_02607.IsWeakClosedLoopErrorSolution`:
  canonical Sobolev closed-loop energy, controller, compatibility, and PDE weak solution.
- `Papers.arxiv_2601_02607.exists_weakClosedLoopErrorSolution_of_smooth`:
  canonical embedding of smooth classical closed-loop solutions into weak solutions.
- `Papers.arxiv_2601_02607.weakClosedLoopErrorSolution_unique`:
  uniqueness of weak solutions on $[0, \infty)$.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1, Lemma 2 (`\label{Lema:2}`, lines 481–514, `\eqref{eq:30}`–`\eqref{eq:35}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

noncomputable section

/-! ### Section 1: Canonical Sobolev Definitions and Genuine PDE Weak Solution Structure -/

/-- Canonical Sobolev closed-loop state energy
$\Omega = |\vartheta|^2 + \|\partial_x u\|_{L^2(0, D)}^2 + \|v\|_{L^2(0, D)}^2$
(`\eqref{eq:35}`). -/
def sobolevEnergyOmega (D : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) : ℝ :=
  ϑ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖v‖ ^ 2

theorem sobolevEnergyOmega_def (D : ℝ) :
    sobolevEnergyOmega D = fun ϑ u v ↦ ϑ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖v‖ ^ 2 := by rfl

@[simp, grind =] theorem sobolevEnergyOmega_apply (D : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    sobolevEnergyOmega D ϑ u v = ϑ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖v‖ ^ 2 := by rfl

/-- Non-negativity of `sobolevEnergyOmega`. -/
theorem sobolevEnergyOmega_nonneg (D : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    0 ≤ sobolevEnergyOmega D ϑ u v := by
  rw [sobolevEnergyOmega_apply]; positivity

/-- Canonical Sobolev backstepping scalar state
$Z = \vartheta - g'(D) c_0 \int_0^D u(y)\,dy + \int_0^D g(y) v(y)\,dy$ (`\eqref{eq:31}`). -/
def sobolevBacksteppingZ (D c₀ : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) : ℝ :=
  ϑ - deriv (backsteppingG D) D * c₀ * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u y) +
    ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v y

theorem sobolevBacksteppingZ_def (D c₀ : ℝ) :
    sobolevBacksteppingZ D c₀ = fun ϑ u v ↦
      ϑ - deriv (backsteppingG D) D * c₀ * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u y) +
        ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v y := by rfl

@[simp, grind =] theorem sobolevBacksteppingZ_apply (D c₀ : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    sobolevBacksteppingZ D c₀ ϑ u v =
      ϑ - deriv (backsteppingG D) D * c₀ * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u y) +
        ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v y := by rfl

/-- Canonical Sobolev ideal boundary feedback control law
$U = \overline{K} Z - c_0 \int_0^D v(y)\,dy$ (`\eqref{eq:30}`). -/
def sobolevIdealControlLaw (D c₀ KBar : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) : ℝ :=
  KBar * sobolevBacksteppingZ D c₀ ϑ u v - c₀ * ∫ y in Ioo (0 : ℝ) D, v y

theorem sobolevIdealControlLaw_def (D c₀ KBar : ℝ) :
    sobolevIdealControlLaw D c₀ KBar = fun ϑ u v ↦
      KBar * sobolevBacksteppingZ D c₀ ϑ u v - c₀ * ∫ y in Ioo (0 : ℝ) D, v y := by rfl

@[simp, grind =] theorem sobolevIdealControlLaw_apply (D c₀ KBar : ℝ) (ϑ : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    sobolevIdealControlLaw D c₀ KBar ϑ u v =
      KBar * sobolevBacksteppingZ D c₀ ϑ u v - c₀ * ∫ y in Ioo (0 : ℝ) D, v y := by rfl

/-- Zero-order Dirichlet boundary compatibility at $x = D$ for initial data
$(\vartheta_0, u_0, v_0) \in \mathbb{R} \times H^1(0, D) \times L^2(0, D)$:
$u_0(D) = U(\vartheta_0, u_0, v_0)$ (`\eqref{eq:23}`, `\eqref{eq:30}`). -/
def IsCompatibleH1InitialData (D c₀ KBar : ℝ) (hD : 0 < D) (ϑ₀ : ℝ)
    (u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) : Prop :=
  TauCeti.W1p.intervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
    sobolevIdealControlLaw D c₀ KBar ϑ₀ u₀ v₀

theorem isCompatibleH1InitialData_def (D c₀ KBar : ℝ) (hD : 0 < D) (ϑ₀ : ℝ)
    (u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    IsCompatibleH1InitialData D c₀ KBar hD ϑ₀ u₀ v₀ =
      (TauCeti.W1p.intervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
        sobolevIdealControlLaw D c₀ KBar ϑ₀ u₀ v₀) := by rfl

@[simp, grind =] theorem isCompatibleH1InitialData_iff (D c₀ KBar : ℝ) (hD : 0 < D) (ϑ₀ : ℝ)
    (u₀ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v₀ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    IsCompatibleH1InitialData D c₀ KBar hD ϑ₀ u₀ v₀ ↔
      TauCeti.W1p.intervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
        sobolevIdealControlLaw D c₀ KBar ϑ₀ u₀ v₀ := by rfl

/-- Genuine PDE weak solution on $[0, \infty)$ of the closed-loop distributed wave-PDE/ODE error
system (`\eqref{eq:20}`–`\eqref{eq:23}`) interconnected with the boundary feedback controller
`\eqref{eq:30}`–`\eqref{eq:31}` in $\mathbb{R} \times H^1(0, D) \times L^2(0, D)$. -/
structure IsWeakClosedLoopErrorSolution (D c₀ KBar : ℝ) (hD : 0 < D)
    (ϑ : ℝ → ℝ)
    (u : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
    (v : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))) : Prop where
  /-- Continuity of $\vartheta$ on $[0, \infty)$. -/
  continuousOn_vartheta : ContinuousOn ϑ (Ici 0)
  /-- Continuity of $u$ on $[0, \infty)$ in $H^1(0, D)$. -/
  continuousOn_u : ContinuousOn u (Ici 0)
  /-- Continuity of $v = \partial_t u$ on $[0, \infty)$ in $L^2(0, D)$. -/
  continuousOn_v : ContinuousOn v (Ici 0)
  /-- Scalar error ODE $\dot{\vartheta}(t) = \int_0^D u(y, t)\,dy$ (`\eqref{eq:20}`). -/
  dot_vartheta : ∀ t ≥ 0,
    HasDerivWithinAt ϑ (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) (Ici 0) t
  /-- Weak kinematic relation $\partial_t u = v$ on $(0, D) \times [0, \infty)$. -/
  weak_dt_u : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ t ≥ 0,
    (∫ y in Ioo (0 : ℝ) D,
      (TauCeti.W1p.value (u t) y - TauCeti.W1p.value (u 0) y) * φ y) =
    ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, v s y * φ y
  /-- Weak wave equation $\partial_t v = \partial_{xx} u$ combined with the homogeneous Neumann
  boundary condition $\partial_x u(0, t) = 0$ (`\eqref{eq:21}`–`\eqref{eq:22}`). -/
  weak_wave_neumann : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ψ D = 0 → ∀ t ≥ 0,
    (∫ y in Ioo (0 : ℝ) D, (v t y - v 0 y) * ψ y) =
    -∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u s) y * deriv ψ y
  /-- Closed-loop Dirichlet boundary actuation $u(D, t) = U(t)$ (`\eqref{eq:23}`,
  `\eqref{eq:30}`). -/
  dirichlet_D : ∀ t ≥ 0,
    TauCeti.W1p.intervalRepresentativeL hD (u t) ⟨D, right_mem_Icc.mpr hD.le⟩ =
      sobolevIdealControlLaw D c₀ KBar (ϑ t) (u t) (v t)

/-- Every weak closed-loop solution satisfies zero-order Dirichlet compatibility at $t = 0$. -/
theorem IsWeakClosedLoopErrorSolution.isCompatibleH1InitialData {D c₀ KBar : ℝ} {hD : 0 < D}
    {ϑ : ℝ → ℝ} {u : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2}
    {v : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))}
    (hSol : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ u v) :
    IsCompatibleH1InitialData D c₀ KBar hD (ϑ 0) (u 0) (v 0) :=
  hSol.dirichlet_D 0 le_rfl

/-! ### Internal Sobolev Measure & Integration-by-Parts Helpers -/

private abbrev H1Ioo (D : ℝ) := TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2
private abbrev L2Ioo (D : ℝ) := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))

private theorem intervalIntegral_zero_eq_setIntegral_Ioo {D : ℝ} (hD : 0 ≤ D) (f : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..D, f y) = ∫ y in Ioo (0 : ℝ) D, f y := by
  rw [intervalIntegral.integral_of_le hD, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private theorem memLp_Ioo_of_continuousOn {D : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) D)) : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2

private theorem integrable_lp_Ioo {D : ℝ} (v : L2Ioo D) :
    Integrable v (volume.restrict (Ioo (0 : ℝ) D)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) D)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (Lp.memLp v).integrable one_le_two

private theorem integrable_lp_mul_cont_Ioo {D : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (v : L2Ioo D) :
    Integrable (fun y ↦ v y * φ y) (volume.restrict (Ioo (0 : ℝ) D)) :=
  (Lp.memLp v).integrable_mul (memLp_Ioo_of_continuousOn (D := D) hφ.continuousOn)

private theorem setIntegral_lp_sub_mul {D : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (v₁ v₂ : L2Ioo D) :
    (∫ y in Ioo (0 : ℝ) D, (v₁ - v₂) y * φ y) =
      (∫ y in Ioo (0 : ℝ) D, v₁ y * φ y) - ∫ y in Ioo (0 : ℝ) D, v₂ y * φ y := by
  rw [← integral_sub (integrable_lp_mul_cont_Ioo hφ v₁) (integrable_lp_mul_cont_Ioo hφ v₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v₁ v₂] with y hy
  rw [hy, Pi.sub_apply, sub_mul]

private theorem setIntegral_lp_sub {D : ℝ} (v₁ v₂ : L2Ioo D) :
    (∫ y in Ioo (0 : ℝ) D, (v₁ - v₂) y) =
      (∫ y in Ioo (0 : ℝ) D, v₁ y) - ∫ y in Ioo (0 : ℝ) D, v₂ y := by
  rw [← integral_sub (integrable_lp_Ioo v₁) (integrable_lp_Ioo v₂)]
  exact integral_congr_ae (Lp.coeFn_sub v₁ v₂)

private theorem setIntegral_lp_pointwise_sub_mul {D : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (v₁ v₂ : L2Ioo D) :
    (∫ y in Ioo (0 : ℝ) D, (v₁ y - v₂ y) * φ y) =
      (∫ y in Ioo (0 : ℝ) D, v₁ y * φ y) - ∫ y in Ioo (0 : ℝ) D, v₂ y * φ y := by
  rw [← setIntegral_lp_sub_mul hφ v₁ v₂]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v₁ v₂] with y hy
  rw [hy, Pi.sub_apply]

private theorem setIntegral_zero_lp_mul {D : ℝ} (φ : ℝ → ℝ) :
    (∫ y in Ioo (0 : ℝ) D, (0 : L2Ioo D) y * φ y) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))] with y hy
  rw [hy, Pi.zero_apply, zero_mul]

private theorem continuous_integral_mul_lp_Ioo {D : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (fun v : L2Ioo D ↦ ∫ y in Ioo (0 : ℝ) D, v y * φ y) := by
  have hφLp := memLp_Ioo_of_continuousOn (D := D) hφ.continuousOn
  let φL2 : L2Ioo D := hφLp.toLp φ
  have hEq : (fun v : L2Ioo D ↦ ∫ y in Ioo (0 : ℝ) D, v y * φ y) =
      fun v ↦ @inner ℝ _ _ v φL2 := by
    ext v; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hφLp.coeFn_toLp] with y hy
    simp [φL2, hy, RCLike.inner_apply, mul_comm]
  rw [hEq]; exact continuous_id.inner continuous_const

private def mkW1pIoo {D : ℝ} {u u' : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ u u' 1) : H1Ioo D :=
  TauCeti.W1p.mk (hu.toLp u) (hu'.toLp u') <| by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hd.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]

private theorem value_mkW1pIoo {D : ℝ} {u u' : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ u u' 1) :
    TauCeti.W1p.value (mkW1pIoo hu hu' hd) = hu.toLp u := TauCeti.W1p.value_mk _ _ _

private theorem gradient_mkW1pIoo {D : ℝ} {u u' : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ u u' 1) :
    TauCeti.W1p.gradient (mkW1pIoo hu hu' hd) = hu'.toLp u' := TauCeti.W1p.gradient_mk _ _ _

private theorem intervalRepresentativeL_mkW1pIoo_eq {D : ℝ} (hD : 0 < D) {u u' : ℝ → ℝ}
    (huCont : ContinuousOn u (Icc (0 : ℝ) D))
    (hu' : MemLp u' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ u u' 1) :
    TauCeti.W1p.intervalRepresentativeL hD
      (mkW1pIoo (memLp_Ioo_of_continuousOn huCont) hu' hd) =
      ⟨fun x : Icc (0 : ℝ) D ↦ u x.1,
        huCont.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
  rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, value_mkW1pIoo]
  filter_upwards [(memLp_Ioo_of_continuousOn huCont).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with y hy hyIoo
  rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyIoo)]

private theorem continuous_toLp_Ioo_of_continuous {D : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g))
    (hMem : ∀ t, MemLp (fun y ↦ g y t) 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    Continuous (fun t : ℝ ↦ (hMem t).toLp (fun y ↦ g y t)) := by
  let G : C(ℝ, C(Icc (0 : ℝ) D, ℝ)) :=
    ContinuousMap.curry ⟨fun p : ℝ × Icc (0 : ℝ) D ↦ g p.2.1 p.1,
      hg.comp (continuous_subtype_val.comp continuous_snd |>.prodMk continuous_fst)⟩
  rw [continuous_iff_continuousAt]
  intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  let Cvol : ℝ := volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ + 1
  have hCvol : 0 < Cvol := by positivity
  obtain ⟨δ, hδ, hG⟩ := Metric.continuousAt_iff.mp (G.continuous.continuousAt (x := t₀))
    (ε / Cvol) (div_pos hε hCvol)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub (hMem t) (hMem t₀)]
  have hBound : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) D),
      ‖((fun y ↦ g y t) - fun y ↦ g y t₀) y‖ ≤ ‖G t - G t₀‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (G t - G t₀).norm_coe_le_norm ⟨y, Ioo_subset_Icc_self hy⟩
  have hLpLe := MemLp.norm_toLp_le_measureReal_rpow_mul (p := 2) (by norm_num)
    measure_Ioo_lt_top.ne ((hMem t).sub (hMem t₀)) hBound
  simp only [ENNReal.toReal_ofNat] at hLpLe
  have hGlt : ‖G t - G t₀‖ < ε / Cvol := by simpa [dist_eq_norm] using hG ht
  have h1 : volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ * ‖G t - G t₀‖ < Cvol * (ε / Cvol) := by
    have hle1 : volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ ≤ Cvol := by dsimp [Cvol]; linarith
    exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hGlt hCvol)
  exact hLpLe.trans_lt (by simpa [mul_div_cancel₀ _ hCvol.ne'] using h1)

private theorem integral_contDiff_mul_gradient_eq_sub {D : ℝ} (hD : 0 < D)
    (u : H1Ioo D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ y in Ioo (0 : ℝ) D, φ y * TauCeti.W1p.gradient u y) =
      φ D * TauCeti.W1p.intervalRepresentativeL hD u ⟨D, right_mem_Icc.mpr hD.le⟩ -
      φ 0 * TauCeti.W1p.intervalRepresentativeL hD u ⟨0, left_mem_Icc.mpr hD.le⟩ -
      ∫ y in Ioo (0 : ℝ) D,
        deriv φ y * TauCeti.W1p.intervalRepresentativeL hD u (projIcc 0 D hD.le y) := by
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hibp := hw.integral_deriv_smul_eq_sub (integrable_lp_Ioo (TauCeti.W1p.gradient u))
    (((TauCeti.W1p.intervalRepresentativeL hD u).continuous.comp continuous_projIcc).continuousOn)
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u) hD.le hφ
  simp only [smul_eq_mul, Function.comp_apply, intervalIntegral_zero_eq_setIntegral_Ioo hD.le,
    projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le),
    projIcc_of_mem hD.le (right_mem_Icc.mpr hD.le)] at hibp
  linarith

private theorem setIntegral_value_mul_eq_rep {D : ℝ} (hD : 0 < D) (u : H1Ioo D) (φ : ℝ → ℝ) :
    (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u y * φ y) =
      ∫ y in Ioo (0 : ℝ) D,
        TauCeti.W1p.intervalRepresentativeL hD u (projIcc 0 D hD.le y) * φ y := by
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u] with y hy
  rw [hy]

private theorem setIntegral_value_eq_rep {D : ℝ} (hD : 0 < D) (u : H1Ioo D) :
    (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u y) =
      ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.intervalRepresentativeL hD u (projIcc 0 D hD.le y) :=
  integral_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u)

private theorem hasDerivWithinAt_Ici_integral_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) (Ici 0) t := by
  let gExt : ℝ → ℝ := fun s ↦ g (max s 0)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hd : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, gExt s) (gExt t) (Ici 0) t :=
    (intervalIntegral.integral_hasDerivAt_right (hgExt.intervalIntegrable 0 t)
      (hgExt.stronglyMeasurableAtFilter _ _) hgExt.continuousAt).hasDerivWithinAt
  have hEqOn : EqOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, gExt s) (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s)
      (Ici 0) := fun τ hτ ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      simp [gExt, max_eq_left (uIcc_of_le hτ ▸ hs).1]
  simpa [gExt, max_eq_left ht] using hd.congr hEqOn.symm (hEqOn ht).symm

private theorem eq_on_Ici_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 :=
  Convex.is_const_of_fderivWithin_eq_zero (convex_Ici 0)
    (fun s hs ↦ (hd s hs).differentiableWithinAt)
    (fun s hs ↦ by
      simpa using (hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs))
    ht (mem_Ici.mpr le_rfl)

private theorem hasDerivWithinAt_Ici_unique {g : ℝ → ℝ} {a b t : ℝ} (ht : 0 ≤ t)
    (h1 : HasDerivWithinAt g a (Ici 0) t) (h2 : HasDerivWithinAt g b (Ici 0) t) : a = b :=
  (h1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans (h2.derivWithin (uniqueDiffOn_Ici 0 t ht))

private theorem continuous_uncurry_primitive_right {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun x t ↦ ∫ s in (0 : ℝ)..t, f x s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun p : ℝ × ℝ ↦ f p.1)
    (hf.comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)) continuous_snd

private theorem continuous_uncurry_primitive_left {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun x t ↦ ∫ y in (0 : ℝ)..x, f y t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (f := fun p : ℝ × ℝ ↦ fun y ↦ f y p.2)
    (hf.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst

private theorem contDiff_partial_fst {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ deriv (fun z ↦ f z t) x) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) :=
    (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const
  have hEq : (Function.uncurry fun x t ↦ deriv (fun z ↦ f z t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext p
    have hp : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
  rw [hEq]; exact h1

private theorem contDiff_partial_snd {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun x t ↦ deriv (fun s ↦ f x s) t) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) :=
    (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const
  have hEq : (Function.uncurry fun x t ↦ deriv (fun s ↦ f x s) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext p
    have hp : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
  rw [hEq]; exact h1

private theorem intervalIntegral_swap_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap <|
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem eq_zero_on_Icc_of_integral_eq_zero {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) (h0 : (∫ x in (0 : ℝ)..D, f x) = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) : f x = 0 := by
  rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    at h0
  have hae : f =ᵐ[volume.restrict (Icc (0 : ℝ) D)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ hnn y) hf.continuousOn.integrableOn_Icc).mp h0
  have hSub : Icc (0 : ℝ) D ⊆ closure (interior (Icc (0 : ℝ) D)) := by
    rw [interior_Icc, closure_Ioo hD.ne]
  exact Measure.eqOn_of_ae_eq hae hf.continuousOn continuousOn_const hSub hx

/-! ### Smooth Classical Closed-Loop Solution Bridge -/

/-- Every smooth classical closed-loop solution (`IsDistributedErrorSystem` with
`ContDiff ℝ 2 (Function.uncurry u_cl)`) canonically induces an `IsWeakClosedLoopErrorSolution`
whose Sobolev energy `sobolevEnergyOmega` coincides identically with `stateEnergyOmega`. -/
theorem exists_weakClosedLoopErrorSolution_of_smooth {D c₀ KBar : ℝ} (hD : 0 < D)
    {ϑ : ℝ → ℝ} {u_cl : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u_cl (idealControlLaw D c₀ KBar ϑ u_cl))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u_cl)) :
    ∃ (u : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
      (v : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))),
      IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ u v ∧
      (∀ t, ∀ x : Icc (0 : ℝ) D,
        TauCeti.W1p.intervalRepresentativeL hD (u t) x = u_cl x.1 t) ∧
      (∀ t, sobolevEnergyOmega D (ϑ t) (u t) (v t) = stateEnergyOmega D ϑ u_cl t) := by
  have hContU : Continuous (Function.uncurry u_cl) := hSmooth.continuous
  have hDx1 : ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun z ↦ u_cl z t) x) :=
    contDiff_partial_fst (n := 1) hSmooth
  have hDt1 : ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun s ↦ u_cl x s) t) :=
    contDiff_partial_snd (n := 1) hSmooth
  have hDxxCont : Continuous
      (Function.uncurry fun x t ↦ deriv (fun ξ ↦ deriv (fun z ↦ u_cl z t) ξ) x) :=
    (contDiff_partial_fst (n := 0) hDx1).continuous
  have hDttCont : Continuous
      (Function.uncurry fun x t ↦ deriv (fun τ ↦ deriv (fun s ↦ u_cl x s) τ) t) :=
    (contDiff_partial_snd (n := 0) hDt1).continuous
  have huContSlice : ∀ t, Continuous (fun y ↦ u_cl y t) := fun t ↦
    hContU.comp (continuous_id.prodMk continuous_const)
  have huxContSlice : ∀ t, Continuous (fun y ↦ deriv (fun z ↦ u_cl z t) y) := fun t ↦
    hDx1.continuous.comp (continuous_id.prodMk continuous_const)
  have hutContSlice : ∀ t, Continuous (fun y ↦ deriv (fun s ↦ u_cl y s) t) := fun t ↦
    hDt1.continuous.comp (continuous_id.prodMk continuous_const)
  have huMem : ∀ t, MemLp (fun y ↦ u_cl y t) 2 (volume.restrict (Ioo (0 : ℝ) D)) := fun t ↦
    memLp_Ioo_of_continuousOn (huContSlice t).continuousOn
  have huxMem : ∀ t,
      MemLp (fun y ↦ deriv (fun z ↦ u_cl z t) y) 2 (volume.restrict (Ioo (0 : ℝ) D)) := fun t ↦
    memLp_Ioo_of_continuousOn (huxContSlice t).continuousOn
  have hutMem : ∀ t,
      MemLp (fun y ↦ deriv (fun s ↦ u_cl y s) t) 2 (volume.restrict (Ioo (0 : ℝ) D)) := fun t ↦
    memLp_Ioo_of_continuousOn (hutContSlice t).continuousOn
  have hWeakX : ∀ t, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (fun y ↦ u_cl y t) (fun y ↦ deriv (fun z ↦ u_cl z t) y) 1 := fun t ↦ by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((huContSlice t).locallyIntegrable.locallyIntegrableOn _)
      ((huxContSlice t).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hd : DifferentiableAt ℝ (fun z ↦ u_cl z t) x :=
      ((hSmooth.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const t))).differentiableAt
    simpa using hd.hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  let u : ℝ → H1Ioo D := fun t ↦ mkW1pIoo (huMem t) (huxMem t) (hWeakX t)
  let v : ℝ → L2Ioo D := fun t ↦ (hutMem t).toLp (fun y ↦ deriv (fun s ↦ u_cl y s) t)
  have hRep : ∀ t, ∀ x : Icc (0 : ℝ) D,
      TauCeti.W1p.intervalRepresentativeL hD (u t) x = u_cl x.1 t := fun t x ↦
    DFunLike.congr_fun (intervalRepresentativeL_mkW1pIoo_eq hD
      (huContSlice t).continuousOn (huxMem t) (hWeakX t)) x
  have hCont_u : Continuous u := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, TauCeti.W1p.tendsto_iff_value_gradient]
    exact ⟨by simpa only [u, value_mkW1pIoo] using
        (continuous_toLp_Ioo_of_continuous hContU huMem).continuousAt.tendsto,
      by simpa only [u, gradient_mkW1pIoo] using
        (continuous_toLp_Ioo_of_continuous hDx1.continuous huxMem).continuousAt.tendsto⟩
  have hValInt : ∀ t (φ : ℝ → ℝ),
      (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y * φ y) =
        ∫ y in (0 : ℝ)..D, u_cl y t * φ y := fun t φ ↦ by
    rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [(huMem t).coeFn_toLp] with y hy; simp [u, value_mkW1pIoo, hy]
  have hValInt1 : ∀ t,
      (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) = ∫ y in (0 : ℝ)..D, u_cl y t :=
    fun t ↦ by simpa using hValInt t (fun _ ↦ 1)
  have hvInt : ∀ t (φ : ℝ → ℝ),
      (∫ y in Ioo (0 : ℝ) D, v t y * φ y) =
        ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u_cl y s) t * φ y := fun t φ ↦ by
    rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [(hutMem t).coeFn_toLp] with y hy; simp [v, hy]
  refine ⟨u, v, ?_, hRep, ?_⟩
  · refine
      { continuousOn_vartheta := fun t ht ↦
          (hSys.dot_vartheta t ht).continuousAt.continuousWithinAt
        continuousOn_u := hCont_u.continuousOn
        continuousOn_v := (continuous_toLp_Ioo_of_continuous hDt1.continuous hutMem).continuousOn
        dot_vartheta := fun t ht ↦ by
          rw [hValInt1 t]; exact (hSys.dot_vartheta t ht).hasDerivWithinAt
        weak_dt_u := fun φ hφ t ht ↦ ?_
        weak_wave_neumann := fun ψ hψ hψD t ht ↦ ?_
        dirichlet_D := fun t ht ↦ ?_ }
    · rw [setIntegral_lp_pointwise_sub_mul hφ, hValInt t φ, hValInt 0 φ,
        ← intervalIntegral.integral_sub
          ((show Continuous fun y ↦ u_cl y t * φ y from (huContSlice t).mul hφ).intervalIntegrable
            0 D)
          ((show Continuous fun y ↦ u_cl y 0 * φ y from (huContSlice 0).mul hφ).intervalIntegrable
            0 D)]
      simp_rw [hvInt _ φ]
      rw [intervalIntegral_swap_of_continuous
        (F := fun s y ↦ deriv (fun r ↦ u_cl y r) s * φ y)
        ((hDt1.continuous.comp (continuous_snd.prodMk continuous_fst)).mul
          (hφ.comp continuous_snd)) 0 t 0 D]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [← sub_mul, intervalIntegral.integral_mul_const]
      congr 1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (((hSmooth.differentiable (by decide)).comp
          ((differentiable_const y).prodMk differentiable_id)).differentiableAt).hasDerivAt)
        ((hDt1.continuous.comp
          ((continuous_const (y := y)).prodMk continuous_id)).intervalIntegrable 0 t)).symm
    · rw [setIntegral_lp_pointwise_sub_mul hψ.continuous, hvInt t ψ, hvInt 0 ψ,
        ← intervalIntegral.integral_sub
          ((show Continuous fun y ↦ deriv (fun s ↦ u_cl y s) t * ψ y from
            (hutContSlice t).mul hψ.continuous).intervalIntegrable 0 D)
          ((show Continuous fun y ↦ deriv (fun s ↦ u_cl y s) 0 * ψ y from
            (hutContSlice 0).mul hψ.continuous).intervalIntegrable 0 D)]
      have hFTC : (∫ y in (0 : ℝ)..D,
            (deriv (fun r ↦ u_cl y r) t * ψ y - deriv (fun r ↦ u_cl y r) 0 * ψ y)) =
          ∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..D,
            deriv (fun τ ↦ deriv (fun r ↦ u_cl y r) τ) s * ψ y := by
        rw [intervalIntegral_swap_of_continuous
          (F := fun s y ↦ deriv (fun τ ↦ deriv (fun r ↦ u_cl y r) τ) s * ψ y)
          ((hDttCont.comp (continuous_snd.prodMk continuous_fst)).mul
            (hψ.continuous.comp continuous_snd)) 0 t 0 D]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hD.le] at hy
        rw [← sub_mul, intervalIntegral.integral_mul_const]
        congr 1
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hSys.hasDeriv_tt y hy s ((uIcc_of_le ht ▸ hs).1))
          ((hDttCont.comp
            ((continuous_const (y := y)).prodMk continuous_id)).intervalIntegrable 0 t)).symm
      rw [hFTC, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
      have hWave : (∫ y in (0 : ℝ)..D,
            deriv (fun τ ↦ deriv (fun r ↦ u_cl y r) τ) s * ψ y) =
          ∫ y in (0 : ℝ)..D, ψ y * deriv (fun ξ ↦ deriv (fun z ↦ u_cl z s) ξ) y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [hSys.wave_eq y (uIcc_of_le hD.le ▸ hy) s hs0, mul_comm]
      have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun y _ ↦ (hψ.differentiable one_ne_zero y).hasDerivAt)
        (fun y hy ↦ hSys.hasDeriv_xx y (uIcc_of_le hD.le ▸ hy) s hs0)
        ((hψ.continuous_deriv le_rfl).intervalIntegrable 0 D)
        ((hDxxCont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D)
      have hGradInt : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u s) y * deriv ψ y) =
          ∫ y in (0 : ℝ)..D, deriv ψ y * deriv (fun z ↦ u_cl z s) y := by
        rw [intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
        refine integral_congr_ae ?_
        filter_upwards [(huxMem s).coeFn_toLp] with y hy
        simp [u, gradient_mkW1pIoo, hy, mul_comm]
      rw [hWave, hIBP, hψD, hSys.neumann_zero s hs0, hGradInt]; ring
    · rw [hRep t ⟨D, right_mem_Icc.mpr hD.le⟩, hSys.dirichlet_D t ht,
        idealControlLaw_apply, sobolevIdealControlLaw_apply,
        backsteppingZ_apply, sobolevBacksteppingZ_apply, hValInt1 t]
      have hGInt : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) =
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u_cl y s) t := by
        simpa [mul_comm] using hvInt t (backsteppingG D)
      have hv1 : (∫ y in Ioo (0 : ℝ) D, v t y) =
          ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u_cl y s) t := by simpa using hvInt t (fun _ ↦ 1)
      rw [hGInt, hv1]
  · intro t
    rw [sobolevEnergyOmega_apply, stateEnergyOmega_apply]
    have hGradSq : ‖TauCeti.W1p.gradient (u t)‖ ^ 2 =
        ∫ y in (0 : ℝ)..D, deriv (fun z ↦ u_cl z t) y ^ 2 := by
      rw [show TauCeti.W1p.gradient (u t) = (huxMem t).toLp _ from gradient_mkW1pIoo _ _ _,
        MemLp.norm_toLp_sq, intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
      simp [Real.norm_eq_abs, sq_abs]
    have hvSq : ‖v t‖ ^ 2 = ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u_cl y s) t ^ 2 := by
      rw [MemLp.norm_toLp_sq, intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hGradSq, hvSq]

/-! ### Section 2: Uniqueness of Weak Solutions (Elementary Triple-Time-Integral Energy Method) -/

private theorem sobolevBacksteppingZ_sub (D c₀ : ℝ) (ϑ₁ ϑ₂ : ℝ)
    (u₁ u₂ : H1Ioo D) (v₁ v₂ : L2Ioo D) :
    sobolevBacksteppingZ D c₀ (ϑ₁ - ϑ₂) (u₁ - u₂) (v₁ - v₂) =
      sobolevBacksteppingZ D c₀ ϑ₁ u₁ v₁ - sobolevBacksteppingZ D c₀ ϑ₂ u₂ v₂ := by
  simp only [sobolevBacksteppingZ_apply]
  have hU : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u₁ - u₂) y) =
      (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u₁ y) -
        ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u₂ y := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    exact setIntegral_lp_sub (TauCeti.W1p.value u₁) (TauCeti.W1p.value u₂)
  have hContG : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
  have hV : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * (v₁ - v₂) y) =
      (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₁ y) -
        ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₂ y := by
    simpa only [mul_comm (backsteppingG D _)] using setIntegral_lp_sub_mul hContG v₁ v₂
  rw [hU, hV]; ring

private theorem sobolevIdealControlLaw_sub (D c₀ KBar : ℝ) (ϑ₁ ϑ₂ : ℝ)
    (u₁ u₂ : H1Ioo D) (v₁ v₂ : L2Ioo D) :
    sobolevIdealControlLaw D c₀ KBar (ϑ₁ - ϑ₂) (u₁ - u₂) (v₁ - v₂) =
      sobolevIdealControlLaw D c₀ KBar ϑ₁ u₁ v₁ -
        sobolevIdealControlLaw D c₀ KBar ϑ₂ u₂ v₂ := by
  simp only [sobolevIdealControlLaw_apply, sobolevBacksteppingZ_sub, setIntegral_lp_sub]; ring

private theorem IsWeakClosedLoopErrorSolution.sub {D c₀ KBar : ℝ} {hD : 0 < D}
    {ϑ₁ ϑ₂ : ℝ → ℝ} {u₁ u₂ : ℝ → H1Ioo D} {v₁ v₂ : ℝ → L2Ioo D}
    (h₁ : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ₁ u₁ v₁)
    (h₂ : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ₂ u₂ v₂) :
    IsWeakClosedLoopErrorSolution D c₀ KBar hD
      (fun t ↦ ϑ₁ t - ϑ₂ t) (fun t ↦ u₁ t - u₂ t) (fun t ↦ v₁ t - v₂ t) where
  continuousOn_vartheta := h₁.continuousOn_vartheta.sub h₂.continuousOn_vartheta
  continuousOn_u := h₁.continuousOn_u.sub h₂.continuousOn_u
  continuousOn_v := h₁.continuousOn_v.sub h₂.continuousOn_v
  dot_vartheta t ht := by
    have hInt : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u₁ t - u₂ t) y) =
        (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u₁ t) y) -
          ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u₂ t) y := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      exact setIntegral_lp_sub (TauCeti.W1p.value (u₁ t)) (TauCeti.W1p.value (u₂ t))
    rw [hInt]; exact (h₁.dot_vartheta t ht).sub (h₂.dot_vartheta t ht)
  weak_dt_u φ hφ t ht := by
    rw [setIntegral_lp_pointwise_sub_mul hφ]
    simp_rw [← TauCeti.W1p.valueL_apply (u₁ _ - u₂ _), map_sub, TauCeti.W1p.valueL_apply,
      setIntegral_lp_sub_mul hφ]
    have hc1 : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v₁ s y * φ y) [[0, t]] :=
      (continuous_integral_mul_lp_Ioo hφ).comp_continuousOn
        (h₁.continuousOn_v.mono fun s hs ↦ (uIcc_of_le ht ▸ hs).1)
    have hc2 : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v₂ s y * φ y) [[0, t]] :=
      (continuous_integral_mul_lp_Ioo hφ).comp_continuousOn
        (h₂.continuousOn_v.mono fun s hs ↦ (uIcc_of_le ht ▸ hs).1)
    have hL1 := h₁.weak_dt_u φ hφ t ht
    have hL2 := h₂.weak_dt_u φ hφ t ht
    rw [setIntegral_lp_pointwise_sub_mul hφ] at hL1 hL2
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable]
    linarith
  weak_wave_neumann ψ hψ hψD t ht := by
    have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
    rw [setIntegral_lp_pointwise_sub_mul hψ.continuous]
    simp_rw [setIntegral_lp_sub_mul hψ.continuous, TauCeti.W1p.gradient_sub,
      setIntegral_lp_sub_mul hψ']
    have hc1 : ContinuousOn
        (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u₁ s) y * deriv ψ y) [[0, t]] := by
      simp_rw [← TauCeti.W1p.gradientL_apply]
      exact ((continuous_integral_mul_lp_Ioo hψ').comp
        TauCeti.W1p.gradientL.continuous).comp_continuousOn
          (h₁.continuousOn_u.mono fun s hs ↦ (uIcc_of_le ht ▸ hs).1)
    have hc2 : ContinuousOn
        (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u₂ s) y * deriv ψ y) [[0, t]] := by
      simp_rw [← TauCeti.W1p.gradientL_apply]
      exact ((continuous_integral_mul_lp_Ioo hψ').comp
        TauCeti.W1p.gradientL.continuous).comp_continuousOn
          (h₂.continuousOn_u.mono fun s hs ↦ (uIcc_of_le ht ▸ hs).1)
    have hW1 := h₁.weak_wave_neumann ψ hψ hψD t ht
    have hW2 := h₂.weak_wave_neumann ψ hψ hψD t ht
    rw [setIntegral_lp_pointwise_sub_mul hψ.continuous] at hW1 hW2
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable]
    linarith
  dirichlet_D t ht := by
    rw [map_sub, ContinuousMap.sub_apply, h₁.dirichlet_D t ht, h₂.dirichlet_D t ht,
      sobolevIdealControlLaw_sub]

/-- Step 1 of uniqueness: any weak closed-loop solution with homogeneous initial data
$(\vartheta(0), u(0), v(0)) = (0, 0, 0)$ satisfies $Z(t) = 0$ for all $t \ge 0$. -/
private theorem sobolevBacksteppingZ_eq_zero_of_zero_init {D c₀ KBar : ℝ} {hD : 0 < D}
    {ϑ : ℝ → ℝ} {u : ℝ → H1Ioo D} {v : ℝ → L2Ioo D}
    (hSol : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ u v)
    (hϑ0 : ϑ 0 = 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    ∀ t ≥ 0, sobolevBacksteppingZ D c₀ (ϑ t) (u t) (v t) = 0 := by
  let Z : ℝ → ℝ := fun t ↦ sobolevBacksteppingZ D c₀ (ϑ t) (u t) (v t)
  have hContIntU : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y)
      (Ici 0) := by
    have hEq : (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) =
        fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.valueL (u s) y * (1 : ℝ) := by
      ext s; simp only [TauCeti.W1p.valueL_apply, mul_one]
    rw [hEq]
    exact ((continuous_integral_mul_lp_Ioo continuous_const).comp
      TauCeti.W1p.valueL.continuous).comp_continuousOn hSol.continuousOn_u
  have hContIntV : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y) (Ici 0) := by
    have hEq : (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y) =
        fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y * (1 : ℝ) := by ext s; simp
    rw [hEq]
    exact (continuous_integral_mul_lp_Ioo continuous_const).comp_continuousOn hSol.continuousOn_v
  have hContG : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
  have hContIntGV : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v s y)
      (Ici 0) := by
    have hEq : (fun s ↦ ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v s y) =
        fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y * backsteppingG D y := by
      ext s; exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [hEq]
    exact (continuous_integral_mul_lp_Ioo hContG).comp_continuousOn hSol.continuousOn_v
  have hContZ : ContinuousOn Z (Ici 0) := by
    dsimp [Z]; simp_rw [sobolevBacksteppingZ_apply]
    exact (hSol.continuousOn_vartheta.sub (hContIntU.const_mul _)).add hContIntGV
  have hIntEq : ∀ t ≥ 0, Z t = ∫ s in (0 : ℝ)..t, (D * KBar) * Z s := by
    intro t ht
    have hSubIci : [[(0 : ℝ), t]] ⊆ Ici 0 := fun s hs ↦ (uIcc_of_le ht ▸ hs).1
    have hϑ_t : ϑ t = ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y := by
      have hdDiff : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt
          (fun τ ↦ ϑ τ - ∫ r in (0 : ℝ)..τ, ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u r) y)
          0 (Ici 0) s := fun s hs ↦
        ((hSol.dot_vartheta s hs).sub
          (hasDerivWithinAt_Ici_integral_of_continuousOn hContIntU hs)).congr_deriv (sub_self _)
      have hEq0 := eq_on_Ici_of_hasDerivWithinAt_zero hdDiff ht
      simp only [intervalIntegral.integral_same, sub_zero, hϑ0] at hEq0
      linarith
    have hu_t : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) =
        ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, v s y := by
      have hw := hSol.weak_dt_u (fun _ ↦ 1) continuous_const t ht
      have h0 : TauCeti.W1p.value (u 0) = 0 := by rw [hu0, ← TauCeti.W1p.valueL_apply, map_zero]
      rw [setIntegral_lp_pointwise_sub_mul continuous_const, h0, setIntegral_zero_lp_mul,
        sub_zero] at hw
      simpa using hw
    have hv_t : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) =
        ∫ s in (0 : ℝ)..t,
          (D * TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨D, right_mem_Icc.mpr hD.le⟩ -
            ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) := by
      have hSmoothG : ContDiff ℝ 1 (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
      have hw := hSol.weak_wave_neumann (backsteppingG D) hSmoothG (backsteppingG_self D) t ht
      rw [setIntegral_lp_pointwise_sub_mul hContG, hv0, setIntegral_zero_lp_mul, sub_zero] at hw
      have hComm : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) =
          ∫ y in Ioo (0 : ℝ) D, v t y * backsteppingG D y :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [hComm, hw, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hEq1 : -(∫ y in Ioo (0 : ℝ) D,
            TauCeti.W1p.gradient (u s) y * deriv (backsteppingG D) y) =
          ∫ y in Ioo (0 : ℝ) D, id y * TauCeti.W1p.gradient (u s) y := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [id_eq, deriv_backsteppingG]; ring
      rw [hEq1, integral_contDiff_mul_gradient_eq_sub hD (u s) contDiff_id]
      simp [setIntegral_value_eq_rep hD (u s)]
    change sobolevBacksteppingZ D c₀ (ϑ t) (u t) (v t) = _
    rw [sobolevBacksteppingZ_apply, deriv_backsteppingG_self, hϑ_t, hu_t, hv_t]
    have hContTrace : ContinuousOn
        (fun s ↦ D * TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨D, right_mem_Icc.mpr hD.le⟩ -
          ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) [[0, t]] := by
      have hEval : ContinuousOn
          (fun s ↦ TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨D, right_mem_Icc.mpr hD.le⟩)
          (Ici 0) :=
        ((ContinuousMap.evalCLM ℝ (⟨D, right_mem_Icc.mpr hD.le⟩ : Icc (0 : ℝ) D)).continuous.comp
          (TauCeti.W1p.intervalRepresentativeL hD).continuous).comp_continuousOn
          hSol.continuousOn_u
      exact ((hEval.const_mul D).sub hContIntU).mono hSubIci
    have hiU : IntervalIntegrable
        (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) volume 0 t :=
      (hContIntU.mono hSubIci).intervalIntegrable
    have hiV : IntervalIntegrable
        (fun s ↦ (-D * c₀) * ∫ y in Ioo (0 : ℝ) D, v s y) volume 0 t :=
      ((hContIntV.mono hSubIci).const_mul (-D * c₀)).intervalIntegrable
    have hiT : IntervalIntegrable
        (fun s ↦ D * TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨D, right_mem_Icc.mpr hD.le⟩ -
          ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) volume 0 t :=
      hContTrace.intervalIntegrable
    have hiUV : IntervalIntegrable
        (fun s ↦ (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) -
          (-D * c₀) * ∫ y in Ioo (0 : ℝ) D, v s y) volume 0 t :=
      hiU.sub hiV
    rw [← intervalIntegral.integral_const_mul (-D * c₀),
      ← intervalIntegral.integral_sub hiU hiV,
      ← intervalIntegral.integral_add hiUV hiT]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hSol.dirichlet_D s (hSubIci hs), sobolevIdealControlLaw_apply]
    dsimp only [Z]; ring
  let IZ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Z s
  let aux : ℝ → ℝ := fun t ↦ Real.exp (-(D * KBar) * t) * IZ t
  have hAuxDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt aux 0 (Ici 0) t := by
    intro t ht
    have hIZ : HasDerivWithinAt IZ (Z t) (Ici 0) t :=
      hasDerivWithinAt_Ici_integral_of_continuousOn hContZ ht
    have hExp : HasDerivWithinAt (fun s ↦ Real.exp (-(D * KBar) * s))
        (Real.exp (-(D * KBar) * t) * (-(D * KBar))) (Ici 0) t :=
      ((Real.hasDerivAt_exp (-(D * KBar) * t)).comp t
        (hasDerivAt_const_mul (-(D * KBar)))).hasDerivWithinAt
    refine (hExp.mul hIZ).congr_deriv ?_
    have hZt : Z t = (D * KBar) * IZ t := by
      rw [hIntEq t ht, intervalIntegral.integral_const_mul]
    rw [hZt]; ring
  intro t ht
  have hAux0 : aux t = 0 :=
    (eq_on_Ici_of_hasDerivWithinAt_zero hAuxDeriv ht).trans (by simp [aux, IZ])
  have hIZ0 : ∫ s in (0 : ℝ)..t, Z s = 0 :=
    (mul_eq_zero.mp hAux0).resolve_left (Real.exp_ne_zero _)
  change Z t = 0
  rw [hIntEq t ht, intervalIntegral.integral_const_mul, hIZ0, mul_zero]

private theorem continuous_uncurry_uRep {D : ℝ} (hD : 0 < D) {u : ℝ → H1Ioo D}
    (hu : ContinuousOn u (Ici 0)) :
    Continuous (Function.uncurry fun x t ↦
      TauCeti.W1p.intervalRepresentativeL hD (u (max t 0)) (projIcc 0 D hD.le x)) := by
  have huMax : Continuous fun s : ℝ ↦ u (max s 0) :=
    hu.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let pIcc : ℝ → Icc (0 : ℝ) D := projIcc 0 D hD.le
  have hpIcc : Continuous pIcc := continuous_projIcc
  exact continuous_eval.comp (((TauCeti.W1p.intervalRepresentativeL hD).continuous.comp
    (huMax.comp continuous_snd)).prodMk (hpIcc.comp continuous_fst))

/-- Double-time-integral representation `Ψ x t = Ψ 0 t + ∫_0^x ∫_0^z uRep y t dy dz` for a
homogeneous-initial-data weak closed-loop solution. -/
private theorem doubleTimeIntegral_eq_doubleSpaceIntegral {D c₀ KBar : ℝ} (hD : 0 < D)
    {ϑ : ℝ → ℝ} {u : ℝ → H1Ioo D} {v : ℝ → L2Ioo D}
    (hSol : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ u v)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    let uRep : ℝ → ℝ → ℝ := fun x t ↦
      TauCeti.W1p.intervalRepresentativeL hD (u (max t 0)) (projIcc 0 D hD.le x)
    let Φ : ℝ → ℝ → ℝ := fun x t ↦ ∫ s in (0 : ℝ)..t, uRep x s
    let Ψ : ℝ → ℝ → ℝ := fun x t ↦ ∫ τ in (0 : ℝ)..t, Φ x τ
    ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) D,
      Ψ x t = Ψ 0 t + ∫ z in (0 : ℝ)..x, ∫ y in (0 : ℝ)..z, uRep y t := by
  intro uRep Φ Ψ t ht
  have huRepCont : Continuous (Function.uncurry uRep) :=
    continuous_uncurry_uRep hD hSol.continuousOn_u
  have hΦCont : Continuous (Function.uncurry Φ) := continuous_uncurry_primitive_right huRepCont
  have hΨCont : Continuous (Function.uncurry Ψ) := continuous_uncurry_primitive_right hΦCont
  let Ix : ℝ → ℝ → ℝ := fun z s ↦ ∫ y in (0 : ℝ)..z, uRep y s
  have hIxCont : Continuous (Function.uncurry Ix) := continuous_uncurry_primitive_left huRepCont
  let H : ℝ → ℝ → ℝ := fun x s ↦ Ψ 0 s + ∫ z in (0 : ℝ)..x, Ix z s
  have hHCont : Continuous (Function.uncurry H) :=
    (hΨCont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_snd)).add
      (continuous_uncurry_primitive_left hIxCont)
  have hHDeriv1 : ∀ x, HasDerivAt (fun ξ ↦ H ξ t) (Ix x t) x := fun x ↦ by
    have hc : Continuous fun z ↦ Ix z t := hIxCont.comp (continuous_id.prodMk continuous_const)
    exact (hasDerivAt_const x (Ψ 0 t)).add
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt) |>.congr_deriv (zero_add _)
  have hHDeriv2 : ∀ x, HasDerivAt (fun ξ ↦ Ix ξ t) (uRep x t) x := fun x ↦ by
    have hc : Continuous fun y ↦ uRep y t := huRepCont.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hSwapLin : ∀ (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (a b τ : ℝ)
      (ψ'' : ℝ → ℝ) (hψ'' : Continuous ψ''),
      (∫ s in (0 : ℝ)..τ, (a * F D s + b * F 0 s + ∫ y in (0 : ℝ)..D, ψ'' y * F y s)) =
        a * (∫ s in (0 : ℝ)..τ, F D s) + b * (∫ s in (0 : ℝ)..τ, F 0 s) +
          ∫ y in (0 : ℝ)..D, ψ'' y * (∫ s in (0 : ℝ)..τ, F y s) := by
    intro F hF a b τ ψ'' hψ''
    have hcD : Continuous fun s ↦ a * F D s :=
      continuous_const.mul (hF.comp ((continuous_const (y := D)).prodMk continuous_id))
    have hc0 : Continuous fun s ↦ b * F 0 s :=
      continuous_const.mul (hF.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
    have hJoint : Continuous (Function.uncurry fun s y ↦ ψ'' y * F y s) :=
      (hψ''.comp continuous_snd).mul (hF.comp (continuous_snd.prodMk continuous_fst))
    have hJointYX : Continuous (Function.uncurry fun y s ↦ ψ'' y * F y s) :=
      (hψ''.comp continuous_fst).mul hF
    have hcI : Continuous fun s ↦ ∫ y in (0 : ℝ)..D, ψ'' y * F y s :=
      (continuous_uncurry_primitive_left hJointYX).comp
        ((continuous_const (y := D)).prodMk continuous_id)
    rw [intervalIntegral.integral_add
        ((show Continuous fun s ↦ a * F D s + b * F 0 s from hcD.add hc0).intervalIntegrable 0 τ)
        (hcI.intervalIntegrable 0 τ),
      intervalIntegral.integral_add (hcD.intervalIntegrable 0 τ) (hc0.intervalIntegrable 0 τ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral_swap_of_continuous hJoint 0 τ 0 D]
    exact intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_const_mul _ _
  have hTestId : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 2 ψ → ψ D = 0 →
      0 = deriv ψ D * (Ψ D t - H D t) +
        ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * (H y t - Ψ y t) := by
    intro ψ hψ2 hψD
    have hψ1 : ContDiff ℝ 1 ψ := hψ2.of_le (by decide)
    have hψ'1 : ContDiff ℝ 1 (deriv ψ) := by simpa using (contDiff_succ_iff_deriv.mp hψ2).2.2
    have hψ''Cont : Continuous (deriv (deriv ψ)) := hψ'1.continuous_deriv le_rfl
    have hVτ : ∀ τ ≥ 0, (∫ y in Ioo (0 : ℝ) D, v τ y * ψ y) =
        -deriv ψ D * Φ D τ + deriv ψ 0 * Φ 0 τ +
          ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * Φ y τ := by
      intro τ hτ
      have hw := hSol.weak_wave_neumann ψ hψ1 hψD τ hτ
      rw [setIntegral_lp_pointwise_sub_mul hψ1.continuous, hv0, setIntegral_zero_lp_mul,
        sub_zero, ← intervalIntegral.integral_neg] at hw
      rw [hw, intervalIntegral.integral_congr (g := fun s ↦
          -deriv ψ D * uRep D s + deriv ψ 0 * uRep 0 s +
            ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * uRep y s) fun s hs ↦ by
        have hs0 : 0 ≤ s := (uIcc_of_le hτ ▸ hs).1
        have hMulComm : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u s) y * deriv ψ y) =
            ∫ y in Ioo (0 : ℝ) D, deriv ψ y * TauCeti.W1p.gradient (u s) y :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
        rw [hMulComm, integral_contDiff_mul_gradient_eq_sub hD (u s) hψ'1,
          ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
        have hDrep : uRep D s =
            TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨D, right_mem_Icc.mpr hD.le⟩ := by
          change (TauCeti.W1p.intervalRepresentativeL hD (u (max s 0))) (projIcc 0 D hD.le D) = _
          rw [max_eq_left hs0, projIcc_of_mem hD.le (right_mem_Icc.mpr hD.le)]
        have h0rep : uRep 0 s =
            TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨0, left_mem_Icc.mpr hD.le⟩ := by
          change (TauCeti.W1p.intervalRepresentativeL hD (u (max s 0))) (projIcc 0 D hD.le 0) = _
          rw [max_eq_left hs0, projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le)]
        have hIntRep : (∫ y in (0 : ℝ)..D, deriv (deriv ψ) y *
              TauCeti.W1p.intervalRepresentativeL hD (u s) (projIcc 0 D hD.le y)) =
            ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * uRep y s := by simp [uRep, max_eq_left hs0]
        rw [← hDrep, ← h0rep, hIntRep]; dsimp only; ring]
      exact hSwapLin uRep huRepCont (-deriv ψ D) (deriv ψ 0) τ (deriv (deriv ψ)) hψ''Cont
    have hLHS_u : (∫ y in (0 : ℝ)..D, uRep y t * ψ y) =
        ∫ τ in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, v τ y * ψ y := by
      have hw := hSol.weak_dt_u ψ hψ1.continuous t ht
      have h0 : TauCeti.W1p.value (u 0) = 0 := by rw [hu0, ← TauCeti.W1p.valueL_apply, map_zero]
      rw [setIntegral_lp_pointwise_sub_mul hψ1.continuous, h0, setIntegral_zero_lp_mul, sub_zero,
        setIntegral_value_mul_eq_rep hD (u t) ψ,
        ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le] at hw
      simpa [uRep, max_eq_left ht] using hw
    have hΨRel : (∫ y in (0 : ℝ)..D, uRep y t * ψ y) =
        -deriv ψ D * Ψ D t + deriv ψ 0 * Ψ 0 t +
          ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * Ψ y t := by
      rw [hLHS_u, intervalIntegral.integral_congr
        (g := fun τ ↦ -deriv ψ D * Φ D τ + deriv ψ 0 * Φ 0 τ +
          ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * Φ y τ)
        fun τ hτ ↦ hVτ τ (uIcc_of_le ht ▸ hτ).1]
      exact hSwapLin Φ hΦCont (-deriv ψ D) (deriv ψ 0) t (deriv (deriv ψ)) hψ''Cont
    have hHRel : (∫ y in (0 : ℝ)..D, uRep y t * ψ y) =
        -deriv ψ D * H D t + deriv ψ 0 * Ψ 0 t +
          ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * H y t := by
      have hComm : (∫ y in (0 : ℝ)..D, uRep y t * ψ y) = ∫ y in (0 : ℝ)..D, ψ y * uRep y t :=
        intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
      have hIBP1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun y _ ↦ (hψ1.differentiable one_ne_zero y).hasDerivAt) (fun y _ ↦ hHDeriv2 y)
        ((hψ1.continuous_deriv le_rfl).intervalIntegrable 0 D)
        ((huRepCont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D)
      have hIBP2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun y _ ↦ hHDeriv1 y) (fun y _ ↦ (hψ'1.differentiable one_ne_zero y).hasDerivAt)
        ((hIxCont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D)
        (hψ''Cont.intervalIntegrable 0 D)
      have hIntComm : (∫ y in (0 : ℝ)..D, deriv ψ y * Ix y t) =
          ∫ y in (0 : ℝ)..D, Ix y t * deriv ψ y :=
        intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
      have hIx0 : Ix 0 t = 0 := by simp [Ix]
      have hH0 : H 0 t = Ψ 0 t := by simp [H]
      have hIntSub : (∫ y in (0 : ℝ)..D, H y t * deriv (deriv ψ) y) =
          ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * H y t :=
        intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
      rw [hComm, hIBP1, hψD, hIx0, mul_zero, zero_mul, sub_self, zero_sub, hIntComm]
      rw [hH0, hIntSub] at hIBP2
      linarith [show H D t * deriv ψ D = deriv ψ D * H D t by ring,
        show Ψ 0 t * deriv ψ 0 = deriv ψ 0 * Ψ 0 t by ring]
    have hSubInt : (∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * (H y t - Ψ y t)) =
        (∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * H y t) -
          ∫ y in (0 : ℝ)..D, deriv (deriv ψ) y * Ψ y t := by
      rw [← intervalIntegral.integral_sub
        ((show Continuous fun y ↦ deriv (deriv ψ) y * H y t from
          hψ''Cont.mul
            (hHCont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 D)
        ((show Continuous fun y ↦ deriv (deriv ψ) y * Ψ y t from
          hψ''Cont.mul
            (hΨCont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 D)]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    linarith
  let Δ : ℝ → ℝ := fun w ↦ H w t - Ψ w t
  have hΔCont : Continuous Δ :=
    (hHCont.comp (continuous_id.prodMk continuous_const)).sub
      (hΨCont.comp (continuous_id.prodMk continuous_const))
  let ψ₁ : ℝ → ℝ := fun z ↦ -∫ w in D..z, Δ w
  have hψ₁Deriv : ∀ z, HasDerivAt ψ₁ (-Δ z) z := fun z ↦
    (intervalIntegral.integral_hasDerivAt_right (hΔCont.intervalIntegrable D z)
      (hΔCont.stronglyMeasurableAtFilter _ _) hΔCont.continuousAt).neg
  have hψ₁Cont1 : ContDiff ℝ 1 ψ₁ :=
    contDiff_one_iff_deriv.mpr ⟨fun z ↦ (hψ₁Deriv z).differentiableAt, by
      rw [show deriv ψ₁ = fun z ↦ -Δ z from funext fun z ↦ (hψ₁Deriv z).deriv]
      exact hΔCont.neg⟩
  let ψ : ℝ → ℝ := fun y ↦ ∫ z in D..y, (-ψ₁ z)
  have hψDeriv : ∀ y, HasDerivAt ψ (-ψ₁ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hψ₁Cont1.continuous.neg.intervalIntegrable D y)
      (hψ₁Cont1.continuous.neg.stronglyMeasurableAtFilter _ _)
      hψ₁Cont1.continuous.neg.continuousAt
  have hψCont2 : ContDiff ℝ 2 ψ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hψDeriv y).differentiableAt, by simp, ?_⟩
    rw [show deriv ψ = fun y ↦ -ψ₁ y from funext fun y ↦ (hψDeriv y).deriv]
    exact hψ₁Cont1.neg
  have hψD : ψ D = 0 := by simp [ψ]
  have hψ'D : deriv ψ D = 0 := by simp [(hψDeriv D).deriv, ψ₁]
  have hψ'' : ∀ y, deriv (deriv ψ) y = Δ y := fun y ↦ by
    rw [show deriv ψ = fun z ↦ -ψ₁ z from funext fun z ↦ (hψDeriv z).deriv]
    exact ((hψ₁Deriv y).neg.congr_deriv (neg_neg _)).deriv
  have hZeroSq : ∫ y in (0 : ℝ)..D, Δ y ^ 2 = 0 := by
    have hId := hTestId ψ hψCont2 hψD
    rw [hψ'D, zero_mul, zero_add] at hId
    simpa [hψ'', sq] using hId.symm
  intro x hx
  have hx0 : Δ x ^ 2 = 0 :=
    eq_zero_on_Icc_of_integral_eq_zero hD (hΔCont.pow 2) (fun y ↦ sq_nonneg (Δ y)) hZeroSq hx
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hx0)).symm

/-- Step 2 of uniqueness: any weak closed-loop solution with homogeneous initial data
$(\vartheta(0), u(0), v(0)) = (0, 0, 0)$ and $c_0 \ge 0$ vanishes identically on $[0, \infty)$. -/
private theorem weakClosedLoopErrorSolution_eq_zero_of_zero_init {D c₀ KBar : ℝ} (hD : 0 < D)
    (hc₀ : 0 ≤ c₀) {ϑ : ℝ → ℝ} {u : ℝ → H1Ioo D} {v : ℝ → L2Ioo D}
    (hSol : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ u v)
    (hϑ0 : ϑ 0 = 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    ∀ t ≥ 0, ϑ t = 0 ∧ u t = 0 ∧ v t = 0 := by
  have hZ0 := sobolevBacksteppingZ_eq_zero_of_zero_init hSol hϑ0 hu0 hv0
  let uRep : ℝ → ℝ → ℝ := fun x t ↦
    TauCeti.W1p.intervalRepresentativeL hD (u (max t 0)) (projIcc 0 D hD.le x)
  have huRepCont : Continuous (Function.uncurry uRep) :=
    continuous_uncurry_uRep hD hSol.continuousOn_u
  let Φ : ℝ → ℝ → ℝ := fun x t ↦ ∫ s in (0 : ℝ)..t, uRep x s
  have hΦCont : Continuous (Function.uncurry Φ) := continuous_uncurry_primitive_right huRepCont
  let Ψ : ℝ → ℝ → ℝ := fun x t ↦ ∫ τ in (0 : ℝ)..t, Φ x τ
  have hΨCont : Continuous (Function.uncurry Ψ) := continuous_uncurry_primitive_right hΦCont
  let Ix : ℝ → ℝ → ℝ := fun z t ↦ ∫ y in (0 : ℝ)..z, uRep y t
  have hIxCont : Continuous (Function.uncurry Ix) := continuous_uncurry_primitive_left huRepCont
  let H : ℝ → ℝ → ℝ := fun x t ↦ Ψ 0 t + ∫ z in (0 : ℝ)..x, Ix z t
  have hHCont : Continuous (Function.uncurry H) :=
    (hΨCont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_snd)).add
      (continuous_uncurry_primitive_left hIxCont)
  have hΨ_eq_H : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) D, Ψ x t = H x t :=
    doubleTimeIntegral_eq_doubleSpaceIntegral hD hSol hu0 hv0
  let Υx : ℝ → ℝ → ℝ := fun x t ↦ ∫ y in (0 : ℝ)..x, Φ y t
  have hΥxCont : Continuous (Function.uncurry Υx) := continuous_uncurry_primitive_left hΦCont
  have hΥxSwap : ∀ x t, Υx x t = ∫ τ in (0 : ℝ)..t, Ix x τ := fun x t ↦
    intervalIntegral_swap_of_continuous huRepCont 0 x 0 t
  have hΨ_D_bc : ∀ τ ≥ 0, Ψ D τ = -c₀ * Υx D τ := by
    intro τ hτ
    have hΦ_D : ∀ r ≥ 0, Φ D r = -c₀ * Ix D r := by
      intro r hr
      have hDir : ∀ s ≥ 0, uRep D s = -c₀ * ∫ y in Ioo (0 : ℝ) D, v s y := fun s hs ↦ by
        have hd := hSol.dirichlet_D s hs
        rw [sobolevIdealControlLaw_apply, hZ0 s hs, mul_zero, zero_sub] at hd
        change (TauCeti.W1p.intervalRepresentativeL hD (u (max s 0))) (projIcc 0 D hD.le D) = _
        rw [max_eq_left hs, projIcc_of_mem hD.le (right_mem_Icc.mpr hD.le)]
        linarith
      have hIntDir : Φ D r = -c₀ * ∫ s in (0 : ℝ)..r, ∫ y in Ioo (0 : ℝ) D, v s y := by
        dsimp [Φ]
        rw [intervalIntegral.integral_congr (g := fun s ↦ -c₀ * ∫ y in Ioo (0 : ℝ) D, v s y)
          (fun s hs ↦ hDir s (uIcc_of_le hr ▸ hs).1), intervalIntegral.integral_const_mul]
      have hw := hSol.weak_dt_u (fun _ ↦ 1) continuous_const r hr
      have h0 : TauCeti.W1p.value (u 0) = 0 := by rw [hu0, ← TauCeti.W1p.valueL_apply, map_zero]
      rw [setIntegral_lp_pointwise_sub_mul continuous_const, h0, setIntegral_zero_lp_mul,
        sub_zero, setIntegral_value_mul_eq_rep hD (u r),
        ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le] at hw
      have hw' : Ix D r = ∫ s in (0 : ℝ)..r, ∫ y in Ioo (0 : ℝ) D, v s y := by
        simpa [Ix, uRep, max_eq_left hr] using hw
      rw [hIntDir, ← hw']
    dsimp [Ψ]
    rw [intervalIntegral.integral_congr (g := fun r ↦ -c₀ * Ix D r)
      (fun r hr ↦ hΦ_D r (uIcc_of_le hτ ▸ hr).1), intervalIntegral.integral_const_mul,
      ← hΥxSwap D τ]
  have hSqFTC : ∀ (G g : ℝ → ℝ) (hg : Continuous g) (hG : ∀ τ, G τ = ∫ s in (0 : ℝ)..τ, g s)
      (t : ℝ), G t ^ 2 = ∫ τ in (0 : ℝ)..t, 2 * G τ * g τ := by
    intro G g hg hG t
    have hGe : G = fun τ ↦ ∫ s in (0 : ℝ)..τ, g s := funext hG
    rw [hGe]
    have hd : ∀ τ, HasDerivAt (fun τ ↦ (∫ s in (0 : ℝ)..τ, g s) ^ 2)
        (2 * (∫ s in (0 : ℝ)..τ, g s) * g τ) τ := fun τ ↦ by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 τ)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
      exact (h1.pow 2).congr_deriv (by ring)
    have hcG : Continuous fun τ ↦ ∫ s in (0 : ℝ)..τ, g s :=
      continuous_iff_continuousAt.mpr fun τ ↦ (intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable 0 τ) (hg.stronglyMeasurableAtFilter _ _)
        hg.continuousAt).continuousAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (((continuous_const.mul hcG).mul hg).intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hftc
    exact hftc.symm
  have hΨ_zero : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) D, Ψ x t = 0 := by
    intro t ht
    have hEnergy : (∫ x in (0 : ℝ)..D, (Ψ x t ^ 2 + Υx x t ^ 2)) =
        ∫ τ in (0 : ℝ)..t, (-2 * c₀ * Υx D τ ^ 2) := by
      have hJointInt : Continuous (Function.uncurry fun x τ ↦
          2 * Ψ x τ * Φ x τ + 2 * Υx x τ * Ix x τ) :=
        (((continuous_const.mul hΨCont).mul hΦCont).add
          ((continuous_const.mul hΥxCont).mul hIxCont))
      calc
        (∫ x in (0 : ℝ)..D, (Ψ x t ^ 2 + Υx x t ^ 2))
            = ∫ x in (0 : ℝ)..D, ∫ τ in (0 : ℝ)..t,
                (2 * Ψ x τ * Φ x τ + 2 * Υx x τ * Ix x τ) := by
              refine intervalIntegral.integral_congr fun x _ ↦ ?_
              have hc1 : Continuous fun τ ↦ 2 * Ψ x τ * Φ x τ :=
                (continuous_const.mul
                  (hΨCont.comp ((continuous_const (y := x)).prodMk continuous_id))).mul
                  (hΦCont.comp ((continuous_const (y := x)).prodMk continuous_id))
              have hc2 : Continuous fun τ ↦ 2 * Υx x τ * Ix x τ :=
                (continuous_const.mul
                  (hΥxCont.comp ((continuous_const (y := x)).prodMk continuous_id))).mul
                  (hIxCont.comp ((continuous_const (y := x)).prodMk continuous_id))
              rw [hSqFTC (Ψ x) (Φ x)
                  (hΦCont.comp ((continuous_const (y := x)).prodMk continuous_id))
                  (fun _ ↦ rfl) t,
                hSqFTC (Υx x) (Ix x)
                  (hIxCont.comp ((continuous_const (y := x)).prodMk continuous_id))
                  (hΥxSwap x) t,
                ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 t)
                  (hc2.intervalIntegrable 0 t)]
        _ = ∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..D,
              (2 * Ψ x τ * Φ x τ + 2 * Υx x τ * Ix x τ) :=
            intervalIntegral_swap_of_continuous hJointInt 0 D 0 t
        _ = ∫ τ in (0 : ℝ)..t, (-2 * c₀ * Υx D τ ^ 2) := by
            refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
            have hτ0 : 0 ≤ τ := (uIcc_of_le ht ▸ hτ).1
            have hReplH : (∫ x in (0 : ℝ)..D, (2 * Ψ x τ * Φ x τ + 2 * Υx x τ * Ix x τ)) =
                ∫ x in (0 : ℝ)..D, (2 * H x τ * Φ x τ + 2 * Υx x τ * Ix x τ) :=
              intervalIntegral.integral_congr fun x hx ↦ by
                rw [hΨ_eq_H τ hτ0 x (uIcc_of_le hD.le ▸ hx)]
            have hdProd : ∀ x, HasDerivAt (fun ξ ↦ 2 * H ξ τ * Υx ξ τ)
                (2 * H x τ * Φ x τ + 2 * Υx x τ * Ix x τ) x := fun x ↦ by
              have hcIx : Continuous fun z ↦ Ix z τ :=
                hIxCont.comp (continuous_id.prodMk continuous_const)
              have h1 : HasDerivAt (fun ξ ↦ 2 * H ξ τ) (2 * Ix x τ) x :=
                ((hasDerivAt_const x (Ψ 0 τ)).add
                  (intervalIntegral.integral_hasDerivAt_right (hcIx.intervalIntegrable 0 x)
                    (hcIx.stronglyMeasurableAtFilter _ _) hcIx.continuousAt) |>.congr_deriv
                  (zero_add _)).const_mul 2
              have hcΦ : Continuous fun y ↦ Φ y τ :=
                hΦCont.comp (continuous_id.prodMk continuous_const)
              have h2 : HasDerivAt (fun ξ ↦ Υx ξ τ) (Φ x τ) x :=
                intervalIntegral.integral_hasDerivAt_right (hcΦ.intervalIntegrable 0 x)
                  (hcΦ.stronglyMeasurableAtFilter _ _) hcΦ.continuousAt
              exact (h1.mul h2).congr_deriv (by ring)
            have hcIntegrand : Continuous fun x ↦ 2 * H x τ * Φ x τ + 2 * Υx x τ * Ix x τ :=
              (((continuous_const.mul (hHCont.comp (continuous_id.prodMk continuous_const))).mul
                (hΦCont.comp (continuous_id.prodMk continuous_const))).add
                ((continuous_const.mul (hΥxCont.comp (continuous_id.prodMk continuous_const))).mul
                  (hIxCont.comp (continuous_id.prodMk continuous_const))))
            rw [hReplH, intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun x _ ↦ hdProd x) (hcIntegrand.intervalIntegrable 0 D)]
            have hΥx0 : Υx 0 τ = 0 := by simp [Υx]
            have hHD : H D τ = -c₀ * Υx D τ :=
              (hΨ_eq_H τ hτ0 D (right_mem_Icc.mpr hD.le)).symm.trans (hΨ_D_bc τ hτ0)
            rw [hΥx0, hHD]; ring
    have hNonpos : (∫ x in (0 : ℝ)..D, (Ψ x t ^ 2 + Υx x t ^ 2)) ≤ 0 := by
      have hIntNeg : (∫ τ in (0 : ℝ)..t, (-2 * c₀ * Υx D τ ^ 2)) =
          -∫ τ in (0 : ℝ)..t, (2 * c₀ * Υx D τ ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun τ _ ↦ by ring
      rw [hEnergy, hIntNeg]
      exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht fun τ _ ↦ by positivity)
    have hZeroInt : (∫ x in (0 : ℝ)..D, (Ψ x t ^ 2 + Υx x t ^ 2)) = 0 :=
      le_antisymm hNonpos
        (intervalIntegral.integral_nonneg hD.le fun x _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hContSum : Continuous fun x ↦ Ψ x t ^ 2 + Υx x t ^ 2 :=
      ((hΨCont.comp (continuous_id.prodMk continuous_const)).pow 2).add
        ((hΥxCont.comp (continuous_id.prodMk continuous_const)).pow 2)
    intro x hx
    have hx0 : Ψ x t ^ 2 + Υx x t ^ 2 = 0 :=
      eq_zero_on_Icc_of_integral_eq_zero hD hContSum
        (fun y ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hZeroInt hx
    have hΨsq : Ψ x t ^ 2 = 0 := by nlinarith [sq_nonneg (Ψ x t), sq_nonneg (Υx x t)]
    exact sq_eq_zero_iff.mp hΨsq
  have hΦ_zero : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) D, Φ x t = 0 := fun t ht x hx ↦ by
    have hc : Continuous (Φ x) := hΦCont.comp ((continuous_const (y := x)).prodMk continuous_id)
    exact hasDerivWithinAt_Ici_unique ht
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hΨ_zero s hs x hx)
        (hΨ_zero t ht x hx))
  have huRep_zero : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) D, uRep x t = 0 := fun t ht x hx ↦ by
    have hc : Continuous (uRep x) :=
      huRepCont.comp ((continuous_const (y := x)).prodMk continuous_id)
    exact hasDerivWithinAt_Ici_unique ht
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr (fun s hs ↦ hΦ_zero s hs x hx)
        (hΦ_zero t ht x hx))
  have hu_zero : ∀ t ≥ 0, u t = 0 := fun t ht ↦ by
    apply TauCeti.W1p.intervalRepresentativeL_injective hD
    ext x; rw [map_zero, ContinuousMap.zero_apply]
    have hx := huRep_zero t ht x.1 x.2
    change (TauCeti.W1p.intervalRepresentativeL hD (u (max t 0))) (projIcc 0 D hD.le x.1) = 0 at hx
    rwa [max_eq_left ht, projIcc_of_mem hD.le x.2] at hx
  have hϑ_zero : ∀ t ≥ 0, ϑ t = 0 := by
    have hd0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt ϑ 0 (Ici 0) s := fun s hs ↦ by
      have hval0 : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) = 0 := by
        rw [hu_zero s hs, ← TauCeti.W1p.valueL_apply, map_zero]
        simpa using setIntegral_zero_lp_mul (D := D) (fun _ ↦ 1)
      exact (hSol.dot_vartheta s hs).congr_deriv hval0
    exact fun t ht ↦ (eq_on_Ici_of_hasDerivWithinAt_zero hd0 ht).trans hϑ0
  have hv_zero : ∀ t ≥ 0, v t = 0 := fun t ht ↦ by
    have hOrth : ∀ (φ : ℝ → ℝ), Continuous φ →
        (∫ y in Ioo (0 : ℝ) D, v t y * φ y) = 0 := fun φ hφ ↦ by
      let Iv : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, ∫ y in Ioo (0 : ℝ) D, v s y * φ y
      have hIv0 : ∀ τ ∈ Ici (0 : ℝ), Iv τ = 0 := fun τ hτ ↦ by
        dsimp [Iv]; rw [← hSol.weak_dt_u φ hφ τ hτ, hu_zero τ hτ, hu0]
        simp only [sub_self, zero_mul, integral_zero]
      have hc : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y * φ y) (Ici 0) :=
        (continuous_integral_mul_lp_Ioo hφ).comp_continuousOn hSol.continuousOn_v
      exact hasDerivWithinAt_Ici_unique ht
        (hasDerivWithinAt_Ici_integral_of_continuousOn hc ht)
        ((hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr hIv0 (hIv0 t ht))
    rw [Lp.ext_iff]
    have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (integrable_lp_Ioo (v t)).locallyIntegrable fun φ hφ _ ↦ by
        simpa [smul_eq_mul, mul_comm] using hOrth φ hφ.continuous
    filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))] with y hy hy0
    simp only [Pi.zero_apply] at hy0
    rw [hy, hy0]
  exact fun t ht ↦ ⟨hϑ_zero t ht, hu_zero t ht, hv_zero t ht⟩

/-- **Uniqueness of weak closed-loop error solutions**: any two weak solutions
on $[0, \infty)$ with $D > 0$ and $c_0 \ge 0$ sharing the same initial data at $t = 0$ coincide for
all $t \ge 0$. -/
theorem weakClosedLoopErrorSolution_unique {D c₀ KBar : ℝ} (hD : 0 < D) (hc₀ : 0 ≤ c₀)
    {ϑ₁ ϑ₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → TauCeti.W1p volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2}
    {v₁ v₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) D))}
    (h₁ : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ₁ u₁ v₁)
    (h₂ : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ₂ u₂ v₂)
    (hϑ0 : ϑ₁ 0 = ϑ₂ 0) (hu0 : u₁ 0 = u₂ 0) (hv0 : v₁ 0 = v₂ 0) :
    ∀ t ≥ 0, ϑ₁ t = ϑ₂ t ∧ u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  have hZero := weakClosedLoopErrorSolution_eq_zero_of_zero_init hD hc₀ (h₁.sub h₂)
    (sub_eq_zero.mpr hϑ0) (sub_eq_zero.mpr hu0) (sub_eq_zero.mpr hv0)
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hZero t ht
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩

end

end Papers.arxiv_2601_02607
