module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Hypotheses for Time-Periodic Bistable ODEs and Dirac Controls

Defines the standing hypotheses `(H1)`–`(H7)` and `(H12)`, ODE solution predicates, attractivity,
principal eigenvalue, control antiderivative `G = ∫ 1/g` and its inverse `G⁻¹`, Carathéodory
control solutions, and asymptotic single- and two-jump impulse problems from `arXiv:2601.08630v1`.

## Main declarations

* `Papers.arxiv_2601_08630.partialP`, `partialPP`: spatial derivatives in `p ∈ [0, 1]`.
* `HasJointC2Regularity`, `HasSpatialC2Regularity`, `IsTimePeriodic`, `HasZeroBoundary`,
  `HasNegBoundaryMeanDeriv`, `HasBistableMean`, `HasBistableODEHyps`.
* `meanNonlinearity`, `rescaledNonlinearity`, `IsOdefSol`, `IsOdefSolFrom`,
  `IsAttractivePeriodicSol`, `principalEigenvalue`.
* `HasControlWeightHyp`, `HasCarryingCapacityHyp`, `HasC2CarryingCapacity`.
* `controlAntideriv`, `controlAntiderivInv`, `IsCaratheodoryControlSol`,
  `singlePulseControl`, `doublePulseControl`, `IsAsymptoticJumpSol`, `IsTwoJumpSol`.

## Source correspondence

* `main_results.tex`: hypotheses `(H1)`–`(H7)`, Eq. (1) (`ODE`),
  attractivity definition, Eq. (2) (`controlsyst_g_wo_K`), Eq. (4) (`Cauchy_IVP`),
  Eq. (8) (`Cauchy_IVP_2lachers`).
* `application_wolbachia.tex`: hypothesis `(H12)` (`hyp_Kreg`).

## Formalization Notes

* Remarks in `main_results.tex:324` and claims in `application_wolbachia.tex:161, 249` assert
  joint `C²` regularity `(H1)` when `m` is only `C¹` or `K` is only `C²`; all ODE and control
  theorems hold under `HasSpatialC2Regularity` (`(H1')`), which is implied by `(H1)`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Partial derivatives and standing hypotheses on `f` -/

/-- Spatial first derivative `∂_p f(t, p)` within `[0, 1]`. -/
noncomputable def partialP (f : ℝ → ℝ → ℝ) (t p : ℝ) : ℝ :=
  derivWithin (f t) (Icc (0 : ℝ) 1) p

theorem partialP_def (f : ℝ → ℝ → ℝ) (t p : ℝ) :
    partialP f t p = derivWithin (f t) (Icc (0 : ℝ) 1) p := by rfl

/-- Spatial second derivative `∂_{pp} f(t, p)` within `[0, 1]`. -/
noncomputable def partialPP (f : ℝ → ℝ → ℝ) (t p : ℝ) : ℝ :=
  derivWithin (partialP f t) (Icc (0 : ℝ) 1) p

theorem partialPP_def (f : ℝ → ℝ → ℝ) (t p : ℝ) :
    partialPP f t p = derivWithin (partialP f t) (Icc (0 : ℝ) 1) p := by rfl

/-- Hypothesis `(H1)`: `f` is jointly `C²` on `ℝ₊ × [0, 1]`. -/
def HasJointC2Regularity (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)

theorem hasJointC2Regularity_def (f : ℝ → ℝ → ℝ) :
    HasJointC2Regularity f =
      ContDiffOn ℝ 2 (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem hasJointC2Regularity_iff {f : ℝ → ℝ → ℝ} :
    HasJointC2Regularity f ↔
      ContDiffOn ℝ 2 (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by rfl

/-- Sharp spatial `C²` regularity `(H1')`: `f` and its first two `p`-derivatives are jointly
continuous on `ℝ₊ × [0, 1]`, and `p ↦ f(t, p)` is `C²` on `[0, 1]` for every `t ≥ 0`. -/
def HasSpatialC2Regularity (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1)) ∧
  ContinuousOn (fun q : ℝ × ℝ ↦ partialP f q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
  ContinuousOn (fun q : ℝ × ℝ ↦ partialPP f q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)

theorem hasSpatialC2Regularity_def (f : ℝ → ℝ → ℝ) :
    HasSpatialC2Regularity f =
      (ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
       (∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1)) ∧
       ContinuousOn (fun q : ℝ × ℝ ↦ partialP f q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
       ContinuousOn (fun q : ℝ × ℝ ↦ partialPP f q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)) := by
  rfl

@[simp, grind =]
theorem hasSpatialC2Regularity_iff {f : ℝ → ℝ → ℝ} :
    HasSpatialC2Regularity f ↔
      ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1)) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ partialP f q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ partialPP f q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  Iff.rfl

/-- Joint `C²` regularity `(H1)` implies spatial `C²` regularity `(H1')`. -/
theorem HasJointC2Regularity.to_hasSpatialC2Regularity {f : ℝ → ℝ → ℝ}
    (hf : HasJointC2Regularity f) : HasSpatialC2Regularity f := by
  have hS_uniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_Icc_zero_one
  have hI_uniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc_zero_one
  have hcont : ContinuousOn (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    hf.continuousOn
  have hslice : ∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (f t) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hmap : ContDiff ℝ 2 (fun p : ℝ ↦ (t, p)) :=
      (contDiff_const.prodMk contDiff_id).of_le le_top
    exact hf.comp hmap.contDiffOn fun p hp ↦ ⟨ht, hp⟩
  have hderiv_eq : EqOn (fun q : ℝ × ℝ ↦ partialP f q.1 q.2)
      (fun q : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry f)
        (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) q ((0 : ℝ), (1 : ℝ)))
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    intro ⟨t, p⟩ htp
    have hft := ((hslice t htp.1).contDiffWithinAt htp.2).differentiableWithinAt
      (by simp)
    have hF := (hf.contDiffWithinAt htp).differentiableWithinAt (by simp)
    have hfd_slice : HasFDerivWithinAt (f t)
        (fderivWithin ℝ (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (t, p) |>.comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ))
        (Icc (0 : ℝ) 1) p :=
      hF.hasFDerivWithinAt.comp p (hasFDerivAt_const t p |>.prodMk (hasFDerivAt_id p)
        |>.hasFDerivWithinAt) (fun q hq ↦ ⟨htp.1, hq⟩)
    have h1 := hft.hasFDerivWithinAt.hasDerivWithinAt
    have h2 := hfd_slice.hasDerivWithinAt
    have huniq := (hI_uniq p htp.2).eq_deriv _ h1 h2
    simpa [partialP_def, derivWithin] using huniq
  have hcont_P : ContinuousOn (fun q : ℝ × ℝ ↦ partialP f q.1 q.2)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    have hcd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        fderivWithin ℝ (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) q ((0 : ℝ), (1 : ℝ)))
        (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      (hf.fderivWithin hS_uniq (by norm_num)).clm_apply contDiffOn_const
    exact hcd.continuousOn.congr hderiv_eq
  have hcd_P : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ partialP f q.1 q.2)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    have hcd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
        fderivWithin ℝ (Function.uncurry f) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) q ((0 : ℝ), (1 : ℝ)))
        (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      (hf.fderivWithin hS_uniq (by norm_num)).clm_apply contDiffOn_const
    exact hcd.congr hderiv_eq
  have hderiv2_eq : EqOn (fun q : ℝ × ℝ ↦ partialPP f q.1 q.2)
      (fun q : ℝ × ℝ ↦ fderivWithin ℝ (fun q : ℝ × ℝ ↦ partialP f q.1 q.2)
        (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) q ((0 : ℝ), (1 : ℝ)))
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    intro ⟨t, p⟩ htp
    have hP_slice : ContDiffOn ℝ 1 (partialP f t) (Icc (0 : ℝ) 1) :=
      (hslice t htp.1).derivWithin hI_uniq (by norm_num)
    have hpt := (hP_slice.contDiffWithinAt htp.2).differentiableWithinAt (by simp)
    have hP := (hcd_P.contDiffWithinAt htp).differentiableWithinAt (by simp)
    have hfd_slice : HasFDerivWithinAt (partialP f t)
        (fderivWithin ℝ (fun q : ℝ × ℝ ↦ partialP f q.1 q.2)
          (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (t, p) |>.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))
        (Icc (0 : ℝ) 1) p :=
      hP.hasFDerivWithinAt.comp p (hasFDerivAt_const t p |>.prodMk (hasFDerivAt_id p)
        |>.hasFDerivWithinAt) (fun q hq ↦ ⟨htp.1, hq⟩)
    exact (hI_uniq p htp.2).eq_deriv _ hpt.hasFDerivWithinAt.hasDerivWithinAt
      hfd_slice.hasDerivWithinAt
  have hcont_PP : ContinuousOn (fun q : ℝ × ℝ ↦ partialPP f q.1 q.2)
      (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    have hcd : ContDiffOn ℝ 0 (fun q : ℝ × ℝ ↦
        fderivWithin ℝ (fun q : ℝ × ℝ ↦ partialP f q.1 q.2)
          (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) q ((0 : ℝ), (1 : ℝ)))
        (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
      (hcd_P.fderivWithin hS_uniq (by norm_num)).clm_apply contDiffOn_const
    exact hcd.continuousOn.congr hderiv2_eq
  exact ⟨hcont, hslice, hcont_P, hcont_PP⟩

/-- Hypothesis `(H2)`: `f` is `T`-periodic in `t ≥ 0` with `0 < T`. -/
def IsTimePeriodic (f : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, f (t + T) p = f t p

theorem isTimePeriodic_def (f : ℝ → ℝ → ℝ) (T : ℝ) :
    IsTimePeriodic f T =
      (0 < T ∧ ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, f (t + T) p = f t p) := by rfl

@[simp, grind =]
theorem isTimePeriodic_iff {f : ℝ → ℝ → ℝ} {T : ℝ} :
    IsTimePeriodic f T ↔
      0 < T ∧ ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, f (t + T) p = f t p := by rfl

/-- Hypothesis `(H3)`: `f(t, 0) = f(t, 1) = 0` for all `t ≥ 0`. -/
def HasZeroBoundary (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), f t 0 = 0 ∧ f t 1 = 0

theorem hasZeroBoundary_def (f : ℝ → ℝ → ℝ) :
    HasZeroBoundary f = (∀ t ∈ Ici (0 : ℝ), f t 0 = 0 ∧ f t 1 = 0) := by rfl

@[simp, grind =]
theorem hasZeroBoundary_iff {f : ℝ → ℝ → ℝ} :
    HasZeroBoundary f ↔ ∀ t ∈ Ici (0 : ℝ), f t 0 = 0 ∧ f t 1 = 0 := by rfl

/-- Hypothesis `(H4)`: `(1 / T) ∫₀ᵀ ∂_p f(t, 0) dt < 0` and `(1 / T) ∫₀ᵀ ∂_p f(t, 1) dt < 0`. -/
def HasNegBoundaryMeanDeriv (f : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t 0) < 0 ∧
  (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t 1) < 0

theorem hasNegBoundaryMeanDeriv_def (f : ℝ → ℝ → ℝ) (T : ℝ) :
    HasNegBoundaryMeanDeriv f T =
      ((1 / T) * (∫ t in (0 : ℝ)..T, partialP f t 0) < 0 ∧
       (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t 1) < 0) := by rfl

@[simp, grind =]
theorem hasNegBoundaryMeanDeriv_iff {f : ℝ → ℝ → ℝ} {T : ℝ} :
    HasNegBoundaryMeanDeriv f T ↔
      (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t 0) < 0 ∧
      (1 / T) * (∫ t in (0 : ℝ)..T, partialP f t 1) < 0 := by rfl

/-- Standing hypotheses `(H1')` + `(H2)`–`(H4)` for the time-periodic bistable ODE. -/
def HasBistableODEHyps (f : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  HasSpatialC2Regularity f ∧ IsTimePeriodic f T ∧ HasZeroBoundary f ∧
    HasNegBoundaryMeanDeriv f T

theorem hasBistableODEHyps_def (f : ℝ → ℝ → ℝ) (T : ℝ) :
    HasBistableODEHyps f T =
      (HasSpatialC2Regularity f ∧ IsTimePeriodic f T ∧ HasZeroBoundary f ∧
        HasNegBoundaryMeanDeriv f T) := by rfl

@[simp, grind =]
theorem hasBistableODEHyps_iff {f : ℝ → ℝ → ℝ} {T : ℝ} :
    HasBistableODEHyps f T ↔
      HasSpatialC2Regularity f ∧ IsTimePeriodic f T ∧ HasZeroBoundary f ∧
        HasNegBoundaryMeanDeriv f T := by rfl

/-- Joint `C²` hypotheses `(H1)`–`(H4)` entail `HasBistableODEHyps`. -/
theorem hasBistableODEHyps_of_jointC2 {f : ℝ → ℝ → ℝ} {T : ℝ}
    (h1 : HasJointC2Regularity f) (h2 : IsTimePeriodic f T)
    (h3 : HasZeroBoundary f) (h4 : HasNegBoundaryMeanDeriv f T) :
    HasBistableODEHyps f T :=
  ⟨h1.to_hasSpatialC2Regularity, h2, h3, h4⟩

/-- Mean nonlinearity `f_m(p) = (1 / T) ∫₀ᵀ f(t, p) dt`. -/
noncomputable def meanNonlinearity (f : ℝ → ℝ → ℝ) (T p : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, f t p

theorem meanNonlinearity_def (f : ℝ → ℝ → ℝ) (T p : ℝ) :
    meanNonlinearity f T p = (1 / T) * ∫ t in (0 : ℝ)..T, f t p := by rfl

/-- Time-rescaled `1`-periodic nonlinearity `f̂(s, p) = f(T * s, p)`. -/
noncomputable def rescaledNonlinearity (f : ℝ → ℝ → ℝ) (T s p : ℝ) : ℝ :=
  f (T * s) p

theorem rescaledNonlinearity_def (f : ℝ → ℝ → ℝ) (T s p : ℝ) :
    rescaledNonlinearity f T s p = f (T * s) p := by rfl

@[simp, grind =]
theorem rescaledNonlinearity_apply (f : ℝ → ℝ → ℝ) (T s p : ℝ) :
    rescaledNonlinearity f T s p = f (T * s) p := by rfl

/-- Rescaled mean derivative hypothesis `(H4b)`: `∫₀¹ ∂_p f̂(s, 0) ds < 0` and `< 0` at `1`. -/
theorem hasNegBoundaryMeanDeriv_iff_rescaled {f : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    HasNegBoundaryMeanDeriv f T ↔
      (∫ s in (0 : ℝ)..1, partialP (rescaledNonlinearity f T) s 0) < 0 ∧
      (∫ s in (0 : ℝ)..1, partialP (rescaledNonlinearity f T) s 1) < 0 := by
  have hchange (p : ℝ) :
      (∫ s in (0 : ℝ)..1, partialP (rescaledNonlinearity f T) s p) =
        (1 / T) * ∫ t in (0 : ℝ)..T, partialP f t p := by
    have heq : (fun s ↦ partialP (rescaledNonlinearity f T) s p) =
        fun s ↦ partialP f (T * s) p := by
      funext s
      have hfn : rescaledNonlinearity f T s = f (T * s) :=
        funext fun q ↦ rescaledNonlinearity_def f T s q
      simp only [partialP_def, hfn]
    rw [heq]
    have hsub := intervalIntegral.integral_comp_mul_left (fun t ↦ partialP f t p) hT.ne'
      (a := (0 : ℝ)) (b := 1)
    simpa [smul_eq_mul, mul_zero, mul_one, one_div] using hsub
  simp only [hasNegBoundaryMeanDeriv_iff, hchange 0, hchange 1]

/-- Bistable hypothesis `(H7)` (`hyp_bistable_fm`) on a 1-periodic mean nonlinearity `f_m`. -/
def HasBistableMean (fm : ℝ → ℝ) : Prop :=
  ∃ θbar ∈ Ioo (0 : ℝ) 1,
    fm 0 = 0 ∧ fm θbar = 0 ∧ fm 1 = 0 ∧
    (∀ p ∈ Ioo (0 : ℝ) θbar, fm p < 0) ∧
    (∀ p ∈ Ioo θbar 1, 0 < fm p) ∧
    0 < derivWithin fm (Icc (0 : ℝ) 1) θbar

theorem hasBistableMean_def (fm : ℝ → ℝ) :
    HasBistableMean fm =
      (∃ θbar ∈ Ioo (0 : ℝ) 1,
        fm 0 = 0 ∧ fm θbar = 0 ∧ fm 1 = 0 ∧
        (∀ p ∈ Ioo (0 : ℝ) θbar, fm p < 0) ∧
        (∀ p ∈ Ioo θbar 1, 0 < fm p) ∧
        0 < derivWithin fm (Icc (0 : ℝ) 1) θbar) := by rfl

@[simp, grind =]
theorem hasBistableMean_iff {fm : ℝ → ℝ} :
    HasBistableMean fm ↔
      ∃ θbar ∈ Ioo (0 : ℝ) 1,
        fm 0 = 0 ∧ fm θbar = 0 ∧ fm 1 = 0 ∧
        (∀ p ∈ Ioo (0 : ℝ) θbar, fm p < 0) ∧
        (∀ p ∈ Ioo θbar 1, 0 < fm p) ∧
        0 < derivWithin fm (Icc (0 : ℝ) 1) θbar := by rfl

/-! ### Uncontrolled ODE solutions, attractivity, and principal eigenvalue -/

/-- Solution of `p'(t) = f(t, p(t))` on `[t₀, +∞)` taking values in `[0, 1]`. -/
def IsOdefSol (f : ℝ → ℝ → ℝ) (t₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici t₀, p t ∈ Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Ici t₀, HasDerivWithinAt p (f t (p t)) (Ici t₀) t)

theorem isOdefSol_def (f : ℝ → ℝ → ℝ) (t₀ : ℝ) (p : ℝ → ℝ) :
    IsOdefSol f t₀ p =
      ((∀ t ∈ Ici t₀, p t ∈ Icc (0 : ℝ) 1) ∧
       (∀ t ∈ Ici t₀, HasDerivWithinAt p (f t (p t)) (Ici t₀) t)) := by rfl

@[simp, grind =]
theorem isOdefSol_iff {f : ℝ → ℝ → ℝ} {t₀ : ℝ} {p : ℝ → ℝ} :
    IsOdefSol f t₀ p ↔
      (∀ t ∈ Ici t₀, p t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt p (f t (p t)) (Ici t₀) t) := by rfl

/-- Solution of `p'(t) = f(t, p(t))` on `[t₀, +∞)` with `p(t₀) = p₀`. -/
def IsOdefSolFrom (f : ℝ → ℝ → ℝ) (t₀ p₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  IsOdefSol f t₀ p ∧ p t₀ = p₀

theorem isOdefSolFrom_def (f : ℝ → ℝ → ℝ) (t₀ p₀ : ℝ) (p : ℝ → ℝ) :
    IsOdefSolFrom f t₀ p₀ p = (IsOdefSol f t₀ p ∧ p t₀ = p₀) := by rfl

@[simp, grind =]
theorem isOdefSolFrom_iff {f : ℝ → ℝ → ℝ} {t₀ p₀ : ℝ} {p : ℝ → ℝ} :
    IsOdefSolFrom f t₀ p₀ p ↔ IsOdefSol f t₀ p ∧ p t₀ = p₀ := by rfl

/-- A `T`-periodic solution `pT` on `ℝ₊` taking values in `[0, 1]` (or `(0, 1)`). -/
def IsPeriodicOdefSol (f : ℝ → ℝ → ℝ) (T : ℝ) (pT : ℝ → ℝ) : Prop :=
  IsOdefSol f 0 pT ∧ ∀ t ∈ Ici (0 : ℝ), pT (t + T) = pT t

theorem isPeriodicOdefSol_def (f : ℝ → ℝ → ℝ) (T : ℝ) (pT : ℝ → ℝ) :
    IsPeriodicOdefSol f T pT =
      (IsOdefSol f 0 pT ∧ ∀ t ∈ Ici (0 : ℝ), pT (t + T) = pT t) := by rfl

@[simp, grind =]
theorem isPeriodicOdefSol_iff {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ} :
    IsPeriodicOdefSol f T pT ↔
      IsOdefSol f 0 pT ∧ ∀ t ∈ Ici (0 : ℝ), pT (t + T) = pT t := by rfl

/-- Attractivity of a `T`-periodic solution `pT` of `p' = f(t, p)`. -/
def IsAttractivePeriodicSol (f : ℝ → ℝ → ℝ) (T : ℝ) (pT : ℝ → ℝ) : Prop :=
  IsPeriodicOdefSol f T pT ∧
  ∃ η > 0, ∀ p : ℝ → ℝ, IsOdefSol f 0 p → |p 0 - pT 0| < η →
    Tendsto (fun t ↦ |p t - pT t|) atTop (𝓝 0)

theorem isAttractivePeriodicSol_def (f : ℝ → ℝ → ℝ) (T : ℝ) (pT : ℝ → ℝ) :
    IsAttractivePeriodicSol f T pT =
      (IsPeriodicOdefSol f T pT ∧
       ∃ η > 0, ∀ p : ℝ → ℝ, IsOdefSol f 0 p → |p 0 - pT 0| < η →
         Tendsto (fun t ↦ |p t - pT t|) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isAttractivePeriodicSol_iff {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ} :
    IsAttractivePeriodicSol f T pT ↔
      IsPeriodicOdefSol f T pT ∧
      ∃ η > 0, ∀ p : ℝ → ℝ, IsOdefSol f 0 p → |p 0 - pT 0| < η →
        Tendsto (fun t ↦ |p t - pT t|) atTop (𝓝 0) := by rfl

/-- Principal eigenvalue `λ = -(1 / T) ∫₀ᵀ ∂_p f(t, p^T(t)) dt` associated to `(f, p^T)`. -/
noncomputable def principalEigenvalue (f : ℝ → ℝ → ℝ) (T : ℝ) (pT : ℝ → ℝ) : ℝ :=
  -(1 / T) * ∫ t in (0 : ℝ)..T, partialP f t (pT t)

theorem principalEigenvalue_def (f : ℝ → ℝ → ℝ) (T : ℝ) (pT : ℝ → ℝ) :
    principalEigenvalue f T pT = -(1 / T) * ∫ t in (0 : ℝ)..T, partialP f t (pT t) := by rfl

/-! ### Hypotheses `(H5)` on `g`, `(H6)` and `(H12)` (`hyp_Kreg`) on `K`, and antiderivative `G` -/

/-- Hypothesis `(H5)`: `g` is Lipschitz continuous and strictly decreasing on `[0, 1]` with
`g(0) = 1` and `g(1) = 0`. -/
def HasControlWeightHyp (g : ℝ → ℝ) : Prop :=
  (∃ L : ℝ≥0, LipschitzOnWith L g (Icc (0 : ℝ) 1)) ∧
  StrictAntiOn g (Icc (0 : ℝ) 1) ∧ g 0 = 1 ∧ g 1 = 0

theorem hasControlWeightHyp_def (g : ℝ → ℝ) :
    HasControlWeightHyp g =
      ((∃ L : ℝ≥0, LipschitzOnWith L g (Icc (0 : ℝ) 1)) ∧
        StrictAntiOn g (Icc (0 : ℝ) 1) ∧ g 0 = 1 ∧ g 1 = 0) := by rfl

@[simp, grind =]
theorem hasControlWeightHyp_iff {g : ℝ → ℝ} :
    HasControlWeightHyp g ↔
      (∃ L : ℝ≥0, LipschitzOnWith L g (Icc (0 : ℝ) 1)) ∧
      StrictAntiOn g (Icc (0 : ℝ) 1) ∧ g 0 = 1 ∧ g 1 = 0 := by rfl

theorem HasControlWeightHyp.continuousOn {g : ℝ → ℝ} (hg : HasControlWeightHyp g) :
    ContinuousOn g (Icc (0 : ℝ) 1) := by
  obtain ⟨⟨L, hL⟩, -⟩ := hg
  exact hL.continuousOn

theorem HasControlWeightHyp.pos_of_mem_Ico {g : ℝ → ℝ} (hg : HasControlWeightHyp g)
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) : 0 < g p := by
  rw [← hg.2.2.2]
  exact hg.2.1 (Ico_subset_Icc_self hp) (right_mem_Icc.mpr zero_le_one) hp.2

theorem HasControlWeightHyp.le_one_of_mem {g : ℝ → ℝ} (hg : HasControlWeightHyp g)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : g p ≤ 1 := by
  rw [← hg.2.2.1]
  exact hg.2.1.antitoneOn (left_mem_Icc.mpr zero_le_one) hp hp.1

theorem HasControlWeightHyp.nonneg_of_mem {g : ℝ → ℝ} (hg : HasControlWeightHyp g)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ g p := by
  rw [← hg.2.2.2]
  exact hg.2.1.antitoneOn hp (right_mem_Icc.mpr zero_le_one) hp.2

/-- Hypothesis `(H6)`: `K` is continuous and `T`-periodic on `ℝ₊` with `K > 0` on `[0, T]`. -/
def HasCarryingCapacityHyp (K : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ ContinuousOn K (Ici (0 : ℝ)) ∧
  (∀ t ∈ Ici (0 : ℝ), K (t + T) = K t) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 < K t)

theorem hasCarryingCapacityHyp_def (K : ℝ → ℝ) (T : ℝ) :
    HasCarryingCapacityHyp K T =
      (0 < T ∧ ContinuousOn K (Ici (0 : ℝ)) ∧
       (∀ t ∈ Ici (0 : ℝ), K (t + T) = K t) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 < K t)) := by rfl

@[simp, grind =]
theorem hasCarryingCapacityHyp_iff {K : ℝ → ℝ} {T : ℝ} :
    HasCarryingCapacityHyp K T ↔
      0 < T ∧ ContinuousOn K (Ici (0 : ℝ)) ∧
      (∀ t ∈ Ici (0 : ℝ), K (t + T) = K t) ∧ (∀ t ∈ Icc (0 : ℝ) T, 0 < K t) := by rfl

/-- Hypothesis `(H12)` (`hyp_Kreg`): `K` satisfies `(H6)` and is `C²` on `ℝ₊`. -/
def HasC2CarryingCapacity (K : ℝ → ℝ) (T : ℝ) : Prop :=
  HasCarryingCapacityHyp K T ∧ ContDiffOn ℝ 2 K (Ici (0 : ℝ))

theorem hasC2CarryingCapacity_def (K : ℝ → ℝ) (T : ℝ) :
    HasC2CarryingCapacity K T =
      (HasCarryingCapacityHyp K T ∧ ContDiffOn ℝ 2 K (Ici (0 : ℝ))) := by rfl

@[simp, grind =]
theorem hasC2CarryingCapacity_iff {K : ℝ → ℝ} {T : ℝ} :
    HasC2CarryingCapacity K T ↔
      HasCarryingCapacityHyp K T ∧ ContDiffOn ℝ 2 K (Ici (0 : ℝ)) := by rfl

private lemma mem_Icc_period_of_nonneg {K : ℝ → ℝ} {T t : ℝ} (hT : 0 < T)
    (hper : ∀ s ∈ Ici (0 : ℝ), K (s + T) = K s) (ht : 0 ≤ t) :
    ∃ r ∈ Ico (0 : ℝ) T, K t = K r := by
  let k : ℕ := Nat.floor (t / T)
  have hk_le : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
  have hk_lt : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_ge : 0 ≤ t - (k : ℝ) * T := by linarith [(le_div_iff₀ hT).mp hk_le]
  have hr_lt : t - (k : ℝ) * T < T := by linarith [(div_lt_iff₀ hT).mp hk_lt]
  have hshift : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), K (s + (n : ℝ) * T) = K s := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hper (s + (n : ℝ) * T) (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih s hs]
  refine ⟨t - (k : ℝ) * T, ⟨hr_ge, hr_lt⟩, ?_⟩
  have hEq := hshift k (t - (k : ℝ) * T) hr_ge
  simpa [sub_add_cancel] using hEq

theorem HasCarryingCapacityHyp.pos_of_nonneg {K : ℝ → ℝ} {T t : ℝ}
    (hK : HasCarryingCapacityHyp K T) (ht : 0 ≤ t) : 0 < K t := by
  obtain ⟨r, hr, hEq⟩ := mem_Icc_period_of_nonneg hK.1 hK.2.2.1 ht
  rw [hEq]
  exact hK.2.2.2 r (Ico_subset_Icc_self hr)

theorem HasCarryingCapacityHyp.exists_pos_min {K : ℝ → ℝ} {T : ℝ}
    (hK : HasCarryingCapacityHyp K T) :
    ∃ Kmin > 0, ∀ t ∈ Ici (0 : ℝ), Kmin ≤ K t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hK.1.le) (hK.2.1.mono Icc_subset_Ici_self)
  refine ⟨K t₀, hK.2.2.2 t₀ ht₀, fun t ht ↦ ?_⟩
  obtain ⟨r, hr, hEq⟩ := mem_Icc_period_of_nonneg hK.1 hK.2.2.1 ht
  rw [hEq]
  exact hmin (Ico_subset_Icc_self hr)

theorem HasCarryingCapacityHyp.exists_max {K : ℝ → ℝ} {T : ℝ}
    (hK : HasCarryingCapacityHyp K T) :
    ∃ Kmax > 0, ∀ t ∈ Ici (0 : ℝ), K t ≤ Kmax := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hK.1.le) (hK.2.1.mono Icc_subset_Ici_self)
  refine ⟨K t₀, hK.2.2.2 t₀ ht₀, fun t ht ↦ ?_⟩
  obtain ⟨r, hr, hEq⟩ := mem_Icc_period_of_nonneg hK.1 hK.2.2.1 ht
  rw [hEq]
  exact hmax (Ico_subset_Icc_self hr)

/-- Canonical antiderivative `G(p) = ∫₀ᵖ (g s)⁻¹ ds` vanishing at `0`. -/
noncomputable def controlAntideriv (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..p, (g s)⁻¹

theorem controlAntideriv_def (g : ℝ → ℝ) (p : ℝ) :
    controlAntideriv g p = ∫ s in (0 : ℝ)..p, (g s)⁻¹ := by rfl

@[simp, grind =]
theorem controlAntideriv_zero (g : ℝ → ℝ) : controlAntideriv g 0 = 0 := by
  simp [controlAntideriv_def]

theorem HasControlWeightHyp.intervalIntegrable_inv {g : ℝ → ℝ} (hg : HasControlWeightHyp g)
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ (g s)⁻¹) volume 0 p := by
  refine ContinuousOn.intervalIntegrable_of_Icc hp.1 ?_
  intro s hs
  exact ((hg.continuousOn s (Icc_subset_Icc_right hp.2.le hs)).mono
    (Icc_subset_Icc_right hp.2.le)).inv₀
    (hg.pos_of_mem_Ico ⟨hs.1, hs.2.trans_lt hp.2⟩).ne'

theorem HasControlWeightHyp.hasDerivWithinAt_controlAntideriv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (controlAntideriv g) (g p)⁻¹ (Ico (0 : ℝ) 1) p := by
  obtain ⟨r, hrp, hr1⟩ := exists_between hp.2
  have hcont : ContinuousOn (fun s ↦ (g s)⁻¹) (Icc 0 r) := fun s hs ↦
    ((hg.continuousOn s (Icc_subset_Icc_right hr1.le hs)).mono
      (Icc_subset_Icc_right hr1.le)).inv₀
      (hg.pos_of_mem_Ico ⟨hs.1, hs.2.trans_lt hr1⟩).ne'
  have hint : IntervalIntegrable (fun s ↦ (g s)⁻¹) volume 0 p :=
    hg.intervalIntegrable_inv hp
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ (g s)⁻¹) (𝓝[Icc 0 r] p) volume :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p
  have hc_within : ContinuousWithinAt (fun s ↦ (g s)⁻¹) (Icc 0 r) p :=
    hcont p ⟨hp.1, hrp.le⟩
  have : Fact (p ∈ Icc (0 : ℝ) r) := ⟨⟨hp.1, hrp.le⟩⟩
  have hd_Icc := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 r)
    hint hmeas hc_within
  have hfn : (fun u ↦ ∫ s in (0 : ℝ)..u, (g s)⁻¹) = controlAntideriv g :=
    funext fun u ↦ (controlAntideriv_def g u).symm
  rw [hfn] at hd_Icc
  refine hd_Icc.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrp)] with s hmem hs
  exact ⟨hmem.1, hs.le⟩

theorem HasControlWeightHyp.hasDerivAt_controlAntideriv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (controlAntideriv g) (g p)⁻¹ p :=
  (hg.hasDerivWithinAt_controlAntideriv ⟨hp.1.le, hp.2⟩).hasDerivAt
    (Ico_mem_nhds hp.1 hp.2)

theorem HasControlWeightHyp.continuousOn_controlAntideriv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) : ContinuousOn (controlAntideriv g) (Ico (0 : ℝ) 1) :=
  fun _ hp ↦ (hg.hasDerivWithinAt_controlAntideriv hp).continuousWithinAt

theorem HasControlWeightHyp.strictMonoOn_controlAntideriv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) : StrictMonoOn (controlAntideriv g) (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg.continuousOn_controlAntideriv ?_
  intro p hp
  rw [interior_Ico] at hp
  rw [(hg.hasDerivAt_controlAntideriv hp).deriv]
  exact inv_pos.mpr (hg.pos_of_mem_Ico ⟨hp.1.le, hp.2⟩)

theorem HasControlWeightHyp.controlAntideriv_pos {g : ℝ → ℝ} (hg : HasControlWeightHyp g)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < controlAntideriv g p := by
  rw [← controlAntideriv_zero g]
  exact hg.strictMonoOn_controlAntideriv ⟨le_rfl, zero_lt_one⟩ ⟨hp.1.le, hp.2⟩ hp.1

theorem HasControlWeightHyp.controlAntideriv_nonneg {g : ℝ → ℝ} (hg : HasControlWeightHyp g)
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) : 0 ≤ controlAntideriv g p := by
  rw [← controlAntideriv_zero g]
  exact hg.strictMonoOn_controlAntideriv.monotoneOn ⟨le_rfl, zero_lt_one⟩ hp hp.1

theorem HasControlWeightHyp.tendsto_controlAntideriv_atTop {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) :
    Tendsto (controlAntideriv g) (𝓝[<] (1 : ℝ)) atTop := by
  obtain ⟨L, hL⟩ := hg.1
  have hL_pos : (0 : ℝ) < L := by
    have h1 := hL.dist_le_mul (0 : ℝ) (left_mem_Icc.mpr zero_le_one) 1
      (right_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq, hg.2.2.1, hg.2.2.2, sub_zero, abs_one, Real.dist_eq, zero_sub,
      abs_neg, abs_one, mul_one] at h1
    linarith
  have hsub_t : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact sub_pos.mpr hp
  have hlog : Tendsto (fun p : ℝ ↦ (1 / (L : ℝ)) * (-Real.log (1 - p))) (𝓝[<] (1 : ℝ))
      atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_t))
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with p hp
  have hint_g := hg.intervalIntegrable_inv hp
  have hcont_l : ContinuousOn (fun s : ℝ ↦ ((L : ℝ) * (1 - s))⁻¹) (Icc 0 p) := by
    intro s hs
    refine ContinuousWithinAt.inv₀ ?_ ?_
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
    · have : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hp.2)
      positivity
  have hint_l : IntervalIntegrable (fun s : ℝ ↦ ((L : ℝ) * (1 - s))⁻¹) volume 0 p :=
    hcont_l.intervalIntegrable_of_Icc hp.1
  have hle : (∫ s in (0 : ℝ)..p, ((L : ℝ) * (1 - s))⁻¹) ≤ controlAntideriv g p := by
    refine intervalIntegral.integral_mono_on hp.1 hint_l hint_g fun s hs ↦ ?_
    have hgs : g s ≤ (L : ℝ) * (1 - s) := by
      have h := hL.dist_le_mul 1 (right_mem_Icc.mpr zero_le_one) s
        (Icc_subset_Icc_right hp.2.le hs)
      rw [Real.dist_eq, hg.2.2.2, zero_sub, abs_neg,
        abs_of_nonneg (hg.nonneg_of_mem (Icc_subset_Icc_right hp.2.le hs)),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hs.2.trans hp.2.le))] at h
      exact h
    have hpos_g : 0 < g s := hg.pos_of_mem_Ico ⟨hs.1, hs.2.trans_lt hp.2⟩
    exact (inv_le_inv₀ (mul_pos hL_pos (sub_pos.mpr (hs.2.trans_lt hp.2))) hpos_g).mpr hgs
  have hcalc : (∫ s in (0 : ℝ)..p, ((L : ℝ) * (1 - s))⁻¹) =
      (1 / (L : ℝ)) * (-Real.log (1 - p)) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) p,
        HasDerivAt (fun x ↦ -(1 / (L : ℝ)) * Real.log (1 - x)) ((L : ℝ) * (1 - s))⁻¹ s := by
      intro s hs
      rw [uIcc_of_le hp.1] at hs
      have h1s : 1 - s ≠ 0 := (sub_pos.mpr (hs.2.trans_lt hp.2)).ne'
      have hsub := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      have hlog := (Real.hasDerivAt_log h1s).comp s hsub
      exact (hlog.const_mul (-(1 / (L : ℝ)))).congr_deriv (by field_simp [hL_pos.ne', h1s]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_l
    simp only [sub_zero, Real.log_one, mul_zero] at hftc
    linarith
  linarith

/-- Any two antiderivatives of `1 / g` on `[0, 1)` have identical increments. -/
theorem HasControlWeightHyp.sub_eq_controlAntideriv_sub {g G : ℝ → ℝ}
    (hg : HasControlWeightHyp g)
    (hG : ∀ p ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G (g p)⁻¹ (Ico (0 : ℝ) 1) p)
    {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    G b - G a = controlAntideriv g b - controlAntideriv g a := by
  have hdiff : ∀ p ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun x ↦ G x - controlAntideriv g x)
      0 (Ico (0 : ℝ) 1) p := fun p hp ↦
    ((hG p hp).sub (hg.hasDerivWithinAt_controlAntideriv hp)).congr_deriv (sub_self _)
  have huniq : UniqueDiffOn ℝ (Ico (0 : ℝ) 1) := uniqueDiffOn_Ico (0 : ℝ) 1
  have hc := (convex_Ico (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun p hp ↦ (hdiff p hp).differentiableWithinAt)
    (fun p hp ↦ by
      have heq := (huniq p hp).eq_deriv _
        ((hdiff p hp).differentiableWithinAt.hasFDerivWithinAt.hasDerivWithinAt)
        (hdiff p hp)
      ext
      simpa only [derivWithin, zero_apply] using heq)
    hb ha
  linarith

/-- Inverse `G⁻¹ : [0, +∞) → [0, 1)` of `controlAntideriv g`. -/
noncomputable def controlAntiderivInv (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Ico (0 : ℝ) 1 ∧ controlAntideriv g p ≤ y}

theorem controlAntiderivInv_def (g : ℝ → ℝ) (y : ℝ) :
    controlAntiderivInv g y = sSup {p : ℝ | p ∈ Ico (0 : ℝ) 1 ∧ controlAntideriv g p ≤ y} :=
  by rfl

theorem HasControlWeightHyp.exists_controlAntideriv_eq {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {y : ℝ} (hy : 0 ≤ y) :
    ∃ p ∈ Ico (0 : ℝ) 1, controlAntideriv g p = y := by
  have hev := (hg.tendsto_controlAntideriv_atTop.eventually_gt_atTop y).and
    (Ico_mem_nhdsLT zero_lt_one)
  obtain ⟨b, hby, hb⟩ := hev.exists
  have hmem := intermediate_value_Icc hb.1 (hg.continuousOn_controlAntideriv.mono
    (Icc_subset_Ico_right hb.2))
    ⟨by rw [controlAntideriv_zero]; exact hy, hby.le⟩
  obtain ⟨p, hp, hpeq⟩ := hmem
  exact ⟨p, ⟨hp.1, hp.2.trans_lt hb.2⟩, hpeq⟩

theorem HasControlWeightHyp.controlAntiderivInv_spec {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {y : ℝ} (hy : 0 ≤ y) :
    controlAntiderivInv g y ∈ Ico (0 : ℝ) 1 ∧
    controlAntideriv g (controlAntiderivInv g y) = y := by
  obtain ⟨p, hp, hpy⟩ := hg.exists_controlAntideriv_eq hy
  have hS_eq : {q : ℝ | q ∈ Ico (0 : ℝ) 1 ∧ controlAntideriv g q ≤ y} = Icc 0 p := by
    ext q
    refine ⟨fun ⟨hq, hqy⟩ ↦ ⟨hq.1, ?_⟩, fun hq ↦ ⟨⟨hq.1, hq.2.trans_lt hp.2⟩, ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      linarith [hg.strictMonoOn_controlAntideriv hp hq hlt]
    · rw [← hpy]
      exact hg.strictMonoOn_controlAntideriv.monotoneOn ⟨hq.1, hq.2.trans_lt hp.2⟩ hp hq.2
  rw [controlAntiderivInv_def, hS_eq, csSup_Icc hp.1]
  exact ⟨hp, hpy⟩

theorem HasControlWeightHyp.controlAntideriv_controlAntiderivInv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {y : ℝ} (hy : 0 ≤ y) :
    controlAntideriv g (controlAntiderivInv g y) = y :=
  (hg.controlAntiderivInv_spec hy).2

theorem HasControlWeightHyp.controlAntiderivInv_mem {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {y : ℝ} (hy : 0 ≤ y) :
    controlAntiderivInv g y ∈ Ico (0 : ℝ) 1 :=
  (hg.controlAntiderivInv_spec hy).1

theorem HasControlWeightHyp.controlAntiderivInv_controlAntideriv {g : ℝ → ℝ}
    (hg : HasControlWeightHyp g) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    controlAntiderivInv g (controlAntideriv g p) = p := by
  have hy := hg.controlAntideriv_nonneg hp
  have hspec := hg.controlAntiderivInv_spec hy
  exact hg.strictMonoOn_controlAntideriv.injOn hspec.1 hp hspec.2

/-! ### Control equations, scaled indicator pulses, and asymptotic jump problems -/

/-- Carathéodory solution of `p'(t) = f(t, p(t)) + (u(t) / K(t)) * g(p(t))` on `ℝ₊`
with `p(0) = p₀` and `p(t) ∈ [0, 1]`. -/
def IsCaratheodoryControlSol (f : ℝ → ℝ → ℝ) (g K u : ℝ → ℝ) (p₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), p t ∈ Icc (0 : ℝ) 1) ∧
  ContinuousOn p (Ici (0 : ℝ)) ∧
  p 0 = p₀ ∧
  (∀ t ≥ (0 : ℝ), AbsolutelyContinuousOnInterval p 0 t) ∧
  (∀ t ≥ (0 : ℝ),
    p t = p₀ + ∫ s in (0 : ℝ)..t, (f s (p s) + (u s / K s) * g (p s)))

theorem isCaratheodoryControlSol_def (f : ℝ → ℝ → ℝ) (g K u : ℝ → ℝ) (p₀ : ℝ) (p : ℝ → ℝ) :
    IsCaratheodoryControlSol f g K u p₀ p =
      ((∀ t ∈ Ici (0 : ℝ), p t ∈ Icc (0 : ℝ) 1) ∧
       ContinuousOn p (Ici (0 : ℝ)) ∧
       p 0 = p₀ ∧
       (∀ t ≥ (0 : ℝ), AbsolutelyContinuousOnInterval p 0 t) ∧
       (∀ t ≥ (0 : ℝ),
         p t = p₀ + ∫ s in (0 : ℝ)..t, (f s (p s) + (u s / K s) * g (p s)))) := by rfl

@[simp, grind =]
theorem isCaratheodoryControlSol_iff {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {p₀ : ℝ} {p : ℝ → ℝ} :
    IsCaratheodoryControlSol f g K u p₀ p ↔
      (∀ t ∈ Ici (0 : ℝ), p t ∈ Icc (0 : ℝ) 1) ∧
      ContinuousOn p (Ici (0 : ℝ)) ∧
      p 0 = p₀ ∧
      (∀ t ≥ (0 : ℝ), AbsolutelyContinuousOnInterval p 0 t) ∧
      (∀ t ≥ (0 : ℝ),
        p t = p₀ + ∫ s in (0 : ℝ)..t, (f s (p s) + (u s / K s) * g (p s))) := by rfl

/-- Single scaled indicator pulse `u^ε(t) = (C / ε) 1_{[t₀ - ε, t₀]}(t)`. -/
noncomputable def singlePulseControl (C t₀ eps t : ℝ) : ℝ :=
  if t ∈ Icc (t₀ - eps) t₀ then C / eps else 0

theorem singlePulseControl_def (C t₀ eps t : ℝ) :
    singlePulseControl C t₀ eps t = if t ∈ Icc (t₀ - eps) t₀ then C / eps else 0 := by rfl

@[simp, grind =]
theorem singlePulseControl_apply (C t₀ eps t : ℝ) :
    singlePulseControl C t₀ eps t = (Icc (t₀ - eps) t₀).indicator (fun _ ↦ C / eps) t := by
  simp only [singlePulseControl_def, Set.indicator_apply]

/-- Sum of two scaled indicator pulses `u₀^ε + u₁^ε`. -/
noncomputable def doublePulseControl (C₀ C₁ t₀ t₁ eps t : ℝ) : ℝ :=
  singlePulseControl C₀ t₀ eps t + singlePulseControl C₁ t₁ eps t

theorem doublePulseControl_def (C₀ C₁ t₀ t₁ eps t : ℝ) :
    doublePulseControl C₀ C₁ t₀ t₁ eps t =
      singlePulseControl C₀ t₀ eps t + singlePulseControl C₁ t₁ eps t := by rfl

@[simp, grind =]
theorem doublePulseControl_apply (C₀ C₁ t₀ t₁ eps t : ℝ) :
    doublePulseControl C₀ C₁ t₀ t₁ eps t =
      singlePulseControl C₀ t₀ eps t + singlePulseControl C₁ t₁ eps t := by rfl

/-- Asymptotic single-impulse ODE problem Eq. (4) with jump at `t₀ > 0`. -/
def IsAsymptoticJumpSol (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (p₀ C t₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  0 < t₀ ∧
  (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
  p 0 = p₀ ∧
  ContinuousOn p (Ico (0 : ℝ) t₀) ∧
  ContinuousOn p (Ici t₀) ∧
  (∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt p (f t (p t)) t) ∧
  (∀ t ∈ Ioi t₀, HasDerivAt p (f t (p t)) t) ∧
  HasDerivWithinAt p (f 0 (p 0)) (Ico (0 : ℝ) t₀) 0 ∧
  HasDerivWithinAt p (f t₀ (p t₀)) (Ici t₀) t₀ ∧
  ∃ pMinus ∈ Ico (0 : ℝ) 1,
    Tendsto p (𝓝[<] t₀) (𝓝 pMinus) ∧
    controlAntideriv g (p t₀) - controlAntideriv g pMinus = C / K t₀

theorem isAsymptoticJumpSol_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (p₀ C t₀ : ℝ) (p : ℝ → ℝ) :
    IsAsymptoticJumpSol f g K p₀ C t₀ p =
      (0 < t₀ ∧
       (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
       p 0 = p₀ ∧
       ContinuousOn p (Ico (0 : ℝ) t₀) ∧
       ContinuousOn p (Ici t₀) ∧
       (∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt p (f t (p t)) t) ∧
       (∀ t ∈ Ioi t₀, HasDerivAt p (f t (p t)) t) ∧
       HasDerivWithinAt p (f 0 (p 0)) (Ico (0 : ℝ) t₀) 0 ∧
       HasDerivWithinAt p (f t₀ (p t₀)) (Ici t₀) t₀ ∧
       ∃ pMinus ∈ Ico (0 : ℝ) 1,
         Tendsto p (𝓝[<] t₀) (𝓝 pMinus) ∧
         controlAntideriv g (p t₀) - controlAntideriv g pMinus = C / K t₀) := by rfl

@[simp, grind =]
theorem isAsymptoticJumpSol_iff {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {p₀ C t₀ : ℝ} {p : ℝ → ℝ} :
    IsAsymptoticJumpSol f g K p₀ C t₀ p ↔
      0 < t₀ ∧
      (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
      p 0 = p₀ ∧
      ContinuousOn p (Ico (0 : ℝ) t₀) ∧
      ContinuousOn p (Ici t₀) ∧
      (∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt p (f t (p t)) t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt p (f t (p t)) t) ∧
      HasDerivWithinAt p (f 0 (p 0)) (Ico (0 : ℝ) t₀) 0 ∧
      HasDerivWithinAt p (f t₀ (p t₀)) (Ici t₀) t₀ ∧
      ∃ pMinus ∈ Ico (0 : ℝ) 1,
        Tendsto p (𝓝[<] t₀) (𝓝 pMinus) ∧
        controlAntideriv g (p t₀) - controlAntideriv g pMinus = C / K t₀ := by rfl

/-- Asymptotic two-impulse ODE problem Eq. (8) with `p(0) = 0`. -/
def IsTwoJumpSol (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (C₀ C₁ t₀ t₁ : ℝ) (p : ℝ → ℝ) : Prop :=
  0 < t₀ ∧ t₀ < t₁ ∧
  (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
  p 0 = 0 ∧
  ContinuousOn p (Ico (0 : ℝ) t₀) ∧
  ContinuousOn p (Ico t₀ t₁) ∧
  ContinuousOn p (Ici t₁) ∧
  (∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt p (f t (p t)) t) ∧
  (∀ t ∈ Ioo t₀ t₁, HasDerivAt p (f t (p t)) t) ∧
  (∀ t ∈ Ioi t₁, HasDerivAt p (f t (p t)) t) ∧
  HasDerivWithinAt p (f 0 (p 0)) (Ico (0 : ℝ) t₀) 0 ∧
  HasDerivWithinAt p (f t₀ (p t₀)) (Ico t₀ t₁) t₀ ∧
  HasDerivWithinAt p (f t₁ (p t₁)) (Ici t₁) t₁ ∧
  (∃ pM₀ ∈ Ico (0 : ℝ) 1,
    Tendsto p (𝓝[<] t₀) (𝓝 pM₀) ∧
    controlAntideriv g (p t₀) - controlAntideriv g pM₀ = C₀ / K t₀) ∧
  (∃ pM₁ ∈ Ico (0 : ℝ) 1,
    Tendsto p (𝓝[<] t₁) (𝓝 pM₁) ∧
    controlAntideriv g (p t₁) - controlAntideriv g pM₁ = C₁ / K t₁)

theorem isTwoJumpSol_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (C₀ C₁ t₀ t₁ : ℝ) (p : ℝ → ℝ) :
    IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p =
      (0 < t₀ ∧ t₀ < t₁ ∧
       (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
       p 0 = 0 ∧
       ContinuousOn p (Ico (0 : ℝ) t₀) ∧
       ContinuousOn p (Ico t₀ t₁) ∧
       ContinuousOn p (Ici t₁) ∧
       (∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt p (f t (p t)) t) ∧
       (∀ t ∈ Ioo t₀ t₁, HasDerivAt p (f t (p t)) t) ∧
       (∀ t ∈ Ioi t₁, HasDerivAt p (f t (p t)) t) ∧
       HasDerivWithinAt p (f 0 (p 0)) (Ico (0 : ℝ) t₀) 0 ∧
       HasDerivWithinAt p (f t₀ (p t₀)) (Ico t₀ t₁) t₀ ∧
       HasDerivWithinAt p (f t₁ (p t₁)) (Ici t₁) t₁ ∧
       (∃ pM₀ ∈ Ico (0 : ℝ) 1,
         Tendsto p (𝓝[<] t₀) (𝓝 pM₀) ∧
         controlAntideriv g (p t₀) - controlAntideriv g pM₀ = C₀ / K t₀) ∧
       (∃ pM₁ ∈ Ico (0 : ℝ) 1,
         Tendsto p (𝓝[<] t₁) (𝓝 pM₁) ∧
         controlAntideriv g (p t₁) - controlAntideriv g pM₁ = C₁ / K t₁)) := by rfl

@[simp, grind =]
theorem isTwoJumpSol_iff {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {C₀ C₁ t₀ t₁ : ℝ} {p : ℝ → ℝ} :
    IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p ↔
      0 < t₀ ∧ t₀ < t₁ ∧
      (∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1) ∧
      p 0 = 0 ∧
      ContinuousOn p (Ico (0 : ℝ) t₀) ∧
      ContinuousOn p (Ico t₀ t₁) ∧
      ContinuousOn p (Ici t₁) ∧
      (∀ t ∈ Ioo (0 : ℝ) t₀, HasDerivAt p (f t (p t)) t) ∧
      (∀ t ∈ Ioo t₀ t₁, HasDerivAt p (f t (p t)) t) ∧
      (∀ t ∈ Ioi t₁, HasDerivAt p (f t (p t)) t) ∧
      HasDerivWithinAt p (f 0 (p 0)) (Ico (0 : ℝ) t₀) 0 ∧
      HasDerivWithinAt p (f t₀ (p t₀)) (Ico t₀ t₁) t₀ ∧
      HasDerivWithinAt p (f t₁ (p t₁)) (Ici t₁) t₁ ∧
      (∃ pM₀ ∈ Ico (0 : ℝ) 1,
        Tendsto p (𝓝[<] t₀) (𝓝 pM₀) ∧
        controlAntideriv g (p t₀) - controlAntideriv g pM₀ = C₀ / K t₀) ∧
      (∃ pM₁ ∈ Ico (0 : ℝ) 1,
        Tendsto p (𝓝[<] t₁) (𝓝 pM₁) ∧
        controlAntideriv g (p t₁) - controlAntideriv g pM₁ = C₁ / K t₁) := Iff.rfl

end Papers.arxiv_2601_08630
