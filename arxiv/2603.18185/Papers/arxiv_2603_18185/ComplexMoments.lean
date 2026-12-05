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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_18185.Model

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complexified Self-Consistency Moments and Symmetries

Complexification of the periodic self-consistency kernel (`eq:self-consist-homog`, `eq:calI`)
and the `2 × 2` first-moment residual map in `(h, γ, r_c, r_s) ∈ ℂ⁴` for Bertoli, Goddard,
and Pavliotis (`arXiv:2603.18185v1`, Section 4.1).

## Main declarations

* `Papers.«arxiv-2603.18185».calIℂ`, `kernelℂ`, `normZℂ` (`normZℂ_def`), `momCosℂ` (`momCosℂ_def`),
  `momSinℂ` (`momSinℂ_def`), `momResidualℂ` (`momResidualℂ_def`): complexified self-consistency
  integrals and `2 × 2` moment residual.
* `Papers.«arxiv-2603.18185».analyticAt_normZℂ`, `analyticAt_momCosℂ`, `analyticAt_momSinℂ`,
  `analyticAt_momResidualℂ`: joint complex analyticity in `((h, γ), (r_c, r_s))`.
* `Papers.«arxiv-2603.18185».momResidualℂ_conj`, `momResidualℂ_neg`: conjugation and
  `π`-shift `(-h, γ, -r_c, -r_s)` symmetries.
* `Papers.«arxiv-2603.18185».normZℂ_zero`, `normZℂ_zero_ne_zero`, `momResidualℂ_zero`: exact
  evaluation at the uniform branch `(0, γ, 0, 0)`.

## Source correspondence

* `main_draft.tex` (lines 568–630), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosComplexMom : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Complexified self-consistency moments and joint analyticity -/

/-- Complexified periodic integral `ℐ(θ)` (`rem:periodicity`, `eq:calI`) as a function of
`(h, γ, r_c, r_s, θ) ∈ ℂ⁵`. -/
def calIℂ (F Γ κ : ℝ) (h γ rc rs θ : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * π),
    Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ) + h * Complex.cos ((t : ℂ) + θ) +
      γ * (κ : ℂ) * (rc * Complex.cos ((t : ℂ) + θ) + rs * Complex.sin ((t : ℂ) + θ))))

theorem calIℂ_def (F Γ κ : ℝ) (h γ rc rs θ : ℂ) :
    calIℂ F Γ κ h γ rc rs θ =
      ∫ t in (0 : ℝ)..(2 * π),
        Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ) + h * Complex.cos ((t : ℂ) + θ) +
          γ * (κ : ℂ) * (rc * Complex.cos ((t : ℂ) + θ) + rs * Complex.sin ((t : ℂ) + θ)))) := rfl

/-- Complexified unnormalised self-consistency kernel `K(θ)` (`eq:self-consist-homog`) as a
function of `(h, γ, r_c, r_s, θ) ∈ ℂ⁵`. -/
def kernelℂ (F Γ κ : ℝ) (h γ rc rs θ : ℂ) : ℂ :=
  Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (-h * Complex.cos θ -
    γ * (κ : ℂ) * (rc * Complex.cos θ + rs * Complex.sin θ))) * calIℂ F Γ κ h γ rc rs θ

theorem kernelℂ_def (F Γ κ : ℝ) (h γ rc rs θ : ℂ) :
    kernelℂ F Γ κ h γ rc rs θ =
      Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (-h * Complex.cos θ -
        γ * (κ : ℂ) * (rc * Complex.cos θ + rs * Complex.sin θ))) *
        calIℂ F Γ κ h γ rc rs θ := rfl

/-- Complexified normalising partition function `Z = ∫_0^{2π} K(θ) dθ`. -/
def normZℂ (F Γ κ : ℝ) (h γ rc rs : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * π), kernelℂ F Γ κ h γ rc rs (θ : ℂ)

theorem normZℂ_def (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    normZℂ F Γ κ h γ rc rs = ∫ θ in (0 : ℝ)..(2 * π), kernelℂ F Γ κ h γ rc rs (θ : ℂ) := rfl

/-- Complexified unnormalised cosine moment `∫_0^{2π} cos(θ) K(θ) dθ`. -/
def momCosℂ (F Γ κ : ℝ) (h γ rc rs : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * π), Complex.cos (θ : ℂ) * kernelℂ F Γ κ h γ rc rs (θ : ℂ)

theorem momCosℂ_def (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momCosℂ F Γ κ h γ rc rs =
      ∫ θ in (0 : ℝ)..(2 * π), Complex.cos (θ : ℂ) * kernelℂ F Γ κ h γ rc rs (θ : ℂ) := rfl

/-- Complexified unnormalised sine moment `∫_0^{2π} sin(θ) K(θ) dθ`. -/
def momSinℂ (F Γ κ : ℝ) (h γ rc rs : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * π), Complex.sin (θ : ℂ) * kernelℂ F Γ κ h γ rc rs (θ : ℂ)

theorem momSinℂ_def (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momSinℂ F Γ κ h γ rc rs =
      ∫ θ in (0 : ℝ)..(2 * π), Complex.sin (θ : ℂ) * kernelℂ F Γ κ h γ rc rs (θ : ℂ) := rfl

/-- Complexified `2 × 2` moment self-consistency residual
`((M_c / Z) - r_c, (M_s / Z) - r_s)` on `(ℂ × ℂ) × (ℂ × ℂ)`. -/
def momResidualℂ (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℂ :=
  let (h, γ) := u.1
  let (rc, rs) := u.2
  let Z := normZℂ F Γ κ h γ rc rs
  (momCosℂ F Γ κ h γ rc rs / Z - rc, momSinℂ F Γ κ h γ rc rs / Z - rs)

theorem momResidualℂ_def (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    momResidualℂ F Γ κ u =
      (momCosℂ F Γ κ u.1.1 u.1.2 u.2.1 u.2.2 / normZℂ F Γ κ u.1.1 u.1.2 u.2.1 u.2.2 - u.2.1,
       momSinℂ F Γ κ u.1.1 u.1.2 u.2.1 u.2.2 / normZℂ F Γ κ u.1.1 u.1.2 u.2.1 u.2.2 - u.2.2) :=
  rfl

private theorem analyticAt_intervalIntegral_ofReal {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : V × ℂ → ℂ}
    (hf : ∀ z : V × ℂ, AnalyticAt ℂ f z) (p : V) :
    AnalyticAt ℂ (fun q ↦ ∫ t in (0 : ℝ)..(2 * π), f (q, (t : ℂ))) p := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) (2 * π)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let φ : ℝ → ℂ := fun t ↦ ((max (0 : ℝ) (min (2 * π) t) : ℝ) : ℂ)
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ t : ℝ, φ t ∈ K := fun t ↦
    ⟨max 0 (min (2 * π) t), ⟨le_max_left _ _, max_le Real.two_pi_pos.le (min_le_left _ _)⟩, rfl⟩
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioc 0 (2 * π))) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have han := TauCeti.analyticAt_integral_smul
    (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) (g := fun _ ↦ (1 : ℂ))
    hK hφ hφK (fun y _ ↦ hf (p, y)) hg
  refine han.congr (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  dsimp only [φ]
  rw [min_eq_right ht.2, max_eq_right ht.1.le, one_smul]

private theorem analyticAt_calIℂ_tuple (F Γ κ : ℝ)
    (p : ℂ × ℂ × ℂ × ℂ × ℂ) :
    AnalyticAt ℂ
      (fun q : ℂ × ℂ × ℂ × ℂ × ℂ ↦ calIℂ F Γ κ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) p := by
  have hp1 : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ, AnalyticAt ℂ (fun q ↦ q.1.1) z := fun z ↦
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ × ℂ) |>.comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt z
  have hp2 : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ, AnalyticAt ℂ (fun q ↦ q.1.2.1) z := fun z ↦
    ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ) |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt z
  have hp3 : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ, AnalyticAt ℂ (fun q ↦ q.1.2.2.1) z := fun z ↦
    (((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt z
  have hp4 : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ, AnalyticAt ℂ (fun q ↦ q.1.2.2.2.1) z := fun z ↦
    ((((ContinuousLinearMap.fst ℂ ℂ ℂ |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt z
  have hp5 : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ, AnalyticAt ℂ (fun q ↦ q.1.2.2.2.2) z := fun z ↦
    ((((ContinuousLinearMap.snd ℂ ℂ ℂ |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt z
  have ht : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ, AnalyticAt ℂ (fun q ↦ q.2) z := fun z ↦
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ × ℂ × ℂ) ℂ).analyticAt z
  have hker : ∀ z : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ,
      AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ ↦
        Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * q.2 +
          q.1.1 * Complex.cos (q.2 + q.1.2.2.2.2) +
          q.1.2.1 * (κ : ℂ) * (q.1.2.2.1 * Complex.cos (q.2 + q.1.2.2.2.2) +
            q.1.2.2.2.1 * Complex.sin (q.2 + q.1.2.2.2.2))))) z := fun z ↦ by
    have hsum : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.2 + q.1.2.2.2.2) z :=
      (ht z).add (hp5 z)
    have hcos : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ ↦
        Complex.cos (q.2 + q.1.2.2.2.2)) z :=
      (Complex.analyticOnNhd_cos _ (Set.mem_univ _)).comp hsum
    have hsin : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℂ ↦
        Complex.sin (q.2 + q.1.2.2.2.2)) z :=
      (Complex.analyticOnNhd_sin _ (Set.mem_univ _)).comp hsum
    exact (analyticAt_const.mul (((analyticAt_const.mul (ht z)).add ((hp1 z).mul hcos)).add
      (((hp2 z).mul analyticAt_const).mul
        (((hp3 z).mul hcos).add ((hp4 z).mul hsin))))).cexp'
  exact (analyticAt_intervalIntegral_ofReal hker p).congr (Eventually.of_forall fun q ↦ by
    dsimp only; rw [calIℂ_def])

private theorem analyticAt_kernelℂ_tuple (F Γ κ : ℝ)
    (p : (ℂ × ℂ × ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
      kernelℂ F Γ κ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) p := by
  let L : ((ℂ × ℂ × ℂ × ℂ) × ℂ) →L[ℂ] (ℂ × ℂ × ℂ × ℂ × ℂ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ) |>.comp
        (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ))
      (ContinuousLinearMap.prod
        ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) |>.comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ))
        (ContinuousLinearMap.prod
          (((ContinuousLinearMap.fst ℂ ℂ ℂ |>.comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
            (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ))
          (ContinuousLinearMap.prod
            ((((ContinuousLinearMap.snd ℂ ℂ ℂ |>.comp
              (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
              (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
              (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ)))
            (ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ × ℂ) ℂ))))
  have hp1 : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.1.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ) |>.comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt p
  have hp2 : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.1.2.1) p :=
    ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt p
  have hp3 : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.1.2.2.1) p :=
    (((ContinuousLinearMap.fst ℂ ℂ ℂ |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt p
  have hp4 : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.1.2.2.2) p :=
    (((ContinuousLinearMap.snd ℂ ℂ ℂ |>.comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ × ℂ × ℂ) ℂ)).analyticAt p
  have ht : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ q.2) p :=
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ × ℂ) ℂ).analyticAt p
  have hcos : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ Complex.cos q.2) p :=
    (Complex.analyticOnNhd_cos _ (Set.mem_univ _)).comp ht
  have hsin : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦ Complex.sin q.2) p :=
    (Complex.analyticOnNhd_sin _ (Set.mem_univ _)).comp ht
  have hexp : AnalyticAt ℂ (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
      Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (-q.1.1 * Complex.cos q.2 -
        q.1.2.1 * (κ : ℂ) * (q.1.2.2.1 * Complex.cos q.2 + q.1.2.2.2 * Complex.sin q.2)))) p :=
    (analyticAt_const.mul ((hp1.neg.mul hcos).sub
      ((hp2.mul analyticAt_const).mul ((hp3.mul hcos).add (hp4.mul hsin))))).cexp'
  exact (hexp.mul ((analyticAt_calIℂ_tuple F Γ κ (L p)).comp (L.analyticAt p))).congr
    (Eventually.of_forall fun q ↦ (kernelℂ_def F Γ κ _ _ _ _ _).symm)

private def momFlat4Map : ((ℂ × ℂ) × (ℂ × ℂ)) →L[ℂ] (ℂ × ℂ × ℂ × ℂ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℂ ℂ ℂ |>.comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)))
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ |>.comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)))
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℂ ℂ ℂ |>.comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)))
        (ContinuousLinearMap.snd ℂ ℂ ℂ |>.comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)))))

theorem analyticAt_normZℂ (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ normZℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) u := by
  have hf := fun p : ℂ × ℂ × ℂ × ℂ ↦
    analyticAt_intervalIntegral_ofReal (analyticAt_kernelℂ_tuple F Γ κ) p
  exact ((hf (momFlat4Map u)).comp (momFlat4Map.analyticAt u)).congr
    (Eventually.of_forall fun v ↦ by dsimp only; rw [normZℂ_def]; rfl)

theorem analyticAt_momCosℂ (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momCosℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) u := by
  have hf := fun p : ℂ × ℂ × ℂ × ℂ ↦
    analyticAt_intervalIntegral_ofReal (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
      ((Complex.analyticOnNhd_cos _ (Set.mem_univ _)).comp
        ((ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ × ℂ) ℂ).analyticAt q)).mul
        (analyticAt_kernelℂ_tuple F Γ κ q)) p
  exact ((hf (momFlat4Map u)).comp (momFlat4Map.analyticAt u)).congr
    (Eventually.of_forall fun v ↦ by dsimp only; rw [momCosℂ_def]; rfl)

theorem analyticAt_momSinℂ (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ momSinℂ F Γ κ v.1.1 v.1.2 v.2.1 v.2.2) u := by
  have hf := fun p : ℂ × ℂ × ℂ × ℂ ↦
    analyticAt_intervalIntegral_ofReal (fun q : (ℂ × ℂ × ℂ × ℂ) × ℂ ↦
      ((Complex.analyticOnNhd_sin _ (Set.mem_univ _)).comp
        ((ContinuousLinearMap.snd ℂ (ℂ × ℂ × ℂ × ℂ) ℂ).analyticAt q)).mul
        (analyticAt_kernelℂ_tuple F Γ κ q)) p
  exact ((hf (momFlat4Map u)).comp (momFlat4Map.analyticAt u)).congr
    (Eventually.of_forall fun v ↦ by dsimp only; rw [momSinℂ_def]; rfl)

theorem analyticAt_momResidualℂ (F Γ κ : ℝ) {u : (ℂ × ℂ) × (ℂ × ℂ)}
    (hZ : normZℂ F Γ κ u.1.1 u.1.2 u.2.1 u.2.2 ≠ 0) :
    AnalyticAt ℂ (momResidualℂ F Γ κ) u := by
  have hsnd1 : AnalyticAt ℂ (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ v.2.1) u :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ))).analyticAt u
  have hsnd2 : AnalyticAt ℂ (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ v.2.2) u :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ))).analyticAt u
  exact ((((analyticAt_momCosℂ F Γ κ u).div (analyticAt_normZℂ F Γ κ u) hZ).sub hsnd1).prod
    (((analyticAt_momSinℂ F Γ κ u).div (analyticAt_normZℂ F Γ κ u) hZ).sub hsnd2)).congr
    (Eventually.of_forall fun v ↦ (momResidualℂ_def F Γ κ v).symm)

/-! ### Real compatibility, conjugation symmetry, and `π`-shift symmetry -/

theorem calIℂ_ofReal (F Γ κ h γ rc rs θ : ℝ) :
    calIℂ F Γ κ h γ rc rs θ =
      ((calI F h γ κ Γ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs) θ : ℝ) : ℂ) := by
  rw [calIℂ_def, calI_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul]
  have he : -((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ) + (h : ℂ) * Complex.cos ((t : ℂ) + (θ : ℂ)) +
      (γ : ℂ) * (κ : ℂ) * ((rc : ℂ) * Complex.cos ((t : ℂ) + (θ : ℂ)) +
        (rs : ℂ) * Complex.sin ((t : ℂ) + (θ : ℂ)))) =
      ((-Γ⁻¹ * (F * t + h * Real.cos (t + θ) +
        γ * κ * (rc * Real.cos (t + θ) + rs * Real.sin (t + θ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [he, Complex.ofReal_exp]

theorem kernelℂ_ofReal (F Γ κ h γ rc rs θ : ℝ) :
    kernelℂ F Γ κ h γ rc rs θ =
      ((selfConsistKernel Γ
        (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs)) θ : ℝ) : ℂ) := by
  rw [kernelℂ_def, calIℂ_ofReal, selfConsistKernel_eq_exp_mul_calI]
  have he : -((Γ⁻¹ : ℝ) : ℂ) * (-(h : ℂ) * Complex.cos (θ : ℂ) -
      (γ : ℂ) * (κ : ℂ) * ((rc : ℂ) * Complex.cos (θ : ℂ) +
        (rs : ℂ) * Complex.sin (θ : ℂ))) =
      ((-Γ⁻¹ * homogPotentialPer h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs) θ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [homogPotentialPer_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul]
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

theorem normZℂ_ofReal (F Γ κ h γ rc rs : ℝ) :
    normZℂ F Γ κ h γ rc rs =
      ((∫ θ in (0 : ℝ)..(2 * π), selfConsistKernel Γ
        (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs)) θ : ℝ) : ℂ) := by
  rw [normZℂ_def, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun θ _ ↦ kernelℂ_ofReal F Γ κ h γ rc rs θ

theorem momCosℂ_ofReal (F Γ κ h γ rc rs : ℝ) :
    momCosℂ F Γ κ h γ rc rs =
      ((∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * selfConsistKernel Γ
        (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs)) θ : ℝ) : ℂ) := by
  rw [momCosℂ_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [kernelℂ_ofReal, Complex.ofReal_mul, Complex.ofReal_cos]

theorem momSinℂ_ofReal (F Γ κ h γ rc rs : ℝ) :
    momSinℂ F Γ κ h γ rc rs =
      ((∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * selfConsistKernel Γ
        (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs)) θ : ℝ) : ℂ) := by
  rw [momSinℂ_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [kernelℂ_ofReal, Complex.ofReal_mul, Complex.ofReal_sin]

theorem calIℂ_conj (F Γ κ : ℝ) (h γ rc rs θ : ℂ) :
    calIℂ F Γ κ (star h) (star γ) (star rc) (star rs) (star θ) =
      star (calIℂ F Γ κ h γ rc rs θ) := by
  rw [calIℂ_def, calIℂ_def, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [← Complex.exp_conj, ← Complex.cos_conj, ← Complex.sin_conj,
    map_neg, map_add, map_mul, Complex.conj_ofReal]

theorem kernelℂ_conj (F Γ κ : ℝ) (h γ rc rs θ : ℂ) :
    kernelℂ F Γ κ (star h) (star γ) (star rc) (star rs) (star θ) =
      star (kernelℂ F Γ κ h γ rc rs θ) := by
  rw [kernelℂ_def, kernelℂ_def, calIℂ_conj]
  simp only [RCLike.star_def, map_mul, ← Complex.exp_conj,
    ← Complex.cos_conj, ← Complex.sin_conj, map_neg, map_sub, map_add, Complex.conj_ofReal]

theorem normZℂ_conj (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    normZℂ F Γ κ (star h) (star γ) (star rc) (star rs) = star (normZℂ F Γ κ h γ rc rs) := by
  rw [normZℂ_def, normZℂ_def, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simpa only [RCLike.star_def, Complex.conj_ofReal] using kernelℂ_conj F Γ κ h γ rc rs θ

theorem momCosℂ_conj (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momCosℂ F Γ κ (star h) (star γ) (star rc) (star rs) = star (momCosℂ F Γ κ h γ rc rs) := by
  rw [momCosℂ_def, momCosℂ_def, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [map_mul, ← Complex.cos_conj, Complex.conj_ofReal]
  congr 1
  simpa only [RCLike.star_def, Complex.conj_ofReal] using kernelℂ_conj F Γ κ h γ rc rs θ

theorem momSinℂ_conj (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momSinℂ F Γ κ (star h) (star γ) (star rc) (star rs) = star (momSinℂ F Γ κ h γ rc rs) := by
  rw [momSinℂ_def, momSinℂ_def, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [map_mul, ← Complex.sin_conj, Complex.conj_ofReal]
  congr 1
  simpa only [RCLike.star_def, Complex.conj_ofReal] using kernelℂ_conj F Γ κ h γ rc rs θ

theorem momResidualℂ_conj (F Γ κ : ℝ) (u : (ℂ × ℂ) × (ℂ × ℂ)) :
    momResidualℂ F Γ κ (star u) = star (momResidualℂ F Γ κ u) := by
  rw [momResidualℂ_def, momResidualℂ_def]
  simp only [Prod.fst_star, Prod.snd_star, normZℂ_conj, momCosℂ_conj, momSinℂ_conj]
  ext <;> simp [RCLike.star_def]

theorem kernelℂ_periodic (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    Function.Periodic (fun θ : ℝ ↦ kernelℂ F Γ κ h γ rc rs (θ : ℂ)) (2 * π) := fun θ ↦ by
  have h2pi : ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + (2 * π : ℂ) := by push_cast; ring
  have hcos : Complex.cos ((θ : ℂ) + 2 * π) = Complex.cos θ := by
    simpa using Complex.cos_add_int_mul_two_pi (θ : ℂ) 1
  have hsin : Complex.sin ((θ : ℂ) + 2 * π) = Complex.sin θ := by
    simpa using Complex.sin_add_int_mul_two_pi (θ : ℂ) 1
  dsimp only
  rw [kernelℂ_def, kernelℂ_def, calIℂ_def, calIℂ_def, h2pi, hcos, hsin]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hadd : (t : ℂ) + ((θ : ℂ) + 2 * π) = ((t : ℂ) + θ) + 2 * π := by ring
  rw [hadd]
  have hc2 : Complex.cos (((t : ℂ) + θ) + 2 * π) = Complex.cos ((t : ℂ) + θ) := by
    simpa using Complex.cos_add_int_mul_two_pi ((t : ℂ) + θ) 1
  have hs2 : Complex.sin (((t : ℂ) + θ) + 2 * π) = Complex.sin ((t : ℂ) + θ) := by
    simpa using Complex.sin_add_int_mul_two_pi ((t : ℂ) + θ) 1
  rw [hc2, hs2]

theorem kernelℂ_neg_add_pi (F Γ κ : ℝ) (h γ rc rs θ : ℂ) :
    kernelℂ F Γ κ (-h) γ (-rc) (-rs) (θ + π) = kernelℂ F Γ κ h γ rc rs θ := by
  have hcos : Complex.cos (θ + π) = -Complex.cos θ := Complex.cos_add_pi θ
  have hsin : Complex.sin (θ + π) = -Complex.sin θ := Complex.sin_add_pi θ
  rw [kernelℂ_def, kernelℂ_def, calIℂ_def, calIℂ_def, hcos, hsin]
  refine congrArg₂ (· * ·) (congrArg Complex.exp (by ring))
    (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hadd : (t : ℂ) + (θ + π) = ((t : ℂ) + θ) + π := by ring
  rw [hadd, Complex.cos_add_pi, Complex.sin_add_pi]
  exact congrArg Complex.exp (by ring)

theorem normZℂ_neg (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    normZℂ F Γ κ (-h) γ (-rc) (-rs) = normZℂ F Γ κ h γ rc rs := by
  rw [normZℂ_def, normZℂ_def]
  have hper := (kernelℂ_periodic F Γ κ h γ rc rs).intervalIntegral_add_eq π 0
  rw [zero_add] at hper
  rw [← hper]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ kernelℂ F Γ κ h γ rc rs (θ : ℂ)) π (a := 0) (b := 2 * π)
  rw [zero_add, add_comm (2 * π) π] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  push_cast
  have hpi := kernelℂ_neg_add_pi F Γ κ (-h) γ (-rc) (-rs) (θ : ℂ)
  simp only [neg_neg] at hpi
  exact hpi.symm

theorem momCosℂ_neg (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momCosℂ F Γ κ (-h) γ (-rc) (-rs) = -momCosℂ F Γ κ h γ rc rs := by
  rw [momCosℂ_def, momCosℂ_def, ← intervalIntegral.integral_neg]
  have hper : Function.Periodic (fun θ : ℝ ↦ -(Complex.cos θ * kernelℂ F Γ κ h γ rc rs θ))
      (2 * π) := fun θ ↦ by
    dsimp only
    rw [show ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + 2 * π by push_cast; ring,
      show Complex.cos ((θ : ℂ) + 2 * π) = Complex.cos θ from by
        simpa using Complex.cos_add_int_mul_two_pi (θ : ℂ) 1]
    have hk := kernelℂ_periodic F Γ κ h γ rc rs θ
    dsimp only at hk
    push_cast at hk ⊢
    rw [hk]
  have hp := hper.intervalIntegral_add_eq π 0
  rw [zero_add] at hp
  rw [← hp]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ -(Complex.cos (θ : ℂ) * kernelℂ F Γ κ h γ rc rs (θ : ℂ)))
    π (a := 0) (b := 2 * π)
  rw [zero_add, add_comm (2 * π) π] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  push_cast
  have hpi := kernelℂ_neg_add_pi F Γ κ (-h) γ (-rc) (-rs) (θ : ℂ)
  simp only [neg_neg] at hpi
  rw [Complex.cos_add_pi, ← hpi]
  ring

theorem momSinℂ_neg (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momSinℂ F Γ κ (-h) γ (-rc) (-rs) = -momSinℂ F Γ κ h γ rc rs := by
  rw [momSinℂ_def, momSinℂ_def, ← intervalIntegral.integral_neg]
  have hper : Function.Periodic (fun θ : ℝ ↦ -(Complex.sin θ * kernelℂ F Γ κ h γ rc rs θ))
      (2 * π) := fun θ ↦ by
    dsimp only
    rw [show ((θ + 2 * π : ℝ) : ℂ) = (θ : ℂ) + 2 * π by push_cast; ring,
      show Complex.sin ((θ : ℂ) + 2 * π) = Complex.sin θ from by
        simpa using Complex.sin_add_int_mul_two_pi (θ : ℂ) 1]
    have hk := kernelℂ_periodic F Γ κ h γ rc rs θ
    dsimp only at hk
    push_cast at hk ⊢
    rw [hk]
  have hp := hper.intervalIntegral_add_eq π 0
  rw [zero_add] at hp
  rw [← hp]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ -(Complex.sin (θ : ℂ) * kernelℂ F Γ κ h γ rc rs (θ : ℂ)))
    π (a := 0) (b := 2 * π)
  rw [zero_add, add_comm (2 * π) π] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  push_cast
  have hpi := kernelℂ_neg_add_pi F Γ κ (-h) γ (-rc) (-rs) (θ : ℂ)
  simp only [neg_neg] at hpi
  rw [Complex.sin_add_pi, ← hpi]
  ring

theorem momResidualℂ_neg (F Γ κ : ℝ) (h γ rc rs : ℂ) :
    momResidualℂ F Γ κ ((-h, γ), (-rc, -rs)) = -momResidualℂ F Γ κ ((h, γ), (rc, rs)) := by
  simp only [momResidualℂ_def, normZℂ_neg, momCosℂ_neg, momSinℂ_neg]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> ring

/-! ### Exact evaluation at `(0, γ, 0, 0)` -/

/-- Normalization factor `∫_0^{2π} exp(-Γ⁻¹ F t) dt` at `h = 0, r_c = r_s = 0`. -/
def baseExpIntegral (F Γ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), Real.exp (-Γ⁻¹ * F * t)

theorem baseExpIntegral_def (F Γ : ℝ) :
    baseExpIntegral F Γ = ∫ t in (0 : ℝ)..(2 * π), Real.exp (-Γ⁻¹ * F * t) := rfl

theorem baseExpIntegral_pos (F Γ : ℝ) : 0 < baseExpIntegral F Γ :=
  intervalIntegral.integral_pos Real.two_pi_pos
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-Γ⁻¹ * F * t)).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, Real.exp_pos _⟩

private theorem integral_cexp_baseExp (F Γ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π), Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ)))) =
      ((baseExpIntegral F Γ : ℝ) : ℂ) := by
  rw [baseExpIntegral_def, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he : -((Γ⁻¹ : ℝ) : ℂ) * ((F : ℂ) * (t : ℂ)) = ((-Γ⁻¹ * F * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [he, Complex.ofReal_exp]

private theorem kernelℂ_zero_eq (F Γ κ : ℝ) (γ : ℂ) (θ : ℝ) :
    kernelℂ F Γ κ 0 γ 0 0 (θ : ℂ) = ((baseExpIntegral F Γ : ℝ) : ℂ) := by
  rw [kernelℂ_def, calIℂ_def]
  have h0 : -((Γ⁻¹ : ℝ) : ℂ) * (-(0 : ℂ) * Complex.cos (θ : ℂ) -
      γ * (κ : ℂ) * ((0 : ℂ) * Complex.cos (θ : ℂ) + (0 : ℂ) * Complex.sin (θ : ℂ))) = 0 := by
    ring
  rw [h0, Complex.exp_zero, one_mul, ← integral_cexp_baseExp F Γ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact congrArg Complex.exp (by ring)

theorem normZℂ_zero (F Γ κ : ℝ) (γ : ℂ) :
    normZℂ F Γ κ 0 γ 0 0 = ((2 * π * baseExpIntegral F Γ : ℝ) : ℂ) := by
  rw [normZℂ_def]
  simp_rw [kernelℂ_zero_eq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast; ring

theorem normZℂ_zero_ne_zero (F Γ κ : ℝ) (γ : ℂ) :
    normZℂ F Γ κ 0 γ 0 0 ≠ 0 := by
  rw [normZℂ_zero]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.two_pi_pos.ne' (baseExpIntegral_pos F Γ).ne')

theorem momCosℂ_zero (F Γ κ : ℝ) (γ : ℂ) : momCosℂ F Γ κ 0 γ 0 0 = 0 := by
  rw [momCosℂ_def]
  have hker : ∀ θ : ℝ, Complex.cos (θ : ℂ) * kernelℂ F Γ κ 0 γ 0 0 (θ : ℂ) =
      ((baseExpIntegral F Γ : ℝ) : ℂ) * (Real.cos θ : ℂ) := fun θ ↦ by
    rw [kernelℂ_zero_eq, Complex.ofReal_cos, mul_comm]
  simp_rw [hker, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hc : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ = 0 := by simp
  rw [hc, Complex.ofReal_zero, mul_zero]

theorem momSinℂ_zero (F Γ κ : ℝ) (γ : ℂ) : momSinℂ F Γ κ 0 γ 0 0 = 0 := by
  rw [momSinℂ_def]
  have hker : ∀ θ : ℝ, Complex.sin (θ : ℂ) * kernelℂ F Γ κ 0 γ 0 0 (θ : ℂ) =
      ((baseExpIntegral F Γ : ℝ) : ℂ) * (Real.sin θ : ℂ) := fun θ ↦ by
    rw [kernelℂ_zero_eq, Complex.ofReal_sin, mul_comm]
  simp_rw [hker, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hs : ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ = 0 := by simp
  rw [hs, Complex.ofReal_zero, mul_zero]

theorem momResidualℂ_zero (F Γ κ : ℝ) (γ : ℂ) :
    momResidualℂ F Γ κ ((0, γ), (0, 0)) = (0, 0) := by
  simp [momResidualℂ_def, momCosℂ_zero, momSinℂ_zero]

end Papers.arxiv_2603_18185
