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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2603_18185.ComplexMoments
public import Papers.arxiv_2603_18185.MomentJacobian

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Implicit-Function Stationary Branch `ρ(h, γ)` for `h ≠ 0`

Construction and uniqueness of the stationary Fokker–Planck branch `ρ(h, γ)` near `(h, γ) = (0, γ₀)`
via the complex analytic implicit function theorem applied to `momResidualℂ` for Bertoli, Goddard,
and Pavliotis (`arXiv:2603.18185v1`, Section 4.1).

## Main declarations

* `Papers.«arxiv-2603.18185».branchMomentsℂ`, `branchMomentsℂ_analyticAt`: complex-analytic
  solution `(h, γ) ↦ (r_c, r_s)` near `(0, γ₀)`.
* `Papers.«arxiv-2603.18185».branchCosMoment`, `branchSinMoment`, `branchMoments_contDiffAt`:
  real-valued `C^∞` moment branches for real `(h, γ)` near `(0, γ₀)`.
* `Papers.«arxiv-2603.18185».branchDensity`: normalized `2π`-periodic positive stationary density
  `ρ(h, γ) ∈ C(AddCircle (2π), ℝ)` solving `eq:stat-FP-homog` (`branchDensity_stationary_ode`)
  and the full Fokker–Planck PDE `eq:FP` (`branchDensity_fpOperator_zero`).
* `Papers.«arxiv-2603.18185».branchDensity_neg_h`: `π`-shift symmetry
  `ρ(-h, γ, θ) = ρ(h, γ, θ + π)`.
* `Papers.«arxiv-2603.18185».eq_branchMoments_of_self_consist`: local uniqueness of small-moment
  `C²` stationary Fokker–Planck solutions near `(0, γ₀)`.

## Source correspondence

* `main_draft.tex` (lines 574–629, 753–762), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosBranch : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Complex-analytic and real `C^∞` stationary moment branch -/

theorem branchStrictFDeriv (F Γ κ γ₀ : ℝ) :
    HasStrictFDerivAt (momResidualℂ F Γ κ)
      (fderiv ℂ (momResidualℂ F Γ κ) ((0, (γ₀ : ℂ)), (0, 0))) ((0, (γ₀ : ℂ)), (0, 0)) :=
  (analyticAt_momResidualℂ F Γ κ (normZℂ_zero_ne_zero F Γ κ γ₀)).hasStrictFDerivAt

theorem branchJacobian_isInvertible {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    (fderiv ℂ (momResidualℂ F Γ κ) ((0, (γ₀ : ℂ)), (0, 0)) ∘L
      ContinuousLinearMap.inr ℂ (ℂ × ℂ) (ℂ × ℂ)).IsInvertible := by
  rw [fderiv_momResidualℂ_inr F hΓ κ γ₀, ← coe_momResidualLinearEquiv hF Γ κ γ₀]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Complex-analytic branch `(h, γ) ↦ (r_c(h, γ), r_s(h, γ))` near `(0, γ₀)` solving
the `2 × 2` moment self-consistency system. -/
def branchMomentsℂ (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) : ℂ × ℂ → ℂ × ℂ :=
  HasStrictFDerivAt.implicitFunctionOfProdDomain (branchStrictFDeriv F Γ κ γ₀)
    (branchJacobian_isInvertible hF hΓ κ γ₀)

theorem branchMomentsℂ_analyticAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    AnalyticAt ℂ (branchMomentsℂ F hF hΓ κ γ₀) (0, (γ₀ : ℂ)) :=
  HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain (branchStrictFDeriv F Γ κ γ₀)
    (branchJacobian_isInvertible hF hΓ κ γ₀)
    (analyticAt_momResidualℂ F Γ κ (normZℂ_zero_ne_zero F Γ κ γ₀))

theorem branchMomentsℂ_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    branchMomentsℂ F hF hΓ κ γ₀ (0, (γ₀ : ℂ)) = (0, 0) :=
  eq_of_tendsto_nhds
    (HasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain (branchStrictFDeriv F Γ κ γ₀)
      (branchJacobian_isInvertible hF hΓ κ γ₀))

theorem branchMomentsℂ_eventually_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      momResidualℂ F Γ κ (p, branchMomentsℂ F hF hΓ κ γ₀ p) = (0, 0) := by
  have h := HasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
    (branchStrictFDeriv F Γ κ γ₀) (branchJacobian_isInvertible hF hΓ κ γ₀)
  rw [momResidualℂ_zero] at h
  exact h

theorem branchMomentsℂ_eventually_eq_iff {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ v in 𝓝 ((0, (γ₀ : ℂ)), (0, 0)),
      momResidualℂ F Γ κ v = (0, 0) ↔ branchMomentsℂ F hF hΓ κ γ₀ v.1 = v.2 := by
  have h := HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
    (branchStrictFDeriv F Γ κ γ₀) (branchJacobian_isInvertible hF hΓ κ γ₀)
  rw [momResidualℂ_zero] at h
  exact h

theorem branchMomentsℂ_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ in 𝓝 (γ₀ : ℂ), branchMomentsℂ F hF hΓ κ γ₀ (0, γ) = (0, 0) := by
  have hev := branchMomentsℂ_eventually_eq_iff hF hΓ κ γ₀
  let map0 : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun γ ↦ (((0 : ℂ), γ), ((0 : ℂ), (0 : ℂ)))
  have hcont : Continuous map0 := by dsimp [map0]; fun_prop
  have htend : Tendsto map0 (𝓝 (γ₀ : ℂ)) (𝓝 ((0, (γ₀ : ℂ)), (0, 0))) :=
    hcont.continuousAt.tendsto
  filter_upwards [htend.eventually hev] with γ hγ
  change momResidualℂ F Γ κ ((0, γ), (0, 0)) = (0, 0) ↔
    branchMomentsℂ F hF hΓ κ γ₀ (0, γ) = (0, 0) at hγ
  exact hγ.mp (momResidualℂ_zero F Γ κ γ)

theorem branchMomentsℂ_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      branchMomentsℂ F hF hΓ κ γ₀ (-p.1, p.2) = -branchMomentsℂ F hF hΓ κ γ₀ p := by
  have hev_iff := branchMomentsℂ_eventually_eq_iff hF hΓ κ γ₀
  have hev_sol := branchMomentsℂ_eventually_zero hF hΓ κ γ₀
  have hcont := (branchMomentsℂ_analyticAt hF hΓ κ γ₀).continuousAt
  let mapNeg : ℂ × ℂ → (ℂ × ℂ) × (ℂ × ℂ) :=
    fun p ↦ ((-p.1, p.2), -branchMomentsℂ F hF hΓ κ γ₀ p)
  have htend_neg : Tendsto mapNeg (𝓝 (0, (γ₀ : ℂ))) (𝓝 ((0, (γ₀ : ℂ)), (0, 0))) := by
    have hall : ContinuousAt mapNeg (0, (γ₀ : ℂ)) :=
      (continuousAt_fst.neg.prodMk continuousAt_snd).prodMk hcont.neg
    have hpt : mapNeg (0, (γ₀ : ℂ)) = ((0, (γ₀ : ℂ)), (0, 0)) := by
      simp [mapNeg, branchMomentsℂ_zero]
    exact hpt ▸ hall.tendsto
  filter_upwards [hev_sol, htend_neg.eventually hev_iff] with p hp hiff
  change momResidualℂ F Γ κ ((-p.1, p.2), -branchMomentsℂ F hF hΓ κ γ₀ p) = (0, 0) ↔
    branchMomentsℂ F hF hΓ κ γ₀ (-p.1, p.2) = -branchMomentsℂ F hF hΓ κ γ₀ p at hiff
  refine hiff.mp ?_
  rw [show -branchMomentsℂ F hF hΓ κ γ₀ p =
      (-(branchMomentsℂ F hF hΓ κ γ₀ p).1, -(branchMomentsℂ F hF hΓ κ γ₀ p).2) from rfl,
    momResidualℂ_neg, ← Prod.mk.eta (p := branchMomentsℂ F hF hΓ κ γ₀ p), hp]
  ext <;> simp

theorem branchMomentsℂ_star {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      branchMomentsℂ F hF hΓ κ γ₀ (star p) = star (branchMomentsℂ F hF hΓ κ γ₀ p) := by
  have hev_iff := branchMomentsℂ_eventually_eq_iff hF hΓ κ γ₀
  have hev_sol := branchMomentsℂ_eventually_zero hF hΓ κ γ₀
  have hcont := (branchMomentsℂ_analyticAt hF hΓ κ γ₀).continuousAt
  let mapStar : ℂ × ℂ → (ℂ × ℂ) × (ℂ × ℂ) :=
    fun p ↦ (star p, star (branchMomentsℂ F hF hΓ κ γ₀ p))
  have htend_star : Tendsto mapStar (𝓝 (0, (γ₀ : ℂ))) (𝓝 ((0, (γ₀ : ℂ)), (0, 0))) := by
    have hall : ContinuousAt mapStar (0, (γ₀ : ℂ)) :=
      continuous_star.continuousAt.prodMk hcont.star
    have hpt : mapStar (0, (γ₀ : ℂ)) = ((0, (γ₀ : ℂ)), (0, 0)) := by
      simp only [mapStar, branchMomentsℂ_zero]
      apply Prod.ext <;> apply Prod.ext <;> simp
    exact hpt ▸ hall.tendsto
  filter_upwards [hev_sol, htend_star.eventually hev_iff] with p hp hiff
  change momResidualℂ F Γ κ (star p, star (branchMomentsℂ F hF hΓ κ γ₀ p)) = (0, 0) ↔
    branchMomentsℂ F hF hΓ κ γ₀ (star p) = star (branchMomentsℂ F hF hΓ κ γ₀ p) at hiff
  refine hiff.mp ?_
  rw [show (star p, star (branchMomentsℂ F hF hΓ κ γ₀ p)) =
      star (p, branchMomentsℂ F hF hΓ κ γ₀ p) from rfl,
    momResidualℂ_conj, hp]
  ext <;> simp

/-- Real cosine moment `r_{c,h}(h, γ)` along the stationary branch (`subsec:rho-h`). -/
def branchCosMoment (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) : ℝ :=
  (branchMomentsℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).1.re

theorem branchCosMoment_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) :
    branchCosMoment F hF hΓ κ γ₀ h γ =
      (branchMomentsℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).1.re := rfl

/-- Real sine moment `r_{s,h}(h, γ)` along the stationary branch (`subsec:rho-h`). -/
def branchSinMoment (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) : ℝ :=
  (branchMomentsℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).2.re

theorem branchSinMoment_def (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) :
    branchSinMoment F hF hΓ κ γ₀ h γ =
      (branchMomentsℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).2.re := rfl

private theorem tendsto_ofReal_prod (γ₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (𝓝 (0, γ₀)) (𝓝 (0, (γ₀ : ℂ))) := by
  have hemb : Continuous (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  exact hemb.continuousAt.tendsto

theorem branchMoments_real {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      branchMomentsℂ F hF hΓ κ γ₀ ((p.1 : ℂ), (p.2 : ℂ)) =
        (((branchCosMoment F hF hΓ κ γ₀ p.1 p.2 : ℝ) : ℂ),
         ((branchSinMoment F hF hΓ κ γ₀ p.1 p.2 : ℝ) : ℂ)) := by
  let emb : ℝ × ℝ → ℂ × ℂ := fun p ↦ ((p.1 : ℂ), (p.2 : ℂ))
  filter_upwards [(tendsto_ofReal_prod γ₀).eventually (branchMomentsℂ_star hF hΓ κ γ₀)]
    with p hp
  change branchMomentsℂ F hF hΓ κ γ₀ (star (emb p)) =
    star (branchMomentsℂ F hF hΓ κ γ₀ (emb p)) at hp
  have hstar : star (emb p) = emb p := by
    ext <;> simp [emb, RCLike.star_def]
  rw [hstar] at hp
  have hp1 := congrArg (fun z : ℂ × ℂ ↦ z.1.im) hp.symm
  have hp2 := congrArg (fun z : ℂ × ℂ ↦ z.2.im) hp.symm
  simp only [Prod.fst_star, Prod.snd_star, RCLike.star_def, Complex.conj_im] at hp1 hp2
  have him1 : (branchMomentsℂ F hF hΓ κ γ₀ (emb p)).1.im = 0 := by linarith
  have him2 : (branchMomentsℂ F hF hΓ κ γ₀ (emb p)).2.im = 0 := by linarith
  rw [branchCosMoment_def, branchSinMoment_def]
  apply Prod.ext <;> apply Complex.ext <;> simp [emb, him1, him2]

theorem branchMoments_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      branchCosMoment F hF hΓ κ γ₀ 0 γ = 0 ∧ branchSinMoment F hF hΓ κ γ₀ 0 γ = 0 := by
  have htend : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  filter_upwards [htend.eventually (branchMomentsℂ_zero_h hF hΓ κ γ₀)] with γ hγ
  change branchMomentsℂ F hF hΓ κ γ₀ (0, (γ : ℂ)) = (0, 0) at hγ
  constructor
  · simp [branchCosMoment_def, hγ]
  · simp [branchSinMoment_def, hγ]

theorem branchMoments_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      branchCosMoment F hF hΓ κ γ₀ (-p.1) p.2 = -branchCosMoment F hF hΓ κ γ₀ p.1 p.2 ∧
      branchSinMoment F hF hΓ κ γ₀ (-p.1) p.2 = -branchSinMoment F hF hΓ κ γ₀ p.1 p.2 := by
  let emb : ℝ × ℝ → ℂ × ℂ := fun p ↦ ((p.1 : ℂ), (p.2 : ℂ))
  filter_upwards [(tendsto_ofReal_prod γ₀).eventually (branchMomentsℂ_neg_h hF hΓ κ γ₀)]
    with p hp
  change branchMomentsℂ F hF hΓ κ γ₀ (-(emb p).1, (emb p).2) =
    -branchMomentsℂ F hF hΓ κ γ₀ (emb p) at hp
  constructor
  · simpa [branchCosMoment_def, emb, Complex.ofReal_neg] using
      congrArg (fun z : ℂ × ℂ ↦ z.1.re) hp
  · simpa [branchSinMoment_def, emb, Complex.ofReal_neg] using
      congrArg (fun z : ℂ × ℂ ↦ z.2.re) hp

theorem branchMoments_contDiffAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ ↦ (branchCosMoment F hF hΓ κ γ₀ p.1 p.2,
        branchSinMoment F hF hΓ κ γ₀ p.1 p.2)) (0, γ₀) := by
  let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hpt : emb (0, γ₀) = (0, (γ₀ : ℂ)) := by
    ext <;> simp [emb]
  have han : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ branchMomentsℂ F hF hΓ κ γ₀ (emb p)) (0, γ₀) :=
    ((hpt ▸ branchMomentsℂ_analyticAt hF hΓ κ γ₀).restrictScalars).comp (emb.analyticAt (0, γ₀))
  have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ branchMomentsℂ F hF hΓ κ γ₀ (emb p)) (0, γ₀) :=
    han.contDiffAt
  have hproj : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
      (Complex.reCLM (branchMomentsℂ F hF hΓ κ γ₀ (emb p)).1,
       Complex.reCLM (branchMomentsℂ F hF hΓ κ γ₀ (emb p)).2)) (0, γ₀) :=
    (Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ hcd)).prodMk
      (Complex.reCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.comp _ hcd))
  simpa [emb, branchCosMoment_def, branchSinMoment_def] using hproj

/-! ### Stationary branch density `ρ(h, γ)`, symmetries, ODE, and local uniqueness -/

/-- Stationary branch density `ρ(h, γ) ∈ C(AddCircle (2 * π), ℝ)` solving `eq:stat-FP-homog`
near `(h, γ) = (0, γ₀)` (`subsec:rho-h`). -/
def branchDensity (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) :
    C(AddCircle (2 * π), ℝ) :=
  let rc := branchCosMoment F hF hΓ κ γ₀ h γ
  let rs := branchSinMoment F hF hΓ κ γ₀ h γ
  let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rc)
    (fun _ ↦ rs))
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  let hper : Function.Periodic (fun θ : ℝ ↦ Z⁻¹ * K θ) (2 * π) := fun θ ↦ by
    dsimp only [K]
    rw [periodic_selfConsistKernel F h γ κ Γ 1 (fun _ ↦ 1) (fun _ ↦ rc) (fun _ ↦ rs) θ]
  ⟨hper.lift, continuous_coinduced_dom.mpr <| by
    change Continuous fun θ : ℝ ↦ hper.lift (θ : AddCircle (2 * π))
    simp_rw [Function.Periodic.lift_coe]
    exact (continuous_selfConsistKernel F h γ κ Γ 1 _ _ _).const_mul Z⁻¹⟩

@[simp]
theorem branchDensity_coe (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ θ : ℝ) :
    branchDensity F hF hΓ κ γ₀ h γ (θ : AddCircle (2 * π)) =
      (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1)
            (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
            (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)) φ)⁻¹ *
        selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1)
          (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
          (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)) θ := by
  dsimp only [branchDensity]
  rw [ContinuousMap.coe_mk]
  exact Function.Periodic.lift_coe _ θ

theorem branchDensity_pos (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ)
    (θ : AddCircle (2 * π)) : 0 < branchDensity F hF hΓ κ γ₀ h γ θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [branchDensity_coe]
  have hK_pos := selfConsistKernel_pos F h γ κ Γ 1 (fun _ ↦ 1)
    (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
    (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)
  have hK_cont := continuous_selfConsistKernel F h γ κ Γ 1 (fun _ ↦ 1)
    (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
    (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)
  have hZ_pos : 0 < ∫ φ in (0 : ℝ)..(2 * π),
      selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1)
        (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
        (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)) φ :=
    intervalIntegral.integral_pos Real.two_pi_pos hK_cont.continuousOn
      (fun φ _ ↦ (hK_pos φ).le) ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, hK_pos 0⟩
  exact mul_pos (inv_pos.mpr hZ_pos) (hK_pos x)

theorem branchDensity_integral_eq_one (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) :
    ∫ θ : AddCircle (2 * π), branchDensity F hF hΓ κ γ₀ h γ θ = 1 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp_rw [zero_add, branchDensity_coe, intervalIntegral.integral_const_mul]
  have hK_pos := selfConsistKernel_pos F h γ κ Γ 1 (fun _ ↦ 1)
    (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
    (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)
  have hK_cont := continuous_selfConsistKernel F h γ κ Γ 1 (fun _ ↦ 1)
    (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
    (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)
  have hZ_pos : 0 < ∫ φ in (0 : ℝ)..(2 * π),
      selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1)
        (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ)
        (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ)) φ :=
    intervalIntegral.integral_pos Real.two_pi_pos hK_cont.continuousOn
      (fun φ _ ↦ (hK_pos φ).le) ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, hK_pos 0⟩
  exact inv_mul_cancel₀ hZ_pos.ne'

theorem branchDensity_moments {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      cosMoment 1 (branchDensity F hF hΓ κ γ₀ p.1 p.2) =
        branchCosMoment F hF hΓ κ γ₀ p.1 p.2 ∧
      sinMoment 1 (branchDensity F hF hΓ κ γ₀ p.1 p.2) =
        branchSinMoment F hF hΓ κ γ₀ p.1 p.2 := by
  let emb : ℝ × ℝ → ℂ × ℂ := fun p ↦ ((p.1 : ℂ), (p.2 : ℂ))
  filter_upwards [(tendsto_ofReal_prod γ₀).eventually (branchMomentsℂ_eventually_zero hF hΓ κ γ₀),
    branchMoments_real hF hΓ κ γ₀] with p hp hreal
  change momResidualℂ F Γ κ (emb p, branchMomentsℂ F hF hΓ κ γ₀ (emb p)) = (0, 0) at hp
  dsimp only [emb] at hp
  rw [hreal] at hp
  simp only [momResidualℂ_def, normZℂ_ofReal, momCosℂ_ofReal, momSinℂ_ofReal,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Prod.mk.injEq, Complex.ofReal_eq_zero] at hp
  constructor
  · rw [cosMoment_eq_intervalIntegral]
    simp_rw [Int.cast_one, one_mul, branchDensity_coe, mul_left_comm (Real.cos _),
      intervalIntegral.integral_const_mul, inv_mul_eq_div]
    linarith [hp.1]
  · rw [sinMoment_eq_intervalIntegral]
    simp_rw [Int.cast_one, one_mul, branchDensity_coe, mul_left_comm (Real.sin _),
      intervalIntegral.integral_const_mul, inv_mul_eq_div]
    linarith [hp.2]

theorem branchDensity_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ in 𝓝 γ₀, ∀ θ : AddCircle (2 * π),
      branchDensity F hF hΓ κ γ₀ 0 γ θ = uniformDensity := by
  filter_upwards [branchMoments_zero_h hF hΓ κ γ₀] with γ ⟨hrc, hrs⟩ θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [branchDensity_coe, hrc, hrs, uniformDensity_def]
  have hK : ∀ φ : ℝ, selfConsistKernel Γ (homogPotential F 0 γ κ 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ 0)) φ = baseExpIntegral F Γ := fun φ ↦ by
    rw [selfConsistKernel_eq_exp_mul_calI, homogPotentialPer_def, calI_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, mul_zero, zero_mul, sub_zero, add_zero,
      neg_zero, Real.exp_zero, one_mul]
    rw [baseExpIntegral_def]
    simp_rw [mul_assoc]
  simp_rw [hK, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hI := (baseExpIntegral_pos F Γ).ne'
  field_simp [hI, Real.two_pi_pos.ne']

/-- `π`-shift symmetry of the stationary branch: `ρ(-h, γ, θ) = ρ(h, γ, θ + π)`
(`subsec:gamma-c`). -/
theorem branchDensity_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), ∀ θ : AddCircle (2 * π),
      branchDensity F hF hΓ κ γ₀ (-p.1) p.2 θ =
        branchDensity F hF hΓ κ γ₀ p.1 p.2 (θ + (π : AddCircle (2 * π))) := by
  filter_upwards [branchMoments_neg_h hF hΓ κ γ₀] with p ⟨hrc, hrs⟩ θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_add, branchDensity_coe, branchDensity_coe, hrc, hrs]
  have hKeq : ∀ φ : ℝ, selfConsistKernel Γ (homogPotential F (-p.1) p.2 κ 1 (fun _ ↦ 1)
      (fun _ ↦ -branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
      (fun _ ↦ -branchSinMoment F hF hΓ κ γ₀ p.1 p.2)) φ =
      selfConsistKernel Γ (homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1)
        (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
        (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ p.1 p.2)) (φ + π) := fun φ ↦ by
    have h0 := congrArg Complex.re (kernelℂ_neg_add_pi F Γ κ ((-p.1 : ℝ) : ℂ) (p.2 : ℂ)
      ((-branchCosMoment F hF hΓ κ γ₀ p.1 p.2 : ℝ) : ℂ)
      ((-branchSinMoment F hF hΓ κ γ₀ p.1 p.2 : ℝ) : ℂ) (φ : ℂ))
    have h1 : -((-p.1 : ℝ) : ℂ) = (p.1 : ℂ) := by push_cast; ring
    have h2 : -((-branchCosMoment F hF hΓ κ γ₀ p.1 p.2 : ℝ) : ℂ) =
        (branchCosMoment F hF hΓ κ γ₀ p.1 p.2 : ℂ) := by push_cast; ring
    have h3 : -((-branchSinMoment F hF hΓ κ γ₀ p.1 p.2 : ℝ) : ℂ) =
        (branchSinMoment F hF hΓ κ γ₀ p.1 p.2 : ℂ) := by push_cast; ring
    have h4 : (φ : ℂ) + (π : ℂ) = ((φ + π : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h4] at h0
    have hof1 := kernelℂ_ofReal F Γ κ p.1 p.2 (branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
      (branchSinMoment F hF hΓ κ γ₀ p.1 p.2) (φ + π)
    have hof2 := kernelℂ_ofReal F Γ κ (-p.1) p.2 (-branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
      (-branchSinMoment F hF hΓ κ γ₀ p.1 p.2) φ
    rw [hof1, Complex.ofReal_re, hof2, Complex.ofReal_re] at h0
    exact h0.symm
  have hZeq : ∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ (homogPotential F (-p.1) p.2 κ 1
      (fun _ ↦ 1) (fun _ ↦ -branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
      (fun _ ↦ -branchSinMoment F hF hΓ κ γ₀ p.1 p.2)) φ =
      ∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ (homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1)
        (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
        (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ p.1 p.2)) φ := by
    have hper := (periodic_selfConsistKernel F p.1 p.2 κ Γ 1 (fun _ ↦ 1)
      (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
      (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ p.1 p.2)).intervalIntegral_add_eq π 0
    rw [zero_add] at hper
    rw [← hper]
    have hsh := intervalIntegral.integral_comp_add_right (fun φ ↦ selfConsistKernel Γ
      (homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1)
        (fun _ ↦ branchCosMoment F hF hΓ κ γ₀ p.1 p.2)
        (fun _ ↦ branchSinMoment F hF hΓ κ γ₀ p.1 p.2)) φ) π (a := 0) (b := 2 * π)
    rw [zero_add, add_comm (2 * π) π] at hsh
    rw [← hsh]
    exact intervalIntegral.integral_congr fun φ _ ↦ hKeq φ
  rw [hZeq, hKeq x]

theorem branchDensity_stationary_ode {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∀ θ : ℝ,
        let rc := fun _ : ℕ ↦ cosMoment 1 (branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2)
        let rs := fun _ : ℕ ↦ sinMoment 1 (branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2)
        let ρ : ℝ → ℝ := fun φ ↦
          branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2 (φ : AddCircle (2 * π))
        let ρ' := deriv ρ
        let ρ'' := deriv ρ';
        -(homogDriftDeriv p.1 p.2 κ 1 (fun _ ↦ 1) rc rs θ * ρ θ +
          homogDrift F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs θ * ρ' θ) + Γ * ρ'' θ = 0 := by
  filter_upwards [branchDensity_moments hF hΓ.ne' κ γ₀] with p ⟨hrc, hrs⟩
  let rc : ℕ → ℝ := fun _ ↦ cosMoment 1 (branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2)
  let rs : ℕ → ℝ := fun _ ↦ sinMoment 1 (branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2)
  let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  let b := homogDrift F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs
  let b' := homogDriftDeriv p.1 p.2 κ 1 (fun _ ↦ 1) rc rs
  let ρ : ℝ → ℝ := fun φ ↦ branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2 (φ : AddCircle (2 * π))
  have hrc_eq : rc = fun _ ↦ branchCosMoment F hF hΓ.ne' κ γ₀ p.1 p.2 := funext fun _ ↦ hrc
  have hrs_eq : rs = fun _ ↦ branchSinMoment F hF hΓ.ne' κ γ₀ p.1 p.2 := funext fun _ ↦ hrs
  have hρ_eq : ∀ φ : ℝ, ρ φ = Z⁻¹ * K φ := fun φ ↦ by
    dsimp only [ρ, Z, K]; rw [branchDensity_coe, hrc_eq, hrs_eq]
  have hK_der : ∀ φ : ℝ, HasDerivAt K
      (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) φ :=
    hasDerivAt_selfConsistKernel F p.1 p.2 κ Γ 1 (fun _ ↦ 1) rc rs
  have hρ_der : ∀ φ : ℝ, HasDerivAt ρ
      (Z⁻¹ * (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))) φ := fun φ ↦
    ((hK_der φ).const_mul Z⁻¹).congr_of_eventuallyEq (Eventually.of_forall hρ_eq)
  have hb_der : ∀ φ : ℝ, HasDerivAt b (b' φ) φ :=
    hasDerivAt_homogDrift F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs
  have hρ'_eq : deriv ρ = fun φ ↦
      Z⁻¹ * (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) :=
    funext fun φ ↦ (hρ_der φ).deriv
  have hρ'_der : ∀ φ : ℝ, HasDerivAt (deriv ρ)
      (Z⁻¹ * (Γ⁻¹ * (b' φ * K φ +
        b φ * (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))))) φ := fun φ ↦ by
    rw [hρ'_eq]
    exact ((((hb_der φ).const_mul Γ⁻¹).mul (hK_der φ)).add_const _).const_mul Z⁻¹
      |>.congr_deriv (by ring)
  have hper : Function.Periodic ρ (2 * π) := fun φ ↦ by
    dsimp only [ρ]
    rw [AddCircle.coe_add_period (2 * π) φ]
  have hmass : ∫ φ in (0 : ℝ)..(2 * π), ρ φ = 1 := by
    have hi := branchDensity_integral_eq_one F hF hΓ.ne' κ γ₀ p.1 p.2
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0] at hi
    simpa [ρ] using hi
  have hiff := (stationary_fp_homog_iff_self_consist F p.1 p.2 κ hΓ 1 (fun _ ↦ 1) rc rs
    ρ (deriv ρ) (deriv (deriv ρ)) hper
    (fun φ ↦ (hρ_der φ).congr_deriv (congrFun hρ'_eq φ).symm)
    (fun φ ↦ (hρ'_der φ).congr_deriv (hρ'_der φ).deriv.symm) hmass).mpr (fun φ ↦ hρ_eq φ)
  intro θ
  have hθ := hiff θ
  dsimp only [rc, rs, ρ] at hθ
  exact hθ

/-- Local uniqueness of small-moment `C²` stationary Fokker–Planck densities near
`(h, γ) = (0, γ₀)`: any `2π`-periodic `C²` probability density solving `eq:stat-FP-homog` with
small `(r_c, r_s)` agrees with `branchDensity`. -/
theorem eq_branchMoments_of_self_consist {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (κ γ₀ : ℝ) :
    ∃ δ > 0, ∀ {h γ : ℝ} {ρ ρ' ρ'' : ℝ → ℝ},
      |h| < δ → |γ - γ₀| < δ →
      Function.Periodic ρ (2 * π) →
      (∀ θ, HasDerivAt ρ (ρ' θ) θ) →
      (∀ θ, HasDerivAt ρ' (ρ'' θ) θ) →
      (∫ θ in (0 : ℝ)..(2 * π), ρ θ = 1) →
      |∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * ρ θ| < δ →
      |∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * ρ θ| < δ →
      (∀ θ,
        let rc := fun _ : ℕ ↦ ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * ρ φ
        let rs := fun _ : ℕ ↦ ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * ρ φ;
        -(homogDriftDeriv h γ κ 1 (fun _ ↦ 1) rc rs θ * ρ θ +
          homogDrift F h γ κ 1 (fun _ ↦ 1) rc rs θ * ρ' θ) + Γ * ρ'' θ = 0) →
      (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * ρ θ = branchCosMoment F hF hΓ.ne' κ γ₀ h γ ∧
       ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * ρ θ = branchSinMoment F hF hΓ.ne' κ γ₀ h γ ∧
       ∀ θ : ℝ, ρ θ = branchDensity F hF hΓ.ne' κ γ₀ h γ (θ : AddCircle (2 * π))) := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp (branchMomentsℂ_eventually_eq_iff hF hΓ.ne' κ γ₀)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (branchMoments_real hF hΓ.ne' κ γ₀)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro h γ ρ ρ' ρ'' hh hγ hper hρ_der hρ'_der hmass hrc_lt hrs_lt hode
  let rcVal : ℝ := ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * ρ θ
  let rsVal : ℝ := ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * ρ θ
  let rc : ℕ → ℝ := fun _ ↦ rcVal
  let rs : ℕ → ℝ := fun _ ↦ rsVal
  have hsol : ∀ θ : ℝ, ρ θ =
      (∫ φ in (0 : ℝ)..(2 * π),
        selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) φ)⁻¹ *
        selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) θ :=
    (stationary_fp_homog_iff_self_consist F h γ κ hΓ 1 (fun _ ↦ 1) rc rs
      ρ ρ' ρ'' hper hρ_der hρ'_der hmass).mp hode
  have hK_pos := selfConsistKernel_pos F h γ κ Γ 1 (fun _ ↦ 1) rc rs
  have hK_cont := continuous_selfConsistKernel F h γ κ Γ 1 (fun _ ↦ 1) rc rs
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π),
    selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) φ
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos Real.two_pi_pos hK_cont.continuousOn
    (fun φ _ ↦ (hK_pos φ).le) ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, hK_pos 0⟩
  have hrc_eq : (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * selfConsistKernel Γ
      (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rcVal) (fun _ ↦ rsVal)) θ) / Z = rcVal := by
    calc (∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * selfConsistKernel Γ
          (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rcVal) (fun _ ↦ rsVal)) θ) / Z
        = Z * (Z⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ * selfConsistKernel Γ
            (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) θ) / Z := by
          rw [mul_inv_cancel_left₀ hZ_pos.ne']
      _ = Z * rcVal / Z := by
          congr 2
          rw [← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).symm
          rw [hsol θ]; ring
      _ = rcVal := mul_div_cancel_left₀ _ hZ_pos.ne'
  have hrs_eq : (∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * selfConsistKernel Γ
      (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rcVal) (fun _ ↦ rsVal)) θ) / Z = rsVal := by
    calc (∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * selfConsistKernel Γ
          (homogPotential F h γ κ 1 (fun _ ↦ 1) (fun _ ↦ rcVal) (fun _ ↦ rsVal)) θ) / Z
        = Z * (Z⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.sin θ * selfConsistKernel Γ
            (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) θ) / Z := by
          rw [mul_inv_cancel_left₀ hZ_pos.ne']
      _ = Z * rsVal / Z := by
          congr 2
          rw [← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).symm
          rw [hsol θ]; ring
      _ = rsVal := mul_div_cancel_left₀ _ hZ_pos.ne'
  have hres0 : momResidualℂ F Γ κ (((h : ℂ), (γ : ℂ)), ((rcVal : ℂ), (rsVal : ℂ))) = (0, 0) := by
    simp only [momResidualℂ_def, normZℂ_ofReal, momCosℂ_ofReal, momSinℂ_ofReal,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Prod.mk.injEq, Complex.ofReal_eq_zero]
    exact ⟨sub_eq_zero.mpr hrc_eq, sub_eq_zero.mpr hrs_eq⟩
  have hdist1 : dist (((h : ℂ), (γ : ℂ)), ((rcVal : ℂ), (rsVal : ℂ)))
      (((0 : ℂ), (γ₀ : ℂ)), (0, 0)) < δ₁ := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [sub_zero, Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub]
    refine max_lt (max_lt (hh.trans_le (min_le_left _ _)) (hγ.trans_le (min_le_left _ _)))
      (max_lt (hrc_lt.trans_le (min_le_left _ _)) (hrs_lt.trans_le (min_le_left _ _)))
  have hdist2 : dist (h, γ) (0, γ₀) < δ₂ := by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    exact max_lt (hh.trans_le (min_le_right _ _)) (hγ.trans_le (min_le_right _ _))
  have hbr := (hball₁ hdist1).mp hres0
  rw [hball₂ hdist2] at hbr
  simp only [Prod.mk.injEq, Complex.ofReal_inj] at hbr
  refine ⟨hbr.1.symm, hbr.2.symm, fun θ ↦ ?_⟩
  rw [hsol θ, branchDensity_coe]
  simp only [rc, rs, rcVal, rsVal, hbr.1, hbr.2]

private theorem alignmentInteraction_full_homog {R : ℝ} (hR : 0 < R)
    (ρbar : C(AddCircle (2 * π), ℝ)) (hρ_mass : ∫ θ : AddCircle (2 * π), ρbar θ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) (φ : AddCircle (2 * π)) :
    alignmentInteraction .full R (fun _ θ' ↦ ρbar θ') x φ =
      homogInteraction 1 1 (fun _ ↦ 1) ρbar φ := by
  have hρ_int : Integrable (fun θ' ↦ ρbar θ') :=
    ρbar.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcos_le : ∀ θ' : AddCircle (2 * π), ‖circleCos 1 θ'‖ ≤ (1 : ℝ) := fun θ' ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleCos_le_one 1 θ'
  have hsin_le : ∀ θ' : AddCircle (2 * π), ‖circleSin 1 θ'‖ ≤ (1 : ℝ) := fun θ' ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleSin_le_one 1 θ'
  have hcos_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleCos 1 θ' * ρbar θ') :=
    hρ_int.bdd_mul (circleCos 1).continuous.aestronglyMeasurable (Eventually.of_forall hcos_le)
  have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 θ' * ρbar θ') :=
    hρ_int.bdd_mul (circleSin 1).continuous.aestronglyMeasurable (Eventually.of_forall hsin_le)
  have hinner : ∫ θ' : AddCircle (2 * π), circleSin 1 (φ - θ') * ρbar θ' =
      homogInteraction 1 1 (fun _ ↦ 1) ρbar φ := by
    have hcongr : (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (φ - θ') * ρbar θ') =
        fun θ' ↦ circleSin 1 φ * (circleCos 1 θ' * ρbar θ') -
          circleCos 1 φ * (circleSin 1 θ' * ρbar θ') := by
      ext θ'; rw [circleSin_sub]; ring
    rw [hcongr, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [homogInteraction_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      one_mul, cosMoment_def, sinMoment_def]
  rw [alignmentInteraction_def, interactionNumerator_def, normalisationFactor_def]
  simp_rw [hinner]
  have hnum : (∫ _ in Metric.closedBall x R, homogInteraction 1 1 (fun _ ↦ 1) ρbar φ) =
      homogInteraction 1 1 (fun _ ↦ 1) ρbar φ * ∫ _ in Metric.closedBall x R, (1 : ℝ) := by
    rw [← integral_const_mul]
    simp only [mul_one]
  rw [hnum, mul_div_assoc, kappa_full_homog x hR ρbar hρ_mass, mul_one]

/-- Near `(h, γ) = (0, γ₀)`, the stationary branch `branchDensity` (with `κ = 1`) solves the full
spatially homogeneous nonlinear Fokker–Planck PDE `fpOperator = 0` (`eq:FP`) with fully normalised
disk alignment `alignmentInteraction .full R` (`0 < R`). -/
theorem branchDensity_fpOperator_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) {R : ℝ}
    (hR : 0 < R) (v₀ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
          (fun _ _ θ' ↦ branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2 θ') t x θ = 0 := by
  filter_upwards [branchDensity_moments hF hΓ.ne' 1 γ₀] with p ⟨hrc, hrs⟩
  let ρbar := branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2
  let rc : ℕ → ℝ := fun _ ↦ branchCosMoment F hF hΓ.ne' 1 γ₀ p.1 p.2
  let rs : ℕ → ℝ := fun _ ↦ branchSinMoment F hF hΓ.ne' 1 γ₀ p.1 p.2
  let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F p.1 p.2 1 1 (fun _ ↦ 1) rc rs)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  let b := homogDrift F p.1 p.2 1 1 (fun _ ↦ 1) rc rs
  let b' := homogDriftDeriv p.1 p.2 1 1 (fun _ ↦ 1) rc rs
  let g : ℝ → ℝ := fun φ ↦ ρbar (φ : AddCircle (2 * π))
  let g' : ℝ → ℝ := fun φ ↦ Z⁻¹ * (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))
  let g'' : ℝ → ℝ := fun φ ↦ Z⁻¹ * (Γ⁻¹ * (b' φ * K φ +
    b φ * (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))))
  have hg_eq : ∀ φ : ℝ, g φ = Z⁻¹ * K φ := fun φ ↦
    branchDensity_coe F hF hΓ.ne' 1 γ₀ p.1 p.2 φ
  have hK_der : ∀ φ : ℝ, HasDerivAt K
      (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) φ :=
    hasDerivAt_selfConsistKernel F p.1 p.2 1 Γ 1 (fun _ ↦ 1) rc rs
  have hg_der : ∀ φ : ℝ, HasDerivAt g (g' φ) φ := fun φ ↦
    ((hK_der φ).const_mul Z⁻¹).congr_of_eventuallyEq (Eventually.of_forall hg_eq)
  have hb_der : ∀ φ : ℝ, HasDerivAt b (b' φ) φ :=
    hasDerivAt_homogDrift F p.1 p.2 1 1 (fun _ ↦ 1) rc rs
  have hg'_der : ∀ φ : ℝ, HasDerivAt g' (g'' φ) φ := fun φ ↦
    ((((hb_der φ).const_mul Γ⁻¹).mul (hK_der φ)).add_const _).const_mul Z⁻¹
      |>.congr_deriv (by ring)
  have hg_per : Function.Periodic g (2 * π) := fun φ ↦ by
    dsimp only [g]
    rw [AddCircle.coe_add_period (2 * π) φ]
  have hg_mass : ∫ φ in (0 : ℝ)..(2 * π), g φ = 1 := by
    have hi := branchDensity_integral_eq_one F hF hΓ.ne' 1 γ₀ p.1 p.2
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add] at hi
    exact hi
  have hIop : ∀ x (φ : AddCircle (2 * π)),
      alignmentInteraction .full R (fun _ θ' ↦ ρbar θ') x φ =
        homogInteraction 1 1 (fun _ ↦ 1) ρbar φ :=
    alignmentInteraction_full_homog hR ρbar
      (branchDensity_integral_eq_one F hF hΓ.ne' 1 γ₀ p.1 p.2)
  have hpot_eq : homogPotential F p.1 p.2 1 1 (fun _ ↦ 1)
      (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar) =
      homogPotential F p.1 p.2 1 1 (fun _ ↦ 1) rc rs := by
    ext φ
    simp [homogPotential_def, rc, rs, ρbar, hrc, hrs]
  refine (fpOperator_homog_iff_self_consist v₀ F p.1 p.2 1 hΓ 1 (fun _ ↦ 1)
    (alignmentInteraction .full R) g g' g'' hg_per hg_der hg'_der hg_mass ρbar
    (fun _ ↦ rfl) hIop).mpr fun θ ↦ ?_
  rw [hpot_eq]
  exact hg_eq θ

end Papers.arxiv_2603_18185

