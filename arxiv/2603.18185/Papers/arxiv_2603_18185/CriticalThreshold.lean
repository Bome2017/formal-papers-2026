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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2603_18185.EigenvalueBranch
public import Papers.arxiv_2603_18185.LinearisedPerturbation
public import Papers.arxiv_2603_18185.StationaryExpansion
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Critical Coupling Threshold `γ_c(h)` for the Tilted Kuramoto–Vicsek Model

Formalization of the critical alignment threshold `γ_c(h)` satisfying `Re λ(h, γ_c(h)) = 0` for
Bertoli, Goddard, and Pavliotis (`arXiv:2603.18185v1`, Section 4.3 `subsec:gamma-c`, lines
726–763, Proposition `thm:gamma-c`, equation `eq:gamma-c-formula`, and Remark
`rem:general-kappa`), under standard Lean axioms. For the uniform-in-`γ` `O(h²)` stationary density
expansion and subcritical/supercritical spectral stability across `γ_c(h)`, see
`Papers.«arxiv-2603.18185».CriticalThresholdStability`.

## Main declarations

* `Papers.«arxiv-2603.18185».eigenvalueBranchRe`, `eigenvalueBranchRe_contDiffAt`,
  `eigenvalueBranchRe_neg_h`, `eigenvalueBranchRe_hasDerivAt_gamma_zero`,
  `eigenvalueBranchRe_h_derivatives`: real part `Re λ(h, γ)` along real parameters, `C^∞`
  regularity, `h ↦ -h` evenness, nondegenerate `γ`-derivative `κ / 2 ≠ 0`, and Kato `h`-jets.
* `Papers.«arxiv-2603.18185».unperturbedCriticalCoupling`, `criticalCouplingBranchGen`,
  `criticalCouplingBranch`, `criticalCouplingBranchGen_eq_iff`,
  `criticalCouplingBranchGen_unique_of_eigenpair`, `criticalCouplingBranchGen_even`: smooth
  implicit critical curve `γ_c(h)` solving `Re λ(h, γ_c(h)) = 0`, local eigenpair uniqueness, and
  evenness `γ_c(-h) = γ_c(h)`.
* `Papers.«arxiv-2603.18185».criticalCouplingQuadCoeff`,
  `deriv_criticalCouplingBranchGen_zero`, `iteratedDeriv_two_criticalCouplingBranchGen_zero`,
  `iteratedDeriv_three_criticalCouplingBranchGen_zero`: exact Taylor coefficients at `h = 0`.
* `Papers.«arxiv-2603.18185».criticalCouplingBranchGen_isBigO`, `criticalCouplingBranch_isBigO`,
  `criticalCouplingBranchGen_expansion`, `criticalCouplingBranchGen_gt_zero_of_pos`,
  `criticalCouplingQuadCoeff_isBigO_atTop`, `criticalCouplingQuadCoeff_tendsto_atTop_nhdsNE_zero`:
  the `O(h⁴)` asymptotic expansion (`thm:gamma-c`, `eq:gamma-c-formula`), threshold increase for
  `h ≠ 0`, large-`F` `O(F⁻²)` decay, and `F → 0` divergence, plus non-vacuity checks
  `nonvacuity_criticalCoupling_unit` and `nonvacuity_criticalCoupling_half`.

## Source correspondence

* `main_draft.tex` (lines 627–629, 726–763), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology ContDiff

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosCritThresh : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Real eigenvalue part `Re λ(h, γ)`, smoothness, symmetries, and derivatives -/

/-- Real part `Re λ(h, γ)` of the simple `n = +1` eigenvalue branch for real parameters
`(h, γ)`. -/
def eigenvalueBranchRe {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) : ℝ :=
  (eigenvalueBranchℂ hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).re

theorem eigenvalueBranchRe_def {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ h γ : ℝ) :
    eigenvalueBranchRe hF hΓ κ γ₀ h γ =
      (eigenvalueBranchℂ hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ))).re := by rfl

/-- Joint `C^∞` regularity of `(h, γ) ↦ Re λ(h, γ)` at `(0, γ₀)`. -/
theorem eigenvalueBranchRe_contDiffAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2) (0, γ₀) := by
  let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hpt : emb (0, γ₀) = (0, (γ₀ : ℂ)) := by ext <;> simp [emb]
  have han : AnalyticAt ℝ
      (fun p : ℝ × ℝ ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (emb p)) (0, γ₀) :=
    ((hpt ▸ eigenvalueBranchℂ_analyticAt hF hΓ κ γ₀).restrictScalars).comp
      (emb.analyticAt (0, γ₀))
  simpa [emb, eigenvalueBranchRe_def, Function.comp_def] using
    Complex.reCLM.contDiff.contDiffAt.comp _ han.contDiffAt

/-- Real part of the unperturbed `n = +1` eigenvalue `λ_0(γ) = α_0(γ) - i F`. -/
theorem re_lambda0Perturb (F Γ κ γ : ℝ) :
    (lambda0Perturb F Γ κ γ).re = branchAlphaGen Γ κ γ := by
  rw [lambda0Perturb_def]; simp

/-- At `h = 0` and `γ` near `γ₀`, `Re λ(0, γ) = α₀(γ) = γ κ / 2 - Γ`. -/
theorem eigenvalueBranchRe_zero_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      eigenvalueBranchRe hF hΓ κ γ₀ 0 γ = branchAlphaGen Γ κ γ := by
  filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually
    (eigenvalueBranchℂ_zero_h hF hΓ κ γ₀)] with γ hγ
  rw [eigenvalueBranchRe_def, Complex.ofReal_zero, hγ.1, homogL0Eigenvalue_one_ofReal,
    re_lambda0Perturb]

/-- Unperturbed formula `Re λ(0, γ) = γ κ / 2 - Γ` near `γ₀`. -/
theorem eigenvalueBranchRe_zero_h_eq {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      eigenvalueBranchRe hF hΓ κ γ₀ 0 γ = γ * κ / 2 - Γ := by
  filter_upwards [eigenvalueBranchRe_zero_h hF hΓ κ γ₀] with γ hγ
  rwa [branchAlphaGen_def] at hγ

/-- Base value `Re λ(0, γ₀) = α₀(γ₀) = γ₀ κ / 2 - Γ`. -/
theorem eigenvalueBranchRe_base {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    eigenvalueBranchRe hF hΓ κ γ₀ 0 γ₀ = branchAlphaGen Γ κ γ₀ := by
  rw [eigenvalueBranchRe_def, Complex.ofReal_zero, eigenvalueBranchℂ_base, re_lambda0Perturb]

/-- Evenness in `h` of the real eigenvalue part near `(0, γ₀)`:
`Re λ(-h, γ) = Re λ(h, γ)`. -/
theorem eigenvalueBranchRe_neg_h {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      eigenvalueBranchRe hF hΓ κ γ₀ (-p.1) p.2 = eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (0, γ₀) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (𝓝 (0, γ₀)) (𝓝 (0, (γ₀ : ℂ))) :=
    by simpa using hc.tendsto
  filter_upwards [hmap.eventually (eigenvalueBranchℂ_neg_h hF hΓ κ γ₀)] with p hp
  simpa [eigenvalueBranchRe_def, Complex.ofReal_neg] using congrArg Complex.re hp.1

/-- Exact `γ`-derivative of `Re λ(0, γ)` at `γ = γ₀`: `∂_γ Re λ(0, γ₀) = κ / 2`. -/
theorem eigenvalueBranchRe_hasDerivAt_gamma_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    HasDerivAt (fun γ : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ 0 γ) (κ / 2) γ₀ := by
  have hlin : HasDerivAt (fun γ : ℝ ↦ γ * κ / 2 - Γ) (κ / 2) γ₀ :=
    (((hasDerivAt_id γ₀).mul_const κ).div_const 2 |>.sub_const Γ).congr_deriv (by ring)
  exact hlin.congr_of_eventuallyEq (eigenvalueBranchRe_zero_h_eq hF hΓ κ γ₀)

/-- Explicit formula for the `γ`-partial Fréchet derivative of `(h, γ) ↦ Re λ(h, γ)` at
`(0, γ₀)`. -/
theorem fderiv_eigenvalueBranchRe_inr {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2) (0, γ₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ =
      (κ / 2) • ContinuousLinearMap.id ℝ ℝ := by
  let f : ℝ × ℝ → ℝ := fun p ↦ eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2
  have hf_diff : DifferentiableAt ℝ f (0, γ₀) :=
    (eigenvalueBranchRe_contDiffAt hF hΓ κ γ₀).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun γ : ℝ ↦ f (0, γ))
      (fderiv ℝ f (0, γ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) γ₀ :=
    hf_diff.hasFDerivAt.comp γ₀ (hasFDerivAt_prodMk_right (0 : ℝ) γ₀)
  have h2 : HasFDerivAt (fun γ : ℝ ↦ f (0, γ)) ((κ / 2) • ContinuousLinearMap.id ℝ ℝ) γ₀ := by
    refine (eigenvalueBranchRe_hasDerivAt_gamma_zero hF hΓ κ γ₀).hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun x ↦ by simp [smul_eq_mul, mul_comm]
  exact h1.unique h2

/-- Left and right inverse identities for nonzero scalar multiples of
`ContinuousLinearMap.id ℝ ℝ`. -/
theorem clm_id_scale_inv {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℝ) ∘L (c⁻¹ • ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.id ℝ ℝ ∧
      (c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L (c • ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.id ℝ ℝ := by
  constructor <;> exact ContinuousLinearMap.ext fun x ↦ by
    simp [smul_apply, smul_eq_mul]; field_simp [hc]

/-- Invertibility of the `γ`-partial derivative at `(0, γ₀)` whenever `κ ≠ 0`. -/
theorem eigenvalueBranchRe_inr_isInvertible {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (γ₀ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2) (0, γ₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  rw [fderiv_eigenvalueBranchRe_inr hF hΓ κ γ₀]
  have ⟨h1, h2⟩ := clm_id_scale_inv (div_ne_zero hκ two_ne_zero)
  exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2

/-- Explicit inverse of the `γ`-partial derivative at `(0, γ₀)` for `κ ≠ 0`. -/
theorem inverse_fderiv_eigenvalueBranchRe_inr {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (γ₀ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2) (0, γ₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ).inverse =
      (κ / 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_eigenvalueBranchRe_inr hF hΓ κ γ₀]
  have ⟨h1, h2⟩ := clm_id_scale_inv (div_ne_zero hκ two_ne_zero)
  exact ContinuousLinearMap.inverse_eq h1 h2

/-- All odd-order derivatives at `0` vanish for a function `ℝ → ℝ` that is eventually even
near `0`. -/
theorem iteratedDeriv_odd_eq_zero_of_eventually_even {f : ℝ → ℝ}
    (heven : ∀ᶠ h : ℝ in 𝓝 0, f (-h) = f h) (k : ℕ) :
    iteratedDeriv (2 * k + 1) f 0 = 0 := by
  have heq : iteratedDeriv (2 * k + 1) (fun x : ℝ ↦ f (-x)) 0 =
      iteratedDeriv (2 * k + 1) f 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq (2 * k + 1) heven
  rw [iteratedDeriv_comp_neg, neg_zero] at heq
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hpow, neg_one_smul] at heq
  linarith

private theorem iteratedDeriv_re_comp_ofReal {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      iteratedDeriv n (fun x : ℝ ↦ (g (x : ℂ)).re) t = (iteratedDeriv n g (t : ℂ)).re := by
  induction n with
  | zero => exact Eventually.of_forall fun t ↦ by simp
  | succ n ih =>
      have hAn : AnalyticAt ℂ (iteratedDeriv n g) 0 := by
        clear ih
        induction n with
        | zero => simpa using hg
        | succ m hm => simpa only [iteratedDeriv_succ] using hm.deriv
      have hmap : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) :=
        Complex.ofReal_zero ▸ Complex.continuous_ofReal.continuousAt.tendsto
      have hder_re : ∀ᶠ t : ℝ in 𝓝 0,
          deriv (fun x : ℝ ↦ (iteratedDeriv n g (x : ℂ)).re) t =
            (iteratedDeriv (n + 1) g (t : ℂ)).re := by
        filter_upwards [hmap.eventually hAn.eventually_analyticAt] with t ht
        have hd_r : HasDerivAt (fun x : ℝ ↦ (iteratedDeriv n g (x : ℂ)).re)
            (deriv (iteratedDeriv n g) (t : ℂ)).re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt.comp_ofReal
        rw [hd_r.deriv, iteratedDeriv_succ]
      filter_upwards [ih.eventually_nhds, hder_re] with t hih hdt
      rw [iteratedDeriv_succ, (Filter.EventuallyEq.deriv hih).self_of_nhds, hdt]

/-- Vanishing of the first `h`-derivative of `h ↦ Re λ(h, γ₀)` at `h = 0`. -/
theorem hasDerivAt_eigenvalueBranchRe_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    HasDerivAt (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ₀) 0 0 := by
  have hc := (hasDerivAt_eigenvalueBranchℂ_h_zero hF hΓ κ γ₀).self_of_nhds
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    hc.comp_ofReal).congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
  dsimp only [Function.comp_def]; rw [eigenvalueBranchRe_def]; rfl

/-- Second `h`-derivative of `h ↦ Re λ(h, γ)` at `h = 0` near `γ₀`:
`(1 / 2) ∂_h² Re λ(0, γ) = Re(λ_2)`. -/
theorem iteratedDeriv_two_eigenvalueBranchRe_h_zero_eventually {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ) 0 =
        (lambda2Perturb F Γ κ γ).re := by
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℂ), (γ : ℂ))) (𝓝 γ₀) (𝓝 (0, (γ₀ : ℂ))) :=
    (Continuous.prodMk continuous_const Complex.continuous_ofReal).continuousAt.tendsto
  filter_upwards [hmap.eventually (eigenvalueBranchℂ_analyticAt hF hΓ κ γ₀).eventually_analyticAt,
    iteratedDeriv_two_eigenvalueBranchℂ_h_zero hF hΓ κ γ₀] with γ hanγ hid2
  let g : ℂ → ℂ := fun h ↦ eigenvalueBranchℂ hF hΓ κ γ₀ (h, (γ : ℂ))
  have hg_an : AnalyticAt ℂ g 0 :=
    hanγ.comp_of_eq (analyticAt_id.prod (analyticAt_const (v := (γ : ℂ)))) rfl
  have hre2 := (iteratedDeriv_re_comp_ofReal hg_an 2).self_of_nhds
  have hhalf : ((1 / 2 : ℂ) * iteratedDeriv 2 g 0).re =
      (1 / 2 : ℝ) * (iteratedDeriv 2 g 0).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hfun : (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ) =
      fun h : ℝ ↦ (g (h : ℂ)).re := funext fun h ↦ eigenvalueBranchRe_def hF hΓ κ γ₀ h γ
  rw [hfun, hre2, Complex.ofReal_zero, ← hhalf]
  exact congrArg Complex.re hid2

/-- Exact second `h`-derivative of `h ↦ Re λ(h, γ₀)` at `h = 0`:
`(1 / 2) ∂_h² Re λ(0, γ₀) = Re(λ_2)`. -/
theorem iteratedDeriv_two_eigenvalueBranchRe_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    (1 / 2 : ℝ) * iteratedDeriv 2 (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ₀) 0 =
      (lambda2Perturb F Γ κ γ₀).re :=
  (iteratedDeriv_two_eigenvalueBranchRe_h_zero_eventually hF hΓ κ γ₀).self_of_nhds

/-- Vanishing of all odd `h`-derivatives of `h ↦ Re λ(h, γ)` at `h = 0` for `γ` near `γ₀`. -/
theorem iteratedDeriv_odd_eigenvalueBranchRe_h_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀, ∀ k : ℕ,
      iteratedDeriv (2 * k + 1) (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ) 0 = 0 := by
  have hmap : Tendsto (fun γ : ℝ ↦ ((0 : ℝ), γ)) (𝓝 γ₀) (𝓝 ((0 : ℝ), γ₀)) :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.tendsto
  filter_upwards [hmap.eventually (eigenvalueBranchRe_neg_h hF hΓ κ γ₀).eventually_nhds]
    with γ hevγ k
  have heven : ∀ᶠ h : ℝ in 𝓝 0,
      eigenvalueBranchRe hF hΓ κ γ₀ (-h) γ = eigenvalueBranchRe hF hΓ κ γ₀ h γ :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hevγ
  exact iteratedDeriv_odd_eq_zero_of_eventually_even heven k

/-- Combined `h`-jet summary for `h ↦ Re λ(h, γ₀)` at `h = 0`:
first and third derivatives vanish, and `(1 / 2) ∂_h² Re λ(0, γ₀) = Re(λ_2)`. -/
theorem eigenvalueBranchRe_h_derivatives {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) :
    HasDerivAt (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ₀) 0 0 ∧
      iteratedDeriv 1 (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ₀) 0 = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ₀) 0 =
        (lambda2Perturb F Γ κ γ₀).re ∧
      iteratedDeriv 3 (fun h : ℝ ↦ eigenvalueBranchRe hF hΓ κ γ₀ h γ₀) 0 = 0 := by
  have hodd := (iteratedDeriv_odd_eigenvalueBranchRe_h_zero hF hΓ κ γ₀).self_of_nhds
  exact ⟨hasDerivAt_eigenvalueBranchRe_h_zero hF hΓ κ γ₀,
    by simpa using hodd 0,
    iteratedDeriv_two_eigenvalueBranchRe_h_zero hF hΓ κ γ₀,
    by simpa using hodd 1⟩

/-! ### Part 2: Implicit critical coupling branch `γ_c(h)` via `ContDiffAt.implicitFunction` -/

/-- Unperturbed critical alignment threshold `γ_c(0) = 2 Γ / κ` where `α₀ = γ κ / 2 - Γ = 0`
(`rem:general-kappa`, `subsec:gamma-c`). -/
def unperturbedCriticalCoupling (Γ κ : ℝ) : ℝ := 2 * Γ / κ

theorem unperturbedCriticalCoupling_def (Γ κ : ℝ) :
    unperturbedCriticalCoupling Γ κ = 2 * Γ / κ := by
  rfl

@[simp]
theorem unperturbedCriticalCoupling_one (Γ : ℝ) :
    unperturbedCriticalCoupling Γ 1 = 2 * Γ := by
  simp [unperturbedCriticalCoupling]

@[simp]
theorem branchAlphaGen_unperturbedCriticalCoupling (Γ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    branchAlphaGen Γ κ (unperturbedCriticalCoupling Γ κ) = 0 := by
  rw [branchAlphaGen_def, unperturbedCriticalCoupling_def]
  field_simp [hκ]
  ring

/-- Vanishing of `Re λ` at the unperturbed critical point `(0, 2 Γ / κ)`. -/
theorem eigenvalueBranchRe_base_critical {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    eigenvalueBranchRe hF hΓ κ (2 * Γ / κ) 0 (2 * Γ / κ) = 0 := by
  rw [eigenvalueBranchRe_base, ← unperturbedCriticalCoupling_def,
    branchAlphaGen_unperturbedCriticalCoupling Γ hκ]

/-- Smooth implicit critical coupling branch `h ↦ γ_c(h)` solving `Re λ(h, γ_c(h)) = 0` near
`(0, 2 Γ / κ)` for general kernel normalisation `κ ≠ 0` (`rem:general-kappa`). -/
def criticalCouplingBranchGen {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) : ℝ → ℝ :=
  ContDiffAt.implicitFunction (eigenvalueBranchRe_contDiffAt hF hΓ κ (2 * Γ / κ))
    (by simp : (∞ : ℕ∞ω) ≠ 0)
    (eigenvalueBranchRe_inr_isInvertible hF hΓ (2 * Γ / κ) hκ)

theorem criticalCouplingBranchGen_def {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    criticalCouplingBranchGen hF hΓ hκ =
      ContDiffAt.implicitFunction (eigenvalueBranchRe_contDiffAt hF hΓ κ (2 * Γ / κ))
        (by simp : (∞ : ℕ∞ω) ≠ 0)
        (eigenvalueBranchRe_inr_isInvertible hF hΓ (2 * Γ / κ) hκ) := by rfl

/-- Critical coupling branch `γ_c(h)` in the fully normalised case `κ = 1` (`thm:gamma-c`). -/
def criticalCouplingBranch {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) : ℝ → ℝ :=
  criticalCouplingBranchGen hF hΓ one_ne_zero

theorem criticalCouplingBranch_def {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    criticalCouplingBranch hF hΓ = criticalCouplingBranchGen hF hΓ one_ne_zero := by rfl

/-- `C^∞` regularity of `γ_c(h)` at `h = 0`. -/
theorem criticalCouplingBranchGen_contDiffAt {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ContDiffAt ℝ ∞ (criticalCouplingBranchGen hF hΓ hκ) 0 :=
  ContDiffAt.contDiffAt_implicitFunction
    (eigenvalueBranchRe_contDiffAt hF hΓ κ (2 * Γ / κ))
    (by simp : (∞ : ℕ∞ω) ≠ 0)
    (eigenvalueBranchRe_inr_isInvertible hF hΓ (2 * Γ / κ) hκ)

/-- Base critical value `γ_c(0) = 2 Γ / κ`. -/
@[simp]
theorem criticalCouplingBranchGen_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    criticalCouplingBranchGen hF hΓ hκ 0 = 2 * Γ / κ :=
  ContDiffAt.implicitFunction_apply_self
    (eigenvalueBranchRe_contDiffAt hF hΓ κ (2 * Γ / κ))
    (by simp : (∞ : ℕ∞ω) ≠ 0)
    (eigenvalueBranchRe_inr_isInvertible hF hΓ (2 * Γ / κ) hκ)

/-- Base critical value `γ_c(0) = 2 Γ` for `κ = 1`. -/
@[simp]
theorem criticalCouplingBranch_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    criticalCouplingBranch hF hΓ 0 = 2 * Γ := by
  rw [criticalCouplingBranch_def, criticalCouplingBranchGen_zero, div_one]

/-- Marginal stability `Re λ(h, γ_c(h)) = 0` for `h` near `0`. -/
theorem criticalCouplingBranchGen_eq_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝 0,
      eigenvalueBranchRe hF hΓ κ (2 * Γ / κ) h (criticalCouplingBranchGen hF hΓ hκ h) = 0 := by
  have hev := ContDiffAt.eventually_apply_implicitFunction
    (eigenvalueBranchRe_contDiffAt hF hΓ κ (2 * Γ / κ))
    (by simp : (∞ : ℕ∞ω) ≠ 0)
    (eigenvalueBranchRe_inr_isInvertible hF hΓ (2 * Γ / κ) hκ)
  simpa [criticalCouplingBranchGen_def, eigenvalueBranchRe_base_critical hF hΓ hκ] using hev

/-- Local uniqueness equivalence: near `(0, 2 Γ / κ)`, `Re λ(h, γ) = 0 ↔ γ_c(h) = γ`. -/
theorem criticalCouplingBranchGen_eq_iff {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 2 * Γ / κ),
      eigenvalueBranchRe hF hΓ κ (2 * Γ / κ) p.1 p.2 = 0 ↔
        criticalCouplingBranchGen hF hΓ hκ p.1 = p.2 := by
  have hev := ContDiffAt.eventually_apply_eq_iff_implicitFunction
    (eigenvalueBranchRe_contDiffAt hF hΓ κ (2 * Γ / κ))
    (by simp : (∞ : ℕ∞ω) ≠ 0)
    (eigenvalueBranchRe_inr_isInvertible hF hΓ (2 * Γ / κ) hκ)
  simpa [criticalCouplingBranchGen_def, eigenvalueBranchRe_base_critical hF hΓ hκ] using hev

/-- Kernel-eigenvalue uniqueness corollary: near `(0, 2 Γ / κ, λ₀)`, any `(h, γ)` admitting a
nontrivial eigenpair `(μ, φ)` of `homogLinearisedOp` with `Re μ = 0` must lie on `γ = γ_c(h)`. -/
theorem criticalCouplingBranchGen_unique_of_eigenpair {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ∃ δ > 0, ∀ {h γ : ℝ} {μ : ℂ} {φ : CircleSobolev 2 ℂ},
      dist (h, γ) (0, 2 * Γ / κ) < δ →
      dist μ (lambda0Perturb F Γ κ (2 * Γ / κ)) < δ →
      φ ≠ 0 →
      homogLinearisedOp F hF hΓ κ (2 * Γ / κ) ((h : ℂ), (γ : ℂ)) φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
      μ.re = 0 →
      γ = criticalCouplingBranchGen hF hΓ hκ h := by
  obtain ⟨δ₁, hδ₁, huniq⟩ := eigenvalueBranchℂ_unique hF hΓ κ (2 * Γ / κ)
  obtain ⟨δ₂, hδ₂, heq_iff⟩ :=
    Metric.eventually_nhds_iff.mp (criticalCouplingBranchGen_eq_iff hF hΓ hκ)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro h γ μ φ hp hμ hφ heig hre
  have hp_c : dist (((h : ℂ), (γ : ℂ))) (0, ((2 * Γ / κ : ℝ) : ℂ)) < δ₁ := by
    have hp1 : dist (h, γ) (0, 2 * Γ / κ) < δ₁ := hp.trans_le (min_le_left _ _)
    rw [Prod.dist_eq] at hp1 ⊢
    simp only [Complex.dist_eq, sub_zero, Complex.norm_real, ← Complex.ofReal_sub]
    simpa [Real.dist_eq] using hp1
  have hμ_eig : μ = eigenvalueBranchℂ hF hΓ κ (2 * Γ / κ) ((h : ℂ), (γ : ℂ)) :=
    (huniq hp_c (hμ.trans_le (min_le_left _ _)) hφ heig).1
  have hre0 : eigenvalueBranchRe hF hΓ κ (2 * Γ / κ) h γ = 0 := by
    rw [eigenvalueBranchRe_def, ← hμ_eig, hre]
  exact ((heq_iff (hp.trans_le (min_le_right _ _))).mp hre0).symm

/-- Existence of a nontrivial critical eigenpair `(μ, φ)` of `homogLinearisedOp` with `Re μ = 0`
along `γ = γ_c(h)` for `h` near `0`. -/
theorem homogLinearisedOp_eigenpair_criticalCoupling {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝 0,
      let γ := criticalCouplingBranchGen hF hΓ hκ h
      let μ := eigenvalueBranchℂ hF hΓ κ (2 * Γ / κ) ((h : ℂ), (γ : ℂ))
      let φ := eigenvecBranchℂ hF hΓ κ (2 * Γ / κ) ((h : ℂ), (γ : ℂ))
      φ ≠ 0 ∧ μ.re = 0 ∧
        homogLinearisedOp F hF hΓ κ (2 * Γ / κ) ((h : ℂ), (γ : ℂ)) φ =
          μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ := by
  have hcont_c : ContinuousAt
      (fun h : ℝ ↦ ((h : ℂ), (criticalCouplingBranchGen hF hΓ hκ h : ℂ))) 0 :=
    Complex.continuous_ofReal.continuousAt.prodMk
      (Complex.continuous_ofReal.continuousAt.comp
        (criticalCouplingBranchGen_contDiffAt hF hΓ hκ).continuousAt)
  have hmap : Tendsto (fun h : ℝ ↦ ((h : ℂ), (criticalCouplingBranchGen hF hΓ hκ h : ℂ)))
      (𝓝 0) (𝓝 (0, ((2 * Γ / κ : ℝ) : ℂ))) := by
    simpa [criticalCouplingBranchGen_zero] using hcont_c.tendsto
  filter_upwards [hmap.eventually (homogLinearisedOp_eigenpair hF hΓ κ (2 * Γ / κ)),
    criticalCouplingBranchGen_eq_zero hF hΓ hκ] with h heig hre0
  refine ⟨?_, ?_, heig⟩
  · intro h0
    have hc1 := congrArg (fun u : CircleSobolev 2 ℂ ↦ u.coeff 1) h0
    simp only [coeff_one_eigenvecBranchℂ, CircleSobolev.coeff_zero, Pi.zero_apply,
      one_ne_zero] at hc1
  · simpa [eigenvalueBranchRe_def] using hre0

/-- Evenness `γ_c(-h) = γ_c(h)` for `h` near `0`, inherited from `Re λ(-h, γ) = Re λ(h, γ)`. -/
theorem criticalCouplingBranchGen_even {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝 0,
      criticalCouplingBranchGen hF hΓ hκ (-h) = criticalCouplingBranchGen hF hΓ hκ h := by
  have hcont := (criticalCouplingBranchGen_contDiffAt hF hΓ hκ).continuousAt
  have hmap_pos : Tendsto (fun h : ℝ ↦ (h, criticalCouplingBranchGen hF hΓ hκ h))
      (𝓝 0) (𝓝 (0, 2 * Γ / κ)) := by
    simpa [criticalCouplingBranchGen_zero] using (continuousAt_id.prodMk hcont).tendsto
  have hmap_neg : Tendsto (fun h : ℝ ↦ (-h, criticalCouplingBranchGen hF hΓ hκ h))
      (𝓝 0) (𝓝 (0, 2 * Γ / κ)) := by
    simpa [criticalCouplingBranchGen_zero] using (continuousAt_neg.prodMk hcont).tendsto
  filter_upwards [hmap_pos.eventually (eigenvalueBranchRe_neg_h hF hΓ κ (2 * Γ / κ)),
    criticalCouplingBranchGen_eq_zero hF hΓ hκ,
    hmap_neg.eventually (criticalCouplingBranchGen_eq_iff hF hΓ hκ)]
    with h hsym hzero hiff
  exact hiff.mp (hsym.trans hzero)

/-- Evenness `γ_c(-h) = γ_c(h)` in the `κ = 1` case. -/
theorem criticalCouplingBranch_even {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝 0,
      criticalCouplingBranch hF hΓ (-h) = criticalCouplingBranch hF hΓ h :=
  criticalCouplingBranchGen_even hF hΓ one_ne_zero

/-! ### Part 3: Exact Taylor coefficients of `γ_c(h)` at `h = 0` -/

/-- Exact vanishing of all odd derivatives of `γ_c` at `h = 0`. -/
theorem iteratedDeriv_odd_criticalCouplingBranchGen_zero {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (criticalCouplingBranchGen hF hΓ hκ) 0 = 0 :=
  iteratedDeriv_odd_eq_zero_of_eventually_even (criticalCouplingBranchGen_even hF hΓ hκ) k

/-- Vanishing of the first derivative `γ_c'(0) = 0`. -/
@[simp]
theorem deriv_criticalCouplingBranchGen_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    deriv (criticalCouplingBranchGen hF hΓ hκ) 0 = 0 := by
  simpa using iteratedDeriv_odd_criticalCouplingBranchGen_zero hF hΓ hκ 0

theorem hasDerivAt_criticalCouplingBranchGen_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (criticalCouplingBranchGen hF hΓ hκ) 0 0 := by
  have hdiff : DifferentiableAt ℝ (criticalCouplingBranchGen hF hΓ hκ) 0 :=
    (criticalCouplingBranchGen_contDiffAt hF hΓ hκ).differentiableAt (by simp)
  simpa [deriv_criticalCouplingBranchGen_zero] using hdiff.hasDerivAt

/-- Vanishing of the third derivative `γ_c'''(0) = 0`. -/
@[simp]
theorem iteratedDeriv_three_criticalCouplingBranchGen_zero {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    iteratedDeriv 3 (criticalCouplingBranchGen hF hΓ hκ) 0 = 0 := by
  simpa using iteratedDeriv_odd_criticalCouplingBranchGen_zero hF hΓ hκ 1

/-- Explicit quadratic shift coefficient
`δγ = Γ (3 F² + 8 Γ²) / (κ F² (16 Γ² + F²))` (`eq:gamma-c-formula`, `rem:general-kappa`). -/
def criticalCouplingQuadCoeff (F Γ κ : ℝ) : ℝ :=
  Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2))

theorem criticalCouplingQuadCoeff_def (F Γ κ : ℝ) :
    criticalCouplingQuadCoeff F Γ κ =
      Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) := by
  rfl

/-- A `C^∞` map at `x` is differentiable on a neighborhood of `x`. -/
theorem contDiffAt_eventually_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨u, huo, hxu, hfu⟩ :=
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
  filter_upwards [huo.mem_nhds hxu] with y hy
  exact (hfu.contDiffAt (huo.mem_nhds hy)).differentiableAt (by simp)

/-- Derivative of `x ↦ (x, g x)` at `t` given `HasDerivAt g g' t`. -/
theorem hasDerivAt_prod_id {g : ℝ → ℝ} {t g' : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ ↦ (x, g x)) (1, g') t :=
  (HasFDerivAt.hasDerivAt ((hasDerivAt_id t).hasFDerivAt.prodMk
    hg.hasFDerivAt)).congr_deriv (by ext <;> simp)

/-- Exact second derivative `(1 / 2) γ_c''(0) = Γ (3 F² + 8 Γ²) / (κ F² (16 Γ² + F²))`. -/
theorem iteratedDeriv_two_criticalCouplingBranchGen_zero {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    (1 / 2 : ℝ) * iteratedDeriv 2 (criticalCouplingBranchGen hF hΓ hκ) 0 =
      criticalCouplingQuadCoeff F Γ κ := by
  let γ₀ : ℝ := 2 * Γ / κ
  let f : ℝ × ℝ → ℝ := fun p ↦ eigenvalueBranchRe hF hΓ κ γ₀ p.1 p.2
  let γc : ℝ → ℝ := criticalCouplingBranchGen hF hΓ hκ
  let φ : ℝ → ℝ × ℝ := fun h ↦ (h, γc h)
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (1, 0)
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (0, 1)
  have hf_cd : ContDiffAt ℝ ∞ f (0, γ₀) := eigenvalueBranchRe_contDiffAt hF hΓ κ γ₀
  have hγc_cd : ContDiffAt ℝ ∞ γc 0 := criticalCouplingBranchGen_contDiffAt hF hΓ hκ
  have hγc0 : γc 0 = γ₀ := criticalCouplingBranchGen_zero hF hΓ hκ
  have hf_fderiv_cd : ContDiffAt ℝ 1 (fderiv ℝ f) (0, γ₀) := hf_cd.fderiv_right (by simp)
  have hf_fderiv_diff := hf_fderiv_cd.differentiableAt (by simp)
  have hF₁_diff : DifferentiableAt ℝ F₁ (0, γ₀) :=
    hf_fderiv_diff.clm_apply (differentiableAt_const _)
  have hF₂_diff : DifferentiableAt ℝ F₂ (0, γ₀) :=
    hf_fderiv_diff.clm_apply (differentiableAt_const _)
  have hf_diff_ev := contDiffAt_eventually_differentiableAt hf_cd
  have hγc_diff_ev := contDiffAt_eventually_differentiableAt hγc_cd
  have hφ0 : φ 0 = (0, γ₀) := by simp [φ, hγc0]
  have hφ_tend : Tendsto φ (𝓝 0) (𝓝 (0, γ₀)) :=
    by simpa [φ, hγc0] using (continuousAt_id.prodMk hγc_cd.continuousAt).tendsto
  have hderiv_comp : ∀ᶠ h : ℝ in 𝓝 0,
      deriv (fun t ↦ f (φ t)) h = F₁ (φ h) + deriv γc h * F₂ (φ h) := by
    filter_upwards [hφ_tend.eventually hf_diff_ev, hγc_diff_ev] with h hfh hγh
    have hcomp_deriv : deriv (fun t ↦ f (φ t)) h = fderiv ℝ f (φ h) (1, deriv γc h) :=
      (hfh.hasFDerivAt.comp_hasDerivAt h (hasDerivAt_prod_id hγh.hasDerivAt)).deriv
    rw [hcomp_deriv,
      show ((1 : ℝ), deriv γc h) = (1, 0) + deriv γc h • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
  have hderiv_zero : ∀ᶠ h : ℝ in 𝓝 0, deriv (fun t ↦ f (φ t)) h = 0 := by
    filter_upwards [(criticalCouplingBranchGen_eq_zero hF hΓ hκ).eventually_nhds] with h hh
    exact ((hasDerivAt_const h (0 : ℝ)).congr_of_eventuallyEq hh).deriv
  have hsum_zero : (fun h : ℝ ↦ F₁ (φ h) + deriv γc h * F₂ (φ h)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hderiv_comp, hderiv_zero] with h hc hz; exact hc.symm.trans hz
  have hd_F₁ : HasDerivAt (fun h ↦ F₁ (φ h)) (fderiv ℝ F₁ (0, γ₀) (1, 0)) 0 := by
    have hfd : HasFDerivAt F₁ (fderiv ℝ F₁ (0, γ₀)) (φ 0) := by
      rw [hφ0]; exact hF₁_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0
      (hasDerivAt_prod_id (hasDerivAt_criticalCouplingBranchGen_zero hF hΓ hκ))
  have hd_F₁_slice :
      fderiv ℝ F₁ (0, γ₀) (1, 0) = iteratedDeriv 2 (fun t : ℝ ↦ f (t, γ₀)) 0 := by
    let ι : ℝ → ℝ × ℝ := fun t ↦ (t, γ₀)
    have hι_tend : Tendsto ι (𝓝 0) (𝓝 (0, γ₀)) :=
      (continuousAt_id.prodMk continuousAt_const : ContinuousAt ι 0).tendsto
    have hF₁_sl : HasDerivAt (fun t : ℝ ↦ F₁ (ι t)) (fderiv ℝ F₁ (0, γ₀) (1, 0)) 0 :=
      (show HasFDerivAt F₁ (fderiv ℝ F₁ (0, γ₀)) (ι 0) from hF₁_diff.hasFDerivAt).comp_hasDerivAt
        0 (hasDerivAt_prod_id (hasDerivAt_const 0 γ₀))
    have hslice_eq : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (s, γ₀)) t) =ᶠ[𝓝 0]
        fun t : ℝ ↦ F₁ (ι t) := by
      filter_upwards [hι_tend.eventually hf_diff_ev] with t hft
      exact (hft.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prod_id (hasDerivAt_const t γ₀))).deriv
    rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one,
      hslice_eq.deriv.self_of_nhds, hF₁_sl.deriv]
  have hd_prod : HasDerivAt (fun h : ℝ ↦ deriv γc h * F₂ (φ h))
      (iteratedDeriv 2 γc 0 * F₂ (0, γ₀)) 0 := by
    have hγc'_d : HasDerivAt (deriv γc) (iteratedDeriv 2 γc 0) 0 := by
      rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
      exact ((hγc_cd.derivWithin (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
        (by simp)).hasDerivAt
    have hF₂_comp : DifferentiableAt ℝ (fun h ↦ F₂ (φ h)) 0 :=
      (hφ0 ▸ hF₂_diff).comp 0 (differentiableAt_id.prodMk (hγc_cd.differentiableAt (by simp)))
    have hmul := hγc'_d.mul hF₂_comp.hasDerivAt
    rwa [deriv_criticalCouplingBranchGen_zero, zero_mul, add_zero, hφ0] at hmul
  have hF₂0 : F₂ (0, γ₀) = κ / 2 := by
    simpa [F₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_eq_mul] using
      congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (fderiv_eigenvalueBranchRe_inr hF hΓ κ γ₀)
  have hsum_eq :
      iteratedDeriv 2 (fun t : ℝ ↦ f (t, γ₀)) 0 + iteratedDeriv 2 γc 0 * (κ / 2) = 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique
      ((hd_F₁.add hd_prod).congr_of_eventuallyEq hsum_zero.symm)
    rw [hd_F₁_slice, hF₂0] at h0
    exact h0.symm
  have hf2 := iteratedDeriv_two_eigenvalueBranchRe_h_zero hF hΓ κ γ₀
  have hre_lam2 : (lambda2Perturb F Γ κ γ₀).re =
      -Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (2 * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) :=
    re_lambda2Perturb_of_alpha_zero hF Γ κ γ₀
      (branchAlphaGen_unperturbedCriticalCoupling Γ hκ)
  have h2c : (1 / 2 : ℝ) * iteratedDeriv 2 γc 0 * κ = -(2 * (lambda2Perturb F Γ κ γ₀).re) := by
    linarith [hf2, hsum_eq]
  rw [hre_lam2] at h2c
  rw [criticalCouplingQuadCoeff_def]
  have hden0 : F ^ 2 * (16 * Γ ^ 2 + F ^ 2) ≠ 0 := by positivity
  have hden : κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2) ≠ 0 := by positivity
  have h := congrArg (· * (F ^ 2 * (16 * Γ ^ 2 + F ^ 2))) h2c
  field_simp [hden0] at h
  field_simp [hden]
  linarith

/-- Exact second derivative in the `κ = 1` case (`thm:gamma-c`). -/
theorem iteratedDeriv_two_criticalCouplingBranch_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (1 / 2 : ℝ) * iteratedDeriv 2 (criticalCouplingBranch hF hΓ) 0 =
      Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) := by
  simpa [criticalCouplingBranch_def, criticalCouplingQuadCoeff_def] using
    iteratedDeriv_two_criticalCouplingBranchGen_zero hF hΓ one_ne_zero

/-! ### Part 4: Asymptotic `O(h⁴)` formula (`thm:gamma-c`, `eq:gamma-c-formula`) and physics -/

/-- Peano Taylor remainder bound `f t - P_n(t) = o((t - t₀)^n)` at `t₀` for `ContDiffAt ℝ n f t₀`
into a real Banach space. -/
theorem contDiffAt_taylor_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t₀ : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f t₀) :
    (fun t : ℝ ↦ f t - taylorWithinEval f n univ t₀ t) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ n := by
  obtain ⟨u, huo, ht₀u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp huo t₀ ht₀u
  have hfb : ContDiffOn ℝ n f (Metric.ball t₀ δ) := hfu.mono hball
  have hlo := taylor_isLittleO (convex_ball t₀ δ) (Metric.mem_ball_self hδ) hfb
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds t₀ hδ)] at hlo
  have hpoly : taylorWithinEval f n (Metric.ball t₀ δ) t₀ = taylorWithinEval f n univ t₀ := by
    ext t
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hf.of_le (mod_cast hkn)) (Metric.mem_ball_self hδ)]
  simpa only [hpoly] using hlo

private theorem taylorWithinEval_three_criticalCouplingBranchGen {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) (h : ℝ) :
    taylorWithinEval (criticalCouplingBranchGen hF hΓ hκ) 3 univ 0 h =
      2 * Γ / κ + criticalCouplingQuadCoeff F Γ κ * h ^ 2 := by
  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : iteratedDeriv 0 (criticalCouplingBranchGen hF hΓ hκ) 0 = 2 * Γ / κ := by simp
  have h1 : iteratedDeriv 1 (criticalCouplingBranchGen hF hΓ hκ) 0 = 0 := by simp
  have h2 : iteratedDeriv 2 (criticalCouplingBranchGen hF hΓ hκ) 0 =
      2 * criticalCouplingQuadCoeff F Γ κ := by
    linarith [iteratedDeriv_two_criticalCouplingBranchGen_zero hF hΓ hκ]
  rw [h0, h1, h2, iteratedDeriv_three_criticalCouplingBranchGen_zero hF hΓ hκ]
  norm_num [Nat.factorial]
  ring

/-- Asymptotic `O(h⁴)` formula for `γ_c(h)` with general kernel normalisation `κ ≠ 0`
(`thm:gamma-c`, `rem:general-kappa`). -/
theorem criticalCouplingBranchGen_isBigO {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    (fun h : ℝ ↦ criticalCouplingBranchGen hF hΓ hκ h -
        (2 * Γ / κ + criticalCouplingQuadCoeff F Γ κ * h ^ 2))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  let γc := criticalCouplingBranchGen hF hΓ hκ
  have hcd4 : ContDiffAt ℝ (4 : ℕ) γc 0 :=
    (criticalCouplingBranchGen_contDiffAt hF hΓ hκ).of_le (by simp)
  have hlo : (fun h : ℝ ↦ γc h - taylorWithinEval γc 4 univ 0 h) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 4) := by
    simpa using (contDiffAt_taylor_isLittleO hcd4).isBigO
  let c4 : ℝ := ((4 : ℝ) * (Nat.factorial 3 : ℝ))⁻¹ * iteratedDeriv 4 γc 0
  have h4 : (fun h : ℝ ↦ c4 * h ^ 4) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
    Asymptotics.isBigO_const_mul_self c4 (fun h : ℝ ↦ h ^ 4) (𝓝 0)
  refine (hlo.add h4).congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [γc, c4]
  rw [taylorWithinEval_succ, iteratedDerivWithin_univ,
    taylorWithinEval_three_criticalCouplingBranchGen]
  simp only [sub_zero, smul_eq_mul, Nat.reduceAdd, Nat.factorial]
  ring

/-- Asymptotic `O(h⁴)` formula for `γ_c(h)` in the fully normalised case `κ = 1`
(`thm:gamma-c`, `eq:gamma-c-formula`). -/
theorem criticalCouplingBranch_isBigO {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (fun h : ℝ ↦ criticalCouplingBranch hF hΓ h -
        (2 * Γ + h ^ 2 * Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (F ^ 2 * (16 * Γ ^ 2 + F ^ 2))))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  refine (criticalCouplingBranchGen_isBigO hF hΓ one_ne_zero).congr'
    (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [criticalCouplingBranch_def, criticalCouplingQuadCoeff_def]
  ring_nf

/-- Explicit quantitative `O(h⁴)` bound `(∃ C > 0, δ > 0, ...)` around `h = 0`. -/
theorem criticalCouplingBranchGen_expansion {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ {h : ℝ}, |h| < δ →
      |criticalCouplingBranchGen hF hΓ hκ h -
          (2 * Γ / κ + criticalCouplingQuadCoeff F Γ κ * h ^ 2)| ≤ C * h ^ 4 := by
  obtain ⟨C, hCpos, hbound⟩ :=
    Asymptotics.isBigO_iff'.mp (criticalCouplingBranchGen_isBigO hF hΓ hκ)
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  refine ⟨C, hCpos, δ, hδpos, fun {h} hh ↦ ?_⟩
  have hb := hball (by simpa [Real.dist_eq] using hh)
  have habs4 : |h| ^ 4 = h ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  simpa [Real.norm_eq_abs, habs4] using hb

/-- Explicit quantitative `O(h⁴)` bound for `κ = 1` (`thm:gamma-c`). -/
theorem criticalCouplingBranch_expansion {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∃ C > 0, ∃ δ > 0, ∀ {h : ℝ}, |h| < δ →
      |criticalCouplingBranch hF hΓ h -
          (2 * Γ + h ^ 2 * Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (F ^ 2 * (16 * Γ ^ 2 + F ^ 2)))| ≤
        C * h ^ 4 := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := criticalCouplingBranchGen_expansion hF hΓ one_ne_zero
  refine ⟨C, hC, δ, hδ, fun {h} hh ↦ ?_⟩
  rw [criticalCouplingBranch_def]
  convert hb hh using 3
  rw [criticalCouplingQuadCoeff_def]; ring

/-- Strict positivity of the quadratic shift coefficient for `F ≠ 0`, `Γ > 0`, `κ > 0`. -/
theorem criticalCouplingQuadCoeff_pos {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ)
    {κ : ℝ} (hκ : 0 < κ) :
    0 < criticalCouplingQuadCoeff F Γ κ := by
  rw [criticalCouplingQuadCoeff_def]
  exact div_pos (by positivity) (by positivity)

/-- Confining potential raises the critical threshold: `γ_c(h) > 2 Γ / κ` for small `h ≠ 0`
(`subsec:gamma-c`). -/
theorem criticalCouplingBranchGen_gt_zero_of_pos {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, 2 * Γ / κ < criticalCouplingBranchGen hF hΓ.ne' hκ.ne' h := by
  obtain ⟨C, hCpos, δ, hδpos, hb⟩ := criticalCouplingBranchGen_expansion hF hΓ.ne' hκ.ne'
  let q : ℝ := criticalCouplingQuadCoeff F Γ κ
  have hq : 0 < q := criticalCouplingQuadCoeff_pos hF hΓ hκ
  let δ' : ℝ := min δ (min 1 (q / (2 * C)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ', lt_min hδpos (lt_min one_pos (by positivity)), fun {h} hh hne ↦ ?_⟩
  have hdist : |h| < δ' := by simpa [Real.dist_eq] using hh
  have h1 : |h| < δ := hdist.trans_le (min_le_left _ _)
  have h2 : |h| < 1 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : |h| < q / (2 * C) := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsq_lt : h ^ 2 < q / (2 * C) := by
    calc h ^ 2 = |h| * |h| := by rw [← sq_abs, sq]
      _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg h)
      _ < q / (2 * C) := by rwa [one_mul]
  have hC4 : C * h ^ 4 ≤ (q / 2) * h ^ 2 := by
    have htmp := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hsq_lt
    nlinarith [sq_nonneg h]
  have hlow : 2 * Γ / κ + q * h ^ 2 - C * h ^ 4 ≤ criticalCouplingBranchGen hF hΓ.ne' hκ.ne' h :=
    by linarith [(abs_le.mp (hb h1)).1]
  have hpos2 : 0 < h ^ 2 := sq_pos_of_ne_zero (Set.mem_compl_singleton_iff.mp hne)
  linarith [mul_pos (half_pos hq) hpos2]

/-- Confining potential raises the critical threshold in the `κ = 1` case:
`γ_c(h) > 2 Γ` for small `h ≠ 0`. -/
theorem criticalCouplingBranch_gt_zero_of_pos {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, 2 * Γ < criticalCouplingBranch hF hΓ.ne' h := by
  simpa [criticalCouplingBranch_def] using
    criticalCouplingBranchGen_gt_zero_of_pos hF hΓ one_pos

/-- Global upper bound `δγ(F) ≤ (3 Γ / κ) F⁻²` for `Γ ≥ 0`, `κ > 0`, `F ≠ 0`. -/
theorem criticalCouplingQuadCoeff_le {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {κ : ℝ} (hκ : 0 < κ) :
    criticalCouplingQuadCoeff F Γ κ ≤ (3 * Γ / κ) * (F ^ 2)⁻¹ := by
  rw [criticalCouplingQuadCoeff_def]
  have hden : 0 < κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2) := by positivity
  have hfac : 0 < 16 * Γ ^ 2 + F ^ 2 := by positivity
  calc Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2))
      ≤ Γ * (3 * (16 * Γ ^ 2 + F ^ 2)) / (κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg Γ]) hΓ)
          hden.le
    _ = (3 * Γ / κ) * (F ^ 2)⁻¹ := by field_simp [hκ.ne', hF, hfac.ne']

/-- Global lower bound `(Γ / (2 κ)) F⁻² ≤ δγ(F)` for `Γ > 0`, `κ > 0`, `F ≠ 0`. -/
theorem criticalCouplingQuadCoeff_ge {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ)
    {κ : ℝ} (hκ : 0 < κ) :
    (Γ / (2 * κ)) * (F ^ 2)⁻¹ ≤ criticalCouplingQuadCoeff F Γ κ := by
  rw [criticalCouplingQuadCoeff_def]
  have hden : 0 < κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2) := by positivity
  have hfac : 0 < 16 * Γ ^ 2 + F ^ 2 := by positivity
  calc (Γ / (2 * κ)) * (F ^ 2)⁻¹
      = Γ * ((1 / 2 : ℝ) * (16 * Γ ^ 2 + F ^ 2)) / (κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) := by
        field_simp [hκ.ne', hF, hfac.ne']
    _ ≤ Γ * (3 * F ^ 2 + 8 * Γ ^ 2) / (κ * F ^ 2 * (16 * Γ ^ 2 + F ^ 2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg F]) hΓ.le)
          hden.le

/-- Large-`F` asymptotic decay `δγ(F) = O(F⁻²)` in the fast-tilt regime (`subsec:gamma-c`). -/
theorem criticalCouplingQuadCoeff_isBigO_atTop (Γ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (fun F : ℝ ↦ criticalCouplingQuadCoeff F Γ κ) =O[atTop] (fun F : ℝ ↦ F ^ (-2 : ℤ)) := by
  refine Asymptotics.IsBigO.of_bound (3 * |Γ| / |κ|) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with F hF
  have hF2 : ‖F ^ (-2 : ℤ)‖ = (F ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      abs_inv, abs_of_nonneg (sq_nonneg F)]
  have habs : ‖criticalCouplingQuadCoeff F Γ κ‖ = criticalCouplingQuadCoeff F |Γ| |κ| := by
    rw [Real.norm_eq_abs, criticalCouplingQuadCoeff_def, criticalCouplingQuadCoeff_def,
      abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg F),
      abs_of_pos (by positivity : 0 < 3 * F ^ 2 + 8 * Γ ^ 2),
      abs_of_pos (by positivity : 0 < 16 * Γ ^ 2 + F ^ 2), sq_abs]
  rw [hF2, habs]
  exact criticalCouplingQuadCoeff_le hF.ne' (abs_nonneg Γ) (abs_pos.mpr hκ)

/-- Blowup `δγ(F) → +∞` as `F → 0`, reflecting breakdown of the small-`h` expansion at `F = 0`
(`subsec:gamma-c`). -/
theorem criticalCouplingQuadCoeff_tendsto_atTop_nhdsNE_zero {Γ κ : ℝ} (hΓ : 0 < Γ) (hκ : 0 < κ) :
    Tendsto (fun F : ℝ ↦ criticalCouplingQuadCoeff F Γ κ) (𝓝[≠] 0) atTop := by
  have hsq_tend : Tendsto (fun F : ℝ ↦ F ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using
          ((continuous_pow 2 : Continuous fun F : ℝ ↦ F ^ 2).tendsto 0).mono_left
            nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ sq_pos_of_ne_zero hx⟩
  have hinv : Tendsto (fun F : ℝ ↦ (Γ / (2 * κ)) * (F ^ 2)⁻¹) (𝓝[≠] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsq_tend).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ hinv
  exact eventually_nhdsWithin_of_forall fun F hF ↦ criticalCouplingQuadCoeff_ge hF hΓ hκ

/-! ### Part 5: Non-vacuity parameter instantiations -/

private theorem nonvacuity_criticalCoupling_of {F : ℝ} (hF : F ≠ 0) (hΓ : (1 : ℝ) ≠ 0) (q : ℝ)
    (hq : criticalCouplingQuadCoeff F 1 1 = q) (hq_pos : 0 < q) :
    criticalCouplingBranch hF hΓ 0 = 2 ∧
      criticalCouplingQuadCoeff F 1 1 = q ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 (criticalCouplingBranch hF hΓ) 0 = q ∧
      0 < criticalCouplingQuadCoeff F 1 1 ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0, 2 < criticalCouplingBranch hF hΓ h) ∧
      (∃ C > 0, ∃ δ > 0, ∀ {h : ℝ}, |h| < δ →
        |criticalCouplingBranch hF hΓ h - (2 + q * h ^ 2)| ≤ C * h ^ 4) := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := criticalCouplingBranchGen_expansion hF hΓ hΓ
  refine ⟨by simp, hq, ?_, hq ▸ hq_pos, ?_, C, hC, δ, hδ, fun {h} hh ↦ ?_⟩
  · rw [iteratedDeriv_two_criticalCouplingBranch_zero hF hΓ, ← hq, criticalCouplingQuadCoeff_def]
    ring
  · simpa using criticalCouplingBranch_gt_zero_of_pos hF (by norm_num : (0 : ℝ) < 1)
  · simpa [criticalCouplingBranch_def, ← hq] using hb hh

/-- Non-vacuity check at `(F, Γ, κ) = (1, 1, 1)`: base threshold `2`, exact quadratic
coefficient `11 / 17`, strict increase for small `h ≠ 0`, and explicit `O(h⁴)` bound. -/
theorem nonvacuity_criticalCoupling_unit :
    criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 0 = 2 ∧
      criticalCouplingQuadCoeff 1 1 1 = 11 / 17 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2
        (criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)) 0 =
        11 / 17 ∧
      0 < criticalCouplingQuadCoeff 1 1 1 ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0,
        2 < criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) h) ∧
      (∃ C > 0, ∃ δ > 0, ∀ {h : ℝ}, |h| < δ →
        |criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) h -
          (2 + (11 / 17 : ℝ) * h ^ 2)| ≤ C * h ^ 4) :=
  nonvacuity_criticalCoupling_of (by norm_num) (by norm_num) (11 / 17)
    (by rw [criticalCouplingQuadCoeff_def]; norm_num) (by norm_num)

/-- Non-vacuity check at `(F, Γ, κ) = (1 / 2, 1, 1)`: base threshold `2`, exact quadratic
coefficient `28 / 13`, strict increase for small `h ≠ 0`, and explicit `O(h⁴)` bound. -/
theorem nonvacuity_criticalCoupling_half :
    criticalCouplingBranch (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 0 = 2 ∧
      criticalCouplingQuadCoeff (1 / 2) 1 1 = 28 / 13 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2
        (criticalCouplingBranch (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)) 0 =
        28 / 13 ∧
      0 < criticalCouplingQuadCoeff (1 / 2) 1 1 ∧
      (∀ᶠ h : ℝ in 𝓝[≠] 0, 2 < criticalCouplingBranch
        (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) h) ∧
      (∃ C > 0, ∃ δ > 0, ∀ {h : ℝ}, |h| < δ →
        |criticalCouplingBranch (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) h -
          (2 + (28 / 13 : ℝ) * h ^ 2)| ≤ C * h ^ 4) :=
  nonvacuity_criticalCoupling_of (by norm_num) (by norm_num) (28 / 13)
    (by rw [criticalCouplingQuadCoeff_def]; norm_num) (by norm_num)

end Papers.arxiv_2603_18185

