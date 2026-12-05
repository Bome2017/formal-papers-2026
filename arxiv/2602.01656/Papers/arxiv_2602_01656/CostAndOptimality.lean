module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.ForwardRegularity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cost Functional, Fréchet Derivatives, Convexity, and Optimality for `arxiv-2602.01656`

This module formalizes Sections 2.3–2.5 of Nainggolan, Rabago, and Notsu, *Numerical methods for
diffusion coefficient recovery* (`arXiv:2602.01656v1`), under standard Lean axioms.

## Main results

* `ccbmCost`, `tikhonovCCBM`, `IsTikhonovMinimizer`: modified CCBM misfit `J`, Tikhonov cost
  `J_ρ`, `H¹`-coercivity (`main.tex:680`), Cauchy vanishing characterization, and Problem 2.10 /
  Problem 3.2.
* `ccbmCostDeriv`, `tikhonovReguDeriv`, `tikhonovCCBMDeriv`, `ccbmCostSecondDeriv`,
  `tikhonovCCBMSecondDeriv`, `hasFDerivAt_ccbmCost`, `hasFDerivAt_tikhonovRegu`,
  `hasFDerivAt_tikhonovCCBM`, `hasFDerivAt_fderiv_tikhonovCCBM`: first and second Fréchet
  derivatives of `J`, `R_ρ`, and `J_ρ` on `{α | IsPosCoeff Ω α}`.
* `proposition_2_11_lipschitz_tikhonov`, `lipschitzOnWith_tikhonovCCBM`: **Proposition 2.11**
  (`prop:Lipschitz_Tikhonov`), Lipschitz continuity of `J_ρ` on `𝒦 ⊆ 𝒜̄`.
* `proposition_2_12_lipschitz_first_derivative`, `norm_tikhonovCCBMDeriv_sub_le`:
  **Proposition 2.12** (`prop:Lipschitz_first_derivative`), Lipschitz continuity of `J_ρ'`.
* `strictConvexityThreshold`, `tikhonovCCBM_secondDeriv_coercive`,
  `proposition_2_13_strict_convexity`: **Proposition 2.13** (`prop:strict_convexity`), uniform
  `L^∞`-coercivity of `J_ρ''`, strong convexity, and strict convexity of `J_ρ` on `𝒦`.
* `ccbmCostDeriv_eq_adjoint_diffusionRealForm`, `tikhonovCCBMDeriv_eq_adjoint_integral`,
  `exists_isTikhonovMinimizer`, `tikhonovMinimizer_continuous_dependence`,
  `theorem_2_15_optimality_condition`: **Theorem 2.15** (`thm:optimality_condition`), proving
  existence, uniqueness, adjoint variational inequality (`eq:variational_inequality`), and
  continuous dependence of the unique minimizer on `(Q, f, g)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### 1. Modified CCBM Cost, Tikhonov Functional, Coercivity, and Problem 2.10 -/

section CostAndTikhonov

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c) (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)

/-- Modified CCBM cost functional `J(α) := (1/2)(w₀ ‖u_i(α)‖_{0,Ω}² + w₁ ‖∇u_i(α)‖_{0,Ω}²)`
(`eq:modified_CCBM_cost_functional`, `main.tex:664-671`). -/
def ccbmCost (w₀ w₁ : ℝ) (α : LInftyDomain Ω) : ℝ :=
  modifiedCCBMFunctional w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α)

/-- Definitional formula for `ccbmCost`. -/
theorem ccbmCost_def (w₀ w₁ : ℝ) (α : LInftyDomain Ω) :
    ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α =
      modifiedCCBMFunctional w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α) := by rw [ccbmCost]

/-- Tikhonov-regularized modified CCBM functional `J_ρ(α) := J(α) + R_ρ(α)`
(`eq:Tikhonov_regularization`, `main.tex:649`; `eq:Tikhonov_CCBM`, `main.tex:1052-1060`). -/
def tikhonovCCBM (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) : ℝ :=
  ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α +
    tikhonovRegu (volume_lt_top_of_isBoundedLipschitzDomain hΩ) ρ α

/-- Definitional formula for `tikhonovCCBM`. -/
theorem tikhonovCCBM_def (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) :
    tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α =
      ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α +
        tikhonovRegu (volume_lt_top_of_isBoundedLipschitzDomain hΩ) ρ α := by rw [tikhonovCCBM]

/-- Expanded norm-squared formula for `tikhonovCCBM`. -/
theorem tikhonovCCBM_eq (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) :
    tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α =
      (1 / 2 : ℝ) * (w₀ * ‖TauCeti.W1p.value (forwardMap hd hΩ hCoeff Q f g α).im‖ ^ 2 +
          w₁ * ‖TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α).im‖ ^ 2) +
        (1 / 2 : ℝ) * ρ *
          ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α‖ ^ 2 := by
  rw [tikhonovCCBM_def, ccbmCost_def, modifiedCCBMFunctional_def, tikhonovRegu_def]

/-- `H¹`-coercivity of `J` (`main.tex:680`): `(min w₀ w₁ / 2) * ‖(F α).im‖_{1,Ω}² ≤ J(α)`. -/
theorem ccbmCost_ge_min_mul_norm_sq (w₀ w₁ : ℝ) (α : LInftyDomain Ω) :
    (min w₀ w₁ / 2) * ‖(forwardMap hd hΩ hCoeff Q f g α).im‖ ^ 2 ≤
      ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α := by
  rw [ccbmCost_def]; exact modifiedCCBMFunctional_ge_min_mul_norm_sq _

/-- Nonnegativity of `ccbmCost` for `w₀, w₁ ≥ 0`. -/
theorem ccbmCost_nonneg {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (α : LInftyDomain Ω) :
    0 ≤ ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α := by
  rw [ccbmCost_def]; exact modifiedCCBMFunctional_nonneg hw₀ hw₁ _

/-- For `w₀, w₁ > 0`, `J(α) = 0` iff `(F α).im = 0`. -/
theorem ccbmCost_eq_zero_iff {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (α : LInftyDomain Ω) :
    ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α = 0 ↔ (forwardMap hd hΩ hCoeff Q f g α).im = 0 := by
  rw [ccbmCost_def]; exact modifiedCCBMFunctional_eq_zero_iff hw₀ hw₁ _

/-- For `w₀, w₁ > 0` and uniformly positive `α`, `J(α) = 0` iff `Re(F α)` solves Problem 1.1. -/
theorem ccbmCost_eq_zero_iff_isCauchySolution {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α = 0 ↔
      IsCauchySolution hd hΩ b c α Q f g (forwardMap hd hΩ hCoeff Q f g α).re := by
  rw [ccbmCost_eq_zero_iff hd hΩ hCoeff Q f g hw₀ hw₁ α,
    isCauchySolution_iff_forwardMap_im_eq_zero hd hΩ hCoeff hα]
  simp only [true_and]

/-- Regularization lower bound `(ρ / 2) ‖α‖_{0,Ω}² ≤ J_ρ(α)` for `w₀, w₁ ≥ 0`
(`main.tex:1145`). -/
theorem tikhonovCCBM_ge_half_mul_l2_sq {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (ρ : ℝ) (α : LInftyDomain Ω) :
    (ρ / 2) * ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α‖ ^ 2 ≤
      tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α := by
  rw [tikhonovCCBM_def, tikhonovRegu_def]
  have hJ := ccbmCost_nonneg hd hΩ hCoeff Q f g hw₀ hw₁ α
  linarith [show (1 / 2 : ℝ) * ρ *
      ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α‖ ^ 2 =
    (ρ / 2) * ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α‖ ^ 2 by ring]

/-- Nonnegativity of `tikhonovCCBM` for `w₀, w₁, ρ ≥ 0`. -/
theorem tikhonovCCBM_nonneg {w₀ w₁ ρ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hρ : 0 ≤ ρ)
    (α : LInftyDomain Ω) : 0 ≤ tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α :=
  le_trans (by positivity) (tikhonovCCBM_ge_half_mul_l2_sq hd hΩ hCoeff Q f g hw₀ hw₁ ρ α)

/-- **Problem 2.10 (`prob:minimization_problem`) & Problem 3.2 (`prob:regularized_inverse`)**:
`α_ρ ∈ K` minimizes `J_ρ` over `K`. -/
@[expose] def IsTikhonovMinimizer (w₀ w₁ ρ : ℝ) (K : Set (LInftyDomain Ω))
    (α_ρ : LInftyDomain Ω) : Prop :=
  α_ρ ∈ K ∧ ∀ α ∈ K,
    tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ ≤ tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α

/-- Membership-and-`IsMinOn` characterization of `IsTikhonovMinimizer`. -/
theorem isTikhonovMinimizer_iff (w₀ w₁ ρ : ℝ) (K : Set (LInftyDomain Ω))
    (α_ρ : LInftyDomain Ω) :
    IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ ↔
      α_ρ ∈ K ∧ IsMinOn (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) K α_ρ := Iff.rfl

end CostAndTikhonov

/-! ### 2. First and Second Fréchet Derivatives of `J`, `R_ρ`, and `J_ρ` -/

section DerivativeHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private def imValueL (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ComplexH1 Ω →L[ℝ] L2Domain Ω :=
  TauCeti.W1p.valueL.comp TauCeti.W12Complex.imL

private def imGradL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexH1 Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.W1p.gradientL.comp TauCeti.W12Complex.imL

private lemma imValueL_apply (u : ComplexH1 Ω) : imValueL Ω u = TauCeti.W1p.value u.im := by
  simp only [imValueL, ContinuousLinearMap.comp_apply, TauCeti.W12Complex.imL_apply,
    TauCeti.W1p.valueL_apply]

private lemma imGradL_apply (u : ComplexH1 Ω) : imGradL Ω u = TauCeti.W1p.gradient u.im := by
  simp only [imGradL, ContinuousLinearMap.comp_apply, TauCeti.W12Complex.imL_apply,
    TauCeti.W1p.gradientL_apply]

private lemma norm_im_le_norm (u : ComplexH1 Ω) : ‖u.im‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [TauCeti.W12Complex.norm_sq_eq]; linarith [sq_nonneg ‖u.re‖])
    (norm_nonneg u)

private lemma norm_value_im_le (u : ComplexH1 Ω) : ‖TauCeti.W1p.value u.im‖ ≤ ‖u‖ :=
  (TauCeti.W1p.norm_value_le u.im).trans (norm_im_le_norm u)

private lemma norm_gradient_im_le (u : ComplexH1 Ω) : ‖TauCeti.W1p.gradient u.im‖ ≤ ‖u‖ :=
  (TauCeti.W1p.norm_gradient_le u.im).trans (norm_im_le_norm u)

private lemma norm_value_im_sub_le (u₁ u₂ : ComplexH1 Ω) :
    ‖TauCeti.W1p.value u₁.im - TauCeti.W1p.value u₂.im‖ ≤ ‖u₁ - u₂‖ := by
  simpa only [← imValueL_apply, ← map_sub] using norm_value_im_le (u₁ - u₂)

private lemma norm_gradient_im_sub_le (u₁ u₂ : ComplexH1 Ω) :
    ‖TauCeti.W1p.gradient u₁.im - TauCeti.W1p.gradient u₂.im‖ ≤ ‖u₁ - u₂‖ := by
  simpa only [← imGradL_apply, ← map_sub] using norm_gradient_im_le (u₁ - u₂)

private def realInnerBL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : H ↦ ⟪x, y⟫_ℝ)
      inner_add_left (fun c x y ↦ real_inner_smul_left x y c)
      inner_add_right (fun c x y ↦ real_inner_smul_right x y c))
    1 fun x y ↦ by
      simpa only [LinearMap.mk₂_apply, one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm x y

private lemma realInnerBL_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : realInnerBL x y = ⟪x, y⟫_ℝ :=
  LinearMap.mkContinuous₂_apply _ _ _ _

private lemma hasFDerivAt_half_norm_sq_comp {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : E → H} {g' : E →L[ℝ] H} {x : E} (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖g y‖ ^ 2) ((realInnerBL (g x)).comp g') x := by
  have hfun : (fun y ↦ (1 / 2 : ℝ) * ‖g y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ⟪g y, g y⟫_ℝ := by
    funext y; rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  convert (hg.inner ℝ hg).const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
    realInnerBL_apply, fderivInnerCLM_apply, smul_eq_mul, real_inner_comm (g x) (g' v)]
  ring

private lemma hasFDerivAt_inner_comp_clm {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : E → H} {g' : E →L[ℝ] H} {D : E → (E →L[ℝ] H)} {D' : E →L[ℝ] (E →L[ℝ] H)} {x : E}
    (hg : HasFDerivAt g g' x) (hD : HasFDerivAt D D' x) :
    HasFDerivAt (fun y ↦ (realInnerBL (g y)).comp (D y))
      (realInnerBL.bilinearComp g' (D x) +
        (ContinuousLinearMap.compL ℝ E H ℝ (realInnerBL (g x))).comp D') x := by
  let B : H →L[ℝ] (E →L[ℝ] H) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E H ℝ).comp realInnerBL
  have h := B.hasFDerivAt_of_bilinear hg hD
  have hder : ContinuousLinearMap.precompR E B (g x) D' +
      ContinuousLinearMap.precompL E B g' (D x) =
      realInnerBL.bilinearComp g' (D x) +
        (ContinuousLinearMap.compL ℝ E H ℝ (realInnerBL (g x))).comp D' := by
    ext β₁ β₂
    simp only [B, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply, realInnerBL_apply]
    ring
  rw [hder] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    ext β
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply])

/-- First Fréchet derivative `R_ρ'(α) ∈ 𝓑(L^∞(Ω), ℝ)` (`main.tex:837`). -/
def tikhonovReguDeriv (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ρ : ℝ) (α : LInftyDomain Ω) : LInftyDomain Ω →L[ℝ] ℝ :=
  ρ • ((realInnerBL (lInftyToL2L hfin α)).comp (lInftyToL2L hfin))

/-- Evaluation formula for `tikhonovReguDeriv` (`eq:first_derivative_Tikhonov_forms`). -/
@[simp]
theorem tikhonovReguDeriv_apply (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ρ : ℝ) (α β : LInftyDomain Ω) :
    tikhonovReguDeriv hfin ρ α β = ρ * ⟪lInftyToL2L hfin α, lInftyToL2L hfin β⟫_ℝ := by
  simp only [tikhonovReguDeriv, smul_apply, ContinuousLinearMap.comp_apply,
    realInnerBL_apply, smul_eq_mul]

/-- Fréchet differentiability of `tikhonovRegu` everywhere on `L^∞(Ω)`. -/
theorem hasFDerivAt_tikhonovRegu (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (ρ : ℝ) (α : LInftyDomain Ω) :
    HasFDerivAt (tikhonovRegu hfin ρ) (tikhonovReguDeriv hfin ρ α) α := by
  have hfun : tikhonovRegu hfin ρ = fun γ ↦ ρ * ((1 / 2 : ℝ) * ‖lInftyToL2L hfin γ‖ ^ 2) := by
    funext γ; rw [tikhonovRegu_def]; ring
  rw [hfun]; exact (hasFDerivAt_half_norm_sq_comp (lInftyToL2L hfin).hasFDerivAt).const_mul ρ

end DerivativeHelpers

section Derivatives

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c) (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)

/-- First Fréchet derivative `J'(α) ∈ 𝓑(L^∞(Ω), ℝ)` (`main.tex:831-834`). -/
def ccbmCostDeriv (w₀ w₁ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) :
    LInftyDomain Ω →L[ℝ] ℝ :=
  w₀ • ((realInnerBL (imValueL Ω (forwardMap hd hΩ hCoeff Q f g α))).comp
      ((imValueL Ω).comp (forwardDeriv hd hΩ hCoeff Q f g α hα))) +
  w₁ • ((realInnerBL (imGradL Ω (forwardMap hd hΩ hCoeff Q f g α))).comp
      ((imGradL Ω).comp (forwardDeriv hd hΩ hCoeff Q f g α hα)))

/-- Evaluation formula for `ccbmCostDeriv` (`eq:first_derivative_Tikhonov_forms`). -/
@[simp]
theorem ccbmCostDeriv_apply (w₀ w₁ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α)
    (β : LInftyDomain Ω) :
    ccbmCostDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα β =
      w₀ * ⟪TauCeti.W1p.value (forwardMap hd hΩ hCoeff Q f g α).im,
          TauCeti.W1p.value (forwardDeriv hd hΩ hCoeff Q f g α hα β).im⟫_ℝ +
      w₁ * ⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α).im,
          TauCeti.W1p.gradient (forwardDeriv hd hΩ hCoeff Q f g α hα β).im⟫_ℝ := by
  simp only [ccbmCostDeriv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    realInnerBL_apply, smul_eq_mul, imValueL_apply, imGradL_apply]

/-- First Fréchet derivative `J_ρ'(α) = J'(α) + R_ρ'(α)` (`main.tex:826-827`). -/
def tikhonovCCBMDeriv (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) :
    LInftyDomain Ω →L[ℝ] ℝ :=
  ccbmCostDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα +
    tikhonovReguDeriv (volume_lt_top_of_isBoundedLipschitzDomain hΩ) ρ α

/-- Evaluation formula for `tikhonovCCBMDeriv`. -/
@[simp]
theorem tikhonovCCBMDeriv_apply (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α)
    (β : LInftyDomain Ω) :
    tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β =
      ccbmCostDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα β +
        tikhonovReguDeriv (volume_lt_top_of_isBoundedLipschitzDomain hΩ) ρ α β := by
  rw [tikhonovCCBMDeriv]; rfl

/-- Fréchet differentiability of `ccbmCost` at every uniformly positive `α`. -/
theorem hasFDerivAt_ccbmCost (w₀ w₁ : ℝ) {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    HasFDerivAt (ccbmCost hd hΩ hCoeff Q f g w₀ w₁)
      (ccbmCostDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα) α := by
  have hF := hasFDerivAt_forwardMap hd hΩ hCoeff Q f g hα
  have hfun : ccbmCost hd hΩ hCoeff Q f g w₀ w₁ = fun γ ↦
      w₀ * ((1 / 2 : ℝ) * ‖imValueL Ω (forwardMap hd hΩ hCoeff Q f g γ)‖ ^ 2) +
      w₁ * ((1 / 2 : ℝ) * ‖imGradL Ω (forwardMap hd hΩ hCoeff Q f g γ)‖ ^ 2) := by
    funext γ; rw [ccbmCost_def, modifiedCCBMFunctional_def, imValueL_apply, imGradL_apply]; ring
  rw [hfun]
  exact ((hasFDerivAt_half_norm_sq_comp ((imValueL Ω).hasFDerivAt.comp α hF)).const_mul w₀).add
    ((hasFDerivAt_half_norm_sq_comp ((imGradL Ω).hasFDerivAt.comp α hF)).const_mul w₁)

/-- Fréchet differentiability of `tikhonovCCBM` at every uniformly positive `α`. -/
theorem hasFDerivAt_tikhonovCCBM (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    HasFDerivAt (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ)
      (tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα) α := by
  have hfun : tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ = fun γ ↦
      ccbmCost hd hΩ hCoeff Q f g w₀ w₁ γ +
        tikhonovRegu (volume_lt_top_of_isBoundedLipschitzDomain hΩ) ρ γ := by
    funext γ; exact tikhonovCCBM_def hd hΩ hCoeff Q f g w₀ w₁ ρ γ
  rw [hfun]
  exact (hasFDerivAt_ccbmCost hd hΩ hCoeff Q f g w₀ w₁ hα).add
    (hasFDerivAt_tikhonovRegu (volume_lt_top_of_isBoundedLipschitzDomain hΩ) ρ α)

/-- Continuity of `tikhonovCCBM` at every uniformly positive `α`. -/
theorem continuousAt_tikhonovCCBM (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    ContinuousAt (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) α :=
  (hasFDerivAt_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ hα).continuousAt

/-- Continuity of `tikhonovCCBM` on `{α | IsPosCoeff Ω α}`. -/
theorem continuousOn_tikhonovCCBM (w₀ w₁ ρ : ℝ) :
    ContinuousOn (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ)
      {α : LInftyDomain Ω | IsPosCoeff Ω α} :=
  fun _ hα ↦ (continuousAt_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ hα).continuousWithinAt

/-- Identification of `fderiv ℝ (tikhonovCCBM ...)` with `tikhonovCCBMDeriv` on the cone. -/
theorem fderiv_tikhonovCCBM_eq (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    fderiv ℝ (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) α =
      tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα :=
  (hasFDerivAt_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ hα).fderiv

/-- Totalized first Fréchet derivative map `α ↦ J_ρ'(α)` (`0` outside `{α | IsPosCoeff Ω α}`). -/
def tikhonovCCBMDerivFun (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) : LInftyDomain Ω →L[ℝ] ℝ := by
  classical
  exact if h : IsPosCoeff Ω α then tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α h else 0

/-- Evaluation of `tikhonovCCBMDerivFun` on the open positive cone. -/
theorem tikhonovCCBMDerivFun_eq_of_isPosCoeff (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω}
    (hα : IsPosCoeff Ω α) :
    tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ α =
      tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα := by
  classical
  rw [tikhonovCCBMDerivFun]; simp only [hα, ↓reduceDIte]

/-- Second Fréchet derivative bilinear form `J''(α)` (`main.tex:843-863`). -/
def ccbmCostSecondDeriv (w₀ w₁ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) :
    LInftyDomain Ω →L[ℝ] LInftyDomain Ω →L[ℝ] ℝ :=
  let u := forwardMap hd hΩ hCoeff Q f g α
  let D := forwardDeriv hd hΩ hCoeff Q f g α hα
  let D₂ := forwardSecondDeriv hd hΩ hCoeff Q f g α hα
  w₀ • (realInnerBL.bilinearComp ((imValueL Ω).comp D) ((imValueL Ω).comp D) +
      (ContinuousLinearMap.compL ℝ (LInftyDomain Ω) (ComplexH1 Ω) ℝ
        ((realInnerBL (imValueL Ω u)).comp (imValueL Ω))).comp D₂) +
  w₁ • (realInnerBL.bilinearComp ((imGradL Ω).comp D) ((imGradL Ω).comp D) +
      (ContinuousLinearMap.compL ℝ (LInftyDomain Ω) (ComplexH1 Ω) ℝ
        ((realInnerBL (imGradL Ω u)).comp (imGradL Ω))).comp D₂)

/-- Evaluation formula for `ccbmCostSecondDeriv`. -/
@[simp]
theorem ccbmCostSecondDeriv_apply (w₀ w₁ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α)
    (β₁ β₂ : LInftyDomain Ω) :
    ccbmCostSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα β₁ β₂ =
      w₀ * (⟪TauCeti.W1p.value (forwardDeriv hd hΩ hCoeff Q f g α hα β₁).im,
          TauCeti.W1p.value (forwardDeriv hd hΩ hCoeff Q f g α hα β₂).im⟫_ℝ +
        ⟪TauCeti.W1p.value (forwardMap hd hΩ hCoeff Q f g α).im,
          TauCeti.W1p.value (forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂).im⟫_ℝ) +
      w₁ * (⟪TauCeti.W1p.gradient (forwardDeriv hd hΩ hCoeff Q f g α hα β₁).im,
          TauCeti.W1p.gradient (forwardDeriv hd hΩ hCoeff Q f g α hα β₂).im⟫_ℝ +
        ⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α).im,
          TauCeti.W1p.gradient (forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂).im⟫_ℝ) := by
  delta ccbmCostSecondDeriv
  dsimp only
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.compL_apply, realInnerBL_apply,
    smul_eq_mul, imValueL_apply, imGradL_apply]

/-- Second Fréchet derivative bilinear form `J_ρ''(α)` (`main.tex:843-863`). -/
def tikhonovCCBMSecondDeriv (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) :
    LInftyDomain Ω →L[ℝ] LInftyDomain Ω →L[ℝ] ℝ :=
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  ccbmCostSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα +
    ρ • realInnerBL.bilinearComp (lInftyToL2L hfin) (lInftyToL2L hfin)

/-- Evaluation formula for `tikhonovCCBMSecondDeriv`. -/
@[simp]
theorem tikhonovCCBMSecondDeriv_apply (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α)
    (β₁ β₂ : LInftyDomain Ω) :
    tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β₁ β₂ =
      ccbmCostSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα β₁ β₂ +
        ρ * ⟪lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β₁,
          lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β₂⟫_ℝ := by
  simp only [tikhonovCCBMSecondDeriv, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, realInnerBL_apply, smul_eq_mul]

/-- Exact diagonal quadratic formula (`eq:second_derivative_Tikhonov`, `main.tex:843-863`). -/
theorem tikhonovCCBMSecondDeriv_diag (w₀ w₁ ρ : ℝ) (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α)
    (β : LInftyDomain Ω) :
    tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β =
      w₀ * (‖TauCeti.W1p.value (forwardDeriv hd hΩ hCoeff Q f g α hα β).im‖ ^ 2 +
          ⟪TauCeti.W1p.value (forwardMap hd hΩ hCoeff Q f g α).im,
            TauCeti.W1p.value (forwardSecondDeriv hd hΩ hCoeff Q f g α hα β β).im⟫_ℝ) +
      w₁ * (‖TauCeti.W1p.gradient (forwardDeriv hd hΩ hCoeff Q f g α hα β).im‖ ^ 2 +
          ⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α).im,
            TauCeti.W1p.gradient (forwardSecondDeriv hd hΩ hCoeff Q f g α hα β β).im⟫_ℝ) +
      ρ * ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β‖ ^ 2 := by
  simp only [tikhonovCCBMSecondDeriv_apply, ccbmCostSecondDeriv_apply, real_inner_self_eq_norm_sq]

/-- Fréchet differentiability of `tikhonovCCBMDerivFun` at every uniformly positive `α`. -/
theorem hasFDerivAt_tikhonovCCBMDerivFun (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω}
    (hα : IsPosCoeff Ω α) :
    HasFDerivAt (tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ)
      (tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα) α := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  have hF := hasFDerivAt_forwardMap hd hΩ hCoeff Q f g hα
  have hDF := hasFDerivAt_forwardDerivFun hd hΩ hCoeff Q f g hα
  have h0 := (hasFDerivAt_inner_comp_clm ((imValueL Ω).hasFDerivAt.comp α hF)
    ((ContinuousLinearMap.compL ℝ (LInftyDomain Ω) (ComplexH1 Ω) (L2Domain Ω)
      (imValueL Ω)).hasFDerivAt.comp α hDF)).const_smul w₀
  have h1 := (hasFDerivAt_inner_comp_clm ((imGradL Ω).hasFDerivAt.comp α hF)
    ((ContinuousLinearMap.compL ℝ (LInftyDomain Ω) (ComplexH1 Ω) _
      (imGradL Ω)).hasFDerivAt.comp α hDF)).const_smul w₁
  have hreg : HasFDerivAt (tikhonovReguDeriv hfin ρ)
      (ρ • realInnerBL.bilinearComp (lInftyToL2L hfin) (lInftyToL2L hfin)) α := by
    convert (ρ • realInnerBL.bilinearComp (lInftyToL2L hfin) (lInftyToL2L hfin)).hasFDerivAt
      (x := α) using 1
    funext γ; ext β
    simp only [tikhonovReguDeriv_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
      realInnerBL_apply, smul_eq_mul]
  have heq : tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ =ᶠ[𝓝 α] fun γ ↦
      (w₀ • ((realInnerBL (imValueL Ω (forwardMap hd hΩ hCoeff Q f g γ))).comp
          ((imValueL Ω).comp (forwardDerivFun hd hΩ hCoeff Q f g γ))) +
       w₁ • ((realInnerBL (imGradL Ω (forwardMap hd hΩ hCoeff Q f g γ))).comp
          ((imGradL Ω).comp (forwardDerivFun hd hΩ hCoeff Q f g γ)))) +
      tikhonovReguDeriv hfin ρ γ := by
    filter_upwards [(isOpen_setOf_isPosCoeff Ω).mem_nhds hα] with γ hγ
    rw [tikhonovCCBMDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g w₀ w₁ ρ hγ,
      forwardDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g hγ]; rfl
  convert ((h0.add h1).add hreg).congr_of_eventuallyEq heq using 1
  ext β₁ β₂
  simp only [tikhonovCCBMSecondDeriv_apply, ccbmCostSecondDeriv_apply, add_apply, smul_apply,
    Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.compL_apply, realInnerBL_apply, smul_eq_mul,
    forwardDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g hα, imValueL_apply, imGradL_apply]

/-- Twice Fréchet differentiability of `tikhonovCCBM` at every uniformly positive `α`. -/
theorem hasFDerivAt_fderiv_tikhonovCCBM (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω}
    (hα : IsPosCoeff Ω α) :
    HasFDerivAt (fderiv ℝ (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ))
      (tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα) α := by
  have heq : fderiv ℝ (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) =ᶠ[𝓝 α]
      tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ := by
    filter_upwards [(isOpen_setOf_isPosCoeff Ω).mem_nhds hα] with β hβ
    rw [fderiv_tikhonovCCBM_eq hd hΩ hCoeff Q f g w₀ w₁ ρ hβ,
      tikhonovCCBMDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g w₀ w₁ ρ hβ]
  exact (hasFDerivAt_tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ hα).congr_of_eventuallyEq heq

end Derivatives

/-! ### 3. Propositions 2.11 & 2.12: Lipschitz Continuity of `J_ρ` and `J_ρ'` -/

section InnerAlgebra

private lemma sq_norm_sub_sq_norm_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ ψ : H) : ‖φ‖ ^ 2 - ‖ψ‖ ^ 2 = ⟪φ + ψ, φ - ψ⟫_ℝ := by
  rw [inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ψ φ]; ring

private lemma abs_sq_norm_sub_sq_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ ψ : H) : |‖φ‖ ^ 2 - ‖ψ‖ ^ 2| ≤ ‖φ + ψ‖ * ‖φ - ψ‖ := by
  rw [sq_norm_sub_sq_norm_eq_inner]; exact abs_real_inner_le_norm (φ + ψ) (φ - ψ)

private lemma abs_inner_sub_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₁ y₁ x₂ y₂ : H) :
    |⟪x₁, y₁⟫_ℝ - ⟪x₂, y₂⟫_ℝ| ≤ ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ := by
  rw [show ⟪x₁, y₁⟫_ℝ - ⟪x₂, y₂⟫_ℝ = ⟪x₁ - x₂, y₁⟫_ℝ + ⟪x₂, y₁ - y₂⟫_ℝ by
    rw [inner_sub_left, inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))

private lemma abs_lincomb_le {w₀ w₁ x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |w₀ * x + w₁ * y| ≤ (|w₀| + |w₁|) * B :=
  ((abs_add_le (w₀ * x) (w₁ * y)).trans_eq (by rw [abs_mul, abs_mul])).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg w₀))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg w₁))).trans_eq (by ring))

private lemma abs_modifiedCCBM_sub_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w₀ w₁ : ℝ) (u₁ u₂ : ComplexH1 Ω) :
    |modifiedCCBMFunctional w₀ w₁ u₁ - modifiedCCBMFunctional w₀ w₁ u₂| ≤
      (1 / 2 : ℝ) * (|w₀| + |w₁|) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  rw [modifiedCCBMFunctional_def, modifiedCCBMFunctional_def]
  have hval : |‖TauCeti.W1p.value u₁.im‖ ^ 2 - ‖TauCeti.W1p.value u₂.im‖ ^ 2| ≤
      (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ :=
    (abs_sq_norm_sub_sq_norm_le _ _).trans (mul_le_mul
      ((norm_add_le _ _).trans (add_le_add (norm_value_im_le u₁) (norm_value_im_le u₂)))
      (norm_value_im_sub_le u₁ u₂) (norm_nonneg _) (by positivity))
  have hgrad : |‖TauCeti.W1p.gradient u₁.im‖ ^ 2 - ‖TauCeti.W1p.gradient u₂.im‖ ^ 2| ≤
      (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ :=
    (abs_sq_norm_sub_sq_norm_le _ _).trans (mul_le_mul
      ((norm_add_le _ _).trans (add_le_add (norm_gradient_im_le u₁) (norm_gradient_im_le u₂)))
      (norm_gradient_im_sub_le u₁ u₂) (norm_nonneg _) (by positivity))
  rw [show (1 / 2 : ℝ) * (w₀ * ‖TauCeti.W1p.value u₁.im‖ ^ 2 +
        w₁ * ‖TauCeti.W1p.gradient u₁.im‖ ^ 2) -
      (1 / 2 : ℝ) * (w₀ * ‖TauCeti.W1p.value u₂.im‖ ^ 2 +
        w₁ * ‖TauCeti.W1p.gradient u₂.im‖ ^ 2) =
      (1 / 2 : ℝ) * (w₀ * (‖TauCeti.W1p.value u₁.im‖ ^ 2 - ‖TauCeti.W1p.value u₂.im‖ ^ 2) +
        w₁ * (‖TauCeti.W1p.gradient u₁.im‖ ^ 2 - ‖TauCeti.W1p.gradient u₂.im‖ ^ 2)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_lincomb_le (w₀ := w₀) (w₁ := w₁) hval hgrad
  linarith [mul_le_mul_of_nonneg_left htri (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end InnerAlgebra

section LipschitzProperties

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c) (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)

/-- Quantitative Lipschitz estimate for `ccbmCost` on `{α | αMin ≤ α a.e.}`. -/
theorem abs_ccbmCost_sub_le (w₀ w₁ : ℝ) {α₁ α₂ : LInftyDomain Ω}
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₂ x) :
    |ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α₁ - ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α₂| ≤
      ((|w₀| + |w₁|) * (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 3)) * ‖α₁ - α₂‖ := by
  rw [ccbmCost_def, ccbmCost_def]
  set M : ℝ := ‖Q‖ + ‖f‖ + ‖g‖
  have hαMin : 0 < αMin := hCoeff.1
  have hsum : ‖forwardMap hd hΩ hCoeff Q f g α₁‖ + ‖forwardMap hd hΩ hCoeff Q f g α₂‖ ≤
      2 * (M / αMin) := by
    have h := add_le_add (norm_forwardMap_le hd hΩ hCoeff Q f g hα₁)
      (norm_forwardMap_le hd hΩ hCoeff Q f g hα₂)
    linarith [show (1 / αMin) * M + (1 / αMin) * M = 2 * (M / αMin) by ring]
  calc
    |modifiedCCBMFunctional w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α₁) -
        modifiedCCBMFunctional w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α₂)|
      ≤ (1 / 2 : ℝ) * (|w₀| + |w₁|) *
          (‖forwardMap hd hΩ hCoeff Q f g α₁‖ + ‖forwardMap hd hΩ hCoeff Q f g α₂‖) *
          ‖forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂‖ :=
        abs_modifiedCCBM_sub_le w₀ w₁ _ _
    _ ≤ (1 / 2 : ℝ) * (|w₀| + |w₁|) * (2 * (M / αMin)) *
          ((Real.sqrt 2 * M / αMin ^ 2) * ‖α₁ - α₂‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
          (norm_forwardMap_sub_le hd hΩ hCoeff Q f g hα₁ hα₂) (norm_nonneg _) (by positivity)
    _ = ((|w₀| + |w₁|) * (Real.sqrt 2 * M ^ 2 / αMin ^ 3)) * ‖α₁ - α₂‖ := by ring

/-- Quantitative Lipschitz estimate for `tikhonovCCBM` on `admissibleClosure Ω αMin αMax`. -/
theorem abs_tikhonovCCBM_sub_le {αMax : ℝ} (hαMax : αMin < αMax) (w₀ w₁ ρ : ℝ)
    {α₁ α₂ : LInftyDomain Ω}
    (h₁ : α₁ ∈ admissibleClosure Ω αMin αMax) (h₂ : α₂ ∈ admissibleClosure Ω αMin αMax) :
    |tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₂| ≤
      ((|w₀| + |w₁|) * (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 3) +
        |ρ| * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal *
          max |αMin| |αMax|) * ‖α₁ - α₂‖ := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  set V : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hJ := abs_ccbmCost_sub_le hd hΩ hCoeff Q f g w₀ w₁
    (ae_ge_of_mem_admissibleClosure h₁) (ae_ge_of_mem_admissibleClosure h₂)
  have hR : |tikhonovRegu hfin ρ α₁ - tikhonovRegu hfin ρ α₂| ≤
      (|ρ| * V * max |αMin| |αMax|) * ‖α₁ - α₂‖ := by
    rw [tikhonovRegu_def, tikhonovRegu_def,
      show (1 / 2 : ℝ) * ρ * ‖lInftyToL2L hfin α₁‖ ^ 2 -
          (1 / 2 : ℝ) * ρ * ‖lInftyToL2L hfin α₂‖ ^ 2 =
        (1 / 2 : ℝ) * ρ * (‖lInftyToL2L hfin α₁‖ ^ 2 - ‖lInftyToL2L hfin α₂‖ ^ 2) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd : ‖lInftyToL2L hfin α₁ + lInftyToL2L hfin α₂‖ ≤
        2 * Real.sqrt V * max |αMin| |αMax| := by
      have hn₁ := (norm_lInftyToL2L_le hfin α₁).trans
        (mul_le_mul_of_nonneg_left (norm_le_of_mem_admissibleClosure Ω hαMax hfin h₁)
          (Real.sqrt_nonneg _))
      have hn₂ := (norm_lInftyToL2L_le hfin α₂).trans
        (mul_le_mul_of_nonneg_left (norm_le_of_mem_admissibleClosure Ω hαMax hfin h₂)
          (Real.sqrt_nonneg _))
      exact (norm_add_le _ _).trans (by linarith)
    have hsub : ‖lInftyToL2L hfin α₁ - lInftyToL2L hfin α₂‖ ≤ Real.sqrt V * ‖α₁ - α₂‖ := by
      rw [← map_sub]; exact norm_lInftyToL2L_le hfin (α₁ - α₂)
    have hmax0 : 0 ≤ max |αMin| |αMax| := le_max_of_le_left (abs_nonneg αMin)
    have hmul : |‖lInftyToL2L hfin α₁‖ ^ 2 - ‖lInftyToL2L hfin α₂‖ ^ 2| ≤
        (2 * V * max |αMin| |αMax|) * ‖α₁ - α₂‖ :=
      ((abs_sq_norm_sub_sq_norm_le (lInftyToL2L hfin α₁) (lInftyToL2L hfin α₂)).trans
        (mul_le_mul hadd hsub (norm_nonneg _) (by positivity))).trans_eq (by
          rw [show (2 * Real.sqrt V * max |αMin| |αMax|) * (Real.sqrt V * ‖α₁ - α₂‖) =
            (2 * (Real.sqrt V * Real.sqrt V) * max |αMin| |αMax|) * ‖α₁ - α₂‖ by ring,
            Real.mul_self_sqrt ENNReal.toReal_nonneg])
    linarith [mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (1 / 2) * |ρ|)]
  rw [tikhonovCCBM_def, tikhonovCCBM_def,
    show (ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α₁ + tikhonovRegu hfin ρ α₁) -
        (ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α₂ + tikhonovRegu hfin ρ α₂) =
      (ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α₁ - ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α₂) +
      (tikhonovRegu hfin ρ α₁ - tikhonovRegu hfin ρ α₂) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Proposition 2.11 (`prop:Lipschitz_Tikhonov`, `main.tex:715-764`)**:
for any subset `K ⊆ 𝒜̄` (`αMin < αMax`), `J_ρ` is Lipschitz continuous on `K`. -/
theorem proposition_2_11_lipschitz_tikhonov {αMax : ℝ} (hαMax : αMin < αMax) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : K ⊆ admissibleClosure Ω αMin αMax) :
    ∃ L : ℝ, 0 < L ∧ ∀ α₁ ∈ K, ∀ α₂ ∈ K,
      |tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₂| ≤ L * ‖α₁ - α₂‖ := by
  have hαMin : 0 < αMin := hCoeff.1
  have hmax0 : 0 ≤ max |αMin| |αMax| := le_max_of_le_left (abs_nonneg αMin)
  set L₀ : ℝ := (|w₀| + |w₁|) * (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 3) +
    |ρ| * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * max |αMin| |αMax|
  exact ⟨L₀ + 1, by positivity, fun α₁ h₁ α₂ h₂ ↦
    (abs_tikhonovCCBM_sub_le hd hΩ hCoeff Q f g hαMax w₀ w₁ ρ (hK h₁) (hK h₂)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

/-- Metric `LipschitzOnWith` formulation of Proposition 2.11. -/
theorem lipschitzOnWith_tikhonovCCBM {αMax : ℝ} (hαMax : αMin < αMax) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : K ⊆ admissibleClosure Ω αMin αMax) :
    ∃ L : ℝ≥0, 0 < L ∧ LipschitzOnWith L (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) K := by
  obtain ⟨L, hLpos, hL⟩ :=
    proposition_2_11_lipschitz_tikhonov hd hΩ hCoeff Q f g hαMax w₀ w₁ ρ hK
  let L' : ℝ≥0 := ⟨L, hLpos.le⟩
  refine ⟨L', NNReal.coe_pos.mp hLpos, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro α₁ h₁ α₂ h₂
  rw [Real.dist_eq, dist_eq_norm]
  exact hL _ h₁ _ h₂

/-- Quantitative directional Lipschitz bound for `tikhonovCCBMDeriv` on `{α | αMin ≤ α a.e.}`. -/
theorem abs_tikhonovCCBMDeriv_sub_apply_le (w₀ w₁ ρ : ℝ) {α₁ α₂ : LInftyDomain Ω}
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₂ x)
    (β : LInftyDomain Ω) :
    |tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ ⟨αMin, hCoeff.1, hα₁⟩ β -
        tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ ⟨αMin, hCoeff.1, hα₂⟩ β| ≤
      ((|w₀| + |w₁|) * (6 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) +
        |ρ| * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal) * ‖α₁ - α₂‖ * ‖β‖ := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  set V : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
  set M : ℝ := ‖Q‖ + ‖f‖ + ‖g‖
  have hαMin : 0 < αMin := hCoeff.1
  set u₁ := forwardMap hd hΩ hCoeff Q f g α₁
  set u₂ := forwardMap hd hΩ hCoeff Q f g α₂
  set u'₁ := forwardDeriv hd hΩ hCoeff Q f g α₁ ⟨αMin, hCoeff.1, hα₁⟩ β
  set u'₂ := forwardDeriv hd hΩ hCoeff Q f g α₂ ⟨αMin, hCoeff.1, hα₂⟩ β
  have hu₂ : ‖u₂‖ ≤ M / αMin := by
    simpa only [one_div_mul_eq_div] using norm_forwardMap_le hd hΩ hCoeff Q f g hα₂
  have hprod : ‖u₁ - u₂‖ * ‖u'₁‖ + ‖u₂‖ * ‖u'₁ - u'₂‖ ≤
      (6 * M ^ 2 / αMin ^ 4) * ‖α₁ - α₂‖ * ‖β‖ := by
    have h1 : ‖u₁ - u₂‖ * ‖u'₁‖ ≤
        ((Real.sqrt 2 * M / αMin ^ 2) * ‖α₁ - α₂‖) * ((Real.sqrt 2 * M / αMin ^ 2) * ‖β‖) :=
      mul_le_mul (norm_forwardMap_sub_le hd hΩ hCoeff Q f g hα₁ hα₂)
        (norm_forwardDeriv_apply_le hd hΩ hCoeff Q f g hα₁ β) (norm_nonneg _) (by positivity)
    have h2 : ‖u₂‖ * ‖u'₁ - u'₂‖ ≤
        (M / αMin) * ((4 * M / αMin ^ 3) * ‖α₁ - α₂‖ * ‖β‖) :=
      mul_le_mul hu₂ (norm_forwardDeriv_sub_apply_le hd hΩ hCoeff Q f g hα₁ hα₂ β)
        (norm_nonneg _) (by positivity)
    have ht1 : ((Real.sqrt 2 * M / αMin ^ 2) * ‖α₁ - α₂‖) *
        ((Real.sqrt 2 * M / αMin ^ 2) * ‖β‖) = (2 * M ^ 2 / αMin ^ 4) * ‖α₁ - α₂‖ * ‖β‖ := by
      rw [show ((Real.sqrt 2 * M / αMin ^ 2) * ‖α₁ - α₂‖) *
          ((Real.sqrt 2 * M / αMin ^ 2) * ‖β‖) =
        ((Real.sqrt 2 * Real.sqrt 2) * M ^ 2 / αMin ^ 4) * ‖α₁ - α₂‖ * ‖β‖ by ring,
        Real.mul_self_sqrt (by norm_num)]
    exact (add_le_add h1 h2).trans_eq (by rw [ht1]; ring)
  have hval : |⟪TauCeti.W1p.value u₁.im, TauCeti.W1p.value u'₁.im⟫_ℝ -
      ⟪TauCeti.W1p.value u₂.im, TauCeti.W1p.value u'₂.im⟫_ℝ| ≤
      (6 * M ^ 2 / αMin ^ 4) * ‖α₁ - α₂‖ * ‖β‖ :=
    (abs_inner_sub_inner_le _ _ _ _).trans ((add_le_add
      (mul_le_mul (norm_value_im_sub_le u₁ u₂) (norm_value_im_le u'₁) (norm_nonneg _)
        (norm_nonneg _))
      (mul_le_mul (norm_value_im_le u₂) (norm_value_im_sub_le u'₁ u'₂) (norm_nonneg _)
        (norm_nonneg _))).trans hprod)
  have hgrad : |⟪TauCeti.W1p.gradient u₁.im, TauCeti.W1p.gradient u'₁.im⟫_ℝ -
      ⟪TauCeti.W1p.gradient u₂.im, TauCeti.W1p.gradient u'₂.im⟫_ℝ| ≤
      (6 * M ^ 2 / αMin ^ 4) * ‖α₁ - α₂‖ * ‖β‖ :=
    (abs_inner_sub_inner_le _ _ _ _).trans ((add_le_add
      (mul_le_mul (norm_gradient_im_sub_le u₁ u₂) (norm_gradient_im_le u'₁) (norm_nonneg _)
        (norm_nonneg _))
      (mul_le_mul (norm_gradient_im_le u₂) (norm_gradient_im_sub_le u'₁ u'₂) (norm_nonneg _)
        (norm_nonneg _))).trans hprod)
  have hreg : |tikhonovReguDeriv hfin ρ α₁ β - tikhonovReguDeriv hfin ρ α₂ β| ≤
      |ρ| * V * ‖α₁ - α₂‖ * ‖β‖ := by
    simp only [tikhonovReguDeriv_apply]
    rw [← mul_sub, ← inner_sub_left, ← map_sub, abs_mul]
    have h1 := (abs_real_inner_le_norm (lInftyToL2L hfin (α₁ - α₂)) (lInftyToL2L hfin β)).trans
      (mul_le_mul (norm_lInftyToL2L_le hfin _) (norm_lInftyToL2L_le hfin _)
        (norm_nonneg _) (by positivity))
    have h2 : (Real.sqrt V * ‖α₁ - α₂‖) * (Real.sqrt V * ‖β‖) = V * ‖α₁ - α₂‖ * ‖β‖ := by
      rw [show (Real.sqrt V * ‖α₁ - α₂‖) * (Real.sqrt V * ‖β‖) =
        (Real.sqrt V * Real.sqrt V) * ‖α₁ - α₂‖ * ‖β‖ by ring,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
    linarith [mul_le_mul_of_nonneg_left (h1.trans_eq h2) (abs_nonneg ρ)]
  have hpos₁ : IsPosCoeff Ω α₁ := ⟨αMin, hαMin, hα₁⟩
  have hpos₂ : IsPosCoeff Ω α₂ := ⟨αMin, hαMin, hα₂⟩
  change |tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ hpos₁ β -
      tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ hpos₂ β| ≤ _
  rw [tikhonovCCBMDeriv_apply, tikhonovCCBMDeriv_apply, ccbmCostDeriv_apply, ccbmCostDeriv_apply]
  set a₁ := ⟪TauCeti.W1p.value u₁.im, TauCeti.W1p.value u'₁.im⟫_ℝ
  set a₂ := ⟪TauCeti.W1p.value u₂.im, TauCeti.W1p.value u'₂.im⟫_ℝ
  set b₁ := ⟪TauCeti.W1p.gradient u₁.im, TauCeti.W1p.gradient u'₁.im⟫_ℝ
  set b₂ := ⟪TauCeti.W1p.gradient u₂.im, TauCeti.W1p.gradient u'₂.im⟫_ℝ
  change |(w₀ * a₁ + w₁ * b₁ + tikhonovReguDeriv hfin ρ α₁ β) -
      (w₀ * a₂ + w₁ * b₂ + tikhonovReguDeriv hfin ρ α₂ β)| ≤ _
  rw [show (w₀ * a₁ + w₁ * b₁ + tikhonovReguDeriv hfin ρ α₁ β) -
      (w₀ * a₂ + w₁ * b₂ + tikhonovReguDeriv hfin ρ α₂ β) =
      (w₀ * (a₁ - a₂) + w₁ * (b₁ - b₂)) +
      (tikhonovReguDeriv hfin ρ α₁ β - tikhonovReguDeriv hfin ρ α₂ β) by ring]
  have hcost := abs_lincomb_le (w₀ := w₀) (w₁ := w₁) hval hgrad
  have htri := (abs_add_le (w₀ * (a₁ - a₂) + w₁ * (b₁ - b₂))
    (tikhonovReguDeriv hfin ρ α₁ β - tikhonovReguDeriv hfin ρ α₂ β)).trans (add_le_add hcost hreg)
  linarith

/-- Operator-norm Lipschitz bound for `tikhonovCCBMDeriv` on `{α | αMin ≤ α a.e.}`. -/
theorem norm_tikhonovCCBMDeriv_sub_le (w₀ w₁ ρ : ℝ) {α₁ α₂ : LInftyDomain Ω}
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₂ x) :
    ‖tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ ⟨αMin, hCoeff.1, hα₁⟩ -
        tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ ⟨αMin, hCoeff.1, hα₂⟩‖ ≤
      ((|w₀| + |w₁|) * (6 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) +
        |ρ| * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal) * ‖α₁ - α₂‖ := by
  have hαMin : 0 < αMin := hCoeff.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_
  rw [Real.norm_eq_abs, sub_apply]
  exact abs_tikhonovCCBMDeriv_sub_apply_le hd hΩ hCoeff Q f g w₀ w₁ ρ hα₁ hα₂ β

/-- **Proposition 2.12 (`prop:Lipschitz_first_derivative`, `main.tex:770-813`)**:
for any subset `K ⊆ 𝒜̄`, `J_ρ'` is Lipschitz continuous with respect to `α` on `K`. -/
theorem proposition_2_12_lipschitz_first_derivative {αMax : ℝ} (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : K ⊆ admissibleClosure Ω αMin αMax) :
    ∃ L' : ℝ, 0 < L' ∧ ∀ α₁ ∈ K, ∀ α₂ ∈ K,
      ∀ hα₁ : IsPosCoeff Ω α₁, ∀ hα₂ : IsPosCoeff Ω α₂,
        ‖tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ hα₁ -
            tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ hα₂‖ ≤ L' * ‖α₁ - α₂‖ ∧
        ∀ β : LInftyDomain Ω,
          |tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ hα₁ β -
              tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ hα₂ β| ≤
            L' * ‖α₁ - α₂‖ * ‖β‖ := by
  have hαMin : 0 < αMin := hCoeff.1
  set L₀ : ℝ := (|w₀| + |w₁|) * (6 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) +
    |ρ| * (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
  refine ⟨L₀ + 1, by positivity, fun α₁ h₁ α₂ h₂ _ _ ↦ ?_⟩
  have hge₁ := ae_ge_of_mem_admissibleClosure (hK h₁)
  have hge₂ := ae_ge_of_mem_admissibleClosure (hK h₂)
  exact ⟨(norm_tikhonovCCBMDeriv_sub_le hd hΩ hCoeff Q f g w₀ w₁ ρ hge₁ hge₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), fun β ↦
    (abs_tikhonovCCBMDeriv_sub_apply_le hd hΩ hCoeff Q f g w₀ w₁ ρ hge₁ hge₂ β).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        (norm_nonneg _))⟩

end LipschitzProperties

/-! ### 4. Proposition 2.13: Second-Derivative Coercivity, Strong and Strict Convexity -/

section Threshold

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Explicit regularization threshold `ρ₀` (`main.tex:901-902`, margin `ε = 1`) ensuring uniform
`L^∞`-coercivity of `J_ρ''` and strict convexity of `J_ρ` on `𝒦`. -/
def strictConvexityThreshold (αMin w₀ w₁ K₀ : ℝ)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) : ℝ :=
  (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) / K₀ ^ 2 + 1

/-- Definitional formula for `strictConvexityThreshold`. -/
theorem strictConvexityThreshold_def (αMin w₀ w₁ K₀ : ℝ)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    strictConvexityThreshold αMin w₀ w₁ K₀ Q f g =
      (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) / K₀ ^ 2 + 1 := by
  rw [strictConvexityThreshold]

/-- Positivity of `strictConvexityThreshold` for `αMin > 0`, `w₀, w₁ ≥ 0`, `K₀ > 0`. -/
theorem strictConvexityThreshold_pos {αMin w₀ w₁ K₀ : ℝ}
    (hαMin : 0 < αMin) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hK₀ : 0 < K₀)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    0 < strictConvexityThreshold αMin w₀ w₁ K₀ Q f g := by
  rw [strictConvexityThreshold_def]; positivity

private lemma segment_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K) {α₁ α₂ : E} (h₁ : α₁ ∈ K) (h₂ : α₂ ∈ K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : α₁ + t • (α₂ - α₁) ∈ K := by
  rw [show α₁ + t • (α₂ - α₁) = (1 - t) • α₁ + t • α₂ by rw [smul_sub, sub_smul, one_smul]; abel]
  exact hconv h₁ h₂ (by linarith [ht.2]) ht.1 (by ring)

private lemma hasDerivAt_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α₁ dir : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ α₁ + s • dir) dir t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const dir).const_add α₁

end Threshold

section StrictConvexity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c) (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)

/-- Uniform lower bound on `J_ρ''(α)[β, β]` (`main.tex:887-897`). -/
theorem tikhonovCCBMSecondDeriv_diag_ge {w₀ w₁ ρ K₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hρ : 0 ≤ ρ) (hK₀ : 0 ≤ K₀) {α β : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    (hnorm : K₀ * ‖β‖ ≤ ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β‖) :
    (ρ * K₀ ^ 2 - (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4)) * ‖β‖ ^ 2 ≤
      tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α ⟨αMin, hCoeff.1, hα⟩ β β := by
  have hαMin : 0 < αMin := hCoeff.1
  let hpos : IsPosCoeff Ω α := ⟨αMin, hαMin, hα⟩
  let M : ℝ := ‖Q‖ + ‖f‖ + ‖g‖
  let u := forwardMap hd hΩ hCoeff Q f g α
  let u' := forwardDeriv hd hΩ hCoeff Q f g α hpos β
  let u'' := forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β β
  have hdiag : tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hpos β β =
      w₀ * (‖TauCeti.W1p.value u'.im‖ ^ 2 +
          ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value u''.im⟫_ℝ) +
      w₁ * (‖TauCeti.W1p.gradient u'.im‖ ^ 2 +
          ⟪TauCeti.W1p.gradient u.im, TauCeti.W1p.gradient u''.im⟫_ℝ) +
      ρ * ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β‖ ^ 2 :=
    tikhonovCCBMSecondDeriv_diag hd hΩ hCoeff Q f g w₀ w₁ ρ α hpos β
  have hu : ‖u‖ ≤ M / αMin :=
    (norm_forwardMap_le hd hΩ hCoeff Q f g hα).trans_eq (by dsimp only [M]; ring)
  have hu'' : ‖u''‖ ≤ (4 * M / αMin ^ 3) * ‖β‖ ^ 2 :=
    (norm_forwardSecondDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hαMin hα β β).trans_eq
      (by dsimp only [M]; rw [min_self]; ring)
  have hprod : ‖u‖ * ‖u''‖ ≤ (4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2 :=
    (mul_le_mul hu hu'' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hval_in : -((4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2) ≤
      ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value u''.im⟫_ℝ :=
    (neg_le_neg ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_value_im_le u)
      (norm_value_im_le u'') (norm_nonneg _) (norm_nonneg _)).trans hprod))).trans (neg_abs_le _)
  have hgrad_in : -((4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2) ≤
      ⟪TauCeti.W1p.gradient u.im, TauCeti.W1p.gradient u''.im⟫_ℝ :=
    (neg_le_neg ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_gradient_im_le u)
      (norm_gradient_im_le u'') (norm_nonneg _) (norm_nonneg _)).trans hprod))).trans
      (neg_abs_le _)
  have hl2_sq : K₀ ^ 2 * ‖β‖ ^ 2 ≤
      ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hK₀ (norm_nonneg β)) hnorm 2
  have ht0 : -(w₀ * ((4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2)) ≤
      w₀ * (‖TauCeti.W1p.value u'.im‖ ^ 2 +
        ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value u''.im⟫_ℝ) := by
    simpa only [mul_neg] using
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (sq_nonneg _) hval_in) hw₀
  have ht1 : -(w₁ * ((4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2)) ≤
      w₁ * (‖TauCeti.W1p.gradient u'.im‖ ^ 2 +
        ⟪TauCeti.W1p.gradient u.im, TauCeti.W1p.gradient u''.im⟫_ℝ) := by
    simpa only [mul_neg] using
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (sq_nonneg _) hgrad_in) hw₁
  refine le_trans ?_ hdiag.ge
  calc
    (ρ * K₀ ^ 2 - (w₀ + w₁) * (4 * M ^ 2 / αMin ^ 4)) * ‖β‖ ^ 2
      = -(w₀ * ((4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2)) +
          -(w₁ * ((4 * M ^ 2 / αMin ^ 4) * ‖β‖ ^ 2)) + ρ * (K₀ ^ 2 * ‖β‖ ^ 2) := by ring
    _ ≤ _ := add_le_add (add_le_add ht0 ht1) (mul_le_mul_of_nonneg_left hl2_sq hρ)

private lemma tikhonovCCBMSecondDeriv_ge_of_ge_threshold {w₀ w₁ ρ K₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hK₀pos : 0 < K₀)
    (hρ : strictConvexityThreshold αMin w₀ w₁ K₀ Q f g ≤ ρ) {α β : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    (hnorm : K₀ * ‖β‖ ≤ ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β‖) :
    K₀ ^ 2 * ‖β‖ ^ 2 ≤
      tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α ⟨αMin, hCoeff.1, hα⟩ β β := by
  have hρ₀pos := strictConvexityThreshold_pos hCoeff.1 hw₀ hw₁ hK₀pos Q f g
  have hlow := tikhonovCCBMSecondDeriv_diag_ge hd hΩ hCoeff Q f g hw₀ hw₁
    (hρ₀pos.le.trans hρ) hK₀pos.le hα hnorm
  have hK₀sq_ne : K₀ ^ 2 ≠ 0 := (sq_pos_of_pos hK₀pos).ne'
  have hcoeff_ge : K₀ ^ 2 ≤
      ρ * K₀ ^ 2 - (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_right hρ (sq_nonneg K₀)
    have h2 : strictConvexityThreshold αMin w₀ w₁ K₀ Q f g * K₀ ^ 2 =
        (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + ‖g‖) ^ 2 / αMin ^ 4) + K₀ ^ 2 := by
      rw [strictConvexityThreshold_def]; field_simp [hK₀sq_ne]
    linarith
  exact (mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg ‖β‖)).trans hlow

/-- Uniform `L^∞`-coercivity of `J_ρ''` on `𝒦` (`main.tex:905-910`). -/
theorem tikhonovCCBM_secondDeriv_coercive {αMax : ℝ} {w₀ w₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) {K : Set (LInftyDomain Ω)}
    (hK : IsAdmissibleSubset Ω αMin αMax K) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ →
      ∃ γ : ℝ, 0 < γ ∧ ∀ α ∈ K, ∀ hα : IsPosCoeff Ω α,
        ∀ β ∈ Submodule.span ℝ K,
          γ * ‖β‖ ^ 2 ≤ tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ :=
    IsAdmissibleSubset.exists_norm_l2_ge_mul_lInfty Ω
      (volume_lt_top_of_isBoundedLipschitzDomain hΩ) hK
  exact ⟨strictConvexityThreshold αMin w₀ w₁ K₀ Q f g,
    strictConvexityThreshold_pos hCoeff.1 hw₀ hw₁ hK₀pos Q f g,
    fun ρ hρ ↦ ⟨K₀ ^ 2, sq_pos_of_pos hK₀pos, fun α hαK _ β hβ ↦
      tikhonovCCBMSecondDeriv_ge_of_ge_threshold hd hΩ hCoeff Q f g hw₀ hw₁ hK₀pos hρ
        (ae_ge_of_mem_admissibleClosure (hK.2.1 hαK)) (hK₀ β hβ)⟩⟩

private lemma hasDerivAt_tikhonovCCBM_segment (w₀ w₁ ρ : ℝ) (α₁ dir : LInftyDomain Ω)
    {t : ℝ} (hpos : IsPosCoeff Ω (α₁ + t • dir)) :
    HasDerivAt (fun s : ℝ ↦ tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir))
      (tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + t • dir) hpos dir) t := by
  simpa only [Function.comp_def] using
    (hasFDerivAt_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ hpos).comp_hasDerivAt t
      (hasDerivAt_segment α₁ dir t)

private lemma tikhonov_segment_deriv_ge (w₀ w₁ ρ : ℝ) {K : Set (LInftyDomain Ω)}
    (hconv : Convex ℝ K) (hpos : ∀ α ∈ K, IsPosCoeff Ω α) {γ : ℝ}
    (hcoer : ∀ α ∈ K, ∀ hα : IsPosCoeff Ω α, ∀ β ∈ Submodule.span ℝ K,
      γ * ‖β‖ ^ 2 ≤ tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β)
    {α₁ α₂ : LInftyDomain Ω} (h₁ : α₁ ∈ K) (h₂ : α₂ ∈ K) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ * ‖α₂ - α₁‖ ^ 2 * t ≤
        tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + t • (α₂ - α₁)) (α₂ - α₁) -
          tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ (α₂ - α₁) := by
  classical
  set dir : LInftyDomain Ω := α₂ - α₁
  have hdir : dir ∈ Submodule.span ℝ K :=
    Submodule.sub_mem _ (Submodule.subset_span h₂) (Submodule.subset_span h₁)
  let ψ : ℝ → ℝ := fun s ↦
    tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir) dir - γ * ‖dir‖ ^ 2 * s
  let dψ : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir)
        (hpos _ (segment_mem_convex hconv h₁ h₂ hs)) dir dir - γ * ‖dir‖ ^ 2
    else 0
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (dψ s) s := by
    intro s hs
    have hp : IsPosCoeff Ω (α₁ + s • dir) := hpos _ (segment_mem_convex hconv h₁ h₂ hs)
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + t • dir) dir)
        (tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir) hp dir dir) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ dir).hasFDerivAt.comp (α₁ + s • dir)
          (hasFDerivAt_tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ hp)).comp_hasDerivAt s
          (hasDerivAt_segment α₁ dir s)
    have hlin : HasDerivAt (fun t : ℝ ↦ γ * ‖dir‖ ^ 2 * t) (γ * ‖dir‖ ^ 2) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (γ * ‖dir‖ ^ 2)
    have hsub : HasDerivAt ψ
        (tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir) hp dir dir -
          γ * ‖dir‖ ^ 2) s := hcomp.sub hlin
    simpa only [dψ, hs, ↓reduceDIte] using hsub
  have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
        have hm := segment_mem_convex hconv h₁ h₂ hs'
        simp only [dψ, hs', ↓reduceDIte]
        linarith [hcoer _ hm (hpos _ hm) dir hdir])
  intro t ht
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
  dsimp only [ψ] at h01; simp only [zero_smul, add_zero, mul_zero, sub_zero] at h01; linarith

/-- Strong monotonicity of `J_ρ'` on `K` from uniform second-derivative coercivity. -/
theorem tikhonovCCBMDeriv_sub_ge_of_secondDeriv_coercive (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hconv : Convex ℝ K) (hpos : ∀ α ∈ K, IsPosCoeff Ω α) {γ : ℝ}
    (hcoer : ∀ α ∈ K, ∀ hα : IsPosCoeff Ω α, ∀ β ∈ Submodule.span ℝ K,
      γ * ‖β‖ ^ 2 ≤ tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β)
    {α₁ α₂ : LInftyDomain Ω} (h₁ : α₁ ∈ K) (h₂ : α₂ ∈ K) :
    γ * ‖α₂ - α₁‖ ^ 2 ≤
      tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ (hpos α₂ h₂) (α₂ - α₁) -
        tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ (hpos α₁ h₁) (α₂ - α₁) := by
  have h := tikhonov_segment_deriv_ge hd hΩ hCoeff Q f g w₀ w₁ ρ hconv hpos hcoer h₁ h₂ 1
    ⟨zero_le_one, le_rfl⟩
  have hα₂ : α₁ + (1 : ℝ) • (α₂ - α₁) = α₂ := by rw [one_smul]; abel
  rw [hα₂, mul_one,
    tikhonovCCBMDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g w₀ w₁ ρ (hpos α₂ h₂),
    tikhonovCCBMDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g w₀ w₁ ρ (hpos α₁ h₁)] at h
  exact h

/-- First-order strong convexity bound:
`J_ρ(α₂) - J_ρ(α₁) - J_ρ'(α₁)(α₂ - α₁) ≥ (γ / 2) ‖α₂ - α₁‖²`. -/
theorem tikhonovCCBM_sub_deriv_ge_of_secondDeriv_coercive (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hconv : Convex ℝ K) (hpos : ∀ α ∈ K, IsPosCoeff Ω α) {γ : ℝ}
    (hcoer : ∀ α ∈ K, ∀ hα : IsPosCoeff Ω α, ∀ β ∈ Submodule.span ℝ K,
      γ * ‖β‖ ^ 2 ≤ tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β)
    {α₁ α₂ : LInftyDomain Ω} (h₁ : α₁ ∈ K) (h₂ : α₂ ∈ K) :
    (γ / 2) * ‖α₂ - α₁‖ ^ 2 ≤
      tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ -
        tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ (hpos α₁ h₁) (α₂ - α₁) := by
  set dir : LInftyDomain Ω := α₂ - α₁
  let d₀ := tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ (hpos α₁ h₁) dir
  let φ : ℝ → ℝ := fun s ↦
    tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir) -
      tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ - d₀ * s - (γ / 2) * ‖dir‖ ^ 2 * s ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ
      (tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir) dir - d₀ -
        γ * ‖dir‖ ^ 2 * s) s := by
    intro s hs
    have hp := hpos _ (segment_mem_convex hconv h₁ h₂ hs)
    have h1 : HasDerivAt (fun t ↦ tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + t • dir) -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₁)
        (tikhonovCCBMDerivFun hd hΩ hCoeff Q f g w₀ w₁ ρ (α₁ + s • dir) dir) s := by
      rw [tikhonovCCBMDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g w₀ w₁ ρ hp]
      exact (hasDerivAt_tikhonovCCBM_segment hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ dir hp).sub_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ d₀ * t) d₀ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul d₀
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      convert hasDerivAt_pow 2 s using 1; norm_num
    have h3 : HasDerivAt (fun t : ℝ ↦ (γ / 2) * ‖dir‖ ^ 2 * t ^ 2) (γ * ‖dir‖ ^ 2 * s) s := by
      convert hpow.const_mul ((γ / 2) * ‖dir‖ ^ 2) using 1; ring
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hge := tikhonov_segment_deriv_ge hd hΩ hCoeff Q f g w₀ w₁ ρ hconv hpos hcoer h₁ h₂ s
          (interior_subset hs)
        rw [tikhonovCCBMDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g w₀ w₁ ρ (hpos α₁ h₁)] at hge
        linarith)
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hα₂ : α₁ + dir = α₂ := by dsimp only [dir]; abel
  dsimp only [φ, d₀] at h01
  simp only [zero_smul, add_zero, one_smul, hα₂, mul_zero, sub_zero, zero_pow two_ne_zero,
    mul_one, one_pow] at h01
  linarith

/-- Quantitative strong convexity on convex combinations. -/
theorem tikhonovCCBM_convex_comb_le_of_secondDeriv_coercive (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hconv : Convex ℝ K) (hpos : ∀ α ∈ K, IsPosCoeff Ω α) {γ : ℝ}
    (hcoer : ∀ α ∈ K, ∀ hα : IsPosCoeff Ω α, ∀ β ∈ Submodule.span ℝ K,
      γ * ‖β‖ ^ 2 ≤ tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β)
    {α₁ α₂ : LInftyDomain Ω} (h₁ : α₁ ∈ K) (h₂ : α₂ ∈ K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (s • α₁ + t • α₂) +
        (γ / 2) * s * t * ‖α₁ - α₂‖ ^ 2 ≤
      s * tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₁ +
        t * tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α₂ := by
  set m : LInftyDomain Ω := s • α₁ + t • α₂
  have hm : m ∈ K := hconv h₁ h₂ hs ht hst
  have hlow₁ := tikhonovCCBM_sub_deriv_ge_of_secondDeriv_coercive hd hΩ hCoeff Q f g w₀ w₁ ρ
    hconv hpos hcoer hm h₁
  have hlow₂ := tikhonovCCBM_sub_deriv_ge_of_secondDeriv_coercive hd hΩ hCoeff Q f g w₀ w₁ ρ
    hconv hpos hcoer hm h₂
  have hdiff₁ : α₁ - m = t • (α₁ - α₂) := by
    rw [show α₁ - m = (s + t) • α₁ - (s • α₁ + t • α₂) by dsimp only [m]; rw [hst, one_smul],
      add_smul, smul_sub]; abel
  have hdiff₂ : α₂ - m = (-s) • (α₁ - α₂) := by
    rw [show α₂ - m = (s + t) • α₂ - (s • α₁ + t • α₂) by dsimp only [m]; rw [hst, one_smul],
      add_smul, neg_smul, smul_sub]; abel
  have hlin : s * tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ m (hpos m hm) (t • (α₁ - α₂)) +
      t * tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ m (hpos m hm)
        ((-s) • (α₁ - α₂)) = 0 := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hdiff₁, norm_smul, Real.norm_of_nonneg ht, mul_pow] at hlow₁
  rw [hdiff₂, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs, mul_pow] at hlow₂
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hlow₁ hs)
    (mul_le_mul_of_nonneg_left hlow₂ ht)
  have hquad : s * ((γ / 2) * (t ^ 2 * ‖α₁ - α₂‖ ^ 2)) +
      t * ((γ / 2) * (s ^ 2 * ‖α₁ - α₂‖ ^ 2)) = (γ / 2) * s * t * ‖α₁ - α₂‖ ^ 2 := by
    rw [show s * ((γ / 2) * (t ^ 2 * ‖α₁ - α₂‖ ^ 2)) + t * ((γ / 2) * (s ^ 2 * ‖α₁ - α₂‖ ^ 2)) =
      (γ / 2) * s * t * (s + t) * ‖α₁ - α₂‖ ^ 2 by ring, hst, mul_one]
  linarith [show (s + t) * tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ m =
    tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ m by rw [hst, one_mul]]

/-- Uniform second-derivative coercivity implies `StrictConvexOn ℝ K (tikhonovCCBM ...)`. -/
theorem strictConvexOn_tikhonovCCBM_of_secondDeriv_coercive (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hconv : Convex ℝ K) (hpos : ∀ α ∈ K, IsPosCoeff Ω α)
    {γ : ℝ} (hγ : 0 < γ)
    (hcoer : ∀ α ∈ K, ∀ hα : IsPosCoeff Ω α, ∀ β ∈ Submodule.span ℝ K,
      γ * ‖β‖ ^ 2 ≤ tikhonovCCBMSecondDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β β) :
    StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) := by
  refine ⟨hconv, fun α₁ h₁ α₂ h₂ hne s t hs ht hst ↦ ?_⟩
  have hle := tikhonovCCBM_convex_comb_le_of_secondDeriv_coercive hd hΩ hCoeff Q f g w₀ w₁ ρ
    hconv hpos hcoer h₁ h₂ hs.le ht.le hst
  have hdiff_pos : 0 < ‖α₁ - α₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hstrict : 0 < (γ / 2) * s * t * ‖α₁ - α₂‖ ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

/-- Explicit-threshold strict convexity on `𝒦` for `ρ ≥ strictConvexityThreshold ...`. -/
theorem strictConvexOn_tikhonovCCBM_of_ge_threshold {αMax : ℝ} {w₀ w₁ ρ K₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hK₀pos : 0 < K₀) {K : Set (LInftyDomain Ω)}
    (hK : IsAdmissibleSubset Ω αMin αMax K)
    (hK₀ : ∀ β ∈ Submodule.span ℝ K,
      K₀ * ‖β‖ ≤ ‖lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β‖)
    (hρ : strictConvexityThreshold αMin w₀ w₁ K₀ Q f g ≤ ρ) :
    StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) :=
  strictConvexOn_tikhonovCCBM_of_secondDeriv_coercive hd hΩ hCoeff Q f g w₀ w₁ ρ hK.2.2.2.1
    (fun _ hαK ↦ ⟨αMin, hCoeff.1, ae_ge_of_mem_admissibleClosure (hK.2.1 hαK)⟩)
    (sq_pos_of_pos hK₀pos) fun _ hαK _ β hβ ↦
      tikhonovCCBMSecondDeriv_ge_of_ge_threshold hd hΩ hCoeff Q f g hw₀ hw₁ hK₀pos hρ
        (ae_ge_of_mem_admissibleClosure (hK.2.1 hαK)) (hK₀ β hβ)

/-- **Proposition 2.13 (`prop:strict_convexity`, `main.tex:868-914`)**:
there exists `ρ₀ > 0` independent of `α ∈ 𝒦` such that `J_ρ` is strictly convex on `𝒦` for all
`ρ ≥ ρ₀`. -/
theorem proposition_2_13_strict_convexity {αMax : ℝ} {w₀ w₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) {K : Set (LInftyDomain Ω)}
    (hK : IsAdmissibleSubset Ω αMin αMax K) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ →
      StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) := by
  obtain ⟨ρ₀, hρ₀pos, hcoer⟩ :=
    tikhonovCCBM_secondDeriv_coercive hd hΩ hCoeff Q f g hw₀ hw₁ hK
  refine ⟨ρ₀, hρ₀pos, fun ρ hρ ↦ ?_⟩
  obtain ⟨γ, hγpos, hγ⟩ := hcoer ρ hρ
  exact strictConvexOn_tikhonovCCBM_of_secondDeriv_coercive hd hΩ hCoeff Q f g w₀ w₁ ρ
    hK.2.2.2.1 (fun _ hαK ↦ ⟨αMin, hCoeff.1, ae_ge_of_mem_admissibleClosure (hK.2.1 hαK)⟩)
    hγpos hγ

end StrictConvexity

/-! ### 5. Adjoint Gradient Identity, Stability, and Theorem 2.15 -/

section DataStability

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma integrable_diffusion_term_local (β : LInftyDomain Ω) (u v : RealH1 Ω) :
    Integrable (fun x ↦ β x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hin := L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
  refine (hin.norm.const_mul ‖β‖).mono'
    ((Lp.aestronglyMeasurable β).mul hin.aestronglyMeasurable) ?_
  filter_upwards [ae_abs_le_norm_top β] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma ccbmRhs_sub_data (Q₁ Q₂ : L2Domain Ω) (f₁ f₂ g₁ g₂ : HNegHalfBoundary Ω)
    (v : ComplexH1 Ω) :
    ccbmRhs Q₁ f₁ g₁ v - ccbmRhs Q₂ f₂ g₂ v = ccbmRhs (Q₁ - Q₂) (f₁ - f₂) (g₁ - g₂) v := by
  rw [ccbmRhs_apply, ccbmRhs_apply, ccbmRhs_apply]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, conjLinearOfReal_re, conjLinearOfReal_im,
      sourceRealFunctional_apply, ContinuousLinearMap.comp_apply, sub_apply,
      inner_sub_left, zero_mul, one_mul] <;> ring

variable (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c)

/-- Uniform stability of `forwardMap` under joint perturbations of `(Q, f, g)`. -/
theorem norm_forwardMap_sub_data_le (Q₁ Q₂ : L2Domain Ω) (f₁ f₂ g₁ g₂ : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardMap hd hΩ hCoeff Q₁ f₁ g₁ α - forwardMap hd hΩ hCoeff Q₂ f₂ g₂ α‖ ≤
      (1 / αMin) * (‖Q₁ - Q₂‖ + ‖f₁ - f₂‖ + ‖g₁ - g₂‖) := by
  have h1 := forwardMap_isWeakSolution hd hΩ hCoeff Q₁ f₁ g₁ ⟨αMin, hCoeff.1, hα⟩
  have h2 := forwardMap_isWeakSolution hd hΩ hCoeff Q₂ f₂ g₂ ⟨αMin, hCoeff.1, hα⟩
  have hle := norm_le_of_coercive_eq
    (φ := ccbmRhs (Q₁ - Q₂) (f₁ - f₂) (g₁ - g₂))
    (u := forwardMap hd hΩ hCoeff Q₁ f₁ g₁ α - forwardMap hd hΩ hCoeff Q₂ f₂ g₂ α)
    hCoeff.1 (lemma_2_4_coercivity hd hΩ hCoeff hα) fun v ↦ by
      rw [map_sub, sub_apply, h1 v, h2 v, ccbmRhs_sub_data]
  rw [one_div_mul_eq_div]
  exact hle.trans (div_le_div_of_nonneg_right (norm_ccbmRhs_le _ _ _) hCoeff.1.le)

/-- Uniform stability of `tikhonovCCBM` under joint perturbations of `(Q, f, g)`. -/
theorem abs_tikhonovCCBM_sub_data_le (Q₁ Q₂ : L2Domain Ω) (f₁ f₂ g₁ g₂ : HNegHalfBoundary Ω)
    (w₀ w₁ ρ : ℝ) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    |tikhonovCCBM hd hΩ hCoeff Q₁ f₁ g₁ w₀ w₁ ρ α -
        tikhonovCCBM hd hΩ hCoeff Q₂ f₂ g₂ w₀ w₁ ρ α| ≤
      (1 / 2 : ℝ) * (|w₀| + |w₁|) *
        (((‖Q₁‖ + ‖f₁‖ + ‖g₁‖) + (‖Q₂‖ + ‖f₂‖ + ‖g₂‖)) / αMin ^ 2) *
        (‖Q₁ - Q₂‖ + ‖f₁ - f₂‖ + ‖g₁ - g₂‖) := by
  rw [tikhonovCCBM_def, tikhonovCCBM_def, add_sub_add_right_eq_sub, ccbmCost_def, ccbmCost_def]
  have hαMin : 0 < αMin := hCoeff.1
  have hsum : ‖forwardMap hd hΩ hCoeff Q₁ f₁ g₁ α‖ + ‖forwardMap hd hΩ hCoeff Q₂ f₂ g₂ α‖ ≤
      ((‖Q₁‖ + ‖f₁‖ + ‖g₁‖) + (‖Q₂‖ + ‖f₂‖ + ‖g₂‖)) / αMin := by
    have h := add_le_add (norm_forwardMap_le hd hΩ hCoeff Q₁ f₁ g₁ hα)
      (norm_forwardMap_le hd hΩ hCoeff Q₂ f₂ g₂ hα)
    linarith [show (1 / αMin) * (‖Q₁‖ + ‖f₁‖ + ‖g₁‖) + (1 / αMin) * (‖Q₂‖ + ‖f₂‖ + ‖g₂‖) =
      ((‖Q₁‖ + ‖f₁‖ + ‖g₁‖) + (‖Q₂‖ + ‖f₂‖ + ‖g₂‖)) / αMin by ring]
  calc
    |modifiedCCBMFunctional w₀ w₁ (forwardMap hd hΩ hCoeff Q₁ f₁ g₁ α) -
        modifiedCCBMFunctional w₀ w₁ (forwardMap hd hΩ hCoeff Q₂ f₂ g₂ α)|
      ≤ (1 / 2 : ℝ) * (|w₀| + |w₁|) *
          (‖forwardMap hd hΩ hCoeff Q₁ f₁ g₁ α‖ + ‖forwardMap hd hΩ hCoeff Q₂ f₂ g₂ α‖) *
          ‖forwardMap hd hΩ hCoeff Q₁ f₁ g₁ α - forwardMap hd hΩ hCoeff Q₂ f₂ g₂ α‖ :=
        abs_modifiedCCBM_sub_le w₀ w₁ _ _
    _ ≤ (1 / 2 : ℝ) * (|w₀| + |w₁|) *
          (((‖Q₁‖ + ‖f₁‖ + ‖g₁‖) + (‖Q₂‖ + ‖f₂‖ + ‖g₂‖)) / αMin) *
          ((1 / αMin) * (‖Q₁ - Q₂‖ + ‖f₁ - f₂‖ + ‖g₁ - g₂‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
          (norm_forwardMap_sub_data_le hd hΩ hCoeff Q₁ Q₂ f₁ f₂ g₁ g₂ hα)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DataStability

section OptimalityCondition

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c) (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)

/-- **Adjoint gradient representation (`main.tex:998-1012`)**:
`J'(α) β = (β ∇u_r, ∇p_i)_{0,Ω} - (β ∇u_i, ∇p_r)_{0,Ω}`. -/
theorem ccbmCostDeriv_eq_adjoint_diffusionRealForm (w₀ w₁ : ℝ)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {p : ComplexH1 Ω}
    (hp : IsAdjointSolution hd hΩ b c α w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α) p)
    (β : LInftyDomain Ω) :
    ccbmCostDeriv hd hΩ hCoeff Q f g w₀ w₁ α hα β =
      diffusionRealForm β (forwardMap hd hΩ hCoeff Q f g α).re p.im -
        diffusionRealForm β (forwardMap hd hΩ hCoeff Q f g α).im p.re := by
  set u := forwardMap hd hΩ hCoeff Q f g α
  set u' := forwardDeriv hd hΩ hCoeff Q f g α hα β
  have h2 : ccbmForm hd hΩ b c α u' p = star (adjointRhs w₀ w₁ u u') := by
    rw [← star_ccbmAdjointForm_eq_ccbmForm hd hΩ b c α p u', hp u']
  have him := congrArg Complex.im (h2.symm.trans (forwardDeriv_spec hd hΩ hCoeff Q f g hα β p))
  rw [Complex.star_def, Complex.conj_im, adjointRhs_def, conjLinearOfReal_im,
    diffusionPerturbRhs_apply, Complex.neg_im, sesqOfRealBilin_im] at him
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply, smul_eq_mul, neg_neg] at him
  rw [ccbmCostDeriv_apply]; linarith

/-- Bilinear-form adjoint representation of `J_ρ'(α) β`. -/
theorem tikhonovCCBMDeriv_eq_adjoint_forms (w₀ w₁ ρ : ℝ)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {p : ComplexH1 Ω}
    (hp : IsAdjointSolution hd hΩ b c α w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α) p)
    (β : LInftyDomain Ω) :
    tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β =
      diffusionRealForm β (forwardMap hd hΩ hCoeff Q f g α).re p.im -
        diffusionRealForm β (forwardMap hd hΩ hCoeff Q f g α).im p.re +
        ρ * ⟪lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α,
          lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) β⟫_ℝ := by
  rw [tikhonovCCBMDeriv_apply,
    ccbmCostDeriv_eq_adjoint_diffusionRealForm hd hΩ hCoeff Q f g w₀ w₁ hα hp β,
    tikhonovReguDeriv_apply]

/-- Single-integral adjoint representation (`eq:variational_inequality`, `main.tex:937`):
`J_ρ'(α) β = ∫_Ω β (∇u_r · ∇p_i - ∇u_i · ∇p_r + ρ α)`. -/
theorem tikhonovCCBMDeriv_eq_adjoint_integral (w₀ w₁ ρ : ℝ)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {p : ComplexH1 Ω}
    (hp : IsAdjointSolution hd hΩ b c α w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α) p)
    (β : LInftyDomain Ω) :
    tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α hα β =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        β x * (⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α).re x,
            TauCeti.W1p.gradient p.im x⟫_ℝ -
          ⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α).im x,
            TauCeti.W1p.gradient p.re x⟫_ℝ + ρ * α x) := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  set u := forwardMap hd hΩ hCoeff Q f g α
  rw [tikhonovCCBMDeriv_eq_adjoint_forms hd hΩ hCoeff Q f g w₀ w₁ ρ hα hp β,
    diffusionRealForm_apply, diffusionRealForm_apply]
  have hae : (fun x ↦ ρ * ⟪lInftyToL2L hfin α x, lInftyToL2L hfin β x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ β x * (ρ * α x) := by
    filter_upwards [lInftyToL2L_ae_eq hfin α, lInftyToL2L_ae_eq hfin β] with x hxα hxβ
    rw [hxα, hxβ, RCLike.inner_apply, conj_trivial]; ring
  have hreg_int : ρ * ⟪lInftyToL2L hfin α, lInftyToL2L hfin β⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), β x * (ρ * α x) := by
    rw [L2.inner_def, ← integral_const_mul]; exact integral_congr_ae hae
  have hint1 := integrable_diffusion_term_local β u.re p.im
  have hint2 := integrable_diffusion_term_local β u.im p.re
  have hint12 : Integrable (fun x ↦
      β x * ⟪TauCeti.W1p.gradient u.re x, TauCeti.W1p.gradient p.im x⟫_ℝ -
        β x * ⟪TauCeti.W1p.gradient u.im x, TauCeti.W1p.gradient p.re x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hint1.sub hint2
  have hint3 : Integrable (fun x ↦ β x * (ρ * α x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((L2.integrable_inner (𝕜 := ℝ) (lInftyToL2L hfin α) (lInftyToL2L hfin β)).const_mul ρ).congr
      hae
  rw [hreg_int, ← integral_sub hint1 hint2, ← integral_add hint12 hint3]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Existence of a minimizer of `J_ρ` over any admissible subset `𝒦` (by compactness and
continuity, without requiring strict convexity). -/
theorem exists_isTikhonovMinimizer {αMax : ℝ} (hαMax : αMin < αMax) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K) :
    ∃ α_ρ : LInftyDomain Ω, IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ := by
  have hcont : ContinuousOn (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) K :=
    (continuousOn_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ).mono fun α hαK ↦
      ⟨αMin, hCoeff.1, ae_ge_of_mem_admissibleClosure (hK.2.1 hαK)⟩
  have hcpt : IsCompact K :=
    IsAdmissibleSubset.isCompact Ω hαMax (volume_lt_top_of_isBoundedLipschitzDomain hΩ) hK
  obtain ⟨α_ρ, hmem, hmin⟩ := hcpt.exists_isMinOn hK.1 hcont
  exact ⟨α_ρ, hmem, fun α hα ↦ hmin hα⟩

/-- Uniqueness of the minimizer of `J_ρ` on `K` under strict convexity. -/
theorem isTikhonovMinimizer_unique_of_strictConvexOn (w₀ w₁ ρ : ℝ) {K : Set (LInftyDomain Ω)}
    (hstrict : StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ))
    {α₁ α₂ : LInftyDomain Ω}
    (h₁ : IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α₁)
    (h₂ : IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α₂) : α₁ = α₂ := by
  by_contra hne
  have hm := hstrict.1 h₁.1 h₂.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlt := hstrict.2 h₁.1 h₂.1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [le_antisymm (h₁.2 α₂ h₂.1) (h₂.2 α₁ h₁.1), h₁.2 _ hm]

/-- Existence and uniqueness of the minimizer of `J_ρ` on `𝒦` under strict convexity. -/
theorem existsUnique_isTikhonovMinimizer_of_strictConvexOn {αMax : ℝ} (hαMax : αMin < αMax)
    (w₀ w₁ ρ : ℝ) {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    (hstrict : StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ)) :
    ∃! α_ρ : LInftyDomain Ω, IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ := by
  obtain ⟨α_ρ, hmin⟩ := exists_isTikhonovMinimizer hd hΩ hCoeff Q f g hαMax w₀ w₁ ρ hK
  exact ⟨α_ρ, hmin, fun _ hβ ↦
    isTikhonovMinimizer_unique_of_strictConvexOn hd hΩ hCoeff Q f g w₀ w₁ ρ hstrict hβ hmin⟩

/-- Necessary first-order optimality condition on a convex set `K`. -/
theorem isTikhonovMinimizer_imp_deriv_nonneg (w₀ w₁ ρ : ℝ) {K : Set (LInftyDomain Ω)}
    (hconv : Convex ℝ K) {α_ρ : LInftyDomain Ω} (hα_ρ : IsPosCoeff Ω α_ρ)
    (hmin : IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ)
    {β : LInftyDomain Ω} (hβ : β ∈ K) :
    0 ≤ tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ hα_ρ (β - α_ρ) := by
  have hpos0 : IsPosCoeff Ω (α_ρ + (0 : ℝ) • (β - α_ρ)) := by
    simpa only [zero_smul, add_zero] using hα_ρ
  have htend := (hasDerivAt_tikhonovCCBM_segment hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ (β - α_ρ)
    hpos0).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ t⁻¹ • (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α_ρ + (0 + t) • (β - α_ρ)) -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α_ρ + (0 : ℝ) • (β - α_ρ))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le)
      (sub_nonneg.mpr (hmin.2 _ (segment_mem_convex hconv hmin.1 hβ ⟨ht.1.le, ht.2.le⟩)))
  simpa only [zero_smul, add_zero] using ge_of_tendsto htend hev

/-- First-order variational inequality characterization when `J_ρ` is convex on `K`. -/
theorem isTikhonovMinimizer_iff_deriv_nonneg_of_convexOn (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)}
    (hconv : ConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ))
    {α_ρ : LInftyDomain Ω} (hα_ρ_mem : α_ρ ∈ K) (hα_ρ : IsPosCoeff Ω α_ρ) :
    IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ ↔
      ∀ β ∈ K, 0 ≤ tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ hα_ρ (β - α_ρ) := by
  refine ⟨fun hmin _ hβ ↦ isTikhonovMinimizer_imp_deriv_nonneg hd hΩ hCoeff Q f g w₀ w₁ ρ
    hconv.1 hα_ρ hmin hβ, fun hvi ↦ ⟨hα_ρ_mem, fun β hβ ↦ ?_⟩⟩
  have hpos0 : IsPosCoeff Ω (α_ρ + (0 : ℝ) • (β - α_ρ)) := by
    simpa only [zero_smul, add_zero] using hα_ρ
  have htend := (hasDerivAt_tikhonovCCBM_segment hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ (β - α_ρ)
    hpos0).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α_ρ + (0 + t) • (β - α_ρ)) -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ (α_ρ + (0 : ℝ) • (β - α_ρ))) ≤
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ β -
          tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [zero_add, zero_smul, add_zero, smul_eq_mul,
      show α_ρ + t • (β - α_ρ) = (1 - t) • α_ρ + t • β by rw [smul_sub, sub_smul, one_smul]; abel]
    have hcv := hconv.2 hα_ρ_mem hβ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    simp only [smul_eq_mul] at hcv
    have hmul := mul_le_mul_of_nonneg_left (show tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ
        ((1 - t) • α_ρ + t • β) - tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ ≤
      t * (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ β -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ) by linarith) (inv_nonneg.mpr ht.1.le)
    rwa [inv_mul_cancel_left₀ ht.1.ne'] at hmul
  have hle := le_of_tendsto htend hev
  simp only [zero_smul, add_zero] at hle
  linarith [hvi β hβ]

/-- **Continuous dependence of the unique minimizer on `(Q, f, g)`** (`main.tex:932`). -/
theorem tikhonovMinimizer_continuous_dependence {αMax : ℝ} (hαMax : αMin < αMax) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    (hstrict : StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ))
    {α_ρ : LInftyDomain Ω}
    (hmin : IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (Q' : L2Domain Ω) (f' g' : HNegHalfBoundary Ω) (α' : LInftyDomain Ω),
        ‖Q' - Q‖ + ‖f' - f‖ + ‖g' - g‖ < δ →
        IsTikhonovMinimizer hd hΩ hCoeff Q' f' g' w₀ w₁ ρ K α' → ‖α' - α_ρ‖ < ε := by
  intro ε hε
  let Kε : Set (LInftyDomain Ω) := K ∩ {α : LInftyDomain Ω | ε ≤ ‖α - α_ρ‖}
  by_cases hne : Kε.Nonempty
  · have hcptKε : IsCompact Kε :=
      (IsAdmissibleSubset.isCompact Ω hαMax
        (volume_lt_top_of_isBoundedLipschitzDomain hΩ) hK).inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    have hcont : ContinuousOn (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ) Kε :=
      (continuousOn_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ).mono fun α hα ↦
        ⟨αMin, hCoeff.1, ae_ge_of_mem_admissibleClosure (hK.2.1 hα.1)⟩
    obtain ⟨α_star, hstar_mem, hstar_min⟩ := hcptKε.exists_isMinOn hne hcont
    have hstar_ne : α_star ≠ α_ρ := fun heq ↦ by
      have hle : ε ≤ ‖α_star - α_ρ‖ := hstar_mem.2
      rw [heq, sub_self, norm_zero] at hle; linarith
    set η := tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_star -
      tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ
    have hη_pos : 0 < η := sub_pos.mpr (lt_of_le_of_ne (hmin.2 α_star hstar_mem.1) fun heq ↦
      hstar_ne (isTikhonovMinimizer_unique_of_strictConvexOn hd hΩ hCoeff Q f g w₀ w₁ ρ hstrict
        ⟨hstar_mem.1, fun α hα ↦ by rw [← heq]; exact hmin.2 α hα⟩ hmin))
    set M₀ : ℝ := ‖Q‖ + ‖f‖ + ‖g‖
    have hαMin : 0 < αMin := hCoeff.1
    set C : ℝ := (1 / 2 : ℝ) * (|w₀| + |w₁|) * ((2 * M₀ + 1) / αMin ^ 2) + 1
    have hCpos : 0 < C := by positivity
    refine ⟨min 1 (η / (2 * C)), lt_min zero_lt_one (div_pos hη_pos (by positivity)),
      fun Q' f' g' α' hdata hmin' ↦ ?_⟩
    have hdata1 := hdata.trans_le (min_le_left _ _)
    have hdata2 := hdata.trans_le (min_le_right _ _)
    have hM' : ‖Q'‖ + ‖f'‖ + ‖g'‖ ≤ M₀ + 1 := by
      have hQ' := norm_add_le (Q' - Q) Q; rw [sub_add_cancel] at hQ'
      have hf' := norm_add_le (f' - f) f; rw [sub_add_cancel] at hf'
      have hg' := norm_add_le (g' - g) g; rw [sub_add_cancel] at hg'
      linarith
    have hunif : ∀ α ∈ K, |tikhonovCCBM hd hΩ hCoeff Q' f' g' w₀ w₁ ρ α -
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α| < η / 2 := fun α hαK ↦ by
      have hdiff := abs_tikhonovCCBM_sub_data_le hd hΩ hCoeff Q' Q f' f g' g w₀ w₁ ρ
        (ae_ge_of_mem_admissibleClosure (hK.2.1 hαK))
      have hcoeff_le : (1 / 2 : ℝ) * (|w₀| + |w₁|) *
          (((‖Q'‖ + ‖f'‖ + ‖g'‖) + M₀) / αMin ^ 2) ≤ C := by
        have h1 := div_le_div_of_nonneg_right (show (‖Q'‖ + ‖f'‖ + ‖g'‖) + M₀ ≤ 2 * M₀ + 1 by
          linarith) (sq_nonneg αMin)
        have hw : (0 : ℝ) ≤ (1 / 2) * (|w₀| + |w₁|) := by positivity
        dsimp only [C]
        linarith [mul_le_mul_of_nonneg_left h1 hw]
      have hstep := hdiff.trans (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
      have hlt := mul_lt_mul_of_pos_left hdata2 hCpos
      have heqc : C * (η / (2 * C)) = η / 2 := by field_simp [hCpos.ne']
      linarith
    have h1 := (abs_sub_lt_iff.mp (hunif α' hmin'.1)).2
    have h2 := (abs_sub_lt_iff.mp (hunif α_ρ hmin.1)).1
    have h3 := hmin'.2 α_ρ hmin.1
    by_contra hnot
    push Not at hnot
    have hmin_star : tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α_star ≤
        tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ α' := hstar_min ⟨hmin'.1, hnot⟩
    dsimp only [η] at h1 h2
    linarith
  · refine ⟨1, zero_lt_one, fun _ _ _ α' _ hmin' ↦ ?_⟩
    by_contra hnot; push Not at hnot; exact hne ⟨α', hmin'.1, hnot⟩

/-- **Theorem 2.15 (`thm:optimality_condition`, `main.tex:930-1015`)**:
under Assumption 2.2, Assumption 2.9 (`𝒦 ⊆ 𝒜̄`, `αMin < αMax`), and strict convexity of `J_ρ` on
`𝒦` (Proposition 2.13):
1. Problem 2.10 admits a unique minimizer `α_ρ ∈ 𝒦`;
2. `α_ρ` depends continuously on the data `(Q, f, g)` in `L^∞(Ω)`;
3. `α_ρ ∈ 𝒦` minimizes `J_ρ` over `𝒦` iff `∀ β ∈ 𝒦, J_ρ'(α_ρ)(β - α_ρ) ≥ 0`, where for
   `u = F(α_ρ)` and the unique adjoint solution `p` of Problem 2.16, `J_ρ'(α_ρ)(β - α_ρ)` equals
   both the bilinear-form expression and
   `∫_Ω (β - α_ρ) (∇u_r · ∇p_i - ∇u_i · ∇p_r + ρ α_ρ)` (`eq:variational_inequality`). -/
theorem theorem_2_15_optimality_condition {αMax : ℝ} (hαMax : αMin < αMax) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    (hstrict : StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ ρ)) :
    (∃! α_ρ : LInftyDomain Ω, IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ) ∧
    (∀ α_ρ : LInftyDomain Ω, IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (Q' : L2Domain Ω) (f' g' : HNegHalfBoundary Ω) (α' : LInftyDomain Ω),
          ‖Q' - Q‖ + ‖f' - f‖ + ‖g' - g‖ < δ →
          IsTikhonovMinimizer hd hΩ hCoeff Q' f' g' w₀ w₁ ρ K α' → ‖α' - α_ρ‖ < ε) ∧
    (∀ α_ρ ∈ K, ∀ hα_ρ : IsPosCoeff Ω α_ρ,
      (IsTikhonovMinimizer hd hΩ hCoeff Q f g w₀ w₁ ρ K α_ρ ↔
        ∀ β ∈ K, 0 ≤ tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ hα_ρ (β - α_ρ)) ∧
      (∃! p : ComplexH1 Ω,
        IsAdjointSolution hd hΩ b c α_ρ w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α_ρ) p) ∧
      (∀ p : ComplexH1 Ω,
        IsAdjointSolution hd hΩ b c α_ρ w₀ w₁ (forwardMap hd hΩ hCoeff Q f g α_ρ) p →
        ∀ β : LInftyDomain Ω,
          tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ hα_ρ (β - α_ρ) =
            diffusionRealForm (β - α_ρ) (forwardMap hd hΩ hCoeff Q f g α_ρ).re p.im -
              diffusionRealForm (β - α_ρ) (forwardMap hd hΩ hCoeff Q f g α_ρ).im p.re +
              ρ * ⟪lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α_ρ,
                lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (β - α_ρ)⟫_ℝ ∧
          tikhonovCCBMDeriv hd hΩ hCoeff Q f g w₀ w₁ ρ α_ρ hα_ρ (β - α_ρ) =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (β - α_ρ) x *
                (⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α_ρ).re x,
                    TauCeti.W1p.gradient p.im x⟫_ℝ -
                  ⟪TauCeti.W1p.gradient (forwardMap hd hΩ hCoeff Q f g α_ρ).im x,
                    TauCeti.W1p.gradient p.re x⟫_ℝ + ρ * α_ρ x))) :=
  ⟨existsUnique_isTikhonovMinimizer_of_strictConvexOn hd hΩ hCoeff Q f g hαMax w₀ w₁ ρ hK hstrict,
   fun _ hmin ↦ tikhonovMinimizer_continuous_dependence hd hΩ hCoeff Q f g hαMax w₀ w₁ ρ hK
      hstrict hmin,
   fun α_ρ hmem hα_ρ ↦
     ⟨isTikhonovMinimizer_iff_deriv_nonneg_of_convexOn hd hΩ hCoeff Q f g w₀ w₁ ρ
        hstrict.convexOn hmem hα_ρ,
      problem_2_16_adjoint_wellPosed hd hΩ hCoeff hα_ρ w₀ w₁ _,
      fun _ hp β ↦
        ⟨tikhonovCCBMDeriv_eq_adjoint_forms hd hΩ hCoeff Q f g w₀ w₁ ρ hα_ρ hp (β - α_ρ),
         tikhonovCCBMDeriv_eq_adjoint_integral hd hΩ hCoeff Q f g w₀ w₁ ρ hα_ρ hp (β - α_ρ)⟩⟩⟩

end OptimalityCondition

end Papers.arxiv_2602_01656
