module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael C. Dallaston, "Self-similar smoothing of a discontinuity by degenerate cross-diffusion",
arXiv:2606.15228 (2026), https://arxiv.org/abs/2606.15228. Original paper copyright (c) 2026
Michael C. Dallaston, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Negative-Region Perturbation Asymptotics (`arXiv:2606.15228`, Section 3.1)

This module formalizes the small-$\delta$ perturbation hierarchy and explicit left-side ($\eta < 0$)
similarity profiles from Section 3.1 of Michael C. Dallaston, *Self-similar smoothing of a
discontinuity by degenerate cross-diffusion* (`arXiv:2606.15228`):

- `CrossDiffusion.negative_perturbation_hierarchy`: substituting $f_\delta = 1 + \delta f_1 +
  \delta^2 f_2$ and $g_\delta = 1 + \delta g_1 + \delta^2 g_2$ into the similarity ODE system
  $f - \eta f' = g$, $(f g')' + \eta g' = 0$ cancels the $O(\delta)$ and $O(\delta^2)$ terms.
- `CrossDiffusion.negEtaG1` and `CrossDiffusion.negEtaF1`: the first-order profiles
  $g_1(\eta) = -(1 + \mathrm{erf}(\eta/\sqrt{2}))$ and
  $f_1(\eta) = \frac{\eta}{\sqrt{2\pi}} \mathrm{Ei}(-\eta^2/2) - 1 - \mathrm{erf}(\eta/\sqrt{2})$,
  their derivatives, ODE identities, boundary limits as $\eta \to -\infty$ and $\eta \to 0^-$,
  slope $a_{11} = -g_1'(0) = \sqrt{2/\pi}$, and uniqueness of $g_1$ on $(-\infty, 0]$.
- `CrossDiffusion.negEtaG2` and `CrossDiffusion.negEtaG2Deriv`: the second-order profile $g_2$ and
  its closed-form derivative $g_2'$, verification of the forced linear ODE
  $g_2'' + \eta g_2' = -(f_1 g_1')'$ on $(-\infty, 0)$, far-field and $\eta \to 0^-$ boundary
  limits, uniqueness on $(-\infty, 0)$, and the slope correction
  $a_{12} = -\lim_{\eta \to 0^-} g_2'(\eta) = \frac{5\pi - 2 + 2\log 2}{3\sqrt{2}\pi^{3/2}}$.

## Main declarations

- `CrossDiffusion.negative_perturbation_hierarchy`
- `CrossDiffusion.negEtaG1`, `CrossDiffusion.negEtaG1_def`, `CrossDiffusion.negEtaG1_apply`
- `CrossDiffusion.negEtaF1`, `CrossDiffusion.negEtaF1_def`, `CrossDiffusion.negEtaF1_apply`
- `CrossDiffusion.negEtaG2`, `CrossDiffusion.negEtaG2_def`, `CrossDiffusion.negEtaG2_apply`
- `CrossDiffusion.a11Const`, `CrossDiffusion.a11Const_def`
- `CrossDiffusion.a12Const`, `CrossDiffusion.a12Const_def`
- `CrossDiffusion.a12PrintedConst`, `CrossDiffusion.a12PrintedConst_def`
- `CrossDiffusion.hasDerivAt_negEtaG1`, `CrossDiffusion.negEtaG1_ode`,
  `CrossDiffusion.negEtaG1_zero`, `CrossDiffusion.tendsto_negEtaG1_atBot`,
  `CrossDiffusion.neg_deriv_negEtaG1_zero`, `CrossDiffusion.eq_negEtaG1_of_ode`
- `CrossDiffusion.hasDerivAt_negEtaF1`, `CrossDiffusion.negEtaF1_ode`,
  `CrossDiffusion.tendsto_negEtaF1_nhdsLT_zero`, `CrossDiffusion.tendsto_negEtaF1_atBot`
- `CrossDiffusion.negEtaG2Deriv`, `CrossDiffusion.negEtaG2Deriv_def`,
  `CrossDiffusion.negEtaG2Deriv_apply`, `CrossDiffusion.hasDerivAt_negEtaG2`,
  `CrossDiffusion.negEtaG2_ode`, `CrossDiffusion.tendsto_negEtaG2_atBot`,
  `CrossDiffusion.tendsto_negEtaG2_nhdsLT_zero`, `CrossDiffusion.eq_negEtaG2_of_ode`,
  `CrossDiffusion.tendsto_neg_deriv_negEtaG2_nhdsLT_zero`,
  `CrossDiffusion.a12PrintedConst_lt_a12Const`

## Source correspondence

- `article.tex` (Section 3.1, lines 238–289, Eq. (16)–(21)):
  - Perturbation expansion and hierarchy (Eq. (17)–(18)): `negative_perturbation_hierarchy`.
  - First-order profiles (Eq. (19a), `\label{eq:negativeSolutionFirst}`): `negEtaG1`, `negEtaF1`,
    `hasDerivAt_negEtaG1`, `negEtaG1_ode`, `negEtaG1_zero`, `tendsto_negEtaG1_atBot`,
    `eq_negEtaG1_of_ode`, `hasDerivAt_negEtaF1`, `negEtaF1_ode`, `tendsto_negEtaF1_nhdsLT_zero`,
    `tendsto_negEtaF1_atBot`.
  - Second-order profile (Eq. (19b), `\label{eq:negativeExpansionSolution}`): `negEtaG2`,
    `negEtaG2Deriv`, `hasDerivAt_negEtaG2`, `negEtaG2_ode`, `tendsto_negEtaG2_atBot`,
    `tendsto_negEtaG2_nhdsLT_zero`, `eq_negEtaG2_of_ode`.
  - Slope coefficients at $\eta = 0^-$ (Eq. (20)–(21), `\label{eq:a1Terms}`): `a11Const`,
    `a12Const`, `a12PrintedConst`, `neg_deriv_negEtaG1_zero`,
    `tendsto_neg_deriv_negEtaG2_nhdsLT_zero`, `a12PrintedConst_lt_a12Const`.

-/

@[expose] public section

namespace Papers.arxiv_2606_15228

open Filter Set
open scoped Topology

/-! ### Perturbation hierarchy -/

/-- Second-order perturbation hierarchy for the similarity ODE system near $f = g = 1$: if
$(f_1, g_1)$ and $(f_2, g_2)$ satisfy the first- and second-order linear equations at $\eta$ on an
open neighborhood $S \ni \eta$, then $f_\delta = 1 + \delta f_1 + \delta^2 f_2$ and
$g_\delta = 1 + \delta g_1 + \delta^2 g_2$ satisfy $f_\delta(\eta) - \eta f_\delta'(\eta) =
g_\delta(\eta)$ identically and $(f_\delta g_\delta')'(\eta) + \eta g_\delta'(\eta)$ leaves only
$O(\delta^3)$ and $O(\delta^4)$ remainder terms. -/
theorem negative_perturbation_hierarchy {S : Set ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ} {η δ : ℝ}
    (hS : IsOpen S) (hη : η ∈ S)
    (hf₁ : DifferentiableOn ℝ f₁ S) (hf₂ : DifferentiableOn ℝ f₂ S)
    (hg₁ : DifferentiableOn ℝ g₁ S) (hg₂ : DifferentiableOn ℝ g₂ S)
    (hg₁' : DifferentiableAt ℝ (deriv g₁) η) (hg₂' : DifferentiableAt ℝ (deriv g₂) η)
    (hf₁_eq : f₁ η - η * deriv f₁ η = g₁ η)
    (hf₂_eq : f₂ η - η * deriv f₂ η = g₂ η)
    (hg₁_ode : deriv (deriv g₁) η + η * deriv g₁ η = 0)
    (hg₂_ode : deriv (deriv g₂) η + η * deriv g₂ η = -deriv (fun ξ ↦ f₁ ξ * deriv g₁ ξ) η) :
    let fδ : ℝ → ℝ := fun ξ ↦ 1 + δ * f₁ ξ + δ ^ 2 * f₂ ξ
    let gδ : ℝ → ℝ := fun ξ ↦ 1 + δ * g₁ ξ + δ ^ 2 * g₂ ξ
    fδ η - η * deriv fδ η = gδ η ∧
      deriv (fun ξ ↦ fδ ξ * deriv gδ ξ) η + η * deriv gδ η =
        δ ^ 3 * deriv (fun ξ ↦ f₁ ξ * deriv g₂ ξ + f₂ ξ * deriv g₁ ξ) η +
          δ ^ 4 * deriv (fun ξ ↦ f₂ ξ * deriv g₂ ξ) η := by
  intro fδ gδ
  have hf₁_at : DifferentiableAt ℝ f₁ η := hf₁.differentiableAt (hS.mem_nhds hη)
  have hf₂_at : DifferentiableAt ℝ f₂ η := hf₂.differentiableAt (hS.mem_nhds hη)
  have hdfδ : HasDerivAt fδ (δ * deriv f₁ η + δ ^ 2 * deriv f₂ η) η := by
    have h1 := ((hasDerivAt_const η (1 : ℝ)).add (hf₁_at.hasDerivAt.const_mul δ)).add
      (hf₂_at.hasDerivAt.const_mul (δ ^ 2))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_) |>.congr_deriv ?_
    · dsimp [fδ]
    · simp
  have hdgδ_on : ∀ ξ ∈ S, HasDerivAt gδ (δ * deriv g₁ ξ + δ ^ 2 * deriv g₂ ξ) ξ := by
    intro ξ hξ
    have hg₁_ξ : DifferentiableAt ℝ g₁ ξ := hg₁.differentiableAt (hS.mem_nhds hξ)
    have hg₂_ξ : DifferentiableAt ℝ g₂ ξ := hg₂.differentiableAt (hS.mem_nhds hξ)
    have h1 := ((hasDerivAt_const ξ (1 : ℝ)).add (hg₁_ξ.hasDerivAt.const_mul δ)).add
      (hg₂_ξ.hasDerivAt.const_mul (δ ^ 2))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · dsimp [gδ]
    · simp
  have hdgδ_η : deriv gδ η = δ * deriv g₁ η + δ ^ 2 * deriv g₂ η := (hdgδ_on η hη).deriv
  have hf₁g₁_at : DifferentiableAt ℝ (fun ξ ↦ f₁ ξ * deriv g₁ ξ) η := hf₁_at.mul hg₁'
  have hf₁g₂_at : DifferentiableAt ℝ (fun ξ ↦ f₁ ξ * deriv g₂ ξ) η := hf₁_at.mul hg₂'
  have hf₂g₁_at : DifferentiableAt ℝ (fun ξ ↦ f₂ ξ * deriv g₁ ξ) η := hf₂_at.mul hg₁'
  have hf₂g₂_at : DifferentiableAt ℝ (fun ξ ↦ f₂ ξ * deriv g₂ ξ) η := hf₂_at.mul hg₂'
  have hcomb_at : DifferentiableAt ℝ (fun ξ ↦ f₁ ξ * deriv g₂ ξ + f₂ ξ * deriv g₁ ξ) η :=
    hf₁g₂_at.add hf₂g₁_at
  let rhs : ℝ → ℝ := fun ξ ↦
    δ * deriv g₁ ξ + δ ^ 2 * (deriv g₂ ξ + f₁ ξ * deriv g₁ ξ) +
      δ ^ 3 * (f₁ ξ * deriv g₂ ξ + f₂ ξ * deriv g₁ ξ) +
      δ ^ 4 * (f₂ ξ * deriv g₂ ξ)
  have hev : (fun ξ ↦ fδ ξ * deriv gδ ξ) =ᶠ[𝓝 η] rhs := by
    filter_upwards [hS.mem_nhds hη] with ξ hξ
    rw [(hdgδ_on ξ hξ).deriv]
    dsimp [fδ, rhs]
    ring
  have hdrhs : HasDerivAt rhs
      (δ * deriv (deriv g₁) η +
        δ ^ 2 * (deriv (deriv g₂) η + deriv (fun ξ ↦ f₁ ξ * deriv g₁ ξ) η) +
        δ ^ 3 * deriv (fun ξ ↦ f₁ ξ * deriv g₂ ξ + f₂ ξ * deriv g₁ ξ) η +
        δ ^ 4 * deriv (fun ξ ↦ f₂ ξ * deriv g₂ ξ) η) η := by
    have h1 := hg₁'.hasDerivAt.const_mul δ
    have h2 := (hg₂'.hasDerivAt.add hf₁g₁_at.hasDerivAt).const_mul (δ ^ 2)
    have h3 := hcomb_at.hasDerivAt.const_mul (δ ^ 3)
    have h4 := hf₂g₂_at.hasDerivAt.const_mul (δ ^ 4)
    have hsum := ((h1.add h2).add h3).add h4
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by dsimp [rhs])
  have hd_prod : deriv (fun ξ ↦ fδ ξ * deriv gδ ξ) η =
      δ * deriv (deriv g₁) η +
        δ ^ 2 * (deriv (deriv g₂) η + deriv (fun ξ ↦ f₁ ξ * deriv g₁ ξ) η) +
        δ ^ 3 * deriv (fun ξ ↦ f₁ ξ * deriv g₂ ξ + f₂ ξ * deriv g₁ ξ) η +
        δ ^ 4 * deriv (fun ξ ↦ f₂ ξ * deriv g₂ ξ) η :=
    (hdrhs.congr_of_eventuallyEq hev).deriv
  refine ⟨?_, ?_⟩
  · rw [hdfδ.deriv]
    dsimp [fδ, gδ]
    linear_combination δ * hf₁_eq + δ ^ 2 * hf₂_eq
  · rw [hd_prod, hdgδ_η]
    linear_combination δ * hg₁_ode + δ ^ 2 * hg₂_ode

/-! ### Explicit perturbation profiles and slope constants -/

/-- First-order velocity perturbation profile on the negative half-line:
$g_1(\eta) = -(1 + \mathrm{erf}(\eta / \sqrt{2}))$. -/
noncomputable def negEtaG1 (η : ℝ) : ℝ :=
  -(1 + TauCeti.Real.erf (η / √2))

/-- Definitional unfolding lemma for `CrossDiffusion.negEtaG1`. -/
lemma negEtaG1_def : negEtaG1 = fun η : ℝ ↦ -(1 + TauCeti.Real.erf (η / √2)) := rfl

/-- Pointwise evaluation of `CrossDiffusion.negEtaG1`. -/
@[simp, grind =]
lemma negEtaG1_apply (η : ℝ) : negEtaG1 η = -(1 + TauCeti.Real.erf (η / √2)) := rfl

/-- First-order diffusivity perturbation profile on the negative half-line:
$f_1(\eta) = \frac{\eta}{\sqrt{2\pi}} \mathrm{Ei}\left(-\frac{\eta^2}{2}\right) - 1 -
\mathrm{erf}\left(\frac{\eta}{\sqrt{2}}\right)$. -/
noncomputable def negEtaF1 (η : ℝ) : ℝ :=
  η / √(2 * Real.pi) * Real.cauchyExpIntegral (-(η ^ 2 / 2)) - 1 - TauCeti.Real.erf (η / √2)

/-- Definitional unfolding lemma for `CrossDiffusion.negEtaF1`. -/
lemma negEtaF1_def :
    negEtaF1 = fun η : ℝ ↦
      η / √(2 * Real.pi) * Real.cauchyExpIntegral (-(η ^ 2 / 2)) - 1 -
        TauCeti.Real.erf (η / √2) := rfl

/-- Pointwise evaluation of `CrossDiffusion.negEtaF1`. -/
@[simp, grind =]
lemma negEtaF1_apply (η : ℝ) :
    negEtaF1 η =
      η / √(2 * Real.pi) * Real.cauchyExpIntegral (-(η ^ 2 / 2)) - 1 -
        TauCeti.Real.erf (η / √2) := rfl

/-- Second-order velocity perturbation profile on the negative half-line solving
$g_2'' + \eta g_2' = -(f_1 g_1')'$ with $g_2(-\infty) = 0$ and $g_2(0^-) = 0$. -/
noncomputable def negEtaG2 (η : ℝ) : ℝ :=
  (1 + TauCeti.Real.erf (η / √2)) *
      (-Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) - 1 / 3 + 1 / (3 * Real.pi) -
        Real.log 2 / (3 * Real.pi)) -
    (1 / 3) * TauCeti.Real.erf (η / √2) ^ 2 +
    Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1) / (3 * Real.pi) *
      Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
    Real.cauchyExpIntegral (-(η ^ 2)) / (3 * Real.pi) -
    Real.exp (-(η ^ 2)) / (3 * Real.pi) + 1 / 3

/-- Definitional unfolding lemma for `CrossDiffusion.negEtaG2`. -/
lemma negEtaG2_def :
    negEtaG2 = fun η : ℝ ↦
      (1 + TauCeti.Real.erf (η / √2)) *
          (-Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) - 1 / 3 + 1 / (3 * Real.pi) -
            Real.log 2 / (3 * Real.pi)) -
        (1 / 3) * TauCeti.Real.erf (η / √2) ^ 2 +
        Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
        Real.cauchyExpIntegral (-(η ^ 2)) / (3 * Real.pi) -
        Real.exp (-(η ^ 2)) / (3 * Real.pi) + 1 / 3 := rfl

/-- Pointwise evaluation of `CrossDiffusion.negEtaG2`. -/
@[simp, grind =]
lemma negEtaG2_apply (η : ℝ) :
    negEtaG2 η =
      (1 + TauCeti.Real.erf (η / √2)) *
          (-Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) - 1 / 3 + 1 / (3 * Real.pi) -
            Real.log 2 / (3 * Real.pi)) -
        (1 / 3) * TauCeti.Real.erf (η / √2) ^ 2 +
        Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
        Real.cauchyExpIntegral (-(η ^ 2)) / (3 * Real.pi) -
        Real.exp (-(η ^ 2)) / (3 * Real.pi) + 1 / 3 := rfl

/-- Leading-order slope constant $a_{11} = \sqrt{2 / \pi}$ at $\eta = 0^-$. -/
noncomputable def a11Const : ℝ := √(2 / Real.pi)

/-- Definitional unfolding lemma for `CrossDiffusion.a11Const`. -/
lemma a11Const_def : a11Const = √(2 / Real.pi) := rfl

/-- True second-order slope correction constant
$a_{12} = (5\pi - 2 + 2\log 2)/(3\sqrt{2}\pi^{3/2})$ obtained by differentiating
`CrossDiffusion.negEtaG2` and taking $\eta \to 0^-$. -/
noncomputable def a12Const : ℝ :=
  (5 * Real.pi - 2 + 2 * Real.log 2) / (3 * √2 * Real.pi ^ (3 / 2 : ℝ))

/-- Definitional unfolding lemma for `CrossDiffusion.a12Const`. -/
lemma a12Const_def :
    a12Const = (5 * Real.pi - 2 + 2 * Real.log 2) / (3 * √2 * Real.pi ^ (3 / 2 : ℝ)) := rfl

/-- Variant constant $(5\pi - 2 - 2\log 2)/(3\sqrt{2}\pi^{3/2})$ with flipped sign on $2\log 2$,
differing from `CrossDiffusion.a12Const` by $4\log 2 / (3\sqrt{2}\pi^{3/2})$. -/
noncomputable def a12PrintedConst : ℝ :=
  (5 * Real.pi - 2 - 2 * Real.log 2) / (3 * √2 * Real.pi ^ (3 / 2 : ℝ))

/-- Definitional unfolding lemma for `CrossDiffusion.a12PrintedConst`. -/
lemma a12PrintedConst_def :
    a12PrintedConst =
      (5 * Real.pi - 2 - 2 * Real.log 2) / (3 * √2 * Real.pi ^ (3 / 2 : ℝ)) := rfl

/-! ### Elementary calculus and limit helpers -/

private lemma two_div_sqrt_two_pi : 2 / √(2 * Real.pi) = √(2 / Real.pi) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) Real.pi
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hπne : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [Real.sqrt_div (by norm_num), hsqrt]
  field_simp [h2ne, hπne]
  nlinarith [h2]

private lemma pi_rpow_three_halves : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma a12Const_eq_linear :
    a12Const =
      (1 - 2 * (-1 / 3 + 1 / (3 * Real.pi) - Real.log 2 / (3 * Real.pi))) / √(2 * Real.pi) := by
  have hsqrt : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) Real.pi
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hπne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsπne : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [a12Const_def, pi_rpow_three_halves, hsqrt]
  field_simp [h2ne, hπne, hsπne]
  ring

private lemma hasDerivAt_erf_div_sqrt_two (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erf (x / √2))
      (√(2 / Real.pi) * Real.exp (-(η ^ 2 / 2))) η := by
  have h1 := (TauCeti.Real.hasDerivAt_erf (η / √2)).comp η ((hasDerivAt_id η).div_const √2)
  refine h1.congr_deriv ?_
  have hsq : (η / √2) ^ 2 = η ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have h2ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hπne : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [hsq, Real.sqrt_div (by norm_num)]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2ne, hπne]
  nlinarith [h2]

private lemma hasDerivAt_exp_neg_sq_half (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) (-η * Real.exp (-(η ^ 2 / 2))) η := by
  have h1 := (((hasDerivAt_pow 2 η).div_const 2).fun_neg).exp
  refine h1.congr_deriv ?_
  ring

private lemma hasDerivAt_exp_neg_sq (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2))) (-2 * η * Real.exp (-(η ^ 2))) η := by
  have h1 := ((hasDerivAt_pow 2 η).fun_neg).exp
  refine h1.congr_deriv ?_
  ring

private lemma hasDerivAt_cauchyExpIntegral_neg_sq_half {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.cauchyExpIntegral (-(x ^ 2 / 2)))
      (2 * Real.exp (-(η ^ 2 / 2)) / η) η := by
  have hne : -(η ^ 2 / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hη) (by norm_num))
  have h1 := (Real.hasDerivAt_cauchyExpIntegral hne).comp η
    (((hasDerivAt_pow 2 η).div_const 2).fun_neg)
  refine h1.congr_deriv ?_
  field_simp [hη]
  ring

private lemma hasDerivAt_cauchyExpIntegral_neg_sq {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.cauchyExpIntegral (-(x ^ 2)))
      (2 * Real.exp (-(η ^ 2)) / η) η := by
  have hne : -(η ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hη)
  have h1 := (Real.hasDerivAt_cauchyExpIntegral hne).comp η ((hasDerivAt_pow 2 η).fun_neg)
  refine h1.congr_deriv ?_
  field_simp [hη]
  ring

private lemma exp_neg_sq_half_sq (η : ℝ) :
    Real.exp (-(η ^ 2 / 2)) ^ 2 = Real.exp (-(η ^ 2)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma tendsto_erf_div_sqrt_two_atBot :
    Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) atBot (𝓝 (-1)) :=
  TauCeti.Real.tendsto_erf_atBot.comp (tendsto_id.atBot_div_const (by positivity))

private lemma tendsto_erf_div_sqrt_two_zero :
    Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) :=
    TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)
  simpa [TauCeti.Real.erf_zero] using (hc.continuousAt (x := 0)).tendsto

private lemma tendsto_exp_neg_sq_half_atBot :
    Tendsto (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2))) atBot (𝓝 0) := by
  have hsq : Tendsto (fun η : ℝ ↦ η ^ 2) atBot atTop := by
    have h1 := (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_neg_atBot_atTop
    exact h1.congr fun η ↦ by simp
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num)))

private lemma tendsto_exp_neg_sq_atBot :
    Tendsto (fun η : ℝ ↦ Real.exp (-(η ^ 2))) atBot (𝓝 0) := by
  have hsq : Tendsto (fun η : ℝ ↦ η ^ 2) atBot atTop := by
    have h1 := (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_neg_atBot_atTop
    exact h1.congr fun η ↦ by simp
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)

private lemma tendsto_exp_neg_sq_half_mul_atBot :
    Tendsto (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2)) * η) atBot (𝓝 0) := by
  have hmaj : Tendsto (fun η : ℝ ↦ 2 / (-η)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
  have hpos : 0 < -η := neg_pos.mpr hη
  have harg : 0 < η ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hη.ne) (by norm_num)
  have hexp_ge : η ^ 2 / 2 ≤ Real.exp (η ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (η ^ 2 / 2)]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonpos hη.le,
    Real.exp_neg, inv_mul_eq_div]
  calc -η / Real.exp (η ^ 2 / 2)
    _ ≤ -η / (η ^ 2 / 2) := div_le_div_of_nonneg_left hpos.le harg hexp_ge
    _ = 2 / -η := by field_simp [hη.ne]

private lemma tendsto_mul_cauchyExpIntegral_neg_sq_half_atBot :
    Tendsto (fun η : ℝ ↦ η * Real.cauchyExpIntegral (-(η ^ 2 / 2))) atBot (𝓝 0) := by
  have hmaj : Tendsto (fun η : ℝ ↦ 2 / (-η)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
  have harg : 0 < η ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hη.ne) (by norm_num)
  have heq : Real.cauchyExpIntegral (-(η ^ 2 / 2)) = -Real.expIntegralE1 (η ^ 2 / 2) := by
    simpa only [neg_neg] using
      Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg (neg_lt_zero.mpr harg)
  have hE1_pos : 0 < Real.expIntegralE1 (η ^ 2 / 2) := Real.expIntegralE1_pos harg
  have hE1_le : Real.expIntegralE1 (η ^ 2 / 2) ≤ Real.exp (-(η ^ 2 / 2)) / (η ^ 2 / 2) :=
    Real.expIntegralE1_le_exp_neg_div harg
  have hexp_le : Real.exp (-(η ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [norm_mul, heq, norm_neg, Real.norm_of_nonpos hη.le, Real.norm_of_nonneg hE1_pos.le]
  calc -η * Real.expIntegralE1 (η ^ 2 / 2)
    _ ≤ -η * (1 / (η ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left
        (hE1_le.trans (div_le_div_of_nonneg_right hexp_le harg.le)) (neg_pos.mpr hη).le
    _ = 2 / -η := by field_simp [hη.ne]

private lemma tendsto_mul_cauchyExpIntegral_neg_sq_half_zero :
    Tendsto (fun η : ℝ ↦ η * Real.cauchyExpIntegral (-(η ^ 2 / 2))) (𝓝[≠] 0) (𝓝 0) := by
  have hlim : Tendsto
      (fun η : ℝ ↦
        η * Real.eulerMascheroniConstant + 2 * (η * Real.log η) - Real.log 2 * η +
          η * Real.expIntegralSeries (-(η ^ 2 / 2)))
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ η * Real.eulerMascheroniConstant) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const Real.eulerMascheroniConstant
    have h2 : Tendsto (fun η : ℝ ↦ 2 * (η * Real.log η)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (Real.continuous_mul_log.continuousAt (x := 0)).tendsto
    have h3 : Tendsto (fun η : ℝ ↦ Real.log 2 * η) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (Real.log 2)
    have h4 : Tendsto (fun η : ℝ ↦ η * Real.expIntegralSeries (-(η ^ 2 / 2))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ ↦ Real.expIntegralSeries (-(η ^ 2 / 2))) :=
        Real.differentiable_expIntegralSeries.continuous.comp
          ((continuous_pow 2).div_const 2).neg
      simpa [Real.expIntegralSeries_zero] using
        (tendsto_id (x := 𝓝 (0 : ℝ))).mul (hc.continuousAt (x := 0)).tendsto
    simpa using (((h1.add h2).sub h3).add h4).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : η ≠ 0)
  have hne : -(η ^ 2 / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hη) (by norm_num))
  rw [Real.cauchyExpIntegral_of_ne_zero hne, abs_neg, abs_of_pos (by positivity),
    Real.log_div (pow_ne_zero 2 hη) (by norm_num), Real.log_pow]
  norm_num
  ring

private lemma tendsto_sq_mul_cauchyExpIntegral_neg_sq_half_zero :
    Tendsto (fun η : ℝ ↦ η ^ 2 * Real.cauchyExpIntegral (-(η ^ 2 / 2))) (𝓝[≠] 0) (𝓝 0) := by
  have h := (tendsto_id.mono_left nhdsWithin_le_nhds).mul
    tendsto_mul_cauchyExpIntegral_neg_sq_half_zero
  simpa [sq, mul_assoc] using h

private lemma tendsto_cauchyExpIntegral_diff_zero :
    Tendsto
      (fun η : ℝ ↦ Real.cauchyExpIntegral (-(η ^ 2)) - Real.cauchyExpIntegral (-(η ^ 2 / 2)))
      (𝓝[≠] 0) (𝓝 (Real.log 2)) := by
  have hlim : Tendsto
      (fun η : ℝ ↦
        Real.log 2 + Real.expIntegralSeries (-(η ^ 2)) -
          Real.expIntegralSeries (-(η ^ 2 / 2)))
      (𝓝[≠] 0) (𝓝 (Real.log 2)) := by
    have hS1 : Tendsto (fun η : ℝ ↦ Real.expIntegralSeries (-(η ^ 2))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ ↦ Real.expIntegralSeries (-(η ^ 2))) :=
        Real.differentiable_expIntegralSeries.continuous.comp (continuous_pow 2).neg
      simpa [Real.expIntegralSeries_zero] using (hc.continuousAt (x := 0)).tendsto
    have hS2 : Tendsto (fun η : ℝ ↦ Real.expIntegralSeries (-(η ^ 2 / 2))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun η : ℝ ↦ Real.expIntegralSeries (-(η ^ 2 / 2))) :=
        Real.differentiable_expIntegralSeries.continuous.comp
          ((continuous_pow 2).div_const 2).neg
      simpa [Real.expIntegralSeries_zero] using (hc.continuousAt (x := 0)).tendsto
    simpa using ((tendsto_const_nhds.add hS1).sub hS2).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : η ≠ 0)
  have hne1 : -(η ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hη)
  have hne2 : -(η ^ 2 / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hη) (by norm_num))
  rw [Real.cauchyExpIntegral_of_ne_zero hne1, Real.cauchyExpIntegral_of_ne_zero hne2,
    abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
    Real.log_div (pow_ne_zero 2 hη) (by norm_num)]
  ring

/-! ### First-order profile `negEtaG1` -/

/-- Derivative of `CrossDiffusion.negEtaG1` at every point $\eta \in \mathbb{R}$:
$g_1'(\eta) = -\sqrt{2/\pi}\, e^{-\eta^2/2}$. -/
theorem hasDerivAt_negEtaG1 (η : ℝ) :
    HasDerivAt negEtaG1 (-√(2 / Real.pi) * Real.exp (-(η ^ 2 / 2))) η := by
  have hd := ((hasDerivAt_const η (1 : ℝ)).add (hasDerivAt_erf_div_sqrt_two η)).neg
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [negEtaG1_apply]
  · ring

/-- Differential equation satisfied by `CrossDiffusion.negEtaG1` on all of $\mathbb{R}$:
$g_1''(\eta) + \eta g_1'(\eta) = 0$. -/
theorem negEtaG1_ode (η : ℝ) : deriv (deriv negEtaG1) η + η * deriv negEtaG1 η = 0 := by
  have hd1 : deriv negEtaG1 = fun x : ℝ ↦ -√(2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) :=
    funext fun x ↦ (hasDerivAt_negEtaG1 x).deriv
  have hd2 : HasDerivAt (deriv negEtaG1) (η * √(2 / Real.pi) * Real.exp (-(η ^ 2 / 2))) η := by
    rw [hd1]
    exact ((hasDerivAt_exp_neg_sq_half η).const_mul (-√(2 / Real.pi))).congr_deriv (by ring)
  rw [hd2.deriv, hd1]
  ring

/-- Value of `CrossDiffusion.negEtaG1` at the singular point $\eta = 0$: $g_1(0) = -1$. -/
theorem negEtaG1_zero : negEtaG1 0 = -1 := by
  simp [negEtaG1_apply, TauCeti.Real.erf_zero]

/-- Far-field limit of `CrossDiffusion.negEtaG1` as $\eta \to -\infty$:
$\lim_{\eta \to -\infty} g_1(\eta) = 0$. -/
theorem tendsto_negEtaG1_atBot : Tendsto negEtaG1 atBot (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_erf_div_sqrt_two_atBot).neg
  rw [show -(1 + -1 : ℝ) = 0 by norm_num] at h
  refine h.congr fun η ↦ ?_
  rw [negEtaG1_apply]

/-- Slope of `CrossDiffusion.negEtaG1` at the origin: $-g_1'(0) = a_{11} = \sqrt{2/\pi}$. -/
theorem neg_deriv_negEtaG1_zero : -deriv negEtaG1 0 = a11Const := by
  rw [(hasDerivAt_negEtaG1 0).deriv, a11Const_def]
  norm_num

private lemma eq_const_mul_negEtaG1_add_of_ode {h : ℝ → ℝ}
    (hh_diff : DifferentiableOn ℝ h (Iio 0))
    (hh'_diff : DifferentiableOn ℝ (deriv h) (Iio 0))
    (hh_ode : ∀ η < 0, deriv (deriv h) η + η * deriv h η = 0) :
    ∃ α K : ℝ, ∀ η < 0, h η = α * negEtaG1 η + K := by
  let φ : ℝ → ℝ := fun η ↦ Real.exp (η ^ 2 / 2) * deriv h η
  have hφ_deriv : ∀ η ∈ Iio (0 : ℝ), HasDerivAt φ 0 η := by
    intro η (hη : η < 0)
    have hh'_at : DifferentiableAt ℝ (deriv h) η :=
      hh'_diff.differentiableAt (isOpen_Iio.mem_nhds hη)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) (Real.exp (η ^ 2 / 2) * η) η := by
      have h1 := ((hasDerivAt_pow 2 η).div_const 2).exp
      refine h1.congr_deriv ?_
      ring
    have hprod := hexp.mul hh'_at.hasDerivAt
    refine hprod.congr_deriv ?_
    have hode := hh_ode η hη
    linear_combination Real.exp (η ^ 2 / 2) * hode
  obtain ⟨C, hC⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero (convex_Iio 0).isPreconnected
    (fun η hη ↦ (hφ_deriv η hη).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ (hφ_deriv η hη).deriv)
  let α : ℝ := -C / √(2 / Real.pi)
  have hsqrt : √(2 / Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  let ψ : ℝ → ℝ := fun η ↦ h η - α * negEtaG1 η
  have hψ_deriv : ∀ η ∈ Iio (0 : ℝ), HasDerivAt ψ 0 η := by
    intro η (hη : η < 0)
    have hh_at : DifferentiableAt ℝ h η := hh_diff.differentiableAt (isOpen_Iio.mem_nhds hη)
    have hg_at : HasDerivAt (fun x : ℝ ↦ α * negEtaG1 x)
        (α * (-√(2 / Real.pi) * Real.exp (-(η ^ 2 / 2)))) η :=
      (hasDerivAt_negEtaG1 η).const_mul α
    refine (hh_at.hasDerivAt.sub hg_at).congr_deriv ?_
    have hCη : Real.exp (η ^ 2 / 2) * deriv h η = C := hC η hη
    have hexp_pos : Real.exp (η ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hder : deriv h η = C * Real.exp (-(η ^ 2 / 2)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact eq_div_of_mul_eq hexp_pos (by linarith)
    rw [hder]
    have hC_eq : C = -α * √(2 / Real.pi) := by
      dsimp [α]
      field_simp [hsqrt]
    rw [hC_eq]
    ring
  obtain ⟨K, hK⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero (convex_Iio 0).isPreconnected
    (fun η hη ↦ (hψ_deriv η hη).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ (hψ_deriv η hη).deriv)
  refine ⟨α, K, fun η hη ↦ ?_⟩
  linarith [hK η hη]

/-- Uniqueness of `CrossDiffusion.negEtaG1` on $(-\infty, 0]$: any function $g$ continuous on
$(-\infty, 0]$, twice differentiable on $(-\infty, 0)$ with $g'' + \eta g' = 0$, $g(0) = -1$, and
$\lim_{\eta \to -\infty} g(\eta) = 0$ agrees with `CrossDiffusion.negEtaG1` on $(-\infty, 0]$. -/
theorem eq_negEtaG1_of_ode {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Iic 0))
    (hg_diff : DifferentiableOn ℝ g (Iio 0))
    (hg'_diff : DifferentiableOn ℝ (deriv g) (Iio 0))
    (hg_ode : ∀ η < 0, deriv (deriv g) η + η * deriv g η = 0)
    (hg_zero : g 0 = -1)
    (hg_bot : Tendsto g atBot (𝓝 0)) :
    EqOn g negEtaG1 (Iic 0) := by
  obtain ⟨α, K, hαK⟩ := eq_const_mul_negEtaG1_add_of_ode hg_diff hg'_diff hg_ode
  have hev_bot : g =ᶠ[atBot] fun η : ℝ ↦ α * negEtaG1 η + K := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
    exact hαK η hη
  have hlim_bot : Tendsto (fun η : ℝ ↦ α * negEtaG1 η + K) atBot (𝓝 (α * 0 + K)) :=
    (tendsto_const_nhds.mul tendsto_negEtaG1_atBot).add tendsto_const_nhds
  have hK : K = 0 := by
    have h0 := tendsto_nhds_unique (hg_bot.congr' hev_bot) hlim_bot
    linarith
  have hev_lt : (fun η : ℝ ↦ α * negEtaG1 η + K) =ᶠ[𝓝[<] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
    exact (hαK η hη).symm
  have hg_lt : Tendsto g (𝓝[<] 0) (𝓝 (-1)) := by
    have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[Iic 0] 0 := nhdsWithin_mono 0 (fun _ hx ↦ le_of_lt hx)
    simpa [hg_zero] using (hg_cont 0 (by simp : (0 : ℝ) ∈ Iic 0)).mono_left hle
  have hG1_cont : Continuous negEtaG1 :=
    (TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)).const_add 1 |>.neg
  have hG1_lt : Tendsto (fun η : ℝ ↦ α * negEtaG1 η + K) (𝓝[<] 0) (𝓝 (α * (-1) + K)) := by
    have hc : Tendsto (fun η : ℝ ↦ α * negEtaG1 η + K) (𝓝 0) (𝓝 (α * negEtaG1 0 + K)) :=
      ((tendsto_const_nhds.mul (hG1_cont.continuousAt (x := 0)).tendsto).add tendsto_const_nhds)
    simpa [negEtaG1_zero] using hc.mono_left nhdsWithin_le_nhds
  have hα : α = 1 := by
    have h1 := tendsto_nhds_unique (hG1_lt.congr' hev_lt) hg_lt
    linarith
  intro η (hη : η ≤ 0)
  rcases eq_or_lt_of_le hη with rfl | hlt
  · rw [hg_zero, negEtaG1_zero]
  · rw [hαK η hlt, hα, hK, one_mul, add_zero]

/-! ### First-order diffusivity profile `negEtaF1` -/

/-- Derivative of `CrossDiffusion.negEtaF1` away from $\eta = 0$:
$f_1'(\eta) = \mathrm{Ei}(-\eta^2 / 2) / \sqrt{2\pi}$. -/
theorem hasDerivAt_negEtaF1 {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt negEtaF1 (Real.cauchyExpIntegral (-(η ^ 2 / 2)) / √(2 * Real.pi)) η := by
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x / √(2 * Real.pi)) (1 / √(2 * Real.pi)) η :=
    (hasDerivAt_id' η).div_const √(2 * Real.pi)
  have hd_ei := hasDerivAt_cauchyExpIntegral_neg_sq_half hη
  have hd_prod := hd_lin.fun_mul hd_ei
  have hd_erf := hasDerivAt_erf_div_sqrt_two η
  have hd := ((hd_prod.sub_const 1).fun_sub hd_erf).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (negEtaF1_apply x).symm)
  refine hd.congr_deriv ?_
  have h2 : η / √(2 * Real.pi) * (2 * Real.exp (-(η ^ 2 / 2)) / η) =
      √(2 / Real.pi) * Real.exp (-(η ^ 2 / 2)) := by
    rw [← two_div_sqrt_two_pi]
    field_simp [hη]
  rw [h2]
  ring

/-- First-order profile ODE identity away from $\eta = 0$:
$f_1(\eta) - \eta f_1'(\eta) = g_1(\eta)$. -/
theorem negEtaF1_ode {η : ℝ} (hη : η ≠ 0) : negEtaF1 η - η * deriv negEtaF1 η = negEtaG1 η := by
  rw [(hasDerivAt_negEtaF1 hη).deriv, negEtaF1_apply, negEtaG1_apply]
  ring

/-- Left-hand limit of `CrossDiffusion.negEtaF1` at the singular point:
$\lim_{\eta \to 0^-} f_1(\eta) = -1$. -/
theorem tendsto_negEtaF1_nhdsLT_zero : Tendsto negEtaF1 (𝓝[<] 0) (𝓝 (-1)) := by
  have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_lt hx)
  have h1 : Tendsto (fun η : ℝ ↦ η / √(2 * Real.pi) * Real.cauchyExpIntegral (-(η ^ 2 / 2)))
      (𝓝[<] 0) (𝓝 0) := by
    have hmul := ((tendsto_mul_cauchyExpIntegral_neg_sq_half_zero.mono_left hle).div_const
      √(2 * Real.pi))
    simpa [div_mul_eq_mul_div, zero_div] using hmul
  have h2 : Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) (𝓝[<] 0) (𝓝 0) :=
    tendsto_erf_div_sqrt_two_zero.mono_left nhdsWithin_le_nhds
  have h := ((h1.sub tendsto_const_nhds).sub h2).congr fun η ↦ (negEtaF1_apply η).symm
  simpa using h

/-- Far-field limit of `CrossDiffusion.negEtaF1` as $\eta \to -\infty$:
$\lim_{\eta \to -\infty} f_1(\eta) = 0$. -/
theorem tendsto_negEtaF1_atBot : Tendsto negEtaF1 atBot (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ ↦ η / √(2 * Real.pi) * Real.cauchyExpIntegral (-(η ^ 2 / 2)))
      atBot (𝓝 0) := by
    have hdiv := tendsto_mul_cauchyExpIntegral_neg_sq_half_atBot.div_const √(2 * Real.pi)
    simpa [div_mul_eq_mul_div, zero_div] using hdiv
  have h2 : Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) atBot (𝓝 (-1)) :=
    tendsto_erf_div_sqrt_two_atBot
  have h := ((h1.sub tendsto_const_nhds).sub h2).congr fun η ↦ (negEtaF1_apply η).symm
  simpa using h

/-! ### Second-order profile `negEtaG2` -/

/-- Closed-form derivative $g_2'(\eta)$ of the second-order profile `CrossDiffusion.negEtaG2` on
$\mathbb{R} \setminus \{0\}$. -/
noncomputable def negEtaG2Deriv (η : ℝ) : ℝ :=
  η * Real.exp (-(η ^ 2)) / (3 * Real.pi) +
    η * (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
      Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
    Real.exp (-(η ^ 2 / 2)) *
      (-a12Const + η ^ 2 / √(2 * Real.pi) +
        (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (η / √2))

/-- Definitional unfolding lemma for `CrossDiffusion.negEtaG2Deriv`. -/
lemma negEtaG2Deriv_def :
    negEtaG2Deriv = fun η : ℝ ↦
      η * Real.exp (-(η ^ 2)) / (3 * Real.pi) +
        η * (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
        Real.exp (-(η ^ 2 / 2)) *
          (-a12Const + η ^ 2 / √(2 * Real.pi) +
            (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (η / √2)) := rfl

/-- Pointwise evaluation of `CrossDiffusion.negEtaG2Deriv`. -/
@[simp, grind =]
lemma negEtaG2Deriv_apply (η : ℝ) :
    negEtaG2Deriv η =
      η * Real.exp (-(η ^ 2)) / (3 * Real.pi) +
        η * (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
        Real.exp (-(η ^ 2 / 2)) *
          (-a12Const + η ^ 2 / √(2 * Real.pi) +
            (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (η / √2)) := rfl

/-- Derivative of `CrossDiffusion.negEtaG2` away from $\eta = 0$:
`HasDerivAt negEtaG2 (negEtaG2Deriv η) η`. -/
theorem hasDerivAt_negEtaG2 {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt negEtaG2 (negEtaG2Deriv η) η := by
  let c : ℝ := -1 / 3 + 1 / (3 * Real.pi) - Real.log 2 / (3 * Real.pi)
  let p : ℝ → ℝ := fun x ↦ -Real.exp (-(x ^ 2 / 2)) * x / √(2 * Real.pi) + c
  have hdp : HasDerivAt p ((η ^ 2 - 1) * Real.exp (-(η ^ 2 / 2)) / √(2 * Real.pi)) η := by
    have hmul := (hasDerivAt_exp_neg_sq_half η).fun_neg.fun_mul (hasDerivAt_id' η)
    have hd := (hmul.div_const √(2 * Real.pi)).fun_add (hasDerivAt_const η c)
    refine hd.congr_deriv ?_
    ring
  have hd1 := ((hasDerivAt_const η (1 : ℝ)).fun_add (hasDerivAt_erf_div_sqrt_two η)).fun_mul hdp
  have hd2 := ((hasDerivAt_erf_div_sqrt_two η).fun_pow 2).const_mul (-(1 / 3 : ℝ))
  let q : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2)) * (x ^ 2 - 1) / (3 * Real.pi)
  have hdq : HasDerivAt q (η * (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi)) η := by
    have hmul := (hasDerivAt_exp_neg_sq_half η).fun_mul ((hasDerivAt_pow 2 η).sub_const 1)
    refine (hmul.div_const (3 * Real.pi)).congr_deriv ?_
    ring
  have hd3 := hdq.fun_mul (hasDerivAt_cauchyExpIntegral_neg_sq_half hη)
  have hd4 := (hasDerivAt_cauchyExpIntegral_neg_sq hη).div_const (3 * Real.pi)
  have hd5 := (hasDerivAt_exp_neg_sq η).div_const (3 * Real.pi)
  have htot := ((((hd1.fun_add hd2).fun_add hd3).fun_add hd4).fun_sub hd5).fun_add
    (hasDerivAt_const η (1 / 3 : ℝ))
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · dsimp only [negEtaG2_apply, p, q, c]
    ring
  · dsimp only [negEtaG2Deriv_apply, p, q, c, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [← two_div_sqrt_two_pi, a12Const_eq_linear, ← exp_neg_sq_half_sq η]
    have hs_sq : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hs_ne : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    generalize √(2 * Real.pi) = s at hs_sq hs_ne ⊢
    have hπ : Real.pi = s ^ 2 / 2 := by linarith
    rw [hπ]
    field_simp [hη, hs_ne]
    ring

private lemma hasDerivAt_negEtaG2Deriv {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt negEtaG2Deriv
      ((1 - 2 * η ^ 2) * Real.exp (-(η ^ 2)) / (3 * Real.pi) +
        (η ^ 4 - 6 * η ^ 2 + 3) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
        2 * (3 - η ^ 2) * Real.exp (-(η ^ 2)) / (3 * Real.pi) +
        (-η * Real.exp (-(η ^ 2 / 2))) *
          (-a12Const + η ^ 2 / √(2 * Real.pi) +
            (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (η / √2)) +
        Real.exp (-(η ^ 2 / 2)) *
          (2 * η / √(2 * Real.pi) +
            2 * η / √(2 * Real.pi) * TauCeti.Real.erf (η / √2) +
            (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) *
              (√(2 / Real.pi) * Real.exp (-(η ^ 2 / 2))))) η := by
  have hd_t1 : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-(x ^ 2)) / (3 * Real.pi))
      ((1 - 2 * η ^ 2) * Real.exp (-(η ^ 2)) / (3 * Real.pi)) η := by
    have hmul := (hasDerivAt_id' η).fun_mul (hasDerivAt_exp_neg_sq η)
    refine (hmul.div_const (3 * Real.pi)).congr_deriv ?_
    ring
  have hd_pref : HasDerivAt
      (fun x : ℝ ↦ x * (3 - x ^ 2) * Real.exp (-(x ^ 2 / 2)) / (3 * Real.pi))
      ((η ^ 4 - 6 * η ^ 2 + 3) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi)) η := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ x * (3 - x ^ 2)) (3 - 3 * η ^ 2) η := by
      have h1 := (hasDerivAt_id' η).fun_mul
        ((hasDerivAt_const η (3 : ℝ)).fun_sub (hasDerivAt_pow 2 η))
      refine h1.congr_deriv ?_
      ring
    have hmul := hpoly.fun_mul (hasDerivAt_exp_neg_sq_half η)
    refine (hmul.div_const (3 * Real.pi)).congr_deriv ?_
    ring
  have hd_t2 : HasDerivAt
      (fun x : ℝ ↦ x * (3 - x ^ 2) * Real.exp (-(x ^ 2 / 2)) / (3 * Real.pi) *
        Real.cauchyExpIntegral (-(x ^ 2 / 2)))
      ((η ^ 4 - 6 * η ^ 2 + 3) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)) +
        2 * (3 - η ^ 2) * Real.exp (-(η ^ 2)) / (3 * Real.pi)) η := by
    have hmul := hd_pref.fun_mul (hasDerivAt_cauchyExpIntegral_neg_sq_half hη)
    refine hmul.congr_deriv ?_
    rw [← exp_neg_sq_half_sq η]
    field_simp [hη]
  have hd_inner : HasDerivAt
      (fun x : ℝ ↦ -a12Const + x ^ 2 / √(2 * Real.pi) +
        (3 * x ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (x / √2))
      (2 * η / √(2 * Real.pi) +
        2 * η / √(2 * Real.pi) * TauCeti.Real.erf (η / √2) +
        (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) *
          (√(2 / Real.pi) * Real.exp (-(η ^ 2 / 2)))) η := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -a12Const + x ^ 2 / √(2 * Real.pi))
        (2 * η / √(2 * Real.pi)) η := by
      have h1 := (hasDerivAt_const η (-a12Const)).fun_add
        ((hasDerivAt_pow 2 η).div_const √(2 * Real.pi))
      refine h1.congr_deriv ?_
      ring
    have hcoeff : HasDerivAt (fun x : ℝ ↦ (3 * x ^ 2 - 7) / (3 * √(2 * Real.pi)))
        (2 * η / √(2 * Real.pi)) η := by
      have h1 := (((hasDerivAt_pow 2 η).const_mul (3 : ℝ)).sub_const 7).div_const
        (3 * √(2 * Real.pi))
      refine h1.congr_deriv ?_
      ring
    exact (hlin.fun_add (hcoeff.fun_mul (hasDerivAt_erf_div_sqrt_two η))).congr_deriv (by ring)
  have hd_t3 := (hasDerivAt_exp_neg_sq_half η).fun_mul hd_inner
  have hsum := (hd_t1.fun_add hd_t2).fun_add hd_t3
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · dsimp [negEtaG2Deriv_apply]
  · ring

/-- Forced linear ODE satisfied by `CrossDiffusion.negEtaG2` on $(-\infty, 0)$:
$g_2''(\eta) + \eta g_2'(\eta) = -(f_1 g_1')'(\eta)$. -/
theorem negEtaG2_ode {η : ℝ} (hη : η < 0) :
    deriv (deriv negEtaG2) η + η * deriv negEtaG2 η =
      -deriv (fun ξ ↦ negEtaF1 ξ * deriv negEtaG1 ξ) η := by
  have hev_g2' : deriv negEtaG2 =ᶠ[𝓝 η] negEtaG2Deriv := by
    filter_upwards [isOpen_ne.mem_nhds hη.ne] with ξ hξ
    exact (hasDerivAt_negEtaG2 hξ).deriv
  have hd_g2_η : deriv negEtaG2 η = negEtaG2Deriv η := (hasDerivAt_negEtaG2 hη.ne).deriv
  have hd2_g2 : deriv (deriv negEtaG2) η = deriv negEtaG2Deriv η :=
    hev_g2'.deriv_eq
  have hg1' : deriv negEtaG1 = fun x : ℝ ↦ -√(2 / Real.pi) * Real.exp (-(x ^ 2 / 2)) :=
    funext fun x ↦ (hasDerivAt_negEtaG1 x).deriv
  have hdg1' : HasDerivAt (deriv negEtaG1) (η * √(2 / Real.pi) * Real.exp (-(η ^ 2 / 2))) η := by
    rw [hg1']
    exact ((hasDerivAt_exp_neg_sq_half η).const_mul (-√(2 / Real.pi))).congr_deriv (by ring)
  have hd_f1g1' : HasDerivAt (fun ξ ↦ negEtaF1 ξ * deriv negEtaG1 ξ)
      ((Real.cauchyExpIntegral (-(η ^ 2 / 2)) / √(2 * Real.pi)) *
          (-√(2 / Real.pi) * Real.exp (-(η ^ 2 / 2))) +
        negEtaF1 η * (η * √(2 / Real.pi) * Real.exp (-(η ^ 2 / 2)))) η := by
    have hmul := (hasDerivAt_negEtaF1 hη.ne).fun_mul hdg1'
    refine hmul.congr_deriv ?_
    rw [hg1']
  rw [hd2_g2, (hasDerivAt_negEtaG2Deriv hη.ne).deriv, hd_g2_η, hd_f1g1'.deriv]
  dsimp only [negEtaG2Deriv_apply, negEtaF1_apply]
  rw [← two_div_sqrt_two_pi, ← exp_neg_sq_half_sq η]
  have hs_sq : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hs_ne : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  generalize √(2 * Real.pi) = s at hs_sq hs_ne ⊢
  have hπ : Real.pi = s ^ 2 / 2 := by linarith
  rw [hπ]
  field_simp [hs_ne]
  ring

/-- Far-field limit of `CrossDiffusion.negEtaG2` as $\eta \to -\infty$:
$\lim_{\eta \to -\infty} g_2(\eta) = 0$. -/
theorem tendsto_negEtaG2_atBot : Tendsto negEtaG2 atBot (𝓝 0) := by
  let c : ℝ := -1 / 3 + 1 / (3 * Real.pi) - Real.log 2 / (3 * Real.pi)
  have h1 : Tendsto
      (fun η : ℝ ↦ (1 + TauCeti.Real.erf (η / √2)) *
        (-Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) + c))
      atBot (𝓝 (0 * (0 + c))) := by
    have ha : Tendsto (fun η : ℝ ↦ 1 + TauCeti.Real.erf (η / √2)) atBot (𝓝 (1 + -1)) :=
      tendsto_const_nhds.add tendsto_erf_div_sqrt_two_atBot
    have hb : Tendsto (fun η : ℝ ↦ -Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) + c)
        atBot (𝓝 (0 + c)) := by
      have hb1 : Tendsto (fun η : ℝ ↦ -Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi))
          atBot (𝓝 0) := by
        simpa [neg_mul, neg_div] using
          (tendsto_exp_neg_sq_half_mul_atBot.div_const √(2 * Real.pi)).neg
      exact hb1.add tendsto_const_nhds
    simpa [add_neg_cancel] using ha.mul hb
  have h2 : Tendsto (fun η : ℝ ↦ -(1 / 3 : ℝ) * TauCeti.Real.erf (η / √2) ^ 2 + 1 / 3)
      atBot (𝓝 (-(1 / 3 : ℝ) * (-1) ^ 2 + 1 / 3)) :=
    ((tendsto_const_nhds.mul (tendsto_erf_div_sqrt_two_atBot.pow 2)).add tendsto_const_nhds)
  have h3 : Tendsto
      (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1) / (3 * Real.pi) *
        Real.cauchyExpIntegral (-(η ^ 2 / 2)))
      atBot (𝓝 0) := by
    have hmaj : Tendsto (fun η : ℝ ↦ (2 / (3 * Real.pi)) * Real.exp (-(η ^ 2))) atBot (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_exp_neg_sq_atBot
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
    have hη_neg : η < 0 := hη.trans_lt (by norm_num)
    have harg : 0 < η ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hη_neg.ne) (by norm_num)
    have heq : Real.cauchyExpIntegral (-(η ^ 2 / 2)) = -Real.expIntegralE1 (η ^ 2 / 2) := by
      simpa only [neg_neg] using
        Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg (neg_lt_zero.mpr harg)
    have hE1_pos : 0 < Real.expIntegralE1 (η ^ 2 / 2) := Real.expIntegralE1_pos harg
    have hE1_le : Real.expIntegralE1 (η ^ 2 / 2) ≤ Real.exp (-(η ^ 2 / 2)) / (η ^ 2 / 2) :=
      Real.expIntegralE1_le_exp_neg_div harg
    have hη2_ge : 1 ≤ η ^ 2 := by nlinarith
    have hη2_abs : |η ^ 2 - 1| ≤ η ^ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [norm_mul, norm_div, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 3 * Real.pi), heq, norm_neg,
      Real.norm_of_nonneg hE1_pos.le]
    calc Real.exp (-(η ^ 2 / 2)) * |η ^ 2 - 1| / (3 * Real.pi) * Real.expIntegralE1 (η ^ 2 / 2)
      _ ≤ Real.exp (-(η ^ 2 / 2)) * η ^ 2 / (3 * Real.pi) *
            (Real.exp (-(η ^ 2 / 2)) / (η ^ 2 / 2)) :=
        mul_le_mul
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hη2_abs (Real.exp_nonneg _)) (by positivity))
          hE1_le hE1_pos.le (by positivity)
      _ = 2 / (3 * Real.pi) * Real.exp (-(η ^ 2)) := by
        rw [← exp_neg_sq_half_sq η]
        field_simp [hη_neg.ne]
  have h4 : Tendsto (fun η : ℝ ↦ Real.cauchyExpIntegral (-(η ^ 2)) / (3 * Real.pi))
      atBot (𝓝 0) := by
    have hmaj : Tendsto (fun η : ℝ ↦ Real.exp (-(η ^ 2)) / (3 * Real.pi)) atBot (𝓝 0) := by
      simpa using tendsto_exp_neg_sq_atBot.div_const (3 * Real.pi)
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
    have harg : 0 < η ^ 2 := by nlinarith
    have hge1 : 1 ≤ η ^ 2 := by nlinarith
    have heq : Real.cauchyExpIntegral (-(η ^ 2)) = -Real.expIntegralE1 (η ^ 2) := by
      simpa only [neg_neg] using
        Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg (neg_lt_zero.mpr harg)
    have hE1_pos : 0 < Real.expIntegralE1 (η ^ 2) := Real.expIntegralE1_pos harg
    have hE1_le : Real.expIntegralE1 (η ^ 2) ≤ Real.exp (-(η ^ 2)) / η ^ 2 :=
      Real.expIntegralE1_le_exp_neg_div harg
    rw [norm_div, heq, norm_neg, Real.norm_of_nonneg hE1_pos.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 3 * Real.pi)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact hE1_le.trans (div_le_self (Real.exp_nonneg _) hge1)
  have h5 : Tendsto (fun η : ℝ ↦ Real.exp (-(η ^ 2)) / (3 * Real.pi)) atBot (𝓝 0) := by
    simpa using tendsto_exp_neg_sq_atBot.div_const (3 * Real.pi)
  have htot := (((h1.add h2).add h3).add h4).sub h5
  have hlim : 0 * (0 + c) + (-(1 / 3 : ℝ) * (-1) ^ 2 + 1 / 3) + 0 + 0 - 0 = 0 := by norm_num
  rw [hlim] at htot
  refine htot.congr fun η ↦ ?_
  simp only [negEtaG2_apply, c]
  ring

/-- Left-hand limit of `CrossDiffusion.negEtaG2` at the singular point:
$\lim_{\eta \to 0^-} g_2(\eta) = 0$. -/
theorem tendsto_negEtaG2_nhdsLT_zero : Tendsto negEtaG2 (𝓝[<] 0) (𝓝 0) := by
  have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_lt hx)
  let c : ℝ := -1 / 3 + 1 / (3 * Real.pi) - Real.log 2 / (3 * Real.pi)
  have h1 : Tendsto
      (fun η : ℝ ↦ (1 + TauCeti.Real.erf (η / √2)) *
        (-Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) + c) -
        (1 / 3 : ℝ) * TauCeti.Real.erf (η / √2) ^ 2 -
        Real.exp (-(η ^ 2)) / (3 * Real.pi) + 1 / 3)
      (𝓝[<] 0) (𝓝 (-Real.log 2 / (3 * Real.pi))) := by
    have hc_fn : Continuous (fun η : ℝ ↦ (1 + TauCeti.Real.erf (η / √2)) *
        (-Real.exp (-(η ^ 2 / 2)) * η / √(2 * Real.pi) + c) -
        (1 / 3 : ℝ) * TauCeti.Real.erf (η / √2) ^ 2 -
        Real.exp (-(η ^ 2)) / (3 * Real.pi) + 1 / 3) := by
      have herf : Continuous (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) :=
        TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)
      have hexp1 : Continuous (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2))) :=
        Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg
      have hexp2 : Continuous (fun η : ℝ ↦ Real.exp (-(η ^ 2))) :=
        Real.continuous_exp.comp (continuous_pow 2).neg
      fun_prop
    have hval := (hc_fn.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
    have h0 : (1 + TauCeti.Real.erf ((0 : ℝ) / √2)) *
        (-Real.exp (-((0 : ℝ) ^ 2 / 2)) * 0 / √(2 * Real.pi) + c) -
        (1 / 3 : ℝ) * TauCeti.Real.erf ((0 : ℝ) / √2) ^ 2 -
        Real.exp (-((0 : ℝ) ^ 2)) / (3 * Real.pi) + 1 / 3 = -Real.log 2 / (3 * Real.pi) := by
      simp only [zero_div, TauCeti.Real.erf_zero, add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, mul_zero, c]
      ring
    rwa [h0] at hval
  have h2 : Tendsto
      (fun η : ℝ ↦
        (1 + Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1)) / (3 * Real.pi) *
          Real.cauchyExpIntegral (-(η ^ 2 / 2)))
      (𝓝[<] 0) (𝓝 0) := by
    have hmaj : Tendsto
        (fun η : ℝ ↦ (3 / 2 : ℝ) * ‖η ^ 2 * Real.cauchyExpIntegral (-(η ^ 2 / 2))‖ / (3 * Real.pi))
        (𝓝[<] 0) (𝓝 0) := by
      have hsq := (tendsto_sq_mul_cauchyExpIntegral_neg_sq_half_zero.mono_left hle).norm
      simpa using ((tendsto_const_nhds.mul hsq).div_const (3 * Real.pi))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
    have h_one_sub : 0 ≤ 1 - Real.exp (-(η ^ 2 / 2)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have h_sub_le : 1 - Real.exp (-(η ^ 2 / 2)) ≤ η ^ 2 / 2 := by
      linarith [Real.add_one_le_exp (-(η ^ 2 / 2))]
    have h_exp_le : Real.exp (-(η ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hpref : |1 + Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1)| ≤ (3 / 2 : ℝ) * η ^ 2 := by
      have hid : 1 + Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1) =
          (1 - Real.exp (-(η ^ 2 / 2))) + η ^ 2 * Real.exp (-(η ^ 2 / 2)) := by ring
      rw [hid, abs_of_nonneg (add_nonneg h_one_sub (mul_nonneg (sq_nonneg η) (Real.exp_nonneg _)))]
      nlinarith [sq_nonneg η]
    rw [norm_mul, norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ 3 * Real.pi),
      norm_mul, Real.norm_of_nonneg (sq_nonneg η)]
    have hcalc : |1 + Real.exp (-(η ^ 2 / 2)) * (η ^ 2 - 1)| / (3 * Real.pi) *
          ‖Real.cauchyExpIntegral (-(η ^ 2 / 2))‖ ≤
        ((3 / 2 : ℝ) * η ^ 2) / (3 * Real.pi) * ‖Real.cauchyExpIntegral (-(η ^ 2 / 2))‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpref (by positivity)) (norm_nonneg _)
    refine hcalc.trans_eq ?_
    ring
  have h3 : Tendsto
      (fun η : ℝ ↦
        (Real.cauchyExpIntegral (-(η ^ 2)) - Real.cauchyExpIntegral (-(η ^ 2 / 2))) /
          (3 * Real.pi))
      (𝓝[<] 0) (𝓝 (Real.log 2 / (3 * Real.pi))) :=
    (tendsto_cauchyExpIntegral_diff_zero.mono_left hle).div_const (3 * Real.pi)
  have htot := (h1.add h2).add h3
  have hlim : -Real.log 2 / (3 * Real.pi) + 0 + Real.log 2 / (3 * Real.pi) = 0 := by ring
  rw [hlim] at htot
  refine htot.congr fun η ↦ ?_
  simp only [negEtaG2_apply, c]
  ring

/-- Uniqueness of `CrossDiffusion.negEtaG2` on $(-\infty, 0)$: any function $g$ twice
differentiable on $(-\infty, 0)$ solving $g'' + \eta g' = -(f_1 g_1')'$ on $(-\infty, 0)$ with
$\lim_{\eta \to -\infty} g(\eta) = 0$ and $\lim_{\eta \to 0^-} g(\eta) = 0$ agrees with
`CrossDiffusion.negEtaG2` on $(-\infty, 0)$. -/
theorem eq_negEtaG2_of_ode {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Iio 0))
    (hg'_diff : DifferentiableOn ℝ (deriv g) (Iio 0))
    (hg_ode : ∀ η < 0, deriv (deriv g) η + η * deriv g η =
      -deriv (fun ξ ↦ negEtaF1 ξ * deriv negEtaG1 ξ) η)
    (hg_bot : Tendsto g atBot (𝓝 0))
    (hg_zero : Tendsto g (𝓝[<] 0) (𝓝 0)) :
    EqOn g negEtaG2 (Iio 0) := by
  let h : ℝ → ℝ := fun η ↦ g η - negEtaG2 η
  have hg2_diff : DifferentiableOn ℝ negEtaG2 (Iio 0) := fun η hη ↦
    (hasDerivAt_negEtaG2 (ne_of_lt hη)).differentiableAt.differentiableWithinAt
  have hg2'_eq : ∀ η ∈ Iio (0 : ℝ), deriv negEtaG2 η = negEtaG2Deriv η := fun η hη ↦
    (hasDerivAt_negEtaG2 (ne_of_lt hη)).deriv
  have hg2'_diff : DifferentiableOn ℝ (deriv negEtaG2) (Iio 0) := by
    intro η hη
    have hd_deriv : DifferentiableAt ℝ negEtaG2Deriv η :=
      (hasDerivAt_negEtaG2Deriv (ne_of_lt hη)).differentiableAt
    have hev : deriv negEtaG2 =ᶠ[𝓝 η] negEtaG2Deriv := by
      filter_upwards [isOpen_Iio.mem_nhds hη] with ξ hξ
      exact hg2'_eq ξ hξ
    exact (hd_deriv.congr_of_eventuallyEq hev).differentiableWithinAt
  have hh_diff : DifferentiableOn ℝ h (Iio 0) := hg_diff.sub hg2_diff
  have hh'_diff : DifferentiableOn ℝ (deriv h) (Iio 0) := by
    have hev : ∀ η ∈ Iio (0 : ℝ), deriv h =ᶠ[𝓝 η] fun x ↦ deriv g x - deriv negEtaG2 x := by
      intro η hη
      filter_upwards [isOpen_Iio.mem_nhds hη] with ξ hξ
      have hg_at := hg_diff.differentiableAt (isOpen_Iio.mem_nhds hξ)
      have hg2_at := hg2_diff.differentiableAt (isOpen_Iio.mem_nhds hξ)
      exact (hg_at.hasDerivAt.sub hg2_at.hasDerivAt).deriv
    intro η hη
    have hsub := (hg'_diff.differentiableAt (isOpen_Iio.mem_nhds hη)).sub
      (hg2'_diff.differentiableAt (isOpen_Iio.mem_nhds hη))
    exact (hsub.congr_of_eventuallyEq (hev η hη)).differentiableWithinAt
  have hh_ode : ∀ η < 0, deriv (deriv h) η + η * deriv h η = 0 := by
    intro η hη
    have hg_at := hg_diff.differentiableAt (isOpen_Iio.mem_nhds hη)
    have hg2_at := hg2_diff.differentiableAt (isOpen_Iio.mem_nhds hη)
    have hg'_at := hg'_diff.differentiableAt (isOpen_Iio.mem_nhds hη)
    have hg2'_at := hg2'_diff.differentiableAt (isOpen_Iio.mem_nhds hη)
    have hev : deriv h =ᶠ[𝓝 η] fun x ↦ deriv g x - deriv negEtaG2 x := by
      filter_upwards [isOpen_Iio.mem_nhds hη] with ξ hξ
      exact ((hg_diff.differentiableAt (isOpen_Iio.mem_nhds hξ)).hasDerivAt.sub
        (hg2_diff.differentiableAt (isOpen_Iio.mem_nhds hξ)).hasDerivAt).deriv
    have hd_h : deriv h η = deriv g η - deriv negEtaG2 η :=
      (hg_at.hasDerivAt.sub hg2_at.hasDerivAt).deriv
    have hd2_h : deriv (deriv h) η = deriv (deriv g) η - deriv (deriv negEtaG2) η :=
      ((hg'_at.hasDerivAt.sub hg2'_at.hasDerivAt).congr_of_eventuallyEq hev).deriv
    rw [hd2_h, hd_h]
    linarith [hg_ode η hη, negEtaG2_ode hη]
  obtain ⟨α, K, hαK⟩ := eq_const_mul_negEtaG1_add_of_ode hh_diff hh'_diff hh_ode
  have hh_bot : Tendsto h atBot (𝓝 0) := by
    simpa [h] using hg_bot.sub tendsto_negEtaG2_atBot
  have hev_bot : h =ᶠ[atBot] fun η : ℝ ↦ α * negEtaG1 η + K := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
    exact hαK η hη
  have hlim_bot : Tendsto (fun η : ℝ ↦ α * negEtaG1 η + K) atBot (𝓝 (α * 0 + K)) :=
    (tendsto_const_nhds.mul tendsto_negEtaG1_atBot).add tendsto_const_nhds
  have hK : K = 0 := by
    have h0 := tendsto_nhds_unique (hh_bot.congr' hev_bot) hlim_bot
    linarith
  have hh_zero : Tendsto h (𝓝[<] 0) (𝓝 0) := by
    simpa [h] using hg_zero.sub tendsto_negEtaG2_nhdsLT_zero
  have hev_lt : h =ᶠ[𝓝[<] 0] fun η : ℝ ↦ α * negEtaG1 η + K := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
    exact hαK η hη
  have hG1_cont : Continuous negEtaG1 :=
    (TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)).const_add 1 |>.neg
  have hG1_lt : Tendsto (fun η : ℝ ↦ α * negEtaG1 η + K) (𝓝[<] 0) (𝓝 (α * (-1) + K)) := by
    have hc : Tendsto (fun η : ℝ ↦ α * negEtaG1 η + K) (𝓝 0) (𝓝 (α * negEtaG1 0 + K)) :=
      (tendsto_const_nhds.mul (hG1_cont.continuousAt (x := 0)).tendsto).add tendsto_const_nhds
    simpa [negEtaG1_zero] using hc.mono_left nhdsWithin_le_nhds
  have hα : α = 0 := by
    have h0 := tendsto_nhds_unique (hh_zero.congr' hev_lt) hG1_lt
    linarith
  intro η (hη : η < 0)
  have hhη : h η = 0 := by rw [hαK η hη, hα, hK]; ring
  linarith [show h η = g η - negEtaG2 η from rfl]

/-- Limiting slope of `CrossDiffusion.negEtaG2` as $\eta \to 0^-$:
$-\lim_{\eta \to 0^-} g_2'(\eta) = a_{12} = (5\pi - 2 + 2\log 2)/(3\sqrt{2}\pi^{3/2})$. -/
theorem tendsto_neg_deriv_negEtaG2_nhdsLT_zero :
    Tendsto (fun η : ℝ ↦ -deriv negEtaG2 η) (𝓝[<] 0) (𝓝 a12Const) := by
  have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_lt hx)
  have h1 : Tendsto (fun η : ℝ ↦ η * Real.exp (-(η ^ 2)) / (3 * Real.pi)) (𝓝[<] 0) (𝓝 0) := by
    have hc : Continuous (fun η : ℝ ↦ η * Real.exp (-(η ^ 2)) / (3 * Real.pi)) := by
      have hexp : Continuous (fun η : ℝ ↦ Real.exp (-(η ^ 2))) :=
        Real.continuous_exp.comp (continuous_pow 2).neg
      fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have h2 : Tendsto
      (fun η : ℝ ↦ η * (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
        Real.cauchyExpIntegral (-(η ^ 2 / 2)))
      (𝓝[<] 0) (𝓝 0) := by
    have hc_pref :
        Continuous (fun η : ℝ ↦ (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi)) := by
      have hexp : Continuous (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2))) :=
        Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg
      fun_prop
    have hmul := ((hc_pref.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 0))).mul
      (tendsto_mul_cauchyExpIntegral_neg_sq_half_zero.mono_left hle)
    have hmul' : Tendsto
        (fun η : ℝ ↦ (3 - η ^ 2) * Real.exp (-(η ^ 2 / 2)) / (3 * Real.pi) *
          (η * Real.cauchyExpIntegral (-(η ^ 2 / 2)))) (𝓝[<] 0) (𝓝 0) := by
      simpa using hmul
    refine hmul'.congr fun η ↦ ?_
    ring
  have h3 : Tendsto
      (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2)) *
        (-a12Const + η ^ 2 / √(2 * Real.pi) +
          (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (η / √2)))
      (𝓝[<] 0) (𝓝 (-a12Const)) := by
    have hc : Continuous (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2)) *
        (-a12Const + η ^ 2 / √(2 * Real.pi) +
          (3 * η ^ 2 - 7) / (3 * √(2 * Real.pi)) * TauCeti.Real.erf (η / √2))) := by
      have herf : Continuous (fun η : ℝ ↦ TauCeti.Real.erf (η / √2)) :=
        TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)
      have hexp : Continuous (fun η : ℝ ↦ Real.exp (-(η ^ 2 / 2))) :=
        Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg
      fun_prop
    simpa [TauCeti.Real.erf_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hneg : Tendsto (fun η : ℝ ↦ -negEtaG2Deriv η) (𝓝[<] 0) (𝓝 a12Const) := by
    have hsum := ((h1.add h2).add h3).neg
    have hval : -(0 + 0 + -a12Const) = a12Const := by ring
    rw [hval] at hsum
    exact hsum.congr fun η ↦ by simp [negEtaG2Deriv_apply]
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
  rw [(hasDerivAt_negEtaG2 hη.ne).deriv]

/-- Strict inequality `a12PrintedConst < a12Const`, showing the sign-flipped constant is
strictly smaller than $-\lim_{\eta \to 0^-} g_2'(\eta)$. -/
theorem a12PrintedConst_lt_a12Const : a12PrintedConst < a12Const := by
  rw [a12PrintedConst_def, a12Const_def]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  linarith [Real.log_pos one_lt_two]

end Papers.arxiv_2606_15228
