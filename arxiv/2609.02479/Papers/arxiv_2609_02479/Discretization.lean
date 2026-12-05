module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SHDS Conservation Law and Uniform-Grid $\mathcal{O}(h^2)$ Discretization Consistency

This module formalizes under standard Lean axioms the continuous conservation law and uniform-grid
$\mathcal{O}(h^2)$ local consistency estimates for the time discretization of the second-order
splitting dynamical system in `arXiv:2609.02479`:

1. **Continuous conservation law along strong global solutions**: definition of the balance
   potentials $\Phi(t), \Psi(t)$, the pointwise derivative identity linking $\Phi'(t) - \Psi'(t)$
   to the second-order SHDS differential operator (`auxAlpha`, `auxBeta`, `auxB`), the global
   conservation identity $\Phi(t) - \Psi(t) = \Phi(t_0) - \Psi(t_0)$ for all $t \ge t_0$ along any
   `IsStrongGlobalSol`, and the initial-velocity anchor formula.
2. **Uniform-grid $\mathcal{O}(h^2)$ local consistency estimates on $[t_0, T]$**: endpoint balance
   consistency (Eq. 24), second-difference $\mathcal{O}(h^2)$ bound, and shifted Halpern
   discretization consistency (Eq. 25) on arbitrary complete real Hilbert spaces.

## Main declarations

- `gammaCombo`, `auxGamma_eq_gammaCombo`, `shdsPhi`, `shdsPsi`,
  `shdsPhi_sub_shdsPsi_eq_iff_deriv_eq`, `hasDerivAt_shdsPhi_sub_shdsPsi_eq`,
  `hasDerivAt_shdsPhi_sub_shdsPsi_zero_iff`,
  `IsStrongGlobalSol.isLocallyACOnIci_shdsPhi_sub_shdsPsi`,
  `IsStrongGlobalSol.shdsPhi_sub_shdsPsi_eq_const`
- `gridPt`, `gridPt_succ_sub`, `gridPt_sub_pred`, `norm_endpoint_balance_sub_le`,
  `norm_second_diff_le`, `norm_shifted_halpern_sub_le`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Section 5.1 (lines 958–1025), Eq. (24) (`\label{eq:compact_balance}`), Eq. (25)
  (`\label{eq:compact_halpern}`): `gammaCombo`, `auxGamma_eq_gammaCombo`, `shdsPhi`, `shdsPsi`,
  `shdsPhi_sub_shdsPsi_eq_iff_deriv_eq`, `hasDerivAt_shdsPhi_sub_shdsPsi_eq`,
  `IsStrongGlobalSol.shdsPhi_sub_shdsPsi_eq_const`, `norm_endpoint_balance_sub_le`,
  `norm_second_diff_le`, `norm_shifted_halpern_sub_le`.

-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. SHDS Balance Potentials and Continuous Conservation Law -/

section SHDSConservation

private lemma ae_gt_of_restrict_Ici_disc (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Ici t₀), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ici] with t ht_ne ht_ge
  exact lt_of_le_of_ne ht_ge (Ne.symm ht_ne)

/-- Convex combination $\Gamma = \theta \phi + (1 - \theta) \psi$ of two inertial weights. -/
def gammaCombo (θ φ ψ : ℝ) : ℝ := θ * φ + (1 - θ) * ψ

/-- Definitional unfolding of `gammaCombo`. -/
theorem gammaCombo_def (θ φ ψ : ℝ) : gammaCombo θ φ ψ = θ * φ + (1 - θ) * ψ := by rfl

/-- Evaluation formula for `gammaCombo`. -/
@[simp, grind =] theorem gammaCombo_apply (θ φ ψ : ℝ) :
    gammaCombo θ φ ψ = θ * φ + (1 - θ) * ψ := by rfl

/-- Pointwise bridge identifying `auxGamma θ φ ψ t` with `gammaCombo (θ t) (φ t) (ψ t)`. -/
theorem auxGamma_eq_gammaCombo (θ φ ψ : ℝ → ℝ) (t : ℝ) :
    auxGamma θ φ ψ t = gammaCombo (θ t) (φ t) (ψ t) := by rfl

/-- When $\theta \in [0, 1]$ and $\phi, \psi < 1$, the convex combination `gammaCombo θ φ ψ`
is strictly less than $1$. -/
theorem gammaCombo_lt_one {θ φ ψ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (hφ : φ < 1) (hψ : ψ < 1) :
    gammaCombo θ φ ψ < 1 := by
  rw [gammaCombo_apply]
  have h1 : θ * φ + (1 - θ) * ψ < θ * 1 + (1 - θ) * 1 := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simpa using hψ
    · have hle : (1 - θ) * ψ ≤ (1 - θ) * 1 :=
        mul_le_mul_of_nonneg_left hψ.le (sub_nonneg.mpr hθ.2)
      linarith [mul_lt_mul_of_pos_left hφ hθ_pos]
  linarith

/-- Positivity of $1 - \Gamma$ whenever `gammaCombo θ φ ψ < 1`. -/
theorem one_sub_gammaCombo_pos {θ φ ψ : ℝ} (hΓ : gammaCombo θ φ ψ < 1) :
    0 < 1 - gammaCombo θ φ ψ :=
  sub_pos.mpr hΓ

section BalancePotentials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Left-hand conservation potential $\Phi(t) = \delta(t)^{-1} \dot{x}(t) + x(t)$. -/
noncomputable def shdsPhi (δ : ℝ → ℝ) (x dx : ℝ → H) (t : ℝ) : H :=
  (δ t)⁻¹ • dx t + x t

/-- Definitional unfolding of `shdsPhi`. -/
theorem shdsPhi_def (δ : ℝ → ℝ) (x dx : ℝ → H) :
    shdsPhi δ x dx = fun t ↦ (δ t)⁻¹ • dx t + x t := by rfl

/-- Pointwise evaluation formula for `shdsPhi`. -/
@[simp, grind =] theorem shdsPhi_apply (δ : ℝ → ℝ) (x dx : ℝ → H) (t : ℝ) :
    shdsPhi δ x dx t = (δ t)⁻¹ • dx t + x t := by rfl

/-- Right-hand conservation potential
$\Psi(t) = \delta(t)^{-1}\bigl(\Gamma(t)\dot{x}(t) - \theta(t) R_{\gamma(t)}(x(t))\bigr)$. -/
noncomputable def shdsPsi (A : H → Set H) (B : H → H) (δ θ Γ γ : ℝ → ℝ)
    (x dx : ℝ → H) (t : ℝ) : H :=
  (δ t)⁻¹ • (Γ t • dx t - θ t • fbResidualOp A B (γ t) (x t))

/-- Definitional unfolding of `shdsPsi`. -/
theorem shdsPsi_def (A : H → Set H) (B : H → H) (δ θ Γ γ : ℝ → ℝ) (x dx : ℝ → H) :
    shdsPsi A B δ θ Γ γ x dx =
      fun t ↦ (δ t)⁻¹ • (Γ t • dx t - θ t • fbResidualOp A B (γ t) (x t)) := by rfl

/-- Pointwise evaluation formula for `shdsPsi`. -/
@[simp, grind =] theorem shdsPsi_apply (A : H → Set H) (B : H → H) (δ θ Γ γ : ℝ → ℝ)
    (x dx : ℝ → H) (t : ℝ) :
    shdsPsi A B δ θ Γ γ x dx t =
      (δ t)⁻¹ • (Γ t • dx t - θ t • fbResidualOp A B (γ t) (x t)) := by rfl

/-- Initial-velocity anchor equivalence: when $\delta(t_0) \ne 0$ and $1 - \Gamma(t_0) \ne 0$, the
conservation-constant relation $\Phi(t_0) - \Psi(t_0) = x_{\mathrm{anc}}$ holds iff
$\dot{x}(t_0) = \frac{\delta(t_0)}{1 - \Gamma(t_0)}(x_{\mathrm{anc}} - x(t_0)) -
\frac{\theta(t_0)}{1 - \Gamma(t_0)} R_{\gamma(t_0)}(x(t_0))$. -/
theorem shdsPhi_sub_shdsPsi_eq_iff_deriv_eq {A : H → Set H} {B : H → H} {δ θ Γ γ : ℝ → ℝ}
    {x dx : ℝ → H} {t₀ : ℝ} (hδ : δ t₀ ≠ 0) (hΓ : 1 - Γ t₀ ≠ 0) (xAnc : H) :
    shdsPhi δ x dx t₀ - shdsPsi A B δ θ Γ γ x dx t₀ = xAnc ↔
      dx t₀ = (δ t₀ / (1 - Γ t₀)) • (xAnc - x t₀) -
        (θ t₀ / (1 - Γ t₀)) • fbResidualOp A B (γ t₀) (x t₀) := by
  have hid : shdsPhi δ x dx t₀ - shdsPsi A B δ θ Γ γ x dx t₀ =
      x t₀ + (δ t₀)⁻¹ • ((1 - Γ t₀) • dx t₀ + θ t₀ • fbResidualOp A B (γ t₀) (x t₀)) := by
    simp only [shdsPhi_apply, shdsPsi_apply]
    module
  rw [hid]
  constructor <;> intro h
  · have h1 : (δ t₀)⁻¹ • ((1 - Γ t₀) • dx t₀ + θ t₀ • fbResidualOp A B (γ t₀) (x t₀)) =
        xAnc - x t₀ := eq_sub_of_add_eq' h
    have h2 : (1 - Γ t₀) • dx t₀ + θ t₀ • fbResidualOp A B (γ t₀) (x t₀) =
        δ t₀ • (xAnc - x t₀) := by
      calc (1 - Γ t₀) • dx t₀ + θ t₀ • fbResidualOp A B (γ t₀) (x t₀)
          = δ t₀ • ((δ t₀)⁻¹ • ((1 - Γ t₀) • dx t₀ + θ t₀ • fbResidualOp A B (γ t₀) (x t₀))) := by
              rw [smul_inv_smul₀ hδ]
        _ = δ t₀ • (xAnc - x t₀) := by rw [h1]
    have h3 : (1 - Γ t₀) • dx t₀ =
        δ t₀ • (xAnc - x t₀) - θ t₀ • fbResidualOp A B (γ t₀) (x t₀) :=
      eq_sub_of_add_eq h2
    calc dx t₀ = (1 - Γ t₀)⁻¹ • ((1 - Γ t₀) • dx t₀) := (inv_smul_smul₀ hΓ _).symm
      _ = (1 - Γ t₀)⁻¹ • (δ t₀ • (xAnc - x t₀) - θ t₀ • fbResidualOp A B (γ t₀) (x t₀)) := by
          rw [h3]
      _ = (δ t₀ / (1 - Γ t₀)) • (xAnc - x t₀) -
            (θ t₀ / (1 - Γ t₀)) • fbResidualOp A B (γ t₀) (x t₀) := by
          simp only [div_eq_mul_inv]; module
  · rw [h]
    have h1 : (1 - Γ t₀) • ((δ t₀ / (1 - Γ t₀)) • (xAnc - x t₀) -
        (θ t₀ / (1 - Γ t₀)) • fbResidualOp A B (γ t₀) (x t₀)) =
        δ t₀ • (xAnc - x t₀) - θ t₀ • fbResidualOp A B (γ t₀) (x t₀) := by
      rw [smul_sub, smul_smul, smul_smul,
        show (1 - Γ t₀) * (δ t₀ / (1 - Γ t₀)) = δ t₀ by field_simp [hΓ],
        show (1 - Γ t₀) * (θ t₀ / (1 - Γ t₀)) = θ t₀ by field_simp [hΓ]]
    rw [h1, sub_add_cancel, smul_smul, inv_mul_cancel₀ hδ, one_smul, add_sub_cancel]

/-- **Exact conservation-law derivative identity**: whenever $\delta(t) \ne 0$, $\lambda(t) \ne 0$,
$1 - \Gamma(t) \ne 0$, and $x, \dot{x}, T_{\lambda, \gamma}(x), \delta, \theta, \Gamma, \lambda$
are differentiable at $t$, the derivative of $\Phi - \Psi$ at $t$ equals
$\delta(t)^{-1}(1 - \Gamma(t)) \cdot \bigl(\ddot{x}(t) + \alpha(t)\dot{x}(t) + \beta(t)
\dot{T}(t) + b(t) T(t)\bigr)$ with the canonical coefficients `auxAlpha`, `auxBeta`, `auxB`. -/
theorem hasDerivAt_shdsPhi_sub_shdsPsi_eq {A : H → Set H} {B : H → H}
    {δ θ Γ γ lam : ℝ → ℝ} {x dx : ℝ → H} {t : ℝ}
    {dxVal ddxVal : H} {δ' θ' Γ' lam' : ℝ} {dTVal : H}
    (hδ0 : δ t ≠ 0) (hlam0 : lam t ≠ 0) (hΓ0 : 1 - Γ t ≠ 0)
    (hx : HasDerivAt x dxVal t) (hdx_eq : dxVal = dx t)
    (hdx : HasDerivAt dx ddxVal t)
    (hδ : HasDerivAt δ δ' t) (hθ : HasDerivAt θ θ' t) (hΓ : HasDerivAt Γ Γ' t)
    (hlam : HasDerivAt lam lam' t)
    (hT : HasDerivAt (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) dTVal t) :
    let Tt : H := splittingOp A B (lam t) (γ t) (x t)
    let rhs : H := ((δ t)⁻¹ * (1 - Γ t)) •
      (ddxVal + auxAlpha δ Γ t • dx t + auxBeta lam θ Γ t • dTVal +
        auxB lam θ δ Γ t • Tt)
    HasDerivAt (fun s ↦ shdsPhi δ x dx s - shdsPsi A B δ θ Γ γ x dx s) rhs t := by
  intro Tt rhs
  have hinv : HasDerivAt (fun s ↦ (δ s)⁻¹) (-δ' / δ t ^ 2) t :=
    HasDerivAt.inv hδ hδ0
  have hΦ_pi : HasDerivAt ((fun s ↦ (δ s)⁻¹) • dx + x)
      ((δ t)⁻¹ • ddxVal + (-δ' / δ t ^ 2) • dx t + dxVal) t :=
    (HasDerivAt.smul hinv hdx).add hx
  have hΦ : HasDerivAt (shdsPhi δ x dx)
      ((δ t)⁻¹ • ddxVal + (-δ' / δ t ^ 2) • dx t + dxVal) t := by
    convert hΦ_pi using 1
    funext s; simp [shdsPhi_apply]
  have hΓdx : HasDerivAt (fun s ↦ Γ s • dx s) (Γ t • ddxVal + Γ' • dx t) t := by
    convert HasDerivAt.smul hΓ hdx using 1
  have hprod : HasDerivAt (fun s ↦ lam s * θ s) (lam' * θ t + lam t * θ') t := by
    convert HasDerivAt.mul hlam hθ using 1
  have hlam_ev : ∀ᶠ s in nhds t, lam s ≠ 0 := hlam.continuousAt.eventually_ne hlam0
  have hR_ev : (fun s ↦ fbResidualOp A B (γ s) (x s)) =ᶠ[nhds t]
      fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s) := by
    filter_upwards [hlam_ev] with s hs
    exact (lam_smul_splittingOp hs (x s)).symm
  have hT_smul : HasDerivAt (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s))
      (lam t • dTVal + lam' • Tt) t := by
    convert HasDerivAt.smul hlam hT using 1
  have hR : HasDerivAt (fun s ↦ fbResidualOp A B (γ s) (x s))
      (lam t • dTVal + lam' • Tt) t := hT_smul.congr_of_eventuallyEq hR_ev
  have hθR : HasDerivAt (fun s ↦ θ s • fbResidualOp A B (γ s) (x s))
      (θ t • (lam t • dTVal + lam' • Tt) + θ' • fbResidualOp A B (γ t) (x t)) t := by
    convert HasDerivAt.smul hθ hR using 1
  have hΨ : HasDerivAt (shdsPsi A B δ θ Γ γ x dx)
      ((δ t)⁻¹ • ((Γ t • ddxVal + Γ' • dx t) -
          (θ t • (lam t • dTVal + lam' • Tt) + θ' • fbResidualOp A B (γ t) (x t))) +
        (-δ' / δ t ^ 2) • (Γ t • dx t - θ t • fbResidualOp A B (γ t) (x t))) t := by
    convert hinv.smul (hΓdx.sub hθR) using 1
    funext s; simp [shdsPsi_apply]
  have hdiff := hΦ.sub hΨ
  have hRt : fbResidualOp A B (γ t) (x t) = lam t • Tt := (lam_smul_splittingOp hlam0 (x t)).symm
  have hΓ_deriv : deriv Γ t = Γ' := hΓ.deriv
  have hδ_deriv : deriv δ t = δ' := hδ.deriv
  have hprod_deriv : deriv (fun s ↦ lam s * θ s) t = lam' * θ t + lam t * θ' := hprod.deriv
  have halg :
      ((δ t)⁻¹ • ddxVal + (-δ' / δ t ^ 2) • dx t + dxVal) -
        ((δ t)⁻¹ • ((Γ t • ddxVal + Γ' • dx t) -
            (θ t • (lam t • dTVal + lam' • Tt) + θ' • fbResidualOp A B (γ t) (x t))) +
          (-δ' / δ t ^ 2) • (Γ t • dx t - θ t • fbResidualOp A B (γ t) (x t))) = rhs := by
    dsimp only [rhs]
    rw [hdx_eq, hRt, auxAlpha_apply, auxBeta_apply, auxB_apply, hΓ_deriv, hδ_deriv, hprod_deriv]
    have hmul_alpha : (δ t)⁻¹ * (1 - Γ t) * ((δ t - Γ') / (1 - Γ t) - δ' / δ t) =
        (-δ' / δ t ^ 2) + 1 - (δ t)⁻¹ * Γ' - (-δ' / δ t ^ 2) * Γ t := by
      field_simp [hδ0, hΓ0]; ring
    have hmul_beta : (δ t)⁻¹ * (1 - Γ t) * ((lam t * θ t) / (1 - Γ t)) =
        (δ t)⁻¹ * (θ t * lam t) := by
      field_simp [hδ0, hΓ0]
    have hmul_b : (δ t)⁻¹ * (1 - Γ t) * ((lam' * θ t + lam t * θ' -
        lam t * θ t * (δ' / δ t)) / (1 - Γ t)) =
        (δ t)⁻¹ * (θ t * lam' + θ' * lam t) + (-δ' / δ t ^ 2) * (θ t * lam t) := by
      field_simp [hδ0, hΓ0]; ring
    simp only [smul_add, smul_sub, smul_smul]
    rw [hmul_alpha, hmul_beta, hmul_b]
    module
  exact halg ▸ hdiff

/-- Equivalent zero-derivative form of the conservation law: when $\delta(t) \ne 0$,
$\lambda(t) \ne 0$, and $1 - \Gamma(t) \ne 0$, the difference $\Phi - \Psi$ has zero derivative at
$t$ iff the second-order SHDS expression vanishes at $t$. -/
theorem hasDerivAt_shdsPhi_sub_shdsPsi_zero_iff {A : H → Set H} {B : H → H}
    {δ θ Γ γ lam : ℝ → ℝ} {x dx : ℝ → H} {t : ℝ}
    {dxVal ddxVal : H} {dTVal : H}
    (hδ0 : δ t ≠ 0) (hlam0 : lam t ≠ 0) (hΓ0 : 1 - Γ t ≠ 0)
    (hx : HasDerivAt x dxVal t) (hdx_eq : dxVal = dx t)
    (hdx : HasDerivAt dx ddxVal t)
    (hδ : DifferentiableAt ℝ δ t) (hθ : DifferentiableAt ℝ θ t)
    (hΓ : DifferentiableAt ℝ Γ t) (hlam : DifferentiableAt ℝ lam t)
    (hT : HasDerivAt (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) dTVal t) :
    HasDerivAt (fun s ↦ shdsPhi δ x dx s - shdsPsi A B δ θ Γ γ x dx s) 0 t ↔
      ddxVal + auxAlpha δ Γ t • dx t +
          auxBeta lam θ Γ t • dTVal +
          auxB lam θ δ Γ t • splittingOp A B (lam t) (γ t) (x t) = 0 := by
  have h := hasDerivAt_shdsPhi_sub_shdsPsi_eq hδ0 hlam0 hΓ0 hx hdx_eq hdx
    hδ.hasDerivAt hθ.hasDerivAt hΓ.hasDerivAt hlam.hasDerivAt hT
  have hcoef : (δ t)⁻¹ * (1 - Γ t) ≠ 0 := mul_ne_zero (inv_ne_zero hδ0) hΓ0
  refine ⟨fun h0 ↦ (smul_eq_zero.mp (h.unique h0)).resolve_left hcoef, fun hshds ↦ ?_⟩
  have h0 : ((δ t)⁻¹ * (1 - Γ t)) •
      (ddxVal + auxAlpha δ Γ t • dx t + auxBeta lam θ Γ t • dTVal +
        auxB lam θ δ Γ t • splittingOp A B (lam t) (γ t) (x t)) = 0 := by
    rw [hshds, smul_zero]
  simpa only [h0] using h

/-- Local absolute continuity on $[t_0, +\infty)$ of the balance difference
$t \mapsto \Phi(t) - \Psi(t)$ along any strong global solution under `AssumptionH1Full` and
`AssumptionH2`. -/
theorem IsStrongGlobalSol.isLocallyACOnIci_shdsPhi_sub_shdsPsi [CompleteSpace H]
    {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
      (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x)
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B) :
    IsLocallyACOnIci t₀ (fun t ↦
      shdsPhi δ x (derivWithin x (Ici t₀)) t -
        shdsPsi A B δ θ (auxGamma θ φ ψ) γ x (derivWithin x (Ici t₀)) t) := by
  have hδ_inv_ac : IsLocallyACOnIci t₀ (fun t ↦ (δ t)⁻¹) :=
    (isLocallyACOnIci_of_contDiffOn hH1.2.1).inv fun t ht ↦ (hH1.2.2.2.2.2 t ht).1.ne'
  have hθ_ac : IsLocallyACOnIci t₀ θ := isLocallyACOnIci_of_contDiffOn hH1.2.2.1
  have hΓ_ac : IsLocallyACOnIci t₀ (auxGamma θ φ ψ) :=
    isLocallyACOnIci_of_contDiffOn (contDiffOn_auxGamma hH1.2.2.1 hH1.2.2.2.1 hH1.2.2.2.2.1)
  have hR_ac : IsLocallyACOnIci t₀ (fun t ↦ fbResidualOp A B (γ t) (x t)) :=
    isLocallyACOnIci_fbResidualOp hH1.core hH2 hx.1
  exact ((hδ_inv_ac.smul hx.2.1).add hx.1).sub
    (hδ_inv_ac.smul ((hΓ_ac.smul hx.2.1).sub (hθ_ac.smul hR_ac)))

/-- **Global conservation law along strong global solutions**: under `AssumptionH1Full` and
`AssumptionH2`, every strong global solution $x$ of the second-order SHDS satisfies
$\Phi(t) - \Psi(t) = \Phi(t_0) - \Psi(t_0)$ for **every** $t \in [t_0, +\infty)$. -/
theorem IsStrongGlobalSol.shdsPhi_sub_shdsPsi_eq_const [CompleteSpace H]
    {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H} {lam γ δ θ φ ψ : ℝ → ℝ}
    {x₀ u₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSol t₀ A B lam γ (auxAlpha δ (auxGamma θ φ ψ))
      (auxBeta lam θ (auxGamma θ φ ψ)) (auxB lam θ δ (auxGamma θ φ ψ)) x₀ u₀ x)
    (hH1 : AssumptionH1Full ρ ν t₀ γMin γMax A B lam γ δ θ φ ψ) (hH2 : AssumptionH2 A B)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    shdsPhi δ x (derivWithin x (Ici t₀)) t -
        shdsPsi A B δ θ (auxGamma θ φ ψ) γ x (derivWithin x (Ici t₀)) t =
      shdsPhi δ x (derivWithin x (Ici t₀)) t₀ -
        shdsPsi A B δ θ (auxGamma θ φ ψ) γ x (derivWithin x (Ici t₀)) t₀ := by
  set Γ := auxGamma θ φ ψ
  set dx := derivWithin x (Ici t₀)
  set D : ℝ → H := fun s ↦ shdsPhi δ x dx s - shdsPsi A B δ θ Γ γ x dx s
  have hD_ac : IsLocallyACOnIci t₀ D := hx.isLocallyACOnIci_shdsPhi_sub_shdsPsi hH1 hH2
  have hδ_ac : IsLocallyACOnIci t₀ δ := isLocallyACOnIci_of_contDiffOn hH1.2.1
  have hθ_ac : IsLocallyACOnIci t₀ θ := isLocallyACOnIci_of_contDiffOn hH1.2.2.1
  have hΓ_ac : IsLocallyACOnIci t₀ Γ :=
    isLocallyACOnIci_of_contDiffOn (contDiffOn_auxGamma hH1.2.2.1 hH1.2.2.2.1 hH1.2.2.2.2.1)
  have hT_ac : IsLocallyACOnIci t₀ (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) :=
    isLocallyACOnIci_splittingOp hH1.core hH2 hx.1
  have hD_ae_zero : ∀ᵐ s ∂volume.restrict (Ici t₀), deriv D s = 0 := by
    filter_upwards [ae_gt_of_restrict_Ici_disc t₀, hx.2.1.ae_hasDerivAt, hδ_ac.ae_hasDerivAt,
      hθ_ac.ae_hasDerivAt, hΓ_ac.ae_hasDerivAt, hH1.core.isLocallyACOnIci_lam.ae_hasDerivAt,
      hT_ac.ae_hasDerivAt, hx.2.2.1] with s hs hdx_d hδ_d hθ_d hΓ_d hlam_d hT_d hode
    have hs_Ici : s ∈ Ici t₀ := hs.le
    have hδ0 : δ s ≠ 0 := (hH1.2.2.2.2.2 s hs_Ici).1.ne'
    have hlam0 : lam s ≠ 0 := (hH1.core.lam_pos hs_Ici).ne'
    have hΓ0 : 1 - Γ s ≠ 0 := (sub_pos.mpr (hH1.2.2.2.2.2 s hs_Ici).2.2.2.2).ne'
    have hd0 : HasDerivAt D 0 s :=
      (hasDerivAt_shdsPhi_sub_shdsPsi_zero_iff hδ0 hlam0 hΓ0 (hx.hasDerivAt_of_gt hs)
        (hx.derivWithin_eq_deriv_of_gt hs).symm hdx_d hδ_d.differentiableAt hθ_d.differentiableAt
        hΓ_d.differentiableAt hlam_d.differentiableAt hT_d).mpr hode
    exact hd0.deriv
  change D t = D t₀
  rw [hD_ac.eq_add_intervalIntegral ht]
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · have hint_zero : (∫ s in t₀..t, deriv D s) = 0 := by
      have hcongr : (∫ s in t₀..t, deriv D s) = ∫ _ in t₀..t, (0 : H) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hD_ae_zero] with s hs hmem
        rw [uIoc_of_le hlt.le] at hmem
        exact hs hmem.1.le
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hint_zero, add_zero]

end BalancePotentials

end SHDSConservation

/-! ### 2. Uniform-Grid $\mathcal{O}(h^2)$ Local Consistency Estimates on Compact Intervals -/

section DiscretizationConsistency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_sub_smul_le_half_sq_gen {t₀ T : ℝ} {x dx : ℝ → H} {L_v : ℝ}
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, ‖dx s - dx t‖ ≤ L_v * |s - t|)
    {a b : ℝ} (ha : a ∈ Set.Icc t₀ T) (hb : b ∈ Set.Icc t₀ T) (hab : a ≤ b)
    (c : ℝ) (hc : c = a ∨ c = b) :
    ‖x b - x a - (b - a) • dx c‖ ≤ (L_v / 2) * (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  let f : ℝ → H := fun s ↦ x s - x a - (s - a) • dx c
  let f' : ℝ → H := fun s ↦ dx s - dx c
  have hf_deriv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt f (f' s) (Set.Ici s) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt x (dx s) (Set.Ici s) s :=
      (hx_deriv s ⟨ha.1.trans hs.1, hs.2.le.trans hb.2⟩).mono fun u hu ↦ ha.1.trans (hs.1.trans hu)
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ (t - a) • dx c) ((1 : ℝ) • dx c) (Set.Ici s) s :=
      ((hasDerivWithinAt_id s (Set.Ici s)).sub_const a).smul_const (dx c)
    convert (h1.sub_const (x a)).sub h2 using 1
    simp [f', one_smul]
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro s hs
    have h1 : ContinuousWithinAt x (Set.Icc a b) s :=
      (hx_deriv s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).continuousWithinAt.mono
        fun u hu ↦ ha.1.trans hu.1
    exact (h1.sub continuousWithinAt_const).sub
      ((continuousWithinAt_id.sub continuousWithinAt_const).smul continuousWithinAt_const)
  rcases hc with rfl | rfl
  · let B : ℝ → ℝ := fun s ↦ (L_v / 2) * (s - c) ^ 2
    let B' : ℝ → ℝ := fun s ↦ L_v * (s - c)
    have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
      have hd := (hasDerivAt_id s).sub_const c
      have h1 := (hd.mul hd).const_mul (L_v / 2)
      convert h1 using 1
      · funext t; simp [B, sq]
      · simp [B']; ring
    have hbound : ∀ s ∈ Set.Ico c b, ‖f' s‖ ≤ B' s := fun s hs ↦ by
      have hlip := hdx_lip s ⟨ha.1.trans hs.1, hs.2.le.trans hb.2⟩ c ha
      simpa only [B', f', abs_of_nonneg (sub_nonneg.mpr hs.1)] using hlip
    have hc_le : ‖f c‖ ≤ B c := by simp [f, B]
    have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      hf_cont hf_deriv hc_le hB_deriv hbound (right_mem_Icc.2 hab)
    simpa only [f, B] using hres
  · let B : ℝ → ℝ := fun s ↦ (L_v / 2) * (c - a) ^ 2 - (L_v / 2) * (c - s) ^ 2
    let B' : ℝ → ℝ := fun s ↦ L_v * (c - s)
    have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
      have hd := (hasDerivAt_const s c).sub (hasDerivAt_id s)
      have h1 := (hasDerivAt_const s ((L_v / 2) * (c - a) ^ 2)).sub
        ((hd.mul hd).const_mul (L_v / 2))
      convert h1 using 1
      · funext t; simp [B, sq]
      · simp [B']; ring
    have hbound : ∀ s ∈ Set.Ico a c, ‖f' s‖ ≤ B' s := fun s hs ↦ by
      have hlip := hdx_lip s ⟨ha.1.trans hs.1, hs.2.le.trans hb.2⟩ c hb
      simpa only [B', f', abs_sub_comm s c, abs_of_nonneg (sub_nonneg.mpr hs.2.le)] using hlip
    have ha_le : ‖f a‖ ≤ B a := by simp [f, B]
    have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      hf_cont hf_deriv ha_le hB_deriv hbound (right_mem_Icc.2 hab)
    simpa only [f, B, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] using hres

private lemma norm_sub_sub_smul_le_half_sq {t₀ T : ℝ} {x dx : ℝ → H} {L_v : ℝ}
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, ‖dx s - dx t‖ ≤ L_v * |s - t|)
    {a b : ℝ} (ha : a ∈ Set.Icc t₀ T) (hb : b ∈ Set.Icc t₀ T) (hab : a ≤ b) :
    ‖x b - x a - (b - a) • dx b‖ ≤ (L_v / 2) * (b - a) ^ 2 :=
  norm_sub_sub_smul_le_half_sq_gen hx_deriv hdx_lip ha hb hab b (Or.inr rfl)

private lemma exists_pos_le_omegaConst_on_Icc {ρ ν γMin γMax t₀ T : ℝ} {γ : ℝ → ℝ}
    (hν : 0 < ν) (hγMin : max 0 (-2 * ρ) < γMin) (hγMax : γMax < 2 * ν)
    (ht₀T : t₀ ≤ T) (hγ : ∀ t ∈ Set.Icc t₀ T, γ t ∈ Set.Icc γMin γMax) :
    ∃ ΩLow : ℝ, 0 < ΩLow ∧ ∀ t ∈ Set.Icc t₀ T, ΩLow ≤ omegaConst ρ ν (γ t) := by
  let γExt : ℝ → ℝ := fun t ↦ if t ≤ T then γ t else γ T
  have hγExt : ∀ t ∈ Set.Ici t₀, γExt t ∈ Set.Icc γMin γMax := by
    intro t ht
    by_cases hle : t ≤ T
    · simp only [γExt, hle, ↓reduceIte]
      exact hγ t ⟨ht, hle⟩
    · simp only [γExt, hle, ↓reduceIte]
      exact hγ T ⟨ht₀T, le_rfl⟩
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ :=
    exists_pos_le_omegaConst_of_mapsTo_Icc hν hγMin hγMax hγExt
  refine ⟨ΩLow, hΩ_pos, fun t ht ↦ ?_⟩
  have h1 := hΩ_le t ht.1
  simpa only [γExt, ht.2, ↓reduceIte] using h1

private lemma norm_sub_le_of_lip_deriv {t₀ T : ℝ} {x dx : ℝ → H} {M_v : ℝ}
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_bd : ∀ t ∈ Set.Icc t₀ T, ‖dx t‖ ≤ M_v)
    {a b : ℝ} (ha : a ∈ Set.Icc t₀ T) (hb : b ∈ Set.Icc t₀ T) (hab : a ≤ b) :
    ‖x b - x a‖ ≤ M_v * (b - a) := by
  have h_le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b)
    (fun s hs ↦ (hx_deriv s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).mono fun u hu ↦ ha.1.trans hu.1)
    (fun s hs ↦ hdx_bd s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hab)] using h_le

private lemma norm_sub_sub_smul_le_half_sq_left {t₀ T : ℝ} {x dx : ℝ → H} {L_v : ℝ}
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, ‖dx s - dx t‖ ≤ L_v * |s - t|)
    {a b : ℝ} (ha : a ∈ Set.Icc t₀ T) (hb : b ∈ Set.Icc t₀ T) (hab : a ≤ b) :
    ‖x b - x a - (b - a) • dx a‖ ≤ (L_v / 2) * (b - a) ^ 2 :=
  norm_sub_sub_smul_le_half_sq_gen hx_deriv hdx_lip ha hb hab a (Or.inl rfl)

/-- Uniform grid point $t_n = t_0 + n h$. -/
def gridPt (t₀ h : ℝ) (n : ℕ) : ℝ := t₀ + (n : ℝ) * h

/-- Definitional unfolding of `gridPt`. -/
theorem gridPt_def (t₀ h : ℝ) (n : ℕ) : gridPt t₀ h n = t₀ + (n : ℝ) * h := by rfl

/-- Evaluation formula for `gridPt`. -/
@[simp, grind =] theorem gridPt_apply (t₀ h : ℝ) (n : ℕ) :
    gridPt t₀ h n = t₀ + (n : ℝ) * h := by rfl

/-- Step-difference relation $t_{n+1} - t_n = h$. -/
theorem gridPt_succ_sub (t₀ h : ℝ) (n : ℕ) :
    gridPt t₀ h (n + 1) - gridPt t₀ h n = h := by
  simp only [gridPt_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Step-difference relation $t_n - t_{n-1} = h$ for $n \ge 1$. -/
theorem gridPt_sub_pred (t₀ h : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gridPt t₀ h n - gridPt t₀ h (n - 1) = h := by
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hn_eq]
  exact gridPt_succ_sub t₀ h (n - 1)

/-- Endpoint balance local consistency estimate on $[t_0, T]$: for step size $h > 0$ and
consecutive grid points $t_{n-1}, t_n \in [t_0, T]$, the endpoint discretization of
$\Phi(t_n) - \Psi(t_n) = \hat{x}$ with forward-backward residual evaluated at
$w_n = x(t_n) + \phi(t_n)(x(t_n) - x(t_{n-1}))$ incurs an explicit $\mathcal{O}(h^2)$ truncation
error bounded uniformly over $[t_0, T]$. -/
theorem norm_endpoint_balance_sub_le [CompleteSpace H]
    {ρ ν γMin γMax t₀ T M_v M_δ M_θ M_φ M_Γ L_v : ℝ}
    {A : H → Set H} {B : H → H} {δ θ Γ γ φ : ℝ → ℝ} {x dx : ℝ → H} {xHat : H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hγMin : max 0 (-2 * ρ) < γMin) (hγMax : γMax < 2 * ν)
    (ht₀T : t₀ ≤ T)
    (hγ_range : ∀ t ∈ Set.Icc t₀ T, γ t ∈ Set.Icc γMin γMax)
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_bd : ∀ t ∈ Set.Icc t₀ T, ‖dx t‖ ≤ M_v)
    (hdx_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, ‖dx s - dx t‖ ≤ L_v * |s - t|)
    (hδ_bd : ∀ t ∈ Set.Icc t₀ T, |δ t| ≤ M_δ)
    (hθ_bd : ∀ t ∈ Set.Icc t₀ T, |θ t| ≤ M_θ)
    (hφ_bd : ∀ t ∈ Set.Icc t₀ T, |φ t| ≤ M_φ)
    (hΓ_bd : ∀ t ∈ Set.Icc t₀ T, |1 - Γ t| ≤ M_Γ)
    (hbal : ∀ t ∈ Set.Icc t₀ T, δ t ≠ 0 ∧
      shdsPhi δ x dx t - shdsPsi A B δ θ Γ γ x dx t = xHat) :
    ∃ C ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n →
      gridPt t₀ h (n - 1) ∈ Set.Icc t₀ T → gridPt t₀ h n ∈ Set.Icc t₀ T →
      let tn1 := gridPt t₀ h (n - 1)
      let tn := gridPt t₀ h n
      let wn := x tn + φ tn • (x tn - x tn1)
      let yn := MonotoneOperator.resolvent A (γ tn) (wn - γ tn • B wn)
      ‖x tn - ((δ tn * h) • xHat + (1 - δ tn * h) • x tn1 +
          Γ tn • (x tn - x tn1) - (h * θ tn) • (wn - yn))‖ ≤ C * h ^ 2 := by
  have hM_v : 0 ≤ M_v := (norm_nonneg (dx t₀)).trans (hdx_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_δ : 0 ≤ M_δ := (abs_nonneg (δ t₀)).trans (hδ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_θ : 0 ≤ M_θ := (abs_nonneg (θ t₀)).trans (hθ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_φ : 0 ≤ M_φ := (abs_nonneg (φ t₀)).trans (hφ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_Γ : 0 ≤ M_Γ := (abs_nonneg (1 - Γ t₀)).trans (hΓ_bd t₀ ⟨le_rfl, ht₀T⟩)
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ :=
    exists_pos_le_omegaConst_on_Icc hν hγMin hγMax ht₀T hγ_range
  let C : ℝ := M_Γ * (max 0 L_v / 2) + M_δ * M_v + M_θ * (ΩLow⁻¹ * (M_φ * M_v))
  refine ⟨C, by positivity, fun {h} hh {n} hn htn1 htn ↦ ?_⟩
  intro tn1 tn wn yn
  have htn_sub : tn - tn1 = h := gridPt_sub_pred t₀ h hn
  have htn_le : tn1 ≤ tn := by linarith
  have hderiv_err : ‖x tn - x tn1 - h • dx tn‖ ≤ (max 0 L_v / 2) * h ^ 2 := by
    have h1 := norm_sub_sub_smul_le_half_sq hx_deriv
      (fun s hs t ht ↦ (hdx_lip s hs t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 L_v) (abs_nonneg _)))
      htn1 htn htn_le
    rwa [htn_sub] at h1
  have hstep_bd : ‖x tn - x tn1‖ ≤ M_v * h := by
    have h1 := norm_sub_le_of_lip_deriv hx_deriv hdx_bd htn1 htn htn_le
    rwa [htn_sub] at h1
  have hγ_tn : γ tn ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν) :=
    ⟨lt_of_lt_of_le hγMin (hγ_range tn htn).1, lt_of_le_of_lt (hγ_range tn htn).2 hγMax⟩
  have hR_lip := norm_fbResidualOp_sub_le hA hν hB one_pos hγ_tn (x tn) wn
  have hΩ_inv : 1 / cocoercivityConst ρ ν 1 (γ tn) ≤ ΩLow⁻¹ := by
    rw [cocoercivityConst_def, one_mul, one_div]
    exact inv_anti₀ hΩ_pos (hΩ_le tn htn)
  have hwn_diff : ‖x tn - wn‖ ≤ M_φ * (M_v * h) := by
    have heq : x tn - wn = -(φ tn • (x tn - x tn1)) := by dsimp only [wn]; abel
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hφ_bd tn htn) hstep_bd (norm_nonneg _) hM_φ
  have hR_err : ‖fbResidualOp A B (γ tn) (x tn) - (wn - yn)‖ ≤
      ΩLow⁻¹ * (M_φ * M_v) * h := by
    have hyn_eq : wn - yn = fbResidualOp A B (γ tn) wn := rfl
    rw [hyn_eq]
    calc ‖fbResidualOp A B (γ tn) (x tn) - fbResidualOp A B (γ tn) wn‖
        ≤ (1 / cocoercivityConst ρ ν 1 (γ tn)) * ‖x tn - wn‖ := hR_lip
      _ ≤ ΩLow⁻¹ * (M_φ * (M_v * h)) :=
          mul_le_mul hΩ_inv hwn_diff (norm_nonneg _) (inv_nonneg.mpr hΩ_pos.le)
      _ = ΩLow⁻¹ * (M_φ * M_v) * h := by ring
  obtain ⟨hδ_ne, hbal_eq⟩ := hbal tn htn
  have hbal_scaled : (1 - Γ tn) • dx tn + δ tn • x tn + θ tn • fbResidualOp A B (γ tn) (x tn) =
      δ tn • xHat := by
    have h1 := congrArg (δ tn • ·) hbal_eq
    have hlhs : δ tn • (shdsPhi δ x dx tn - shdsPsi A B δ θ Γ γ x dx tn) =
        (1 - Γ tn) • dx tn + δ tn • x tn + θ tn • fbResidualOp A B (γ tn) (x tn) := by
      simp only [shdsPhi_apply, shdsPsi_apply, smul_sub, smul_add, smul_smul,
        mul_inv_cancel₀ hδ_ne, one_smul]
      have hsc : δ tn * (δ tn)⁻¹ * Γ tn = Γ tn := by
        rw [mul_inv_cancel₀ hδ_ne, one_mul]
      rw [show (δ tn * ((δ tn)⁻¹ * Γ tn)) • dx tn = Γ tn • dx tn by
          rw [← mul_assoc, hsc],
        show (δ tn * ((δ tn)⁻¹ * θ tn)) • fbResidualOp A B (γ tn) (x tn) =
          θ tn • fbResidualOp A B (γ tn) (x tn) by
          rw [← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul]]
      module
    rwa [hlhs] at h1
  have hbal_h : h • ((1 - Γ tn) • dx tn + δ tn • x tn +
      θ tn • fbResidualOp A B (γ tn) (x tn)) = h • (δ tn • xHat) :=
    congrArg (h • ·) hbal_scaled
  have hzero_vec : (1 - Γ tn) • (h • dx tn) + (h * δ tn) • x tn +
      (h * θ tn) • fbResidualOp A B (γ tn) (x tn) - (δ tn * h) • xHat = 0 := by
    have hrew : (1 - Γ tn) • (h • dx tn) + (h * δ tn) • x tn +
        (h * θ tn) • fbResidualOp A B (γ tn) (x tn) =
        h • ((1 - Γ tn) • dx tn + δ tn • x tn + θ tn • fbResidualOp A B (γ tn) (x tn)) := by
      module
    rw [hrew, hbal_h, show h • (δ tn • xHat) = (δ tn * h) • xHat by module, sub_self]
  have hdecomp : x tn - ((δ tn * h) • xHat + (1 - δ tn * h) • x tn1 +
      Γ tn • (x tn - x tn1) - (h * θ tn) • (wn - yn)) =
      (1 - Γ tn) • ((x tn - x tn1) - h • dx tn) -
        (h * δ tn) • (x tn - x tn1) -
        (h * θ tn) • (fbResidualOp A B (γ tn) (x tn) - (wn - yn)) +
        ((1 - Γ tn) • (h • dx tn) + (h * δ tn) • x tn +
          (h * θ tn) • fbResidualOp A B (γ tn) (x tn) - (δ tn * h) • xHat) := by
    module
  rw [hdecomp, hzero_vec, add_zero]
  have htri1 := norm_sub_le
    ((1 - Γ tn) • ((x tn - x tn1) - h • dx tn) - (h * δ tn) • (x tn - x tn1))
    ((h * θ tn) • (fbResidualOp A B (γ tn) (x tn) - (wn - yn)))
  have htri2 := norm_sub_le
    ((1 - Γ tn) • ((x tn - x tn1) - h • dx tn))
    ((h * δ tn) • (x tn - x tn1))
  have ht1 : ‖(1 - Γ tn) • ((x tn - x tn1) - h • dx tn)‖ ≤ M_Γ * ((max 0 L_v / 2) * h ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hΓ_bd tn htn) hderiv_err (norm_nonneg _) hM_Γ
  have ht2 : ‖(h * δ tn) • (x tn - x tn1)‖ ≤ M_δ * M_v * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc h * |δ tn| * ‖x tn - x tn1‖
        ≤ h * M_δ * (M_v * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hδ_bd tn htn) hh.le) hstep_bd (norm_nonneg _)
            (mul_nonneg hh.le hM_δ)
      _ = M_δ * M_v * h ^ 2 := by ring
  have ht3 : ‖(h * θ tn) • (fbResidualOp A B (γ tn) (x tn) - (wn - yn))‖ ≤
      M_θ * (ΩLow⁻¹ * (M_φ * M_v)) * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc h * |θ tn| * ‖fbResidualOp A B (γ tn) (x tn) - (wn - yn)‖
        ≤ h * M_θ * (ΩLow⁻¹ * (M_φ * M_v) * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hθ_bd tn htn) hh.le) hR_err (norm_nonneg _)
            (mul_nonneg hh.le hM_θ)
      _ = M_θ * (ΩLow⁻¹ * (M_φ * M_v)) * h ^ 2 := by ring
  have hsum : M_Γ * ((max 0 L_v / 2) * h ^ 2) + M_δ * M_v * h ^ 2 +
      M_θ * (ΩLow⁻¹ * (M_φ * M_v)) * h ^ 2 = C * h ^ 2 := by
    dsimp only [C]; ring
  linarith

/-- Second-difference local bound: when `x` has $L_v$-Lipschitz derivative `dx` on $[t_0, T]$,
the second difference $(x(t_{n+1}) - x(t_n)) - (x(t_n) - x(t_{n-1}))$ over uniform grid points
$t_{n-1}, t_n, t_{n+1} \in [t_0, T]$ has norm at most $L_v h^2$. -/
theorem norm_second_diff_le {t₀ T L_v : ℝ} {x dx : ℝ → H}
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, ‖dx s - dx t‖ ≤ L_v * |s - t|)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (htn1 : gridPt t₀ h (n - 1) ∈ Set.Icc t₀ T)
    (htn : gridPt t₀ h n ∈ Set.Icc t₀ T)
    (htn_next : gridPt t₀ h (n + 1) ∈ Set.Icc t₀ T) :
    ‖(x (gridPt t₀ h (n + 1)) - x (gridPt t₀ h n)) -
        (x (gridPt t₀ h n) - x (gridPt t₀ h (n - 1)))‖ ≤ L_v * h ^ 2 := by
  let tn1 := gridPt t₀ h (n - 1)
  let tn := gridPt t₀ h n
  let tn2 := gridPt t₀ h (n + 1)
  have hsub1 : tn - tn1 = h := gridPt_sub_pred t₀ h hn
  have hsub2 : tn2 - tn = h := gridPt_succ_sub t₀ h n
  have hle1 : tn1 ≤ tn := by linarith
  have hle2 : tn ≤ tn2 := by linarith
  have herr1 : ‖x tn - x tn1 - h • dx tn‖ ≤ (L_v / 2) * h ^ 2 := by
    have h1 := norm_sub_sub_smul_le_half_sq hx_deriv hdx_lip htn1 htn hle1
    rwa [hsub1] at h1
  have herr2 : ‖x tn2 - x tn - h • dx tn‖ ≤ (L_v / 2) * h ^ 2 := by
    have h1 := norm_sub_sub_smul_le_half_sq_left hx_deriv hdx_lip htn htn_next hle2
    rwa [hsub2] at h1
  have hdiff : (x tn2 - x tn) - (x tn - x tn1) =
      (x tn2 - x tn - h • dx tn) - (x tn - x tn1 - h • dx tn) := by
    abel
  rw [hdiff]
  have htri := norm_sub_le (x tn2 - x tn - h • dx tn) (x tn - x tn1 - h • dx tn)
  linarith

/-- Shifted Halpern consistency estimate on $[t_0, T]$: replacing $(t_{n+1})$-evaluated parameters
by $t_n$-evaluated parameters, using the second-difference bound and absorbing the $\mathcal{O}(h)$
inertial-residual correction inside $1 - \delta_n$, yields an explicit uniform $\mathcal{O}(h^2)$
consistency bound over all $t_{n-1}, t_n, t_{n+1} \in [t_0, T]$. -/
theorem norm_shifted_halpern_sub_le [CompleteSpace H]
    {ρ ν γMin γMax t₀ T M_v M_δ M_θ M_φ M_Γ L_v L_δ L_θ L_Γ L_γ M_x M_xHat M_B : ℝ}
    {A : H → Set H} {B : H → H} {δ θ Γ γ φ : ℝ → ℝ} {x dx : ℝ → H} {xHat xBar : H}
    (hA : IsMaximalRhoComonotone ρ A) (hν : 0 < ν) (hB : IsCocoercive ν B)
    (hγMin : max 0 (-2 * ρ) < γMin) (hγMax : γMax < 2 * ν)
    (ht₀T : t₀ ≤ T)
    (hγ_range : ∀ t ∈ Set.Icc t₀ T, γ t ∈ Set.Icc γMin γMax)
    (hγ_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, |γ s - γ t| ≤ L_γ * |s - t|)
    (hx_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hdx_bd : ∀ t ∈ Set.Icc t₀ T, ‖dx t‖ ≤ M_v)
    (hdx_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, ‖dx s - dx t‖ ≤ L_v * |s - t|)
    (hδ_bd : ∀ t ∈ Set.Icc t₀ T, |δ t| ≤ M_δ)
    (hδ_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, |δ s - δ t| ≤ L_δ * |s - t|)
    (hθ_bd : ∀ t ∈ Set.Icc t₀ T, |θ t| ≤ M_θ)
    (hθ_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, |θ s - θ t| ≤ L_θ * |s - t|)
    (hφ_bd : ∀ t ∈ Set.Icc t₀ T, |φ t| ≤ M_φ)
    (hΓ_bd : ∀ t ∈ Set.Icc t₀ T, |Γ t| ≤ M_Γ)
    (hΓ_lip : ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T, |Γ s - Γ t| ≤ L_Γ * |s - t|)
    (hxBar : xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (hx_xBar : ∀ t ∈ Set.Icc t₀ T, ‖x t - xBar‖ ≤ M_x)
    (hBx_bd : ∀ t ∈ Set.Icc t₀ T, ‖B (x t)‖ ≤ M_B)
    (hx_xHat : ∀ t ∈ Set.Icc t₀ T, ‖x t - xHat‖ ≤ M_xHat)
    (hbal : ∀ t ∈ Set.Icc t₀ T, δ t ≠ 0 ∧
      shdsPhi δ x dx t - shdsPsi A B δ θ Γ γ x dx t = xHat) :
    ∃ C ≥ 0, ∀ {h : ℝ}, 0 < h → ∀ {n : ℕ}, 1 ≤ n →
      gridPt t₀ h (n - 1) ∈ Set.Icc t₀ T →
      gridPt t₀ h n ∈ Set.Icc t₀ T →
      gridPt t₀ h (n + 1) ∈ Set.Icc t₀ T →
      let tn1 := gridPt t₀ h (n - 1)
      let tn := gridPt t₀ h n
      let tn2 := gridPt t₀ h (n + 1)
      let wn := x tn + φ tn • (x tn - x tn1)
      let yn := MonotoneOperator.resolvent A (γ tn) (wn - γ tn • B wn)
      ‖x tn2 - ((δ tn * h) • xHat + (1 - δ tn * h) •
          (x tn + Γ tn • (x tn - x tn1) - (h * θ tn) • (wn - yn)))‖ ≤ C * h ^ 2 := by
  have hM_v : 0 ≤ M_v := (norm_nonneg (dx t₀)).trans (hdx_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_δ : 0 ≤ M_δ := (abs_nonneg (δ t₀)).trans (hδ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_θ : 0 ≤ M_θ := (abs_nonneg (θ t₀)).trans (hθ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_φ : 0 ≤ M_φ := (abs_nonneg (φ t₀)).trans (hφ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_Γ : 0 ≤ M_Γ := (abs_nonneg (Γ t₀)).trans (hΓ_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hM_x : 0 ≤ M_x := (norm_nonneg (x t₀ - xBar)).trans (hx_xBar t₀ ⟨le_rfl, ht₀T⟩)
  have hM_xHat : 0 ≤ M_xHat := (norm_nonneg (x t₀ - xHat)).trans (hx_xHat t₀ ⟨le_rfl, ht₀T⟩)
  have hM_B : 0 ≤ M_B := (norm_nonneg (B (x t₀))).trans (hBx_bd t₀ ⟨le_rfl, ht₀T⟩)
  have hL_v : 0 ≤ max 0 L_v := le_max_left 0 L_v
  have hL_δ : 0 ≤ max 0 L_δ := le_max_left 0 L_δ
  have hL_θ : 0 ≤ max 0 L_θ := le_max_left 0 L_θ
  have hL_Γ : 0 ≤ max 0 L_Γ := le_max_left 0 L_Γ
  have hL_γ : 0 ≤ max 0 L_γ := le_max_left 0 L_γ
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ :=
    exists_pos_le_omegaConst_on_Icc hν hγMin hγMax ht₀T hγ_range
  have hγMin_pos : 0 < γMin := lt_of_le_of_lt (le_max_left 0 (-2 * ρ)) hγMin
  let M_R : ℝ := 2 * M_x
  have hR_bd : ∀ t ∈ Set.Icc t₀ T, ‖fbResidualOp A B (γ t) (x t)‖ ≤ M_R := fun t ht ↦ by
    have hγ_t : γ t ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν) :=
      ⟨lt_of_lt_of_le hγMin (hγ_range t ht).1, lt_of_le_of_lt (hγ_range t ht).2 hγMax⟩
    calc ‖fbResidualOp A B (γ t) (x t)‖ ≤ 2 * ‖x t - xBar‖ :=
          norm_fbResidualOp_le_two_mul_norm_sub hA hν hB hγ_t hxBar (x t)
      _ ≤ 2 * M_x := mul_le_mul_of_nonneg_left (hx_xBar t ht) (by norm_num)
  let K_R : ℝ := 4 * (ΩLow⁻¹ + 4) * (ν / γMin) * (1 + M_φ) * M_v +
    (2 * M_x + 8 * ν * M_B) * max 0 L_γ / γMin
  let C_end : ℝ := (M_Γ + 1) * (max 0 L_v / 2) + M_δ * M_v
  let C : ℝ := C_end + max 0 L_δ * M_xHat + max 0 L_Γ * M_v + M_Γ * max 0 L_v +
    max 0 L_θ * M_R + M_θ * K_R + M_δ * M_Γ * M_v +
    M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀))
  have hT_sub : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀T
  refine ⟨C, by positivity, fun {h} hh {n} hn htn1 htn htn2 ↦ ?_⟩
  intro tn1 tn tn2 wn yn
  have htn_sub : tn - tn1 = h := gridPt_sub_pred t₀ h hn
  have htn2_sub : tn2 - tn = h := gridPt_succ_sub t₀ h n
  have hle1 : tn1 ≤ tn := by linarith
  have hle2 : tn ≤ tn2 := by linarith
  have hh_le_T : h ≤ T - t₀ := by linarith [htn.1, htn2.2]
  have hstep1 : ‖x tn - x tn1‖ ≤ M_v * h := by
    have h1 := norm_sub_le_of_lip_deriv hx_deriv hdx_bd htn1 htn hle1
    rwa [htn_sub] at h1
  have hstep2 : ‖x tn2 - x tn‖ ≤ M_v * h := by
    have h1 := norm_sub_le_of_lip_deriv hx_deriv hdx_bd htn htn2 hle2
    rwa [htn2_sub] at h1
  have hsec : ‖(x tn2 - x tn) - (x tn - x tn1)‖ ≤ max 0 L_v * h ^ 2 :=
    norm_second_diff_le hx_deriv
      (fun s hs t ht ↦ (hdx_lip s hs t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 L_v) (abs_nonneg _)))
      hh hn htn1 htn htn2
  have hderiv_err2 : ‖x tn2 - x tn - h • dx tn2‖ ≤ (max 0 L_v / 2) * h ^ 2 := by
    have h1 := norm_sub_sub_smul_le_half_sq hx_deriv
      (fun s hs t ht ↦ (hdx_lip s hs t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 L_v) (abs_nonneg _)))
      htn htn2 hle2
    rwa [htn2_sub] at h1
  obtain ⟨hδ2_ne, hbal2⟩ := hbal tn2 htn2
  have hbal2_scaled : (1 - Γ tn2) • dx tn2 + δ tn2 • x tn2 +
      θ tn2 • fbResidualOp A B (γ tn2) (x tn2) = δ tn2 • xHat := by
    have h1 := congrArg (δ tn2 • ·) hbal2
    have hlhs : δ tn2 • (shdsPhi δ x dx tn2 - shdsPsi A B δ θ Γ γ x dx tn2) =
        (1 - Γ tn2) • dx tn2 + δ tn2 • x tn2 + θ tn2 • fbResidualOp A B (γ tn2) (x tn2) := by
      simp only [shdsPhi_apply, shdsPsi_apply, smul_sub, smul_add, smul_smul,
        mul_inv_cancel₀ hδ2_ne, one_smul]
      rw [show (δ tn2 * ((δ tn2)⁻¹ * Γ tn2)) • dx tn2 = Γ tn2 • dx tn2 by
          rw [← mul_assoc, mul_inv_cancel₀ hδ2_ne, one_mul],
        show (δ tn2 * ((δ tn2)⁻¹ * θ tn2)) • fbResidualOp A B (γ tn2) (x tn2) =
          θ tn2 • fbResidualOp A B (γ tn2) (x tn2) by
          rw [← mul_assoc, mul_inv_cancel₀ hδ2_ne, one_mul]]
      module
    rwa [hlhs] at h1
  have hbal2_h : h • ((1 - Γ tn2) • dx tn2 + δ tn2 • x tn2 +
      θ tn2 • fbResidualOp A B (γ tn2) (x tn2)) = h • (δ tn2 • xHat) :=
    congrArg (h • ·) hbal2_scaled
  have hzero_end2 : (1 - Γ tn2) • (h • dx tn2) + (h * δ tn2) • x tn2 +
      (h * θ tn2) • fbResidualOp A B (γ tn2) (x tn2) - (δ tn2 * h) • xHat = 0 := by
    have hrew : (1 - Γ tn2) • (h • dx tn2) + (h * δ tn2) • x tn2 +
        (h * θ tn2) • fbResidualOp A B (γ tn2) (x tn2) =
        h • ((1 - Γ tn2) • dx tn2 + δ tn2 • x tn2 + θ tn2 • fbResidualOp A B (γ tn2) (x tn2)) := by
      module
    rw [hrew, hbal2_h, show h • (δ tn2 • xHat) = (δ tn2 * h) • xHat by module, sub_self]
  let end2 : H := (δ tn2 * h) • xHat + (1 - δ tn2 * h) • x tn +
      Γ tn2 • (x tn2 - x tn) - (h * θ tn2) • fbResidualOp A B (γ tn2) (x tn2)
  have hend2_eq : x tn2 - end2 =
      (1 - Γ tn2) • ((x tn2 - x tn) - h • dx tn2) - (h * δ tn2) • (x tn2 - x tn) +
        ((1 - Γ tn2) • (h • dx tn2) + (h * δ tn2) • x tn2 +
          (h * θ tn2) • fbResidualOp A B (γ tn2) (x tn2) - (δ tn2 * h) • xHat) := by
    dsimp only [end2]; module
  have hΓ1_tn2 : |1 - Γ tn2| ≤ M_Γ + 1 :=
    (abs_sub (1 : ℝ) (Γ tn2)).trans (by rw [abs_one]; linarith [hΓ_bd tn2 htn2])
  have hend2_norm : ‖x tn2 - end2‖ ≤ C_end * h ^ 2 := by
    rw [hend2_eq, hzero_end2, add_zero]
    have htri := norm_sub_le ((1 - Γ tn2) • ((x tn2 - x tn) - h • dx tn2))
      ((h * δ tn2) • (x tn2 - x tn))
    have ht1 : ‖(1 - Γ tn2) • ((x tn2 - x tn) - h • dx tn2)‖ ≤
        (M_Γ + 1) * ((max 0 L_v / 2) * h ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hΓ1_tn2 hderiv_err2 (norm_nonneg _) (by positivity)
    have ht2 : ‖(h * δ tn2) • (x tn2 - x tn)‖ ≤ M_δ * M_v * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
      calc h * |δ tn2| * ‖x tn2 - x tn‖
          ≤ h * M_δ * (M_v * h) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hδ_bd tn2 htn2) hh.le) hstep2 (norm_nonneg _)
              (mul_nonneg hh.le hM_δ)
        _ = M_δ * M_v * h ^ 2 := by ring
    dsimp only [C_end]
    linarith
  have hγ_tn2 : γ tn2 ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν) :=
    ⟨lt_of_lt_of_le hγMin (hγ_range tn2 htn2).1, lt_of_le_of_lt (hγ_range tn2 htn2).2 hγMax⟩
  have hγ_tn : γ tn ∈ Set.Ioo (max 0 (-2 * ρ)) (2 * ν) :=
    ⟨lt_of_lt_of_le hγMin (hγ_range tn htn).1, lt_of_le_of_lt (hγ_range tn htn).2 hγMax⟩
  have hR_sens := norm_smul_splittingOp_sub_le hA hν hB one_pos one_pos
    hγ_tn2 hγ_tn hxBar (x tn2) wn
  rw [one_smul, one_smul, splittingOp_one, splittingOp_one] at hR_sens
  have hxn2_wn : ‖x tn2 - wn‖ ≤ (1 + M_φ) * M_v * h := by
    have hrew : x tn2 - wn = (x tn2 - x tn) - φ tn • (x tn - x tn1) := by dsimp only [wn]; abel
    rw [hrew]
    have htri := norm_sub_le (x tn2 - x tn) (φ tn • (x tn - x tn1))
    have hφ_term : ‖φ tn • (x tn - x tn1)‖ ≤ M_φ * (M_v * h) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hφ_bd tn htn) hstep1 (norm_nonneg _) hM_φ
    linarith
  have hγ2_ge : γMin ≤ γ tn2 := (hγ_range tn2 htn2).1
  have hΩ2_inv : 1 / cocoercivityConst ρ ν 1 (γ tn2) ≤ ΩLow⁻¹ := by
    rw [cocoercivityConst_def, one_mul, one_div]
    exact inv_anti₀ hΩ_pos (hΩ_le tn2 htn2)
  have hγ_diff : |γ tn2 - γ tn| ≤ max 0 L_γ * h := by
    have h1 := (hγ_lip tn2 htn2 tn htn).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_γ) (abs_nonneg _))
    rwa [htn2_sub, abs_of_pos hh] at h1
  have hR_wn_diff : ‖fbResidualOp A B (γ tn2) (x tn2) - (wn - yn)‖ ≤ K_R * h := by
    have hyn_eq : wn - yn = fbResidualOp A B (γ tn) wn := rfl
    rw [hyn_eq]
    have hcoef1 : 4 * (1 / cocoercivityConst ρ ν 1 (γ tn2) + 4) * (ν / γ tn2) ≤
        4 * (ΩLow⁻¹ + 4) * (ν / γMin) := by
      have hνγ : ν / γ tn2 ≤ ν / γMin := div_le_div_of_nonneg_left hν.le hγMin_pos hγ2_ge
      have hνγ_nn : 0 ≤ ν / γ tn2 := div_nonneg hν.le (hγMin_pos.le.trans hγ2_ge)
      gcongr
    have hcoef2 : 2 * |γ tn2 - γ tn| / γ tn2 ≤ 2 * (max 0 L_γ * h) / γMin :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hγ_diff (by norm_num))
        hγMin_pos hγ2_ge
    have hcoef3 : 8 * ν * |γ tn2 - γ tn| / γ tn2 ≤ 8 * ν * (max 0 L_γ * h) / γMin :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hγ_diff (mul_nonneg (by norm_num) hν.le)) hγMin_pos hγ2_ge
    have hm1 : 4 * (1 / cocoercivityConst ρ ν 1 (γ tn2) + 4) * (ν / γ tn2) * ‖x tn2 - wn‖ ≤
        4 * (ΩLow⁻¹ + 4) * (ν / γMin) * ((1 + M_φ) * M_v * h) :=
      mul_le_mul hcoef1 hxn2_wn (norm_nonneg _) (by positivity)
    have hm2 : 2 * |γ tn2 - γ tn| / γ tn2 * ‖x tn2 - xBar‖ ≤
        (2 * (max 0 L_γ * h) / γMin) * M_x :=
      mul_le_mul hcoef2 (hx_xBar tn2 htn2) (norm_nonneg _) (by positivity)
    have hm3 : 8 * ν * |γ tn2 - γ tn| / γ tn2 * ‖B (x tn2)‖ ≤
        (8 * ν * (max 0 L_γ * h) / γMin) * M_B :=
      mul_le_mul hcoef3 (hBx_bd tn2 htn2) (norm_nonneg _) (by positivity)
    have hexp : 4 * (ΩLow⁻¹ + 4) * (ν / γMin) * ((1 + M_φ) * M_v * h) +
        (2 * (max 0 L_γ * h) / γMin) * M_x +
        (8 * ν * (max 0 L_γ * h) / γMin) * M_B = K_R * h := by
      dsimp only [K_R]; ring
    linarith
  have hR_tn_wn : ‖fbResidualOp A B (γ tn) (x tn) - (wn - yn)‖ ≤ ΩLow⁻¹ * (M_φ * M_v) * h := by
    have hR_lip := norm_fbResidualOp_sub_le hA hν hB one_pos hγ_tn (x tn) wn
    have hΩ_inv : 1 / cocoercivityConst ρ ν 1 (γ tn) ≤ ΩLow⁻¹ := by
      rw [cocoercivityConst_def, one_mul, one_div]
      exact inv_anti₀ hΩ_pos (hΩ_le tn htn)
    have hwn_diff : ‖x tn - wn‖ ≤ M_φ * (M_v * h) := by
      have heq : x tn - wn = -(φ tn • (x tn - x tn1)) := by dsimp only [wn]; abel
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hφ_bd tn htn) hstep1 (norm_nonneg _) hM_φ
    have hyn_eq : wn - yn = fbResidualOp A B (γ tn) wn := rfl
    rw [hyn_eq]
    calc ‖fbResidualOp A B (γ tn) (x tn) - fbResidualOp A B (γ tn) wn‖
        ≤ (1 / cocoercivityConst ρ ν 1 (γ tn)) * ‖x tn - wn‖ := hR_lip
      _ ≤ ΩLow⁻¹ * (M_φ * (M_v * h)) :=
          mul_le_mul hΩ_inv hwn_diff (norm_nonneg _) (inv_nonneg.mpr hΩ_pos.le)
      _ = ΩLow⁻¹ * (M_φ * M_v) * h := by ring
  have hwn_yn_norm : ‖wn - yn‖ ≤ M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀) := by
    have h1 := norm_le_norm_sub_add (wn - yn) (fbResidualOp A B (γ tn) (x tn))
    rw [norm_sub_rev (wn - yn)] at h1
    have h2 : ΩLow⁻¹ * (M_φ * M_v) * h ≤ ΩLow⁻¹ * (M_φ * M_v) * (T - t₀) :=
      mul_le_mul_of_nonneg_left hh_le_T (by positivity)
    linarith [hR_bd tn htn]
  have hδ_diff : |δ tn2 - δ tn| ≤ max 0 L_δ * h := by
    have h1 := (hδ_lip tn2 htn2 tn htn).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_δ) (abs_nonneg _))
    rwa [htn2_sub, abs_of_pos hh] at h1
  have hΓ_diff : |Γ tn2 - Γ tn| ≤ max 0 L_Γ * h := by
    have h1 := (hΓ_lip tn2 htn2 tn htn).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_Γ) (abs_nonneg _))
    rwa [htn2_sub, abs_of_pos hh] at h1
  have hθ_diff : |θ tn2 - θ tn| ≤ max 0 L_θ * h := by
    have h1 := (hθ_lip tn2 htn2 tn htn).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_θ) (abs_nonneg _))
    rwa [htn2_sub, abs_of_pos hh] at h1
  let target : H := (δ tn * h) • xHat + (1 - δ tn * h) •
      (x tn + Γ tn • (x tn - x tn1) - (h * θ tn) • (wn - yn))
  have hshift_eq : end2 - target =
      ((δ tn2 - δ tn) * h) • (xHat - x tn) +
      (Γ tn2 - Γ tn) • (x tn2 - x tn) +
      Γ tn • ((x tn2 - x tn) - (x tn - x tn1)) -
      (h * (θ tn2 - θ tn)) • fbResidualOp A B (γ tn2) (x tn2) -
      (h * θ tn) • (fbResidualOp A B (γ tn2) (x tn2) - (wn - yn)) +
      ((δ tn * h) • (Γ tn • (x tn - x tn1)) - (δ tn * h) • ((h * θ tn) • (wn - yn))) := by
    dsimp only [end2, target]
    module
  have hs1 : ‖((δ tn2 - δ tn) * h) • (xHat - x tn)‖ ≤ max 0 L_δ * M_xHat * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh, norm_sub_rev]
    calc |δ tn2 - δ tn| * h * ‖x tn - xHat‖
        ≤ (max 0 L_δ * h) * h * M_xHat :=
          mul_le_mul (mul_le_mul_of_nonneg_right hδ_diff hh.le) (hx_xHat tn htn) (norm_nonneg _)
            (by positivity)
      _ = max 0 L_δ * M_xHat * h ^ 2 := by ring
  have hs2 : ‖(Γ tn2 - Γ tn) • (x tn2 - x tn)‖ ≤ max 0 L_Γ * M_v * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Γ tn2 - Γ tn| * ‖x tn2 - x tn‖
        ≤ (max 0 L_Γ * h) * (M_v * h) := mul_le_mul hΓ_diff hstep2 (norm_nonneg _) (by positivity)
      _ = max 0 L_Γ * M_v * h ^ 2 := by ring
  have hs3 : ‖Γ tn • ((x tn2 - x tn) - (x tn - x tn1))‖ ≤ M_Γ * max 0 L_v * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Γ tn| * ‖(x tn2 - x tn) - (x tn - x tn1)‖
        ≤ M_Γ * (max 0 L_v * h ^ 2) :=
          mul_le_mul (hΓ_bd tn htn) hsec (norm_nonneg _) hM_Γ
      _ = M_Γ * max 0 L_v * h ^ 2 := by ring
  have hs4 : ‖(h * (θ tn2 - θ tn)) • fbResidualOp A B (γ tn2) (x tn2)‖ ≤
      max 0 L_θ * M_R * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc h * |θ tn2 - θ tn| * ‖fbResidualOp A B (γ tn2) (x tn2)‖
        ≤ h * (max 0 L_θ * h) * M_R :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθ_diff hh.le) (hR_bd tn2 htn2) (norm_nonneg _)
            (by positivity)
      _ = max 0 L_θ * M_R * h ^ 2 := by ring
  have hs5 : ‖(h * θ tn) • (fbResidualOp A B (γ tn2) (x tn2) - (wn - yn))‖ ≤
      M_θ * K_R * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc h * |θ tn| * ‖fbResidualOp A B (γ tn2) (x tn2) - (wn - yn)‖
        ≤ h * M_θ * (K_R * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hθ_bd tn htn) hh.le) hR_wn_diff (norm_nonneg _)
            (by positivity)
      _ = M_θ * K_R * h ^ 2 := by ring
  have hs6a : ‖(δ tn * h) • (Γ tn • (x tn - x tn1))‖ ≤ M_δ * M_Γ * M_v * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh, norm_smul, Real.norm_eq_abs]
    calc |δ tn| * h * (|Γ tn| * ‖x tn - x tn1‖)
        ≤ M_δ * h * (M_Γ * (M_v * h)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hδ_bd tn htn) hh.le)
            (mul_le_mul (hΓ_bd tn htn) hstep1 (norm_nonneg _) hM_Γ) (by positivity)
            (mul_nonneg hM_δ hh.le)
      _ = M_δ * M_Γ * M_v * h ^ 2 := by ring
  have hs6b : ‖(δ tn * h) • ((h * θ tn) • (wn - yn))‖ ≤
      M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀)) * h ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hh]
    calc |δ tn| * h * (h * |θ tn| * ‖wn - yn‖)
        = (|δ tn| * |θ tn|) * ‖wn - yn‖ * h ^ 2 := by ring
      _ ≤ (M_δ * M_θ) * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀)) * h ^ 2 := by
          gcongr
          · exact hδ_bd tn htn
          · exact hθ_bd tn htn
      _ = M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀)) * h ^ 2 := by ring
  have hshift_norm : ‖end2 - target‖ ≤
      (max 0 L_δ * M_xHat + max 0 L_Γ * M_v + M_Γ * max 0 L_v +
        max 0 L_θ * M_R + M_θ * K_R + M_δ * M_Γ * M_v +
        M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀))) * h ^ 2 := by
    rw [hshift_eq]
    have ht_all : ‖((δ tn2 - δ tn) * h) • (xHat - x tn) + (Γ tn2 - Γ tn) • (x tn2 - x tn) +
          Γ tn • ((x tn2 - x tn) - (x tn - x tn1)) -
          (h * (θ tn2 - θ tn)) • fbResidualOp A B (γ tn2) (x tn2) -
          (h * θ tn) • (fbResidualOp A B (γ tn2) (x tn2) - (wn - yn)) +
          ((δ tn * h) • (Γ tn • (x tn - x tn1)) - (δ tn * h) • ((h * θ tn) • (wn - yn)))‖ ≤
        ‖((δ tn2 - δ tn) * h) • (xHat - x tn)‖ + ‖(Γ tn2 - Γ tn) • (x tn2 - x tn)‖ +
          ‖Γ tn • ((x tn2 - x tn) - (x tn - x tn1))‖ +
          ‖(h * (θ tn2 - θ tn)) • fbResidualOp A B (γ tn2) (x tn2)‖ +
          ‖(h * θ tn) • (fbResidualOp A B (γ tn2) (x tn2) - (wn - yn))‖ +
          ‖(δ tn * h) • (Γ tn • (x tn - x tn1))‖ +
          ‖(δ tn * h) • ((h * θ tn) • (wn - yn))‖ := by
      refine (norm_add_le _ _).trans ?_
      have h1 := norm_sub_le
        (((δ tn2 - δ tn) * h) • (xHat - x tn) + (Γ tn2 - Γ tn) • (x tn2 - x tn) +
          Γ tn • ((x tn2 - x tn) - (x tn - x tn1)) -
          (h * (θ tn2 - θ tn)) • fbResidualOp A B (γ tn2) (x tn2))
        ((h * θ tn) • (fbResidualOp A B (γ tn2) (x tn2) - (wn - yn)))
      have h2 := norm_sub_le
        (((δ tn2 - δ tn) * h) • (xHat - x tn) + (Γ tn2 - Γ tn) • (x tn2 - x tn) +
          Γ tn • ((x tn2 - x tn) - (x tn - x tn1)))
        ((h * (θ tn2 - θ tn)) • fbResidualOp A B (γ tn2) (x tn2))
      have h3 := norm_add_le
        (((δ tn2 - δ tn) * h) • (xHat - x tn) + (Γ tn2 - Γ tn) • (x tn2 - x tn))
        (Γ tn • ((x tn2 - x tn) - (x tn - x tn1)))
      have h4 := norm_add_le
        (((δ tn2 - δ tn) * h) • (xHat - x tn))
        ((Γ tn2 - Γ tn) • (x tn2 - x tn))
      have h5 := norm_sub_le
        ((δ tn * h) • (Γ tn • (x tn - x tn1)))
        ((δ tn * h) • ((h * θ tn) • (wn - yn)))
      linarith
    have hsum : max 0 L_δ * M_xHat * h ^ 2 + max 0 L_Γ * M_v * h ^ 2 + M_Γ * max 0 L_v * h ^ 2 +
        max 0 L_θ * M_R * h ^ 2 + M_θ * K_R * h ^ 2 + M_δ * M_Γ * M_v * h ^ 2 +
        M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀)) * h ^ 2 =
        (max 0 L_δ * M_xHat + max 0 L_Γ * M_v + M_Γ * max 0 L_v +
          max 0 L_θ * M_R + M_θ * K_R + M_δ * M_Γ * M_v +
          M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀))) * h ^ 2 := by ring
    linarith
  have hfinal := norm_le_norm_sub_add (x tn2 - target) (x tn2 - end2)
  rw [show x tn2 - target - (x tn2 - end2) = end2 - target by abel] at hfinal
  have hsum : C_end * h ^ 2 +
      (max 0 L_δ * M_xHat + max 0 L_Γ * M_v + M_Γ * max 0 L_v +
        max 0 L_θ * M_R + M_θ * K_R + M_δ * M_Γ * M_v +
        M_δ * M_θ * (M_R + ΩLow⁻¹ * (M_φ * M_v) * (T - t₀))) * h ^ 2 = C * h ^ 2 := by
    dsimp only [C]; ring
  linarith

end DiscretizationConsistency

end Papers.arxiv_2609_02479
