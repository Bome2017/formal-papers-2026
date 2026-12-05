module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Discrete Micro--Macro AP and IMEX Schemes in 1D-1V

Formalization of Sections 3.1--3.2 (`paper-arxiv.tex`,
`arXiv:2608.07197`) on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Microscopic projection and moment preservation** (`\eqref{14}`, `\eqref{17}`, `\eqref{17:Bis}`):
  `microProjPerpExpanded1D_eq_maxwellianProjPerp1D`, `solvesSemiDiscreteMicro1D_iff_discrete14`,
  `solvesSemiDiscreteMicro1D_iff_eulerForm`, `microStepRHS1D_moments`,
  `solvesSemiDiscreteMicro1D_preserves_zeroMoments`.
- **Exact IMEX / AP equivalence** (`\eqref{18}`--`\eqref{AP-Poi}`, Definition `def:AP`):
  `semiDiscreteAPAux1D`, `solvesSemiDiscreteIMEX1D_implies_AP`,
  `semiDiscreteMomResidual1D`, `solvesSemiDiscreteAP1D_continuity`,
  `solvesSemiDiscreteAP1D_implies_IMEX_up_to_const`,
  `solvesSemiDiscreteAP1D_implies_IMEX_of_zero_at_point`,
  `solvesSemiDiscreteAP1D_implies_IMEX_of_tendsto_zero`.
- **Low-Mach and quasi-neutral limit** (Proposition `prop-semidis-lowmach_model`,
  `\eqref{21:0}`--`\eqref{25:0}`): `tendsto_zero_of_solvesSemiDiscreteMicro1D`,
  `solvesSemiDiscreteAP1D_limit_M_zero`, `solvesSemiDiscreteAPLimit1D_lam_zero_iff`,
  `solvesSemiDiscreteAPLimit1D_lam_ne_zero_iff`,
  `solvesSemiDiscreteAPLimit1D_uniform_dirichlet_unique`,
  `solvesSemiDiscreteAPLimit1D_continuity`, `solvesSemiDiscreteAPLimit1D_boltzmann_iff`,
  `solvesSemiDiscreteAPLimit1D_boltzmann_lag`, `solvesSemiDiscreteAPLimit1D_momentum_hilbert`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Asymptotics

private lemma contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv] at hf; exact hf.2.2

private lemma diff_of_c1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)

private lemma diff_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)

private lemma diff_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) :=
  (contDiff_one_deriv hf).differentiable (by norm_num)

private lemma cont_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv f) :=
  (contDiff_one_deriv hf).continuous

private lemma cont_deriv_of_c1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiff_succ_iff_deriv] at hf; exact hf.2.2.continuous

private lemma cont_deriv2_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  cont_deriv_of_c1 (contDiff_one_deriv hf)

/-! ### 1. Microscopic Projection Formula and Moment Preservation -/

section Microscopic

/-- Explicit expanded form `\eqref{17:Bis}` of `(I - Π_{M^k}) f^k` agrees with
`KineticTransport.maxwellianProjPerp1D nK (M * uK) T0 fK` whenever `fK` and `w ↦ w * fK w` are
integrable (physically applied with `nK ≠ 0` and `0 < T0`). -/
theorem microProjPerpExpanded1D_eq_maxwellianProjPerp1D (M T0 nK uK : ℝ) {fK : ℝ → ℝ}
    (hf0 : Integrable fK volume) (hf1 : Integrable (fun w : ℝ ↦ w * fK w) volume) (v : ℝ) :
    microProjPerpExpanded1D M T0 nK uK fK v = maxwellianProjPerp1D nK (M * uK) T0 fK v := by
  rw [microProjPerpExpanded1D_apply, maxwellianProjPerp1D_eq_expanded nK (M * uK) T0 hf0 hf1 v]
  ring

private lemma micro14_alg {M dt kappa eta dphi gK gN nu P : ℝ} (hM : M ≠ 0) :
    (kappa / dt + nu) * gN = (kappa / dt) * gK - (kappa / M) * (eta * dphi + P) ↔
      M * kappa * ((gN - gK) / dt) + kappa * P + kappa * eta * dphi = -(M * nu * gN) := by
  have hc : M * ((kappa / M) * (eta * dphi + P)) = kappa * (eta * dphi + P) := by field_simp [hM]
  have hr : M * ((kappa / dt + nu) * gN) =
      M * kappa * ((gN - gK) / dt) + M * nu * gN + M * ((kappa / dt) * gK) := by ring
  exact ⟨fun h ↦ by have := congrArg (M * ·) h; linarith,
    fun h ↦ mul_left_cancel₀ hM (by linarith)⟩

/-- Equivalence between `SolvesSemiDiscreteMicro1D` (`\eqref{17}`) and the semi-discrete
backward-Euler-in-collision discretization of `\eqref{14}` for `M ≠ 0`. -/
theorem solvesSemiDiscreteMicro1D_iff_discrete14 {M : ℝ} (hM : M ≠ 0)
    (dt kappa eta T0 : ℝ) (nuEE nK uK phiK : ℝ → ℝ) (gK gNext : ℝ → ℝ → ℝ) :
    SolvesSemiDiscreteMicro1D M dt kappa eta T0 nuEE nK uK phiK gK gNext ↔
      let mK : ℝ → ℝ → ℝ := fun y w ↦ maxwellian1D (nK y) (M * uK y) T0 w
      ∀ x v, M * kappa * ((gNext x v - gK x v) / dt) +
        kappa * maxwellianProjPerp1D (nK x) (M * uK x) T0
          (fun w ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)) v +
        kappa * eta * deriv phiK x * deriv (gK x) v = -(M * nuEE x * gNext x v) := by
  rw [solvesSemiDiscreteMicro1D_iff]
  refine forall₂_congr fun x v ↦ ?_
  rw [microStepRHS1D_apply]; dsimp only
  simpa only [mul_assoc] using micro14_alg (M := M) (dt := dt) (kappa := kappa) (eta := eta)
    (dphi := deriv phiK x * deriv (gK x) v) (gK := gK x v) (gN := gNext x v) (nu := nuEE x)
    (P := maxwellianProjPerp1D (nK x) (M * uK x) T0
      (fun w ↦ w * (deriv (fun y ↦ gK y w) x +
        deriv (fun y ↦ maxwellian1D (nK y) (M * uK y) T0 w) x)) v) hM

/-- Equivalence between `SolvesSemiDiscreteMicro1D` (`\eqref{17}`) and the explicit
`(κ ∂_t + ν_ee) g` rearrangement. -/
theorem solvesSemiDiscreteMicro1D_iff_eulerForm (M dt kappa eta T0 : ℝ)
    (nuEE nK uK phiK : ℝ → ℝ) (gK gNext : ℝ → ℝ → ℝ) :
    SolvesSemiDiscreteMicro1D M dt kappa eta T0 nuEE nK uK phiK gK gNext ↔
      let mK : ℝ → ℝ → ℝ := fun y w ↦ maxwellian1D (nK y) (M * uK y) T0 w
      ∀ x v, kappa * ((gNext x v - gK x v) / dt) + nuEE x * gNext x v =
        -(kappa / M) * (eta * deriv phiK x * deriv (gK x) v +
          maxwellianProjPerp1D (nK x) (M * uK x) T0
            (fun w ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)) v) := by
  rw [solvesSemiDiscreteMicro1D_iff]
  refine forall₂_congr fun x v ↦ ?_
  rw [microStepRHS1D_apply]; dsimp only
  have hr : kappa * ((gNext x v - gK x v) / dt) + nuEE x * gNext x v =
      (kappa / dt + nuEE x) * gNext x v - (kappa / dt) * gK x v := by ring
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma integral_mul_deriv_eq_neg_integral {f : ℝ → ℝ}
    (hd : ∀ v : ℝ, DifferentiableAt ℝ f v) (hf : Integrable f volume)
    (hvf : Integrable (fun v : ℝ ↦ v * f v) volume)
    (hvdf : Integrable (fun v : ℝ ↦ v * deriv f v) volume) :
    (∫ v : ℝ, v * deriv f v) = -(∫ v : ℝ, f v) := by
  have hderiv : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ w * f w) (f v + v * deriv f v) v := fun v ↦ by
    simpa [one_mul] using (hasDerivAt_id v).fun_mul (hd v).hasDerivAt
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hf.fun_add hvdf) hvf
  rw [integral_add hf hvdf] at hzero; linarith

private lemma integrable_pow_mul_deriv_maxwellian1D_param {M T0 : ℝ} (hT0 : 0 < T0)
    {nK uK : ℝ → ℝ} {x : ℝ} (hnK : DifferentiableAt ℝ nK x) (huK : DifferentiableAt ℝ uK x)
    (k : ℕ) :
    Integrable
      (fun w : ℝ ↦ w ^ k * deriv (fun y : ℝ ↦ maxwellian1D (nK y) (M * uK y) T0 w) x)
      volume := by
  have hc : HasDerivAt (fun y : ℝ ↦ M * uK y) (M * deriv uK x) x := huK.hasDerivAt.const_mul M
  have h0 : Integrable (fun w : ℝ ↦
      (deriv nK x) * (w ^ k * maxwellian1D 1 (M * uK x) T0 w)) volume :=
    (integrable_pow_mul_maxwellian1D 1 (M * uK x) hT0 k).const_mul (deriv nK x)
  have h1 : Integrable (fun w : ℝ ↦ ((M * deriv uK x) / T0) *
      (w ^ (k + 1) * maxwellian1D (nK x) (M * uK x) T0 w -
        (M * uK x) * (w ^ k * maxwellian1D (nK x) (M * uK x) T0 w))) volume :=
    ((Integrable.sub (integrable_pow_mul_maxwellian1D (nK x) (M * uK x) hT0 (k + 1))
      ((integrable_pow_mul_maxwellian1D (nK x) (M * uK x) hT0 k).const_mul (M * uK x))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)).const_mul ((M * deriv uK x) / T0)
  refine (h0.fun_add h1).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [(hasDerivAt_maxwellian1D_param hnK.hasDerivAt hc hT0.ne' w).deriv, maxwellian1D_apply]
  ring

/-- Vanishing of the zeroth and first velocity moments of `microStepRHS1D` when `gK x` has zero
zeroth and first moments, `nK ≠ 0`, `0 < T0`, and `gK x` and the flux `w ∂_x (gK + mK)` have
integrable moments. -/
theorem microStepRHS1D_moments (M dt kappa eta T0 nK uK dxPhiK : ℝ)
    (hnK : nK ≠ 0) (hT0 : 0 < T0) {gK mK : ℝ → ℝ → ℝ} {x : ℝ}
    (hg0 : (∫ v : ℝ, gK x v) = 0) (hg1 : (∫ v : ℝ, v * gK x v) = 0)
    (hgDiff : ∀ v : ℝ, DifferentiableAt ℝ (gK x) v)
    (hgInt0 : Integrable (gK x) volume)
    (hgInt1 : Integrable (fun v : ℝ ↦ v * gK x v) volume)
    (hdgInt0 : Integrable (deriv (gK x)) volume)
    (hdgInt1 : Integrable (fun v : ℝ ↦ v * deriv (gK x) v) volume)
    (hFlux0 : Integrable
      (fun w : ℝ ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)) volume)
    (hFlux1 : Integrable
      (fun w : ℝ ↦ w * (w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x))) volume) :
    (∫ v : ℝ, microStepRHS1D M dt kappa eta T0 nK uK dxPhiK gK mK x v) = 0 ∧
    (∫ v : ℝ, v * microStepRHS1D M dt kappa eta T0 nK uK dxPhiK gK mK x v) = 0 := by
  let flux : ℝ → ℝ := fun w ↦ w * (deriv (fun y ↦ gK y w) x + deriv (fun y ↦ mK y w) x)
  have hperpInt0 : Integrable (maxwellianProjPerp1D nK (M * uK) T0 flux) volume := by
    rw [maxwellianProjPerp1D_def]
    exact (Integrable.sub hFlux0 (integrable_maxwellianProj1D nK (M * uK) hT0 flux)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hperpInt1 :
      Integrable (fun v : ℝ ↦ v * maxwellianProjPerp1D nK (M * uK) T0 flux v) volume :=
    (Integrable.sub hFlux1 (integrable_mul_maxwellianProj1D nK (M * uK) hT0 flux)).congr
      (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [Pi.sub_apply, flux]; rw [maxwellianProjPerp1D_apply]; ring)
  have hd0 : (∫ v : ℝ, deriv (gK x) v) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun v ↦ (hgDiff v).hasDerivAt) hdgInt0 hgInt0
  have hd1 : (∫ v : ℝ, v * deriv (gK x) v) = 0 := by
    rw [integral_mul_deriv_eq_neg_integral hgDiff hgInt0 hgInt1 hdgInt1, hg0, neg_zero]
  constructor
  · have heq : (fun v : ℝ ↦ microStepRHS1D M dt kappa eta T0 nK uK dxPhiK gK mK x v) =
        fun v ↦ (kappa / dt) * gK x v - (kappa / M) * ((eta * dxPhiK) * deriv (gK x) v +
          maxwellianProjPerp1D nK (M * uK) T0 flux v) :=
      funext fun v ↦ by rw [microStepRHS1D_apply]
    rw [heq, integral_sub (hgInt0.const_mul (kappa / dt))
        (((hdgInt0.const_mul (eta * dxPhiK)).fun_add hperpInt0).const_mul (kappa / M)),
      integral_const_mul, hg0, integral_const_mul,
      integral_add (hdgInt0.const_mul (eta * dxPhiK)) hperpInt0,
      integral_const_mul, hd0, integral_maxwellianProjPerp1D_eq_zero hnK (M * uK) hT0 hFlux0]
    ring
  · have heq : (fun v : ℝ ↦ v * microStepRHS1D M dt kappa eta T0 nK uK dxPhiK gK mK x v) =
        fun v ↦ (kappa / dt) * (v * gK x v) - (kappa / M) * ((eta * dxPhiK) * (v * deriv (gK x) v) +
          v * maxwellianProjPerp1D nK (M * uK) T0 flux v) :=
      funext fun v ↦ by rw [microStepRHS1D_apply]; ring
    rw [heq, integral_sub (hgInt1.const_mul (kappa / dt))
        (((hdgInt1.const_mul (eta * dxPhiK)).fun_add hperpInt1).const_mul (kappa / M)),
      integral_const_mul, hg1, integral_const_mul,
      integral_add (hdgInt1.const_mul (eta * dxPhiK)) hperpInt1,
      integral_const_mul, hd1,
      integral_mul_maxwellianProjPerp1D_eq_zero hnK (M * uK) hT0 hFlux0 hFlux1]
    ring

/-- The semi-discrete microscopic scheme `\eqref{17}` preserves vanishing zeroth and first
velocity moments at the next step `gNext` whenever `κ / Δt + ν_ee(x) ≠ 0`, `n_e^k(x) ≠ 0`,
and `0 < T0`. -/
theorem solvesSemiDiscreteMicro1D_preserves_zeroMoments {M dt kappa eta T0 : ℝ}
    (hT0 : 0 < T0) {nuEE nK uK phiK : ℝ → ℝ} {gK gNext : ℝ → ℝ → ℝ}
    (hMicro : SolvesSemiDiscreteMicro1D M dt kappa eta T0 nuEE nK uK phiK gK gNext)
    (hcoeff : ∀ x, kappa / dt + nuEE x ≠ 0) (hnK : ∀ x, nK x ≠ 0)
    (hnKDiff : ∀ x, DifferentiableAt ℝ nK x) (huKDiff : ∀ x, DifferentiableAt ℝ uK x)
    (hg0 : ∀ x, (∫ v : ℝ, gK x v) = 0) (hg1 : ∀ x, (∫ v : ℝ, v * gK x v) = 0)
    (hgDiff : ∀ x v, DifferentiableAt ℝ (gK x) v)
    (hgInt0 : ∀ x, Integrable (gK x) volume)
    (hgInt1 : ∀ x, Integrable (fun v : ℝ ↦ v * gK x v) volume)
    (hdgInt0 : ∀ x, Integrable (deriv (gK x)) volume)
    (hdgInt1 : ∀ x, Integrable (fun v : ℝ ↦ v * deriv (gK x) v) volume)
    (hdxGInt1 : ∀ x, Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ gK y w) x) volume)
    (hdxGInt2 : ∀ x, Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ gK y w) x) volume) :
    ∀ x : ℝ, (∫ v : ℝ, gNext x v) = 0 ∧ (∫ v : ℝ, v * gNext x v) = 0 := by
  intro x
  let mK : ℝ → ℝ → ℝ := fun y w ↦ maxwellian1D (nK y) (M * uK y) T0 w
  have hm1 : Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ mK y w) x) volume :=
    (integrable_pow_mul_deriv_maxwellian1D_param (M := M) hT0 (hnKDiff x) (huKDiff x) 1).congr
      (Filter.Eventually.of_forall fun w ↦ by dsimp only [mK]; rw [pow_one])
  have hm2 : Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ mK y w) x) volume :=
    integrable_pow_mul_deriv_maxwellian1D_param (M := M) hT0 (hnKDiff x) (huKDiff x) 2
  have hmom := microStepRHS1D_moments M dt kappa eta T0 (nK x) (uK x) (deriv phiK x)
    (hnK x) hT0 (hg0 x) (hg1 x) (hgDiff x) (hgInt0 x) (hgInt1 x) (hdgInt0 x) (hdgInt1 x)
    (mK := mK)
    (((hdxGInt1 x).fun_add hm1).congr (Filter.Eventually.of_forall fun w ↦ by dsimp only; ring))
    (((hdxGInt2 x).fun_add hm2).congr (Filter.Eventually.of_forall fun w ↦ by dsimp only; ring))
  rw [solvesSemiDiscreteMicro1D_iff] at hMicro
  have hgNextEq : gNext x = fun v ↦ (kappa / dt + nuEE x)⁻¹ *
      microStepRHS1D M dt kappa eta T0 (nK x) (uK x) (deriv phiK x) gK mK x v := by
    funext v; have hxv := hMicro x v; field_simp [hcoeff x] at hxv ⊢; linarith
  refine ⟨by rw [hgNextEq, integral_const_mul, hmom.1, mul_zero], ?_⟩
  have hmul : (fun v : ℝ ↦ v * gNext x v) = fun v ↦ (kappa / dt + nuEE x)⁻¹ *
      (v * microStepRHS1D M dt kappa eta T0 (nK x) (uK x) (deriv phiK x) gK mK x v) :=
    funext fun v ↦ by rw [congrFun hgNextEq v]; ring
  rw [hmul, integral_const_mul, hmom.2, mul_zero]

end Microscopic

/-! ### 2. Exact Equivalence Between Semi-Discrete IMEX and AP Schemes -/

section EquivalenceIMEXAP

/-- Explicit auxiliary variable `L^{k+1}` constructed from IMEX solutions via integration of
`\eqref{L-def}` from `0` to `x`. -/
noncomputable def semiDiscreteAPAux1D (M eta T0 : ℝ) (nK nNext phiNext : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  -(T0 * nK x) - (1 / M ^ 2) *
    ((1 - M ^ 2) * T0 * nNext x - eta * (∫ y in (0 : ℝ)..x, nK y * deriv phiNext y) +
      ∫ v : ℝ, v ^ 2 * gNext x v)

theorem semiDiscreteAPAux1D_def (M eta T0 : ℝ) (nK nNext phiNext : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) :
    semiDiscreteAPAux1D M eta T0 nK nNext phiNext gNext = fun x ↦
      -(T0 * nK x) - (1 / M ^ 2) *
        ((1 - M ^ 2) * T0 * nNext x - eta * (∫ y in (0 : ℝ)..x, nK y * deriv phiNext y) +
          ∫ v : ℝ, v ^ 2 * gNext x v) :=
  funext fun _ ↦ by rw [semiDiscreteAPAux1D]

@[simp, grind =]
theorem semiDiscreteAPAux1D_apply (M eta T0 : ℝ) (nK nNext phiNext : ℝ → ℝ)
    (gNext : ℝ → ℝ → ℝ) (x : ℝ) :
    semiDiscreteAPAux1D M eta T0 nK nNext phiNext gNext x =
      -(T0 * nK x) - (1 / M ^ 2) *
        ((1 - M ^ 2) * T0 * nNext x - eta * (∫ y in (0 : ℝ)..x, nK y * deriv phiNext y) +
          ∫ v : ℝ, v ^ 2 * gNext x v) := by
  rw [semiDiscreteAPAux1D]

private lemma hasDerivAt_semiDiscreteAPAux1D (M eta T0 : ℝ) {nK nNext phiNext : ℝ → ℝ}
    {gNext : ℝ → ℝ → ℝ} (hnK : Continuous nK) (hdphi : Continuous (deriv phiNext))
    {x : ℝ} (hnKx : DifferentiableAt ℝ nK x) (hnNx : DifferentiableAt ℝ nNext x)
    (hpressx : DifferentiableAt ℝ (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x) :
    HasDerivAt (semiDiscreteAPAux1D M eta T0 nK nNext phiNext gNext)
      (-(T0 * deriv nK x) - (1 / M ^ 2) * ((1 - M ^ 2) * T0 * deriv nNext x -
        eta * nK x * deriv phiNext x + deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x)) x := by
  let fPhi : ℝ → ℝ := fun y ↦ nK y * deriv phiNext y
  have hfPhiCont : Continuous fPhi := hnK.mul hdphi
  have hIntPhi : HasDerivAt (fun z : ℝ ↦ ∫ y in (0 : ℝ)..z, fPhi y) (fPhi x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfPhiCont.intervalIntegrable 0 x)
      (hfPhiCont.stronglyMeasurableAtFilter volume (nhds x)) hfPhiCont.continuousAt
  have h1 := (hnKx.hasDerivAt.const_mul T0).neg
  have h2a := hnNx.hasDerivAt.const_mul ((1 - M ^ 2) * T0)
  have h2 :=
    ((h2a.fun_sub (hIntPhi.const_mul eta)).fun_add hpressx.hasDerivAt).const_mul (1 / M ^ 2)
  rw [semiDiscreteAPAux1D_def M eta T0 nK nNext phiNext gNext]
  convert h1.fun_sub h2 using 1
  dsimp only [fPhi]; ring

private lemma deriv_momUpdate {dt : ℝ} {nuK momFluxK LNext nuNext : ℝ → ℝ}
    (hnuK : ContDiff ℝ 1 nuK) (hmom : ContDiff ℝ 2 momFluxK) (hL : ContDiff ℝ 2 LNext)
    (hMom : ∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) (x : ℝ) :
    deriv nuNext x = deriv nuK x - dt * deriv (deriv momFluxK) x + dt * deriv (deriv LNext) x := by
  rw [show nuNext = fun y ↦ nuK y - dt * deriv momFluxK y + dt * deriv LNext y from funext hMom]
  exact (((diff_of_c1 hnuK x).hasDerivAt.fun_sub
    ((diff_deriv_of_c2 hmom x).hasDerivAt.const_mul dt)).fun_add
    ((diff_deriv_of_c2 hL x).hasDerivAt.const_mul dt)).deriv

/-- Constructive `IMEX → AP` equivalence (`\eqref{18}`--`\eqref{20}` implies `\eqref{21}`--
`\eqref{AP-Poi}` of Definition `def:AP`): given a `C^2` solution of `SolvesSemiDiscreteIMEX1D`
with `M ≠ 0` and `dt ≠ 0`, `L^{k+1} = semiDiscreteAPAux1D ...` satisfies
`SolvesSemiDiscreteAP1D`. -/
theorem solvesSemiDiscreteIMEX1D_implies_AP {M dt lam eta T0 : ℝ}
    (hM : M ≠ 0) (hdt : dt ≠ 0)
    {nI nK nuK : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ} {nNext nuNext phiNext : ℝ → ℝ}
    (hnK : ContDiff ℝ 2 nK) (hnuK : ContDiff ℝ 1 nuK)
    (hmomFlux : ContDiff ℝ 2 (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y))
    (hnNext : ContDiff ℝ 2 nNext) (hphiNext : ContDiff ℝ 2 phiNext)
    (hpress : ContDiff ℝ 2 (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v))
    (hIMEX : SolvesSemiDiscreteIMEX1D M dt lam eta T0 nI nK nuK gNext nNext nuNext phiNext) :
    SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK gNext nNext nuNext
      (semiDiscreteAPAux1D M eta T0 nK nNext phiNext gNext) phiNext := by
  rw [solvesSemiDiscreteIMEX1D_iff] at hIMEX
  rcases hIMEX with ⟨hCont, hMom, hPoi⟩
  let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
  let kineticPressNext : ℝ → ℝ := fun y ↦ ∫ v : ℝ, v ^ 2 * gNext y v
  let LNext : ℝ → ℝ := semiDiscreteAPAux1D M eta T0 nK nNext phiNext gNext
  have hd_nK := diff_of_c2 hnK; have hd2_nK := diff_deriv_of_c2 hnK
  have hd_nNext := diff_of_c2 hnNext; have hd2_nNext := diff_deriv_of_c2 hnNext
  have hd_dphi := diff_deriv_of_c2 hphiNext
  have hd_press := diff_of_c2 hpress; have hd2_press := diff_deriv_of_c2 hpress
  have hLDeriv : ∀ y : ℝ, deriv LNext y = -(T0 * deriv nK y) - (1 / M ^ 2) *
      ((1 - M ^ 2) * T0 * deriv nNext y - eta * nK y * deriv phiNext y +
        deriv kineticPressNext y) := fun y ↦
    (hasDerivAt_semiDiscreteAPAux1D M eta T0 hnK.continuous hd_dphi.continuous
      (hd_nK y) (hd_nNext y) (hd_press y)).deriv
  have hMomAP : ∀ x : ℝ, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x :=
    fun x ↦ by rw [hMom x, hLDeriv x]; ring
  have hLDerivFun : deriv LNext = fun y : ℝ ↦ -(T0 * deriv nK y) - (1 / M ^ 2) *
      ((1 - M ^ 2) * T0 * deriv nNext y - eta * (nK y * deriv phiNext y) +
        deriv kineticPressNext y) := funext fun y ↦ by rw [hLDeriv y]; ring
  have hL2Deriv : ∀ x : ℝ, deriv (deriv LNext) x = -(T0 * deriv (deriv nK) x) - (1 / M ^ 2) *
      ((1 - M ^ 2) * T0 * deriv (deriv nNext) x - eta * deriv (fun y ↦ nK y * deriv phiNext y) x +
        deriv (deriv kineticPressNext) x) := fun x ↦ by
    have hd2 := (((hd2_nNext x).hasDerivAt.const_mul ((1 - M ^ 2) * T0)).fun_sub
      (((hd_nK x).fun_mul (hd_dphi x)).hasDerivAt.const_mul eta)).fun_add
      (hd2_press x).hasDerivAt
    rw [hLDerivFun]
    exact (((hd2_nK x).hasDerivAt.const_mul T0).neg.fun_sub (hd2.const_mul (1 / M ^ 2))).deriv
  have hd_LDeriv : Differentiable ℝ (deriv LNext) := by
    rw [hLDerivFun]
    exact (hd2_nK.const_mul T0).neg.fun_sub ((((hd2_nNext.const_mul ((1 - M ^ 2) * T0)).fun_sub
      ((hd_nK.fun_mul hd_dphi).const_mul eta)).fun_add hd2_press).const_mul (1 / M ^ 2))
  rw [solvesSemiDiscreteAP1D_iff]
  refine ⟨fun x ↦ ?_, hMomAP, fun x ↦ ?_, hPoi⟩
  · have hnuFun : nuNext = fun y : ℝ ↦ nuK y - dt * deriv momFluxK y + dt * deriv LNext y :=
      funext hMomAP
    have hdNu : deriv nuNext x =
        deriv nuK x - dt * deriv (deriv momFluxK) x + dt * deriv (deriv LNext) x := by
      rw [hnuFun]
      exact (((diff_of_c1 hnuK x).hasDerivAt.fun_sub
        ((diff_deriv_of_c2 hmomFlux x).hasDerivAt.const_mul dt)).fun_add
        ((hd_LDeriv x).hasDerivAt.const_mul dt)).deriv
    have hcx := hCont x; rw [hdNu] at hcx; field_simp [hdt]; linarith
  · rw [hL2Deriv x]; field_simp [hM]; ring

/-- Residual of the integrated semi-discrete momentum force balance `\eqref{19}` / `\eqref{23}`:
its spatial derivative vanishes whenever `SolvesSemiDiscreteAP1D` holds. -/
noncomputable def semiDiscreteMomResidual1D (M T0 eta : ℝ)
    (nK phiNext LNext nNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  M ^ 2 * deriv LNext x + (1 - M ^ 2) * T0 * deriv nNext x + M ^ 2 * T0 * deriv nK x -
    eta * nK x * deriv phiNext x + deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x

theorem semiDiscreteMomResidual1D_def (M T0 eta : ℝ)
    (nK phiNext LNext nNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ) :
    semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext = fun x ↦
      M ^ 2 * deriv LNext x + (1 - M ^ 2) * T0 * deriv nNext x + M ^ 2 * T0 * deriv nK x -
        eta * nK x * deriv phiNext x + deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x :=
  funext fun _ ↦ by rw [semiDiscreteMomResidual1D]

@[simp, grind =]
theorem semiDiscreteMomResidual1D_apply (M T0 eta : ℝ)
    (nK phiNext LNext nNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ) (x : ℝ) :
    semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext x =
      M ^ 2 * deriv LNext x + (1 - M ^ 2) * T0 * deriv nNext x + M ^ 2 * T0 * deriv nK x -
        eta * nK x * deriv phiNext x + deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x := by
  rw [semiDiscreteMomResidual1D]

/-- From the semi-discrete AP equations `\eqref{21}`--`\eqref{22}` with `dt ≠ 0`, the discrete
continuity equation `\eqref{18}` (`nNext x = nK x - dt * deriv nuNext x`) holds identically. -/
theorem solvesSemiDiscreteAP1D_continuity {M dt lam eta T0 : ℝ} (hdt : dt ≠ 0)
    {nI nK nuK : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ} {nNext nuNext LNext phiNext : ℝ → ℝ}
    (hnuK : ContDiff ℝ 1 nuK)
    (hmomFlux : ContDiff ℝ 2 (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y))
    (hLNext : ContDiff ℝ 2 LNext)
    (hAP : SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK gNext nNext nuNext LNext phiNext) :
    (∀ x : ℝ, nNext x = nK x - dt * deriv nuNext x) ∧
    (∀ x : ℝ, deriv (fun y : ℝ ↦ nNext y - (nK y - dt * deriv nuNext y)) x = 0) := by
  rw [solvesSemiDiscreteAP1D_iff] at hAP
  rcases hAP with ⟨hWave, hMom, _, _⟩
  have hCont : ∀ x : ℝ, nNext x = nK x - dt * deriv nuNext x := fun x ↦ by
    have hdNu := deriv_momUpdate hnuK hmomFlux hLNext hMom x
    have hwx := congrArg (dt ^ 2 * ·) (hWave x)
    field_simp [hdt] at hwx; rw [hdNu]; linarith
  refine ⟨hCont, fun x ↦ ?_⟩
  rw [show (fun y : ℝ ↦ nNext y - (nK y - dt * deriv nuNext y)) = fun _ ↦ 0 from
    funext fun y ↦ by rw [hCont y, sub_self], deriv_const]

/-- Converse `AP → IMEX` up to a global spatial constant in the momentum balance: under `C^2`
regularity and `M ≠ 0, dt ≠ 0`, `SolvesSemiDiscreteAP1D` implies continuity `\eqref{18}` and
Poisson `\eqref{20}` exactly, and implies `\eqref{19}` up to the global constant
`(dt / M^2) * semiDiscreteMomResidual1D ... 0`. -/
theorem solvesSemiDiscreteAP1D_implies_IMEX_up_to_const {M dt lam eta T0 : ℝ}
    (hM : M ≠ 0) (hdt : dt ≠ 0)
    {nI nK nuK : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ} {nNext nuNext LNext phiNext : ℝ → ℝ}
    (hnK : ContDiff ℝ 2 nK) (hnuK : ContDiff ℝ 1 nuK)
    (hmomFlux : ContDiff ℝ 2 (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y))
    (hnNext : ContDiff ℝ 2 nNext) (hLNext : ContDiff ℝ 2 LNext) (hphiNext : ContDiff ℝ 2 phiNext)
    (hpress : ContDiff ℝ 2 (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v))
    (hAP : SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK gNext nNext nuNext LNext phiNext) :
    (∀ x : ℝ, nNext x = nK x - dt * deriv nuNext x) ∧
    (∀ x : ℝ, deriv (semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext) x = 0) ∧
    (∀ x y : ℝ, semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext x =
      semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext y) ∧
    (∀ x : ℝ, nuNext x =
      nuK x - dt * deriv (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y) x -
        dt * T0 * deriv nK x -
        (dt / M ^ 2) * ((1 - M ^ 2) * T0 * deriv nNext x - eta * nK x * deriv phiNext x) -
        (dt / M ^ 2) * deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x +
        (dt / M ^ 2) * semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext 0) ∧
    (∀ x : ℝ, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x) := by
  have hCont := (solvesSemiDiscreteAP1D_continuity hdt hnuK hmomFlux hLNext hAP).1
  rw [solvesSemiDiscreteAP1D_iff] at hAP
  rcases hAP with ⟨_, hMom, hForce, hPoi⟩
  have hd_nK := diff_of_c2 hnK; have hd2_nK := diff_deriv_of_c2 hnK
  have hd2_nNext := diff_deriv_of_c2 hnNext; have hd2_LNext := diff_deriv_of_c2 hLNext
  have hd_dphi := diff_deriv_of_c2 hphiNext; have hd2_press := diff_deriv_of_c2 hpress
  let R := semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext
  have hRfun : R = fun x : ℝ ↦ M ^ 2 * deriv LNext x + (1 - M ^ 2) * T0 * deriv nNext x +
      M ^ 2 * T0 * deriv nK x - eta * (nK x * deriv phiNext x) +
      deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x :=
    funext fun x ↦ by dsimp only [R]; rw [semiDiscreteMomResidual1D_apply]; ring
  have hRDiff : Differentiable ℝ R := by
    rw [hRfun]
    exact ((((hd2_LNext.const_mul (M ^ 2)).fun_add (hd2_nNext.const_mul ((1 - M ^ 2) * T0))).fun_add
      (hd2_nK.const_mul (M ^ 2 * T0))).fun_sub ((hd_nK.fun_mul hd_dphi).const_mul eta)).fun_add
      hd2_press
  have hRDeriv : ∀ x : ℝ, deriv R x = 0 := fun x ↦ by
    have hsum := (((((hd2_LNext x).hasDerivAt.const_mul (M ^ 2)).fun_add
      ((hd2_nNext x).hasDerivAt.const_mul ((1 - M ^ 2) * T0))).fun_add
      ((hd2_nK x).hasDerivAt.const_mul (M ^ 2 * T0))).fun_sub
      (((hd_nK x).fun_mul (hd_dphi x)).hasDerivAt.const_mul eta)).fun_add
      (hd2_press x).hasDerivAt
    rw [hRfun, hsum.deriv, hForce x]; ring
  have hRConst : ∀ x y : ℝ, R x = R y := is_const_of_deriv_eq_zero hRDiff hRDeriv
  refine ⟨hCont, hRDeriv, hRConst, fun x ↦ ?_, hPoi⟩
  have hRx := hRConst x 0; dsimp only [R] at hRx; rw [semiDiscreteMomResidual1D_apply] at hRx
  have hm := hMom x
  have hdtL : dt * deriv LNext x = (dt / M ^ 2) * (M ^ 2 * deriv LNext x) := by field_simp [hM]
  rw [hdtL, show M ^ 2 * deriv LNext x = semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext
    gNext 0 - (1 - M ^ 2) * T0 * deriv nNext x - M ^ 2 * T0 * deriv nK x +
    eta * nK x * deriv phiNext x - deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v) x by
    linarith] at hm
  rw [hm]; field_simp [hM]; ring

/-- Exact converse `AP → IMEX`: if `SolvesSemiDiscreteAP1D` holds and the momentum residual
vanishes at some point `x₀ : ℝ` (e.g., boundary condition at `x = 0`), then
`SolvesSemiDiscreteIMEX1D` holds everywhere. -/
theorem solvesSemiDiscreteAP1D_implies_IMEX_of_zero_at_point {M dt lam eta T0 : ℝ}
    (hM : M ≠ 0) (hdt : dt ≠ 0)
    {nI nK nuK : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ} {nNext nuNext LNext phiNext : ℝ → ℝ}
    (hnK : ContDiff ℝ 2 nK) (hnuK : ContDiff ℝ 1 nuK)
    (hmomFlux : ContDiff ℝ 2 (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y))
    (hnNext : ContDiff ℝ 2 nNext) (hLNext : ContDiff ℝ 2 LNext) (hphiNext : ContDiff ℝ 2 phiNext)
    (hpress : ContDiff ℝ 2 (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v))
    (hAP : SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK gNext nNext nuNext LNext phiNext)
    (x₀ : ℝ) (hx₀ : semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext x₀ = 0) :
    SolvesSemiDiscreteIMEX1D M dt lam eta T0 nI nK nuK gNext nNext nuNext phiNext := by
  rcases solvesSemiDiscreteAP1D_implies_IMEX_up_to_const hM hdt hnK hnuK hmomFlux hnNext hLNext
    hphiNext hpress hAP with ⟨hCont, _, hRConst, hMom, hPoi⟩
  have hR0 : semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext 0 = 0 := by
    rw [hRConst 0 x₀, hx₀]
  exact (solvesSemiDiscreteIMEX1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hCont, fun x ↦ by
    have hmx := hMom x; rw [hR0, mul_zero, add_zero] at hmx; exact hmx, hPoi⟩

/-- Exact converse `AP → IMEX` under decay at `+∞`: if the momentum residual tends to `0` at
`+∞`, then it vanishes identically and `SolvesSemiDiscreteIMEX1D` holds everywhere. -/
theorem solvesSemiDiscreteAP1D_implies_IMEX_of_tendsto_zero {M dt lam eta T0 : ℝ}
    (hM : M ≠ 0) (hdt : dt ≠ 0)
    {nI nK nuK : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ} {nNext nuNext LNext phiNext : ℝ → ℝ}
    (hnK : ContDiff ℝ 2 nK) (hnuK : ContDiff ℝ 1 nuK)
    (hmomFlux : ContDiff ℝ 2 (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y))
    (hnNext : ContDiff ℝ 2 nNext) (hLNext : ContDiff ℝ 2 LNext) (hphiNext : ContDiff ℝ 2 phiNext)
    (hpress : ContDiff ℝ 2 (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext y v))
    (hAP : SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK gNext nNext nuNext LNext phiNext)
    (htend : Tendsto (semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext)
      atTop (nhds 0)) :
    SolvesSemiDiscreteIMEX1D M dt lam eta T0 nI nK nuK gNext nNext nuNext phiNext := by
  rcases solvesSemiDiscreteAP1D_implies_IMEX_up_to_const hM hdt hnK hnuK hmomFlux hnNext hLNext
    hphiNext hpress hAP with ⟨hCont, _, hRConst, hMom, hPoi⟩
  have heqConst : semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext =
      fun _ ↦ semiDiscreteMomResidual1D M T0 eta nK phiNext LNext nNext gNext 0 :=
    funext fun x ↦ hRConst x 0
  rw [heqConst, tendsto_const_nhds_iff] at htend
  exact (solvesSemiDiscreteIMEX1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hCont, fun x ↦ by
    have hmx := hMom x; rw [htend, mul_zero, add_zero] at hmx; exact hmx, hPoi⟩

end EquivalenceIMEXAP

/-! ### 3. Low-Mach and Quasi-Neutral Limit (`prop-semidis-lowmach_model`) -/

section LowMachLimit

private lemma tendsto_zero_mul_isBigO {f g : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (nhds 0)) (hg : g =O[l] fun _ : ℝ ↦ (1 : ℝ)) :
    Tendsto (fun M ↦ f M * g M) l (nhds 0) := by
  have h1 := ((isLittleO_one_iff ℝ).mpr hf).mul_isBigO hg
  rw [show (fun _ : ℝ ↦ (1 : ℝ) * (1 : ℝ)) = fun _ ↦ 1 from by funext _; ring] at h1
  exact (isLittleO_one_iff ℝ).mp h1

/-- Under `κ = o(M^2)` as `M → 0`, any family solving the semi-discrete microscopic step
`\eqref{17}` with nonvanishing collision frequency and bounded `O(1)` right-hand terms satisfies
`g_e^{k+1}(x, v) → 0`. -/
theorem tendsto_zero_of_solvesSemiDiscreteMicro1D {dt eta T0 : ℝ}
    {nuEE nK uK phiK : ℝ → ℝ} {kappa : ℝ → ℝ} {gK gNext : ℝ → ℝ → ℝ → ℝ}
    (hMicro : ∀ᶠ M in nhdsWithin 0 ({0}ᶜ),
      SolvesSemiDiscreteMicro1D M dt (kappa M) eta T0 nuEE nK uK phiK (gK M) (gNext M))
    (hkappa : kappa =o[nhdsWithin 0 ({0}ᶜ)] fun M : ℝ ↦ M ^ 2)
    (hnuEE : ∀ x : ℝ, nuEE x ≠ 0)
    (hgK_bdd : ∀ x v : ℝ, (fun M : ℝ ↦ gK M x v) =O[nhdsWithin 0 ({0}ᶜ)] fun _ : ℝ ↦ (1 : ℝ))
    (htrans_bdd : ∀ x v : ℝ, (fun M : ℝ ↦ eta * deriv phiK x * deriv (gK M x) v +
      maxwellianProjPerp1D (nK x) (M * uK x) T0
        (fun w ↦ w * (deriv (fun y ↦ gK M y w) x +
          deriv (fun y ↦ maxwellian1D (nK y) (M * uK y) T0 w) x)) v)
      =O[nhdsWithin 0 ({0}ᶜ)] fun _ : ℝ ↦ (1 : ℝ)) :
    ∀ x v : ℝ, Tendsto (fun M : ℝ ↦ gNext M x v) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
  intro x v
  have hq := hkappa.tendsto_div_nhds_zero
  have hid : Tendsto (fun M : ℝ ↦ M) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
    continuous_id.continuousWithinAt
  have hne : ∀ᶠ M in nhdsWithin (0 : ℝ) ({0}ᶜ), M ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hM ↦ hM
  have hkM : Tendsto (fun M : ℝ ↦ kappa M / M) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
    (by simpa using hq.mul hid : Tendsto (fun M : ℝ ↦ (kappa M / M ^ 2) * M)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0)).congr' (hne.mono fun M hM ↦ by field_simp [hM])
  have hk0 : Tendsto (fun M : ℝ ↦ kappa M) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
    (by simpa using hq.mul (hid.pow 2) : Tendsto (fun M : ℝ ↦ (kappa M / M ^ 2) * M ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0)).congr' (hne.mono fun M hM ↦ by field_simp [hM])
  have hkdt : Tendsto (fun M : ℝ ↦ kappa M / dt) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    simpa [zero_div] using hk0.div_const dt
  have hden : Tendsto (fun M : ℝ ↦ kappa M / dt + nuEE x) (nhdsWithin 0 ({0}ᶜ)) (nhds (nuEE x)) :=
    by simpa [zero_add] using hkdt.add tendsto_const_nhds
  have hsub : Tendsto (fun M : ℝ ↦ (kappa M / dt) * gK M x v - (kappa M / M) *
      (eta * deriv phiK x * deriv (gK M x) v + maxwellianProjPerp1D (nK x) (M * uK x) T0
        (fun w ↦ w * (deriv (fun y ↦ gK M y w) x +
          deriv (fun y ↦ maxwellian1D (nK y) (M * uK y) T0 w) x)) v))
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    simpa only [sub_zero] using (tendsto_zero_mul_isBigO hkdt (hgK_bdd x v)).sub
      (tendsto_zero_mul_isBigO hkM (htrans_bdd x v))
  have hdiv := (hsub.congr fun M ↦ (microStepRHS1D_apply _ _ _ _ _ _ _ _ _ _ _ _).symm).div hden
    (hnuEE x)
  rw [zero_div] at hdiv
  refine hdiv.congr' ((hMicro.and (hden.eventually_ne (hnuEE x))).mono fun M ⟨hMM, hdn⟩ ↦ ?_)
  rw [solvesSemiDiscreteMicro1D_iff] at hMM
  have hMx := hMM x v; rw [mul_comm] at hMx; exact (eq_div_of_mul_eq hdn hMx).symm

/-- Proposition `prop-semidis-lowmach_model` (limit reduction as `M → 0`): a family solving
the semi-discrete AP macroscopic equations `\eqref{21}`--`\eqref{AP-Poi}` and the microscopic
step `\eqref{17}` under `κ = o(M^2)` with `O(κ)` second-order kinetic pressure gradient and
pointwise convergence of fields and spatial derivatives converges to a solution of
`SolvesSemiDiscreteAPLimit1D` (`\eqref{21:0}`--`\eqref{25:0}`). -/
theorem solvesSemiDiscreteAP1D_limit_M_zero {dt lam eta T0 : ℝ}
    {nI nK nuK uK phiK nuEE : ℝ → ℝ} {kappa : ℝ → ℝ}
    {nNext nuNext LNext phiNext : ℝ → ℝ → ℝ} {gK gNext : ℝ → ℝ → ℝ → ℝ}
    {n0 nu0 L0 phi0 : ℝ → ℝ} {g0 : ℝ → ℝ → ℝ}
    (hAP : ∀ᶠ M in nhdsWithin 0 ({0}ᶜ),
      SolvesSemiDiscreteAP1D M dt lam eta T0 nI nK nuK
        (gNext M) (nNext M) (nuNext M) (LNext M) (phiNext M))
    (hMicro : ∀ᶠ M in nhdsWithin 0 ({0}ᶜ),
      SolvesSemiDiscreteMicro1D M dt (kappa M) eta T0 nuEE nK uK phiK (gK M) (gNext M))
    (hkappa : kappa =o[nhdsWithin 0 ({0}ᶜ)] fun M : ℝ ↦ M ^ 2)
    (hnuEE : ∀ x : ℝ, nuEE x ≠ 0)
    (hgK_bdd : ∀ x v : ℝ, (fun M : ℝ ↦ gK M x v) =O[nhdsWithin 0 ({0}ᶜ)] fun _ : ℝ ↦ (1 : ℝ))
    (htrans_bdd : ∀ x v : ℝ, (fun M : ℝ ↦ eta * deriv phiK x * deriv (gK M x) v +
      maxwellianProjPerp1D (nK x) (M * uK x) T0
        (fun w ↦ w * (deriv (fun y ↦ gK M y w) x +
          deriv (fun y ↦ maxwellian1D (nK y) (M * uK y) T0 w) x)) v)
      =O[nhdsWithin 0 ({0}ᶜ)] fun _ : ℝ ↦ (1 : ℝ))
    (hpress_order : ∀ x : ℝ, (fun M : ℝ ↦
      deriv (deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext M y v)) x)
      =O[nhdsWithin 0 ({0}ᶜ)] kappa)
    (hnKDiff : Differentiable ℝ nK)
    (hdphi0Diff : Differentiable ℝ (deriv phi0))
    (hdphiMDiff : ∀ᶠ M in nhdsWithin 0 ({0}ᶜ), Differentiable ℝ (deriv (phiNext M)))
    (hnLim : ∀ x, Tendsto (fun M ↦ nNext M x) (nhdsWithin 0 ({0}ᶜ)) (nhds (n0 x)))
    (hnuLim : ∀ x, Tendsto (fun M ↦ nuNext M x) (nhdsWithin 0 ({0}ᶜ)) (nhds (nu0 x)))
    (hdLLim : ∀ x, Tendsto (fun M ↦ deriv (LNext M) x) (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv L0 x)))
    (hd2LLim : ∀ x, Tendsto (fun M ↦ deriv (deriv (LNext M)) x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv (deriv L0) x)))
    (hd2nLim : ∀ x, Tendsto (fun M ↦ deriv (deriv (nNext M)) x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv (deriv n0) x)))
    (hdphiLim : ∀ x, Tendsto (fun M ↦ deriv (phiNext M) x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv phi0 x)))
    (hd2phiLim : ∀ x, Tendsto (fun M ↦ deriv (deriv (phiNext M)) x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv (deriv phi0) x)))
    (hgLim : ∀ x v, Tendsto (fun M ↦ gNext M x v) (nhdsWithin 0 ({0}ᶜ)) (nhds (g0 x v))) :
    SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK n0 nu0 L0 phi0 g0 := by
  have hgZero := tendsto_zero_of_solvesSemiDiscreteMicro1D hMicro hkappa hnuEE hgK_bdd htrans_bdd
  have hid : Tendsto (fun M : ℝ ↦ M) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
    continuous_id.continuousWithinAt
  have hM2 : Tendsto (fun M : ℝ ↦ M ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by simpa using hid.pow 2
  rw [solvesSemiDiscreteAPLimit1D_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x v ↦ ?_⟩
  · have hLHS : Tendsto (fun M : ℝ ↦ (dt ^ 2)⁻¹ * (nNext M x - nK x) + dt⁻¹ * deriv nuK x -
        deriv (deriv (fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y)) x) (nhdsWithin 0 ({0}ᶜ))
        (nhds ((dt ^ 2)⁻¹ * (n0 x - nK x) + dt⁻¹ * deriv nuK x -
          deriv (deriv (fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y)) x)) :=
      ((tendsto_const_nhds.mul ((hnLim x).sub tendsto_const_nhds)).add
        tendsto_const_nhds).sub tendsto_const_nhds
    exact tendsto_nhds_unique (hLHS.congr' (hAP.mono fun M hM ↦
      (solvesSemiDiscreteAP1D_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hM |>.1 x)) (hd2LLim x).neg
  · have hRHS : Tendsto (fun M : ℝ ↦ nuK x -
        dt * deriv (fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y) x + dt * deriv (LNext M) x)
        (nhdsWithin 0 ({0}ᶜ)) (nhds (nuK x -
          dt * deriv (fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y) x + dt * deriv L0 x)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hdLLim x))
    exact tendsto_nhds_unique ((hnuLim x).congr' (hAP.mono fun M hM ↦
      (solvesSemiDiscreteAP1D_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hM |>.2.1 x)) hRHS
  · have hpress_lim : Tendsto (fun M : ℝ ↦
        deriv (deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext M y v)) x)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
      (isLittleO_one_iff ℝ).mp (((hpress_order x).trans_isLittleO hkappa).trans_isBigO
        ((isLittleO_one_iff ℝ).mpr hM2).isBigO)
    have hFluxLim : Tendsto (fun M : ℝ ↦ deriv (fun y : ℝ ↦ nK y * deriv (phiNext M) y) x)
        (nhdsWithin 0 ({0}ᶜ)) (nhds (deriv (fun y : ℝ ↦ nK y * deriv phi0 y) x)) := by
      have hprod := ((tendsto_const_nhds (x := deriv nK x)).mul (hdphiLim x)).add
        ((tendsto_const_nhds (x := nK x)).mul (hd2phiLim x))
      rw [← deriv_fun_mul (hnKDiff x) (hdphi0Diff x)] at hprod
      exact hprod.congr' (hdphiMDiff.mono fun M hMd ↦ (deriv_fun_mul (hnKDiff x) (hMd x)).symm)
    have hLHS : Tendsto (fun M : ℝ ↦ M ^ 2 * deriv (deriv (LNext M)) x)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by simpa using hM2.mul (hd2LLim x)
    have hRHS : Tendsto (fun M : ℝ ↦
        -(1 - M ^ 2) * T0 * deriv (deriv (nNext M)) x - M ^ 2 * T0 * deriv (deriv nK) x +
          eta * deriv (fun y ↦ nK y * deriv (phiNext M) y) x -
          deriv (deriv (fun y : ℝ ↦ ∫ v : ℝ, v ^ 2 * gNext M y v)) x)
        (nhdsWithin 0 ({0}ᶜ))
        (nhds (-T0 * deriv (deriv n0) x + eta * deriv (fun y ↦ nK y * deriv phi0 y) x)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hM2).neg.mul
        (tendsto_const_nhds (x := T0))).mul (hd2nLim x)
      have h2 : Tendsto (fun M : ℝ ↦ M ^ 2 * T0 * deriv (deriv nK) x)
          (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
        simpa using (hM2.mul (tendsto_const_nhds (x := T0))).mul tendsto_const_nhds
      simpa using ((h1.sub h2).add ((tendsto_const_nhds (x := eta)).mul hFluxLim)).sub hpress_lim
    have heq0 := tendsto_nhds_unique (hLHS.congr' (hAP.mono fun M hM ↦
      (solvesSemiDiscreteAP1D_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hM |>.2.2.1 x)) hRHS
    linarith
  · exact tendsto_nhds_unique (((tendsto_const_nhds.mul (hd2phiLim x)).neg).congr'
      (hAP.mono fun M hM ↦ (solvesSemiDiscreteAP1D_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hM |>.2.2.2 x))
      (tendsto_const_nhds.sub (hnLim x))
  · exact tendsto_nhds_unique (hgLim x v) (hgZero x v)

/-- Case `λ = 0` of `SolvesSemiDiscreteAPLimit1D`: the Poisson equation collapses to `nNext = nI`,
`phiNext` satisfies the variable-coefficient elliptic equation `η ∂_x (nK ∂_x φ) = T0 ∂_{xx} nI`,
`LNext` solves the Poisson equation `\eqref{21:0}`, `nuNext` is updated explicitly, and
`gNext = 0`. -/
theorem solvesSemiDiscreteAPLimit1D_lam_zero_iff (dt eta T0 : ℝ)
    (nI nK nuK nNext nuNext LNext phiNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ) :
    SolvesSemiDiscreteAPLimit1D dt 0 eta T0 nI nK nuK nNext nuNext LNext phiNext gNext ↔
      let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
      (∀ x, nNext x = nI x) ∧
      (∀ x, eta * deriv (fun y ↦ nK y * deriv phiNext y) x = T0 * deriv (deriv nI) x) ∧
      (∀ x, -(deriv (deriv LNext) x) =
        (dt ^ 2)⁻¹ * (nI x - nK x) + dt⁻¹ * deriv nuK x - deriv (deriv momFluxK) x) ∧
      (∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) ∧
      (∀ x v, gNext x v = 0) := by
  rw [solvesSemiDiscreteAPLimit1D_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hnEq : nNext = nI := funext fun x ↦ by
      have h4x := h4 x; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, neg_zero] at h4x
      linarith
    subst hnEq; exact ⟨fun _ ↦ rfl, fun x ↦ (h3 x).symm, fun x ↦ (h1 x).symm, h2, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hnEq : nNext = nI := funext h1
    subst hnEq; exact ⟨fun x ↦ (h3 x).symm, h4, fun x ↦ (h2 x).symm, fun x ↦ by simp, h5⟩

/-- Case `λ ≠ 0` of `SolvesSemiDiscreteAPLimit1D` (with differentiable `nK`, `deriv phiNext`):
substituting `η ∂_{xx} φ^{k+1} = (n^{k+1} - n_i) / λ^2` into `\eqref{23:0}` yields the coupled
screened-elliptic equation
`T0 ∂_{xx} n^{k+1} - (nK / λ^2) n^{k+1} = η ∂_x nK ∂_x φ^{k+1} - (nK / λ^2) n_i`. -/
theorem solvesSemiDiscreteAPLimit1D_lam_ne_zero_iff {dt lam eta T0 : ℝ} (hlam : lam ≠ 0)
    (nI nK nuK nNext nuNext LNext phiNext : ℝ → ℝ) (gNext : ℝ → ℝ → ℝ)
    (hnKDiff : Differentiable ℝ nK) (hdphiDiff : Differentiable ℝ (deriv phiNext)) :
    SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK nNext nuNext LNext phiNext gNext ↔
      let momFluxK : ℝ → ℝ := fun y ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y
      (∀ x, (dt ^ 2)⁻¹ * (nNext x - nK x) + dt⁻¹ * deriv nuK x - deriv (deriv momFluxK) x =
        -(deriv (deriv LNext) x)) ∧
      (∀ x, nuNext x = nuK x - dt * deriv momFluxK x + dt * deriv LNext x) ∧
      (∀ x, T0 * deriv (deriv nNext) x - (nK x / lam ^ 2) * nNext x =
        eta * deriv nK x * deriv phiNext x - (nK x / lam ^ 2) * nI x) ∧
      (∀ x, -(lam ^ 2 * eta * deriv (deriv phiNext) x) = nI x - nNext x) ∧
      (∀ x v, gNext x v = 0) := by
  rw [solvesSemiDiscreteAPLimit1D_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun x ↦ ?_, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun x ↦ ?_, h4, h5⟩⟩
  · have h3x := h3 x; have h4x := h4 x
    rw [deriv_fun_mul (hnKDiff x) (hdphiDiff x)] at h3x
    field_simp [hlam]; linear_combination lam ^ 2 * h3x - nK x * h4x
  · have h3x := h3 x; have h4x := h4 x
    rw [deriv_fun_mul (hnKDiff x) (hdphiDiff x)]
    field_simp [hlam] at h3x
    apply mul_left_cancel₀ (pow_ne_zero 2 hlam)
    linear_combination h3x + nK x * h4x

private lemma deriv_sub_c2 {u₁ u₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂) (x : ℝ) :
    deriv (fun y ↦ u₁ y - u₂ y) x = deriv u₁ x - deriv u₂ x :=
  deriv_fun_sub (diff_of_c2 h₁ x) (diff_of_c2 h₂ x)

private lemma deriv2_sub_c2 {u₁ u₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 2 u₁) (h₂ : ContDiff ℝ 2 u₂)
    (x : ℝ) : deriv (deriv (fun y ↦ u₁ y - u₂ y)) x = deriv (deriv u₁) x - deriv (deriv u₂) x := by
  rw [show deriv (fun y ↦ u₁ y - u₂ y) = fun y ↦ deriv u₁ y - deriv u₂ y from
    funext (deriv_sub_c2 h₁ h₂)]
  exact deriv_fun_sub (diff_deriv_of_c2 h₁ x) (diff_deriv_of_c2 h₂ x)

private lemma continuous_eq_zero_on_Icc_of_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hIoo : ∀ x ∈ Set.Ioo a b, f x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx; by_contra hfx
  have hxcl : x ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
  rcases mem_closure_iff.mp hxcl _ (hf.isOpen_preimage _ isOpen_compl_singleton) hfx with
    ⟨y, hyU, hyIoo⟩
  exact hyU (hIoo y hyIoo)

private lemma deriv_eq_zero_on_Icc_of_eq_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfCont : Continuous (deriv f)) (hf0 : ∀ x ∈ Set.Icc a b, f x = 0) :
    ∀ x ∈ Set.Icc a b, deriv f x = 0 := by
  refine continuous_eq_zero_on_Icc_of_Ioo hab hfCont fun x hx ↦ ?_
  have hev : f =ᶠ[nhds x] fun _ ↦ 0 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hf0 y ⟨hy.1.le, hy.2.le⟩
  rw [hev.deriv_eq, deriv_const]

private lemma eq_zero_on_Icc_of_deriv_zero {f : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ 1 f)
    (hfa : f a = 0) {b : ℝ} (hzero : ∀ x ∈ Set.Icc a b, deriv f x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := fun x hx ↦ by
  have hint0 : (∫ y in a..x, deriv f y) = 0 :=
    (intervalIntegral.integral_congr fun y hy ↦ hzero y (by
      rw [Set.uIcc_of_le hx.1] at hy; exact ⟨hy.1, hy.2.trans hx.2⟩)).trans
      intervalIntegral.integral_zero
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun y _ ↦ diff_of_c1 hf y) ((cont_deriv_of_c1 hf).intervalIntegrable a x)
  rw [hint0, hfa, sub_zero] at hftc; exact hftc.symm

private lemma continuous_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfCont : Continuous f) (hfNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : (∫ x in a..b, f x) = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  have hae : f =ᵐ[volume.restrict (Set.Ioc a b ∪ Set.Ioc b a)] 0 := by
    rw [← intervalIntegral.integral_eq_zero_iff_of_nonneg_ae _ (hfCont.intervalIntegrable a b)]
    · exact hint
    · refine (ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rcases hx with ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
      · exact hfNonneg x ⟨hxa.le, hxb⟩
      · exfalso; linarith
  refine continuous_eq_zero_on_Icc_of_Ioo hab hfCont fun x hx ↦ ?_
  by_contra hfx
  let U : Set ℝ := f ⁻¹' {0}ᶜ ∩ Set.Ioo a b
  have hUopen : IsOpen U := (hfCont.isOpen_preimage _ isOpen_compl_singleton).inter isOpen_Ioo
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x, hfx, hx⟩
  have h1 : volume (U ∩ (Set.Ioc a b ∪ Set.Ioc b a)) = 0 := by
    rw [← MeasureTheory.Measure.restrict_apply hUopen.measurableSet,
      MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyU; exact hyU.1 hy
  rw [Set.inter_eq_left.mpr fun _ hy ↦ Or.inl ⟨hy.2.1, hy.2.2.le⟩] at h1
  exact hUpos.ne' h1

/-- Uniform-in-`λ` (`∀ λ : ℝ`, in particular all `λ ≥ 0`) Dirichlet uniqueness / structural
non-degeneracy of `SolvesSemiDiscreteAPLimit1D` on `[a, b]` (`a < b`) with `T0 > 0`, `η > 0`,
and `nK > 0` on `[a, b]`. Uses the uniform energy identity
`T0 * λ^2 * ∫ (δφ'')^2 + ∫ nK * (δφ')^2 = 0`. -/
theorem solvesSemiDiscreteAPLimit1D_uniform_dirichlet_unique {dt lam eta T0 a b : ℝ}
    (hab : a < b) (heta : 0 < eta) (hT0 : 0 < T0)
    {nI nK nuK n₁ nu₁ L₁ phi₁ n₂ nu₂ L₂ phi₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    (hnKPos : ∀ x ∈ Set.Icc a b, 0 < nK x) (hnK : ContDiff ℝ 1 nK)
    (hn₁ : ContDiff ℝ 2 n₁) (hL₁ : ContDiff ℝ 2 L₁) (hphi₁ : ContDiff ℝ 2 phi₁)
    (hn₂ : ContDiff ℝ 2 n₂) (hL₂ : ContDiff ℝ 2 L₂) (hphi₂ : ContDiff ℝ 2 phi₂)
    (hSol₁ : SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK n₁ nu₁ L₁ phi₁ g₁)
    (hSol₂ : SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK n₂ nu₂ L₂ phi₂ g₂)
    (hbna : n₁ a = n₂ a) (hbnb : n₁ b = n₂ b)
    (hbpa : phi₁ a = phi₂ a) (hbpb : phi₁ b = phi₂ b)
    (hbLa : L₁ a = L₂ a) (hbLb : L₁ b = L₂ b) :
    ∀ x ∈ Set.Icc a b,
      n₁ x = n₂ x ∧ phi₁ x = phi₂ x ∧ L₁ x = L₂ x ∧ nu₁ x = nu₂ x ∧ ∀ v : ℝ, g₁ x v = g₂ x v := by
  rw [solvesSemiDiscreteAPLimit1D_iff] at hSol₁ hSol₂
  rcases hSol₁ with ⟨h1₁, h2₁, h3₁, h4₁, h5₁⟩
  rcases hSol₂ with ⟨h1₂, h2₂, h3₂, h4₂, h5₂⟩
  let dn : ℝ → ℝ := fun x ↦ n₁ x - n₂ x
  let dphi : ℝ → ℝ := fun x ↦ phi₁ x - phi₂ x
  let dL : ℝ → ℝ := fun x ↦ L₁ x - L₂ x
  have hdnC2 : ContDiff ℝ 2 dn := hn₁.sub hn₂
  have hdphiC2 : ContDiff ℝ 2 dphi := hphi₁.sub hphi₂
  have hdLC2 : ContDiff ℝ 2 dL := hL₁.sub hL₂
  have hd2nDiff := diff_deriv_of_c2 hdnC2; have hd2phiDiff := diff_deriv_of_c2 hdphiC2
  have hnKDiff := diff_of_c1 hnK
  have hdpoi : ∀ x, lam ^ 2 * eta * deriv (deriv dphi) x = dn x := fun x ↦ by
    rw [deriv2_sub_c2 hphi₁ hphi₂ x]; linarith [h4₁ x, h4₂ x]
  have hdforce : ∀ x, deriv (fun y ↦ T0 * deriv dn y - eta * (nK y * deriv dphi y)) x = 0 := by
    intro x
    have h1 := (hd2nDiff x).hasDerivAt.const_mul T0
    have h2 := ((hnKDiff x).fun_mul (hd2phiDiff x)).hasDerivAt.const_mul eta
    have hdflux : deriv (fun y ↦ nK y * deriv dphi y) x =
        deriv (fun y ↦ nK y * deriv phi₁ y) x - deriv (fun y ↦ nK y * deriv phi₂ y) x := by
      rw [deriv_fun_mul (hnKDiff x) (hd2phiDiff x),
        deriv_fun_mul (hnKDiff x) (diff_deriv_of_c2 hphi₁ x),
        deriv_fun_mul (hnKDiff x) (diff_deriv_of_c2 hphi₂ x),
        deriv_sub_c2 hphi₁ hphi₂ x, deriv2_sub_c2 hphi₁ hphi₂ x]; ring
    rw [(h1.fun_sub h2).deriv, deriv2_sub_c2 hn₁ hn₂ x, hdflux]; linarith [h3₁ x, h3₂ x]
  let C : ℝ := T0 * deriv dn 0 - eta * (nK 0 * deriv dphi 0)
  have hC : ∀ x : ℝ, T0 * deriv dn x - eta * (nK x * deriv dphi x) = C := fun x ↦
    is_const_of_deriv_eq_zero
      ((hd2nDiff.const_mul T0).fun_sub ((hnKDiff.fun_mul hd2phiDiff).const_mul eta)) hdforce x 0
  have hibp : (∫ x in a..b, T0 * deriv dn x * deriv dphi x) =
      -(T0 * lam ^ 2 * eta) * ∫ x in a..b, (deriv (deriv dphi) x) ^ 2 := by
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hdnC2.continuous.continuousOn (cont_deriv_of_c2 hdphiC2).continuousOn
      (fun x _ ↦ (diff_of_c2 hdnC2 x).hasDerivAt) (fun x _ ↦ (hd2phiDiff x).hasDerivAt)
      ((cont_deriv_of_c2 hdnC2).intervalIntegrable a b)
      ((cont_deriv2_of_c2 hdphiC2).intervalIntegrable a b)
    rw [show dn b = 0 from sub_eq_zero.mpr hbnb, show dn a = 0 from sub_eq_zero.mpr hbna,
      zero_mul, zero_mul, sub_self, zero_sub] at h_ibp
    have h_mul : (∫ x in a..b, dn x * deriv (deriv dphi) x) =
        (lam ^ 2 * eta) * ∫ x in a..b, (deriv (deriv dphi) x) ^ 2 := by
      rw [show (fun x ↦ dn x * deriv (deriv dphi) x) =
          fun x ↦ (lam ^ 2 * eta) * (deriv (deriv dphi) x) ^ 2 from
        funext fun x ↦ by rw [← hdpoi x]; ring, intervalIntegral.integral_const_mul]
    rw [show (∫ x in a..b, T0 * deriv dn x * deriv dphi x) =
        T0 * ∫ x in a..b, deriv dn x * deriv dphi x by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring,
      show (∫ x in a..b, deriv dn x * deriv dphi x) = -(∫ x in a..b, dn x * deriv (deriv dphi) x)
        by linarith, h_mul]; ring
  have hrhs_int : (∫ x in a..b, T0 * deriv dn x * deriv dphi x) =
      eta * ∫ x in a..b, nK x * (deriv dphi x) ^ 2 := by
    have heq : (fun x ↦ T0 * deriv dn x * deriv dphi x) =
        fun x ↦ C * deriv dphi x + eta * (nK x * (deriv dphi x) ^ 2) :=
      funext fun x ↦ by have hCx := hC x; linear_combination deriv dphi x * hCx
    have hcont_dphi' := cont_deriv_of_c2 hdphiC2
    have hftc : (∫ x in a..b, C * deriv dphi x) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ diff_of_c2 hdphiC2 x)
          (hcont_dphi'.intervalIntegrable a b),
        show dphi b = 0 from sub_eq_zero.mpr hbpb,
        show dphi a = 0 from sub_eq_zero.mpr hbpa, sub_self, mul_zero]
    have hi1 : IntervalIntegrable (fun x ↦ C * deriv dphi x) volume a b :=
      (continuous_const.mul hcont_dphi').intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x ↦ eta * (nK x * (deriv dphi x) ^ 2)) volume a b :=
      (continuous_const.mul (hnK.continuous.mul (hcont_dphi'.pow 2))).intervalIntegrable a b
    rw [heq, intervalIntegral.integral_add hi1 hi2, hftc, zero_add,
      intervalIntegral.integral_const_mul]
  have henergy : T0 * lam ^ 2 * (∫ x in a..b, (deriv (deriv dphi) x) ^ 2) +
      ∫ x in a..b, nK x * (deriv dphi x) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith [hibp, hrhs_int] :
      eta * (T0 * lam ^ 2 * (∫ x in a..b, (deriv (deriv dphi) x) ^ 2) +
        ∫ x in a..b, nK x * (deriv dphi x) ^ 2) = 0)).resolve_left heta.ne'
  have hint_nK_dphi : (∫ x in a..b, nK x * (deriv dphi x) ^ 2) = 0 := by
    have h1nn : 0 ≤ T0 * lam ^ 2 * ∫ x in a..b, (deriv (deriv dphi) x) ^ 2 :=
      mul_nonneg (mul_nonneg hT0.le (sq_nonneg lam))
        (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    have h2nn : 0 ≤ ∫ x in a..b, nK x * (deriv dphi x) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun x hx ↦ mul_nonneg (hnKPos x hx).le (sq_nonneg _)
    linarith
  have hdphi'_zero : ∀ x ∈ Set.Icc a b, deriv dphi x = 0 := fun x hx ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (continuous_eq_zero_of_intervalIntegral_eq_zero hab
      (hnK.continuous.mul ((cont_deriv_of_c2 hdphiC2).pow 2))
      (fun y hy ↦ mul_nonneg (hnKPos y hy).le (sq_nonneg _)) hint_nK_dphi x hx)).resolve_left
      (hnKPos x hx).ne')
  have hphi_zero := eq_zero_on_Icc_of_deriv_zero (hdphiC2.of_le (by norm_num))
    (sub_eq_zero.mpr hbpa) hdphi'_zero
  have hd2phi_zero := deriv_eq_zero_on_Icc_of_eq_zero_on_Icc hab
    (cont_deriv2_of_c2 hdphiC2) hdphi'_zero
  have hn_zero : ∀ x ∈ Set.Icc a b, dn x = 0 := fun x hx ↦ by
    rw [← hdpoi x, hd2phi_zero x hx, mul_zero]
  have hdL_int : (∫ x in a..b, (deriv dL x) ^ 2) = 0 := by
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hdLC2.continuous.continuousOn (cont_deriv_of_c2 hdLC2).continuousOn
      (fun x _ ↦ (diff_of_c2 hdLC2 x).hasDerivAt)
      (fun x _ ↦ (diff_deriv_of_c2 hdLC2 x).hasDerivAt)
      ((cont_deriv_of_c2 hdLC2).intervalIntegrable a b)
      ((cont_deriv2_of_c2 hdLC2).intervalIntegrable a b)
    have h_rhs : (∫ x in a..b, dL x * deriv (deriv dL) x) = 0 :=
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab.le] at hx
        have hdL2 : deriv (deriv dL) x = -(dt ^ 2)⁻¹ * dn x := by
          rw [deriv2_sub_c2 hL₁ hL₂ x]; linarith [h1₁ x, h1₂ x]
        rw [hdL2, hn_zero x hx, mul_zero, mul_zero]).trans intervalIntegral.integral_zero
    rw [show dL b = 0 from sub_eq_zero.mpr hbLb, show dL a = 0 from sub_eq_zero.mpr hbLa,
      zero_mul, zero_mul, sub_self, h_rhs, zero_sub] at h_ibp
    rw [intervalIntegral.integral_congr (a := a) (b := b) fun x _ ↦ sq (deriv dL x)]; linarith
  have hdL_zero := eq_zero_on_Icc_of_deriv_zero (hdLC2.of_le (by norm_num))
    (sub_eq_zero.mpr hbLa) fun x hx ↦
      sq_eq_zero_iff.mp (continuous_eq_zero_of_intervalIntegral_eq_zero hab
        ((cont_deriv_of_c2 hdLC2).pow 2) (fun _ _ ↦ sq_nonneg _) hdL_int x hx)
  have hdL'_zero := deriv_eq_zero_on_Icc_of_eq_zero_on_Icc hab (cont_deriv_of_c2 hdLC2) hdL_zero
  intro x hx
  refine ⟨sub_eq_zero.mp (hn_zero x hx), sub_eq_zero.mp (hphi_zero x hx),
    sub_eq_zero.mp (hdL_zero x hx), ?_, fun v ↦ ?_⟩
  · have hL'x := sub_eq_zero.mp (by rw [← deriv_sub_c2 hL₁ hL₂ x]; exact hdL'_zero x hx)
    rw [h2₁ x, h2₂ x, hL'x]
  · rw [h5₁ x v, h5₂ x v]

/-- Consistency of `SolvesSemiDiscreteAPLimit1D` with the continuous Hilbert continuity equation
`\eqref{eq:M0:1}`: `(nNext x - nK x) / dt + deriv nuNext x = 0`. -/
theorem solvesSemiDiscreteAPLimit1D_continuity {dt lam eta T0 : ℝ} (hdt : dt ≠ 0)
    {nI nK nuK nNext nuNext LNext phiNext : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ}
    (hnuK : ContDiff ℝ 1 nuK)
    (hmomFlux : ContDiff ℝ 2 (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y))
    (hLNext : ContDiff ℝ 2 LNext)
    (hLim : SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK nNext nuNext LNext phiNext gNext) :
    ∀ x : ℝ, (nNext x - nK x) / dt + deriv nuNext x = 0 := by
  rw [solvesSemiDiscreteAPLimit1D_iff] at hLim
  rcases hLim with ⟨h1, h2, _, _, _⟩
  intro x
  have hdNu := deriv_momUpdate hnuK hmomFlux hLNext h2 x
  have h1x := h1 x; rw [hdNu]; field_simp [hdt] at h1x ⊢; linarith

/-- Consistency of `\eqref{23:0}` with the Boltzmann relation `\eqref{eq:M0:2}`: under `C^2`
regularity, `T0 ∂_{xx} n^{k+1} = η ∂_x(n^k ∂_x φ^{k+1})` holds iff
`T0 ∂_x n^{k+1} - η n^k ∂_x φ^{k+1}` is spatially constant. -/
theorem solvesSemiDiscreteAPLimit1D_boltzmann_iff {eta T0 : ℝ}
    {nK nNext phiNext : ℝ → ℝ}
    (hnK : ContDiff ℝ 1 nK) (hnNext : ContDiff ℝ 2 nNext) (hphiNext : ContDiff ℝ 2 phiNext) :
    (∀ x : ℝ, T0 * deriv (deriv nNext) x = eta * deriv (fun y ↦ nK y * deriv phiNext y) x) ↔
      ∃ C : ℝ, ∀ x : ℝ, T0 * deriv nNext x - eta * nK x * deriv phiNext x = C := by
  have hd_nK := diff_of_c1 hnK
  have hd2_nNext := diff_deriv_of_c2 hnNext; have hd_dphi := diff_deriv_of_c2 hphiNext
  let B : ℝ → ℝ := fun y ↦ T0 * deriv nNext y - eta * (nK y * deriv phiNext y)
  have hBDiff : Differentiable ℝ B :=
    (hd2_nNext.const_mul T0).fun_sub ((hd_nK.fun_mul hd_dphi).const_mul eta)
  have hBDeriv : ∀ x : ℝ,
      deriv B x = T0 * deriv (deriv nNext) x - eta * deriv (fun y ↦ nK y * deriv phiNext y) x :=
    fun x ↦ (((hd2_nNext x).hasDerivAt.const_mul T0).fun_sub
      (((hd_nK x).fun_mul (hd_dphi x)).hasDerivAt.const_mul eta)).deriv
  constructor
  · intro h; refine ⟨B 0, fun x ↦ ?_⟩
    have hx := is_const_of_deriv_eq_zero hBDiff (fun y ↦ by rw [hBDeriv y, h y, sub_self]) x 0
    dsimp only [B] at hx ⊢; linarith
  · rintro ⟨C, hC⟩ x
    have hBeq : B = fun _ ↦ C := funext fun y ↦ by dsimp only [B]; linarith [hC y]
    have h0 : deriv B x = 0 := by rw [hBeq, deriv_const]
    rw [hBDeriv x] at h0; linarith

/-- Explicit `O(Δt)` time-lag formula between the semi-lagged Boltzmann balance
`T0 ∂_x n^{k+1} - η n^k ∂_x φ^{k+1} = 0` and the exact Boltzmann relation `\eqref{eq:M0:2}` of
`SolvesHilbertLimit1D`. -/
theorem solvesSemiDiscreteAPLimit1D_boltzmann_lag {eta T0 : ℝ}
    {nK nNext phiNext : ℝ → ℝ} {x : ℝ}
    (hBoltzLag : T0 * deriv nNext x - eta * nK x * deriv phiNext x = 0) :
    T0 * deriv nNext x - eta * nNext x * deriv phiNext x =
      eta * (nK x - nNext x) * deriv phiNext x := by
  linarith

/-- Consistency of `\eqref{22:0}` with the first-order Hilbert momentum balance
`\eqref{eq:momentum:Hilbert}` of `SolvesHilbertLimit1D` via `\eqref{eq:L0_grad_def}` (noting the
Section 3 vs Section 2.4.2 sign convention `L_{§3} = -L_{§2.4.2}`, since `\eqref{22}` places
`+Δt ∂_x L^{k+1}` on the right-hand side whereas `\eqref{eq:aug:2}` places `+∂_x L` on the
left-hand side): when `∂_x L^{k+1} = -(T0 ∂_x n_1 - η (n_0^k ∂_x φ_1 + n_1^k ∂_x φ_0))`,
`\eqref{22:0}` rearranges to
`(nu^{k+1} - nu^k)/Δt + ∂_x (nu^2/n)^k = η(n_0^k ∂_x φ_1 + n_1^k ∂_x φ_0) - T0 ∂_x n_1`. -/
theorem solvesSemiDiscreteAPLimit1D_momentum_hilbert {dt lam eta T0 : ℝ} (hdt : dt ≠ 0)
    {nI nK nuK nNext nuNext LNext phiNext n0K n1K n1 phi0 phi1 : ℝ → ℝ} {gNext : ℝ → ℝ → ℝ}
    (hLim : SolvesSemiDiscreteAPLimit1D dt lam eta T0 nI nK nuK nNext nuNext LNext phiNext gNext)
    (hL0 : ∀ x : ℝ, deriv LNext x =
      -(T0 * deriv n1 x - eta * (n0K x * deriv phi1 x + n1K x * deriv phi0 x))) :
    ∀ x : ℝ,
      (nuNext x - nuK x) / dt +
        deriv (fun y : ℝ ↦ if nK y = 0 then 0 else nuK y ^ 2 / nK y) x =
      eta * (n0K x * deriv phi1 x + n1K x * deriv phi0 x) - T0 * deriv n1 x := by
  rw [solvesSemiDiscreteAPLimit1D_iff] at hLim
  rcases hLim with ⟨_, h2, _, _, _⟩
  intro x; have h2x := h2 x; rw [hL0 x] at h2x; field_simp [hdt]; linarith

end LowMachLimit

end Papers.arxiv_2608_07197
