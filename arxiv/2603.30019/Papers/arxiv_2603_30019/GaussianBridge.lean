module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Reich, "A McKean-Pontrygin
   maximum principle for entropic-regularized optimal transport", arXiv:2603.30019,
   https://arxiv.org/abs/2603.30019v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30019.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Gaussian Schrödinger Bridge Solution for the McKean--Pontryagin System

This module defines `FullMcKeanPontryaginSystem`, bundling all coupled equations of the
McKean--Pontryagin formulation from Section 2 of Sebastian Reich, *"A McKean--Pontrygin maximum
principle for entropic-regularized optimal transport"* (`arXiv:2603.30019`), and constructs an
explicit non-degenerate `1`-dimensional Gaussian Schrödinger bridge solution (`R = 1`, `Σ = 1`,
`σ(t) = √((t + 1)(3t + 1))`) verifying joint satisfiability of every equation in the system.

## Main declarations

- `FullMcKeanPontryaginSystem`: coupled system bundling state evolution (10a), costate evolution
  (10b), costate gradient condition (11a), gauge constraint (11b), optimality condition (11c),
  HJB equation (18), gradient HJB equation (20), and Fokker--Planck equation (17).
- `gaussianBridgeScale`, `gaussianBridgeDensity`, `gaussianBridgePotential`,
  `gaussianBridgeBeta`, `gaussianBridgeFeedbackControl`, `gaussianBridgeState`,
  `gaussianBridgeCostate`: closed-form Gaussian Schrödinger bridge fields.
- `gaussianSchrodingerBridge_satisfies_full_system`: proof that the Gaussian Schrödinger bridge
  satisfies `FullMcKeanPontryaginSystem` together with positive definiteness of `R` and `Σ`,
  strictly positive density `ρ_t > 0`, and exact time derivatives for all `t > -1 / 3`.

## Source correspondence

- Equations (10a)--(10b), (11a)--(11c), (17)--(18), (20): `FullMcKeanPontryaginSystem`,
  `gaussianSchrodingerBridge_satisfies_full_system`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2603_30019

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace Gradient Topology

section GaussianSchrodingerBridge

/-- Complete coupled system of McKean--Pontryagin equations: state evolution (10a), costate
evolution (10b), costate gradient condition (11a), gauge constraint (11b), optimality condition
(11c), HJB equation (18), gradient HJB equation (20), and Fokker--Planck equation (17). -/
structure FullMcKeanPontryaginSystem (d : ℕ)
    (R S : Matrix (Fin d) (Fin d) ℝ)
    (ρ dtρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ dtψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (dt_grad_ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X Xdot P Pdot U : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : Prop where
  state_eq : ∀ a, Xdot t a = U t a + β t (X t a)
  costate_eq : ∀ a, -Pdot t a =
    spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) (X t a) -
      matVec (spatialHessian (ψ t) (X t a)) (β t (X t a))
  costate_grad : ∀ a, P t a = spatialGrad (ψ t) (X t a)
  optimality : ∀ a, U t a = matVec R (P t a)
  feedback_law : ∀ x, u t x = matVec R (spatialGrad (ψ t) x)
  gauge_constraint : ∀ x, spatialDiv (fun y ↦ ρ t y • (β t y +
    matVec S (spatialGrad (fun z ↦ Real.log (ρ t z)) y))) x = 0
  hjb_eq : ∀ x, -dtψ t x = inner ℝ (spatialGrad (ψ t) x) (u t x) +
    frobeniusInner S (spatialHessian (ψ t) x) - (1 / 2 : ℝ) * weightedNormSq R (u t x)
  gradient_hjb_eq : ∀ x, -dt_grad_ψ t x =
    matVec (spatialHessian (ψ t) x) (u t x) +
      spatialGrad (fun y ↦ frobeniusInner S (spatialHessian (ψ t) y)) x
  fokker_planck_eq : ∀ x, dtρ t x =
    -spatialDiv (fun y ↦ ρ t y • u t y) x +
      spatialDiv (fun y ↦ matVec S (spatialGrad (ρ t) y)) x

/-- Standard deviation `σ(t) = √((t + 1)(3t + 1))` for the `1`-dimensional Gaussian Schrödinger
bridge with `R = 1` and `Σ = 1`. -/
noncomputable def gaussianBridgeScale (t : ℝ) : ℝ :=
  Real.sqrt ((t + 1) * (3 * t + 1))

theorem gaussianBridgeScale_sq {t : ℝ} (ht : -(1 / 3 : ℝ) < t) :
    (gaussianBridgeScale t) ^ 2 = (t + 1) * (3 * t + 1) := by
  have hpos : 0 ≤ (t + 1) * (3 * t + 1) := by nlinarith
  exact Real.sq_sqrt hpos

theorem gaussianBridgeScale_pos {t : ℝ} (ht : -(1 / 3 : ℝ) < t) :
    0 < gaussianBridgeScale t := by
  have hpos : 0 < (t + 1) * (3 * t + 1) := by nlinarith
  exact Real.sqrt_pos.mpr hpos

theorem hasDerivAt_gaussianBridgeScale {t : ℝ} (ht : -(1 / 3 : ℝ) < t) :
    HasDerivAt gaussianBridgeScale ((3 * t + 2) / gaussianBridgeScale t) t := by
  have hpos : (t + 1) * (3 * t + 1) ≠ 0 := by nlinarith
  have hσ_ne : gaussianBridgeScale t ≠ 0 := (gaussianBridgeScale_pos ht).ne'
  have hpoly : HasDerivAt (fun s : ℝ ↦ (s + 1) * (3 * s + 1)) (6 * t + 4) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s + 1) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).add_const 1
    convert h1.mul h2 using 1
    ring
  have hsqrt := hpoly.sqrt hpos
  refine hsqrt.congr_deriv ?_
  change (6 * t + 4) / (2 * gaussianBridgeScale t) = (3 * t + 2) / gaussianBridgeScale t
  field_simp
  ring

/-- Gaussian density `ρ_t(x) = (√(2π) σ(t))⁻¹ exp(-‖x‖² / (2 σ(t)²))` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gaussianBridgeDensity (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Real.sqrt (2 * Real.pi) * gaussianBridgeScale t)⁻¹ *
    Real.exp (-(‖x‖ ^ 2) / (2 * (gaussianBridgeScale t) ^ 2))

/-- Riccati value potential `ψ_t(x) = (2(t + 1))⁻¹ ‖x‖² - log(t + 1)` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gaussianBridgePotential (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / (2 * (t + 1))) * ‖x‖ ^ 2 - Real.log (t + 1)

/-- Gauge velocity `β_t(x) = σ(t)⁻² x` ensuring `β_t + Σ ∇_x log ρ_t = 0`. -/
noncomputable def gaussianBridgeBeta (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  ((gaussianBridgeScale t) ^ 2)⁻¹ • x

/-- Feedback control field `u_t(x) = (t + 1)⁻¹ x = ∇_x ψ_t(x)`. -/
noncomputable def gaussianBridgeFeedbackControl (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (t + 1)⁻¹ • x

/-- Flow map `X_t(a) = σ(t) a`. -/
noncomputable def gaussianBridgeState (t : ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  gaussianBridgeScale t • a

/-- Co-state map `P_t(a) = (σ(t) / (t + 1)) a`. -/
noncomputable def gaussianBridgeCostate (t : ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (gaussianBridgeScale t / (t + 1)) • a

private theorem norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private theorem spatialDiv_fin1 (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialDiv v x = fderiv ℝ (fun y ↦ v y 0) x (EuclideanSpace.single 0 1) := by
  rw [spatialDiv_def]
  simp

private theorem hasFDerivAt_norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y := by
    ext y
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_smul_left, conj_trivial,
    real_inner_comm v x, id_eq]
  ring

private theorem spatialGrad_gaussianBridgePotential {t : ℝ} (ht : -(1 / 3 : ℝ) < t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialGrad (gaussianBridgePotential t) x = (t + 1)⁻¹ • x := by
  have ht1 : t + 1 ≠ 0 := by linarith
  ext i
  fin_cases i
  have hf : HasFDerivAt (gaussianBridgePotential t)
      ((1 / (2 * (t + 1))) • innerSL ℝ ((2 : ℝ) • x)) x :=
    ((hasFDerivAt_norm_sq_fin1 x).const_smul (1 / (2 * (t + 1)))).sub_const _
  rw [spatialGrad_apply, hf.fderiv]
  simp [smul_apply, innerSL_apply_apply, PiLp.inner_apply, PiLp.smul_apply, PiLp.single_apply]
  field_simp

private theorem spatialHessian_gaussianBridgePotential {t : ℝ} (ht : -(1 / 3 : ℝ) < t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialHessian (gaussianBridgePotential t) x =
      (t + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have ht1 : t + 1 ≠ 0 := by linarith
  ext i j
  fin_cases i
  fin_cases j
  have h1 : fderiv ℝ (gaussianBridgePotential t) =
      fun y ↦ (1 / (2 * (t + 1))) • innerSL ℝ ((2 : ℝ) • y) := by
    ext y
    have hf : HasFDerivAt (gaussianBridgePotential t)
        ((1 / (2 * (t + 1))) • innerSL ℝ ((2 : ℝ) • y)) y :=
      ((hasFDerivAt_norm_sq_fin1 y).const_smul (1 / (2 * (t + 1)))).sub_const _
    rw [hf.fderiv]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (1 / (2 * (t + 1))) • ((innerSL ℝ).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ _))
  have h2 : HasFDerivAt (fderiv ℝ (gaussianBridgePotential t)) L x := by
    rw [h1]
    have hL : (fun y ↦ (1 / (2 * (t + 1))) • innerSL ℝ ((2 : ℝ) • y)) = fun y ↦ L y := rfl
    rw [hL]
    exact L.hasFDerivAt
  rw [spatialHessian_apply, h2.fderiv]
  simp [L]
  field_simp
  rw [innerSL_apply_apply]
  simp

private theorem spatialGrad_log_gaussianBridgeDensity {t : ℝ} (ht : -(1 / 3 : ℝ) < t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialGrad (fun y ↦ Real.log (gaussianBridgeDensity t y)) x =
      -((gaussianBridgeScale t) ^ 2)⁻¹ • x := by
  have hσ : 0 < gaussianBridgeScale t := gaussianBridgeScale_pos ht
  have hc : 0 < (Real.sqrt (2 * Real.pi) * gaussianBridgeScale t)⁻¹ :=
    inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)
  have hlog_eq : (fun y ↦ Real.log (gaussianBridgeDensity t y)) =
      fun y ↦ Real.log ((Real.sqrt (2 * Real.pi) * gaussianBridgeScale t)⁻¹) +
        (-(1 / (2 * (gaussianBridgeScale t) ^ 2))) * ‖y‖ ^ 2 := by
    ext y
    unfold gaussianBridgeDensity
    rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hf : HasFDerivAt (fun y ↦ Real.log (gaussianBridgeDensity t y))
      ((-(1 / (2 * (gaussianBridgeScale t) ^ 2))) • innerSL ℝ ((2 : ℝ) • x)) x := by
    rw [hlog_eq]
    exact ((hasFDerivAt_norm_sq_fin1 x).const_smul
      (-(1 / (2 * (gaussianBridgeScale t) ^ 2)))).const_add _
  ext i
  fin_cases i
  rw [spatialGrad_apply, hf.fderiv]
  simp [smul_apply, innerSL_apply_apply, PiLp.inner_apply, PiLp.smul_apply, PiLp.single_apply]
  have hσ2 : (gaussianBridgeScale t) ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp

/-- Explicit `1`-dimensional Gaussian Schrödinger bridge witness satisfying every equation of
the McKean--Pontryagin system jointly with strictly positive density `ρ_t > 0` and non-zero
controls and trajectories. -/
theorem gaussianSchrodingerBridge_satisfies_full_system {t : ℝ} (ht : -(1 / 3 : ℝ) < t) :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let dtρ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s x ↦
      gaussianBridgeDensity s x * ((3 * s + 2) / (gaussianBridgeScale s) ^ 2) *
        (-1 + ‖x‖ ^ 2 / (gaussianBridgeScale s) ^ 2)
    let dtψ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s x ↦
      -(1 / (2 * (s + 1) ^ 2)) * ‖x‖ ^ 2 - (s + 1)⁻¹
    let dt_grad_ψ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun s x ↦
      -((s + 1) ^ 2)⁻¹ • x
    let Xdot : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun s a ↦
      ((3 * s + 2) / gaussianBridgeScale s) • a
    let Pdot : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun s a ↦
      (1 / (gaussianBridgeScale s * (s + 1))) • a
    FullMcKeanPontryaginSystem 1 R S gaussianBridgeDensity dtρ
      gaussianBridgePotential dtψ dt_grad_ψ
      gaussianBridgeBeta gaussianBridgeFeedbackControl
      gaussianBridgeState Xdot gaussianBridgeCostate Pdot gaussianBridgeCostate t ∧
    R.PosDef ∧ S.PosDef ∧
    (∀ x, 0 < gaussianBridgeDensity t x) ∧
    (∀ x, HasDerivAt (fun r ↦ gaussianBridgePotential r x) (dtψ t x) t) ∧
    (∀ a, HasDerivAt (fun r ↦ gaussianBridgeState r a) (Xdot t a) t) ∧
    (∀ a, HasDerivAt (fun r ↦ gaussianBridgeCostate r a) (Pdot t a) t) ∧
    (∀ x, HasDerivAt (fun r ↦ gaussianBridgeDensity r x) (dtρ t x) t) := by
  intro R S dtρ dtψ dt_grad_ψ Xdot Pdot
  have ht1 : t + 1 ≠ 0 := by linarith
  have hσ_pos : 0 < gaussianBridgeScale t := gaussianBridgeScale_pos ht
  have hσ_ne : gaussianBridgeScale t ≠ 0 := hσ_pos.ne'
  have hσ_sq : (gaussianBridgeScale t) ^ 2 = (t + 1) * (3 * t + 1) := gaussianBridgeScale_sq ht
  have hσ_sq_ne : (gaussianBridgeScale t) ^ 2 ≠ 0 := pow_ne_zero 2 hσ_ne
  have h1_posdef : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply, ↓reduceIte, star_trivial, mul_one]
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      exact h0
    exact mul_self_pos.mpr hx0
  have hsys : FullMcKeanPontryaginSystem 1 R S gaussianBridgeDensity dtρ
      gaussianBridgePotential dtψ dt_grad_ψ
      gaussianBridgeBeta gaussianBridgeFeedbackControl
      gaussianBridgeState Xdot gaussianBridgeCostate Pdot gaussianBridgeCostate t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      ext i
      fin_cases i
      simp only [Xdot, gaussianBridgeCostate, gaussianBridgeBeta, gaussianBridgeState,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (3 * t + 2) / gaussianBridgeScale t =
          gaussianBridgeScale t / (t + 1) +
            ((gaussianBridgeScale t) ^ 2)⁻¹ * gaussianBridgeScale t := by
        have h2 : gaussianBridgeScale t / (t + 1) +
            ((gaussianBridgeScale t) ^ 2)⁻¹ * gaussianBridgeScale t =
            ((gaussianBridgeScale t) ^ 2 + (t + 1)) / (gaussianBridgeScale t * (t + 1)) := by
          field_simp
        rw [h2, hσ_sq]
        field_simp
        ring
      rw [h1]
      ring
    · intro a
      ext i
      fin_cases i
      have hgrad0 : spatialGrad (fun y ↦ frobeniusInner S
          (spatialHessian (gaussianBridgePotential t) y)) (gaussianBridgeState t a) = 0 := by
        have hconst : (fun y ↦ frobeniusInner S (spatialHessian (gaussianBridgePotential t) y)) =
            fun _ ↦ (t + 1)⁻¹ := by
          ext y
          rw [spatialHessian_gaussianBridgePotential ht y]
          simp [S, frobeniusInner_apply, Matrix.one_apply]
        ext j
        rw [spatialGrad_apply, hconst]
        simp
      rw [hgrad0, spatialHessian_gaussianBridgePotential ht]
      simp [Pdot, gaussianBridgeBeta, gaussianBridgeState, matVec_apply, Matrix.smul_apply,
        Matrix.one_apply]
      field_simp
    · intro a
      rw [spatialGrad_gaussianBridgePotential ht]
      ext i
      fin_cases i
      simp only [gaussianBridgeCostate, gaussianBridgeState, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro a
      simp [R, matVec_one]
    · intro x
      rw [spatialGrad_gaussianBridgePotential ht]
      simp [R, matVec_one, gaussianBridgeFeedbackControl]
    · intro x
      rw [spatialDiv_fin1]
      have hzero : (fun y ↦ (gaussianBridgeDensity t y • (gaussianBridgeBeta t y +
          matVec S (spatialGrad (fun z ↦ Real.log (gaussianBridgeDensity t z)) y))) 0) =
          fun _ ↦ 0 := by
        ext y
        rw [spatialGrad_log_gaussianBridgeDensity ht y]
        simp [S, matVec_one, gaussianBridgeBeta]
      rw [hzero]
      simp
    · intro x
      rw [spatialGrad_gaussianBridgePotential ht, spatialHessian_gaussianBridgePotential ht]
      simp only [dtψ, gaussianBridgeFeedbackControl, R, S, weightedNormSq_one,
        frobeniusInner_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
        PiLp.inner_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_fin1]
      field_simp
      ring
    · intro x
      have hgrad0 : spatialGrad (fun y ↦ frobeniusInner S
          (spatialHessian (gaussianBridgePotential t) y)) x = 0 := by
        have hconst : (fun y ↦ frobeniusInner S (spatialHessian (gaussianBridgePotential t) y)) =
            fun _ ↦ (t + 1)⁻¹ := by
          ext y
          rw [spatialHessian_gaussianBridgePotential ht y]
          simp [S, frobeniusInner_apply, Matrix.one_apply]
        ext j
        rw [spatialGrad_apply, hconst]
        simp
      rw [hgrad0, spatialHessian_gaussianBridgePotential ht]
      ext i
      fin_cases i
      simp [dt_grad_ψ, gaussianBridgeFeedbackControl, matVec_apply, Matrix.smul_apply,
        Matrix.one_apply]
      field_simp
    · intro x
      have hρ_pos : ∀ y, 0 < gaussianBridgeDensity t y := fun y ↦
        mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ_pos))
          (Real.exp_pos _)
      have hρ_diff : ∀ y, DifferentiableAt ℝ (gaussianBridgeDensity t) y := by
        intro y
        unfold gaussianBridgeDensity
        have hexp_arg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
            -(‖z‖ ^ 2) / (2 * (gaussianBridgeScale t) ^ 2))
            ((-(2 * (gaussianBridgeScale t) ^ 2)⁻¹) • innerSL ℝ ((2 : ℝ) • y)) y := by
          have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦
              -(‖z‖ ^ 2) / (2 * (gaussianBridgeScale t) ^ 2)) =
              fun z ↦ (-(2 * (gaussianBridgeScale t) ^ 2)⁻¹) * ‖z‖ ^ 2 := by
            ext z
            ring
          rw [heq]
          exact (hasFDerivAt_norm_sq_fin1 y).const_smul (-(2 * (gaussianBridgeScale t) ^ 2)⁻¹)
        exact (hexp_arg.exp.const_mul _).differentiableAt
      have hρ_grad : ∀ y, spatialGrad (gaussianBridgeDensity t) y =
          (gaussianBridgeDensity t y * (-((gaussianBridgeScale t) ^ 2)⁻¹)) • y := by
        intro y
        have h1 := smul_spatialGrad_log (hρ_diff y) (hρ_pos y)
        rw [spatialGrad_log_gaussianBridgeDensity ht y] at h1
        rw [← h1, smul_smul]
      have hdiv1 : spatialDiv (fun y ↦ gaussianBridgeDensity t y •
          gaussianBridgeFeedbackControl t y) x =
          gaussianBridgeDensity t x * (t + 1)⁻¹ *
            (1 - ‖x‖ ^ 2 / (gaussianBridgeScale t) ^ 2) := by
        have hu_diff : DifferentiableAt ℝ (gaussianBridgeFeedbackControl t) x :=
          (differentiableAt_id).const_smul (t + 1)⁻¹
        rw [spatialDiv_smul (hρ_diff x) hu_diff, hρ_grad x]
        have hdiv_u : spatialDiv (gaussianBridgeFeedbackControl t) x = (t + 1)⁻¹ := by
          rw [spatialDiv_fin1]
          let c0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
              (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
          have hcoord : (fun y : EuclideanSpace ℝ (Fin 1) ↦
              gaussianBridgeFeedbackControl t y 0) = ((t + 1)⁻¹ • c0) := by
            ext y
            rfl
          rw [hcoord, (c0.hasFDerivAt.const_smul (t + 1)⁻¹).fderiv]
          simp [c0]
        rw [hdiv_u, norm_sq_fin1]
        simp only [gaussianBridgeFeedbackControl, PiLp.inner_apply, PiLp.smul_apply,
          smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        field_simp
        ring
      have hdiv2 : spatialDiv (fun y ↦ matVec S (spatialGrad (gaussianBridgeDensity t) y)) x =
          gaussianBridgeDensity t x * ((gaussianBridgeScale t) ^ 2)⁻¹ *
            (-1 + ‖x‖ ^ 2 / (gaussianBridgeScale t) ^ 2) := by
        have heq_s : (fun y ↦ matVec S (spatialGrad (gaussianBridgeDensity t) y)) =
            fun y ↦ gaussianBridgeDensity t y •
              ((-((gaussianBridgeScale t) ^ 2)⁻¹) • y) := by
          ext y
          rw [hρ_grad y]
          simp [S, matVec_one, smul_smul]
        have hv_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
            (-((gaussianBridgeScale t) ^ 2)⁻¹) • y) x :=
          (differentiableAt_id).const_smul (-((gaussianBridgeScale t) ^ 2)⁻¹)
        rw [heq_s, spatialDiv_smul (hρ_diff x) hv_diff, hρ_grad x]
        have hdiv_v : spatialDiv (fun y ↦
            (-((gaussianBridgeScale t) ^ 2)⁻¹) • y) x = -((gaussianBridgeScale t) ^ 2)⁻¹ := by
          rw [spatialDiv_fin1]
          let c0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
              (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
          have hcoord : (fun y : EuclideanSpace ℝ (Fin 1) ↦
              ((-((gaussianBridgeScale t) ^ 2)⁻¹) • y) 0) =
              ((-((gaussianBridgeScale t) ^ 2)⁻¹) • c0) := by
            ext y
            rfl
          rw [hcoord, (c0.hasFDerivAt.const_smul (-((gaussianBridgeScale t) ^ 2)⁻¹)).fderiv]
          simp [c0]
        rw [hdiv_v, norm_sq_fin1]
        simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
          conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        field_simp
        ring
      rw [hdiv1, hdiv2]
      simp only [dtρ]
      have hrate : (3 * t + 2) / (gaussianBridgeScale t) ^ 2 =
          (t + 1)⁻¹ + ((gaussianBridgeScale t) ^ 2)⁻¹ := by
        have h1 : (t + 1)⁻¹ + ((gaussianBridgeScale t) ^ 2)⁻¹ =
            ((gaussianBridgeScale t) ^ 2 + (t + 1)) / ((t + 1) * (gaussianBridgeScale t) ^ 2) := by
          field_simp
        rw [h1, hσ_sq]
        field_simp
        ring
      rw [hrate]
      ring
  have hσ_deriv := hasDerivAt_gaussianBridgeScale ht
  refine ⟨hsys, h1_posdef, h1_posdef, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact mul_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ_pos))
      (Real.exp_pos _)
  · intro x
    have h1 : HasDerivAt (fun r : ℝ ↦ (2 * (r + 1))⁻¹ * ‖x‖ ^ 2)
        (-(1 / (2 * (t + 1) ^ 2)) * ‖x‖ ^ 2) t := by
      have hd_inv : HasDerivAt (fun r : ℝ ↦ (2 * (r + 1))⁻¹)
          (-(2 / (2 * (t + 1)) ^ 2)) t := by
        have hden : HasDerivAt (fun r : ℝ ↦ 2 * (r + 1)) 2 t := by
          simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (2 : ℝ)
        have hinv := hden.inv (by positivity : 2 * (t + 1) ≠ 0)
        convert hinv using 1
        ring
      convert hd_inv.mul_const (‖x‖ ^ 2) using 1
      field_simp
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.log (r + 1)) ((t + 1)⁻¹) t := by
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log ht1
    have heq : (fun r : ℝ ↦ gaussianBridgePotential r x) =
        fun r : ℝ ↦ (2 * (r + 1))⁻¹ * ‖x‖ ^ 2 - Real.log (r + 1) := by
      ext r
      simp only [gaussianBridgePotential]
      ring
    rw [heq]
    exact h1.sub h2
  · intro a
    simpa [gaussianBridgeState, Xdot] using hσ_deriv.smul_const a
  · intro a
    have hq : HasDerivAt (fun r : ℝ ↦ gaussianBridgeScale r / (r + 1))
        (1 / (gaussianBridgeScale t * (t + 1))) t := by
      have hdiv := hσ_deriv.div ((hasDerivAt_id t).add_const (1 : ℝ)) ht1
      simp only [id_eq] at hdiv
      convert hdiv using 1
      have h1 : ((3 * t + 2) / gaussianBridgeScale t * (t + 1) - gaussianBridgeScale t * 1) /
          (t + 1) ^ 2 =
          ((3 * t + 2) * (t + 1) - (gaussianBridgeScale t) ^ 2) /
            (gaussianBridgeScale t * (t + 1) ^ 2) := by
        field_simp
      rw [h1, hσ_sq]
      field_simp
      ring
    simpa [gaussianBridgeCostate, Pdot] using hq.smul_const a
  · intro x
    have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hpref : HasDerivAt (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * gaussianBridgeScale r)⁻¹)
        (-((Real.sqrt (2 * Real.pi) * gaussianBridgeScale t)⁻¹ *
          ((3 * t + 2) / (gaussianBridgeScale t) ^ 2))) t := by
      have hden : HasDerivAt (fun r : ℝ ↦ Real.sqrt (2 * Real.pi) * gaussianBridgeScale r)
          (Real.sqrt (2 * Real.pi) * ((3 * t + 2) / gaussianBridgeScale t)) t :=
        hσ_deriv.const_mul _
      convert hden.inv (mul_ne_zero hc_pos.ne' hσ_ne) using 1
      field_simp
    have hexp : HasDerivAt (fun r : ℝ ↦
        Real.exp (-(‖x‖ ^ 2) * (2 * (gaussianBridgeScale r) ^ 2)⁻¹))
        (Real.exp (-(‖x‖ ^ 2) * (2 * (gaussianBridgeScale t) ^ 2)⁻¹) *
          (((3 * t + 2) / (gaussianBridgeScale t) ^ 2) *
            (‖x‖ ^ 2 / (gaussianBridgeScale t) ^ 2))) t := by
      have hsq : HasDerivAt (fun r : ℝ ↦ 2 * (gaussianBridgeScale r) ^ 2)
          (4 * gaussianBridgeScale t * ((3 * t + 2) / gaussianBridgeScale t)) t := by
        convert (hσ_deriv.pow 2).const_mul (2 : ℝ) using 1
        ring
      have hinv : HasDerivAt (fun r : ℝ ↦ -(‖x‖ ^ 2) * (2 * (gaussianBridgeScale r) ^ 2)⁻¹)
          (((3 * t + 2) / (gaussianBridgeScale t) ^ 2) *
            (‖x‖ ^ 2 / (gaussianBridgeScale t) ^ 2)) t := by
        convert (hsq.inv (by positivity : 2 * (gaussianBridgeScale t) ^ 2 ≠ 0)).const_mul
          (-(‖x‖ ^ 2)) using 1
        field_simp
        ring
      simpa [mul_comm] using hinv.exp
    have heq_dens : (fun r : ℝ ↦ gaussianBridgeDensity r x) =
        fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * gaussianBridgeScale r)⁻¹ *
          Real.exp (-(‖x‖ ^ 2) * (2 * (gaussianBridgeScale r) ^ 2)⁻¹) := by
      ext r
      simp only [gaussianBridgeDensity, div_eq_mul_inv]
    rw [heq_dens]
    convert hpref.mul hexp using 1
    simp only [gaussianBridgeDensity, dtρ, div_eq_mul_inv]
    ring

end GaussianSchrodingerBridge

end Papers.arxiv_2603_30019
