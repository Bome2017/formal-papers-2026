module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38128.CovariantNoether

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Canonical Covector, Gauge-Covariant Noether Charge, and Minkowski Witnesses (`arXiv:2610.38128v1`)

Formalizes the remainder of Section 2 (Eqs. (5)–(11)), Minkowski Poincaré generators, and an
explicit nontrivial electromagnetic worldline witness for A. S. de Castro,
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* **Eq. (5)**: Canonical worldline momentum covector `P = -m u^♭ + q A` (`canonicalCovector`,
  `canonicalPairing`) and its inertial Minkowski temporal and spatial components.
* **Eq. (6)**: Metric-compatibility product rule along a `C²` curve `x` and smooth vector field
  `X`, and vanishing of the `g(u, ∇_u X)` term for Killing fields.
* **Eq. (7)**: Derivative of `P(X)` along a Lorentz trajectory with Killing `X`:
  `d/dτ P(X) = q (L_X A)(u)` via Eq. (6), Eq. (4), and Cartan's magic formula.
* **Eq. (8)**: Gauge-invariant Noether charge `C_X = P(X) - q χ_X` (`covariantCharge`),
  `dC_X/dτ = 0`, and constancy on any preconnected open interval `J`.
* **Eqs. (9)–(11)**: Gauge transformation `A' = A + dΛ`, `χ_X' = χ_X + X(Λ)`, canonical pairing
  shift `P'(X) = P(X) + q X(Λ)`, exact gauge invariance `C_X' = C_X`, additive-constant shifts
  of `χ`, and strict invariance `L_X A = 0`.
* **Minkowski Poincaré generators**: Translation (`minkowskiTranslationField`) and Lorentz
  (`minkowskiLorentzField`) Killing fields and their free-particle (`q = 0`) charges.
* **Nontrivial EM witness**: Hyperbolic motion `γ(τ) = (sinh τ, cosh τ, 0, 0)` in a uniform
  electric field `A = -x⁰ dx¹` with time-translation Killing field `X = ∂₀` and compensating
  function `χ(x) = -x¹`, realizing `IsSpacetimeEMSymmetry`, `IsWorldlineLorentzTrajectory`,
  `C_X ≡ 0`, and non-constant `P(X)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2610_38128

/-! ### 1. Eq. (5): Canonical Momentum One-Form and Inertial Minkowski Components -/

section CanonicalCovector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Canonical momentum one-form `P = -m u^♭ + q A` evaluated at `x τ` as a continuous covector
`T_{x(τ)} M →L[ℝ] ℝ` (Eq. (5)). -/
def canonicalCovector (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M) (τ : ℝ) :
    TangentSpace I (x τ) →L[ℝ] ℝ :=
  (-m) • g (x τ) (curveVelocity I x τ) + q • SmoothForm.degreeOneEquiv A (x τ)

theorem canonicalCovector_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M) (τ : ℝ) :
    canonicalCovector g A m q x τ =
      (-m) • g (x τ) (curveVelocity I x τ) + q • SmoothForm.degreeOneEquiv A (x τ) := by rfl

@[simp, grind =]
theorem canonicalCovector_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M) (τ : ℝ)
    (v : TangentSpace I (x τ)) :
    canonicalCovector g A m q x τ v =
      -m * g (x τ) (curveVelocity I x τ) v + q * A.1 (x τ) ![v] := by
  rw [canonicalCovector_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    SmoothForm.degreeOneEquiv_apply_apply]
  have hv : (fun _ : Fin 1 ↦ v) = ![v] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]

/-- Pairing of the canonical worldline one-form with a smooth vector field `X`:
`P(X)(τ) = -m g(u, X) + q A(X)` (Eq. (5)). -/
def canonicalPairing (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (τ : ℝ) : ℝ :=
  canonicalCovector g A m q x τ (X (x τ))

theorem canonicalPairing_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (τ : ℝ) :
    canonicalPairing g A m q x X τ = canonicalCovector g A m q x τ (X (x τ)) := by rfl

@[simp, grind =]
theorem canonicalPairing_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (τ : ℝ) :
    canonicalPairing g A m q x X τ =
      -m * g (x τ) (curveVelocity I x τ) (X (x τ)) + q * A.1 (x τ) ![X (x τ)] :=
  canonicalCovector_apply g A m q x τ (X (x τ))

end CanonicalCovector

section MinkowskiComponents

/-- Temporal metric pairing `g(u, e₀) = γ c` in flat mostly-minus Minkowski spacetime for a
four-velocity with `u⁰ = γ c`. -/
theorem minkowski13Metric4_apply_euc4Basis_zero (x : Euc4)
    {u : TangentSpace 𝓘(ℝ, Euc4) x} {γ c : ℝ}
    (hu0 : NormedSpace.fromTangentSpace x u 0 = γ * c) :
    minkowski13Metric4 x u ((NormedSpace.fromTangentSpace x).symm (euc4Basis 0)) = γ * c := by
  simp [minkowski13Metric4_apply, minkowski13BilinCLM_apply, hu0]

/-- Spatial metric pairing `g(u, e_i) = -γ v_i` (i.e. `u_i = -γ v_i`) in flat mostly-minus
Minkowski spacetime for a four-velocity with spatial part `γ v` (Eq. (5)). -/
theorem minkowski13Metric4_apply_euc4Basis_succ (x : Euc4)
    {u : TangentSpace 𝓘(ℝ, Euc4) x} {γ : ℝ} {v : Vec3}
    (huv : spatialVec (NormedSpace.fromTangentSpace x u) = γ • v) (i : Fin 3) :
    minkowski13Metric4 x u ((NormedSpace.fromTangentSpace x).symm (euc4Basis i.succ)) =
      -(γ * v i) := by
  have hi : NormedSpace.fromTangentSpace x u i.succ = γ * v i := by
    have h := congrArg (fun w : Vec3 ↦ w i) huv
    simpa [spatialVec_apply] using h
  fin_cases i <;>
    simp [minkowski13Metric4_apply, minkowski13BilinCLM_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl] at hi ⊢ <;>
    linarith

/-- Spatial components of `canonicalCovector` in an inertial Minkowski chart reproduce the
coordinate-time canonical momentum `P(e_i) = γ m v_i + q A_i` (Eq. (5)). -/
theorem canonicalCovector_minkowski_spatial (m c q : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ Avec) (x : ℝ → Euc4) (τ : ℝ)
    {γ : ℝ} {v : Vec3}
    (huv : spatialVec (NormedSpace.fromTangentSpace (x τ) (curveVelocity 𝓘(ℝ, Euc4) x τ)) =
      γ • v) (i : Fin 3) :
    canonicalCovector minkowski13Metric4 (minkowskiEMForm c φ Avec hφ hA) m q x τ
        ((NormedSpace.fromTangentSpace (x τ)).symm (euc4Basis i.succ)) =
      γ * m * v i + q * Avec (x τ) i := by
  rw [canonicalCovector_apply,
    minkowski13Metric4_apply_euc4Basis_succ (x τ) huv i, minkowskiEMForm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have hinner : ⟪Avec (x τ), spatialVec (euc4Basis i.succ)⟫_ℝ = Avec (x τ) i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      spatialVec_apply]
    fin_cases i <;> simp
  have h0 : euc4Basis i.succ 0 = 0 := by fin_cases i <;> simp
  rw [hinner, h0]; ring

/-- Temporal component of `canonicalCovector` in an inertial Minkowski chart:
`P(e₀) = -γ m c - q φ / c` (Eq. (5)). -/
theorem canonicalCovector_minkowski_temporal (m c q : ℝ) (φ : Euc4 → ℝ) (Avec : Euc4 → Vec3)
    (hφ : ContDiff ℝ ∞ φ) (hA : ContDiff ℝ ∞ Avec) (x : ℝ → Euc4) (τ : ℝ) {γ : ℝ}
    (hu0 : NormedSpace.fromTangentSpace (x τ) (curveVelocity 𝓘(ℝ, Euc4) x τ) 0 = γ * c) :
    canonicalCovector minkowski13Metric4 (minkowskiEMForm c φ Avec hφ hA) m q x τ
        ((NormedSpace.fromTangentSpace (x τ)).symm (euc4Basis 0)) =
      -γ * m * c - q * φ (x τ) / c := by
  rw [canonicalCovector_apply,
    minkowski13Metric4_apply_euc4Basis_zero (x τ) hu0, minkowskiEMForm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have hsp : spatialVec (euc4Basis 0) = 0 := by
    ext i; fin_cases i <;> simp
  rw [hsp, inner_zero_right, add_zero, euc4Basis_apply]
  simp only [↓reduceIte, mul_one]; ring

end MinkowskiComponents

/-! ### 2. Eqs. (6)–(8): Metric Product Rule, Killing Derivative, and Conserved Charge -/

section CovariantCharge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Covariant derivative of a tangent vector field along a curve `x`, abbreviating TauCeti's
`CovariantDerivative.alongCurve`. -/
abbrev covDerivAlongCurve
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (x : ℝ → M) (V : ∀ τ : ℝ, TangentSpace I (x τ)) (τ : ℝ) :
    TangentSpace I (x τ) :=
  CovariantDerivative.alongCurve cov x V τ

/-- Eq. (6): Metric-compatibility product rule along a `C²` curve `x` on an open set `J` and a
smooth vector field `X`:
`d/dτ [m g(u, X)] = m g(∇_u u, X) + m g(u, ∇_u X)`. -/
theorem hasDerivAt_mul_metric_velocity_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℝ) {x : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 2 x J)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {τ : ℝ} (hτ : τ ∈ J) :
    HasDerivAt (fun r ↦ m * g (x r) (curveVelocity I x r) (X (x r)))
      (m * g (x τ) (acceleration g.leviCivitaConnection x τ) (X (x τ)) +
        m * g (x τ) (curveVelocity I x τ)
          (covDerivAlongCurve g.leviCivitaConnection x (fun r ↦ X (x r)) τ)) τ := by
  have hx_md : MDifferentiableAt 𝓘(ℝ, ℝ) I x τ :=
    ((hx τ hτ).contMDiffAt (hJ.mem_nhds hτ)).mdifferentiableAt (by norm_num)
  have hV : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) x (curveVelocity I x) (x τ)) τ :=
    differentiableAt_sectionCoord_curveVelocity x hx hJ hτ
  have hW_tot : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun r ↦ TotalSpace.mk' E (x r) (X (x r))) τ :=
    (X.contMDiff.mdifferentiable (by simp) (x τ)).comp τ hx_md
  have hW : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) x (fun r ↦ X (x r)) (x τ)) τ :=
    differentiableAt_sectionCoord x (fun r ↦ X (x r)) hW_tot
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (x τ))
  have hprod :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.hasDerivAt_apply_alongCurve
      hx_md hV hW
  rw [← acceleration_def] at hprod
  simpa only [mul_add] using hprod.const_mul m

/-- Eq. (6), second statement: if `X` is a Killing field of `g`, then the symmetric contraction
`g(u, ∇_u X)` along any differentiable curve `x` vanishes identically. -/
theorem metric_velocity_covDerivAlongCurve_eq_zero_of_isKillingField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : ℝ → M} {τ : ℝ} (hx : MDifferentiableAt 𝓘(ℝ, ℝ) I x τ)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hK : g.IsKillingField g.leviCivitaConnection X) :
    g (x τ) (curveVelocity I x τ)
      (covDerivAlongCurve g.leviCivitaConnection x (fun r ↦ X (x r)) τ) = 0 := by
  have hpb : covDerivAlongCurve g.leviCivitaConnection x (fun r ↦ X (x r)) τ =
      g.leviCivitaConnection X (x τ) (curveVelocity I x τ) :=
    alongCurve_pullback g.leviCivitaConnection x X (hasMFDerivAt_curveVelocity hx)
      (X.contMDiff.mdifferentiable (by simp) (x τ))
  rw [hpb]
  have hKill := (g.isKillingField_iff_apply g.leviCivitaConnection X).1 hK
    (x τ) (curveVelocity I x τ) (curveVelocity I x τ)
  rw [g.apply_comm (x τ) (g.leviCivitaConnection X (x τ) (curveVelocity I x τ))] at hKill
  linarith

/-- Eq. (7): Along any covariant Lorentz trajectory `x` on `J` and any Killing field `X`,
`d/dτ P(X) = q (L_X A)(u)` via Eq. (6), Eq. (4), and Cartan's identity
`L_X A = i_X dA + d(i_X A)`. -/
theorem hasDerivAt_canonicalPairing_of_isKillingField
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : SmoothForm I M ℝ 1} {m c q : ℝ} {x : ℝ → M} {J : Set ℝ}
    (hLor : IsWorldlineLorentzTrajectory g A m c q x J)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hK : g.IsKillingField g.leviCivitaConnection X) {τ : ℝ} (hτ : τ ∈ J) :
    HasDerivAt (fun r ↦ canonicalPairing g A m q x X r)
      (q * (SmoothForm.lieDeriv X A).1 (x τ) ![curveVelocity I x τ]) τ := by
  have hL := (isWorldlineLorentzTrajectory_def g A m c q x J).1 hLor
  have hx_md : MDifferentiableAt 𝓘(ℝ, ℝ) I x τ :=
    ((hL.2.1 τ hτ).contMDiffAt (hL.1.mem_nhds hτ)).mdifferentiableAt (by norm_num)
  have hmet := hasDerivAt_mul_metric_velocity_vectorField g m hL.1 hL.2.1 X hτ
  have hkill0 := metric_velocity_covDerivAlongCurve_eq_zero_of_isKillingField g hx_md hK
  rw [hkill0, mul_zero, add_zero, hL.2.2.2 τ hτ (X (x τ))] at hmet
  -- Derivative of `q * A(X)` along `x`
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ A.1 y ![X y]) := by
    have heq : (fun y : M ↦ A.1 y ![X y]) = ⇑(SmoothForm.evalVectorField A X) := by
      funext y
      rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply]
      congr 1; ext i; fin_cases i; rfl
    rw [heq]; exact (SmoothForm.evalVectorField A X).contMDiff
  have hAX : HasDerivAt (fun r ↦ A.1 (x r) ![X (x r)])
      (mvfderiv I (fun y ↦ A.1 y ![X y]) (x τ) (curveVelocity I x τ)) τ :=
    hasDerivAt_comp_curve (hf_smooth.mdifferentiable (by simp) (x τ))
      (hasMFDerivAt_curveVelocity hx_md)
  have hP : HasDerivAt (fun r ↦ canonicalPairing g A m q x X r)
      (-(q * (mextDerivₗ I 1 A).eval₂ (x τ) (curveVelocity I x τ) (X (x τ))) +
        q * mvfderiv I (fun y ↦ A.1 y ![X y]) (x τ) (curveVelocity I x τ)) τ := by
    have hfun : (fun r ↦ canonicalPairing g A m q x X r) =
        fun r ↦ -(m * g (x r) (curveVelocity I x r) (X (x r))) +
          q * A.1 (x r) ![X (x r)] := by
      funext r; rw [canonicalPairing_apply]; ring
    rw [hfun]
    exact hmet.neg.add (hAX.const_mul q)
  refine hP.congr_deriv ?_
  -- Apply Cartan's identity: `L_X A = i_X (dA) + d (i_X A)`
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, SmoothForm.add_toRoughForm,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply]
  have hF : (mextDerivₗ I 1 A).1 (x τ) (Matrix.vecCons (X (x τ)) ![curveVelocity I x τ]) =
      -((mextDerivₗ I 1 A).eval₂ (x τ) (curveVelocity I x τ) (X (x τ))) := by
    rw [SmoothBundleForm.eval₂_apply]
    have hvec : (Matrix.vecCons (X (x τ)) ![curveVelocity I x τ] :
        Fin 2 → TangentSpace I (x τ)) =
        ![curveVelocity I x τ, X (x τ)] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    exact ((mextDerivₗ I 1 A).1 (x τ)).toAlternatingMap.map_swap _ (by decide)
  have hiA : (mextDerivₗ I 0 (A.interior X)).1 (x τ) ![curveVelocity I x τ] =
      mvfderiv I (fun y ↦ A.1 y ![X y]) (x τ) (curveVelocity I x τ) := by
    have h0 : (A.interior X : RoughForm I M ℝ 0) =
        RoughForm.ofFunction I (fun y : M ↦ A.1 y ![X y]) := by
      funext y; ext v
      rw [RoughForm.ofFunction_apply, SmoothForm.interior_apply]
      congr 1; ext i; fin_cases i; rfl
    rw [mextDerivₗ_apply, h0, mextDeriv_ofFunction_apply]
    rfl
  rw [hF, hiA]; ring

end CovariantCharge

section CovariantChargeDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Eq. (8): Gauge-invariant Noether–Bessel-Hagen worldline charge
`C_X(τ) = P(X)(τ) - q χ_X(x τ)`. -/
def covariantCharge (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) (τ : ℝ) : ℝ :=
  canonicalPairing g A m q x X τ - q * χ (x τ)

theorem covariantCharge_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) (τ : ℝ) :
    covariantCharge g A m q x X χ τ = canonicalPairing g A m q x X τ - q * χ (x τ) := by rfl

/-- Expanded form of `covariantCharge` (Eq. (8)):
`C_X = -m g(u, X) + q A(X) - q χ_X`. -/
@[simp, grind =]
theorem covariantCharge_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) (τ : ℝ) :
    covariantCharge g A m q x X χ τ =
      -m * g (x τ) (curveVelocity I x τ) (X (x τ)) +
        q * A.1 (x τ) ![X (x τ)] - q * χ (x τ) := by
  rw [covariantCharge_def, canonicalPairing_apply]

end CovariantChargeDefs

section CovariantChargeConservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Eq. (8), conservation derivative: under `IsSpacetimeEMSymmetry g A X χ` and
`IsWorldlineLorentzTrajectory g A m c q x J`, `d/dτ C_X = 0` at every `τ ∈ J`. -/
theorem hasDerivAt_covariantCharge_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : SmoothForm I M ℝ 1} {m c q : ℝ} {x : ℝ → M} {J : Set ℝ}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {χ : C^∞⟮I, M; ℝ⟯}
    (hsym : IsSpacetimeEMSymmetry g A X χ)
    (hLor : IsWorldlineLorentzTrajectory g A m c q x J) {τ : ℝ} (hτ : τ ∈ J) :
    HasDerivAt (fun r ↦ covariantCharge g A m q x X χ r) 0 τ := by
  have hs := (isSpacetimeEMSymmetry_iff g A X χ).1 hsym
  have hL := (isWorldlineLorentzTrajectory_def g A m c q x J).1 hLor
  have hx_md : MDifferentiableAt 𝓘(ℝ, ℝ) I x τ :=
    ((hL.2.1 τ hτ).contMDiffAt (hL.1.mem_nhds hτ)).mdifferentiableAt (by norm_num)
  have hP := hasDerivAt_canonicalPairing_of_isKillingField hLor hs.1 hτ
  have hχ : HasDerivAt (fun r ↦ χ (x r))
      (mvfderiv I χ (x τ) (curveVelocity I x τ)) τ :=
    hasDerivAt_comp_curve (χ.contMDiff.mdifferentiable (by simp) (x τ))
      (hasMFDerivAt_curveVelocity hx_md)
  have hsub := hP.sub (hχ.const_mul q)
  refine hsub.congr_deriv ?_
  rw [(isGaugeCovariantEMSymmetry_iff A X χ).1 hs.2, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
  change q * mvfderiv I χ (x τ) (curveVelocity I x τ) -
    q * mvfderiv I χ (x τ) (curveVelocity I x τ) = 0
  ring

/-- Eq. (8), global conservation: on any preconnected open set `J`, `covariantCharge` is constant
along any Lorentz trajectory `x` for any spacetime–EM symmetry `(X, χ)`. -/
theorem covariantCharge_const_of_lorentz
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A : SmoothForm I M ℝ 1} {m c q : ℝ} {x : ℝ → M} {J : Set ℝ}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {χ : C^∞⟮I, M; ℝ⟯}
    (hsym : IsSpacetimeEMSymmetry g A X χ)
    (hLor : IsWorldlineLorentzTrajectory g A m c q x J)
    (hJc : IsPreconnected J) {τ₀ τ₁ : ℝ} (h₀ : τ₀ ∈ J) (h₁ : τ₁ ∈ J) :
    covariantCharge g A m q x X χ τ₀ = covariantCharge g A m q x X χ τ₁ := by
  have hJ : IsOpen J := ((isWorldlineLorentzTrajectory_def g A m c q x J).1 hLor).1
  exact hJ.is_const_of_deriv_eq_zero hJc
    (fun t ht ↦ (hasDerivAt_covariantCharge_eq_zero hsym hLor ht).differentiableAt
      |>.differentiableWithinAt)
    (fun t ht ↦ (hasDerivAt_covariantCharge_eq_zero hsym hLor ht).deriv) h₀ h₁

end CovariantChargeConservation

/-! ### 3. Eqs. (9)–(11): Gauge Covariance and Gauge Invariance of `C_X` -/

section GaugeInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Electromagnetic gauge transformation `A' = A + dΛ` (Eq. (9)). -/
def gaugeTransformEM (A : SmoothForm I M ℝ 1) (Λ : C^∞⟮I, M; ℝ⟯) : SmoothForm I M ℝ 1 :=
  A + mextDerivₗ I 0 (SmoothForm.ofFunction Λ)

theorem gaugeTransformEM_def (A : SmoothForm I M ℝ 1) (Λ : C^∞⟮I, M; ℝ⟯) :
    gaugeTransformEM A Λ = A + mextDerivₗ I 0 (SmoothForm.ofFunction Λ) := by rfl

@[simp, grind =]
theorem gaugeTransformEM_apply (A : SmoothForm I M ℝ 1) (Λ : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    (gaugeTransformEM A Λ).1 x ![v] = A.1 x ![v] + mvfderiv I Λ x v := by
  rw [gaugeTransformEM_def, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction_apply]
  rfl

/-- Compensating-function gauge transformation `χ_X' = χ_X + X(Λ)` (Eq. (10)). -/
def gaugeTransformChi (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ Λ : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  χ + vectorFieldDerivation X Λ

theorem gaugeTransformChi_def (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ Λ : C^∞⟮I, M; ℝ⟯) :
    gaugeTransformChi X χ Λ = χ + vectorFieldDerivation X Λ := by rfl

@[simp, grind =]
theorem gaugeTransformChi_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ Λ : C^∞⟮I, M; ℝ⟯) (x : M) :
    gaugeTransformChi X χ Λ x = χ x + mvfderiv I Λ x (X x) := by
  rw [gaugeTransformChi_def, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- Auxiliary Cartan identity on exact 1-forms: `L_X (dΛ) = d(X(Λ))`. -/
private theorem lieDeriv_mextDeriv_ofFunction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Λ : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv X (mextDerivₗ I 0 (SmoothForm.ofFunction Λ)) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (vectorFieldDerivation X Λ)) := by
  rw [← SmoothForm.mextDerivₗ_lieDeriv, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
  congr 1
  apply Subtype.ext
  funext x; ext v
  rw [SmoothForm.interior_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  have hvec : (Matrix.vecCons (X x) v : Fin 1 → TangentSpace I x) = ![X x] := by
    ext i; fin_cases i; rfl
  rw [hvec, mextDeriv_ofFunction_apply]
  exact (ContMDiffSection.vectorFieldDerivation_apply_apply X Λ x).symm

/-- Eq. (9): Under `A' = A + dΛ`, electromagnetic quasi-invariance `L_X A = dχ` transforms to
`L_X A' = d(χ + X(Λ))`. -/
theorem isGaugeCovariantEMSymmetry_gaugeTransform {A : SmoothForm I M ℝ 1}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {χ Λ : C^∞⟮I, M; ℝ⟯}
    (h : IsGaugeCovariantEMSymmetry A X χ) :
    IsGaugeCovariantEMSymmetry (gaugeTransformEM A Λ) X (gaugeTransformChi X χ Λ) := by
  rw [isGaugeCovariantEMSymmetry_iff, gaugeTransformEM_def, map_add,
    (isGaugeCovariantEMSymmetry_iff A X χ).1 h, lieDeriv_mextDeriv_ofFunction, ← map_add]
  congr 1
  apply Subtype.ext
  funext x; ext v
  simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, gaugeTransformChi_def]

/-- Eq. (9) for combined spacetime–EM symmetries. -/
theorem isSpacetimeEMSymmetry_gaugeTransform [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {A : SmoothForm I M ℝ 1}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {χ Λ : C^∞⟮I, M; ℝ⟯}
    (h : IsSpacetimeEMSymmetry g A X χ) :
    IsSpacetimeEMSymmetry g (gaugeTransformEM A Λ) X (gaugeTransformChi X χ Λ) := by
  have hs := (isSpacetimeEMSymmetry_iff g A X χ).1 h
  exact (isSpacetimeEMSymmetry_iff _ _ _ _).2
    ⟨hs.1, isGaugeCovariantEMSymmetry_gaugeTransform hs.2⟩

/-- Eq. (10): Gauge transformation of the canonical pairing: `P'(X) = P(X) + q X(Λ)`. -/
theorem canonicalPairing_gaugeTransform
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Λ : C^∞⟮I, M; ℝ⟯) (τ : ℝ) :
    canonicalPairing g (gaugeTransformEM A Λ) m q x X τ =
      canonicalPairing g A m q x X τ + q * vectorFieldDerivation X Λ (x τ) := by
  rw [canonicalPairing_apply, canonicalPairing_apply, gaugeTransformEM_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  ring

/-- Eq. (11): Exact gauge invariance of the covariant Noether charge `C_X' = C_X`. -/
theorem covariantCharge_gaugeTransform
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ Λ : C^∞⟮I, M; ℝ⟯) (τ : ℝ) :
    covariantCharge g (gaugeTransformEM A Λ) m q x X (gaugeTransformChi X χ Λ) τ =
      covariantCharge g A m q x X χ τ := by
  rw [covariantCharge_def, covariantCharge_def, canonicalPairing_gaugeTransform,
    gaugeTransformChi_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  ring

/-- Shifting the compensating function `χ` by an additive constant `c₀` shifts `covariantCharge`
by the constant `-q c₀`. -/
theorem covariantCharge_add_const_chi
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m q : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) (c₀ : ℝ) (τ : ℝ) :
    covariantCharge g A m q x X (χ + ContMDiffMap.const (I := I) c₀) τ =
      covariantCharge g A m q x X χ τ - q * c₀ := by
  rw [covariantCharge_def, covariantCharge_def]
  change canonicalPairing g A m q x X τ - q * (χ (x τ) + c₀) = _
  ring

/-- Strict invariance (`manuscript.tex:108`): quasi-invariance with `χ = 0` is equivalent to
`L_X A = 0`. -/
theorem isGaugeCovariantEMSymmetry_zero_iff (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsGaugeCovariantEMSymmetry A X 0 ↔ SmoothForm.lieDeriv X A = 0 := by
  have h0 : mextDerivₗ I 0 (SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯)) = 0 := by
    apply Subtype.ext
    funext x; ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
    change mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) x (v 0) = 0
    rw [mfderiv_const]; rfl
  rw [isGaugeCovariantEMSymmetry_iff, h0]

/-- Strict invariance (`manuscript.tex:108`): quasi-invariance with any constant compensating
function `χ ≡ c₀` is equivalent to `L_X A = 0`. -/
theorem isGaugeCovariantEMSymmetry_const_iff (A : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (c₀ : ℝ) :
    IsGaugeCovariantEMSymmetry A X (ContMDiffMap.const (I := I) c₀) ↔
      SmoothForm.lieDeriv X A = 0 := by
  have hc : mextDerivₗ I 0
      (SmoothForm.ofFunction (ContMDiffMap.const (I := I) c₀ : C^∞⟮I, M; ℝ⟯)) = 0 := by
    apply Subtype.ext
    funext x; ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
    change mfderiv I 𝓘(ℝ) (fun _ : M ↦ c₀) x (v 0) = 0
    rw [mfderiv_const]; rfl
  rw [isGaugeCovariantEMSymmetry_iff, hc]

end GaugeInvariance

/-! ### 4. Minkowski Poincaré Generators and Free-Particle Reduction -/

section PoincareGenerators

private theorem leviCivitaConnection_minkowski13_eq_fderiv
    {W : Π y : Euc4, TangentSpace 𝓘(ℝ, Euc4) y} {x : Euc4}
    (hW : DifferentiableAt ℝ (W : Euc4 → Euc4) x)
    (u : TangentSpace 𝓘(ℝ, Euc4) x) :
    minkowski13Metric4.leviCivitaConnection W x u =
      (NormedSpace.fromTangentSpace x).symm (fderiv ℝ W x (NormedSpace.fromTangentSpace x u)) := by
  have hmd := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hW
  rw [minkowski13Metric4_def,
    TauCeti.Manifold.leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmd u]
  let φ := tangentSpaceCastModel (modelWithCornersSelf ℝ Euc4) x
  refine φ.injective ?_
  have hf := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hW (φ u)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hf

/-- Constant translation vector field `X = a^μ ∂_μ` on 4D Minkowski spacetime `Euc4`. -/
def minkowskiTranslationField (a : Euc4) :
    Cₛ^∞⟮𝓘(ℝ, Euc4); Euc4, (TangentSpace 𝓘(ℝ, Euc4) : Euc4 → Type _)⟯ :=
  ⟨fun x ↦ (NormedSpace.fromTangentSpace x).symm a,
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, Euc4) a ∞⟩

theorem minkowskiTranslationField_def (a : Euc4) :
    (minkowskiTranslationField a : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x) =
      fun x ↦ (NormedSpace.fromTangentSpace x).symm a := by rfl

@[simp, grind =]
theorem minkowskiTranslationField_apply (a x : Euc4) :
    minkowskiTranslationField a x = (NormedSpace.fromTangentSpace x).symm a := by rfl

/-- Every constant translation field `a^μ ∂_μ` is a Killing vector field of
`minkowski13Metric4`. -/
theorem isKillingField_minkowskiTranslationField (a : Euc4) :
    minkowski13Metric4.IsKillingField minkowski13Metric4.leviCivitaConnection
      (minkowskiTranslationField a) := by
  rw [minkowski13Metric4.isKillingField_iff_apply]
  intro x u v
  have hdiff : DifferentiableAt ℝ ((minkowskiTranslationField a : Euc4 → Euc4)) x :=
    differentiableAt_const a
  have hf : fderiv ℝ ((minkowskiTranslationField a : Euc4 → Euc4)) x = 0 := fderiv_const_apply a
  rw [leviCivitaConnection_minkowski13_eq_fderiv hdiff u,
    leviCivitaConnection_minkowski13_eq_fderiv hdiff v, hf]
  simp

/-- Linear Lorentz generator vector field `X^μ(x) = Ω^μ{}_ν x^ν` on 4D Minkowski spacetime
`Euc4`. -/
def minkowskiLorentzField (Ω : Euc4 →L[ℝ] Euc4) :
    Cₛ^∞⟮𝓘(ℝ, Euc4); Euc4, (TangentSpace 𝓘(ℝ, Euc4) : Euc4 → Type _)⟯ :=
  ⟨fun x ↦ (NormedSpace.fromTangentSpace x).symm (Ω x),
    (contMDiff_vectorSpace_iff_contDiff (E := Euc4) (n := ∞)).2 Ω.contDiff⟩

theorem minkowskiLorentzField_def (Ω : Euc4 →L[ℝ] Euc4) :
    (minkowskiLorentzField Ω : Π x : Euc4, TangentSpace 𝓘(ℝ, Euc4) x) =
      fun x ↦ (NormedSpace.fromTangentSpace x).symm (Ω x) := by rfl

@[simp, grind =]
theorem minkowskiLorentzField_apply (Ω : Euc4 →L[ℝ] Euc4) (x : Euc4) :
    minkowskiLorentzField Ω x = (NormedSpace.fromTangentSpace x).symm (Ω x) := by rfl

/-- Any Minkowski-antisymmetric linear operator `Ω` (`η(Ω u, v) + η(u, Ω v) = 0`) generates a
Killing vector field `X(x) = Ω x` of `minkowski13Metric4`. -/
theorem isKillingField_minkowskiLorentzField {Ω : Euc4 →L[ℝ] Euc4}
    (hΩ : ∀ u v : Euc4, minkowski13BilinCLM (Ω u) v + minkowski13BilinCLM u (Ω v) = 0) :
    minkowski13Metric4.IsKillingField minkowski13Metric4.leviCivitaConnection
      (minkowskiLorentzField Ω) := by
  rw [minkowski13Metric4.isKillingField_iff_apply]
  intro x u v
  have hdiff : DifferentiableAt ℝ ((minkowskiLorentzField Ω : Euc4 → Euc4)) x := Ω.differentiableAt
  have hf : fderiv ℝ ((minkowskiLorentzField Ω : Euc4 → Euc4)) x = Ω := Ω.fderiv
  rw [leviCivitaConnection_minkowski13_eq_fderiv hdiff u,
    leviCivitaConnection_minkowski13_eq_fderiv hdiff v, hf, minkowski13Metric4_apply,
    minkowski13Metric4_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact hΩ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v)

/-- Free-particle (`q = 0`) reduction of `covariantCharge`: `C_X = -m g(u, X)` for any Killing
generator `X`, in particular for Minkowski translation and Lorentz generators. -/
theorem covariantCharge_free
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : SmoothForm I M ℝ 1) (m : ℝ) (x : ℝ → M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (χ : C^∞⟮I, M; ℝ⟯) (τ : ℝ) :
    covariantCharge g A m 0 x X χ τ = -m * g (x τ) (curveVelocity I x τ) (X (x τ)) := by
  simp [covariantCharge_eq]

/-- Free-particle Minkowski translation charge `-m η(u, a)`. -/
theorem covariantCharge_free_minkowskiTranslation (A : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 1)
    (m : ℝ) (x : ℝ → Euc4) (a : Euc4) (χ : C^∞⟮𝓘(ℝ, Euc4), Euc4; ℝ⟯) (τ : ℝ) :
    covariantCharge minkowski13Metric4 A m 0 x (minkowskiTranslationField a) χ τ =
      -m * minkowski13BilinCLM (NormedSpace.fromTangentSpace (x τ) (curveVelocity 𝓘(ℝ, Euc4) x τ))
        a := by
  rw [covariantCharge_free, minkowski13Metric4_apply, minkowskiTranslationField_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Free-particle Minkowski Lorentz charge `-m η(u, Ω x)`. -/
theorem covariantCharge_free_minkowskiLorentz (A : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 1)
    (m : ℝ) (x : ℝ → Euc4) (Ω : Euc4 →L[ℝ] Euc4) (χ : C^∞⟮𝓘(ℝ, Euc4), Euc4; ℝ⟯) (τ : ℝ) :
    covariantCharge minkowski13Metric4 A m 0 x (minkowskiLorentzField Ω) χ τ =
      -m * minkowski13BilinCLM (NormedSpace.fromTangentSpace (x τ) (curveVelocity 𝓘(ℝ, Euc4) x τ))
        (Ω (x τ)) := by
  rw [covariantCharge_free, minkowski13Metric4_apply, minkowskiLorentzField_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end PoincareGenerators

/-! ### 5. Nontrivial Electromagnetic Worldline Witness -/

section EMWitness

private def witnessVec3Basis0 : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]

private theorem witnessVec3Basis0_apply (i : Fin 3) :
    witnessVec3Basis0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> rfl

private theorem contDiff_witnessAvec :
    ContDiff ℝ ∞ (fun x : Euc4 ↦ (-x 0) • witnessVec3Basis0) :=
  ((EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).contDiff.neg).smul contDiff_const

private def witnessPotentialA : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 1 :=
  minkowskiEMForm 1 (fun _ ↦ 0) (fun x ↦ (-x 0) • witnessVec3Basis0) contDiff_const
    contDiff_witnessAvec

private def witnessChi : C^∞⟮𝓘(ℝ, Euc4), Euc4; ℝ⟯ :=
  ⟨fun x ↦ -x 1, (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1).contDiff.neg.contMDiff⟩

private def witnessGamma (τ : ℝ) : Euc4 :=
  Real.sinh τ • euc4Basis 0 + Real.cosh τ • euc4Basis 1

private theorem witnessGamma_apply (τ : ℝ) (μ : Fin 4) :
    witnessGamma τ μ = match μ with | 0 => Real.sinh τ | 1 => Real.cosh τ | _ => 0 := by
  fin_cases μ <;> simp [witnessGamma]

private theorem hasDerivAt_witnessGamma (τ : ℝ) :
    HasDerivAt witnessGamma (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1) τ :=
  ((Real.hasDerivAt_sinh τ).smul_const (euc4Basis 0)).add
    ((Real.hasDerivAt_cosh τ).smul_const (euc4Basis 1))

private theorem deriv_witnessGamma :
    deriv witnessGamma = fun τ ↦ Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1 :=
  funext fun τ ↦ (hasDerivAt_witnessGamma τ).deriv

private theorem hasDerivAt_deriv_witnessGamma (τ : ℝ) :
    HasDerivAt (deriv witnessGamma) (witnessGamma τ) τ := by
  rw [deriv_witnessGamma]
  exact ((Real.hasDerivAt_cosh τ).smul_const (euc4Basis 0)).add
    ((Real.hasDerivAt_sinh τ).smul_const (euc4Basis 1))

private theorem contDiff_witnessGamma : ContDiff ℝ 2 witnessGamma := by
  unfold witnessGamma
  exact (Real.contDiff_sinh.smul contDiff_const).add (Real.contDiff_cosh.smul contDiff_const)

private theorem witnessPotentialA_apply (x : Euc4) (v : TangentSpace 𝓘(ℝ, Euc4) x) :
    witnessPotentialA.1 x ![v] = -(x 0 * (NormedSpace.fromTangentSpace x v) 1) := by
  rw [witnessPotentialA, minkowskiEMForm_apply]
  simp only [zero_div, neg_zero, zero_mul, zero_add, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, spatialVec_apply, PiLp.smul_apply, smul_eq_mul,
    witnessVec3Basis0_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  norm_num; ring

private theorem witness_mextDeriv_eval₂ (x u v : Euc4) :
    (mextDerivₗ 𝓘(ℝ, Euc4) 1 witnessPotentialA).eval₂ x u v =
      -(u 0 * v 1) + v 0 * u 1 := by
  rw [witnessPotentialA, mextDeriv_minkowskiEMForm_apply (by norm_num : (1 : ℝ) ≠ 0)]
  have hE : minkowskiElectricField 1 (fun _ ↦ 0) (fun y ↦ (-y 0) • witnessVec3Basis0) x =
      witnessVec3Basis0 := by
    ext i
    rw [minkowskiElectricField_apply, fderiv_const_apply]
    simp only [zero_apply, neg_zero, zero_sub, one_mul]
    have hfun : (fun y : Euc4 ↦ ((-y 0) • witnessVec3Basis0) i) =
        (-witnessVec3Basis0 i) • (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0 : Euc4 → ℝ) := by
      funext y; simp [EuclideanSpace.proj]; ring
    have hfd : HasFDerivAt (fun y : Euc4 ↦ ((-y 0) • witnessVec3Basis0) i)
        ((-witnessVec3Basis0 i) • EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0) x := by
      rw [hfun]
      exact (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).hasFDerivAt.const_smul _
    rw [hfd.fderiv]
    simp [EuclideanSpace.proj]
  have hB : minkowskiMagneticField (fun y ↦ (-y 0) • witnessVec3Basis0) x = 0 := by
    have hzero (j : Fin 3) (k : Fin 3) :
        fderiv ℝ (fun y : Euc4 ↦ ((-y 0) • witnessVec3Basis0) j) x (euc4Basis k.succ) = 0 := by
      have hfun : (fun y : Euc4 ↦ ((-y 0) • witnessVec3Basis0) j) =
          (-witnessVec3Basis0 j) • (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0 : Euc4 → ℝ) := by
        funext y; simp [EuclideanSpace.proj]; ring
      have hfd : HasFDerivAt (fun y : Euc4 ↦ ((-y 0) • witnessVec3Basis0) j)
          ((-witnessVec3Basis0 j) • EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0) x := by
        rw [hfun]
        exact (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0).hasFDerivAt.const_smul _
      rw [hfd.fderiv]
      fin_cases k <;> simp [EuclideanSpace.proj]
    ext j
    fin_cases j
    · change minkowskiMagneticField (fun y ↦ (-y 0) • witnessVec3Basis0) x 0 = 0
      rw [minkowskiMagneticField_apply_zero,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        hzero 2 1, hzero 1 2, sub_self]
    · change minkowskiMagneticField (fun y ↦ (-y 0) • witnessVec3Basis0) x 1 = 0
      rw [minkowskiMagneticField_apply_one,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        hzero 0 2, hzero 2 0, sub_self]
    · change minkowskiMagneticField (fun y ↦ (-y 0) • witnessVec3Basis0) x 2 = 0
      rw [minkowskiMagneticField_apply_two,
        show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        hzero 1 0, hzero 0 1, sub_self]
  rw [hE, hB, inner_zero_right, add_zero]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    spatialVec_apply, witnessVec3Basis0_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl, div_one]
  norm_num

private theorem witness_christoffel_zero (x : Euc4) :
    christoffelMap (Module.finBasis ℝ Euc4)
      (minkowski13Metric4.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x).baseSet)) x = 0 := by
  ext w u
  let W : Π y : Euc4, TangentSpace 𝓘(ℝ, Euc4) y := fun _ ↦ w
  have hsym := covariantDerivative_symm_apply_symm (I := 𝓘(ℝ, Euc4)) (Module.finBasis ℝ Euc4)
    (minkowski13Metric4.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x).baseSet))
    (FiberBundle.mem_baseSet_trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x) w u
  have hsym_eq (y z : Euc4) :
      (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x).symm y z = z := by
    have hy : y ∈ (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x).baseSet := by
      simp [TangentBundle.trivializationAt_baseSet]
    rw [← (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x).symmL_apply (R := ℝ) hy,
      TangentBundle.symmL_model_space]
    rfl
  have hsym' : christoffelMap (Module.finBasis ℝ Euc4)
      (minkowski13Metric4.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) x).baseSet)) x w u =
      minkowski13Metric4.leviCivitaConnection W x u := by
    have h1 := hsym.symm
    simp only [hsym_eq] at h1
    exact h1
  rw [hsym', leviCivitaConnection_minkowski13_eq_fderiv (differentiableAt_const w) u,
    fderiv_const_apply]
  rfl

/-- Unconditional nontrivial electromagnetic worldline witness on flat 4D Minkowski spacetime:
hyperbolic motion `γ(τ) = (sinh τ, cosh τ, 0, 0)` with `m = c = q = 1`, potential `A = -x⁰ dx¹`,
time-translation Killing generator `X = ∂₀`, and compensating function `χ(x) = -x¹` satisfies
`IsSpacetimeEMSymmetry` and `IsWorldlineLorentzTrajectory`, has strictly constant gauge-invariant
charge `C_X ≡ 0`, and has non-constant gauge-dependent canonical pairing `P(X)(0) ≠ P(X)(1)`. -/
theorem exists_covariantNoether_em_witness :
    ∃ (A : SmoothForm 𝓘(ℝ, Euc4) Euc4 ℝ 1)
      (X : Cₛ^∞⟮𝓘(ℝ, Euc4); Euc4, (TangentSpace 𝓘(ℝ, Euc4) : Euc4 → Type _)⟯)
      (χ : C^∞⟮𝓘(ℝ, Euc4), Euc4; ℝ⟯) (γ : ℝ → Euc4),
      IsSpacetimeEMSymmetry minkowski13Metric4 A X χ ∧
        IsWorldlineLorentzTrajectory minkowski13Metric4 A 1 1 1 γ Set.univ ∧
        (∀ τ : ℝ, covariantCharge minkowski13Metric4 A 1 1 γ X χ τ = 0) ∧
        canonicalPairing minkowski13Metric4 A 1 1 γ X 0 ≠
          canonicalPairing minkowski13Metric4 A 1 1 γ X 1 := by
  refine ⟨witnessPotentialA, minkowskiTranslationField (euc4Basis 0), witnessChi, witnessGamma,
    ?_, ?_, ?_, ?_⟩
  · -- 1. `IsSpacetimeEMSymmetry`
    rw [isSpacetimeEMSymmetry_iff]
    refine ⟨isKillingField_minkowskiTranslationField (euc4Basis 0), ?_⟩
    rw [isGaugeCovariantEMSymmetry_iff]
    apply Subtype.ext
    funext x; ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, SmoothForm.lieDeriv_eq_interior_mextDeriv_add, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.interior_apply]
    -- First term: `i_{∂₀}(dA)(v) = F(e₀, v) = -v 1`
    have h1 : (mextDerivₗ 𝓘(ℝ, Euc4) 1 witnessPotentialA).1 x
        (Matrix.vecCons (minkowskiTranslationField (euc4Basis 0) x) ![v 0]) =
        -((NormedSpace.fromTangentSpace x (v 0)) 1) := by
      have hvec : (Matrix.vecCons (minkowskiTranslationField (euc4Basis 0) x) ![v 0] :
          Fin 2 → TangentSpace 𝓘(ℝ, Euc4) x) =
          ![(NormedSpace.fromTangentSpace x).symm (euc4Basis 0), v 0] := by
        ext i; fin_cases i <;> rfl
      have hev := witness_mextDeriv_eval₂ x (euc4Basis 0) (NormedSpace.fromTangentSpace x (v 0))
      rw [euc4Basis_apply 0 0, euc4Basis_apply 0 1] at hev
      norm_num at hev
      rw [hvec, ← SmoothBundleForm.eval₂_apply]
      exact hev
    -- Second term: `d(i_{∂₀} A)(v) = 0` since `A(∂₀) = 0`
    have h2 : (mextDerivₗ 𝓘(ℝ, Euc4) 0
        (witnessPotentialA.interior (minkowskiTranslationField (euc4Basis 0)))).1 x ![v 0] =
        0 := by
      have hzero : (witnessPotentialA.interior (minkowskiTranslationField (euc4Basis 0)) :
          RoughForm 𝓘(ℝ, Euc4) Euc4 ℝ 0) =
          RoughForm.ofFunction 𝓘(ℝ, Euc4) (fun _ : Euc4 ↦ (0 : ℝ)) := by
        funext y; ext w
        rw [SmoothForm.interior_apply, RoughForm.ofFunction_apply]
        have hw : (Matrix.vecCons (minkowskiTranslationField (euc4Basis 0) y) w :
            Fin 1 → TangentSpace 𝓘(ℝ, Euc4) y) =
            ![minkowskiTranslationField (euc4Basis 0) y] := by
          ext i; fin_cases i; rfl
        rw [hw, witnessPotentialA_apply, minkowskiTranslationField_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        simp
      rw [mextDerivₗ_apply, hzero, mextDeriv_ofFunction_apply]
      change mfderiv 𝓘(ℝ, Euc4) 𝓘(ℝ) (fun _ : Euc4 ↦ (0 : ℝ)) x (v 0) = 0
      rw [mfderiv_const]; rfl
    -- RHS: `dχ(v) = -v 1`
    have hrhs : (mextDerivₗ 𝓘(ℝ, Euc4) 0 (SmoothForm.ofFunction witnessChi)).1 x ![v 0] =
        -((NormedSpace.fromTangentSpace x (v 0)) 1) := by
      rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
        mfderiv_eq_fderiv]
      have hfd : HasFDerivAt (witnessChi : Euc4 → ℝ)
          (-(EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1)) x :=
        (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1).hasFDerivAt.neg
      rw [hfd.fderiv]
      rfl
    rw [h1, h2, hrhs, add_zero]
  · -- 2. `IsWorldlineLorentzTrajectory`
    rw [isWorldlineLorentzTrajectory_def]
    have hcont : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Euc4) 2 witnessGamma Set.univ :=
      contDiff_witnessGamma.contMDiff.contMDiffOn
    have hvel (τ : ℝ) : curveVelocity 𝓘(ℝ, Euc4) witnessGamma τ =
        (NormedSpace.fromTangentSpace (witnessGamma τ)).symm
          (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1) := by
      rw [curveVelocity_eq_deriv, (hasDerivAt_witnessGamma τ).deriv]; rfl
    refine ⟨isOpen_univ, hcont, ?_, ?_⟩
    · rw [isProperTimeParam_def]
      refine ⟨by norm_num, hcont.mdifferentiableOn (by norm_num), fun τ _ ↦ ?_⟩
      rw [hvel τ, minkowski13Metric4_apply, ContinuousLinearEquiv.apply_symm_apply,
        minkowski13BilinCLM_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc4Basis_apply]
      norm_num
      have hch := Real.cosh_sq_sub_sinh_sq τ
      linarith
    · intro τ _ Y
      have hacc : acceleration minkowski13Metric4.leviCivitaConnection witnessGamma τ =
          (NormedSpace.fromTangentSpace (witnessGamma τ)).symm (witnessGamma τ) := by
        rw [← accelerationWithin_univ,
          accelerationWithin_eq_symmL minkowski13Metric4.leviCivitaConnection witnessGamma
            uniqueDiffOn_univ hcont (mem_univ τ)
            (FiberBundle.mem_baseSet_trivializationAt Euc4 (TangentSpace 𝓘(ℝ, Euc4)) _)]
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, derivWithin_univ,
          witness_christoffel_zero, zero_apply, add_zero,
          TangentBundle.symmL_model_space, (hasDerivAt_deriv_witnessGamma τ).deriv]
        rfl
      rw [hacc, hvel τ, minkowski13Metric4_apply, ContinuousLinearEquiv.apply_symm_apply,
        minkowski13BilinCLM_apply, one_mul, one_mul]
      have hF := witness_mextDeriv_eval₂ (witnessGamma τ)
        (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1)
        (NormedSpace.fromTangentSpace (witnessGamma τ) Y)
      have hF' : (mextDerivₗ 𝓘(ℝ, Euc4) 1 witnessPotentialA).eval₂ (witnessGamma τ)
          ((NormedSpace.fromTangentSpace (witnessGamma τ)).symm
            (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1)) Y =
          -((Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1) 0 *
            (NormedSpace.fromTangentSpace (witnessGamma τ) Y) 1) +
            (NormedSpace.fromTangentSpace (witnessGamma τ) Y) 0 *
              (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1) 1 := hF
      rw [hF']
      simp only [witnessGamma_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc4Basis_apply]
      norm_num; ring
  · -- 3. `covariantCharge ≡ 0`
    intro τ
    have hvel : curveVelocity 𝓘(ℝ, Euc4) witnessGamma τ =
        (NormedSpace.fromTangentSpace (witnessGamma τ)).symm
          (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1) := by
      rw [curveVelocity_eq_deriv, (hasDerivAt_witnessGamma τ).deriv]; rfl
    rw [covariantCharge_eq, hvel, minkowski13Metric4_apply, minkowskiTranslationField_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      minkowski13BilinCLM_apply, witnessPotentialA_apply, ContinuousLinearEquiv.apply_symm_apply]
    change -1 * _ + 1 * _ - 1 * (-witnessGamma τ 1) = 0
    simp only [witnessGamma_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc4Basis_apply]
    norm_num
  · -- 4. `canonicalPairing` at `τ = 0` vs `τ = 1` is non-constant: `-1 ≠ -cosh 1`
    have hval (τ : ℝ) : canonicalPairing minkowski13Metric4 witnessPotentialA 1 1
        witnessGamma (minkowskiTranslationField (euc4Basis 0)) τ = -Real.cosh τ := by
      have hvel : curveVelocity 𝓘(ℝ, Euc4) witnessGamma τ =
          (NormedSpace.fromTangentSpace (witnessGamma τ)).symm
            (Real.cosh τ • euc4Basis 0 + Real.sinh τ • euc4Basis 1) := by
        rw [curveVelocity_eq_deriv, (hasDerivAt_witnessGamma τ).deriv]; rfl
      rw [canonicalPairing_apply, hvel, minkowski13Metric4_apply, minkowskiTranslationField_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        minkowski13BilinCLM_apply, witnessPotentialA_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc4Basis_apply]
      norm_num
    rw [hval 0, hval 1, Real.cosh_zero]
    have hgt : (1 : ℝ) < Real.cosh 1 := by
      have hlt := Real.one_lt_cosh.mpr (by norm_num : (1 : ℝ) ≠ 0)
      exact hlt
    linarith

end EMWitness

end Papers.arxiv_2610_38128

end
