module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2606_03983.AxisSmoothness
public import Papers.arxiv_2606_03983.Asymptotics
public import Papers.arxiv_2606_03983.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.Prod
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Riemannian Connection, Curvature, Hessian, and Laplacian of Cylindrical Metrics

This module formalizes Sections 3.2–3.3 of Miguel Pino Carmona, *Cylindrical generalized Ricci
solitons in three dimensions* (`arXiv:2606.03983`), together with local-Riemannian-isometry
transfer to the globally smooth Cartesian extension `cartCylMetric` (`AxisSmoothness.lean`) and
the explicit solitons `SolitonManifold` (`Completeness.lean`, `Asymptotics.lean`).

## Main results

1. **Diagonal cylindrical model manifold (`DiagModelManifold`)**: For globally smooth, positive
   profiles `Φ, Ψ : ℝ → ℝ`, `diagModelMetric` defines the metric `dt² + Φ(t)² dθ² + Ψ(t)² dz²`
   on `ℝ × ℝ × ℝ`. Using the Koszul formula on commuting constant coordinate vector fields, we
   compute all 9 Levi-Civita connection values (`\eqref{eq:christoffel}`), the Riemann curvature
   tensor, the Ricci tensor (`\eqref{eq:riccidoublywarped}`), coordinate-plane sectional
   curvatures, scalar curvature (`= cylScalarCurvature Φ Ψ t`), and for radial `f(t)` the
   Riemannian gradient, Hessian (`\eqref{eq:Hessianf}`), and Laplace–Beltrami operator
   (`= f'' + (Φ'/Φ + Ψ'/Ψ) f'`, with negated form matching `\eqref{eq:conservationlawreduced}`).
2. **Smooth local cutoff and local-isometry transfer**: Given `φ, ψ` positive at `t₀`, a
   `Real.smoothTransition` cutoff produces globally positive smooth `Φ, Ψ` agreeing with `φ, ψ`
   near `t₀`. Pulling back `cartCylMetric` along `cylToCart` on an open slab around `(t₀, θ₀, z₀)`
   (`0 < t₀`) yields a `TauCeti.IsLocalRiemannianIsometry`, transferring `ricciTensor`,
   `sectionalCurvature`, `scalarCurvature`, `mgradient`, `hessian`, and `laplaceBeltrami` onto
   `WithMetric (cartCylMetric φ ψ ...)`.
3. **Specialization to `SolitonManifold hk hC` and `z`-axis continuity**: Pointwise formulas for
   off-axis `ricciTensor`, `hessian`, `laplaceBeltrami`, and `scalarCurvature`, and continuity of
   scalar curvature across the `z`-axis giving
   `scalarCurvature (toWithMetric _ (0, 0, z)) = scalarCurvatureAtZero k C` (`Remark 5.3`).
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace Topology VectorField
open scoped ContDiff InnerProductSpace Laplacian Manifold Matrix TauCeti

noncomputable section

namespace Papers.arxiv_2606_03983

/-! ### Part 1: Diagonal Cylindrical Model Manifold on `ℝ³` -/

private def tL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def thetaL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Bilinear form `u₁ v₁ + Φ(t)² u₂ v₂ + Ψ(t)² u₃ v₃` on `ℝ × ℝ × ℝ`. -/
def diagModelBilin (Φ Ψ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  tL.smulRight tL + (Φ p.1 ^ 2) • thetaL.smulRight thetaL +
    (Ψ p.1 ^ 2) • zL.smulRight zL

@[simp]
theorem diagModelBilin_apply (Φ Ψ : ℝ → ℝ) (p v w : ℝ × ℝ × ℝ) :
    diagModelBilin Φ Ψ p v w =
      v.1 * w.1 + Φ p.1 ^ 2 * v.2.1 * w.2.1 + Ψ p.1 ^ 2 * v.2.2 * w.2.2 := by
  simp [diagModelBilin, tL, thetaL, zL]
  ring

theorem contDiff_diagModelBilin {Φ Ψ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (diagModelBilin Φ Ψ) := by
  unfold diagModelBilin
  have hΦ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ ↦ Φ p.1 ^ 2 :=
    (hΦ.comp contDiff_fst).pow 2
  have hΨ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ ↦ Ψ p.1 ^ 2 :=
    (hΨ.comp contDiff_fst).pow 2
  exact (contDiff_const.add (hΦ2.smul contDiff_const)).add (hΨ2.smul contDiff_const)

theorem isCoercive_diagModelBilin {Φ Ψ : ℝ → ℝ}
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) (p : ℝ × ℝ × ℝ) :
    IsCoercive (diagModelBilin Φ Ψ p) := by
  set c₁ := min 1 (Φ p.1 ^ 2)
  set c := min c₁ (Ψ p.1 ^ 2)
  have hc₁ : 0 < c₁ := lt_min zero_lt_one (sq_pos_of_pos (hΦ_pos p.1))
  have hc : 0 < c := lt_min hc₁ (sq_pos_of_pos (hΨ_pos p.1))
  refine ⟨c, hc, fun v ↦ ?_⟩
  rw [diagModelBilin_apply]
  have hnorm_sq : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by
    simpa only [sq] using Prod.norm_mul_self_le_sq_add_sq_add_sq v
  have hc_le_1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_Φ : c ≤ Φ p.1 ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_Ψ : c ≤ Ψ p.1 ^ 2 := min_le_right _ _
  nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]

/-- Smooth diagonal cylindrical Riemannian metric `dt² + Φ(t)² dθ² + Ψ(t)² dz²` on `ℝ × ℝ × ℝ`. -/
def diagModelMetric {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  TauCeti.coerciveRiemannianMetric (diagModelBilin Φ Ψ) (contDiff_diagModelBilin hΦ hΨ)
    (fun p v w ↦ by rw [diagModelBilin_apply, diagModelBilin_apply]; ring)
    (isCoercive_diagModelBilin hΦ_pos hΨ_pos)

/-- The model cylindrical Riemannian manifold `(ℝ × ℝ × ℝ, diagModelMetric ...)`. -/
abbrev DiagModelManifold {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) :=
  TauCeti.WithMetric (diagModelMetric hΦ hΨ hΦ_pos hΨ_pos)

@[simp]
lemma diagModel_inner {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t)
    (p : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    inner ℝ v w =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).1 +
        Φ p.ofWithMetric.1 ^ 2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.1 +
        Ψ p.ofWithMetric.1 ^ 2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w).2.2 := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact (TauCeti.coerciveRiemannianMetric_inner (diagModelBilin Φ Ψ)
    (contDiff_diagModelBilin hΦ hΨ)
    (fun p v w ↦ by rw [diagModelBilin_apply, diagModelBilin_apply]; ring)
    (isCoercive_diagModelBilin hΦ_pos hΨ_pos) p.ofWithMetric _ _).trans
    (diagModelBilin_apply Φ Ψ p.ofWithMetric _ _)

local instance instT2SpaceWithMetricR3
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)} :
    T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

section ModelCurvature

variable {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t)

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)
local notation "M" => DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos

/-- Constant coordinate vector field with model-space value `v` on `DiagModelManifold`. -/
def constField (v : P) (p : M) : TangentSpace J p :=
  (tangentSpaceCastModel J p).symm v

@[simp]
theorem constField_apply (v : P) (p : M) :
    constField hΦ hΨ hΦ_pos hΨ_pos v p = (tangentSpaceCastModel J p).symm v := by
  rw [constField]

private lemma contMDiff_constField (v : P) :
    ContMDiff J 𝓘(ℝ, P).tangent ∞
      (fun q : M ↦ (⟨q, constField hΦ hΨ hΦ_pos hΨ_pos v q⟩ : TangentBundle J M)) := by
  intro q
  rw [Bundle.contMDiffAt_section_iff]
  have heq : ∀ y : M,
      (trivializationAt P (TangentSpace J) q
        ⟨y, constField hΦ hΨ hΦ_pos hΨ_pos v y⟩).2 = v := by
    intro y
    rw [TauCeti.WithMetric.trivializationAt_apply_snd, TangentBundle.trivializationAt_apply]
    simp [constField, chartAt_self_eq, fderivWithin_univ]
    rfl
  exact (contMDiffAt_const (c := v)).congr_of_eventuallyEq (Eventually.of_forall heq)

private lemma mdifferentiableAt_constField (v : P) (p : M) :
    MDifferentiableAt J 𝓘(ℝ, P).tangent
      (fun q : M ↦ (⟨q, constField hΦ hΨ hΦ_pos hΨ_pos v q⟩ : TangentBundle J M)) p :=
  (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos v p).mdifferentiableAt (by simp)

private lemma mlieBracket_constField (u v : P) (p : M) :
    mlieBracket J (constField hΦ hΨ hΦ_pos hΨ_pos u)
      (constField hΦ hΨ hΦ_pos hΨ_pos v) p = 0 := by
  let _ : IsManifold J (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  symm
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt (I := J) (x := p)
    (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos u p)
    (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos v p) ?_
  have hzero : ∀ (w : P),
      (fun y : M ↦ mvfderiv J (extChartAt J p) y (constField hΦ hΨ hΦ_pos hΨ_pos w y)) =
        fun _ ↦ w := fun w ↦ by
    funext y
    rw [show (⇑(extChartAt J p) : M → P) =
        (⇑(extChartAt J p.ofWithMetric)) ∘ TauCeti.WithMetric.ofWithMetric from
      funext (TauCeti.WithMetric.extChartAt_apply p)]
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have hid : (⇑(extChartAt J p.ofWithMetric) : P → P) = id := by
      ext1 x; simp
    rw [hid, mvfderiv_eq_fderiv, fderiv_id]
    rfl
  rw [hzero v, hzero u]
  simp only [mvfderiv_const, zero_apply, map_zero, sub_self]

private lemma mvfderiv_radial_apply {g : ℝ → ℝ} {p : M}
    (hg : DifferentiableAt ℝ g p.ofWithMetric.1) (w : P) :
    mvfderiv J (fun q : M ↦ g q.ofWithMetric.1) p (constField hΦ hΨ hΦ_pos hΨ_pos w p) =
      deriv g p.ofWithMetric.1 * w.1 := by
  have hcomp := TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply (I := J)
    (g := diagModelMetric hΦ hΨ hΦ_pos hΨ_pos) (fun q : P ↦ g q.1) p
    (constField hΦ hΨ hΦ_pos hΨ_pos w p)
  change mvfderiv J ((fun q : P ↦ g q.1) ∘ TauCeti.WithMetric.ofWithMetric) p
      (constField hΦ hΨ hΦ_pos hΨ_pos w p) = _
  rw [hcomp, TauCeti.WithMetric.mfderiv_ofWithMetric_apply, mvfderiv_eq_fderiv]
  have hderiv : HasFDerivAt (fun q : P ↦ g q.1) (deriv g p.ofWithMetric.1 • tL) p.ofWithMetric :=
    hg.hasDerivAt.comp_hasFDerivAt p.ofWithMetric hasFDerivAt_fst
  rw [hderiv.fderiv]
  change (deriv g p.ofWithMetric.1 • tL) w = deriv g p.ofWithMetric.1 * w.1
  simp [tL]

private lemma mvfderiv_inner_constField (u v w : P) (p : M) :
    mvfderiv J (fun q : M ↦ inner ℝ (constField hΦ hΨ hΦ_pos hΨ_pos u q)
        (constField hΦ hΨ hΦ_pos hΨ_pos v q)) p
        (constField hΦ hΨ hΦ_pos hΨ_pos w p) =
      2 * Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * w.1 * u.2.1 * v.2.1 +
        2 * Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * w.1 * u.2.2 * v.2.2 := by
  have heq : (fun q : M ↦ inner ℝ (constField hΦ hΨ hΦ_pos hΨ_pos u q)
        (constField hΦ hΨ hΦ_pos hΨ_pos v q)) =
      fun q : M ↦ u.1 * v.1 + Φ q.ofWithMetric.1 ^ 2 * u.2.1 * v.2.1 +
        Ψ q.ofWithMetric.1 ^ 2 * u.2.2 * v.2.2 := by
    funext q; simp
  rw [heq]
  have hΦd : DifferentiableAt ℝ Φ p.ofWithMetric.1 :=
    (hΦ.differentiable (by simp)) p.ofWithMetric.1
  have hΨd : DifferentiableAt ℝ Ψ p.ofWithMetric.1 :=
    (hΨ.differentiable (by simp)) p.ofWithMetric.1
  let g : ℝ → ℝ := fun t ↦ u.1 * v.1 + Φ t ^ 2 * u.2.1 * v.2.1 + Ψ t ^ 2 * u.2.2 * v.2.2
  have hg : HasDerivAt g
      (2 * Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * u.2.1 * v.2.1 +
        2 * Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * u.2.2 * v.2.2) p.ofWithMetric.1 := by
    have h1 := ((hΦd.hasDerivAt.pow 2).mul_const u.2.1).mul_const v.2.1
    have h2 := ((hΨd.hasDerivAt.pow 2).mul_const u.2.2).mul_const v.2.2
    have h3 := (h1.const_add (u.1 * v.1)).add h2
    refine h3.congr_deriv ?_
    ring
  have heq2 : (fun q : M ↦ u.1 * v.1 + Φ q.ofWithMetric.1 ^ 2 * u.2.1 * v.2.1 +
      Ψ q.ofWithMetric.1 ^ 2 * u.2.2 * v.2.2) = fun q : M ↦ g q.ofWithMetric.1 := rfl
  rw [heq2, mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos hg.differentiableAt w, hg.deriv]
  ring

/-- Levi-Civita covariant derivative of constant coordinate vector fields on `DiagModelManifold`
(`\eqref{eq:christoffel}`). -/
theorem leviCivitaConnection_constField (p : M) (u v : P) :
    tangentSpaceCastModel J p
      (leviCivitaConnection J M (constField hΦ hΨ hΦ_pos hΨ_pos v) p
        (constField hΦ hΨ hΦ_pos hΨ_pos u p)) =
      (-Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * u.2.1 * v.2.1 -
          Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * u.2.2 * v.2.2,
        (deriv Φ p.ofWithMetric.1 / Φ p.ofWithMetric.1) * (u.1 * v.2.1 + v.1 * u.2.1),
        (deriv Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) * (u.1 * v.2.2 + v.1 * u.2.2)) := by
  let a : P :=
    (-Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * u.2.1 * v.2.1 -
        Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * u.2.2 * v.2.2,
      (deriv Φ p.ofWithMetric.1 / Φ p.ofWithMetric.1) * (u.1 * v.2.1 + v.1 * u.2.1),
      (deriv Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) * (u.1 * v.2.2 + v.1 * u.2.2))
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  have heq : leviCivitaConnection J M (constField hΦ hΨ hΦ_pos hΨ_pos v) p
        (constField hΦ hΨ hΦ_pos hΨ_pos u p) =
      constField hΦ hΨ hΦ_pos hΨ_pos a p := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨w, rfl⟩ := (tangentSpaceCastModel J p).symm.surjective w
    change inner ℝ _ (constField hΦ hΨ hΦ_pos hΨ_pos w p) =
      inner ℝ (constField hΦ hΨ hΦ_pos hΨ_pos a p) (constField hΦ hΨ hΦ_pos hΨ_pos w p)
    have h := two_inner_leviCivitaConnection_eq_koszul (I := J)
      (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos u p)
      (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos v p)
      (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos w p)
    rw [TauCeti.Manifold.koszul_apply] at h
    rw [mlieBracket_constField, mlieBracket_constField, mlieBracket_constField] at h
    simp only [inner_zero_left, sub_zero, add_zero, mvfderiv_inner_constField] at h
    have hmul : 2 * inner ℝ (leviCivitaConnection J M (constField hΦ hΨ hΦ_pos hΨ_pos v) p
          (constField hΦ hΨ hΦ_pos hΨ_pos u p)) (constField hΦ hΨ hΦ_pos hΨ_pos w p) =
        2 * inner ℝ (constField hΦ hΨ hΦ_pos hΨ_pos a p)
          (constField hΦ hΨ hΦ_pos hΨ_pos w p) := by
      rw [h, diagModel_inner]
      simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply, a]
      field_simp [hΦ_ne, hΨ_ne]
      ring
    linarith
  rw [heq, constField_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Orthonormal frame `(∂_t, Φ(t)⁻¹ ∂_θ, Ψ(t)⁻¹ ∂_z)` on `DiagModelManifold`. -/
def diagModelOrthonormalBasis (p : M) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace J p) :=
  let v : Fin 3 → TangentSpace J p :=
    ![constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p,
      constField hΦ hΨ hΦ_pos hΨ_pos (0, (Φ p.ofWithMetric.1)⁻¹, 0) p,
      constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, (Ψ p.ofWithMetric.1)⁻¹) p]
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  have hon : Orthonormal ℝ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [norm_eq_sqrt_real_inner]
      have hii : inner ℝ (v i) (v i) = 1 := by
        rw [diagModel_inner]
        fin_cases i <;> simp [v] <;> field_simp [hΦ_ne, hΨ_ne]
      rw [hii, Real.sqrt_one]
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [v, diagModel_inner]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    let u := tangentSpaceCastModel J p w
    have hw : w =
        u.1 • v 0 + (Φ p.ofWithMetric.1 * u.2.1) • v 1 +
          (Ψ p.ofWithMetric.1 * u.2.2) • v 2 := by
      apply (tangentSpaceCastModel J p).injective
      simp only [map_add, map_smul, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, constField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      ext <;> simp [u] <;> field_simp [hΦ_ne, hΨ_ne]
    rw [hw]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  OrthonormalBasis.mk hon hsp

@[simp]
theorem diagModelOrthonormalBasis_zero (p : M) :
    diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p 0 =
      constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p := by
  simp [diagModelOrthonormalBasis]

@[simp]
theorem diagModelOrthonormalBasis_one (p : M) :
    diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p 1 =
      constField hΦ hΨ hΦ_pos hΨ_pos (0, (Φ p.ofWithMetric.1)⁻¹, 0) p := by
  simp [diagModelOrthonormalBasis]

@[simp]
theorem diagModelOrthonormalBasis_two (p : M) :
    diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p 2 =
      constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, (Ψ p.ofWithMetric.1)⁻¹) p := by
  simp [diagModelOrthonormalBasis]

private lemma contMDiff_radial_fun {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff J 𝓘(ℝ) ∞ (fun q : M ↦ g q.ofWithMetric.1) :=
  ((hg.comp contDiff_fst).contMDiff).comp TauCeti.WithMetric.contMDiff_ofWithMetric

private lemma radial_constField_eq (g₁ g₂ g₃ : ℝ → ℝ) (q : M) :
    constField hΦ hΨ hΦ_pos hΨ_pos
        (g₁ q.ofWithMetric.1, g₂ q.ofWithMetric.1, g₃ q.ofWithMetric.1) q =
      g₁ q.ofWithMetric.1 • constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) q +
        g₂ q.ofWithMetric.1 • constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0) q +
        g₃ q.ofWithMetric.1 • constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1) q := by
  apply (tangentSpaceCastModel J q).injective
  simp only [map_add, map_smul, constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp

private lemma leviCivitaConnection_radial_constField {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hg₃ : ContDiff ℝ ∞ g₃)
    (p : M) (u : P) :
    tangentSpaceCastModel J p
      (leviCivitaConnection J M
        (fun q : M ↦ constField hΦ hΨ hΦ_pos hΨ_pos
          (g₁ q.ofWithMetric.1, g₂ q.ofWithMetric.1, g₃ q.ofWithMetric.1) q) p
        (constField hΦ hΨ hΦ_pos hΨ_pos u p)) =
      (deriv g₁ p.ofWithMetric.1 * u.1 -
          Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * u.2.1 * g₂ p.ofWithMetric.1 -
          Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * u.2.2 * g₃ p.ofWithMetric.1,
        deriv g₂ p.ofWithMetric.1 * u.1 +
          (deriv Φ p.ofWithMetric.1 / Φ p.ofWithMetric.1) *
            (u.1 * g₂ p.ofWithMetric.1 + g₁ p.ofWithMetric.1 * u.2.1),
        deriv g₃ p.ofWithMetric.1 * u.1 +
          (deriv Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) *
            (u.1 * g₃ p.ofWithMetric.1 + g₁ p.ofWithMetric.1 * u.2.2)) := by
  let f₁ : M → ℝ := fun q ↦ g₁ q.ofWithMetric.1
  let f₂ : M → ℝ := fun q ↦ g₂ q.ofWithMetric.1
  let f₃ : M → ℝ := fun q ↦ g₃ q.ofWithMetric.1
  let e₁ := constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0)
  let e₂ := constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0)
  let e₃ := constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1)
  have hf₁ : ContMDiff J 𝓘(ℝ) ∞ f₁ := contMDiff_radial_fun hΦ hΨ hΦ_pos hΨ_pos hg₁
  have hf₂ : ContMDiff J 𝓘(ℝ) ∞ f₂ := contMDiff_radial_fun hΦ hΨ hΦ_pos hΨ_pos hg₂
  have hf₃ : ContMDiff J 𝓘(ℝ) ∞ f₃ := contMDiff_radial_fun hΦ hΨ hΦ_pos hΨ_pos hg₃
  have hs₁ := hf₁.smul_section (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0))
  have hs₂ := hf₂.smul_section (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0))
  have hs₃ := hf₃.smul_section (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1))
  have heq :
      (fun q : M ↦ constField hΦ hΨ hΦ_pos hΨ_pos
        (g₁ q.ofWithMetric.1, g₂ q.ofWithMetric.1, g₃ q.ofWithMetric.1) q) =
      (f₁ • e₁ + f₂ • e₂) + f₃ • e₃ := by
    funext q; exact radial_constField_eq hΦ hΨ hΦ_pos hΨ_pos g₁ g₂ g₃ q
  have hcov := (leviCivitaConnection J M).isCovariantDerivativeOnUniv
  rw [heq,
    hcov.add ((hs₁.add_section hs₂).mdifferentiable (by simp) p)
      (hs₃.mdifferentiable (by simp) p),
    add_apply,
    hcov.add (hs₁.mdifferentiable (by simp) p) (hs₂.mdifferentiable (by simp) p),
    add_apply,
    hcov.leibniz (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos _ p)
      (hf₁.mdifferentiable (by simp) p),
    hcov.leibniz (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos _ p)
      (hf₂.mdifferentiable (by simp) p),
    hcov.leibniz (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos _ p)
      (hf₃.mdifferentiable (by simp) p)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    f₁, f₂, f₃]
  rw [mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hg₁.differentiable (by simp)) _),
    mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hg₂.differentiable (by simp)) _),
    mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hg₃.differentiable (by simp)) _),
    leviCivitaConnection_constField, leviCivitaConnection_constField,
    leviCivitaConnection_constField]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp <;> ring

private lemma iteratedDeriv_two_eq' (g : ℝ → ℝ) :
    deriv (deriv g) = iteratedDeriv 2 g := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Riemann curvature tensor evaluated on constant coordinate vector fields on
`DiagModelManifold`. -/
theorem diagModel_curvatureTensor_constField (p : M) (u v w : P) :
    tangentSpaceCastModel J p
      ((leviCivitaConnection J M).curvatureTensor p
        (constField hΦ hΨ hΦ_pos hΨ_pos u p)
        (constField hΦ hΨ hΦ_pos hΨ_pos v p)
        (constField hΦ hΨ hΦ_pos hΨ_pos w p)) =
      (-Φ p.ofWithMetric.1 * iteratedDeriv 2 Φ p.ofWithMetric.1 *
            (u.1 * v.2.1 - v.1 * u.2.1) * w.2.1 -
          Ψ p.ofWithMetric.1 * iteratedDeriv 2 Ψ p.ofWithMetric.1 *
            (u.1 * v.2.2 - v.1 * u.2.2) * w.2.2,
        (iteratedDeriv 2 Φ p.ofWithMetric.1 / Φ p.ofWithMetric.1) *
            (u.1 * v.2.1 - v.1 * u.2.1) * w.1 -
          (deriv Φ p.ofWithMetric.1 * Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 /
              Φ p.ofWithMetric.1) *
            (u.2.1 * v.2.2 - v.2.1 * u.2.2) * w.2.2,
        (iteratedDeriv 2 Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) *
            (u.1 * v.2.2 - v.1 * u.2.2) * w.1 +
          (Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 /
              Ψ p.ofWithMetric.1) *
            (u.2.1 * v.2.2 - v.2.1 * u.2.2) * w.2.1) := by
  have hdΦ : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.mp hΦ).2
  have hdΨ : ContDiff ℝ ∞ (deriv Ψ) := (contDiff_infty_iff_deriv.mp hΨ).2
  have hΦ_ne : ∀ t : ℝ, Φ t ≠ 0 := fun t ↦ (hΦ_pos t).ne'
  have hΨ_ne : ∀ t : ℝ, Ψ t ≠ 0 := fun t ↦ (hΨ_pos t).ne'
  let g₁ : P → ℝ → ℝ := fun a t ↦
    -Φ t * deriv Φ t * a.2.1 * w.2.1 - Ψ t * deriv Ψ t * a.2.2 * w.2.2
  let g₂ : P → ℝ → ℝ := fun a t ↦ (deriv Φ t / Φ t) * (a.1 * w.2.1 + w.1 * a.2.1)
  let g₃ : P → ℝ → ℝ := fun a t ↦ (deriv Ψ t / Ψ t) * (a.1 * w.2.2 + w.1 * a.2.2)
  have hg₁ : ∀ a, ContDiff ℝ ∞ (g₁ a) := fun a ↦
    (((hΦ.neg.mul hdΦ).mul contDiff_const).mul contDiff_const).sub
      (((hΨ.mul hdΨ).mul contDiff_const).mul contDiff_const)
  have hg₂ : ∀ a, ContDiff ℝ ∞ (g₂ a) := fun a ↦
    (hdΦ.div hΦ hΦ_ne).mul contDiff_const
  have hg₃ : ∀ a, ContDiff ℝ ∞ (g₃ a) := fun a ↦
    (hdΨ.div hΨ hΨ_ne).mul contDiff_const
  have hS : ∀ a : P,
      (fun q : M ↦ leviCivitaConnection J M (constField hΦ hΨ hΦ_pos hΨ_pos w) q
        (constField hΦ hΨ hΦ_pos hΨ_pos a q)) =
      fun q : M ↦ constField hΦ hΨ hΦ_pos hΨ_pos
        (g₁ a q.ofWithMetric.1, g₂ a q.ofWithMetric.1, g₃ a q.ofWithMetric.1) q := by
    intro a; funext q
    apply (tangentSpaceCastModel J q).injective
    rw [leviCivitaConnection_constField, constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hdg₁ : ∀ a t, deriv (g₁ a) t =
      -(deriv Φ t ^ 2 + Φ t * iteratedDeriv 2 Φ t) * a.2.1 * w.2.1 -
        (deriv Ψ t ^ 2 + Ψ t * iteratedDeriv 2 Ψ t) * a.2.2 * w.2.2 := by
    intro a t
    have hΦd := ((hΦ.differentiable (by simp)) t).hasDerivAt
    have hdΦd := ((hdΦ.differentiable (by simp)) t).hasDerivAt
    have hΨd := ((hΨ.differentiable (by simp)) t).hasDerivAt
    have hdΨd := ((hdΨ.differentiable (by simp)) t).hasDerivAt
    have h1 := (((hΦd.fun_neg).fun_mul hdΦd).mul_const a.2.1).mul_const w.2.1
    have h2 := ((hΨd.fun_mul hdΨd).mul_const a.2.2).mul_const w.2.2
    rw [(h1.fun_sub h2).deriv, ← iteratedDeriv_two_eq' Φ, ← iteratedDeriv_two_eq' Ψ]; ring
  have hdg₂ : ∀ a t, deriv (g₂ a) t =
      ((iteratedDeriv 2 Φ t * Φ t - deriv Φ t ^ 2) / Φ t ^ 2) *
        (a.1 * w.2.1 + w.1 * a.2.1) := by
    intro a t
    have hΦd := ((hΦ.differentiable (by simp)) t).hasDerivAt
    have hdΦd := ((hdΦ.differentiable (by simp)) t).hasDerivAt
    have h := (hdΦd.fun_div hΦd (hΦ_ne t)).mul_const (a.1 * w.2.1 + w.1 * a.2.1)
    rw [h.deriv, ← iteratedDeriv_two_eq']; ring
  have hdg₃ : ∀ a t, deriv (g₃ a) t =
      ((iteratedDeriv 2 Ψ t * Ψ t - deriv Ψ t ^ 2) / Ψ t ^ 2) *
        (a.1 * w.2.2 + w.1 * a.2.2) := by
    intro a t
    have hΨd := ((hΨ.differentiable (by simp)) t).hasDerivAt
    have hdΨd := ((hdΨ.differentiable (by simp)) t).hasDerivAt
    have h := (hdΨd.fun_div hΨd (hΨ_ne t)).mul_const (a.1 * w.2.2 + w.1 * a.2.2)
    rw [h.deriv, ← iteratedDeriv_two_eq']; ring
  rw [CovariantDerivative.curvatureTensor_apply _ p
      (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos u)
      (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos v)
      (contMDiff_constField hΦ hΨ hΦ_pos hΨ_pos w),
    CovariantDerivative.curvatureOperator_apply, mlieBracket_constField, map_zero, sub_zero,
    map_sub, hS v, hS u,
    leviCivitaConnection_radial_constField hΦ hΨ hΦ_pos hΨ_pos (hg₁ v) (hg₂ v) (hg₃ v) p u,
    leviCivitaConnection_radial_constField hΦ hΨ hΦ_pos hΨ_pos (hg₁ u) (hg₂ u) (hg₃ u) p v,
    hdg₁, hdg₁, hdg₂, hdg₂, hdg₃, hdg₃]
  dsimp only [g₁, g₂, g₃]; set t := p.ofWithMetric.1
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> field_simp [hΦ_ne t, hΨ_ne t] <;> ring

/-- **Ricci tensor of `DiagModelManifold` (`\eqref{eq:riccidoublywarped}`)**:
`Ric = -(φ''/φ + ψ''/ψ) dt ⊗ dt - φ (φ'' + φ' ψ'/ψ) dθ ⊗ dθ - ψ (ψ'' + φ' ψ'/φ) dz ⊗ dz`. -/
theorem diagModel_ricciTensor_eq (p : M) (u v : TangentSpace J p) :
    (leviCivitaConnection J M).ricciTensor p u v =
      -(iteratedDeriv 2 Φ p.ofWithMetric.1 / Φ p.ofWithMetric.1 +
          iteratedDeriv 2 Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) *
          (tangentSpaceCastModel J p u).1 * (tangentSpaceCastModel J p v).1 -
        Φ p.ofWithMetric.1 *
            (iteratedDeriv 2 Φ p.ofWithMetric.1 +
              deriv Φ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) *
            (tangentSpaceCastModel J p u).2.1 * (tangentSpaceCastModel J p v).2.1 -
        Ψ p.ofWithMetric.1 *
            (iteratedDeriv 2 Ψ p.ofWithMetric.1 +
              deriv Φ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 / Φ p.ofWithMetric.1) *
            (tangentSpaceCastModel J p u).2.2 * (tangentSpaceCastModel J p v).2.2 := by
  let b := diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p
  rw [CovariantDerivative.ricciTensor_eq_sum_inner _ p b u v, Fin.sum_univ_three]
  simp only [b, diagModelOrthonormalBasis_zero, diagModelOrthonormalBasis_one,
    diagModelOrthonormalBasis_two]
  let u' := tangentSpaceCastModel J p u
  let v' := tangentSpaceCastModel J p v
  have hu : u = constField hΦ hΨ hΦ_pos hΨ_pos u' p := by simp [u']
  have hv : v = constField hΦ hΨ hΦ_pos hΨ_pos v' p := by simp [v']
  conv_lhs => rw [hu, hv]
  rw [diagModel_inner, diagModel_inner, diagModel_inner,
    diagModel_curvatureTensor_constField, diagModel_curvatureTensor_constField,
    diagModel_curvatureTensor_constField]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  field_simp [hΦ_ne, hΨ_ne]; ring

private lemma secCurvTTheta_eq (φ : ℝ → ℝ) (t : ℝ) :
    secCurvTTheta φ t = -(iteratedDeriv 2 φ t) / φ t := rfl

private lemma secCurvTZ_eq (ψ : ℝ → ℝ) (t : ℝ) :
    secCurvTZ ψ t = -(iteratedDeriv 2 ψ t) / ψ t := rfl

private lemma secCurvThetaZ_eq (φ ψ : ℝ → ℝ) (t : ℝ) :
    secCurvThetaZ φ ψ t = -(deriv φ t * deriv ψ t) / (φ t * ψ t) := rfl

private lemma cylScalarCurvature_eq (φ ψ : ℝ → ℝ) (t : ℝ) :
    cylScalarCurvature φ ψ t = 2 * (secCurvTTheta φ t + secCurvTZ ψ t + secCurvThetaZ φ ψ t) :=
  rfl

/-- Radial-angular coordinate sectional curvature `K(∂_t, ∂_θ) = -Φ''(t) / Φ(t)` on
`DiagModelManifold`. -/
theorem diagModel_sectionalCurvature_t_theta (p : M) :
    (leviCivitaConnection J M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p
        (constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p)
        (constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0) p) =
      secCurvTTheta Φ p.ofWithMetric.1 := by
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    diagModel_inner, diagModel_curvatureTensor_constField, diagModel_inner, diagModel_inner,
    diagModel_inner]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  rw [secCurvTTheta_eq]; field_simp [hΦ_ne]; ring

/-- Radial-axial coordinate sectional curvature `K(∂_t, ∂_z) = -Ψ''(t) / Ψ(t)` on
`DiagModelManifold`. -/
theorem diagModel_sectionalCurvature_t_z (p : M) :
    (leviCivitaConnection J M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p
        (constField hΦ hΨ hΦ_pos hΨ_pos (1, 0, 0) p)
        (constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1) p) =
      secCurvTZ Ψ p.ofWithMetric.1 := by
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    diagModel_inner, diagModel_curvatureTensor_constField, diagModel_inner, diagModel_inner,
    diagModel_inner]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  rw [secCurvTZ_eq]; field_simp [hΨ_ne]; ring

/-- Angular-axial coordinate sectional curvature `K(∂_θ, ∂_z) = -Φ'(t) Ψ'(t) / (Φ(t) Ψ(t))` on
`DiagModelManifold`. -/
theorem diagModel_sectionalCurvature_theta_z (p : M) :
    (leviCivitaConnection J M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p
        (constField hΦ hΨ hΦ_pos hΨ_pos (0, 1, 0) p)
        (constField hΦ hΨ hΦ_pos hΨ_pos (0, 0, 1) p) =
      secCurvThetaZ Φ Ψ p.ofWithMetric.1 := by
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    diagModel_inner, diagModel_curvatureTensor_constField, diagModel_inner, diagModel_inner,
    diagModel_inner]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  rw [secCurvThetaZ_eq]; field_simp [hΦ_ne, hΨ_ne]; ring

/-- Scalar curvature of `DiagModelManifold` equals `cylScalarCurvature Φ Ψ p.ofWithMetric.1`. -/
theorem diagModel_scalarCurvature_eq (p : M) :
    (leviCivitaConnection J M).scalarCurvature p = cylScalarCurvature Φ Ψ p.ofWithMetric.1 := by
  let b := diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p
  rw [CovariantDerivative.scalarCurvature_eq_sum _ p b, Fin.sum_univ_three]
  simp only [b, diagModelOrthonormalBasis_zero, diagModelOrthonormalBasis_one,
    diagModelOrthonormalBasis_two, diagModel_ricciTensor_eq, constField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [cylScalarCurvature_eq, secCurvTTheta_eq, secCurvTZ_eq, secCurvThetaZ_eq]
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  field_simp [hΦ_ne, hΨ_ne]; ring

/-- Riemannian gradient of a radial smooth function `q ↦ f q.ofWithMetric.1` on
`DiagModelManifold`: `grad f = f'(t) ∂_t`. -/
theorem diagModel_mgradient_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : M) :
    TauCeti.Manifold.mgradient J (fun q : M ↦ f q.ofWithMetric.1) p =
      constField hΦ hΨ hΦ_pos hΨ_pos (deriv f p.ofWithMetric.1, 0, 0) p := by
  symm; rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
  let u := tangentSpaceCastModel J p v
  have hv : v = constField hΦ hΨ hΦ_pos hΨ_pos u p := by simp [u]
  rw [hv, mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hf.differentiable (by simp)) _),
    diagModel_inner]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]; ring

/-- Squared gradient norm `|∇f|_g² = (f'(t))²` for a radial smooth function on
`DiagModelManifold`. -/
theorem diagModel_norm_sq_mgradient_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : M) :
    ‖TauCeti.Manifold.mgradient J (fun q : M ↦ f q.ofWithMetric.1) p‖ ^ 2 =
      deriv f p.ofWithMetric.1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, diagModel_mgradient_radial hΦ hΨ hΦ_pos hΨ_pos hf p,
    diagModel_inner]
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply]; ring

/-- **Hessian of a radial function (`\eqref{eq:Hessianf}`) on `DiagModelManifold`**:
`Hess^g f = f'' dt ⊗ dt + Φ Φ' f' dθ ⊗ dθ + Ψ Ψ' f' dz ⊗ dz`. -/
theorem diagModel_hessian_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : M)
    (u v : TangentSpace J p) :
    TauCeti.Manifold.hessian J (fun q : M ↦ f q.ofWithMetric.1) p u v =
      iteratedDeriv 2 f p.ofWithMetric.1 *
          (tangentSpaceCastModel J p u).1 * (tangentSpaceCastModel J p v).1 +
        Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * deriv f p.ofWithMetric.1 *
          (tangentSpaceCastModel J p u).2.1 * (tangentSpaceCastModel J p v).2.1 +
        Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * deriv f p.ofWithMetric.1 *
          (tangentSpaceCastModel J p u).2.2 * (tangentSpaceCastModel J p v).2.2 := by
  let u' := tangentSpaceCastModel J p u; let v' := tangentSpaceCastModel J p v
  let U := constField hΦ hΨ hΦ_pos hΨ_pos u'; let V := constField hΦ hΨ hΦ_pos hΨ_pos v'
  have hu : u = U p := by simp [U, u']
  have hv : v = V p := by simp [V, v']
  have hf_md : ContMDiffAt J 𝓘(ℝ) 2 (fun q : M ↦ f q.ofWithMetric.1) p :=
    ((contMDiff_radial_fun hΦ hΨ hΦ_pos hΨ_pos hf).of_le (by simp)) p
  conv_lhs => rw [hu, hv]
  rw [TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub p hf_md U V
    (mdifferentiableAt_constField hΦ hΨ hΦ_pos hΨ_pos v' p)]
  have hmv : (fun q : M ↦ mvfderiv J (fun y : M ↦ f y.ofWithMetric.1) q (V q)) =
      fun q : M ↦ deriv f q.ofWithMetric.1 * v'.1 := funext fun q ↦
    mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hf.differentiable (by simp)) _) v'
  have hfst : mvfderiv J (fun q : M ↦ deriv f q.ofWithMetric.1 * v'.1) p (U p) =
      iteratedDeriv 2 f p.ofWithMetric.1 * u'.1 * v'.1 := by
    have hdf : ContDiff ℝ ∞ (fun t ↦ deriv f t * v'.1) :=
      ((contDiff_infty_iff_deriv.mp hf).2).mul contDiff_const
    rw [mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hdf.differentiable (by simp)) _) u',
      deriv_mul_const_field, ← iteratedDeriv_two_eq']; ring
  have hsnd : mvfderiv J (fun q : M ↦ f q.ofWithMetric.1) p
      (leviCivitaConnection J M V p (U p)) =
      deriv f p.ofWithMetric.1 *
        (-Φ p.ofWithMetric.1 * deriv Φ p.ofWithMetric.1 * u'.2.1 * v'.2.1 -
          Ψ p.ofWithMetric.1 * deriv Ψ p.ofWithMetric.1 * u'.2.2 * v'.2.2) := by
    let w := tangentSpaceCastModel J p (leviCivitaConnection J M V p (U p))
    have hcov_eq : leviCivitaConnection J M V p (U p) = constField hΦ hΨ hΦ_pos hΨ_pos w p := by
      simp [w]
    rw [hcov_eq, mvfderiv_radial_apply hΦ hΨ hΦ_pos hΨ_pos ((hf.differentiable (by simp)) _) w]
    simp only [w, U, V, leviCivitaConnection_constField]
  rw [hmv, hfst, hsnd]; ring

/-- **Laplace–Beltrami operator of a radial function (`\eqref{eq:conservationlawreduced}`) on
`DiagModelManifold`**:
`laplaceBeltrami J fM p = f'' + (Φ'/Φ + Ψ'/Ψ) f'` (so `-laplaceBeltrami` matches the analyst
Laplacian `Δ^g f`). -/
theorem diagModel_laplaceBeltrami_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : M) :
    TauCeti.Manifold.laplaceBeltrami J (fun q : M ↦ f q.ofWithMetric.1) p =
      iteratedDeriv 2 f p.ofWithMetric.1 +
        (deriv Φ p.ofWithMetric.1 / Φ p.ofWithMetric.1 +
          deriv Ψ p.ofWithMetric.1 / Ψ p.ofWithMetric.1) *
          deriv f p.ofWithMetric.1 := by
  let b := diagModelOrthonormalBasis hΦ hΨ hΦ_pos hΨ_pos p
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J (fun q : M ↦ f q.ofWithMetric.1) p b,
    Fin.sum_univ_three]
  simp only [b, diagModelOrthonormalBasis_zero, diagModelOrthonormalBasis_one,
    diagModelOrthonormalBasis_two, diagModel_hessian_radial hΦ hΨ hΦ_pos hΨ_pos hf,
    constField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hΦ_ne : Φ p.ofWithMetric.1 ≠ 0 := (hΦ_pos p.ofWithMetric.1).ne'
  have hΨ_ne : Ψ p.ofWithMetric.1 ≠ 0 := (hΨ_pos p.ofWithMetric.1).ne'
  field_simp [hΦ_ne, hΨ_ne]; ring

end ModelCurvature

/-! ### Part 3: Smooth Cutoff, Local-Isometry Transfer, and `SolitonManifold` Curvature -/

section CutoffAndTransfer

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)

/-- Given a smooth `φ : ℝ → ℝ` positive on `(0, ∞)` and `t₀ > 0`, construct a globally smooth
and strictly positive `Φ : ℝ → ℝ` agreeing with `φ` on `[t₀ / 2, ∞)`. -/
theorem exists_smooth_pos_cutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ_pos : ∀ t > 0, 0 < φ t) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t : ℝ, 0 < Φ t) ∧
      (∀ t : ℝ, t₀ / 2 ≤ t → Φ t = φ t) := by
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))
  let Φ : ℝ → ℝ := fun t ↦ (1 - χ t) + χ t * φ t
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨Φ, (contDiff_const.sub hχ).add (hχ.mul hφ), fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le (Real.smoothTransition.nonneg ((t - t₀ / 4) / (t₀ / 4))) with h0 | hpos
    · have hχ0 : χ t = 0 := h0.symm; simp [Φ, hχ0]
    · have harg_pos : 0 < (t - t₀ / 4) / (t₀ / 4) := by
        by_contra hle; push Not at hle
        have hzero : χ t = 0 := Real.smoothTransition.zero_of_nonpos hle
        dsimp only [χ] at hzero; linarith
      have ht_pos : 0 < t := by
        have : 0 < t - t₀ / 4 := (div_pos_iff_of_pos_right (by linarith)).mp harg_pos; linarith
      have h1mχ : 0 ≤ 1 - χ t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have hmul : 0 < χ t * φ t := mul_pos hpos (hφ_pos t ht_pos)
      dsimp only [Φ]; linarith
  · have hge : 1 ≤ (t - t₀ / 4) / (t₀ / 4) := by rw [one_le_div (by linarith)]; linarith
    have hχ1 : χ t = 1 := Real.smoothTransition.one_of_one_le hge; simp [Φ, hχ1]

private lemma cutoff_derivs_eq {Φ φ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hagree : ∀ s : ℝ, t / 2 ≤ s → Φ s = φ s) :
    Φ t = φ t ∧ deriv Φ t = deriv φ t ∧ iteratedDeriv 2 Φ t = iteratedDeriv 2 φ t := by
  have hev : Φ =ᶠ[𝓝 t] φ := by
    filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht)] with s (hs : t / 2 < s)
    exact hagree s hs.le
  exact ⟨hagree t (half_lt_self ht).le, hev.deriv_eq, hev.iteratedDeriv_eq 2⟩

private def cylToCartInv (p : P) : P →L[ℝ] P :=
  (Real.cos p.2.1 • tL + Real.sin p.2.1 • thetaL).prod
    ((((-Real.sin p.2.1 / p.1) • tL) + ((Real.cos p.2.1 / p.1) • thetaL)).prod zL)

private def cylToCartEquiv (p : P) (hp : p.1 ≠ 0) : P ≃L[ℝ] P where
  toLinearMap := (fderiv ℝ cylToCart p).toLinearMap
  invFun := cylToCartInv p
  left_inv v := by
    change cylToCartInv p (fderiv ℝ cylToCart p v) = v
    rw [fderiv_cylToCart_apply]
    have hsc : Real.cos p.2.1 ^ 2 + Real.sin p.2.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2.1
    ext <;> simp only [cylToCartInv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      smul_eq_mul, tL, thetaL, zL, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply]
    · linear_combination v.1 * hsc
    · field_simp [hp]; linear_combination p.1 * v.2.1 * hsc
  right_inv v := by
    change fderiv ℝ cylToCart p (cylToCartInv p v) = v
    rw [fderiv_cylToCart_apply]
    have hsc : Real.cos p.2.1 ^ 2 + Real.sin p.2.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2.1
    ext <;> simp only [cylToCartInv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      smul_eq_mul, tL, thetaL, zL, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply]
    · field_simp [hp]; linear_combination v.1 * hsc
    · field_simp [hp]; linear_combination v.2.1 * hsc
  continuous_toFun := (fderiv ℝ cylToCart p).continuous
  continuous_invFun := (cylToCartInv p).continuous

private theorem laplaceBeltrami_comp_of_isLocalRiemannianIsometry
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace P M₁] [IsManifold J 2 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J 1 P (fun x : M₁ ↦ TangentSpace J x)]
    [TopologicalSpace M₂] [ChartedSpace P M₂] [IsManifold J 2 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 P (fun y : M₂ ↦ TangentSpace J y)]
    {f : M₁ → M₂} (hf : TauCeti.IsLocalRiemannianIsometry J J f)
    {u : M₂ → ℝ} {x : M₁} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (f x)) :
    TauCeti.Manifold.laplaceBeltrami J (u ∘ f) x =
      TauCeti.Manifold.laplaceBeltrami J u (f x) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace J x)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J (u ∘ f) x b,
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian J u (f x) (b.map e)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply, he, hf.hessian_comp hu]

/-- Tangent map of `toWithMetric g ∘ cylToCart` in standard Cartesian coordinates. -/
theorem mfderiv_toWithMetric_comp_cylToCart_apply
    {g : ContMDiffRiemannianMetric J ∞ P (fun x : P ↦ TangentSpace J x)}
    (p v : P) :
    tangentSpaceCastModel J (TauCeti.WithMetric.toWithMetric g (cylToCart p))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) p v) =
      (v.1 * Real.cos p.2.1 - p.1 * Real.sin p.2.1 * v.2.1,
       v.1 * Real.sin p.2.1 + p.1 * Real.cos p.2.1 * v.2.1,
       v.2.2) := by
  have hmf := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (I := J) (g := g)
    (cylToCart p)).comp p (contMDiff_cylToCart.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hmf.mfderiv]; exact mfderiv_cylToCart_apply p v

private lemma mfderiv_ofWithMetric_toWithMetric_cylToCart
    {g : ContMDiffRiemannianMetric J ∞ P (fun x : P ↦ TangentSpace J x)}
    (p : P) (v : TangentSpace J p) :
    mfderiv J J TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric g (cylToCart p))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) p v) =
      mfderiv J J cylToCart p v := by
  have h := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (I := J) (g := g)
    (cylToCart p)).comp p (contMDiff_cylToCart.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply, h.mfderiv]; rfl

private lemma psi_pos_of_cond {φ ψ : ℝ → ℝ} (hcond : AxisMetricSmoothCond φ ψ) :
    ∀ t : ℝ, 0 < ψ t := hcond.2.2.2.2.2.2

private def cylSlabOpen {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) (t₀ : ℝ) :
    Opens (DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) :=
  ⟨{q : DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos | t₀ / 2 < q.ofWithMetric.1},
    isOpen_lt continuous_const (continuous_fst.comp TauCeti.WithMetric.continuous_ofWithMetric)⟩

private def cylSlabPt {Φ Ψ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    cylSlabOpen hΦ hΨ hΦ_pos hΨ_pos t :=
  ⟨TauCeti.WithMetric.toWithMetric _ (t, θ, z), half_lt_self ht⟩

private abbrev cylSlabMap {φ ψ Φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hcond : AxisMetricSmoothCond φ ψ) (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t)
    (t₀ : ℝ) (q : cylSlabOpen hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t₀) :
    TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) :=
  TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart q.1.ofWithMetric)

private lemma isLocalRiemannianIsometry_cylSlab_val {Φ Ψ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_pos : ∀ t, 0 < Φ t) (hΨ_pos : ∀ t, 0 < Ψ t) (t₀ : ℝ) :
    TauCeti.IsLocalRiemannianIsometry J J
      (Subtype.val : cylSlabOpen hΦ hΨ hΦ_pos hΨ_pos t₀ →
        DiagModelManifold hΦ hΨ hΦ_pos hΨ_pos) where
  contMDiff := contMDiff_subtype_val
  isInvertible_mfderiv x := ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x,
    (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [TauCeti.Manifold.inner_tangentSpace_open, TauCeti.Manifold.mfderiv_subtype_val x]; rfl

private lemma mfderiv_cylSlabMap_eq {φ ψ Φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hcond : AxisMetricSmoothCond φ ψ) (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t)
    (t₀ : ℝ) (q : cylSlabOpen hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t₀) :
    mfderiv J J (cylSlabMap hφ hψ hcond hΦ hΦ_pos t₀) q =
      ((mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘ cylToCart)
          q.1.ofWithMetric).comp
        (mfderiv J J TauCeti.WithMetric.ofWithMetric q.1)).comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := J) q).toContinuousLinearMap := by
  let gCart := cartCylMetric φ ψ hφ hψ hcond
  have hto : MDifferentiableAt J J (TauCeti.WithMetric.toWithMetric gCart ∘ cylToCart)
      q.1.ofWithMetric :=
    (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt.comp _
      (contMDiff_cylToCart.mdifferentiableAt (by simp))
  have hof : MDifferentiableAt J J
      ((TauCeti.WithMetric.toWithMetric gCart ∘ cylToCart) ∘ TauCeti.WithMetric.ofWithMetric)
      q.1 :=
    hto.comp q.1 (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric q.1).mdifferentiableAt
  change mfderiv J J
      (((TauCeti.WithMetric.toWithMetric gCart ∘ cylToCart) ∘
        TauCeti.WithMetric.ofWithMetric) ∘ Subtype.val) q = _
  rw [mfderiv_comp q hof (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.WithMetric.mfderiv_comp_ofWithMetric, TauCeti.Manifold.mfderiv_subtype_val q]

private lemma isLocalRiemannianIsometry_cylSlabMap {φ ψ Φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hagree : ∀ t : ℝ, t₀ / 2 ≤ t → Φ t = φ t) :
    TauCeti.IsLocalRiemannianIsometry J J (cylSlabMap hφ hψ hcond hΦ hΦ_pos t₀) := by
  let gCart := cartCylMetric φ ψ hφ hψ hcond
  refine ⟨?_, fun q ↦ ?_, fun q v w ↦ ?_⟩
  · exact (TauCeti.WithMetric.contMDiff_toWithMetric.comp contMDiff_cylToCart).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp contMDiff_subtype_val)
  · have hq_pos : 0 < q.1.ofWithMetric.1 := by have : t₀ / 2 < q.1.ofWithMetric.1 := q.2; linarith
    have hinv_cyl : (mfderiv J J cylToCart q.1.ofWithMetric).IsInvertible :=
      ⟨cylToCartEquiv q.1.ofWithMetric hq_pos.ne', by ext1 x; rw [mfderiv_eq_fderiv]; rfl⟩
    have hinv_to : (mfderiv J J (TauCeti.WithMetric.toWithMetric gCart)
        (cylToCart q.1.ofWithMetric)).IsInvertible := by
      rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨.refl ℝ _, rfl⟩
    have hinv_to_cyl : (mfderiv J J (TauCeti.WithMetric.toWithMetric gCart ∘ cylToCart)
        q.1.ofWithMetric).IsInvertible := by
      rw [mfderiv_comp q.1.ofWithMetric
        (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
        (contMDiff_cylToCart.mdifferentiableAt (by simp))]
      exact hinv_to.comp hinv_cyl
    have hinv_of : (mfderiv J J TauCeti.WithMetric.ofWithMetric q.1).IsInvertible := by
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨.refl ℝ _, rfl⟩
    rw [mfderiv_cylSlabMap_eq]
    exact (hinv_to_cyl.comp hinv_of).comp ⟨TauCeti.Manifold.tangentSpaceOpenEquiv q, rfl⟩
  · rw [mfderiv_cylSlabMap_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.WithMetric.inner_def]
    dsimp only [Function.comp_apply]
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric, mfderiv_ofWithMetric_toWithMetric_cylToCart,
      mfderiv_ofWithMetric_toWithMetric_cylToCart, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.Manifold.inner_tangentSpace_open]
    have hpb := cartCylMetric_pullback_cylToCart φ ψ hφ hψ hcond q.1.ofWithMetric
      (TauCeti.Manifold.tangentSpaceOpenEquiv q v) (TauCeti.Manifold.tangentSpaceOpenEquiv q w)
    have hdiag := diagModel_inner hΦ hψ hΦ_pos (psi_pos_of_cond hcond) q.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv q v) (TauCeti.Manifold.tangentSpaceOpenEquiv q w)
    refine (hpb.trans ?_).trans hdiag.symm
    rw [hagree q.1.ofWithMetric.1 q.2.le]; rfl

private def slabPreimageVec {Φ Ψ : ℝ → ℝ} {hΦ : ContDiff ℝ ∞ Φ} {hΨ : ContDiff ℝ ∞ Ψ}
    {hΦ_pos : ∀ t, 0 < Φ t} {hΨ_pos : ∀ t, 0 < Ψ t} {t₀ : ℝ}
    (q : cylSlabOpen hΦ hΨ hΦ_pos hΨ_pos t₀) (v : P) : TangentSpace J q :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv q).symm ((tangentSpaceCastModel J q.1).symm v)

private lemma mfderiv_subtype_val_slabPreimageVec {Φ Ψ : ℝ → ℝ}
    {hΦ : ContDiff ℝ ∞ Φ} {hΨ : ContDiff ℝ ∞ Ψ}
    {hΦ_pos : ∀ t, 0 < Φ t} {hΨ_pos : ∀ t, 0 < Ψ t} {t₀ : ℝ}
    (q : cylSlabOpen hΦ hΨ hΦ_pos hΨ_pos t₀) (v : P) :
    mfderiv J J (Subtype.val : cylSlabOpen hΦ hΨ hΦ_pos hΨ_pos t₀ → _) q
        (slabPreimageVec q v) = constField hΦ hΨ hΦ_pos hΨ_pos v q.1 := by
  rw [TauCeti.Manifold.mfderiv_subtype_val q, slabPreimageVec, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, constField_apply]

private lemma mfderiv_cylSlabMap_slabPreimageVec {φ ψ Φ : ℝ → ℝ}
    {hφ : ContDiff ℝ ∞ φ} {hψ : ContDiff ℝ ∞ ψ} {hcond : AxisMetricSmoothCond φ ψ}
    {hΦ : ContDiff ℝ ∞ Φ} {hΦ_pos : ∀ t, 0 < Φ t} {t₀ : ℝ}
    (q : cylSlabOpen hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t₀) (v : P) :
    mfderiv J J (cylSlabMap hφ hψ hcond hΦ hΦ_pos t₀) q (slabPreimageVec q v) =
      mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘ cylToCart)
        q.1.ofWithMetric v := by
  rw [mfderiv_cylSlabMap_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    slabPreimageVec, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  congr 1; exact (TauCeti.WithMetric.mfderiv_ofWithMetric_apply q.1 _).trans rfl

private lemma cartCylPotential_comp_cylSlabMap {φ ψ f Φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ t, 0 < Φ t) (t₀ : ℝ) :
    (fun y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) ↦
        cartCylPotential f hf hpot y.ofWithMetric) ∘
        cylSlabMap hφ hψ hcond hΦ hΦ_pos t₀ =
      (fun y : DiagModelManifold hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ↦ f y.ofWithMetric.1) ∘
        Subtype.val :=
  funext fun _ ↦ cartCylPotential_cylToCart f hf hpot _ _ _

private lemma contMDiffAt_cartCylPotential_withMetric {φ ψ f : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    (y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond)) :
    ContMDiffAt J 𝓘(ℝ) 2
      (fun z : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) ↦
        cartCylPotential f hf hpot z.ofWithMetric) y :=
  (((contMDiff_cartCylPotential f hf hpot).comp
    TauCeti.WithMetric.contMDiff_ofWithMetric).of_le (by simp)) y

/-- **Ricci tensor of `cartCylMetric` off the `z`-axis (`\eqref{eq:riccidoublywarped}`)**:
for `t > 0`, pulling back the Ricci tensor at `cylToCart (t, θ, z)` along `cylToCart` yields
`-(φ''/φ + ψ''/ψ) dt ⊗ dt - φ (φ'' + φ' ψ'/ψ) dθ ⊗ dθ - ψ (ψ'' + φ' ψ'/φ) dz ⊗ dz`. -/
theorem cartCyl_ricciTensor_cylToCart {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (u v : P) :
    (leviCivitaConnection J
        (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))).ricciTensor
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) u)
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) v) =
      -(iteratedDeriv 2 φ t / φ t + iteratedDeriv 2 ψ t / ψ t) * u.1 * v.1 -
        φ t * (iteratedDeriv 2 φ t + deriv φ t * deriv ψ t / ψ t) * u.2.1 * v.2.1 -
        ψ t * (iteratedDeriv 2 ψ t + deriv φ t * deriv ψ t / φ t) * u.2.2 * v.2.2 := by
  obtain ⟨Φ, hΦ, hΦ_pos, hagree⟩ := exists_smooth_pos_cutoff hφ hcond.2.2.2.2.2.1 ht
  let q₀ := cylSlabPt hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ht θ z
  have hval := isLocalRiemannianIsometry_cylSlab_val hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t
  have hcyl := isLocalRiemannianIsometry_cylSlabMap hφ hψ hcond hΦ hΦ_pos ht.le hagree
  have h1 := hcyl.ricciTensor_mfderiv q₀ (slabPreimageVec q₀ u) (slabPreimageVec q₀ v)
  rw [← hval.ricciTensor_mfderiv, mfderiv_subtype_val_slabPreimageVec,
    mfderiv_subtype_val_slabPreimageVec, mfderiv_cylSlabMap_slabPreimageVec,
    mfderiv_cylSlabMap_slabPreimageVec, diagModel_ricciTensor_eq] at h1
  obtain ⟨hΦ0, hΦ1, hΦ2⟩ := cutoff_derivs_eq ht hagree
  rw [show q₀.1.ofWithMetric.1 = t from rfl] at h1
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply, hΦ0, hΦ1, hΦ2] at h1
  exact h1

private lemma cartCyl_sectionalCurvature_transfer {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (u v : P) :
    ∃ Φ : ℝ → ℝ, ∃ hΦ : ContDiff ℝ ∞ Φ, ∃ hΦ_pos : ∀ s, 0 < Φ s,
      (Φ t = φ t ∧ deriv Φ t = deriv φ t ∧ iteratedDeriv 2 Φ t = iteratedDeriv 2 φ t) ∧
      (leviCivitaConnection J
          (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
          (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z)))
          (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
            cylToCart) (t, θ, z) u)
          (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
            cylToCart) (t, θ, z) v) =
        (leviCivitaConnection J (DiagModelManifold hΦ hψ hΦ_pos
            (psi_pos_of_cond hcond))).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
          (TauCeti.WithMetric.toWithMetric _ (t, θ, z))
          (constField hΦ hψ hΦ_pos (psi_pos_of_cond hcond) u _)
          (constField hΦ hψ hΦ_pos (psi_pos_of_cond hcond) v _) := by
  obtain ⟨Φ, hΦ, hΦ_pos, hagree⟩ := exists_smooth_pos_cutoff hφ hcond.2.2.2.2.2.1 ht
  let q₀ := cylSlabPt hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ht θ z
  have hval := isLocalRiemannianIsometry_cylSlab_val hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t
  have hcyl := isLocalRiemannianIsometry_cylSlabMap hφ hψ hcond hΦ hΦ_pos ht.le hagree
  have h1 := hcyl.sectionalCurvature_mfderiv q₀ (slabPreimageVec q₀ u) (slabPreimageVec q₀ v)
  rw [← hval.sectionalCurvature_mfderiv, mfderiv_subtype_val_slabPreimageVec,
    mfderiv_subtype_val_slabPreimageVec, mfderiv_cylSlabMap_slabPreimageVec,
    mfderiv_cylSlabMap_slabPreimageVec] at h1
  exact ⟨Φ, hΦ, hΦ_pos, cutoff_derivs_eq ht hagree, h1⟩

/-- Radial-angular coordinate sectional curvature `K(∂_t, ∂_θ) = -φ''(t) / φ(t)` of
`WithMetric (cartCylMetric φ ψ ...)` for `t > 0`. -/
theorem cartCyl_sectionalCurvature_t_theta {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J
        (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) (1, 0, 0))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) (0, 1, 0)) =
      secCurvTTheta φ t := by
  obtain ⟨Φ, hΦ, hΦ_pos, ⟨hΦ0, _, hΦ2⟩, h1⟩ :=
    cartCyl_sectionalCurvature_transfer hφ hψ hcond ht θ z (1, 0, 0) (0, 1, 0)
  rw [h1, diagModel_sectionalCurvature_t_theta, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    secCurvTTheta_eq, secCurvTTheta_eq, hΦ0, hΦ2]

/-- Radial-axial coordinate sectional curvature `K(∂_t, ∂_z) = -ψ''(t) / ψ(t)` of
`WithMetric (cartCylMetric φ ψ ...)` for `t > 0`. -/
theorem cartCyl_sectionalCurvature_t_z {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J
        (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) (1, 0, 0))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) (0, 0, 1)) =
      secCurvTZ ψ t := by
  obtain ⟨Φ, hΦ, hΦ_pos, _, h1⟩ :=
    cartCyl_sectionalCurvature_transfer hφ hψ hcond ht θ z (1, 0, 0) (0, 0, 1)
  rw [h1, diagModel_sectionalCurvature_t_z, TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- Angular-axial coordinate sectional curvature `K(∂_θ, ∂_z) = -φ'(t) ψ'(t) / (φ(t) ψ(t))` of
`WithMetric (cartCylMetric φ ψ ...)` for `t > 0`. -/
theorem cartCyl_sectionalCurvature_theta_z {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J
        (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) (0, 1, 0))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) (0, 0, 1)) =
      secCurvThetaZ φ ψ t := by
  obtain ⟨Φ, hΦ, hΦ_pos, ⟨hΦ0, hΦ1, _⟩, h1⟩ :=
    cartCyl_sectionalCurvature_transfer hφ hψ hcond ht θ z (0, 1, 0) (0, 0, 1)
  rw [h1, diagModel_sectionalCurvature_theta_z, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    secCurvThetaZ_eq, secCurvThetaZ_eq, hΦ0, hΦ1]

/-- Scalar curvature of `WithMetric (cartCylMetric φ ψ ...)` at `cylToCart (t, θ, z)` (`t > 0`)
equals `cylScalarCurvature φ ψ t`. -/
theorem cartCyl_scalarCurvature_cylToCart {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J
        (TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond))).scalarCurvature
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z))) =
      cylScalarCurvature φ ψ t := by
  obtain ⟨Φ, hΦ, hΦ_pos, hagree⟩ := exists_smooth_pos_cutoff hφ hcond.2.2.2.2.2.1 ht
  let q₀ := cylSlabPt hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ht θ z
  have hval := isLocalRiemannianIsometry_cylSlab_val hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t
  have hcyl := isLocalRiemannianIsometry_cylSlabMap hφ hψ hcond hΦ hΦ_pos ht.le hagree
  change (leviCivitaConnection J _).scalarCurvature (cylSlabMap hφ hψ hcond hΦ hΦ_pos t q₀) = _
  rw [hcyl.scalarCurvature_map, ← hval.scalarCurvature_map, diagModel_scalarCurvature_eq]
  obtain ⟨hΦ0, hΦ1, hΦ2⟩ := cutoff_derivs_eq ht hagree
  rw [show q₀.1.ofWithMetric.1 = t from rfl]
  simp only [cylScalarCurvature_eq, secCurvTTheta_eq, secCurvTZ_eq, secCurvThetaZ_eq,
    hΦ0, hΦ1, hΦ2]

/-- Riemannian gradient of `cartCylPotential f hf hpot` on `WithMetric (cartCylMetric φ ψ ...)`
at `cylToCart (t, θ, z)` (`t > 0`): `grad f = f'(t) ∂_t`. -/
theorem cartCyl_mgradient_potential {φ ψ f : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    TauCeti.Manifold.mgradient J
        (fun y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) ↦
          cartCylPotential f hf hpot y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z))) =
      mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘ cylToCart)
        (t, θ, z) (deriv f t, 0, 0) := by
  obtain ⟨Φ, hΦ, hΦ_pos, hagree⟩ := exists_smooth_pos_cutoff hφ hcond.2.2.2.2.2.1 ht
  let q₀ := cylSlabPt hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ht θ z
  have hval := isLocalRiemannianIsometry_cylSlab_val hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t
  have hcyl := isLocalRiemannianIsometry_cylSlabMap hφ hψ hcond hΦ hΦ_pos ht.le hagree
  have hm_val := hval.mfderiv_mgradient_comp (x := q₀)
    ((contMDiff_radial_fun hΦ hψ hΦ_pos (psi_pos_of_cond hcond) hf).mdifferentiable
      (by simp) q₀.1)
  rw [diagModel_mgradient_radial hΦ hψ hΦ_pos (psi_pos_of_cond hcond) hf q₀.1,
    show q₀.1.ofWithMetric.1 = t from rfl,
    ← mfderiv_subtype_val_slabPreimageVec q₀ (deriv f t, 0, 0)] at hm_val
  have hm_cyl := hcyl.mfderiv_mgradient_comp (x := q₀)
    ((contMDiffAt_cartCylPotential_withMetric hφ hψ hcond hf hpot
      (cylSlabMap hφ hψ hcond hΦ hΦ_pos t q₀)).mdifferentiableAt (by simp))
  rw [cartCylPotential_comp_cylSlabMap, hval.mfderiv_injective q₀ hm_val,
    mfderiv_cylSlabMap_slabPreimageVec] at hm_cyl
  exact hm_cyl.symm

/-- Squared gradient norm `|∇f|_g² = (f'(t))²` of `cartCylPotential f hf hpot` on
`WithMetric (cartCylMetric φ ψ ...)` at `cylToCart (t, θ, z)` (`t > 0`). -/
theorem cartCyl_norm_sq_mgradient_potential {φ ψ f : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    ‖TauCeti.Manifold.mgradient J
        (fun y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) ↦
          cartCylPotential f hf hpot y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z)))‖ ^ 2 =
      deriv f t ^ 2 := by
  rw [cartCyl_mgradient_potential hφ hψ hcond hf hpot ht θ z, ← real_inner_self_eq_norm_sq,
    TauCeti.WithMetric.inner_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  dsimp only [Function.comp_apply]
  let u : TangentSpace J (t, θ, z) := (deriv f t, 0, 0)
  change (cartCylMetric φ ψ hφ hψ hcond).inner (cylToCart (t, θ, z))
      (mfderiv J J TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) u)) _ = _
  rw [mfderiv_ofWithMetric_toWithMetric_cylToCart]
  exact (cartCylMetric_pullback_cylToCart φ ψ hφ hψ hcond (t, θ, z) u u).trans (by ring)

/-- **Hessian of a radial potential (`\eqref{eq:Hessianf}`)** on
`WithMetric (cartCylMetric φ ψ ...)` at `cylToCart (t, θ, z)` (`t > 0`). -/
theorem cartCyl_hessian_potential {φ ψ f : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (u v : P) :
    TauCeti.Manifold.hessian J
        (fun y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) ↦
          cartCylPotential f hf hpot y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) u)
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) ∘
          cylToCart) (t, θ, z) v) =
      iteratedDeriv 2 f t * u.1 * v.1 +
        φ t * deriv φ t * deriv f t * u.2.1 * v.2.1 +
        ψ t * deriv ψ t * deriv f t * u.2.2 * v.2.2 := by
  obtain ⟨Φ, hΦ, hΦ_pos, hagree⟩ := exists_smooth_pos_cutoff hφ hcond.2.2.2.2.2.1 ht
  let q₀ := cylSlabPt hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ht θ z
  have hval := isLocalRiemannianIsometry_cylSlab_val hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t
  have hcyl := isLocalRiemannianIsometry_cylSlabMap hφ hψ hcond hΦ hΦ_pos ht.le hagree
  have h1 := hcyl.hessian_comp
    (contMDiffAt_cartCylPotential_withMetric hφ hψ hcond hf hpot
      (cylSlabMap hφ hψ hcond hΦ hΦ_pos t q₀))
    (slabPreimageVec q₀ u) (slabPreimageVec q₀ v)
  have h2 := hval.hessian_comp
    (((contMDiff_radial_fun hΦ hψ hΦ_pos (psi_pos_of_cond hcond) hf).of_le (by simp)) q₀.1)
    (slabPreimageVec q₀ u) (slabPreimageVec q₀ v)
  rw [cartCylPotential_comp_cylSlabMap, h2, mfderiv_subtype_val_slabPreimageVec,
    mfderiv_subtype_val_slabPreimageVec, mfderiv_cylSlabMap_slabPreimageVec,
    mfderiv_cylSlabMap_slabPreimageVec,
    diagModel_hessian_radial hΦ hψ hΦ_pos (psi_pos_of_cond hcond) hf] at h1
  obtain ⟨hΦ0, hΦ1, _⟩ := cutoff_derivs_eq ht hagree
  rw [show q₀.1.ofWithMetric.1 = t from rfl] at h1
  simp only [constField_apply, ContinuousLinearEquiv.apply_symm_apply, hΦ0, hΦ1] at h1
  exact h1.symm

/-- **Laplace–Beltrami operator of a radial potential (`\eqref{eq:conservationlawreduced}`)** on
`WithMetric (cartCylMetric φ ψ ...)` at `cylToCart (t, θ, z)` (`t > 0`):
`laplaceBeltrami J fCart = f'' + (φ'/φ + ψ'/ψ) f'`. -/
theorem cartCyl_laplaceBeltrami_potential {φ ψ f : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hcond : AxisMetricSmoothCond φ ψ)
    (hf : ContDiff ℝ ∞ f) (hpot : AxisPotentialSmoothCond f)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    TauCeti.Manifold.laplaceBeltrami J
        (fun y : TauCeti.WithMetric (cartCylMetric φ ψ hφ hψ hcond) ↦
          cartCylPotential f hf hpot y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z))) =
      iteratedDeriv 2 f t + (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t := by
  obtain ⟨Φ, hΦ, hΦ_pos, hagree⟩ := exists_smooth_pos_cutoff hφ hcond.2.2.2.2.2.1 ht
  let q₀ := cylSlabPt hΦ hψ hΦ_pos (psi_pos_of_cond hcond) ht θ z
  have hval := isLocalRiemannianIsometry_cylSlab_val hΦ hψ hΦ_pos (psi_pos_of_cond hcond) t
  have hcyl := isLocalRiemannianIsometry_cylSlabMap hφ hψ hcond hΦ hΦ_pos ht.le hagree
  have h1 := laplaceBeltrami_comp_of_isLocalRiemannianIsometry hcyl
    (contMDiffAt_cartCylPotential_withMetric hφ hψ hcond hf hpot
      (cylSlabMap hφ hψ hcond hΦ hΦ_pos t q₀))
  have h2 := laplaceBeltrami_comp_of_isLocalRiemannianIsometry hval
    (((contMDiff_radial_fun hΦ hψ hΦ_pos (psi_pos_of_cond hcond) hf).of_le (by simp)) q₀.1)
  rw [cartCylPotential_comp_cylSlabMap, h2,
    diagModel_laplaceBeltrami_radial hΦ hψ hΦ_pos (psi_pos_of_cond hcond) hf] at h1
  obtain ⟨hΦ0, hΦ1, _⟩ := cutoff_derivs_eq ht hagree
  rw [show q₀.1.ofWithMetric.1 = t from rfl] at h1
  simp only [hΦ0, hΦ1] at h1
  exact h1.symm

end CutoffAndTransfer

section SolitonCurvature

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)

/-- Smooth axis compatibility for the explicit dilaton `explicitF k C`. -/
theorem axisPotentialSmoothCond_explicit {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    AxisPotentialSmoothCond (explicitF k C) :=
  ⟨explicitF_neg k C, deriv_explicitF_zero hk hC⟩

/-- Ricci tensor of `SolitonManifold hk hC` at `cylToCart (t, θ, z)` (`t > 0`). -/
theorem soliton_ricciTensor_cylToCart {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (u v : P) :
    (leviCivitaConnection J (SolitonManifold hk hC)).ricciTensor
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) u)
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) v) =
      -(iteratedDeriv 2 (explicitPhi k C) t / explicitPhi k C t +
          iteratedDeriv 2 (explicitPsi k C) t / explicitPsi k C t) * u.1 * v.1 -
        explicitPhi k C t * (iteratedDeriv 2 (explicitPhi k C) t +
            deriv (explicitPhi k C) t * deriv (explicitPsi k C) t / explicitPsi k C t) *
          u.2.1 * v.2.1 -
        explicitPsi k C t * (iteratedDeriv 2 (explicitPsi k C) t +
            deriv (explicitPhi k C) t * deriv (explicitPsi k C) t / explicitPhi k C t) *
          u.2.2 * v.2.2 :=
  cartCyl_ricciTensor_cylToCart _ _ (axisMetricSmoothCond_explicit hk hC) ht θ z u v

/-- Radial-angular sectional curvature of `SolitonManifold hk hC` at `cylToCart (t, θ, z)`
(`t > 0`). -/
theorem soliton_sectionalCurvature_t_theta {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J (SolitonManifold hk hC)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) (1, 0, 0))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) (0, 1, 0)) =
      secCurvTTheta (explicitPhi k C) t :=
  cartCyl_sectionalCurvature_t_theta _ _ (axisMetricSmoothCond_explicit hk hC) ht θ z

/-- Radial-axial sectional curvature of `SolitonManifold hk hC` at `cylToCart (t, θ, z)`
(`t > 0`). -/
theorem soliton_sectionalCurvature_t_z {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J (SolitonManifold hk hC)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) (1, 0, 0))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) (0, 0, 1)) =
      secCurvTZ (explicitPsi k C) t :=
  cartCyl_sectionalCurvature_t_z _ _ (axisMetricSmoothCond_explicit hk hC) ht θ z

/-- Angular-axial sectional curvature of `SolitonManifold hk hC` at `cylToCart (t, θ, z)`
(`t > 0`). -/
theorem soliton_sectionalCurvature_theta_z {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J (SolitonManifold hk hC)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) (0, 1, 0))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) (0, 0, 1)) =
      secCurvThetaZ (explicitPhi k C) (explicitPsi k C) t :=
  cartCyl_sectionalCurvature_theta_z _ _ (axisMetricSmoothCond_explicit hk hC) ht θ z

/-- Scalar curvature of `SolitonManifold hk hC` at `cylToCart (t, θ, z)` (`t > 0`). -/
theorem soliton_scalarCurvature_cylToCart {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    (leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z))) =
      cylScalarCurvature (explicitPhi k C) (explicitPsi k C) t :=
  cartCyl_scalarCurvature_cylToCart _ _ (axisMetricSmoothCond_explicit hk hC) ht θ z

/-- Riemannian gradient of the smooth soliton dilaton potential on `SolitonManifold hk hC` at
`cylToCart (t, θ, z)` (`t > 0`). -/
theorem soliton_mgradient_potential {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    let hf : ContDiff ℝ ∞ (explicitF k C) :=
      (contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
    TauCeti.Manifold.mgradient J
        (fun y : SolitonManifold hk hC ↦
          cartCylPotential (explicitF k C) hf (axisPotentialSmoothCond_explicit hk hC)
            y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z))) =
      mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
        (t, θ, z) (deriv (explicitF k C) t, 0, 0) :=
  cartCyl_mgradient_potential _ _ (axisMetricSmoothCond_explicit hk hC) _
    (axisPotentialSmoothCond_explicit hk hC) ht θ z

/-- Squared gradient norm `|∇f|_g² = (f'(t))²` on `SolitonManifold hk hC` at `cylToCart (t, θ, z)`
(`t > 0`). -/
theorem soliton_norm_sq_mgradient_potential {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    let hf : ContDiff ℝ ∞ (explicitF k C) :=
      (contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
    ‖TauCeti.Manifold.mgradient J
        (fun y : SolitonManifold hk hC ↦
          cartCylPotential (explicitF k C) hf (axisPotentialSmoothCond_explicit hk hC)
            y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))‖ ^ 2 =
      deriv (explicitF k C) t ^ 2 :=
  cartCyl_norm_sq_mgradient_potential _ _ (axisMetricSmoothCond_explicit hk hC) _
    (axisPotentialSmoothCond_explicit hk hC) ht θ z

/-- Hessian of the smooth soliton dilaton potential on `SolitonManifold hk hC` at
`cylToCart (t, θ, z)` (`t > 0`). -/
theorem soliton_hessian_potential {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (u v : P) :
    let hf : ContDiff ℝ ∞ (explicitF k C) :=
      (contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
    TauCeti.Manifold.hessian J
        (fun y : SolitonManifold hk hC ↦
          cartCylPotential (explicitF k C) hf (axisPotentialSmoothCond_explicit hk hC)
            y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) u)
        (mfderiv J J (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
          (t, θ, z) v) =
      iteratedDeriv 2 (explicitF k C) t * u.1 * v.1 +
        explicitPhi k C t * deriv (explicitPhi k C) t * deriv (explicitF k C) t * u.2.1 * v.2.1 +
        explicitPsi k C t * deriv (explicitPsi k C) t * deriv (explicitF k C) t * u.2.2 * v.2.2 :=
  cartCyl_hessian_potential _ _ (axisMetricSmoothCond_explicit hk hC) _
    (axisPotentialSmoothCond_explicit hk hC) ht θ z u v

/-- Laplace–Beltrami operator of the smooth soliton dilaton potential on `SolitonManifold hk hC`
at `cylToCart (t, θ, z)` (`t > 0`). -/
theorem soliton_laplaceBeltrami_potential {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    let hf : ContDiff ℝ ∞ (explicitF k C) :=
      (contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)
    TauCeti.Manifold.laplaceBeltrami J
        (fun y : SolitonManifold hk hC ↦
          cartCylPotential (explicitF k C) hf (axisPotentialSmoothCond_explicit hk hC)
            y.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z))) =
      iteratedDeriv 2 (explicitF k C) t +
        (deriv (explicitPhi k C) t / explicitPhi k C t +
          deriv (explicitPsi k C) t / explicitPsi k C t) *
          deriv (explicitF k C) t :=
  cartCyl_laplaceBeltrami_potential _ _ (axisMetricSmoothCond_explicit hk hC) _
    (axisPotentialSmoothCond_explicit hk hC) ht θ z

private lemma cylToCart_eq (p : P) :
    cylToCart p = (p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2) := rfl

private lemma cylRad_eq (p : P) : cylRad p = Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2) := rfl

/-- Off-axis scalar curvature of `SolitonManifold hk hC` at any point `(x, y, z)` with
`(x, y) ≠ (0, 0)` equals
`cylScalarCurvature (explicitPhi k C) (explicitPsi k C) (cylRad (x, y, z))`. -/
theorem soliton_scalarCurvature_eq_of_ne_zero {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) (z : ℝ) :
    (leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (x, y, z)) =
      cylScalarCurvature (explicitPhi k C) (explicitPsi k C) (cylRad (x, y, z)) := by
  let t := cylRad (x, y, z)
  have ht_pos : 0 < t := lt_of_le_of_ne (cylRad_nonneg _) fun ht0 ↦ by
    have hsq : x ^ 2 + y ^ 2 = 0 := by simpa [t, ← ht0] using (cylRad_sq (x, y, z)).symm
    exact hxy (Prod.ext (by nlinarith [sq_nonneg x, sq_nonneg y])
      (by nlinarith [sq_nonneg x, sq_nonneg y]))
  let w : ℂ := ⟨x, y⟩
  have hnorm : ‖w‖ = t := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [t]; rw [cylRad_eq]; simp [sq, w]
  have hcart : cylToCart (t, Complex.arg w, z) = (x, y, z) := by
    rw [cylToCart_eq]; dsimp only
    rw [← hnorm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact (congrArg (leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature
    (congrArg (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC)) hcart.symm)).trans
    (soliton_scalarCurvature_cylToCart hk hC ht_pos (Complex.arg w) z)

/-- **Scalar curvature on the `z`-axis (`Remark 5.3`)**: for every `k > 0`, `C ≥ 0`, and `z : ℝ`,
the scalar curvature of `SolitonManifold hk hC` at `(0, 0, z)` equals
`scalarCurvatureAtZero k C = C + (5/2) k²`. -/
theorem soliton_scalarCurvature_zAxis {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (z : ℝ) :
    (leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, z)) =
      scalarCurvatureAtZero k C := by
  let γ : ℝ → SolitonManifold hk hC :=
    fun t ↦ TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (t, 0, z)
  have hγ_cont : Continuous γ :=
    TauCeti.WithMetric.continuous_toWithMetric.comp (continuous_id.prodMk continuous_const)
  have hscal_cont := CovariantDerivative.continuous_scalarCurvature
    (leviCivitaConnection J (SolitonManifold hk hC))
  have hlim1 : Tendsto (fun t ↦
        (leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature (γ t))
      (𝓝[>] 0) (𝓝 ((leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (0, 0, z)))) :=
    (hscal_cont.comp hγ_cont).continuousWithinAt
  have hlim2 : Tendsto (fun t ↦
        (leviCivitaConnection J (SolitonManifold hk hC)).scalarCurvature (γ t))
      (𝓝[>] 0) (𝓝 (scalarCurvatureAtZero k C)) := by
    refine (tendsto_cylScalarCurvature_explicit_nhdsGT_zero hC).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hcart : cylToCart (t, 0, z) = (t, 0, z) := by rw [cylToCart_eq]; simp
    dsimp only [γ]; rw [← hcart, soliton_scalarCurvature_cylToCart hk hC ht 0 z]
  exact tendsto_nhds_unique hlim1 hlim2

end SolitonCurvature

end Papers.arxiv_2606_03983
