module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Operators, Fokker–Planck Dynamics, Branching Brownian Motion, and KL Disintegration

Formalizes the foundational differential operators, measure-flow equations, branching Brownian
motion (BBM) parameters, and Kullback–Leibler bridge disintegrations of `arXiv:2605.00545v1`
(Sections 3, 4.1, 4.5, 5, and Appendix D.1) on `EuclideanSpace ℝ (Fin d)` and `MeasureTheory`.

## Main declarations

- `Papers.arxiv_2605_00545.vecDivergence`: spatial divergence
  $\nabla_{\bm{x}} \cdot \bm{u}(\bm{x}) = \mathrm{tr}(D\bm{u}(\bm{x}))$ on
  `EuclideanSpace ℝ (Fin d)`, with orthonormal coordinate sum, linearity, scalar-vector product
  rule `vecDivergence_smul`, affine scaling formula `vecDivergence_smul_sub_add_const`, and
  `vecDivergence_gradient` ($\nabla \cdot \nabla \rho = \Delta \rho$).
- `Papers.arxiv_2605_00545.scoreFunc`, `Papers.arxiv_2605_00545.probFlowDrift`:
  score $\bm{s}_t(\bm{x}) = \nabla_{\bm{x}} \ln \rho_t(\bm{x})$ and probability-flow ODE drift
  $\bm{u}^{\circ}_t(\bm{x}) = \bm{u}_t(\bm{x}) - \frac{\nu^2}{2}\bm{s}_t(\bm{x})$.
- `Papers.arxiv_2605_00545.SatisfiesFokkerPlanckSourceAt`,
  `Papers.arxiv_2605_00545.SatisfiesContinuitySourceAt`,
  `Papers.arxiv_2605_00545.satisfiesFokkerPlanckSourceAt_iff_satisfiesContinuitySourceAt`:
  pointwise Fokker–Planck equation with source term, continuity equation with source term, and
  their equivalence via the probability-flow drift, together with `SatisfiesMeasureFlowODEAt`.
- `Papers.arxiv_2605_00545.branchingRate`, `Papers.arxiv_2605_00545.offspringDist`,
  `Papers.arxiv_2605_00545.bbmNetRate`, `Papers.arxiv_2605_00545.binarySymmetricMechanism`,
  `Papers.arxiv_2605_00545.SatisfiesBBMEvolutionAt`: BBM rate, offspring distribution, net
  Malthusian growth rate $r = \sum_{k \neq 1} (k - 1) q_k$, symmetric binary-split/death
  mechanism ($p_0 = p_2 = 1/2$), and BBM evolution PDE.
- `Papers.arxiv_2605_00545.klDisintegration_eq_add`,
  `Papers.arxiv_2605_00545.klDiv_bridge_ge_marginal`,
  `Papers.arxiv_2605_00545.dynamicSB_iInf_eq_schroedingerValue`,
  `Papers.arxiv_2605_00545.rot_eq_mul_schroedingerValue_add`: KL disintegration for two-time and
  multi-time bridges, reduction of dynamic Schrödinger bridges to static `schroedingerValue`, and
  equivalence with regularized optimal transport (`entropicTransportCost`).

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Eqs. `\label{SDE}`, `\label{marginal FPK equation with source term}` (lines 232–245):
  `SatisfiesFokkerPlanckSourceAt`.
- Section 3 BBM & Eq. `\label{BBM eqn}` (lines 248, 330–335): `branchingRate`, `offspringDist`,
  `bbmNetRate`, `binarySymmetricMechanism`, `SatisfiesBBMEvolutionAt`.
- Eqs. `\label{eq:SB}`,
  `\label{eq:MM-KL disintegration}` (lines 299–325, 512–514, 550–560) and Appendix D.1
  (lines 1780–1794): `klDisintegration_eq_add`, `klDiv_bridge_ge_marginal`,
  `klDiv_bridge_eq_marginal_self`, `dynamicSB_iInf_eq_schroedingerValue`,
  `rot_eq_mul_schroedingerValue_add`.
- Section 4.1 Eqs. `\label{marginal probability flux}`, `\label{SDE2}`
  (lines 363–388): `scoreFunc`, `probFlowDrift`, `SatisfiesContinuitySourceAt`,
  `satisfiesFokkerPlanckSourceAt_iff_satisfiesContinuitySourceAt`, `SatisfiesMeasureFlowODEAt`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Spatial divergence, gradient, and Laplacian on `EuclideanSpace ℝ (Fin d)` -/

section VectorCalculus

variable {d : ℕ}

/-- Spatial divergence $\nabla_{\bm{x}} \cdot \bm{u}(\bm{x}) = \mathrm{tr}(D\bm{u}(\bm{x}))$ of a
vector field `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`, defined via the continuous
linear trace functional `TauCeti.traceCLM`. -/
def vecDivergence (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ u x)

/-- Definitional unfolding of `vecDivergence` in terms of `TauCeti.traceCLM`. -/
theorem vecDivergence_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence u x = TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ u x) :=
  rfl

/-- Algebraic trace representation of `vecDivergence`. -/
theorem vecDivergence_eq_linearMap_trace
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  TauCeti.traceCLM_apply (fderiv ℝ u x)

/-- Orthonormal-basis trace expansion of `vecDivergence` along any orthonormal basis of
`EuclideanSpace ℝ (Fin d)`. -/
theorem vecDivergence_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence u x = ∑ i : ι, ⟪b i, fderiv ℝ u x (b i)⟫_ℝ := by
  classical
  rw [vecDivergence_eq_linearMap_trace,
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis
      (fderiv ℝ u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
    OrthonormalBasis.repr_apply_apply]
  rfl

/-- Coordinate expansion of `vecDivergence` in the standard orthonormal basis
`EuclideanSpace.basisFun (Fin d) ℝ`. -/
theorem vecDivergence_eq_sum_single
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence u x =
      ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
  simpa [EuclideanSpace.basisFun_apply] using
    vecDivergence_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ) u x

/-- The divergence of the zero vector field vanishes identically. -/
@[simp]
theorem vecDivergence_zero (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [vecDivergence_def]

/-- The divergence of a constant vector field vanishes identically. -/
@[simp]
theorem vecDivergence_const (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence (fun _ ↦ c) x = 0 := by
  simp [vecDivergence_def]

/-- Local congruence for `vecDivergence`. -/
theorem vecDivergence_congr_eventuallyEq
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : u =ᶠ[𝓝 x] v) :
    vecDivergence u x = vecDivergence v x := by
  rw [vecDivergence_def, vecDivergence_def, h.fderiv_eq]

/-- Additivity of `vecDivergence` on differentiable vector fields. -/
theorem vecDivergence_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecDivergence (fun y ↦ u y + v y) x = vecDivergence u x + vecDivergence v x := by
  change vecDivergence (u + v) x = vecDivergence u x + vecDivergence v x
  rw [vecDivergence_def, vecDivergence_def, vecDivergence_def,
    (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, map_add]

/-- Subtraction rule for `vecDivergence` on differentiable vector fields. -/
theorem vecDivergence_sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecDivergence (fun y ↦ u y - v y) x = vecDivergence u x - vecDivergence v x := by
  change vecDivergence (u - v) x = vecDivergence u x - vecDivergence v x
  rw [vecDivergence_def, vecDivergence_def, vecDivergence_def,
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv, map_sub]

/-- Constant scalar multiplication rule for `vecDivergence` on differentiable vector fields. -/
theorem vecDivergence_const_smul (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    vecDivergence (fun y ↦ c • u y) x = c * vecDivergence u x := by
  change vecDivergence (c • u) x = c * vecDivergence u x
  rw [vecDivergence_def, vecDivergence_def,
    (hu.hasFDerivAt.const_smul c).fderiv, map_smul, smul_eq_mul]

/-- Divergence of a centered radial linear field `y ↦ a • (y - η) + b` equals `a * d`. -/
theorem vecDivergence_smul_sub_add_const (a : ℝ) (η b : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDivergence (fun y ↦ a • (y - η) + b) x = a * (d : ℝ) := by
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - η) x :=
    ((hasFDerivAt_id x).sub_const η).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ a • (y - η)) x :=
    (hd0.hasFDerivAt.const_smul a).differentiableAt
  rw [vecDivergence_add hd1 (differentiableAt_const b), vecDivergence_const,
    add_zero, vecDivergence_const_smul a hd0, vecDivergence_eq_sum_single]
  have hsub : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - η) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    ((hasFDerivAt_id x).sub_const η).fderiv
  rw [hsub]
  have hnorm : ∀ i : Fin d,
      ⟪EuclideanSpace.single i (1 : ℝ),
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace.single i (1 : ℝ))⟫_ℝ = (1 : ℝ) := by
    intro i
    simp only [ContinuousLinearMap.id_apply]
    have h1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
    rw [EuclideanSpace.basisFun_apply] at h1
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  simp_rw [hnorm]
  simp

/-- Scalar-vector product rule $\nabla \cdot (\rho \bm{u}) = \langle \nabla \rho, \bm{u} \rangle +
\rho (\nabla \cdot \bm{u})$. -/
theorem vecDivergence_smul {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    vecDivergence (fun y ↦ ρ y • u y) x =
      ⟪gradient ρ x, u x⟫_ℝ + ρ x * vecDivergence u x := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [vecDivergence_eq_sum_orthonormalBasis b, vecDivergence_eq_sum_orthonormalBasis b]
  have hfd : fderiv ℝ (fun y ↦ ρ y • u y) x =
      ρ x • fderiv ℝ u x + (fderiv ℝ ρ x).smulRight (u x) :=
    fderiv_smul hρ hu
  rw [hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
    inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  have hgrad : ∀ i, fderiv ℝ ρ x (b i) = ⟪gradient ρ x, b i⟫_ℝ := fun i ↦ by
    have hg := hρ.hasGradientAt.hasFDerivAt.fderiv
    rw [hg, toDual_apply_apply]
  calc
    ∑ i, (fderiv ℝ ρ x (b i)) * ⟪b i, u x⟫_ℝ
      = ∑ i, ⟪gradient ρ x, b i⟫_ℝ * ⟪b i, u x⟫_ℝ := by simp_rw [hgrad]
    _ = ⟪gradient ρ x, u x⟫_ℝ := b.sum_inner_mul_inner (gradient ρ x) (u x)

/-- The divergence of the gradient of a $C^2$ scalar function equals its Laplacian:
$\nabla \cdot (\nabla \rho) = \Delta \rho$. -/
theorem vecDivergence_gradient {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : ContDiffAt ℝ 2 ρ x) :
    vecDivergence (gradient ρ) x = Δ ρ x := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [vecDivergence_eq_sum_orthonormalBasis b, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  have hfd : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
    (hρ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hcomp : fderiv ℝ (gradient ρ) x = L.comp (fderiv ℝ (fderiv ℝ ρ) x) :=
    (L.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  rw [hcomp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ (fderiv ℝ ρ) x (b i))⟫_ℝ = fderiv ℝ (fderiv ℝ ρ) x (b i) (b i)
  rw [real_inner_comm, toDual_symm_apply]

end VectorCalculus

/-! ### 2. Score function, probability-flow drift, and Fokker–Planck / continuity equivalence -/

section FokkerPlanck

variable {d : ℕ}

/-- Score function $\bm{s}_t(\bm{x}) = \nabla_{\bm{x}} \ln \rho_t(\bm{x})$ of a time-dependent
density $\rho : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}$. -/
def scoreFunc (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ Real.log (ρ t y)) x

/-- Definitional unfolding of `scoreFunc`. -/
theorem scoreFunc_def (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreFunc ρ t x = gradient (fun y ↦ Real.log (ρ t y)) x :=
  rfl

/-- When $\rho_t$ is differentiable at $x$ and $\rho_t(x) \neq 0$,
$\bm{s}_t(x) = \rho_t(x)^{-1} \nabla \rho_t(x)$. -/
theorem scoreFunc_eq_inv_smul_gradient {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ (ρ t) x) (h0 : ρ t x ≠ 0) :
    scoreFunc ρ t x = (ρ t x)⁻¹ • gradient (ρ t) x := by
  rw [scoreFunc_def]
  have hgrad : HasGradientAt (fun y ↦ Real.log (ρ t y)) ((ρ t x)⁻¹ • gradient (ρ t) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (Real.hasDerivAt_log h0).comp_hasFDerivAt x hρ.hasGradientAt.hasFDerivAt
  exact hgrad.gradient

/-- Clearing the density denominator: $\rho_t(x)\,\bm{s}_t(x) = \nabla \rho_t(x)$. -/
theorem smul_scoreFunc_eq_gradient {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ (ρ t) x) (h0 : ρ t x ≠ 0) :
    ρ t x • scoreFunc ρ t x = gradient (ρ t) x := by
  rw [scoreFunc_eq_inv_smul_gradient hρ h0, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Probability-flow ODE drift
$\bm{u}^{\circ}_t(\bm{x}) = \bm{u}_t(\bm{x}) - \frac{\nu^2}{2}\bm{s}_t(\bm{x})$. -/
def probFlowDrift (ν : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  u t x - (ν ^ 2 / 2) • scoreFunc ρ t x

/-- Definitional unfolding of `probFlowDrift`. -/
theorem probFlowDrift_def (ν : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    probFlowDrift ν ρ u t x = u t x - (ν ^ 2 / 2) • scoreFunc ρ t x :=
  rfl

/-- Recovering the original SDE drift from the probability-flow ODE drift and score:
$\bm{u}_t(\bm{x}) = \bm{u}^{\circ}_t(\bm{x}) + \frac{\nu^2}{2}\bm{s}_t(\bm{x})$. -/
@[simp]
theorem probFlowDrift_add_score (ν : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    probFlowDrift ν ρ u t x + (ν ^ 2 / 2) • scoreFunc ρ t x = u t x :=
  sub_add_cancel _ _

/-- Pointwise classical Fokker–Planck equation with source term at `(t, x)`:
$\partial_t \rho_t(\bm{x}) + \nabla_{\bm{x}} \cdot (\rho_t(\bm{x})\bm{u}_t(\bm{x})) =
\frac{\nu^2}{2}\Delta_{\bm{x}} \rho_t(\bm{x}) + g_t(\bm{x})\rho_t(\bm{x})$, bundled with local
differentiability so derivatives never evaluate to junk defaults. -/
structure SatisfiesFokkerPlanckSourceAt (ν : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Differentiability of `s ↦ ρ s x` at time `t`. -/
  diff_time : DifferentiableAt ℝ (fun s ↦ ρ s x) t
  /-- Spatial $C^2$ regularity of `ρ t` at `x`. -/
  contDiff_space : ContDiffAt ℝ 2 (ρ t) x
  /-- Spatial differentiability of `u t` at `x`. -/
  diff_drift : DifferentiableAt ℝ (u t) x
  /-- Pointwise Fokker–Planck PDE identity with growth source `g t x * ρ t x`. -/
  pde_eq :
    deriv (fun s ↦ ρ s x) t + vecDivergence (fun y ↦ ρ t y • u t y) x =
      (ν ^ 2 / 2) * Δ (ρ t) x + g t x * ρ t x

/-- Pointwise classical continuity equation with source term at `(t, x)`:
$\partial_t \rho_t(\bm{x}) + \nabla_{\bm{x}} \cdot (\rho_t(\bm{x})\bm{u}^{\circ}_t(\bm{x})) =
g_t(\bm{x})\rho_t(\bm{x})$. -/
structure SatisfiesContinuitySourceAt
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Differentiability of `s ↦ ρ s x` at time `t`. -/
  diff_time : DifferentiableAt ℝ (fun s ↦ ρ s x) t
  /-- Spatial differentiability of `ρ t` at `x`. -/
  diff_space : DifferentiableAt ℝ (ρ t) x
  /-- Spatial differentiability of `u₀ t` at `x`. -/
  diff_drift : DifferentiableAt ℝ (u₀ t) x
  /-- Pointwise continuity PDE identity with growth source `g t x * ρ t x`. -/
  pde_eq :
    deriv (fun s ↦ ρ s x) t + vecDivergence (fun y ↦ ρ t y • u₀ t y) x = g t x * ρ t x

/-- Local differentiability of `scoreFunc ρ t` at a nonzero $C^2$ point where `ρ t` is locally
differentiable. -/
theorem differentiableAt_scoreFunc {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ2 : ContDiffAt ℝ 2 (ρ t) x)
    (hρ_loc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (hpos : ρ t x ≠ 0) :
    DifferentiableAt ℝ (scoreFunc ρ t) x := by
  have hcont : ContinuousAt (ρ t) x := hρ2.continuousAt
  have hne_loc : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := hcont.eventually_ne hpos
  have heq : scoreFunc ρ t =ᶠ[𝓝 x] fun y ↦ (ρ t y)⁻¹ • gradient (ρ t) y := by
    filter_upwards [hρ_loc, hne_loc] with y hy hne
    exact scoreFunc_eq_inv_smul_gradient hy hne
  have hfd : DifferentiableAt ℝ (fderiv ℝ (ρ t)) x :=
    (hρ2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad : DifferentiableAt ℝ (gradient (ρ t)) x := L.differentiableAt.comp x hfd
  have hinv : DifferentiableAt ℝ (fun y ↦ (ρ t y)⁻¹) x :=
    (hρ2.differentiableAt two_ne_zero).inv hpos
  exact (hinv.smul hgrad).congr_of_eventuallyEq heq

/-- **Equivalence of Fokker–Planck with source and probability-flow continuity with source**:
at any point `(t, x)` where `ρ t` is $C^2$, locally differentiable, and nonzero, `(ρ, u, g)`
satisfies the Fokker–Planck equation with source iff `(ρ, probFlowDrift ν ρ u, g)` satisfies the
continuity equation with source. -/
theorem satisfiesFokkerPlanckSourceAt_iff_satisfiesContinuitySourceAt
    {ν : ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ2 : ContDiffAt ℝ 2 (ρ t) x)
    (hρ_loc : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (h0 : ρ t x ≠ 0) :
    SatisfiesFokkerPlanckSourceAt ν ρ u g t x ↔
      SatisfiesContinuitySourceAt ρ (probFlowDrift ν ρ u) g t x := by
  have hρ1 : DifferentiableAt ℝ (ρ t) x := hρ2.differentiableAt two_ne_zero
  have hscore_diff : DifferentiableAt ℝ (scoreFunc ρ t) x :=
    differentiableAt_scoreFunc hρ2 hρ_loc h0
  have hne_loc : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := hρ2.continuousAt.eventually_ne h0
  have hflux_eq : (fun y ↦ ρ t y • scoreFunc ρ t y) =ᶠ[𝓝 x] gradient (ρ t) := by
    filter_upwards [hρ_loc, hne_loc] with y hy hne
    exact smul_scoreFunc_eq_gradient hy hne
  have hdiv_score : vecDivergence (fun y ↦ ρ t y • scoreFunc ρ t y) x = Δ (ρ t) x := by
    rw [vecDivergence_congr_eventuallyEq hflux_eq, vecDivergence_gradient hρ2]
  constructor
  · intro hfp
    have hu0_diff : DifferentiableAt ℝ (probFlowDrift ν ρ u t) x :=
      (hfp.diff_drift.hasFDerivAt.sub
        (hscore_diff.hasFDerivAt.const_smul (ν ^ 2 / 2))).differentiableAt
    refine ⟨hfp.diff_time, hρ1, hu0_diff, ?_⟩
    have hd_u : DifferentiableAt ℝ (fun z ↦ ρ t z • u t z) x :=
      (hρ1.hasFDerivAt.smul hfp.diff_drift.hasFDerivAt).differentiableAt
    have hd_s0 : DifferentiableAt ℝ (fun z ↦ ρ t z • scoreFunc ρ t z) x :=
      (hρ1.hasFDerivAt.smul hscore_diff.hasFDerivAt).differentiableAt
    have hd_s : DifferentiableAt ℝ (fun z ↦ (ν ^ 2 / 2) • (ρ t z • scoreFunc ρ t z)) x :=
      (hd_s0.hasFDerivAt.const_smul (ν ^ 2 / 2)).differentiableAt
    have hsplit : (fun y ↦ ρ t y • probFlowDrift ν ρ u t y) =
        fun y ↦ (fun z ↦ ρ t z • u t z) y -
          (fun z ↦ (ν ^ 2 / 2) • (ρ t z • scoreFunc ρ t z)) y := by
      funext y
      rw [probFlowDrift_def, smul_sub, smul_comm (ρ t y)]
    rw [hsplit, vecDivergence_sub hd_u hd_s,
      vecDivergence_const_smul (ν ^ 2 / 2) hd_s0, hdiv_score]
    linarith [hfp.pde_eq]
  · intro hce
    have hu_eq : u t = fun y ↦ probFlowDrift ν ρ u t y + (ν ^ 2 / 2) • scoreFunc ρ t y := by
      funext y; exact (probFlowDrift_add_score ν ρ u t y).symm
    have hu_diff : DifferentiableAt ℝ (u t) x := by
      rw [hu_eq]
      exact (hce.diff_drift.hasFDerivAt.add
        (hscore_diff.hasFDerivAt.const_smul (ν ^ 2 / 2))).differentiableAt
    refine ⟨hce.diff_time, hρ2, hu_diff, ?_⟩
    have hd_u0 : DifferentiableAt ℝ (fun z ↦ ρ t z • probFlowDrift ν ρ u t z) x :=
      (hρ1.hasFDerivAt.smul hce.diff_drift.hasFDerivAt).differentiableAt
    have hd_s0 : DifferentiableAt ℝ (fun z ↦ ρ t z • scoreFunc ρ t z) x :=
      (hρ1.hasFDerivAt.smul hscore_diff.hasFDerivAt).differentiableAt
    have hd_s : DifferentiableAt ℝ (fun z ↦ (ν ^ 2 / 2) • (ρ t z • scoreFunc ρ t z)) x :=
      (hd_s0.hasFDerivAt.const_smul (ν ^ 2 / 2)).differentiableAt
    have hsplit : (fun y ↦ ρ t y • u t y) =
        fun y ↦ (fun z ↦ ρ t z • probFlowDrift ν ρ u t z) y +
          (fun z ↦ (ν ^ 2 / 2) • (ρ t z • scoreFunc ρ t z)) y := by
      funext y
      rw [hu_eq, smul_add, smul_comm (ρ t y)]
    rw [hsplit, vecDivergence_add hd_u0 hd_s,
      vecDivergence_const_smul (ν ^ 2 / 2) hd_s0, hdiv_score]
    linarith [hce.pde_eq]

/-- Weighted particle deterministic ODE system:
$\mathrm{d}\bm{x}_t = \bm{u}^{\circ}_t(\bm{x}_t)\,\mathrm{d}t$ and
$\mathrm{d}\ln m_t = g_t(\bm{x}_t)\,\mathrm{d}t$ with positive particle mass $m_t > 0$. -/
structure SatisfiesMeasureFlowODEAt
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (xTraj : ℝ → EuclideanSpace ℝ (Fin d))
    (mTraj : ℝ → ℝ) (t : ℝ) : Prop where
  /-- Strict positivity of the particle mass weight at time `t`. -/
  mass_pos : 0 < mTraj t
  /-- Position trajectory follows the probability-flow drift `u₀`. -/
  hasDerivAt_pos : HasDerivAt xTraj (u₀ t (xTraj t)) t
  /-- Log-mass trajectory follows the instantaneous growth rate `g`. -/
  hasDerivAt_log_mass : HasDerivAt (fun s ↦ Real.log (mTraj s)) (g t (xTraj t)) t

/-- Under `SatisfiesMeasureFlowODEAt`, if `mTraj` is differentiable at `t`, the mass weight itself
satisfies $\dot{m}_t = g_t(\bm{x}_t) m_t$. -/
theorem SatisfiesMeasureFlowODEAt.hasDerivAt_mass
    {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin d)} {mTraj : ℝ → ℝ} {t : ℝ}
    (h : SatisfiesMeasureFlowODEAt u₀ g xTraj mTraj t)
    (hm : DifferentiableAt ℝ mTraj t) :
    HasDerivAt mTraj (g t (xTraj t) * mTraj t) t := by
  have hlog : HasDerivAt (fun s ↦ Real.log (mTraj s)) (deriv mTraj t / mTraj t) t :=
    hm.hasDerivAt.log h.mass_pos.ne'
  have heq : deriv mTraj t / mTraj t = g t (xTraj t) := hlog.unique h.hasDerivAt_log_mass
  have hderiv : deriv mTraj t = g t (xTraj t) * mTraj t :=
    (div_eq_iff h.mass_pos.ne').mp heq
  exact hderiv ▸ hm.hasDerivAt

end FokkerPlanck

/-! ### 3. Branching Brownian Motion (BBM) parameters and evolution PDE -/

section BBM

variable {d : ℕ}

/-- Total branching rate $\lambda = \sum_{k \in \mathbb{N}} q_k$ of an unnormalized branching
mechanism `q : ℕ → ℝ`. -/
def branchingRate (q : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, q k

/-- Definitional unfolding of `branchingRate`. -/
theorem branchingRate_def (q : ℕ → ℝ) : branchingRate q = ∑' k : ℕ, q k :=
  rfl

/-- Normalized offspring distribution $p_k = q_k / \lambda$. -/
def offspringDist (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  q k / branchingRate q

/-- Definitional unfolding of `offspringDist`. -/
theorem offspringDist_def (q : ℕ → ℝ) (k : ℕ) : offspringDist q k = q k / branchingRate q :=
  rfl

/-- When `q` is summable and has positive total rate $\lambda > 0$, `offspringDist q` sums to `1`
on `ℕ`. -/
theorem tsum_offspringDist {q : ℕ → ℝ} (hq : Summable q) (hpos : 0 < branchingRate q) :
    (∑' k : ℕ, offspringDist q k) = 1 := by
  simp_rw [offspringDist_def, div_eq_mul_inv]
  rw [hq.tsum_mul_right, ← branchingRate_def, mul_inv_cancel₀ hpos.ne']

/-- Net Malthusian growth rate $r = \sum_{k \neq 1} (k - 1) q_k$ of a branching Brownian motion. -/
def bbmNetRate (q : ℕ → ℝ) : ℝ :=
  ∑' k : {k : ℕ // k ≠ 1}, ((k.1 : ℝ) - 1) * q k.1

/-- Definitional unfolding of `bbmNetRate`. -/
theorem bbmNetRate_def (q : ℕ → ℝ) :
    bbmNetRate q = ∑' k : {k : ℕ // k ≠ 1}, ((k.1 : ℝ) - 1) * q k.1 :=
  rfl

/-- Because $(1 - 1) q_1 = 0$, the restricted sum $r = \sum_{k \neq 1} (k - 1) q_k$ agrees with the
full series $\sum_{k \in \mathbb{N}} (k - 1) q_k$. -/
theorem bbmNetRate_eq_tsum (q : ℕ → ℝ) :
    bbmNetRate q = ∑' k : ℕ, ((k : ℝ) - 1) * q k := by
  rw [bbmNetRate_def]
  refine tsum_subtype_eq_of_support_subset (f := fun k : ℕ ↦ ((k : ℝ) - 1) * q k)
    (s := {k : ℕ | k ≠ 1}) ?_
  intro k hk
  by_contra hk1
  simp only [Set.mem_ofPred_eq, not_not] at hk1
  subst hk1
  exact hk (by norm_num)

/-- Symmetric binary split/apoptosis branching mechanism with $p_0 = p_2 = 1/2$ and $p_k = 0$ for
$k \notin \{0, 2\}$. -/
def binarySymmetricMechanism (lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ k = 2 then lam / 2 else 0

/-- Definitional unfolding of `binarySymmetricMechanism`. -/
theorem binarySymmetricMechanism_def (lam : ℝ) (k : ℕ) :
    binarySymmetricMechanism lam k = if k = 0 ∨ k = 2 then lam / 2 else 0 :=
  rfl

/-- `binarySymmetricMechanism lam` has finite support `{0, 2}`, hence is summable. -/
theorem summable_binarySymmetricMechanism (lam : ℝ) :
    Summable (binarySymmetricMechanism lam) := by
  refine summable_of_ne_finset_zero (s := ({0, 2} : Finset ℕ)) fun k hk ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [binarySymmetricMechanism_def, hk.1, hk.2]

/-- Total branching rate of `binarySymmetricMechanism lam` equals `lam`. -/
@[simp]
theorem branchingRate_binarySymmetricMechanism (lam : ℝ) :
    branchingRate (binarySymmetricMechanism lam) = lam := by
  rw [branchingRate_def, tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [binarySymmetricMechanism_def]
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [binarySymmetricMechanism_def, hk.1, hk.2]

/-- For `lam ≠ 0`, `binarySymmetricMechanism lam` induces $p_0 = 1/2$ and $p_2 = 1/2$. -/
theorem offspringDist_binarySymmetricMechanism {lam : ℝ} (hlam : lam ≠ 0) :
    offspringDist (binarySymmetricMechanism lam) 0 = 1 / 2 ∧
      offspringDist (binarySymmetricMechanism lam) 2 = 1 / 2 ∧
      ∀ k, k ≠ 0 → k ≠ 2 → offspringDist (binarySymmetricMechanism lam) k = 0 := by
  refine ⟨?_, ?_, fun k hk0 hk2 ↦ ?_⟩
  · rw [offspringDist_def, branchingRate_binarySymmetricMechanism, binarySymmetricMechanism_def]
    simp only [true_or, ↓reduceIte]
    field_simp [hlam]
  · rw [offspringDist_def, branchingRate_binarySymmetricMechanism, binarySymmetricMechanism_def]
    simp only [or_true, ↓reduceIte]
    field_simp [hlam]
  · simp [offspringDist_def, binarySymmetricMechanism_def, hk0, hk2]

/-- Net Malthusian growth rate of symmetric binary split/death vanishes (`r = 0`), reflecting
unbiased division versus apoptosis. -/
@[simp]
theorem bbmNetRate_binarySymmetricMechanism (lam : ℝ) :
    bbmNetRate (binarySymmetricMechanism lam) = 0 := by
  rw [bbmNetRate_eq_tsum, tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [binarySymmetricMechanism_def]
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [binarySymmetricMechanism_def, hk.1, hk.2]

/-- BBM mean-density evolution equation:
$\partial_t \rho_t(\bm{x}) = \frac{\nu^2}{2}\Delta_{\bm{x}} \rho_t(\bm{x}) + r \rho_t(\bm{x})$,
realized as `SatisfiesFokkerPlanckSourceAt` with zero drift and constant growth `bbmNetRate q`. -/
def SatisfiesBBMEvolutionAt (ν : ℝ) (q : ℕ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  SatisfiesFokkerPlanckSourceAt ν ρ 0 (fun _ _ ↦ bbmNetRate q) t x

/-- Characterization of `SatisfiesBBMEvolutionAt` as $\partial_t \rho_t = \frac{\nu^2}{2}\Delta
\rho_t + r \rho_t$. -/
@[simp]
theorem satisfiesBBMEvolutionAt_iff {ν : ℝ} {q : ℕ → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    SatisfiesBBMEvolutionAt ν q ρ t x ↔
      DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
      ContDiffAt ℝ 2 (ρ t) x ∧
      deriv (fun s ↦ ρ s x) t = (ν ^ 2 / 2) * Δ (ρ t) x + bbmNetRate q * ρ t x := by
  constructor
  · rintro ⟨ht, hx, _, hpde⟩
    simp only [Pi.zero_apply, smul_zero] at hpde
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 from rfl,
      vecDivergence_zero, add_zero] at hpde
    exact ⟨ht, hx, hpde⟩
  · rintro ⟨ht, hx, hpde⟩
    refine ⟨ht, hx, differentiableAt_const 0, ?_⟩
    simp only [Pi.zero_apply, smul_zero]
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 from rfl,
      vecDivergence_zero, add_zero]
    exact hpde

end BBM

/-! ### 4. KL-divergence bridge disintegration and static Schrödinger / ROT reduction -/

section KLDisintegration

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- **KL Disintegration for Bridge Processes**: for any finite endpoint marginal measures
`P₀₁, Q₀₁` on `X` (whether two-time $X = \mathcal{X}^2$ or multi-time $X = \mathcal{X}^{K+1}$) and
conditional bridge Markov kernels `κP, κQ : Kernel X Ω`, the path-measure KL divergence decomposes
into the marginal KL divergence plus the conditional bridge KL divergence. -/
theorem klDisintegration_eq_add (P₀₁ Q₀₁ : Measure X) [IsFiniteMeasure P₀₁] [IsFiniteMeasure Q₀₁]
    (κP κQ : Kernel X Ω) [IsMarkovKernel κP] [IsMarkovKernel κQ] :
    InformationTheory.klDiv (P₀₁ ⊗ₘ κP) (Q₀₁ ⊗ₘ κQ) =
      InformationTheory.klDiv P₀₁ Q₀₁ + InformationTheory.klDiv (P₀₁ ⊗ₘ κP) (P₀₁ ⊗ₘ κQ) :=
  InformationTheory.klDiv_compProd_eq_add P₀₁ Q₀₁ κP κQ

/-- The endpoint marginal KL divergence is always a lower bound on the full path KL divergence. -/
theorem klDiv_bridge_ge_marginal (P₀₁ Q₀₁ : Measure X) [IsFiniteMeasure P₀₁] [IsFiniteMeasure Q₀₁]
    (κP κQ : Kernel X Ω) [IsMarkovKernel κP] [IsMarkovKernel κQ] :
    InformationTheory.klDiv P₀₁ Q₀₁ ≤ InformationTheory.klDiv (P₀₁ ⊗ₘ κP) (Q₀₁ ⊗ₘ κQ) := by
  rw [klDisintegration_eq_add]
  exact le_self_add

/-- Matching the reference conditional bridge (`κP = κQ`) minimizes the conditional KL discrepancy
to zero and reduces path KL divergence to static endpoint KL divergence. -/
theorem klDiv_bridge_eq_marginal_self (P₀₁ Q₀₁ : Measure X) [IsFiniteMeasure P₀₁]
    [IsFiniteMeasure Q₀₁] (κQ : Kernel X Ω) [IsMarkovKernel κQ] :
    InformationTheory.klDiv (P₀₁ ⊗ₘ κQ) (Q₀₁ ⊗ₘ κQ) = InformationTheory.klDiv P₀₁ Q₀₁ :=
  InformationTheory.klDiv_compProd_left P₀₁ Q₀₁ κQ

/-- **Dynamic-to-Static Schrödinger Bridge Reduction**: minimizing `klDiv (P₀₁ ⊗ₘ κP) (Q₀₁ ⊗ₘ κQ)`
over all endpoint couplings `P₀₁` of `(μ₀, μ₁)` and all Markov bridge kernels `κP` equals
`TauCeti.schroedingerValue Q₀₁ μ₀ μ₁`, attained in the kernel coordinate by `κP = κQ`. -/
theorem dynamicSB_iInf_eq_schroedingerValue {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ₀ : Measure Y) (μ₁ : Measure Z) [IsFiniteMeasure μ₀]
    (Q₀₁ : Measure (Y × Z)) [IsFiniteMeasure Q₀₁]
    (κQ : Kernel (Y × Z) Ω) [IsMarkovKernel κQ] :
    (⨅ (P₀₁ : Measure (Y × Z)) (_ : TauCeti.IsCoupling P₀₁ μ₀ μ₁)
      (κP : Kernel (Y × Z) Ω) (_ : IsMarkovKernel κP),
        InformationTheory.klDiv (P₀₁ ⊗ₘ κP) (Q₀₁ ⊗ₘ κQ)) =
      TauCeti.schroedingerValue Q₀₁ μ₀ μ₁ := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.schroedingerValue_def]
    refine le_iInf₂ fun P₀₁ hP ↦ ?_
    have hfin : IsFiniteMeasure P₀₁ := hP.isFiniteMeasure
    refine iInf₂_le_of_le P₀₁ hP ?_
    refine iInf₂_le_of_le κQ inferInstance ?_
    rw [klDiv_bridge_eq_marginal_self]
  · refine le_iInf₂ fun P₀₁ hP ↦ le_iInf₂ fun κP _ ↦ ?_
    have hfin : IsFiniteMeasure P₀₁ := hP.isFiniteMeasure
    exact (TauCeti.schroedingerValue_le_klDiv hP Q₀₁).trans
      (klDiv_bridge_ge_marginal P₀₁ Q₀₁ κP κQ)

/-- **Regularized Optimal Transport (ROT) ↔ Static Schrödinger Bridge Equivalence**:
for probability marginals `μ₀, μ₁`, positive noise temperature `ε ≠ 0` (such as `ε = 2 * ν ^ 2`),
and cost `c` finite `μ₀.prod μ₁`-almost everywhere, entropically regularized optimal transport
equals `ε` times the static Schrödinger value against the Gibbs tilted reference plus the free
energy `-ε log Z`. -/
theorem rot_eq_mul_schroedingerValue_add {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ₀ : Measure Y) (μ₁ : Measure Z) [IsProbabilityMeasure μ₀]
    {c : Y × Z → ℝ≥0∞} {ε : ℝ≥0} (hc : AEMeasurable c (μ₀.prod μ₁))
    (hc_fin : ∀ᵐ z ∂(μ₀.prod μ₁), c z ≠ ∞) (hε : ε ≠ 0) :
    TauCeti.entropicTransportCost c ε μ₀ μ₁ =
      (ε : ℝ≥0∞) *
        TauCeti.schroedingerValue ((μ₀.prod μ₁).tilted fun z ↦ -((c z).toReal / ε)) μ₀ μ₁ +
      (ε : ℝ≥0∞) *
        ENNReal.ofReal (-Real.log (∫ z, Real.exp (-((c z).toReal / ε)) ∂(μ₀.prod μ₁))) :=
  TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add hc hc_fin hε

end KLDisintegration

end Papers.arxiv_2605_00545
