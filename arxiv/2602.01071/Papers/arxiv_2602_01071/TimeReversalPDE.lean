module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Yoneda, "Vortex Stretching in the
   Navier-Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from
   a Partial Differential Equation Viewpoint", arXiv:2602.01071,
   https://arxiv.org/abs/2602.01071. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Trace

/-!
# Time-Reversed Fokker-Planck PDE, Score Drift, and Lagrangian Flow Equivalence

This module formalizes the derivation of the time-reversed Fokker-Planck equation, the score-based
backward drift, and the Lagrangian flow reformulation from Section 2.2 of Tsuyoshi Yoneda's
preprint `arXiv:2602.01071`.

## Main declarations

- `pointwiseDiv_gradient`, `pointwiseDiv_smul_field`: finite-dimensional inner-product-space
  identities `div (∇ φ) = Δ φ` and `div (φ • g) = φ * div g + ⟪∇ φ, g⟫_ℝ`.
- `timeReverse`, `hasDerivAt_timeReverse`, `deriv_timeReverse`: time-reversal transformation
  `ρ*(τ, x) = ρ(T - τ, x)` and its time-derivative sign flip.
- `IsForwardFokkerPlanckAt`, `IsTimeReversedFokkerPlanckAt`, `IsBackwardTransportPDEAt`: pointwise
  Fokker-Planck and non-diffusive transport PDE predicates.
- `isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg` and
  `isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt`: equivalence of forward and
  time-reversed Fokker-Planck PDEs (with negated source `-S` in general, and identical `S`
  when `S x = 0`).
- `scoreDrift`, `scoreDriftQuot`, `scoreDrift_eq_scoreDriftQuot`, `divergence_absorption_identity`,
  `isTimeReversedFokkerPlanckAt_iff_isBackwardTransportPDEAt`: absorption of the backward Laplacian
  into the score-based drift `b̃ = -f + (σ² / 2) ∇ log ρ*` where `ρ* > 0`.
- `lagrangianPullback_hasDerivAt`: Lagrangian transport identity along `∂_τ Φ = b̃ ∘ Φ`.
- `deterministicLagrangian_hasDerivAt` and `exists_counterexample_remark1_laplacianOrder`:
  deterministic Lagrangian identity along `∂_τ Φ = -f ∘ Φ` and explicit 2D Burgers counterexample
  showing that the Laplacian acts on `ρ*` before composition with a non-isometric flow `Φ`.
- Non-vacuity Gaussian and Lagrangian pullback witnesses (`stationaryGaussianDensity`,
  `dampedGaussianDensity`, `stationaryGaussian_witness`, `dampedGaussian_witness`,
  `witness_lagrangianPullback`) on `ℝ²`.

## Source correspondence and formalization notes

- In the source derivation of the time-reversed Fokker-Planck equation, negating the forward
  right-hand side `-∇·(f ρ) + (σ² / 2) Δρ + S ρ` yields `+∇·(f ρ*) - (σ² / 2) Δρ* - S ρ*`
  (`isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg`), whereas the printed display
  retains `+S ρ*`; both agree in the sourceless case `S x = 0`
  (`isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt`), and
  `exists_counterexample_timeReversal_sourceSign` exhibits the sign discrepancy when `S x ≠ 0`.
- In Remark 1, the formal expression `(-(σ² / 2) Δ + ∇·f + S)(ρ* ∘ Φ)` must be interpreted with
  `Δ` acting on `ρ*(τ, ·)` prior to composition with `Φ` (`deterministicLagrangian_hasDerivAt`),
  not on the pulled-back map `z ↦ ρ*(τ, Φ(τ, z))`
  (`exists_counterexample_remark1_laplacianOrder`).
-/

@[expose] public section

namespace Papers.arxiv_2602_01071

open Gradient Laplacian RealInnerProductSpace Topology
open scoped Gradient Laplacian InnerProductSpace RealInnerProductSpace Topology

section VectorCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, the pointwise divergence of the gradient of
a `C²` scalar function equals its Laplacian. -/
theorem pointwiseDiv_gradient {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    TauCeti.PDE.pointwiseDiv (∇ φ) x = Δ φ x := by
  set b := stdOrthonormalBasis ℝ E
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) x := by
    have hdual : (∇ φ) = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y) := rfl
    rw [hdual]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x hφ'
  have hterm : ∀ v : E,
      ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ = fderiv ℝ (fderiv ℝ φ) x v v := by
    intro v
    have heq : (fun y ↦ ⟪∇ φ y, v⟫_ℝ) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ φ y v := by
      filter_upwards [hfd] with y hy
      rw [inner_gradient_left]
    have hlhs : fderiv ℝ (fun y ↦ ⟪∇ φ y, v⟫_ℝ) x v = ⟪fderiv ℝ (∇ φ) x v, v⟫_ℝ := by
      rw [fderiv_inner_apply ℝ hgrad_diff (differentiableAt_const v)]
      simp
    have hrhs : fderiv ℝ (fun y ↦ fderiv ℝ φ y v) x v = fderiv ℝ (fderiv ℝ φ) x v v := by
      rw [fderiv_clm_apply hφ' (differentiableAt_const v)]
      simp
    rw [← hlhs, ← hrhs, heq.fderiv_eq]
  have hinner_b : ∀ i j : Fin (Module.finrank ℝ E), ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp [b.orthonormal.1 i]
    · simp [b.orthonormal.2 hij, hij]
  have hrepr : ∀ (v : E) (i : Fin (Module.finrank ℝ E)),
      b.toBasis.repr v i = ⟪v, b i⟫_ℝ := by
    intro v i
    rw [real_inner_comm]
    conv_rhs => rw [← b.toBasis.sum_repr v]
    simp [inner_sum, inner_smul_right, hinner_b]
  rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hφ']
  dsimp [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
    hrepr]
  rw [hterm (b i), fderiv_clm_apply hφ' (differentiableAt_const (b i))]
  simp

/-- Product rule for the pointwise divergence of a scalar multiple of a vector field:
`div (φ • g)(x) = φ(x) * div g(x) + ⟪∇ φ(x), g(x)⟫_ℝ`. -/
theorem pointwiseDiv_smul_field {φ : E → ℝ} {g : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ g x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • g y) x =
      φ x * TauCeti.PDE.pointwiseDiv g x + ⟪∇ φ x, g x⟫_ℝ := by
  have hsmul : fderiv ℝ (fun y ↦ φ y • g y) x =
      φ x • fderiv ℝ g x + (fderiv ℝ φ x).smulRight (g x) :=
    (hφ.hasFDerivAt.smul hg.hasFDerivAt).fderiv
  have hlin : (fderiv ℝ (fun y ↦ φ y • g y) x : E →ₗ[ℝ] E) =
      φ x • (fderiv ℝ g x : E →ₗ[ℝ] E) + (fderiv ℝ φ x : E →ₗ[ℝ] ℝ).smulRight (g x) := by
    ext v
    simp [hsmul]
  rw [TauCeti.PDE.pointwiseDiv_apply, hlin, map_add, map_smul, smul_eq_mul,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe, inner_gradient_left,
    ← TauCeti.PDE.pointwiseDiv_apply]

end VectorCalculus

section TimeReversal

variable {E : Type*}

/-- Time-reversed density `ρ*(τ, x) := ρ(T - τ, x)` relative to terminal time `T`. -/
def timeReverse (ρ : ℝ → E → ℝ) (T τ : ℝ) (x : E) : ℝ :=
  ρ (T - τ) x

/-- Evaluation formula for `timeReverse`. -/
@[simp, grind =]
theorem timeReverse_apply (ρ : ℝ → E → ℝ) (T τ : ℝ) (x : E) :
    timeReverse ρ T τ x = ρ (T - τ) x := rfl

/-- Compatibility alias for `timeReverse_apply`. -/
alias timeReverse_def := timeReverse_apply

/-- Chain rule for time reversal: if `t ↦ ρ t x` has derivative `d` at `T - τ`, then
`τ ↦ timeReverse ρ T τ x` has derivative `-d` at `τ`. -/
theorem hasDerivAt_timeReverse {ρ : ℝ → E → ℝ} {T τ d : ℝ} {x : E}
    (h : HasDerivAt (fun t ↦ ρ t x) d (T - τ)) :
    HasDerivAt (fun s ↦ timeReverse ρ T s x) (-d) τ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (0 - 1) τ :=
    (hasDerivAt_const τ T).sub (hasDerivAt_id τ)
  have hmul : d * (0 - 1) = -d := by ring
  exact hmul ▸ h.comp τ hsub

/-- Derivative formula for time reversal: `∂_τ (timeReverse ρ T)(τ, x) = -∂_t ρ(T - τ, x)`. -/
theorem deriv_timeReverse {ρ : ℝ → E → ℝ} {T τ : ℝ} {x : E}
    (h : DifferentiableAt ℝ (fun t ↦ ρ t x) (T - τ)) :
    deriv (fun s ↦ timeReverse ρ T s x) τ = -deriv (fun t ↦ ρ t x) (T - τ) :=
  (hasDerivAt_timeReverse h.hasDerivAt).deriv

end TimeReversal

section PDEPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise forward Fokker-Planck PDE at `(t, x)`:
`∂_t ρ(t, x) = -∇·(ρ(t, ·) f)(x) + (σ² / 2) Δ ρ(t)(x) + S(x) ρ(t, x)`. -/
def IsForwardFokkerPlanckAt [FiniteDimensional ℝ E] (ρ : ℝ → E → ℝ) (f : E → E) (S : E → ℝ)
    (σ t : ℝ) (x : E) : Prop :=
  deriv (fun s ↦ ρ s x) t =
    -TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • f y) x + (σ ^ 2 / 2) * Δ (ρ t) x + S x * ρ t x

/-- Unfolding equivalence for `IsForwardFokkerPlanckAt`. -/
theorem isForwardFokkerPlanckAt_iff [FiniteDimensional ℝ E] (ρ : ℝ → E → ℝ) (f : E → E)
    (S : E → ℝ) (σ t : ℝ) (x : E) :
    IsForwardFokkerPlanckAt ρ f S σ t x ↔
      deriv (fun s ↦ ρ s x) t =
        -TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • f y) x +
          (σ ^ 2 / 2) * Δ (ρ t) x + S x * ρ t x :=
  Iff.rfl

/-- Pointwise time-reversed Fokker-Planck PDE at `(τ, x)`:
`∂_τ ρ*(τ, x) = ∇·(ρ*(τ, ·) f)(x) - (σ² / 2) Δ ρ*(τ)(x) + S(x) ρ*(τ, x)`. -/
def IsTimeReversedFokkerPlanckAt [FiniteDimensional ℝ E] (ρStar : ℝ → E → ℝ) (f : E → E)
    (S : E → ℝ) (σ τ : ℝ) (x : E) : Prop :=
  deriv (fun s ↦ ρStar s x) τ =
    TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • f y) x -
      (σ ^ 2 / 2) * Δ (ρStar τ) x + S x * ρStar τ x

/-- Unfolding equivalence for `IsTimeReversedFokkerPlanckAt`. -/
theorem isTimeReversedFokkerPlanckAt_iff [FiniteDimensional ℝ E] (ρStar : ℝ → E → ℝ)
    (f : E → E) (S : E → ℝ) (σ τ : ℝ) (x : E) :
    IsTimeReversedFokkerPlanckAt ρStar f S σ τ x ↔
      deriv (fun s ↦ ρStar s x) τ =
        TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • f y) x -
          (σ ^ 2 / 2) * Δ (ρStar τ) x + S x * ρStar τ x :=
  Iff.rfl

/-- Pointwise non-diffusive backward transport PDE at `(τ, x)`:
`∂_τ ρ*(τ, x) = -∇·(ρ*(τ, ·) b̃(τ, ·))(x) + S(x) ρ*(τ, x)`. -/
def IsBackwardTransportPDEAt (ρStar : ℝ → E → ℝ) (bTilde : ℝ → E → E) (S : E → ℝ)
    (τ : ℝ) (x : E) : Prop :=
  deriv (fun s ↦ ρStar s x) τ =
    -TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • bTilde τ y) x + S x * ρStar τ x

/-- Unfolding equivalence for `IsBackwardTransportPDEAt`. -/
theorem isBackwardTransportPDEAt_iff (ρStar : ℝ → E → ℝ) (bTilde : ℝ → E → E) (S : E → ℝ)
    (τ : ℝ) (x : E) :
    IsBackwardTransportPDEAt ρStar bTilde S τ x ↔
      deriv (fun s ↦ ρStar s x) τ =
        -TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • bTilde τ y) x + S x * ρStar τ x :=
  Iff.rfl

/-- Equivalence between the forward Fokker-Planck equation at `T - τ` with source `S` and the
time-reversed Fokker-Planck equation at `τ` with negated source `-S`. -/
theorem isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg [FiniteDimensional ℝ E]
    {ρ : ℝ → E → ℝ} {f : E → E} {S : E → ℝ} {σ T τ : ℝ} {x : E}
    (hρ : DifferentiableAt ℝ (fun t ↦ ρ t x) (T - τ)) :
    IsForwardFokkerPlanckAt ρ f S σ (T - τ) x ↔
      IsTimeReversedFokkerPlanckAt (timeReverse ρ T) f (fun y ↦ -S y) σ τ x := by
  rw [isForwardFokkerPlanckAt_iff, isTimeReversedFokkerPlanckAt_iff, deriv_timeReverse hρ]
  have hlap : Δ (timeReverse ρ T τ) x = Δ (ρ (T - τ)) x := rfl
  simp only [timeReverse_apply, hlap]
  constructor <;> intro h <;> linarith

/-- Equivalence between the forward Fokker-Planck equation at `T - τ` and the time-reversed
Fokker-Planck equation at `τ` when the source vanishes at `x`. -/
theorem isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt [FiniteDimensional ℝ E]
    {ρ : ℝ → E → ℝ} {f : E → E} {S : E → ℝ} {σ T τ : ℝ} {x : E}
    (hρ : DifferentiableAt ℝ (fun t ↦ ρ t x) (T - τ)) (hS : S x = 0) :
    IsForwardFokkerPlanckAt ρ f S σ (T - τ) x ↔
      IsTimeReversedFokkerPlanckAt (timeReverse ρ T) f S σ τ x := by
  have hneg : -S x = S x := by simp [hS]
  rw [isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg hρ,
    isTimeReversedFokkerPlanckAt_iff, isTimeReversedFokkerPlanckAt_iff, hneg]

end PDEPredicates

section ScoreDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Score-based backward drift `b̃(τ, x) = -f(x) + (σ² / 2) ∇ log ρ*(τ, x)`. -/
noncomputable def scoreDrift (f : E → E) (σ : ℝ) (ρStar : ℝ → E → ℝ) (τ : ℝ) (x : E) : E :=
  -f x + (σ ^ 2 / 2) • ∇ (fun y ↦ Real.log (ρStar τ y)) x

/-- Evaluation formula for `scoreDrift`. -/
@[simp, grind =]
theorem scoreDrift_apply (f : E → E) (σ : ℝ) (ρStar : ℝ → E → ℝ) (τ : ℝ) (x : E) :
    scoreDrift f σ ρStar τ x = -f x + (σ ^ 2 / 2) • ∇ (fun y ↦ Real.log (ρStar τ y)) x := rfl

/-- Compatibility alias for `scoreDrift_apply`. -/
alias scoreDrift_def := scoreDrift_apply

/-- Quotient form of the backward drift `b̃(τ, x) = -f(x) + (σ² / (2 ρ*(τ, x))) ∇ ρ*(τ, x)`. -/
noncomputable def scoreDriftQuot (f : E → E) (σ : ℝ) (ρStar : ℝ → E → ℝ) (τ : ℝ) (x : E) : E :=
  -f x + (σ ^ 2 / (2 * ρStar τ x)) • ∇ (ρStar τ) x

/-- Evaluation formula for `scoreDriftQuot`. -/
@[simp, grind =]
theorem scoreDriftQuot_apply (f : E → E) (σ : ℝ) (ρStar : ℝ → E → ℝ) (τ : ℝ) (x : E) :
    scoreDriftQuot f σ ρStar τ x = -f x + (σ ^ 2 / (2 * ρStar τ x)) • ∇ (ρStar τ) x := rfl

/-- Compatibility alias for `scoreDriftQuot_apply`. -/
alias scoreDriftQuot_def := scoreDriftQuot_apply

/-- Where `ρ*(τ, x) > 0` and `ρ*(τ, ·)` is differentiable at `x`, the logarithmic score drift
equals the quotient drift `-f(x) + (σ² / (2 ρ*(τ, x))) ∇ ρ*(τ, x)`. -/
theorem scoreDrift_eq_scoreDriftQuot {f : E → E} {σ : ℝ} {ρStar : ℝ → E → ℝ} {τ : ℝ} {x : E}
    (hpos : 0 < ρStar τ x) (hρ : DifferentiableAt ℝ (ρStar τ) x) :
    scoreDrift f σ ρStar τ x = scoreDriftQuot f σ ρStar τ x := by
  have hlog : ∇ (fun y ↦ Real.log (ρStar τ y)) x = (ρStar τ x)⁻¹ • ∇ (ρStar τ) x := by
    have hf : HasFDerivAt (fun y ↦ Real.log (ρStar τ y))
        ((ρStar τ x)⁻¹ • fderiv ℝ (ρStar τ) x) x := hρ.hasFDerivAt.log hpos.ne'
    have hgrad_def : ∀ g : E → ℝ, ∇ g x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x) :=
      fun _ ↦ rfl
    rw [hgrad_def, hgrad_def, hf.fderiv, map_smul]
  rw [scoreDrift_apply, scoreDriftQuot_apply, hlog, smul_smul]
  congr 2
  field_simp [hpos.ne']

/-- Local identity `ρ*(τ, y) • b̃(τ, y) = -(ρ*(τ, y) • f y) + (σ² / 2) • ∇ ρ*(τ, y)` on a
neighborhood of `x` whenever `ρ*(τ, x) > 0` and `ρ*(τ, ·)` is `C²` at `x`. -/
theorem eventuallyEq_smul_scoreDrift {f : E → E} {σ : ℝ} {ρStar : ℝ → E → ℝ} {τ : ℝ} {x : E}
    (hpos : 0 < ρStar τ x) (hρ : ContDiffAt ℝ 2 (ρStar τ) x) :
    (fun y ↦ ρStar τ y • scoreDrift f σ ρStar τ y) =ᶠ[𝓝 x]
      fun y ↦ -(ρStar τ y • f y) + (σ ^ 2 / 2) • ∇ (ρStar τ) y := by
  have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < ρStar τ y :=
    continuousAt_const.eventually_lt hρ.continuousAt hpos
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρStar τ) y :=
    (hρ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  filter_upwards [hpos_ev, hdiff_ev] with y hy_pos hy_diff
  rw [scoreDrift_eq_scoreDriftQuot hy_pos hy_diff, scoreDriftQuot_apply, smul_add, smul_neg,
    smul_smul]
  have hcoef : ρStar τ y * (σ ^ 2 / (2 * ρStar τ y)) = σ ^ 2 / 2 := by
    field_simp [hy_pos.ne']
  rw [hcoef]

/-- Divergence absorption identity: where `ρ*(τ, x) > 0`, `ρ*(τ, ·)` is `C²` at `x`, and `f` is
differentiable at `x`, the backward Laplacian is absorbed into the score-based drift flux:
`-∇·(ρ* b̃)(x) = ∇·(ρ* f)(x) - (σ² / 2) Δ ρ*(x)`. -/
theorem divergence_absorption_identity {f : E → E} {σ : ℝ} {ρStar : ℝ → E → ℝ} {τ : ℝ} {x : E}
    (hpos : 0 < ρStar τ x) (hρ : ContDiffAt ℝ 2 (ρStar τ) x) (hf : DifferentiableAt ℝ f x) :
    -TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • scoreDrift f σ ρStar τ y) x =
      TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • f y) x - (σ ^ 2 / 2) * Δ (ρStar τ) x := by
  have hρ_diff : DifferentiableAt ℝ (ρStar τ) x := hρ.differentiableAt (by norm_num)
  have hρ_fderiv : DifferentiableAt ℝ (fderiv ℝ (ρStar τ)) x :=
    (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (∇ (ρStar τ)) x :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x hρ_fderiv
  have hf1 : HasFDerivAt (fun y ↦ -(ρStar τ y • f y))
      (-fderiv ℝ (fun y ↦ ρStar τ y • f y) x) x := (hρ_diff.smul hf).hasFDerivAt.neg
  have hf2 : HasFDerivAt (fun y ↦ (σ ^ 2 / 2) • ∇ (ρStar τ) y)
      ((σ ^ 2 / 2) • fderiv ℝ (∇ (ρStar τ)) x) x := hgrad_diff.hasFDerivAt.const_smul (σ ^ 2 / 2)
  have hfderiv_eq : fderiv ℝ (fun y ↦ ρStar τ y • scoreDrift f σ ρStar τ y) x =
      -(fderiv ℝ (fun y ↦ ρStar τ y • f y) x) +
        (σ ^ 2 / 2) • fderiv ℝ (∇ (ρStar τ)) x := by
    rw [(eventuallyEq_smul_scoreDrift hpos hρ).fderiv_eq]
    change fderiv ℝ ((fun y ↦ -(ρStar τ y • f y)) + fun y ↦ (σ ^ 2 / 2) • ∇ (ρStar τ) y) x = _
    rw [(hf1.add hf2).fderiv]
  have hdiv_eq : TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • scoreDrift f σ ρStar τ y) x =
      -TauCeti.PDE.pointwiseDiv (fun y ↦ ρStar τ y • f y) x +
        (σ ^ 2 / 2) * TauCeti.PDE.pointwiseDiv (∇ (ρStar τ)) x := by
    have hlin : (fderiv ℝ (fun y ↦ ρStar τ y • scoreDrift f σ ρStar τ y) x : E →ₗ[ℝ] E) =
        -(fderiv ℝ (fun y ↦ ρStar τ y • f y) x : E →ₗ[ℝ] E) +
          (σ ^ 2 / 2) • (fderiv ℝ (∇ (ρStar τ)) x : E →ₗ[ℝ] E) := by
      rw [hfderiv_eq]
      ext v
      simp
    rw [TauCeti.PDE.pointwiseDiv_apply, hlin, map_add, map_neg, map_smul, smul_eq_mul,
      ← TauCeti.PDE.pointwiseDiv_apply, ← TauCeti.PDE.pointwiseDiv_apply]
  rw [hdiv_eq, pointwiseDiv_gradient hρ]
  ring

/-- Equivalence between the time-reversed Fokker-Planck equation and the non-diffusive backward
transport equation driven by `scoreDrift f σ ρStar` at points where `ρ*(τ, x) > 0`. -/
theorem isTimeReversedFokkerPlanckAt_iff_isBackwardTransportPDEAt
    {f : E → E} {S : E → ℝ} {σ : ℝ} {ρStar : ℝ → E → ℝ} {τ : ℝ} {x : E}
    (hpos : 0 < ρStar τ x) (hρ : ContDiffAt ℝ 2 (ρStar τ) x) (hf : DifferentiableAt ℝ f x) :
    IsTimeReversedFokkerPlanckAt ρStar f S σ τ x ↔
      IsBackwardTransportPDEAt ρStar (scoreDrift f σ ρStar) S τ x := by
  rw [isTimeReversedFokkerPlanckAt_iff, isBackwardTransportPDEAt_iff,
    divergence_absorption_identity hpos hρ hf]

end ScoreDrift

section LagrangianFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Chain-rule decomposition along a trajectory `s ↦ (s, Φ s y)`: if `(s, z) ↦ ρ*(s, z)` is
differentiable at `(τ, Φ τ y)` and `HasDerivAt (fun s ↦ Φ s y) v τ`, then `s ↦ ρ*(s, Φ s y)` has
derivative `∂_τ ρ*(τ, Φ τ y) + ⟪∇ ρ*(τ, Φ τ y), v⟫_ℝ` at `τ`. -/
private theorem hasDerivAt_pullback_trajectory
    {ρStar : ℝ → E → ℝ} {Φ : ℝ → E → E} {τ : ℝ} {y : E} {v : E}
    (hΦ : HasDerivAt (fun s ↦ Φ s y) v τ)
    (hρ_joint : DifferentiableAt ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, Φ τ y)) :
    HasDerivAt (fun s ↦ ρStar s (Φ s y))
      (deriv (fun s ↦ ρStar s (Φ τ y)) τ + ⟪∇ (ρStar τ) (Φ τ y), v⟫_ℝ) τ ∧
      DifferentiableAt ℝ (ρStar τ) (Φ τ y) := by
  set x := Φ τ y
  have hγ : HasDerivAt (fun s : ℝ ↦ (s, Φ s y)) (1, v) τ := (hasDerivAt_id τ).prodMk hΦ
  have hcomp : HasDerivAt ((fun p : ℝ × E ↦ ρStar p.1 p.2) ∘ fun s : ℝ ↦ (s, Φ s y))
      (fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (1, v)) τ :=
    hρ_joint.hasFDerivAt.comp_hasDerivAt τ hγ
  have ht : HasDerivAt (fun s : ℝ ↦ ρStar s x)
      (fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (1, 0)) τ := by
    have hγt : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
    exact hρ_joint.hasFDerivAt.comp_hasDerivAt τ hγt
  have hx : HasFDerivAt (ρStar τ)
      ((fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hρ_joint.hasFDerivAt.comp x ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x))
  have hsplit : fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (1, v) =
      deriv (fun s ↦ ρStar s x) τ + ⟪∇ (ρStar τ) x, v⟫_ℝ := by
    have hmap : fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (1, v) =
        fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (1, 0) +
          fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (0, v) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    have hdx : ⟪∇ (ρStar τ) x, v⟫_ℝ =
        fderiv ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, x) (0, v) := by
      have hdiff_x : DifferentiableAt ℝ (ρStar τ) x := hx.differentiableAt
      rw [inner_gradient_left, hx.fderiv]
      rfl
    rw [hmap, ht.deriv, hdx]
  have hcomp' : HasDerivAt (fun s ↦ ρStar s (Φ s y))
      (deriv (fun s ↦ ρStar s x) τ + ⟪∇ (ρStar τ) x, v⟫_ℝ) τ := hsplit ▸ hcomp
  exact ⟨hcomp', hx.differentiableAt⟩

/-- Lagrangian transport identity along the backward characteristic flow `∂_τ Φ = b̃ ∘ Φ`:
`∂_τ (ρ* ∘ Φ) = (-∇·b̃ + S)(ρ* ∘ Φ)`. -/
theorem lagrangianPullback_hasDerivAt
    {ρStar : ℝ → E → ℝ} {bTilde : ℝ → E → E} {S : E → ℝ} {Φ : ℝ → E → E} {τ : ℝ} {y : E}
    (hΦ : HasDerivAt (fun s ↦ Φ s y) (bTilde τ (Φ τ y)) τ)
    (hρ_joint : DifferentiableAt ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, Φ τ y))
    (hb : DifferentiableAt ℝ (bTilde τ) (Φ τ y))
    (hpde : IsBackwardTransportPDEAt ρStar bTilde S τ (Φ τ y)) :
    HasDerivAt (fun s ↦ ρStar s (Φ s y))
      ((-TauCeti.PDE.pointwiseDiv (bTilde τ) (Φ τ y) + S (Φ τ y)) * ρStar τ (Φ τ y)) τ := by
  obtain ⟨hcomp, hρ_space⟩ := hasDerivAt_pullback_trajectory hΦ hρ_joint
  rw [isBackwardTransportPDEAt_iff, pointwiseDiv_smul_field hρ_space hb] at hpde
  convert hcomp using 1
  rw [hpde]
  ring

/-- Deterministic Lagrangian identity along `∂_τ Φ = -f ∘ Φ`:
`∂_τ (ρ* ∘ Φ) = -(σ² / 2) (Δ ρ*) ∘ Φ + (∇·f + S)(ρ* ∘ Φ)`, where `Δ` acts on `ρ*(τ, ·)` prior to
composition with `Φ`. -/
theorem deterministicLagrangian_hasDerivAt
    {ρStar : ℝ → E → ℝ} {f : E → E} {S : E → ℝ} {Φ : ℝ → E → E} {σ τ : ℝ} {y : E}
    (hΦ : HasDerivAt (fun s ↦ Φ s y) (-f (Φ τ y)) τ)
    (hρ_joint : DifferentiableAt ℝ (fun p : ℝ × E ↦ ρStar p.1 p.2) (τ, Φ τ y))
    (hρ_space : ContDiffAt ℝ 2 (ρStar τ) (Φ τ y))
    (hf : DifferentiableAt ℝ f (Φ τ y))
    (hpde : IsTimeReversedFokkerPlanckAt ρStar f S σ τ (Φ τ y)) :
    HasDerivAt (fun s ↦ ρStar s (Φ s y))
      (-(σ ^ 2 / 2) * Δ (ρStar τ) (Φ τ y) +
        (TauCeti.PDE.pointwiseDiv f (Φ τ y) + S (Φ τ y)) * ρStar τ (Φ τ y)) τ := by
  have hcomp := (hasDerivAt_pullback_trajectory hΦ hρ_joint).1
  rw [isTimeReversedFokkerPlanckAt_iff,
    pointwiseDiv_smul_field (hρ_space.differentiableAt (by norm_num)) hf] at hpde
  convert hcomp using 1
  rw [hpde, inner_neg_right]
  ring

end LagrangianFlow

section CounterexamplesAndWitnesses

/-- Two-dimensional Burgers velocity field `f(x₁, x₂) = (-x₁, 2 x₂)`. -/
def burgersFlow2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 0), 2 * x 1]

/-- Evaluation formula for `burgersFlow2D`. -/
@[simp, grind =]
theorem burgersFlow2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    burgersFlow2D x = WithLp.toLp 2 ![-(x 0), 2 * x 1] := rfl

/-- Explicit deterministic backward flow `Φ(τ, y) = (e^τ y₁, e^{-2τ} y₂)` solving
`∂_τ Φ = -burgersFlow2D ∘ Φ`. -/
noncomputable def burgersFlow2DTrajectory (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.exp τ * y 0, Real.exp (-2 * τ) * y 1]

/-- Evaluation formula for `burgersFlow2DTrajectory`. -/
@[simp, grind =]
theorem burgersFlow2DTrajectory_apply (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    burgersFlow2DTrajectory τ y =
      WithLp.toLp 2 ![Real.exp τ * y 0, Real.exp (-2 * τ) * y 1] := rfl

private theorem laplacian_const_add_const_mul_coord0_sq
    (a c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ a + c * (z 0) ^ 2) x₀ = 2 * c := by
  set p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ a + c * (z 0) ^ 2) =
      fun z ↦ a + c * (p0 z) ^ 2 := rfl
  have hf1 : ∀ z, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ a + c * (p0 w) ^ 2)
      ((2 * c * p0 z) • p0) z := by
    intro z
    have hp : HasFDerivAt p0 p0 z := p0.hasFDerivAt
    convert (hasFDerivAt_const a z).add ((hp.pow 2).const_mul c) using 1
    ext v
    simp [smul_eq_mul]
    ring
  have hfderiv1 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a + c * (p0 w) ^ 2) =
      fun z ↦ (2 * c * p0 z) • p0 := funext fun z ↦ (hf1 z).fderiv
  have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 * c * p0 z) • p0)
      (((2 * c) • p0).smulRight p0) x₀ := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * c * p0 z)
        ((2 * c) • p0) x₀ := by
      simpa [smul_eq_mul] using p0.hasFDerivAt.const_mul (2 * c)
    exact hlin.smul_const p0
  have hfd2 : DifferentiableAt ℝ
      (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a + c * (p0 w) ^ 2)) x₀ := by
    rw [hfderiv1]
    exact hf2.differentiableAt
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [hfun, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd2]
  have hsum : (∑ i : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a + c * (p0 w) ^ 2) y (b i))
        x₀ (b i)) =
      ∑ i : Fin 2, 2 * c * (b i 0) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun_i :
        (fun y ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a + c * (p0 w) ^ 2) y (b i)) =
        fun y ↦ (2 * c * p0 (b i)) * p0 y := by
      funext y
      rw [hfderiv1]
      simp [smul_eq_mul]
      ring
    have hfd_i : HasFDerivAt
        (fun y ↦ fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a + c * (p0 w) ^ 2) y (b i))
        ((2 * c * p0 (b i)) • p0) x₀ := by
      rw [hfun_i]
      simpa [smul_eq_mul] using p0.hasFDerivAt.const_mul (2 * c * p0 (b i))
    rw [hfd_i.fderiv]
    simp [p0, smul_eq_mul]
    ring
  rw [hsum, Fin.sum_univ_two]
  simp [b]

/-- Counterexample illustrating why the Laplacian in the deterministic Lagrangian reformulation
must act on `ρ*(τ, ·)` before composition with `Φ(τ, ·)`: for `f(x₁, x₂) = (-x₁, 2 x₂)`,
`Φ(τ, y) = (e^τ y₁, e^{-2τ} y₂)`, and strictly positive `ρ*(τ, x) = 1 + x₁²`, at `τ = 1, y = 0`,
`0 < ρ*(1, Φ(1, 0))` and `Δ (z ↦ ρ*(1, Φ(1, z))) 0 = 2 e² ≠ 2 = Δ (ρ* 1) (Φ 1 0)`. -/
theorem exists_counterexample_remark1_laplacianOrder :
    let f := burgersFlow2D
    let Φ := burgersFlow2DTrajectory
    let ρStar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _τ x ↦ 1 + (x 0) ^ 2
    (∀ τ y, HasDerivAt (fun s ↦ Φ s y) (-f (Φ τ y)) τ) ∧
      0 < ρStar 1 (Φ 1 0) ∧
      Δ (fun z ↦ ρStar 1 (Φ 1 z)) 0 = 2 * Real.exp 2 ∧
      Δ (ρStar 1) (Φ 1 0) = 2 ∧
      Δ (fun z ↦ ρStar 1 (Φ 1 z)) 0 ≠ Δ (ρStar 1) (Φ 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ y
    have h0 : HasDerivAt (fun s ↦ Real.exp s * y 0) (Real.exp τ * y 0) τ :=
      (Real.hasDerivAt_exp τ).mul_const (y 0)
    have h1 : HasDerivAt (fun s ↦ Real.exp (-2 * s) * y 1) (-2 * Real.exp (-2 * τ) * y 1) τ := by
      have hm : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-2 : ℝ)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * τ) * (-2)) τ :=
        (Real.hasDerivAt_exp (-2 * τ)).comp τ hm
      convert hexp.mul_const (y 1) using 1
      ring
    have hcomb : (fun s ↦ burgersFlow2DTrajectory s y) =
        fun s ↦ (Real.exp s * y 0) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
          (Real.exp (-2 * s) * y 1) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
      funext s
      ext i
      fin_cases i <;> simp [burgersFlow2DTrajectory]
    rw [hcomb]
    convert (h0.smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (h1.smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    ext i
    fin_cases i
    · simp [burgersFlow2D, burgersFlow2DTrajectory]
    · simp [burgersFlow2D, burgersFlow2DTrajectory]
      ring
  · dsimp only
    positivity
  · have hrew :
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + (burgersFlow2DTrajectory 1 z 0) ^ 2) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.exp 2 * (z 0) ^ 2 := by
      funext z
      simp [burgersFlow2DTrajectory, mul_pow, ← Real.exp_nat_mul]
    rw [hrew, laplacian_const_add_const_mul_coord0_sq]
  · have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (x 0) ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (1 : ℝ) * (x 0) ^ 2 := by
      funext x
      ring
    rw [hrew, laplacian_const_add_const_mul_coord0_sq]
    ring
  · have hrew1 :
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + (burgersFlow2DTrajectory 1 z 0) ^ 2) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.exp 2 * (z 0) ^ 2 := by
      funext z
      simp [burgersFlow2DTrajectory, mul_pow, ← Real.exp_nat_mul]
    have hrew2 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (x 0) ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (1 : ℝ) * (x 0) ^ 2 := by
      funext x
      ring
    rw [hrew1, laplacian_const_add_const_mul_coord0_sq, hrew2,
      laplacian_const_add_const_mul_coord0_sq]
    have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith

/-- Explicit counterexample showing that the time-reversal equivalence requires negating the
source term `S` (or `S x = 0`): for `ρ(t, x) = e^t`, `f = 0`, `S = 1`, `σ = 1 > 0`, `T = 2 > 0`,
`τ = 1 > 0`, and `t = T - τ = 1 > 0`, `IsForwardFokkerPlanckAt ρ f S 1 (2 - 1) 0` holds,
`IsTimeReversedFokkerPlanckAt (timeReverse ρ 2) f S 1 1 0` fails, and
`IsTimeReversedFokkerPlanckAt (timeReverse ρ 2) f (fun y ↦ -S y) 1 1 0` holds. -/
theorem exists_counterexample_timeReversal_sourceSign :
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t _x ↦ Real.exp t
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun _x ↦ 1
    0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (2 - 1 : ℝ) ∧
      IsForwardFokkerPlanckAt ρ f S 1 (2 - 1) 0 ∧
      ¬ IsTimeReversedFokkerPlanckAt (timeReverse ρ 2) f S 1 1 0 ∧
      IsTimeReversedFokkerPlanckAt (timeReverse ρ 2) f (fun y ↦ -S y) 1 1 0 := by
  have hfwd : IsForwardFokkerPlanckAt (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ Real.exp t) 0
      (fun _ ↦ (1 : ℝ)) 1 (2 - 1) 0 := by
    rw [isForwardFokkerPlanckAt_iff]
    have hderiv : deriv (fun s : ℝ ↦ Real.exp s) (2 - 1) = Real.exp (2 - 1) :=
      (Real.hasDerivAt_exp (2 - 1)).deriv
    have hdiv : TauCeti.PDE.pointwiseDiv (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 :=
      TauCeti.PDE.pointwiseDiv_const (0 : EuclideanSpace ℝ (Fin 2)) 0
    have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 - 1))
        (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      congrFun InnerProductSpace.laplacian_const 0
    simp only [Pi.zero_apply, smul_zero, hderiv, hdiv, hlap]
    ring
  refine ⟨by norm_num, by norm_num, by norm_num, hfwd, ?_, ?_⟩
  · intro hrev
    rw [isTimeReversedFokkerPlanckAt_iff] at hrev
    have hderiv : deriv (fun s : ℝ ↦ timeReverse (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦
        Real.exp t) 2 s 0) 1 = -Real.exp (2 - 1) :=
      (hasDerivAt_timeReverse (Real.hasDerivAt_exp (2 - 1))).deriv
    have hdiv : TauCeti.PDE.pointwiseDiv (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 :=
      TauCeti.PDE.pointwiseDiv_const (0 : EuclideanSpace ℝ (Fin 2)) 0
    have hlap : Δ (timeReverse (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ Real.exp t) 2 1)
        (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      congrFun InnerProductSpace.laplacian_const 0
    simp only [Pi.zero_apply, smul_zero] at hrev
    rw [hderiv, hdiv, hlap] at hrev
    simp only [timeReverse_apply] at hrev
    norm_num at hrev
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  · have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp t) (2 - 1) :=
      Real.differentiableAt_exp
    exact (isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt_neg hdiff).mp hfwd

/-- Standard 2D Gaussian density `ρ*(τ, x) = exp(-‖x‖² / 2)`. -/
noncomputable def stationaryGaussianDensity (_τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2)

/-- Evaluation formula for `stationaryGaussianDensity`. -/
@[simp, grind =]
theorem stationaryGaussianDensity_apply (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stationaryGaussianDensity τ x = Real.exp (-(‖x‖ ^ 2) / 2) := rfl

/-- Exponentially damped 2D Gaussian density `ρ*(τ, x) = exp(-τ - ‖x‖² / 2)`. -/
noncomputable def dampedGaussianDensity (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-τ - ‖x‖ ^ 2 / 2)

/-- Evaluation formula for `dampedGaussianDensity`. -/
@[simp, grind =]
theorem dampedGaussianDensity_apply (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dampedGaussianDensity τ x = Real.exp (-τ - ‖x‖ ^ 2 / 2) := rfl

/-- Linear Ornstein-Uhlenbeck inward drift `f(x) = -(1 / 2) • x` on `ℝ²`. -/
noncomputable def ornsteinUhlenbeckDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • x

/-- Evaluation formula for `ornsteinUhlenbeckDrift`. -/
@[simp, grind =]
theorem ornsteinUhlenbeckDrift_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ornsteinUhlenbeckDrift x = -(1 / 2 : ℝ) • x := rfl

private theorem hasFDerivAt_neg_norm_sq_div_two (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2 / 2) (-innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2 / 2) =
      (fun _ ↦ c) - fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    funext y
    simp only [Pi.sub_apply]
    ring
  have hlin : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - (1 / 2 : ℝ) • (2 • innerSL ℝ x) =
      -innerSL ℝ x := by
    ext v
    simp
  rw [hfn, ← hlin]
  exact (hasFDerivAt_const c x).sub (hnorm.const_mul (1 / 2 : ℝ))

private theorem gradient_neg_norm_sq_div_two (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2 / 2) x = -x := by
  have hlin : -innerSL ℝ x = innerSL ℝ (-x) := by
    ext v
    simp
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2 / 2)
      (innerSL ℝ (-x)) x := hlin ▸ hasFDerivAt_neg_norm_sq_div_two c x
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private theorem gradient_dampedGaussianDensity (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (dampedGaussianDensity τ) x = -(dampedGaussianDensity τ x) • x := by
  have hlin : Real.exp (-τ - ‖x‖ ^ 2 / 2) • (-innerSL ℝ x) =
      innerSL ℝ (-(dampedGaussianDensity τ x) • x) := by
    ext v
    simp [dampedGaussianDensity]
  have hfd : HasFDerivAt (dampedGaussianDensity τ)
      (innerSL ℝ (-(dampedGaussianDensity τ x) • x)) x :=
    hlin ▸ (hasFDerivAt_neg_norm_sq_div_two (-τ) x).exp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private theorem contDiff_dampedGaussianDensity (τ : ℝ) :
    ContDiff ℝ 2 (dampedGaussianDensity τ) := by
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ -τ - ‖y‖ ^ 2 / 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  exact h1.exp

private theorem hasDerivAt_dampedGaussianDensity_time (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ dampedGaussianDensity s x) (-dampedGaussianDensity τ x) τ := by
  have ht : HasDerivAt (fun s : ℝ ↦ -s - ‖x‖ ^ 2 / 2) (-1 - 0) τ :=
    (hasDerivAt_id τ).neg.sub (hasDerivAt_const τ (‖x‖ ^ 2 / 2))
  have hval : Real.exp (-τ - ‖x‖ ^ 2 / 2) * (-1 - 0) = -dampedGaussianDensity τ x := by
    simp [dampedGaussianDensity]
  exact hval ▸ (Real.hasDerivAt_exp (-τ - ‖x‖ ^ 2 / 2)).comp τ ht

/-- Non-vacuity witness on `ℝ²`: the damped Gaussian `ρ*(τ, x) = exp(-τ - ‖x‖² / 2)` with
`f(x) = -(1 / 2) • x`, `σ = 1`, and `S(x) = -1` is everywhere positive, `C²`, satisfies
`IsTimeReversedFokkerPlanckAt`, and has identically vanishing `scoreDrift`. -/
theorem dampedGaussian_witness (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < dampedGaussianDensity τ x ∧
      ContDiffAt ℝ 2 (dampedGaussianDensity τ) x ∧
      IsTimeReversedFokkerPlanckAt dampedGaussianDensity ornsteinUhlenbeckDrift
        (fun _ ↦ -(1 : ℝ)) 1 τ x ∧
      scoreDrift ornsteinUhlenbeckDrift 1 dampedGaussianDensity τ x = 0 := by
  refine ⟨Real.exp_pos _, (contDiff_dampedGaussianDensity τ).contDiffAt, ?_, ?_⟩
  · rw [isTimeReversedFokkerPlanckAt_iff]
    have hderiv : deriv (fun s ↦ dampedGaussianDensity s x) τ = -dampedGaussianDensity τ x :=
      (hasDerivAt_dampedGaussianDensity_time τ x).deriv
    have hflux : (fun y ↦ dampedGaussianDensity τ y • ornsteinUhlenbeckDrift y) =
        fun y ↦ (1 / 2 : ℝ) • ∇ (dampedGaussianDensity τ) y := by
      funext y
      rw [gradient_dampedGaussianDensity, ornsteinUhlenbeckDrift_apply, smul_smul, smul_smul]
      congr 1
      ring
    have hdiv_flux : TauCeti.PDE.pointwiseDiv
        (fun y ↦ dampedGaussianDensity τ y • ornsteinUhlenbeckDrift y) x =
        (1 / 2 : ℝ) * Δ (dampedGaussianDensity τ) x := by
      have hgrad_diff : DifferentiableAt ℝ (∇ (dampedGaussianDensity τ)) x := by
        have hfd : DifferentiableAt ℝ (fderiv ℝ (dampedGaussianDensity τ)) x :=
          ((contDiff_dampedGaussianDensity τ).contDiffAt.fderiv_right (m := 1)
            (by norm_num)).differentiableAt (by norm_num)
        exact (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.differentiableAt.comp x hfd
      have hsmul_fd : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) • ∇ (dampedGaussianDensity τ) y) x =
          (1 / 2 : ℝ) • fderiv ℝ (∇ (dampedGaussianDensity τ)) x :=
        (hgrad_diff.hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv
      have hlin : (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) • ∇ (dampedGaussianDensity τ) y) x :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (1 / 2 : ℝ) • (fderiv ℝ (∇ (dampedGaussianDensity τ)) x :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
        rw [hsmul_fd]
        ext v
        simp
      rw [hflux, TauCeti.PDE.pointwiseDiv_apply, hlin, map_smul, smul_eq_mul,
        ← TauCeti.PDE.pointwiseDiv_apply,
        pointwiseDiv_gradient (contDiff_dampedGaussianDensity τ).contDiffAt]
    rw [hderiv, hdiv_flux]
    ring
  · have hlog : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (dampedGaussianDensity τ y)) =
        fun y ↦ -τ - ‖y‖ ^ 2 / 2 := by
      funext y
      exact Real.log_exp _
    rw [scoreDrift_apply, hlog, gradient_neg_norm_sq_div_two (-τ) x, ornsteinUhlenbeckDrift_apply]
    simp

private theorem stationaryGaussian_timeReversed (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsTimeReversedFokkerPlanckAt stationaryGaussianDensity ornsteinUhlenbeckDrift
      (fun _ ↦ 0) 1 τ x := by
  have hstat : stationaryGaussianDensity = fun _ ↦ dampedGaussianDensity 0 := by
    funext s y
    simp [stationaryGaussianDensity, dampedGaussianDensity, neg_div]
  obtain ⟨_, _, hrev, _⟩ := dampedGaussian_witness 0 x
  rw [isTimeReversedFokkerPlanckAt_iff]
  rw [isTimeReversedFokkerPlanckAt_iff] at hrev
  have h0 : deriv (fun s ↦ dampedGaussianDensity s x) 0 = -dampedGaussianDensity 0 x :=
    (hasDerivAt_dampedGaussianDensity_time 0 x).deriv
  have hdiff_cancel : TauCeti.PDE.pointwiseDiv
      (fun y ↦ dampedGaussianDensity 0 y • ornsteinUhlenbeckDrift y) x -
      1 ^ 2 / 2 * Δ (dampedGaussianDensity 0) x = 0 := by
    linarith
  have hderiv_stat : deriv (fun s ↦ stationaryGaussianDensity s x) τ = 0 := by
    simp [stationaryGaussianDensity]
  rw [hderiv_stat, hstat, zero_mul, add_zero]
  exact hdiff_cancel.symm

/-- Non-vacuity witness for the sourceless stationary Gaussian `ρ*(τ, x) = exp(-‖x‖² / 2)` with
`f(x) = -(1 / 2) • x`, `σ = 1`, and `S = 0`: satisfies both forward and time-reversed Fokker-Planck
equations and has vanishing `scoreDrift`. -/
theorem stationaryGaussian_witness (t τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < stationaryGaussianDensity τ x ∧
      ContDiffAt ℝ 2 (stationaryGaussianDensity τ) x ∧
      IsForwardFokkerPlanckAt stationaryGaussianDensity ornsteinUhlenbeckDrift (fun _ ↦ 0) 1 t x ∧
      IsTimeReversedFokkerPlanckAt stationaryGaussianDensity ornsteinUhlenbeckDrift
        (fun _ ↦ 0) 1 τ x ∧
      scoreDrift ornsteinUhlenbeckDrift 1 stationaryGaussianDensity τ x = 0 := by
  have hstat : stationaryGaussianDensity = fun _ ↦ dampedGaussianDensity 0 := by
    funext s y
    simp [stationaryGaussianDensity, dampedGaussianDensity, neg_div]
  obtain ⟨hpos, hcont, _, hscore⟩ := dampedGaussian_witness 0 x
  refine ⟨by simpa [hstat] using hpos, by simpa [hstat] using hcont, ?_,
    stationaryGaussian_timeReversed τ x, by simpa [hstat] using hscore⟩
  have hdiff : DifferentiableAt ℝ (fun s ↦ stationaryGaussianDensity s x) (0 - (-t)) :=
    differentiableAt_const _
  have heq : timeReverse stationaryGaussianDensity 0 = stationaryGaussianDensity := by
    funext s y
    simp [timeReverse, stationaryGaussianDensity]
  have hrev_neg : IsTimeReversedFokkerPlanckAt (timeReverse stationaryGaussianDensity 0)
      ornsteinUhlenbeckDrift (fun _ ↦ 0) 1 (-t) x := by
    rw [heq]
    exact stationaryGaussian_timeReversed (-t) x
  have hiff := isForwardFokkerPlanckAt_iff_isTimeReversedFokkerPlanckAt
    (ρ := stationaryGaussianDensity) (f := ornsteinUhlenbeckDrift) (S := fun _ ↦ 0)
    (σ := 1) (T := 0) (τ := -t) (x := x) hdiff rfl
  have hfwd : IsForwardFokkerPlanckAt stationaryGaussianDensity ornsteinUhlenbeckDrift
      (fun _ ↦ 0) 1 (0 - -t) x := hiff.mpr hrev_neg
  simpa using hfwd

/-- Non-vacuity witness for the Lagrangian pullback identities on `ℝ²` with
`stationaryGaussianDensity`, `ornsteinUhlenbeckDrift`, `σ = 1`, and `S = 0`: instantiates both
`lagrangianPullback_hasDerivAt` along the stationary score-characteristic flow `Ψ(τ, y) = y`
(where `scoreDrift = 0`) and `deterministicLagrangian_hasDerivAt` along the expanding
deterministic flow `Φ(τ, y) = exp(τ / 2) • y` solving `∂_τ Φ = -f ∘ Φ`. -/
theorem witness_lagrangianPullback (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    let bTilde := scoreDrift ornsteinUhlenbeckDrift 1 stationaryGaussianDensity
    let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _s z ↦ z
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s z ↦ Real.exp (s / 2) • z
    HasDerivAt (fun s ↦ Ψ s y) (bTilde τ (Ψ τ y)) τ ∧
      HasDerivAt (fun s ↦ stationaryGaussianDensity s (Ψ s y))
        ((-TauCeti.PDE.pointwiseDiv (bTilde τ) (Ψ τ y) + S (Ψ τ y)) *
          stationaryGaussianDensity τ (Ψ τ y)) τ ∧
      HasDerivAt (fun s ↦ stationaryGaussianDensity s (Ψ s y)) 0 τ ∧
      HasDerivAt (fun s ↦ Φ s y) (-ornsteinUhlenbeckDrift (Φ τ y)) τ ∧
      HasDerivAt (fun s ↦ stationaryGaussianDensity s (Φ s y))
        (-((1 : ℝ) ^ 2 / 2) * Δ (stationaryGaussianDensity τ) (Φ τ y) +
          (TauCeti.PDE.pointwiseDiv ornsteinUhlenbeckDrift (Φ τ y) + S (Φ τ y)) *
            stationaryGaussianDensity τ (Φ τ y)) τ ∧
      HasDerivAt (fun s ↦ stationaryGaussianDensity s (Φ s y))
        (-(‖Φ τ y‖ ^ 2 / 2) * stationaryGaussianDensity τ (Φ τ y)) τ := by
  dsimp only
  have hb_zero : scoreDrift ornsteinUhlenbeckDrift 1 stationaryGaussianDensity τ = fun _ ↦ 0 := by
    funext z
    exact (stationaryGaussian_witness τ τ z).2.2.2.2
  have hρ_joint : ∀ z : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ stationaryGaussianDensity p.1 p.2) (τ, z) := by
    intro z
    have hnorm : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) :=
      (contDiff_norm_sq (n := 2) ℝ).differentiable (by norm_num)
    have hsnd : Differentiable ℝ
        (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      differentiable_snd
    have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ stationaryGaussianDensity p.1 p.2) =
        fun p ↦ Real.exp (-(‖p.2‖ ^ 2) * (1 / 2)) := by
      funext p
      simp [stationaryGaussianDensity, div_eq_mul_inv]
    rw [hfn]
    exact (((hnorm z).comp (τ, z) hsnd.differentiableAt).fun_neg.mul_const (1 / 2 : ℝ)).exp
  have hf_diff : ∀ z : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ ornsteinUhlenbeckDrift z := by
    intro z
    have hdiff : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) • w) :=
      differentiable_id.const_smul (-(1 / 2 : ℝ))
    exact hdiff z
  have hΨ : HasDerivAt (fun _ : ℝ ↦ y)
      (scoreDrift ornsteinUhlenbeckDrift 1 stationaryGaussianDensity τ y) τ := by
    rw [hb_zero]
    exact hasDerivAt_const τ y
  have hb_diff : DifferentiableAt ℝ
      (scoreDrift ornsteinUhlenbeckDrift 1 stationaryGaussianDensity τ) y := by
    rw [hb_zero]
    exact differentiableAt_const 0
  obtain ⟨hpos_y, hcont_y, _, hrev_y, _⟩ := stationaryGaussian_witness τ τ y
  have hpde_Ψ : IsBackwardTransportPDEAt stationaryGaussianDensity
      (scoreDrift ornsteinUhlenbeckDrift 1 stationaryGaussianDensity) (fun _ ↦ 0) τ y :=
    (isTimeReversedFokkerPlanckAt_iff_isBackwardTransportPDEAt hpos_y hcont_y (hf_diff y)).mp hrev_y
  have hlag1 := lagrangianPullback_hasDerivAt (Φ := fun _s z ↦ z) hΨ (hρ_joint y) hb_diff hpde_Ψ
  have hlag1_zero : HasDerivAt (fun _ : ℝ ↦ stationaryGaussianDensity τ y) 0 τ :=
    hasDerivAt_const τ (stationaryGaussianDensity τ y)
  have hΦ : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2) • y)
      (-ornsteinUhlenbeckDrift (Real.exp (τ / 2) • y)) τ := by
    have hdiv2 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) τ := by
      simpa using (hasDerivAt_id τ).div_const (2 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (τ / 2) * (1 / 2)) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (τ / 2)).comp τ hdiv2
    convert hexp.smul_const y using 1
    rw [ornsteinUhlenbeckDrift_apply, neg_smul, neg_neg, smul_smul]
    ring_nf
  obtain ⟨_, hcont_Φ, _, hrev_Φ, _⟩ := stationaryGaussian_witness τ τ (Real.exp (τ / 2) • y)
  have hlag2 := deterministicLagrangian_hasDerivAt hΦ (hρ_joint (Real.exp (τ / 2) • y))
    hcont_Φ (hf_diff (Real.exp (τ / 2) • y)) hrev_Φ
  have hlag2_eval : HasDerivAt (fun s : ℝ ↦ stationaryGaussianDensity s (Real.exp (s / 2) • y))
      (-(‖Real.exp (τ / 2) • y‖ ^ 2 / 2) *
        stationaryGaussianDensity τ (Real.exp (τ / 2) • y)) τ := by
    have hfun : (fun s : ℝ ↦ stationaryGaussianDensity s (Real.exp (s / 2) • y)) =
        fun s : ℝ ↦ Real.exp (-(Real.exp s * ‖y‖ ^ 2) / 2) := by
      funext s
      simp only [stationaryGaussianDensity_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
      ring_nf
    have harg : HasDerivAt (fun s : ℝ ↦ -(Real.exp s * ‖y‖ ^ 2) / 2)
        (-(Real.exp τ * ‖y‖ ^ 2) / 2) τ :=
      ((Real.hasDerivAt_exp τ).mul_const (‖y‖ ^ 2)).neg.div_const (2 : ℝ)
    rw [hfun]
    convert harg.exp using 1
    simp only [stationaryGaussianDensity_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    ring_nf
  exact ⟨hΨ, hlag1, hlag1_zero, hΦ, hlag2, hlag2_eval⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2602_01071
