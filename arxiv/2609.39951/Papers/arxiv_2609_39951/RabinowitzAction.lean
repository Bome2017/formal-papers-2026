module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.VectorField.AddCircle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy

/-!
# The Rabinowitz Action Functional

This module formalizes the smooth free loop space, exact symplectic conventions, the Rabinowitz
action functional, its critical-point equations and regime classification (`τ = 0`, `τ > 0`,
`τ < 0`), the complete first-variation characterization via Stokes' theorem, circle
reparametrization invariance, time-reversal involution anti-invariance, and invariance under exact
changes of primitive under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_39951.SmoothLoopSpace`: the smooth free loop space
  `ContMDiffMap 𝓘(ℝ, ℝ) I (AddCircle (1 : ℝ)) M ∞`.
* `Papers.arxiv_2609_39951.IsExactSymplecticForm`: predicate that `σ` is symplectic and
  `σ = dα`.
* `Papers.arxiv_2609_39951.rabinowitzHamVectorField`: the Hamiltonian vector field `X_H`
  determined by `dH = σ(·, X_H)`.
* `Papers.arxiv_2609_39951.rabinowitzAction`: the Rabinowitz action functional
  `𝒜^H(v, τ) = ∫_{S¹} v^* α - τ ∫_0^1 H(v(t)) dt`.
* `Papers.arxiv_2609_39951.IsRabinowitzCriticalPoint`: the critical-point equations
  `∂_t v(t) = τ X_H(v(t))` and `H(v(t)) = 0`, together with their regime classification (`τ = 0`,
  `τ > 0`, `τ < 0`) and first-variation equivalence
  `Papers.arxiv_2609_39951.isRabinowitzCriticalPoint_iff_deriv_variation_eq_zero`.
* `Papers.arxiv_2609_39951.reparamLoop`, `Papers.arxiv_2609_39951.reparamPair`,
  `Papers.arxiv_2609_39951.rabinowitzInvolution`: domain circle reparametrization and
  time-reversal involution, with invariance `rabinowitzAction_reparamPair`, anti-invariance
  `rabinowitzAction_involution`, dihedral law `rabinowitzInvolution_reparamPair`, and primitive
  independence `rabinowitzAction_eq_of_sub_eq_mextDeriv`.

## Source correspondence

* `rabquant16.tex`, Section 2 ("The Rabinowitz action functional",
  lines 157–216).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2609_39951

/-- Instance witnessing `0 < (1 : ℝ)` for the unit-period circle `AddCircle (1 : ℝ)`. -/
instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Section 2: Smooth free loop space and exact symplectic conventions -/

section SmoothLoopSpace

variable {Eₘ Hₘ : Type*} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]
  [TopologicalSpace Hₘ] (I : ModelWithCorners ℝ Eₘ Hₘ)

/-- The smooth free loop space `𝓛_M = C^∞(S¹, M)` on the unit circle `S¹ = ℝ / ℤ`. -/
abbrev SmoothLoopSpace (M : Type*) [TopologicalSpace M] [ChartedSpace Hₘ M] : Type _ :=
  ContMDiffMap 𝓘(ℝ, ℝ) I (AddCircle (1 : ℝ)) M ∞

variable {I} {M : Type*} [TopologicalSpace M] [ChartedSpace Hₘ M]

/-- Two smooth loops are equal if and only if they agree at every point of `AddCircle (1 : ℝ)`. -/
@[ext]
theorem SmoothLoopSpace.ext {v₁ v₂ : SmoothLoopSpace I M}
    (h : ∀ x : AddCircle (1 : ℝ), v₁ x = v₂ x) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- Two smooth loops are equal when their lifts to `ℝ` agree everywhere. -/
theorem SmoothLoopSpace.ext_real {v₁ v₂ : SmoothLoopSpace I M}
    (h : ∀ t : ℝ, v₁ (t : AddCircle (1 : ℝ)) = v₂ (t : AddCircle (1 : ℝ))) : v₁ = v₂ := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h t

/-- The `1`-periodic smooth lift `ℝ → M` of a smooth free loop `v : SmoothLoopSpace I M`. -/
def loopLift (v : SmoothLoopSpace I M) (t : ℝ) : M :=
  v (t : AddCircle (1 : ℝ))

/-- Unfolding formula for `loopLift`. -/
theorem loopLift_def (v : SmoothLoopSpace I M) :
    loopLift v = fun t : ℝ ↦ v (t : AddCircle (1 : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem loopLift_apply (v : SmoothLoopSpace I M) (t : ℝ) :
    loopLift v t = v (t : AddCircle (1 : ℝ)) :=
  (rfl)

/-- The real lift of a smooth loop is `1`-periodic. -/
theorem periodic_loopLift (v : SmoothLoopSpace I M) :
    Function.Periodic (loopLift v) 1 := by
  intro t
  simp [loopLift]

@[grind =]
theorem loopLift_add_one (v : SmoothLoopSpace I M) (t : ℝ) :
    loopLift v (t + 1) = loopLift v t :=
  periodic_loopLift v t

theorem loopLift_one_eq_zero (v : SmoothLoopSpace I M) :
    loopLift v 1 = loopLift v 0 := by
  simpa using loopLift_add_one v 0

/-- The real lift of a smooth loop on `AddCircle (1 : ℝ)` is smooth on `ℝ`. -/
theorem contMDiff_loopLift (v : SmoothLoopSpace I M) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift v) :=
  v.contMDiff.comp (AddCircle.contMDiff_coe (1 : ℝ) ∞)

/-- Constructor building a smooth loop from a smooth `1`-periodic curve `γ : ℝ → M`. -/
def mkSmoothLoop (γ : ℝ → M) (hper : Function.Periodic γ 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) : SmoothLoopSpace I M :=
  ⟨hper.lift, by
    rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl]
    have hcomp : hper.lift ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = γ :=
      funext fun t ↦ Function.Periodic.lift_coe hper t
    rwa [hcomp]⟩

@[simp, grind =]
theorem mkSmoothLoop_coe (γ : ℝ → M) (hper : Function.Periodic γ 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    mkSmoothLoop γ hper hγ (t : AddCircle (1 : ℝ)) = γ t :=
  Function.Periodic.lift_coe hper t

@[simp, grind =]
theorem loopLift_mkSmoothLoop (γ : ℝ → M) (hper : Function.Periodic γ 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    loopLift (mkSmoothLoop γ hper hγ) = γ :=
  funext (mkSmoothLoop_coe γ hper hγ)

/-- Constant smooth loop at `x₀ : M`. -/
def constSmoothLoop (x₀ : M) : SmoothLoopSpace I M :=
  ⟨fun _ ↦ x₀, contMDiff_const⟩

@[simp, grind =]
theorem constSmoothLoop_apply (x₀ : M) (t : AddCircle (1 : ℝ)) :
    constSmoothLoop (I := I) x₀ t = x₀ :=
  (rfl)

@[simp, grind =]
theorem loopLift_constSmoothLoop (x₀ : M) :
    loopLift (constSmoothLoop (I := I) x₀) = fun _ ↦ x₀ :=
  (rfl)

end SmoothLoopSpace

/-! ### Exact symplectic forms and Hamiltonian vector field convention -/

section ExactSymplecticAndAction

variable {Eₘ Hₘ M : Type*} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]
  [TopologicalSpace Hₘ] {I : ModelWithCorners ℝ Eₘ Hₘ}
  [TopologicalSpace M] [ChartedSpace Hₘ M] [IsManifold I ∞ M]

/-- Predicate that a smooth two-form `σ` is exact symplectic with primitive one-form `α`:
`σ` is symplectic and `σ = dα`. -/
def IsExactSymplecticForm (σ : TauCeti.SmoothTwoForm I M)
    (α : TauCeti.SmoothForm I M ℝ 1) : Prop :=
  σ.IsSymplectic ∧ σ.1 = TauCeti.mextDeriv α.1

/-- Unfolding formula for `IsExactSymplecticForm`. -/
theorem isExactSymplecticForm_def (σ : TauCeti.SmoothTwoForm I M)
    (α : TauCeti.SmoothForm I M ℝ 1) :
    IsExactSymplecticForm σ α ↔ σ.IsSymplectic ∧ σ.1 = TauCeti.mextDeriv α.1 :=
  Iff.rfl

@[simp, grind =]
theorem isExactSymplecticForm_iff (σ : TauCeti.SmoothTwoForm I M)
    (α : TauCeti.SmoothForm I M ℝ 1) :
    IsExactSymplecticForm σ α ↔ σ.IsSymplectic ∧ σ.1 = TauCeti.mextDeriv α.1 :=
  Iff.rfl

theorem IsExactSymplecticForm.isSymplectic {σ : TauCeti.SmoothTwoForm I M}
    {α : TauCeti.SmoothForm I M ℝ 1} (h : IsExactSymplecticForm σ α) :
    σ.IsSymplectic :=
  h.1

theorem IsExactSymplecticForm.isNondegenerate {σ : TauCeti.SmoothTwoForm I M}
    {α : TauCeti.SmoothForm I M ℝ 1} (h : IsExactSymplecticForm σ α) :
    σ.IsNondegenerate :=
  h.1.isNondegenerate

theorem IsExactSymplecticForm.eq_mextDeriv {σ : TauCeti.SmoothTwoForm I M}
    {α : TauCeti.SmoothForm I M ℝ 1} (h : IsExactSymplecticForm σ α) :
    σ.1 = TauCeti.mextDeriv α.1 :=
  h.2

/-- The Hamiltonian vector field `X_H` determined by the sign convention `dH = σ(·, X_H)`,
which is opposite to `ι_{X_H} σ = dH`. -/
def rabinowitzHamVectorField (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ) (x : M) :
    TangentSpace I x :=
  -σ.hamiltonianVectorField H x

/-- Unfolding formula for `rabinowitzHamVectorField`. -/
theorem rabinowitzHamVectorField_def (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ) (x : M) :
    rabinowitzHamVectorField σ H x = -σ.hamiltonianVectorField H x :=
  (rfl)

@[grind =]
theorem rabinowitzHamVectorField_apply (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ) (x : M) :
    rabinowitzHamVectorField σ H x = -σ.hamiltonianVectorField H x :=
  (rfl)

@[simp]
theorem rabinowitzHamVectorField_const (σ : TauCeti.SmoothTwoForm I M) (c : ℝ) (x : M) :
    rabinowitzHamVectorField σ (fun _ ↦ c) x = 0 := by
  simp [rabinowitzHamVectorField_def]

/-- Characterization `σ_x(u, X_H(x)) = dH_x(u)` on a finite-dimensional nondegenerate manifold. -/
theorem eval₂_rabinowitzHamVectorField [FiniteDimensional ℝ Eₘ]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (H : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    σ.eval₂ x u (rabinowitzHamVectorField σ H x) = mvfderiv I H x u := by
  rw [rabinowitzHamVectorField_def, TauCeti.SmoothBundleForm.eval₂_neg_right,
    TauCeti.SmoothBundleForm.eval₂_swap, neg_neg, hσ.eval₂_hamiltonianVectorField]

/-- Contraction on the left gives `σ_x(X_H(x), u) = -dH_x(u)`. -/
theorem eval₂_rabinowitzHamVectorField_left [FiniteDimensional ℝ Eₘ]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (H : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    σ.eval₂ x (rabinowitzHamVectorField σ H x) u = -mvfderiv I H x u := by
  rw [TauCeti.SmoothBundleForm.eval₂_swap, eval₂_rabinowitzHamVectorField hσ]

/-- Uniqueness of `rabinowitzHamVectorField` from the defining equation `dH = σ(·, X)`. -/
theorem eq_rabinowitzHamVectorField_iff [FiniteDimensional ℝ Eₘ]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x} :
    (∀ x u, σ.eval₂ x u (X x) = mvfderiv I H x u) ↔ X = rabinowitzHamVectorField σ H := by
  constructor
  · intro hX
    have hneg : σ.IsHamiltonianVectorField H (-X) :=
      TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ by
        rw [Pi.neg_apply, TauCeti.SmoothBundleForm.eval₂_neg_left,
          TauCeti.SmoothBundleForm.eval₂_swap, neg_neg, hX x v]
    have heq := (hσ.isHamiltonianVectorField_iff_eq).mp hneg
    funext x
    have hx := congrFun heq x
    rw [Pi.neg_apply] at hx
    rw [rabinowitzHamVectorField_def, ← hx, neg_neg]
  · rintro rfl x u
    exact eval₂_rabinowitzHamVectorField hσ H x u

/-- Conservation of energy `dH_x(X_H(x)) = 0`. -/
theorem mvfderiv_rabinowitzHamVectorField_self [FiniteDimensional ℝ Eₘ]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (H : M → ℝ) (x : M) :
    mvfderiv I H x (rabinowitzHamVectorField σ H x) = 0 := by
  rw [← eval₂_rabinowitzHamVectorField hσ H x, TauCeti.SmoothBundleForm.eval₂_self]

/-! ### The Rabinowitz action functional -/

/-- The Rabinowitz action functional
`𝒜^H(v, τ) = ∫_{S¹} v^* α - τ ∫_0^1 H(v(t)) dt`
on `SmoothLoopSpace I M × ℝ`. -/
def rabinowitzAction (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (p : SmoothLoopSpace I M × ℝ) : ℝ :=
  TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
      (TauCeti.SmoothForm.mpullback p.1 p.1.contMDiff α).1 -
    p.2 * ∫ t in (0 : ℝ)..1, H (p.1 (t : AddCircle (1 : ℝ)))

/-- Unfolding formula for `rabinowitzAction`. -/
theorem rabinowitzAction_def (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzAction α H p =
      TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
          (TauCeti.SmoothForm.mpullback p.1 p.1.contMDiff α).1 -
        p.2 * ∫ t in (0 : ℝ)..1, H (p.1 (t : AddCircle (1 : ℝ))) :=
  (rfl)

@[grind =]
theorem rabinowitzAction_mk (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (v : SmoothLoopSpace I M) (τ : ℝ) :
    rabinowitzAction α H (v, τ) =
      TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
          (TauCeti.SmoothForm.mpullback v v.contMDiff α).1 -
        τ * ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) :=
  (rfl)

/-- The top-form integral `∫_{S¹} v^* α` over `AddCircle (1 : ℝ)` equals the line integral
`pathIntegral α.1 (t ↦ v [t]) 0 1` over one unit period. -/
theorem integralTopForm_mpullback_eq_pathIntegral (α : TauCeti.SmoothForm I M ℝ 1)
    (v : SmoothLoopSpace I M) :
    TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
        (TauCeti.SmoothForm.mpullback v v.contMDiff α).1 =
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 := by
  let φ : TauCeti.SmoothForm 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) ℝ 1 :=
    TauCeti.SmoothForm.mpullback v v.contMDiff α
  have hc : IsCompact (_root_.tsupport (α := ℝ [⋀^Fin 1]→L[ℝ] ℝ) φ.1) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hint : TauCeti.IntegrableTopForm φ.1 :=
    φ.isSmoothForm.integrableTopForm hc (Module.Basis.singleton (Fin 1) ℝ)
  rw [AddCircle.integralTopForm_eq_setIntegral (1 : ℝ) hint 0, zero_add]
  have hpath : TauCeti.pathIntegral φ.1 ((↑) : ℝ → AddCircle (1 : ℝ)) 0 1 =
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 := by
    have hvdiff : ∀ t ∈ uIcc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) I v (t : AddCircle (1 : ℝ)) :=
      fun t _ ↦ (v.contMDiff _).mdifferentiableAt (by simp)
    have hcdiff : ∀ t ∈ uIcc (0 : ℝ) 1,
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) t :=
      fun t _ ↦ (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).mdifferentiableAt
    change TauCeti.pathIntegral (TauCeti.SmoothForm.mpullback v v.contMDiff α).1
        ((↑) : ℝ → AddCircle (1 : ℝ)) 0 1 =
      TauCeti.pathIntegral α.1 (v ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) 0 1
    rw [TauCeti.SmoothForm.coe_mpullback]
    exact TauCeti.pathIntegral_mpullback α.1 hvdiff hcdiff
  rw [← hpath, TauCeti.pathIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]
  refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
  simp only [TauCeti.Manifold.curveVelocity_apply, AddCircle.mfderiv_coe]
  rfl

/-- Explicit period-integral representation of `rabinowitzAction` in terms of `pathIntegral`. -/
theorem rabinowitzAction_eq_pathIntegral (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (v : SmoothLoopSpace I M) (τ : ℝ) :
    rabinowitzAction α H (v, τ) =
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 -
        τ * ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) := by
  rw [rabinowitzAction_mk, integralTopForm_mpullback_eq_pathIntegral]

/-- Explicit interval-integral representation of `rabinowitzAction`. -/
theorem rabinowitzAction_eq_intervalIntegral (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (v : SmoothLoopSpace I M) (τ : ℝ) :
    rabinowitzAction α H (v, τ) =
      (∫ t in (0 : ℝ)..1,
        α.1 (v (t : AddCircle (1 : ℝ)))
          fun _ ↦ TauCeti.Manifold.curveVelocity I (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t) -
        τ * ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) := by
  rw [rabinowitzAction_eq_pathIntegral, TauCeti.pathIntegral_def]

@[simp]
theorem rabinowitzAction_constSmoothLoop (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (x₀ : M) (τ : ℝ) :
    rabinowitzAction α H (constSmoothLoop x₀, τ) = -τ * H x₀ := by
  rw [rabinowitzAction_eq_pathIntegral]
  simp

/-! ### Critical-point equations, regimes, and first-variation characterization -/

/-- A pair `(v, τ) ∈ 𝓛_M × ℝ` is a critical point of the Rabinowitz action functional for `(σ, H)`
when `∂_t v(t) = τ X_H(v(t))` for all `t ∈ ℝ` and `H(v(x)) = 0` for all `x ∈ S¹`. -/
def IsRabinowitzCriticalPoint (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ)
    (p : SmoothLoopSpace I M × ℝ) : Prop :=
  (∀ t : ℝ, TauCeti.Manifold.curveVelocity I (fun s : ℝ ↦ p.1 (s : AddCircle (1 : ℝ))) t =
      p.2 • rabinowitzHamVectorField σ H (p.1 (t : AddCircle (1 : ℝ)))) ∧
    ∀ x : AddCircle (1 : ℝ), H (p.1 x) = 0

/-- Unfolding formula for `IsRabinowitzCriticalPoint`. -/
theorem isRabinowitzCriticalPoint_def (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ)
    (p : SmoothLoopSpace I M × ℝ) :
    IsRabinowitzCriticalPoint σ H p ↔
      (∀ t : ℝ, TauCeti.Manifold.curveVelocity I (fun s : ℝ ↦ p.1 (s : AddCircle (1 : ℝ))) t =
          p.2 • rabinowitzHamVectorField σ H (p.1 (t : AddCircle (1 : ℝ)))) ∧
        ∀ x : AddCircle (1 : ℝ), H (p.1 x) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isRabinowitzCriticalPoint_iff (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ)
    (v : SmoothLoopSpace I M) (τ : ℝ) :
    IsRabinowitzCriticalPoint σ H (v, τ) ↔
      (∀ t : ℝ, TauCeti.Manifold.curveVelocity I (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t =
          τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))) ∧
        ∀ x : AddCircle (1 : ℝ), H (v x) = 0 :=
  Iff.rfl

/-- Equivalent critical-point characterization testing `H(v [t]) = 0` on real parameters `t : ℝ`. -/
theorem isRabinowitzCriticalPoint_iff_real (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ)
    (v : SmoothLoopSpace I M) (τ : ℝ) :
    IsRabinowitzCriticalPoint σ H (v, τ) ↔
      (∀ t : ℝ, TauCeti.Manifold.curveVelocity I (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t =
          τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))) ∧
        ∀ t : ℝ, H (v (t : AddCircle (1 : ℝ))) = 0 := by
  rw [isRabinowitzCriticalPoint_iff]
  refine and_congr_right' ⟨fun h t ↦ h t, fun h x ↦ ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h t

/-- **Zero-multiplier regime (`τ = 0`)**: a critical point `(v, 0)` is a constant loop valued in the
energy hypersurface `H ⁻¹' {0}`. -/
theorem isRabinowitzCriticalPoint_zero_iff (σ : TauCeti.SmoothTwoForm I M)
    (H : M → ℝ) (v : SmoothLoopSpace I M) :
    IsRabinowitzCriticalPoint σ H (v, 0) ↔
      (∃ x₀ : M, H x₀ = 0 ∧ v = constSmoothLoop x₀) := by
  rw [isRabinowitzCriticalPoint_iff]
  constructor
  · rintro ⟨hvel, hH⟩
    refine ⟨v 0, hH 0, ?_⟩
    apply SmoothLoopSpace.ext_real
    intro t
    have hdiff : MDifferentiable 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) :=
      (contMDiff_loopLift v).mdifferentiable (by simp)
    have hzero : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) s = 0 := by
      intro s
      refine ContinuousLinearMap.ext fun u ↦ ?_
      have hv0 : TauCeti.Manifold.curveVelocity I (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) s = 0 :=
        by simpa using hvel s
      have hu1 : u = (NormedSpace.fromTangentSpace (𝕜 := ℝ) s u : ℝ) •
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1 : TangentSpace 𝓘(ℝ, ℝ) s) := by
        apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) s).injective
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      have hcv : mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) s
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
          TauCeti.Manifold.curveVelocity I (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) s := by
        rw [TauCeti.Manifold.curveVelocity_apply]
        rfl
      rw [hu1, ContinuousLinearMap.map_smul, hcv, hv0, smul_zero, zero_apply]
    have hconst := hdiff.apply_eq_of_mfderiv_eq_zero hzero t 0
    simpa using hconst
  · rintro ⟨x₀, hx₀, rfl⟩
    refine ⟨fun t ↦ ?_, fun _ ↦ hx₀⟩
    rw [zero_smul]
    exact TauCeti.Manifold.curveVelocity_const (I := I) (x := x₀) (t := t)

/-- **Nonzero-multiplier regime (`τ ≠ 0`)**: if `(v, τ)` is a critical point with `τ ≠ 0`, the
rescaled curve `t ↦ v [t / τ]` is a global integral curve of `rabinowitzHamVectorField σ H` lying on
`H ⁻¹' {0}`. -/
theorem IsRabinowitzCriticalPoint.isMIntegralCurve_rescale {σ : TauCeti.SmoothTwoForm I M}
    {H : M → ℝ} {v : SmoothLoopSpace I M} {τ : ℝ}
    (hcrit : IsRabinowitzCriticalPoint σ H (v, τ)) (hτ : τ ≠ 0) :
    IsMIntegralCurve (fun t : ℝ ↦ v ((t / τ : ℝ) : AddCircle (1 : ℝ)))
        (rabinowitzHamVectorField σ H) ∧
      ∀ t : ℝ, H (v ((t / τ : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  refine ⟨fun t ↦ ?_, fun t ↦ hcrit.2 _⟩
  let γ : ℝ → M := fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))
  have hγdiff : MDifferentiable 𝓘(ℝ, ℝ) I γ :=
    (contMDiff_loopLift v).mdifferentiable (by simp)
  have hσd : HasDerivAt (fun s : ℝ ↦ s / τ) τ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
  have hcomp : TauCeti.Manifold.curveVelocity I (γ ∘ fun s : ℝ ↦ s / τ) t =
      τ⁻¹ • TauCeti.Manifold.curveVelocity I γ (t / τ) :=
    TauCeti.Manifold.curveVelocity_comp hσd (hγdiff (t / τ))
  have hvel : TauCeti.Manifold.curveVelocity I (γ ∘ fun s : ℝ ↦ s / τ) t =
      rabinowitzHamVectorField σ H (γ (t / τ)) := by
    rw [hcomp, hcrit.1 (t / τ), inv_smul_smul₀ hτ]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ ↦ s / τ) t :=
    (hγdiff (t / τ)).comp t hσd.differentiableAt.mdifferentiableAt
  rw [← hvel]
  exact TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd

/-- **Positive-period regime (`τ > 0`)**: for a critical point `(v, τ)` with `τ > 0`, the rescaled
integral curve `t ↦ v [t / τ]` is periodic of positive period `τ` and lies on `H ⁻¹' {0}`. -/
theorem IsRabinowitzCriticalPoint.periodic_rescale_of_pos {σ : TauCeti.SmoothTwoForm I M}
    {H : M → ℝ} {v : SmoothLoopSpace I M} {τ : ℝ}
    (hcrit : IsRabinowitzCriticalPoint σ H (v, τ)) (hτ : 0 < τ) :
    IsMIntegralCurve (fun t : ℝ ↦ v ((t / τ : ℝ) : AddCircle (1 : ℝ)))
        (rabinowitzHamVectorField σ H) ∧
      Function.Periodic (fun t : ℝ ↦ v ((t / τ : ℝ) : AddCircle (1 : ℝ))) τ := by
  refine ⟨(hcrit.isMIntegralCurve_rescale hτ.ne').1, fun t ↦ ?_⟩
  dsimp only
  have hdiv : (t + τ) / τ = t / τ + 1 := by field_simp [hτ.ne']
  rw [hdiv]
  exact periodic_loopLift v (t / τ)

/-- **Negative-period regime (`τ < 0`)**: for a critical point `(v, τ)` with `τ < 0`, the rescaled
integral curve `t ↦ v [t / τ]` is periodic of positive period `-τ`. -/
theorem IsRabinowitzCriticalPoint.periodic_rescale_of_neg {σ : TauCeti.SmoothTwoForm I M}
    {H : M → ℝ} {v : SmoothLoopSpace I M} {τ : ℝ}
    (hcrit : IsRabinowitzCriticalPoint σ H (v, τ)) (hτ : τ < 0) :
    0 < -τ ∧
      IsMIntegralCurve (fun t : ℝ ↦ v ((t / τ : ℝ) : AddCircle (1 : ℝ)))
        (rabinowitzHamVectorField σ H) ∧
      Function.Periodic (fun t : ℝ ↦ v ((t / τ : ℝ) : AddCircle (1 : ℝ))) (-τ) := by
  refine ⟨neg_pos.mpr hτ, (hcrit.isMIntegralCurve_rescale hτ.ne).1, fun t ↦ ?_⟩
  dsimp only
  have hne : τ ≠ 0 := hτ.ne
  have hdiv : (t + -τ) / τ = t / τ - 1 := by field_simp [hne]; ring
  rw [hdiv]
  exact (periodic_loopLift v).sub_eq (t / τ)

end ExactSymplecticAndAction

/-! ### First variation of the Rabinowitz action functional on exact symplectic vector spaces -/

section FirstVariation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth loop variation of `v : SmoothLoopSpace 𝓘(ℝ, V) V`: a map `v_s : ℝ → SmoothLoopSpace`
with `v_s 0 = v` whose uncurried real lift `(s, t) ↦ v_s s [t]` is smooth. -/
structure IsSmoothLoopVariation (v : SmoothLoopSpace 𝓘(ℝ, V) V)
    (v_s : ℝ → SmoothLoopSpace 𝓘(ℝ, V) V) : Prop where
  /-- The central loop at `s = 0` is `v`. -/
  at_zero : v_s 0 = v
  /-- The two-parameter real lift `(s, t) ↦ v_s s [t]` is smooth. -/
  contDiff_uncurry : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ v_s z.1 (z.2 : AddCircle (1 : ℝ)))

/-- First-variation formula for the Rabinowitz action functional along a smooth loop variation
`v_s` and multiplier variation `τ + s * δτ`:
`d/ds 𝒜^H(v_s, τ + s δτ)|_{s=0} = ∫_0^1 σ(∂_s v_s(0, t), ∂_t v(t) - τ X_H(v(t))) dt`
`- δτ ∫_0^1 H(v(t)) dt`. -/
theorem hasDerivAt_rabinowitzAction_variation
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, V) V} {α : TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ 1}
    (hexact : IsExactSymplecticForm σ α) {H : V → ℝ} (hH : ContDiff ℝ 2 H)
    {v : SmoothLoopSpace 𝓘(ℝ, V) V} {v_s : ℝ → SmoothLoopSpace 𝓘(ℝ, V) V}
    (hvar : IsSmoothLoopVariation v v_s) (τ δτ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rabinowitzAction α H (v_s s, τ + s * δτ))
      ((∫ t in (0 : ℝ)..1,
          σ.eval₂ (v (t : AddCircle (1 : ℝ)))
            ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V)
              (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
              τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))))) -
        δτ * ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ)))) 0 := by
  let u : ℝ × ℝ → V := fun z ↦ v_s z.1 (z.2 : AddCircle (1 : ℝ))
  have hu2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 2 u :=
    (hvar.contDiff_uncurry.of_le (by simp)).contMDiff
  have hα1 : TauCeti.IsSmoothForm 𝓘(ℝ, V) 1 α.1 :=
    α.isSmoothForm.of_le (by simp)
  have hstokes (s : ℝ) :
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ u (s, t)) 0 1 -
          TauCeti.pathIntegral α.1 (fun t : ℝ ↦ u (0, t)) 0 1 =
        ∫ r in (0 : ℝ)..s, ∫ t in (0 : ℝ)..1,
          σ.1 (u (r, t))
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (r, t) (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (r, t) (0, 1)] := by
    have hrect := TauCeti.rectangleIntegral_mextDeriv hα1 hu2 (0, 0) (s, 1)
    have hper_side : TauCeti.pathIntegral α.1 (fun r : ℝ ↦ u (r, 1)) 0 s =
        TauCeti.pathIntegral α.1 (fun r : ℝ ↦ u (r, 0)) 0 s := by
      have heq : (fun r : ℝ ↦ u (r, 1)) = fun r : ℝ ↦ u (r, 0) := by
        funext r
        exact loopLift_one_eq_zero (v_s r)
      rw [heq]
    rw [hper_side, sub_self, sub_zero, ← hexact.eq_mextDeriv, TauCeti.rectangleIntegral_eq] at hrect
    exact hrect.symm
  let G : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..1,
    σ.1 (u (r, t))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (r, t) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (r, t) (0, 1)]
  have hσ0 : TauCeti.IsSmoothForm 𝓘(ℝ, V) 0 σ.1 := σ.isSmoothForm.of_le (by simp)
  have hu1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 1 u := hu2.of_le one_le_two
  have hGcont : Continuous G := by
    have hcont2 := hσ0.continuous_apply_mfderiv hu1 (1, 0) (0, 1)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  have harea_deriv : HasDerivAt
      (fun s : ℝ ↦ TauCeti.pathIntegral α.1 (fun t : ℝ ↦ u (s, t)) 0 1) (G 0) 0 := by
    have hprim : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, G r) (G 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable 0 0)
        (hGcont.stronglyMeasurableAtFilter volume (𝓝 0)) hGcont.continuousAt
    have hshift := hprim.add_const (TauCeti.pathIntegral α.1 (fun t : ℝ ↦ u (0, t)) 0 1)
    refine hshift.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    dsimp only
    linarith [hstokes s]
  let Hu : ℝ × ℝ → ℝ := fun z ↦ H (u z)
  have hu_c1 : ContDiff ℝ 1 u := hvar.contDiff_uncurry.of_le (by simp)
  have hHu1 : ContDiff ℝ 1 Hu := (hH.of_le one_le_two).comp hu_c1
  obtain ⟨hHu_int, hH_param⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hHu1.contDiffOn (x₀ := 0) (a := 0) (b := 1) (subset_univ _)
  have hτ_deriv : HasDerivAt (fun s : ℝ ↦ τ + s * δτ) δτ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δτ).const_add τ
  have hprod_deriv : HasDerivAt
      (fun s : ℝ ↦ (τ + s * δτ) * ∫ t in (0 : ℝ)..1, Hu (s, t))
      (δτ * (∫ t in (0 : ℝ)..1, Hu (0, t)) +
        (τ + 0 * δτ) * ∫ t in (0 : ℝ)..1, fderiv ℝ Hu (0, t) (1, 0)) 0 :=
    hτ_deriv.mul hH_param
  have hdiff_act : HasDerivAt (fun s : ℝ ↦ rabinowitzAction α H (v_s s, τ + s * δτ))
      (G 0 - (δτ * (∫ t in (0 : ℝ)..1, Hu (0, t)) +
        (τ + 0 * δτ) * ∫ t in (0 : ℝ)..1, fderiv ℝ Hu (0, t) (1, 0))) 0 := by
    refine (harea_deriv.sub hprod_deriv).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    change rabinowitzAction α H (v_s s, τ + s * δτ) =
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ u (s, t)) 0 1 -
        (τ + s * δτ) * ∫ t in (0 : ℝ)..1, Hu (s, t)
    exact rabinowitzAction_eq_pathIntegral α H (v_s s) (τ + s * δτ)
  have hderiv_eq : G 0 - (δτ * (∫ t in (0 : ℝ)..1, Hu (0, t)) +
        (τ + 0 * δτ) * ∫ t in (0 : ℝ)..1, fderiv ℝ Hu (0, t) (1, 0)) =
      (∫ t in (0 : ℝ)..1,
          σ.eval₂ (v (t : AddCircle (1 : ℝ)))
            ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V)
              (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
              τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))))) -
        δτ * ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) := by
    have hu_diff (t : ℝ) : DifferentiableAt ℝ u (0, t) :=
      (hvar.contDiff_uncurry.differentiable (by simp)) (0, t)
    have hH_diff (t : ℝ) : DifferentiableAt ℝ H (u (0, t)) :=
      (hH.differentiable two_ne_zero) (u (0, t))
    have hds_v (t : ℝ) : fderiv ℝ u (0, t) (1, 0) =
        deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0 :=
      ((hu_diff t).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (TauCeti.hasDerivAt_prodMk_left (0 : ℝ) t)).deriv.symm
    have hdt_v (t : ℝ) : fderiv ℝ u (0, t) (0, 1) =
        NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t) := by
      have hd : HasDerivAt (fun r : ℝ ↦ u (0, r)) (fderiv ℝ u (0, t) (0, 1)) t :=
        (hu_diff t).hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_prodMk_right (0 : ℝ) t)
      have hu0 : (fun r : ℝ ↦ u (0, r)) = fun r : ℝ ↦ v (r : AddCircle (1 : ℝ)) := by
        funext r
        simp [u, hvar.at_zero]
      rw [hu0] at hd
      rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.curveVelocity_eq_deriv, hd.deriv]
    have hdHu (t : ℝ) : fderiv ℝ Hu (0, t) (1, 0) =
        σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))) := by
      have hchain : fderiv ℝ Hu (0, t) (1, 0) =
          fderiv ℝ H (u (0, t)) (fderiv ℝ u (0, t) (1, 0)) := by
        have hf := (hH_diff t).hasFDerivAt.comp (0, t) (hu_diff t).hasFDerivAt
        change (fderiv ℝ (H ∘ u) (0, t)) (1, 0) = _
        rw [hf.fderiv, ContinuousLinearMap.comp_apply]
      have hu0t : u (0, t) = v (t : AddCircle (1 : ℝ)) := by simp [u, hvar.at_zero]
      rw [eval₂_rabinowitzHamVectorField hexact.isNondegenerate,
        mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, hchain, hds_v t, hu0t]
    have hpt_G0 (t : ℝ) :
        σ.1 (u (0, t))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (0, 1)] =
        σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t) := by
      rw [TauCeti.SmoothBundleForm.eval₂_apply]
      have hu0t : u (0, t) = v (t : AddCircle (1 : ℝ)) := by simp [u, hvar.at_zero]
      have hm1 : NormedSpace.fromTangentSpace (u (0, t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (1, 0)) =
          deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0 := by
        rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]
        exact hds_v t
      have hm2 : NormedSpace.fromTangentSpace (u (0, t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (0, 1)) =
          NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t) := by
        rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]
        exact hdt_v t
      let A0 : V → V [⋀^Fin 2]→L[ℝ] ℝ := σ.1
      have hLHS : σ.1 (u (0, t))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (0, 1)] =
          A0 (u (0, t))
            ![NormedSpace.fromTangentSpace (u (0, t))
                (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (1, 0)),
              NormedSpace.fromTangentSpace (u (0, t))
                (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (0, 1))] :=
        congrArg (A0 (u (0, t))) (funext fun i ↦ by fin_cases i <;> rfl)
      have hRHS : σ.1 (v (t : AddCircle (1 : ℝ)))
          ![(NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0),
            TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t] =
          A0 (v (t : AddCircle (1 : ℝ)))
            ![deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0,
              NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))
                (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V)
                  (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t)] :=
        congrArg (A0 (v (t : AddCircle (1 : ℝ)))) (funext fun i ↦ by fin_cases i <;> rfl)
      rw [hLHS, hRHS, hm1, hm2, hu0t]
    have hG0_int : IntervalIntegrable
        (fun t : ℝ ↦ σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t))
        volume 0 1 := by
      have hcont2 := hσ0.continuous_apply_mfderiv hu1 (1, 0) (0, 1)
      have hslice : Continuous (fun t : ℝ ↦ σ.1 (u (0, t))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u (0, t) (0, 1)]) :=
        hcont2.comp (continuous_const.prodMk continuous_id)
      exact (hslice.intervalIntegrable 0 1).congr fun t _ ↦ hpt_G0 t
    have hHu_int' : IntervalIntegrable
        (fun t : ℝ ↦ τ * σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))))
        volume 0 1 :=
      (hHu_int.const_mul τ).congr fun t _ ↦ by rw [hdHu t]
    have hG0_eq : G 0 = ∫ t in (0 : ℝ)..1,
        σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt_G0 t
    have hHu0_eq : (∫ t in (0 : ℝ)..1, Hu (0, t)) =
        ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [Hu, u, hvar.at_zero]
    have hτHu_eq : (τ + 0 * δτ) * (∫ t in (0 : ℝ)..1, fderiv ℝ Hu (0, t) (1, 0)) =
        ∫ t in (0 : ℝ)..1, τ * σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))) := by
      rw [zero_mul, add_zero, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [hdHu t]
    rw [hG0_eq, hHu0_eq, hτHu_eq]
    have hcomb : (∫ t in (0 : ℝ)..1,
          σ.eval₂ (v (t : AddCircle (1 : ℝ)))
            ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t)) -
        (∫ t in (0 : ℝ)..1, τ * σ.eval₂ (v (t : AddCircle (1 : ℝ)))
            ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
            (rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))))) =
        ∫ t in (0 : ℝ)..1,
          σ.eval₂ (v (t : AddCircle (1 : ℝ)))
            ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
              τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))) := by
      rw [← intervalIntegral.integral_sub hG0_int hHu_int']
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sub_eq_add_neg (_ : TangentSpace 𝓘(ℝ, V) _),
        TauCeti.SmoothBundleForm.eval₂_add_right, TauCeti.SmoothBundleForm.eval₂_neg_right,
        TauCeti.SmoothBundleForm.eval₂_smul_right, smul_eq_mul, ← sub_eq_add_neg]
    linarith [hcomb]
  rwa [← hderiv_eq]

omit [FiniteDimensional ℝ V] in
/-- Linear loop variation `s ↦ v + s • ξ` along a smooth loop `ξ : SmoothLoopSpace 𝓘(ℝ, V) V`. -/
private def linearLoopVariation (v ξ : SmoothLoopSpace 𝓘(ℝ, V) V) (s : ℝ) :
    SmoothLoopSpace 𝓘(ℝ, V) V :=
  mkSmoothLoop (fun t ↦ v (t : AddCircle (1 : ℝ)) + s • ξ (t : AddCircle (1 : ℝ)))
    (fun t ↦ by
      have hv := periodic_loopLift v t; have hξ := periodic_loopLift ξ t
      dsimp only [loopLift] at hv hξ ⊢; rw [hv, hξ])
    (by
      have hv := contMDiff_iff_contDiff.mp (contMDiff_loopLift v)
      have hξ := contMDiff_iff_contDiff.mp (contMDiff_loopLift ξ)
      exact contMDiff_iff_contDiff.mpr (hv.add (contDiff_const.smul hξ)))

omit [FiniteDimensional ℝ V] in
private theorem linearLoopVariation_coe (v ξ : SmoothLoopSpace 𝓘(ℝ, V) V) (s t : ℝ) :
    linearLoopVariation v ξ s (t : AddCircle (1 : ℝ)) =
      v (t : AddCircle (1 : ℝ)) + s • ξ (t : AddCircle (1 : ℝ)) :=
  mkSmoothLoop_coe _ _ _ t

omit [FiniteDimensional ℝ V] in
private theorem isSmoothLoopVariation_linear (v ξ : SmoothLoopSpace 𝓘(ℝ, V) V) :
    IsSmoothLoopVariation v (linearLoopVariation v ξ) where
  at_zero := SmoothLoopSpace.ext_real fun t ↦ by simp [linearLoopVariation_coe]
  contDiff_uncurry := by
    have hv := contMDiff_iff_contDiff.mp (contMDiff_loopLift v)
    have hξ := contMDiff_iff_contDiff.mp (contMDiff_loopLift ξ)
    have heq : (fun z : ℝ × ℝ ↦ linearLoopVariation v ξ z.1 (z.2 : AddCircle (1 : ℝ))) =
        fun z : ℝ × ℝ ↦ v (z.2 : AddCircle (1 : ℝ)) + z.1 • ξ (z.2 : AddCircle (1 : ℝ)) :=
      funext fun z ↦ linearLoopVariation_coe v ξ z.1 z.2
    rw [heq]
    exact (hv.comp contDiff_snd).add (contDiff_fst.smul (hξ.comp contDiff_snd))

omit [FiniteDimensional ℝ V] in
/-- Smooth `1`-periodic scalar bump centered at `t₀` with outer radius `r ∈ (0, 1 / 4)`. -/
private theorem exists_periodicScalarBump (t₀ r : ℝ) (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    ∃ χ : ℝ → ℝ, Function.Periodic χ 1 ∧ ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ χ t) ∧ χ t₀ = 1 ∧
      ∀ t ∈ Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1), dist t t₀ ≥ r → χ t = 0 := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  let f₀ : ℝ → ℝ := fun u ↦ φ (u - ⌊u⌋)
  have hf₀_per : Function.Periodic f₀ 1 := fun u ↦ by
    dsimp only [f₀]
    have hsub : u + 1 - ↑⌊u + 1⌋ = u - ↑⌊u⌋ := by push_cast [Int.floor_add_one u]; ring
    rw [hsub]
  have hf₀_smooth : ContDiff ℝ ∞ f₀ := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hint : ∃ k : ℤ, u = k
    · obtain ⟨k, rfl⟩ := hint
      have hzero : f₀ =ᶠ[𝓝 (k : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs; dsimp only [f₀]
        apply φ.zero_of_le_dist; rw [Real.dist_eq]
        rcases le_or_gt (k : ℝ) s with hks | hsk
        · rw [Int.floor_eq_iff.mpr ⟨hks, by linarith [abs_lt.mp hs]⟩,
            abs_of_neg (by linarith [(abs_lt.mp hs).2])]
          linarith [(abs_lt.mp hs).2]
        · have hfls : ⌊s⌋ = k - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith [abs_lt.mp hs], by push_cast; linarith⟩
          rw [hfls]; push_cast
          rw [abs_of_pos (by linarith [(abs_lt.mp hs).1])]; linarith [(abs_lt.mp hs).1]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · push Not at hint
      have hlt_fl : (⌊u⌋ : ℝ) < u := lt_of_le_of_ne (Int.floor_le u) fun h ↦ hint ⌊u⌋ h.symm
      have hev : f₀ =ᶠ[𝓝 u] fun s ↦ φ (s - ⌊u⌋) := by
        filter_upwards [Ioo_mem_nhds hlt_fl (Int.lt_floor_add_one u)] with s hs
        dsimp only [f₀]; rw [Int.floor_eq_iff.mpr ⟨le_of_lt hs.1, hs.2⟩]
      exact (φ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
  let χ : ℝ → ℝ := fun t ↦ f₀ (t - t₀ + 1 / 2)
  refine ⟨χ, fun t ↦ ?_, hf₀_smooth.comp ((contDiff_id.sub contDiff_const).add contDiff_const),
    fun _ ↦ φ.nonneg, ?_, fun t ht hdist ↦ ?_⟩
  · dsimp only [χ]
    have hshift : t + 1 - t₀ + 1 / 2 = (t - t₀ + 1 / 2) + 1 := by ring
    rw [hshift, hf₀_per]
  · dsimp only [χ, f₀]
    have hu0 : t₀ - t₀ + (1 / 2 : ℝ) = 1 / 2 := by ring
    have hfl_half : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hu0, hfl_half, Int.cast_zero, sub_zero]
    exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (half_pos hr0)))
  · dsimp only [χ, f₀]
    have hfl0 : ⌊t - t₀ + 1 / 2⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    rw [hfl0, Int.cast_zero, sub_zero]
    apply φ.zero_of_le_dist; rw [Real.dist_eq] at hdist ⊢
    have heq_d : t - t₀ + 1 / 2 - 1 / 2 = t - t₀ := by ring
    rwa [heq_d]

/-- **First-variation characterization of Rabinowitz critical points**: on a finite-dimensional
exact symplectic vector space `(V, σ = dα)` with `C²` Hamiltonian `H`, a pair `(v, τ)` has
vanishing directional derivative of `rabinowitzAction α H` along all smooth loop variations `v_s`
(`v_s 0 = v`) and multiplier variations `δτ` if and only if `IsRabinowitzCriticalPoint σ H (v, τ)`
holds. -/
theorem isRabinowitzCriticalPoint_iff_deriv_variation_eq_zero
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, V) V} {α : TauCeti.SmoothForm 𝓘(ℝ, V) V ℝ 1}
    (hexact : IsExactSymplecticForm σ α) {H : V → ℝ} (hH : ContDiff ℝ 2 H)
    (v : SmoothLoopSpace 𝓘(ℝ, V) V) (τ : ℝ) :
    IsRabinowitzCriticalPoint σ H (v, τ) ↔
      ∀ (v_s : ℝ → SmoothLoopSpace 𝓘(ℝ, V) V) (_ : IsSmoothLoopVariation v v_s) (δτ : ℝ),
        deriv (fun s : ℝ ↦ rabinowitzAction α H (v_s s, τ + s * δτ)) 0 = 0 := by
  constructor
  · intro hcrit v_s hvar δτ
    rw [(hasDerivAt_rabinowitzAction_variation hexact hH hvar τ δτ).deriv]
    have hint1 : (∫ t in (0 : ℝ)..1,
        σ.eval₂ (v (t : AddCircle (1 : ℝ)))
          ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
            (deriv (fun s : ℝ ↦ v_s s (t : AddCircle (1 : ℝ))) 0))
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
            τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))))) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [sub_eq_zero.mpr (hcrit.1 t), TauCeti.SmoothBundleForm.eval₂_zero_right]
    have hint2 : (∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ)))) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ hcrit.2 _).trans
        intervalIntegral.integral_zero
    rw [hint1, hint2, mul_zero, sub_zero]
  · intro hstat
    -- Step 1: `δτ = 1` with `v_s = const v` gives `∫_0^1 H(v(t)) dt = 0`.
    have hconst_var : IsSmoothLoopVariation v (fun _ ↦ v) :=
      ⟨rfl, (contMDiff_iff_contDiff.mp (contMDiff_loopLift v)).comp contDiff_snd⟩
    have hIntH : ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) = 0 := by
      have hd0 := hstat (fun _ ↦ v) hconst_var 1
      rw [(hasDerivAt_rabinowitzAction_variation hexact hH hconst_var τ 1).deriv] at hd0
      have hzero_int : (∫ t in (0 : ℝ)..1,
          σ.eval₂ (v (t : AddCircle (1 : ℝ)))
            ((NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (deriv (fun _ : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0))
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
              τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))))) = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [deriv_const, map_zero, TauCeti.SmoothBundleForm.eval₂_zero_left]
      linarith [hd0, hzero_int]
    -- Step 2: Work in the model space `V` via `A x := σ.1 x : V [⋀^Fin 2]→L[ℝ] ℝ`.
    let A : V → V [⋀^Fin 2]→L[ℝ] ℝ := σ.1
    let XH : V → V := fun x ↦ NormedSpace.fromTangentSpace x (rabinowitzHamVectorField σ H x)
    let Δ : ℝ → V := fun t ↦
      deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t - τ • XH (v (t : AddCircle (1 : ℝ)))
    have hΔ_eq (t : ℝ) :
        NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
            τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))) = Δ t := by
      rw [map_sub, map_smul, NormedSpace.fromTangentSpace_apply,
        TauCeti.Manifold.curveVelocity_eq_deriv]
    have hΔ_per : Function.Periodic Δ 1 := fun t ↦ by
      dsimp only [Δ]
      have hper : Function.Periodic (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) 1 := periodic_loopLift v
      have hder_per : deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) (t + 1) =
          deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t := by
        have hfun : (fun r : ℝ ↦ v ((r + 1 : ℝ) : AddCircle (1 : ℝ))) =
            fun r : ℝ ↦ v (r : AddCircle (1 : ℝ)) := funext hper
        calc deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) (t + 1)
            = deriv (fun r : ℝ ↦ v ((r + 1 : ℝ) : AddCircle (1 : ℝ))) t :=
              (deriv_comp_add_const (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) 1 t).symm
          _ = deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t := by rw [hfun]
      have hv1 : v ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = v (t : AddCircle (1 : ℝ)) := hper t
      rw [hder_per, hv1]
    have hΔcont : Continuous Δ := by
      have hv_sm : ContDiff ℝ ∞ (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) :=
        contMDiff_iff_contDiff.mp (contMDiff_loopLift v)
      have hvel_cont : Continuous (deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ)))) :=
        (hv_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
      have hH_m : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 H := contMDiff_iff_contDiff.mpr hH
      have hX_m := hexact.isNondegenerate.contMDiff_hamiltonianVectorField (n := 1) (by simp)
        (by simpa [one_add_one_eq_two] using hH_m)
      have hX_diff : ContDiff ℝ 1 (σ.hamiltonianVectorField H) :=
        (contMDiff_vectorSpace_iff_contDiff (V := σ.hamiltonianVectorField H)).mp hX_m
      have hXH_c : Continuous XH := hX_diff.continuous.neg
      exact hvel_cont.sub (continuous_const.smul (hXH_c.comp (contMDiff_loopLift v).continuous))
    have hpair_cont (ζ : ℝ → V) (hζ : Continuous ζ) :
        Continuous (fun t : ℝ ↦ A (v (t : AddCircle (1 : ℝ))) ![ζ t, Δ t]) := by
      have hσ_model : ContDiff ℝ ∞ A := TauCeti.isSmoothForm_modelSpace_iff.mp σ.isSmoothForm
      have hA_cont : Continuous (fun t : ℝ ↦ A (v (t : AddCircle (1 : ℝ)))) :=
        hσ_model.continuous.comp
          (contMDiff_iff_contDiff.mp (contMDiff_loopLift v)).continuous
      let L1 : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] (V [⋀^Fin 1]→L[ℝ] ℝ) :=
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ)
          (n := 1)).toContinuousLinearMap
      let L0 : (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] (V [⋀^Fin 0]→L[ℝ] ℝ) :=
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ)
          (n := 0)).toContinuousLinearMap
      have hc1 : Continuous (fun t : ℝ ↦ L1 (A (v (t : AddCircle (1 : ℝ)))) (ζ t)) :=
        (L1.continuous.comp hA_cont).clm_apply hζ
      have hc0 : Continuous (fun t : ℝ ↦ L0 (L1 (A (v (t : AddCircle (1 : ℝ)))) (ζ t)) (Δ t)) :=
        (L0.continuous.comp hc1).clm_apply hΔcont
      refine ((ContinuousAlternatingMap.apply ℝ V ℝ Fin.elim0).continuous.comp hc0).congr
        fun t ↦ ?_
      dsimp only [L1, L0, Function.comp_apply]
      simp only [LinearIsometry.coe_toContinuousLinearMap,
        ContinuousAlternatingMap.curryLeftLI_apply,
        ContinuousAlternatingMap.apply_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply]
      exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
    have htest (ξ : SmoothLoopSpace 𝓘(ℝ, V) V) :
        ∫ t in (0 : ℝ)..1, A (v (t : AddCircle (1 : ℝ))) ![ξ (t : AddCircle (1 : ℝ)), Δ t] = 0 := by
      have hvar := isSmoothLoopVariation_linear v ξ
      have hd0 := hstat _ hvar 0
      rw [(hasDerivAt_rabinowitzAction_variation hexact hH hvar τ 0).deriv,
        zero_mul, sub_zero] at hd0
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hd0
      have hdrv : deriv (fun s : ℝ ↦ linearLoopVariation v ξ s (t : AddCircle (1 : ℝ))) 0 =
          ξ (t : AddCircle (1 : ℝ)) := by
        have heq : (fun s : ℝ ↦ linearLoopVariation v ξ s (t : AddCircle (1 : ℝ))) =
            fun s : ℝ ↦ v (t : AddCircle (1 : ℝ)) + s • ξ (t : AddCircle (1 : ℝ)) :=
          funext fun s ↦ linearLoopVariation_coe v ξ s t
        rw [heq]
        have hd : HasDerivAt
            (fun s : ℝ ↦ v (t : AddCircle (1 : ℝ)) + s • ξ (t : AddCircle (1 : ℝ)))
            (ξ (t : AddCircle (1 : ℝ))) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ (t : AddCircle (1 : ℝ)))).const_add
            (v (t : AddCircle (1 : ℝ)))
        exact hd.deriv
      rw [TauCeti.SmoothBundleForm.eval₂_apply, hdrv]
      have hΔt := hΔ_eq t
      have hRHS : σ.1 (v (t : AddCircle (1 : ℝ)))
          ![(NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).symm
              (ξ (t : AddCircle (1 : ℝ))),
            TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
              τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ)))] =
          A (v (t : AddCircle (1 : ℝ)))
            ![ξ (t : AddCircle (1 : ℝ)),
              NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))
                (TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t -
                  τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))))] :=
        congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
      rw [hRHS, hΔt]
    have hvel_zero : ∀ t₀ : ℝ, Δ t₀ = 0 := by
      intro t₀
      by_contra hne
      have hnd := hexact.isNondegenerate
      have hw_ex : ∃ w : V, A (v (t₀ : AddCircle (1 : ℝ))) ![w, Δ t₀] ≠ 0 := by
        by_contra! hall
        apply hne
        rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hnd
        have hzero_tg :
            (NormedSpace.fromTangentSpace (𝕜 := ℝ)
              (v (t₀ : AddCircle (1 : ℝ)))).symm (Δ t₀) = 0 := by
          refine hnd (v (t₀ : AddCircle (1 : ℝ))) _ fun w_tg ↦ ?_
          rw [TauCeti.SmoothBundleForm.eval₂_swap, TauCeti.SmoothBundleForm.eval₂_apply]
          have hw := hall (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t₀ : AddCircle (1 : ℝ))) w_tg)
          have hLHS : σ.1 (v (t₀ : AddCircle (1 : ℝ)))
              ![w_tg, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
                (v (t₀ : AddCircle (1 : ℝ)))).symm (Δ t₀)] =
              A (v (t₀ : AddCircle (1 : ℝ)))
                ![NormedSpace.fromTangentSpace (𝕜 := ℝ)
                  (v (t₀ : AddCircle (1 : ℝ))) w_tg, Δ t₀] :=
            congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
          rw [hLHS, hw, neg_zero]
        exact (map_eq_zero_iff _
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t₀ : AddCircle (1 : ℝ)))).symm.injective).mp
          hzero_tg
      obtain ⟨w₀, hw₀⟩ := hw_ex
      let w : V := if 0 < A (v (t₀ : AddCircle (1 : ℝ))) ![w₀, Δ t₀] then w₀ else -w₀
      have hA_smul (c : ℝ) (y z : V) :
          A y ![c • z, Δ t₀] = c * A y ![z, Δ t₀] := by
        have hupd : (![c • z, Δ t₀] : Fin 2 → V) = Function.update ![z, Δ t₀] 0 (c • z) := by
          funext i; fin_cases i <;> rfl
        have hupd0 : Function.update ![z, Δ t₀] 0 z = (![z, Δ t₀] : Fin 2 → V) := by
          funext i; fin_cases i <;> rfl
        rw [hupd, ContinuousAlternatingMap.map_update_smul, hupd0, smul_eq_mul]
      have hA_neg : A (v (t₀ : AddCircle (1 : ℝ))) ![-w₀, Δ t₀] =
          -A (v (t₀ : AddCircle (1 : ℝ))) ![w₀, Δ t₀] := by
        have hn1 : (-w₀ : V) = (-1 : ℝ) • w₀ := (neg_one_smul ℝ w₀).symm
        rw [hn1, hA_smul, neg_one_mul]
      have hw_pos : 0 < A (v (t₀ : AddCircle (1 : ℝ))) ![w, Δ t₀] := by
        dsimp only [w]
        split_ifs with hpos
        · exact hpos
        · rw [hA_neg, Left.neg_pos_iff]
          exact lt_of_le_of_ne (le_of_not_gt hpos) hw₀
      let g : ℝ → ℝ := fun t ↦ A (v (t : AddCircle (1 : ℝ))) ![w, Δ t]
      obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.mp
        ((hpair_cont (fun _ ↦ w) continuous_const).continuousAt.eventually (lt_mem_nhds hw_pos))
      let r := min ε (1 / 8)
      have hr0 : 0 < r := lt_min hε (by norm_num)
      have hr4 : r < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      obtain ⟨χ, hχ_per, hχ_sm, hχ_nn, hχ_t0, hχ_supp⟩ :=
        exists_periodicScalarBump t₀ r hr0 hr4
      have hχw_per : Function.Periodic (fun t : ℝ ↦ χ t • w) 1 := fun t ↦ by
        dsimp only
        rw [hχ_per t]
      have hχw_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun t : ℝ ↦ χ t • w) :=
        contMDiff_iff_contDiff.mpr (hχ_sm.smul contDiff_const)
      let ξ : SmoothLoopSpace 𝓘(ℝ, V) V := mkSmoothLoop (fun t ↦ χ t • w) hχw_per hχw_sm
      have hint0 := htest ξ
      let ψ : ℝ → ℝ := fun t ↦ A (v (t : AddCircle (1 : ℝ))) ![ξ (t : AddCircle (1 : ℝ)), Δ t]
      have hψ_per : Function.Periodic ψ 1 := fun t ↦ by
        dsimp only [ψ]
        have hv1 : v ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = v (t : AddCircle (1 : ℝ)) :=
          periodic_loopLift v t
        have hξ1 : ξ ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = ξ (t : AddCircle (1 : ℝ)) :=
          periodic_loopLift ξ t
        rw [hv1, hξ1, hΔ_per t]
      have hψ_eq (t : ℝ) : ψ t = χ t * g t := by
        dsimp only [ψ, ξ, g]
        rw [mkSmoothLoop_coe (fun s ↦ χ s • w) hχw_per hχw_sm t]
        have hupd : (![χ t • w, Δ t] : Fin 2 → V) = Function.update ![w, Δ t] 0 (χ t • w) := by
          funext i; fin_cases i <;> rfl
        have hupd0 : Function.update ![w, Δ t] 0 w = (![w, Δ t] : Fin 2 → V) := by
          funext i; fin_cases i <;> rfl
        rw [hupd, ContinuousAlternatingMap.map_update_smul, hupd0, smul_eq_mul]
      have hψ_cont : Continuous ψ :=
        hpair_cont _ (contMDiff_iff_contDiff.mp (contMDiff_loopLift ξ)).continuous
      have hshift_int : ∫ t in (t₀ - 1 / 2)..(t₀ - 1 / 2 + 1), ψ t = 0 := by
        have hper_eq := hψ_per.intervalIntegral_add_eq (t₀ - 1 / 2) 0
        rw [zero_add] at hper_eq
        exact hper_eq.trans hint0
      have hψ_nonneg : ∀ t ∈ Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1), 0 ≤ ψ t := by
        intro t ht
        rw [hψ_eq t]
        by_cases hdist : dist t t₀ < r
        · exact mul_nonneg (hχ_nn t) (le_of_lt (hεg (lt_of_lt_of_le hdist (min_le_left _ _))))
        · rw [hχ_supp t ht (not_lt.mp hdist), zero_mul]
      have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1))] ψ := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo hψ_nonneg
      have huIoc_eq : Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) ∪ Ioc (t₀ - 1 / 2 + 1) (t₀ - 1 / 2) =
          Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) := by
        rw [← uIoc_eq_union, uIoc_of_le (by linarith)]
      have hae_union : 0 ≤ᵐ[volume.restrict
          (Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) ∪ Ioc (t₀ - 1 / 2 + 1) (t₀ - 1 / 2))] ψ := by
        rwa [huIoc_eq]
      have hae_zero := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        hae_union (hψ_cont.intervalIntegrable _ _)).mp hshift_int
      have hopen_sub : Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) ⊆
          Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) ∪ Ioc (t₀ - 1 / 2 + 1) (t₀ - 1 / 2) :=
        Ioo_subset_Ioc_self.trans subset_union_left
      have hψ_t0 : ψ t₀ = 0 :=
        Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hopen_sub hae_zero)
          isOpen_Ioo hψ_cont.continuousOn continuousOn_const ⟨by linarith, by linarith⟩
      rw [hψ_eq t₀, hχ_t0, one_mul] at hψ_t0
      exact hw_pos.ne' hψ_t0
    have hvel_eq : ∀ t : ℝ,
        TauCeti.Manifold.curveVelocity 𝓘(ℝ, V) (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) t =
          τ • rabinowitzHamVectorField σ H (v (t : AddCircle (1 : ℝ))) := by
      intro t
      apply sub_eq_zero.mp
      apply (NormedSpace.fromTangentSpace (v (t : AddCircle (1 : ℝ)))).injective
      rw [map_zero, hΔ_eq t, hvel_zero t]
    have hH_const : ∀ t : ℝ, H (v (t : AddCircle (1 : ℝ))) = H (v 0) := by
      have hHv_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ H (v (r : AddCircle (1 : ℝ)))) 0 s := by
        intro s
        have hv_d : HasDerivAt (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ)))
            (deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) s) s :=
          (((contMDiff_iff_contDiff.mp (contMDiff_loopLift v)).differentiable
            (by simp)) s).hasDerivAt
        have hH_d : HasFDerivAt H (fderiv ℝ H (v (s : AddCircle (1 : ℝ))))
            (v (s : AddCircle (1 : ℝ))) :=
          ((hH.differentiable two_ne_zero) _).hasFDerivAt
        have hcomp := hH_d.comp_hasDerivAt s hv_d
        refine hcomp.congr_deriv ?_
        have hd0 : deriv (fun r : ℝ ↦ v (r : AddCircle (1 : ℝ))) s =
            τ • XH (v (s : AddCircle (1 : ℝ))) := sub_eq_zero.mp (hvel_zero s)
        rw [hd0, ContinuousLinearMap.map_smul]
        have hmv := mvfderiv_rabinowitzHamVectorField_self hexact.isNondegenerate H
          (v (s : AddCircle (1 : ℝ)))
        rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe] at hmv
        dsimp only [XH]
        rw [hmv, smul_zero]
      intro t
      have h0 : v ((0 : ℝ) : AddCircle (1 : ℝ)) = v 0 := rfl
      rw [← h0]
      exact is_const_of_deriv_eq_zero (fun s ↦ (hHv_deriv s).differentiableAt)
        (fun s ↦ (hHv_deriv s).deriv) t 0
    have hHv0 : H (v 0) = 0 := by
      have heq_int : (∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ)))) = H (v 0) := by
        rw [intervalIntegral.integral_congr fun t _ ↦ hH_const t]
        simp
      linarith [hIntH, heq_int]
    refine ⟨hvel_eq, fun x ↦ ?_⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hH_const t, hHv0]

end FirstVariation

/-! ### Circle reparametrization action, time-reversal involution, and primitive independence -/

section CircleActionAndInvolution

variable {Eₘ Hₘ M : Type*} [NormedAddCommGroup Eₘ] [NormedSpace ℝ Eₘ]
  [TopologicalSpace Hₘ] {I : ModelWithCorners ℝ Eₘ Hₘ}
  [TopologicalSpace M] [ChartedSpace Hₘ M]

/-- Domain reparametrization `(r • v)(t) = v(t + r)` of a smooth free loop by
`r ∈ AddCircle (1 : ℝ)`. -/
def reparamLoop (r : AddCircle (1 : ℝ)) (v : SmoothLoopSpace I M) : SmoothLoopSpace I M :=
  ⟨fun t ↦ v (t + r), v.contMDiff.comp (contMDiff_id.add contMDiff_const)⟩

/-- Unfolding formula for `reparamLoop`. -/
theorem reparamLoop_def (r : AddCircle (1 : ℝ)) (v : SmoothLoopSpace I M) :
    reparamLoop r v = ⟨fun t ↦ v (t + r), v.contMDiff.comp (contMDiff_id.add contMDiff_const)⟩ :=
  (rfl)

@[simp, grind =]
theorem reparamLoop_apply (r : AddCircle (1 : ℝ)) (v : SmoothLoopSpace I M)
    (t : AddCircle (1 : ℝ)) :
    reparamLoop r v t = v (t + r) :=
  (rfl)

@[simp]
theorem reparamLoop_zero (v : SmoothLoopSpace I M) :
    reparamLoop 0 v = v := by
  ext t
  simp

theorem reparamLoop_add (r₁ r₂ : AddCircle (1 : ℝ)) (v : SmoothLoopSpace I M) :
    reparamLoop (r₁ + r₂) v = reparamLoop r₁ (reparamLoop r₂ v) := by
  ext t
  simp only [reparamLoop_apply]
  congr 1
  abel

/-- Additive circle action of `AddCircle (1 : ℝ)` on `SmoothLoopSpace I M` by domain translation. -/
instance instAddActionLoopSpace :
    AddAction (AddCircle (1 : ℝ)) (SmoothLoopSpace I M) where
  vadd := reparamLoop
  zero_vadd := reparamLoop_zero
  add_vadd := reparamLoop_add

@[simp]
theorem vadd_loopSpace_apply (r : AddCircle (1 : ℝ)) (v : SmoothLoopSpace I M)
    (t : AddCircle (1 : ℝ)) :
    (r +ᵥ v) t = v (t + r) :=
  (rfl)

/-- Extended circle action `r • (v, τ) = (r • v, τ)` on `SmoothLoopSpace I M × ℝ`
(trivial on `ℝ`). -/
def reparamPair (r : AddCircle (1 : ℝ)) (p : SmoothLoopSpace I M × ℝ) :
    SmoothLoopSpace I M × ℝ :=
  (reparamLoop r p.1, p.2)

/-- Unfolding formula for `reparamPair`. -/
theorem reparamPair_def (r : AddCircle (1 : ℝ)) (p : SmoothLoopSpace I M × ℝ) :
    reparamPair r p = (reparamLoop r p.1, p.2) :=
  (rfl)

@[grind =]
theorem reparamPair_mk (r : AddCircle (1 : ℝ)) (v : SmoothLoopSpace I M) (τ : ℝ) :
    reparamPair r (v, τ) = (reparamLoop r v, τ) :=
  (rfl)

@[simp]
theorem reparamPair_zero (p : SmoothLoopSpace I M × ℝ) :
    reparamPair 0 p = p := by
  rcases p with ⟨v, τ⟩
  simp [reparamPair_mk]

theorem reparamPair_add (r₁ r₂ : AddCircle (1 : ℝ)) (p : SmoothLoopSpace I M × ℝ) :
    reparamPair (r₁ + r₂) p = reparamPair r₁ (reparamPair r₂ p) := by
  rcases p with ⟨v, τ⟩
  simp [reparamPair_mk, reparamLoop_add]

/-- Time-reversing loop `involutionLoop v (t) = v(-t)` on `SmoothLoopSpace I M`. -/
def involutionLoop (v : SmoothLoopSpace I M) : SmoothLoopSpace I M :=
  ⟨fun t ↦ v (-t), v.contMDiff.comp (contMDiff_neg (I := 𝓘(ℝ, ℝ)) (n := ∞))⟩

/-- Unfolding formula for `involutionLoop`. -/
theorem involutionLoop_def (v : SmoothLoopSpace I M) :
    involutionLoop v = ⟨fun t ↦ v (-t), v.contMDiff.comp (contMDiff_neg (I := 𝓘(ℝ, ℝ)) (n := ∞))⟩ :=
  (rfl)

@[simp, grind =]
theorem involutionLoop_apply (v : SmoothLoopSpace I M) (t : AddCircle (1 : ℝ)) :
    involutionLoop v t = v (-t) :=
  (rfl)

@[simp]
theorem involutionLoop_involutionLoop (v : SmoothLoopSpace I M) :
    involutionLoop (involutionLoop v) = v := by
  ext t
  simp

/-- The time-reversal involution `ℐ(v, τ) = (v⁻, -τ)` on `SmoothLoopSpace I M × ℝ`, where
`v⁻(t) = v(-t)`. -/
def rabinowitzInvolution (p : SmoothLoopSpace I M × ℝ) :
    SmoothLoopSpace I M × ℝ :=
  (involutionLoop p.1, -p.2)

/-- Unfolding formula for `rabinowitzInvolution`. -/
theorem rabinowitzInvolution_def (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzInvolution p = (involutionLoop p.1, -p.2) :=
  (rfl)

@[grind =]
theorem rabinowitzInvolution_mk (v : SmoothLoopSpace I M) (τ : ℝ) :
    rabinowitzInvolution (v, τ) = (involutionLoop v, -τ) :=
  (rfl)

/-- `rabinowitzInvolution` is an involution: `ℐ(ℐ(p)) = p`. -/
@[simp]
theorem rabinowitzInvolution_involutive (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzInvolution (rabinowitzInvolution p) = p := by
  rcases p with ⟨v, τ⟩
  simp [rabinowitzInvolution_mk]

private theorem curveVelocity_loopLift_eq_mfderiv_timeVectorField
    (v : SmoothLoopSpace I M) (t : ℝ) :
    TauCeti.Manifold.curveVelocity I (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) t =
      mfderiv 𝓘(ℝ, ℝ) I v (t : AddCircle (1 : ℝ)) (AddCircle.timeVectorField (1 : ℝ) _) := by
  rw [TauCeti.Manifold.curveVelocity_apply]
  have hcomp := mfderiv_comp t ((v.contMDiff _).mdifferentiableAt (by simp))
    (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).mdifferentiableAt
  have h1 := congrArg (fun L ↦ L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) hcomp
  rw [ContinuousLinearMap.comp_apply] at h1
  have hcoe : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) t
      (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      AddCircle.timeVectorField (1 : ℝ) (t : AddCircle (1 : ℝ)) := by
    simp only [AddCircle.mfderiv_coe, AddCircle.timeVectorField_apply]
    rfl
  rwa [hcoe] at h1

section WithManifold

variable [IsManifold I ∞ M]

/-- A `1`-periodic `C¹` curve has `1`-periodic line-integral integrand, so shifting `[0, 1]` by `s`
preserves `pathIntegral`. -/
private theorem pathIntegral_periodic_shift (α : TauCeti.SmoothForm I M ℝ 1)
    (v : SmoothLoopSpace I M) (s : ℝ) :
    TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) s (s + 1) =
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 := by
  let γ : ℝ → M := fun t ↦ v (t : AddCircle (1 : ℝ))
  let f : ℝ → ℝ := fun t ↦ α.1 (γ t) fun _ ↦ TauCeti.Manifold.curveVelocity I γ t
  have hf_per : Function.Periodic f 1 := fun t ↦ by
    let φ := (TauCeti.SmoothForm.mpullback v v.contMDiff α).1
    have hφ_eq (u : ℝ) : f u = φ (u : AddCircle (1 : ℝ))
        fun _ ↦ AddCircle.timeVectorField (1 : ℝ) (u : AddCircle (1 : ℝ)) := by
      dsimp only [f, φ, γ]
      rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
      exact congrArg _ (funext fun _ ↦ curveVelocity_loopLift_eq_mfderiv_timeVectorField v u)
    have hcoe : ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by simp
    rw [hφ_eq (t + 1), hφ_eq t, hcoe]
  rw [TauCeti.pathIntegral_def, TauCeti.pathIntegral_def]
  have hsh := hf_per.intervalIntegral_add_eq s 0
  rwa [zero_add] at hsh

/-- **Invariance of the Rabinowitz action functional under circle reparametrizations**:
`𝒜^H(r • v, τ) = 𝒜^H(v, τ)` for every `r ∈ S¹ = AddCircle (1 : ℝ)`. -/
@[simp]
theorem rabinowitzAction_reparamPair (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (r : AddCircle (1 : ℝ)) (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzAction α H (reparamPair r p) = rabinowitzAction α H p := by
  rcases p with ⟨v, τ⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective r
  rw [reparamPair_mk, rabinowitzAction_eq_pathIntegral, rabinowitzAction_eq_pathIntegral]
  have hα0 := TauCeti.IsSmoothForm.of_le (m := 0) (n := ∞) α.isSmoothForm (by simp)
  have hγ1 : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) :=
    (contMDiff_loopLift v).of_le (by simp)
  have harea : TauCeti.pathIntegral α.1
      (fun t : ℝ ↦ reparamLoop (s : AddCircle (1 : ℝ)) v (t : AddCircle (1 : ℝ))) 0 1 =
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 := by
    have hfun : (fun t : ℝ ↦ reparamLoop (s : AddCircle (1 : ℝ)) v (t : AddCircle (1 : ℝ))) =
        fun t : ℝ ↦ v ((1 * t + s : ℝ) : AddCircle (1 : ℝ)) :=
      funext fun t ↦ by simp only [reparamLoop_apply, one_mul, ← AddCircle.coe_add]
    rw [hfun, TauCeti.pathIntegral_comp_mul_add hα0 hγ1 1 s 0 1,
      mul_zero, zero_add, one_mul, add_comm 1 s]
    exact pathIntegral_periodic_shift α v s
  have hH_int :
      (∫ t in (0 : ℝ)..1, H (reparamLoop (s : AddCircle (1 : ℝ)) v (t : AddCircle (1 : ℝ)))) =
        ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) := by
    have hfun : (fun t : ℝ ↦ H (reparamLoop (s : AddCircle (1 : ℝ)) v (t : AddCircle (1 : ℝ)))) =
        fun t : ℝ ↦ H (v ((t + s : ℝ) : AddCircle (1 : ℝ))) :=
      funext fun t ↦ by simp only [reparamLoop_apply, ← AddCircle.coe_add]
    rw [hfun,
      intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ H (v (t : AddCircle (1 : ℝ)))) s,
      zero_add, add_comm 1 s]
    have hper : Function.Periodic (fun t : ℝ ↦ H (v (t : AddCircle (1 : ℝ)))) 1 :=
      fun t ↦ congrArg H (periodic_loopLift v t)
    have hsh := hper.intervalIntegral_add_eq s 0
    rwa [zero_add] at hsh
  rw [harea, hH_int]

/-- Circle reparametrization preserves critical points of the Rabinowitz action functional. -/
theorem IsRabinowitzCriticalPoint.reparamPair {σ : TauCeti.SmoothTwoForm I M} {H : M → ℝ}
    {p : SmoothLoopSpace I M × ℝ} (hcrit : IsRabinowitzCriticalPoint σ H p)
    (r : AddCircle (1 : ℝ)) :
    IsRabinowitzCriticalPoint σ H (reparamPair r p) := by
  rcases p with ⟨v, τ⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective r
  refine ⟨fun t ↦ ?_, fun x ↦ hcrit.2 (x + (s : AddCircle (1 : ℝ)))⟩
  have hcv_v (x : AddCircle (1 : ℝ)) :
      mfderiv 𝓘(ℝ, ℝ) I v x (AddCircle.timeVectorField (1 : ℝ) x) =
        τ • rabinowitzHamVectorField σ H (v x) := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← curveVelocity_loopLift_eq_mfderiv_timeVectorField v u, hcrit.1 u]
  have htr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : AddCircle (1 : ℝ) ↦ x + (s : AddCircle (1 : ℝ))) := contMDiff_id.add contMDiff_const
  have hcomp_w := mfderiv_comp (t : AddCircle (1 : ℝ))
    ((v.contMDiff _).mdifferentiableAt (by simp)) ((htr _).mdifferentiableAt (by simp))
  change TauCeti.Manifold.curveVelocity I
      (fun u : ℝ ↦ reparamLoop (s : AddCircle (1 : ℝ)) v (u : AddCircle (1 : ℝ))) t =
    τ • rabinowitzHamVectorField σ H
      (reparamLoop (s : AddCircle (1 : ℝ)) v (t : AddCircle (1 : ℝ)))
  rw [curveVelocity_loopLift_eq_mfderiv_timeVectorField]
  have hstep2 := congrArg
    (fun L ↦ L (AddCircle.timeVectorField (1 : ℝ) (t : AddCircle (1 : ℝ)))) hcomp_w
  rw [ContinuousLinearMap.comp_apply] at hstep2
  have hadd_tv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (· + (s : AddCircle (1 : ℝ))) (t : AddCircle (1 : ℝ))
      (AddCircle.timeVectorField (1 : ℝ) (t : AddCircle (1 : ℝ))) =
      AddCircle.timeVectorField (1 : ℝ) ((t : AddCircle (1 : ℝ)) + (s : AddCircle (1 : ℝ))) := by
    simp only [AddCircle.mfderiv_add_right, AddCircle.timeVectorField_apply]; rfl
  rw [hadd_tv] at hstep2
  exact hstep2.trans (hcv_v _)

/-- **Anti-invariance of the Rabinowitz action functional under the time-reversal involution**:
`𝒜^H(ℐ(v, τ)) = -𝒜^H(v, τ)`. -/
@[simp]
theorem rabinowitzAction_involution (α : TauCeti.SmoothForm I M ℝ 1) (H : M → ℝ)
    (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzAction α H (rabinowitzInvolution p) = -rabinowitzAction α H p := by
  rcases p with ⟨v, τ⟩
  rw [rabinowitzInvolution_mk, rabinowitzAction_eq_pathIntegral, rabinowitzAction_eq_pathIntegral]
  have hα0 := TauCeti.IsSmoothForm.of_le (m := 0) (n := ∞) α.isSmoothForm (by simp)
  have hγ1 : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) :=
    (contMDiff_loopLift v).of_le (by simp)
  have harea :
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ involutionLoop v (t : AddCircle (1 : ℝ))) 0 1 =
        -TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 := by
    have hfun : (fun t : ℝ ↦ involutionLoop v (t : AddCircle (1 : ℝ))) =
        fun t : ℝ ↦ v ((1 - t : ℝ) : AddCircle (1 : ℝ)) := funext fun t ↦ by
      rw [involutionLoop_apply, AddCircle.coe_sub, AddCircle.coe_period (1 : ℝ), zero_sub]
    rw [hfun, TauCeti.pathIntegral_comp_sub_left hα0 hγ1 1 0 1, sub_self, sub_zero]
  have hH_int : (∫ t in (0 : ℝ)..1, H (involutionLoop v (t : AddCircle (1 : ℝ)))) =
      ∫ t in (0 : ℝ)..1, H (v (t : AddCircle (1 : ℝ))) := by
    have hfun : (fun t : ℝ ↦ H (involutionLoop v (t : AddCircle (1 : ℝ)))) =
        fun t : ℝ ↦ H (v ((-t : ℝ) : AddCircle (1 : ℝ))) :=
      funext fun t ↦ by simp only [involutionLoop_apply, AddCircle.coe_neg]
    rw [hfun, intervalIntegral.integral_comp_neg (fun t : ℝ ↦ H (v (t : AddCircle (1 : ℝ)))),
      neg_zero]
    have hper : Function.Periodic (fun t : ℝ ↦ H (v (t : AddCircle (1 : ℝ)))) 1 :=
      fun t ↦ congrArg H (periodic_loopLift v t)
    simpa using hper.intervalIntegral_add_eq (-1) 0
  rw [harea, hH_int]; ring

/-- `rabinowitzInvolution` preserves critical points of `rabinowitzAction`. -/
theorem IsRabinowitzCriticalPoint.involution {σ : TauCeti.SmoothTwoForm I M} {H : M → ℝ}
    {p : SmoothLoopSpace I M × ℝ} (hcrit : IsRabinowitzCriticalPoint σ H p) :
    IsRabinowitzCriticalPoint σ H (rabinowitzInvolution p) := by
  rcases p with ⟨v, τ⟩
  refine ⟨fun t ↦ ?_, fun x ↦ hcrit.2 (-x)⟩
  have hcv_v (x : AddCircle (1 : ℝ)) :
      mfderiv 𝓘(ℝ, ℝ) I v x (AddCircle.timeVectorField (1 : ℝ) x) =
        τ • rabinowitzHamVectorField σ H (v x) := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← curveVelocity_loopLift_eq_mfderiv_timeVectorField v u, hcrit.1 u]
  have hneg_mf (x : AddCircle (1 : ℝ)) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : AddCircle (1 : ℝ) ↦ -y) x = -ContinuousLinearMap.id ℝ ℝ := by
    have heq : (fun y : AddCircle (1 : ℝ) ↦ -y) = fun y ↦ (-1 : ℤ) • y := funext fun y ↦ by simp
    rw [heq, AddCircle.mfderiv_zsmul, neg_one_zsmul]
  have hneg_sm := contMDiff_neg (I := 𝓘(ℝ, ℝ)) (n := ∞) (G := AddCircle (1 : ℝ))
  have hcomp_w := mfderiv_comp (t : AddCircle (1 : ℝ))
    ((v.contMDiff _).mdifferentiableAt (by simp)) ((hneg_sm _).mdifferentiableAt (by simp))
  change TauCeti.Manifold.curveVelocity I
      (fun u : ℝ ↦ involutionLoop v (u : AddCircle (1 : ℝ))) t =
    (-τ) • rabinowitzHamVectorField σ H (involutionLoop v (t : AddCircle (1 : ℝ)))
  rw [curveVelocity_loopLift_eq_mfderiv_timeVectorField]
  have hstep2 := congrArg
    (fun L ↦ L (AddCircle.timeVectorField (1 : ℝ) (t : AddCircle (1 : ℝ)))) hcomp_w
  rw [ContinuousLinearMap.comp_apply] at hstep2
  have hneg_tv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : AddCircle (1 : ℝ) ↦ -y) (t : AddCircle (1 : ℝ))
      (AddCircle.timeVectorField (1 : ℝ) (t : AddCircle (1 : ℝ))) =
      -AddCircle.timeVectorField (1 : ℝ) (-(t : AddCircle (1 : ℝ))) := by
    simp only [hneg_mf, AddCircle.timeVectorField_apply]; rfl
  rw [hneg_tv, map_neg, hcv_v, ← neg_smul] at hstep2
  exact hstep2

/-- **Invariance of `rabinowitzAction` under exact changes of primitive**: if `α' - α = df` for a
`C¹` function `f : M → ℝ`, then `rabinowitzAction α' H = rabinowitzAction α H` everywhere on
`SmoothLoopSpace I M × ℝ`. -/
theorem rabinowitzAction_eq_of_sub_eq_mextDeriv {α α' : TauCeti.SmoothForm I M ℝ 1}
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hsub : α'.1 - α.1 = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f))
    (H : M → ℝ) (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzAction α' H p = rabinowitzAction α H p := by
  rcases p with ⟨v, τ⟩
  rw [rabinowitzAction_eq_pathIntegral, rabinowitzAction_eq_pathIntegral]
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) :=
    (contMDiff_loopLift v).of_le (by simp)
  have hα'0 := TauCeti.IsSmoothForm.of_le (m := 0) (n := ∞) α'.isSmoothForm (by simp)
  have hα0 := TauCeti.IsSmoothForm.of_le (m := 0) (n := ∞) α.isSmoothForm (by simp)
  have hdiff : TauCeti.pathIntegral α'.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 -
      TauCeti.pathIntegral α.1 (fun t : ℝ ↦ v (t : AddCircle (1 : ℝ))) 0 1 = 0 := by
    have hi1 := hα'0.intervalIntegrable_apply_curveVelocity hγ 0 1
    have hi2 := hα0.intervalIntegrable_apply_curveVelocity hγ 0 1
    have hv10 : v ((1 : ℝ) : AddCircle (1 : ℝ)) = v ((0 : ℝ) : AddCircle (1 : ℝ)) :=
      loopLift_one_eq_zero v
    rw [← TauCeti.pathIntegral_sub hi1 hi2, hsub,
      TauCeti.pathIntegral_mextDeriv_ofFunction hf hγ 0 1, hv10, sub_self]
  linarith [hdiff]

end WithManifold

/-- **Dihedral relation** between circle reparametrization and time-reversal involution:
`ℐ(r • p) = (-r) • ℐ(p)`. -/
theorem rabinowitzInvolution_reparamPair (r : AddCircle (1 : ℝ))
    (p : SmoothLoopSpace I M × ℝ) :
    rabinowitzInvolution (reparamPair r p) = reparamPair (-r) (rabinowitzInvolution p) := by
  rcases p with ⟨v, τ⟩
  ext t <;> simp [reparamPair_mk, rabinowitzInvolution_mk, neg_add_eq_sub, sub_eq_add_neg]

end CircleActionAndInvolution

end Papers.arxiv_2609_39951
