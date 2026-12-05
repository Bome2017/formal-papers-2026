module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2607_28785.Defs
public import Papers.arxiv_2607_28785.GenericityProofs
public import Papers.arxiv_2607_28785.PlanarBound

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Dimension Reduction, Persistence, and the Three-Charge Maxwell Bound

This module establishes smoothness and explicit gradient formulas for the three-charge Riesz
or Coulomb potential, proves invariance of nondegenerate equilibria under charge scaling and
Euclidean similarities, reduces arbitrary configurations in `ℝⁿ` (`n ≥ 2`) to normalized planar
configurations via orthogonal projection onto the affine span of the charges, proves
open-triangle containment in the noncollinear planar case, and completes the Implicit Function
Theorem perturbation argument for the unconditional main three-charge bound
(`Theorem \label{thm:main}`) under standard Lean axioms.

## Main declarations

* `explicitGrad`, `hasGradientAt_potential`, `gradient_potential_eq`,
  `contDiffAt_potential_uncurried`, `contDiffAt_gradient_potential`: joint smoothness and explicit
  gradient formula on `chargeDomain pos`.
* `isEquilibrium_smul_charge_iff`, `isNondegEquilibrium_smul_charge_iff`,
  `isEquilibrium_add_const_iff`, `isNondegEquilibrium_add_const_iff`,
  `isEquilibrium_linearIsometryEquiv_iff`, `isNondegEquilibrium_linearIsometryEquiv_iff`,
  `isEquilibrium_smul_pos_iff`, `isNondegEquilibrium_smul_pos_iff`: charge-scaling and similarity
  invariance of equilibria and nondegenerate equilibria.
* `equilibrium_mem_affineSpan`, `equilibrium_mem_convexHull`,
  `equilibrium_mem_interior_convexHull`, `exists_planar_nondegEquilibrium_finset`: affine-span and
  open-triangle containment, and reduction from `ℝⁿ` (`n ≥ 2`) to `ℝ²`.
* `eventually_exists_finset_nondegEquilibrium`,
  `exists_generic_normPos_nondegEquilibrium_finset`,
  `exists_generic_noncritical_normPos_nondegEquilibrium_finset`: Implicit Function Theorem
  persistence into the dense generic parameter locus.
* `maxwell_three_charge_bound_planar`, `maxwell_three_charge_bound`,
  `finite_isNondegEquilibrium`, `ncard_isNondegEquilibrium_le_six`: unconditional upper bound `6`
  on nondegenerate equilibria of three positive charges in `ℝⁿ` (`n ≥ 2`).

## Source correspondence

* Section `\label{sec:introduction}` (`\eqref{eq:potential}`, lines 114--115,
  `Theorem \label{thm:main}`): `equilibrium_mem_affineSpan`,
  `equilibrium_mem_interior_convexHull`, `maxwell_three_charge_bound`,
  `finite_isNondegEquilibrium`, `ncard_isNondegEquilibrium_le_six`.
* Section `\label{sec:genericity}` (Proof of `Theorem \label{thm:main}`, lines 631--652):
  `eventually_exists_finset_nondegEquilibrium`, `exists_planar_nondegEquilibrium_finset`,
  `exists_generic_noncritical_normPos_nondegEquilibrium_finset`,
  `maxwell_three_charge_bound_planar`, `maxwell_three_charge_bound`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2607_28785

/-! ### 1. Smoothness and explicit gradient formula for the three-charge potential -/

/-- Explicit vector formula for the gradient of `potential pos charge α` on `chargeDomain pos`. -/
noncomputable def explicitGrad {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i)

/-- Unapplied defining equation for `explicitGrad`. -/
theorem explicitGrad_def {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) :
    explicitGrad pos charge α = fun x ↦
      ∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) := by
  rfl

/-- Evaluation of `explicitGrad` at a point `x`. -/
@[simp, grind =]
theorem explicitGrad_apply {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    explicitGrad pos charge α x =
      ∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i) := by
  rfl

/-- Joint smoothness of `potential` composed with smooth parameter and position maps. -/
theorem contDiffAt_potential_of_maps {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {m : ℕ∞ω} {posMap : P → Fin 3 → EuclideanSpace ℝ (Fin n)}
    {chargeMap : P → Fin 3 → ℝ} {alphaMap : P → ℝ}
    {xMap : P → EuclideanSpace ℝ (Fin n)} {p₀ : P}
    (hpos : ContDiffAt ℝ m posMap p₀) (hcharge : ContDiffAt ℝ m chargeMap p₀)
    (halpha : ContDiffAt ℝ m alphaMap p₀) (hx : ContDiffAt ℝ m xMap p₀)
    (hdom : xMap p₀ ∈ chargeDomain (posMap p₀)) :
    ContDiffAt ℝ m (fun p ↦ potential (posMap p) (chargeMap p) (alphaMap p) (xMap p)) p₀ := by
  simp only [potential_def]
  refine ContDiffAt.sum fun i _ ↦ ?_
  have hpi : ContDiffAt ℝ m (fun p ↦ posMap p i) p₀ :=
    (contDiffAt_apply ℝ _ i (posMap p₀)).comp p₀ hpos
  have hci : ContDiffAt ℝ m (fun p ↦ chargeMap p i) p₀ :=
    (contDiffAt_apply ℝ _ i (chargeMap p₀)).comp p₀ hcharge
  have hdiff_ne : xMap p₀ - posMap p₀ i ≠ 0 := sub_ne_zero.mpr (hdom i)
  have hsq_ne : ‖xMap p₀ - posMap p₀ i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hdiff_ne)
  exact hci.mul (((hx.sub hpi).norm_sq ℝ).rpow halpha.neg hsq_ne)

/-- Joint `C^∞` smoothness of `potential` in `(pos, charge, α, x)` for `x ∈ chargeDomain pos`. -/
theorem contDiffAt_potential_uncurried {n : ℕ} {m : ℕ∞ω}
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ chargeDomain pos) :
    ContDiffAt ℝ m
      (fun q : (Fin 3 → EuclideanSpace ℝ (Fin n)) × (Fin 3 → ℝ) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        potential q.1 q.2.1 q.2.2.1 q.2.2.2)
      (pos, charge, α, x) :=
  contDiffAt_potential_of_maps contDiffAt_fst (contDiffAt_fst.comp _ contDiffAt_snd)
    (contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd))
    (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)) hx

/-- Smoothness of `potential pos charge α` at any `x ∈ chargeDomain pos`. -/
theorem contDiffAt_potential {n : ℕ} {m : ℕ∞ω}
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ chargeDomain pos) :
    ContDiffAt ℝ m (potential pos charge α) x :=
  contDiffAt_potential_of_maps contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id hx

/-- Joint smoothness of `explicitGrad` composed with smooth parameter and position maps. -/
theorem contDiffAt_explicitGrad_of_maps {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {m : ℕ∞ω} {posMap : P → Fin 3 → EuclideanSpace ℝ (Fin n)}
    {chargeMap : P → Fin 3 → ℝ} {alphaMap : P → ℝ}
    {xMap : P → EuclideanSpace ℝ (Fin n)} {p₀ : P}
    (hpos : ContDiffAt ℝ m posMap p₀) (hcharge : ContDiffAt ℝ m chargeMap p₀)
    (halpha : ContDiffAt ℝ m alphaMap p₀) (hx : ContDiffAt ℝ m xMap p₀)
    (hdom : xMap p₀ ∈ chargeDomain (posMap p₀)) :
    ContDiffAt ℝ m (fun p ↦ explicitGrad (posMap p) (chargeMap p) (alphaMap p) (xMap p)) p₀ := by
  simp only [explicitGrad_apply]
  refine ContDiffAt.sum fun i _ ↦ ?_
  have hpi : ContDiffAt ℝ m (fun p ↦ posMap p i) p₀ :=
    (contDiffAt_apply ℝ _ i (posMap p₀)).comp p₀ hpos
  have hci : ContDiffAt ℝ m (fun p ↦ chargeMap p i) p₀ :=
    (contDiffAt_apply ℝ _ i (chargeMap p₀)).comp p₀ hcharge
  have hdiff_ne : xMap p₀ - posMap p₀ i ≠ 0 := sub_ne_zero.mpr (hdom i)
  have hsq_ne : ‖xMap p₀ - posMap p₀ i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hdiff_ne)
  have hcoef : ContDiffAt ℝ m
      (fun p ↦ -2 * alphaMap p * chargeMap p i *
        (‖xMap p - posMap p i‖ ^ 2) ^ (-alphaMap p - 1)) p₀ :=
    ((contDiffAt_const.mul halpha).mul hci).mul
      (((hx.sub hpi).norm_sq ℝ).rpow (halpha.neg.sub contDiffAt_const) hsq_ne)
  exact hcoef.smul (hx.sub hpi)

/-- Smoothness of `explicitGrad pos charge α` at any `x ∈ chargeDomain pos`. -/
theorem contDiffAt_explicitGrad {n : ℕ} {m : ℕ∞ω}
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ chargeDomain pos) :
    ContDiffAt ℝ m (explicitGrad pos charge α) x :=
  contDiffAt_explicitGrad_of_maps contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id
    hx

/-- Explicit `HasGradientAt` formula for `potential pos charge α` at `x ∈ chargeDomain pos`. -/
theorem hasGradientAt_potential {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    HasGradientAt (potential pos charge α) (explicitGrad pos charge α x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, funext (potential_def pos charge α)]
  have hterm : ∀ i : Fin 3, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ charge i * (‖y - pos i‖ ^ 2) ^ (-α))
      (charge i • ((-α) * (‖x - pos i‖ ^ 2) ^ (-α - 1)) •
        (2 • (innerSL ℝ (x - pos i)).comp (.id ℝ _))) x := by
    intro i
    have hne : x - pos i ≠ 0 := sub_ne_zero.mpr (hx i)
    have hsq_ne : ‖x - pos i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - pos i‖ ^ 2)
        (2 • (innerSL ℝ (x - pos i)).comp (.id ℝ _)) x :=
      ((hasFDerivAt_id x).sub_const (pos i)).norm_sq
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (-α))
        ((-α) * (‖x - pos i‖ ^ 2) ^ (-α - 1)) (‖x - pos i‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hsq_ne)
    exact (hd2.comp_hasFDerivAt x hd1).const_mul (charge i)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_id,
    innerSL_apply_apply, explicitGrad_apply, toDual_apply_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit gradient formula for `potential pos charge α` on `chargeDomain pos`. -/
theorem gradient_potential_eq {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    gradient (potential pos charge α) x = explicitGrad pos charge α x :=
  (hasGradientAt_potential hx).gradient

/-- Local equality between `gradient (potential pos charge α)` and `explicitGrad pos charge α`
near any point of `chargeDomain pos`. -/
theorem gradient_potential_eventuallyEq {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    gradient (potential pos charge α) =ᶠ[𝓝 x] explicitGrad pos charge α := by
  filter_upwards [(isOpen_chargeDomain pos).mem_nhds hx] with y hy
  exact gradient_potential_eq hy

/-- Smoothness of `gradient (potential pos charge α)` at any `x ∈ chargeDomain pos`. -/
theorem contDiffAt_gradient_potential {n : ℕ} {m : ℕ∞ω}
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ chargeDomain pos) :
    ContDiffAt ℝ m (gradient (potential pos charge α)) x :=
  (contDiffAt_explicitGrad hx).congr_of_eventuallyEq (gradient_potential_eventuallyEq hx)

/-- Differentiability of `gradient (potential pos charge α)` at any `x ∈ chargeDomain pos`. -/
theorem differentiableAt_gradient_potential {n : ℕ}
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ chargeDomain pos) :
    DifferentiableAt ℝ (gradient (potential pos charge α)) x :=
  (contDiffAt_gradient_potential (m := ∞) hx).differentiableAt (by simp)

/-! ### 2. Charge-scaling, affine-isometric, and similarity invariance -/

/-- Scaling the charge vector by `c` scales `potential` by `c`. -/
theorem potential_smul_charge {n : ℕ} (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    potential pos (c • charge) α x = c * potential pos charge α x := by
  simp only [potential_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Scaling the charge vector by `c` scales `gradient (potential pos charge α)` by `c` on
`chargeDomain pos`. -/
theorem gradient_potential_smul_charge {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    gradient (potential pos (c • charge) α) x = c • gradient (potential pos charge α) x := by
  rw [gradient_potential_eq hx, gradient_potential_eq hx, explicitGrad_apply, explicitGrad_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  ring

/-- Scaling the charge vector by `c` scales the Hessian operator `fderiv ℝ (gradient ...)` by `c`
on `chargeDomain pos`. -/
theorem fderiv_gradient_potential_smul_charge {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    fderiv ℝ (gradient (potential pos (c • charge) α)) x =
      c • fderiv ℝ (gradient (potential pos charge α)) x := by
  have heq : gradient (potential pos (c • charge) α) =ᶠ[𝓝 x]
      fun y ↦ c • gradient (potential pos charge α) y := by
    filter_upwards [(isOpen_chargeDomain pos).mem_nhds hx] with y hy
    exact gradient_potential_smul_charge hy
  rw [heq.fderiv_eq]
  exact ((differentiableAt_gradient_potential hx).hasFDerivAt.const_smul c).fderiv

/-- Nonzero charge scaling preserves `IsEquilibrium`. -/
theorem isEquilibrium_smul_charge_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α c : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    IsEquilibrium pos (c • charge) α x ↔ IsEquilibrium pos charge α x := by
  refine ⟨fun ⟨hx, hg⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hg⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [gradient_potential_smul_charge hx, smul_eq_zero] at hg
    exact hg.resolve_left hc
  · rw [gradient_potential_smul_charge hx, hg, smul_zero]

/-- Nonzero charge scaling preserves `IsNondegEquilibrium`. -/
theorem isNondegEquilibrium_smul_charge_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α c : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    IsNondegEquilibrium pos (c • charge) α x ↔ IsNondegEquilibrium pos charge α x := by
  rw [isNondegEquilibrium_iff, isNondegEquilibrium_iff, isEquilibrium_smul_charge_iff hc]
  refine and_congr_right fun ⟨hx, _⟩ ↦ ?_
  rw [fderiv_gradient_potential_smul_charge hx]
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ hinj ?_⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, huv]
  · simp only [FunLike.coe_smul, Pi.smul_apply] at huv
    exact smul_right_injective _ hc huv

/-- Domain compatibility under an affine-isometric embedding `y ↦ v + ι y`. -/
theorem mem_chargeDomain_affineIsometry_iff {m n : ℕ}
    {pos_m : Fin 3 → EuclideanSpace ℝ (Fin m)} {pos_n : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, pos_n i = v + ι (pos_m i)) (y : EuclideanSpace ℝ (Fin m)) :
    v + ι y ∈ chargeDomain pos_n ↔ y ∈ chargeDomain pos_m := by
  simp only [mem_chargeDomain_iff, hpos, ne_eq, add_right_inj, ι.injective.eq_iff]

/-- Potential invariance under an affine-isometric embedding `y ↦ v + ι y`. -/
theorem potential_affineIsometry {m n : ℕ}
    {pos_m : Fin 3 → EuclideanSpace ℝ (Fin m)} {pos_n : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, pos_n i = v + ι (pos_m i)) (charge : Fin 3 → ℝ) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    potential pos_n charge α (v + ι y) = potential pos_m charge α y := by
  simp only [potential_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : v + ι y - pos_n i = ι (y - pos_m i) := by
    rw [hpos i, add_sub_add_left_eq_sub, map_sub]
  rw [hsub, ι.norm_map]

/-- Gradient equivariance under an affine-isometric embedding `y ↦ v + ι y`. -/
theorem gradient_potential_affineIsometry {m n : ℕ}
    {pos_m : Fin 3 → EuclideanSpace ℝ (Fin m)} {pos_n : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, pos_n i = v + ι (pos_m i)) {charge : Fin 3 → ℝ} {α : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ chargeDomain pos_m) :
    gradient (potential pos_n charge α) (v + ι y) =
      ι (gradient (potential pos_m charge α) y) := by
  have hy_n : v + ι y ∈ chargeDomain pos_n := (mem_chargeDomain_affineIsometry_iff hpos y).mpr hy
  rw [gradient_potential_eq hy_n, gradient_potential_eq hy, explicitGrad_apply,
    explicitGrad_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : v + ι y - pos_n i = ι (y - pos_m i) := by
    rw [hpos i, add_sub_add_left_eq_sub, map_sub]
  rw [hsub, ι.norm_map, map_smul]

/-- Hessian equivariance along the image of an affine-isometric embedding `y ↦ v + ι y`. -/
theorem fderiv_gradient_potential_affineIsometry_apply {m n : ℕ}
    {pos_m : Fin 3 → EuclideanSpace ℝ (Fin m)} {pos_n : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, pos_n i = v + ι (pos_m i)) {charge : Fin 3 → ℝ} {α : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ chargeDomain pos_m)
    (w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (gradient (potential pos_n charge α)) (v + ι y) (ι w) =
      ι (fderiv ℝ (gradient (potential pos_m charge α)) y w) := by
  have hy_n : v + ι y ∈ chargeDomain pos_n := (mem_chargeDomain_affineIsometry_iff hpos y).mpr hy
  have heq : (fun z ↦ gradient (potential pos_n charge α) (v + ι z)) =ᶠ[𝓝 y]
      fun z ↦ ι.toContinuousLinearMap (gradient (potential pos_m charge α) z) := by
    filter_upwards [(isOpen_chargeDomain pos_m).mem_nhds hy] with z hz
    exact gradient_potential_affineIsometry hpos hz
  have hlhs : HasFDerivAt (fun z ↦ gradient (potential pos_n charge α) (v + ι z))
      ((fderiv ℝ (gradient (potential pos_n charge α)) (v + ι y)).comp ι.toContinuousLinearMap)
      y := by
    have haff : HasFDerivAt (fun z ↦ v + ι.toContinuousLinearMap z) ι.toContinuousLinearMap y :=
      (ι.toContinuousLinearMap.hasFDerivAt).const_add v
    exact (differentiableAt_gradient_potential hy_n).hasFDerivAt.comp y haff
  have hrhs : HasFDerivAt
      (fun z ↦ ι.toContinuousLinearMap (gradient (potential pos_m charge α) z))
      (ι.toContinuousLinearMap.comp (fderiv ℝ (gradient (potential pos_m charge α)) y)) y :=
    ι.toContinuousLinearMap.hasFDerivAt.comp y
      (differentiableAt_gradient_potential hy).hasFDerivAt
  have hfd := (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs
  exact DFunLike.congr_fun hfd w

/-- Equilibrium equivalence along an affine-isometric embedding `y ↦ v + ι y`. -/
theorem isEquilibrium_affineIsometry_iff {m n : ℕ}
    {pos_m : Fin 3 → EuclideanSpace ℝ (Fin m)} {pos_n : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, pos_n i = v + ι (pos_m i)) {charge : Fin 3 → ℝ} {α : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} :
    IsEquilibrium pos_n charge α (v + ι y) ↔ IsEquilibrium pos_m charge α y := by
  rw [isEquilibrium_iff, isEquilibrium_iff, mem_chargeDomain_affineIsometry_iff hpos y]
  refine and_congr_right fun hy ↦ ?_
  rw [gradient_potential_affineIsometry hpos hy]
  exact ⟨fun h ↦ ι.injective (h.trans (map_zero ι).symm), fun h ↦ by rw [h, map_zero]⟩

/-- Restricting a nondegenerate equilibrium from `ℝⁿ` along an affine-isometric embedding
`y ↦ v + ι y` yields a nondegenerate equilibrium in `ℝᵐ`. -/
theorem isNondegEquilibrium_of_affineIsometry {m n : ℕ}
    {pos_m : Fin 3 → EuclideanSpace ℝ (Fin m)} {pos_n : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, pos_n i = v + ι (pos_m i)) {charge : Fin 3 → ℝ} {α : ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hnd : IsNondegEquilibrium pos_n charge α (v + ι y)) :
    IsNondegEquilibrium pos_m charge α y := by
  rcases hnd with ⟨heq_n, hinj_n⟩
  have heq_m : IsEquilibrium pos_m charge α y :=
    (isEquilibrium_affineIsometry_iff hpos).mp heq_n
  refine ⟨heq_m, fun w₁ w₂ hw ↦ ι.injective (hinj_n ?_)⟩
  rw [fderiv_gradient_potential_affineIsometry_apply hpos heq_m.1 w₁,
    fderiv_gradient_potential_affineIsometry_apply hpos heq_m.1 w₂, hw]

/-- Translation invariance of `IsEquilibrium`. -/
theorem isEquilibrium_add_const_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} (v x : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium (fun i ↦ pos i + v) charge α (x + v) ↔ IsEquilibrium pos charge α x := by
  let idIso : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometry.id
  have hpos : ∀ i, pos i + v = v + idIso (pos i) := fun i ↦ add_comm (pos i) v
  simpa [idIso, add_comm] using isEquilibrium_affineIsometry_iff hpos (y := x)

/-- Translation invariance of `IsNondegEquilibrium`. -/
theorem isNondegEquilibrium_add_const_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} (v x : EuclideanSpace ℝ (Fin n)) :
    IsNondegEquilibrium (fun i ↦ pos i + v) charge α (x + v) ↔
      IsNondegEquilibrium pos charge α x := by
  let idIso : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometry.id
  constructor
  · intro h
    have hpos : ∀ i, pos i + v = v + idIso (pos i) := fun i ↦ add_comm (pos i) v
    have hx : v + idIso x = x + v := add_comm v x
    exact isNondegEquilibrium_of_affineIsometry hpos (hx.symm ▸ h)
  · intro h
    have hpos : ∀ i, pos i = -v + idIso (pos i + v) := fun i ↦ by simp [idIso]
    have hx : -v + idIso (x + v) = x := by simp [idIso]
    exact isNondegEquilibrium_of_affineIsometry hpos (hx.symm ▸ h)

/-- Linear-isometry-equivalence invariance of `IsEquilibrium`. -/
theorem isEquilibrium_linearIsometryEquiv_iff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium (fun i ↦ L (pos i)) charge α (L x) ↔ IsEquilibrium pos charge α x := by
  have hpos : ∀ i, L (pos i) = 0 + L.toLinearIsometry (pos i) := fun i ↦ (zero_add _).symm
  simpa using isEquilibrium_affineIsometry_iff hpos (y := x)

/-- Linear-isometry-equivalence invariance of `IsNondegEquilibrium`. -/
theorem isNondegEquilibrium_linearIsometryEquiv_iff {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNondegEquilibrium (fun i ↦ L (pos i)) charge α (L x) ↔
      IsNondegEquilibrium pos charge α x := by
  constructor
  · intro h
    have hpos : ∀ i, L (pos i) = 0 + L.toLinearIsometry (pos i) := fun i ↦ (zero_add _).symm
    exact isNondegEquilibrium_of_affineIsometry hpos (by simpa using h)
  · intro h
    have hpos : ∀ i, pos i = 0 + L.symm.toLinearIsometry (L (pos i)) := fun i ↦ by simp
    have hx : x = 0 + L.symm.toLinearIsometry (L x) := by simp
    exact isNondegEquilibrium_of_affineIsometry hpos (hx ▸ h)

/-- Domain compatibility under nonzero spatial scaling `x ↦ r • x`. -/
theorem mem_chargeDomain_smul_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    r • x ∈ chargeDomain (fun i ↦ r • pos i) ↔ x ∈ chargeDomain pos := by
  simp only [mem_chargeDomain_iff, (smul_right_injective _ hr).ne_iff]

/-- Gradient transformation formula under nonzero spatial scaling `x ↦ r • x`. -/
theorem gradient_potential_smul_pos {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α r : ℝ} (hr : r ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ chargeDomain pos) :
    gradient (potential (fun i ↦ r • pos i) charge α) (r • x) =
      ((r ^ 2) ^ (-α - 1) * r) • gradient (potential pos charge α) x := by
  have hx_r : r • x ∈ chargeDomain (fun i ↦ r • pos i) := (mem_chargeDomain_smul_iff hr x).mpr hx
  rw [gradient_potential_eq hx_r, gradient_potential_eq hx, explicitGrad_apply,
    explicitGrad_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : ‖r • x - r • pos i‖ ^ 2 = r ^ 2 * ‖x - pos i‖ ^ 2 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm, Real.mul_rpow (sq_nonneg r) (sq_nonneg _), ← smul_sub, smul_smul, smul_smul]
  congr 1
  ring

/-- Hessian transformation formula under nonzero spatial scaling `x ↦ r • x`. -/
theorem fderiv_gradient_potential_smul_pos_apply {n : ℕ}
    {pos : Fin 3 → EuclideanSpace ℝ (Fin n)} {charge : Fin 3 → ℝ} {α r : ℝ} (hr : r ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ chargeDomain pos)
    (w : EuclideanSpace ℝ (Fin n)) :
    r • fderiv ℝ (gradient (potential (fun i ↦ r • pos i) charge α)) (r • x) w =
      ((r ^ 2) ^ (-α - 1) * r) • fderiv ℝ (gradient (potential pos charge α)) x w := by
  have hx_r : r • x ∈ chargeDomain (fun i ↦ r • pos i) := (mem_chargeDomain_smul_iff hr x).mpr hx
  set c : ℝ := (r ^ 2) ^ (-α - 1) * r
  have heq : (fun y ↦ gradient (potential (fun i ↦ r • pos i) charge α) (r • y)) =ᶠ[𝓝 x]
      fun y ↦ c • gradient (potential pos charge α) y := by
    filter_upwards [(isOpen_chargeDomain pos).mem_nhds hx] with y hy
    exact gradient_potential_smul_pos hr hy
  have hlhs : HasFDerivAt
      (fun y ↦ gradient (potential (fun i ↦ r • pos i) charge α) (r • y))
      ((fderiv ℝ (gradient (potential (fun i ↦ r • pos i) charge α)) (r • x)).comp
        (r • ContinuousLinearMap.id ℝ _)) x :=
    (differentiableAt_gradient_potential hx_r).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul r)
  have hrhs : HasFDerivAt (fun y ↦ c • gradient (potential pos charge α) y)
      (c • fderiv ℝ (gradient (potential pos charge α)) x) x :=
    (differentiableAt_gradient_potential hx).hasFDerivAt.const_smul c
  have hfd := DFunLike.congr_fun ((hlhs.congr_of_eventuallyEq heq.symm).unique hrhs) w
  simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul] using hfd

/-- Nonzero spatial scaling `x ↦ r • x` preserves `IsEquilibrium`. -/
theorem isEquilibrium_smul_pos_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α r : ℝ} (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium (fun i ↦ r • pos i) charge α (r • x) ↔ IsEquilibrium pos charge α x := by
  rw [isEquilibrium_iff, isEquilibrium_iff, mem_chargeDomain_smul_iff hr x]
  refine and_congr_right fun hx ↦ ?_
  have hc : (r ^ 2) ^ (-α - 1) * r ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hr) _).ne' hr
  rw [gradient_potential_smul_pos hr hx, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc, fun h ↦ Or.inr h⟩

/-- Nonzero spatial scaling `x ↦ r • x` preserves `IsNondegEquilibrium`. -/
theorem isNondegEquilibrium_smul_pos_iff {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α r : ℝ} (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    IsNondegEquilibrium (fun i ↦ r • pos i) charge α (r • x) ↔
      IsNondegEquilibrium pos charge α x := by
  rw [isNondegEquilibrium_iff, isNondegEquilibrium_iff, isEquilibrium_smul_pos_iff hr x]
  refine and_congr_right fun ⟨hx, _⟩ ↦ ?_
  have hc : (r ^ 2) ^ (-α - 1) * r ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hr) _).ne' hr
  constructor
  · intro hinj u v huv
    apply hinj
    apply smul_right_injective _ hr
    dsimp only
    rw [fderiv_gradient_potential_smul_pos_apply hr hx u,
      fderiv_gradient_potential_smul_pos_apply hr hx v, huv]
  · intro hinj u v huv
    apply hinj
    apply smul_right_injective _ hc
    dsimp only
    rw [← fderiv_gradient_potential_smul_pos_apply hr hx u,
      ← fderiv_gradient_potential_smul_pos_apply hr hx v, huv]

/-! ### 3. Affine-span containment, open-triangle containment, and planar reduction -/

/-- Orthogonal-decomposition proof that every equilibrium of three positive charges with `α > 0`
lies in the affine span of the charge positions. -/
theorem equilibrium_mem_affineSpan {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcharge : ∀ i, 0 < charge i) (hα : 0 < α) (heq : IsEquilibrium pos charge α x) :
    x ∈ affineSpan ℝ (Set.range pos) := by
  rcases heq with ⟨hx, hgrad⟩
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ (Set.range pos)
  let y : EuclideanSpace ℝ (Fin n) := K.starProjection (x - pos 0)
  let z : EuclideanSpace ℝ (Fin n) := (x - pos 0) - y
  have hy : y ∈ K := (K.orthogonalProjectionOnto (x - pos 0)).2
  have hz : z ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (x - pos 0)
  have hinner_i : ∀ i : Fin 3, ⟪x - pos i, z⟫ = ‖z‖ ^ 2 := by
    intro i
    have hpi : pos i - pos 0 ∈ K :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)
    have hdecomp : x - pos i = (y - (pos i - pos 0)) + z := by
      dsimp [z]
      abel
    rw [hdecomp, inner_add_left,
      Submodule.inner_right_of_mem_orthogonal (K.sub_mem hy hpi) hz,
      zero_add, real_inner_self_eq_norm_sq]
  have h0 : ⟪gradient (potential pos charge α) x, z⟫ = 0 := by
    rw [hgrad, inner_zero_left]
  rw [gradient_potential_eq hx, explicitGrad_apply] at h0
  have hsum_eq :
      ⟪∑ i : Fin 3, (-2 * α * charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) • (x - pos i), z⟫ =
        (-2 * α * ∑ i : Fin 3, charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)) * ‖z‖ ^ 2 := by
    simp only [Fin.sum_univ_three, inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner_i]
    ring
  rw [hsum_eq] at h0
  have hw_pos : ∀ i : Fin 3, 0 < charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1) := fun i ↦
    mul_pos (hcharge i)
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i)))) _)
  have hW_pos : 0 < ∑ i : Fin 3, charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1) :=
    Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have hcoef_ne : -2 * α * ∑ i : Fin 3, charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1) ≠ 0 := by
    linarith [mul_pos hα hW_pos]
  have hz_sq : ‖z‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hcoef_ne
  have hz_zero : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz_sq)
  have hx_sub : x - pos 0 ∈ K := by
    have hxy : x - pos 0 = y := sub_eq_zero.mp hz_zero
    exact hxy ▸ hy
  have hp0 : pos 0 ∈ affineSpan ℝ (Set.range pos) :=
    subset_affineSpan ℝ _ (Set.mem_range_self 0)
  have hdir : (x - pos 0) ∈ (affineSpan ℝ (Set.range pos)).direction := by
    rwa [direction_affineSpan]
  simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hdir hp0

/-- Every equilibrium of three positive charges with `α > 0` is a strict convex combination of the
three charge positions. -/
theorem equilibrium_eq_barycentric {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcharge : ∀ i, 0 < charge i) (hα : 0 < α) (heq : IsEquilibrium pos charge α x) :
    ∃ μ : Fin 3 → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧ x = ∑ i, μ i • pos i := by
  rcases heq with ⟨hx, hgrad⟩
  rw [gradient_potential_eq hx, explicitGrad_apply] at hgrad
  let w : Fin 3 → ℝ := fun i ↦ charge i * (‖x - pos i‖ ^ 2) ^ (-α - 1)
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦
    mul_pos (hcharge i)
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx i)))) _)
  let W : ℝ := ∑ i : Fin 3, w i
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty
  have hsum_w : (-2 * α) • ∑ i : Fin 3, w i • (x - pos i) = 0 := by
    rw [Finset.smul_sum]
    convert hgrad using 2 with i
    dsimp [w]
    rw [smul_smul]
    congr 1
    ring
  have hα_ne : -2 * α ≠ 0 := by linarith
  have hw_zero : ∑ i : Fin 3, w i • (x - pos i) = 0 :=
    (smul_eq_zero.mp hsum_w).resolve_left hα_ne
  have hWx : W • x = ∑ i : Fin 3, w i • pos i := by
    have hsplit : (∑ i : Fin 3, w i • (x - pos i)) = W • x - ∑ i : Fin 3, w i • pos i := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, W]
    exact sub_eq_zero.mp (hsplit ▸ hw_zero)
  refine ⟨fun i ↦ w i / W, fun i ↦ div_pos (hw_pos i) hW_pos, ?_, ?_⟩
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hW_pos.ne'
  · calc
      x = W⁻¹ • (W • x) := by rw [inv_smul_smul₀ hW_pos.ne']
      _ = W⁻¹ • ∑ i : Fin 3, w i • pos i := by rw [hWx]
      _ = ∑ i : Fin 3, (w i / W) • pos i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, inv_mul_eq_div]

/-- Every equilibrium of three positive charges with `α > 0` lies in the convex hull of the charge
positions. -/
theorem equilibrium_mem_convexHull {n : ℕ} {pos : Fin 3 → EuclideanSpace ℝ (Fin n)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcharge : ∀ i, 0 < charge i) (hα : 0 < α) (heq : IsEquilibrium pos charge α x) :
    x ∈ convexHull ℝ (Set.range pos) := by
  obtain ⟨μ, hμ_pos, hμ_sum, rfl⟩ := equilibrium_eq_barycentric hcharge hα heq
  have hcomb : Finset.univ.affineCombination ℝ pos μ = ∑ i, μ i • pos i :=
    Finset.univ.affineCombination_eq_linear_combination pos μ hμ_sum
  rw [← hcomb]
  exact affineCombination_mem_convexHull (fun i _ ↦ (hμ_pos i).le) hμ_sum

/-- In the noncollinear planar case (`AffineIndependent ℝ pos`), every equilibrium of three
positive charges with `α > 0` lies in the open triangle `interior (convexHull ℝ (Set.range pos))`.
-/
theorem equilibrium_mem_interior_convexHull {pos : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {charge : Fin 3 → ℝ} {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (haff : AffineIndependent ℝ pos) (hcharge : ∀ i, 0 < charge i) (hα : 0 < α)
    (heq : IsEquilibrium pos charge α x) :
    x ∈ interior (convexHull ℝ (Set.range pos)) := by
  obtain ⟨μ, hμ_pos, hμ_sum, hx_eq⟩ := equilibrium_eq_barycentric hcharge hα heq
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨pos, haff⟩
  have hspan : affineSpan ℝ (Set.range pos) = ⊤ :=
    T.affineSpan_eq_top finrank_euclideanSpace_fin
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pos, haff, hspan⟩
  change x ∈ interior (convexHull ℝ (Set.range b))
  rw [b.interior_convexHull]
  have hcomb : x = Finset.univ.affineCombination ℝ pos μ := by
    rw [Finset.univ.affineCombination_eq_linear_combination pos μ hμ_sum, hx_eq]
  intro i
  change 0 < b.coord i x
  rw [hcomb]
  change 0 < b.coord i (Finset.univ.affineCombination ℝ b μ)
  rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) hμ_sum]
  exact hμ_pos i

/-- Existence of a 2D affine-isometric slice in `ℝⁿ` (`n ≥ 2`) containing all three charge
positions and their span. -/
theorem exists_planar_embedding {n : ℕ} (hn : 2 ≤ n)
    (pos : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (pos₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, pos i = pos 0 + ι (pos₂ i)) ∧
      ∀ w ∈ Submodule.span ℝ (Set.range ![pos 1 - pos 0, pos 2 - pos 0]),
        ∃ y : EuclideanSpace ℝ (Fin 2), ι y = w := by
  let S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range ![pos 1 - pos 0, pos 2 - pos 0])
  let d : ℕ := Module.finrank ℝ S_sub
  let d_perp : ℕ := Module.finrank ℝ S_subᗮ
  have hd : d ≤ 2 :=
    (finrank_range_le_card (R := ℝ) ![pos 1 - pos 0, pos 2 - pos 0]).trans (by simp)
  have hsum_dim : d + d_perp = n := by
    simpa [d, d_perp, finrank_euclideanSpace_fin] using S_sub.finrank_add_finrank_orthogonal
  let b1 : OrthonormalBasis (Fin d) ℝ S_sub := stdOrthonormalBasis ℝ S_sub
  let b2 : OrthonormalBasis (Fin d_perp) ℝ S_subᗮ := stdOrthonormalBasis ℝ S_subᗮ
  let u : Fin 2 → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.1 < d then (b1 ⟨k.1, hk⟩ : EuclideanSpace ℝ (Fin n))
    else (b2 ⟨k.1 - d, by omega⟩ : EuclideanSpace ℝ (Fin n))
  have hu_norm : ∀ k : Fin 2, ‖u k‖ = 1 := by
    intro k
    dsimp only [u]
    split_ifs with hk
    · rw [Submodule.norm_coe]
      exact b1.orthonormal.1 _
    · rw [Submodule.norm_coe]
      exact b2.orthonormal.1 _
  have hu_orth : ⟪u 0, u 1⟫ = 0 := by
    dsimp only [u]
    split_ifs with h0 h1
    · rw [← Submodule.coe_inner]
      exact b1.orthonormal.2 (by simp)
    · exact Submodule.inner_right_of_mem_orthogonal (b1 _).2 (b2 _).2
    · omega
    · rw [← Submodule.coe_inner]
      exact b2.orthonormal.2 (by intro h; injection h; omega)
  let ι_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight (u 0) +
      (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight (u 1)
  have hι_apply : ∀ y : EuclideanSpace ℝ (Fin 2), ι_lin y = y 0 • u 0 + y 1 • u 1 := fun _ ↦ rfl
  let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := ι_lin
      norm_map' := fun y ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hι_apply, norm_add_sq_real,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_norm 0, hu_norm 1,
          mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hu_orth, mul_zero, mul_zero, mul_zero, add_zero,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] }
  have hu_mem : ∀ k : Fin 2, u k ∈ LinearMap.range ι.toLinearMap := by
    intro k
    fin_cases k
    · exact ⟨WithLp.toLp 2 ![1, 0], by change ι_lin _ = _; simp [hι_apply]⟩
    · exact ⟨WithLp.toLp 2 ![0, 1], by change ι_lin _ = _; simp [hι_apply]⟩
  have hS_range : ∀ w ∈ S_sub, ∃ y : EuclideanSpace ℝ (Fin 2), ι y = w := by
    intro w hw
    suffices hmem : w ∈ LinearMap.range ι.toLinearMap by
      rcases hmem with ⟨y, hy⟩
      exact ⟨y, hy⟩
    let s : S_sub := ⟨w, hw⟩
    have hrepr : w = ∑ j : Fin d, b1.repr s j • (b1 j : EuclideanSpace ℝ (Fin n)) := by
      simpa [s] using (congr_arg Subtype.val (b1.sum_repr s)).symm
    rw [hrepr]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    let k : Fin 2 := ⟨j.1, lt_of_lt_of_le j.2 hd⟩
    have huk : u k = (b1 j : EuclideanSpace ℝ (Fin n)) := by
      dsimp only [u, k]
      split_ifs with h
      · rfl
      · exact False.elim (h j.2)
    rw [← huk]
    exact hu_mem k
  have hpos_mem : ∀ i : Fin 3, pos i - pos 0 ∈ S_sub := by
    intro i
    fin_cases i
    · simp
    · exact Submodule.subset_span (Set.mem_range_self (0 : Fin 2))
    · exact Submodule.subset_span (Set.mem_range_self (1 : Fin 2))
  choose pos₂ hpos₂ using fun i ↦ hS_range (pos i - pos 0) (hpos_mem i)
  refine ⟨ι, pos₂, fun i ↦ ?_, hS_range⟩
  rw [hpos₂ i, add_sub_cancel]

/-- Dimension reduction for finite sets of nondegenerate equilibria from `ℝⁿ` (`n ≥ 2`) to `ℝ²`.
-/
theorem exists_planar_nondegEquilibrium_finset {n : ℕ} (hn : 2 ≤ n)
    (pos : Fin 3 → EuclideanSpace ℝ (Fin n)) {charge : Fin 3 → ℝ} {α : ℝ}
    (hcharge : ∀ i, 0 < charge i) (hα : 0 < α)
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, IsNondegEquilibrium pos charge α x) :
    ∃ (pos₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (S₂ : Finset (EuclideanSpace ℝ (Fin 2))),
      S₂.card = S.card ∧ ∀ y ∈ S₂, IsNondegEquilibrium pos₂ charge α y := by
  obtain ⟨ι, pos₂, hpos₂, hS_range⟩ := exists_planar_embedding hn pos
  have hx_pre : ∀ x ∈ S, ∃ y : EuclideanSpace ℝ (Fin 2), pos 0 + ι y = x := by
    intro x hx
    obtain ⟨μ, _, hμ_sum, hx_eq⟩ := equilibrium_eq_barycentric hcharge hα (hS x hx).1
    have hmem : x - pos 0 ∈ Submodule.span ℝ (Set.range ![pos 1 - pos 0, pos 2 - pos 0]) := by
      have hsub : x - pos 0 = μ 1 • (pos 1 - pos 0) + μ 2 • (pos 2 - pos 0) := by
        have h1 : pos 0 = (∑ i : Fin 3, μ i) • pos 0 := by rw [hμ_sum, one_smul]
        conv_lhs => rw [hx_eq, h1]
        simp only [Fin.sum_univ_three, add_smul, smul_sub]
        abel
      rw [hsub]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))
    obtain ⟨y, hy⟩ := hS_range (x - pos 0) hmem
    exact ⟨y, by rw [hy, add_sub_cancel]⟩
  choose g hg using fun x : S ↦ hx_pre x.1 x.2
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h12
    apply Subtype.ext
    rw [← hg x₁, ← hg x₂, h12]
  refine ⟨pos₂, S.attach.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact isNondegEquilibrium_of_affineIsometry hpos₂ ((hg x).symm ▸ hS x.1 x.2)

/-! ### 4. Normalized planar parameters and Implicit Function Theorem persistence -/

private theorem isInvertible_of_injective_euclidean {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hinj : Function.Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv, by
    ext v
    rfl⟩

/-- Persistence of a finite set of nondegenerate equilibria under smooth parameter perturbations
via the Banach-space Implicit Function Theorem. -/
theorem eventually_exists_finset_nondegEquilibrium {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {n : ℕ}
    {posMap : P → Fin 3 → EuclideanSpace ℝ (Fin n)} {chargeMap : P → Fin 3 → ℝ}
    {alphaMap : P → ℝ} {p₀ : P}
    (hpos : ContDiff ℝ ∞ posMap) (hcharge : ContDiff ℝ ∞ chargeMap)
    (halpha : ContDiff ℝ ∞ alphaMap)
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, IsNondegEquilibrium (posMap p₀) (chargeMap p₀) (alphaMap p₀) x) :
    ∀ᶠ p in 𝓝 p₀, ∃ S' : Finset (EuclideanSpace ℝ (Fin n)),
      S'.card = S.card ∧
        ∀ y ∈ S', IsNondegEquilibrium (posMap p) (chargeMap p) (alphaMap p) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : P × E → E := fun u ↦ explicitGrad (posMap u.1) (chargeMap u.1) (alphaMap u.1) u.2
  let U_dom : Set (P × E) := {u | u.2 ∈ chargeDomain (posMap u.1)}
  have hU_open : IsOpen U_dom := by
    have hU_eq : U_dom = ⋂ i : Fin 3, {u : P × E | u.2 ≠ posMap u.1 i} := by
      ext u
      simp only [U_dom, Set.mem_ofPred_eq, Set.mem_iInter]
      exact Iff.rfl
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun continuous_snd
        ((continuous_apply i).comp (hpos.continuous.comp continuous_fst))
  have hF_smooth : ∀ u ∈ U_dom, ContDiffAt ℝ ∞ F u := fun u hu ↦
    contDiffAt_explicitGrad_of_maps (hpos.contDiffAt.comp u contDiffAt_fst)
      (hcharge.contDiffAt.comp u contDiffAt_fst)
      (halpha.contDiffAt.comp u contDiffAt_fst) contDiffAt_snd hu
  have hfderiv_inr : ∀ (p : P) (y : E), (p, y) ∈ U_dom →
      (fderiv ℝ F (p, y)).comp (ContinuousLinearMap.inr ℝ P E) =
        fderiv ℝ (gradient (potential (posMap p) (chargeMap p) (alphaMap p))) y := by
    intro p y hu
    have hinr : HasFDerivAt (fun z : E ↦ (p, z)) (ContinuousLinearMap.inr ℝ P E) y :=
      ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id y)).congr_fderiv (by ext z <;> simp)
    have hcomp : HasFDerivAt (fun z : E ↦ F (p, z))
        ((fderiv ℝ F (p, y)).comp (ContinuousLinearMap.inr ℝ P E)) y :=
      ((hF_smooth (p, y) hu).differentiableAt (by simp)).hasFDerivAt.comp y hinr
    have heq : gradient (potential (posMap p) (chargeMap p) (alphaMap p)) =ᶠ[𝓝 y]
        fun z ↦ F (p, z) := gradient_potential_eventuallyEq hu
    rw [heq.fderiv_eq]
    exact hcomp.fderiv.symm
  have hbranch : ∀ x₀ : S, ∃ ψ : P → E,
      Tendsto ψ (𝓝 p₀) (𝓝 x₀.1) ∧
        ∀ᶠ p in 𝓝 p₀, IsNondegEquilibrium (posMap p) (chargeMap p) (alphaMap p) (ψ p) := by
    intro x₀
    have hnd₀ : IsNondegEquilibrium (posMap p₀) (chargeMap p₀) (alphaMap p₀) x₀.1 :=
      hS x₀.1 x₀.2
    have hu₀ : (p₀, x₀.1) ∈ U_dom := hnd₀.1.1
    have dfu : HasStrictFDerivAt F (fderiv ℝ F (p₀, x₀.1)) (p₀, x₀.1) :=
      (hF_smooth (p₀, x₀.1) hu₀).hasStrictFDerivAt_fderiv (by simp)
    have if₂u : ((fderiv ℝ F (p₀, x₀.1)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible := by
      rw [hfderiv_inr p₀ x₀.1 hu₀]
      exact isInvertible_of_injective_euclidean hnd₀.2
    let ψ : P → E := dfu.implicitFunctionOfProdDomain if₂u
    have htend : Tendsto ψ (𝓝 p₀) (𝓝 x₀.1) :=
      dfu.tendsto_implicitFunctionOfProdDomain if₂u
    have htend_pair : Tendsto (fun p ↦ (p, ψ p)) (𝓝 p₀) (𝓝 (p₀, x₀.1)) :=
      tendsto_id.prodMk_nhds htend
    have hev_dom : ∀ᶠ p in 𝓝 p₀, (p, ψ p) ∈ U_dom :=
      htend_pair.eventually (hU_open.mem_nhds hu₀)
    have hev_eq : ∀ᶠ p in 𝓝 p₀, F (p, ψ p) = F (p₀, x₀.1) :=
      dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
    have hF0 : F (p₀, x₀.1) = 0 := by
      dsimp only [F]
      rw [← gradient_potential_eq hu₀, hnd₀.1.2]
    have hcont_inr : ContinuousAt
        (fun u : P × E ↦ (fderiv ℝ F u).comp (ContinuousLinearMap.inr ℝ P E)) (p₀, x₀.1) :=
      ((hF_smooth (p₀, x₀.1) hu₀).continuousAt_fderiv (by simp)).clm_comp continuousAt_const
    have hev_inv : ∀ᶠ p in 𝓝 p₀,
        ((fderiv ℝ F (p, ψ p)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible :=
      (hcont_inr.tendsto.comp htend_pair).eventually if₂u.eventually_nhds
    refine ⟨ψ, htend, ?_⟩
    filter_upwards [hev_dom, hev_eq, hev_inv] with p hp_dom hp_eq hp_inv
    refine ⟨⟨hp_dom, ?_⟩, ?_⟩
    · rw [gradient_potential_eq hp_dom]
      exact hp_eq.trans hF0
    · rw [← hfderiv_inr p (ψ p) hp_dom]
      exact hp_inv.injective
  choose ψ hψ_tend hψ_nd using hbranch
  have hev_all : ∀ᶠ p in 𝓝 p₀, ∀ x : S,
      IsNondegEquilibrium (posMap p) (chargeMap p) (alphaMap p) (ψ x p) :=
    eventually_all.mpr hψ_nd
  have hev_sep : ∀ᶠ p in 𝓝 p₀, ∀ x₁ x₂ : S, x₁ ≠ x₂ → ψ x₁ p ≠ ψ x₂ p := by
    refine eventually_all.mpr fun x₁ ↦ eventually_all.mpr fun x₂ ↦ ?_
    by_cases h12 : x₁ = x₂
    · exact Eventually.of_forall fun _ hne ↦ False.elim (hne h12)
    · have hval_ne : x₁.1 ≠ x₂.1 := fun hv ↦ h12 (Subtype.ext hv)
      obtain ⟨U₁, U₂, hU₁, hU₂, hx₁U, hx₂U, hdisj⟩ := t2_separation hval_ne
      filter_upwards [(hψ_tend x₁).eventually (hU₁.mem_nhds hx₁U),
        (hψ_tend x₂).eventually (hU₂.mem_nhds hx₂U)] with p hp₁ hp₂ _ hpeq
      exact Set.disjoint_left.mp hdisj hp₁ (hpeq ▸ hp₂)
  filter_upwards [hev_all, hev_sep] with p hp_all hp_sep
  have hinj : Function.Injective (fun x : S ↦ ψ x p) := by
    intro x₁ x₂ hpeq
    by_contra h12
    exact hp_sep x₁ x₂ h12 hpeq
  refine ⟨S.attach.image (fun x ↦ ψ x p), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact hp_all x

/-- Perturbing arbitrary planar charge positions (including collinear or coinciding positions) to
a noncollinear planar configuration while preserving `S.card` nondegenerate equilibria. -/
theorem exists_noncollinear_nondegEquilibrium_finset
    (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)) (charge : Fin 3 → ℝ) (α : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, IsNondegEquilibrium pos charge α x) :
    ∃ (pos₁ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (S₁ : Finset (EuclideanSpace ℝ (Fin 2))),
      ((pos₁ 1 - pos₁ 0) 0 * (pos₁ 2 - pos₁ 0) 1 -
        (pos₁ 1 - pos₁ 0) 1 * (pos₁ 2 - pos₁ 0) 0 ≠ 0) ∧
      S₁.card = S.card ∧
      ∀ y ∈ S₁, IsNondegEquilibrium pos₁ charge α y := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let γ : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ![pos 0, pos 1 + t • e₀, pos 2 + t • e₁]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const.add (continuous_id.smul continuous_const)
    · exact continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = pos := by
    ext i j
    fin_cases i <;> simp [γ]
  have htend : Tendsto γ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 pos) := by
    rw [← hγ0]
    exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let B : ℝ := (pos 1 - pos 0) 0 + (pos 2 - pos 0) 1
  let C : ℝ := (pos 1 - pos 0) 0 * (pos 2 - pos 0) 1 - (pos 1 - pos 0) 1 * (pos 2 - pos 0) 0
  have hdet_eq : ∀ t : ℝ,
      ((γ t 1 - γ t 0) 0 * (γ t 2 - γ t 0) 1 -
        (γ t 1 - γ t 0) 1 * (γ t 2 - γ t 0) 0) = t ^ 2 + B * t + C := by
    intro t
    change ((pos 1 + t • e₀ - pos 0) 0 * (pos 2 + t • e₁ - pos 0) 1 -
      (pos 1 + t • e₀ - pos 0) 1 * (pos 2 + t • e₁ - pos 0) 0) = t ^ 2 + B * t + C
    simp only [e₀, e₁, B, C, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  have hev_det : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ^ 2 + B * t + C ≠ 0 := by
    rcases eq_or_ne C 0 with hC | hC
    · rw [hC]
      rcases eq_or_ne B 0 with hB | hB
      · rw [hB]
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simpa using pow_ne_zero 2 ht.ne'
      · have hcontB : ContinuousAt (fun t : ℝ ↦ t + B) 0 :=
          continuousAt_id.add continuousAt_const
        have hevB : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t + B ≠ 0 :=
          nhdsWithin_le_nhds (hcontB.eventually (isOpen_ne.mem_nhds (by simpa using hB)))
        filter_upwards [self_mem_nhdsWithin, hevB] with t (ht : 0 < t) htB
        have hfac : t ^ 2 + B * t + 0 = t * (t + B) := by ring
        rw [hfac]
        exact mul_ne_zero ht.ne' htB
    · have hcontQ : ContinuousAt (fun t : ℝ ↦ t ^ 2 + B * t + C) 0 :=
        ((continuousAt_id.pow 2).add (continuousAt_const.mul continuousAt_id)).add
          continuousAt_const
      exact nhdsWithin_le_nhds (hcontQ.eventually (isOpen_ne.mem_nhds (by simpa using hC)))
  have hev_ift := eventually_exists_finset_nondegEquilibrium
    (posMap := id) (chargeMap := fun _ ↦ charge) (alphaMap := fun _ ↦ α) (p₀ := pos)
    contDiff_id contDiff_const contDiff_const S hS
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht_det, S₁, hcard, hS₁⟩ := (hev_det.and (htend.eventually hev_ift)).exists
  exact ⟨γ t, S₁, (hdet_eq t).symm ▸ ht_det, hcard, hS₁⟩

/-- Normalizing a noncollinear planar configuration via Euclidean similarity and positive charge
rescaling to `(normPos θ₀, normCharge θ₀, θ₀.alpha)` with `IsAdmissible θ₀`. -/
theorem exists_admissible_normPos_nondegEquilibrium_finset
    {pos₁ : Fin 3 → EuclideanSpace ℝ (Fin 2)} {charge : Fin 3 → ℝ} {α : ℝ}
    (hdet : (pos₁ 1 - pos₁ 0) 0 * (pos₁ 2 - pos₁ 0) 1 -
      (pos₁ 1 - pos₁ 0) 1 * (pos₁ 2 - pos₁ 0) 0 ≠ 0)
    (hcharge : ∀ i, 0 < charge i) (hα : 0 < α)
    (S₁ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS₁ : ∀ y ∈ S₁, IsNondegEquilibrium pos₁ charge α y) :
    ∃ (θ₀ : ChargeParams ℝ) (S₂ : Finset (EuclideanSpace ℝ (Fin 2))),
      IsAdmissible θ₀ ∧ θ₀.alpha = α ∧ S₂.card = S₁.card ∧
      ∀ y ∈ S₂, IsNondegEquilibrium (normPos θ₀) (normCharge θ₀) θ₀.alpha y := by
  let u : EuclideanSpace ℝ (Fin 2) := pos₁ 1 - pos₁ 0
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hdet
    have hu00 : u 0 = 0 := by simp [hu0]
    have hu01 : u 1 = 0 := by simp [hu0]
    change u 0 * (pos₁ 2 - pos₁ 0) 1 - u 1 * (pos₁ 2 - pos₁ 0) 0 = 0
    rw [hu00, hu01]
    ring
  let r : ℝ := ‖u‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hu_ne
  have hr_sq : u 0 ^ 2 + u 1 ^ 2 = r ^ 2 := by
    have hnsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hnsq
    exact hnsq.symm
  let c : ℝ := u 0 / r
  let s : ℝ := u 1 / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [div_pow, div_pow, ← add_div, hr_sq, div_self (sq_pos_of_ne_zero hr_pos.ne').ne']
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![c * x 0 + s * x 1, -s * x 0 + c * x 1]
      map_add' := fun x y ↦ by
        ext j
        fin_cases j <;> simp <;> ring
      map_smul' := fun m x ↦ by
        ext j
        fin_cases j <;> simp <;> ring
      invFun := fun x ↦ WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
      left_inv := fun x ↦ by
        ext j
        fin_cases j
        · change c * (c * x 0 + s * x 1) - s * (-s * x 0 + c * x 1) = x 0
          linear_combination x 0 * hcs
        · change s * (c * x 0 + s * x 1) + c * (-s * x 0 + c * x 1) = x 1
          linear_combination x 1 * hcs
      right_inv := fun x ↦ by
        ext j
        fin_cases j
        · change c * (c * x 0 - s * x 1) + s * (s * x 0 + c * x 1) = x 0
          linear_combination x 0 * hcs
        · change -s * (c * x 0 - s * x 1) + c * (s * x 0 + c * x 1) = x 1
          linear_combination x 1 * hcs
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp 2 ![c * x 0 + s * x 1, -s * x 0 + c * x 1]‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change (c * x 0 + s * x 1) ^ 2 + (-s * x 0 + c * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs }
  have hR_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      R x = WithLp.toLp 2 ![c * x 0 + s * x 1, -s * x 0 + c * x 1] := fun _ ↦ rfl
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ r⁻¹ • R (x + -pos₁ 0)
  have hT_inj : Function.Injective T := fun x₁ x₂ h12 ↦ by
    have hR := smul_right_injective _ (inv_ne_zero hr_pos.ne') h12
    exact add_right_cancel (R.injective hR)
  let w₂ : EuclideanSpace ℝ (Fin 2) := pos₁ 2 - pos₁ 0
  let a₀ : ℝ := r⁻¹ * (c * w₂ 0 + s * w₂ 1)
  let b₀ : ℝ := r⁻¹ * (-s * w₂ 0 + c * w₂ 1)
  let θ₀ : ChargeParams ℝ := ⟨a₀, b₀, charge 0 / charge 2, charge 1 / charge 2, α⟩
  have hb₀_eq : b₀ = (u 0 * w₂ 1 - u 1 * w₂ 0) / r ^ 2 := by
    dsimp [b₀, c, s]
    field_simp [hr_pos.ne']
    ring
  have hb₀_ne : b₀ ≠ 0 := by
    rw [hb₀_eq]
    exact div_ne_zero hdet (sq_pos_of_ne_zero hr_pos.ne').ne'
  have hθ₀_adm : IsAdmissible θ₀ :=
    ⟨hb₀_ne, div_pos (hcharge 0) (hcharge 2), div_pos (hcharge 1) (hcharge 2), hα⟩
  have hpos_eq : (fun i ↦ T (pos₁ i)) = normPos θ₀ := by
    funext i
    fin_cases i
    · ext j
      fin_cases j <;> simp [T, normPos_zero]
    · change r⁻¹ • R (pos₁ 1 + -pos₁ 0) = WithLp.toLp 2 ![1, 0]
      rw [show pos₁ 1 + -pos₁ 0 = u from (sub_eq_add_neg _ _).symm, hR_apply]
      ext j
      fin_cases j
      · change r⁻¹ * (c * u 0 + s * u 1) = 1
        dsimp [c, s]
        field_simp [hr_pos.ne']
        exact hr_sq
      · change r⁻¹ * (-s * u 0 + c * u 1) = 0
        dsimp [c, s]
        field_simp [hr_pos.ne']
        ring
    · change r⁻¹ • R (pos₁ 2 + -pos₁ 0) = WithLp.toLp 2 ![a₀, b₀]
      rw [show pos₁ 2 + -pos₁ 0 = w₂ from (sub_eq_add_neg _ _).symm, hR_apply]
      ext j
      fin_cases j <;> rfl
  have hcharge_eq : (charge 2)⁻¹ • charge = normCharge θ₀ := by
    ext i
    fin_cases i
    · simp [θ₀, div_eq_inv_mul]
    · simp [θ₀, div_eq_inv_mul]
    · simp [inv_mul_cancel₀ (hcharge 2).ne']
  refine ⟨θ₀, S₁.image T, hθ₀_adm, rfl, Finset.card_image_of_injective _ hT_inj, ?_⟩
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hyS, rfl⟩
  have hnd₁ : IsNondegEquilibrium pos₁ charge α y := hS₁ y hyS
  have hnd₂ : IsNondegEquilibrium (fun i ↦ pos₁ i + -pos₁ 0) charge α (y + -pos₁ 0) :=
    (isNondegEquilibrium_add_const_iff (-pos₁ 0) y).mpr hnd₁
  have hnd₃ : IsNondegEquilibrium (fun i ↦ R (pos₁ i + -pos₁ 0)) charge α (R (y + -pos₁ 0)) :=
    (isNondegEquilibrium_linearIsometryEquiv_iff R (y + -pos₁ 0)).mpr hnd₂
  have hnd₄ : IsNondegEquilibrium (fun i ↦ T (pos₁ i)) charge α (T y) :=
    (isNondegEquilibrium_smul_pos_iff (inv_ne_zero hr_pos.ne') (R (y + -pos₁ 0))).mpr hnd₃
  have hnd₅ : IsNondegEquilibrium (fun i ↦ T (pos₁ i)) ((charge 2)⁻¹ • charge) α (T y) :=
    (isNondegEquilibrium_smul_charge_iff (inv_ne_zero (hcharge 2).ne')).mpr hnd₄
  rwa [hpos_eq, hcharge_eq] at hnd₅

/-- Perturbing an admissible normalized parameter tuple `θ₀` into the dense open generic locus
`genericParams` while preserving `S₂.card` nondegenerate equilibria. -/
theorem exists_generic_normPos_nondegEquilibrium_finset
    {θ₀ : ChargeParams ℝ} (hθ₀ : IsAdmissible θ₀)
    (S₂ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS₂ : ∀ y ∈ S₂, IsNondegEquilibrium (normPos θ₀) (normCharge θ₀) θ₀.alpha y) :
    ∃ (θ : ChargeParams ℝ) (S₃ : Finset (EuclideanSpace ℝ (Fin 2))),
      IsAdmissible θ ∧ θ.toComplex ∈ genericParams ∧ S₃.card = S₂.card ∧
      ∀ y ∈ S₃, IsNondegEquilibrium (normPos θ) (normCharge θ) θ.alpha y := by
  let posFromVec : (Fin 5 → ℝ) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ normPos ((ChargeParams.equivFin5 ℝ).symm v)
  let chargeFromVec : (Fin 5 → ℝ) → Fin 3 → ℝ :=
    fun v ↦ normCharge ((ChargeParams.equivFin5 ℝ).symm v)
  let alphaFromVec : (Fin 5 → ℝ) → ℝ := fun v ↦ v 4
  have hpos_smooth : ContDiff ℝ ∞ posFromVec := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ ∞ fun v : Fin 5 → ℝ ↦ posFromVec v 2
      have h2 : (fun v : Fin 5 → ℝ ↦ posFromVec v 2) =
          fun v ↦ v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
        ext v j
        fin_cases j <;> simp [posFromVec]
      rw [h2]
      exact ((contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 0).smul contDiff_const).add
        ((contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 1).smul contDiff_const)
  have hcharge_smooth : ContDiff ℝ ∞ chargeFromVec := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_apply ℝ _ (2 : Fin 5)
    · exact contDiff_apply ℝ _ (3 : Fin 5)
    · exact contDiff_const
  have halpha_smooth : ContDiff ℝ ∞ alphaFromVec :=
    contDiff_apply ℝ _ (4 : Fin 5)
  have h0_pos : posFromVec θ₀.toVec = normPos θ₀ := by
    change normPos ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ₀)) = _
    rw [Equiv.symm_apply_apply]
  have h0_charge : chargeFromVec θ₀.toVec = normCharge θ₀ := by
    change normCharge ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ₀)) = _
    rw [Equiv.symm_apply_apply]
  have h0_alpha : alphaFromVec θ₀.toVec = θ₀.alpha := rfl
  have hS₂' : ∀ y ∈ S₂,
      IsNondegEquilibrium (posFromVec θ₀.toVec) (chargeFromVec θ₀.toVec)
        (alphaFromVec θ₀.toVec) y := by
    rw [h0_pos, h0_charge, h0_alpha]
    exact hS₂
  have hev := eventually_exists_finset_nondegEquilibrium
    hpos_smooth hcharge_smooth halpha_smooth S₂ hS₂'
  have hnhds : {θ : ChargeParams ℝ | ∃ S₃ : Finset (EuclideanSpace ℝ (Fin 2)),
      S₃.card = S₂.card ∧
        ∀ y ∈ S₃, IsNondegEquilibrium (normPos θ) (normCharge θ) θ.alpha y} ∈ 𝓝 θ₀ := by
    have hpre := ChargeParams.homeomorphFin5.continuous.continuousAt.preimage_mem_nhds hev
    refine mem_of_superset hpre ?_
    rintro θ ⟨S₃, hcard, hnd⟩
    have hp : posFromVec θ.toVec = normPos θ := by
      change normPos ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ)) = _
      rw [Equiv.symm_apply_apply]
    have hc : chargeFromVec θ.toVec = normCharge θ := by
      change normCharge ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ)) = _
      rw [Equiv.symm_apply_apply]
    have ha : alphaFromVec θ.toVec = θ.alpha := rfl
    rw [ChargeParams.homeomorphFin5_apply, hp, hc, ha] at hnd
    exact ⟨S₃, hcard, hnd⟩
  obtain ⟨θ, ⟨S₃, hcard, hS₃⟩, hθ_adm, hθ_gen⟩ :=
    mem_closure_iff_nhds.mp (genericity_dense θ₀ hθ₀) _ hnhds
  exact ⟨θ, S₃, hθ_adm, hθ_gen, hcard, hS₃⟩

/-- Perturbing an admissible normalized parameter tuple `θ₀` into the dense locus of generic
admissible parameters satisfying `saddleVal θ true true ≠ 0` while preserving `S₂.card`
nondegenerate equilibria. -/
theorem exists_generic_noncritical_normPos_nondegEquilibrium_finset
    {θ₀ : ChargeParams ℝ} (hθ₀ : IsAdmissible θ₀)
    (S₂ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS₂ : ∀ y ∈ S₂, IsNondegEquilibrium (normPos θ₀) (normCharge θ₀) θ₀.alpha y) :
    ∃ (θ : ChargeParams ℝ) (S₃ : Finset (EuclideanSpace ℝ (Fin 2))),
      IsAdmissible θ ∧ θ.toComplex ∈ genericParams ∧ saddleVal θ true true ≠ 0 ∧
      S₃.card = S₂.card ∧
      ∀ y ∈ S₃, IsNondegEquilibrium (normPos θ) (normCharge θ) θ.alpha y := by
  let posFromVec : (Fin 5 → ℝ) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ normPos ((ChargeParams.equivFin5 ℝ).symm v)
  let chargeFromVec : (Fin 5 → ℝ) → Fin 3 → ℝ :=
    fun v ↦ normCharge ((ChargeParams.equivFin5 ℝ).symm v)
  let alphaFromVec : (Fin 5 → ℝ) → ℝ := fun v ↦ v 4
  have hpos_smooth : ContDiff ℝ ∞ posFromVec := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · change ContDiff ℝ ∞ fun v : Fin 5 → ℝ ↦ posFromVec v 2
      have h2 : (fun v : Fin 5 → ℝ ↦ posFromVec v 2) =
          fun v ↦ v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
        ext v j
        fin_cases j <;> simp [posFromVec]
      rw [h2]
      exact ((contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 0).smul contDiff_const).add
        ((contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) 1).smul contDiff_const)
  have hcharge_smooth : ContDiff ℝ ∞ chargeFromVec := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_apply ℝ _ (2 : Fin 5)
    · exact contDiff_apply ℝ _ (3 : Fin 5)
    · exact contDiff_const
  have halpha_smooth : ContDiff ℝ ∞ alphaFromVec :=
    contDiff_apply ℝ _ (4 : Fin 5)
  have h0_pos : posFromVec θ₀.toVec = normPos θ₀ := by
    change normPos ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ₀)) = _
    rw [Equiv.symm_apply_apply]
  have h0_charge : chargeFromVec θ₀.toVec = normCharge θ₀ := by
    change normCharge ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ₀)) = _
    rw [Equiv.symm_apply_apply]
  have h0_alpha : alphaFromVec θ₀.toVec = θ₀.alpha := rfl
  have hS₂' : ∀ y ∈ S₂,
      IsNondegEquilibrium (posFromVec θ₀.toVec) (chargeFromVec θ₀.toVec)
        (alphaFromVec θ₀.toVec) y := by
    rw [h0_pos, h0_charge, h0_alpha]
    exact hS₂
  have hev := eventually_exists_finset_nondegEquilibrium
    hpos_smooth hcharge_smooth halpha_smooth S₂ hS₂'
  have hnhds : {θ : ChargeParams ℝ | ∃ S₃ : Finset (EuclideanSpace ℝ (Fin 2)),
      S₃.card = S₂.card ∧
        ∀ y ∈ S₃, IsNondegEquilibrium (normPos θ) (normCharge θ) θ.alpha y} ∈ 𝓝 θ₀ := by
    have hpre := ChargeParams.homeomorphFin5.continuous.continuousAt.preimage_mem_nhds hev
    refine mem_of_superset hpre ?_
    rintro θ ⟨S₃, hcard, hnd⟩
    have hp : posFromVec θ.toVec = normPos θ := by
      change normPos ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ)) = _
      rw [Equiv.symm_apply_apply]
    have hc : chargeFromVec θ.toVec = normCharge θ := by
      change normCharge ((ChargeParams.equivFin5 ℝ).symm (ChargeParams.equivFin5 ℝ θ)) = _
      rw [Equiv.symm_apply_apply]
    have ha : alphaFromVec θ.toVec = θ.alpha := rfl
    rw [ChargeParams.homeomorphFin5_apply, hp, hc, ha] at hnd
    exact ⟨S₃, hcard, hnd⟩
  obtain ⟨θ, ⟨S₃, hcard, hS₃⟩, hθ_adm, hθ_gen, hθ_sad⟩ :=
    mem_closure_iff_nhds.mp (genericity_dense_noncritical θ₀ hθ₀) _ hnhds
  exact ⟨θ, S₃, hθ_adm, hθ_gen, hθ_sad, hcard, hS₃⟩

/-! ### 5. Main three-charge bound (`Theorem \label{thm:main}`) -/

/-- Unconditional planar three-charge bound: for every configuration of three positive point charges
in `ℝ²` and every `α > 0`, any finite set of nondegenerate equilibrium points has cardinality at
most `6`. -/
theorem maxwell_three_charge_bound_planar
    (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)) (charge : Fin 3 → ℝ) (α : ℝ)
    (hcharge : ∀ i, 0 < charge i) (hα : 0 < α)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, IsNondegEquilibrium pos charge α x) :
    S.card ≤ 6 := by
  obtain ⟨pos₁, S₁, hdet, hcard₁, hS₁⟩ :=
    exists_noncollinear_nondegEquilibrium_finset pos charge α S hS
  obtain ⟨θ₀, S₂, hθ₀_adm, _, hcard₂, hS₂⟩ :=
    exists_admissible_normPos_nondegEquilibrium_finset hdet hcharge hα S₁ hS₁
  obtain ⟨θ, S₃, hθ_adm, hθ_gen, hθ_sad, hcard₃, hS₃⟩ :=
    exists_generic_noncritical_normPos_nondegEquilibrium_finset hθ₀_adm S₂ hS₂
  calc
    S.card = S₁.card := hcard₁.symm
    _ = S₂.card := hcard₂.symm
    _ = S₃.card := hcard₃.symm
    _ ≤ 6 := generic_planar_nondeg_equilibrium_bound hθ_adm hθ_gen hθ_sad S₃ hS₃

/-- **Main Three-Charge Equilibrium Bound**: For every `n ≥ 2` and every `α > 0`, any finite set
`S` of nondegenerate equilibrium points of a potential generated by three positive point charges in
`ℝⁿ` has cardinality at most `6`. -/
theorem maxwell_three_charge_bound
    {n : ℕ} (hn : 2 ≤ n) (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (hcharge : ∀ i, 0 < charge i) (hα : 0 < α)
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, IsNondegEquilibrium pos charge α x) :
    S.card ≤ 6 := by
  obtain ⟨pos₂, S₂, hcard, hS₂⟩ :=
    exists_planar_nondegEquilibrium_finset hn pos hcharge hα S hS
  rw [← hcard]
  exact maxwell_three_charge_bound_planar pos₂ charge α hcharge hα S₂ hS₂

/-- For every `n ≥ 2` and every `α > 0`, the set of nondegenerate equilibrium points of three
positive point charges in `ℝⁿ` is finite. -/
theorem finite_isNondegEquilibrium
    {n : ℕ} (hn : 2 ≤ n) (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (hcharge : ∀ i, 0 < charge i) (hα : 0 < α) :
    {x : EuclideanSpace ℝ (Fin n) | IsNondegEquilibrium pos charge α x}.Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {x : EuclideanSpace ℝ (Fin n) | IsNondegEquilibrium pos charge α x} :=
    hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq 7
  have hle := maxwell_three_charge_bound hn pos charge α hcharge hα S fun x hx ↦ hS_sub hx
  omega

/-- Set-cardinality form of the three-charge equilibrium bound: for every `n ≥ 2` and every
`α > 0`, the number of nondegenerate equilibrium points of a potential generated by three positive
point charges in `ℝⁿ` is at most `6`. -/
theorem ncard_isNondegEquilibrium_le_six
    {n : ℕ} (hn : 2 ≤ n) (pos : Fin 3 → EuclideanSpace ℝ (Fin n))
    (charge : Fin 3 → ℝ) (α : ℝ) (hcharge : ∀ i, 0 < charge i) (hα : 0 < α) :
    {x : EuclideanSpace ℝ (Fin n) | IsNondegEquilibrium pos charge α x}.ncard ≤ 6 := by
  classical
  have hfin := finite_isNondegEquilibrium hn pos charge α hcharge hα
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact maxwell_three_charge_bound hn pos charge α hcharge hα hfin.toFinset
    fun x hx ↦ hfin.mem_toFinset.mp hx

end Papers.arxiv_2607_28785

end
