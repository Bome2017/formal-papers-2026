module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio,
   "Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models",
   arXiv:2604.11500, https://arxiv.org/abs/2604.11500. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11500.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Relativistic Kepler Potential, Central Power Laws, and Effective Potentials

This module specializes the general relativistic and modified Newtonian mechanics framework of
`Papers.arxiv_2604_11500.Basic` to the three-dimensional Newtonian Kepler potential
`V(x) = α / ‖x‖` on `ℝ³ \ {0}`, and formalizes the radial effective potentials for the
Schwarzschild, Levi-Civita, and general central power models, proved under standard Lean axioms.

## Main declarations

* `puncturedSpace3`, `mem_puncturedSpace3`, `isOpen_puncturedSpace3`: the punctured configuration
  space `ℝ³ \ {0}` and its openness.
* `keplerPotential`, `hasGradientAt_inv_norm`, `hasGradientAt_keplerPotential`,
  `gradient_keplerPotential`, `contDiffOn_keplerPotential`: the Kepler potential `α / ‖x‖`, its
  gradient `-(α / ‖x‖ ^ 3) • x`, and its smoothness on `puncturedSpace3`.
* `IsClassicalKeplerSolutionOn`, `isClassicalKeplerSolutionOn_iff`,
  `IsRelativisticKeplerSolutionOn`, `isRelativisticKeplerSolutionOn_iff`,
  `IsCentralPowerSolutionOn`, `isCentralPowerSolutionOn_iff`: solution predicates on real
  intervals for the classical Kepler, special-relativistic Kepler, and central power-law problems.
* `isRelativisticSolutionOn_keplerPotential_iff`: equivalence between
  `IsRelativisticSolutionOn` for `keplerPotential` and `IsRelativisticKeplerSolutionOn`.
* `modifiedPotential_keplerPotential_eq`, `gradient_modifiedPotential_keplerPotential`,
  `isModifiedNewtonSolutionOn_keplerPotential_iff`: explicit expansion of the modified Newtonian
  potential for `keplerPotential (G * M * m)`, its gradient, and its equivalence with the central
  power-law equation with exponent `ℓ = 4`.
* `centralEffectivePotential`, `schwarzschildEffectivePotential`, `leviCivitaEffectivePotential`,
  `schwarzschildEffectivePotential_eq_central`, `leviCivitaEffectivePotential_eq_central`,
  `centralEffectivePotential_specialRelativistic`, `hasDerivAt_centralEffectivePotential`:
  effective radial potentials, their identifications with the central power family, and the radial
  derivative formula.

## Source correspondence

Formalizes Section `sec-1` (equations `eq-kep`, `eq:VeffGR`, `eq:VeffLC`, `eq:relkep`,
`eq-coeffLCoriginale`, `eq-keprelintro`, `eq-coeffrel`) and the Kepler potential specialization in
Section `sec-2` of `arXiv:2604.11500`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_11500

/-! ### Punctured Space and Kepler Potential Calculus -/

/-- Punctured three-dimensional Euclidean space `ℝ³ \ {0}`. -/
def puncturedSpace3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ≠ 0}

/-- Membership characterization for `puncturedSpace3`. -/
@[simp]
theorem mem_puncturedSpace3 {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ puncturedSpace3 ↔ x ≠ 0 :=
  Iff.rfl

/-- `puncturedSpace3` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_puncturedSpace3 : IsOpen puncturedSpace3 :=
  isOpen_ne

/-- Newtonian gravitational Kepler potential `V(x) = α / ‖x‖` on `ℝ³ \ {0}`. -/
noncomputable def keplerPotential (alpha : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  alpha / ‖x‖

/-- Gradient of the inverse Euclidean norm `y ↦ ‖y‖⁻¹` at any nonzero point `x` in `ℝ³`. -/
theorem hasGradientAt_inv_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹) (-(‖x‖ ^ 3)⁻¹ • x) x := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_norm
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hsq
  have hsqrt_ne : √(‖x‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (sq_pos_of_ne_zero hx_norm)
  have hinv := (hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt x hsqrt
  dsimp only [Function.comp_def] at hinv
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (√(‖y‖ ^ 2))⁻¹) =
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹) := by
    ext y
    rw [Real.sqrt_sq (norm_nonneg y)]
  rw [hfun] at hinv
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hinv.congr_fderiv ?_
  ext y
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, Real.sqrt_sq (norm_nonneg x)]
  field_simp

/-- Gradient of `keplerPotential alpha` at any nonzero point `x` in `ℝ³`. -/
theorem hasGradientAt_keplerPotential (alpha : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasGradientAt (keplerPotential alpha) (-(alpha / ‖x‖ ^ 3) • x) x := by
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ alpha * ‖y‖⁻¹)
      (alpha • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (-(‖x‖ ^ 3)⁻¹ • x)) x :=
    (hasGradientAt_inv_norm hx).hasFDerivAt.const_mul alpha
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ alpha * ‖y‖⁻¹) = keplerPotential alpha := by
    ext y
    exact (div_eq_mul_inv alpha ‖y‖).symm
  rw [hfun, ← map_smul, ← hasGradientAt_iff_hasFDerivAt] at hmul
  have hcoef : alpha • (-(‖x‖ ^ 3)⁻¹ • x) = -(alpha / ‖x‖ ^ 3) • x := by
    rw [smul_smul]
    congr 1
    ring
  rwa [hcoef] at hmul

/-- Explicit formula for `gradient (keplerPotential alpha) x` at any nonzero `x` in `ℝ³`. -/
theorem gradient_keplerPotential (alpha : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    gradient (keplerPotential alpha) x = -(alpha / ‖x‖ ^ 3) • x :=
  (hasGradientAt_keplerPotential alpha hx).gradient

/-- Smoothness of `keplerPotential alpha` of arbitrary order `k` on `puncturedSpace3`. -/
theorem contDiffOn_keplerPotential (alpha : ℝ) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (keplerPotential alpha) puncturedSpace3 :=
  contDiffOn_const.div (contDiffOn_id.norm ℝ fun _ hx ↦ hx) fun _ hx ↦ norm_ne_zero_iff.mpr hx

/-! ### Kepler and Central Power Solution Predicates -/

/-- Predicate asserting that `x` is a solution on `I` to the classical Newtonian Kepler equation
`m • x'' = -(α / ‖x‖ ^ 3) • x` in `ℝ³ \ {0}`. -/
def IsClassicalKeplerSolutionOn (m alpha : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ I, x t ≠ 0) ∧
    (∀ t ∈ I, DifferentiableWithinAt ℝ x I t) ∧
    (∀ t ∈ I, DifferentiableWithinAt ℝ (derivWithin x I) I t) ∧
    (∀ t ∈ I, m • derivWithin (derivWithin x I) I t = -(alpha / ‖x t‖ ^ 3) • x t)

/-- Unfolding equivalence for `IsClassicalKeplerSolutionOn`. -/
theorem isClassicalKeplerSolutionOn_iff (m alpha : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsClassicalKeplerSolutionOn m alpha I x ↔
      (∀ t ∈ I, x t ≠ 0) ∧
        (∀ t ∈ I, DifferentiableWithinAt ℝ x I t) ∧
        (∀ t ∈ I, DifferentiableWithinAt ℝ (derivWithin x I) I t) ∧
        (∀ t ∈ I, m • derivWithin (derivWithin x I) I t = -(alpha / ‖x t‖ ^ 3) • x t) :=
  Iff.rfl

/-- Predicate asserting that `x` is a solution on `I` to the special-relativistic Kepler equation
with mass `m`, speed of light `c`, and coupling `α` in `ℝ³ \ {0}`. -/
def IsRelativisticKeplerSolutionOn (m c alpha : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t ∈ I, x t ≠ 0) ∧
    (∀ t ∈ I, DifferentiableWithinAt ℝ x I t) ∧
    (∀ t ∈ I, ‖derivWithin x I t‖ < c) ∧
    (∀ t ∈ I,
      DifferentiableWithinAt ℝ (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t) ∧
    (∀ t ∈ I,
      derivWithin (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t =
        -(alpha / ‖x t‖ ^ 3) • x t)

/-- Unfolding equivalence for `IsRelativisticKeplerSolutionOn`. -/
theorem isRelativisticKeplerSolutionOn_iff (m c alpha : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelativisticKeplerSolutionOn m c alpha I x ↔
      (∀ t ∈ I, x t ≠ 0) ∧
        (∀ t ∈ I, DifferentiableWithinAt ℝ x I t) ∧
        (∀ t ∈ I, ‖derivWithin x I t‖ < c) ∧
        (∀ t ∈ I,
          DifferentiableWithinAt ℝ (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t) ∧
        (∀ t ∈ I,
          derivWithin (fun τ ↦ relativisticMomentum m c (derivWithin x I τ)) I t =
            -(alpha / ‖x t‖ ^ 3) • x t) :=
  Iff.rfl

/-- Predicate asserting that `z` is a solution on `J` to the generalized central force equation
`m • z'' = -(αHat / ‖z‖ ^ 3) • z - (βHat / ‖z‖ ^ ℓ) • z` in `ℝ³ \ {0}`. -/
def IsCentralPowerSolutionOn (m alphaHat betaHat ell : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ s ∈ J, z s ≠ 0) ∧
    (∀ s ∈ J, DifferentiableWithinAt ℝ z J s) ∧
    (∀ s ∈ J, DifferentiableWithinAt ℝ (derivWithin z J) J s) ∧
    (∀ s ∈ J,
      m • derivWithin (derivWithin z J) J s =
        -(alphaHat / ‖z s‖ ^ 3) • z s - (betaHat / ‖z s‖ ^ ell) • z s)

/-- Unfolding equivalence for `IsCentralPowerSolutionOn`. -/
theorem isCentralPowerSolutionOn_iff (m alphaHat betaHat ell : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsCentralPowerSolutionOn m alphaHat betaHat ell J z ↔
      (∀ s ∈ J, z s ≠ 0) ∧
        (∀ s ∈ J, DifferentiableWithinAt ℝ z J s) ∧
        (∀ s ∈ J, DifferentiableWithinAt ℝ (derivWithin z J) J s) ∧
        (∀ s ∈ J,
          m • derivWithin (derivWithin z J) J s =
            -(alphaHat / ‖z s‖ ^ 3) • z s - (betaHat / ‖z s‖ ^ ell) • z s) :=
  Iff.rfl

/-! ### Specialization to the Kepler Potential -/

/-- Solutions of the general special-relativistic equation on `puncturedSpace3` with potential
`keplerPotential alpha` coincide with solutions of `IsRelativisticKeplerSolutionOn m c alpha`. -/
theorem isRelativisticSolutionOn_keplerPotential_iff (m c alpha : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRelativisticSolutionOn m c puncturedSpace3 (keplerPotential alpha) I x ↔
      IsRelativisticKeplerSolutionOn m c alpha I x := by
  rw [isRelativisticSolutionOn_iff, isRelativisticKeplerSolutionOn_iff]
  simp only [mem_puncturedSpace3]
  refine and_congr_right fun hx0 ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [gradient_keplerPotential alpha (hx0 t ht)]

/-- Explicit algebraic expansion of `modifiedPotential m c (keplerPotential (G * M * m)) h` at any
nonzero point `x` in `ℝ³`. -/
theorem modifiedPotential_keplerPotential_eq (G M m c h : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    modifiedPotential m c (keplerPotential (G * M * m)) h x =
      G * M * m * (1 + h / (m * c ^ 2)) / ‖x‖ +
        G ^ 2 * M ^ 2 * m / (2 * c ^ 2) / ‖x‖ ^ 2 + h ^ 2 / (2 * m * c ^ 2) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  change G * M * m / ‖x‖ + (G * M * m / ‖x‖ + h) ^ 2 / (2 * m * c ^ 2) = _
  by_cases hm : m = 0
  · subst hm
    simp
  · by_cases hc : c = 0
    · subst hc
      simp
    · field_simp
      ring

/-- Gradient of the modified Newtonian potential for `keplerPotential (G * M * m)` at any nonzero
point `x` in `ℝ³` when `m ≠ 0` and `c ≠ 0`. -/
theorem gradient_modifiedPotential_keplerPotential (G M m c h : ℝ) (hm : m ≠ 0) (hc : c ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    gradient (modifiedPotential m c (keplerPotential (G * M * m)) h) x =
      -((G * M * m * (1 + h / (m * c ^ 2))) / ‖x‖ ^ 3) • x -
        ((G ^ 2 * M ^ 2 * m / c ^ 2) / ‖x‖ ^ 4) • x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hgrad : HasGradientAt (keplerPotential (G * M * m)) (-(G * M * m / ‖x‖ ^ 3) • x) x :=
    hasGradientAt_keplerPotential (G * M * m) hx
  rw [gradient_modifiedPotential m c h hgrad.differentiableAt, hgrad.gradient]
  change (1 + (G * M * m / ‖x‖ + h) / (m * c ^ 2)) • (-(G * M * m / ‖x‖ ^ 3) • x) = _
  rw [smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
  congr 1
  field_simp
  ring

/-- Solutions of the modified Newtonian equation on `puncturedSpace3` for
`keplerPotential (G * M * m)` at energy parameter `h` coincide with solutions of the central power
equation with `ℓ = 4`, `αHat = G * M * m * (1 + h / (m * c ^ 2))`, and
`βHat = G ^ 2 * M ^ 2 * m / c ^ 2`. -/
theorem isModifiedNewtonSolutionOn_keplerPotential_iff (G M m c h : ℝ)
    (hm : m ≠ 0) (hc : c ≠ 0) (J : Set ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsModifiedNewtonSolutionOn m c puncturedSpace3 (keplerPotential (G * M * m)) h J z ↔
      IsCentralPowerSolutionOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) 4 J z := by
  rw [isModifiedNewtonSolutionOn_iff, isCentralPowerSolutionOn_iff]
  simp only [mem_puncturedSpace3]
  refine and_congr_right fun hz0 ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun s hs ↦ ?_
  rw [gradient_modifiedPotential_keplerPotential G M m c h hm hc (hz0 s hs)]
  have hr4 : ‖z s‖ ^ (4 : ℝ) = ‖z s‖ ^ 4 := by norm_num
  rw [hr4]

/-! ### Radial Effective Potentials -/

/-- Effective radial potential
`-αHat / r + L ^ 2 / (2 * m * r ^ 2) - βHat / ((ℓ - 2) * r ^ (ℓ - 2))` associated with the central
power force law `m • x'' = -(αHat / ‖x‖ ^ 3) • x - (βHat / ‖x‖ ^ ℓ) • x` at angular momentum `L`. -/
noncomputable def centralEffectivePotential (m alphaHat betaHat ell L r : ℝ) : ℝ :=
  -alphaHat / r + L ^ 2 / (2 * m * r ^ 2) - betaHat / ((ell - 2) * r ^ (ell - 2))

/-- Effective radial potential
`-(G * M * m) / r + L ^ 2 / (2 * m * r ^ 2) - G * M * L ^ 2 / (m * c ^ 2 * r ^ 3)` for the
Schwarzschild geodesic problem with gravitational constant `G`, central mass `M`, particle mass
`m`, speed of light `c`, and angular momentum `L`. -/
noncomputable def schwarzschildEffectivePotential (G M m c L r : ℝ) : ℝ :=
  -(G * M * m) / r + L ^ 2 / (2 * m * r ^ 2) - G * M * L ^ 2 / (m * c ^ 2 * r ^ 3)

/-- Effective radial potential for Levi-Civita's relativistic gravitational model at energy `h`
and angular momentum `L`. -/
noncomputable def leviCivitaEffectivePotential (G M m c h L r : ℝ) : ℝ :=
  -(G * M * m * (1 + 4 * h / (m * c ^ 2))) / r + L ^ 2 / (2 * m * r ^ 2) -
    3 * G ^ 2 * M ^ 2 * m / (c ^ 2 * r ^ 2)

/-- Identification of the Schwarzschild effective radial potential with `centralEffectivePotential`
for `ℓ = 5`, `αHat = G * M * m`, and `βHat = 3 * G * M * L ^ 2 / (m * c ^ 2)`. -/
theorem schwarzschildEffectivePotential_eq_central (G M m c L r : ℝ) :
    schwarzschildEffectivePotential G M m c L r =
      centralEffectivePotential m (G * M * m) (3 * G * M * L ^ 2 / (m * c ^ 2)) 5 L r := by
  simp only [schwarzschildEffectivePotential, centralEffectivePotential]
  have h52 : (5 : ℝ) - 2 = 3 := by norm_num
  have hr3 : r ^ (3 : ℝ) = r ^ 3 := by norm_num
  rw [h52, hr3, div_div]
  have hmul : (m * c ^ 2) * (3 * r ^ 3) = 3 * (m * c ^ 2 * r ^ 3) := by ring
  have hnum : 3 * G * M * L ^ 2 = 3 * (G * M * L ^ 2) := by ring
  rw [hmul, hnum, mul_div_mul_left _ _ (by norm_num)]

/-- Identification of the Levi-Civita effective radial potential with `centralEffectivePotential`
for `ℓ = 4`, `αHat = G * M * m * (1 + 4 * h / (m * c ^ 2))`, and
`βHat = 6 * G ^ 2 * M ^ 2 * m / c ^ 2`. -/
theorem leviCivitaEffectivePotential_eq_central (G M m c h L r : ℝ) :
    leviCivitaEffectivePotential G M m c h L r =
      centralEffectivePotential m (G * M * m * (1 + 4 * h / (m * c ^ 2)))
        (6 * G ^ 2 * M ^ 2 * m / c ^ 2) 4 L r := by
  simp only [leviCivitaEffectivePotential, centralEffectivePotential]
  have h42 : (4 : ℝ) - 2 = 2 := by norm_num
  have hr2 : r ^ (2 : ℝ) = r ^ 2 := by norm_num
  rw [h42, hr2, div_div]
  have hmul : c ^ 2 * (2 * r ^ 2) = 2 * (c ^ 2 * r ^ 2) := by ring
  have hnum : 6 * G ^ 2 * M ^ 2 * m = 2 * (3 * G ^ 2 * M ^ 2 * m) := by ring
  rw [hmul, hnum, mul_div_mul_left _ _ (by norm_num)]

/-- Evaluation of `centralEffectivePotential` for the special-relativistic Kepler parameters
`ℓ = 4`, `αHat = G * M * m * (1 + h / (m * c ^ 2))`, and `βHat = G ^ 2 * M ^ 2 * m / c ^ 2`. -/
theorem centralEffectivePotential_specialRelativistic (G M m c h L r : ℝ) :
    centralEffectivePotential m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) 4 L r =
      -(G * M * m * (1 + h / (m * c ^ 2))) / r + L ^ 2 / (2 * m * r ^ 2) -
        G ^ 2 * M ^ 2 * m / (2 * c ^ 2 * r ^ 2) := by
  simp only [centralEffectivePotential]
  have h42 : (4 : ℝ) - 2 = 2 := by norm_num
  have hr2 : r ^ (2 : ℝ) = r ^ 2 := by norm_num
  rw [h42, hr2, div_div]
  have hmul : c ^ 2 * (2 * r ^ 2) = 2 * c ^ 2 * r ^ 2 := by ring
  rw [hmul]

/-- Radial derivative of `centralEffectivePotential` on `(0, ∞)` when `m ≠ 0` and `ℓ ≠ 2`. -/
theorem hasDerivAt_centralEffectivePotential {m alphaHat betaHat ell L r : ℝ}
    (hm : m ≠ 0) (hell : ell ≠ 2) (hr : 0 < r) :
    HasDerivAt (centralEffectivePotential m alphaHat betaHat ell L)
      (alphaHat / r ^ 2 - L ^ 2 / (m * r ^ 3) + betaHat / r ^ (ell - 1)) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hell2 : ell - 2 ≠ 0 := sub_ne_zero.mpr hell
  have h1 : HasDerivAt (fun y : ℝ ↦ -alphaHat / y) (alphaHat / r ^ 2) r := by
    have hd := (hasDerivAt_inv hr_ne).const_mul (-alphaHat)
    have hfun : (fun y : ℝ ↦ (-alphaHat) * y⁻¹) = (fun y : ℝ ↦ -alphaHat / y) := by
      ext y
      exact (div_eq_mul_inv (-alphaHat) y).symm
    have hval : (-alphaHat) * -(r ^ 2)⁻¹ = alphaHat / r ^ 2 := by
      field_simp
    rwa [hfun, hval] at hd
  have h2 : HasDerivAt (fun y : ℝ ↦ L ^ 2 / (2 * m * y ^ 2)) (-L ^ 2 / (m * r ^ 3)) r := by
    have hd := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr_ne)).const_mul (L ^ 2 / (2 * m))
    dsimp only [Pi.inv_apply] at hd
    have hfun : (fun y : ℝ ↦ (L ^ 2 / (2 * m)) * (y ^ 2)⁻¹) =
        (fun y : ℝ ↦ L ^ 2 / (2 * m * y ^ 2)) := by
      ext y
      rw [← div_eq_mul_inv, div_div]
    have hval : (L ^ 2 / (2 * m)) * (-((2 : ℕ) * r ^ (2 - 1)) / (r ^ 2) ^ 2) =
        -L ^ 2 / (m * r ^ 3) := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    rwa [hfun, hval] at hd
  have h3 : HasDerivAt (fun y : ℝ ↦ betaHat / ((ell - 2) * y ^ (ell - 2)))
      (-(betaHat / r ^ (ell - 1))) r := by
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hr_ne) (p := 2 - ell)).const_mul
      (betaHat / (ell - 2))
    have heq : (fun y : ℝ ↦ (betaHat / (ell - 2)) * y ^ (2 - ell)) =ᶠ[nhds r]
        (fun y : ℝ ↦ betaHat / ((ell - 2) * y ^ (ell - 2))) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hr) fun y hy ↦ ?_
      dsimp only
      have hy_pow : y ^ (2 - ell) = (y ^ (ell - 2))⁻¹ := by
        rw [show (2 - ell : ℝ) = -(ell - 2) by ring, Real.rpow_neg hy.le]
      rw [hy_pow, ← div_eq_mul_inv, div_div]
    have hval : (betaHat / (ell - 2)) * ((2 - ell) * r ^ (2 - ell - 1)) =
        -(betaHat / r ^ (ell - 1)) := by
      have hr_pow : r ^ (2 - ell - 1) = (r ^ (ell - 1))⁻¹ := by
        rw [show (2 - ell - 1 : ℝ) = -(ell - 1) by ring, Real.rpow_neg hr.le]
      rw [hr_pow]
      have hr_pow_ne : r ^ (ell - 1) ≠ 0 := (Real.rpow_pos_of_pos hr (ell - 1)).ne'
      field_simp
      ring
    exact HasDerivAt.congr_deriv (hd.congr_of_eventuallyEq heq.symm) hval
  have hsum := (h1.add h2).sub h3
  have hval : alphaHat / r ^ 2 + -L ^ 2 / (m * r ^ 3) - -(betaHat / r ^ (ell - 1)) =
      alphaHat / r ^ 2 - L ^ 2 / (m * r ^ 3) + betaHat / r ^ (ell - 1) := by
    ring
  exact HasDerivAt.congr_deriv hsum hval

end Papers.arxiv_2604_11500
