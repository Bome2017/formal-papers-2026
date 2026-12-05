module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_32206.VlasovAmpere.Conservation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D1V Single-Species and Two-Species Vlasov–Ampère Models

Formalization under standard Lean axioms of Sections 2.2 and 2.3
of Gambo and Rossmanith, *Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for
multi-species Vlasov–Ampère models of plasma* (`arXiv:2609.32206v1`), covering:

* 1D1V macroscopic velocity moments (`va1DRho`, `va1DRhoU`, `va1DEnergy`, `va1DStress`,
  `va1DEnergyFlux`) and isometric equivalence with `EuclideanSpace ℝ (Fin 1)` moments from
  `VlasovAmpere.Conservation`.
* **Section 2.2** (`\eqref{eq:va_single_vlasov}`–`\eqref{eqn:conservation_1d1v_single}`):
  `IsSingleSpeciesVA1D`, periodic background ion values `(\rho_0, J_0)`, proof of zero net
  electric field persistence on periodic domains, local balances, and global conservation of mass,
  momentum, and total energy.
* **Section 2.3** (`\eqref{eq:va_two_species}`–`\eqref{eqn:conservation_1d1v_multi}`):
  `IsTwoSpeciesVA1D`, exact equivalence `isNonDimVlasovAmpere_iff_isTwoSpeciesVA1D` with `d = 1`
  `IsNonDimVlasovAmpere`, and global conservation `twoSpeciesVA1D_global_conservation` obtained by
  specializing `multid_global_conservation`.
* Concrete non-degenerate periodic single- and two-species drifting Maxwellian witnesses.

## Main declarations

* `va1DRho`, `va1DRhoU`, `va1DEnergy`, `va1DStress`, `va1DEnergyFlux`.
* `eucOneEquiv`, `lift1DE`, `lift1DF`, `isCurlFreeAt_dim_one`.
* `IsSingleSpeciesVA1D`, `isNonDimVlasovAmpere_iff_isSingleSpeciesVA1D_zero`,
  `singleSpeciesVA1D_local_conservation`, `singleSpeciesVA1D_periodic_field_and_net_zero`,
  `singleSpeciesVA1D_global_conservation`.
* `IsTwoSpeciesVA1D`, `isNonDimVlasovAmpere_iff_isTwoSpeciesVA1D`,
  `twoSpeciesVA1D_global_conservation`.
* `singleSpeciesPeriodicWitness`, `twoSpeciesPeriodicWitness`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Sections 2.2–2.3
  (lines 407–465):
  - `\eqref{eq:va_single_vlasov}`–`\eqref{eqn:conservation_1d1v_single}`: `IsSingleSpeciesVA1D`,
    `singleSpeciesVA1D_periodic_field_and_net_zero`, `singleSpeciesVA1D_global_conservation`.
  - `\eqref{eq:va_two_species}`–`\eqref{eqn:conservation_1d1v_multi}`: `IsTwoSpeciesVA1D`,
    `isNonDimVlasovAmpere_iff_isTwoSpeciesVA1D`, `twoSpeciesVA1D_global_conservation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32206

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

noncomputable section

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. 1D1V Velocity Moments and Lifting to `EuclideanSpace ℝ (Fin 1)` -/

section OneDMoments

/-- 1D1V particle number density `\rho(t, x) = \int_{-\infty}^\infty f(t, x, v)\,dv`. -/
def va1DRho (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v : ℝ, f t x v

theorem va1DRho_def (f : ℝ → ℝ → ℝ → ℝ) : va1DRho f = fun t x ↦ ∫ v : ℝ, f t x v := rfl

@[simp, grind =]
theorem va1DRho_apply (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    va1DRho f t x = ∫ v : ℝ, f t x v := rfl

/-- 1D1V momentum density `(\rho u)(t, x) = \int_{-\infty}^\infty v f(t, x, v)\,dv`. -/
def va1DRhoU (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v : ℝ, v * f t x v

theorem va1DRhoU_def (f : ℝ → ℝ → ℝ → ℝ) : va1DRhoU f = fun t x ↦ ∫ v : ℝ, v * f t x v := rfl

@[simp, grind =]
theorem va1DRhoU_apply (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    va1DRhoU f t x = ∫ v : ℝ, v * f t x v := rfl

/-- 1D1V kinetic energy density `\mathcal{E}(t, x) = \int_{-\infty}^\infty \frac{v^2}{2}
f(t, x, v)\,dv`. -/
def va1DEnergy (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v : ℝ, (v ^ 2 / 2) * f t x v

theorem va1DEnergy_def (f : ℝ → ℝ → ℝ → ℝ) :
    va1DEnergy f = fun t x ↦ ∫ v : ℝ, (v ^ 2 / 2) * f t x v := rfl

@[simp, grind =]
theorem va1DEnergy_apply (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    va1DEnergy f t x = ∫ v : ℝ, (v ^ 2 / 2) * f t x v := rfl

/-- 1D1V kinetic stress `\int_{-\infty}^\infty v^2 f(t, x, v)\,dv`. -/
def va1DStress (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v : ℝ, v ^ 2 * f t x v

theorem va1DStress_def (f : ℝ → ℝ → ℝ → ℝ) :
    va1DStress f = fun t x ↦ ∫ v : ℝ, v ^ 2 * f t x v := rfl

@[simp, grind =]
theorem va1DStress_apply (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    va1DStress f t x = ∫ v : ℝ, v ^ 2 * f t x v := rfl

/-- 1D1V kinetic energy flux `\int_{-\infty}^\infty \frac{v^2}{2} v f(t, x, v)\,dv`. -/
def va1DEnergyFlux (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ v : ℝ, (v ^ 2 / 2) * v * f t x v

theorem va1DEnergyFlux_def (f : ℝ → ℝ → ℝ → ℝ) :
    va1DEnergyFlux f = fun t x ↦ ∫ v : ℝ, (v ^ 2 / 2) * v * f t x v := rfl

@[simp, grind =]
theorem va1DEnergyFlux_apply (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    va1DEnergyFlux f t x = ∫ v : ℝ, (v ^ 2 / 2) * v * f t x v := rfl

/-- Canonical linear isometry `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def eucOneEquiv : ℝ ≃ₗᵢ[ℝ] Ed(1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

@[simp]
theorem eucOneEquiv_apply (x : ℝ) (i : Fin 1) : eucOneEquiv x i = x := rfl

@[simp]
theorem eucOneEquiv_symm_apply (y : Ed(1)) : eucOneEquiv.symm y = y 0 := rfl

@[simp]
theorem eucOneEquiv_one : eucOneEquiv 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i; simp

/-- Lift a 1D scalar electric field `E : ℝ → ℝ → ℝ` to `Ed(1)`. -/
def lift1DE (E : ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) : Ed(1) :=
  eucOneEquiv (E t (x 0))

/-- Lift a 1D1V distribution function `f : ℝ → ℝ → ℝ → ℝ` to `Ed(1)`. -/
def lift1DF (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Ed(1)) : ℝ :=
  f t (x 0) (v 0)

@[simp]
theorem lift1DE_apply (E : ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    lift1DE E t x = eucOneEquiv (E t (x 0)) := rfl

@[simp]
theorem lift1DF_apply (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x v : Ed(1)) :
    lift1DF f t x v = f t (x 0) (v 0) := rfl

private def eucOneMeasEquiv : ℝ ≃ᵐ Ed(1) :=
  eucOneEquiv.toHomeomorph.toMeasurableEquiv

private lemma eucOneMeasEquiv_apply (x : ℝ) : eucOneMeasEquiv x = eucOneEquiv x := rfl

private lemma mp_eucOne : MeasurePreserving eucOneMeasEquiv volume volume :=
  eucOneEquiv.measurePreserving

private lemma mp_eucOne_symm : MeasurePreserving eucOneMeasEquiv.symm volume volume :=
  eucOneEquiv.symm.measurePreserving

/-- Dimension-1 electric fields are automatically curl-free pointwise. -/
theorem isCurlFreeAt_dim_one (E : Ed(1) → Ed(1)) (x : Ed(1)) : IsCurlFreeAt E x := by
  intro i j; fin_cases i; fin_cases j; simp

/-- 1D1V density of a lifted scalar distribution agrees with `va1DRho`. -/
theorem speciesDensity_lift1DF (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    speciesDensity (lift1DF f) t x = va1DRho f t (x 0) := by
  rw [speciesDensity_apply, va1DRho_apply]
  exact (mp_eucOne.integral_comp' (fun v : Ed(1) ↦ lift1DF f t x v)).symm

/-- First component of 1D1V momentum of a lifted distribution agrees with `va1DRhoU`. -/
theorem speciesMomentum_lift1DF_zero (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    speciesMomentum (lift1DF f) t x 0 = va1DRhoU f t (x 0) := by
  rw [speciesMomentum_apply, va1DRhoU_apply]
  let L : Ed(1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  have heq : (∫ v : Ed(1), lift1DF f t x v • v) =
      eucOneEquiv (∫ v : ℝ, v * f t (x 0) v) := by
    have hcomp := mp_eucOne.integral_comp' (fun v : Ed(1) ↦ (lift1DF f t x v • v) 0)
    have hid : ∀ v : ℝ, (lift1DF f t x (eucOneMeasEquiv v) • eucOneMeasEquiv v) 0 =
        v * f t (x 0) v := fun v ↦ by
      rw [eucOneMeasEquiv_apply]; simp [smul_eq_mul, mul_comm]
    simp_rw [hid] at hcomp
    ext i; fin_cases i
    by_cases hint : Integrable (fun v : Ed(1) ↦ lift1DF f t x v • v)
    · simpa [L, hcomp] using (L.integral_comp_comm hint).symm
    · have hint1 : ¬ Integrable (fun v : ℝ ↦ v * f t (x 0) v) := fun h1 ↦ hint <| by
        have h1' : Integrable (fun v : Ed(1) ↦ v 0 * f t (x 0) (v 0)) :=
          (mp_eucOne_symm.integrable_comp_emb eucOneMeasEquiv.symm.measurableEmbedding).mpr h1
        have h2 := eucOneEquiv.toContinuousLinearMap.integrable_comp h1'
        refine h2.congr (ae_of_all _ fun v ↦ ?_)
        ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change v 0 * f t (x 0) (v 0) = f t (x 0) (v 0) * v 0
        ring
      rw [integral_undef hint, integral_undef hint1, map_zero]
  rw [heq, eucOneEquiv_apply]

/-- 1D1V kinetic energy density of a lifted distribution agrees with `va1DEnergy`. -/
theorem speciesEnergy_lift1DF (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    speciesEnergy (lift1DF f) t x = va1DEnergy f t (x 0) := by
  rw [speciesEnergy_apply, va1DEnergy_apply]
  have hcomp := mp_eucOne.integral_comp' (fun v : Ed(1) ↦ (‖v‖ ^ 2 / 2) * lift1DF f t x v)
  have heq : ∀ v : ℝ, (‖eucOneMeasEquiv v‖ ^ 2 / 2) * lift1DF f t x (eucOneMeasEquiv v) =
      (v ^ 2 / 2) * f t (x 0) v := fun v ↦ by
    rw [eucOneMeasEquiv_apply, eucOneEquiv.norm_map, Real.norm_eq_abs, sq_abs]; rfl
  simp_rw [heq] at hcomp; exact hcomp.symm

/-- `(0, 0)` component of 1D1V stress tensor of a lifted distribution agrees with `va1DStress`. -/
theorem speciesStress_lift1DF (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    speciesStress (lift1DF f) t x 0 0 = va1DStress f t (x 0) := by
  rw [speciesStress_apply, va1DStress_apply]
  change (∫ v : Ed(1), (v 0 * v 0) * lift1DF f t x v) = _
  have hcomp := mp_eucOne.integral_comp' (fun v : Ed(1) ↦ (v 0 * v 0) * lift1DF f t x v)
  have heq : ∀ v : ℝ,
      (eucOneMeasEquiv v 0 * eucOneMeasEquiv v 0) * lift1DF f t x (eucOneMeasEquiv v) =
        v ^ 2 * f t (x 0) v := fun v ↦ by
    rw [eucOneMeasEquiv_apply]; simp [sq]
  simp_rw [heq] at hcomp; exact hcomp.symm

/-- First component of 1D1V energy flux of a lifted distribution agrees with `va1DEnergyFlux`. -/
theorem speciesEnergyFlux_lift1DF_zero (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    speciesEnergyFlux (lift1DF f) t x 0 = va1DEnergyFlux f t (x 0) := by
  rw [speciesEnergyFlux_apply, va1DEnergyFlux_apply]
  let L : Ed(1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  have heq : (∫ v : Ed(1), ((‖v‖ ^ 2 / 2) * lift1DF f t x v) • v) =
      eucOneEquiv (∫ v : ℝ, (v ^ 2 / 2) * v * f t (x 0) v) := by
    have hcomp := mp_eucOne.integral_comp'
      (fun v : Ed(1) ↦ (((‖v‖ ^ 2 / 2) * lift1DF f t x v) • v) 0)
    have hid : ∀ v : ℝ,
        (((‖eucOneMeasEquiv v‖ ^ 2 / 2) * lift1DF f t x (eucOneMeasEquiv v)) •
            eucOneMeasEquiv v) 0 =
          (v ^ 2 / 2) * v * f t (x 0) v := fun v ↦ by
      rw [eucOneMeasEquiv_apply, eucOneEquiv.norm_map, Real.norm_eq_abs, sq_abs]
      simp only [eucOneEquiv_apply, lift1DF_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp_rw [hid] at hcomp
    ext i; fin_cases i
    by_cases hint : Integrable (fun v : Ed(1) ↦ ((‖v‖ ^ 2 / 2) * lift1DF f t x v) • v)
    · simpa [L, hcomp] using (L.integral_comp_comm hint).symm
    · have hint1 : ¬ Integrable (fun v : ℝ ↦ (v ^ 2 / 2) * v * f t (x 0) v) := fun h1 ↦ hint <| by
        have h1' : Integrable (fun v : Ed(1) ↦ (v 0 ^ 2 / 2) * v 0 * f t (x 0) (v 0)) :=
          (mp_eucOne_symm.integrable_comp_emb eucOneMeasEquiv.symm.measurableEmbedding).mpr h1
        have h2 := eucOneEquiv.toContinuousLinearMap.integrable_comp h1'
        refine h2.congr (ae_of_all _ fun v ↦ ?_)
        ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have hnv : ‖v‖ ^ 2 = (v 0) ^ 2 := by
          rw [← eucOneEquiv.symm.norm_map, Real.norm_eq_abs, sq_abs]; rfl
        change (v 0 ^ 2 / 2 * v 0 * f t (x 0) (v 0)) = (‖v‖ ^ 2 / 2 * f t (x 0) (v 0)) * (v 0)
        rw [hnv]; ring
      rw [integral_undef hint, integral_undef hint1, map_zero]
  rw [heq, eucOneEquiv_apply]

private lemma fderiv_comp_proj0 (g : ℝ → ℝ) (x w : Ed(1)) :
    fderiv ℝ (fun y : Ed(1) ↦ g (y 0)) x w = w 0 * deriv g (x 0) := by
  let L : Ed(1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  by_cases hg : DifferentiableAt ℝ g (x 0)
  · have h1 : HasFDerivAt (fun y : Ed(1) ↦ g (y 0))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (x 0))).comp L) x :=
      (hg.hasDerivAt.hasFDerivAt).comp x L.hasFDerivAt
    rw [h1.fderiv]; simp [L, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun y : Ed(1) ↦ g (y 0)) x := fun hd ↦ hg <| by
      have hx_eq : eucOneEquiv (x 0) = x := eucOneEquiv.right_inv x
      rw [← hx_eq] at hd
      exact hd.comp (x 0) eucOneEquiv.toContinuousLinearEquiv.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg]; simp

private lemma deriv_lift1DE_zero (E : ℝ → ℝ → ℝ) (t : ℝ) (x : Ed(1)) :
    (deriv (fun τ ↦ lift1DE E τ x) t) 0 = deriv (fun τ ↦ E τ (x 0)) t := by
  let L : Ed(1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  by_cases hd : DifferentiableAt ℝ (fun τ ↦ E τ (x 0)) t
  · have hdiff : DifferentiableAt ℝ (fun τ ↦ lift1DE E τ x) t :=
      eucOneEquiv.toContinuousLinearMap.differentiableAt.comp t hd
    exact (L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv.symm
  · have hnot : ¬ DifferentiableAt ℝ (fun τ ↦ lift1DE E τ x) t := fun hdl ↦ hd <|
      (L.differentiableAt.comp t hdl).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hd]; rfl

end OneDMoments

/-! ### 2. Section 2.2: 1D1V Single-Species Vlasov–Ampère System -/

section SingleSpeciesVA1D

/-- 1D1V single-species Vlasov–Ampère PDE system with fixed neutralizing ion background density
`rho0` and current `J0`. -/
def IsSingleSpeciesVA1D (rho0 J0 : ℝ) (E : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t x v,
    deriv (fun τ ↦ f τ x v) t + v * deriv (fun y ↦ f t y v) x -
      E t x * deriv (fun w ↦ f t x w) v = 0) ∧
  (∀ t x, deriv (fun τ ↦ E τ x) t + (J0 - va1DRhoU f t x) = 0) ∧
  (∀ t x, deriv (fun y ↦ E t y) x = rho0 - va1DRho f t x)

@[simp, grind =]
theorem isSingleSpeciesVA1D_iff (rho0 J0 : ℝ) (E : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsSingleSpeciesVA1D rho0 J0 E f ↔
      (∀ t x v,
        deriv (fun τ ↦ f τ x v) t + v * deriv (fun y ↦ f t y v) x -
          E t x * deriv (fun w ↦ f t x w) v = 0) ∧
      (∀ t x, deriv (fun τ ↦ E τ x) t + (J0 - va1DRhoU f t x) = 0) ∧
      (∀ t x, deriv (fun y ↦ E t y) x = rho0 - va1DRho f t x) :=
  Iff.rfl

/-- Without background ions (`rho0 = 0, J0 = 0`), `IsSingleSpeciesVA1D 0 0 E f` coincides with
the `S = 1, d = 1` specialization of `IsNonDimVlasovAmpere` (`q = ![-1]`, `m = ![1]`). -/
theorem isNonDimVlasovAmpere_iff_isSingleSpeciesVA1D_zero (E : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) :
    let p : NonDimParams 1 := ⟨![1], ![-1], fun s ↦ by fin_cases s; exact one_pos⟩
    IsNonDimVlasovAmpere p (lift1DE E) (fun _ ↦ lift1DF f) ↔
      IsSingleSpeciesVA1D 0 0 E f := by
  intro p
  rw [isNonDimVlasovAmpere_iff, isSingleSpeciesVA1D_iff]
  have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  have hs_sing : ∀ j : Fin 1, (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := fun j ↦ by
    fin_cases j; exact hs0
  constructor
  · rintro ⟨hvlasov, hgauss, hampere⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t x v
      have h := hvlasov 0 t (eucOneEquiv x) (eucOneEquiv v)
      change deriv (fun τ ↦ f τ x v) t +
          fderiv ℝ (fun y : Ed(1) ↦ f t (y 0) v) (eucOneEquiv x) (eucOneEquiv v) +
          fderiv ℝ (fun w : Ed(1) ↦ f t x (w 0)) (eucOneEquiv v)
            ((-1 / 1 : ℝ) • eucOneEquiv (E t x)) = 0 at h
      rw [fderiv_comp_proj0 (fun y ↦ f t y v), fderiv_comp_proj0 (fun w ↦ f t x w)] at h
      simp only [eucOneEquiv_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    · intro t x
      have h0 := congrArg (fun z : Ed(1) ↦ z 0) (hampere t (eucOneEquiv x))
      simp only [PiLp.add_apply, PiLp.zero_apply, nonDimTotalCurrent_apply, Fin.sum_univ_one,
        p, Matrix.cons_val_zero, neg_one_smul, PiLp.neg_apply] at h0
      rw [← speciesMomentum_apply, speciesMomentum_lift1DF_zero, deriv_lift1DE_zero] at h0
      simpa only [eucOneEquiv_apply, zero_sub] using h0
    · intro t x
      have h := hgauss t (eucOneEquiv x)
      simp only [Fin.sum_univ_one, nonDimTotalCharge_apply, p, Matrix.cons_val_zero, neg_one_mul]
        at h
      rw [← speciesDensity_apply, speciesDensity_lift1DF] at h
      change fderiv ℝ (fun y : Ed(1) ↦ E t (y 0)) (eucOneEquiv x) (EuclideanSpace.single 0 1) =
          -va1DRho f t x at h
      rw [fderiv_comp_proj0 (fun y ↦ E t y), hs_sing, one_mul] at h
      simp only [eucOneEquiv_apply] at h
      rw [h, zero_sub]
  · rintro ⟨hvlasov, hampere, hgauss⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t x v; fin_cases s
      have h := hvlasov t (x 0) (v 0)
      change deriv (fun τ ↦ f τ (x 0) (v 0)) t +
          fderiv ℝ (fun y : Ed(1) ↦ f t (y 0) (v 0)) x v +
          fderiv ℝ (fun w : Ed(1) ↦ f t (x 0) (w 0)) v ((-1 / 1 : ℝ) • eucOneEquiv (E t (x 0))) = 0
      rw [fderiv_comp_proj0 (fun y ↦ f t y (v 0)), fderiv_comp_proj0 (fun w ↦ f t (x 0) w)]
      simp only [PiLp.smul_apply, eucOneEquiv_apply, smul_eq_mul]
      linarith
    · intro t x
      simp only [Fin.sum_univ_one, nonDimTotalCharge_apply, p, Matrix.cons_val_zero, neg_one_mul]
      rw [← speciesDensity_apply, speciesDensity_lift1DF]
      change fderiv ℝ (fun y : Ed(1) ↦ E t (y 0)) x (EuclideanSpace.single 0 1) = -va1DRho f t (x 0)
      rw [fderiv_comp_proj0 (fun y ↦ E t y), hs_sing, one_mul, hgauss t (x 0)]
      ring
    · intro t x; ext i; fin_cases i
      have h := hampere t (x 0)
      change (deriv (fun τ ↦ lift1DE E τ x) t) 0 +
          (nonDimTotalCurrent p (fun _ ↦ lift1DF f) t x) 0 = 0
      simp only [nonDimTotalCurrent_apply, Fin.sum_univ_one, p, Matrix.cons_val_zero, neg_one_smul,
        PiLp.neg_apply]
      rw [← speciesMomentum_apply, speciesMomentum_lift1DF_zero, deriv_lift1DE_zero]
      linarith

private lemma single1D_hasDerivAt_velIntegral {φ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hφ : Continuous φ) (hg : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2))
    {s₀ : ℝ} (hint : Integrable (fun v : ℝ ↦ φ v * g s₀ v))
    {δ : ℝ} (hδ : 0 < δ) {b : ℝ → ℝ} (hb : Integrable b)
    (hdom : ∀ s ∈ Metric.ball s₀ δ, ∀ v : ℝ, |φ v| * |deriv (fun s' ↦ g s' v) s| ≤ b v) :
    HasDerivAt (fun s ↦ ∫ v : ℝ, φ v * g s v)
      (∫ v : ℝ, φ v * deriv (fun s' ↦ g s' v) s₀) s₀ := by
  have hg_cont : ∀ s, Continuous fun v ↦ g s v := fun s ↦
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont_deriv : Continuous fun v ↦ φ v * deriv (fun s' ↦ g s' v) s₀ := by
    refine hφ.mul ?_
    have heq : (fun v ↦ deriv (fun s' ↦ g s' v) s₀) =
        fun v ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (s₀, v) (1, 0) := by
      ext v
      have hd : HasDerivAt (fun s' ↦ (s', v)) (1, (0 : ℝ)) s₀ :=
        (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ v)
      exact ((hg.differentiable one_ne_zero (s₀, v)).hasFDerivAt.comp_hasDerivAt s₀ hd).deriv
    rw [heq]
    exact ((hg.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s v ↦ φ v * g s v) (F' := fun s v ↦ φ v * deriv (fun s' ↦ g s' v) s)
    (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun s ↦ (hφ.mul (hg_cont s)).aestronglyMeasurable)
    hint hcont_deriv.aestronglyMeasurable
    (ae_of_all _ fun v s hs ↦ by rw [Real.norm_eq_abs, abs_mul]; exact hdom s hs v)
    hb (ae_of_all _ fun v s _ ↦ ((hg.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) s).hasDerivAt.const_mul (φ v))).2

private lemma single1D_integral_deriv_vel_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : Integrable g) (hg1 : Integrable (deriv g)) :
    ∫ v : ℝ, deriv g v = 0 := by
  have hdf : ∀ v : ℝ, (1 : ℝ) • fderiv ℝ g v 1 = deriv g v := fun v ↦ by simp
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℝ))
    (f := fun _ : ℝ ↦ (1 : ℝ)) (g := g) (v := (1 : ℝ)) (by simp)
    (hg1.congr (ae_of_all _ fun v ↦ (hdf v).symm)) (by simpa only [smul_eq_mul, one_mul] using hg0)
    (fun _ _ ↦ differentiableAt_const 1) (fun v _ ↦ hg.differentiable one_ne_zero v)
  simpa [hdf] using h

/-- **Local mass, momentum, and energy balances for 1D1V single-species Vlasov–Ampère**
with constant neutralizing ion background `(rho0, J0)`:
- `\partial_t \rho + \partial_x (\rho u) = 0`,
- `\partial_t (\rho u) + \partial_x (\int v^2 f\,dv - E^2 / 2) = -\rho_0 E`,
- `\partial_t (E^2 / 2 + \mathcal{E}) + \partial_x (\int (v^2 / 2) v f\,dv) = -J_0 E`.
-/
theorem singleSpeciesVA1D_local_conservation {rho0 J0 : ℝ} {E : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hva : IsSingleSpeciesVA1D rho0 J0 E f)
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (t x : ℝ) (hEt : DifferentiableAt ℝ (fun τ ↦ E τ x) t)
    (hEx : DifferentiableAt ℝ (fun y ↦ E t y) x)
    (hmom : Integrable (fun v : ℝ ↦ (1 + |v|) ^ 3 * |f t x v|))
    (hvderiv : Integrable (fun v : ℝ ↦ (1 + |v|) ^ 2 * |deriv (fun w ↦ f t x w) v|))
    (hdom_t : ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + |v|) ^ 2 * |deriv (fun τ' ↦ f τ' x v) τ| ≤ b v)
    (hdom_x : ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v, (1 + |v|) ^ 3 * |deriv (fun y' ↦ f t y' v) y| ≤ b v) :
    (deriv (fun τ ↦ va1DRho f τ x) t + deriv (fun y ↦ va1DRhoU f t y) x = 0) ∧
    (deriv (fun τ ↦ va1DRhoU f τ x) t +
      deriv (fun y ↦ va1DStress f t y - E t y ^ 2 / 2) x = -rho0 * E t x) ∧
    (deriv (fun τ ↦ E τ x ^ 2 / 2 + va1DEnergy f τ x) t +
      deriv (fun y ↦ va1DEnergyFlux f t y) x = -J0 * E t x) := by
  obtain ⟨δt, hδt, bt, hbt, hdomt⟩ := hdom_t
  obtain ⟨δx, hδx, bx, hbx, hdomx⟩ := hdom_x
  have hf_tx : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f q.1 x q.2) :=
    hf_cd.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hf_xy : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f t q.1 q.2) :=
    hf_cd.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hf_v : ContDiff ℝ 1 (fun w : ℝ ↦ f t x w) :=
    hf_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hfs_cont : Continuous (fun v : ℝ ↦ f t x v) := hf_v.continuous
  have h1_sq : ∀ v : ℝ, (1 : ℝ) ≤ (1 + |v|) ^ 2 := fun v ↦ by nlinarith [abs_nonneg v]
  have hv_sq : ∀ v : ℝ, |v| ≤ (1 + |v|) ^ 2 := fun v ↦ by nlinarith [abs_nonneg v]
  have hv2h_sq : ∀ v : ℝ, |v ^ 2 / 2| ≤ (1 + |v|) ^ 2 := fun v ↦ by
    rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg v, sq_abs v]
  have h1_cu : ∀ v : ℝ, (1 : ℝ) ≤ (1 + |v|) ^ 3 := fun v ↦ by
    have := abs_nonneg v; nlinarith [h1_sq v]
  have hv_cu : ∀ v : ℝ, |v| ≤ (1 + |v|) ^ 3 := fun v ↦ by
    have := abs_nonneg v; nlinarith [hv_sq v]
  have hv2_cu : ∀ v : ℝ, |v ^ 2| ≤ (1 + |v|) ^ 3 := fun v ↦ by
    rw [abs_of_nonneg (sq_nonneg v)]
    have := abs_nonneg v; nlinarith [sq_abs v]
  have hv2h_cu : ∀ v : ℝ, |v ^ 2 / 2| ≤ (1 + |v|) ^ 3 := fun v ↦ by
    rw [abs_of_nonneg (by positivity)]
    have := abs_nonneg v; nlinarith [sq_abs v]
  have hv3_cu : ∀ v : ℝ, |(v ^ 2 / 2) * v| ≤ (1 + |v|) ^ 3 := fun v ↦ by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := abs_nonneg v; nlinarith [sq_abs v]
  have mk_int : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ v, |φ v| ≤ (1 + |v|) ^ 3) →
      Integrable (fun v ↦ φ v * f t x v) := fun φ hφ hb ↦
    hmom.mono' (hφ.mul hfs_cont).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _))
  have hint_0 := mk_int (fun _ ↦ 1) continuous_const (fun v ↦ by simpa [abs_one] using h1_cu v)
  have hint_0' : Integrable (fun v : ℝ ↦ f t x v) volume := by
    simpa only [one_mul] using hint_0
  have hint_1 := mk_int (fun v : ℝ ↦ v) continuous_id' hv_cu
  have hint_2 := mk_int (· ^ 2) (continuous_pow 2) hv2_cu
  have hint_half2 := mk_int (· ^ 2 / 2) ((continuous_pow 2).div_const 2) hv2h_cu
  have hint_3 := mk_int (fun v ↦ (v ^ 2 / 2) * v)
    (((continuous_pow 2).div_const 2).mul continuous_id) hv3_cu
  have hdt_0 := single1D_hasDerivAt_velIntegral (φ := fun _ ↦ (1 : ℝ)) (g := fun τ v ↦ f τ x v)
    continuous_const hf_tx (s₀ := t) hint_0 hδt hbt fun τ hτ v ↦ by
      simpa using (mul_le_mul_of_nonneg_right (h1_sq v) (abs_nonneg _)).trans (hdomt τ hτ v)
  have hdx_1 := single1D_hasDerivAt_velIntegral (φ := fun v ↦ v) (g := fun y v ↦ f t y v)
    continuous_id' hf_xy (s₀ := x) hint_1 hδx hbx fun y hy v ↦
      (mul_le_mul_of_nonneg_right (hv_cu v) (abs_nonneg _)).trans (hdomx y hy v)
  have hdt_1 := single1D_hasDerivAt_velIntegral (φ := fun v ↦ v) (g := fun τ v ↦ f τ x v)
    continuous_id' hf_tx (s₀ := t) hint_1 hδt hbt fun τ hτ v ↦
      (mul_le_mul_of_nonneg_right (hv_sq v) (abs_nonneg _)).trans (hdomt τ hτ v)
  have hdx_2 := single1D_hasDerivAt_velIntegral (φ := fun v ↦ v ^ 2) (g := fun y v ↦ f t y v)
    (continuous_pow 2) hf_xy (s₀ := x) hint_2 hδx hbx fun y hy v ↦
      (mul_le_mul_of_nonneg_right (hv2_cu v) (abs_nonneg _)).trans (hdomx y hy v)
  have hdt_half2 := single1D_hasDerivAt_velIntegral (φ := fun v ↦ v ^ 2 / 2)
    (g := fun τ v ↦ f τ x v) ((continuous_pow 2).div_const 2) hf_tx (s₀ := t) hint_half2
    hδt hbt fun τ hτ v ↦
      (mul_le_mul_of_nonneg_right (hv2h_sq v) (abs_nonneg _)).trans (hdomt τ hτ v)
  have hdx_3 := single1D_hasDerivAt_velIntegral (φ := fun v ↦ (v ^ 2 / 2) * v)
    (g := fun y v ↦ f t y v) (((continuous_pow 2).div_const 2).mul continuous_id) hf_xy
    (s₀ := x) hint_3 hδx hbx fun y hy v ↦
      (mul_le_mul_of_nonneg_right (hv3_cu v) (abs_nonneg _)).trans (hdomx y hy v)
  have ht_cont : Continuous fun v ↦ deriv (fun τ' ↦ f τ' x v) t := by
    have heq : (fun v ↦ deriv (fun τ' ↦ f τ' x v) t) =
        fun v ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 x q.2) (t, v) (1, 0) := by
      ext v
      have hd : HasDerivAt (fun τ' ↦ (τ', v)) (1, (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
      exact ((hf_tx.differentiable one_ne_zero (t, v)).hasFDerivAt.comp_hasDerivAt t hd).deriv
    rw [heq]; exact ((hf_tx.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hx_cont : Continuous fun v ↦ deriv (fun y' ↦ f t y' v) x := by
    have heq : (fun v ↦ deriv (fun y' ↦ f t y' v) x) =
        fun v ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f t q.1 q.2) (x, v) (1, 0) := by
      ext v
      have hd : HasDerivAt (fun y' ↦ (y', v)) (1, (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x v)
      exact ((hf_xy.differentiable one_ne_zero (x, v)).hasFDerivAt.comp_hasDerivAt x hd).deriv
    rw [heq]; exact ((hf_xy.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hv_cont : Continuous fun v ↦ deriv (fun w ↦ f t x w) v := by
    have heq : (fun v ↦ deriv (fun w ↦ f t x w) v) =
        fun v ↦ fderiv ℝ (fun w ↦ f t x w) v 1 := by
      ext v
      simp
    rw [heq]; exact (hf_v.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have mk_t : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ v, |φ v| ≤ (1 + |v|) ^ 2) →
      Integrable (fun v ↦ φ v * deriv (fun τ' ↦ f τ' x v) t) := fun φ hφ hb ↦
    hbt.mono' (hφ.mul ht_cont).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)).trans
        (hdomt t (Metric.mem_ball_self hδt) v))
  have mk_x : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ v, |φ v| ≤ (1 + |v|) ^ 3) →
      Integrable (fun v ↦ φ v * deriv (fun y' ↦ f t y' v) x) := fun φ hφ hb ↦
    hbx.mono' (hφ.mul hx_cont).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)).trans
        (hdomx x (Metric.mem_ball_self hδx) v))
  have mk_v : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ v, |φ v| ≤ (1 + |v|) ^ 2) →
      Integrable (fun v ↦ φ v * deriv (fun w ↦ f t x w) v) := fun φ hφ hb ↦
    hvderiv.mono' (hφ.mul hv_cont).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _))
  have hint_t0 := mk_t (fun _ ↦ 1) continuous_const (fun v ↦ by simpa [abs_one] using h1_sq v)
  have hint_t0' : Integrable (fun v : ℝ ↦ deriv (fun τ' ↦ f τ' x v) t) volume := by
    simpa only [one_mul] using hint_t0
  have hint_x1 := mk_x (fun v : ℝ ↦ v) continuous_id' hv_cu
  have hint_t1 := mk_t (fun v : ℝ ↦ v) continuous_id' hv_sq
  have hint_x2 := mk_x (· ^ 2) (continuous_pow 2) hv2_cu
  have hint_t2 := mk_t (· ^ 2 / 2) ((continuous_pow 2).div_const 2) hv2h_sq
  have hint_x3 := mk_x (fun v ↦ (v ^ 2 / 2) * v)
    (((continuous_pow 2).div_const 2).mul continuous_id) hv3_cu
  have hint_v0 := mk_v (fun _ ↦ 1) continuous_const (fun v ↦ by simpa [abs_one] using h1_sq v)
  have hint_v1 := mk_v (fun v : ℝ ↦ v) continuous_id' hv_sq
  have hint_v2 := mk_v (· ^ 2 / 2) ((continuous_pow 2).div_const 2) hv2h_sq
  have h0_vel : ∫ v : ℝ, deriv (fun w ↦ f t x w) v = 0 :=
    single1D_integral_deriv_vel_eq_zero hf_v hint_0' (by simpa only [one_mul] using hint_v0)
  have h1_vel : ∫ v : ℝ, v * deriv (fun w ↦ f t x w) v = -va1DRho f t x := by
    have hderiv_id : ∀ v : ℝ, deriv (fun w ↦ w * f t x w) v =
        f t x v + v * deriv (fun w ↦ f t x w) v := fun v ↦ by
      have h2 : HasDerivAt (fun w ↦ w * f t x w)
          (1 * f t x v + v * deriv (fun w ↦ f t x w) v) v :=
        (hasDerivAt_id' v).mul (hf_v.differentiable one_ne_zero v).hasDerivAt
      rw [h2.deriv]; ring
    have hint_d1 : Integrable (fun v ↦ deriv (fun w ↦ w * f t x w) v) volume := by
      simp_rw [hderiv_id]
      exact hint_0'.add hint_v1
    have h0 := single1D_integral_deriv_vel_eq_zero (contDiff_id.mul hf_v) hint_1 hint_d1
    have h0' : (∫ v : ℝ, f t x v + v * deriv (fun w ↦ f t x w) v) = 0 :=
      (integral_congr_ae (ae_of_all _ fun v ↦ (hderiv_id v).symm)).trans h0
    rw [integral_add hint_0' hint_v1] at h0'
    rw [va1DRho_apply]; linarith
  have h2_vel : ∫ v : ℝ, (v ^ 2 / 2) * deriv (fun w ↦ f t x w) v = -va1DRhoU f t x := by
    have hderiv_id : ∀ v : ℝ, deriv (fun w ↦ (w ^ 2 / 2) * f t x w) v =
        v * f t x v + (v ^ 2 / 2) * deriv (fun w ↦ f t x w) v := fun v ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) v v := by
        simpa using (hasDerivAt_pow 2 v).div_const 2
      exact (h1.mul (hf_v.differentiable one_ne_zero v).hasDerivAt).deriv
    have hint_d2 : Integrable (fun v ↦ deriv (fun w ↦ (w ^ 2 / 2) * f t x w) v) volume := by
      simp_rw [hderiv_id]
      exact hint_1.add hint_v2
    have h0 := single1D_integral_deriv_vel_eq_zero
      (((contDiff_id.pow 2).div_const 2).mul hf_v) hint_half2 hint_d2
    have h0' : (∫ v : ℝ, v * f t x v + (v ^ 2 / 2) * deriv (fun w ↦ f t x w) v) = 0 :=
      (integral_congr_ae (ae_of_all _ fun v ↦ (hderiv_id v).symm)).trans h0
    rw [integral_add hint_1 hint_v2] at h0'
    rw [va1DRhoU_apply]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hm1 : deriv (fun τ ↦ va1DRho f τ x) t = ∫ v : ℝ, deriv (fun τ' ↦ f τ' x v) t := by
      simpa [va1DRho_def] using hdt_0.deriv
    have hm2 : deriv (fun y ↦ va1DRhoU f t y) x = ∫ v : ℝ, v * deriv (fun y' ↦ f t y' v) x := by
      simpa [va1DRhoU_def] using hdx_1.deriv
    rw [hm1, hm2, ← integral_add hint_t0' hint_x1]
    have hpde : (fun v : ℝ ↦ deriv (fun τ' ↦ f τ' x v) t + v * deriv (fun y' ↦ f t y' v) x) =
        fun v ↦ E t x * deriv (fun w ↦ f t x w) v := funext fun v ↦ by linarith [hva.1 t x v]
    rw [hpde, integral_const_mul, h0_vel, mul_zero]
  · have hm1 : deriv (fun τ ↦ va1DRhoU f τ x) t = ∫ v : ℝ, v * deriv (fun τ' ↦ f τ' x v) t := by
      simpa [va1DRhoU_def] using hdt_1.deriv
    have hm2 : deriv (fun y ↦ va1DStress f t y) x =
        ∫ v : ℝ, v ^ 2 * deriv (fun y' ↦ f t y' v) x := by
      simpa [va1DStress_def] using hdx_2.deriv
    have hE2 : HasDerivAt (fun y ↦ E t y ^ 2 / 2) (E t x * deriv (fun y ↦ E t y) x) x :=
      ((hEx.hasDerivAt.pow 2).div_const 2).congr_deriv (by ring)
    have hpre : deriv (fun τ ↦ va1DRhoU f τ x) t + deriv (fun y ↦ va1DStress f t y) x =
        -E t x * va1DRho f t x := by
      rw [hm1, hm2, ← integral_add hint_t1 hint_x2]
      have hpde : (fun v : ℝ ↦ v * deriv (fun τ' ↦ f τ' x v) t +
            v ^ 2 * deriv (fun y' ↦ f t y' v) x) =
          fun v ↦ E t x * (v * deriv (fun w ↦ f t x w) v) :=
        funext fun v ↦ by linear_combination v * hva.1 t x v
      rw [hpde, integral_const_mul, h1_vel]; ring
    have hdx_2_d : DifferentiableAt ℝ (va1DStress f t) x := hdx_2.differentiableAt
    rw [deriv_fun_sub hdx_2_d hE2.differentiableAt, hE2.deriv, hva.2.2 t x]
    linarith
  · have hm1 : deriv (fun τ ↦ va1DEnergy f τ x) t =
        ∫ v : ℝ, (v ^ 2 / 2) * deriv (fun τ' ↦ f τ' x v) t := by
      simpa [va1DEnergy_def] using hdt_half2.deriv
    have hm2 : deriv (fun y ↦ va1DEnergyFlux f t y) x =
        ∫ v : ℝ, (v ^ 2 / 2) * v * deriv (fun y' ↦ f t y' v) x := by
      simpa [va1DEnergyFlux_def] using hdx_3.deriv
    have hE2t : HasDerivAt (fun τ ↦ E τ x ^ 2 / 2) (E t x * deriv (fun τ ↦ E τ x) t) t :=
      ((hEt.hasDerivAt.pow 2).div_const 2).congr_deriv (by ring)
    have hpre : deriv (fun τ ↦ va1DEnergy f τ x) t + deriv (fun y ↦ va1DEnergyFlux f t y) x =
        -E t x * va1DRhoU f t x := by
      rw [hm1, hm2, ← integral_add hint_t2 hint_x3]
      have hpde : (fun v : ℝ ↦ (v ^ 2 / 2) * deriv (fun τ' ↦ f τ' x v) t +
            (v ^ 2 / 2) * v * deriv (fun y' ↦ f t y' v) x) =
          fun v ↦ E t x * ((v ^ 2 / 2) * deriv (fun w ↦ f t x w) v) :=
        funext fun v ↦ by linear_combination (v ^ 2 / 2) * hva.1 t x v
      rw [hpde, integral_const_mul, h2_vel]; ring
    have hEt_val : deriv (fun τ ↦ E τ x) t = va1DRhoU f t x - J0 := by linarith [hva.2.1 t x]
    have hdt_2_d : DifferentiableAt ℝ (fun τ ↦ va1DEnergy f τ x) t := hdt_half2.differentiableAt
    rw [deriv_fun_add hE2t.differentiableAt hdt_2_d, hE2t.deriv, hEt_val]
    linarith

private lemma hasDerivAt_intervalIntegral_of_C1 {a b t : ℝ} (hab : a ≤ b)
    (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2))
    {rhs : ℝ} (hrhs : ∫ x in a..b, deriv (fun τ ↦ u τ x) t = rhs) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, u τ x) rhs t := by
  have hdt_eq : ∀ τ x, deriv (fun τ' ↦ u τ' x) τ =
      fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, x) (1, 0) := fun τ x ↦ by
    have hd : HasDerivAt (fun τ' ↦ (τ', x)) (1, (0 : ℝ)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
    exact ((hu.differentiable one_ne_zero (τ, x)).hasFDerivAt.comp_hasDerivAt τ hd).deriv
  have hdt_cont : Continuous fun q : ℝ × ℝ ↦ deriv (fun τ' ↦ u τ' q.2) q.1 := by
    simp_rw [hdt_eq]; exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ q ∈ Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc a b,
      ‖deriv (fun τ' ↦ u τ' q.2) q.1‖ ≤ C :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hdt_cont.continuousOn
  have hbound : ∀ᵐ x ∂volume, x ∈ Ι a b → ∀ τ ∈ Metric.ball t 1,
      ‖deriv (fun τ' ↦ u τ' x) τ‖ ≤ C :=
    ae_of_all _ fun x hx τ hτ ↦ by
      rw [Set.uIoc_of_le hab] at hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
      exact hC (τ, x) ⟨⟨by linarith, by linarith⟩, Set.Ioc_subset_Icc_self hx⟩
  have hdiff_ae : ∀ᵐ x ∂volume, x ∈ Ι a b → ∀ τ ∈ Metric.ball t 1,
      HasDerivAt (fun τ' ↦ u τ' x) (deriv (fun τ' ↦ u τ' x) τ) τ :=
    ae_of_all _ fun x _ τ _ ↦ ((hu.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const x)) τ).hasDerivAt
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (F := u) (F' := fun τ x ↦ deriv (fun τ' ↦ u τ' x) τ)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun τ ↦
      (hu.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    hbound intervalIntegrable_const hdiff_ae).2
  rwa [hrhs] at hd

/-- **Periodic background `(rho0, J0)` guarantees periodic initial field and zero net field**:
1. With `\rho_0 = (xMax - xMin)^{-1} \int_{xMin}^{xMax} \rho(0, x)\,dx`, Gauss's law gives
   `E(0, xMax) = E(0, xMin)`.
2. With `J_0 = (xMax - xMin)^{-1} \int_{xMin}^{xMax} (\rho u)(0, x)\,dx`, `0 ≤ \rho_0`, zero
   initial net field `\int_{xMin}^{xMax} E(0, x)\,dx = 0`, `C¹` solution `(E, f)` to
   `IsSingleSpeciesVA1D rho0 J0`, and periodic momentum-flux stress boundary condition on
   `[xMin, xMax]`, the net electric field vanishes for all time `t` and total momentum stays
   invariant. -/
theorem singleSpeciesVA1D_periodic_field_and_net_zero {rho0 J0 xMin xMax : ℝ} (hx : xMin < xMax)
    {E : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hva : IsSingleSpeciesVA1D rho0 J0 E f)
    (hE_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ E q.1 q.2))
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hrhoU_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ va1DRhoU f q.1 q.2))
    (hstress_cd : ∀ τ, ContDiff ℝ 1 (fun y : ℝ ↦ va1DStress f τ y - E τ y ^ 2 / 2))
    (hmom : ∀ τ, ∀ x ∈ Set.Icc xMin xMax, Integrable (fun v : ℝ ↦ (1 + |v|) ^ 3 * |f τ x v|))
    (hvderiv : ∀ τ, ∀ x ∈ Set.Icc xMin xMax,
      Integrable (fun v : ℝ ↦ (1 + |v|) ^ 2 * |deriv (fun w ↦ f τ x w) v|))
    (hdom_t : ∀ τ, ∀ x ∈ Set.Icc xMin xMax, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ τ' ∈ Metric.ball τ δ, ∀ v, (1 + |v|) ^ 2 * |deriv (fun r ↦ f r x v) τ'| ≤ b v)
    (hdom_x : ∀ τ, ∀ x ∈ Set.Icc xMin xMax, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v, (1 + |v|) ^ 3 * |deriv (fun y' ↦ f τ y' v) y| ≤ b v)
    (hbc_stress : ∀ τ,
      va1DStress f τ xMax - E τ xMax ^ 2 / 2 = va1DStress f τ xMin - E τ xMin ^ 2 / 2)
    (hrho0 : rho0 = (xMax - xMin)⁻¹ * ∫ x in xMin..xMax, va1DRho f 0 x)
    (hJ0 : J0 = (xMax - xMin)⁻¹ * ∫ x in xMin..xMax, va1DRhoU f 0 x)
    (hrho0_nn : 0 ≤ rho0)
    (hE0_mean : ∫ x in xMin..xMax, E 0 x = 0) (t : ℝ) :
    (E 0 xMax = E 0 xMin) ∧
    (∫ x in xMin..xMax, E t x = 0) ∧
    (∫ x in xMin..xMax, va1DRhoU f t x = ∫ x in xMin..xMax, va1DRhoU f 0 x) := by
  have hL : xMax - xMin ≠ 0 := (sub_pos.mpr hx).ne'
  have hE_x_cd : ∀ τ, ContDiff ℝ 1 (fun y : ℝ ↦ E τ y) := fun τ ↦
    hE_cd.comp (contDiff_const.prodMk contDiff_id)
  have deriv_cont : ∀ {F : ℝ → ℝ}, ContDiff ℝ 1 F → Continuous fun x ↦ deriv F x :=
    fun {F} hF ↦ by
      have heq : (fun x ↦ deriv F x) = fun x ↦ fderiv ℝ F x 1 := funext fun _ ↦ by simp
      rw [heq]; exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgauss0 : ∀ x ∈ Set.Icc xMin xMax, HasDerivAt (fun y ↦ E 0 y) (rho0 - va1DRho f 0 x) x :=
    fun x _ ↦ by
      simpa only [hva.2.2 0 x] using ((hE_x_cd 0).differentiable one_ne_zero x).hasDerivAt
  have hgauss0_int : IntervalIntegrable (fun x ↦ rho0 - va1DRho f 0 x) volume xMin xMax := by
    have heq : (fun x ↦ rho0 - va1DRho f 0 x) = fun x ↦ deriv (fun y ↦ E 0 y) x :=
      funext fun x ↦ (hva.2.2 0 x).symm
    rw [heq]; exact (deriv_cont (hE_x_cd 0)).intervalIntegrable xMin xMax
  have hE_per : E 0 xMax = E 0 xMin := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hxI ↦ hgauss0 x (by rwa [Set.uIcc_of_le hx.le] at hxI)) hgauss0_int
    have hrho_int : IntervalIntegrable (fun x ↦ va1DRho f 0 x) volume xMin xMax := by
      have hsub := (intervalIntegrable_const (μ := volume) (a := xMin) (b := xMax) (c := rho0)).sub
        hgauss0_int
      simpa using hsub
    have hzero : ∫ x in xMin..xMax, (rho0 - va1DRho f 0 x) = 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hrho_int,
        intervalIntegral.integral_const, smul_eq_mul, hrho0]
      field_simp [hL]; ring
    rw [hzero] at hftc; linarith
  let ME : ℝ → ℝ := fun τ ↦ ∫ x in xMin..xMax, E τ x
  let MP : ℝ → ℝ := fun τ ↦ ∫ x in xMin..xMax, va1DRhoU f τ x
  let V : ℝ → ℝ := fun τ ↦ rho0 * ME τ ^ 2 + (MP τ - (xMax - xMin) * J0) ^ 2
  have hME_deriv : ∀ τ : ℝ, HasDerivAt ME
      ((∫ x in xMin..xMax, va1DRhoU f τ x) - (xMax - xMin) * J0) τ := fun τ ↦ by
    refine hasDerivAt_intervalIntegral_of_C1 hx.le E hE_cd ?_
    have heq : (fun x ↦ deriv (fun r ↦ E r x) τ) = fun x ↦ va1DRhoU f τ x - J0 :=
      funext fun x ↦ by linarith [hva.2.1 τ x]
    have hir : IntervalIntegrable (fun x ↦ va1DRhoU f τ x) volume xMin xMax :=
      (hrhoU_cd.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        xMin xMax
    rw [heq, intervalIntegral.integral_sub hir intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hMP_deriv : ∀ τ : ℝ, HasDerivAt MP (-rho0 * ME τ) τ := fun τ ↦ by
    refine hasDerivAt_intervalIntegral_of_C1 hx.le (va1DRhoU f) hrhoU_cd ?_
    have hEt : ∀ x, DifferentiableAt ℝ (fun r ↦ E r x) τ := fun x ↦
      (hE_cd.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const x)) τ
    have hEx : ∀ x, DifferentiableAt ℝ (fun y ↦ E τ y) x := fun x ↦
      (hE_cd.differentiable one_ne_zero).comp ((differentiable_const τ).prodMk differentiable_id) x
    have heq : ∫ x in xMin..xMax, deriv (fun r ↦ va1DRhoU f r x) τ =
        ∫ x in xMin..xMax, (-rho0 * E τ x - deriv (fun y ↦ va1DStress f τ y - E τ y ^ 2 / 2) x) :=
      intervalIntegral.integral_congr fun x hxI ↦ by
        rw [Set.uIcc_of_le hx.le] at hxI
        have hloc := (singleSpeciesVA1D_local_conservation hva hf_cd τ x (hEt x) (hEx x)
          (hmom τ x hxI) (hvderiv τ x hxI) (hdom_t τ x hxI) (hdom_x τ x hxI)).2.1
        linarith
    have hi1 : IntervalIntegrable (fun x ↦ -rho0 * E τ x) volume xMin xMax :=
      (continuous_const.mul (hE_cd.continuous.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable xMin xMax
    have hflux0 : ∫ x in xMin..xMax, deriv (fun y ↦ va1DStress f τ y - E τ y ^ 2 / 2) x = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hstress_cd τ).differentiable one_ne_zero x).hasDerivAt)
        ((deriv_cont (hstress_cd τ)).intervalIntegrable xMin xMax)
      rw [hftc, hbc_stress τ, sub_self]
    rw [heq,
      intervalIntegral.integral_sub hi1 ((deriv_cont (hstress_cd τ)).intervalIntegrable xMin xMax),
      intervalIntegral.integral_const_mul, hflux0, sub_zero]
  have hV_deriv : ∀ τ : ℝ, HasDerivAt V 0 τ := fun τ ↦ by
    have h1 := ((hME_deriv τ).pow 2).const_mul rho0
    have h2 := ((hMP_deriv τ).sub_const ((xMax - xMin) * J0)).pow 2
    exact (h1.add h2).congr_deriv (by ring)
  have hV_eq : ∀ τ : ℝ, V τ = V 0 := fun τ ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hV_deriv r).differentiableAt)
      (fun r ↦ (hV_deriv r).deriv) τ 0
  have hMP0 : MP 0 = (xMax - xMin) * J0 := by
    dsimp [MP]; rw [hJ0, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]; rfl
  have hV0 : V 0 = 0 := by
    dsimp [V]; rw [show ME 0 = 0 from hE0_mean, hMP0]; ring
  have hMP_eq_const : ∀ τ : ℝ, MP τ = (xMax - xMin) * J0 := fun τ ↦ by
    have hVτ : V τ = 0 := (hV_eq τ).trans hV0
    have hterm1 : 0 ≤ rho0 * ME τ ^ 2 := mul_nonneg hrho0_nn (sq_nonneg _)
    have hsq0 : (MP τ - (xMax - xMin) * J0) ^ 2 = 0 := by
      dsimp [V] at hVτ
      linarith [sq_nonneg (MP τ - (xMax - xMin) * J0)]
    linarith [sq_eq_zero_iff.mp hsq0]
  have hME_eq : ME t = 0 := by
    rcases eq_or_lt_of_le hrho0_nn with rfl | hpos
    · have hconst_ME : ME t = ME 0 := is_const_of_deriv_eq_zero
        (fun τ ↦ (hME_deriv τ).differentiableAt)
        (fun τ ↦ by
          have hd := (hME_deriv τ).deriv
          have hMPτ := hMP_eq_const τ
          dsimp [MP] at hMPτ
          change deriv ME τ = (∫ x in xMin..xMax, va1DRhoU f τ x) - (xMax - xMin) * J0 at hd
          simp only [va1DRhoU_def] at hd
          rw [hd, hMPτ, sub_self])
        t 0
      exact hconst_ME.trans hE0_mean
    · have hVt : V t = 0 := (hV_eq t).trans hV0
      have hsq0 : rho0 * ME t ^ 2 = 0 := by
        dsimp [V] at hVt
        linarith [sq_nonneg (MP t - (xMax - xMin) * J0),
          mul_nonneg hrho0_nn (sq_nonneg (ME t))]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hpos.ne')
  exact ⟨hE_per, hME_eq, (hMP_eq_const t).trans hMP0.symm⟩

/-- Global conservation of mass, momentum, and total energy for the 1D1V single-species
Vlasov–Ampère system on `[xMin, xMax]` under periodic (zero-net-flux) spatial boundary conditions
and zero net electric field `\int E(t, x)\,dx = 0`. -/
theorem singleSpeciesVA1D_global_conservation {rho0 J0 xMin xMax t : ℝ} (hab : xMin ≤ xMax)
    {E : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hva : IsSingleSpeciesVA1D rho0 J0 E f)
    (hf_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hmom : ∀ x ∈ Set.Icc xMin xMax, Integrable (fun v : ℝ ↦ (1 + |v|) ^ 3 * |f t x v|))
    (hvderiv : ∀ x ∈ Set.Icc xMin xMax,
      Integrable (fun v : ℝ ↦ (1 + |v|) ^ 2 * |deriv (fun w ↦ f t x w) v|))
    (hdom_t : ∀ x ∈ Set.Icc xMin xMax, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + |v|) ^ 2 * |deriv (fun τ' ↦ f τ' x v) τ| ≤ b v)
    (hdom_x : ∀ x ∈ Set.Icc xMin xMax, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v, (1 + |v|) ^ 3 * |deriv (fun y' ↦ f t y' v) y| ≤ b v)
    (hrho_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ va1DRho f q.1 q.2))
    (hrhoU_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ va1DRhoU f q.1 q.2))
    (hE_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ E q.1 q.2))
    (hEkin_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ va1DEnergy f q.1 q.2))
    (hstress_cd : ContDiff ℝ 1 (fun y : ℝ ↦ va1DStress f t y - E t y ^ 2 / 2))
    (hflux_cd : ContDiff ℝ 1 (fun y : ℝ ↦ va1DEnergyFlux f t y))
    (hbc_rhou : va1DRhoU f t xMax = va1DRhoU f t xMin)
    (hbc_stress : va1DStress f t xMax - E t xMax ^ 2 / 2 = va1DStress f t xMin - E t xMin ^ 2 / 2)
    (hbc_flux : va1DEnergyFlux f t xMax = va1DEnergyFlux f t xMin)
    (hE_net : rho0 = 0 ∧ J0 = 0 ∨ ∫ x in xMin..xMax, E t x = 0) :
    HasDerivAt (fun τ ↦ ∫ x in xMin..xMax, va1DRho f τ x) 0 t ∧
    HasDerivAt (fun τ ↦ ∫ x in xMin..xMax, va1DRhoU f τ x) 0 t ∧
    HasDerivAt (fun τ ↦ ∫ x in xMin..xMax, E τ x ^ 2 / 2 + va1DEnergy f τ x) 0 t := by
  have deriv_cont : ∀ {F : ℝ → ℝ}, ContDiff ℝ 1 F → Continuous fun x ↦ deriv F x :=
    fun {F} hF ↦ by
      have heq : (fun x ↦ deriv F x) = fun x ↦ fderiv ℝ F x 1 := funext fun x ↦ by simp
      rw [heq]; exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hflux_int : ∀ {F : ℝ → ℝ}, ContDiff ℝ 1 F → F xMax = F xMin →
      ∫ x in xMin..xMax, deriv F x = 0 := fun {F} hF hbc ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hF.differentiable one_ne_zero x).hasDerivAt)
      ((deriv_cont hF).intervalIntegrable xMin xMax)
    rw [hftc, hbc, sub_self]
  have hEt : ∀ x, DifferentiableAt ℝ (fun τ ↦ E τ x) t := fun x ↦
    (hE_cd.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const x)) t
  have hEx : ∀ x, DifferentiableAt ℝ (fun y ↦ E t y) x := fun x ↦
    (hE_cd.differentiable one_ne_zero).comp ((differentiable_const t).prodMk differentiable_id) x
  have hloc : ∀ x ∈ Set.Icc xMin xMax, _ := fun x hx ↦
    singleSpeciesVA1D_local_conservation hva hf_cd t x (hEt x) (hEx x)
      (hmom x hx) (hvderiv x hx) (hdom_t x hx) (hdom_x x hx)
  refine ⟨?_, ?_, ?_⟩
  · refine hasDerivAt_intervalIntegral_of_C1 hab (va1DRho f) hrho_cd ?_
    have heq : ∫ x in xMin..xMax, deriv (fun τ ↦ va1DRho f τ x) t =
        ∫ x in xMin..xMax, -(deriv (fun y ↦ va1DRhoU f t y) x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx; linarith [(hloc x hx).1]
    have hcrhou : ContDiff ℝ 1 (fun y : ℝ ↦ va1DRhoU f t y) :=
      hrhoU_cd.comp (contDiff_const.prodMk contDiff_id)
    rw [heq, intervalIntegral.integral_neg, hflux_int hcrhou hbc_rhou, neg_zero]
  · refine hasDerivAt_intervalIntegral_of_C1 hab (va1DRhoU f) hrhoU_cd ?_
    have heq : ∫ x in xMin..xMax, deriv (fun τ ↦ va1DRhoU f τ x) t =
        ∫ x in xMin..xMax, (-rho0 * E t x - deriv (fun y ↦ va1DStress f t y - E t y ^ 2 / 2) x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx; linarith [(hloc x hx).2.1]
    have hi1 : IntervalIntegrable (fun x ↦ -rho0 * E t x) volume xMin xMax :=
      (continuous_const.mul (hE_cd.continuous.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable xMin xMax
    rw [heq,
      intervalIntegral.integral_sub hi1 ((deriv_cont hstress_cd).intervalIntegrable xMin xMax),
      intervalIntegral.integral_const_mul, hflux_int hstress_cd hbc_stress, sub_zero]
    rcases hE_net with ⟨h0, _⟩ | hnet
    · simp [h0]
    · rw [hnet, mul_zero]
  · refine hasDerivAt_intervalIntegral_of_C1 hab
        (fun τ x ↦ E τ x ^ 2 / 2 + va1DEnergy f τ x) (((hE_cd.pow 2).div_const 2).add hEkin_cd) ?_
    have heq : ∫ x in xMin..xMax, deriv (fun τ ↦ E τ x ^ 2 / 2 + va1DEnergy f τ x) t =
        ∫ x in xMin..xMax, (-J0 * E t x - deriv (fun y ↦ va1DEnergyFlux f t y) x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx; linarith [(hloc x hx).2.2]
    have hi1 : IntervalIntegrable (fun x ↦ -J0 * E t x) volume xMin xMax :=
      (continuous_const.mul (hE_cd.continuous.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable xMin xMax
    rw [heq, intervalIntegral.integral_sub hi1 ((deriv_cont hflux_cd).intervalIntegrable xMin xMax),
      intervalIntegral.integral_const_mul, hflux_int hflux_cd hbc_flux, sub_zero]
    rcases hE_net with ⟨_, h0⟩ | hnet
    · simp [h0]
    · rw [hnet, mul_zero]

end SingleSpeciesVA1D

/-! ### 3. Section 2.3: 1D1V Two-Species Vlasov–Ampère System -/

section TwoSpeciesVA1D

/-- 1D1V two-species Vlasov–Ampère PDE system for charges `q : Fin 2 → ℝ` and masses
`m : Fin 2 → ℝ`. -/
def IsTwoSpeciesVA1D (q m : Fin 2 → ℝ) (E : ℝ → ℝ → ℝ)
    (f : Fin 2 → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ s t x v,
    deriv (fun τ ↦ f s τ x v) t + v * deriv (fun y ↦ f s t y v) x +
      (q s / m s) * E t x * deriv (fun w ↦ f s t x w) v = 0) ∧
  (∀ t x, deriv (fun τ ↦ E τ x) t + ∑ s : Fin 2, q s * va1DRhoU (f s) t x = 0) ∧
  (∀ t x, deriv (fun y ↦ E t y) x = ∑ s : Fin 2, q s * va1DRho (f s) t x)

@[simp, grind =]
theorem isTwoSpeciesVA1D_iff (q m : Fin 2 → ℝ) (E : ℝ → ℝ → ℝ) (f : Fin 2 → ℝ → ℝ → ℝ → ℝ) :
    IsTwoSpeciesVA1D q m E f ↔
      (∀ s t x v,
        deriv (fun τ ↦ f s τ x v) t + v * deriv (fun y ↦ f s t y v) x +
          (q s / m s) * E t x * deriv (fun w ↦ f s t x w) v = 0) ∧
      (∀ t x, deriv (fun τ ↦ E τ x) t + ∑ s : Fin 2, q s * va1DRhoU (f s) t x = 0) ∧
      (∀ t x, deriv (fun y ↦ E t y) x = ∑ s : Fin 2, q s * va1DRho (f s) t x) :=
  Iff.rfl

/-- Equivalence between `IsTwoSpeciesVA1D` and the `S = 2, d = 1` specialization of
`IsNonDimVlasovAmpere`. -/
theorem isNonDimVlasovAmpere_iff_isTwoSpeciesVA1D {q m : Fin 2 → ℝ} (hm : ∀ s, 0 < m s)
    (E : ℝ → ℝ → ℝ) (f : Fin 2 → ℝ → ℝ → ℝ → ℝ) :
    IsNonDimVlasovAmpere ⟨m, q, hm⟩ (lift1DE E) (fun s ↦ lift1DF (f s)) ↔
      IsTwoSpeciesVA1D q m E f := by
  rw [isNonDimVlasovAmpere_iff, isTwoSpeciesVA1D_iff]
  let L0 : Ed(1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  have hs_sing : ∀ j : Fin 1, (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := fun j ↦ by
    fin_cases j; exact hs0
  have hsum_mom : ∀ t (x : Ed(1)),
      (∑ s : Fin 2, q s • ∫ v : Ed(1), lift1DF (f s) t x v • v) 0 =
        ∑ s : Fin 2, q s * va1DRhoU (f s) t (x 0) := fun t x ↦ by
    change L0 (∑ s : Fin 2, q s • ∫ v : Ed(1), lift1DF (f s) t x v • v) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change q s * (speciesMomentum (lift1DF (f s)) t x) 0 = _
    rw [speciesMomentum_lift1DF_zero]
  have hsum_rho : ∀ t (x : Ed(1)),
      (∑ s : Fin 2, q s * ∫ v : Ed(1), lift1DF (f s) t x v) =
        ∑ s : Fin 2, q s * va1DRho (f s) t (x 0) := fun t x ↦
    Finset.sum_congr rfl fun s _ ↦ by rw [← speciesDensity_apply, speciesDensity_lift1DF]
  constructor
  · rintro ⟨hvlasov, hgauss, hampere⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t x v
      have h := hvlasov s t (eucOneEquiv x) (eucOneEquiv v)
      change deriv (fun τ ↦ f s τ x v) t +
          fderiv ℝ (fun y : Ed(1) ↦ f s t (y 0) v) (eucOneEquiv x) (eucOneEquiv v) +
          fderiv ℝ (fun w : Ed(1) ↦ f s t x (w 0)) (eucOneEquiv v)
            ((q s / m s) • eucOneEquiv (E t x)) = 0 at h
      rw [fderiv_comp_proj0 (fun y ↦ f s t y v), fderiv_comp_proj0 (fun w ↦ f s t x w)] at h
      simpa only [eucOneEquiv_apply, PiLp.smul_apply, smul_eq_mul] using h
    · intro t x
      have h0 := congrArg (fun z : Ed(1) ↦ z 0) (hampere t (eucOneEquiv x))
      simp only [PiLp.add_apply, PiLp.zero_apply, nonDimTotalCurrent_apply] at h0
      rw [deriv_lift1DE_zero, hsum_mom] at h0
      exact h0
    · intro t x
      have h := hgauss t (eucOneEquiv x)
      simp only [Fin.sum_univ_one, nonDimTotalCharge_apply] at h
      rw [hsum_rho] at h
      change fderiv ℝ (fun y : Ed(1) ↦ E t (y 0)) (eucOneEquiv x) (EuclideanSpace.single 0 1) =
          ∑ s : Fin 2, q s * va1DRho (f s) t x at h
      rw [fderiv_comp_proj0 (fun y ↦ E t y), hs_sing, one_mul] at h
      simpa only [eucOneEquiv_apply] using h
  · rintro ⟨hvlasov, hampere, hgauss⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t x v
      have h := hvlasov s t (x 0) (v 0)
      change deriv (fun τ ↦ f s τ (x 0) (v 0)) t +
          fderiv ℝ (fun y : Ed(1) ↦ f s t (y 0) (v 0)) x v +
          fderiv ℝ (fun w : Ed(1) ↦ f s t (x 0) (w 0)) v ((q s / m s) • eucOneEquiv (E t (x 0))) = 0
      rw [fderiv_comp_proj0 (fun y ↦ f s t y (v 0)), fderiv_comp_proj0 (fun w ↦ f s t (x 0) w)]
      simpa only [PiLp.smul_apply, eucOneEquiv_apply, smul_eq_mul] using h
    · intro t x
      simp only [Fin.sum_univ_one, nonDimTotalCharge_apply]
      rw [hsum_rho]
      change fderiv ℝ (fun y : Ed(1) ↦ E t (y 0)) x (EuclideanSpace.single 0 1) = _
      rw [fderiv_comp_proj0 (fun y ↦ E t y), hs_sing, one_mul]
      exact hgauss t (x 0)
    · intro t x; ext i; fin_cases i
      change (deriv (fun τ ↦ lift1DE E τ x) t) 0 +
          (nonDimTotalCurrent ⟨m, q, hm⟩ (fun s ↦ lift1DF (f s)) t x) 0 = 0
      rw [nonDimTotalCurrent_apply, deriv_lift1DE_zero, hsum_mom]
      exact hampere t (x 0)

/-- Global conservation of total mass, total momentum, and total energy for the 1D1V two-species
Vlasov–Ampère system on `[xMin, xMax]`, proved by specializing `multid_global_conservation` to
`S = 2, d = 1`. -/
theorem twoSpeciesVA1D_global_conservation {q m : Fin 2 → ℝ} (hm : ∀ s, 0 < m s)
    {xMin xMax t : ℝ} (hab : xMin ≤ xMax)
    {E : ℝ → ℝ → ℝ} {f : Fin 2 → ℝ → ℝ → ℝ → ℝ}
    (hva : IsTwoSpeciesVA1D q m E f)
    (hf_cd : ∀ s, ContDiff ℝ 1 (fun q' : ℝ × ℝ × ℝ ↦ f s q'.1 q'.2.1 q'.2.2))
    (hmom : ∀ x ∈ Set.Icc xMin xMax, ∀ s,
      Integrable (fun v : ℝ ↦ (1 + |v|) ^ 3 * |f s t x v|))
    (hvderiv : ∀ x ∈ Set.Icc xMin xMax, ∀ s,
      Integrable (fun v : ℝ ↦ (1 + |v|) ^ 2 * |deriv (fun w ↦ f s t x w) v|))
    (hdom_t : ∀ x ∈ Set.Icc xMin xMax, ∀ s, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ τ ∈ Metric.ball t δ, ∀ v, (1 + |v|) ^ 2 * |deriv (fun τ' ↦ f s τ' x v) τ| ≤ b v)
    (hdom_x : ∀ x ∈ Set.Icc xMin xMax, ∀ s, ∃ δ > (0 : ℝ), ∃ b : ℝ → ℝ, Integrable b ∧
      ∀ y ∈ Metric.ball x δ, ∀ v, (1 + |v|) ^ 3 * |deriv (fun y' ↦ f s t y' v) y| ≤ b v)
    (hE_cd : ContDiff ℝ 1 (fun q' : ℝ × ℝ ↦ E q'.1 q'.2))
    (hrho_cd : ContDiff ℝ 1 (fun q' : ℝ × ℝ ↦ ∑ s : Fin 2, m s * va1DRho (f s) q'.1 q'.2))
    (hmom_cd : ContDiff ℝ 1 (fun q' : ℝ × ℝ ↦ ∑ s : Fin 2, m s * va1DRhoU (f s) q'.1 q'.2))
    (hEkin_cd : ContDiff ℝ 1 (fun q' : ℝ × ℝ ↦ ∑ s : Fin 2, m s * va1DEnergy (f s) q'.1 q'.2))
    (hstress_cd : ContDiff ℝ 1 (fun y : ℝ ↦
      (∑ s : Fin 2, m s * va1DStress (f s) t y) - E t y ^ 2 / 2))
    (hflux_cd : ContDiff ℝ 1 (fun y : ℝ ↦ ∑ s : Fin 2, m s * va1DEnergyFlux (f s) t y))
    (hbc_mom : ∑ s : Fin 2, m s * va1DRhoU (f s) t xMax =
      ∑ s : Fin 2, m s * va1DRhoU (f s) t xMin)
    (hbc_stress : (∑ s : Fin 2, m s * va1DStress (f s) t xMax) - E t xMax ^ 2 / 2 =
      (∑ s : Fin 2, m s * va1DStress (f s) t xMin) - E t xMin ^ 2 / 2)
    (hbc_flux : ∑ s : Fin 2, m s * va1DEnergyFlux (f s) t xMax =
      ∑ s : Fin 2, m s * va1DEnergyFlux (f s) t xMin) :
    HasDerivAt (fun τ ↦ ∫ x in xMin..xMax, ∑ s : Fin 2, m s * va1DRho (f s) τ x) 0 t ∧
    HasDerivAt (fun τ ↦ ∫ x in xMin..xMax, ∑ s : Fin 2, m s * va1DRhoU (f s) τ x) 0 t ∧
    HasDerivAt (fun τ ↦ ∫ x in xMin..xMax,
      E τ x ^ 2 / 2 + ∑ s : Fin 2, m s * va1DEnergy (f s) τ x) 0 t := by
  let a : Fin 1 → ℝ := fun _ ↦ xMin
  let b : Fin 1 → ℝ := fun _ ↦ xMax
  let L0 : Ed(1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  let p : NonDimParams 2 := ⟨m, q, hm⟩
  let f₁ : Fin 2 → ℝ → Ed(1) → Ed(1) → ℝ := fun s ↦ lift1DF (f s)
  let E₁ : ℝ → Ed(1) → Ed(1) := lift1DE E
  have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  have hs_sing : ∀ j : Fin 1, (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := fun j ↦ by
    fin_cases j; exact hs0
  have hproj_cd : ContDiff ℝ 1 (fun q' : ℝ × Ed(1) ↦ (q'.1, q'.2 0)) :=
    contDiff_fst.prodMk (L0.contDiff.comp contDiff_snd)
  have hf1_cd : ∀ s, ContDiff ℝ 1 (fun q' : ℝ × Ed(1) × Ed(1) ↦ f₁ s q'.1 q'.2.1 q'.2.2) :=
    fun s ↦ (hf_cd s).comp (contDiff_fst.prodMk
      ((L0.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (L0.contDiff.comp (contDiff_snd.comp contDiff_snd))))
  have hE1_cd : ContDiff ℝ 1 (fun q' : ℝ × Ed(1) ↦ E₁ q'.1 q'.2) :=
    eucOneEquiv.toContinuousLinearMap.contDiff.comp (hE_cd.comp hproj_cd)
  have hrho1_cd : ContDiff ℝ 1
      (fun q' : ℝ × Ed(1) ↦ ∑ s : Fin 2, p.m s * speciesDensity (f₁ s) q'.1 q'.2) := by
    have heq : (fun q' : ℝ × Ed(1) ↦ ∑ s : Fin 2, p.m s * speciesDensity (f₁ s) q'.1 q'.2) =
        fun q' ↦ ∑ s : Fin 2, m s * va1DRho (f s) q'.1 (q'.2 0) := funext fun q' ↦ by
      simp only [f₁, p, speciesDensity_lift1DF]
    rw [heq]; exact hrho_cd.comp hproj_cd
  have hmom1_cd : ContDiff ℝ 1
      (fun q' : ℝ × Ed(1) ↦ ∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) q'.1 q'.2) := by
    have heq : (fun q' : ℝ × Ed(1) ↦ ∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) q'.1 q'.2) =
        fun q' ↦ eucOneEquiv (∑ s : Fin 2, m s * va1DRhoU (f s) q'.1 (q'.2 0)) :=
      funext fun q' ↦ by
        ext i; fin_cases i
        change L0 (∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) q'.1 q'.2) = _
        rw [map_sum]
        simp only [eucOneEquiv_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        change p.m s * (speciesMomentum (lift1DF (f s)) q'.1 q'.2) 0 = _
        rw [speciesMomentum_lift1DF_zero]
    rw [heq]; exact eucOneEquiv.toContinuousLinearMap.contDiff.comp (hmom_cd.comp hproj_cd)
  have hEkin1_cd : ContDiff ℝ 1
      (fun q' : ℝ × Ed(1) ↦ ∑ s : Fin 2, p.m s * speciesEnergy (f₁ s) q'.1 q'.2) := by
    have heq : (fun q' : ℝ × Ed(1) ↦ ∑ s : Fin 2, p.m s * speciesEnergy (f₁ s) q'.1 q'.2) =
        fun q' ↦ ∑ s : Fin 2, m s * va1DEnergy (f s) q'.1 (q'.2 0) := funext fun q' ↦ by
      simp only [f₁, p, speciesEnergy_lift1DF]
    rw [heq]; exact hEkin_cd.comp hproj_cd
  have hnorm_E1 : ∀ τ (y : Ed(1)), ‖E₁ τ y‖ ^ 2 = E τ (y 0) ^ 2 := fun τ y ↦ by
    change ‖lift1DE E τ y‖ ^ 2 = E τ (y 0) ^ 2
    rw [lift1DE_apply, eucOneEquiv.norm_map, Real.norm_eq_abs, sq_abs]
  have hstress_eq : ∀ y : Ed(1),
      (∑ s : Fin 2, p.m s * speciesStress (f₁ s) t y 0 0) - maxwellStressTensor (E₁ t) y 0 0 =
        (∑ s : Fin 2, m s * va1DStress (f s) t (y 0)) - E t (y 0) ^ 2 / 2 := fun y ↦ by
    have hE0 : (E₁ t y) 0 = E t (y 0) := rfl
    have hS : ∀ s, speciesStress (f₁ s) t y 0 0 = va1DStress (f s) t (y 0) :=
      fun s ↦ speciesStress_lift1DF (f s) t y
    simp only [p, maxwellStressTensor_apply, ↓reduceIte, hnorm_E1, hE0, hS]
    ring
  have hstress1_cd : ∀ i : Fin 1, ContDiff ℝ 1 (fun y : Ed(1) ↦
      (WithLp.toLp 2 fun j : Fin 1 ↦
        (∑ s : Fin 2, p.m s * speciesStress (f₁ s) t y i j) -
          maxwellStressTensor (E₁ t) y i j : Ed(1))) := fun i ↦ by
    fin_cases i
    have heq : (fun y : Ed(1) ↦ (WithLp.toLp 2 fun j : Fin 1 ↦
        (∑ s : Fin 2, p.m s * speciesStress (f₁ s) t y 0 j) -
          maxwellStressTensor (E₁ t) y 0 j : Ed(1))) =
        fun y ↦ eucOneEquiv ((∑ s : Fin 2, m s * va1DStress (f s) t (y 0)) - E t (y 0) ^ 2 / 2) :=
      funext fun y ↦ by ext j; fin_cases j; exact hstress_eq y
    change ContDiff ℝ 1 (fun y : Ed(1) ↦ (WithLp.toLp 2 fun j : Fin 1 ↦
        (∑ s : Fin 2, p.m s * speciesStress (f₁ s) t y 0 j) -
          maxwellStressTensor (E₁ t) y 0 j : Ed(1)))
    rw [heq]
    exact eucOneEquiv.toContinuousLinearMap.contDiff.comp (hstress_cd.comp L0.contDiff)
  have hflux1_cd : ContDiff ℝ 1
      (fun y : Ed(1) ↦ ∑ s : Fin 2, p.m s • speciesEnergyFlux (f₁ s) t y) := by
    have heq : (fun y : Ed(1) ↦ ∑ s : Fin 2, p.m s • speciesEnergyFlux (f₁ s) t y) =
        fun y ↦ eucOneEquiv (∑ s : Fin 2, m s * va1DEnergyFlux (f s) t (y 0)) :=
      funext fun y ↦ by
        ext i; fin_cases i
        change L0 (∑ s : Fin 2, p.m s • speciesEnergyFlux (f₁ s) t y) = _
        rw [map_sum]
        simp only [eucOneEquiv_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        change p.m s * (speciesEnergyFlux (lift1DF (f s)) t y) 0 = _
        rw [speciesEnergyFlux_lift1DF_zero]
    rw [heq]; exact eucOneEquiv.toContinuousLinearMap.contDiff.comp (hflux_cd.comp L0.contDiff)
  have hbox_mem : ∀ x : Ed(1), x ∈ spatialBox a b ↔ x 0 ∈ Set.Icc xMin xMax := fun x ↦ by
    simp only [mem_spatialBox_iff, Fin.forall_fin_one, a, b]
  have hnorm_v : ∀ v : Ed(1), ‖v‖ = |v 0| := fun v ↦ by
    rw [← eucOneEquiv.symm.norm_map, Real.norm_eq_abs]; rfl
  have hva1 : IsNonDimVlasovAmpere p E₁ f₁ :=
    (isNonDimVlasovAmpere_iff_isTwoSpeciesVA1D hm E f).mpr hva
  have hmulti := multid_global_conservation (S := 2) (d := 1) p hva1 hf1_cd (a := a) (b := b)
    (fun i ↦ by fin_cases i; exact hab) (t := t) hE1_cd
    (fun x _ ↦ isCurlFreeAt_dim_one (E₁ t) x)
    (fun x hx s ↦ by
      have hx0 := (hbox_mem x).mp hx
      have heq : (fun v : Ed(1) ↦ (1 + ‖v‖) ^ 3 * |f₁ s t x v|) =
          fun v ↦ (fun w : ℝ ↦ (1 + |w|) ^ 3 * |f s t (x 0) w|) (eucOneMeasEquiv.symm v) :=
        funext fun v ↦ by rw [hnorm_v v]; rfl
      rw [heq]
      exact (mp_eucOne_symm.integrable_comp_emb eucOneMeasEquiv.symm.measurableEmbedding).mpr
        (hmom (x 0) hx0 s))
    (fun x hx s ↦ by
      have hx0 := (hbox_mem x).mp hx
      have heq : (fun v : Ed(1) ↦ (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w ↦ f₁ s t x w) v (E₁ t x)|) =
          fun v ↦ |E t (x 0)| *
            (fun w : ℝ ↦ (1 + |w|) ^ 2 * |deriv (fun r ↦ f s t (x 0) r) w|)
              (eucOneMeasEquiv.symm v) := funext fun v ↦ by
        change (1 + ‖v‖) ^ 2 * |fderiv ℝ (fun w : Ed(1) ↦ f s t (x 0) (w 0)) v (E₁ t x)| = _
        rw [fderiv_comp_proj0 (fun r ↦ f s t (x 0) r) v (E₁ t x), hnorm_v v]
        have hE0 : (E₁ t x) 0 = E t (x 0) := rfl
        have hv0 : eucOneMeasEquiv.symm v = v 0 := rfl
        rw [hE0, abs_mul, hv0]; change _ = _; ring
      rw [heq]
      exact ((mp_eucOne_symm.integrable_comp_emb eucOneMeasEquiv.symm.measurableEmbedding).mpr
        (hvderiv (x 0) hx0 s)).const_mul |E t (x 0)|)
    (fun x hx s ↦ by
      obtain ⟨δ, hδ, b', hb', hbound⟩ := hdom_t (x 0) ((hbox_mem x).mp hx) s
      refine ⟨δ, hδ, fun v : Ed(1) ↦ b' (v 0), ?_, fun τ hτ v ↦ ?_⟩
      · exact (mp_eucOne_symm.integrable_comp_emb eucOneMeasEquiv.symm.measurableEmbedding).mpr hb'
      · rw [hnorm_v v]; exact hbound τ hτ (v 0))
    (fun x hx s ↦ by
      obtain ⟨δ, hδ, b', hb', hbound⟩ := hdom_x (x 0) ((hbox_mem x).mp hx) s
      refine ⟨δ, hδ, fun v : Ed(1) ↦ b' (v 0), ?_, fun y hy v ↦ ?_⟩
      · exact (mp_eucOne_symm.integrable_comp_emb eucOneMeasEquiv.symm.measurableEmbedding).mpr hb'
      · have hy0 : y 0 ∈ Metric.ball (x 0) δ := by
          rw [Metric.mem_ball, Real.dist_eq]
          have hcoord : |y 0 - x 0| = |(y - x) 0| := rfl
          rw [hcoord]
          exact (PiLp.norm_apply_le (y - x) 0).trans_lt (by rwa [← dist_eq_norm])
        have hfd : ‖fderiv ℝ (fun y' : Ed(1) ↦ f₁ s t y' v) y‖ ≤
            |deriv (fun y' ↦ f s t y' (v 0)) (y 0)| := by
          refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun w ↦ ?_
          change |fderiv ℝ (fun y' : Ed(1) ↦ f s t (y' 0) (v 0)) y w| ≤ _
          rw [fderiv_comp_proj0 (fun y' ↦ f s t y' (v 0)) y w, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w 0) (abs_nonneg _)
        rw [hnorm_v v]
        exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans (hbound (y 0) hy0 (v 0)))
    hrho1_cd hmom1_cd hEkin1_cd hstress1_cd hflux1_cd
    (by
      intro x hx i hxi; fin_cases i
      have hx0 : x 0 = xMin := hxi
      let x' : Ed(1) := x + (b 0 - a 0) • EuclideanSpace.single 0 (1 : ℝ)
      have hx'0 : x' 0 = xMax := by
        change L0 (x + (b 0 - a 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = xMax
        rw [map_add, map_smul, smul_eq_mul]
        change x 0 + (b 0 - a 0) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = xMax
        rw [hs_sing, mul_one, hx0]; simp [a, b]
      change L0 (∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) t x') =
        L0 (∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) t x)
      simp_rw [map_sum, map_smul, smul_eq_mul]
      change (∑ s : Fin 2, p.m s * (speciesMomentum (lift1DF (f s)) t x') 0) =
        ∑ s : Fin 2, p.m s * (speciesMomentum (lift1DF (f s)) t x) 0
      simp_rw [speciesMomentum_lift1DF_zero, hx'0, hx0]
      exact hbc_mom)
    (by
      intro i x hx j hxj; fin_cases i; fin_cases j
      have hx0 : x 0 = xMin := hxj
      let x' : Ed(1) := x + (b 0 - a 0) • EuclideanSpace.single 0 (1 : ℝ)
      have hx'0 : x' 0 = xMax := by
        change L0 (x + (b 0 - a 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = xMax
        rw [map_add, map_smul, smul_eq_mul]
        change x 0 + (b 0 - a 0) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = xMax
        rw [hs_sing, mul_one, hx0]; simp [a, b]
      change (WithLp.toLp 2 fun k : Fin 1 ↦
          (∑ s : Fin 2, p.m s * speciesStress (f₁ s) t x' 0 k) -
            maxwellStressTensor (E₁ t) x' 0 k) 0 =
        (WithLp.toLp 2 fun k : Fin 1 ↦
          (∑ s : Fin 2, p.m s * speciesStress (f₁ s) t x 0 k) -
            maxwellStressTensor (E₁ t) x 0 k) 0
      dsimp only
      rw [hstress_eq, hstress_eq, hx'0, hx0, hbc_stress])
    (by
      intro x hx i hxi; fin_cases i
      have hx0 : x 0 = xMin := hxi
      let x' : Ed(1) := x + (b 0 - a 0) • EuclideanSpace.single 0 (1 : ℝ)
      have hx'0 : x' 0 = xMax := by
        change L0 (x + (b 0 - a 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = xMax
        rw [map_add, map_smul, smul_eq_mul]
        change x 0 + (b 0 - a 0) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = xMax
        rw [hs_sing, mul_one, hx0]; simp [a, b]
      change L0 (∑ s : Fin 2, p.m s • speciesEnergyFlux (f₁ s) t x') =
        L0 (∑ s : Fin 2, p.m s • speciesEnergyFlux (f₁ s) t x)
      simp_rw [map_sum, map_smul, smul_eq_mul]
      change (∑ s : Fin 2, p.m s * (speciesEnergyFlux (lift1DF (f s)) t x') 0) =
        ∑ s : Fin 2, p.m s * (speciesEnergyFlux (lift1DF (f s)) t x) 0
      simp_rw [speciesEnergyFlux_lift1DF_zero, hx'0, hx0]
      exact hbc_flux)
  have hpre : eucOneEquiv ⁻¹' spatialBox a b = Set.Icc xMin xMax := by
    ext x; simp [hbox_mem]
  have hbox_eq : ∀ g : ℝ → ℝ,
      (∫ x in spatialBox a b, g (x 0)) = ∫ x in xMin..xMax, g x := fun g ↦ by
    have hmp := mp_eucOne.setIntegral_preimage_emb
      eucOneEquiv.toHomeomorph.measurableEmbedding (fun x : Ed(1) ↦ g (x 0)) (spatialBox a b)
    change ∫ x in eucOneEquiv ⁻¹' spatialBox a b, g ((eucOneMeasEquiv x) 0) =
      ∫ x in spatialBox a b, g (x 0) at hmp
    rw [hpre] at hmp
    have heq : (fun x : ℝ ↦ g ((eucOneMeasEquiv x) 0)) = g := funext fun _ ↦ rfl
    rw [heq] at hmp
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact hmp.symm
  refine ⟨?_, ?_, ?_⟩
  · refine hmulti.1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    have heq : (fun x : Ed(1) ↦ ∑ s : Fin 2, p.m s * speciesDensity (f₁ s) τ x) =
        fun x ↦ ∑ s : Fin 2, m s * va1DRho (f s) τ (x 0) := funext fun x ↦ by
      simp only [f₁, p, speciesDensity_lift1DF]
    rw [heq, hbox_eq (fun z ↦ ∑ s : Fin 2, m s * va1DRho (f s) τ z)]
  · have hcoord := L0.hasFDerivAt.comp_hasDerivAt t hmulti.2.1
    rw [map_zero] at hcoord
    refine hcoord.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Function.comp_apply]
    have hint_box : IntegrableOn (fun x : Ed(1) ↦ ∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) τ x)
        (spatialBox a b) :=
      (hmom1_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        |>.integrableOn_compact <| by
        have himg : spatialBox a b = eucOneEquiv '' Set.Icc xMin xMax := by
          ext x; simp only [hbox_mem, mem_image]
          exact ⟨fun h ↦ ⟨x 0, h, by ext i; fin_cases i; rfl⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
        rw [himg]; exact isCompact_Icc.image eucOneEquiv.continuous
    rw [← L0.integral_comp_comm hint_box]
    have heq : (fun x : Ed(1) ↦ L0 (∑ s : Fin 2, p.m s • speciesMomentum (f₁ s) τ x)) =
        fun x ↦ ∑ s : Fin 2, m s * va1DRhoU (f s) τ (x 0) := funext fun x ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      change p.m s * (speciesMomentum (lift1DF (f s)) τ x) 0 = _
      rw [speciesMomentum_lift1DF_zero]
    rw [heq, hbox_eq (fun z ↦ ∑ s : Fin 2, m s * va1DRhoU (f s) τ z)]
  · refine hmulti.2.2.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    have heq : (fun x : Ed(1) ↦ (1 / 2 : ℝ) * ‖E₁ τ x‖ ^ 2 +
          ∑ s : Fin 2, p.m s * speciesEnergy (f₁ s) τ x) =
        fun x ↦ E τ (x 0) ^ 2 / 2 + ∑ s : Fin 2, m s * va1DEnergy (f s) τ (x 0) :=
      funext fun x ↦ by rw [hnorm_E1]; simp only [f₁, p, speciesEnergy_lift1DF]; ring
    rw [heq, hbox_eq (fun z ↦ E τ z ^ 2 / 2 + ∑ s : Fin 2, m s * va1DEnergy (f s) τ z)]

end TwoSpeciesVA1D

/-! ### 4. Concrete Non-Degenerate Periodic 1D1V Witnesses -/

section Witnesses

private lemma gaussian_odd_integral_zero_1d : ∫ v : ℝ, v * Real.exp (-v ^ 2) = 0 := by
  have hneg : (∫ v : ℝ, (-v) * Real.exp (-(-v) ^ 2)) = ∫ v : ℝ, v * Real.exp (-v ^ 2) :=
    integral_neg_eq_self (fun v ↦ v * Real.exp (-v ^ 2)) volume
  have hflip : (fun v : ℝ ↦ (-v) * Real.exp (-(-v) ^ 2)) = fun v ↦ -(v * Real.exp (-v ^ 2)) :=
    funext fun v ↦ by ring_nf
  rw [hflip, integral_neg] at hneg; linarith

private lemma gaussian_second_moment_1d : ∫ v : ℝ, v ^ 2 * Real.exp (-v ^ 2) = √Real.pi / 2 := by
  have hcd : ContDiff ℝ 1 (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) := by fun_prop
  have h0 : Integrable (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) volume := by
    simpa using integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hgauss : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hv2 : Integrable (fun v : ℝ ↦ v ^ 2 * Real.exp (-v ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := 2) (by norm_num)
    exact h.congr (ae_of_all _ fun v ↦ by simp only [Real.rpow_two]; ring_nf)
  have hderiv : ∀ v : ℝ, deriv (fun w : ℝ ↦ w * Real.exp (-w ^ 2)) v =
      Real.exp (-v ^ 2) - 2 * (v ^ 2 * Real.exp (-v ^ 2)) := fun v ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Real.exp (-v ^ 2) * (-2 * v)) v :=
      ((hasDerivAt_pow 2 v).neg.congr_deriv (by ring)).exp
    have h2 : HasDerivAt (fun w : ℝ ↦ w * Real.exp (-w ^ 2))
        (1 * Real.exp (-v ^ 2) + v * (Real.exp (-v ^ 2) * (-2 * v))) v :=
      (hasDerivAt_id' v).mul h1
    rw [h2.deriv]; ring
  have h1 : Integrable (deriv fun v : ℝ ↦ v * Real.exp (-v ^ 2)) volume := by
    change Integrable (fun v : ℝ ↦ deriv (fun w : ℝ ↦ w * Real.exp (-w ^ 2)) v) volume
    simp_rw [hderiv]; exact hgauss.sub (hv2.const_mul 2)
  have hzero := single1D_integral_deriv_vel_eq_zero hcd h0 h1
  simp_rw [hderiv] at hzero
  rw [integral_sub hgauss (hv2.const_mul 2), integral_const_mul,
    show ∫ v : ℝ, Real.exp (-v ^ 2) = √Real.pi by simpa using integral_gaussian (1 : ℝ)] at hzero
  linarith

/-- **Non-degenerate periodic single-species witness**: normalized drifting Maxwellian
`f(t, x, v) = (1 / √π) * exp (-(v - 1)^2)` with zero field `E ≡ 0` and `(rho0, J0) = (1, 1)`
satisfies `IsSingleSpeciesVA1D 1 1`, `(429–430)`, and exact positive total energy conservation
on `[0, 2π]`. -/
theorem singleSpeciesPeriodicWitness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ v ↦ (1 / √Real.pi) * Real.exp (-(v - 1) ^ 2)
    let E : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSingleSpeciesVA1D 1 1 E f ∧
      (1 = (2 * Real.pi - 0)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), va1DRho f 0 x) ∧
      (1 = (2 * Real.pi - 0)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), va1DRhoU f 0 x) ∧
      (∀ τ, (∫ x in (0 : ℝ)..(2 * Real.pi), E τ x ^ 2 / 2 + va1DEnergy f τ x) =
        3 * Real.pi / 2) := by
  intro f E
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h0 : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have h1 : Integrable (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) volume := by
    simpa using integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
  have hrho : ∀ τ x, va1DRho f τ x = 1 := fun τ x ↦ by
    rw [va1DRho_apply, integral_const_mul,
      integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-v ^ 2)) 1,
      show ∫ v : ℝ, Real.exp (-v ^ 2) = √Real.pi by simpa using integral_gaussian (1 : ℝ)]
    field_simp [hpi.ne']
  have hrhou : ∀ τ x, va1DRhoU f τ x = 1 := fun τ x ↦ by
    rw [va1DRhoU_apply]
    have hfun : (fun v : ℝ ↦ v * f τ x v) = fun v ↦
        (1 / √Real.pi) * ((v - 1) * Real.exp (-(v - 1) ^ 2) + Real.exp (-(v - 1) ^ 2)) :=
      funext fun v ↦ by simp [f]; ring
    rw [hfun, integral_const_mul,
      integral_add (h1.comp_sub_right 1) (h0.comp_sub_right 1),
      integral_sub_right_eq_self (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) 1,
      integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-v ^ 2)) 1,
      gaussian_odd_integral_zero_1d, zero_add,
      show ∫ v : ℝ, Real.exp (-v ^ 2) = √Real.pi by simpa using integral_gaussian (1 : ℝ)]
    field_simp [hpi.ne']
  have henergy : ∀ τ x, va1DEnergy f τ x = 3 / 4 := fun τ x ↦ by
    rw [va1DEnergy_apply]
    have hv2 : Integrable (fun v : ℝ ↦ v ^ 2 * Real.exp (-v ^ 2)) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one (s := 2) (by norm_num)
      exact h.congr (ae_of_all _ fun v ↦ by simp only [Real.rpow_two]; ring_nf)
    have h_a : Integrable (fun v : ℝ ↦ (v - 1) ^ 2 * Real.exp (-(v - 1) ^ 2)) volume :=
      hv2.comp_sub_right 1
    have h_b : Integrable (fun v : ℝ ↦ 2 * ((v - 1) * Real.exp (-(v - 1) ^ 2))) volume :=
      (h1.comp_sub_right 1).const_mul 2
    have h_c : Integrable (fun v : ℝ ↦ Real.exp (-(v - 1) ^ 2)) volume := h0.comp_sub_right 1
    have h_ab : Integrable (fun v : ℝ ↦
        (v - 1) ^ 2 * Real.exp (-(v - 1) ^ 2) + 2 * ((v - 1) * Real.exp (-(v - 1) ^ 2))) volume :=
      h_a.add h_b
    have hfun : (fun v : ℝ ↦ (v ^ 2 / 2) * f τ x v) = fun v ↦
        (1 / (2 * √Real.pi)) * (((v - 1) ^ 2 * Real.exp (-(v - 1) ^ 2) +
          2 * ((v - 1) * Real.exp (-(v - 1) ^ 2))) + Real.exp (-(v - 1) ^ 2)) :=
      funext fun v ↦ by simp [f]; ring
    have hsum1 : (∫ v : ℝ,
        ((v - 1) ^ 2 * Real.exp (-(v - 1) ^ 2) + 2 * ((v - 1) * Real.exp (-(v - 1) ^ 2))) +
          Real.exp (-(v - 1) ^ 2)) =
        (∫ v : ℝ, (v - 1) ^ 2 * Real.exp (-(v - 1) ^ 2)) +
          2 * (∫ v : ℝ, (v - 1) * Real.exp (-(v - 1) ^ 2)) +
          (∫ v : ℝ, Real.exp (-(v - 1) ^ 2)) := by
      rw [integral_add h_ab h_c, integral_add h_a h_b, integral_const_mul]
    rw [hfun, integral_const_mul, hsum1,
      integral_sub_right_eq_self (fun v : ℝ ↦ v ^ 2 * Real.exp (-v ^ 2)) 1,
      integral_sub_right_eq_self (fun v : ℝ ↦ v * Real.exp (-v ^ 2)) 1,
      integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-v ^ 2)) 1,
      gaussian_second_moment_1d, gaussian_odd_integral_zero_1d,
      show ∫ v : ℝ, Real.exp (-v ^ 2) = √Real.pi by simpa using integral_gaussian (1 : ℝ)]
    field_simp [hpi.ne']; ring
  refine ⟨⟨fun τ x v ↦ ?_, fun τ x ↦ ?_, fun τ x ↦ ?_⟩, ?_, ?_, fun τ ↦ ?_⟩
  · simp [f, E]
  · change deriv (fun _ ↦ (0 : ℝ)) τ + (1 - va1DRhoU f τ x) = 0
    rw [hrhou]; simp
  · change deriv (fun _ ↦ (0 : ℝ)) x = 1 - va1DRho f τ x
    rw [hrho]; simp
  · simp_rw [hrho]; simp [intervalIntegral.integral_const]; field_simp [Real.pi_ne_zero]
  · simp_rw [hrhou]; simp [intervalIntegral.integral_const]; field_simp [Real.pi_ne_zero]
  · simp_rw [henergy]; simp [E, intervalIntegral.integral_const]; ring

/-- **Non-degenerate periodic two-species witness**: quasi-neutral stationary two-species
Maxwellians with `q = ![1, -1]`, `m = ![1836, 1]`, `E ≡ 0` satisfy `IsTwoSpeciesVA1D` and
positive total energy conservation on `[0, 2π]`. -/
theorem twoSpeciesPeriodicWitness :
    let q : Fin 2 → ℝ := ![1, -1]
    let m : Fin 2 → ℝ := ![1836, 1]
    let f : Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ _ _ v ↦ (1 / √Real.pi) * Real.exp (-v ^ 2)
    let E : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsTwoSpeciesVA1D q m E f ∧
      (∀ τ, (∫ x in (0 : ℝ)..(2 * Real.pi),
        E τ x ^ 2 / 2 + ∑ s : Fin 2, m s * va1DEnergy (f s) τ x) = 1837 * Real.pi / 2) := by
  intro q m f E
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrho : ∀ s τ x, va1DRho (f s) τ x = 1 := fun s τ x ↦ by
    rw [va1DRho_apply, integral_const_mul,
      show ∫ v : ℝ, Real.exp (-v ^ 2) = √Real.pi by simpa using integral_gaussian (1 : ℝ)]
    field_simp [hpi.ne']
  have hrhou : ∀ s τ x, va1DRhoU (f s) τ x = 0 := fun s τ x ↦ by
    rw [va1DRhoU_apply]
    have hfun : (fun v : ℝ ↦ v * f s τ x v) = fun v ↦ (1 / √Real.pi) * (v * Real.exp (-v ^ 2)) :=
      funext fun v ↦ by simp [f]; ring
    rw [hfun, integral_const_mul, gaussian_odd_integral_zero_1d, mul_zero]
  have henergy : ∀ s τ x, va1DEnergy (f s) τ x = 1 / 4 := fun s τ x ↦ by
    rw [va1DEnergy_apply]
    have hfun : (fun v : ℝ ↦ (v ^ 2 / 2) * f s τ x v) =
        fun v ↦ (1 / (2 * √Real.pi)) * (v ^ 2 * Real.exp (-v ^ 2)) :=
      funext fun v ↦ by simp [f]; ring
    rw [hfun, integral_const_mul, gaussian_second_moment_1d]
    field_simp [hpi.ne']; ring
  refine ⟨⟨fun s τ x v ↦ ?_, fun τ x ↦ ?_, fun τ x ↦ ?_⟩, fun τ ↦ ?_⟩
  · simp [f, E]
  · change deriv (fun _ ↦ (0 : ℝ)) τ + ∑ s : Fin 2, q s * va1DRhoU (f s) τ x = 0
    simp_rw [hrhou]; simp
  · change deriv (fun _ ↦ (0 : ℝ)) x = ∑ s : Fin 2, q s * va1DRho (f s) τ x
    simp_rw [hrho]; simp [q, Fin.sum_univ_two]
  · simp_rw [henergy]; simp [E, m, Fin.sum_univ_two]; ring

end Witnesses

end

end Papers.arxiv_2609_32206

end
