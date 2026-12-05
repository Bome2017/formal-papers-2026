module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Plancherel and frozen-coordinate change of variables in ℝ⁵

This file develops the frozen-coordinate Plancherel and change-of-variables engine for
oscillatory extension operators on three-dimensional graphs `(ξ, Q₁ ξ, Q₂ ξ) ⊆ ℝ⁵`.

Given maps `Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ` and a frozen coordinate index `m : Fin 3`
with frozen value `t : ℝ`, the frozen phase-difference map sends `(ξ, y) ∈ ℝ³ × ℝ²` to
`(ξ - η, Q₁ ξ - Q₁ η, Q₂ ξ - Q₂ η) ∈ ℝ⁵`, where `η = insertCoord m t y`. By Schur complement
reduction around the top-left `3 × 3` identity block, its Jacobian determinant equals the `2 × 2`
minor of partial derivative differences of `Q₁` and `Q₂` in the two unfrozen directions.
Combining Fubini disintegration in `η`, change of variables on frozen slices, Plancherel's theorem
on `L¹ ∩ L²`, Fourier phase scaling, Minkowski's integral inequality, and Cauchy–Schwarz yields
the `L²` bilinear bound for `oscExtOp Q₁ Q₂ τ f * oscExtOp Q₁ Q₂ τ' g`.

## Main declarations

* `Papers.«arxiv-2607.16113».insertCoord`, `Papers.«arxiv-2607.16113».dropCoord`: inserting and
  dropping a coordinate between `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, with
  `MeasurePreserving` and Fubini identities.
* `Papers.«arxiv-2607.16113».splitFive`, `Papers.«arxiv-2607.16113».joinFive`,
  `Papers.«arxiv-2607.16113».splitFiveEquiv`: splitting `EuclideanSpace ℝ (Fin 5)` into
  `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)` and preserving Lebesgue volume.
* `Papers.«arxiv-2607.16113».frozenDiffPhaseMap`: the frozen phase-difference map on
  `EuclideanSpace ℝ (Fin 5)`.
* `Papers.«arxiv-2607.16113».det_fderiv_frozenDiffPhaseMap`,
  `Papers.«arxiv-2607.16113».abs_det_fderiv_frozenDiffPhaseMap`: the `2 × 2` Jacobian determinant
  identity.
* `Papers.«arxiv-2607.16113».oscExtOp`: the oscillatory extension operator associated to `(Q₁, Q₂)`.
* `Papers.«arxiv-2607.16113».eLpNorm_oscExtOp_mul_le_integral`,
  `Papers.«arxiv-2607.16113».eLpNorm_oscExtOp_mul_le_of_frozen_jacobian_on`,
  `Papers.«arxiv-2607.16113».eLpNorm_oscExtOp_mul_le_of_frozen_jacobian`: the Plancherel and
  change-of-variables `L²` bilinear bounds.

## Source correspondence

* Section 3, proof of the bilinear `(CM)` estimate: `\eqref{determinant}` corresponds to
  `Papers.«arxiv-2607.16113».abs_det_fderiv_frozenDiffPhaseMap` (and its specializations for
  `m = 0, 1, 2`);
  `\eqref{integral}` corresponds to `Papers.«arxiv-2607.16113».eLpNorm_oscExtOp_mul_le_integral`.

## Formalization notes

* The extension operator is defined without `2π` in the phase (`exp (i x · Σ(ξ))`), whereas the
  change-of-variables display in Section 3 writes `exp (2π i ...)` and omits the resulting
  Plancherel scaling constant `(2π)^(5/2)`. We retain the `exp (i x · Σ(ξ))` phase and include
  the exact `(2π)^(5/2)` factor.
* In the intermediate `L²` change-of-variables display before `\eqref{integral}`, the inverse
  Jacobian determinant factor appears with exponent `-2` instead of `+2` (or `-2` on the forward
  Jacobian determinant), and `|f(ξ)|^2 |g(η)|^2` is written for complex `f, g`; the resulting
  bound `\eqref{integral}` with `|f|^2 |g|^2 / |dΦ|` is unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2607_16113

open Complex Matrix MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

section Coordinates

/-- Insert a scalar `t` at coordinate index `m` of a two-dimensional Euclidean vector `y`. -/
def insertCoord (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (m.insertNth t (WithLp.ofLp y))

/-- Drop coordinate `m` from a three-dimensional Euclidean vector `η`. -/
def dropCoord (m : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (m.removeNth (WithLp.ofLp η))

theorem insertCoord_def (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    insertCoord m t y = WithLp.toLp 2 (m.insertNth t (WithLp.ofLp y)) := rfl

theorem dropCoord_def (m : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) :
    dropCoord m η = WithLp.toLp 2 (m.removeNth (WithLp.ofLp η)) := rfl

@[simp, grind =]
theorem insertCoord_apply_self (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    insertCoord m t y m = t := by simp [insertCoord]

@[simp, grind =]
theorem insertCoord_apply_succAbove (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : insertCoord m t y (m.succAbove i) = y i := by simp [insertCoord]

@[simp, grind =]
theorem dropCoord_apply (m : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    dropCoord m η i = η (m.succAbove i) := rfl

@[simp, grind =]
theorem dropCoord_insertCoord (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    dropCoord m (insertCoord m t y) = y := by ext i; simp

@[simp, grind =]
theorem insertCoord_dropCoord (m : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) :
    insertCoord m (η m) (dropCoord m η) = η := by
  ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i <;> simp

@[simp]
theorem insertCoord_zero (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    insertCoord 0 t y = WithLp.toLp 2 ![t, y 0, y 1] := by
  ext i; fin_cases i <;>
    first | exact insertCoord_apply_self 0 t y | exact insertCoord_apply_succAbove 0 t y 0 |
      exact insertCoord_apply_succAbove 0 t y 1

@[simp]
theorem insertCoord_one (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    insertCoord 1 t y = WithLp.toLp 2 ![y 0, t, y 1] := by
  ext i; fin_cases i <;>
    first | exact insertCoord_apply_self 1 t y | exact insertCoord_apply_succAbove 1 t y 0 |
      exact insertCoord_apply_succAbove 1 t y 1

@[simp]
theorem insertCoord_two (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    insertCoord 2 t y = WithLp.toLp 2 ![y 0, y 1, t] := by
  ext i; fin_cases i <;>
    first | exact insertCoord_apply_self 2 t y | exact insertCoord_apply_succAbove 2 t y 0 |
      exact insertCoord_apply_succAbove 2 t y 1

@[simp]
theorem dropCoord_zero (η : EuclideanSpace ℝ (Fin 3)) :
    dropCoord 0 η = WithLp.toLp 2 ![η 1, η 2] := by ext i; fin_cases i <;> rfl

@[simp]
theorem dropCoord_one (η : EuclideanSpace ℝ (Fin 3)) :
    dropCoord 1 η = WithLp.toLp 2 ![η 0, η 2] := by ext i; fin_cases i <;> rfl

@[simp]
theorem dropCoord_two (η : EuclideanSpace ℝ (Fin 3)) :
    dropCoord 2 η = WithLp.toLp 2 ![η 0, η 1] := by ext i; fin_cases i <;> rfl

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin 3)` at coordinate `m` into
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coordSplitCLE (m : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun η ↦ (η m, dropCoord m η)
      invFun := fun p ↦ insertCoord m p.1 p.2
      map_add' := fun _ _ ↦ Prod.ext rfl (by ext i; rfl)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by ext i; rfl)
      left_inv := fun η ↦ insertCoord_dropCoord m η
      right_inv := fun p ↦ Prod.ext (insertCoord_apply_self m p.1 p.2)
        (dropCoord_insertCoord m p.1 p.2) }

@[simp]
theorem coordSplitCLE_apply (m : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) :
    coordSplitCLE m η = (η m, dropCoord m η) := rfl

@[simp]
theorem coordSplitCLE_symm_apply (m : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (coordSplitCLE m).symm p = insertCoord m p.1 p.2 := rfl

@[fun_prop] theorem continuous_insertCoord (m : Fin 3) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ insertCoord m p.1 p.2) :=
  (coordSplitCLE m).symm.continuous

@[fun_prop] theorem measurable_insertCoord (m : Fin 3) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ insertCoord m p.1 p.2) :=
  (continuous_insertCoord m).measurable

@[fun_prop] theorem continuous_dropCoord (m : Fin 3) : Continuous (dropCoord m) :=
  continuous_snd.comp (coordSplitCLE m).continuous

@[fun_prop] theorem measurable_dropCoord (m : Fin 3) : Measurable (dropCoord m) :=
  (continuous_dropCoord m).measurable

/-- Inserting a scalar at coordinate `m` is measure-preserving from `ℝ × EuclideanSpace ℝ (Fin 2)`
to `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurePreserving_insertCoord (m : Fin 3) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ insertCoord m p.1 p.2)
      volume volume := by
  have h : MeasurePreserving (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (z.1, WithLp.ofLp z.2)) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  convert ((PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) m).symm).comp h using 1
  ext p i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i <;> simp

/-- Splitting off coordinate `m` of `EuclideanSpace ℝ (Fin 3)` is measure-preserving. -/
theorem measurePreserving_coordSplitCLE (m : Fin 3) :
    MeasurePreserving (coordSplitCLE m) volume volume :=
  ((measurePreserving_insertCoord m).symm
    (coordSplitCLE m).symm.toHomeomorph.toMeasurableEquiv).congr
    (coordSplitCLE m).continuous.measurable (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Disintegrating a Bochner integral on `EuclideanSpace ℝ (Fin 3)` along coordinate `m`. -/
theorem integral_eq_integral_insertCoord (m : Fin 3) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : EuclideanSpace ℝ (Fin 3) → E} (hh : Integrable h) :
    ∫ η, h η = ∫ t, ∫ y, h (insertCoord m t y) := by
  have hmp := measurePreserving_insertCoord m
  rw [← hmp.integral_comp (coordSplitCLE m).symm.toHomeomorph.measurableEmbedding]
  exact integral_prod _ (hmp.integrable_comp_of_integrable hh)

/-- Disintegrating a set integral over `{η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}` along `m`. -/
theorem setIntegral_insertCoord_preimage (m : Fin 3) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I_m : Set ℝ} {I_hat : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 3) → E}
    (hh : IntegrableOn h {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}) :
    ∫ η in {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}, h η =
      ∫ t in I_m, ∫ y in I_hat, h (insertCoord m t y) := by
  have hmp := measurePreserving_insertCoord m
  have hemb := (coordSplitCLE m).symm.toHomeomorph.measurableEmbedding
  have hpre : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ insertCoord m p.1 p.2) ⁻¹'
      {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat} = I_m ×ˢ I_hat := by ext ⟨t, y⟩; simp
  rw [← hmp.setIntegral_preimage_emb hemb h {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}, hpre]
  have hint : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ h (insertCoord m p.1 p.2))
      (I_m ×ˢ I_hat) := hpre ▸ (hmp.integrableOn_comp_preimage hemb).2 hh
  rw [Measure.volume_eq_prod] at hint ⊢; exact setIntegral_prod _ hint

/-- Volume of the coordinate cylinder `{η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}`. -/
theorem volume_insertCoord_preimage (m : Fin 3) {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hIm : MeasurableSet I_m)
    (hIhat : MeasurableSet I_hat) :
    volume {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat} = volume I_m * volume I_hat := by
  have hpre : coordSplitCLE m ⁻¹' (I_m ×ˢ I_hat) =
      {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat} := by ext η; simp
  rw [← hpre, (measurePreserving_coordSplitCLE m).measure_preimage
    (hIm.prod hIhat).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]

end Coordinates

section FiveSplit

/-- Split a five-dimensional Euclidean vector into its first three and last two coordinates. -/
def splitFive (z : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![z 0, z 1, z 2], WithLp.toLp 2 ![z 3, z 4])

/-- Assemble a five-dimensional Euclidean vector from `(ξ, y) ∈ ℝ³ × ℝ²`. -/
def joinFive (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2 0, p.2 1]

/-- Product cylinder in `EuclideanSpace ℝ (Fin 5)` corresponding to `τ ×ˢ I_hat`. -/
def joinFiveSet (τ : Set (EuclideanSpace ℝ (Fin 3)))
    (I_hat : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 5)) :=
  splitFive ⁻¹' (τ ×ˢ I_hat)

theorem splitFive_def (z : EuclideanSpace ℝ (Fin 5)) :
    splitFive z = (WithLp.toLp 2 ![z 0, z 1, z 2], WithLp.toLp 2 ![z 3, z 4]) := rfl

theorem joinFive_def (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    joinFive p = WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2 0, p.2 1] := rfl

theorem joinFiveSet_def (τ : Set (EuclideanSpace ℝ (Fin 3)))
    (I_hat : Set (EuclideanSpace ℝ (Fin 2))) :
    joinFiveSet τ I_hat = splitFive ⁻¹' (τ ×ˢ I_hat) := rfl

@[simp, grind =]
theorem mem_joinFiveSet_iff {τ : Set (EuclideanSpace ℝ (Fin 3))}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 5)} :
    z ∈ joinFiveSet τ I_hat ↔ (splitFive z).1 ∈ τ ∧ (splitFive z).2 ∈ I_hat := Iff.rfl

@[simp, grind =] theorem splitFive_fst_apply (z : EuclideanSpace ℝ (Fin 5)) (i : Fin 3) :
    (splitFive z).1 i = z (Fin.castAdd 2 i) := by fin_cases i <;> rfl

@[simp, grind =] theorem splitFive_snd_apply (z : EuclideanSpace ℝ (Fin 5)) (j : Fin 2) :
    (splitFive z).2 j = z (Fin.natAdd 3 j) := by fin_cases j <;> rfl

@[simp, grind =] theorem joinFive_apply_castAdd
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    joinFive p (Fin.castAdd 2 i) = p.1 i := by fin_cases i <;> rfl

@[simp, grind =] theorem joinFive_apply_natAdd
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    joinFive p (Fin.natAdd 3 j) = p.2 j := by fin_cases j <;> rfl

@[simp, grind =] theorem splitFive_joinFive
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    splitFive (joinFive p) = p := by ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem joinFive_splitFive (z : EuclideanSpace ℝ (Fin 5)) :
    joinFive (splitFive z) = z := by ext i; fin_cases i <;> rfl

/-- Linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 5)` with
`WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def splitFiveEquiv :
    EuclideanSpace ℝ (Fin 5) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) where
  toFun z := WithLp.toLp 2 (splitFive z)
  invFun p := joinFive (WithLp.ofLp p)
  map_add' _ _ := (WithLp.ext_iff 2).2 (by ext i <;> fin_cases i <;> rfl)
  map_smul' _ _ := (WithLp.ext_iff 2).2 (by ext i <;> fin_cases i <;> rfl)
  left_inv z := joinFive_splitFive z
  right_inv p := (WithLp.ext_iff 2).2 (splitFive_joinFive (WithLp.ofLp p))
  norm_map' z := by
    change ‖WithLp.toLp 2 (splitFive z)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_five, Real.norm_eq_abs, sq_abs, WithLp.toLp_fst, WithLp.toLp_snd]
    change (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) + (z 3 ^ 2 + z 4 ^ 2) =
      z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2
    ring

@[simp] theorem splitFiveEquiv_apply (z : EuclideanSpace ℝ (Fin 5)) :
    splitFiveEquiv z = WithLp.toLp 2 (splitFive z) := rfl

@[simp] theorem splitFiveEquiv_symm_apply
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2))) :
    splitFiveEquiv.symm p = joinFive (WithLp.ofLp p) := rfl

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 5)` with
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def splitFiveCLE :
    EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) :=
  splitFiveEquiv.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

@[simp] theorem splitFiveCLE_apply (z : EuclideanSpace ℝ (Fin 5)) :
    splitFiveCLE z = splitFive z := rfl

@[simp] theorem splitFiveCLE_symm_apply
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    splitFiveCLE.symm p = joinFive p := rfl

@[fun_prop] theorem continuous_splitFive : Continuous splitFive := splitFiveCLE.continuous
@[fun_prop] theorem measurable_splitFive : Measurable splitFive := continuous_splitFive.measurable
@[fun_prop] theorem continuous_joinFive : Continuous joinFive := splitFiveCLE.symm.continuous
@[fun_prop] theorem measurable_joinFive : Measurable joinFive := continuous_joinFive.measurable

theorem measurableSet_joinFiveSet {τ : Set (EuclideanSpace ℝ (Fin 3))}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτ : MeasurableSet τ)
    (hIhat : MeasurableSet I_hat) : MeasurableSet (joinFiveSet τ I_hat) :=
  (hτ.prod hIhat).preimage measurable_splitFive

/-- Splitting `EuclideanSpace ℝ (Fin 5)` into `ℝ³ × ℝ²` preserves Lebesgue volume. -/
theorem measurePreserving_splitFive : MeasurePreserving splitFive volume volume :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 2))).comp splitFiveEquiv.measurePreserving

/-- Assembling `EuclideanSpace ℝ (Fin 5)` from `ℝ³ × ℝ²` preserves Lebesgue volume. -/
theorem measurePreserving_joinFive : MeasurePreserving joinFive volume volume :=
  splitFiveEquiv.symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)))

end FiveSplit

section FrozenPhaseMap

/-- The frozen phase-difference map `Φ_{m, t} : ℝ⁵ → ℝ⁵` sending `(ξ, y)` to
`(ξ - η, Q₁ ξ - Q₁ η, Q₂ ξ - Q₂ η)` where `η = insertCoord m t y`. -/
def frozenDiffPhaseMap (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (m : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let ξ := (splitFive z).1; let η := insertCoord m t (splitFive z).2
  WithLp.toLp 2 ![ξ 0 - η 0, ξ 1 - η 1, ξ 2 - η 2, Q₁ ξ - Q₁ η, Q₂ ξ - Q₂ η]

theorem frozenDiffPhaseMap_def (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (m : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    frozenDiffPhaseMap Q₁ Q₂ m t z = WithLp.toLp 2
      ![(splitFive z).1 0 - insertCoord m t (splitFive z).2 0,
        (splitFive z).1 1 - insertCoord m t (splitFive z).2 1,
        (splitFive z).1 2 - insertCoord m t (splitFive z).2 2,
        Q₁ (splitFive z).1 - Q₁ (insertCoord m t (splitFive z).2),
        Q₂ (splitFive z).1 - Q₂ (insertCoord m t (splitFive z).2)] := rfl

@[simp, grind =]
theorem frozenDiffPhaseMap_apply_castAdd (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (m : Fin 3)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) (i : Fin 3) :
    frozenDiffPhaseMap Q₁ Q₂ m t z (Fin.castAdd 2 i) =
      (splitFive z).1 i - insertCoord m t (splitFive z).2 i := by fin_cases i <;> rfl

@[simp, grind =]
theorem frozenDiffPhaseMap_apply_three (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (m : Fin 3)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    frozenDiffPhaseMap Q₁ Q₂ m t z 3 =
      Q₁ (splitFive z).1 - Q₁ (insertCoord m t (splitFive z).2) := rfl

@[simp, grind =]
theorem frozenDiffPhaseMap_apply_four (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (m : Fin 3)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    frozenDiffPhaseMap Q₁ Q₂ m t z 4 =
      Q₂ (splitFive z).1 - Q₂ (insertCoord m t (splitFive z).2) := rfl

private lemma continuous_frozenDiffPhaseMap_uncurry {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Continuous Q₁) (hQ₂ : Continuous Q₂) (m : Fin 3) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ frozenDiffPhaseMap Q₁ Q₂ m p.1 p.2) := by
  have hη : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦
      insertCoord m p.1 (splitFive p.2).2 :=
    (continuous_insertCoord m).comp
      (continuous_fst.prodMk (continuous_snd.comp (continuous_splitFive.comp continuous_snd)))
  have hξ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ (splitFive p.2).1 :=
    continuous_fst.comp (continuous_splitFive.comp continuous_snd)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((PiLp.continuous_apply 2 _ 0).comp hξ).sub ((PiLp.continuous_apply 2 _ 0).comp hη)
  · exact ((PiLp.continuous_apply 2 _ 1).comp hξ).sub ((PiLp.continuous_apply 2 _ 1).comp hη)
  · exact ((PiLp.continuous_apply 2 _ 2).comp hξ).sub ((PiLp.continuous_apply 2 _ 2).comp hη)
  · exact (hQ₁.comp hξ).sub (hQ₁.comp hη)
  · exact (hQ₂.comp hξ).sub (hQ₂.comp hη)

@[fun_prop]
theorem continuous_frozenDiffPhaseMap {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Continuous Q₁) (hQ₂ : Continuous Q₂) (m : Fin 3) (t : ℝ) :
    Continuous (frozenDiffPhaseMap Q₁ Q₂ m t) :=
  (continuous_frozenDiffPhaseMap_uncurry hQ₁ hQ₂ m).comp (continuous_const.prodMk continuous_id)

private noncomputable def splitFstCLM :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ _ _).comp splitFiveCLE.toContinuousLinearMap

private noncomputable def insertZeroCLM (m : Fin 3) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((coordSplitCLE m).symm.toContinuousLinearMap.comp
    ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp splitFiveCLE.toContinuousLinearMap)

private theorem insertCoord_eq_add_insertZeroCLM (m : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    insertCoord m t (splitFive z).2 = insertCoord m t 0 + insertZeroCLM m z := by
  ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i <;> simp [insertZeroCLM]

private noncomputable def frozenDiffPhaseFDeriv (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (m : Fin 3) (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  let ξ := (splitFive z).1; let η := insertCoord m t (splitFive z).2
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i ↦ match i with
      | ⟨0, _⟩ => (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).comp (splitFstCLM - insertZeroCLM m)
      | ⟨1, _⟩ => (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).comp (splitFstCLM - insertZeroCLM m)
      | ⟨2, _⟩ => (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).comp (splitFstCLM - insertZeroCLM m)
      | ⟨3, _⟩ => (fderiv ℝ Q₁ ξ).comp splitFstCLM - (fderiv ℝ Q₁ η).comp (insertZeroCLM m)
      | ⟨4, _⟩ => (fderiv ℝ Q₂ ξ).comp splitFstCLM - (fderiv ℝ Q₂ η).comp (insertZeroCLM m)

private theorem hasFDerivAt_frozenDiffPhaseMap {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {m : Fin 3} {t : ℝ} {z : EuclideanSpace ℝ (Fin 5)}
    (hQ₁ξ : DifferentiableAt ℝ Q₁ (splitFive z).1)
    (hQ₁η : DifferentiableAt ℝ Q₁ (insertCoord m t (splitFive z).2))
    (hQ₂ξ : DifferentiableAt ℝ Q₂ (splitFive z).1)
    (hQ₂η : DifferentiableAt ℝ Q₂ (insertCoord m t (splitFive z).2)) :
    HasFDerivAt (frozenDiffPhaseMap Q₁ Q₂ m t) (frozenDiffPhaseFDeriv Q₁ Q₂ m t z) z := by
  have hξ : HasFDerivAt (fun w ↦ (splitFive w).1) splitFstCLM z := splitFstCLM.hasFDerivAt
  have hη : HasFDerivAt (fun w ↦ insertCoord m t (splitFive w).2) (insertZeroCLM m) z := by
    rw [show (fun w ↦ insertCoord m t (splitFive w).2) =
      fun w ↦ insertCoord m t 0 + insertZeroCLM m w from
      funext (insertCoord_eq_add_insertZeroCLM m t)]
    exact (insertZeroCLM m).hasFDerivAt.const_add (insertCoord m t 0)
  have hsub := hξ.sub hη
  refine (PiLp.hasFDerivAt_toLp 2 _).comp z (hasFDerivAt_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.hasFDerivAt_apply 2 _ 0).comp z hsub
  · exact (PiLp.hasFDerivAt_apply 2 _ 1).comp z hsub
  · exact (PiLp.hasFDerivAt_apply 2 _ 2).comp z hsub
  · exact (hQ₁ξ.hasFDerivAt.comp z hξ).sub (hQ₁η.hasFDerivAt.comp z hη)
  · exact (hQ₂ξ.hasFDerivAt.comp z hξ).sub (hQ₂η.hasFDerivAt.comp z hη)

/-- The signed Jacobian determinant identity for `frozenDiffPhaseMap Q₁ Q₂ m t`. -/
theorem det_fderiv_frozenDiffPhaseMap {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Differentiable ℝ Q₁) (hQ₂ : Differentiable ℝ Q₂) (m : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    (fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det =
      (fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single (m.succAbove 0) 1) -
          fderiv ℝ Q₁ (insertCoord m t (splitFive z).2) (EuclideanSpace.single (m.succAbove 0) 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single (m.succAbove 1) 1) -
          fderiv ℝ Q₂ (insertCoord m t (splitFive z).2)
            (EuclideanSpace.single (m.succAbove 1) 1)) -
        (fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single (m.succAbove 1) 1) -
          fderiv ℝ Q₁ (insertCoord m t (splitFive z).2)
            (EuclideanSpace.single (m.succAbove 1) 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single (m.succAbove 0) 1) -
          fderiv ℝ Q₂ (insertCoord m t (splitFive z).2)
            (EuclideanSpace.single (m.succAbove 0) 1)) := by
  classical
  rw [(hasFDerivAt_frozenDiffPhaseMap (hQ₁ _) (hQ₁ _) (hQ₂ _) (hQ₂ _)).fderiv]
  set DF := frozenDiffPhaseFDeriv Q₁ Q₂ m t z
  set ξ := (splitFive z).1; set η := insertCoord m t (splitFive z).2
  set b := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  set M : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix b b DF.toLinearMap
  have hdet : LinearMap.det DF.toLinearMap = (M.submatrix (finSumFinEquiv (m := 3) (n := 2))
      (finSumFinEquiv (m := 3) (n := 2))).det := by
    rw [← LinearMap.det_toMatrix b DF.toLinearMap,
      det_submatrix_equiv_self (finSumFinEquiv (m := 3) (n := 2)) M]
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = m.succAbove j then -1 else 0
  let C : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i k ↦
    if i = 0 then fderiv ℝ Q₁ ξ (EuclideanSpace.single k 1)
    else fderiv ℝ Q₂ ξ (EuclideanSpace.single k 1)
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then -fderiv ℝ Q₁ η (EuclideanSpace.single (m.succAbove j) 1)
    else -fderiv ℝ Q₂ η (EuclideanSpace.single (m.succAbove j) 1)
  have hs_c (k : Fin 3) : splitFstCLM (EuclideanSpace.single (Fin.castAdd 2 k) (1 : ℝ)) =
      EuclideanSpace.single k 1 := by
    ext i; fin_cases k <;> fin_cases i <;> simp [splitFstCLM, splitFive_fst_apply]
  have hs_n (j : Fin 2) : splitFstCLM (EuclideanSpace.single (Fin.natAdd 3 j) (1 : ℝ)) = 0 := by
    ext i; fin_cases j <;> fin_cases i <;> simp [splitFstCLM, splitFive_fst_apply]
  have hi_c (k : Fin 3) :
      insertZeroCLM m (EuclideanSpace.single (Fin.castAdd 2 k) (1 : ℝ)) = 0 := by
    ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i
    · fin_cases k <;> simp [insertZeroCLM]
    · fin_cases j <;> fin_cases k <;> simp [insertZeroCLM]
  have hi_n (j : Fin 2) : insertZeroCLM m (EuclideanSpace.single (Fin.natAdd 3 j) (1 : ℝ)) =
      EuclideanSpace.single (m.succAbove j) 1 := by
    ext i; fin_cases j <;> refine Fin.succAboveCases m ?_ (fun r ↦ ?_) i
    · simp [insertZeroCLM, (Fin.succAbove_ne m 0).symm]
    · fin_cases r <;> simp [insertZeroCLM, (m.succAbove_right_injective).eq_iff]
    · simp [insertZeroCLM, (Fin.succAbove_ne m 1).symm]
    · fin_cases r <;> simp [insertZeroCLM, (m.succAbove_right_injective).eq_iff]
  have hM : M.submatrix (finSumFinEquiv (m := 3) (n := 2))
      (finSumFinEquiv (m := 3) (n := 2)) = Matrix.fromBlocks 1 B C D := by
    ext i j
    have hE (a c : Fin 5) : M a c = DF (EuclideanSpace.single c 1) a := by
      simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rcases i with i₃ | i₂ <;> rcases j with j₃ | j₂
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, fromBlocks_apply₁₁, Matrix.one_apply]
      rw [hE]; fin_cases i₃ <;> simp [DF, frozenDiffPhaseFDeriv, hs_c,
        hi_c, PiLp.single_apply, eq_comm]
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        fromBlocks_apply₁₂, B, Matrix.of_apply]
      rw [hE]; fin_cases i₃ <;>
        simp [DF, frozenDiffPhaseFDeriv, hs_n, hi_n, PiLp.single_apply] <;> split_ifs <;> simp
    · simp only [submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        fromBlocks_apply₂₁, C, Matrix.of_apply]
      rw [hE]; fin_cases i₂ <;> simp [DF, frozenDiffPhaseFDeriv, hs_c, hi_c, ξ]
    · simp only [submatrix_apply, finSumFinEquiv_apply_right, fromBlocks_apply₂₂,
        D, Matrix.of_apply]
      rw [hE]; fin_cases i₂ <;> simp [DF, frozenDiffPhaseFDeriv, hs_n, hi_n, η]
  have hCB (i j : Fin 2) : (C * B) i j = -C i (m.succAbove j) := by simp [Matrix.mul_apply, B]
  change LinearMap.det DF.toLinearMap = _
  rw [hdet, hM, Matrix.det_fromBlocks_one₁₁, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, hCB, C, D, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- The absolute Jacobian determinant identity for `frozenDiffPhaseMap Q₁ Q₂ m t`
(`\eqref{determinant}`). -/
theorem abs_det_fderiv_frozenDiffPhaseMap {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Differentiable ℝ Q₁) (hQ₂ : Differentiable ℝ Q₂) (m : Fin 3) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det| =
      |(fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single (m.succAbove 0) 1) -
          fderiv ℝ Q₁ (insertCoord m t (splitFive z).2) (EuclideanSpace.single (m.succAbove 0) 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single (m.succAbove 1) 1) -
          fderiv ℝ Q₂ (insertCoord m t (splitFive z).2)
            (EuclideanSpace.single (m.succAbove 1) 1)) -
        (fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single (m.succAbove 1) 1) -
          fderiv ℝ Q₁ (insertCoord m t (splitFive z).2)
            (EuclideanSpace.single (m.succAbove 1) 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single (m.succAbove 0) 1) -
          fderiv ℝ Q₂ (insertCoord m t (splitFive z).2)
            (EuclideanSpace.single (m.succAbove 0) 1))| :=
  congrArg abs (det_fderiv_frozenDiffPhaseMap hQ₁ hQ₂ m t z)

/-- Specialization of `abs_det_fderiv_frozenDiffPhaseMap` at `m = 0` (freezing `η₀ = t`). -/
theorem abs_det_fderiv_frozenDiffPhaseMap_zero {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Differentiable ℝ Q₁) (hQ₂ : Differentiable ℝ Q₂) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ 0 t) z).det| =
      |(fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single 1 1) -
          fderiv ℝ Q₁ (insertCoord 0 t (splitFive z).2) (EuclideanSpace.single 1 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single 2 1) -
          fderiv ℝ Q₂ (insertCoord 0 t (splitFive z).2) (EuclideanSpace.single 2 1)) -
        (fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single 2 1) -
          fderiv ℝ Q₁ (insertCoord 0 t (splitFive z).2) (EuclideanSpace.single 2 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single 1 1) -
          fderiv ℝ Q₂ (insertCoord 0 t (splitFive z).2) (EuclideanSpace.single 1 1))| :=
  abs_det_fderiv_frozenDiffPhaseMap hQ₁ hQ₂ 0 t z

/-- Specialization of `abs_det_fderiv_frozenDiffPhaseMap` at `m = 1` (freezing `η₁ = t`). -/
theorem abs_det_fderiv_frozenDiffPhaseMap_one {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Differentiable ℝ Q₁) (hQ₂ : Differentiable ℝ Q₂) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ 1 t) z).det| =
      |(fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single 0 1) -
          fderiv ℝ Q₁ (insertCoord 1 t (splitFive z).2) (EuclideanSpace.single 0 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single 2 1) -
          fderiv ℝ Q₂ (insertCoord 1 t (splitFive z).2) (EuclideanSpace.single 2 1)) -
        (fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single 2 1) -
          fderiv ℝ Q₁ (insertCoord 1 t (splitFive z).2) (EuclideanSpace.single 2 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single 0 1) -
          fderiv ℝ Q₂ (insertCoord 1 t (splitFive z).2) (EuclideanSpace.single 0 1))| :=
  abs_det_fderiv_frozenDiffPhaseMap hQ₁ hQ₂ 1 t z

/-- Specialization of `abs_det_fderiv_frozenDiffPhaseMap` at `m = 2` (freezing `η₂ = t`). -/
theorem abs_det_fderiv_frozenDiffPhaseMap_two {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Differentiable ℝ Q₁) (hQ₂ : Differentiable ℝ Q₂) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 5)) :
    |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ 2 t) z).det| =
      |(fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single 0 1) -
          fderiv ℝ Q₁ (insertCoord 2 t (splitFive z).2) (EuclideanSpace.single 0 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single 1 1) -
          fderiv ℝ Q₂ (insertCoord 2 t (splitFive z).2) (EuclideanSpace.single 1 1)) -
        (fderiv ℝ Q₁ (splitFive z).1 (EuclideanSpace.single 1 1) -
          fderiv ℝ Q₁ (insertCoord 2 t (splitFive z).2) (EuclideanSpace.single 1 1)) *
        (fderiv ℝ Q₂ (splitFive z).1 (EuclideanSpace.single 0 1) -
          fderiv ℝ Q₂ (insertCoord 2 t (splitFive z).2) (EuclideanSpace.single 0 1))| :=
  abs_det_fderiv_frozenDiffPhaseMap hQ₁ hQ₂ 2 t z

end FrozenPhaseMap

section PlancherelBound

/-- Oscillatory extension operator associated to the codimension-two graph
`ξ ↦ (ξ, Q₁ ξ, Q₂ ξ)` over `K ⊆ ℝ³`. -/
noncomputable def oscExtOp (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℂ :=
  ∫ ξ in K, Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 +
    x 3 * Q₁ ξ + x 4 * Q₂ ξ : ℝ)) * f ξ

theorem oscExtOp_def (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    oscExtOp Q₁ Q₂ K f x =
      ∫ ξ in K, Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 +
        x 3 * Q₁ ξ + x 4 * Q₂ ξ : ℝ)) * f ξ := rfl

private lemma integrableOn_oscExtOp_integrand {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Continuous Q₁) (hQ₂ : Continuous Q₂) {K : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IntegrableOn f K) (x : EuclideanSpace ℝ (Fin 5)) :
    IntegrableOn (fun ξ ↦ Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 +
      x 3 * Q₁ ξ + x 4 * Q₂ ξ : ℝ)) * f ξ) K := by
  have hph : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (Complex.I *
      (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 + x 3 * Q₁ ξ + x 4 * Q₂ ξ : ℝ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
  refine hf.norm.mono (hph.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- The oscillatory extension operator `oscExtOp Q₁ Q₂ K f` is continuous whenever `Q₁`, `Q₂` are
continuous and `f` is integrable on `K`. -/
theorem continuous_oscExtOp {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Continuous Q₁) (hQ₂ : Continuous Q₂) {K : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IntegrableOn f K) :
    Continuous (oscExtOp Q₁ Q₂ K f) := by
  refine continuous_of_dominated
    (fun x ↦ (integrableOn_oscExtOp_integrand hQ₁ hQ₂ hf x).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ?_) hf.norm
    (Filter.Eventually.of_forall fun _ ↦ ?_)
  · rw [Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))).mul continuous_const

/-- `oscExtOp` vanishes when the integration set has measure zero. -/
theorem oscExtOp_eq_zero_of_measure_zero (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : volume K = 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 5)) :
    oscExtOp Q₁ Q₂ K f x = 0 := by simp [oscExtOp, Measure.restrict_eq_zero.2 hK]

private lemma measurableSet_cylinder {m : Fin 3} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hIm : MeasurableSet I_m)
    (hIhat : MeasurableSet I_hat) :
    MeasurableSet {η : EuclideanSpace ℝ (Fin 3) | η m ∈ I_m ∧ dropCoord m η ∈ I_hat} := by
  rw [show {η : EuclideanSpace ℝ (Fin 3) | η m ∈ I_m ∧ dropCoord m η ∈ I_hat} =
    coordSplitCLE m ⁻¹' (I_m ×ˢ I_hat) from by ext; simp]
  exact (hIm.prod hIhat).preimage (coordSplitCLE m).continuous.measurable

private lemma measurePreserving_splitFive_joinFiveSet
    {τ : Set (EuclideanSpace ℝ (Fin 3))} {I_hat : Set (EuclideanSpace ℝ (Fin 2))}
    (hτm : MeasurableSet τ) (hIhat_m : MeasurableSet I_hat) :
    MeasurePreserving splitFive (volume.restrict (joinFiveSet τ I_hat))
      ((volume.restrict τ).prod (volume.restrict I_hat)) := by
  have heq := measurePreserving_splitFive.restrict_preimage (hτm.prod hIhat_m)
  rwa [show splitFive ⁻¹' (τ ×ˢ I_hat) = joinFiveSet τ I_hat from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict] at heq

private lemma measurePreserving_insertCoord_cylinder {m : Fin 3}
    {τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hIm_m : MeasurableSet I_m)
    (hIhat_m : MeasurableSet I_hat) (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}) :
    MeasurePreserving (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ insertCoord m q.1 q.2)
      ((volume.restrict I_m).prod (volume.restrict I_hat)) (volume.restrict τ') := by
  have hpre : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ insertCoord m q.1 q.2) ⁻¹' τ' =
      I_m ×ˢ I_hat := by ext ⟨t, y⟩; simp [hτ']
  have hr := (measurePreserving_insertCoord m).restrict_preimage
    (hτ' ▸ measurableSet_cylinder hIm_m hIhat_m)
  rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hr

private noncomputable def freezeProdCLE (m : Fin 3) :
    (ℝ × EuclideanSpace ℝ (Fin 5)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ((splitFive p.2).1, insertCoord m p.1 (splitFive p.2).2)
      invFun := fun q ↦ (q.2 m, joinFive (q.1, dropCoord m q.2))
      map_add' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
        (by ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i <;> simp)
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> rfl)
        (by ext i; refine Fin.succAboveCases m ?_ (fun j ↦ ?_) i <;> simp)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp) }

@[simp]
private lemma freezeProdCLE_apply (m : Fin 3) (t : ℝ) (z : EuclideanSpace ℝ (Fin 5)) :
    freezeProdCLE m (t, z) = ((splitFive z).1, insertCoord m t (splitFive z).2) := rfl

private lemma measurePreserving_freezeProdCLE (m : Fin 3) :
    MeasurePreserving (freezeProdCLE m) volume volume := by
  have h1 : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦ (p.1, splitFive p.2))
      volume volume := (MeasurePreserving.id volume).prod measurePreserving_splitFive
  have h2 : MeasurePreserving
      (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) ↦
        (q.2.1, (q.1, q.2.2))) volume volume :=
    (measurePreserving_prodAssoc volume volume volume).comp
      (((Measure.measurePreserving_swap).prod (MeasurePreserving.id _)).comp
        (measurePreserving_prodAssoc volume volume volume).symm)
  have h3 : MeasurePreserving
      (fun r : EuclideanSpace ℝ (Fin 3) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦
        (r.1, insertCoord m r.2.1 r.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_insertCoord m)
  exact (h3.comp (h2.comp h1)).congr (freezeProdCLE m).continuous.measurable
    (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ rfl)

private lemma measurePreserving_freezeProdCLE_cylinder {m : Fin 3}
    {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτm : MeasurableSet τ)
    (hIm_m : MeasurableSet I_m) (hIhat_m : MeasurableSet I_hat)
    (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}) :
    MeasurePreserving (freezeProdCLE m)
      ((volume.restrict I_m).prod (volume.restrict (joinFiveSet τ I_hat)))
      ((volume.restrict τ).prod (volume.restrict τ')) := by
  have hpre : freezeProdCLE m ⁻¹' (τ ×ˢ τ') = I_m ×ˢ joinFiveSet τ I_hat := by
    ext ⟨t, z⟩; simp [hτ']; tauto
  have hr := (measurePreserving_freezeProdCLE m).restrict_preimage
    (hτm.prod (hτ' ▸ measurableSet_cylinder hIm_m hIhat_m))
  rwa [hpre, Measure.volume_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict] at hr

private lemma inner_frozenDiffPhaseMap (Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (m : Fin 3)
    (t : ℝ) (x z : EuclideanSpace ℝ (Fin 5)) :
    ⟪x, frozenDiffPhaseMap Q₁ Q₂ m t z⟫ =
      (x 0 * (splitFive z).1 0 + x 1 * (splitFive z).1 1 + x 2 * (splitFive z).1 2 +
          x 3 * Q₁ (splitFive z).1 + x 4 * Q₂ (splitFive z).1) -
        (x 0 * insertCoord m t (splitFive z).2 0 + x 1 * insertCoord m t (splitFive z).2 1 +
          x 2 * insertCoord m t (splitFive z).2 2 + x 3 * Q₁ (insertCoord m t (splitFive z).2) +
          x 4 * Q₂ (insertCoord m t (splitFive z).2)) := by
  have h0 : frozenDiffPhaseMap Q₁ Q₂ m t z 0 =
      (splitFive z).1 0 - insertCoord m t (splitFive z).2 0 := by
    simpa using frozenDiffPhaseMap_apply_castAdd Q₁ Q₂ m t z 0
  have h1 : frozenDiffPhaseMap Q₁ Q₂ m t z 1 =
      (splitFive z).1 1 - insertCoord m t (splitFive z).2 1 := by
    simpa using frozenDiffPhaseMap_apply_castAdd Q₁ Q₂ m t z 1
  have h2 : frozenDiffPhaseMap Q₁ Q₂ m t z 2 =
      (splitFive z).1 2 - insertCoord m t (splitFive z).2 2 := by
    simpa using frozenDiffPhaseMap_apply_castAdd Q₁ Q₂ m t z 2
  simp only [PiLp.inner_apply, Fin.sum_univ_five, RCLike.inner_apply, conj_trivial,
    Fin.isValue, h0, h1, h2, frozenDiffPhaseMap_apply_three, frozenDiffPhaseMap_apply_four]
  ring

private lemma oscExtOp_mul_star_eq_integral {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Continuous Q₁) (hQ₂ : Continuous Q₂) {m : Fin 3}
    {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hIm_m : MeasurableSet I_m)
    (hIhat_m : MeasurableSet I_hat) (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : IntegrableOn f τ) (hg : IntegrableOn g τ')
    (x : EuclideanSpace ℝ (Fin 5)) :
    oscExtOp Q₁ Q₂ τ f x * star (oscExtOp Q₁ Q₂ τ' g x) =
      ∫ t in I_m, ∫ z in joinFiveSet τ I_hat,
        Complex.exp (Complex.I * ⟪x, frozenDiffPhaseMap Q₁ Q₂ m t z⟫) *
          (f (splitFive z).1 * star (g (insertCoord m t (splitFive z).2))) := by
  let Kf : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦ Complex.exp (Complex.I *
    (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 + x 3 * Q₁ ξ + x 4 * Q₂ ξ : ℝ)) * f ξ
  let Kg : EuclideanSpace ℝ (Fin 3) → ℂ := fun η ↦ Complex.exp (-(Complex.I *
    (x 0 * η 0 + x 1 * η 1 + x 2 * η 2 + x 3 * Q₁ η + x 4 * Q₂ η : ℝ))) * star (g η)
  have hstar : star (oscExtOp Q₁ Q₂ τ' g x) = ∫ η in τ', Kg η := by
    simp only [oscExtOp, Complex.star_def, ← integral_conj]
    refine setIntegral_congr_fun (hτ' ▸ measurableSet_cylinder hIm_m hIhat_m) fun η _ ↦ ?_
    simp [Kg, ← Complex.exp_conj, Complex.conj_ofReal]
  have hKf := integrableOn_oscExtOp_integrand hQ₁ hQ₂ hf x
  have hKg : IntegrableOn Kg τ' := by
    have hph : Continuous fun η : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (-(Complex.I *
        (x 0 * η 0 + x 1 * η 1 + x 2 * η 2 + x 3 * Q₁ η + x 4 * Q₂ η : ℝ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).neg)
    refine hg.norm.mono (hph.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun η ↦ ?_)
    have hneg : -(Complex.I * (x 0 * η 0 + x 1 * η 1 + x 2 * η 2 +
        x 3 * Q₁ η + x 4 * Q₂ η : ℝ)) = Complex.I * (-(x 0 * η 0 + x 1 * η 1 +
        x 2 * η 2 + x 3 * Q₁ η + x 4 * Q₂ η) : ℝ) := by push_cast; ring
    dsimp only [Kg]
    rw [Complex.norm_mul, hneg, Complex.norm_exp_I_mul_ofReal, one_mul, norm_star,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hprod : oscExtOp Q₁ Q₂ τ f x * star (oscExtOp Q₁ Q₂ τ' g x) =
      ∫ q in τ ×ˢ τ', Kf q.1 * Kg q.2 := by
    rw [hstar]; change (∫ ξ in τ, Kf ξ) * (∫ η in τ', Kg η) = _
    rw [Measure.volume_eq_prod, setIntegral_prod_mul]
  have hpre : freezeProdCLE m ⁻¹' (τ ×ˢ τ') = I_m ×ˢ joinFiveSet τ I_hat := by
    ext ⟨t, z⟩; simp [hτ']; tauto
  have hemb := (freezeProdCLE m).toHomeomorph.measurableEmbedding
  have hint_prod : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Kf q.1 * Kg q.2) (τ ×ˢ τ') := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hKf.mul_prod hKg
  have hint_fz : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦
      Kf (freezeProdCLE m p).1 * Kg (freezeProdCLE m p).2) (I_m ×ˢ joinFiveSet τ I_hat) :=
    hpre ▸ ((measurePreserving_freezeProdCLE m).integrableOn_comp_preimage hemb).2 hint_prod
  rw [hprod, ← (measurePreserving_freezeProdCLE m).setIntegral_preimage_emb hemb _ (τ ×ˢ τ'),
    hpre, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hint_fz; rw [setIntegral_prod _ hint_fz]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
  change Kf (splitFive z).1 * Kg (insertCoord m t (splitFive z).2) = _
  dsimp only [Kf, Kg]; rw [mul_mul_mul_comm, ← Complex.exp_add, inner_frozenDiffPhaseMap]
  congr 2; push_cast; ring

private lemma slice_eLpNorm_eq_of_good {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : Differentiable ℝ Q₁) (hQ₂ : Differentiable ℝ Q₂) {m : Fin 3}
    {τ : Set (EuclideanSpace ℝ (Fin 3))} {I_hat : Set (EuclideanSpace ℝ (Fin 2))}
    (hτm : MeasurableSet τ) (hIhat_m : MeasurableSet I_hat)
    (hτ_fin : volume τ < ∞) (hIhat_fin : volume I_hat < ∞)
    {t : ℝ} {S_t : Set (EuclideanSpace ℝ (Fin 5))} (hS_sub : S_t ⊆ joinFiveSet τ I_hat)
    (hS_m : MeasurableSet S_t) (hS_null : volume (joinFiveSet τ I_hat \ S_t) = 0)
    (hinj : InjOn (frozenDiffPhaseMap Q₁ Q₂ m t) S_t)
    (hdet : ∀ z ∈ S_t, (fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : MemLp f 2 (volume.restrict τ))
    (hg_t : MemLp (fun y ↦ g (insertCoord m t y)) 2 (volume.restrict I_hat))
    (hD_fin : ∫⁻ z in S_t, ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) *
      ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
        ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det| < ⊤) :
    eLpNorm (fun x ↦ ∫ z in joinFiveSet τ I_hat,
      Complex.exp (Complex.I * ⟪x, frozenDiffPhaseMap Q₁ Q₂ m t z⟫) *
        (f (splitFive z).1 * star (g (insertCoord m t (splitFive z).2)))) 2 volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ)) *
        (∫⁻ z in S_t, ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) *
          ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
            ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|) ^ (1 / 2 : ℝ) := by
  classical
  let Φ := frozenDiffPhaseMap Q₁ Q₂ m t
  let h_t : EuclideanSpace ℝ (Fin 5) → ℂ := fun z ↦
    f (splitFive z).1 * star (g (insertCoord m t (splitFive z).2))
  let J : EuclideanSpace ℝ (Fin 5) → ℝ := fun z ↦ |(fderiv ℝ Φ z).det|
  have hΦ' : ∀ z ∈ S_t, HasFDerivWithinAt Φ (fderiv ℝ Φ z) S_t z := fun z _ ↦
    ((hasFDerivAt_frozenDiffPhaseMap (hQ₁ _) (hQ₁ _) (hQ₂ _)
      (hQ₂ _)).differentiableAt).hasFDerivAt.hasFDerivWithinAt
  have hfinτ : IsFiniteMeasure (volume.restrict τ) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hτ_fin⟩
  have hfinIhat : IsFiniteMeasure (volume.restrict I_hat) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hIhat_fin⟩
  have hg_star_int : IntegrableOn (fun y ↦ star (g (insertCoord m t y))) I_hat := by
    have hgi := hg_t.integrable one_le_two
    refine hgi.norm.mono (continuous_star.comp_aestronglyMeasurable hgi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    rw [norm_star, Real.norm_of_nonneg (norm_nonneg _)]
  have h_ht_int_join : IntegrableOn h_t (joinFiveSet τ I_hat) :=
    (measurePreserving_splitFive_joinFiveSet hτm hIhat_m).integrable_comp_of_integrable
      ((hf.integrable one_le_two).mul_prod hg_star_int)
  have hrestrict_eq : volume.restrict (joinFiveSet τ I_hat) = volume.restrict S_t :=
    Measure.restrict_congr_set (ae_eq_set.2 ⟨hS_null,
      measure_mono_null (Set.sdiff_eq_empty.2 hS_sub).subset measure_empty⟩)
  let invΦ := Function.invFunOn Φ S_t
  let F : EuclideanSpace ℝ (Fin 5) → ℂ :=
    (Φ '' S_t).indicator fun u ↦ (J (invΦ u))⁻¹ • h_t (invΦ u)
  have hF_apply {z : EuclideanSpace ℝ (Fin 5)} (hz : z ∈ S_t) : F (Φ z) = (J z)⁻¹ • h_t z := by
    have hinv : invΦ (Φ z) = z :=
      hinj (Function.invFunOn_apply_mem hz) hz (Function.invFunOn_apply_eq hz)
    simp [F, indicator_of_mem (mem_image_of_mem Φ hz), hinv]
  have hJF_eq : EqOn (fun z ↦ J z • F (Φ z)) h_t S_t := fun z hz ↦ by
    dsimp only; rw [hF_apply hz, smul_smul, mul_inv_cancel₀ (abs_pos.2 (hdet z hz)).ne', one_smul]
  have hImg_meas : MeasurableSet (Φ '' S_t) := measurable_image_of_fderivWithin hS_m hΦ' hinj
  have hF_int : Integrable F := by
    have hF_intOn : IntegrableOn F (Φ '' S_t) :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_m hΦ' hinj F).2
        ((h_ht_int_join.mono_set hS_sub).congr_fun hJF_eq.symm hS_m)
    rw [← (show (Φ '' S_t).indicator F = F from
      funext fun u ↦ by by_cases hu : u ∈ Φ '' S_t <;> simp [F, hu])]
    exact (integrable_indicator_iff hImg_meas).2 hF_intOn
  have hG_eq_fourier (x : EuclideanSpace ℝ (Fin 5)) :
      (∫ z in joinFiveSet τ I_hat, Complex.exp (Complex.I * ⟪x, Φ z⟫) * h_t z) =
        𝓕 F ((-(2 * Real.pi))⁻¹ • x) := by
    have h1 : (∫ z in joinFiveSet τ I_hat, Complex.exp (Complex.I * ⟪x, Φ z⟫) * h_t z) =
        ∫ z in S_t, J z • (Complex.exp (Complex.I * ⟪x, Φ z⟫) * F (Φ z)) := by
      rw [hrestrict_eq]; refine setIntegral_congr_fun hS_m fun z hz ↦ ?_
      have hJ := hJF_eq hz; dsimp only at hJ; rw [← hJ, mul_smul_comm]
    rw [h1, ← integral_image_eq_integral_abs_det_fderiv_smul volume hS_m hΦ' hinj
      (fun u ↦ Complex.exp (Complex.I * ⟪x, u⟫) * F u)]
    have h2 : ∫ u in Φ '' S_t, Complex.exp (Complex.I * ⟪x, u⟫) * F u =
        ∫ u, Complex.exp (Complex.I * ⟪x, u⟫) * F u := by
      rw [← integral_indicator hImg_meas]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        by_cases hu : u ∈ Φ '' S_t <;> simp [F, hu])
    rw [h2, Real.fourier_eq]; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hexp : (𝐞 (-⟪u, (-(2 * Real.pi))⁻¹ • x⟫) : ℂ) = Complex.exp (Complex.I * ⟪x, u⟫) := by
      rw [inv_neg, neg_smul, inner_neg_right, neg_neg,
        ← TauCeti.exp_inner_mul_I_eq_fourierChar u x, real_inner_comm, mul_comm]
    dsimp only; rw [Circle.smul_def, hexp, smul_eq_mul]
  have heLp_F_sq : ∫⁻ u, ‖F u‖ₑ ^ (2 : ℝ) =
      ∫⁻ z in S_t, ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) *
        ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) / ENNReal.ofReal (J z) := by
    have h_ind : (fun u ↦ ‖F u‖ₑ ^ (2 : ℝ)) =
        (Φ '' S_t).indicator (fun u ↦ ‖F u‖ₑ ^ (2 : ℝ)) := by
      ext u; by_cases hu : u ∈ Φ '' S_t <;> simp [F, hu]
    rw [h_ind, lintegral_indicator hImg_meas,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_m hΦ' hinj]
    refine setLIntegral_congr_fun hS_m fun z hz ↦ ?_; rw [hF_apply hz]
    have hJpos : 0 < J z := abs_pos.2 (hdet z hz)
    have hcancel : ENNReal.ofReal (J z) * ((ENNReal.ofReal (J z))⁻¹ ^ (2 : ℝ)) =
        (ENNReal.ofReal (J z))⁻¹ := by
      rw [ENNReal.rpow_two, sq, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hJpos).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hJpos),
      ENNReal.ofReal_inv_of_pos hJpos, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
    change (ENNReal.ofReal (J z) * (ENNReal.ofReal (J z))⁻¹ ^ (2 : ℝ)) * ‖h_t z‖ₑ ^ (2 : ℝ) = _
    rw [hcancel, mul_comm, div_eq_mul_inv]
    simp only [h_t, ENNReal.rpow_two, eNorm_mul, mul_pow]; congr 2; simp [eNorm_eq_nnNorm]
  have hF_memLp : MemLp F 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      hF_int.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, heLp_F_sq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hD_fin.ne
  rw [funext hG_eq_fourier, Measure.eLpNorm_comp_inv_smul volume (𝓕 F)
      (neg_ne_zero.2 Real.two_pi_pos.ne') 2,
    hF_int.eLpNorm_fourier_two_eq hF_memLp, finrank_euclideanSpace_fin,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      hF_int.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, abs_neg, abs_of_pos Real.two_pi_pos, Nat.cast_ofNat]
  rw [heLp_F_sq]

private lemma aestronglyMeasurable_prod_slice_integral
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hQ₁ : Continuous Q₁) (hQ₂ : Continuous Q₂)
    {m : Fin 3} {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτm : MeasurableSet τ)
    (hIm_m : MeasurableSet I_m) (hIhat_m : MeasurableSet I_hat)
    (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : AEStronglyMeasurable f (volume.restrict τ))
    (hg : AEStronglyMeasurable g (volume.restrict τ')) :
    AEStronglyMeasurable (Function.uncurry fun x t ↦
      ∫ z in joinFiveSet τ I_hat,
        Complex.exp (Complex.I * ⟪x, frozenDiffPhaseMap Q₁ Q₂ m t z⟫) *
          (f (splitFive z).1 * star (g (insertCoord m t (splitFive z).2))))
      (volume.prod (volume.restrict I_m)) := by
  let μ₁ := (volume : Measure (EuclideanSpace ℝ (Fin 5))).prod (volume.restrict I_m)
  let ν₁ := volume.restrict (joinFiveSet τ I_hat)
  have hsplit_mp := measurePreserving_splitFive_joinFiveSet hτm hIhat_m
  have hphase_cont : Continuous fun p : (EuclideanSpace ℝ (Fin 5) × ℝ) × EuclideanSpace ℝ (Fin 5) ↦
      Complex.exp (Complex.I * ⟪p.1.1, frozenDiffPhaseMap Q₁ Q₂ m p.1.2 p.2⟫) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_fst.comp continuous_fst).inner
        ((continuous_frozenDiffPhaseMap_uncurry hQ₁ hQ₂ m).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))
  have hf_qmp : QuasiMeasurePreserving
      (fun p : (EuclideanSpace ℝ (Fin 5) × ℝ) × EuclideanSpace ℝ (Fin 5) ↦ (splitFive p.2).1)
      (μ₁.prod ν₁) (volume.restrict τ) :=
    (Measure.quasiMeasurePreserving_fst.comp hsplit_mp.quasiMeasurePreserving).comp
      Measure.quasiMeasurePreserving_snd
  have hg_qmp : QuasiMeasurePreserving
      (fun p : (EuclideanSpace ℝ (Fin 5) × ℝ) × EuclideanSpace ℝ (Fin 5) ↦
        insertCoord m p.1.2 (splitFive p.2).2)
      (μ₁.prod ν₁) (volume.restrict τ') :=
    (measurePreserving_insertCoord_cylinder hIm_m hIhat_m hτ').quasiMeasurePreserving.comp
      (((MeasurePreserving.id _).quasiMeasurePreserving.prodMap
        (Measure.quasiMeasurePreserving_snd.comp hsplit_mp.quasiMeasurePreserving)).comp
        (Measure.quasiMeasurePreserving_snd.comp
          (measurePreserving_prodAssoc volume (volume.restrict I_m) ν₁).quasiMeasurePreserving))
  exact (hphase_cont.aestronglyMeasurable.mul ((hf.comp_quasiMeasurePreserving hf_qmp).mul
    ((continuous_star.comp_aestronglyMeasurable hg).comp_quasiMeasurePreserving
      hg_qmp))).integral_prod_right'

private lemma aemeasurable_slice_weighted_enorm {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : ContDiff ℝ 1 Q₁) (hQ₂ : ContDiff ℝ 1 Q₂) {m : Fin 3}
    {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτm : MeasurableSet τ)
    (hIm_m : MeasurableSet I_m) (hIhat_m : MeasurableSet I_hat)
    (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {S : ℝ → Set (EuclideanSpace ℝ (Fin 5))}
    (hS_joint : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 5) | p.2 ∈ S p.1})
    (hS_sub : ∀ t ∈ I_m, S t ⊆ joinFiveSet τ I_hat) {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict τ))
    (hg : AEStronglyMeasurable g (volume.restrict τ')) :
    AEMeasurable (fun t ↦ ∫⁻ z in S t,
      ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
        ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|)
      (volume.restrict I_m) := by
  have hfz_mp := measurePreserving_freezeProdCLE_cylinder hτm hIm_m hIhat_m hτ'
  have hdet_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦
      |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m p.1) p.2).det| := by
    have hfd₁ := hQ₁.continuous_fderiv one_ne_zero; have hfd₂ := hQ₂.continuous_fderiv one_ne_zero
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦
        |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m p.1) p.2).det|) =
        fun p ↦ |(fderiv ℝ Q₁ (splitFive p.2).1 (EuclideanSpace.single (m.succAbove 0) 1) -
          fderiv ℝ Q₁ (insertCoord m p.1 (splitFive p.2).2)
            (EuclideanSpace.single (m.succAbove 0) 1)) *
          (fderiv ℝ Q₂ (splitFive p.2).1 (EuclideanSpace.single (m.succAbove 1) 1) -
            fderiv ℝ Q₂ (insertCoord m p.1 (splitFive p.2).2)
              (EuclideanSpace.single (m.succAbove 1) 1)) -
          (fderiv ℝ Q₁ (splitFive p.2).1 (EuclideanSpace.single (m.succAbove 1) 1) -
            fderiv ℝ Q₁ (insertCoord m p.1 (splitFive p.2).2)
              (EuclideanSpace.single (m.succAbove 1) 1)) *
          (fderiv ℝ Q₂ (splitFive p.2).1 (EuclideanSpace.single (m.succAbove 0) 1) -
            fderiv ℝ Q₂ (insertCoord m p.1 (splitFive p.2).2)
              (EuclideanSpace.single (m.succAbove 0) 1))| from
      funext fun p ↦ abs_det_fderiv_frozenDiffPhaseMap
        (hQ₁.differentiable one_ne_zero) (hQ₂.differentiable one_ne_zero) m p.1 p.2]
    have hc (Q : EuclideanSpace ℝ (Fin 3) → ℝ) (hfd : Continuous (fderiv ℝ Q)) (k : Fin 3) :
        Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦
          fderiv ℝ Q (splitFive p.2).1 (EuclideanSpace.single k 1) -
            fderiv ℝ Q (insertCoord m p.1 (splitFive p.2).2) (EuclideanSpace.single k 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hfd.comp
        (continuous_fst.comp (continuous_splitFive.comp continuous_snd)))).sub
        ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hfd.comp
          ((continuous_insertCoord m).comp (continuous_fst.prodMk
            (continuous_snd.comp (continuous_splitFive.comp continuous_snd))))))
    exact (((hc Q₁ hfd₁ _).mul (hc Q₂ hfd₂ _)).sub
      ((hc Q₁ hfd₁ _).mul (hc Q₂ hfd₂ _))).abs
  let Φ_ker : ℝ × EuclideanSpace ℝ (Fin 5) → ℝ≥0∞ :=
    {p : ℝ × EuclideanSpace ℝ (Fin 5) | p.2 ∈ S p.1}.indicator fun p ↦
      ‖f (splitFive p.2).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m p.1 (splitFive p.2).2)‖ₑ ^ (2 : ℝ) /
        ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m p.1) p.2).det|
  have hΦ_aem : AEMeasurable Φ_ker
      ((volume.restrict I_m).prod (volume.restrict (joinFiveSet τ I_hat))) :=
    (((hf.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hfz_mp.quasiMeasurePreserving)).eNorm.pow_const
        _).mul ((hg.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp hfz_mp.quasiMeasurePreserving)).eNorm.pow_const
        _)).div (ENNReal.measurable_ofReal.comp hdet_cont.measurable).aemeasurable |>.indicator
      hS_joint
  refine hΦ_aem.lintegral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem hIm_m] with t ht
  have hSt_m : MeasurableSet (S t) := measurable_prodMk_left hS_joint
  have hsub_ind : (S t).indicator (fun z ↦ ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) *
      ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
        ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|) =
      (joinFiveSet τ I_hat).indicator (fun z ↦ Φ_ker (t, z)) := by
    ext z; by_cases hzS : z ∈ S t
    · simp [Φ_ker, hzS, hS_sub t ht hzS]
    · by_cases hzJ : z ∈ joinFiveSet τ I_hat <;> simp [Φ_ker, hzS, hzJ]
  symm
  rw [← lintegral_indicator hSt_m, hsub_ind,
    lintegral_indicator (measurableSet_joinFiveSet hτm hIhat_m)]

/-- **Key Plancherel + change-of-variables inequality (`\eqref{integral}`).**
Given `C¹` maps `Q₁, Q₂ : ℝ³ → ℝ`, a frozen coordinate index `m : Fin 3`, a product cylinder
`τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat}`, and a jointly measurable full-measure subset
`S t ⊆ joinFiveSet τ I_hat` for `t ∈ I_m` on which `frozenDiffPhaseMap Q₁ Q₂ m t` is injective
with nonvanishing Jacobian determinant, the `L²` norm of `oscExtOp Q₁ Q₂ τ f * oscExtOp Q₁ Q₂ τ' g`
is bounded by `(2π)^(5/2) * (volume.real I_m).sqrt` times the square root of the integral of
`|f(ξ)|^2 |g(η)|^2 / |det dΦ_{m, t}(ξ, y)|`. -/
theorem eLpNorm_oscExtOp_mul_le_integral {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hQ₁ : ContDiff ℝ 1 Q₁) (hQ₂ : ContDiff ℝ 1 Q₂) (m : Fin 3)
    {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτm : MeasurableSet τ) (hτ_fin : volume τ < ∞)
    (hIm_m : MeasurableSet I_m) (hIm_fin : volume I_m < ∞)
    (hIhat_m : MeasurableSet I_hat) (hIhat_fin : volume I_hat < ∞)
    (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {S : ℝ → Set (EuclideanSpace ℝ (Fin 5))}
    (hS_joint : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 5) | p.2 ∈ S p.1})
    (hS_sub : ∀ t ∈ I_m, S t ⊆ joinFiveSet τ I_hat)
    (hS_null : ∀ t ∈ I_m, volume (joinFiveSet τ I_hat \ S t) = 0)
    (hinj : ∀ t ∈ I_m, InjOn (frozenDiffPhaseMap Q₁ Q₂ m t) (S t))
    (hdet : ∀ t ∈ I_m, ∀ z ∈ S t, (fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : MemLp f 2 (volume.restrict τ))
    (hg : MemLp g 2 (volume.restrict τ')) :
    eLpNorm (fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt) *
        (∫⁻ t in I_m, ∫⁻ z in S t,
          ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
            ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|) ^ (1 / 2 : ℝ) := by
  classical
  have hQ₁d := hQ₁.differentiable one_ne_zero; have hQ₂d := hQ₂.differentiable one_ne_zero
  have hQ₁c := hQ₁.continuous; have hQ₂c := hQ₂.continuous
  have hfinτ : IsFiniteMeasure (volume.restrict τ) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hτ_fin⟩
  have hfinτ' : IsFiniteMeasure (volume.restrict τ') :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (by rw [hτ', volume_insertCoord_preimage m hIm_m hIhat_m]
          exact ENNReal.mul_lt_top hIm_fin hIhat_fin)⟩
  rcases eq_or_ne (volume I_m) 0 with hIm0 | hIm_pos
  · have hτ'0 : volume τ' = 0 := by
      rw [hτ', volume_insertCoord_preimage m hIm_m hIhat_m, hIm0, zero_mul]
    rw [show (fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x) = 0 from
      funext fun x ↦ by simp [oscExtOp_eq_zero_of_measure_zero Q₁ Q₂ hτ'0 g x], eLpNorm_zero]
    exact bot_le
  set R : ℝ≥0∞ := ∫⁻ t in I_m, ∫⁻ z in S t,
    ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
      ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|
  rcases eq_or_ne R ∞ with hRtop | hRfin
  · have hc_pos : 0 < (2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt :=
      mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _)
        (Real.sqrt_pos.2 (ENNReal.toReal_pos hIm_pos hIm_fin.ne))
    rw [hRtop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne']
    exact le_top
  have hf_int := hf.integrable one_le_two; have hg_int := hg.integrable one_le_two
  have hcont_prod : Continuous fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x :=
    (continuous_oscExtOp hQ₁c hQ₂c hf_int).mul (continuous_oscExtOp hQ₁c hQ₂c hg_int)
  let G : EuclideanSpace ℝ (Fin 5) → ℝ → ℂ := fun x t ↦
    ∫ z in joinFiveSet τ I_hat,
      Complex.exp (Complex.I * ⟪x, frozenDiffPhaseMap Q₁ Q₂ m t z⟫) *
        (f (splitFive z).1 * star (g (insertCoord m t (splitFive z).2)))
  have hG_aesm := aestronglyMeasurable_prod_slice_integral hQ₁c hQ₂c hτm hIm_m hIhat_m hτ'
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  let D : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ z in S t,
    ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
      ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|
  have hD_aem := aemeasurable_slice_weighted_enorm hQ₁ hQ₂ hτm hIm_m hIhat_m hτ'
    hS_joint hS_sub hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h_ae_slice : ∀ᵐ t ∂volume.restrict I_m,
      eLpNorm (fun x ↦ G x t) 2 volume = ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ)) *
        (D t) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem hIm_m, (hg.comp_measurePreserving
        (measurePreserving_insertCoord_cylinder hIm_m hIhat_m hτ')).ae_memLp_prod_right,
      ae_lt_top' hD_aem hRfin] with t ht hgt hDt
    exact slice_eLpNorm_eq_of_good hQ₁d hQ₂d hτm hIhat_m hτ_fin hIhat_fin
      (hS_sub t ht) (measurable_prodMk_left hS_joint) (hS_null t ht) (hinj t ht) (hdet t ht)
      hf hgt hDt
  have hnorm_le (x : EuclideanSpace ℝ (Fin 5)) :
      ‖oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x‖ₑ ≤ ∫⁻ t in I_m, ‖G x t‖ₑ := by
    rw [show ‖oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x‖ₑ =
        ‖oscExtOp Q₁ Q₂ τ f x * star (oscExtOp Q₁ Q₂ τ' g x)‖ₑ by simp [eNorm_mul],
      oscExtOp_mul_star_eq_integral hQ₁c hQ₂c hIm_m hIhat_m hτ' hf_int hg_int x]
    exact eNorm_integral_le_lintegral_eNorm _
  have h_cs : ∫⁻ t in I_m, (D t) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (volume.real I_m).sqrt * R ^ (1 / 2 : ℝ) := by
    rw [show ∫⁻ t in I_m, (D t) ^ (1 / 2 : ℝ) =
        ∫⁻ t in I_m, (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D t) ^ (1 / 2 : ℝ) from
      lintegral_congr fun _ ↦ by simp]
    refine (ENNReal.lintegral_mul_norm_pow_le aemeasurable_const hD_aem
      (by norm_num) (by norm_num) (by norm_num)).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.sqrt_eq_rpow,
      measureReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hIm_fin.ne]
  calc eLpNorm (fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x) 2 volume
      = (∫⁻ x, ‖oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
            hcont_prod.aestronglyMeasurable]; simp
    _ ≤ (∫⁻ x, (∫⁻ t in I_m, ‖G x t‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          gcongr with x; exact hnorm_le x
    _ ≤ ∫⁻ t in I_m, (∫⁻ x, ‖G x t‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          TauCeti.lintegral_Lp_lintegral_le hG_aesm.eNorm (by norm_num)
    _ = ∫⁻ t in I_m, eLpNorm (fun x ↦ G x t) 2 volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hG_aesm.prodMk_right] with t ht
          change AEStronglyMeasurable (fun x ↦ G x t) volume at ht
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top ht]; simp
    _ = ∫⁻ t in I_m, ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ)) * (D t) ^ (1 / 2 : ℝ) :=
          lintegral_congr_ae h_ae_slice
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ)) * ∫⁻ t in I_m, (D t) ^ (1 / 2 : ℝ) :=
          lintegral_const_mul'' _ (hD_aem.pow_const _)
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ)) *
          (ENNReal.ofReal (volume.real I_m).sqrt * R ^ (1 / 2 : ℝ)) := by gcongr
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt) *
          R ^ (1 / 2 : ℝ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.two_pi_pos.le _)]

/-- Bilinear Plancherel and change-of-variables `L²` bound under a uniform lower bound `c_J > 0`
on the frozen Jacobian determinant over a jointly measurable full-measure subset `S t`. -/
theorem eLpNorm_oscExtOp_mul_le_of_frozen_jacobian_on
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hQ₁ : ContDiff ℝ 1 Q₁) (hQ₂ : ContDiff ℝ 1 Q₂)
    (m : Fin 3) {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτm : MeasurableSet τ) (hτ_fin : volume τ < ∞)
    (hIm_m : MeasurableSet I_m) (hIm_fin : volume I_m < ∞)
    (hIhat_m : MeasurableSet I_hat) (hIhat_fin : volume I_hat < ∞)
    (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {S : ℝ → Set (EuclideanSpace ℝ (Fin 5))}
    (hS_joint : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 5) | p.2 ∈ S p.1})
    (hS_sub : ∀ t ∈ I_m, S t ⊆ joinFiveSet τ I_hat)
    (hS_null : ∀ t ∈ I_m, volume (joinFiveSet τ I_hat \ S t) = 0)
    (hinj : ∀ t ∈ I_m, InjOn (frozenDiffPhaseMap Q₁ Q₂ m t) (S t))
    {c_J : ℝ} (hcJ : 0 < c_J)
    (hdet : ∀ t ∈ I_m, ∀ z ∈ S t, c_J ≤ |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : MemLp f 2 (volume.restrict τ))
    (hg : MemLp g 2 (volume.restrict τ')) :
    eLpNorm (fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt *
          c_J ^ (-(1 / 2 : ℝ))) *
        eLpNorm f 2 (volume.restrict τ) * eLpNorm g 2 (volume.restrict τ') := by
  have hdet0 : ∀ t ∈ I_m, ∀ z ∈ S t, (fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det ≠ 0 :=
    fun t ht z hz h0 ↦ by have hle := hdet t ht z hz; rw [h0, abs_zero] at hle; linarith
  have hmain := eLpNorm_oscExtOp_mul_le_integral hQ₁ hQ₂ m hτm hτ_fin hIm_m hIm_fin hIhat_m
    hIhat_fin hτ' hS_joint hS_sub hS_null hinj hdet0 hf hg
  have hfz_mp := measurePreserving_freezeProdCLE_cylinder hτm hIm_m hIhat_m hτ'
  have hae : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 5) ↦
      ‖f (splitFive p.2).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m p.1 (splitFive p.2).2)‖ₑ ^ (2 : ℝ))
      ((volume.restrict I_m).prod (volume.restrict (joinFiveSet τ I_hat))) :=
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hfz_mp.quasiMeasurePreserving)).eNorm.pow_const
        _).mul ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp hfz_mp.quasiMeasurePreserving)).eNorm.pow_const _)
  have h_le_prod : (∫⁻ t in I_m, ∫⁻ z in S t, ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) *
      ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
        ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|) ≤
      ENNReal.ofReal c_J⁻¹ * ∫⁻ t in I_m, ∫⁻ z in joinFiveSet τ I_hat,
        ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul'' _ hae.lintegral_prod_right']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hIm_m] with t ht
    have h1 : (∫⁻ z in S t, ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) *
        ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) /
          ENNReal.ofReal |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|) ≤
        ∫⁻ z in S t, ENNReal.ofReal c_J⁻¹ *
          (‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ)) := by
      refine setLIntegral_mono' (measurable_prodMk_left hS_joint) fun z hz ↦ ?_
      rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal c_J⁻¹)]
      gcongr; rw [ENNReal.ofReal_inv_of_pos hcJ]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hdet t ht z hz))
    refine h1.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact hS_sub t ht
  have hprod_eq : ∫⁻ t in I_m, ∫⁻ z in joinFiveSet τ I_hat,
      ‖f (splitFive z).1‖ₑ ^ (2 : ℝ) * ‖g (insertCoord m t (splitFive z).2)‖ₑ ^ (2 : ℝ) =
      (∫⁻ ξ in τ, ‖f ξ‖ₑ ^ (2 : ℝ)) * ∫⁻ η in τ', ‖g η‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_prod _ hae]
    have hcomp : ∫⁻ p, ‖f (splitFive p.2).1‖ₑ ^ (2 : ℝ) *
        ‖g (insertCoord m p.1 (splitFive p.2).2)‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict I_m).prod (volume.restrict (joinFiveSet τ I_hat))) =
        ∫⁻ q, ‖f q.1‖ₑ ^ (2 : ℝ) * ‖g q.2‖ₑ ^ (2 : ℝ)
        ∂((volume.restrict τ).prod (volume.restrict τ')) :=
      hfz_mp.lintegral_comp_emb (freezeProdCLE m).toHomeomorph.measurableEmbedding
        (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          ‖f q.1‖ₑ ^ (2 : ℝ) * ‖g q.2‖ₑ ^ (2 : ℝ))
    rw [hcomp, lintegral_prod_mul (hf.aestronglyMeasurable.eNorm.pow_const _)
      (hg.aestronglyMeasurable.eNorm.pow_const _)]
  have hf_eLp : (∫⁻ ξ in τ, ‖f ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm f 2 (volume.restrict τ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      hf.aestronglyMeasurable]; simp
  have hg_eLp : (∫⁻ η in τ', ‖g η‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      eLpNorm g 2 (volume.restrict τ') := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
      hg.aestronglyMeasurable]; simp
  have hcJ_rpow : (ENNReal.ofReal c_J⁻¹) ^ (1 / 2 : ℝ) = ENNReal.ofReal (c_J ^ (-(1 / 2 : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hcJ.le) (by norm_num),
      ← Real.rpow_neg_one, ← Real.rpow_mul hcJ.le]; ring_nf
  calc eLpNorm (fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x) 2 volume
      ≤ ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt) *
          (ENNReal.ofReal c_J⁻¹ *
            ((∫⁻ ξ in τ, ‖f ξ‖ₑ ^ (2 : ℝ)) * ∫⁻ η in τ', ‖g η‖ₑ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
        hmain.trans (by gcongr; exact h_le_prod.trans_eq (by rw [hprod_eq]))
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt) *
          (ENNReal.ofReal (c_J ^ (-(1 / 2 : ℝ))) *
            (eLpNorm f 2 (volume.restrict τ) * eLpNorm g 2 (volume.restrict τ'))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hcJ_rpow, hf_eLp, hg_eLp]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt *
          c_J ^ (-(1 / 2 : ℝ))) *
          eLpNorm f 2 (volume.restrict τ) * eLpNorm g 2 (volume.restrict τ') := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Bilinear Plancherel and change-of-variables `L²` bound for `oscExtOp Q₁ Q₂ τ f *
oscExtOp Q₁ Q₂ τ' g` under a uniform lower bound `c_J > 0` on the frozen Jacobian determinant on
`joinFiveSet τ I_hat`. -/
theorem eLpNorm_oscExtOp_mul_le_of_frozen_jacobian
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hQ₁ : ContDiff ℝ 1 Q₁) (hQ₂ : ContDiff ℝ 1 Q₂)
    (m : Fin 3) {τ τ' : Set (EuclideanSpace ℝ (Fin 3))} {I_m : Set ℝ}
    {I_hat : Set (EuclideanSpace ℝ (Fin 2))} (hτb : Bornology.IsBounded τ)
    (hτm : MeasurableSet τ) (hIm_m : MeasurableSet I_m) (hIm_fin : volume I_m < ∞)
    (hIhat_b : Bornology.IsBounded I_hat) (hIhat_m : MeasurableSet I_hat)
    (hτ' : τ' = {η | η m ∈ I_m ∧ dropCoord m η ∈ I_hat})
    {c_J : ℝ} (hcJ : 0 < c_J)
    (hinj : ∀ t ∈ I_m, InjOn (frozenDiffPhaseMap Q₁ Q₂ m t) (joinFiveSet τ I_hat))
    (hdet : ∀ t ∈ I_m, ∀ z ∈ joinFiveSet τ I_hat,
      c_J ≤ |(fderiv ℝ (frozenDiffPhaseMap Q₁ Q₂ m t) z).det|)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : MemLp f 2 (volume.restrict τ))
    (hg : MemLp g 2 (volume.restrict τ')) :
    eLpNorm (fun x ↦ oscExtOp Q₁ Q₂ τ f x * oscExtOp Q₁ Q₂ τ' g x) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (5 / 2 : ℝ) * (volume.real I_m).sqrt *
          c_J ^ (-(1 / 2 : ℝ))) *
        eLpNorm f 2 (volume.restrict τ) * eLpNorm g 2 (volume.restrict τ') :=
  eLpNorm_oscExtOp_mul_le_of_frozen_jacobian_on hQ₁ hQ₂ m hτm hτb.measure_lt_top
    hIm_m hIm_fin hIhat_m hIhat_b.measure_lt_top hτ'
    ((measurableSet_joinFiveSet hτm hIhat_m).preimage measurable_snd)
    (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ by simp) hinj hcJ hdet hf hg

end PlancherelBound

end Papers.arxiv_2607_16113
