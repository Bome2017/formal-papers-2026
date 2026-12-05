module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.BeamCrossSection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Variation of Bernoulli–Euler Beam Potential Energy

This module formalizes the multiplicative spin variation, current director variations, exact
first variations of the four Bernoulli–Euler beam reference strains, external point-moment
virtual work, and integrated internal beam virtual work from Section 3.2.3 (`995-1059`) of
Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on smooth space curves
`ℝ → EuclideanSpace ℝ (Fin 3)` and twist angle fields `ℝ → ℝ`, proved under standard Lean axioms.
Cross-sectional geometric moments and Saint Venant–Kirchhoff section resultants are imported from
`Papers.arxiv_2602_24076.BeamCrossSection`, and consistent linearizations (Appendix B) are
formalized in `Papers.arxiv_2602_24076.BeamLinearization`.

## Main declarations

* `Papers.arxiv_2602_24076.beamSpinVariation`,
  `Papers.arxiv_2602_24076.beamDirector2Variation`,
  `Papers.arxiv_2602_24076.beamDirector3Variation`,
  `Papers.arxiv_2602_24076.hasDerivAt_srDirector`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamDirector2`, and
  `Papers.arxiv_2602_24076.hasDerivAt_beamDirector3`: multiplicative spin variation `δw`,
  projection-operator equivalence, outer-product director variation formulas `δw ×₃ a_α`, and
  exact curve derivatives along `r_B + ε • δu_B` and `φ + ε • δφ`.
* `Papers.arxiv_2602_24076.beamAxialStrainVariation`,
  `Papers.arxiv_2602_24076.beamTorsionVariation`,
  `Papers.arxiv_2602_24076.beamBendingStrain2Variation`,
  `Papers.arxiv_2602_24076.beamBendingStrain3Variation`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamAxialStrain`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamTorsion`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamBendingStrain2`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamBendingStrain3`, and
  `Papers.arxiv_2602_24076.erratum_beamStrainVariation_cur_vs_ref`: exact first variations of
  the axial, torsional, and bending reference strains for general metric `a > 0` and curved
  reference triads, together with a genuine curved-beam counterexample refuting printed Eq. (39).
* `Papers.arxiv_2602_24076.beamPointMomentVirtualWork`,
  `Papers.arxiv_2602_24076.beamVirtualWork`, and
  `Papers.arxiv_2602_24076.setIntegral_deriv_beamStrainEnergyDensity_eq_beamVirtualWork`:
  external point-moment virtual work `⟪M, δw⟫` (in both inner-product and 3-term forms) and
  integrated internal beam virtual work connected to the derivative of `beamStrainEnergy`.

## Source correspondence

* `beamshell03.tex`, Section 3.2.3 (`995-1059`):
  - `998-1024`: multiplicative spin variation `δw` and director variations `δa_2, δa_3`.
  - `1028-1047`: variations `δε_{11}, δκ_1, δκ_2, δκ_3` of the beam reference strains.
  - `1050-1058`: external point-moment virtual work `δΠ_{ext} = M · δw`.

## Formalization Notes

* `beamshell03.tex`, Section 3.2.3 (`1032`, `1041-1046`, `arXiv:2602.24076v1`):
  1. Line `1032` contains a stray closing parenthesis in `-\ve{a}_{1,1} \cdot \delta \ve{a}_3)`.
  2. Printed Eq. (39) (`1041-1046`) writes reference curvatures `K_2, K_3` instead of current
     curvatures `k_2, k_3` in `δκ_1, δκ_2, δκ_3`, writes `1 / (a t_T)` instead of `1 / (√a t_T)`
     and `(1 / a)(K_2 a_2 + K_3 a_3)` instead of `k_2 a_2 + k_3 a_3` in `δκ_1`, and omits the
     factor `√a` on `(k_α / t_T)(T × t)` in `δκ_2` and `δκ_3`. Verified by
     `erratum_beamStrainVariation_cur_vs_ref` on `R_B(s) = (s, 0, 0)`,
     `r_B(s) = (s ^ 2, 2 * s, s ^ 2)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real InnerProductSpace Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local infixl:70 " ×₃ " => beamCross

/-! ### Private calculus helpers on `ℝ³` -/

private theorem ext_ofLp3 {u v : ℝ³} (h : ∀ i : Fin 3, u.ofLp i = v.ofLp i) : u = v := by
  ext i; exact h i

private theorem hasDerivAt_coord3 {f : ℝ → ℝ³} {f' : ℝ³} {ξ : ℝ}
    (hf : HasDerivAt f f' ξ) (i : Fin 3) : HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) ξ :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt ξ hf

private theorem hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' ξ : ℝ}
    (h₀ : HasDerivAt f₀ f₀' ξ) (h₁ : HasDerivAt f₁ f₁' ξ) (h₂ : HasDerivAt f₂ f₂' ξ) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![f₀', f₁', f₂']) ξ := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₀', f₁', f₂'] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₀', f₁', f₂'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> simpa using ‹_›

private theorem hasDerivAt_beamCross {u v : ℝ → ℝ³} {u' v' : ℝ³} {ξ : ℝ}
    (hu : HasDerivAt u u' ξ) (hv : HasDerivAt v v' ξ) :
    HasDerivAt (fun s ↦ u s ×₃ v s) (u' ×₃ v ξ + u ξ ×₃ v') ξ := by
  have hc0 := ((hasDerivAt_coord3 hu 1).mul (hasDerivAt_coord3 hv 2)).sub
    ((hasDerivAt_coord3 hu 2).mul (hasDerivAt_coord3 hv 1))
  have hc1 := ((hasDerivAt_coord3 hu 2).mul (hasDerivAt_coord3 hv 0)).sub
    ((hasDerivAt_coord3 hu 0).mul (hasDerivAt_coord3 hv 2))
  have hc2 := ((hasDerivAt_coord3 hu 0).mul (hasDerivAt_coord3 hv 1)).sub
    ((hasDerivAt_coord3 hu 1).mul (hasDerivAt_coord3 hv 0))
  have heq : (fun s ↦ u s ×₃ v s) =
      fun s ↦ (toLp 2 ![(u s ×₃ v s).ofLp 0, (u s ×₃ v s).ofLp 1, (u s ×₃ v s).ofLp 2] : ℝ³) :=
    funext fun _ ↦ ext_ofLp3 fun i ↦ by fin_cases i <;> rfl
  rw [heq]; refine (hasDerivAt_toLp3 hc0 hc1 hc2).congr_deriv ?_
  exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [beamCross_apply, cross_apply] <;> ring

private theorem hasDerivAt_beamTangentVec_eps {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ) :
    HasDerivAt (fun ε : ℝ ↦ beamTangentVec (fun s ↦ r_B s + ε • δu_B s) ξ)
      (beamTangentVec δu_B ξ) (0 : ℝ) := by
  rw [show (fun ε : ℝ ↦ beamTangentVec (fun s ↦ r_B s + ε • δu_B s) ξ) =
      fun ε : ℝ ↦ beamTangentVec r_B ξ + ε • beamTangentVec δu_B ξ from funext fun ε ↦ by
    rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
    exact (hr.hasDerivAt.add (hδu.hasDerivAt.const_smul ε)).deriv]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (beamTangentVec δu_B ξ)).const_add
    (beamTangentVec r_B ξ)

private theorem deriv_beamTangentVec_eps_eq {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hδu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ) (ε : ℝ) :
    deriv (beamTangentVec (fun s ↦ r_B s + ε • δu_B s)) ξ =
      deriv (beamTangentVec r_B) ξ + ε • deriv (beamTangentVec δu_B) ξ := by
  have hev : (fun s ↦ beamTangentVec (fun u ↦ r_B u + ε • δu_B u) s) =ᶠ[𝓝 ξ]
      fun s ↦ beamTangentVec r_B s + ε • beamTangentVec δu_B s := by
    filter_upwards [hr_ev, hδu_ev] with s hrs hδus
    rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
    exact (hrs.hasDerivAt.add (hδus.hasDerivAt.const_smul ε)).deriv
  rw [hev.deriv_eq]; exact (ha1.hasDerivAt.add (hδu1.hasDerivAt.const_smul ε)).deriv

private theorem hasDerivAt_deriv_beamTangentVec_eps {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hδu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ) :
    HasDerivAt (fun ε : ℝ ↦ deriv (beamTangentVec (fun s ↦ r_B s + ε • δu_B s)) ξ)
      (deriv (beamTangentVec δu_B) ξ) (0 : ℝ) := by
  rw [funext (deriv_beamTangentVec_eps_eq hr_ev hδu_ev ha1 hδu1)]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv (beamTangentVec δu_B) ξ)).const_add
    (deriv (beamTangentVec r_B) ξ)

/-! ### Multiplicative spin variation and director variations -/

/-- Multiplicative spin variation vector
`δw = (δφ - ⟪T, t ×₃ δu_{B,1}⟫ / (√a * t_T)) • t + (1 / √a) • (t ×₃ δu_{B,1})`. -/
def beamSpinVariation (T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) : ℝ³ :=
  (δφ - ⟪T, beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ⟫ /
      (√(beamMetricScalar r_B ξ) * srDenom T (beamUnitTangent r_B ξ))) •
    beamUnitTangent r_B ξ +
    (1 / √(beamMetricScalar r_B ξ)) • (beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ)

theorem beamSpinVariation_def (T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamSpinVariation T r_B δu_B δφ ξ =
      (δφ - ⟪T, beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ⟫ /
          (√(beamMetricScalar r_B ξ) * srDenom T (beamUnitTangent r_B ξ))) •
        beamUnitTangent r_B ξ +
        (1 / √(beamMetricScalar r_B ξ)) • (beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ) := by rfl

@[simp, grind =]
theorem beamSpinVariation_apply (T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamSpinVariation T r_B δu_B δφ ξ =
      (δφ - ⟪T, beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ⟫ /
          (√(beamMetricScalar r_B ξ) * srDenom T (beamUnitTangent r_B ξ))) •
        beamUnitTangent r_B ξ +
        (1 / √(beamMetricScalar r_B ξ)) • (beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ) := by rfl

private theorem div_mul_eq_one_div_mul (a b c : ℝ) :
    c / (a * b) = (1 / a) * ((1 / b) * c) := by
  rw [div_eq_mul_inv, mul_inv, one_div, one_div]; ring

/-- Projection-operator representation of the multiplicative spin variation:
`δw = δφ • t + ((1 / √a) • (I - (1 / t_T) • (t ⊗ T))) (t ×₃ δu_{B,1})`. -/
theorem beamSpinVariation_eq_proj (T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamSpinVariation T r_B δu_B δφ ξ =
      δφ • beamUnitTangent r_B ξ +
        ((1 / √(beamMetricScalar r_B ξ)) • (ContinuousLinearMap.id ℝ ℝ³ -
            (1 / srDenom T (beamUnitTangent r_B ξ)) •
              beamOuterProd (beamUnitTangent r_B ξ) T))
          (beamUnitTangent r_B ξ ×₃ beamTangentVec δu_B ξ) := by
  rw [beamSpinVariation_def]
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.id_apply, beamOuterProd_apply, div_mul_eq_one_div_mul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_smul]; ring

/-- First variation of the second current cross-sectional director:
`δa_2 = δφ • a_3 - (1 / √a) • (t ⊗ a_2 + (1 / t_T) • (a_3 ⊗ (T ×₃ t))) δu_{B,1}`. -/
def beamDirector2Variation (T a_2 a_3 : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) : ℝ³ :=
  δφ • a_3 - (1 / √(beamMetricScalar r_B ξ)) • (beamOuterProd (beamUnitTangent r_B ξ) a_2 +
      (1 / srDenom T (beamUnitTangent r_B ξ)) • beamOuterProd a_3 (T ×₃ beamUnitTangent r_B ξ))
    (beamTangentVec δu_B ξ)

theorem beamDirector2Variation_def (T a_2 a_3 : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamDirector2Variation T a_2 a_3 r_B δu_B δφ ξ =
      δφ • a_3 - (1 / √(beamMetricScalar r_B ξ)) • (beamOuterProd (beamUnitTangent r_B ξ) a_2 +
        (1 / srDenom T (beamUnitTangent r_B ξ)) • beamOuterProd a_3 (T ×₃ beamUnitTangent r_B ξ))
        (beamTangentVec δu_B ξ) := by rfl

@[simp, grind =]
theorem beamDirector2Variation_apply (T a_2 a_3 : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamDirector2Variation T a_2 a_3 r_B δu_B δφ ξ =
      δφ • a_3 - (1 / √(beamMetricScalar r_B ξ)) • (beamOuterProd (beamUnitTangent r_B ξ) a_2 +
        (1 / srDenom T (beamUnitTangent r_B ξ)) • beamOuterProd a_3 (T ×₃ beamUnitTangent r_B ξ))
        (beamTangentVec δu_B ξ) := by rfl

/-- First variation of the third current cross-sectional director:
`δa_3 = -δφ • a_2 - (1 / √a) • (t ⊗ a_3 - (1 / t_T) • (a_2 ⊗ (T ×₃ t))) δu_{B,1}`. -/
def beamDirector3Variation (T a_2 a_3 : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) : ℝ³ :=
  -δφ • a_2 - (1 / √(beamMetricScalar r_B ξ)) • (beamOuterProd (beamUnitTangent r_B ξ) a_3 -
      (1 / srDenom T (beamUnitTangent r_B ξ)) • beamOuterProd a_2 (T ×₃ beamUnitTangent r_B ξ))
    (beamTangentVec δu_B ξ)

theorem beamDirector3Variation_def (T a_2 a_3 : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamDirector3Variation T a_2 a_3 r_B δu_B δφ ξ =
      -δφ • a_2 - (1 / √(beamMetricScalar r_B ξ)) • (beamOuterProd (beamUnitTangent r_B ξ) a_3 -
        (1 / srDenom T (beamUnitTangent r_B ξ)) • beamOuterProd a_2 (T ×₃ beamUnitTangent r_B ξ))
        (beamTangentVec δu_B ξ) := by rfl

@[simp, grind =]
theorem beamDirector3Variation_apply (T a_2 a_3 : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) :
    beamDirector3Variation T a_2 a_3 r_B δu_B δφ ξ =
      -δφ • a_2 - (1 / √(beamMetricScalar r_B ξ)) • (beamOuterProd (beamUnitTangent r_B ξ) a_3 -
        (1 / srDenom T (beamUnitTangent r_B ξ)) • beamOuterProd a_2 (T ×₃ beamUnitTangent r_B ξ))
        (beamTangentVec δu_B ξ) := by rfl

/-- Equivalence `beamDirector2Variation = δw ×₃ a_2` on any positively oriented orthonormal triad
`(t, a_2, a_3)`. -/
theorem beamDirector2Variation_eq_cross {T a_2 a_3 : ℝ³} {r_B δu_B : ℝ → ℝ³} {δφ : ℝ} {ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) a_2 a_3) :
    beamDirector2Variation T a_2 a_3 r_B δu_B δφ ξ =
      beamSpinVariation T r_B δu_B δφ ξ ×₃ a_2 := by
  rw [beamSpinVariation_def, beamDirector2Variation_def, beamCross_add_left, beamCross_smul_left,
    beamCross_smul_left, htriad.2.2.2.2.2.2, beamCross_beamCross_left, htriad.2.2.2.1, zero_smul,
    zero_sub, ← inner_beamCross_left]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, beamOuterProd_apply,
    real_inner_comm (beamTangentVec δu_B ξ) a_2, div_mul_eq_one_div_mul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- Equivalence `beamDirector3Variation = δw ×₃ a_3` on any positively oriented orthonormal triad
`(t, a_2, a_3)`. -/
theorem beamDirector3Variation_eq_cross {T a_2 a_3 : ℝ³} {r_B δu_B : ℝ → ℝ³} {δφ : ℝ} {ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) a_2 a_3) :
    beamDirector3Variation T a_2 a_3 r_B δu_B δφ ξ =
      beamSpinVariation T r_B δu_B δφ ξ ×₃ a_3 := by
  rw [beamSpinVariation_def, beamDirector3Variation_def, beamCross_add_left, beamCross_smul_left,
    beamCross_smul_left, htriad.cross_one_three, beamCross_beamCross_left, htriad.2.2.2.2.1,
    zero_smul, zero_sub, ← inner_beamCross_left]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, beamOuterProd_apply,
    real_inner_comm (beamTangentVec δu_B ξ) a_3, div_mul_eq_one_div_mul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

private theorem hasDerivAt_beamJacobian_eps {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ beamJacobian (fun s ↦ r_B s + ε • δu_B s) ξ)
      (⟪beamUnitTangent r_B ξ, beamTangentVec δu_B ξ⟫) (0 : ℝ) := by
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • δu_B s) = r_B := by funext s; simp
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq : HasDerivAt (fun ε : ℝ ↦ ‖beamTangentVec (fun s ↦ r_B s + ε • δu_B s) ξ‖ ^ 2)
      (2 * ⟪beamTangentVec r_B ξ, beamTangentVec δu_B ξ⟫) (0 : ℝ) := by
    refine (hasDerivAt_beamTangentVec_eps hr hδu).norm_sq.congr_deriv ?_; rw [hr0]
  have hsqrt : HasDerivAt (fun ε : ℝ ↦ beamJacobian (fun s ↦ r_B s + ε • δu_B s) ξ)
      (2 * ⟪beamTangentVec r_B ξ, beamTangentVec δu_B ξ⟫ / (2 * beamJacobian r_B ξ)) (0 : ℝ) := by
    refine ((hsq.sqrt (by rw [hr0]; exact pow_ne_zero 2 hj_ne)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
    · rw [beamJacobian_def]; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · rw [hr0, beamJacobian_def, Real.sqrt_sq (norm_nonneg _)]
  refine hsqrt.congr_deriv ?_; rw [beamUnitTangent_def, real_inner_smul_left]; field_simp [hj_ne]

/-- First variation of the unit tangent vector `t` along `r_B(ε) = r_B + ε • δu_B`:
`δt = (1 / √a) • (δu_{B,1} - ⟪t, δu_{B,1}⟫ • t) = δw ×₃ t`. -/
theorem hasDerivAt_beamUnitTangent_eps {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ)
      ((1 / √(beamMetricScalar r_B ξ)) • (beamTangentVec δu_B ξ -
        ⟪beamUnitTangent r_B ξ, beamTangentVec δu_B ξ⟫ • beamUnitTangent r_B ξ)) (0 : ℝ) := by
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • δu_B s) = r_B := by funext s; simp
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hinv : HasDerivAt (fun ε : ℝ ↦ (beamJacobian (fun s ↦ r_B s + ε • δu_B s) ξ)⁻¹)
      (-⟪beamUnitTangent r_B ξ, beamTangentVec δu_B ξ⟫ / beamJacobian r_B ξ ^ 2) (0 : ℝ) := by
    refine ((hasDerivAt_beamJacobian_eps hr hδu hreg).fun_inv
      (by rw [hr0]; exact hj_ne)).congr_deriv ?_; rw [hr0]
  refine (hinv.fun_smul (hasDerivAt_beamTangentVec_eps hr hδu)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ (beamUnitTangent_def _ _).symm) |>.congr_deriv ?_
  rw [hr0, ← beamJacobian_eq_sqrt, beamUnitTangent_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hj_ne]; ring

private theorem cross_triple_orth_aux {T t δt A_α : ℝ³}
    (ht : ⟪t, t⟫ = 1) (hTA : ⟪T, A_α⟫ = 0) (htδ : ⟪t, δt⟫ = 0) :
    ⟪T, t ×₃ δt⟫ • (t ×₃ A_α) = (⟪A_α, t⟫ * ⟪T, t⟫) • δt + ⟪A_α, δt⟫ • (T - ⟪T, t⟫ • t) := by
  have h1 := beamCross_beamCross_left T (t ×₃ A_α) (t ×₃ δt)
  have h2 : T ×₃ (t ×₃ A_α) = -(⟪T, t⟫ • A_α) := by
    rw [beamCross_beamCross_right, hTA, zero_smul, zero_sub]
  have h3 : (-(⟪T, t⟫ • A_α)) ×₃ (t ×₃ δt) =
      -(⟪T, t⟫ • (⟪A_α, δt⟫ • t - ⟪A_α, t⟫ • δt)) := by
    rw [beamCross_neg_left, beamCross_smul_left, beamCross_beamCross_right]
  have h4 : ⟪t ×₃ A_α, t ×₃ δt⟫ = ⟪A_α, δt⟫ := by
    rw [inner_beamCross_beamCross, ht, htδ, one_mul, zero_mul, sub_zero]
  rw [h2, h3, h4] at h1
  ext i; have h1i := congr_arg (fun v : ℝ³ ↦ v.ofLp i) h1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h1i ⊢
  linarith

private theorem cross_triple_self_aux {T t δt : ℝ³}
    (hT : ⟪T, T⟫ = 1) (ht : ⟪t, t⟫ = 1) (htδ : ⟪t, δt⟫ = 0) :
    -(⟪T, t ×₃ δt⟫ • (t ×₃ T)) = (1 - ⟪T, t⟫ ^ 2) • δt + ⟪T, δt⟫ • (⟪T, t⟫ • t - T) := by
  have h_in : ⟪t ×₃ T, δt⟫ = -⟪T, t ×₃ δt⟫ := by
    rw [beamCross_anticomm t T, inner_neg_left, inner_beamCross_left]
  have hnorm : ⟪t ×₃ T, t ×₃ T⟫ = 1 - ⟪T, t⟫ ^ 2 := by
    rw [inner_beamCross_beamCross, ht, hT, real_inner_comm T t]; ring
  have h_lhs : (t ×₃ T) ×₃ ((t ×₃ T) ×₃ δt) =
      -(⟪T, t ×₃ δt⟫ • (t ×₃ T)) - (1 - ⟪T, t⟫ ^ 2) • δt := by
    rw [beamCross_beamCross_right, h_in, hnorm, neg_smul]
  have h_mid : (t ×₃ T) ×₃ δt = -(⟪T, δt⟫ • t) := by
    rw [beamCross_beamCross_left, htδ, zero_smul, zero_sub]
  have h_rhs : (t ×₃ T) ×₃ ((t ×₃ T) ×₃ δt) = ⟪T, δt⟫ • (⟪T, t⟫ • t - T) := by
    rw [h_mid, beamCross_neg_right, beamCross_smul_right, beamCross_beamCross_left, ht, one_smul]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  rw [h_lhs] at h_rhs
  ext i; have hri := congr_arg (fun v : ℝ³ ↦ v.ofLp i) h_rhs
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hri ⊢
  linarith

/-- Exact derivative of the smallest-rotation transported director `srDirector A_α T (t(ε))` along
`r_B(ε) = r_B + ε • δu_B` at `ε = 0`, matching `δw_SR ×₃ a_α^SR`. -/
theorem hasDerivAt_srDirector {A_α T : ℝ³} {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hT : ‖T‖ = 1) (horth : ⟪T, A_α⟫ = 0)
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ srDirector A_α T (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ))
      (beamSpinVariation T r_B δu_B 0 ξ ×₃ srDirector A_α T (beamUnitTangent r_B ξ)) (0 : ℝ) := by
  let t_fn : ℝ → ℝ³ := fun ε ↦ beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ
  let t₀ : ℝ³ := beamUnitTangent r_B ξ
  let δt : ℝ³ := (1 / √(beamMetricScalar r_B ξ)) •
    (beamTangentVec δu_B ξ - ⟪t₀, beamTangentVec δu_B ξ⟫ • t₀)
  have ht_fn0 : t_fn 0 = t₀ := by simp [t_fn, t₀]
  have ht_deriv : HasDerivAt t_fn δt (0 : ℝ) := hasDerivAt_beamUnitTangent_eps hr hδu hreg
  have hnum : HasDerivAt (fun ε ↦ ⟪A_α, t_fn ε⟫) ⟪A_α, δt⟫ (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) A_α).inner ℝ ht_deriv).congr_deriv ?_; simp
  have hden : HasDerivAt (fun ε ↦ srDenom T (t_fn ε)) ⟪T, δt⟫ (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_const (0 : ℝ) T).inner ℝ ht_deriv)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_; simp
  have hquo : HasDerivAt (fun ε ↦ ⟪A_α, t_fn ε⟫ / srDenom T (t_fn ε))
      ((⟪A_α, δt⟫ * srDenom T t₀ - ⟪A_α, t₀⟫ * ⟪T, δt⟫) / srDenom T t₀ ^ 2) (0 : ℝ) := by
    refine (hnum.fun_div hden (by rwa [ht_fn0])).congr_deriv ?_; rw [ht_fn0]
  have hsr : HasDerivAt (fun ε ↦ srDirector A_α T (t_fn ε))
      (-(((⟪A_α, δt⟫ * srDenom T t₀ - ⟪A_α, t₀⟫ * ⟪T, δt⟫) / srDenom T t₀ ^ 2) • (t₀ + T) +
        (⟪A_α, t₀⟫ / srDenom T t₀) • δt)) (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) A_α).fun_sub
      (hquo.fun_smul (ht_deriv.fun_add (hasDerivAt_const (0 : ℝ) T)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [ht_fn0]; simp only [zero_sub, add_zero, add_comm]
  refine hsr.congr_deriv ?_
  have ht0_sq : ⟪t₀, t₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_beamUnitTangent hreg, one_pow]
  have hT_sq : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have htδ : ⟪t₀, δt⟫ = 0 := by
    dsimp only [δt]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ht0_sq, mul_one, sub_self,
      mul_zero]
  have hcross_tδ : t₀ ×₃ δt = (1 / √(beamMetricScalar r_B ξ)) • (t₀ ×₃ beamTangentVec δu_B ξ) := by
    dsimp only [δt]
    rw [beamCross_smul_right, beamCross_sub_right, beamCross_smul_right, beamCross_self,
      smul_zero, sub_zero]
  have hspin : beamSpinVariation T r_B δu_B 0 ξ =
      -(⟪T, t₀ ×₃ δt⟫ / srDenom T t₀) • t₀ + (t₀ ×₃ δt) := by
    rw [beamSpinVariation_def, zero_sub, neg_smul, hcross_tδ, real_inner_smul_right,
      div_mul_eq_one_div_mul]
    ext i; simp only [t₀, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      div_eq_mul_inv]; ring
  have ht0_eq : beamUnitTangent r_B ξ = t₀ := rfl
  rw [hspin, srDirector_def, ht0_eq]
  simp only [beamCross_add_left, beamCross_sub_right, beamCross_smul_left, beamCross_smul_right,
    beamCross_add_right, beamCross_self, smul_zero, zero_add]
  rw [beamCross_beamCross_left, beamCross_beamCross_left, beamCross_beamCross_left, ht0_sq,
    one_smul, real_inner_comm t₀ δt, htδ, zero_smul, sub_zero, real_inner_comm A_α t₀,
    real_inner_comm A_α δt, real_inner_comm T t₀, real_inner_comm T δt]
  have hs1 : -(⟪T, t₀ ×₃ δt⟫ / srDenom T t₀) • (t₀ ×₃ A_α) =
      -(1 / srDenom T t₀) • (⟪T, t₀ ×₃ δt⟫ • (t₀ ×₃ A_α)) := by
    rw [neg_smul, neg_smul, smul_smul]; congr 1; ring
  have hs2 : -(⟪T, t₀ ×₃ δt⟫ / srDenom T t₀) • (t₀ ×₃ T) =
      (1 / srDenom T t₀) • (-(⟪T, t₀ ×₃ δt⟫ • (t₀ ×₃ T))) := by
    rw [neg_smul, smul_neg, smul_smul]; congr 2; ring
  rw [hs1, hs2, cross_triple_orth_aux ht0_sq horth htδ, cross_triple_self_aux hT_sq ht0_sq htδ,
    srDenom_def]
  have hd0 : 1 + ⟪T, t₀⟫ ≠ 0 := hd
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp [hd0]; ring

private theorem hasDerivAt_directorCombo {A_2 A_3 T : ℝ³} {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    {c s : ℝ → ℝ} {c' s' : ℝ} (htriad : IsPositivelyOrientedTriad T A_2 A_3)
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ) ≠ 0)
    (hc : HasDerivAt c c' (0 : ℝ)) (hs : HasDerivAt s s' (0 : ℝ)) :
    HasDerivAt
      (fun ε : ℝ ↦ c ε • srDirector A_2 T (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) ξ) +
        s ε • srDirector A_3 T (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) ξ))
      (beamSpinVariation T r_B δu_B 0 ξ ×₃
          (c 0 • srDirector A_2 T (beamUnitTangent r_B ξ) +
            s 0 • srDirector A_3 T (beamUnitTangent r_B ξ)) +
        (c' • srDirector A_2 T (beamUnitTangent r_B ξ) +
          s' • srDirector A_3 T (beamUnitTangent r_B ξ))) (0 : ℝ) := by
  have hsr2 := hasDerivAt_srDirector htriad.1 htriad.2.2.2.1 hr hδu hreg hd
  have hsr3 := hasDerivAt_srDirector htriad.1 htriad.2.2.2.2.1 hr hδu hreg hd
  refine ((hc.fun_smul hsr2).fun_add (hs.fun_smul hsr3)).congr_deriv ?_
  have hr0 : (fun u ↦ r_B u + (0 : ℝ) • δu_B u) = r_B := by funext u; simp
  rw [hr0, beamCross_add_right, beamCross_smul_right, beamCross_smul_right]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem beamSpinVariation_add_phi (T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ ξ : ℝ) :
    beamSpinVariation T r_B δu_B δφ ξ =
      δφ • beamUnitTangent r_B ξ + beamSpinVariation T r_B δu_B 0 ξ := by
  rw [beamSpinVariation_def, beamSpinVariation_def]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem hasDerivAt_cos_sin_lin (φ₀ δφ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ Real.cos (φ₀ + ε • δφ)) (-Real.sin φ₀ * δφ) (0 : ℝ) ∧
      HasDerivAt (fun ε : ℝ ↦ Real.sin (φ₀ + ε • δφ)) (Real.cos φ₀ * δφ) (0 : ℝ) := by
  have hφ : HasDerivAt (fun ε : ℝ ↦ φ₀ + ε • δφ) δφ (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δφ).const_add φ₀
  exact ⟨by simpa [Function.comp_def] using (Real.hasDerivAt_cos (φ₀ + (0 : ℝ) • δφ)).comp 0 hφ,
    by simpa [Function.comp_def] using (Real.hasDerivAt_sin (φ₀ + (0 : ℝ) • δφ)).comp 0 hφ⟩

/-- Exact derivative of the second current director `beamDirector2` along
`r_B(ε) = r_B + ε • δu_B` and `φ(ε) = φ₀ + ε • δφ` at `ε = 0`, equal to `δw ×₃ a_2`. -/
theorem hasDerivAt_beamDirector2 {A_2 A_3 T : ℝ³} {r_B δu_B : ℝ → ℝ³} {φ₀ δφ ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad T A_2 A_3)
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamDirector2 A_2 A_3 T (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ) (φ₀ + ε • δφ))
      (beamSpinVariation T r_B δu_B δφ ξ ×₃
        beamDirector2 A_2 A_3 T (beamUnitTangent r_B ξ) φ₀) (0 : ℝ) := by
  obtain ⟨hcos, hsin⟩ := hasDerivAt_cos_sin_lin φ₀ δφ
  refine (hasDerivAt_directorCombo htriad hr hδu hreg hd hcos hsin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hcur := isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd φ₀
  rw [beamSpinVariation_add_phi (δφ := δφ), beamCross_add_left, beamCross_smul_left,
    hcur.2.2.2.2.2.2, beamDirector2_def, beamDirector3_def]
  simp only [zero_smul, add_zero]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Exact derivative of the third current director `beamDirector3` along
`r_B(ε) = r_B + ε • δu_B` and `φ(ε) = φ₀ + ε • δφ` at `ε = 0`, equal to `δw ×₃ a_3`. -/
theorem hasDerivAt_beamDirector3 {A_2 A_3 T : ℝ³} {r_B δu_B : ℝ → ℝ³} {φ₀ δφ ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad T A_2 A_3)
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamDirector3 A_2 A_3 T (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ) (φ₀ + ε • δφ))
      (beamSpinVariation T r_B δu_B δφ ξ ×₃
        beamDirector3 A_2 A_3 T (beamUnitTangent r_B ξ) φ₀) (0 : ℝ) := by
  obtain ⟨hcos, hsin⟩ := hasDerivAt_cos_sin_lin φ₀ δφ
  refine (hasDerivAt_directorCombo htriad hr hδu hreg hd hsin.fun_neg hcos).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hcur := isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd φ₀
  rw [beamSpinVariation_add_phi (δφ := δφ), beamCross_add_left, beamCross_smul_left,
    hcur.cross_one_three, beamDirector2_def, beamDirector3_def]
  simp only [zero_smul, add_zero]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring

/-- Equivalent form of `hasDerivAt_beamDirector2` expressing the derivative via
`beamDirector2Variation`. -/
theorem hasDerivAt_beamDirector2_eq_var {A_2 A_3 T : ℝ³} {r_B δu_B : ℝ → ℝ³} {φ₀ δφ ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad T A_2 A_3)
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamDirector2 A_2 A_3 T (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ) (φ₀ + ε • δφ))
      (beamDirector2Variation T (beamDirector2 A_2 A_3 T (beamUnitTangent r_B ξ) φ₀)
        (beamDirector3 A_2 A_3 T (beamUnitTangent r_B ξ) φ₀) r_B δu_B δφ ξ) (0 : ℝ) := by
  have hcur := isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd φ₀
  rw [beamDirector2Variation_eq_cross hcur]
  exact hasDerivAt_beamDirector2 htriad hr hδu hreg hd

/-- Equivalent form of `hasDerivAt_beamDirector3` expressing the derivative via
`beamDirector3Variation`. -/
theorem hasDerivAt_beamDirector3_eq_var {A_2 A_3 T : ℝ³} {r_B δu_B : ℝ → ℝ³} {φ₀ δφ ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad T A_2 A_3)
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamDirector3 A_2 A_3 T (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ) (φ₀ + ε • δφ))
      (beamDirector3Variation T (beamDirector2 A_2 A_3 T (beamUnitTangent r_B ξ) φ₀)
        (beamDirector3 A_2 A_3 T (beamUnitTangent r_B ξ) φ₀) r_B δu_B δφ ξ) (0 : ℝ) := by
  have hcur := isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd φ₀
  rw [beamDirector3Variation_eq_cross hcur]
  exact hasDerivAt_beamDirector3 htriad hr hδu hreg hd

/-! ### Private spatial calculus and SR twist helpers -/

private theorem hasDerivAt_beamMetricScalar_space {r_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) :
    HasDerivAt (beamMetricScalar r_B)
      (2 * ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec r_B ξ⟫) ξ := by
  refine (ha1.hasDerivAt.inner ℝ ha1.hasDerivAt).congr_deriv ?_
  rw [real_inner_comm (beamTangentVec r_B ξ), two_mul]

private theorem hasDerivAt_beamJacobian_space {r_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (beamJacobian r_B) (⟪beamUnitTangent r_B ξ, deriv (beamTangentVec r_B) ξ⟫) ξ := by
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have ha_pos : beamMetricScalar r_B ξ ≠ 0 := by
    rw [← beamJacobian_sq]; exact pow_ne_zero 2 hj_ne
  have hsq := (hasDerivAt_beamMetricScalar_space ha1).sqrt ha_pos
  refine (hsq.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (beamJacobian_eq_sqrt r_B))).congr_deriv ?_
  rw [← beamJacobian_eq_sqrt, beamUnitTangent_def, real_inner_smul_left,
    real_inner_comm (beamTangentVec r_B ξ)]
  field_simp [hj_ne]

private theorem hasDerivAt_beamUnitTangent_space {r_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (beamUnitTangent r_B) ((beamJacobian r_B ξ)⁻¹ • (deriv (beamTangentVec r_B) ξ -
      ⟪beamUnitTangent r_B ξ, deriv (beamTangentVec r_B) ξ⟫ • beamUnitTangent r_B ξ)) ξ := by
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hinv := (hasDerivAt_beamJacobian_space ha1 hreg).fun_inv hj_ne
  refine (hinv.fun_smul ha1.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (beamUnitTangent_def r_B s).symm) |>.congr_deriv ?_
  rw [beamUnitTangent_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hj_ne]; ring

private theorem inner_deriv_self_zero {e : ℝ → ℝ³} {ξ : ℝ}
    (he : DifferentiableAt ℝ e ξ) (hunit : ∀ᶠ s in 𝓝 ξ, ‖e s‖ = 1) :
    ⟪e ξ, deriv e ξ⟫ = 0 := by
  have h1 : (fun s ↦ ⟪e s, e s⟫) =ᶠ[𝓝 ξ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hunit] with s hs; simp [hs]
  have hd := (he.hasDerivAt.inner ℝ he.hasDerivAt).unique
    ((hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq h1)
  rw [real_inner_comm (e ξ) (deriv e ξ)] at hd; linarith

private theorem inner_deriv_add_eq_zero {e f : ℝ → ℝ³} {ξ : ℝ}
    (he : DifferentiableAt ℝ e ξ) (hf : DifferentiableAt ℝ f ξ)
    (horth : ∀ᶠ s in 𝓝 ξ, ⟪e s, f s⟫ = 0) : ⟪deriv e ξ, f ξ⟫ + ⟪e ξ, deriv f ξ⟫ = 0 := by
  have hd := (he.hasDerivAt.inner ℝ hf.hasDerivAt).unique
    ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq horth)
  linarith

private theorem srTwist_eq {A_2 A_3 T t : ℝ → ℝ³} {ξ : ℝ}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hT : DifferentiableAt ℝ T ξ) (ht : DifferentiableAt ℝ t ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (T s) (A_2 s) (A_3 s))
    (ht_norm : ∀ᶠ s in 𝓝 ξ, ‖t s‖ = 1) (hd : srDenom (T ξ) (t ξ) ≠ 0) :
    ⟪deriv (fun s ↦ srDirector (A_2 s) (T s) (t s)) ξ, srDirector (A_3 ξ) (T ξ) (t ξ)⟫ =
      beamTorsion A_2 A_3 ξ - ⟪T ξ ×₃ t ξ, deriv T ξ + deriv t ξ⟫ / srDenom (T ξ) (t ξ) := by
  have hnum := hA2.hasDerivAt.inner ℝ ht.hasDerivAt
  have hden : HasDerivAt (fun s ↦ srDenom (T s) (t s))
      (⟪T ξ, deriv t ξ⟫ + ⟪deriv T ξ, t ξ⟫) ξ := by
    refine ((hasDerivAt_const ξ (1 : ℝ)).fun_add
      (hT.hasDerivAt.inner ℝ ht.hasDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_; simp
  have hsr : HasDerivAt (fun s ↦ srDirector (A_2 s) (T s) (t s))
      (deriv A_2 ξ - ((⟪A_2 ξ, t ξ⟫ / srDenom (T ξ) (t ξ)) • (deriv t ξ + deriv T ξ) +
        (((⟪A_2 ξ, deriv t ξ⟫ + ⟪deriv A_2 ξ, t ξ⟫) * srDenom (T ξ) (t ξ) -
            ⟪A_2 ξ, t ξ⟫ * (⟪T ξ, deriv t ξ⟫ + ⟪deriv T ξ, t ξ⟫)) /
          srDenom (T ξ) (t ξ) ^ 2) • (t ξ + T ξ))) ξ :=
    (hA2.hasDerivAt.fun_sub ((hnum.fun_div hden hd).fun_smul
      (ht.hasDerivAt.fun_add hT.hasDerivAt))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (srDirector_def _ _ _).symm)
  have h0 := htriad.self_of_nhds
  have hT_sq : ⟪T ξ, T ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0.1, one_pow]
  have ht_sq : ⟪t ξ, t ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ht_norm.self_of_nhds, one_pow]
  have hTT' : ⟪T ξ, deriv T ξ⟫ = 0 := inner_deriv_self_zero hT (htriad.mono fun _ h ↦ h.1)
  have htt' : ⟪t ξ, deriv t ξ⟫ = 0 := inner_deriv_self_zero ht ht_norm
  have hA2T'' : ⟪deriv A_2 ξ, T ξ⟫ = -⟪A_2 ξ, deriv T ξ⟫ := by
    linarith [inner_deriv_add_eq_zero hA2 hT
      (htriad.mono fun _ h ↦ by rw [real_inner_comm]; exact h.2.2.2.1)]
  have hlag : ∀ v : ℝ³,
      ⟪A_2 ξ, v⟫ * ⟪A_3 ξ, t ξ⟫ - ⟪A_2 ξ, t ξ⟫ * ⟪A_3 ξ, v⟫ = -⟪T ξ ×₃ t ξ, v⟫ := fun v ↦ by
    rw [← inner_beamCross_beamCross (A_2 ξ) (A_3 ξ) v (t ξ), h0.cross_two_three,
      beamCross_anticomm v (t ξ), inner_neg_right, ← inner_beamCross_left]
  rw [hsr.deriv, srDirector_def]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, ht_sq, hT_sq, h0.2.2.2.2.1, hA2T'',
    real_inner_comm (T ξ) (deriv T ξ), hTT', real_inner_comm (t ξ) (deriv t ξ), htt',
    real_inner_comm (A_3 ξ) (deriv t ξ), real_inner_comm (A_3 ξ) (deriv T ξ),
    real_inner_comm (A_3 ξ) (t ξ), real_inner_comm (T ξ) (t ξ),
    real_inner_comm (T ξ) (deriv t ξ), beamTorsion_def, srDenom_def]
  rw [srDenom_def] at hd; field_simp [hd]
  linear_combination (1 + ⟪T ξ, t ξ⟫) ^ 2 * hlag (deriv T ξ) +
    (1 + ⟪T ξ, t ξ⟫) ^ 2 * hlag (deriv t ξ)

private theorem cross_sum_self_triple {T₀ t₀ : ℝ³}
    (hT : ⟪T₀, T₀⟫ = 1) (ht : ⟪t₀, t₀⟫ = 1) :
    (t₀ + T₀) ×₃ (T₀ ×₃ t₀) = srDenom T₀ t₀ • (T₀ - t₀) := by
  rw [beamCross_add_left, beamCross_beamCross_right, beamCross_beamCross_right, ht, hT,
    real_inner_comm T₀ t₀, srDenom_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem cross_sub_vec_eq {T₀ t₀ : ℝ³}
    (hT : ⟪T₀, T₀⟫ = 1) (ht : ⟪t₀, t₀⟫ = 1) (v : ℝ³) :
    srDenom T₀ t₀ • ((T₀ - t₀) ×₃ v) = ⟪t₀ + T₀, v⟫ • (T₀ ×₃ t₀) - ⟪T₀ ×₃ t₀, v⟫ • (t₀ + T₀) := by
  rw [← beamCross_smul_left, ← cross_sum_self_triple hT ht, beamCross_beamCross_left]

private theorem cross_orth_vec_eq {T₀ t₀ v : ℝ³} (ht : ⟪t₀, t₀⟫ = 1) (htv : ⟪t₀, v⟫ = 0) :
    T₀ ×₃ v - ⟪T₀, t₀⟫ • (t₀ ×₃ v) = -(⟪T₀ ×₃ t₀, v⟫ • t₀) := by
  have h1 : t₀ ×₃ (T₀ ×₃ t₀) = T₀ - ⟪T₀, t₀⟫ • t₀ := by
    rw [beamCross_beamCross_right, ht, one_smul, real_inner_comm t₀ T₀]
  have h2 := congr_arg (fun x ↦ x ×₃ v) h1
  rw [beamCross_sub_left, beamCross_smul_left, beamCross_beamCross_left, htv, zero_smul,
    zero_sub] at h2
  exact h2.symm

/-! ### Section 3.2.3: First variations of beam reference strains -/

/-- First variation of the axial Green–Lagrange strain `δε_{11} = ⟪a_1, δu_{B,1}⟫`. -/
def beamAxialStrainVariation (r_B δu_B : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  ⟪beamTangentVec r_B ξ, beamTangentVec δu_B ξ⟫

theorem beamAxialStrainVariation_def (r_B δu_B : ℝ → ℝ³) (ξ : ℝ) :
    beamAxialStrainVariation r_B δu_B ξ = ⟪beamTangentVec r_B ξ, beamTangentVec δu_B ξ⟫ := by rfl

@[simp, grind =]
theorem beamAxialStrainVariation_apply (r_B δu_B : ℝ → ℝ³) (ξ : ℝ) :
    beamAxialStrainVariation r_B δu_B ξ = ⟪beamTangentVec r_B ξ, beamTangentVec δu_B ξ⟫ := by rfl

/-- Exact derivative of `beamAxialStrain R_B (r_B + ε • δu_B) ξ` at `ε = 0`. -/
theorem hasDerivAt_beamAxialStrain {R_B r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ) :
    HasDerivAt (fun ε : ℝ ↦ beamAxialStrain R_B (fun s ↦ r_B s + ε • δu_B s) ξ)
      (beamAxialStrainVariation r_B δu_B ξ) (0 : ℝ) := by
  have ha1 := hasDerivAt_beamTangentVec_eps hr hδu
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • δu_B s) = r_B := by funext s; simp
  refine (((ha1.inner ℝ ha1).sub_const (beamMetricScalar R_B ξ)).const_mul
    (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  rw [hr0, beamAxialStrainVariation_def, real_inner_comm (beamTangentVec δu_B ξ)]; ring

/-- Exact first variation of the torsional reference strain `δκ_1` along
`(r_B + ε • δu_B, φ + ε • δφ)`. Note: printed Eq. (39) (`beamshell03.tex:1041-1042`) writes
`1 / (a t_T)` instead of `1 / (√a t_T)` and `(1 / a)(K_2 a_2 + K_3 a_3)` instead of
`k_2 a_2 + k_3 a_3`. -/
def beamTorsionVariation (T r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv δφ ξ + (1 / (√(beamMetricScalar r_B ξ) * srDenom (T ξ) (beamUnitTangent r_B ξ))) *
    ⟪(deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ / srDenom (T ξ) (beamUnitTangent r_B ξ)) •
        (T ξ ×₃ beamUnitTangent r_B ξ) + beamChristoffel r_B ξ • (T ξ ×₃ beamUnitTangent r_B ξ) -
      deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ, beamTangentVec δu_B ξ⟫ +
    ⟪beamCurvature2 r_B a_3 ξ • a_2 ξ + beamCurvature3 r_B a_2 ξ • a_3 ξ, beamTangentVec δu_B ξ⟫ -
    ⟪(1 / (√(beamMetricScalar r_B ξ) * srDenom (T ξ) (beamUnitTangent r_B ξ))) •
      (T ξ ×₃ beamUnitTangent r_B ξ), deriv (beamTangentVec δu_B) ξ⟫

theorem beamTorsionVariation_def (T r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ : ℝ → ℝ) (ξ : ℝ) :
    beamTorsionVariation T r_B a_2 a_3 δu_B δφ ξ =
      deriv δφ ξ + (1 / (√(beamMetricScalar r_B ξ) * srDenom (T ξ) (beamUnitTangent r_B ξ))) *
        ⟪(deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ / srDenom (T ξ) (beamUnitTangent r_B ξ)) •
            (T ξ ×₃ beamUnitTangent r_B ξ) +
            beamChristoffel r_B ξ • (T ξ ×₃ beamUnitTangent r_B ξ) -
          deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ, beamTangentVec δu_B ξ⟫ +
        ⟪beamCurvature2 r_B a_3 ξ • a_2 ξ + beamCurvature3 r_B a_2 ξ • a_3 ξ,
          beamTangentVec δu_B ξ⟫ -
        ⟪(1 / (√(beamMetricScalar r_B ξ) * srDenom (T ξ) (beamUnitTangent r_B ξ))) •
          (T ξ ×₃ beamUnitTangent r_B ξ), deriv (beamTangentVec δu_B) ξ⟫ := by rfl

@[simp, grind =]
theorem beamTorsionVariation_apply (T r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ : ℝ → ℝ) (ξ : ℝ) :
    beamTorsionVariation T r_B a_2 a_3 δu_B δφ ξ =
      deriv δφ ξ + (1 / (√(beamMetricScalar r_B ξ) * srDenom (T ξ) (beamUnitTangent r_B ξ))) *
        ⟪(deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ / srDenom (T ξ) (beamUnitTangent r_B ξ)) •
            (T ξ ×₃ beamUnitTangent r_B ξ) +
            beamChristoffel r_B ξ • (T ξ ×₃ beamUnitTangent r_B ξ) -
          deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ, beamTangentVec δu_B ξ⟫ +
        ⟪beamCurvature2 r_B a_3 ξ • a_2 ξ + beamCurvature3 r_B a_2 ξ • a_3 ξ,
          beamTangentVec δu_B ξ⟫ -
        ⟪(1 / (√(beamMetricScalar r_B ξ) * srDenom (T ξ) (beamUnitTangent r_B ξ))) •
          (T ξ ×₃ beamUnitTangent r_B ξ), deriv (beamTangentVec δu_B) ξ⟫ := by rfl

/-- Exact first variation of the second bending reference strain `δκ_2`:
`⟪Γ a_3 - (√a k_3 / t_T) (T ×₃ t), δu_{B,1}⟫ - ⟪a_3, δu_{B,11}⟫ + a k_3 δφ`.
Note: printed Eq. (39) (`beamshell03.tex:1044`) writes `K_3` instead of `k_3` and omits `√a`. -/
def beamBendingStrain2Variation (T : ℝ³) (r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) : ℝ :=
  ⟪beamChristoffel r_B ξ • a_3 ξ - ((√(beamMetricScalar r_B ξ) * beamCurvature3 r_B a_2 ξ) /
      srDenom T (beamUnitTangent r_B ξ)) • (T ×₃ beamUnitTangent r_B ξ), beamTangentVec δu_B ξ⟫ -
    ⟪a_3 ξ, deriv (beamTangentVec δu_B) ξ⟫ + beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ * δφ

theorem beamBendingStrain2Variation_def (T : ℝ³) (r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ ξ : ℝ) :
    beamBendingStrain2Variation T r_B a_2 a_3 δu_B δφ ξ =
      ⟪beamChristoffel r_B ξ • a_3 ξ - ((√(beamMetricScalar r_B ξ) * beamCurvature3 r_B a_2 ξ) /
          srDenom T (beamUnitTangent r_B ξ)) • (T ×₃ beamUnitTangent r_B ξ),
        beamTangentVec δu_B ξ⟫ - ⟪a_3 ξ, deriv (beamTangentVec δu_B) ξ⟫ +
        beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ * δφ := by rfl

@[simp, grind =]
theorem beamBendingStrain2Variation_apply (T : ℝ³) (r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ ξ : ℝ) :
    beamBendingStrain2Variation T r_B a_2 a_3 δu_B δφ ξ =
      ⟪beamChristoffel r_B ξ • a_3 ξ - ((√(beamMetricScalar r_B ξ) * beamCurvature3 r_B a_2 ξ) /
          srDenom T (beamUnitTangent r_B ξ)) • (T ×₃ beamUnitTangent r_B ξ),
        beamTangentVec δu_B ξ⟫ - ⟪a_3 ξ, deriv (beamTangentVec δu_B) ξ⟫ +
        beamMetricScalar r_B ξ * beamCurvature3 r_B a_2 ξ * δφ := by rfl

/-- Exact first variation of the third bending reference strain `δκ_3`:
`⟪-Γ a_2 + (√a k_2 / t_T) (T ×₃ t), δu_{B,1}⟫ + ⟪a_2, δu_{B,11}⟫ - a k_2 δφ`.
Note: printed Eq. (39) (`beamshell03.tex:1045`) writes `K_2` instead of `k_2` and omits `√a`. -/
def beamBendingStrain3Variation (T : ℝ³) (r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ : ℝ) (ξ : ℝ) : ℝ :=
  ⟪-(beamChristoffel r_B ξ • a_2 ξ) + ((√(beamMetricScalar r_B ξ) * beamCurvature2 r_B a_3 ξ) /
      srDenom T (beamUnitTangent r_B ξ)) • (T ×₃ beamUnitTangent r_B ξ), beamTangentVec δu_B ξ⟫ +
    ⟪a_2 ξ, deriv (beamTangentVec δu_B) ξ⟫ - beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ * δφ

theorem beamBendingStrain3Variation_def (T : ℝ³) (r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ ξ : ℝ) :
    beamBendingStrain3Variation T r_B a_2 a_3 δu_B δφ ξ =
      ⟪-(beamChristoffel r_B ξ • a_2 ξ) + ((√(beamMetricScalar r_B ξ) * beamCurvature2 r_B a_3 ξ) /
          srDenom T (beamUnitTangent r_B ξ)) • (T ×₃ beamUnitTangent r_B ξ),
        beamTangentVec δu_B ξ⟫ + ⟪a_2 ξ, deriv (beamTangentVec δu_B) ξ⟫ -
        beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ * δφ := by rfl

@[simp, grind =]
theorem beamBendingStrain3Variation_apply (T : ℝ³) (r_B a_2 a_3 δu_B : ℝ → ℝ³) (δφ ξ : ℝ) :
    beamBendingStrain3Variation T r_B a_2 a_3 δu_B δφ ξ =
      ⟪-(beamChristoffel r_B ξ • a_2 ξ) + ((√(beamMetricScalar r_B ξ) * beamCurvature2 r_B a_3 ξ) /
          srDenom T (beamUnitTangent r_B ξ)) • (T ×₃ beamUnitTangent r_B ξ),
        beamTangentVec δu_B ξ⟫ + ⟪a_2 ξ, deriv (beamTangentVec δu_B) ξ⟫ -
        beamMetricScalar r_B ξ * beamCurvature2 r_B a_3 ξ * δφ := by rfl

/-- Eq. (38) inner-product form `δκ_2 = -⟪a_3, δu_{B,11}⟫ - ⟪a_{1,1}, δa_3⟫`. -/
theorem beamBendingStrain2Variation_eq_inner {T : ℝ³} {r_B a_2 a_3 δu_B : ℝ → ℝ³} {δφ ξ : ℝ}
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    beamBendingStrain2Variation T r_B a_2 a_3 δu_B δφ ξ =
      -⟪a_3 ξ, deriv (beamTangentVec δu_B) ξ⟫ -
        ⟪deriv (beamTangentVec r_B) ξ,
          beamDirector3Variation T (a_2 ξ) (a_3 ξ) r_B δu_B δφ ξ⟫ := by
  have hj_ne : √(beamMetricScalar r_B ξ) ≠ 0 := by
    rw [← beamJacobian_eq_sqrt]; exact norm_ne_zero_iff.mpr hreg
  have ha1 : beamTangentVec r_B ξ = √(beamMetricScalar r_B ξ) • beamUnitTangent r_B ξ := by
    rw [← beamJacobian_eq_sqrt, beamTangentVec_eq_smul_beamUnitTangent]
  have h22 : ⟪a_2 ξ, a_2 ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, htriad.2.1, one_pow]
  have htt : ⟪beamUnitTangent r_B ξ, beamUnitTangent r_B ξ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, htriad.1, one_pow]
  rw [beamBendingStrain2Variation_def, beamDirector3Variation_def,
    deriv_beamTangentVec_eq hreg htriad, ha1]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, beamOuterProd_apply,
    inner_sub_left, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    htt, htriad.2.2.2.1, h22, real_inner_comm (beamTangentVec δu_B ξ) (a_3 ξ)]
  rw [real_inner_comm (beamUnitTangent r_B ξ) (a_2 ξ), htriad.2.2.2.1,
    real_inner_comm (beamUnitTangent r_B ξ) (a_3 ξ), htriad.2.2.2.2.1,
    real_inner_comm (a_2 ξ) (a_3 ξ), htriad.2.2.2.2.2.1]
  field_simp [hj_ne]; ring_nf; rw [Real.sq_sqrt (beamMetricScalar_nonneg r_B ξ)]; ring

/-- Eq. (38) inner-product form `δκ_3 = ⟪a_2, δu_{B,11}⟫ + ⟪a_{1,1}, δa_2⟫`. -/
theorem beamBendingStrain3Variation_eq_inner {T : ℝ³} {r_B a_2 a_3 δu_B : ℝ → ℝ³} {δφ ξ : ℝ}
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    beamBendingStrain3Variation T r_B a_2 a_3 δu_B δφ ξ =
      ⟪a_2 ξ, deriv (beamTangentVec δu_B) ξ⟫ +
        ⟪deriv (beamTangentVec r_B) ξ,
          beamDirector2Variation T (a_2 ξ) (a_3 ξ) r_B δu_B δφ ξ⟫ := by
  have hj_ne : √(beamMetricScalar r_B ξ) ≠ 0 := by
    rw [← beamJacobian_eq_sqrt]; exact norm_ne_zero_iff.mpr hreg
  have ha1 : beamTangentVec r_B ξ = √(beamMetricScalar r_B ξ) • beamUnitTangent r_B ξ := by
    rw [← beamJacobian_eq_sqrt, beamTangentVec_eq_smul_beamUnitTangent]
  have h33 : ⟪a_3 ξ, a_3 ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, htriad.2.2.1, one_pow]
  have htt : ⟪beamUnitTangent r_B ξ, beamUnitTangent r_B ξ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, htriad.1, one_pow]
  rw [beamBendingStrain3Variation_def, beamDirector2Variation_def,
    deriv_beamTangentVec_eq hreg htriad, ha1]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, beamOuterProd_apply,
    inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right, htriad.2.2.2.2.1, htriad.2.2.2.2.2.1, h33,
    real_inner_comm (beamTangentVec δu_B ξ) (a_2 ξ)]
  rw [real_inner_comm (beamUnitTangent r_B ξ) (a_2 ξ), htriad.2.2.2.1,
    real_inner_comm (beamUnitTangent r_B ξ) (a_3 ξ), htriad.2.2.2.2.1, htt]
  field_simp [hj_ne]; ring_nf; rw [Real.sq_sqrt (beamMetricScalar_nonneg r_B ξ)]; ring

private theorem eventually_beamTangentVec_eps_ne {r_B δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hδu : DifferentiableAt ℝ δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), beamTangentVec (fun s ↦ r_B s + ε • δu_B s) ξ ≠ 0 :=
  (hasDerivAt_beamTangentVec_eps hr hδu).continuousAt.eventually_ne (by simpa using hreg)

private theorem beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamMetricScalar f ξ ≠ 0 := by
  rw [beamMetricScalar_def]; exact (inner_self_ne_zero (𝕜 := ℝ)).mpr h

/-- Exact derivative of `beamBendingStrain2` along `(r_B + ε • δu_B, φ + ε • δφ)` at `ε = 0`. -/
theorem hasDerivAt_beamBendingStrain2 {R_B A_2 A_3 T r_B δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ}
    {ξ : ℝ} (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hδu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamBendingStrain2 R_B A_3 (fun s ↦ r_B s + ε • δu_B s)
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s)) ξ)
      (beamBendingStrain2Variation (T ξ) r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        δu_B (δφ ξ) ξ) (0 : ℝ) := by
  have ha1_ε := hasDerivAt_deriv_beamTangentVec_eps hr_ev hδu_ev ha1 hδu1
  have ha3_ε := hasDerivAt_beamDirector3_eq_var (φ₀ := φ ξ) (δφ := δφ ξ) htriad
    hr_ev.self_of_nhds hδu_ev.self_of_nhds hreg hd
  refine (((ha1_ε.inner ℝ ha3_ε).neg.sub_const
      (beamMetricScalar R_B ξ * beamCurvature2 R_B A_3 ξ)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_beamTangentVec_eps_ne hr_ev.self_of_nhds hδu_ev.self_of_nhds
      hreg] with ε hε
    rw [beamBendingStrain2_def, beamCurvature2_def,
      mul_div_cancel₀ _ (beamMetricScalar_ne_zero hε)]
    simp only [Pi.neg_apply]
  · rw [beamBendingStrain2Variation_eq_inner (T := T ξ) (r_B := r_B)
      (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
      (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
      (δu_B := δu_B) (δφ := δφ ξ) (ξ := ξ) hreg
      (isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd (φ ξ))]
    simp only [zero_smul, add_zero]
    rw [real_inner_comm (beamDirector3 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent r_B ξ) (φ ξ))]; ring

/-- Exact derivative of `beamBendingStrain3` along `(r_B + ε • δu_B, φ + ε • δφ)` at `ε = 0`. -/
theorem hasDerivAt_beamBendingStrain3 {R_B A_2 A_3 T r_B δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ}
    {ξ : ℝ} (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hδu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamBendingStrain3 R_B A_2 (fun s ↦ r_B s + ε • δu_B s)
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s)) ξ)
      (beamBendingStrain3Variation (T ξ) r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        δu_B (δφ ξ) ξ) (0 : ℝ) := by
  have ha1_ε := hasDerivAt_deriv_beamTangentVec_eps hr_ev hδu_ev ha1 hδu1
  have ha2_ε := hasDerivAt_beamDirector2_eq_var (φ₀ := φ ξ) (δφ := δφ ξ) htriad
    hr_ev.self_of_nhds hδu_ev.self_of_nhds hreg hd
  refine (((ha1_ε.inner ℝ ha2_ε).sub_const
      (beamMetricScalar R_B ξ * beamCurvature3 R_B A_2 ξ)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_beamTangentVec_eps_ne hr_ev.self_of_nhds hδu_ev.self_of_nhds
      hreg] with ε hε
    rw [beamBendingStrain3_def, beamCurvature3_def,
      mul_div_cancel₀ _ (beamMetricScalar_ne_zero hε)]
  · rw [beamBendingStrain3Variation_eq_inner (T := T ξ) (r_B := r_B)
      (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
      (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
      (δu_B := δu_B) (δφ := δφ ξ) (ξ := ξ) hreg
      (isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd (φ ξ))]
    simp only [zero_smul, add_zero]
    rw [real_inner_comm (beamDirector2 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent r_B ξ) (φ ξ))]; ring

private theorem torsion_var_alg_eq (T₀ T' t₀ t' u₁ u₂ : ℝ³) (s Γ : ℝ)
    (hs : s ≠ 0) (hd : srDenom T₀ t₀ ≠ 0)
    (hT : ⟪T₀, T₀⟫ = 1) (ht : ⟪t₀, t₀⟫ = 1) (hTT' : ⟪T₀, T'⟫ = 0) (htt' : ⟪t₀, t'⟫ = 0) :
    -(((⟪T₀ ×₃ ((1 / s) • (u₁ - ⟪t₀, u₁⟫ • t₀)), T' + Γ • t₀ + t'⟫ +
            ⟪T₀ ×₃ t₀, (-⟪t₀, u₁⟫ / s ^ 2) • (s • (Γ • t₀ + t')) + s⁻¹ • u₂⟫) * srDenom T₀ t₀ -
        ⟪T₀ ×₃ t₀, T' + Γ • t₀ + t'⟫ * ⟪T₀, (1 / s) • (u₁ - ⟪t₀, u₁⟫ • t₀)⟫) / srDenom T₀ t₀ ^ 2) =
      (1 / (s * srDenom T₀ t₀)) *
        ⟪((⟪t₀, T'⟫ + ⟪t', T₀⟫) / srDenom T₀ t₀) • (T₀ ×₃ t₀) + Γ • (T₀ ×₃ t₀) -
            (T' ×₃ t₀ + T₀ ×₃ t'), u₁⟫ + ⟪s⁻¹ • (t₀ ×₃ t'), u₁⟫ -
        ⟪(1 / (s * srDenom T₀ t₀)) • (T₀ ×₃ t₀), u₂⟫ := by
  have hcT := congr_arg (fun w ↦ ⟪w, u₁⟫) (cross_sub_vec_eq hT ht T')
  have hct := congr_arg (fun w ↦ ⟪w, u₁⟫) (cross_sub_vec_eq hT ht t')
  have hot := congr_arg (fun w ↦ ⟪w, u₁⟫) (cross_orth_vec_eq (T₀ := T₀) ht htt')
  simp only [beamCross_sub_left, inner_sub_left, real_inner_smul_left, inner_add_left,
    inner_neg_left, hTT', htt', zero_add, add_zero, srDenom_def] at hcT hct hot
  have hcross_t : ⟪T₀ ×₃ t₀, t₀⟫ = 0 := by
    rw [inner_beamCross_left, beamCross_self, inner_zero_right]
  have hcross_u : ∀ v : ℝ³, ⟪T₀ ×₃ u₁, v⟫ = -⟪T₀ ×₃ v, u₁⟫ := fun v ↦ by
    rw [beamCross_anticomm T₀ u₁, inner_neg_left, inner_beamCross_left, real_inner_comm u₁]
  rw [beamCross_smul_right, beamCross_sub_right, beamCross_smul_right, beamCross_anticomm T' t₀]
  simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right, hcross_t, hcross_u,
    real_inner_comm T₀ t', srDenom_def]
  rw [srDenom_def] at hd
  field_simp [hs, hd]
  linear_combination hcT + hct + (1 + ⟪T₀, t₀⟫) * hot

/-- Exact derivative of `beamTorsionalStrain` along `(r_B + ε • δu_B, φ + ε • δφ)` at `ε = 0`. -/
theorem hasDerivAt_beamTorsion {A_2 A_3 T r_B δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ}
    {ξ : ℝ} (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ T ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (T s) (A_2 s) (A_3 s))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hδu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hδφ : DifferentiableAt ℝ δφ ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamTorsionalStrain (beamTorsion A_2 A_3 ξ)
        (beamTorsion
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s)) ξ))
      (beamTorsionVariation T r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        δu_B δφ ξ) (0 : ℝ) := by
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • δu_B s) = r_B := by funext s; simp
  have hFne : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), ξ),
      beamTangentVec r_B p.2 + p.1 • beamTangentVec δu_B p.2 ≠ 0 :=
    ((ha1.continuousAt.comp continuousAt_snd).add
      (continuousAt_fst.smul (hδu1.continuousAt.comp continuousAt_snd))).eventually_ne
      (by simpa using hreg)
  obtain ⟨U, hU, V, hV, hUV⟩ := by
    simpa only [nhds_prod_eq, Filter.eventually_iff, Filter.mem_prod_iff] using hFne
  have ht_eps := hasDerivAt_beamUnitTangent_eps hr_ev.self_of_nhds hδu_ev.self_of_nhds hreg
  have hden_eps : HasDerivAt
      (fun ε : ℝ ↦ srDenom (T ξ) (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ))
      ⟪T ξ, (1 / √(beamMetricScalar r_B ξ)) • (beamTangentVec δu_B ξ -
        ⟪beamUnitTangent r_B ξ, beamTangentVec δu_B ξ⟫ • beamUnitTangent r_B ξ)⟫ (0 : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_const (0 : ℝ) (T ξ)).inner ℝ ht_eps)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
  have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      srDenom (T ξ) (beamUnitTangent (fun s ↦ r_B s + ε • δu_B s) ξ) ≠ 0 :=
    hden_eps.continuousAt.eventually_ne (by simpa using hd)
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hj_inv : HasDerivAt (fun ε : ℝ ↦ (beamJacobian (fun s ↦ r_B s + ε • δu_B s) ξ)⁻¹)
      (-⟪beamUnitTangent r_B ξ, beamTangentVec δu_B ξ⟫ / beamJacobian r_B ξ ^ 2) (0 : ℝ) := by
    refine ((hasDerivAt_beamJacobian_eps hr_ev.self_of_nhds hδu_ev.self_of_nhds hreg).fun_inv
      (by rw [hr0]; exact hj_ne)).congr_deriv ?_; rw [hr0]
  have hsum_eps := (hasDerivAt_const (0 : ℝ) (deriv T ξ)).fun_add
    (hj_inv.fun_smul (hasDerivAt_deriv_beamTangentVec_eps hr_ev hδu_ev ha1 hδu1))
  have hquo_eps := ((hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (T ξ)) ht_eps).inner ℝ
    hsum_eps).fun_div hden_eps (by rw [hr0]; exact hd)
  have hphi_eps : HasDerivAt (fun ε : ℝ ↦ deriv φ ξ + ε * deriv δφ ξ) (deriv δφ ξ) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv δφ ξ)).const_add (deriv φ ξ)
  refine ((hphi_eps.fun_sub hquo_eps).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hU, hd_ev] with ε hεU hεd
    let r_ε : ℝ → ℝ³ := fun s ↦ r_B s + ε • δu_B s
    have htan_ev : ∀ᶠ s in 𝓝 ξ,
        beamTangentVec r_ε s = beamTangentVec r_B s + ε • beamTangentVec δu_B s := by
      filter_upwards [hr_ev, hδu_ev] with s hrs hδus
      exact (hrs.hasDerivAt.add (hδus.hasDerivAt.const_smul ε)).deriv
    have hne_s : ∀ᶠ s in 𝓝 ξ, beamTangentVec r_ε s ≠ 0 := (Filter.eventually_iff.mpr hV).mp
      (htan_ev.mono fun s hts hsV ↦ by rw [hts]; exact hUV (Set.mk_mem_prod hεU hsV))
    have ht_ε := hasDerivAt_beamUnitTangent_space
      ((ha1.add (hδu1.const_smul ε)).congr_of_eventuallyEq htan_ev) hne_s.self_of_nhds
    have hφ_ε : DifferentiableAt ℝ (fun s ↦ φ s + ε • δφ s) ξ := hφ.fun_add (hδφ.const_smul ε)
    have htw := beamTorsion_sr_twist_eq hA2 hA3 hT ht_ε.differentiableAt hφ_ε htriad
      (hne_s.mono fun s hs ↦ norm_beamUnitTangent hs) hεd
    have hsr := srTwist_eq hA2 hT ht_ε.differentiableAt htriad
      (hne_s.mono fun s hs ↦ norm_beamUnitTangent hs) hεd
    have hcross_t : ⟪T ξ ×₃ beamUnitTangent r_ε ξ, beamUnitTangent r_ε ξ⟫ = 0 := by
      rw [inner_beamCross_left, beamCross_self, inner_zero_right]
    have hderiv_t : ⟪T ξ ×₃ beamUnitTangent r_ε ξ, deriv (beamUnitTangent r_ε) ξ⟫ =
        (beamJacobian r_ε ξ)⁻¹ *
          ⟪T ξ ×₃ beamUnitTangent r_ε ξ, deriv (beamTangentVec r_ε) ξ⟫ := by
      rw [ht_ε.deriv, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        hcross_t, mul_zero, sub_zero]
    have hderiv_φ : deriv (fun s ↦ φ s + ε • δφ s) ξ = deriv φ ξ + ε * deriv δφ ξ := by
      simpa [smul_eq_mul] using (hφ.hasDerivAt.fun_add (hδφ.hasDerivAt.const_smul ε)).deriv
    dsimp only [r_ε] at htw hsr hderiv_t
    rw [beamTorsionalStrain_def, htw, hsr, hderiv_φ, inner_add_right, hderiv_t, inner_add_right,
      real_inner_smul_right]; ring
  · have h0 := htriad.self_of_nhds
    have ht_space := hasDerivAt_beamUnitTangent_space ha1 hreg
    have hcur := isPositivelyOrientedTriad_beamDirector h0 (norm_beamUnitTangent hreg) hd (φ ξ)
    let a_2 : ℝ → ℝ³ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let a_3 : ℝ → ℝ³ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    have ht'_eq := deriv_beamUnitTangent_eq (a_2 := a_2) (a_3 := a_3) ha1 hreg hcur
    have ha1'_eq := deriv_beamTangentVec_eq (a_2 := a_2) (a_3 := a_3) hreg hcur
    have hT_sq : ⟪T ξ, T ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0.1, one_pow]
    have ht_sq : ⟪beamUnitTangent r_B ξ, beamUnitTangent r_B ξ⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_beamUnitTangent hreg, one_pow]
    have hTT' : ⟪T ξ, deriv T ξ⟫ = 0 := inner_deriv_self_zero hT (htriad.mono fun _ h ↦ h.1)
    have htt' : ⟪beamUnitTangent r_B ξ, deriv (beamUnitTangent r_B) ξ⟫ = 0 := by
      rw [ht'_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        hcur.2.2.2.1, hcur.2.2.2.2.1, mul_zero, mul_zero, sub_zero]
    have ha1'_red : deriv (beamTangentVec r_B) ξ = √(beamMetricScalar r_B ξ) •
        (beamChristoffel r_B ξ • beamUnitTangent r_B ξ + deriv (beamUnitTangent r_B) ξ) := by
      rw [ha1'_eq, ht'_eq, ← beamTangentVec_eq_smul_beamUnitTangent, ← beamJacobian_eq_sqrt]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring_nf; rw [beamJacobian_sq r_B ξ]
    have hd_inner : deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ =
        ⟪beamUnitTangent r_B ξ, deriv T ξ⟫ + ⟪deriv (beamUnitTangent r_B) ξ, T ξ⟫ :=
      (ht_space.differentiableAt.hasDerivAt.inner ℝ hT.hasDerivAt).deriv
    have hd_cross : deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ =
        deriv T ξ ×₃ beamUnitTangent r_B ξ + T ξ ×₃ deriv (beamUnitTangent r_B) ξ :=
      (hasDerivAt_beamCross hT.hasDerivAt ht_space.differentiableAt.hasDerivAt).deriv
    have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := by rw [← beamJacobian_eq_sqrt]; exact hj_ne
    have hcurv_red : beamCurvature2 r_B a_3 ξ • a_2 ξ + beamCurvature3 r_B a_2 ξ • a_3 ξ =
        (√(beamMetricScalar r_B ξ))⁻¹ •
          (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ) := by
      rw [ht'_eq, beamCross_sub_right, beamCross_smul_right, beamCross_smul_right,
        hcur.2.2.2.2.2.2, hcur.cross_one_three, ← beamJacobian_eq_sqrt]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]; field_simp [hj_ne]; ring
    have halg := torsion_var_alg_eq (T ξ) (deriv T ξ) (beamUnitTangent r_B ξ)
      (deriv (beamUnitTangent r_B) ξ) (beamTangentVec δu_B ξ) (deriv (beamTangentVec δu_B) ξ)
      (√(beamMetricScalar r_B ξ)) (beamChristoffel r_B ξ) hs_ne hd hT_sq ht_sq hTT' htt'
    have hinv_cancel : ∀ v : ℝ³,
        (√(beamMetricScalar r_B ξ))⁻¹ • (√(beamMetricScalar r_B ξ) • v) = v := fun v ↦ by
      rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    rw [beamTorsionVariation_def, hd_inner, hd_cross, hcurv_red, hr0, ha1'_red,
      beamJacobian_eq_sqrt, hinv_cancel]
    simp only [zero_add, beamCross_zero_left]
    rw [add_comm ((√(beamMetricScalar r_B ξ))⁻¹ • deriv (beamTangentVec δu_B) ξ),
      ← add_assoc (deriv T ξ), add_comm ⟪T ξ ×₃ beamUnitTangent r_B ξ, _⟫]; linarith [halg]

private theorem inner_toLp3 (a b c d e f : ℝ) :
    ⟪(toLp 2 ![a, b, c] : ℝ³), (toLp 2 ![d, e, f] : ℝ³)⟫ = a * d + b * e + c * f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private theorem cross_toLp3 (a b c d e f : ℝ) :
    (toLp 2 ![a, b, c] : ℝ³) ×₃ (toLp 2 ![d, e, f] : ℝ³) =
      toLp 2 ![b * f - c * e, c * d - a * f, a * e - b * d] :=
  ext_ofLp3 fun i ↦ by fin_cases i <;> simp [beamCross_apply, cross_apply]

/-- **Counterexample (printed Eq. (39) current-vs-reference curvatures and `√a` factors)**:
on the straight reference curve `R_B(s) = (s, 0, 0)` (`K_2 = K_3 = 0`) with deformed curve
`r_B(s) = (s ^ 2, 2 * s, s ^ 2)`, zero twist `φ = 0`, and variation `δu_B(s) = (0, 0, s)`,
`δφ = 0` at `ξ = 0`, we have `a = 4`, `√a = 2`, `k_2 = k_3 = -1 / 2`, and the exact first
variations `(δκ_1, δκ_2, δκ_3) = (0, 1, -1)` strictly differ in every component from printed
Eq. (39) (`(1 / 4, 0, 0)`). -/
theorem erratum_beamStrainVariation_cur_vs_ref :
    let R_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, 0, 0]
    let A_2 : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 1, 0]
    let A_3 : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 0, 1]
    let T : ℝ → ℝ³ := beamUnitTangent R_B
    let r_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s ^ 2, 2 * s, s ^ 2]
    let φ : ℝ → ℝ := fun _ ↦ 0
    let δu_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![0, 0, s]
    let δφ : ℝ → ℝ := fun _ ↦ 0
    let a_2 : ℝ → ℝ³ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let a_3 : ℝ → ℝ³ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let printed_δκ₁ :=
      deriv δφ 0 + (1 / (beamMetricScalar r_B 0 * srDenom (T 0) (beamUnitTangent r_B 0))) *
          ⟪(deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) 0 /
                srDenom (T 0) (beamUnitTangent r_B 0)) • (T 0 ×₃ beamUnitTangent r_B 0) +
              beamChristoffel r_B 0 • (T 0 ×₃ beamUnitTangent r_B 0) -
              deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) 0, beamTangentVec δu_B 0⟫ +
        (1 / beamMetricScalar r_B 0) *
          ⟪beamCurvature2 R_B A_3 0 • a_2 0 + beamCurvature3 R_B A_2 0 • a_3 0,
            beamTangentVec δu_B 0⟫ -
        ⟪(1 / (beamMetricScalar r_B 0 * srDenom (T 0) (beamUnitTangent r_B 0))) •
            (T 0 ×₃ beamUnitTangent r_B 0), deriv (beamTangentVec δu_B) 0⟫
    let printed_δκ₂ :=
      ⟪beamChristoffel r_B 0 • a_3 0 - (beamCurvature3 R_B A_2 0 /
          srDenom (T 0) (beamUnitTangent r_B 0)) • (T 0 ×₃ beamUnitTangent r_B 0),
        beamTangentVec δu_B 0⟫ - ⟪a_3 0, deriv (beamTangentVec δu_B) 0⟫ +
        beamMetricScalar r_B 0 * beamCurvature3 R_B A_2 0 * δφ 0
    let printed_δκ₃ :=
      ⟪-(beamChristoffel r_B 0 • a_2 0) + (beamCurvature2 R_B A_3 0 /
          srDenom (T 0) (beamUnitTangent r_B 0)) • (T 0 ×₃ beamUnitTangent r_B 0),
        beamTangentVec δu_B 0⟫ + ⟪a_2 0, deriv (beamTangentVec δu_B) 0⟫ -
        beamMetricScalar r_B 0 * beamCurvature2 R_B A_3 0 * δφ 0
    0 < beamJacobian R_B 0 ∧ 0 < beamJacobian r_B 0 ∧
      srDenom (T 0) (beamUnitTangent r_B 0) ≠ 0 ∧
      beamTorsionVariation T r_B a_2 a_3 δu_B δφ 0 = 0 ∧ printed_δκ₁ = 1 / 4 ∧
      beamTorsionVariation T r_B a_2 a_3 δu_B δφ 0 ≠ printed_δκ₁ ∧
      beamBendingStrain2Variation (T 0) r_B a_2 a_3 δu_B (δφ 0) 0 = 1 ∧ printed_δκ₂ = 0 ∧
      beamBendingStrain2Variation (T 0) r_B a_2 a_3 δu_B (δφ 0) 0 ≠ printed_δκ₂ ∧
      beamBendingStrain3Variation (T 0) r_B a_2 a_3 δu_B (δφ 0) 0 = -1 ∧ printed_δκ₃ = 0 ∧
      beamBendingStrain3Variation (T 0) r_B a_2 a_3 δu_B (δφ 0) 0 ≠ printed_δκ₃ := by
  intro R_B A_2 A_3 T r_B φ δu_B δφ a_2 a_3 printed_δκ₁ printed_δκ₂ printed_δκ₃
  have hR_tan : beamTangentVec R_B = fun _ ↦ (toLp 2 ![1, 0, 0] : ℝ³) := funext fun s ↦
    (hasDerivAt_toLp3 (hasDerivAt_id s) (hasDerivAt_const s 0) (hasDerivAt_const s 0)).deriv
  have hR_m : ∀ s, beamMetricScalar R_B s = 1 := fun s ↦ by
    rw [beamMetricScalar_def, hR_tan, inner_toLp3]; norm_num
  have hR_j : ∀ s, beamJacobian R_B s = 1 := fun s ↦ by
    rw [beamJacobian_eq_sqrt, hR_m, Real.sqrt_one]
  have hT_fn : T = fun _ ↦ (toLp 2 ![1, 0, 0] : ℝ³) := funext fun s ↦ by
    simp only [T, beamUnitTangent_def, hR_j, inv_one, one_smul, hR_tan]
  have hR_deriv : deriv (beamTangentVec R_B) 0 = 0 := by rw [hR_tan]; simp
  have hr_tan : beamTangentVec r_B = fun s ↦ (toLp 2 ![2 * s, 2, 2 * s] : ℝ³) := funext fun s ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa [mul_comm] using hasDerivAt_pow 2 s
    exact (hasDerivAt_toLp3 hp (by simpa using (hasDerivAt_id s).const_mul 2) hp).deriv
  have ha1_deriv : HasDerivAt (beamTangentVec r_B) (toLp 2 ![2, 0, 2]) 0 := by
    rw [hr_tan]
    exact hasDerivAt_toLp3 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2)
      (hasDerivAt_const 0 2) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2)
  have hδu_tan : beamTangentVec δu_B = fun _ ↦ (toLp 2 ![0, 0, 1] : ℝ³) := funext fun s ↦
    (hasDerivAt_toLp3 (hasDerivAt_const s 0) (hasDerivAt_const s 0) (hasDerivAt_id s)).deriv
  have hδu_deriv : deriv (beamTangentVec δu_B) 0 = 0 := by rw [hδu_tan]; simp
  have hr0_tan : beamTangentVec r_B 0 = toLp 2 ![0, 2, 0] := by simpa using congrFun hr_tan 0
  have hreg : beamTangentVec r_B 0 ≠ 0 := by
    rw [hr0_tan]; intro h; have h1 := congr_arg (fun v : ℝ³ ↦ v.ofLp 1) h; simp at h1
  have hr0_m : beamMetricScalar r_B 0 = 4 := by
    rw [beamMetricScalar_def, hr0_tan, inner_toLp3]; norm_num
  have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr0_j : beamJacobian r_B 0 = 2 := by rw [beamJacobian_eq_sqrt, hr0_m, hsq4]
  have ht0 : beamUnitTangent r_B 0 = toLp 2 ![0, 1, 0] := by
    rw [beamUnitTangent_def, hr0_j, hr0_tan]; exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have hd0 : srDenom (T 0) (beamUnitTangent r_B 0) = 1 := by
    rw [srDenom_def, hT_fn, ht0, inner_toLp3]; norm_num
  have ha20 : a_2 0 = toLp 2 ![-1, 0, 0] := by
    simp only [a_2, beamDirector2_def, srDirector_def, φ, Real.cos_zero, Real.sin_zero,
      one_smul, zero_smul, add_zero]
    rw [hd0, hT_fn, ht0, div_one, show ⟪A_2 0, toLp 2 ![0, 1, 0]⟫ = 1 by
      simp only [A_2, inner_toLp3]; norm_num, one_smul]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [A_2]
  have ha30 : a_3 0 = toLp 2 ![0, 0, 1] := by
    simp only [a_3, beamDirector3_def, srDirector_def, φ, Real.cos_zero, Real.sin_zero,
      neg_zero, zero_smul, zero_add, one_smul]
    rw [hd0, hT_fn, ht0, div_one, show ⟪A_3 0, toLp 2 ![0, 1, 0]⟫ = 0 by
      simp only [A_3, inner_toLp3]; norm_num, zero_smul, sub_zero]
  have ht_space := hasDerivAt_beamUnitTangent_space ha1_deriv.differentiableAt hreg
  have ht0' : deriv (beamUnitTangent r_B) 0 = toLp 2 ![1, 0, 1] := by
    rw [ht_space.deriv, hr0_j, ha1_deriv.deriv, ht0, inner_toLp3]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have hT0 : HasDerivAt T 0 0 := by rw [hT_fn]; exact hasDerivAt_const 0 _
  have hd_inner : deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) 0 = 1 := by
    rw [(ht_space.differentiableAt.hasDerivAt.inner ℝ hT0).deriv, ht0', ht0, hT_fn, inner_toLp3]
    norm_num
  have hd_cross : deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) 0 = toLp 2 ![0, -1, 0] := by
    rw [(hasDerivAt_beamCross hT0 ht_space.differentiableAt.hasDerivAt).deriv, hT_fn, ht0',
      beamCross_zero_left, zero_add, cross_toLp3]; norm_num
  have hK2 : beamCurvature2 R_B A_3 0 = 0 := by simp [hR_deriv]
  have hK3 : beamCurvature3 R_B A_2 0 = 0 := by simp [hR_deriv]
  have hΓ : beamChristoffel r_B 0 = 0 := by
    rw [beamChristoffel_def, ha1_deriv.deriv, hr0_tan, hr0_m, inner_toLp3]; norm_num
  have hk2 : beamCurvature2 r_B a_3 0 = -1 / 2 := by
    rw [beamCurvature2_def, ha1_deriv.deriv, ha30, hr0_m, inner_toLp3]; norm_num
  have hk3 : beamCurvature3 r_B a_2 0 = -1 / 2 := by
    rw [beamCurvature3_def, ha1_deriv.deriv, ha20, hr0_m, inner_toLp3]; norm_num
  have hδφ0 : deriv δφ 0 = 0 := by simp [δφ]
  have hδu0 : beamTangentVec δu_B 0 = toLp 2 ![0, 0, 1] := congrFun hδu_tan 0
  have hT_cross_t : T 0 ×₃ beamUnitTangent r_B 0 = toLp 2 ![0, 0, 1] := by
    rw [hT_fn, ht0, cross_toLp3]; norm_num
  have hdiff : (toLp 2 ![0, 0, 1] : ℝ³) - toLp 2 ![0, -1, 0] = toLp 2 ![0, 1, 1] :=
    ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have hcurv_sum : (-1 / 2 : ℝ) • (toLp 2 ![-1, 0, 0] : ℝ³) +
      (-1 / 2 : ℝ) • (toLp 2 ![0, 0, 1] : ℝ³) = toLp 2 ![1 / 2, 0, -1 / 2] :=
    ext_ofLp3 fun i ↦ by fin_cases i <;> simp; norm_num
  have hδ1 : beamTorsionVariation T r_B a_2 a_3 δu_B δφ 0 = 0 := by
    rw [beamTorsionVariation_def, hδφ0, hr0_m, hsq4, hd0, hd_inner, hΓ, hd_cross, hT_cross_t,
      hk2, hk3, ha20, ha30, hδu0, hδu_deriv, inner_zero_right, sub_zero]
    simp only [one_smul, zero_smul, add_zero, div_one]
    rw [hdiff, hcurv_sum, inner_toLp3, inner_toLp3]; norm_num
  have hp1 : printed_δκ₁ = 1 / 4 := by
    dsimp only [printed_δκ₁]
    rw [hδφ0, hr0_m, hd0, hd_inner, hΓ, hd_cross, hT_cross_t, hK2, hK3, hδu0, hδu_deriv,
      inner_zero_right, sub_zero]
    simp only [one_smul, zero_smul, add_zero, div_one, inner_zero_left, mul_zero]
    rw [hdiff, inner_toLp3]; norm_num
  have hδ2 : beamBendingStrain2Variation (T 0) r_B a_2 a_3 δu_B (δφ 0) 0 = 1 := by
    rw [beamBendingStrain2Variation_def, hr0_m, hsq4, hΓ, hk3, hd0, hT_cross_t, hδu0, hδu_deriv,
      inner_zero_right]; simp only [δφ, zero_smul, zero_sub, mul_zero, sub_zero, add_zero,
      div_one, inner_neg_left, real_inner_smul_left, inner_toLp3]; norm_num
  have hp2 : printed_δκ₂ = 0 := by dsimp only [printed_δκ₂]; rw [hΓ, hK3, hδu_deriv]; simp [δφ]
  have hδ3 : beamBendingStrain3Variation (T 0) r_B a_2 a_3 δu_B (δφ 0) 0 = -1 := by
    rw [beamBendingStrain3Variation_def, hr0_m, hsq4, hΓ, hk2, hd0, hT_cross_t, hδu0, hδu_deriv,
      inner_zero_right]; simp only [δφ, zero_smul, neg_zero, zero_add, mul_zero, add_zero,
      sub_zero, div_one, real_inner_smul_left, inner_toLp3]; norm_num
  have hp3 : printed_δκ₃ = 0 := by dsimp only [printed_δκ₃]; rw [hΓ, hK2, hδu_deriv]; simp [δφ]
  refine ⟨by rw [hR_j]; norm_num, by rw [hr0_j]; norm_num, by rw [hd0]; norm_num, hδ1, hp1,
    by linarith, hδ2, hp2, by linarith, hδ3, hp3, by linarith⟩

/-! ### Section 3.2.3: External point-moment and integrated internal virtual work -/

/-- External virtual work of a point moment `M` at `ξ_c`: `δΠ_{ext} = ⟪M, δw(ξ_c)⟫`. -/
def beamPointMomentVirtualWork (M T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ ξ_c : ℝ) : ℝ :=
  ⟪M, beamSpinVariation T r_B δu_B δφ ξ_c⟫

theorem beamPointMomentVirtualWork_def (M T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ ξ_c : ℝ) :
    beamPointMomentVirtualWork M T r_B δu_B δφ ξ_c =
      ⟪M, beamSpinVariation T r_B δu_B δφ ξ_c⟫ := by rfl

@[simp, grind =]
theorem beamPointMomentVirtualWork_apply (M T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ ξ_c : ℝ) :
    beamPointMomentVirtualWork M T r_B δu_B δφ ξ_c =
      ⟪M, beamSpinVariation T r_B δu_B δφ ξ_c⟫ := by rfl

/-- Eq. (40) expanded form of the external point-moment virtual work:
`⟪M, t⟫ * δφ - ⟪M, t⟫ * (⟪T ×₃ t, δu_{B,1}⟫ / (√a * t_T)) + ⟪(1 / √a) • (M ×₃ t), δu_{B,1}⟫`. -/
theorem beamPointMomentVirtualWork_eq (M T : ℝ³) (r_B δu_B : ℝ → ℝ³) (δφ ξ_c : ℝ) :
    beamPointMomentVirtualWork M T r_B δu_B δφ ξ_c =
      ⟪M, beamUnitTangent r_B ξ_c⟫ * δφ -
        ⟪M, beamUnitTangent r_B ξ_c⟫ *
          (⟪T ×₃ beamUnitTangent r_B ξ_c, beamTangentVec δu_B ξ_c⟫ /
            (√(beamMetricScalar r_B ξ_c) * srDenom T (beamUnitTangent r_B ξ_c))) +
        ⟪(1 / √(beamMetricScalar r_B ξ_c)) • (M ×₃ beamUnitTangent r_B ξ_c),
          beamTangentVec δu_B ξ_c⟫ := by
  rw [beamPointMomentVirtualWork_def, beamSpinVariation_def, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, ← inner_beamCross_left,
    ← inner_beamCross_left]; ring

/-- Integrated internal virtual work
`δΠ_{B,str} = ∫_{L_B} (N δε_{11} + M¹ δκ₁ + M² δκ₂ + M³ δκ₃) J_B`
of the Bernoulli–Euler beam along `(r_B + ε • δu_B, φ + ε • δφ)`. -/
def beamVirtualWork (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) : ℝ :=
  ∫ ξ in L_B, beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
    (beamAxialStrain R_B r_B ξ) (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion
      (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s))
      (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s)) ξ))
    (beamBendingStrain2 R_B A_3 r_B (fun s ↦ beamDirector3 (A_2 s) (A_3 s)
      (beamUnitTangent R_B s) (beamUnitTangent r_B s) (φ s)) ξ)
    (beamBendingStrain3 R_B A_2 r_B (fun s ↦ beamDirector2 (A_2 s) (A_3 s)
      (beamUnitTangent R_B s) (beamUnitTangent r_B s) (φ s)) ξ)
    (beamAxialStrainVariation r_B δu_B ξ) (beamTorsionVariation (beamUnitTangent R_B) r_B
      (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s))
      (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s)) δu_B δφ ξ)
    (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_B
      (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s))
      (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s)) δu_B (δφ ξ) ξ)
    (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_B
      (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s))
      (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
        (beamUnitTangent r_B s) (φ s)) δu_B (δφ ξ) ξ)

theorem beamVirtualWork_def (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) :
    beamVirtualWork E μ L_B A_B R_B A_2 A_3 r_B δu_B φ δφ =
      ∫ ξ in L_B, beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
        (beamAxialStrain R_B r_B ξ) (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) ξ))
        (beamBendingStrain2 R_B A_3 r_B (fun s ↦ beamDirector3 (A_2 s) (A_3 s)
          (beamUnitTangent R_B s) (beamUnitTangent r_B s) (φ s)) ξ)
        (beamBendingStrain3 R_B A_2 r_B (fun s ↦ beamDirector2 (A_2 s) (A_3 s)
          (beamUnitTangent R_B s) (beamUnitTangent r_B s) (φ s)) ξ)
        (beamAxialStrainVariation r_B δu_B ξ) (beamTorsionVariation (beamUnitTangent R_B) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) δu_B δφ ξ)
        (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) δu_B (δφ ξ) ξ)
        (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) δu_B (δφ ξ) ξ) := by rfl

@[simp, grind =]
theorem beamVirtualWork_apply (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) :
    beamVirtualWork E μ L_B A_B R_B A_2 A_3 r_B δu_B φ δφ =
      ∫ ξ in L_B, beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
        (beamAxialStrain R_B r_B ξ) (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) ξ))
        (beamBendingStrain2 R_B A_3 r_B (fun s ↦ beamDirector3 (A_2 s) (A_3 s)
          (beamUnitTangent R_B s) (beamUnitTangent r_B s) (φ s)) ξ)
        (beamBendingStrain3 R_B A_2 r_B (fun s ↦ beamDirector2 (A_2 s) (A_3 s)
          (beamUnitTangent R_B s) (beamUnitTangent r_B s) (φ s)) ξ)
        (beamAxialStrainVariation r_B δu_B ξ) (beamTorsionVariation (beamUnitTangent R_B) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) δu_B δφ ξ)
        (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) δu_B (δφ ξ) ξ)
        (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) δu_B (δφ ξ) ξ) := by rfl

/-- Eq. (36): integrating the `ε = 0` directional derivative of
`beamStrainEnergyDensity` along `(r_B + ε • δu_B, φ + ε • δφ)` over `L_B` yields
`beamVirtualWork`. -/
theorem setIntegral_deriv_beamStrainEnergyDensity_eq_beamVirtualWork
    (E μ : ℝ) {L_B : Set ℝ} (A_B : Set ℝ²) {R_B A_2 A_3 r_B δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ}
    (hL : MeasurableSet L_B)
    (hA2 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_2 ξ) (hA3 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_3 ξ)
    (hT : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ ξ ∈ L_B,
      ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_ev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hδu_ev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hδu1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ ξ) (hδφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ δφ ξ)
    (hreg : ∀ ξ ∈ L_B, beamTangentVec r_B ξ ≠ 0)
    (hd : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    (∫ ξ in L_B, deriv (fun ε : ℝ ↦
        beamStrainEnergyDensity E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B (fun s ↦ r_B s + ε • δu_B s) ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s)) ξ))
          (beamBendingStrain2 R_B A_3 (fun s ↦ r_B s + ε • δu_B s)
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s)) ξ)
          (beamBendingStrain3 R_B A_2 (fun s ↦ r_B s + ε • δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • δu_B u) s) (φ s + ε • δφ s)) ξ))
      0) = beamVirtualWork E μ L_B A_B R_B A_2 A_3 r_B δu_B φ δφ := by
  rw [beamVirtualWork_def]
  refine MeasureTheory.setIntegral_congr_fun hL fun ξ hξ ↦ ?_
  have hε := hasDerivAt_beamAxialStrain (R_B := R_B)
    (hr_ev ξ hξ).self_of_nhds (hδu_ev ξ hξ).self_of_nhds
  have hκ₁ := hasDerivAt_beamTorsion (hA2 ξ hξ) (hA3 ξ hξ) (hT ξ hξ) (htriad ξ hξ) (hr_ev ξ hξ)
    (hδu_ev ξ hξ) (ha1 ξ hξ) (hδu1 ξ hξ) (hφ ξ hξ) (hδφ ξ hξ) (hreg ξ hξ) (hd ξ hξ)
  have hκ₂ := hasDerivAt_beamBendingStrain2 (R_B := R_B) (φ := φ) (δφ := δφ)
    (htriad ξ hξ).self_of_nhds (hr_ev ξ hξ) (hδu_ev ξ hξ) (ha1 ξ hξ) (hδu1 ξ hξ)
    (hreg ξ hξ) (hd ξ hξ)
  have hκ₃ := hasDerivAt_beamBendingStrain3 (R_B := R_B) (φ := φ) (δφ := δφ)
    (htriad ξ hξ).self_of_nhds (hr_ev ξ hξ) (hδu_ev ξ hξ) (ha1 ξ hξ) (hδu1 ξ hξ)
    (hreg ξ hξ) (hd ξ hξ)
  simpa only [zero_smul, add_zero] using (hasDerivAt_beamStrainEnergyDensity E μ A_B
    (beamMetricScalar R_B ξ) (beamJacobian R_B ξ) hε hκ₁ hκ₂ hκ₃).deriv

end Papers.arxiv_2602_24076
end
