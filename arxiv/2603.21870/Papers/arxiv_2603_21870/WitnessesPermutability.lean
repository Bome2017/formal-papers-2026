module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.Witnesses

import PaperLib.Geometry.DifferentialGeometry.LorentzBoost
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Papers.arxiv_2603_21870.SmoothIsothermic

/-!
# Global Permutability Witnesses in `ℝ^{4,2}`

Global non-vacuity witnesses of Theorem 2.3 (`permiso_isotropic_darboux`),
`lieDarbouxTransform_of_permiso`, and `isLegendreMap_omegaContactElement` on `ℝ` via
`φ(x) = Real.exp x` in `ℝ^{4,2}`:
- `expPlusSurface`, `expNegSurface`, `expHatPlusSurface`, `expTauHatForm`
- `expPermiso_witness`, `expLieDarboux_witness`, `expOmega_isSmoothOmega`, `expOmega_isLegendreMap`

See `Papers.arxiv_2603_21870.Witnesses` for shared constructions and `ℝ^{4,1}`/`Ω`-surface
witnesses, and `Papers.arxiv_2603_21870.WitnessesOmega` for `Ω`-subclass witnesses.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section PermutabilityWitness

/-- First enveloping congruence `S⁺` with `φ(x) = exp x` for global Theorem 2.3 witness. -/
def expPlusSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkOmegaPlusSurface Real.exp Real.contDiff_exp 1 one_ne_zero

private theorem expPlusSurface_lift :
    expPlusSurface.lift = fun x ↦ vPlus42 + Real.exp x • wPlus42 :=
  mkOmegaPlusSurface_lift _ _ _ _

private theorem expPlusSurface_eta : expPlusSurface.eta = omegaEta42 1 :=
  mkOmegaPlusSurface_eta _ _ _ _

/-- Second enveloping congruence `S⁻` with `ψ(x) = (1/2) exp (-x)` for global Theorem 2.3
witness. -/
def expNegSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkOmegaNegSurface (fun x ↦ (1 / 2 : ℝ) * Real.exp (-x))
    (contDiff_const.mul (contDiff_id.neg.exp)) 1 one_ne_zero

private theorem expNegSurface_lift :
    expNegSurface.lift = fun x ↦ wPlus42 + ((1 / 2 : ℝ) * Real.exp (-x)) • vPlus42 :=
  mkOmegaNegSurface_lift _ _ _ _

private def expIsoTau (_ : ℝ) : ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) :=
  ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42

private def expIsoTauForm :
    SmoothForm 𝓘(ℝ, ℝ) ℝ (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0 :=
  zeroFormOfFn (fun x : ℝ ↦ ((0 : ℝ) * x + 1) • omegaEndo42)
    (((contDiff_const.mul contDiff_id).add contDiff_const).smul contDiff_const)

private theorem expOmega_iso_witness :
    IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1)
      expPlusSurface expNegSurface expIsoTau expIsoTauForm := by
  have hnd : ∀ x : ℝ, 1 - Real.exp x * ((1 / 2 : ℝ) * Real.exp (-x)) ≠ 0 := fun x ↦ by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; norm_num
  rw [show expIsoTau = fun x : ℝ ↦
    ((0 : ℝ) * x + 1) • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) from
      funext fun x ↦ by simp [expIsoTau]]
  exact mkOmegaIsoWith Real.exp (fun x ↦ (1 / 2 : ℝ) * Real.exp (-x)) Real.contDiff_exp
    (contDiff_const.mul (contDiff_id.neg.exp)) hnd 1 1 0 1 one_ne_zero one_ne_zero (by norm_num)

private def expHatPlusLift (x : ℝ) : PseudoEuclideanSpace 3 1 :=
  (vMinus42 + wMinus42) - (2 * x) • (wPlus42 - vPlus42)

private theorem expHatPlusLift_null (x : ℝ) :
    pseudoMetric 3 1 (expHatPlusLift x) (expHatPlusLift x) = 0 := by
  rw [expHatPlusLift, vPlus42_def, vMinus42_def, wPlus42_def, wMinus42_def]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, pseudoMetric42_basis, signatureSign_apply]
  norm_num
  ring

private theorem expHatPlusLift_inners (x : ℝ) :
    pseudoMetric 3 1 (expHatPlusLift x) wPlus42 = 2 ∧
    pseudoMetric 3 1 (expHatPlusLift x) vPlus42 = 2 := by
  constructor <;>
    (rw [expHatPlusLift, vPlus42_def, vMinus42_def, wPlus42_def, wMinus42_def]
     simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
       LinearMap.smul_apply, smul_eq_mul, pseudoMetric42_basis, signatureSign_apply]
     norm_num)

private theorem expHatPlusLift_ne_zero (x : ℝ) : expHatPlusLift x ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · wPlus42) h
  rw [map_zero, (expHatPlusLift_inners x).1] at h0; norm_num at h0

private def expHatPlusCoeff (x : ℝ) : ℝ := Real.exp x / (2 * (1 + Real.exp x) ^ 2)

private def expHatPlusEndo (x : ℝ) :=
  expHatPlusCoeff x • wedgeCLM42 (expHatPlusLift x) (vPlus42 - wPlus42)

private theorem expHatPlusEndo_eq (x : ℝ) :
    expHatPlusEndo x =
      expHatPlusCoeff x • wedgeCLM42 (vMinus42 + wMinus42) (vPlus42 - wPlus42) := by
  ext y i
  have hsq : ExteriorAlgebra.ι ℝ (wPlus42 - vPlus42) * ExteriorAlgebra.ι ℝ (vPlus42 - wPlus42) =
      0 := by
    rw [show wPlus42 - vPlus42 = -(vPlus42 - wPlus42) by module, map_neg, neg_mul,
      ExteriorAlgebra.ι_sq_zero, neg_zero]
  have hsub : ExteriorAlgebra.ι ℝ ((vMinus42 + wMinus42) - (2 * x) • (wPlus42 - vPlus42)) *
      ExteriorAlgebra.ι ℝ (vPlus42 - wPlus42) =
      ExteriorAlgebra.ι ℝ (vMinus42 + wMinus42) * ExteriorAlgebra.ι ℝ (vPlus42 - wPlus42) := by
    rw [map_sub, map_smul, sub_mul, Algebra.smul_mul_assoc, hsq, smul_zero, sub_zero]
  rw [expHatPlusEndo, smul_apply, smul_apply, wedgeCLM42_apply, wedgeCLM42_apply,
    expHatPlusLift, hsub]

private theorem expHatPlusEndo_contDiff : ContDiff ℝ ∞ expHatPlusEndo := by
  rw [show expHatPlusEndo = fun x ↦
    expHatPlusCoeff x • wedgeCLM42 (vMinus42 + wMinus42) (vPlus42 - wPlus42) from
      funext expHatPlusEndo_eq]
  exact (Real.contDiff_exp.div (contDiff_const.mul ((contDiff_const.add Real.contDiff_exp).pow 2))
    (fun x ↦ by positivity)).smul contDiff_const

private theorem expHatPlusEndo_ne_zero (x : ℝ) : expHatPlusEndo x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T ↦ T wPlus42) h
  simp only [expHatPlusEndo, smul_apply, wedgeCLM42_apply, zero_apply,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hw_perp : pseudoMetric 3 1 wPlus42 (vPlus42 - wPlus42) = 0 := by
    simp [map_sub, (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42, vPlus42_wPlus42_ortho,
      wPlus42_null]
  rw [(pseudoMetric_isSymm 3 1).eq wPlus42 (expHatPlusLift x), (expHatPlusLift_inners x).1,
    hw_perp, zero_smul, sub_zero, smul_eq_zero] at h0
  rcases h0 with hc | hv
  · exact (show 0 < expHatPlusCoeff x by unfold expHatPlusCoeff; positivity).ne' hc
  · have h2 := congrArg (pseudoMetric 3 1 vMinus42) hv
    rw [map_zero, map_smul, smul_eq_mul, vPlus42_def, vMinus42_def, wPlus42_def] at h2
    simp only [map_add, map_sub, LinearMap.sub_apply, pseudoMetric42_basis,
      signatureSign_apply] at h2
    norm_num at h2

/-- Darboux transform `Ŝ⁺` of `expPlusSurface` with `μ = 1`. -/
def expHatPlusSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkWedgeSurface42 expHatPlusLift (fun _ ↦ vPlus42 - wPlus42)
    expHatPlusLift_null expHatPlusLift_ne_zero
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).smul contDiff_const))
    (fun x ↦ by simp [map_sub, (expHatPlusLift_inners x).1, (expHatPlusLift_inners x).2])
    expHatPlusCoeff expHatPlusEndo
    (fun x y ↦ by simp only [expHatPlusEndo, smul_apply, wedgeCLM42_apply])
    expHatPlusEndo_contDiff expHatPlusEndo_ne_zero

private theorem expHatPlusSurface_lift : expHatPlusSurface.lift = expHatPlusLift :=
  mkWedgeSurface42_lift _ _ _ _ _ _ _ _ _ _ _

private theorem expHatPlusSurface_eta :
    expHatPlusSurface.eta = oneFormOnReal expHatPlusEndo expHatPlusEndo_contDiff :=
  mkWedgeSurface42_eta _ _ _ _ _ _ _ _ _ _ _

private theorem expPlus_hatPlus_inner (x : ℝ) :
    pseudoMetric 3 1 (expPlusSurface.lift x) (expHatPlusSurface.lift x) = 2 * (1 + Real.exp x) := by
  rw [expPlusSurface_lift, expHatPlusSurface_lift]
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (pseudoMetric_isSymm 3 1).eq vPlus42, (expHatPlusLift_inners x).2,
    (pseudoMetric_isSymm 3 1).eq wPlus42, (expHatPlusLift_inners x).1]; ring

private theorem expNeg_hatPlus_inner (x : ℝ) :
    pseudoMetric 3 1 (expNegSurface.lift x) (expHatPlusSurface.lift x) = 2 + Real.exp (-x) := by
  rw [expNegSurface_lift, expHatPlusSurface_lift]
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (pseudoMetric_isSymm 3 1).eq wPlus42, (expHatPlusLift_inners x).1,
    (pseudoMetric_isSymm 3 1).eq vPlus42, (expHatPlusLift_inners x).2]; ring

private def expBoostInv (t x : ℝ) (w : PseudoEuclideanSpace 3 1) : PseudoEuclideanSpace 3 1 :=
  w + (((1 - t) - 1) * (pseudoMetric 3 1 w (expHatPlusSurface.lift x) /
      (2 * (1 + Real.exp x)))) • expPlusSurface.lift x +
    (((1 - t)⁻¹ - 1) * (pseudoMetric 3 1 w (expPlusSurface.lift x) /
      (2 * (1 + Real.exp x)))) • expHatPlusSurface.lift x

private def expBoostInvDeriv (t x : ℝ) (w : PseudoEuclideanSpace 3 1) : PseudoEuclideanSpace 3 1 :=
  let d := 2 * (1 + Real.exp x); let v := expPlusSurface.lift x; let v' := expHatPlusSurface.lift x
  let f' := (pseudoMetric 3 1 w ((-2 : ℝ) • (wPlus42 - vPlus42)) * d -
    pseudoMetric 3 1 w v' * (2 * Real.exp x)) / d ^ 2
  let g' := (pseudoMetric 3 1 w (Real.exp x • wPlus42) * d -
    pseudoMetric 3 1 w v * (2 * Real.exp x)) / d ^ 2
  ((1 - t) - 1) • (f' • v + (pseudoMetric 3 1 w v' / d) • (Real.exp x • wPlus42)) +
    ((1 - t)⁻¹ - 1) • (g' • v' + (pseudoMetric 3 1 w v / d) • ((-2 : ℝ) • (wPlus42 - vPlus42)))

private theorem expHatPlus_gauge_pointwise (t : ℝ) (ht : t ≠ 1) (x : ℝ)
    (y : PseudoEuclideanSpace 3 1) :
    (pseudoMetric 3 1).lorentzBoost (expPlusSurface.f x) (expHatPlusSurface.f x) (1 - t)
      (expBoostInvDeriv t x y + t • omegaEndo42 (expBoostInv t x y)) = t • expHatPlusEndo x y := by
  set lam := 1 - t; set d := 2 * (1 + Real.exp x); set v := expPlusSurface.lift x
  set v' := expHatPlusSurface.lift x; set vdot := Real.exp x • wPlus42
  set v'dot := (-2 : ℝ) • (wPlus42 - vPlus42)
  set f := pseudoMetric 3 1 y v' / d; set g := pseudoMetric 3 1 y v / d
  set f' := (pseudoMetric 3 1 y v'dot * d - pseudoMetric 3 1 y v' * (2 * Real.exp x)) / d ^ 2
  set g' := (pseudoMetric 3 1 y vdot * d - pseudoMetric 3 1 y v * (2 * Real.exp x)) / d ^ 2
  have hlam : lam ≠ 0 := sub_ne_zero.mpr ht.symm; have h1ex : 1 + Real.exp x ≠ 0 := by positivity
  have hv_eq : v = vPlus42 + Real.exp x • wPlus42 := congrFun expPlusSurface_lift x
  have hv'_eq : v' = expHatPlusLift x := congrFun expHatPlusSurface_lift x
  have hvv : pseudoMetric 3 1 v v = 0 := by rw [hv_eq]; exact isotropicLinePlus_null Real.exp x
  have hv'v' : pseudoMetric 3 1 v' v' = 0 := by rw [hv'_eq]; exact expHatPlusLift_null x
  have hvv' : pseudoMetric 3 1 v v' = d := expPlus_hatPlus_inner x
  have hv'v : pseudoMetric 3 1 v' v = d := (pseudoMetric_isSymm 3 1).eq v v' ▸ hvv'
  have hvdot_v : pseudoMetric 3 1 vdot v = 0 := by
    rw [hv_eq]
    simp only [vdot, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
      (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42, vPlus42_wPlus42_ortho, wPlus42_null,
      mul_zero, add_zero]
  have hvdot_v' : pseudoMetric 3 1 vdot v' = 2 * Real.exp x := by
    rw [hv'_eq]
    simp only [vdot, map_smul, LinearMap.smul_apply, smul_eq_mul,
      (pseudoMetric_isSymm 3 1).eq wPlus42, (expHatPlusLift_inners x).1]
    ring
  have hv'dot_v : pseudoMetric 3 1 v'dot v = 0 := by
    rw [hv_eq]
    simp only [v'dot, map_add, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, wPlus42_null, vPlus42_null, vPlus42_wPlus42_ortho,
      (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42, sub_self, mul_zero, add_zero]
  have hv'dot_v' : pseudoMetric 3 1 v'dot v' = 0 := by
    rw [hv'_eq]
    simp only [v'dot, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [(pseudoMetric_isSymm 3 1).eq wPlus42 (expHatPlusLift x),
      (pseudoMetric_isSymm 3 1).eq vPlus42 (expHatPlusLift x),
      (expHatPlusLift_inners x).1, (expHatPlusLift_inners x).2]
    ring
  have hom_v : omegaEndo42 v = 0 := by
    rw [hv_eq, omegaEndo42_apply]
    simp only [LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, map_add, map_smul, vPlus42_null,
      wPlus42_null, vPlus42_wPlus42_ortho, (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42,
      smul_zero, add_zero, zero_smul, sub_self]
  have hom_v' : omegaEndo42 v' = -v'dot := by
    rw [hv'_eq, omegaEndo42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
      (expHatPlusLift_inners x).1, (expHatPlusLift_inners x).2]
    dsimp only [v'dot]
    module
  have hom_y_v : pseudoMetric 3 1 (omegaEndo42 y) v = 0 := by
    have hsk := (pseudoMetric 3 1).wedgeSkewEndo_skew (pseudoMetric_isSymm 3 1)
      (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) y v
    rw [← omegaEndo42_apply y, ← omegaEndo42_apply v, hom_v, map_zero, add_zero] at hsk
    exact hsk
  have hom_y_v' : pseudoMetric 3 1 (omegaEndo42 y) v' = pseudoMetric 3 1 y v'dot := by
    have hsk := (pseudoMetric 3 1).wedgeSkewEndo_skew (pseudoMetric_isSymm 3 1)
      (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) y v'
    rw [← omegaEndo42_apply y, ← omegaEndo42_apply v', hom_v', map_neg, add_neg_eq_zero] at hsk
    exact hsk
  have hom_inv : omegaEndo42 (expBoostInv t x y) = omegaEndo42 y - ((lam⁻¹ - 1) * g) • v'dot := by
    simp only [expBoostInv, map_add, map_smul]
    change omegaEndo42 y + _ • omegaEndo42 v + _ • omegaEndo42 v' = _
    rw [hom_v, smul_zero, add_zero, hom_v']
    module
  have hdinv_eq : expBoostInvDeriv t x y =
      (lam - 1) • (f' • v + f • vdot) + (lam⁻¹ - 1) • (g' • v' + g • v'dot) := rfl
  have hB1 : pseudoMetric 3 1 (expBoostInvDeriv t x y + t • omegaEndo42 (expBoostInv t x y)) v' =
      (lam - 1) * f' * d + (lam - 1) * f * (2 * Real.exp x) + t * pseudoMetric 3 1 y v'dot := by
    rw [hdinv_eq, hom_inv]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hv'v', hvv', hvdot_v', hv'dot_v',
      hom_y_v']
    ring
  have hB2 : pseudoMetric 3 1 (expBoostInvDeriv t x y + t • omegaEndo42 (expBoostInv t x y)) v =
      (lam⁻¹ - 1) * g' * d := by
    rw [hdinv_eq, hom_inv]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hvv, hvdot_v, hv'v, hv'dot_v,
      hom_y_v]
    ring
  rw [(pseudoMetric 3 1).lorentzBoost_apply_of_reps (expPlusSurface.lift_mem x)
    (expPlusSurface.lift_ne_zero x) (expHatPlusSurface.lift_mem x)
    (expHatPlusSurface.lift_ne_zero x), hvv', hB1, hB2]
  set a₁ := pseudoMetric 3 1 y vPlus42; set a₂ := pseudoMetric 3 1 y wPlus42
  set a₃ := pseudoMetric 3 1 y v'; set e := Real.exp x
  have hy_v : pseudoMetric 3 1 y v = a₁ + e * a₂ := by
    rw [hv_eq]
    simp only [map_add, map_smul, smul_eq_mul, a₁, a₂, e]
  have hy_vdot : pseudoMetric 3 1 y vdot = e * a₂ := by simp [vdot, map_smul, a₂, e]
  have hy_v'dot : pseudoMetric 3 1 y v'dot = (-2 : ℝ) * (a₂ - a₁) := by
    simp [v'dot, map_sub, map_smul, a₁, a₂]
  have hom_exp : omegaEndo42 y = a₁ • wPlus42 - a₂ • vPlus42 := by
    rw [omegaEndo42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]
  have hRHS : t • expHatPlusEndo x y = (t * expHatPlusCoeff x * (a₂ - a₁)) • v' +
      (t * expHatPlusCoeff x * a₃) • vPlus42 + (-(t * expHatPlusCoeff x * a₃)) • wPlus42 := by
    have he : expHatPlusEndo x y =
        expHatPlusCoeff x • (a₃ • (vPlus42 - wPlus42) - (a₁ - a₂) • v') := by
      rw [expHatPlusEndo, smul_apply, wedgeCLM42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]
      simp only [map_sub, a₁, a₂, a₃]
      rw [hv'_eq]
    rw [he]; module
  let cv := (lam - 1) * f' + (lam⁻¹ - 1) *
    (((lam - 1) * f' * d + (lam - 1) * f * (2 * e) + t * pseudoMetric 3 1 y v'dot) / d)
  let cvdot := (lam - 1) * f; let cv' := (lam⁻¹ - 1) * g' + (lam - 1) * (((lam⁻¹ - 1) * g' * d) / d)
  let cv'dot := (lam⁻¹ - 1) * g - t * ((lam⁻¹ - 1) * g)
  have hLHS : expBoostInvDeriv t x y + t • omegaEndo42 (expBoostInv t x y) +
      ((lam⁻¹ - 1) * (((lam - 1) * f' * d + (lam - 1) * f * (2 * Real.exp x) +
        t * pseudoMetric 3 1 y v'dot) / d)) • v +
      ((lam - 1) * (((lam⁻¹ - 1) * g' * d) / d)) • v' = cv' • v' +
      (cv + 2 * cv'dot - t * a₂) • vPlus42 +
      (cv * e + cvdot * e - 2 * cv'dot + t * a₁) • wPlus42 := by
    have hvdot_eq : vdot = e • wPlus42 := rfl
    have hv'dot_eq : v'dot = (-2 : ℝ) • (wPlus42 - vPlus42) := rfl
    rw [hdinv_eq, hom_inv, hom_exp]; simp only [smul_add, smul_sub, smul_smul]
    rw [hv_eq, hvdot_eq, hv'dot_eq]; simp only [cv, cvdot, cv', cv'dot, e]; module
  rw [hLHS, hRHS]
  have hc_v' : cv' = t * expHatPlusCoeff x * (a₂ - a₁) := by
    simp only [cv', g', hy_v, hy_vdot, d, lam, expHatPlusCoeff, e]; field_simp [hlam, h1ex]; ring
  have hc_vP : cv + 2 * cv'dot - t * a₂ = t * expHatPlusCoeff x * a₃ := by
    simp only [cv, cv'dot, f', f, g, hy_v, hy_v'dot, d, lam, expHatPlusCoeff, e]
    field_simp [hlam, h1ex]; ring
  have hc_wP : cv * e + cvdot * e - 2 * cv'dot + t * a₁ = -(t * expHatPlusCoeff x * a₃) := by
    simp only [cv, cvdot, cv'dot, f', f, g, hy_v, hy_v'dot, d, lam, expHatPlusCoeff, e]
    field_simp [hlam, h1ex]; ring
  rw [hc_v', hc_vP, hc_wP]

private theorem hasDerivAt_pseudoMetric {a b : ℝ → PseudoEuclideanSpace 3 1}
    {a' b' : PseudoEuclideanSpace 3 1} {x : ℝ} (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun z ↦ pseudoMetric 3 1 (a z) (b z))
      (pseudoMetric 3 1 a' (b x) + pseudoMetric 3 1 (a x) b') x := by
  have hpi : ∀ {c : ℝ → PseudoEuclideanSpace 3 1} {c' : PseudoEuclideanSpace 3 1},
      HasDerivAt c c' x → ∀ i : Fin 6, HasDerivAt (fun z ↦ c z i) (c' i) x := fun hc i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt x
      hc
  have hs : ∀ i : Fin 6, HasDerivAt (fun z ↦ signatureSign 3 1 i * a z i * b z i)
      (signatureSign 3 1 i * a' i * b x i + signatureSign 3 1 i * a x i * b' i) x := fun i ↦ by
    have hm := ((hpi ha i).const_mul (signatureSign 3 1 i : ℝ)).mul (hpi hb i)
    convert hm using 1
  have h05 := (((hs 0).add (hs 1)).add ((hs 2).add (hs 3))).add ((hs 4).add (hs 5))
  convert h05 using 1
  · funext z; simp [pseudoMetric_apply, Fin.sum_univ_six]; ring
  · simp [pseudoMetric_apply, Fin.sum_univ_six]; ring

private theorem expHatPlus_inv_hasDerivAt (t x : ℝ) (s : ℝ → PseudoEuclideanSpace 3 1)
    (hs : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, PseudoEuclideanSpace 3 1) s) :
    HasDerivAt (fun z : ℝ ↦ expBoostInv t z (s z))
      (expBoostInv t x (deriv s x) + expBoostInvDeriv t x (s x)) x := by
  set d := 2 * (1 + Real.exp x); set v := expPlusSurface.lift x; set v' := expHatPlusSurface.lift x
  set vdot := Real.exp x • wPlus42; set v'dot := (-2 : ℝ) • (wPlus42 - vPlus42)
  have hds : HasDerivAt s (deriv s x) x := (hs x).differentiableAt.hasDerivAt
  have hdv : HasDerivAt expPlusSurface.lift vdot x := by
    rw [expPlusSurface_lift]
    refine (((hasDerivAt_const x vPlus42).add
      ((Real.hasDerivAt_exp x).smul_const wPlus42))).congr_deriv ?_
    rw [zero_add]
  have hdv' : HasDerivAt expHatPlusSurface.lift v'dot x := by
    rw [expHatPlusSurface_lift,
      show expHatPlusLift = fun z ↦ (vMinus42 + wMinus42) - (2 * z) • (wPlus42 - vPlus42) from rfl]
    have h1 := ((hasDerivAt_id x).const_mul (2 : ℝ)).smul_const (wPlus42 - vPlus42)
    refine ((hasDerivAt_const x (vMinus42 + wMinus42)).sub h1).congr_deriv ?_; ext i; simp [v'dot]
  have hdd : HasDerivAt (fun z : ℝ ↦ 2 * (1 + Real.exp z)) (2 * Real.exp x) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)).const_mul (2 : ℝ)
  have hd_ne : d ≠ 0 := by positivity
  have hq1 : HasDerivAt (fun z ↦ pseudoMetric 3 1 (s z) (expHatPlusSurface.lift z) /
      (2 * (1 + Real.exp z))) (pseudoMetric 3 1 (deriv s x) v' / d +
      (pseudoMetric 3 1 (s x) v'dot * d - pseudoMetric 3 1 (s x) v' * (2 * Real.exp x)) / d ^ 2)
      x := by
    refine (HasDerivAt.div (hasDerivAt_pseudoMetric hds hdv') hdd hd_ne).congr_deriv ?_
    simp only [d, v', v'dot]; field_simp [hd_ne]; ring
  have hq2 : HasDerivAt (fun z ↦ pseudoMetric 3 1 (s z) (expPlusSurface.lift z) /
      (2 * (1 + Real.exp z))) (pseudoMetric 3 1 (deriv s x) v / d +
      (pseudoMetric 3 1 (s x) vdot * d - pseudoMetric 3 1 (s x) v * (2 * Real.exp x)) / d ^ 2)
      x := by
    refine (HasDerivAt.div (hasDerivAt_pseudoMetric hds hdv) hdd hd_ne).congr_deriv ?_
    simp only [d, v, vdot]; field_simp [hd_ne]; ring
  refine ((hds.add ((hq1.const_mul ((1 - t) - 1)).smul hdv)).add
    ((hq2.const_mul ((1 - t)⁻¹ - 1)).smul hdv')).congr_deriv ?_
  simp only [expBoostInv, expBoostInvDeriv, v, v', vdot, v'dot, d]; module

private theorem expHatPlus_not_ortho (x : ℝ) :
    (pseudoMetric 3 1).NotOrthoLines (expPlusSurface.f x) (expHatPlusSurface.f x) :=
  ((pseudoMetric 3 1).notOrthoLines_iff_of_mem (expPlusSurface.lift_mem x)
    (expPlusSurface.lift_ne_zero x) (expHatPlusSurface.lift_mem x)
    (expHatPlusSurface.lift_ne_zero x)).mpr (by rw [expPlus_hatPlus_inner]; positivity)

private theorem expHatPlus_parallel (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    assocConn expPlusSurface.eta 1 expHatPlusSurface.lift x u ∈
      (expHatPlusSurface.f x).submodule := by
  have hdx : HasDerivAt expHatPlusSurface.lift ((-2 : ℝ) • (wPlus42 - vPlus42)) x := by
    rw [expHatPlusSurface_lift,
      show expHatPlusLift = fun z ↦ (vMinus42 + wMinus42) - (2 * z) • (wPlus42 - vPlus42) from rfl]
    have h1 := ((hasDerivAt_id x).const_mul (2 : ℝ)).smul_const (wPlus42 - vPlus42)
    refine ((hasDerivAt_const x (vMinus42 + wMinus42)).sub h1).congr_deriv ?_
    ext i; simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      zero_sub, neg_mul]
  rw [assocConn_apply, mvfderiv_real_of_hasDerivAt hdx u]; let ru : ℝ := u
  have hom : expPlusSurface.eta.1 x ![u] (expHatPlusSurface.lift x) =
      ru • ((2 : ℝ) • (wPlus42 - vPlus42)) := by
    rw [expPlusSurface_eta, omegaEta42_apply, expHatPlusSurface_lift]
    change ((1 : ℝ) * ru) • omegaEndo42 (expHatPlusLift x) = _
    rw [omegaEndo42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
      (expHatPlusLift_inners x).1, (expHatPlusLift_inners x).2]
    module
  rw [hom]
  have hz : (let r : ℝ := u; r • (-2 : ℝ) • (wPlus42 - vPlus42)) +
      (1 : ℝ) • (ru • ((2 : ℝ) • (wPlus42 - vPlus42))) = 0 := by
    change ru • _ + _ = 0; module
  rw [hz]; exact Submodule.zero_mem _

private theorem expHatPlus_boost_inv (t z : ℝ) (hz : 1 - t / 1 ≠ 0)
    (hnoz : (pseudoMetric 3 1).NotOrthoLines (expPlusSurface.f z) (expHatPlusSurface.f z))
    (w : PseudoEuclideanSpace 3 1) :
    (lorentzBoostEquiv (pseudoMetric 3 1) (pseudoMetric_isSymm 3 1)
      (expPlusSurface.null_line z) (expHatPlusSurface.null_line z) hnoz (1 - t / 1) hz).symm w =
      expBoostInv t z w := by
  rw [lorentzBoostEquiv_symm_apply, (pseudoMetric 3 1).lorentzBoost_apply_of_reps
    (expPlusSurface.lift_mem z) (expPlusSurface.lift_ne_zero z)
    (expHatPlusSurface.lift_mem z) (expHatPlusSurface.lift_ne_zero z),
    expPlus_hatPlus_inner]
  simp only [expBoostInv, div_one, inv_inv]

private theorem expHatPlus_boost_cancel (t : ℝ) (ht : t ≠ 1) (x : ℝ)
    (w : PseudoEuclideanSpace 3 1) :
    (pseudoMetric 3 1).lorentzBoost (expPlusSurface.f x) (expHatPlusSurface.f x) (1 - t)
      (expBoostInv t x w) = w := by
  have hlam : 1 - t / 1 ≠ 0 := by rw [div_one]; exact sub_ne_zero.mpr ht.symm
  have hid := (lorentzBoostEquiv (pseudoMetric 3 1) (pseudoMetric_isSymm 3 1)
    (expPlusSurface.null_line x) (expHatPlusSurface.null_line x) (expHatPlus_not_ortho x)
    (1 - t / 1) hlam).apply_symm_apply w
  rw [expHatPlus_boost_inv, lorentzBoostEquiv_apply, div_one] at hid
  exact hid

private theorem expHatPlus_gauge_compat (t : ℝ) (ht : t ≠ 1) (s : ℝ → PseudoEuclideanSpace 3 1)
    (hs : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, PseudoEuclideanSpace 3 1) s) :
    let G : ℝ → (PseudoEuclideanSpace 3 1 ≃ₗ[ℝ] PseudoEuclideanSpace 3 1) := fun x ↦
      lorentzBoostEquiv (pseudoMetric 3 1) (pseudoMetric_isSymm 3 1)
        (expPlusSurface.null_line x) (expHatPlusSurface.null_line x) (expHatPlus_not_ortho x)
        (1 - t / 1) (by rw [div_one]; exact sub_ne_zero.mpr ht.symm)
    gaugeAct G (assocConn expPlusSurface.eta t) s =
      assocConn expHatPlusSurface.eta t s := by
  intro G
  funext x u; let ru : ℝ := u
  have hlam : 1 - t / 1 ≠ 0 := by rw [div_one]; exact sub_ne_zero.mpr ht.symm
  have hinv_fn : (fun z : ℝ ↦ (G z).symm (s z)) = fun z : ℝ ↦ expBoostInv t z (s z) :=
    funext fun z ↦ expHatPlus_boost_inv t z hlam (expHatPlus_not_ortho z) (s z)
  have hds : HasDerivAt s (deriv s x) x := (hs x).differentiableAt.hasDerivAt
  have htot := expHatPlus_inv_hasDerivAt t x s hs
  have hG_apply (w : PseudoEuclideanSpace 3 1) :
      G x w = (pseudoMetric 3 1).lorentzBoost (expPlusSurface.f x)
        (expHatPlusSurface.f x) (1 - t) w := by
    dsimp only [G]; rw [lorentzBoostEquiv_apply, div_one]
  have hGs_apply : (G x).symm (s x) = expBoostInv t x (s x) :=
    expHatPlus_boost_inv t x hlam (expHatPlus_not_ortho x) (s x)
  have hEtaPlus (w : PseudoEuclideanSpace 3 1) :
      expPlusSurface.eta.1 x ![u] w = ru • omegaEndo42 w := by
    rw [expPlusSurface_eta, omegaEta42_apply]
    change ((1 : ℝ) * ru) • omegaEndo42 w = _
    rw [one_mul]
  have hEtaHat : expHatPlusSurface.eta.1 x ![u] (s x) = ru • expHatPlusEndo x (s x) := by
    rw [expHatPlusSurface_eta, oneFormOnReal_apply]; rfl
  have hL_arg : (let r : ℝ := u; r • (expBoostInv t x (deriv s x) + expBoostInvDeriv t x (s x))) +
      t • (ru • omegaEndo42 (expBoostInv t x (s x))) =
      ru • (expBoostInv t x (deriv s x) +
        (expBoostInvDeriv t x (s x) + t • omegaEndo42 (expBoostInv t x (s x)))) := by
    change ru • _ + _ = _; module
  have hR : mvfderiv 𝓘(ℝ, ℝ) s x u + t • (expHatPlusSurface.eta.1 x ![u] (s x)) =
      ru • deriv s x + ru • (t • expHatPlusEndo x (s x)) := by
    rw [mvfderiv_real_of_hasDerivAt hds u, hEtaHat]
    change ru • _ + _ = _; module
  rw [gaugeAct_apply, assocConn_apply, assocConn_apply, hinv_fn,
    mvfderiv_real_of_hasDerivAt htot u, hG_apply, hGs_apply, hEtaPlus, hL_arg, hR]
  set L := (pseudoMetric 3 1).lorentzBoost (expPlusSurface.f x) (expHatPlusSurface.f x) (1 - t)
  rw [L.map_smul, L.map_add, expHatPlus_boost_cancel t ht x (deriv s x),
    expHatPlus_gauge_pointwise t ht x (s x), smul_add]

private theorem expHatPlus_darboux :
    IsDarbouxPair (pseudoMetric_isSymm 3 1) expPlusSurface expHatPlusSurface 1 where
  μ_ne_zero := one_ne_zero
  not_ortho := expHatPlus_not_ortho
  parallel := expHatPlus_parallel
  gauge_compat := expHatPlus_gauge_compat

private def expTauHatAlpha (x : ℝ) : ℝ := -(1 / (2 * (1 + Real.exp x) * (2 + Real.exp (-x))))

private def expTauHatFn (x : ℝ) :=
  expTauHatAlpha x • wedgeCLM42 (vMinus42 + wMinus42) (vPlus42 - wPlus42)

private theorem expTauHatFn_contDiff : ContDiff ℝ ∞ expTauHatFn :=
  ((contDiff_const.div ((contDiff_const.mul (contDiff_const.add Real.contDiff_exp)).mul
    (contDiff_const.add contDiff_id.neg.exp)) (fun x ↦ by positivity)).neg).smul contDiff_const

/-- Smooth `0`-form realizing the permuted isotropic bivector `τ̂` for Theorem 2.3. -/
def expTauHatForm :
    SmoothForm 𝓘(ℝ, ℝ) ℝ (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0 :=
  zeroFormOfFn expTauHatFn expTauHatFn_contDiff

private theorem expTauHatForm_spec (x : ℝ) (y : PseudoEuclideanSpace 3 1) :
    expTauHatForm.1 x ![] y = (pseudoMetric 3 1).wedgeSkewEndo
      ((1 * pseudoMetric 3 1 (expHatPlusSurface.lift x) (expPlusSurface.lift x) *
          pseudoMetric 3 1 (expHatPlusSurface.lift x) (expNegSurface.lift x))⁻¹ •
        (ExteriorAlgebra.ι ℝ (expHatPlusSurface.lift x) *
          ExteriorAlgebra.ι ℝ ((pseudoMetric 3 1).wedgeSkewEndo
            (ExteriorAlgebra.ι ℝ (expPlusSurface.lift x) *
              ExteriorAlgebra.ι ℝ (expNegSurface.lift x))
            (expHatPlusSurface.lift x)))) y := by
  rw [expTauHatForm, zeroFormOfFn_apply]
  have hp1 : pseudoMetric 3 1 (expHatPlusSurface.lift x) (expPlusSurface.lift x) =
      2 * (1 + Real.exp x) := by
    rw [(pseudoMetric_isSymm 3 1).eq]; exact expPlus_hatPlus_inner x
  have hp2 : pseudoMetric 3 1 (expHatPlusSurface.lift x) (expNegSurface.lift x) =
      2 + Real.exp (-x) := by
    rw [(pseudoMetric_isSymm 3 1).eq]; exact expNeg_hatPlus_inner x
  have hwedge_pn : ExteriorAlgebra.ι ℝ (expPlusSurface.lift x) *
      ExteriorAlgebra.ι ℝ (expNegSurface.lift x) =
      (1 / 2 : ℝ) • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) := by
    have hcoeff : (1 : ℝ) - (1 / 2 : ℝ) * Real.exp (-x) * Real.exp x = 1 / 2 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; norm_num
    calc ExteriorAlgebra.ι ℝ (expPlusSurface.lift x) * ExteriorAlgebra.ι ℝ (expNegSurface.lift x)
        = (1 - (1 / 2 : ℝ) * Real.exp (-x) * Real.exp x) •
            (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) := by
          rw [expPlusSurface_lift, expNegSurface_lift]
          simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, zero_add,
            smul_smul, iota_anticomm wPlus42 vPlus42, smul_neg]
          module
      _ = (1 / 2 : ℝ) • (ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42) := by
          rw [hcoeff]
  have hend_pn : (pseudoMetric 3 1).wedgeSkewEndo (ExteriorAlgebra.ι ℝ (expPlusSurface.lift x) *
      ExteriorAlgebra.ι ℝ (expNegSurface.lift x)) (expHatPlusSurface.lift x) =
      -(vPlus42 - wPlus42) := by
    rw [hwedge_pn, map_smul, LinearMap.smul_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
      expHatPlusSurface_lift, (expHatPlusLift_inners x).1, (expHatPlusLift_inners x).2]
    module
  rw [hp1, hp2, hend_pn, map_neg, mul_neg, smul_neg, map_neg, LinearMap.neg_apply, map_smul,
    LinearMap.smul_apply]
  have hwedge_eq : (pseudoMetric 3 1).wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (expHatPlusSurface.lift x) *
        ExteriorAlgebra.ι ℝ (vPlus42 - wPlus42)) y =
      (pseudoMetric 3 1).wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ (vMinus42 + wMinus42) *
          ExteriorAlgebra.ι ℝ (vPlus42 - wPlus42)) y := by
    rw [expHatPlusSurface_lift]
    have hsq : ExteriorAlgebra.ι ℝ (wPlus42 - vPlus42) * ExteriorAlgebra.ι ℝ (vPlus42 - wPlus42) =
        0 := by
      rw [show wPlus42 - vPlus42 = -(vPlus42 - wPlus42) by module, map_neg, neg_mul,
        ExteriorAlgebra.ι_sq_zero, neg_zero]
    rw [expHatPlusLift, map_sub, map_smul, sub_mul, Algebra.smul_mul_assoc, hsq, smul_zero,
      sub_zero]
  rw [hwedge_eq]
  simp only [expTauHatFn, expTauHatAlpha, smul_apply, neg_apply, neg_smul, wedgeCLM42_apply]
  congr 2; ring

private theorem expHatNeg_eta_ne_zero (x : ℝ) :
    (expHatPlusSurface.eta - mextDerivₗ 𝓘(ℝ, ℝ) 0 expTauHatForm).1 x ≠ 0 := by
  intro h; let u1 : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)
  have h0 : ((expHatPlusSurface.eta - mextDerivₗ 𝓘(ℝ, ℝ) 0 expTauHatForm).1 x ![u1]) wPlus42 = 0 :=
    by rw [h]; rfl
  change expHatPlusSurface.eta.1 x ![u1] wPlus42 -
    (mextDerivₗ 𝓘(ℝ, ℝ) 0 expTauHatForm).1 x ![u1] wPlus42 = 0 at h0
  rw [TauCeti.mextDerivₗ_apply] at h0
  have hd_alpha : HasDerivAt expTauHatAlpha ((2 * Real.exp x - Real.exp (-x)) /
      (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2)) x := by
    have hden_ne : 2 * (1 + Real.exp x) * (2 + Real.exp (-x)) ≠ 0 := by positivity
    have ha : HasDerivAt (fun z : ℝ ↦ 2 * (1 + Real.exp z)) (2 * Real.exp x) x :=
      ((((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)).const_mul
        (2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp)).congr_deriv (by ring)
    have hb : HasDerivAt (fun z : ℝ ↦ 2 + Real.exp (-z)) (-Real.exp (-x)) x :=
      ((hasDerivAt_const x (2 : ℝ)).add
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp) |>.congr_deriv (by ring)
    refine (HasDerivAt.div (hasDerivAt_const x (1 : ℝ)) (ha.mul hb)
      hden_ne).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [expTauHatAlpha]) |>.congr_deriv ?_
    dsimp only [Pi.mul_apply]; field_simp [hden_ne]; ring
  let tauEndo := wedgeCLM42 (vMinus42 + wMinus42) (vPlus42 - wPlus42)
  have hdx : HasDerivAt expTauHatFn (((2 * Real.exp x - Real.exp (-x)) /
      (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2)) • tauEndo) x :=
    hd_alpha.smul_const tauEndo
  rw [expTauHatForm, mextDeriv_zeroFormOfFn_apply expTauHatFn expTauHatFn_contDiff hdx u1] at h0
  have hwm : tauEndo wPlus42 = (2 : ℝ) • (vPlus42 - wPlus42) := by
    have h1 : pseudoMetric 3 1 wPlus42 (vMinus42 + wMinus42) = 2 := by
      rw [vMinus42_def, wPlus42_def, wMinus42_def]
      simp only [map_add, map_sub, LinearMap.add_apply, pseudoMetric42_basis, signatureSign_apply]
      norm_num
    have h2 : pseudoMetric 3 1 wPlus42 (vPlus42 - wPlus42) = 0 := by
      simp [map_sub, (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42, vPlus42_wPlus42_ortho,
        wPlus42_null]
    rw [show tauEndo = wedgeCLM42 (vMinus42 + wMinus42) (vPlus42 - wPlus42) from rfl,
      wedgeCLM42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, h1, h2]
    module
  have hLHS : expHatPlusSurface.eta.1 x ![u1] wPlus42 =
      expHatPlusCoeff x • ((2 : ℝ) • (vPlus42 - wPlus42)) := by
    rw [expHatPlusSurface_eta, oneFormOnReal_apply, expHatPlusEndo_eq]
    change ((1 : ℝ) • (expHatPlusCoeff x • tauEndo)) wPlus42 = _
    rw [one_smul, smul_apply, hwm]
  have hRHS : (let r : ℝ := u1; (r • (((2 * Real.exp x - Real.exp (-x)) /
      (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2)) • tauEndo)) wPlus42) =
      ((2 * Real.exp x - Real.exp (-x)) / (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2)) •
        ((2 : ℝ) • (vPlus42 - wPlus42)) := by
    change ((1 : ℝ) • (((2 * Real.exp x - Real.exp (-x)) /
      (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2)) • tauEndo)) wPlus42 = _
    rw [one_smul, smul_apply, hwm]
  rw [hLHS, hRHS, ← sub_smul, smul_eq_zero] at h0; rcases h0 with hc | hv
  · have hpos : 0 < expHatPlusCoeff x - (2 * Real.exp x - Real.exp (-x)) /
        (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2) := by
      have h1 : (1 + Real.exp x) > 0 := by positivity
      have h2 : (2 + Real.exp (-x)) > 0 := by positivity
      have hex : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hex2 : Real.exp x * Real.exp (-x) ^ 2 = Real.exp (-x) := by
        rw [sq, ← mul_assoc, hex, one_mul]
      have hdiff : expHatPlusCoeff x - (2 * Real.exp x - Real.exp (-x)) /
          (2 * ((1 + Real.exp x) * (2 + Real.exp (-x))) ^ 2) =
          (Real.exp x + 2 + Real.exp (-x)) / ((1 + Real.exp x) ^ 2 * (2 + Real.exp (-x)) ^ 2) := by
        unfold expHatPlusCoeff; field_simp [h1.ne', h2.ne']; linear_combination (4 : ℝ) * hex + hex2
      rw [hdiff]; positivity
    exact hpos.ne' hc
  · have h2 := congrArg (pseudoMetric 3 1 (basis42 0)) hv
    rw [map_smul, smul_eq_mul, map_zero, vPlus42_def, wPlus42_def] at h2
    simp only [map_add, map_sub, pseudoMetric42_basis, signatureSign_apply] at h2
    norm_num at h2

private theorem expPermiso_no_neg (x : ℝ) :
    (pseudoMetric 3 1).NotOrthoLines (expNegSurface.f x) (expHatPlusSurface.f x) :=
  ((pseudoMetric 3 1).notOrthoLines_iff_of_mem (expNegSurface.lift_mem x)
    (expNegSurface.lift_ne_zero x) (expHatPlusSurface.lift_mem x)
    (expHatPlusSurface.lift_ne_zero x)).mpr (by rw [expNeg_hatPlus_inner]; positivity)

private theorem expPermiso_tau_ne (x : ℝ) : expIsoTau x ≠ 0 := fun h ↦
  omegaEndo42_ne_zero (ContinuousLinearMap.ext fun y ↦ by
    change omegaEndo42 y = 0; rw [omegaEndo42_apply,
      show ExteriorAlgebra.ι ℝ vPlus42 * ExteriorAlgebra.ι ℝ wPlus42 = expIsoTau x from rfl,
      h, map_zero, LinearMap.zero_apply])

/-- Global non-vacuity witness of Theorem 2.3 (`permiso_isotropic_darboux`) on `ℝ`. -/
theorem expPermiso_witness :
    let τHat : ℝ → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) := fun x ↦
      (1 * pseudoMetric 3 1 (expHatPlusSurface.lift x) (expPlusSurface.lift x) *
          pseudoMetric 3 1 (expHatPlusSurface.lift x) (expNegSurface.lift x))⁻¹ •
        (ExteriorAlgebra.ι ℝ (expHatPlusSurface.lift x) *
          ExteriorAlgebra.ι ℝ ((pseudoMetric 3 1).wedgeSkewEndo (ExteriorAlgebra.ι ℝ
            (expPlusSurface.lift x) * ExteriorAlgebra.ι ℝ (expNegSurface.lift x))
            (expHatPlusSurface.lift x)))
    ∃ SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ,
      IsDarbouxPair (pseudoMetric_isSymm 3 1) expNegSurface SHatNeg 1 ∧
      IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1)
        expHatPlusSurface SHatNeg τHat expTauHatForm ∧
      IsIsotropicDarbouxPair (pseudoMetric_isSymm 3 1) expHatPlusSurface SHatNeg := by
  have hperm := permiso_isotropic_darboux (pseudoMetric_isSymm 3 1) expPlusSurface
    expHatPlusSurface expNegSurface expHatPlus_darboux expIsoTau expIsoTauForm
    expOmega_iso_witness expPermiso_no_neg expPermiso_tau_ne
  rcases hperm with ⟨_, ⟨tauHatForm, htauHatForm, hbuild⟩, _⟩
  have hform_eq : tauHatForm = expTauHatForm := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
    rw [Subsingleton.elim u ![]]
    exact ContinuousLinearMap.ext fun y ↦ (htauHatForm x y).trans (expTauHatForm_spec x y).symm
  rw [hform_eq] at hbuild
  obtain ⟨SHatNeg, _, _, _, hD_neg, hIso_with, hIso_pair⟩ := hbuild expHatNeg_eta_ne_zero
  exact ⟨SHatNeg, hD_neg, hIso_with, hIso_pair⟩

/-- The global exponential pair `(expPlusSurface, expNegSurface)` is a smooth `Ω`-surface. -/
theorem expOmega_isSmoothOmega : IsSmoothOmegaSurface expPlusSurface expNegSurface where
  iso := expOmega_iso_witness.toIsIsotropicDarbouxPair
  contact x u := by
    have hdv : HasDerivAt expPlusSurface.lift (Real.exp x • wPlus42) x := by
      rw [expPlusSurface_lift]
      refine ((hasDerivAt_const x vPlus42).add
        ((Real.hasDerivAt_exp x).smul_const wPlus42)).congr_deriv ?_
      rw [zero_add]
    rw [mvfderiv_real_of_hasDerivAt hdv u, expNegSurface_lift]
    let ru : ℝ := u
    change pseudoMetric 3 1 (ru • Real.exp x • wPlus42)
        (wPlus42 + ((1 / 2 : ℝ) * Real.exp (-x)) • vPlus42) = 0
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, wPlus42_null,
      (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42, vPlus42_wPlus42_ortho, mul_zero, add_zero]

/-- Global non-vacuity witness of `lieDarbouxTransform_of_permiso` on `ℝ`. -/
theorem expLieDarboux_witness :
    ∃ SHatNeg : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ,
      IsLieDarbouxTransform expPlusSurface expNegSurface expHatPlusSurface SHatNeg 1 := by
  obtain ⟨SHatNeg, hLD, _⟩ := lieDarbouxTransform_of_permiso expPlusSurface expNegSurface
    expHatPlusSurface expHatPlus_darboux expIsoTau expIsoTauForm expOmega_iso_witness
    expOmega_isSmoothOmega.contact expPermiso_no_neg expPermiso_tau_ne
    ⟨expTauHatForm, expTauHatForm_spec, expHatNeg_eta_ne_zero⟩
  exact ⟨SHatNeg, hLD⟩

/-- The contact element map of `(expPlusSurface, expNegSurface)` is a smooth Legendre map. -/
theorem expOmega_isLegendreMap :
    IsLegendreMap 𝓘(ℝ, ℝ) (omegaContactElement expOmega_isSmoothOmega) :=
  isLegendreMap_omegaContactElement expOmega_isSmoothOmega

end PermutabilityWitness

end Papers.arxiv_2603_21870
