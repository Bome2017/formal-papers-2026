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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Papers.arxiv_2603_21870.SmoothIsothermic

/-!
# `Ω`-Subclass Non-Vacuity Witnesses in `ℝ^{4,2}`

Unconditional witnesses of the Lie-sphere `Ω`-surface subclasses of Sections 3.2.1–3.2.4 of
`arXiv:2603.21870`:
- `omegaConstCQ`, `omegaGuichard_witness`
- `circlePlusSurface`, `circleNegSurface`, `circleOmega_witness`, `circleOmegaRiemannian_witness`
- `omegaSubclasses_nonvacuous` (`IsSmoothIsothermicViaOmega`,
  `IsSmoothLorentzianIsothermicViaOmega`, `IsSmoothGuichardSurface`, `IsSmoothLIsothermicSurface`,
  `IsSmoothLinearWeingartenSurface`, and `IsSmoothBryantOrBianchiLW`)

See `Papers.arxiv_2603_21870.Witnesses` for shared constructions and `ℝ^{4,1}`/`Ω`-surface
witnesses, and `Papers.arxiv_2603_21870.WitnessesPermutability` for Theorem 2.3 witnesses.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section OmegaSubclassWitnesses

/-- Constant conserved quantity `p(t) = w` on `omegaPlusSurface` or `omegaNegSurface` for any
vector `w ⊥ v_+, w_+`. -/
def omegaConstCQ (c : ℝ) (w : PseudoEuclideanSpace 3 1)
    (hwv : pseudoMetric 3 1 vPlus42 w = 0) (hww : pseudoMetric 3 1 wPlus42 w = 0) :
    PolynomialConservedQuantity 𝓘(ℝ, ℝ) ℝ (omegaEta42 c) 0 where
  coeff _ _ := w
  coeff_smooth _ := mdifferentiable_const
  parallel t x u := by
    have hderiv : mvfderiv 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ w) x u = 0 := by simp [mvfderiv, mfderiv_const]
    have heta : (omegaEta42 c).1 x ![u] w = 0 := by
      rw [omegaEta42_apply]; simp [omegaEndo42_apply,
        LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, (pseudoMetric_isSymm 3 1).eq w vPlus42,
        (pseudoMetric_isSymm 3 1).eq w wPlus42, hwv, hww]
    simp [assocConn_apply, heta]

private def omegaSurfaceConstCQ (S : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ)
    (hS : S.eta = omegaEta42 1) (w : PseudoEuclideanSpace 3 1)
    (hwv : pseudoMetric 3 1 vPlus42 w = 0) (hww : pseudoMetric 3 1 wPlus42 w = 0) :
    PolynomialConservedQuantity 𝓘(ℝ, ℝ) ℝ S.eta 0 where
  coeff _ _ := w
  coeff_smooth _ := mdifferentiable_const
  parallel t x u := by rw [hS]; exact (omegaConstCQ 1 w hwv hww).parallel t x u

/-- Unconditional witness of `IsSmoothGuichardSurface` on `(omegaPlusSurface, omegaNegSurface)`. -/
theorem omegaGuichard_witness : IsSmoothGuichardSurface omegaPlusSurface omegaNegSurface := by
  refine ⟨omegaSurface_witness, ?_⟩
  let p : LinearConservedQuantity omegaPlusSurface.eta :=
    { coeff := fun ι x ↦ if ι = 0 then basis42 0 else vPlus42 - x • wPlus42
      coeff_smooth := fun ι ↦ by
        fin_cases ι
        · exact mdifferentiable_const
        · exact (contDiff_const.sub (contDiff_id.smul contDiff_const) :
            ContDiff ℝ ∞ (fun x ↦ vPlus42 - x • wPlus42)).contMDiff.mdifferentiable (by simp)
      parallel := fun t x u ↦ by
        let ru : ℝ := u
        have hsum : (fun z : ℝ ↦ ∑ ι : Fin 2,
            (t ^ ι.1) • (if ι = 0 then basis42 0 else vPlus42 - z • wPlus42)) =
            fun z : ℝ ↦ basis42 0 + t • (vPlus42 - z • wPlus42) := by
          funext z; simp [Fin.sum_univ_two]
        have hdx : HasDerivAt (fun z : ℝ ↦ basis42 0 + t • (vPlus42 - z • wPlus42))
            ((-t) • wPlus42) x := by
          refine ((hasDerivAt_const x (basis42 0)).add (((hasDerivAt_const x vPlus42).sub
            ((hasDerivAt_id x).smul_const wPlus42)).const_smul t)).congr_deriv ?_; ext i; simp
        rw [assocConn_apply, hsum, mvfderiv_real_of_hasDerivAt hdx u]
        have he0 : omegaPlusSurface.eta.1 x ![u] (basis42 0) = ru • wPlus42 := by
          rw [omegaPlusSurface_eta, omegaEta42_apply]
          have hb0 : omegaEndo42 (basis42 0) = wPlus42 := by
            rw [omegaEndo42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
              vPlus42_def, wPlus42_def]
            simp [map_add]
          change ((1 : ℝ) * ru) • omegaEndo42 (basis42 0) = ru • wPlus42; rw [hb0, one_mul]
        have he1 : omegaPlusSurface.eta.1 x ![u] (vPlus42 - x • wPlus42) = 0 := by
          rw [omegaPlusSurface_eta, omegaEta42_apply]
          simp [omegaEndo42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
            vPlus42_null, wPlus42_null, vPlus42_wPlus42_ortho,
            (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42]
        rw [Fin.sum_univ_two]; have h01 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.val_zero, pow_zero, one_smul, ↓reduceIte, Fin.val_one, pow_one, h01,
          map_add, map_smul, he0, he1, smul_zero, add_zero]
        change ru • (-t) • wPlus42 + t • (ru • wPlus42) = 0; module }
  refine ⟨p, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp [p, vPlus42_null, wPlus42_null, vPlus42_wPlus42_ortho,
      (pseudoMetric_isSymm 3 1).eq wPlus42 vPlus42]
  · simp [p, vPlus42_def, wPlus42_def, map_add, map_sub, map_smul]
  · simp [p]

private def circlePlusLift (x : ℝ) : PseudoEuclideanSpace 3 1 :=
  Real.cos x • basis42 0 + Real.sin x • basis42 1 + basis42 4
private def circlePlusDeriv (x : ℝ) : PseudoEuclideanSpace 3 1 :=
  (-Real.sin x) • basis42 0 + Real.cos x • basis42 1
private def circleNegLift (x : ℝ) : PseudoEuclideanSpace 3 1 :=
  Real.cos x • basis42 2 + Real.sin x • basis42 3 + basis42 5
private def circleNegDeriv (x : ℝ) : PseudoEuclideanSpace 3 1 :=
  (-Real.sin x) • basis42 2 + Real.cos x • basis42 3

private theorem circlePlusLift_null (x : ℝ) :
    pseudoMetric 3 1 (circlePlusLift x) (circlePlusLift x) = 0 := by
  simp only [circlePlusLift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, pseudoMetric42_basis, signatureSign_apply]
  norm_num; linear_combination Real.cos_sq_add_sin_sq x

private theorem circleNegLift_null (x : ℝ) :
    pseudoMetric 3 1 (circleNegLift x) (circleNegLift x) = 0 := by
  simp only [circleNegLift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, pseudoMetric42_basis, signatureSign_apply]
  norm_num; linear_combination Real.cos_sq_add_sin_sq x

private theorem circlePlusLift_ne_zero (x : ℝ) : circlePlusLift x ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · (basis42 4)) h
  simp [circlePlusLift, map_add, map_smul] at h0

private theorem circleNegLift_ne_zero (x : ℝ) : circleNegLift x ≠ 0 := fun h ↦ by
  have h0 := congrArg (pseudoMetric 3 1 · (basis42 5)) h
  simp [circleNegLift, map_add, map_smul] at h0

private theorem circle_ortho_all (x y : ℝ) :
    pseudoMetric 3 1 (circlePlusLift x) (circleNegLift y) = 0 ∧
    pseudoMetric 3 1 (circlePlusLift x) (circleNegDeriv y) = 0 ∧
    pseudoMetric 3 1 (circleNegLift x) (circlePlusDeriv y) = 0 ∧
    pseudoMetric 3 1 (circlePlusDeriv x) (circleNegDeriv y) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [circlePlusLift, circleNegLift, circlePlusDeriv, circleNegDeriv, map_add, map_smul]

private theorem circlePlusLift_contDiff : ContDiff ℝ ∞ circlePlusLift :=
  ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).add
    contDiff_const
private theorem circleNegLift_contDiff : ContDiff ℝ ∞ circleNegLift :=
  ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).add
    contDiff_const

private def circlePlusEndo (x : ℝ) := wedgeCLM42 (circlePlusLift x) (circleNegDeriv x)
private def circleNegEndo (x : ℝ) := wedgeCLM42 (circleNegLift x) (circlePlusDeriv x)

private theorem circlePlusEndo_poly (x : ℝ) :
    circlePlusEndo x =
      (-(Real.cos x * Real.sin x)) • wedgeCLM42 (basis42 0) (basis42 2) +
      (Real.cos x * Real.cos x) • wedgeCLM42 (basis42 0) (basis42 3) +
      (-(Real.sin x * Real.sin x)) • wedgeCLM42 (basis42 1) (basis42 2) +
      (Real.sin x * Real.cos x) • wedgeCLM42 (basis42 1) (basis42 3) +
      (-Real.sin x) • wedgeCLM42 (basis42 4) (basis42 2) +
      Real.cos x • wedgeCLM42 (basis42 4) (basis42 3) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [circlePlusEndo, circlePlusLift, circleNegDeriv, map_add, map_smul,
    add_apply, smul_apply, smul_add, smul_smul]; module

private theorem circleNegEndo_poly (x : ℝ) :
    circleNegEndo x =
      (-(Real.cos x * Real.sin x)) • wedgeCLM42 (basis42 2) (basis42 0) +
      (Real.cos x * Real.cos x) • wedgeCLM42 (basis42 2) (basis42 1) +
      (-(Real.sin x * Real.sin x)) • wedgeCLM42 (basis42 3) (basis42 0) +
      (Real.sin x * Real.cos x) • wedgeCLM42 (basis42 3) (basis42 1) +
      (-Real.sin x) • wedgeCLM42 (basis42 5) (basis42 0) +
      Real.cos x • wedgeCLM42 (basis42 5) (basis42 1) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [circleNegEndo, circleNegLift, circlePlusDeriv, map_add, map_smul,
    add_apply, smul_apply, smul_add, smul_smul]; module

private theorem circlePlusEndo_contDiff : ContDiff ℝ ∞ circlePlusEndo := by
  rw [show circlePlusEndo = fun x ↦ _ from funext circlePlusEndo_poly]
  exact contDiff_sum6 (Real.contDiff_cos.mul Real.contDiff_sin).neg
    (Real.contDiff_cos.mul Real.contDiff_cos) (Real.contDiff_sin.mul Real.contDiff_sin).neg
    (Real.contDiff_sin.mul Real.contDiff_cos) Real.contDiff_sin.neg Real.contDiff_cos _ _ _ _ _ _

private theorem circleNegEndo_contDiff : ContDiff ℝ ∞ circleNegEndo := by
  rw [show circleNegEndo = fun x ↦ _ from funext circleNegEndo_poly]
  exact contDiff_sum6 (Real.contDiff_cos.mul Real.contDiff_sin).neg
    (Real.contDiff_cos.mul Real.contDiff_cos) (Real.contDiff_sin.mul Real.contDiff_sin).neg
    (Real.contDiff_sin.mul Real.contDiff_cos) Real.contDiff_sin.neg Real.contDiff_cos _ _ _ _ _ _

private theorem circlePlusEndo_ne_zero (x : ℝ) : circlePlusEndo x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T ↦ pseudoMetric 3 1 (T (basis42 4)) (circleNegDeriv x)) h
  simp only [circlePlusEndo, wedgeCLM42_apply, zero_apply, map_zero,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hb4 : pseudoMetric 3 1 (basis42 4) (circlePlusLift x) = -1 := by
    simp [circlePlusLift, map_add, map_smul]
  have hb4' : pseudoMetric 3 1 (basis42 4) (circleNegDeriv x) = 0 := by
    simp [circleNegDeriv, map_add, map_smul]
  rw [hb4, hb4', zero_smul, sub_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
  have hnorm : pseudoMetric 3 1 (circleNegDeriv x) (circleNegDeriv x) = 1 := by
    simp only [circleNegDeriv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, pseudoMetric42_basis, signatureSign_apply]
    norm_num; linear_combination Real.cos_sq_add_sin_sq x
  rw [hnorm, mul_one] at h0; norm_num at h0

private theorem circleNegEndo_ne_zero (x : ℝ) : circleNegEndo x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T ↦ pseudoMetric 3 1 (T (basis42 5)) (circlePlusDeriv x)) h
  simp only [circleNegEndo, wedgeCLM42_apply, zero_apply, map_zero,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hb5 : pseudoMetric 3 1 (basis42 5) (circleNegLift x) = -1 := by
    simp [circleNegLift, map_add, map_smul]
  have hb5' : pseudoMetric 3 1 (basis42 5) (circlePlusDeriv x) = 0 := by
    simp [circlePlusDeriv, map_add, map_smul]
  rw [hb5, hb5', zero_smul, sub_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
  have hnorm : pseudoMetric 3 1 (circlePlusDeriv x) (circlePlusDeriv x) = 1 := by
    simp only [circlePlusDeriv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, pseudoMetric42_basis, signatureSign_apply]
    norm_num; linear_combination Real.cos_sq_add_sin_sq x
  rw [hnorm, mul_one] at h0; norm_num at h0

/-- First enveloping congruence of the `S¹ × S¹` `Ω`-surface (`v(x) = cos x e₀ + sin x e₁ + e₄`).
-/
def circlePlusSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkWedgeSurface42 circlePlusLift circleNegDeriv circlePlusLift_null circlePlusLift_ne_zero
    circlePlusLift_contDiff (fun x ↦ (circle_ortho_all x x).2.1) (fun _ ↦ 1) circlePlusEndo
    (fun x y ↦ by simp only [circlePlusEndo, wedgeCLM42_apply, one_smul])
    circlePlusEndo_contDiff circlePlusEndo_ne_zero

/-- Second enveloping congruence of the `S¹ × S¹` `Ω`-surface (`w(x) = cos x e₂ + sin x e₃ + e₅`).
-/
def circleNegSurface : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  mkWedgeSurface42 circleNegLift circlePlusDeriv circleNegLift_null circleNegLift_ne_zero
    circleNegLift_contDiff (fun x ↦ (circle_ortho_all x x).2.2.1) (fun _ ↦ 1) circleNegEndo
    (fun x y ↦ by simp only [circleNegEndo, wedgeCLM42_apply, one_smul])
    circleNegEndo_contDiff circleNegEndo_ne_zero

private theorem circlePlusSurface_f (x : ℝ) :
    circlePlusSurface.f x = Projectivization.mk ℝ (circlePlusLift x) (circlePlusLift_ne_zero x) :=
  mkWedgeSurface42_f _ _ _ _ _ _ _ _ _ _ _ x

private theorem circleNegSurface_f (x : ℝ) :
    circleNegSurface.f x = Projectivization.mk ℝ (circleNegLift x) (circleNegLift_ne_zero x) :=
  mkWedgeSurface42_f _ _ _ _ _ _ _ _ _ _ _ x

private theorem circlePlusSurface_lift : circlePlusSurface.lift = circlePlusLift :=
  mkWedgeSurface42_lift _ _ _ _ _ _ _ _ _ _ _

private theorem circleNegSurface_lift : circleNegSurface.lift = circleNegLift :=
  mkWedgeSurface42_lift _ _ _ _ _ _ _ _ _ _ _

private theorem circlePlusSurface_eta :
    circlePlusSurface.eta = oneFormOnReal circlePlusEndo circlePlusEndo_contDiff :=
  mkWedgeSurface42_eta _ _ _ _ _ _ _ _ _ _ _

private theorem circleNegSurface_eta :
    circleNegSurface.eta = oneFormOnReal circleNegEndo circleNegEndo_contDiff :=
  mkWedgeSurface42_eta _ _ _ _ _ _ _ _ _ _ _

private def circleWedgeFn (x : ℝ) := wedgeCLM42 (circlePlusLift x) (circleNegLift x)

private def circleWedgePoly (x : ℝ) : PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1 :=
  (Real.cos x * Real.cos x) • wedgeCLM42 (basis42 0) (basis42 2) +
  (Real.cos x * Real.sin x) • wedgeCLM42 (basis42 0) (basis42 3) +
  Real.cos x • wedgeCLM42 (basis42 0) (basis42 5) +
  (Real.sin x * Real.cos x) • wedgeCLM42 (basis42 1) (basis42 2) +
  (Real.sin x * Real.sin x) • wedgeCLM42 (basis42 1) (basis42 3) +
  Real.sin x • wedgeCLM42 (basis42 1) (basis42 5) +
  Real.cos x • wedgeCLM42 (basis42 4) (basis42 2) +
  Real.sin x • wedgeCLM42 (basis42 4) (basis42 3) + wedgeCLM42 (basis42 4) (basis42 5)

private theorem circleWedgeFn_poly (x : ℝ) : circleWedgeFn x = circleWedgePoly x := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [circleWedgeFn, circleWedgePoly, circlePlusLift, circleNegLift, map_add, map_smul,
    add_apply, smul_apply, smul_add, smul_smul]; module

private theorem circleWedgeFn_contDiff : ContDiff ℝ ∞ circleWedgeFn := by
  have hp : ContDiff ℝ ∞ circleWedgePoly :=
    (((contDiff_sum6 (Real.contDiff_cos.mul Real.contDiff_cos)
      (Real.contDiff_cos.mul Real.contDiff_sin) Real.contDiff_cos
      (Real.contDiff_sin.mul Real.contDiff_cos) (Real.contDiff_sin.mul Real.contDiff_sin)
      Real.contDiff_sin (wedgeCLM42 (basis42 0) (basis42 2)) (wedgeCLM42 (basis42 0) (basis42 3))
      (wedgeCLM42 (basis42 0) (basis42 5)) (wedgeCLM42 (basis42 1) (basis42 2))
      (wedgeCLM42 (basis42 1) (basis42 3)) (wedgeCLM42 (basis42 1) (basis42 5))).add
      (Real.contDiff_cos.smul contDiff_const)).add (Real.contDiff_sin.smul contDiff_const)).add
      contDiff_const
  simpa only [show circleWedgeFn = circleWedgePoly from funext circleWedgeFn_poly] using hp

private theorem circlePlusLift_hasDerivAt (x : ℝ) :
    HasDerivAt circlePlusLift (circlePlusDeriv x) x := by
  have h := (((Real.hasDerivAt_cos x).smul_const (basis42 0)).add
    ((Real.hasDerivAt_sin x).smul_const (basis42 1))).add (hasDerivAt_const x (basis42 4))
  exact h.congr_deriv (add_zero _)

private theorem circleNegLift_hasDerivAt (x : ℝ) :
    HasDerivAt circleNegLift (circleNegDeriv x) x := by
  have h := (((Real.hasDerivAt_cos x).smul_const (basis42 2)).add
    ((Real.hasDerivAt_sin x).smul_const (basis42 3))).add (hasDerivAt_const x (basis42 5))
  exact h.congr_deriv (add_zero _)

private theorem circleWedgeFn_hasDerivAt (x : ℝ) :
    HasDerivAt circleWedgeFn (circlePlusEndo x - circleNegEndo x) x := by
  have h1 := wedgeCLM42.hasFDerivAt.comp_hasDerivAt x (circlePlusLift_hasDerivAt x)
  have h2 := h1.clm_apply (circleNegLift_hasDerivAt x)
  refine h2.congr_deriv ?_
  rw [circlePlusEndo, circleNegEndo, wedgeCLM42_anticomm (circlePlusDeriv x) (circleNegLift x),
    sub_eq_add_neg]
  exact add_comm _ _

/-- Unconditional witness of `IsSmoothOmegaSurface` on `(circlePlusSurface, circleNegSurface)`. -/
theorem circleOmega_witness :
    IsSmoothOmegaSurface circlePlusSurface circleNegSurface where
  iso :=
    { ne_congruence := fun x h ↦ by
        simp only [circlePlusSurface, circleNegSurface, mkWedgeSurface42_f,
          Projectivization.mk_eq_mk_iff'] at h; rcases h with ⟨c, hc⟩
        have h0 := congrArg (pseudoMetric 3 1 · (basis42 4)) hc
        simp [circlePlusLift, circleNegLift, map_add, map_smul] at h0
      ortho_congruence := fun x ↦ by
        obtain ⟨a, _, ha⟩ := mk_rep_mem (circlePlusLift x) (circlePlusLift_ne_zero x)
        obtain ⟨b, _, hb⟩ := mk_rep_mem (circleNegLift x) (circleNegLift_ne_zero x)
        rw [circlePlusSurface_f, circleNegSurface_f, ha, hb]
        simp [(circle_ortho_all x x).1]
      exists_bivector := by
        let τ : ℝ → ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) := fun x ↦
          ExteriorAlgebra.ι ℝ (circlePlusLift x) * ExteriorAlgebra.ι ℝ (circleNegLift x)
        let τForm := zeroFormOfFn circleWedgeFn circleWedgeFn_contDiff
        have htau :
            ∀ x : ℝ, InWedgeTwoLines (circlePlusSurface.f x) (circleNegSurface.f x) (τ x) :=
          fun x ↦ by
            obtain ⟨a, ha0, ha⟩ := mk_rep_mem (circlePlusLift x) (circlePlusLift_ne_zero x)
            obtain ⟨b, hb0, hb⟩ := mk_rep_mem (circleNegLift x) (circleNegLift_ne_zero x)
            rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]; refine ⟨(a * b)⁻¹, ?_⟩
            rw [circlePlusSurface_f, circleNegSurface_f, ha, hb, map_smul, map_smul,
              Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
              mul_assoc (a * b)⁻¹ a b, inv_mul_cancel₀ (mul_ne_zero ha0 hb0), one_smul]
        have htauForm : ∀ x y, τForm.1 x ![] y = (pseudoMetric 3 1).wedgeSkewEndo (τ x) y :=
          fun x y ↦ by rw [zeroFormOfFn_apply]; exact wedgeCLM42_apply _ _ y
        have heta_sub : ∀ (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x)
            (y : PseudoEuclideanSpace 3 1),
            circleNegSurface.eta.1 x ![u] y =
              circlePlusSurface.eta.1 x ![u] y - mextDeriv τForm.1 x ![u] y := fun x u y ↦ by
          rw [mextDeriv_zeroFormOfFn_apply _ _ (circleWedgeFn_hasDerivAt x) u,
            circleNegSurface_eta, circlePlusSurface_eta, oneFormOnReal_apply, oneFormOnReal_apply]
          let r : ℝ := u
          change (r • circleNegEndo x) y = (r • circlePlusEndo x) y -
            (r • (circlePlusEndo x - circleNegEndo x)) y
          simp only [smul_apply, smul_sub, sub_apply]; ring
        refine ⟨τ, τForm, htau, htauForm, heta_sub, fun t s hs ↦ ?_⟩
        have hΦ_dΦ : ∀ (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x)
            (y : PseudoEuclideanSpace 3 1),
            τForm.1 x ![] ((mextDerivₗ 𝓘(ℝ, ℝ) 0 τForm).1 x ![v] y) = 0 := fun x v y ↦ by
          rw [zeroFormOfFn_apply, TauCeti.mextDerivₗ_apply,
            mextDeriv_zeroFormOfFn_apply _ _ (circleWedgeFn_hasDerivAt x) v]
          let rv : ℝ := v
          change circleWedgeFn x (rv • (circlePlusEndo x y - circleNegEndo x y)) = 0
          have hk : ∀ w : PseudoEuclideanSpace 3 1, pseudoMetric 3 1 w (circlePlusLift x) = 0 →
              pseudoMetric 3 1 w (circleNegLift x) = 0 → circleWedgeFn x w = 0 :=
            fun w hw1 hw2 ↦ by
              simp [circleWedgeFn, wedgeCLM42_apply,
                LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, hw1, hw2]
          have hpd : pseudoMetric 3 1 (circlePlusDeriv x) (circlePlusLift x) = 0 := by
            simp [circlePlusDeriv, circlePlusLift, map_add, map_smul]; ring
          have hnd : pseudoMetric 3 1 (circleNegDeriv x) (circleNegLift x) = 0 := by
            simp [circleNegDeriv, circleNegLift, map_add, map_smul]; ring
          refine hk _ ?_ ?_ <;> (simp only [circlePlusEndo, circleNegEndo, wedgeCLM42_apply,
            LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, map_smul, map_sub, LinearMap.smul_apply,
            LinearMap.sub_apply, smul_eq_mul, circlePlusLift_null, circleNegLift_null,
            (circle_ortho_all x x).1, (circle_ortho_all x x).2.1, (circle_ortho_all x x).2.2.1,
            (pseudoMetric_isSymm 3 1).eq (circleNegLift x) (circlePlusLift x),
            (pseudoMetric_isSymm 3 1).eq (circleNegDeriv x) (circlePlusLift x),
            (pseudoMetric_isSymm 3 1).eq (circlePlusDeriv x) (circleNegLift x), hpd, hnd]; ring)
        have heta_eq :
            circlePlusSurface.eta - mextDerivₗ 𝓘(ℝ, ℝ) 0 τForm = circleNegSurface.eta := by
          refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦
            ContinuousLinearMap.ext fun y ↦ ?_)
          rw [show u = ![u 0] from by ext i; fin_cases i; rfl]
          change circlePlusSurface.eta.1 x ![u 0] y -
            (mextDerivₗ 𝓘(ℝ, ℝ) 0 τForm).1 x ![u 0] y = circleNegSurface.eta.1 x ![u 0] y
          rw [TauCeti.mextDerivₗ_apply, heta_sub x (u 0) y]
        have hsq : ∀ x : ℝ, (pseudoMetric 3 1).wedgeSkewEndo (τ x) ∘ₗ
            (pseudoMetric 3 1).wedgeSkewEndo (τ x) = 0 := fun x ↦ LinearMap.ext fun y ↦ by
          simp [τ, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, circlePlusLift_null,
            circleNegLift_null, (circle_ortho_all x x).1,
            (pseudoMetric_isSymm 3 1).eq (circleNegLift x) (circlePlusLift x)]
        have hgu := unipotentGauge_assocConn (pseudoMetric_isSymm 3 1) circlePlusSurface.null_line
          circlePlusSurface.lift_mem (fun x ↦ by
            rw [circlePlusSurface_lift]; exact (circle_ortho_all x x).1)
          (fun x ↦ Submodule.mem_span_singleton.mpr ⟨1, by simp [τ, circlePlusSurface_lift]⟩)
          τForm htauForm hΦ_dΦ
          circlePlusSurface.etaWedge_mem circlePlusSurface.eta_eq_wedgeSkewEndo hsq t hs
        rwa [heta_eq] at hgu }
  contact x v := by
    have hdv : HasDerivAt circlePlusSurface.lift (circlePlusDeriv x) x := by
      rw [circlePlusSurface_lift]
      exact circlePlusLift_hasDerivAt x
    rw [mvfderiv_real_of_hasDerivAt hdv v, circleNegSurface_lift]
    let rv : ℝ := v
    change pseudoMetric 3 1 (rv • circlePlusDeriv x) (circleNegLift x) = 0
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
      (pseudoMetric_isSymm 3 1).eq (circlePlusDeriv x) (circleNegLift x),
      (circle_ortho_all x x).2.2.1, mul_zero]

/-- Unconditional witness of `IsSmoothRiemannianIsothermicViaOmega` via `S¹ × S¹` (`pVec = e₅`).
-/
theorem circleOmegaRiemannian_witness :
    IsSmoothRiemannianIsothermicViaOmega circlePlusSurface circleNegSurface (basis42 5) := by
  have he5_tl : pseudoMetric 3 1 (basis42 5) (basis42 5) < 0 := by simp
  have he5_ne : basis42 5 ≠ 0 := fun h ↦ by
    have h1 := congrArg (pseudoMetric 3 1 (basis42 5)) h; simp at h1
  let p : PolynomialConservedQuantity 𝓘(ℝ, ℝ) ℝ circlePlusSurface.eta 0 :=
    { coeff := fun _ _ ↦ basis42 5
      coeff_smooth := fun _ ↦ mdifferentiable_const
      parallel := fun t x u ↦ by
        have hb5 : circlePlusEndo x (basis42 5) = 0 := by
          simp [circlePlusEndo, wedgeCLM42_apply, circlePlusLift, circleNegDeriv,
            LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, map_add, map_smul]
        have heta : circlePlusSurface.eta.1 x ![u] (basis42 5) = 0 := by
          let ru : ℝ := u
          rw [circlePlusSurface_eta, oneFormOnReal_apply]
          change (ru • circlePlusEndo x) (basis42 5) = 0
          rw [smul_apply, hb5, smul_zero]
        simp [assocConn_apply, mvfderiv, mfderiv_const, heta] }
  exact ⟨he5_tl, circleOmega_witness, he5_ne, p, fun _ ↦ rfl⟩

/-- Unconditional non-vacuity of `IsSmoothIsothermicViaOmega`,
`IsSmoothLorentzianIsothermicViaOmega`, `IsSmoothGuichardSurface`, `IsSmoothLIsothermicSurface`,
`IsSmoothLinearWeingartenSurface`, and `IsSmoothBryantOrBianchiLW`. -/
theorem omegaSubclasses_nonvacuous :
    IsSmoothIsothermicViaOmega omegaPlusSurface omegaNegSurface (basis42 3) ∧
    IsSmoothLorentzianIsothermicViaOmega omegaPlusSurface omegaNegSurface (basis42 3) ∧
    IsSmoothGuichardSurface omegaPlusSurface omegaNegSurface ∧
    IsSmoothLIsothermicSurface omegaPlusSurface omegaNegSurface ∧
    IsSmoothLinearWeingartenSurface omegaPlusSurface omegaNegSurface ∧
    IsSmoothBryantOrBianchiLW omegaPlusSurface omegaNegSurface := by
  have he3_ne : basis42 3 ≠ 0 := fun h ↦ by
    have h1 := congrArg (pseudoMetric 3 1 (basis42 3)) h; simp at h1
  have he3_sl : 0 < pseudoMetric 3 1 (basis42 3) (basis42 3) := by simp
  let p_e3 := omegaSurfaceConstCQ omegaPlusSurface omegaPlusSurface_eta
    (basis42 3) (by simp [vPlus42_def, map_add]) (by simp [wPlus42_def, map_add])
  let p_e3n := omegaSurfaceConstCQ omegaNegSurface omegaNegSurface_eta
    (basis42 3) (by simp [vPlus42_def, map_add]) (by simp [wPlus42_def, map_add])
  let p_wPlus := omegaSurfaceConstCQ omegaPlusSurface omegaPlusSurface_eta
    wPlus42 vPlus42_wPlus42_ortho wPlus42_null
  exact ⟨⟨omegaSurface_witness, he3_ne, p_e3, fun _ ↦ rfl⟩,
    ⟨he3_sl, omegaSurface_witness, he3_ne, p_e3, fun _ ↦ rfl⟩, omegaGuichard_witness,
    ⟨omegaSurface_witness, p_wPlus, fun _ ↦ wPlus42_ne_zero, fun _ ↦ wPlus42_null⟩,
    ⟨omegaSurface_witness, ⟨p_e3, fun _ ↦ ⟨0, he3_ne⟩⟩, ⟨p_e3n, fun _ ↦ ⟨0, he3_ne⟩⟩⟩,
    ⟨omegaSurface_witness, p_wPlus, p_e3n, fun _ ↦ wPlus42_ne_zero,
      fun _ ↦ he3_ne, Or.inl (fun _ ↦ wPlus42_null)⟩⟩

end OmegaSubclassWitnesses

end Papers.arxiv_2603_21870
