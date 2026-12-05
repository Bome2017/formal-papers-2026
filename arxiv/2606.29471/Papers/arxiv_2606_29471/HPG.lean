module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Sarkar, "Structured Proper Loss
   Geometries for Multiclass Classification: Theory and Controlled Empirical Evaluation",
   arXiv:2606.29471 (v1), https://arxiv.org/abs/2606.29471v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29471.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Hyperbolic Proper Generator (HPG) Loss

This module formalizes the Hyperbolic Proper Generator (HPG) family of multiclass proper scoring
rules from `arXiv:2606.29471v1` ("Structured Proper Loss Geometries for Multiclass Classification:
Theory and Controlled Empirical Evaluation", Section 3.3 and Appendix A.4, Proposition 2).

## Main declarations

- `Papers.arxiv_2606_29471.hpgGenerator`, `Papers.arxiv_2606_29471.hpgGradient`,
  `Papers.arxiv_2606_29471.hpgHessian`, `Papers.arxiv_2606_29471.hpgLoss`:
  the HPG convex potential `F_H`, its Euclidean gradient `∇ F_H`, its Hessian operator `H_{F_H}`,
  and the associated negatively oriented categorical Bregman score `ℓ_H(p, y) = D_{F_H}(e_y, p)`.
- `Papers.arxiv_2606_29471.contDiff_hpgGenerator`,
  `Papers.arxiv_2606_29471.hasGradientAt_hpgGenerator`,
  `Papers.arxiv_2606_29471.hasFDerivAt_gradient_hpgGenerator`:
  smoothness and exact first- and second-order Fréchet derivatives of `hpgGenerator`.
- `Papers.arxiv_2606_29471.hpgMinCurv`, `Papers.arxiv_2606_29471.hpgMaxCurv`,
  `Papers.arxiv_2606_29471.hpgHessianLipConst`,
  `Papers.arxiv_2606_29471.hpg_properties`,
  `Papers.arxiv_2606_29471.hpg_properties_unit_ridges`:
  analytical curvature envelope `m I ≤ H_{F_H}(p) ≤ M I`, strict propriety on `probSimplex K`,
  two-sided quadratic Bregman regret bounds, loss range `0 ≤ ℓ_H(p, y) ≤ M`, temperature-scaled
  logit gradient norm bound `‖∇_z ℓ_H(softmax(z / T), y)‖ ≤ M / (√2 T)`, and global Hessian
  Lipschitz continuity.
- `Papers.arxiv_2606_29471.hpgWitness_nonparallel`,
  `Papers.arxiv_2606_29471.hpgWitness_properties`:
  concrete non-degenerate `K = 3, R = 2` HPG instance with non-parallel ridge directions
  verifying all Proposition 2 guarantees.

## Source correspondence

- `manuscript_body.tex` (Section 3.3):
  - `\label{eq:hpg-generator}`: `hpgGenerator`.
  - `\label{eq:hpg-gradient}`: `hpgGradient`, `hasGradientAt_hpgGenerator`.
  - `\label{eq:hpg-hessian}`: `hpgHessian`, `hasFDerivAt_gradient_hpgGenerator`.
  - `\label{prop:hpg}`, `\label{eq:hessian-lipschitz}`: `hpgMinCurv`, `hpgMaxCurv`,
    `hpgHessianLipConst`, `hpg_properties`, `hpg_properties_unit_ridges`.
- `appendix.tex` (Appendix A.4):
  - Proof of Proposition 2.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2606_29471

/-! ### Scalar hyperbolic identities and derivatives -/

private lemma cosh_ne_zero_real (x : ℝ) : Real.cosh x ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh x)).ne'

private lemma one_sub_tanh_sq (x : ℝ) :
    1 - (Real.tanh x) ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  have hcosh : Real.cosh x ≠ 0 := cosh_ne_zero_real x
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]
  linarith

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := cosh_ne_zero_real x
  have hfun : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
    funext fun y ↦ Real.tanh_eq_sinh_div_cosh y
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  refine hdiv.congr_deriv ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]
  linarith

private lemma sech_sq_pos (x : ℝ) : 0 < (Real.cosh x)⁻¹ ^ 2 :=
  sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))

private lemma sech_sq_le_one (x : ℝ) : (Real.cosh x)⁻¹ ^ 2 ≤ 1 := by
  have hinv_nn : 0 ≤ (Real.cosh x)⁻¹ := (inv_pos.mpr (Real.cosh_pos x)).le
  have hinv_le : (Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  nlinarith

private lemma abs_sech_sq_sub_le (x y : ℝ) :
    |(Real.cosh x)⁻¹ ^ 2 - (Real.cosh y)⁻¹ ^ 2| ≤ (4 / (3 * Real.sqrt 3)) * |x - y| := by
  let g : ℝ → ℝ := fun t ↦ (Real.cosh t)⁻¹ ^ 2
  have hg_eq : g = fun t : ℝ ↦ 1 - (Real.tanh t) ^ 2 :=
    funext fun t ↦ (one_sub_tanh_sq t).symm
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-2 * Real.tanh t * (1 - (Real.tanh t) ^ 2)) t := by
    intro t
    rw [hg_eq]
    have hpow : HasDerivAt (fun u : ℝ ↦ (Real.tanh u) ^ 2)
        (2 * (Real.tanh t) ^ 1 * (Real.cosh t)⁻¹ ^ 2) t :=
      (hasDerivAt_tanh t).pow 2
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hpow
    refine hsub.congr_deriv ?_
    rw [← one_sub_tanh_sq t]
    ring
  have hg_diff : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ g t :=
    fun t _ ↦ (hg_deriv t).differentiableAt
  have hg_bound : ∀ t ∈ (univ : Set ℝ), ‖deriv g t‖ ≤ 4 / (3 * Real.sqrt 3) := by
    intro t _
    rw [(hg_deriv t).deriv, Real.norm_eq_abs]
    set u : ℝ := Real.tanh t
    set z : ℝ := |u|
    have hz_nn : 0 ≤ z := abs_nonneg u
    have hu_sq : u ^ 2 = z ^ 2 := (sq_abs u).symm
    have hsech_nn : 0 ≤ 1 - u ^ 2 := by
      rw [one_sub_tanh_sq t]
      exact (sech_sq_pos t).le
    have habs : |-2 * u * (1 - u ^ 2)| = 2 * z * (1 - z ^ 2) := by
      rw [show -2 * u * (1 - u ^ 2) = -(2 * u * (1 - u ^ 2)) by ring, abs_neg, abs_mul,
        abs_mul, abs_of_pos two_pos, abs_of_nonneg hsech_nn, ← hu_sq]
    rw [habs]
    set c : ℝ := (Real.sqrt 3)⁻¹
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hc_pos : 0 < c := inv_pos.mpr hsqrt3_pos
    have hc_sq : c ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hpoly : 0 ≤ 2 * (z - c) ^ 2 * (z + 2 * c) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (z - c))) (by linarith)
    have hcubic : 4 * c ^ 3 = 4 / (3 * Real.sqrt 3) := by
      have h1 : 4 * c ^ 3 = 4 * c * c ^ 2 := by ring
      rw [h1, hc_sq]
      simp only [c]
      ring
    nlinarith
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bound
    (mem_univ y) (mem_univ x)
  simpa only [g, Real.norm_eq_abs, abs_sub_comm] using hmvt

/-! ### HPG generator, gradient, Hessian, and loss -/

/-- The Hyperbolic Proper Generator (HPG) convex potential
`F_H(p) = s * ((λ / 2) * ‖p - u‖² + ∑ r, a_r ρ_r² log(cosh((⟪w_r, p⟫ - b_r) / ρ_r)))`. -/
noncomputable def hpgGenerator {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) : ℝ :=
  s * ((lam / 2) * ‖p - uniformDist K‖ ^ 2 +
    ∑ r : Fin R, a r * (rho r) ^ 2 * Real.log (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r)))

/-- Definitional unfolding of `hpgGenerator`. -/
theorem hpgGenerator_def {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) :
    hpgGenerator s lam a rho b w p =
      s * ((lam / 2) * ‖p - uniformDist K‖ ^ 2 +
        ∑ r : Fin R, a r * (rho r) ^ 2 * Real.log (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))) :=
  rfl

/-- The Euclidean gradient of the HPG potential:
`∇ F_H(p) = s • (λ • (p - u) + ∑ r, (a_r ρ_r tanh((⟪w_r, p⟫ - b_r) / ρ_r)) • w_r)`. -/
noncomputable def hpgGradient {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) :=
  s • (lam • (p - uniformDist K) +
    ∑ r : Fin R, (a r * rho r * Real.tanh ((⟪w r, p⟫_ℝ - b r) / rho r)) • w r)

/-- Definitional unfolding of `hpgGradient`. -/
theorem hpgGradient_def {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) :
    hpgGradient s lam a rho b w p =
      s • (lam • (p - uniformDist K) +
        ∑ r : Fin R, (a r * rho r * Real.tanh ((⟪w r, p⟫_ℝ - b r) / rho r)) • w r) :=
  rfl

/-- Coordinate evaluation of `hpgGradient`. -/
@[simp, grind =]
theorem hpgGradient_apply {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    hpgGradient s lam a rho b w p i =
      s * (lam * (p i - (K : ℝ)⁻¹) +
        ∑ r : Fin R, a r * rho r * Real.tanh ((⟪w r, p⟫_ℝ - b r) / rho r) * w r i) := by
  simp only [hpgGradient, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, uniformDist_apply, smul_eq_mul]

/-- The Hessian continuous linear operator of the HPG potential:
`H_{F_H}(p) v = s • (λ • v + ∑ r, (a_r sech²((⟪w_r, p⟫ - b_r) / ρ_r) ⟪w_r, v⟫) • w_r)`. -/
noncomputable def hpgHessian {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  s • (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) +
    ∑ r : Fin R, (a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2) •
      (innerSL ℝ (w r)).smulRight (w r))

/-- Application formula for `hpgHessian`. -/
@[simp, grind =]
theorem hpgHessian_apply {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p v : EuclideanSpace ℝ (Fin K)) :
    hpgHessian s lam a rho b w p v =
      s • (lam • v + ∑ r : Fin R,
        (a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2 * ⟪w r, v⟫_ℝ) • w r) := by
  simp only [hpgHessian, smul_apply, add_apply, ContinuousLinearMap.id_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- The negatively oriented categorical HPG loss `ℓ_H(p, y) = D_{F_H}(e_y, p)`. -/
noncomputable def hpgLoss {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) : ℝ :=
  bregmanScore (hpgGenerator s lam a rho b w) p y

/-- Definitional unfolding of `hpgLoss`. -/
theorem hpgLoss_def {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    hpgLoss s lam a rho b w p y = bregmanScore (hpgGenerator s lam a rho b w) p y :=
  rfl

/-! ### Smoothness, gradient, and Hessian derivatives of `hpgGenerator` -/

/-- The HPG generator `hpgGenerator` is smooth (`ContDiff ℝ n`) for every order `n`. -/
theorem contDiff_hpgGenerator {K R : ℕ} {n : WithTop ℕ∞} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    ContDiff ℝ n (hpgGenerator s lam a rho b w) := by
  unfold hpgGenerator
  refine contDiff_const.mul
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add ?_)
  refine ContDiff.sum fun r _ ↦ contDiff_const.mul (ContDiff.log ?_ fun p ↦ cosh_ne_zero_real _)
  have h0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin K) ↦ ⟪w r, p⟫_ℝ) :=
    (innerSL ℝ (w r)).contDiff
  exact ((h0.sub contDiff_const).div_const (rho r)).cosh

/-- Exact Euclidean gradient of `hpgGenerator` at every point `p`. -/
theorem hasGradientAt_hpgGenerator {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (hpgGenerator s lam a rho b w) (hpgGradient s lam a rho b w p) p := by
  have hquad : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin K) ↦ (lam / 2) * ‖q - uniformDist K‖ ^ 2)
      (innerSL ℝ (lam • (p - uniformDist K))) p := by
    have hnorm := ((hasFDerivAt_id p).sub_const (uniformDist K)).norm_sq.const_mul (lam / 2)
    refine hnorm.congr_fderiv ?_
    ext1 v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real, id_eq]
    ring
  have hterm : ∀ r : Fin R,
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin K) ↦
          a r * (rho r) ^ 2 * Real.log (Real.cosh ((⟪w r, q⟫_ℝ - b r) / rho r)))
        (innerSL ℝ ((a r * rho r * Real.tanh ((⟪w r, p⟫_ℝ - b r) / rho r)) • w r)) p := by
    intro r
    let φ : EuclideanSpace ℝ (Fin K) → ℝ := fun q ↦ (⟪w r, q⟫_ℝ - b r) / rho r
    have hφ : HasFDerivAt φ ((rho r)⁻¹ • innerSL ℝ (w r)) p := by
      have hmul : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin K) ↦ (rho r)⁻¹ * (⟪w r, q⟫_ℝ - b r))
          ((rho r)⁻¹ • innerSL ℝ (w r)) p :=
        ((innerSL ℝ (w r)).hasFDerivAt.sub_const (b r)).const_mul (rho r)⁻¹
      convert hmul using 1
      ext q
      simp only [φ, div_eq_inv_mul]
    have hlog := (hφ.cosh.log (cosh_ne_zero_real (φ p))).const_mul (a r * (rho r) ^ 2)
    refine hlog.congr_fderiv ?_
    ext1 v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real, φ]
    by_cases hr : rho r = 0
    · simp [hr]
    · rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hr]
  have hsum : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin K) ↦ ∑ r : Fin R,
        a r * (rho r) ^ 2 * Real.log (Real.cosh ((⟪w r, q⟫_ℝ - b r) / rho r)))
      (∑ r : Fin R, innerSL ℝ ((a r * rho r * Real.tanh ((⟪w r, p⟫_ℝ - b r) / rho r)) • w r)) p :=
    HasFDerivAt.fun_sum fun r _ ↦ hterm r
  have htotal := (hquad.add hsum).const_mul s
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htotal.congr_fderiv ?_
  ext1 v
  simp only [hpgGradient, smul_apply, add_apply, sum_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    inner_add_left, sum_inner, RCLike.conj_to_real]

/-- The gradient map `gradient (hpgGenerator s lam a rho b w)` equals
`hpgGradient s lam a rho b w`. -/
@[simp]
theorem gradient_hpgGenerator {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    gradient (hpgGenerator s lam a rho b w) = hpgGradient s lam a rho b w :=
  funext fun p ↦ (hasGradientAt_hpgGenerator s lam a rho b w p).gradient

/-- Exact Fréchet derivative of `gradient (hpgGenerator s lam a rho b w)` at `p` when all scale
parameters `rho r` are nonzero. -/
theorem hasFDerivAt_gradient_hpgGenerator {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (hrho : ∀ r : Fin R, rho r ≠ 0) (w : Fin R → EuclideanSpace ℝ (Fin K))
    (p : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (gradient (hpgGenerator s lam a rho b w)) (hpgHessian s lam a rho b w p) p := by
  rw [gradient_hpgGenerator]
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ lam • (q - uniformDist K))
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) p :=
    ((hasFDerivAt_id p).sub_const (uniformDist K)).const_smul lam
  have hterm : ∀ r : Fin R,
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin K) ↦
          (a r * rho r * Real.tanh ((⟪w r, q⟫_ℝ - b r) / rho r)) • w r)
        ((a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2) •
          (innerSL ℝ (w r)).smulRight (w r)) p := by
    intro r
    let φ : EuclideanSpace ℝ (Fin K) → ℝ := fun q ↦ (⟪w r, q⟫_ℝ - b r) / rho r
    have hφ : HasFDerivAt φ ((rho r)⁻¹ • innerSL ℝ (w r)) p := by
      have hmul : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin K) ↦ (rho r)⁻¹ * (⟪w r, q⟫_ℝ - b r))
          ((rho r)⁻¹ • innerSL ℝ (w r)) p :=
        ((innerSL ℝ (w r)).hasFDerivAt.sub_const (b r)).const_mul (rho r)⁻¹
      convert hmul using 1
      ext q
      simp only [φ, div_eq_inv_mul]
    have htanh := ((hasDerivAt_tanh (φ p)).comp_hasFDerivAt p hφ).const_mul (a r * rho r)
    have hvec := htanh.smul_const (w r)
    refine hvec.congr_fderiv ?_
    ext1 v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, smul_smul, φ]
    congr 1
    field_simp [hrho r]
  have hsum : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin K) ↦
        ∑ r : Fin R, (a r * rho r * Real.tanh ((⟪w r, q⟫_ℝ - b r) / rho r)) • w r)
      (∑ r : Fin R, (a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2) •
        (innerSL ℝ (w r)).smulRight (w r)) p :=
    HasFDerivAt.fun_sum fun r _ ↦ hterm r
  exact (hlin.add hsum).const_smul s

/-- Formula for `fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) p`. -/
theorem fderiv_gradient_hpgGenerator {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (hrho : ∀ r : Fin R, rho r ≠ 0) (w : Fin R → EuclideanSpace ℝ (Fin K))
    (p : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) p = hpgHessian s lam a rho b w p :=
  (hasFDerivAt_gradient_hpgGenerator s lam a rho b hrho w p).fderiv

/-! ### Curvature constants and Proposition 2 (`hpg_properties`) -/

/-- Minimum curvature constant `m = s * λ` of the HPG potential. -/
def hpgMinCurv (s lam : ℝ) : ℝ := s * lam

/-- Definitional unfolding of `hpgMinCurv`. -/
theorem hpgMinCurv_def (s lam : ℝ) : hpgMinCurv s lam = s * lam := rfl

/-- Maximum curvature constant `M = s * (λ + ∑ r, a_r ‖w_r‖²)` of the HPG potential. -/
noncomputable def hpgMaxCurv {K R : ℕ} (s lam : ℝ) (a : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) : ℝ :=
  s * (lam + ∑ r : Fin R, a r * ‖w r‖ ^ 2)

/-- Definitional unfolding of `hpgMaxCurv`. -/
theorem hpgMaxCurv_def {K R : ℕ} (s lam : ℝ) (a : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    hpgMaxCurv s lam a w = s * (lam + ∑ r : Fin R, a r * ‖w r‖ ^ 2) :=
  rfl

/-- Global Hessian Lipschitz constant `L_H = s * ∑ r, (4 a_r / (3 √3 ρ_r)) ‖w_r‖³`. -/
noncomputable def hpgHessianLipConst {K R : ℕ} (s : ℝ) (a rho : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) : ℝ :=
  s * ∑ r : Fin R, (4 * a r / (3 * Real.sqrt 3 * rho r)) * ‖w r‖ ^ 3

/-- Definitional unfolding of `hpgHessianLipConst`. -/
theorem hpgHessianLipConst_def {K R : ℕ} (s : ℝ) (a rho : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    hpgHessianLipConst s a rho w =
      s * ∑ r : Fin R, (4 * a r / (3 * Real.sqrt 3 * rho r)) * ‖w r‖ ^ 3 :=
  rfl

/-- Two-sided quadratic form envelope `m ‖v‖² ≤ ⟪v, H_{F_H}(p) v⟫ ≤ M ‖v‖²` for the HPG
Hessian operator. -/
theorem hpgHessian_inner_bounds {K R : ℕ} {s lam : ℝ} (hs : 0 < s)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p v : EuclideanSpace ℝ (Fin K)) :
    hpgMinCurv s lam * ‖v‖ ^ 2 ≤ ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ ∧
      ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ ≤ hpgMaxCurv s lam a w * ‖v‖ ^ 2 := by
  have hexp : ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ =
      s * (lam * ‖v‖ ^ 2 +
        ∑ r : Fin R, a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2 * ⟪w r, v⟫_ℝ ^ 2) := by
    rw [hpgHessian_apply, inner_smul_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_smul_right, real_inner_comm v (w r)]
    ring
  rw [hexp, hpgMinCurv_def, hpgMaxCurv_def]
  refine ⟨?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ r : Fin R,
        a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2 * ⟪w r, v⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun r _ ↦
        mul_nonneg (mul_nonneg (ha r) (sech_sq_pos _).le) (sq_nonneg _)
    nlinarith [hs.le]
  · have hsum_le :
        (∑ r : Fin R, a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2 * ⟪w r, v⟫_ℝ ^ 2) ≤
          (∑ r : Fin R, a r * ‖w r‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hcs : ⟪w r, v⟫_ℝ ^ 2 ≤ ‖w r‖ ^ 2 * ‖v‖ ^ 2 := by
        have habs : |⟪w r, v⟫_ℝ| ≤ ‖w r‖ * ‖v‖ := abs_real_inner_le_norm (w r) v
        have hsq : |⟪w r, v⟫_ℝ| ^ 2 ≤ (‖w r‖ * ‖v‖) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg ⟪w r, v⟫_ℝ]) habs
        rwa [sq_abs, mul_pow] at hsq
      have hsech : (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2 ≤ 1 := sech_sq_le_one _
      calc
        a r * (Real.cosh ((⟪w r, p⟫_ℝ - b r) / rho r))⁻¹ ^ 2 * ⟪w r, v⟫_ℝ ^ 2
          ≤ a r * 1 * ⟪w r, v⟫_ℝ ^ 2 := by
            gcongr
            exact ha r
        _ = a r * ⟪w r, v⟫_ℝ ^ 2 := by ring
        _ ≤ a r * (‖w r‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (ha r)
        _ = a r * ‖w r‖ ^ 2 * ‖v‖ ^ 2 := by ring
    nlinarith [hs.le]

/-- Strong convexity of `hpgGenerator` on `univ` with modulus `hpgMinCurv s lam`. -/
theorem strongConvexOn_hpgGenerator {K R : ℕ} {s lam : ℝ} (hs : 0 < s)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, rho r ≠ 0)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    StrongConvexOn univ (hpgMinCurv s lam) (hpgGenerator s lam a rho b w) := by
  rw [strongConvexOn_iff_convex]
  let G : EuclideanSpace ℝ (Fin K) → ℝ :=
    fun x ↦ hpgGenerator s lam a rho b w x - hpgMinCurv s lam / 2 * ‖x‖ ^ 2
  have hG_grad : ∀ x : EuclideanSpace ℝ (Fin K),
      HasGradientAt G (hpgGradient s lam a rho b w x - hpgMinCurv s lam • x) x := by
    intro x
    have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin K) ↦ hpgMinCurv s lam / 2 * ‖y‖ ^ 2)
        (hpgMinCurv s lam • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (hpgMinCurv s lam / 2)
      refine hfd.congr_fderiv ?_
      ext1 v
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
        smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub := (hasGradientAt_hpgGenerator s lam a rho b w x).hasFDerivAt.sub hnorm.hasFDerivAt
    refine hsub.congr_fderiv ?_
    ext1 v
    simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]
  have hG_eq : gradient G =
      fun x : EuclideanSpace ℝ (Fin K) ↦ hpgGradient s lam a rho b w x - hpgMinCurv s lam • x :=
    funext fun x ↦ (hG_grad x).gradient
  have hG_hess : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin K))),
      HasFDerivAt (gradient G)
        (hpgHessian s lam a rho b w x -
          hpgMinCurv s lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) x := by
    intro x _
    rw [hG_eq]
    have hF_hess : HasFDerivAt (hpgGradient s lam a rho b w) (hpgHessian s lam a rho b w x) x := by
      have h := hasFDerivAt_gradient_hpgGenerator s lam a rho b hrho w x
      rwa [gradient_hpgGenerator] at h
    exact hF_hess.sub ((hasFDerivAt_id x).const_smul (hpgMinCurv s lam))
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ (hG_grad x).differentiableAt) hG_hess fun x _ v ↦ ?_
  rw [real_inner_comm]
  change 0 ≤ ⟪v, hpgHessian s lam a rho b w x v - hpgMinCurv s lam • v⟫_ℝ
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (hpgHessian_inner_bounds hs ha w x v).1

/-- Convexity of `hpgGenerator` on `univ` when `0 < s`, `0 ≤ lam`, `∀ r, 0 ≤ a r`, and
`∀ r, rho r ≠ 0`. -/
theorem convexOn_hpgGenerator {K R : ℕ} {s lam : ℝ} (hs : 0 < s) (hlam : 0 ≤ lam)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, rho r ≠ 0)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    ConvexOn ℝ univ (hpgGenerator s lam a rho b w) := by
  have hstrong := strongConvexOn_hpgGenerator (lam := lam) hs ha hrho w (b := b)
  exact hstrong.convexOn fun r ↦ mul_nonneg (div_nonneg (mul_nonneg hs.le hlam) (by norm_num))
    (sq_nonneg r)

/-- Strict propriety of the HPG loss `hpgLoss` on `probSimplex K`. -/
theorem isStrictlyProperScore_hpgLoss {K R : ℕ} {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    IsStrictlyProperScore K (hpgLoss s lam a rho b w) := by
  have hstrong := strongConvexOn_hpgGenerator (lam := lam) hs ha (fun r ↦ (hrho r).ne') w (b := b)
  have hm_pos : 0 < hpgMinCurv s lam := mul_pos hs hlam
  have hstrict : StrictConvexOn ℝ univ (hpgGenerator s lam a rho b w) :=
    hstrong.strictConvexOn hm_pos
  have hdiff : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin K))),
      DifferentiableAt ℝ (hpgGenerator s lam a rho b w) x :=
    fun x _ ↦ (hasGradientAt_hpgGenerator s lam a rho b w x).differentiableAt
  exact isStrictlyProperScore_of_strictConvexOn (subset_univ _) hstrict hdiff

/-- Two-sided quadratic Bregman regret sandwich on `probSimplex K` for `hpgGenerator`. -/
theorem bregmanDivergence_hpgGenerator_sandwich {K R : ℕ} {s lam : ℝ} (hs : 0 < s)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K))
    {η p : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K) (hp : p ∈ probSimplex K) :
    hpgMinCurv s lam / 2 * ‖η - p‖ ^ 2 ≤
        bregmanDivergence (hpgGenerator s lam a rho b w) η p ∧
      bregmanDivergence (hpgGenerator s lam a rho b w) η p ≤
        hpgMaxCurv s lam a w / 2 * ‖η - p‖ ^ 2 := by
  have hrho_ne : ∀ r : Fin R, rho r ≠ 0 := fun r ↦ (hrho r).ne'
  refine bregmanDivergence_sandwich_of_hessian_bounds isOpen_univ convex_univ (subset_univ _)
    (contDiff_hpgGenerator s lam a rho b w).contDiffOn
    (fun z _ v ↦ ?_) (fun z _ v ↦ ?_) hη hp
  · rw [fderiv_gradient_hpgGenerator s lam a rho b hrho_ne w z]
    exact (hpgHessian_inner_bounds hs ha w z v).1
  · rw [fderiv_gradient_hpgGenerator s lam a rho b hrho_ne w z]
    exact (hpgHessian_inner_bounds hs ha w z v).2

/-- Range bound `0 ≤ ℓ_H(p, y) ≤ M` for the HPG loss on `probSimplex K`. -/
theorem hpgLoss_bounds {K R : ℕ} {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K))
    {p : EuclideanSpace ℝ (Fin K)} (hp : p ∈ probSimplex K) (y : Fin K) :
    0 ≤ hpgLoss s lam a rho b w p y ∧ hpgLoss s lam a rho b w p y ≤ hpgMaxCurv s lam a w := by
  obtain ⟨hlow, hupp⟩ := bregmanDivergence_hpgGenerator_sandwich hs ha hrho w
    (single_mem_probSimplex y) hp
  rw [← bregmanScore_def, ← hpgLoss_def] at hlow hupp
  refine ⟨?_, ?_⟩
  · have hm_nn : 0 ≤ hpgMinCurv s lam / 2 := by
      rw [hpgMinCurv_def]
      positivity
    exact le_trans (mul_nonneg hm_nn (sq_nonneg _)) hlow
  · have hM_nn : 0 ≤ hpgMaxCurv s lam a w := by
      rw [hpgMaxCurv_def]
      have hsum_nn : 0 ≤ ∑ r : Fin R, a r * ‖w r‖ ^ 2 :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha r) (sq_nonneg _)
      nlinarith [hs.le, hlam.le]
    have hchord : ‖EuclideanSpace.single y (1 : ℝ) - p‖ ^ 2 ≤ 2 :=
      norm_sub_sq_le_two_of_mem_probSimplex (single_mem_probSimplex y) hp
    calc
      hpgLoss s lam a rho b w p y
        ≤ hpgMaxCurv s lam a w / 2 * ‖EuclideanSpace.single y 1 - p‖ ^ 2 := hupp
      _ ≤ hpgMaxCurv s lam a w / 2 * 2 :=
        mul_le_mul_of_nonneg_left hchord (div_nonneg hM_nn (by norm_num))
      _ = hpgMaxCurv s lam a w := by ring

/-- Temperature-scaled logit gradient norm bound `‖∇_z ℓ_H(softmax(z / T), y)‖ ≤ M / (√2 T)`. -/
theorem norm_gradient_hpgLoss_softmax_div_le {K R : ℕ} [NeZero K] {s lam : ℝ} (hs : 0 < s)
    (hlam : 0 < lam) {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r)
    (hrho : ∀ r : Fin R, 0 < rho r) (w : Fin R → EuclideanSpace ℝ (Fin K))
    {T : ℝ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    ‖gradient (fun u ↦ hpgLoss s lam a rho b w (softmaxVec (T⁻¹ • u)) y) z‖ ≤
      hpgMaxCurv s lam a w / (Real.sqrt 2 * T) := by
  have hrho_ne : ∀ r : Fin R, rho r ≠ 0 := fun r ↦ (hrho r).ne'
  have hconv := convexOn_hpgGenerator hs hlam.le ha hrho_ne w (b := b)
  have hF : ContDiffAt ℝ 2 (hpgGenerator s lam a rho b w) (softmaxVec (T⁻¹ • z)) :=
    (contDiff_hpgGenerator s lam a rho b w).contDiffAt
  have hM_nn : 0 ≤ hpgMaxCurv s lam a w := by
    rw [hpgMaxCurv_def]
    have hsum_nn : 0 ≤ ∑ r : Fin R, a r * ‖w r‖ ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha r) (sq_nonneg _)
    nlinarith [hs.le, hlam.le]
  refine norm_gradient_bregmanScore_softmax_div_le hT z isOpen_univ (mem_univ _) hconv hF hM_nn
    (fun v ↦ ?_) y
  rw [fderiv_gradient_hpgGenerator s lam a rho b hrho_ne w (softmaxVec (T⁻¹ • z))]
  exact (hpgHessian_inner_bounds hs ha w (softmaxVec (T⁻¹ • z)) v).2

private lemma opNorm_inner_smulRight_self_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    ‖(innerSL ℝ u).smulRight u‖ ≤ ‖u‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖u‖) fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
  have hcs : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  calc
    |⟪u, v⟫_ℝ| * ‖u‖ ≤ (‖u‖ * ‖v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hcs (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖v‖ := by ring

/-- Global operator-norm Lipschitz bound for `hpgHessian`:
`‖H_{F_H}(p) - H_{F_H}(q)‖ ≤ L_H ‖p - q‖`. -/
theorem norm_hpgHessian_sub_le {K R : ℕ} {s lam : ℝ} (hs : 0 < s)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p q : EuclideanSpace ℝ (Fin K)) :
    ‖hpgHessian s lam a rho b w p - hpgHessian s lam a rho b w q‖ ≤
      hpgHessianLipConst s a rho w * ‖p - q‖ := by
  let E := EuclideanSpace ℝ (Fin K)
  let g : ℝ → ℝ := fun t ↦ (Real.cosh t)⁻¹ ^ 2
  let φ : Fin R → E → ℝ := fun r x ↦ (⟪w r, x⟫_ℝ - b r) / rho r
  have hdiff : hpgHessian s lam a rho b w p - hpgHessian s lam a rho b w q =
      s • ∑ r : Fin R, (a r * (g (φ r p) - g (φ r q))) •
        (innerSL ℝ (w r)).smulRight (w r) := by
    ext1 v
    simp only [sub_apply, hpgHessian_apply, smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [← smul_sub]
    congr 1
    have hadd_sub :
        (lam • v + ∑ r : Fin R, (a r * g (φ r p) * ⟪w r, v⟫_ℝ) • w r) -
          (lam • v + ∑ r : Fin R, (a r * g (φ r q) * ⟪w r, v⟫_ℝ) • w r) =
        ∑ r : Fin R, ((a r * g (φ r p) * ⟪w r, v⟫_ℝ) • w r -
          (a r * g (φ r q) * ⟪w r, v⟫_ℝ) • w r) := by
      rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
    rw [hadd_sub]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sub_smul, smul_smul]
    congr 1
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg hs.le, hpgHessianLipConst_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha r)]
  have hg_lip : |g (φ r p) - g (φ r q)| ≤
      (4 / (3 * Real.sqrt 3)) * |φ r p - φ r q| :=
    abs_sech_sq_sub_le (φ r p) (φ r q)
  have hφ_lip : |φ r p - φ r q| ≤ (‖w r‖ / rho r) * ‖p - q‖ := by
    have hsub : φ r p - φ r q = ⟪w r, p - q⟫_ℝ / rho r := by
      simp only [φ]
      rw [inner_sub_right]
      ring
    rw [hsub, abs_div, abs_of_pos (hrho r)]
    have hcs : |⟪w r, p - q⟫_ℝ| ≤ ‖w r‖ * ‖p - q‖ := abs_real_inner_le_norm (w r) (p - q)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcs (hrho r).le
  have hop_le : ‖(innerSL ℝ (w r)).smulRight (w r)‖ ≤ ‖w r‖ ^ 2 :=
    opNorm_inner_smulRight_self_le (w r)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hconst_nn : 0 ≤ 4 / (3 * Real.sqrt 3) :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) hsqrt3_pos.le)
  have hr_nn : 0 ≤ a r * ((4 / (3 * Real.sqrt 3)) * ((‖w r‖ / rho r) * ‖p - q‖)) :=
    mul_nonneg (ha r) (mul_nonneg hconst_nn (mul_nonneg (div_nonneg (norm_nonneg _)
      (hrho r).le) (norm_nonneg _)))
  calc
    a r * |g (φ r p) - g (φ r q)| * ‖(innerSL ℝ (w r)).smulRight (w r)‖
      ≤ a r * ((4 / (3 * Real.sqrt 3)) * ((‖w r‖ / rho r) * ‖p - q‖)) * ‖w r‖ ^ 2 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (hg_lip.trans (mul_le_mul_of_nonneg_left hφ_lip hconst_nn)) (ha r))
          hop_le (norm_nonneg _) hr_nn
    _ = 4 * a r / (3 * Real.sqrt 3 * rho r) * ‖w r‖ ^ 3 * ‖p - q‖ := by
        ring

/-- Global Hessian Lipschitz continuity `‖fderiv ℝ (gradient F_H) p - fderiv ℝ (gradient F_H) q‖
≤ L_H ‖p - q‖` for the HPG generator. -/
theorem lipschitz_fderiv_gradient_hpgGenerator {K R : ℕ} {s lam : ℝ} (hs : 0 < s)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (p q : EuclideanSpace ℝ (Fin K)) :
    ‖fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) p -
      fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) q‖ ≤
      hpgHessianLipConst s a rho w * ‖p - q‖ := by
  have hrho_ne : ∀ r : Fin R, rho r ≠ 0 := fun r ↦ (hrho r).ne'
  rw [fderiv_gradient_hpgGenerator s lam a rho b hrho_ne w p,
    fderiv_gradient_hpgGenerator s lam a rho b hrho_ne w q]
  exact norm_hpgHessian_sub_le hs ha hrho w p q

/-- **HPG curvature, strict propriety, regret, range, logit gradient, and Hessian Lipschitzness**:
for `K ≥ 1` (`[NeZero K]`), `s > 0`, `λ > 0`, `a_r ≥ 0`, and `ρ_r > 0`:
1. `m ‖v‖² ≤ ⟪v, H_{F_H}(p) v⟫ ≤ M ‖v‖²` for all `p, v`;
2. `hpgLoss` is strictly proper on `probSimplex K`;
3. `(m / 2) ‖η - p‖² ≤ D_{F_H}(η, p) ≤ (M / 2) ‖η - p‖²` for all `η, p ∈ probSimplex K`;
4. `0 ≤ hpgLoss s lam a rho b w p y ≤ M` for all `p ∈ probSimplex K` and `y : Fin K`;
5. `‖∇_z hpgLoss s lam a rho b w (softmax(z / T), y)‖ ≤ M / (√2 T)` for `T > 0`;
6. `‖fderiv ℝ (gradient F_H) p - fderiv ℝ (gradient F_H) q‖ ≤ L_H ‖p - q‖` for all `p, q`. -/
theorem hpg_properties {K R : ℕ} [NeZero K] {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) :
    (∀ p v : EuclideanSpace ℝ (Fin K),
      hpgMinCurv s lam * ‖v‖ ^ 2 ≤ ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ ∧
        ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ ≤ hpgMaxCurv s lam a w * ‖v‖ ^ 2) ∧
    IsStrictlyProperScore K (hpgLoss s lam a rho b w) ∧
    (∀ ⦃η p : EuclideanSpace ℝ (Fin K)⦄, η ∈ probSimplex K → p ∈ probSimplex K →
      hpgMinCurv s lam / 2 * ‖η - p‖ ^ 2 ≤
          bregmanDivergence (hpgGenerator s lam a rho b w) η p ∧
        bregmanDivergence (hpgGenerator s lam a rho b w) η p ≤
          hpgMaxCurv s lam a w / 2 * ‖η - p‖ ^ 2) ∧
    (∀ ⦃p : EuclideanSpace ℝ (Fin K)⦄, p ∈ probSimplex K → ∀ y : Fin K,
      0 ≤ hpgLoss s lam a rho b w p y ∧
        hpgLoss s lam a rho b w p y ≤ hpgMaxCurv s lam a w) ∧
    (∀ ⦃T : ℝ⦄, 0 < T → ∀ (z : EuclideanSpace ℝ (Fin K)) (y : Fin K),
      ‖gradient (fun u ↦ hpgLoss s lam a rho b w (softmaxVec (T⁻¹ • u)) y) z‖ ≤
        hpgMaxCurv s lam a w / (Real.sqrt 2 * T)) ∧
    (∀ p q : EuclideanSpace ℝ (Fin K),
      ‖fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) p -
        fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) q‖ ≤
        hpgHessianLipConst s a rho w * ‖p - q‖) :=
  ⟨fun p v ↦ hpgHessian_inner_bounds hs ha w p v,
   isStrictlyProperScore_hpgLoss hs hlam ha hrho w,
   fun {_ _} hη hp ↦ bregmanDivergence_hpgGenerator_sandwich hs ha hrho w hη hp,
   fun {_} hp y ↦ hpgLoss_bounds hs hlam ha hrho w hp y,
   fun {_} hT z y ↦ norm_gradient_hpgLoss_softmax_div_le hs hlam ha hrho w hT z y,
   fun p q ↦ lipschitz_fderiv_gradient_hpgGenerator hs ha hrho w p q⟩

/-- Ridge-norm-independent corollary of `hpg_properties` under the unit-ridge and minimum-scale
constraints `‖w_r‖ ≤ 1` and `ρ_r ≥ ρ_min > 0`, bounding `M` by `s * (λ + ∑ r, a_r)` and `L_H` by
`(4 s / (3 √3 ρ_min)) * ∑ r, a_r`. -/
theorem hpg_properties_unit_ridges {K R : ℕ} [NeZero K] {s lam rho_min : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hrho_min_pos : 0 < rho_min)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r)
    (hrho_min : ∀ r : Fin R, rho_min ≤ rho r)
    {w : Fin R → EuclideanSpace ℝ (Fin K)} (hw : ∀ r : Fin R, ‖w r‖ ≤ 1) :
    (∀ p v : EuclideanSpace ℝ (Fin K),
      hpgMinCurv s lam * ‖v‖ ^ 2 ≤ ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ ∧
        ⟪v, hpgHessian s lam a rho b w p v⟫_ℝ ≤ (s * (lam + ∑ r : Fin R, a r)) * ‖v‖ ^ 2) ∧
    IsStrictlyProperScore K (hpgLoss s lam a rho b w) ∧
    (∀ ⦃η p : EuclideanSpace ℝ (Fin K)⦄, η ∈ probSimplex K → p ∈ probSimplex K →
      hpgMinCurv s lam / 2 * ‖η - p‖ ^ 2 ≤
          bregmanDivergence (hpgGenerator s lam a rho b w) η p ∧
        bregmanDivergence (hpgGenerator s lam a rho b w) η p ≤
          (s * (lam + ∑ r : Fin R, a r)) / 2 * ‖η - p‖ ^ 2) ∧
    (∀ ⦃p : EuclideanSpace ℝ (Fin K)⦄, p ∈ probSimplex K → ∀ y : Fin K,
      0 ≤ hpgLoss s lam a rho b w p y ∧
        hpgLoss s lam a rho b w p y ≤ s * (lam + ∑ r : Fin R, a r)) ∧
    (∀ ⦃T : ℝ⦄, 0 < T → ∀ (z : EuclideanSpace ℝ (Fin K)) (y : Fin K),
      ‖gradient (fun u ↦ hpgLoss s lam a rho b w (softmaxVec (T⁻¹ • u)) y) z‖ ≤
        (s * (lam + ∑ r : Fin R, a r)) / (Real.sqrt 2 * T)) ∧
    (∀ p q : EuclideanSpace ℝ (Fin K),
      ‖fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) p -
        fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) q‖ ≤
        ((4 * s / (3 * Real.sqrt 3 * rho_min)) * ∑ r : Fin R, a r) * ‖p - q‖) := by
  have hrho : ∀ r : Fin R, 0 < rho r := fun r ↦ hrho_min_pos.trans_le (hrho_min r)
  obtain ⟨hcurv, hproper, hregret, hrange, hgrad, hlip⟩ :=
    hpg_properties hs hlam ha hrho w (b := b)
  have hM_le : hpgMaxCurv s lam a w ≤ s * (lam + ∑ r : Fin R, a r) := by
    rw [hpgMaxCurv_def]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ ?_) lam
    have hw_sq : ‖w r‖ ^ 2 ≤ 1 := by
      have hn := norm_nonneg (w r)
      nlinarith [hw r]
    calc
      a r * ‖w r‖ ^ 2 ≤ a r * 1 := mul_le_mul_of_nonneg_left hw_sq (ha r)
      _ = a r := mul_one _
  have hL_le : hpgHessianLipConst s a rho w ≤
      (4 * s / (3 * Real.sqrt 3 * rho_min)) * ∑ r : Fin R, a r := by
    rw [hpgHessianLipConst_def, mul_comm s _, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hw_cube : ‖w r‖ ^ 3 ≤ 1 := by
      have hn := norm_nonneg (w r)
      have hw_sq : ‖w r‖ ^ 2 ≤ 1 := by nlinarith [hw r]
      nlinarith [hw r]
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hden_pos : 0 < 3 * Real.sqrt 3 * rho_min := by positivity
    have hden_le : 3 * Real.sqrt 3 * rho_min ≤ 3 * Real.sqrt 3 * rho r := by
      gcongr
      exact hrho_min r
    have hfrac_le : 4 * a r / (3 * Real.sqrt 3 * rho r) ≤
        4 * a r / (3 * Real.sqrt 3 * rho_min) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (ha r)) hden_pos hden_le
    have hr_nn : 0 ≤ 4 * a r / (3 * Real.sqrt 3 * rho r) :=
      div_nonneg (mul_nonneg (by norm_num) (ha r))
        (mul_nonneg (mul_nonneg (by norm_num) hsqrt3_pos.le) (hrho r).le)
    calc
      4 * a r / (3 * Real.sqrt 3 * rho r) * ‖w r‖ ^ 3 * s
        ≤ 4 * a r / (3 * Real.sqrt 3 * rho r) * 1 * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_cube hr_nn) hs.le
      _ = 4 * a r / (3 * Real.sqrt 3 * rho r) * s := by ring
      _ ≤ 4 * a r / (3 * Real.sqrt 3 * rho_min) * s :=
          mul_le_mul_of_nonneg_right hfrac_le hs.le
      _ = 4 * s / (3 * Real.sqrt 3 * rho_min) * a r := by ring
  refine ⟨fun p v ↦ ⟨(hcurv p v).1, (hcurv p v).2.trans (mul_le_mul_of_nonneg_right hM_le
    (sq_nonneg ‖v‖))⟩, hproper, fun {_ _} hη hp ↦ ⟨(hregret hη hp).1, (hregret hη hp).2.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_le (by norm_num))
      (sq_nonneg ‖_ - _‖))⟩,
    fun {_} hp y ↦ ⟨(hrange hp y).1, (hrange hp y).2.trans hM_le⟩,
    fun {_} hT z y ↦ (hgrad hT z y).trans (div_le_div_of_nonneg_right hM_le (by positivity)),
    fun p q ↦ (hlip p q).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg (p - q)))⟩

/-! ### Concrete `K = 3, R = 2` non-degenerate HPG witness -/

/-- Orthogonal ridge directions `w 0 = e_0` and `w 1 = e_1` in `EuclideanSpace ℝ (Fin 3)` for a
concrete `K = 3, R = 2` HPG instance. -/
noncomputable def hpgWitnessW : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun r ↦ if r = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    else EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- Offset parameters `b = (0, 1 / 2)` for the concrete `K = 3, R = 2` HPG instance. -/
noncomputable def hpgWitnessB : Fin 2 → ℝ :=
  fun r ↦ if r = 0 then 0 else 1 / 2

/-- The two ridge vectors `hpgWitnessW 0` and `hpgWitnessW 1` are non-parallel (linearly
independent) and have unit Euclidean norm. -/
theorem hpgWitness_nonparallel :
    (∀ c : ℝ, hpgWitnessW 0 ≠ c • hpgWitnessW 1) ∧
      (∀ c : ℝ, hpgWitnessW 1 ≠ c • hpgWitnessW 0) ∧
      ‖hpgWitnessW 0‖ = 1 ∧ ‖hpgWitnessW 1‖ = 1 := by
  have hw0 : hpgWitnessW 0 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
  have hw1 : hpgWitnessW 1 = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp [hpgWitnessW]
  refine ⟨fun c h ↦ ?_, fun c h ↦ ?_, ?_, ?_⟩
  · have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp [hw0, hw1] at h0
  · have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
    simp [hw0, hw1] at h1
  · rw [hw0, PiLp.norm_single, norm_one]
  · rw [hw1, PiLp.norm_single, norm_one]

/-- Verification of the HPG curvature, strict propriety, regret, range, logit gradient, and
Hessian Lipschitzness guarantees on the concrete `K = 3, R = 2` HPG instance with `s = 1`, `λ = 1`,
`a = (1, 1)`, `ρ = (1, 1)`, `b = (0, 1 / 2)`, and non-parallel ridge vectors `hpgWitnessW`,
yielding explicit curvature envelope `[1, 3]` and Hessian Lipschitz constant `8 / (3 √3)`. -/
theorem hpgWitness_properties :
    (∀ p v : EuclideanSpace ℝ (Fin 3),
      ‖v‖ ^ 2 ≤
          ⟪v, hpgHessian 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW p v⟫_ℝ ∧
        ⟪v, hpgHessian 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW p v⟫_ℝ ≤
          3 * ‖v‖ ^ 2) ∧
    IsStrictlyProperScore 3
      (hpgLoss 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW) ∧
    (∀ ⦃η p : EuclideanSpace ℝ (Fin 3)⦄, η ∈ probSimplex 3 → p ∈ probSimplex 3 →
      (1 / 2 : ℝ) * ‖η - p‖ ^ 2 ≤
          bregmanDivergence
            (hpgGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW) η p ∧
        bregmanDivergence
            (hpgGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW) η p ≤
          (3 / 2 : ℝ) * ‖η - p‖ ^ 2) ∧
    (∀ ⦃p : EuclideanSpace ℝ (Fin 3)⦄, p ∈ probSimplex 3 → ∀ y : Fin 3,
      0 ≤ hpgLoss 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW p y ∧
        hpgLoss 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW p y ≤ 3) ∧
    (∀ ⦃T : ℝ⦄, 0 < T → ∀ (z : EuclideanSpace ℝ (Fin 3)) (y : Fin 3),
      ‖gradient (fun u ↦ hpgLoss 1 1 (fun _ ↦ 1) (fun _ ↦ 1)
        hpgWitnessB hpgWitnessW (softmaxVec (T⁻¹ • u)) y) z‖ ≤ 3 / (Real.sqrt 2 * T)) ∧
    (∀ p q : EuclideanSpace ℝ (Fin 3),
      ‖fderiv ℝ (gradient
          (hpgGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW)) p -
        fderiv ℝ (gradient
          (hpgGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW)) q‖ ≤
        (8 / (3 * Real.sqrt 3)) * ‖p - q‖) := by
  obtain ⟨_, _, hw0_norm, hw1_norm⟩ := hpgWitness_nonparallel
  have hm_eq : hpgMinCurv 1 1 = 1 := by norm_num [hpgMinCurv]
  have hM_eq : hpgMaxCurv 1 1 (fun _ : Fin 2 ↦ 1) hpgWitnessW = 3 := by
    rw [hpgMaxCurv_def, Fin.sum_univ_two, hw0_norm, hw1_norm]
    norm_num
  have hL_eq :
      hpgHessianLipConst 1 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) hpgWitnessW =
        8 / (3 * Real.sqrt 3) := by
    rw [hpgHessianLipConst_def, Fin.sum_univ_two, hw0_norm, hw1_norm]
    ring
  have hprop := hpg_properties (K := 3) (R := 2) zero_lt_one zero_lt_one
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) hpgWitnessW (b := hpgWitnessB)
  rw [hm_eq, hM_eq, hL_eq] at hprop
  simpa only [one_mul] using hprop

/-- Concrete strict-propriety separation on `probSimplex 3` for the `K = 3, R = 2` HPG instance:
truthful reporting `η = uniformDist 3` achieves strictly smaller conditional risk than reporting
the vertex distribution `e_0`. -/
theorem hpgWitness_strictPropriety_separation :
    let F := hpgGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW
    let η := uniformDist 3
    let p := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    η ∈ probSimplex 3 ∧ p ∈ probSimplex 3 ∧ p ≠ η ∧
      conditionalRisk F η η < conditionalRisk F η p := by
  have hη : uniformDist 3 ∈ probSimplex 3 := uniformDist_mem_probSimplex 3
  have hp : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ probSimplex 3 :=
    single_mem_probSimplex 0
  have hp_ne : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ uniformDist 3 := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp only [PiLp.single_apply, ↓reduceIte, uniformDist_apply] at h0
    norm_num at h0
  refine ⟨hη, hp, hp_ne, ?_⟩
  exact hpgWitness_properties.2.1 hη hp hp_ne

end Papers.arxiv_2606_29471
