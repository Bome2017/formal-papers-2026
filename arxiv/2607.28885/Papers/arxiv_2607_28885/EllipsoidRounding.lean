module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.HalfspacePruner
public import CslibFrontier.Algorithms.Ellipsoid.Basic

import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-!
# Symmetric Two-Sided Cut Ellipsoid Rounding and Ellipsoid-Pair Testing

This module implements Stage 2 (constructive `2√d`-rounding of Macbeath regions `M^1_{K'}(x)`) and
the `Cslib.Algorithms.Ellipsoid`-backed ellipsoid-pair intersection test used in Stage 3 of
Lemma 4.5 (`apm-construction.lem`) and Theorem 1.1 (`main.thm`) of Abdelkader and Mount,
*"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`).

## Main definitions

* `Papers.arxiv_2607_28885.symCutMatrix`
* `Papers.arxiv_2607_28885.roundMacbeath`
* `Papers.arxiv_2607_28885.posDefEquiv`
* `Papers.arxiv_2607_28885.ellipsoidInterSep`
* `Papers.arxiv_2607_28885.ellipsoidsIntersectTest`

## Main results

* `Papers.arxiv_2607_28885.posDef_symCutMatrix`
* `Papers.arxiv_2607_28885.det_symCutMatrix_le`
* `Papers.arxiv_2607_28885.roundMacbeath_spec`
* `Papers.arxiv_2607_28885.isStrongSeparationOracle_ellipsoidInterSep`
* `Papers.arxiv_2607_28885.ellipsoidsIntersectTest_sound`
* `Papers.arxiv_2607_28885.ellipsoidsIntersectTest_complete`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology Matrix MeasureTheory
open scoped Pointwise ENNReal

/-! ### Positive-Definite Matrix Quadratic-Form and Spectral-Equivalence Bridge -/

private theorem dotProduct_mulVec_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa [star_trivial] using hA.dotProduct_mulVec_pos hx

private theorem isSymm_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.1.eq]

theorem posDef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · simp only [Matrix.smul_mulVec, dotProduct_smul, star_trivial, smul_eq_mul]
    exact mul_pos hc (dotProduct_mulVec_pos_of_posDef hA hx)

private theorem posDef_one_real (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  simpa using Matrix.PosDef.sq_smul_one (ι := Fin d) (r := 1) one_ne_zero

private theorem dotProduct_mulVec_nonneg_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : Fin d → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (dotProduct_mulVec_pos_of_posDef hA hx).le

/-- Cauchy–Schwarz for a real positive-definite matrix `A`:
`(u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v))`. -/
private theorem sq_dotProduct_mulVec_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (u v : Fin d → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  have hsym : Aᵀ = A := isSymm_of_posDef hA
  have hquad : ∀ t : ℝ, 0 ≤ (u + t • v) ⬝ᵥ (A *ᵥ (u + t • v)) := fun t =>
    dotProduct_mulVec_nonneg_of_posDef hA (u + t • v)
  have hcomm : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  have hexpand : ∀ t : ℝ,
      (u + t • v) ⬝ᵥ (A *ᵥ (u + t • v)) =
        (v ⬝ᵥ (A *ᵥ v)) * t ^ 2 + 2 * (u ⬝ᵥ (A *ᵥ v)) * t + (u ⬝ᵥ (A *ᵥ u)) := fun t => by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hcomm]
    simp only [smul_eq_mul]
    ring
  by_cases hv : v ⬝ᵥ (A *ᵥ v) = 0
  · have hv0 : v = 0 := by
      by_contra hne
      exact (dotProduct_mulVec_pos_of_posDef hA hne).ne' hv
    simp [hv0]
  · have hv_pos : 0 < v ⬝ᵥ (A *ᵥ v) :=
      lt_of_le_of_ne (dotProduct_mulVec_nonneg_of_posDef hA v) (Ne.symm hv)
    have hmin := hquad (-(u ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ (A *ᵥ v)))
    rw [hexpand] at hmin
    have hmul := mul_nonneg hmin hv_pos.le
    have halg :
        ((v ⬝ᵥ (A *ᵥ v)) * (-(u ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ (A *ᵥ v))) ^ 2 +
            2 * (u ⬝ᵥ (A *ᵥ v)) * (-(u ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ (A *ᵥ v))) +
            (u ⬝ᵥ (A *ᵥ u))) * (v ⬝ᵥ (A *ᵥ v)) =
          (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 := by
      field_simp [hv_pos.ne']; ring
    linarith

/-- Spectral square-root `ContinuousLinearEquiv` associated with a real positive-definite matrix
`A : Matrix (Fin d) (Fin d) ℝ`, mapping the unit ball `closedBall 0 1` onto `ellipsoid A 0`. -/
noncomputable def posDefEquiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let b := hA.1.eigenvectorBasis
  let μ := hA.1.eigenvalues
  let toLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun u => ∑ i : Fin d, (Real.sqrt (μ i) * inner ℝ (b i) u) • b i
      map_add' := fun u v => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun i _ => by congr 1; ring }
  let invLin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => ∑ i : Fin d, ((Real.sqrt (μ i))⁻¹ * inner ℝ (b i) v) • b i
      map_add' := fun u v => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun i _ => by congr 1; ring }
  let linEquiv : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofLinearMap toLin invLin
      (by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin, LinearMap.coe_mk,
          AddHom.coe_mk]
        have hinner (i : Fin d) :
            inner ℝ (b i) (∑ j : Fin d, ((Real.sqrt (μ j))⁻¹ * inner ℝ (b j) v) • b j) =
              (Real.sqrt (μ i))⁻¹ * inner ℝ (b i) v := by
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
              mul_one]
          · intro j _ hji
            rw [real_inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hterm (i : Fin d) :
            (Real.sqrt (μ i) *
              inner ℝ (b i) (∑ j : Fin d, ((Real.sqrt (μ j))⁻¹ * inner ℝ (b j) v) • b j)) • b i =
              (inner ℝ (b i) v) • b i := by
          rw [hinner i, ← mul_assoc,
            mul_inv_cancel₀ (Real.sqrt_pos.2 (hA.eigenvalues_pos i)).ne', one_mul]
        simp_rw [hterm]
        exact b.sum_repr' v)
      (by
        apply LinearMap.ext
        intro u
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin, LinearMap.coe_mk,
          AddHom.coe_mk]
        have hinner (i : Fin d) :
            inner ℝ (b i) (∑ j : Fin d, (Real.sqrt (μ j) * inner ℝ (b j) u) • b j) =
              Real.sqrt (μ i) * inner ℝ (b i) u := by
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
              mul_one]
          · intro j _ hji
            rw [real_inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hterm (i : Fin d) :
            ((Real.sqrt (μ i))⁻¹ *
              inner ℝ (b i) (∑ j : Fin d, (Real.sqrt (μ j) * inner ℝ (b j) u) • b j)) • b i =
              (inner ℝ (b i) u) • b i := by
          rw [hinner i, ← mul_assoc,
            inv_mul_cancel₀ (Real.sqrt_pos.2 (hA.eigenvalues_pos i)).ne', one_mul]
        simp_rw [hterm]
        exact b.sum_repr' u)
  linEquiv.toContinuousLinearEquiv

/-- The squared norm `‖(posDefEquiv hA).symm v‖ ^ 2` equals the inverse quadratic form
`v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp)`. -/
theorem posDefEquiv_norm_symm_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(posDefEquiv hA).symm v‖ ^ 2 = v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp) := by
  set b := hA.1.eigenvectorBasis
  set μ := hA.1.eigenvalues
  have hdet_ne : A.det ≠ 0 := hA.det_pos.ne'
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet_ne)
  have hinv_eig (i : Fin d) : A⁻¹ *ᵥ (b i).ofLp = (μ i)⁻¹ • (b i).ofLp := by
    have heig : A *ᵥ (b i).ofLp = μ i • (b i).ofLp := hA.1.mulVec_eigenvectorBasis i
    have h1 := congrArg (fun w => A⁻¹ *ᵥ w) heig
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun w => (μ i)⁻¹ • w) h1
    rw [smul_smul, inv_mul_cancel₀ (hA.eigenvalues_pos i).ne', one_smul] at h2
    exact h2.symm
  have hsymm_eq : (posDefEquiv hA).symm v =
      ∑ i : Fin d, ((Real.sqrt (μ i))⁻¹ * inner ℝ (b i) v) • b i := rfl
  have hlhs : ‖(posDefEquiv hA).symm v‖ ^ 2 = ∑ i : Fin d, (μ i)⁻¹ * (inner ℝ (b i) v) ^ 2 := by
    rw [hsymm_eq, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]
      have hsq : (Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i))⁻¹ = (μ i)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
      calc (Real.sqrt (μ i))⁻¹ * inner ℝ (b i) v * ((Real.sqrt (μ i))⁻¹ * inner ℝ (b i) v)
          = ((Real.sqrt (μ i))⁻¹ * (Real.sqrt (μ i))⁻¹) * (inner ℝ (b i) v) ^ 2 := by ring
        _ = (μ i)⁻¹ * (inner ℝ (b i) v) ^ 2 := by rw [hsq]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 (Ne.symm hji),
        mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hv_exp : v = ∑ i : Fin d, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
  have hAv : A⁻¹ *ᵥ v.ofLp = ∑ i : Fin d, ((μ i)⁻¹ * inner ℝ (b i) v) • (b i).ofLp := by
    conv_lhs => rw [hv_exp]
    have hof : (∑ i : Fin d, inner ℝ (b i) v • b i).ofLp =
        ∑ i : Fin d, inner ℝ (b i) v • (b i).ofLp := by
      ext k; simp
    rw [hof, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hinv_eig i, smul_smul, mul_comm]
  have hinner_dot (x y : EuclideanSpace ℝ (Fin d)) : x.ofLp ⬝ᵥ y.ofLp = inner ℝ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [star_trivial]
  have hrhs : v.ofLp ⬝ᵥ (A⁻¹ *ᵥ v.ofLp) = ∑ i : Fin d, (μ i)⁻¹ * (inner ℝ (b i) v) ^ 2 := by
    rw [hAv, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, hinner_dot v (b i), real_inner_comm]
    simp only [smul_eq_mul]
    ring
  rw [hlhs, hrhs]

/-- Exact set identity between `(fun u => x + r • posDefEquiv hA u) '' B(0, 1)`
and `Matrix.ellipsoid ((r ^ 2) • A) x.ofLp` for `r > 0`. -/
theorem image_posDefEquiv_eq_ellipsoid {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (fun u => x + r • posDefEquiv hA u) '' Metric.closedBall 0 1 =
      WithLp.toLp 2 '' Matrix.ellipsoid ((r ^ 2) • A) x.ofLp := by
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  have hinv_smul : ((r ^ 2) • A)⁻¹ = (r ^ 2)⁻¹ • A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr2, one_smul,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne')]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(x + r • posDefEquiv hA u).ofLp, ?_, rfl⟩
    rw [Matrix.mem_ellipsoid, hinv_smul, Matrix.smul_mulVec, dotProduct_smul]
    have hdiff : (x + r • posDefEquiv hA u).ofLp - x.ofLp = (r • posDefEquiv hA u).ofLp := by
      ext k; simp
    rw [hdiff, ← posDefEquiv_norm_symm_sq hA (r • posDefEquiv hA u)]
    simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul,
      Real.norm_of_nonneg hr.le, mul_pow, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr2, one_mul]
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    nlinarith [norm_nonneg u]
  · rintro ⟨w, hw, rfl⟩
    rw [Matrix.mem_ellipsoid, hinv_smul, Matrix.smul_mulVec, dotProduct_smul] at hw
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w - x
    have hv_of : v.ofLp = w - x.ofLp := rfl
    rw [← hv_of, ← posDefEquiv_norm_symm_sq hA v] at hw
    simp only [smul_eq_mul] at hw
    refine ⟨r⁻¹ • (posDefEquiv hA).symm v, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      have hsq : (r⁻¹ * ‖(posDefEquiv hA).symm v‖) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, inv_pow, one_pow]; exact hw
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq zero_le_one] at hrt
    · change x + r • posDefEquiv hA (r⁻¹ • (posDefEquiv hA).symm v) = WithLp.toLp 2 w
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
      dsimp [v]; abel_nf

/-! ### Stage 2: Symmetric Two-Sided Cut Ellipsoid Update -/

/-- Exact symmetric two-sided cut matrix update on `A` along normal `a`:
`A' = (2d / (2d - 1)) • (A - (4d / ((6d - 1) * (a ⬝ᵥ A *ᵥ a))) • vecMulVec (A *ᵥ a) (A *ᵥ a))`.
Works uniformly for every dimension `d ≥ 1`. -/
noncomputable def symCutMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let q := a ⬝ᵥ (A *ᵥ a)
  let w := A *ᵥ a
  ((2 * (d : ℝ)) / (2 * (d : ℝ) - 1)) •
    (A - ((4 * (d : ℝ)) / ((6 * (d : ℝ) - 1) * q)) • Matrix.vecMulVec w w)

private theorem symCutMatrix_mul_inv_eq_one {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {a : Fin d → ℝ} (ha : a ≠ 0) :
    symCutMatrix A a *
        (((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) • A⁻¹ +
          (2 / (a ⬝ᵥ (A *ᵥ a))) • Matrix.vecMulVec a a) = 1 := by
  set q := a ⬝ᵥ (A *ᵥ a)
  set w := A *ᵥ a
  set c₁ := (2 * (d : ℝ)) / (2 * (d : ℝ) - 1)
  set α := (4 * (d : ℝ)) / (6 * (d : ℝ) - 1)
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d_ne : (2 * (d : ℝ)) ≠ 0 := by linarith
  have h2dm1_ne : (2 * (d : ℝ) - 1) ≠ 0 := by linarith
  have h6dm1_ne : (6 * (d : ℝ) - 1) ≠ 0 := by linarith
  have hq_pos : 0 < q := dotProduct_mulVec_pos_of_posDef hA ha
  have hsymAinv : A⁻¹ᵀ = A⁻¹ := isSymm_of_posDef hA.inv
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  have hmul1 : A * Matrix.vecMulVec a a = Matrix.vecMulVec w a := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, w, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hmul2 : Matrix.vecMulVec w w * A⁻¹ = Matrix.vecMulVec w a := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hstep : ∑ k : Fin d, w i * w k * A⁻¹ k j = w i * (A⁻¹ *ᵥ w) j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hT : A⁻¹ k j = A⁻¹ j k := by
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j k) hsymAinv
        simpa [Matrix.transpose_apply] using this
      rw [hT]; ring
    rw [hstep]
    have hinvw : A⁻¹ *ᵥ w = a := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
    rw [hinvw]
  have hmul3 : Matrix.vecMulVec w w * Matrix.vecMulVec a a = q • Matrix.vecMulVec w a := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, q,
      dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hrew : symCutMatrix A a = c₁ • (A - (α / q) • Matrix.vecMulVec w w) := by
    dsimp [symCutMatrix, c₁, α, q, w]
    rw [div_div]
  have hrewB :
      ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) • A⁻¹ + (2 / q) • Matrix.vecMulVec a a =
        c₁⁻¹ • A⁻¹ + (2 / q) • Matrix.vecMulVec a a := by
    dsimp [c₁]; rw [inv_div]
  rw [hrew, hrewB, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hAAinv, hmul1, hmul2, hmul3, smul_smul]
  have hcancel_c : c₁ * c₁⁻¹ = 1 := mul_inv_cancel₀ (div_ne_zero h2d_ne h2dm1_ne)
  have hzero_coeff :
      c₁ * (2 / q - c₁⁻¹ * (α / q) - (α / q) * ((2 / q) * q)) = 0 := by
    have hq2 : (2 / q) * q = 2 := div_mul_cancel₀ 2 hq_pos.ne'
    have hc1p2 : c₁⁻¹ + 2 = (6 * (d : ℝ) - 1) / (2 * (d : ℝ)) := by
      dsimp [c₁]
      rw [inv_div, eq_div_iff h2d_ne, add_mul, div_mul_cancel₀ _ h2d_ne]
      ring
    have hαc : α * (c₁⁻¹ + 2) = 2 := by
      rw [hc1p2]; dsimp [α]
      rw [div_mul_div_comm, mul_comm (4 * (d : ℝ)), mul_div_mul_left _ _ h6dm1_ne]
      have : 4 * (d : ℝ) = 2 * (2 * (d : ℝ)) := by ring
      rw [this, mul_div_cancel_right₀ 2 h2d_ne]
    have hsub0 : 2 / q - c₁⁻¹ * (α / q) - (α / q) * ((2 / q) * q) = 0 := by
      rw [hq2]
      have hfac : c₁⁻¹ * (α / q) + (α / q) * 2 = (α * (c₁⁻¹ + 2)) / q := by ring
      linarith [show (α * (c₁⁻¹ + 2)) / q = 2 / q by rw [hαc]]
    rw [hsub0, mul_zero]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  have hrew_ij :
      c₁ * ((c₁⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j -
          c₁⁻¹ * (α / q) * Matrix.vecMulVec w a i j) +
        (2 / q * Matrix.vecMulVec w a i j -
          2 / q * ((α / q) * q) * Matrix.vecMulVec w a i j)) =
      (c₁ * c₁⁻¹) * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        (c₁ * (2 / q - c₁⁻¹ * (α / q) - (α / q) * ((2 / q) * q))) *
          Matrix.vecMulVec w a i j := by ring
  rw [hrew_ij, hcancel_c, hzero_coeff]
  ring

/-- Explicit inverse of `symCutMatrix A a`:
`(symCutMatrix A a)⁻¹ = ((2d - 1) / (2d)) • A⁻¹ + (2 / (a ⬝ᵥ A *ᵥ a)) • vecMulVec a a`. -/
theorem inv_symCutMatrix {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {a : Fin d → ℝ} (ha : a ≠ 0) :
    (symCutMatrix A a)⁻¹ =
      ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) • A⁻¹ +
        (2 / (a ⬝ᵥ (A *ᵥ a))) • Matrix.vecMulVec a a :=
  Matrix.inv_eq_right_inv (symCutMatrix_mul_inv_eq_one hd hA ha)

/-- `symCutMatrix A a` preserves positive-definiteness for all `d ≥ 1` and `a ≠ 0`. -/
theorem posDef_symCutMatrix {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {a : Fin d → ℝ} (ha : a ≠ 0) :
    (symCutMatrix A a).PosDef := by
  set B := ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) • A⁻¹ +
    (2 / (a ⬝ᵥ (A *ᵥ a))) • Matrix.vecMulVec a a
  have hmul : symCutMatrix A a * B = 1 := symCutMatrix_mul_inv_eq_one hd hA ha
  have hinv : (symCutMatrix A a)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  have hB_posDef : B.PosDef := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq_pos : 0 < a ⬝ᵥ (A *ᵥ a) := dotProduct_mulVec_pos_of_posDef hA ha
    have hc_pos : 0 < (2 * (d : ℝ) - 1) / (2 * (d : ℝ)) := by
      exact div_pos (by linarith) (by linarith)
    have hHerm : B.IsHermitian := by
      dsimp [B]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, star_trivial, star_trivial, hA.inv.1.eq]
      congr 2
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x hx => ?_⟩
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      star_trivial, smul_eq_mul]
    have h1 : 0 < x ⬝ᵥ (A⁻¹ *ᵥ x) := dotProduct_mulVec_pos_of_posDef hA.inv hx
    have h2 : x ⬝ᵥ (Matrix.vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
      calc ∑ i : Fin d, x i * ∑ j : Fin d, a i * a j * x j
          = ∑ i : Fin d, (a i * x i) * ∑ j : Fin d, a j * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin d, a i * x i) * (∑ j : Fin d, a j * x j) := (Finset.sum_mul ..).symm
        _ = (∑ i : Fin d, a i * x i) ^ 2 := by ring
    rw [h2]
    have h3 : 0 ≤ (2 / (a ⬝ᵥ (A *ᵥ a))) * (a ⬝ᵥ x) ^ 2 := by positivity
    nlinarith
  have hB_inv_eq : B⁻¹ = symCutMatrix A a := by
    have hdet_ne : (symCutMatrix A a).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hmul
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      norm_num at this
    rw [← hinv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet_ne)]
  rw [← hB_inv_eq]
  exact hB_posDef.inv

/-- Determinant contraction of the symmetric two-sided cut:
`(symCutMatrix A a).det ≤ (3 / 4) * A.det` for all `d ≥ 1`, `A.PosDef`, `a ≠ 0`. -/
theorem det_symCutMatrix_le {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {a : Fin d → ℝ} (ha : a ≠ 0) :
    (symCutMatrix A a).det ≤ (3 / 4 : ℝ) * A.det := by
  set q := a ⬝ᵥ (A *ᵥ a)
  set w := A *ᵥ a
  set c₁ := (2 * (d : ℝ)) / (2 * (d : ℝ) - 1)
  set α := (4 * (d : ℝ)) / (6 * (d : ℝ) - 1)
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d_pos : 0 < 2 * (d : ℝ) := by linarith
  have h2dm1_pos : 0 < 2 * (d : ℝ) - 1 := by linarith
  have h6dm1_pos : 0 < 6 * (d : ℝ) - 1 := by linarith
  have hq_pos : 0 < q := dotProduct_mulVec_pos_of_posDef hA ha
  have hfac : symCutMatrix A a = c₁ • (A * (1 + (-(α / q)) • Matrix.vecMulVec a w)) := by
    dsimp [symCutMatrix, c₁, α, q, w]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    have hAw : A * Matrix.vecMulVec a (A *ᵥ a) = Matrix.vecMulVec (A *ᵥ a) (A *ᵥ a) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hAw, sub_eq_add_neg, ← neg_smul, div_div]
  have hdet_r1 : (1 + (-(α / q)) • Matrix.vecMulVec a w).det = 1 - α := by
    -- Apply `LinearMap.det_one_add_comp_comm` to `f : ℝ →ₗ (Fin d → ℝ)` and `g : (Fin d → ℝ) →ₗ ℝ`.
    let f : ℝ →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun t => (-(α / q) * t) • a
        map_add' := fun s t => by simp [mul_add, add_smul]
        map_smul' := fun r t => by ext i; simp; ring }
    let g : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => w ⬝ᵥ x
        map_add' := fun x y => dotProduct_add w x y
        map_smul' := fun r x => by simp [dotProduct_smul] }
    have hmat : Matrix.toLin' (1 + (-(α / q)) • Matrix.vecMulVec a w) =
        1 + f ∘ₗ g := by
      apply LinearMap.ext
      intro x
      ext i
      rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.comp_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, g, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec, dotProduct]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by
        simp only [Matrix.vecMulVec_apply]; ring
    rw [← LinearMap.det_toLin', hmat, LinearMap.det_one_add_comp_comm]
    have hgf : 1 + g ∘ₗ f = (1 - α) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
      apply LinearMap.ext
      intro t
      simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, f, g, LinearMap.coe_mk,
        AddHom.coe_mk, dotProduct_smul]
      have hwa : w ⬝ᵥ a = q := by dsimp [q, w]; rw [dotProduct_comm]
      rw [hwa]
      field_simp; ring
    rw [hgf, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have hdet_eq : (symCutMatrix A a).det =
      c₁ ^ (d - 1) * ((2 * (d : ℝ)) / (6 * (d : ℝ) - 1)) * A.det := by
    rw [hfac, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdet_r1]
    have hpow : c₁ ^ d = c₁ ^ (d - 1) * c₁ := by
      conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    have h1mα : c₁ * (1 - α) = (2 * (d : ℝ)) / (6 * (d : ℝ) - 1) := by
      have hα : 1 - α = (2 * (d : ℝ) - 1) / (6 * (d : ℝ) - 1) := by
        dsimp [α]; rw [one_sub_div h6dm1_pos.ne']; congr 1; ring
      rw [hα]; dsimp [c₁]
      rw [div_mul_div_comm, mul_comm (2 * (d : ℝ) - 1), mul_div_mul_right _ _ h2dm1_pos.ne']
    rw [hpow]
    calc c₁ ^ (d - 1) * c₁ * (A.det * (1 - α))
        = c₁ ^ (d - 1) * (c₁ * (1 - α)) * A.det := by ring
      _ = c₁ ^ (d - 1) * ((2 * (d : ℝ)) / (6 * (d : ℝ) - 1)) * A.det := by rw [h1mα]
  rw [hdet_eq]
  have hc1_pow : c₁ ^ (d - 1) ≤ Real.exp (1 / 2) := by
    have h1 : c₁ = 1 + 1 / (2 * (d : ℝ) - 1) := by
      dsimp [c₁]; field_simp [h2dm1_pos.ne']; ring
    have h2 : c₁ ≤ Real.exp (1 / (2 * (d : ℝ) - 1)) := by
      rw [h1, add_comm]; exact Real.add_one_le_exp _
    calc c₁ ^ (d - 1) ≤ (Real.exp (1 / (2 * (d : ℝ) - 1))) ^ (d - 1) :=
          pow_le_pow_left₀ (by dsimp [c₁]; positivity) h2 (d - 1)
      _ = Real.exp (((d - 1 : ℕ) : ℝ) * (1 / (2 * (d : ℝ) - 1))) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (1 / 2) := by
          apply Real.exp_le_exp.2
          have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub hd
          rw [hdsub, mul_one_div, div_le_div_iff₀ h2dm1_pos (by norm_num)]
          linarith
  have hfrac_le : (2 * (d : ℝ)) / (6 * (d : ℝ) - 1) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ h6dm1_pos (by norm_num)]; linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) * (2 / 5) ≤ 3 / 4 := by
    have he1 : Real.exp 1 < 225 / 64 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 15 / 8 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hcoef_le : c₁ ^ (d - 1) * ((2 * (d : ℝ)) / (6 * (d : ℝ) - 1)) ≤ 3 / 4 := by
    calc c₁ ^ (d - 1) * ((2 * (d : ℝ)) / (6 * (d : ℝ) - 1))
        ≤ Real.exp (1 / 2) * (2 / 5) :=
          mul_le_mul hc1_pow hfrac_le (by positivity) (Real.exp_pos _).le
      _ ≤ 3 / 4 := hexp_half
  have hdet_pos : 0 < A.det := hA.det_pos
  nlinarith

/-- Symmetric two-sided cut preserves containment of `{ v | v ∈ E(A, 0) ∧ |a ⬝ᵥ v| ≤ s }`
whenever `a ⬝ᵥ A *ᵥ a > 4 d s^2`. -/
theorem symCutMatrix_preserves_strip {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s)
    (hviol : 4 * (d : ℝ) * s ^ 2 < a ⬝ᵥ (A *ᵥ a))
    {v : Fin d → ℝ} (hvE : v ∈ Matrix.ellipsoid A 0) (hvS : |a ⬝ᵥ v| ≤ s) :
    v ∈ Matrix.ellipsoid (symCutMatrix A a) 0 := by
  have ha : a ≠ 0 := by
    intro h0; rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hviol
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    nlinarith [sq_pos_of_pos hs]
  rw [Matrix.mem_ellipsoid, sub_zero] at hvE ⊢
  rw [inv_symCutMatrix hd hA ha, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h2d_pos : 0 < 2 * (d : ℝ) := by linarith
  have h2dm1_nn : 0 ≤ 2 * (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq_pos : 0 < a ⬝ᵥ (A *ᵥ a) := lt_trans (by positivity) hviol
  have hterm1 : (2 * (d : ℝ) - 1) / (2 * (d : ℝ)) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) ≤
      (2 * (d : ℝ) - 1) / (2 * (d : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hvE (div_nonneg h2dm1_nn h2d_pos.le)
    linarith
  have hquad : v ⬝ᵥ (Matrix.vecMulVec a a *ᵥ v) = (a ⬝ᵥ v) ^ 2 := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    calc ∑ i : Fin d, v i * ∑ j : Fin d, a i * a j * v j
        = ∑ i : Fin d, (a i * v i) * ∑ j : Fin d, a j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin d, a i * v i) * (∑ j : Fin d, a j * v j) := (Finset.sum_mul ..).symm
      _ = (∑ i : Fin d, a i * v i) ^ 2 := by ring
  rw [hquad]
  have hsq_le : (a ⬝ᵥ v) ^ 2 ≤ s ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hvS 2
    rwa [sq_abs] at h1
  have hterm2 : 2 / (a ⬝ᵥ (A *ᵥ a)) * (a ⬝ᵥ v) ^ 2 ≤ 1 / (2 * (d : ℝ)) := by
    calc 2 / (a ⬝ᵥ (A *ᵥ a)) * (a ⬝ᵥ v) ^ 2
        ≤ 2 / (a ⬝ᵥ (A *ᵥ a)) * s ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (div_nonneg zero_le_two hq_pos.le)
      _ ≤ 2 / (4 * (d : ℝ) * s ^ 2) * s ^ 2 := by
          gcongr
      _ = 1 / (2 * (d : ℝ)) := by field_simp [hd_pos.ne', hs.ne']; ring
  have hsum_eq : (2 * (d : ℝ) - 1) / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ)) = 1 := by
    field_simp [h2d_pos.ne']; ring
  linarith

/-! ### Constructive Macbeath-Region Ellipsoid Rounding Algorithm -/

/-- Fuelled loop of symmetric two-sided cuts for rounding `M^1_{K'}(x) - x`,
returning `(A, steps)`. -/
noncomputable def roundMacbeathAux {d : ℕ} (H' : List (Halfspace d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ℕ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ × ℕ
  | 0, A => (A, 0)
  | fuel + 1, A =>
    match H'.find? (fun h =>
        @decide (4 * (d : ℝ) * (h.offset - inner ℝ h.normal x) ^ 2 <
          h.normal.ofLp ⬝ᵥ (A *ᵥ h.normal.ofLp)) (Classical.propDecidable _)) with
    | none => (A, 0)
    | some h =>
      let res := roundMacbeathAux H' x fuel (symCutMatrix A h.normal.ofLp)
      (res.1, res.2 + 1)

/-- Constructive `2√d`-rounding of the Macbeath region `M^1_{K'}(x)` starting from `A₀ = 1`
with step budget `N`, returning `(A, steps)`. -/
noncomputable def roundMacbeath {d : ℕ} (H' : List (Halfspace d))
    (x : EuclideanSpace ℝ (Fin d)) (N : ℕ) : Matrix (Fin d) (Fin d) ℝ × ℕ :=
  roundMacbeathAux H' x N 1

/-- Invariant of `roundMacbeathAux`: preserves positive-definiteness, outer containment of
`M^1_{K'}(x) - x`, and geometric determinant decay `(3 / 4)^steps`, stopping with every
halfspace satisfied whenever `steps < fuel`. -/
private theorem roundMacbeathAux_invariant {d : ℕ} (hd : 1 ≤ d)
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK'H' : (K' : Set _) = polytopeOfHalfspaces H')
    {x : EuclideanSpace ℝ (Fin d)} (hx_pos : ∀ h ∈ H', 0 < h.offset - inner ℝ h.normal x) :
    ∀ (fuel : ℕ) (A : Matrix (Fin d) (Fin d) ℝ),
      A.PosDef →
      (∀ v : EuclideanSpace ℝ (Fin d), x + v ∈ macbeathRegion K' 1 x →
        v.ofLp ∈ Matrix.ellipsoid A 0) →
      let res := roundMacbeathAux H' x fuel A
      res.1.PosDef ∧
      res.2 ≤ fuel ∧
      res.1.det ≤ (3 / 4 : ℝ) ^ res.2 * A.det ∧
      (∀ v : EuclideanSpace ℝ (Fin d), x + v ∈ macbeathRegion K' 1 x →
        v.ofLp ∈ Matrix.ellipsoid res.1 0) ∧
      (res.2 < fuel → ∀ h ∈ H',
        h.normal.ofLp ⬝ᵥ (res.1 *ᵥ h.normal.ofLp) ≤
          4 * (d : ℝ) * (h.offset - inner ℝ h.normal x) ^ 2) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro A hA hcont
    exact ⟨hA, le_rfl, by simp [roundMacbeathAux], hcont, fun h => by omega⟩
  | succ fuel' ih =>
    intro A hA hcont
    dsimp only [roundMacbeathAux]
    split
    · rename_i hnone
      refine ⟨hA, Nat.zero_le _, by simp, hcont, fun _ h hh => ?_⟩
      have hfalse := List.find?_eq_none.1 hnone h hh
      simp only [decide_eq_true_eq, not_lt] at hfalse
      exact hfalse
    · rename_i h hsome
      have hh_mem : h ∈ H' := List.mem_of_find?_eq_some hsome
      have hviol : 4 * (d : ℝ) * (h.offset - inner ℝ h.normal x) ^ 2 <
          h.normal.ofLp ⬝ᵥ (A *ᵥ h.normal.ofLp) := by
        have := List.find?_some hsome
        exact of_decide_eq_true this
      have hs_pos : 0 < h.offset - inner ℝ h.normal x := hx_pos h hh_mem
      have ha_ne : h.normal.ofLp ≠ 0 := by
        intro h0
        rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hviol
        have : (0 : ℝ) < d := Nat.cast_pos.2 hd
        nlinarith [sq_pos_of_pos hs_pos]
      have hA'_pos : (symCutMatrix A h.normal.ofLp).PosDef :=
        posDef_symCutMatrix hd hA ha_ne
      have hcont' : ∀ v : EuclideanSpace ℝ (Fin d), x + v ∈ macbeathRegion K' 1 x →
          v.ofLp ∈ Matrix.ellipsoid (symCutMatrix A h.normal.ofLp) 0 := by
        intro v hv
        have hvE := hcont v hv
        rcases mem_macbeathRegion_iff.1 hv with ⟨w, hw1, hw2, hweq⟩
        have hvw : v = w := by
          have : x + v = x + w := by simpa using hweq
          exact add_left_cancel this
        subst hvw
        rw [hK'H'] at hw1 hw2
        have h1 := mem_polytopeOfHalfspaces_iff.1 hw1 h hh_mem
        have h2 := mem_polytopeOfHalfspaces_iff.1 hw2 h hh_mem
        rw [inner_add_right] at h1
        rw [inner_sub_right] at h2
        have hdot : h.normal.ofLp ⬝ᵥ v.ofLp = inner ℝ h.normal v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          simp [star_trivial]
        have habs : |h.normal.ofLp ⬝ᵥ v.ofLp| ≤ h.offset - inner ℝ h.normal x := by
          rw [hdot, abs_le]; constructor <;> linarith
        exact symCutMatrix_preserves_strip hd hA hs_pos hviol hvE habs
      obtain ⟨hP, hst, hdet, hsub, hstop⟩ := ih (symCutMatrix A h.normal.ofLp) hA'_pos hcont'
      have hdet_step := det_symCutMatrix_le hd hA ha_ne
      refine ⟨hP, Nat.succ_le_succ hst, ?_, hsub, fun hlt => hstop (Nat.lt_of_succ_lt_succ hlt)⟩
      calc (roundMacbeathAux H' x fuel' (symCutMatrix A h.normal.ofLp)).1.det
          ≤ (3 / 4 : ℝ) ^ (roundMacbeathAux H' x fuel' (symCutMatrix A h.normal.ofLp)).2 *
              (symCutMatrix A h.normal.ofLp).det := hdet
        _ ≤ (3 / 4 : ℝ) ^ (roundMacbeathAux H' x fuel' (symCutMatrix A h.normal.ofLp)).2 *
              ((3 / 4 : ℝ) * A.det) :=
            mul_le_mul_of_nonneg_left hdet_step (by positivity)
        _ = (3 / 4 : ℝ) ^ ((roundMacbeathAux H' x fuel' (symCutMatrix A h.normal.ofLp)).2 + 1) *
              A.det := by rw [pow_succ]; ring

/-- Lower Euclidean ball inside `M^1_{K'}(x) - x` when `x ∈ erosion γ' ε' K'`. -/
theorem closedBall_subset_macbeathRegion_of_erosion {d : ℕ} {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK' : IsCanonicalForm γ' K')
    (hε'0 : 0 < ε') (hε' : 2 * ε' < γ')
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ erosion γ' ε' K') :
    Metric.closedBall x ε' ⊆ macbeathRegion K' 1 x := by
  have hγ' := hK'.γ_pos
  rcases mem_erosion_iff.1 hx with ⟨y, hyK', rfl⟩
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  set v := z - (1 - 2 * ε' / γ') • y
  have hv_norm : ‖v‖ ≤ ε' := hz
  set t := 2 * ε' / γ'
  have ht0 : 0 < t := div_pos (by linarith) hγ'
  have ht1 : t < 1 := (div_lt_one hγ').2 hε'
  have hp_K' : (t⁻¹ • v) ∈ (K' : Set _) := by
    apply hK'.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    have heq : t⁻¹ * ε' = γ' / 2 := by dsimp [t]; field_simp [hγ'.ne', hε'0.ne']
    calc t⁻¹ * ‖v‖ ≤ t⁻¹ * ε' := mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.2 ht0.le)
      _ = γ' / 2 := heq
  have hm_K' : (-(t⁻¹ • v)) ∈ (K' : Set _) := by
    apply hK'.closedBall_subset
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    have heq : t⁻¹ * ε' = γ' / 2 := by dsimp [t]; field_simp [hγ'.ne', hε'0.ne']
    calc t⁻¹ * ‖v‖ ≤ t⁻¹ * ε' := mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.2 ht0.le)
      _ = γ' / 2 := heq
  refine mem_macbeathRegion_iff.2 ⟨v, ?_, ?_, by dsimp [v, t]; simp⟩
  · have hadd : (1 - t) • y + v = (1 - t) • y + t • (t⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    rw [hadd]
    exact K'.convex hyK' hp_K' (sub_nonneg.2 ht1.le) ht0.le (by ring)
  · have hsub : (1 - t) • y - v = (1 - t) • y + t • (-(t⁻¹ • v)) := by
      rw [smul_neg, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, sub_eq_add_neg]
    rw [hsub]
    exact K'.convex hyK' hm_K' (sub_nonneg.2 ht1.le) ht0.le (by ring)

/-- **Correctness and Runtime of Stage 2 (`roundMacbeath`)**:
for any `γ'`-canonical polytope `K' = polytopeOfHalfspaces H'` with unit-normal halfspaces,
`0 < ε' < γ' / 2`, `x ∈ erosion γ' ε' K'`, and step budget
`N > 2 d log (1 / ε') / log (4 / 3)`, `roundMacbeath H' x N` returns `(A, steps)` with
`A.PosDef`, `steps < N`, and
`E((4d)⁻¹ • A, x) ⊆ M^1_{K'}(x) ⊆ E(A, x)` (i.e. a constructive `2√d`-rounding!). -/
theorem roundMacbeath_spec {d : ℕ} (hd : 1 ≤ d) {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK' : IsCanonicalForm γ' K') (hK'H' : (K' : Set _) = polytopeOfHalfspaces H')
    (hH'_unit : ∀ h ∈ H', ‖h.normal‖ = 1)
    (hε'0 : 0 < ε') (hε' : 2 * ε' < γ')
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ erosion γ' ε' K')
    {N : ℕ} (hN : 2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3) < (N : ℝ)) :
    let res := roundMacbeath H' x N
    res.1.PosDef ∧
    res.2 < N ∧
    (WithLp.toLp 2 '' Matrix.ellipsoid ((4 * (d : ℝ))⁻¹ • res.1) x.ofLp ⊆
      macbeathRegion K' 1 x) ∧
    (macbeathRegion K' 1 x ⊆ WithLp.toLp 2 '' Matrix.ellipsoid res.1 x.ofLp) := by
  have hγ' := hK'.γ_pos
  have hball_M : Metric.closedBall x ε' ⊆ macbeathRegion K' 1 x :=
    closedBall_subset_macbeathRegion_of_erosion hK' hε'0 hε' hx
  have hx_pos : ∀ h ∈ H', 0 < h.offset - inner ℝ h.normal x := by
    intro h hh
    have hmem : x + ε' • h.normal ∈ (K' : Set _) := by
      have h1 : x + ε' • h.normal ∈ Metric.closedBall x ε' := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε'0.le, hH'_unit h hh, mul_one]
      exact (macbeathRegion_subset zero_le_one le_rfl
        (erosion_subset hK'.zero_mem hγ' hε'0.le hε'.le hx)) (hball_M h1)
    rw [hK'H'] at hmem
    have hle := mem_polytopeOfHalfspaces_iff.1 hmem h hh
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hH'_unit h hh] at hle
    linarith
  have hinit_cont : ∀ v : EuclideanSpace ℝ (Fin d), x + v ∈ macbeathRegion K' 1 x →
      v.ofLp ∈ Matrix.ellipsoid (1 : Matrix (Fin d) (Fin d) ℝ) 0 := by
    intro v hv
    have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [Matrix.mem_ellipsoid, sub_zero, hinv1, Matrix.one_mulVec]
    have hxK : x ∈ (K' : Set _) := erosion_subset hK'.zero_mem hγ' hε'0.le hε'.le hx
    have hxvK : x + v ∈ (K' : Set _) := macbeathRegion_subset zero_le_one le_rfl hxK hv
    have hx_n : ‖x‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hK'.subset_closedBall hxK
    have hxv_n : ‖x + v‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hK'.subset_closedBall hxvK
    have hv_n : ‖v‖ ≤ 1 := by
      have := norm_sub_le (x + v) x
      rw [add_sub_cancel_left] at this
      linarith
    have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial]
    rw [hdot]
    nlinarith [norm_nonneg v]
  obtain ⟨hP, hst_le, hdet_le, hcont_end, hstop⟩ :=
    roundMacbeathAux_invariant hd hK'H' hx_pos N 1 (posDef_one_real d) hinit_cont
  change (roundMacbeath H' x N).1.PosDef at hP
  -- Prove `steps < N` via volume lower bound `vol(B(0, ε')) ≤ vol(E(res.1, 0))`.
  have hst_lt : (roundMacbeath H' x N).2 < N := by
    by_contra hge
    have heqN : (roundMacbeath H' x N).2 = N := le_antisymm hst_le (not_lt.1 hge)
    have hball_sub_E : Matrix.ellipsoid ((ε' ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 ⊆
        Matrix.ellipsoid (roundMacbeath H' x N).1 0 := by
      intro w hw
      rw [Matrix.ellipsoid_sq_smul_one hε'0.ne'] at hw
      have hnorm : ‖WithLp.toLp 2 w‖ ≤ ε' := by
        have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ε' ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simpa [star_trivial] using hw
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε'0.le] at hrt
      have hM : x + WithLp.toLp 2 w ∈ macbeathRegion K' 1 x :=
        hball_M (by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm)
      exact hcont_end (WithLp.toLp 2 w) hM
    have hvol :
        volume (Matrix.ellipsoid ((ε' ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0) ≤
          volume (Matrix.ellipsoid (roundMacbeath H' x N).1 0) :=
      measure_mono hball_sub_E
    rw [Matrix.volume_ellipsoid_sq_smul_one hε'0, Matrix.volume_ellipsoid hP, Fintype.card_fin]
      at hvol
    have hvol_real : ε' ^ d ≤ Real.sqrt (roundMacbeath H' x N).1.det := by
      have h1 := (ENNReal.mul_le_mul_iff_left Matrix.volume_ellipsoid_one_zero_pos.ne'
        Matrix.volume_ellipsoid_one_zero_lt_top.ne).1 hvol
      exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 h1
    have hdet_lb : ε' ^ (2 * d) ≤ (roundMacbeath H' x N).1.det := by
      have hsq := pow_le_pow_left₀ (by positivity) hvol_real 2
      rw [Real.sq_sqrt hP.det_pos.le, ← pow_mul, mul_comm d 2] at hsq
      exact hsq
    change (roundMacbeath H' x N).1.det ≤
      (3 / 4 : ℝ) ^ (roundMacbeath H' x N).2 * Matrix.det 1 at hdet_le
    rw [heqN, Matrix.det_one, mul_one] at hdet_le
    have hcomb : ε' ^ (2 * d) ≤ (3 / 4 : ℝ) ^ N := hdet_lb.trans hdet_le
    have hlog := Real.log_le_log (by positivity) hcomb
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog_inv : Real.log (1 / ε') = -Real.log ε' := by
      rw [one_div, Real.log_inv]
    have hlog_43 : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
      have : (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    have hlog_43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hN_mul : 2 * (d : ℝ) * Real.log (1 / ε') < (N : ℝ) * Real.log (4 / 3 : ℝ) :=
      (div_lt_iff₀ hlog_43_pos).1 hN
    push_cast at hlog
    rw [hlog_inv, hlog_43] at hN_mul
    linarith
  have hall_sat := hstop hst_lt
  refine ⟨hP, hst_lt, ?_, ?_⟩
  · -- Inner inclusion: `E((4d)⁻¹ • A, x) ⊆ M^1_{K'}(x)`.
    rintro y ⟨w, hw, rfl⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have h4d_pos : 0 < 4 * (d : ℝ) := by positivity
    have hinv_s : ((4 * (d : ℝ))⁻¹ • (roundMacbeath H' x N).1)⁻¹ =
        (4 * (d : ℝ)) • (roundMacbeath H' x N).1⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h4d_pos.ne', one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP.det_pos.ne')]
    rw [Matrix.mem_ellipsoid, hinv_s, Matrix.smul_mulVec, dotProduct_smul] at hw
    simp only [smul_eq_mul] at hw
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w - x
    have hv_of : v.ofLp = w - x.ofLp := rfl
    rw [← hv_of] at hw
    have hv_quad : v.ofLp ⬝ᵥ ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp) ≤ (4 * (d : ℝ))⁻¹ := by
      rw [← mul_le_mul_iff_right₀ h4d_pos, mul_inv_cancel₀ h4d_pos.ne']
      exact hw
    refine mem_macbeathRegion_iff.2 ⟨v, ?_, ?_, by simp [v]⟩
    · rw [hK'H', mem_polytopeOfHalfspaces_iff]
      intro h hh
      rw [inner_add_right]
      have hsat := hall_sat h hh
      have hcs := sq_dotProduct_mulVec_le hP h.normal.ofLp ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp)
      have hAAinv : (roundMacbeath H' x N).1 * (roundMacbeath H' x N).1⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP.det_pos.ne')
      have hAv : (roundMacbeath H' x N).1 *ᵥ ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp) = v.ofLp := by
        rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      rw [hAv] at hcs
      have hquad_rhs :
          ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp) ⬝ᵥ v.ofLp =
            v.ofLp ⬝ᵥ ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp) := by
        rw [dotProduct_comm]
      rw [hquad_rhs] at hcs
      have hsq_bound : (h.normal.ofLp ⬝ᵥ v.ofLp) ^ 2 ≤ (h.offset - inner ℝ h.normal x) ^ 2 := by
        calc (h.normal.ofLp ⬝ᵥ v.ofLp) ^ 2
            ≤ (h.normal.ofLp ⬝ᵥ ((roundMacbeath H' x N).1 *ᵥ h.normal.ofLp)) *
                (v.ofLp ⬝ᵥ ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp)) := hcs
          _ ≤ (4 * (d : ℝ) * (h.offset - inner ℝ h.normal x) ^ 2) * (4 * (d : ℝ))⁻¹ :=
              mul_le_mul hsat hv_quad (dotProduct_mulVec_nonneg_of_posDef hP.inv _) (by positivity)
          _ = (h.offset - inner ℝ h.normal x) ^ 2 := by field_simp [h4d_pos.ne']
      have hdot : h.normal.ofLp ⬝ᵥ v.ofLp = inner ℝ h.normal v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [star_trivial]
      rw [hdot] at hsq_bound
      have hs0 := hx_pos h hh
      nlinarith
    · rw [hK'H', mem_polytopeOfHalfspaces_iff]
      intro h hh
      rw [inner_sub_right]
      have hsat := hall_sat h hh
      have hcs := sq_dotProduct_mulVec_le hP h.normal.ofLp ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp)
      have hAAinv : (roundMacbeath H' x N).1 * (roundMacbeath H' x N).1⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP.det_pos.ne')
      have hAv : (roundMacbeath H' x N).1 *ᵥ ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp) = v.ofLp := by
        rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      rw [hAv, dotProduct_comm ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp) v.ofLp] at hcs
      have hsq_bound : (h.normal.ofLp ⬝ᵥ v.ofLp) ^ 2 ≤ (h.offset - inner ℝ h.normal x) ^ 2 := by
        calc (h.normal.ofLp ⬝ᵥ v.ofLp) ^ 2
            ≤ (h.normal.ofLp ⬝ᵥ ((roundMacbeath H' x N).1 *ᵥ h.normal.ofLp)) *
                (v.ofLp ⬝ᵥ ((roundMacbeath H' x N).1⁻¹ *ᵥ v.ofLp)) := hcs
          _ ≤ (4 * (d : ℝ) * (h.offset - inner ℝ h.normal x) ^ 2) * (4 * (d : ℝ))⁻¹ :=
              mul_le_mul hsat hv_quad (dotProduct_mulVec_nonneg_of_posDef hP.inv _) (by positivity)
          _ = (h.offset - inner ℝ h.normal x) ^ 2 := by field_simp [h4d_pos.ne']
      have hdot : h.normal.ofLp ⬝ᵥ v.ofLp = inner ℝ h.normal v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [star_trivial]
      rw [hdot] at hsq_bound
      have hs0 := hx_pos h hh
      nlinarith
  · -- Outer inclusion: `M^1_{K'}(x) ⊆ E(A, x)`.
    intro y hy
    have hv := hcont_end (y - x) (by simpa using hy)
    refine ⟨y.ofLp, ?_, rfl⟩
    rw [Matrix.mem_ellipsoid]
    rw [Matrix.mem_ellipsoid, sub_zero] at hv
    exact hv

/-- Scaling-equivariant `2√d`-rounding corollary in the `ContinuousLinearEquiv` form consumed by
`delone_size_bound_approx`, `apm_overlap_bound_approx`, and `apm_query_time_parametric`. -/
theorem roundMacbeath_cle_sandwich {d : ℕ} (hd : 1 ≤ d) {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK' : IsCanonicalForm γ' K') (hK'H' : (K' : Set _) = polytopeOfHalfspaces H')
    (hH'_unit : ∀ h ∈ H', ‖h.normal‖ = 1)
    (hε'0 : 0 < ε') (hε' : 2 * ε' < γ')
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ erosion γ' ε' K')
    {N : ℕ} (hN : 2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3) < (N : ℝ)) :
    let A := (roundMacbeath H' x N).1
    have hA_in : ((4 * (d : ℝ))⁻¹ • A).PosDef :=
      posDef_smul_real (roundMacbeath_spec hd hK' hK'H' hH'_unit hε'0 hε' hx hN).1
        (inv_pos.2 (mul_pos (by norm_num) (Nat.cast_pos.2 hd)))
    let L := posDefEquiv hA_in
    (∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K' r x) ∧
    (∀ r : ℝ, 0 ≤ r →
      macbeathRegion K' r x ⊆
        (fun u => x + (r * (2 * Real.sqrt d)) • L u) '' Metric.closedBall 0 1) := by
  intro A hA_in L
  obtain ⟨hP, _, hsub1, hsup1⟩ := roundMacbeath_spec hd hK' hK'H' hH'_unit hε'0 hε' hx hN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1_eq : (fun u => x + L u) '' Metric.closedBall 0 1 =
      WithLp.toLp 2 '' Matrix.ellipsoid ((4 * (d : ℝ))⁻¹ • A) x.ofLp := by
    have := image_posDefEquiv_eq_ellipsoid hA_in x zero_lt_one
    simpa [L] using this
  have h2sd_pos : 0 < 2 * Real.sqrt d := by positivity
  have h2sd_eq : (fun u => x + (2 * Real.sqrt d) • L u) '' Metric.closedBall 0 1 =
      WithLp.toLp 2 '' Matrix.ellipsoid A x.ofLp := by
    have h := image_posDefEquiv_eq_ellipsoid hA_in x h2sd_pos
    have hsq : (2 * Real.sqrt d) ^ 2 • ((4 * (d : ℝ))⁻¹ • A) = A := by
      rw [smul_smul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have : (2 : ℝ) ^ 2 * (d : ℝ) * (4 * (d : ℝ))⁻¹ = 1 := by field_simp [hd_pos.ne']; ring
      rw [this, one_smul]
    rwa [hsq] at h
  have hxK' : x ∈ (K' : Set _) := erosion_subset hK'.zero_mem hK'.γ_pos hε'0.le hε'.le hx
  constructor
  · intro r hr
    rintro _ ⟨u, hu, rfl⟩
    have hmem1 : x + L u ∈ macbeathRegion K' 1 x :=
      hsub1 (by rw [← h1_eq]; exact ⟨u, hu, rfl⟩)
    rcases mem_macbeathRegion_iff.1 hmem1 with ⟨v, hv1, hv2, hveq⟩
    have hLu : L u = v := by simpa using hveq
    dsimp only
    rw [hLu]
    exact mem_macbeathRegion_iff.2 ⟨v, hv1, hv2, rfl⟩
  · intro r hr y hy
    rcases mem_macbeathRegion_iff.1 hy with ⟨v, hv1, hv2, rfl⟩
    have hmem1 : x + v ∈ macbeathRegion K' 1 x :=
      mem_macbeathRegion_iff.2 ⟨v, hv1, hv2, by simp⟩
    have hmemE : x + v ∈ (fun u => x + (2 * Real.sqrt d) • L u) '' Metric.closedBall 0 1 := by
      rw [h2sd_eq]; exact hsup1 hmem1
    rcases hmemE with ⟨u, hu, hueq⟩
    have hv_eq : v = (2 * Real.sqrt d) • L u := add_left_cancel hueq.symm
    refine ⟨u, hu, ?_⟩
    rw [hv_eq, smul_smul]

/-! ### Stage 3b: Strong Separation Oracle and `Cslib.Algorithms.Ellipsoid` Intersection Tester -/

/-- Explicit strong separation oracle for the intersection `ellipsoid A₁ c₁ ∩ ellipsoid A₂ c₂`
of two positive-definite ellipsoids. -/
noncomputable def ellipsoidInterSep {d : ℕ}
    (A₁ : Matrix (Fin d) (Fin d) ℝ) (c₁ : Fin d → ℝ)
    (A₂ : Matrix (Fin d) (Fin d) ℝ) (c₂ : Fin d → ℝ)
    (z : Fin d → ℝ) : Option (Fin d → ℝ) := by
  classical
  exact if 1 < (z - c₁) ⬝ᵥ (A₁⁻¹ *ᵥ (z - c₁)) then
    some (A₁⁻¹ *ᵥ (z - c₁))
  else if 1 < (z - c₂) ⬝ᵥ (A₂⁻¹ *ᵥ (z - c₂)) then
    some (A₂⁻¹ *ᵥ (z - c₂))
  else
    none

/-- Proof that `ellipsoidInterSep` is a `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle`
for `Matrix.ellipsoid A₁ c₁ ∩ Matrix.ellipsoid A₂ c₂`. -/
theorem isStrongSeparationOracle_ellipsoidInterSep {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (c₁ c₂ : Fin d → ℝ) :
    Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle
      (Matrix.ellipsoid A₁ c₁ ∩ Matrix.ellipsoid A₂ c₂)
      (ellipsoidInterSep A₁ c₁ A₂ c₂) := by
  have hsep_one : ∀ {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (c z : Fin d → ℝ),
      1 < (z - c) ⬝ᵥ (A⁻¹ *ᵥ (z - c)) →
      A⁻¹ *ᵥ (z - c) ≠ 0 ∧
      ∀ x ∈ Matrix.ellipsoid A c,
        (A⁻¹ *ᵥ (z - c)) ⬝ᵥ x < (A⁻¹ *ᵥ (z - c)) ⬝ᵥ z := by
    intro A hA c z hgt
    have hne : A⁻¹ *ᵥ (z - c) ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hgt; linarith
    refine ⟨hne, fun x hx => ?_⟩
    rw [Matrix.mem_ellipsoid] at hx
    have hcs := sq_dotProduct_mulVec_le hA.inv (z - c) (x - c)
    set t := (z - c) ⬝ᵥ (A⁻¹ *ᵥ (z - c))
    have hsq_lt : ((z - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c))) ^ 2 < t ^ 2 := by
      calc ((z - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c))) ^ 2
          ≤ t * ((x - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c))) := hcs
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hx (by linarith)
        _ < t * t := by nlinarith
        _ = t ^ 2 := by ring
    have hlt_diff : (z - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c)) < t := by nlinarith
    have hsym : A⁻¹ᵀ = A⁻¹ := isSymm_of_posDef hA.inv
    have hcomm : (A⁻¹ *ᵥ (z - c)) ⬝ᵥ (x - c) = (z - c) ⬝ᵥ (A⁻¹ *ᵥ (x - c)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
        dotProduct_comm]
    have hlhs : (A⁻¹ *ᵥ (z - c)) ⬝ᵥ (x - c) =
        (A⁻¹ *ᵥ (z - c)) ⬝ᵥ x - (A⁻¹ *ᵥ (z - c)) ⬝ᵥ c := dotProduct_sub _ _ _
    have hrhs : t = (A⁻¹ *ᵥ (z - c)) ⬝ᵥ z - (A⁻¹ *ᵥ (z - c)) ⬝ᵥ c := by
      dsimp [t]; rw [dotProduct_comm, dotProduct_sub]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hnone
    unfold ellipsoidInterSep at hnone
    split_ifs at hnone with h1 h2
    exact ⟨Matrix.mem_ellipsoid.2 (not_lt.1 h1), Matrix.mem_ellipsoid.2 (not_lt.1 h2)⟩
  · intro z a hsome
    unfold ellipsoidInterSep at hsome
    split_ifs at hsome with h1 h2
    · simp only [Option.some.injEq] at hsome; subst hsome
      exact (hsep_one hA₁ c₁ z h1).1
    · simp only [Option.some.injEq] at hsome; subst hsome
      exact (hsep_one hA₂ c₂ z h2).1
  · intro z a hsome x hx
    unfold ellipsoidInterSep at hsome
    split_ifs at hsome with h1 h2
    · simp only [Option.some.injEq] at hsome; subst hsome
      exact (hsep_one hA₁ c₁ z h1).2 x hx.1
    · simp only [Option.some.injEq] at hsome; subst hsome
      exact (hsep_one hA₂ c₂ z h2).2 x hx.2

/-- Concrete ellipsoid-pair intersection test via `Cslib.Algorithms.Ellipsoid.run` starting from
the ball `B(0, 1 / 2)` for `N` iterations. -/
noncomputable def ellipsoidsIntersectTest {d : ℕ}
    (A₁ : Matrix (Fin d) (Fin d) ℝ) (c₁ : Fin d → ℝ)
    (A₂ : Matrix (Fin d) (Fin d) ℝ) (c₂ : Fin d → ℝ) (N : ℕ) : Bool :=
  let sep := ellipsoidInterSep A₁ c₁ A₂ c₂
  let st := Cslib.Algorithms.Ellipsoid.run sep (((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
    0 N
  (sep st.center).isNone

/-- Soundness of `ellipsoidsIntersectTest`: if it returns `true`, the intersection
`ellipsoid A₁ c₁ ∩ ellipsoid A₂ c₂` is nonempty. -/
theorem ellipsoidsIntersectTest_sound {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    {c₁ c₂ : Fin d → ℝ} {N : ℕ}
    (htrue : ellipsoidsIntersectTest A₁ c₁ A₂ c₂ N = true) :
    (Matrix.ellipsoid A₁ c₁ ∩ Matrix.ellipsoid A₂ c₂).Nonempty := by
  unfold ellipsoidsIntersectTest at htrue
  dsimp only at htrue
  have hnone := Option.isNone_iff_eq_none.1 htrue
  have hsep := isStrongSeparationOracle_ellipsoidInterSep hA₁ hA₂ c₁ c₂
  exact ⟨_, hsep.mem_of_eq_none hnone⟩

/-- Completeness of `ellipsoidsIntersectTest`: whenever `ellipsoid A₁ c₁ ∩ ellipsoid A₂ c₂`
is contained in `B(0, 1 / 2)` and contains a ball of radius `r > 0`, running `N` steps with
`N > 2 d (d + 1) log ((1 / 2) / r)` returns `true`. -/
theorem ellipsoidsIntersectTest_complete {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    {c₁ c₂ z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hball_sub : { x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2 } ⊆
      Matrix.ellipsoid A₁ c₁ ∩ Matrix.ellipsoid A₂ c₂)
    (hinter_sub : Matrix.ellipsoid A₁ c₁ ∩ Matrix.ellipsoid A₂ c₂ ⊆
      { x | (x - 0) ⬝ᵥ (x - 0) ≤ (1 / 2 : ℝ) ^ 2 })
    {N : ℕ} (hN : 2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log ((1 / 2 : ℝ) / r) < (N : ℝ)) :
    ellipsoidsIntersectTest A₁ c₁ A₂ c₂ N = true := by
  have hsep := isStrongSeparationOracle_ellipsoidInterSep hA₁ hA₂ c₁ c₂
  have hmem := Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset hsep hr
    (by norm_num : (0 : ℝ) < 1 / 2)
    hball_sub hinter_sub (by simpa [Fintype.card_fin] using hN)
  unfold ellipsoidsIntersectTest
  dsimp only
  rw [Option.isNone_iff_eq_none]
  exact hsep.eq_none_iff.2 hmem

end Papers.arxiv_2607_28885
