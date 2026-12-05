module

/- Source paper attribution (adapted work):
   Authors: Ding Lu, Tom Werner, and Zhaojun Bai
   Title: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear
     Eigenvector Problems
   Source: arXiv:2611.22819 (v1), https://arxiv.org/abs/2611.22819
   Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor the licensor endorse this formalization. -/

public import Papers.arxiv_2611_22819.Newton

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local Quadratic Convergence of Basis-Aligned Newton Acceleration

This module formalizes Section 3.2 (`thm:convergence`) of `arXiv:2611.22819v1` over `[RCLike 𝕜]`
(`ℝ` or `ℂ`): the Frobenius canonical-angle norm between orthonormal bases, two-sided equivalence
with the orthogonal projection sine norm, aligned-correction bounds, invertibility of the
basis-aligned Newton operator at a QSPD solution and on an open neighborhood, and local quadratic
convergence of basis-aligned Newton acceleration.

## Main declarations

* `Matrix.canonAngleNorm`, `Matrix.canonAngleNorm_nonneg`, `Matrix.canonAngleNorm_self`,
  `Matrix.canonAngleNorm_comm`, `Matrix.canonAngleNorm_mul_unitary_left`,
  `Matrix.canonAngleNorm_mul_unitary_right`, `Matrix.canonAngleNorm_eq_zero_iff_range`:
  canonical-angle Frobenius norm `‖Θ(X, Y)‖_F`, unitary invariance, and zero-angle range
  characterization.
* `Matrix.frobenius_norm_sq_perp_mul_eq_sum_one_sub_sq_singularValues`,
  `Matrix.frobenius_perp_mul_le_canonAngleNorm`,
  `Matrix.canonAngleNorm_le_pi_div_two_mul_frobenius_perp_mul`,
  `Matrix.canonAngleNorm_le_pi_div_two_mul_norm_sub`,
  `Matrix.existsUnique_orth_and_bound_of_posDef`,
  `Matrix.aligned_correction_bounds_of_canonAngleNorm_le`:
  Frobenius projection sine identity, sharp two-sided equivalence with `canonAngleNorm`, and
  aligned-correction tangent bounds.
* `Matrix.newtonOp_bijective_of_isQSPD`,
  `Matrix.exists_nhds_bijective_and_norm_le_newtonLinearMap`:
  invertibility of `newtonLinearMap H X_star Λ_star` under `IsQSPD` (`thm:convergence(a)`) and
  uniform bounded invertibility on an open neighborhood.
* `Matrix.newton_local_quadratic_convergence_aligned`,
  `Matrix.newton_local_quadratic_convergence`:
  local quadratic convergence of basis-aligned Newton acceleration (`thm:convergence(b)`).

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 3.2 (`\label{thm:convergence}`):
  `Matrix.canonAngleNorm`, `Matrix.newtonOp_bijective_of_isQSPD`,
  `Matrix.exists_nhds_bijective_and_norm_le_newtonLinearMap`,
  `Matrix.newton_local_quadratic_convergence_aligned`,
  `Matrix.newton_local_quadratic_convergence`.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Canonical Angles Norm and Projection Sine Equivalence -/

section CanonicalAngles

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma toEuclideanLin_mul_apply {l m r : ℕ}
    (A : Matrix (Fin l) (Fin m) 𝕜) (B : Matrix (Fin m) (Fin r) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin r)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- View the columns of an `n × k` matrix `X` as a family of `k` vectors in
`EuclideanSpace 𝕜 (Fin n)`. -/
private def colVecs {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) :
    Fin k → EuclideanSpace 𝕜 (Fin n) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ X i j)

private lemma colVecs_orthonormal {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) : Orthonormal 𝕜 (colVecs X) := by
  rw [orthonormal_iff_ite]
  intro a b
  have hinner : ⟪colVecs X a, colVecs X b⟫_𝕜 = (Xᴴ * X) a b := by
    simp [colVecs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      conjTranspose_apply, mul_comm]
  rw [hinner, conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_apply]

private lemma overlapOperator_colVecs {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) :
    TauCeti.overlapOperator 𝕜 (colVecs X) (colVecs Y) = Matrix.toEuclideanLin (Xᴴ * Y) := by
  rw [TauCeti.overlapOperator_eq_toEuclideanLin]
  congr 1
  ext i j
  simp [colVecs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
    conjTranspose_apply, mul_comm]

/-- The Frobenius norm `‖Θ(X, Y)‖_F = (∑ i < k, (arccos σ_i)^2)^(1/2)` of the diagonal matrix
of canonical angles between `X` and `Y`, where `σ_i` are the singular values of `Xᴴ * Y`
(`thm:convergence`). -/
def canonAngleNorm {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range k,
    (Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i)) ^ 2)

/-- Definitional unfolding of `Matrix.canonAngleNorm`. -/
theorem canonAngleNorm_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) :
    canonAngleNorm X Y = Real.sqrt (∑ i ∈ Finset.range k,
      (Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i)) ^ 2) :=
  rfl

/-- `Matrix.canonAngleNorm` is always nonnegative. -/
theorem canonAngleNorm_nonneg {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) :
    0 ≤ canonAngleNorm X Y :=
  Real.sqrt_nonneg _

/-- Any matrix in `stiefelSet 𝕜 n k` has zero canonical angle norm with itself. -/
@[simp]
theorem canonAngleNorm_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) : canonAngleNorm X X = 0 := by
  rw [canonAngleNorm_def]
  have hu := colVecs_orthonormal hX
  have hcos : ∀ i ∈ Finset.range k, (Matrix.toEuclideanLin (Xᴴ * X)).singularValues i = 1 :=
    fun i hi ↦ by
      rw [← overlapOperator_colVecs X X, ← TauCeti.cosPrincipalAngles_def hu hu]
      exact TauCeti.cosPrincipalAngles_self_of_lt hu (by simpa using Finset.mem_range.mp hi)
  have hsum : ∑ i ∈ Finset.range k,
      (Real.arccos ((Matrix.toEuclideanLin (Xᴴ * X)).singularValues i)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hcos i hi, Real.arccos_one, zero_pow two_ne_zero]
  rw [hsum, Real.sqrt_zero]

/-- `Matrix.canonAngleNorm` is symmetric in `X` and `Y`. -/
theorem canonAngleNorm_comm {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) :
    canonAngleNorm X Y = canonAngleNorm Y X := by
  rw [canonAngleNorm_def, canonAngleNorm_def,
    show Yᴴ * X = (Xᴴ * Y)ᴴ by simp only [conjTranspose_mul, conjTranspose_conjTranspose],
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

private lemma norm_toEuclideanLin_unitary {k : ℕ} {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) (v : EuclideanSpace 𝕜 (Fin k)) :
    ‖Matrix.toEuclideanLin Q v‖ = ‖v‖ := by
  have hQmul : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hsq : ((‖Matrix.toEuclideanLin Q v‖ ^ 2 : ℝ) : 𝕜) = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hQmul]; simp [Matrix.toEuclideanLin]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective hsq)

/-- Left unitary invariance of `Matrix.canonAngleNorm`: `canonAngleNorm (X * Q) Y =
canonAngleNorm X Y`. -/
theorem canonAngleNorm_mul_unitary_left {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    canonAngleNorm (X * Q) Y = canonAngleNorm X Y := by
  rw [canonAngleNorm_def, canonAngleNorm_def]
  have hQh : Qᴴ ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']; simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hsing : (Matrix.toEuclideanLin ((X * Q)ᴴ * Y)).singularValues =
      (Matrix.toEuclideanLin (Xᴴ * Y)).singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun v ↦ by
      rw [conjTranspose_mul, Matrix.mul_assoc, toEuclideanLin_mul_apply,
        norm_toEuclideanLin_unitary hQh]
  rw [hsing]

/-- Right unitary invariance of `Matrix.canonAngleNorm`: `canonAngleNorm X (Y * Q) =
canonAngleNorm X Y`. -/
theorem canonAngleNorm_mul_unitary_right {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    canonAngleNorm X (Y * Q) = canonAngleNorm X Y := by
  rw [canonAngleNorm_comm, canonAngleNorm_mul_unitary_left Y X hQ, canonAngleNorm_comm]

private lemma toEuclideanLin_mul_conjTranspose_eq_starProjection {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    (z : EuclideanSpace 𝕜 (Fin n)) :
    Matrix.toEuclideanLin (X * Xᴴ) z =
      (Submodule.span 𝕜 (Set.range (colVecs X))).starProjection z := by
  rw [(colVecs_orthonormal hX).starProjection_apply_eq_sum rfl z]
  ext r
  change ((X * Xᴴ) *ᵥ z.ofLp) r = (∑ i : Fin k, ⟪colVecs X i, z⟫_𝕜 • colVecs X i).ofLp r
  have hsum_apply : ∀ (s : Finset (Fin k)) (f : Fin k → EuclideanSpace 𝕜 (Fin n)),
      (∑ i ∈ s, f i).ofLp r = ∑ i ∈ s, (f i).ofLp r := fun s f ↦ by
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  change ∑ j : Fin n, (∑ s : Fin k, X r s * star (X j s)) * z.ofLp j =
    ∑ i : Fin k, (∑ j : Fin n, z.ofLp j * star (X j i)) * X r i
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_perp_eq_starProjection_orthogonal {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    (z : EuclideanSpace 𝕜 (Fin n)) :
    Matrix.toEuclideanLin (1 - X * Xᴴ) z =
      (Submodule.span 𝕜 (Set.range (colVecs X)))ᗮ.starProjection z := by
  rw [Submodule.starProjection_orthogonal_val,
    ← toEuclideanLin_mul_conjTranspose_eq_starProjection hX]
  simp [Matrix.toEuclideanLin]

private lemma frobenius_norm_sq_eq_sum_norm_toEuclideanLin_colVecs {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (Y : Matrix (Fin n) (Fin k) 𝕜) :
    ‖A * Y‖ ^ 2 = ∑ j : Fin k, ‖Matrix.toEuclideanLin A (colVecs Y j)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ rfl

/-- **Frobenius projection sine identity**: for `X, Y ∈ stiefelSet 𝕜 n k`,
`‖(1 - X * Xᴴ) * Y‖ ^ 2 = ∑ i < k, (1 - σ_i ^ 2)`, where `σ_i` are the singular values of
`Xᴴ * Y`. -/
theorem frobenius_norm_sq_perp_mul_eq_sum_one_sub_sq_singularValues {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    ‖(1 - X * Xᴴ) * Y‖ ^ 2 =
      ∑ i ∈ Finset.range k,
        (1 - ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i) ^ 2) := by
  have hu := colVecs_orthonormal hX
  have hv := colVecs_orthonormal hY
  have hsq : ‖(1 - X * Xᴴ) * Y‖ ^ 2 = TauCeti.sinThetaSq hu hv := by
    rw [frobenius_norm_sq_eq_sum_norm_toEuclideanLin_colVecs,
      TauCeti.sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq hu hv rfl]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [toEuclideanLin_perp_eq_starProjection_orthogonal hX]
  rw [hsq, TauCeti.sinThetaSq_def, Fintype.card_fin]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [TauCeti.cosPrincipalAngles_def, overlapOperator_colVecs]

private lemma singularValues_overlap_mem_Icc {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (i : ℕ) :
    (Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i ∈ Set.Icc (0 : ℝ) 1 := by
  have hu := colVecs_orthonormal hX; have hv := colVecs_orthonormal hY
  rw [← overlapOperator_colVecs X Y, ← TauCeti.cosPrincipalAngles_def hu hv]
  exact ⟨TauCeti.cosPrincipalAngles_nonneg hu hv i, TauCeti.cosPrincipalAngles_le_one hu hv i⟩

/-- For `X, Y ∈ stiefelSet 𝕜 n k`, `‖(1 - X * Xᴴ) * Y‖ ≤ canonAngleNorm X Y`. -/
theorem frobenius_perp_mul_le_canonAngleNorm {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    ‖(1 - X * Xᴴ) * Y‖ ≤ canonAngleNorm X Y := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    frobenius_norm_sq_perp_mul_eq_sum_one_sub_sq_singularValues hX hY, canonAngleNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  set s := (Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i
  have hs := singularValues_overlap_mem_Icc hX hY i
  have hθ0 : 0 ≤ Real.arccos s := Real.arccos_nonneg s
  rw [show 1 - s ^ 2 = (Real.sin (Real.arccos s)) ^ 2 by
    rw [Real.sin_arccos, Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2))]]
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (Real.arccos_le_pi s))
    (Real.sin_le hθ0) 2

/-- For `X, Y ∈ stiefelSet 𝕜 n k`, `canonAngleNorm X Y ≤ (π / 2) * ‖(1 - X * Xᴴ) * Y‖`. -/
theorem canonAngleNorm_le_pi_div_two_mul_frobenius_perp_mul {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    canonAngleNorm X Y ≤ (Real.pi / 2) * ‖(1 - X * Xᴴ) * Y‖ := by
  have hpi2 : 0 ≤ Real.pi / 2 := by positivity
  rw [canonAngleNorm_def, ← Real.sqrt_sq (norm_nonneg ((1 - X * Xᴴ) * Y)),
    ← Real.sqrt_sq hpi2, ← Real.sqrt_mul (sq_nonneg _),
    frobenius_norm_sq_perp_mul_eq_sum_one_sub_sq_singularValues hX hY, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  set s := (Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i
  have hs := singularValues_overlap_mem_Icc hX hY i
  have hθ0 : 0 ≤ Real.arccos s := Real.arccos_nonneg s
  have hjordan : Real.arccos s ≤ (Real.pi / 2) * Real.sin (Real.arccos s) := by
    have hmul := Real.mul_le_sin hθ0 (Real.arccos_le_pi_div_two.mpr hs.1)
    calc Real.arccos s = (Real.pi / 2) * (2 / Real.pi * Real.arccos s) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * Real.sin (Real.arccos s) := mul_le_mul_of_nonneg_left hmul hpi2
  have hsq := pow_le_pow_left₀ hθ0 hjordan 2
  rw [mul_pow, Real.sin_arccos, Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2))] at hsq
  exact hsq

/-- For `X, Y ∈ stiefelSet 𝕜 n k`, `canonAngleNorm X Y ≤ (π / 2) * ‖Y - X‖`. -/
theorem canonAngleNorm_le_pi_div_two_mul_norm_sub {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    canonAngleNorm X Y ≤ (Real.pi / 2) * ‖Y - X‖ := by
  have hperp_X : (1 - X * Xᴴ) * X = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one, sub_self]
  have hdiff : (1 - X * Xᴴ) * Y = (1 - X * Xᴴ) * (Y - X) := by
    rw [Matrix.mul_sub, hperp_X, sub_zero]
  have hle : ‖(1 - X * Xᴴ) * (Y - X)‖ ≤ ‖Y - X‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      frobenius_norm_sq_eq_sum_norm_toEuclideanLin_colVecs,
      show ‖Y - X‖ ^ 2 = ∑ j : Fin k, ‖colVecs (Y - X) j‖ ^ 2 by
        rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]; rfl]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [toEuclideanLin_perp_eq_starProjection_orthogonal hX]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
  refine (canonAngleNorm_le_pi_div_two_mul_frobenius_perp_mul hX hY).trans ?_
  rw [hdiff]; exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- For `X, Y ∈ stiefelSet 𝕜 n k`, `canonAngleNorm X Y = 0` if and only if `X` and `Y` span the
same column space `LinearMap.range X.toEuclideanLin = LinearMap.range Y.toEuclideanLin`. -/
theorem canonAngleNorm_eq_zero_iff_range {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    canonAngleNorm X Y = 0 ↔
      LinearMap.range X.toEuclideanLin = LinearMap.range Y.toEuclideanLin := by
  have hperp_eq_zero_iff : ∀ {A B : Matrix (Fin n) (Fin k) 𝕜},
      A ∈ stiefelSet 𝕜 n k → B ∈ stiefelSet 𝕜 n k →
      ((1 - A * Aᴴ) * B = 0 ↔
        LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin) :=
    fun {A B} hA _ ↦ by
      constructor
      · intro hAB
        have hB : B = A * (Aᴴ * B) := sub_eq_zero.mp (by
          simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hAB)
        rintro _ ⟨v, rfl⟩
        exact ⟨Matrix.toEuclideanLin (Aᴴ * B) v, by rw [← toEuclideanLin_mul_apply, ← hB]⟩
      · intro hle
        have hcol : ∀ j : Fin k, Matrix.toEuclideanLin ((1 - A * Aᴴ) * B)
            (EuclideanSpace.single j 1) = 0 := fun j ↦ by
          obtain ⟨w, hw⟩ := hle ⟨EuclideanSpace.single j 1, rfl⟩
          have hperp_A : (1 - A * Aᴴ) * A = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
              conjTranspose_mul_self_of_mem_stiefelSet hA, Matrix.mul_one, sub_self]
          rw [toEuclideanLin_mul_apply, ← hw, ← toEuclideanLin_mul_apply, hperp_A, map_zero,
            LinearMap.zero_apply]
        apply Matrix.toEuclideanLin.injective
        refine LinearMap.ext fun v ↦ ?_; simp only [map_zero, LinearMap.zero_apply]
        have hv : v = ∑ j : Fin k, v j • EuclideanSpace.single j (1 : 𝕜) := by
          ext i; simp [EuclideanSpace.single, Pi.single_apply]
        rw [hv, map_sum]; simp_rw [map_smul, hcol, smul_zero, Finset.sum_const_zero]
  constructor
  · intro h0
    have hXY0 : (1 - X * Xᴴ) * Y = 0 := norm_eq_zero.mp (le_antisymm
      ((frobenius_perp_mul_le_canonAngleNorm hX hY).trans_eq h0) (norm_nonneg _))
    have hYX0 : (1 - Y * Yᴴ) * X = 0 := norm_eq_zero.mp (le_antisymm
      ((frobenius_perp_mul_le_canonAngleNorm hY hX).trans_eq ((canonAngleNorm_comm Y X).trans h0))
      (norm_nonneg _))
    exact le_antisymm ((hperp_eq_zero_iff hY hX).mp hYX0) ((hperp_eq_zero_iff hX hY).mp hXY0)
  · intro hrange
    have hXY0 : (1 - X * Xᴴ) * Y = 0 := (hperp_eq_zero_iff hX hY).mpr hrange.ge
    refine le_antisymm ?_ (canonAngleNorm_nonneg X Y)
    calc canonAngleNorm X Y
        ≤ (Real.pi / 2) * ‖(1 - X * Xᴴ) * Y‖ :=
          canonAngleNorm_le_pi_div_two_mul_frobenius_perp_mul hX hY
      _ = 0 := by rw [hXY0, norm_zero, mul_zero]

private lemma frobenius_norm_mul_of_mem_stiefelSet_left {n k l : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (M : Matrix (Fin k) (Fin l) 𝕜) :
    ‖X * M‖ = ‖M‖ := by
  have hinner : (⟪X * M, X * M⟫_𝕜 : 𝕜) = (⟪M, M⟫_𝕜 : 𝕜) := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_assoc Mᴴ Xᴴ (X * M),
      ← Matrix.mul_assoc Xᴴ X M, conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul]
  have hsq : ((‖X * M‖ ^ 2 : ℝ) : 𝕜) = ((‖M‖ ^ 2 : ℝ) : 𝕜) := by
    simpa [← inner_self_eq_norm_sq_to_K] using hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective hsq)

/-- **Aligned-correction identity and norm bound**: for `X, Y ∈ stiefelSet 𝕜 n k` with
`(Xᴴ * Y).PosDef`, the unique aligned correction `E = Y * (Xᴴ * Y)⁻¹ - X` from
`posDef_conjTranspose_mul_iff_existsUnique_orth` equals `(1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹` and
satisfies `‖E‖ ≤ ‖(1 - X * Xᴴ) * Y‖ * ‖(Xᴴ * Y)⁻¹‖`. -/
theorem existsUnique_orth_and_bound_of_posDef {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hC : (Xᴴ * Y).PosDef) :
    ∃! E : Matrix (Fin n) (Fin k) 𝕜,
      Xᴴ * E = 0 ∧ Y = orth (X + E) ∧
        E = (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹ ∧
        ‖E‖ ≤ ‖(1 - X * Xᴴ) * Y‖ * ‖(Xᴴ * Y)⁻¹‖ := by
  obtain ⟨E, ⟨hXE, hY_orth⟩, huniq⟩ := (posDef_conjTranspose_mul_iff_existsUnique_orth hX hY).mp hC
  have hCu : IsUnit (Xᴴ * Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hE_eq : E = Y * (Xᴴ * Y)⁻¹ - X := by
    have hE' : Xᴴ * (Y * (Xᴴ * Y)⁻¹ - X) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv (Xᴴ * Y) hCu,
        conjTranspose_mul_self_of_mem_stiefelSet hX, sub_self]
    exact (huniq (Y * (Xᴴ * Y)⁻¹ - X)
      ⟨hE', by rw [add_sub_cancel, orth_mul_posDef hY hC.inv]⟩).symm
  have hE_perp : E = (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹ := by
    symm; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc X Xᴴ Y,
      Matrix.mul_assoc X (Xᴴ * Y) _, mul_nonsing_inv (Xᴴ * Y) hCu, Matrix.mul_one, ← hE_eq]
  refine ⟨E, ⟨hXE, hY_orth, hE_perp, by rw [hE_perp]; exact frobenius_norm_mul _ _⟩,
    fun E' ⟨hXE', hY_orth', _⟩ ↦ huniq E' ⟨hXE', hY_orth'⟩⟩

private lemma trace_eq_sum_inner_basis {k : ℕ}
    (b : OrthonormalBasis (Fin k) 𝕜 (EuclideanSpace 𝕜 (Fin k))) (M : Matrix (Fin k) (Fin k) 𝕜) :
    M.trace = ∑ i : Fin k, ⟪b i, M.toEuclideanLin (b i)⟫_𝕜 := by
  rw [← M.trace_toLin_eq (EuclideanSpace.basisFun (Fin k) 𝕜).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.trace_eq_sum_inner _ b

private lemma frobenius_norm_sq_eq_sum_norm_toEuclideanLin_basis {k : ℕ}
    (b : OrthonormalBasis (Fin k) 𝕜 (EuclideanSpace 𝕜 (Fin k))) (M : Matrix (Fin k) (Fin k) 𝕜) :
    ‖M‖ ^ 2 = ∑ i : Fin k, ‖Matrix.toEuclideanLin M (b i)‖ ^ 2 := by
  have hinner : ((‖M‖ ^ 2 : ℝ) : 𝕜) =
      ∑ i : Fin k, ⟪b i, (Mᴴ * M).toEuclideanLin (b i)⟫_𝕜 := by
    rw [← trace_eq_sum_inner_basis b (Mᴴ * M), ← frobenius_inner_eq_trace_conjTranspose_mul]
    simp [← inner_self_eq_norm_sq_to_K]
  have hterm : ∀ i : Fin k, ⟪b i, (Mᴴ * M).toEuclideanLin (b i)⟫_𝕜 =
      ((‖Matrix.toEuclideanLin M (b i)‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hterm, ← map_sum] at hinner
  exact RCLike.ofReal_injective hinner

private lemma inner_conjTranspose_mul_basis {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin k)) :
    ⟪v, (Aᴴ * A).toEuclideanLin v⟫_𝕜 = ((‖A.toEuclideanLin v‖ ^ 2 : ℝ) : 𝕜) := by
  rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Sharp quantitative aligned-correction bounds when `X, Y ∈ stiefelSet 𝕜 n k`, `(Xᴴ * Y).PosDef`,
and `canonAngleNorm X Y ≤ 1 / 2`: for `E = Y * (Xᴴ * Y)⁻¹ - X`, we have
`‖E‖ ≤ 2 * canonAngleNorm X Y`, `‖Y - (X + E)‖ ≤ 2 * canonAngleNorm X Y ^ 2`, and
`‖Y - X‖ ≤ 3 * canonAngleNorm X Y`. -/
theorem aligned_correction_bounds_of_canonAngleNorm_le {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k)
    (hC : (Xᴴ * Y).PosDef) (hle : canonAngleNorm X Y ≤ 1 / 2) :
    let E := Y * (Xᴴ * Y)⁻¹ - X
    Xᴴ * E = 0 ∧ Y = orth (X + E) ∧
      ‖E‖ ≤ 2 * canonAngleNorm X Y ∧
      ‖Y - (X + E)‖ ≤ 2 * canonAngleNorm X Y ^ 2 ∧
      ‖Y - X‖ ≤ 3 * canonAngleNorm X Y := by
  set C : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * Y
  set S : Matrix (Fin n) (Fin k) 𝕜 := (1 - X * Xᴴ) * Y
  set E : Matrix (Fin n) (Fin k) 𝕜 := Y * C⁻¹ - X
  have hS_le : ‖S‖ ≤ canonAngleNorm X Y := frobenius_perp_mul_le_canonAngleNorm hX hY
  have hS_sq : ‖S‖ ^ 2 ≤ 3 / 4 := by have := hS_le.trans hle; nlinarith [norm_nonneg S]
  have hCu : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hXE : Xᴴ * E = 0 := by
    dsimp [E]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv C hCu,
      conjTranspose_mul_self_of_mem_stiefelSet hX, sub_self]
  have hY_orth : Y = orth (X + E) := by dsimp [E]; rw [add_sub_cancel, orth_mul_posDef hY hC.inv]
  have hE_perp : E = S * C⁻¹ := by
    dsimp [E, S]; symm
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc X Xᴴ Y,
      Matrix.mul_assoc X C C⁻¹, mul_nonsing_inv C hCu, Matrix.mul_one]
  have hS_gram : Sᴴ * S = 1 - C * C := by
    have hP_herm : (1 - X * Xᴴ).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hP_idem : (1 - X * Xᴴ) * (1 - X * Xᴴ) = 1 - X * Xᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
        ← Matrix.mul_assoc Xᴴ X Xᴴ, conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul]
      abel
    calc Sᴴ * S = Yᴴ * (1 - X * Xᴴ)ᴴ * ((1 - X * Xᴴ) * Y) := by
          simp only [S, conjTranspose_mul, Matrix.mul_assoc]
      _ = Yᴴ * ((1 - X * Xᴴ) * (1 - X * Xᴴ)) * Y := by rw [hP_herm.eq]; simp only [Matrix.mul_assoc]
      _ = Yᴴ * (1 - X * Xᴴ) * Y := by rw [hP_idem]
      _ = Yᴴ * Y - (Yᴴ * X) * (Xᴴ * Y) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = 1 - C * C := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hY, show Yᴴ * X = Cᴴ by
            simp [C, conjTranspose_mul, conjTranspose_conjTranspose], hC.isHermitian.eq]
  set b := hC.isHermitian.eigenvectorBasis
  set μ : Fin k → ℝ := hC.isHermitian.eigenvalues
  have hμ_pos : ∀ i : Fin k, 0 < μ i := hC.eigenvalues_pos
  have hCb : ∀ i : Fin k, C.toEuclideanLin (b i) = (μ i : 𝕜) • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    change C *ᵥ (b i).ofLp = ((μ i : 𝕜) • b i).ofLp
    have hsmul : ((μ i : 𝕜) • b i).ofLp = μ i • (b i).ofLp := by
      ext r; exact (RCLike.real_smul_eq_coe_mul (μ i) ((b i).ofLp r)).symm
    rw [hsmul]; exact hC.isHermitian.mulVec_eigenvectorBasis i
  have hCinv_b : ∀ i : Fin k, C⁻¹.toEuclideanLin (b i) = ((μ i : 𝕜)⁻¹) • b i := fun i ↦ by
    have hmul : (C⁻¹ * C).toEuclideanLin (b i) = b i := by
      rw [nonsing_inv_mul C hCu]; simp [Matrix.toEuclideanLin]
    rw [toEuclideanLin_mul_apply, hCb i, map_smul] at hmul
    have hμne : (μ i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hμ_pos i).ne'
    calc C⁻¹.toEuclideanLin (b i)
        = (μ i : 𝕜)⁻¹ • ((μ i : 𝕜) • C⁻¹.toEuclideanLin (b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hμne, one_smul]
      _ = (μ i : 𝕜)⁻¹ • b i := by rw [hmul]
  have hS_b_sq : ∀ i : Fin k, 1 - (μ i) ^ 2 = ‖S.toEuclideanLin (b i)‖ ^ 2 := fun i ↦ by
    have hinner : ⟪b i, (Sᴴ * S).toEuclideanLin (b i)⟫_𝕜 = ((1 - (μ i) ^ 2 : ℝ) : 𝕜) := by
      rw [hS_gram]
      have h1_b : (1 : Matrix (Fin k) (Fin k) 𝕜).toEuclideanLin (b i) = b i := by
        simp [Matrix.toEuclideanLin]
      have hsub : (1 - C * C).toEuclideanLin (b i) =
          b i - C.toEuclideanLin (C.toEuclideanLin (b i)) := by
        rw [map_sub, LinearMap.sub_apply, h1_b, toEuclideanLin_mul_apply]
      rw [hsub, hCb i, map_smul, hCb i, smul_smul, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      push_cast; ring
    exact RCLike.ofReal_injective (hinner.symm.trans (inner_conjTranspose_mul_basis S (b i)))
  have hS_sum : ‖S‖ ^ 2 = ∑ i : Fin k, (1 - (μ i) ^ 2) := by
    have htr : ((‖S‖ ^ 2 : ℝ) : 𝕜) = (Sᴴ * S).trace := by
      rw [← frobenius_inner_eq_trace_conjTranspose_mul]; simp [← inner_self_eq_norm_sq_to_K]
    have htr2 : (Sᴴ * S).trace = ∑ i : Fin k, ⟪b i, (Sᴴ * S).toEuclideanLin (b i)⟫_𝕜 :=
      trace_eq_sum_inner_basis b (Sᴴ * S)
    have hinner : ∀ i : Fin k, ⟪b i, (Sᴴ * S).toEuclideanLin (b i)⟫_𝕜 =
        ((1 - (μ i) ^ 2 : ℝ) : 𝕜) := fun i ↦ by
      rw [inner_conjTranspose_mul_basis S (b i), hS_b_sq i]
    simp_rw [hinner, ← map_sum] at htr2
    exact RCLike.ofReal_injective (htr.trans htr2)
  have hμ_ge : ∀ i : Fin k, 1 / 2 ≤ μ i := fun i ↦ by
    have hle_sum : 1 - (μ i) ^ 2 ≤ ‖S‖ ^ 2 := by
      rw [hS_sum]
      exact Finset.single_le_sum (f := fun j ↦ 1 - (μ j) ^ 2)
        (fun j _ ↦ by rw [hS_b_sq j]; exact sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_sq₀ (by norm_num) (hμ_pos i).le).mp (by linarith)
  have hμ_le : ∀ i : Fin k, μ i ≤ 1 := fun i ↦ by
    have hnn : 0 ≤ 1 - (μ i) ^ 2 := by rw [hS_b_sq i]; exact sq_nonneg _
    exact (sq_le_sq₀ (hμ_pos i).le zero_le_one).mp (by linarith)
  have hE_sq : ‖E‖ ^ 2 ≤ (2 * ‖S‖) ^ 2 := by
    have hCinv_herm : (C⁻¹)ᴴ = C⁻¹ := hC.inv.isHermitian.eq
    have hE_gram : Eᴴ * E = C⁻¹ * (Sᴴ * S) * C⁻¹ := by
      rw [hE_perp, conjTranspose_mul, hCinv_herm]; simp only [Matrix.mul_assoc]
    have htr : ((‖E‖ ^ 2 : ℝ) : 𝕜) = (Eᴴ * E).trace := by
      rw [← frobenius_inner_eq_trace_conjTranspose_mul]; simp [← inner_self_eq_norm_sq_to_K]
    have htr2 : (Eᴴ * E).trace = ∑ i : Fin k, ⟪b i, (Eᴴ * E).toEuclideanLin (b i)⟫_𝕜 :=
      trace_eq_sum_inner_basis b (Eᴴ * E)
    have hinner : ∀ i : Fin k, ⟪b i, (Eᴴ * E).toEuclideanLin (b i)⟫_𝕜 =
        (((1 - (μ i) ^ 2) / (μ i) ^ 2 : ℝ) : 𝕜) := fun i ↦ by
      rw [hE_gram, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hCinv_b i, map_smul,
        map_smul, inner_smul_right, ← LinearMap.adjoint_inner_left,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hCinv_herm, hCinv_b i, inner_smul_left,
        map_inv₀, RCLike.conj_ofReal, inner_conjTranspose_mul_basis S (b i), hS_b_sq i]
      push_cast; ring
    simp_rw [hinner, ← map_sum] at htr2
    rw [RCLike.ofReal_injective (htr.trans htr2), mul_pow, hS_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ 1 - (μ i) ^ 2 := by rw [hS_b_sq i]; exact sq_nonneg _
    have hμsq : (1 / 4 : ℝ) ≤ (μ i) ^ 2 := by nlinarith [hμ_ge i]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hE_le : ‖E‖ ≤ 2 * canonAngleNorm X Y :=
    ((sq_le_sq₀ (norm_nonneg E) (by positivity)).mp hE_sq).trans
      (mul_le_mul_of_nonneg_left hS_le (by positivity))
  have hCinv_sub : ‖C⁻¹ - 1‖ ≤ 2 * ‖S‖ ^ 2 := by
    have hsq : ‖C⁻¹ - 1‖ ^ 2 ≤ (2 * ‖S‖ ^ 2) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_norm_toEuclideanLin_basis b (C⁻¹ - 1)]
      have hterm : ∀ i : Fin k, ‖(C⁻¹ - 1).toEuclideanLin (b i)‖ ^ 2 = ((μ i)⁻¹ - 1) ^ 2 :=
        fun i ↦ by
          have hsub : (C⁻¹ - 1).toEuclideanLin (b i) = C⁻¹.toEuclideanLin (b i) - b i := by
            rw [map_sub]; simp [Matrix.toEuclideanLin]
          rw [hsub, hCinv_b i,
            show ((μ i : 𝕜)⁻¹) • b i - b i = (((μ i)⁻¹ - 1 : ℝ) : 𝕜) • b i by
              symm
              rw [RCLike.ofReal_sub, RCLike.ofReal_inv, RCLike.ofReal_one, sub_smul, one_smul],
            norm_smul, RCLike.norm_ofReal, b.orthonormal.1 i, mul_one, sq_abs]
      simp_rw [hterm]
      have hterm_le : ∀ i : Fin k, ((μ i)⁻¹ - 1) ^ 2 ≤ 4 * (1 - (μ i) ^ 2) ^ 2 := fun i ↦ by
        have hμ0 := hμ_pos i; have hge := hμ_ge i; have h1p : 1 + μ i ≠ 0 := by linarith
        have hid : (μ i)⁻¹ - 1 = (1 - (μ i) ^ 2) / (μ i * (1 + μ i)) := by
          field_simp [hμ0.ne', h1p]; ring
        rw [hid, div_pow, div_le_iff₀ (by positivity)]
        have hden : (1 / 4 : ℝ) ≤ (μ i * (1 + μ i)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 - (μ i) ^ 2)]
      calc ∑ i : Fin k, ((μ i)⁻¹ - 1) ^ 2
          ≤ ∑ i : Fin k, 4 * (1 - (μ i) ^ 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = 4 * ∑ i : Fin k, (1 - (μ i) ^ 2) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 4 * (∑ i : Fin k, (1 - (μ i) ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by rw [hS_b_sq i]; exact sq_nonneg _)
              (by norm_num)
        _ = (2 * ‖S‖ ^ 2) ^ 2 := by rw [← hS_sum]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hY_XE : ‖Y - (X + E)‖ ≤ 2 * canonAngleNorm X Y ^ 2 := by
    have hdiff : Y - (X + E) = Y * (1 - C⁻¹) := by
      dsimp [E]; rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hdiff, frobenius_norm_mul_of_mem_stiefelSet_left hY, norm_sub_rev]
    exact hCinv_sub.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hS_le 2) (by norm_num))
  have hYX : ‖Y - X‖ ≤ 3 * canonAngleNorm X Y := by
    have hnn : 0 ≤ canonAngleNorm X Y := canonAngleNorm_nonneg X Y
    have htri : ‖Y - X‖ ≤ ‖Y - (X + E)‖ + ‖E‖ := by
      rw [show Y - X = (Y - (X + E)) + E by abel]; exact norm_add_le _ _
    nlinarith
  exact ⟨hXE, hY_orth, hE_le, hY_XE, hYX⟩

end CanonicalAngles

/-! ### Invertibility of `newtonLinearMap` at and near a QSPD Solution -/

section NewtonInvertibility

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma norm_image_sub_le_of_norm_fderiv_apply_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {C : ℝ} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ s, ∀ v, ‖fderiv ℝ f z v‖ ≤ C * ‖v‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  set g : ℝ → E := fun t ↦ AffineMap.lineMap (k := ℝ) x y t
  have segm : Set.MapsTo g (Set.Icc 0 1) s := hs.mapsTo_lineMap hx hy
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ g) (fderiv ℝ f (g t) (y - x)) (Set.Icc 0 1) t := fun t ht ↦ by
    have hg : HasDerivWithinAt g (y - x) (Set.Icc 0 1) t := by
      have heq : g = fun s : ℝ ↦ s • (y - x) + x := by
        ext s
        simp only [g, AffineMap.lineMap_apply_module]
        module
      rw [heq]
      simpa using ((hasDerivWithinAt_id t (Set.Icc 0 1)).smul_const (y - x)).add_const x
    exact (hf (g t) (segm ht)).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt t hg segm
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (g t) (y - x)‖ ≤ C * ‖y - x‖ := fun t ht ↦
    hbound (g t) (segm (Set.Ico_subset_Icc_self ht)) (y - x)
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hD hb

private lemma norm_image_sub_fderiv_le_of_norm_fderiv_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {φ : E →L[ℝ] F} {C : ℝ} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ s, ∀ v, ‖fderiv ℝ f z v - φ v‖ ≤ C * ‖v‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - φ (y - x)‖ ≤ C * ‖y - x‖ := by
  let g : E → F := fun z ↦ f z - φ z
  have hg : ∀ z ∈ s, DifferentiableAt ℝ g z := fun z hz ↦ (hf z hz).sub φ.differentiableAt
  have hgb : ∀ z ∈ s, ∀ v, ‖fderiv ℝ g z v‖ ≤ C * ‖v‖ := fun z hz v ↦ by
    have hfd : fderiv ℝ g z = fderiv ℝ f z - φ := ((hf z hz).hasFDerivAt.sub φ.hasFDerivAt).fderiv
    rw [hfd]; exact hbound z hz v
  calc ‖f y - f x - φ (y - x)‖ = ‖g y - g x‖ := by congr 1; simp [g, map_sub]; abel
    _ ≤ C * ‖y - x‖ := norm_image_sub_le_of_norm_fderiv_apply_le hs hg hgb hx hy

/-- **Theorem 1(a) — Invertibility at QSPD solution** (`thm:convergence`): under Assumption QSPD,
the basis-aligned Newton operator `newtonLinearMap H X_star Λ_star` is bijective on
`Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜`. -/
theorem newtonOp_bijective_of_isQSPD {n k : ℕ} {hk₀ : 0 < k} {hk : k < n}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} {X_star : Matrix (Fin n) (Fin k) 𝕜}
    {X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜} {Λ_star : Matrix (Fin k) (Fin k) 𝕜}
    (hq : IsQSPD hk₀ hk H hH X_star X_perp Λ_star) :
    Function.Bijective (newtonLinearMap H X_star Λ_star) := by
  have hinj : Function.Injective (newtonLinearMap H X_star Λ_star) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dX, dL⟩ hzero
    have hfst : fderiv ℝ H X_star dX * X_star + H X_star * dX - dX * Λ_star - X_star * dL = 0 :=
      congrArg Prod.fst hzero
    have hXdX : X_starᴴ * dX = 0 := neg_eq_zero.mp (congrArg Prod.snd hzero)
    set Z : Matrix (Fin (n - k)) (Fin k) 𝕜 := X_perpᴴ * dX
    have hdX_eq : dX = X_perp * Z := by
      calc dX = (X_star * X_starᴴ + X_perp * X_perpᴴ) * dX := by
            rw [hq.proj_add, Matrix.one_mul]
        _ = X_star * (X_starᴴ * dX) + X_perp * (X_perpᴴ * dX) := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = X_perp * Z := by rw [hXdX, Matrix.mul_zero, zero_add]
    have hXpX : X_perpᴴ * X_star = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
        congrArg conjTranspose hq.perp_orth
    have hqspd_zero : qspdOp H X_star X_perp Λ_star Z = 0 := by
      have hmul := congrArg (fun M ↦ X_perpᴴ * M) hfst
      simp only [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_add] at hmul
      rw [hdX_eq, ← Matrix.mul_assoc X_perpᴴ (X_perp * Z) Λ_star,
        ← Matrix.mul_assoc X_perpᴴ X_perp Z, conjTranspose_mul_self_of_mem_stiefelSet hq.perp_mem,
        Matrix.one_mul, ← Matrix.mul_assoc X_perpᴴ X_star dL, hXpX, Matrix.zero_mul,
        sub_zero] at hmul
      rw [qspdOp_def]; simpa only [Matrix.mul_assoc] using hmul
    have hZ0 : Z = 0 := by
      by_contra hZ
      have hpos := hq.qspd_pos Z hZ
      rw [hqspd_zero, inner_zero_right, map_zero] at hpos; exact lt_irrefl 0 hpos
    have hdX0 : dX = 0 := by rw [hdX_eq, hZ0, Matrix.mul_zero]
    have hXdL0 : X_star * dL = 0 := by
      rw [hdX0, map_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, sub_zero,
        zero_sub, neg_eq_zero] at hfst
      exact hfst
    have hdL0 : dL = 0 := by
      calc dL = (X_starᴴ * X_star) * dL := by
            rw [conjTranspose_mul_self_of_mem_stiefelSet (isLowestNEPvSol_isNEPvSol hq.isLowest).1,
              Matrix.one_mul]
        _ = X_starᴴ * (X_star * dL) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hXdL0, Matrix.mul_zero]
    exact Prod.ext hdX0 hdL0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma exists_ball_lipschitz_H_of_isQSPD {n k : ℕ} {hk₀ : 0 < k} {hk : k < n}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} {X_star : Matrix (Fin n) (Fin k) 𝕜}
    {X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜} {Λ_star : Matrix (Fin k) (Fin k) 𝕜}
    (hq : IsQSPD hk₀ hk H hH X_star X_perp Λ_star) :
    ∃ r₀ > 0, ∃ K ≥ 0, ∃ M₀ > 0, ∃ L_H ≥ 0,
      (∀ Z ∈ Metric.ball X_star r₀, DifferentiableAt ℝ H Z) ∧
      (∀ E : Matrix (Fin n) (Fin k) 𝕜, ‖fderiv ℝ H X_star E‖ ≤ M₀ * ‖E‖) ∧
      (∀ X ∈ Metric.ball X_star r₀, ∀ Y ∈ Metric.ball X_star r₀, ∀ E : Matrix (Fin n) (Fin k) 𝕜,
        ‖fderiv ℝ H X E - fderiv ℝ H Y E‖ ≤ K * ‖X - Y‖ * ‖E‖) ∧
      (∀ X ∈ Metric.ball X_star r₀, ∀ Y ∈ Metric.ball X_star r₀,
        ‖H Y - H X‖ ≤ L_H * ‖Y - X‖) := by
  obtain ⟨U, hU_open, hX_U, hH_diff, K, hK_nn, hK_lip⟩ := hq.smooth_nhd
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open X_star hX_U
  obtain ⟨M₀, hM₀_pos, hM₀_bound⟩ :=
    SemilinearMapClass.bound_of_continuous (fderiv ℝ H X_star) (fderiv ℝ H X_star).continuous
  set L_H : ℝ := M₀ + K * r₀
  have hdiff_ball : ∀ Z ∈ Metric.ball X_star r₀, DifferentiableAt ℝ H Z := fun Z hZ ↦
    hH_diff.differentiableAt (hU_open.mem_nhds (hr₀_sub hZ))
  have hbound_fderiv : ∀ Z ∈ Metric.ball X_star r₀, ∀ E : Matrix (Fin n) (Fin k) 𝕜,
      ‖fderiv ℝ H Z E‖ ≤ L_H * ‖E‖ := fun Z hZ E ↦ by
    have hdist : ‖Z - X_star‖ ≤ r₀ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hZ).le
    calc ‖fderiv ℝ H Z E‖
        ≤ ‖fderiv ℝ H X_star E‖ + ‖fderiv ℝ H Z E - fderiv ℝ H X_star E‖ := norm_le_insert' _ _
      _ ≤ M₀ * ‖E‖ + K * ‖Z - X_star‖ * ‖E‖ :=
          add_le_add (hM₀_bound E) (hK_lip Z (hr₀_sub hZ) X_star hX_U E)
      _ ≤ M₀ * ‖E‖ + K * r₀ * ‖E‖ := by gcongr
      _ = L_H * ‖E‖ := by ring
  refine ⟨r₀, hr₀_pos, K, hK_nn, M₀, hM₀_pos, L_H, by positivity, hdiff_ball, hM₀_bound,
    fun X hX Y hY E ↦ hK_lip X (hr₀_sub hX) Y (hr₀_sub hY) E,
    fun X hX Y hY ↦ norm_image_sub_le_of_norm_fderiv_apply_le (convex_ball X_star r₀)
      hdiff_ball hbound_fderiv hX hY⟩

/-- **Uniform open-neighborhood invertibility and bounded inverse**: around a QSPD solution
`(X_star, Λ_star)`, there exist an open neighborhood `W` and a constant `C_inv > 0` such that
`newtonLinearMap H X Λ` is bijective and `‖p‖ ≤ C_inv * ‖newtonLinearMap H X Λ p‖` for all
`(X, Λ) ∈ W` and all `p`. -/
theorem exists_nhds_bijective_and_norm_le_newtonLinearMap {n k : ℕ} {hk₀ : 0 < k} {hk : k < n}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} {X_star : Matrix (Fin n) (Fin k) 𝕜}
    {X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜} {Λ_star : Matrix (Fin k) (Fin k) 𝕜}
    (hq : IsQSPD hk₀ hk H hH X_star X_perp Λ_star) :
    ∃ W : Set (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜),
      IsOpen W ∧ (X_star, Λ_star) ∈ W ∧
        ∃ C_inv > 0, ∀ p ∈ W,
          Function.Bijective (newtonLinearMap H p.1 p.2) ∧
            ∀ q, ‖q‖ ≤ C_inv * ‖newtonLinearMap H p.1 p.2 q‖ := by
  have hbij := newtonOp_bijective_of_isQSPD hq
  let e_star : (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) ≃L[ℝ]
      (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :=
    (LinearEquiv.ofBijective (newtonLinearMap H X_star Λ_star)
      hbij).toContinuousLinearEquivOfContinuous
      (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨C₀, hC₀_pos, hC₀_op⟩ :=
    SemilinearMapClass.bound_of_continuous e_star.symm e_star.symm.continuous
  have hC₀_bound : ∀ q, ‖q‖ ≤ C₀ * ‖newtonLinearMap H X_star Λ_star q‖ := fun q ↦ by
    have hinv : e_star.symm (newtonLinearMap H X_star Λ_star q) = q := e_star.symm_apply_apply q
    calc ‖q‖ = ‖e_star.symm (newtonLinearMap H X_star Λ_star q)‖ := by rw [hinv]
      _ ≤ C₀ * ‖newtonLinearMap H X_star Λ_star q‖ := hC₀_op _
  obtain ⟨r₀, hr₀_pos, K, hK_nn, M₀, _, L_H, hL_H_nn, _, hM₀_bound, hK_lip, hH_lip⟩ :=
    exists_ball_lipschitz_H_of_isQSPD hq
  set M_L : ℝ := K * (‖X_star‖ + r₀) + M₀ + L_H + 2
  have hM_L_pos : 0 < M_L := by positivity
  set r_X : ℝ := min r₀ (1 / (4 * (C₀ + 1) * M_L))
  set r_Λ : ℝ := 1 / (4 * (C₀ + 1))
  have hr_X_pos : 0 < r_X := lt_min hr₀_pos (by positivity)
  let W : Set (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :=
    Metric.ball X_star r_X ×ˢ Metric.ball Λ_star r_Λ
  refine ⟨W, Metric.isOpen_ball.prod Metric.isOpen_ball,
    ⟨Metric.mem_ball_self hr_X_pos, Metric.mem_ball_self (by positivity)⟩,
    2 * C₀ + 1, by positivity, ?_⟩
  rintro ⟨X, Λ⟩ ⟨hX_W, hΛ_W⟩
  have hX_ball : X ∈ Metric.ball X_star r₀ := Metric.ball_subset_ball (min_le_left _ _) hX_W
  have hX_star_ball : X_star ∈ Metric.ball X_star r₀ := Metric.mem_ball_self hr₀_pos
  have hX_norm : ‖X‖ ≤ ‖X_star‖ + r₀ := by
    have hdist : ‖X - X_star‖ ≤ r₀ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hX_ball).le
    have htri := norm_le_insert' X X_star
    linarith
  have hdiff_bound : ∀ q, ‖newtonLinearMap H X Λ q - newtonLinearMap H X_star Λ_star q‖ ≤
      (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) * ‖q‖ := by
    rintro ⟨dX, dL⟩
    have hdX_le : ‖dX‖ ≤ ‖(dX, dL)‖ := le_max_left _ _
    have hdL_le : ‖dL‖ ≤ ‖(dX, dL)‖ := le_max_right _ _
    have hfst : ‖(newtonLinearMap H X Λ (dX, dL)).1 -
        (newtonLinearMap H X_star Λ_star (dX, dL)).1‖ ≤
        (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) * ‖(dX, dL)‖ := by
      simp only [newtonLinearMap_apply, newtonOp_def]
      rw [show (fderiv ℝ H X dX * X + H X * dX - dX * Λ - X * dL) -
          (fderiv ℝ H X_star dX * X_star + H X_star * dX - dX * Λ_star - X_star * dL) =
          ((fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X + fderiv ℝ H X_star dX * (X - X_star)) +
            (H X - H X_star) * dX - dX * (Λ - Λ_star) - (X - X_star) * dL by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
      have h1 : ‖(fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X‖ ≤
          K * ‖X - X_star‖ * (‖X_star‖ + r₀) * ‖(dX, dL)‖ := by
        calc ‖(fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X‖
            ≤ ‖fderiv ℝ H X dX - fderiv ℝ H X_star dX‖ * ‖X‖ := frobenius_norm_mul _ _
          _ ≤ (K * ‖X - X_star‖ * ‖dX‖) * (‖X_star‖ + r₀) :=
              mul_le_mul (hK_lip X hX_ball X_star hX_star_ball dX) hX_norm (norm_nonneg _)
                (by positivity)
          _ ≤ (K * ‖X - X_star‖ * ‖(dX, dL)‖) * (‖X_star‖ + r₀) := by gcongr
          _ = K * ‖X - X_star‖ * (‖X_star‖ + r₀) * ‖(dX, dL)‖ := by ring
      have h2 : ‖fderiv ℝ H X_star dX * (X - X_star)‖ ≤ M₀ * ‖X - X_star‖ * ‖(dX, dL)‖ := by
        calc ‖fderiv ℝ H X_star dX * (X - X_star)‖
            ≤ ‖fderiv ℝ H X_star dX‖ * ‖X - X_star‖ := frobenius_norm_mul _ _
          _ ≤ (M₀ * ‖dX‖) * ‖X - X_star‖ :=
              mul_le_mul_of_nonneg_right (hM₀_bound dX) (norm_nonneg _)
          _ ≤ (M₀ * ‖(dX, dL)‖) * ‖X - X_star‖ := by gcongr
          _ = M₀ * ‖X - X_star‖ * ‖(dX, dL)‖ := by ring
      have h3 : ‖(H X - H X_star) * dX‖ ≤ L_H * ‖X - X_star‖ * ‖(dX, dL)‖ := by
        calc ‖(H X - H X_star) * dX‖
            ≤ ‖H X - H X_star‖ * ‖dX‖ := frobenius_norm_mul _ _
          _ ≤ (L_H * ‖X - X_star‖) * ‖dX‖ :=
              mul_le_mul_of_nonneg_right (hH_lip X_star hX_star_ball X hX_ball) (norm_nonneg _)
          _ ≤ L_H * ‖X - X_star‖ * ‖(dX, dL)‖ := by gcongr
      have h4 : ‖dX * (Λ - Λ_star)‖ ≤ ‖Λ - Λ_star‖ * ‖(dX, dL)‖ :=
        (frobenius_norm_mul _ _).trans ((mul_le_mul_of_nonneg_right hdX_le (norm_nonneg _)).trans_eq
          (mul_comm _ _))
      have h5 : ‖(X - X_star) * dL‖ ≤ ‖X - X_star‖ * ‖(dX, dL)‖ :=
        (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left hdL_le (norm_nonneg _))
      have htri1 := norm_sub_le
        ((fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X + fderiv ℝ H X_star dX * (X - X_star) +
          (H X - H X_star) * dX - dX * (Λ - Λ_star)) ((X - X_star) * dL)
      have htri2 := norm_sub_le
        ((fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X + fderiv ℝ H X_star dX * (X - X_star) +
          (H X - H X_star) * dX) (dX * (Λ - Λ_star))
      have htri3 := norm_add_le
        ((fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X + fderiv ℝ H X_star dX * (X - X_star))
        ((H X - H X_star) * dX)
      have htri4 := norm_add_le
        ((fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X) (fderiv ℝ H X_star dX * (X - X_star))
      calc ‖((fderiv ℝ H X dX - fderiv ℝ H X_star dX) * X +
              fderiv ℝ H X_star dX * (X - X_star)) +
              (H X - H X_star) * dX - dX * (Λ - Λ_star) - (X - X_star) * dL‖
          ≤ K * ‖X - X_star‖ * (‖X_star‖ + r₀) * ‖(dX, dL)‖ +
              M₀ * ‖X - X_star‖ * ‖(dX, dL)‖ + L_H * ‖X - X_star‖ * ‖(dX, dL)‖ +
              ‖Λ - Λ_star‖ * ‖(dX, dL)‖ + 2 * (‖X - X_star‖ * ‖(dX, dL)‖) := by
            linarith [htri1, htri2, htri3, htri4, h1, h2, h3, h4, h5,
              mul_nonneg (norm_nonneg (X - X_star)) (norm_nonneg (dX, dL))]
        _ = (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) * ‖(dX, dL)‖ := by dsimp [M_L]; ring
    have hsnd : ‖(newtonLinearMap H X Λ (dX, dL)).2 -
        (newtonLinearMap H X_star Λ_star (dX, dL)).2‖ ≤
        (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) * ‖(dX, dL)‖ := by
      simp only [newtonLinearMap_apply, newtonOp_def]
      rw [show -(Xᴴ * dX) - -(X_starᴴ * dX) = (X_star - X)ᴴ * dX by
        rw [conjTranspose_sub, Matrix.sub_mul]; abel]
      have hbase : ‖(X_star - X)ᴴ * dX‖ ≤ ‖X - X_star‖ * ‖(dX, dL)‖ := by
        calc ‖(X_star - X)ᴴ * dX‖ ≤ ‖(X_star - X)ᴴ‖ * ‖dX‖ := frobenius_norm_mul _ _
          _ = ‖X - X_star‖ * ‖dX‖ := by rw [frobenius_norm_conjTranspose, norm_sub_rev]
          _ ≤ ‖X - X_star‖ * ‖(dX, dL)‖ := by gcongr
      have hnn1 : 0 ≤ ‖X - X_star‖ * ‖(dX, dL)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnn2 : 0 ≤ ‖Λ - Λ_star‖ * ‖(dX, dL)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hML_ge : 1 ≤ M_L := by
        dsimp [M_L]; linarith [mul_nonneg hK_nn (add_nonneg (norm_nonneg X_star) hr₀_pos.le),
          hM₀_bound, hL_H_nn]
      calc ‖(X_star - X)ᴴ * dX‖ ≤ 1 * (‖X - X_star‖ * ‖(dX, dL)‖) := by simpa using hbase
        _ ≤ M_L * (‖X - X_star‖ * ‖(dX, dL)‖) := mul_le_mul_of_nonneg_right hML_ge hnn1
        _ ≤ M_L * ‖X - X_star‖ * ‖(dX, dL)‖ + ‖Λ - Λ_star‖ * ‖(dX, dL)‖ := by linarith
        _ = (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) * ‖(dX, dL)‖ := by ring
    exact max_le hfst hsnd
  have hsmall : C₀ * (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) ≤ 1 / 2 := by
    have hX_lt : ‖X - X_star‖ < 1 / (4 * (C₀ + 1) * M_L) := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hX_W).trans_le (min_le_right _ _)
    have hΛ_lt : ‖Λ - Λ_star‖ < 1 / (4 * (C₀ + 1)) := by
      have h := Metric.mem_ball.mp hΛ_W; rw [dist_eq_norm] at h; exact h
    have h1 : M_L * ‖X - X_star‖ ≤ 1 / (4 * (C₀ + 1)) := by
      have h := (mul_lt_mul_of_pos_left hX_lt hM_L_pos).le
      exact h.trans_eq (by field_simp [hM_L_pos.ne'])
    have hsum : M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖ ≤ 1 / (2 * (C₀ + 1)) :=
      (add_le_add h1 hΛ_lt.le).trans_eq (by field_simp; ring)
    calc C₀ * (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖)
        ≤ C₀ * (1 / (2 * (C₀ + 1))) := mul_le_mul_of_nonneg_left hsum hC₀_pos.le
      _ ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hnorm_le : ∀ q, ‖q‖ ≤ (2 * C₀ + 1) * ‖newtonLinearMap H X Λ q‖ := fun q ↦ by
    have h3 : ‖q‖ ≤ C₀ * ‖newtonLinearMap H X Λ q‖ + (1 / 2) * ‖q‖ := by
      calc ‖q‖ ≤ C₀ * ‖newtonLinearMap H X_star Λ_star q‖ := hC₀_bound q
        _ ≤ C₀ * (‖newtonLinearMap H X Λ q‖ +
              ‖newtonLinearMap H X Λ q - newtonLinearMap H X_star Λ_star q‖) :=
            mul_le_mul_of_nonneg_left (norm_le_insert _ _) hC₀_pos.le
        _ ≤ C₀ * (‖newtonLinearMap H X Λ q‖ +
              (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖) * ‖q‖) := by gcongr; exact hdiff_bound q
        _ = C₀ * ‖newtonLinearMap H X Λ q‖ +
              (C₀ * (M_L * ‖X - X_star‖ + ‖Λ - Λ_star‖)) * ‖q‖ := by ring
        _ ≤ C₀ * ‖newtonLinearMap H X Λ q‖ + (1 / 2) * ‖q‖ := by gcongr
    have hhalf : ‖q‖ ≤ 2 * C₀ * ‖newtonLinearMap H X Λ q‖ := by linarith
    exact hhalf.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨?_, hnorm_le⟩
  have hinj : Function.Injective (newtonLinearMap H X Λ) := by
    rw [injective_iff_map_eq_zero]
    intro q hq0
    have hle0 := hnorm_le q; rw [hq0, norm_zero, mul_zero] at hle0
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg q))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end NewtonInvertibility

/-! ### Local Quadratic Convergence (`thm:convergence(b)`) -/

section LocalQuadraticConvergence

variable {𝕜 : Type*} [RCLike 𝕜]

private def stdBasisMat {n k : ℕ} (i : Fin n) (j : Fin k) (c : 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then c else 0

private lemma eq_sum_stdBasisMat {n k : ℕ} (E : Matrix (Fin n) (Fin k) 𝕜) :
    E = ∑ p : Fin n × Fin k,
      (RCLike.re (E p.1 p.2) • stdBasisMat p.1 p.2 1 +
        RCLike.im (E p.1 p.2) • stdBasisMat p.1 p.2 RCLike.I) := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)
    (fun p _ hp ↦ by
      have hne : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
      simp [stdBasisMat, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, stdBasisMat,
    Matrix.of_apply, and_self, ↓reduceIte, mul_one]
  exact (RCLike.re_add_im (E i j)).symm

private lemma exists_ball_lipschitz_orth {n k : ℕ} {X_star : Matrix (Fin n) (Fin k) 𝕜}
    (hX_star : X_star ∈ stiefelSet 𝕜 n k) :
    ∃ r_orth > 0, ∃ L_orth ≥ 0,
      (∀ A ∈ Metric.ball X_star r_orth, (Aᴴ * A).PosDef) ∧
      (∀ A ∈ Metric.ball X_star r_orth, ∀ B ∈ Metric.ball X_star r_orth,
        ‖orth A - orth B‖ ≤ L_orth * ‖A - B‖) := by
  have hpos_star : (X_starᴴ * X_star).PosDef := by
    rw [conjTranspose_mul_self_of_mem_stiefelSet hX_star]; exact PosDef.one
  have hopen := isOpen_posDef_conjTranspose_mul (𝕜 := 𝕜) (n := n) (k := k)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen X_star hpos_star
  have hcont_at : ContinuousAt (fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _)) X_star :=
    (contDiffOn_orth.contDiffAt (hopen.mem_nhds hpos_star)).continuousAt_fderiv (by simp)
  let basisVec : Fin n × Fin k × Bool → Matrix (Fin n) (Fin k) 𝕜 := fun p ↦
    if p.2.2 then stdBasisMat p.1 p.2.1 1 else stdBasisMat p.1 p.2.1 RCLike.I
  have h_all : ∀ᶠ Z in 𝓝 X_star, ∀ p ∈ (Finset.univ : Finset (Fin n × Fin k × Bool)),
      ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) Z (basisVec p)‖ <
        ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) X_star (basisVec p)‖ + 1 :=
    (Filter.eventually_all_finset _).mpr fun p _ ↦
      ((hcont_at.clm_apply continuousAt_const).norm).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.mem_nhds_iff.mp h_all
  set r_orth : ℝ := min r₁ r₂
  set L_orth : ℝ := ∑ p : Fin n × Fin k × Bool,
    (‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) X_star (basisVec p)‖ + 1)
  refine ⟨r_orth, lt_min hr₁_pos hr₂_pos, L_orth, Finset.sum_nonneg fun p _ ↦ by positivity,
    fun A hA ↦ hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hA), ?_⟩
  have hbound_orth : ∀ Z ∈ Metric.ball X_star r_orth, ∀ E : Matrix (Fin n) (Fin k) 𝕜,
      ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) Z E‖ ≤ L_orth * ‖E‖ := fun Z hZ E ↦ by
    have hp_bound : ∀ p : Fin n × Fin k × Bool,
        ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) Z (basisVec p)‖ ≤
          ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) X_star (basisVec p)‖ + 1 := fun p ↦
      (hr₂_bound (Metric.ball_subset_ball (min_le_right _ _) hZ) p (Finset.mem_univ p)).le
    have hre_le : ∀ i j, |RCLike.re (E i j)| ≤ ‖E‖ := fun i j ↦
      (RCLike.abs_re_le_norm (E i j)).trans (norm_apply_le_frobenius_norm E i j)
    have him_le : ∀ i j, |RCLike.im (E i j)| ≤ ‖E‖ := fun i j ↦
      (RCLike.abs_im_le_norm (E i j)).trans (norm_apply_le_frobenius_norm E i j)
    calc ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) Z E‖
        = ‖∑ p : Fin n × Fin k, fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) Z
            (RCLike.re (E p.1 p.2) • stdBasisMat p.1 p.2 1 +
              RCLike.im (E p.1 p.2) • stdBasisMat p.1 p.2 RCLike.I)‖ := by
          conv_lhs => rw [eq_sum_stdBasisMat E, map_sum]
      _ ≤ ∑ p : Fin n × Fin k, ‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) Z
            (RCLike.re (E p.1 p.2) • stdBasisMat p.1 p.2 1 +
              RCLike.im (E p.1 p.2) • stdBasisMat p.1 p.2 RCLike.I)‖ := norm_sum_le _ _
      _ ≤ ∑ p : Fin n × Fin k,
            ((‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) X_star
                (basisVec (p.1, p.2, true))‖ + 1) * ‖E‖ +
             (‖fderiv ℝ (orth : Matrix (Fin n) (Fin k) 𝕜 → _) X_star
                (basisVec (p.1, p.2, false))‖ + 1) * ‖E‖) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [map_add, map_smul, map_smul]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, mul_comm _ ‖E‖]
            exact mul_le_mul (hre_le p.1 p.2) (hp_bound (p.1, p.2, true))
              (norm_nonneg _) (norm_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs, mul_comm _ ‖E‖]
            exact mul_le_mul (him_le p.1 p.2) (hp_bound (p.1, p.2, false))
              (norm_nonneg _) (norm_nonneg _)
      _ = L_orth * ‖E‖ := by
          simp_rw [← add_mul, ← Finset.sum_mul]; congr 1; dsimp [L_orth]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_prod_type]; simp [add_comm]
  exact fun A hA B hB ↦ norm_image_sub_le_of_norm_fderiv_apply_le (convex_ball X_star r_orth)
    (fun Z hZ ↦ differentiableAt_orth (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hZ)))
    hbound_orth hB hA

/-- **Theorem 1(b), aligned version**: given a QSPD solution `(X_star, Λ_star)` and `0 ≤ C_Λ`,
there exist `δ > 0` and `C > 0` such that for any `X ∈ stiefelSet 𝕜 n k` and `Λ` with
`(Xᴴ * X_star).PosDef`, `canonAngleNorm X X_star < δ`, and
`‖Λ - Xᴴ * H X * X‖ ≤ C_Λ * canonAngleNorm X X_star`, the Newton operator `newtonLinearMap H X Λ`
is bijective, the unique Newton correction `(dX, dL)` keeps `(X + dX)ᴴ * (X + dX)` positive
definite, and `orth (X + dX)` converges quadratically to `X_star` in both Frobenius norm and
canonical angle norm. -/
theorem newton_local_quadratic_convergence_aligned {n k : ℕ} {hk₀ : 0 < k} {hk : k < n}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} {X_star : Matrix (Fin n) (Fin k) 𝕜}
    {X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜} {Λ_star : Matrix (Fin k) (Fin k) 𝕜}
    (hq : IsQSPD hk₀ hk H hH X_star X_perp Λ_star) {C_Λ : ℝ} (hC_Λ : 0 ≤ C_Λ) :
    ∃ δ > 0, ∃ C > 0,
      ∀ (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜),
        X ∈ stiefelSet 𝕜 n k → (Xᴴ * X_star).PosDef →
        canonAngleNorm X X_star < δ →
        ‖Λ - Xᴴ * H X * X‖ ≤ C_Λ * canonAngleNorm X X_star →
        Function.Bijective (newtonLinearMap H X Λ) ∧
          ∀ (dX : Matrix (Fin n) (Fin k) 𝕜) (dL : Matrix (Fin k) (Fin k) 𝕜),
            newtonLinearMap H X Λ (dX, dL) = nepvNewtonRHS H X Λ →
            ((X + dX)ᴴ * (X + dX)).PosDef ∧
              ‖orth (X + dX) - X_star‖ ≤ C * canonAngleNorm X X_star ^ 2 ∧
              canonAngleNorm (orth (X + dX)) X_star ≤ C * canonAngleNorm X X_star ^ 2 := by
  have hsol_star := isLowestNEPvSol_isNEPvSol hq.isLowest
  have hX_star_st : X_star ∈ stiefelSet 𝕜 n k := hsol_star.1
  have hNEPv_star : H X_star * X_star = X_star * Λ_star := hsol_star.2
  have hΛ_star_eq : Λ_star = X_starᴴ * H X_star * X_star := hsol_star.rayleigh_eq
  obtain ⟨r₀, hr₀_pos, K, hK_nn, _, _, L_H, hL_H_nn, hdiff_ball, _, hK_lip, hH_lip⟩ :=
    exists_ball_lipschitz_H_of_isQSPD hq
  obtain ⟨W, hW_open, hW_mem, C_inv, hC_inv_pos, hW_spec⟩ :=
    exists_nhds_bijective_and_norm_le_newtonLinearMap hq
  obtain ⟨r_W, hr_W_pos, hr_W_sub⟩ := Metric.isOpen_iff.mp hW_open (X_star, Λ_star) hW_mem
  obtain ⟨r_orth, hr_orth_pos, L_orth, hL_orth_nn, hpos_orth, h_orth_lip⟩ :=
    exists_ball_lipschitz_orth hX_star_st
  have hX_star_norm : ‖X_star‖ = Real.sqrt k := by
    rw [← Real.sqrt_sq (norm_nonneg X_star), frobenius_norm_sq_of_mem_stiefelSet hX_star_st]
  set H_bound : ℝ := ‖H X_star‖ + L_H * r₀
  set C_R : ℝ := ‖H X_star‖ * Real.sqrt k + Real.sqrt k * L_H * Real.sqrt k +
    Real.sqrt k * H_bound
  set C_D : ℝ := 3 * C_R + C_Λ
  set C_res : ℝ := 4 * K * Real.sqrt k + 4 * L_H + 2 * C_D +
    2 * (L_H * (Real.sqrt k + r₀) + ‖H X_star‖ + ‖Λ_star‖)
  set C_step : ℝ := C_inv * C_res
  set C_main : ℝ := L_orth * C_step
  set C : ℝ := max (Real.pi / 2 * C_main) (max C_main 1)
  set r_min : ℝ := min (min r₀ r_W) r_orth
  have hH_bound_nn : 0 ≤ H_bound := (by positivity); have hC_R_nn : 0 ≤ C_R := (by positivity)
  have hC_D_nn : 0 ≤ C_D := (by positivity); have hC_res_nn : 0 ≤ C_res := (by positivity)
  have hC_step_nn : 0 ≤ C_step := by positivity
  have hr_min_pos : 0 < r_min := lt_min (lt_min hr₀_pos hr_W_pos) hr_orth_pos
  set δ : ℝ := min (1 / 2)
    (min (r_min / 6) (min (r_W / (C_D + 1)) (Real.sqrt (r_min / (2 * (C_step + 2))))))
  refine ⟨δ, lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (Real.sqrt_pos.mpr (by positivity)))), C,
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun X Λ hX_st hC_pos hθ_lt hΛ_bound ↦ ?_⟩
  set θ : ℝ := canonAngleNorm X X_star
  have hθ_nn : 0 ≤ θ := canonAngleNorm_nonneg X X_star
  have hθ_half : θ ≤ 1 / 2 := hθ_lt.le.trans (min_le_left _ _)
  have hθ_6rmin : 6 * θ < r_min := by
    linarith [hθ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hθ_rmin : 3 * θ < r_min := by linarith
  have hθ_rW : C_D * θ < r_W := by
    have h1 : θ < r_W / (C_D + 1) :=
      hθ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rcases eq_or_lt_of_le hC_D_nn with h0 | hpos
    · rw [← h0, zero_mul]; exact hr_W_pos
    · refine (mul_lt_mul_of_pos_left h1 hpos).trans_le ?_
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [hr_W_pos]
  have hθ_quad : (C_step + 2) * θ ^ 2 < r_min := by
    have h1 : θ < Real.sqrt (r_min / (2 * (C_step + 2))) :=
      hθ_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsq : θ ^ 2 < r_min / (2 * (C_step + 2)) := by
      have := pow_lt_pow_left₀ h1 hθ_nn two_ne_zero; rwa [Real.sq_sqrt (by positivity)] at this
    have hmul := mul_lt_mul_of_pos_left hsq (by positivity : 0 < C_step + 2)
    have hid : (C_step + 2) * (r_min / (2 * (C_step + 2))) = r_min / 2 := by field_simp
    linarith
  obtain ⟨hXE, hX_star_orth, hE_le, hX_star_XE, hX_star_X⟩ :=
    aligned_correction_bounds_of_canonAngleNorm_le hX_st hX_star_st hC_pos hθ_half
  set E_star : Matrix (Fin n) (Fin k) 𝕜 := X_star * (Xᴴ * X_star)⁻¹ - X
  set D_star : Matrix (Fin k) (Fin k) 𝕜 := Λ_star - Λ
  set Z_star : Matrix (Fin n) (Fin k) 𝕜 := X + E_star
  have hX_norm_eq : ‖X‖ = Real.sqrt k := by
    rw [← Real.sqrt_sq (norm_nonneg X), frobenius_norm_sq_of_mem_stiefelSet hX_st]
  have hX_ball_r0 : X ∈ Metric.ball X_star r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hX_star_X.trans_lt (hθ_rmin.trans_le (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hX_star_ball_r0 : X_star ∈ Metric.ball X_star r₀ := Metric.mem_ball_self hr₀_pos
  have hHX_norm : ‖H X‖ ≤ H_bound := by
    have hdist : ‖X - X_star‖ ≤ r₀ := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hX_ball_r0).le
    have htri := norm_le_insert' (H X) (H X_star)
    have hlip := hH_lip X_star hX_star_ball_r0 X hX_ball_r0
    have hmul : L_H * ‖X - X_star‖ ≤ L_H * r₀ := mul_le_mul_of_nonneg_left hdist hL_H_nn
    dsimp [H_bound]; linarith
  have hD_le : ‖D_star‖ ≤ C_D * θ := by
    have hsplit : D_star = (X_starᴴ * H X_star * X_star - Xᴴ * H X * X) - (Λ - Xᴴ * H X * X) := by
      dsimp [D_star]; rw [hΛ_star_eq]; abel
    have hray : X_starᴴ * H X_star * X_star - Xᴴ * H X * X =
        (X_star - X)ᴴ * H X_star * X_star + Xᴴ * (H X_star - H X) * X_star +
          Xᴴ * H X * (X_star - X) := by
      simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hray_norm : ‖X_starᴴ * H X_star * X_star - Xᴴ * H X * X‖ ≤ C_R * ‖X_star - X‖ := by
      rw [hray]
      have h1 : ‖(X_star - X)ᴴ * H X_star * X_star‖ ≤ ‖H X_star‖ * Real.sqrt k * ‖X_star - X‖ := by
        calc ‖(X_star - X)ᴴ * H X_star * X_star‖
            ≤ ‖(X_star - X)ᴴ * H X_star‖ * ‖X_star‖ := frobenius_norm_mul _ _
          _ ≤ (‖(X_star - X)ᴴ‖ * ‖H X_star‖) * ‖X_star‖ :=
              mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
          _ = ‖H X_star‖ * Real.sqrt k * ‖X_star - X‖ := by
              rw [frobenius_norm_conjTranspose, hX_star_norm]; ring
      have h2 : ‖Xᴴ * (H X_star - H X) * X_star‖ ≤
          Real.sqrt k * L_H * Real.sqrt k * ‖X_star - X‖ := by
        calc ‖Xᴴ * (H X_star - H X) * X_star‖
            ≤ ‖Xᴴ * (H X_star - H X)‖ * ‖X_star‖ := frobenius_norm_mul _ _
          _ ≤ (‖Xᴴ‖ * ‖H X_star - H X‖) * ‖X_star‖ :=
              mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
          _ ≤ (Real.sqrt k * (L_H * ‖X_star - X‖)) * Real.sqrt k := by
              rw [frobenius_norm_conjTranspose, hX_norm_eq, hX_star_norm]; gcongr
              exact hH_lip X hX_ball_r0 X_star hX_star_ball_r0
          _ = Real.sqrt k * L_H * Real.sqrt k * ‖X_star - X‖ := by ring
      have h3 : ‖Xᴴ * H X * (X_star - X)‖ ≤ Real.sqrt k * H_bound * ‖X_star - X‖ := by
        calc ‖Xᴴ * H X * (X_star - X)‖
            ≤ ‖Xᴴ * H X‖ * ‖X_star - X‖ := frobenius_norm_mul _ _
          _ ≤ (‖Xᴴ‖ * ‖H X‖) * ‖X_star - X‖ :=
              mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
          _ ≤ (Real.sqrt k * H_bound) * ‖X_star - X‖ := by
              rw [frobenius_norm_conjTranspose, hX_norm_eq]; gcongr
      have htri1 := norm_add_le ((X_star - X)ᴴ * H X_star * X_star + Xᴴ * (H X_star - H X) * X_star)
        (Xᴴ * H X * (X_star - X))
      have htri2 := norm_add_le ((X_star - X)ᴴ * H X_star * X_star) (Xᴴ * (H X_star - H X) * X_star)
      dsimp [C_R]; linarith
    calc ‖D_star‖ ≤ ‖X_starᴴ * H X_star * X_star - Xᴴ * H X * X‖ + ‖Λ - Xᴴ * H X * X‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ C_R * ‖X_star - X‖ + C_Λ * θ := add_le_add hray_norm hΛ_bound
      _ ≤ C_R * (3 * θ) + C_Λ * θ := by gcongr
      _ = C_D * θ := by dsimp [C_D]; ring
  have hXL_W : (X, Λ) ∈ W := by
    refine hr_W_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, norm_sub_rev]
      exact hX_star_X.trans_lt (hθ_rmin.trans_le (le_trans (min_le_left _ _) (min_le_right _ _)))
    · rw [dist_eq_norm, norm_sub_rev]
      exact hD_le.trans_lt hθ_rW
  obtain ⟨hbij, hinv_bound⟩ := hW_spec (X, Λ) hXL_W
  refine ⟨hbij, fun dX dL hsol ↦ ?_⟩
  have hZ_ball_rmin : Z_star ∈ Metric.ball X_star r_min := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    calc ‖X_star - Z_star‖ ≤ 2 * θ ^ 2 := hX_star_XE
      _ ≤ (C_step + 2) * θ ^ 2 := by nlinarith [hC_step_nn, sq_nonneg θ]
      _ < r_min := hθ_quad
  have hZ_ball_r0 : Z_star ∈ Metric.ball X_star r₀ :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hZ_ball_rmin
  have hZ_ball_orth : Z_star ∈ Metric.ball X_star r_orth :=
    Metric.ball_subset_ball (min_le_right _ _) hZ_ball_rmin
  have hZ_norm : ‖Z_star‖ ≤ Real.sqrt k + r₀ := by
    have hdist : ‖Z_star - X_star‖ ≤ r₀ := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hZ_ball_r0).le
    have htri := norm_le_insert' Z_star X_star; rw [hX_star_norm] at htri; linarith
  have h_taylor : ‖H Z_star - H X - fderiv ℝ H X E_star‖ ≤ K * ‖E_star‖ ^ 2 := by
    have hcb_sub : Metric.closedBall X ‖E_star‖ ⊆ Metric.ball X_star r₀ := fun W' hW' ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hW'; rw [Metric.mem_ball, dist_eq_norm]
      have hW'X : ‖W' - X‖ ≤ 2 * θ := hW'.trans hE_le
      have hXXstar : ‖X - X_star‖ ≤ 3 * θ := by simpa [norm_sub_rev] using hX_star_X
      calc ‖W' - X_star‖ ≤ ‖W' - X‖ + ‖X - X_star‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * θ + 3 * θ := add_le_add hW'X hXXstar
        _ < r_min := by linarith
        _ ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hZ_cb : Z_star ∈ Metric.closedBall X ‖E_star‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, show Z_star - X = E_star by dsimp [Z_star]; abel]
    have hbound_cb : ∀ W' ∈ Metric.closedBall X ‖E_star‖, ∀ E : Matrix (Fin n) (Fin k) 𝕜,
        ‖fderiv ℝ H W' E - fderiv ℝ H X E‖ ≤ (K * ‖E_star‖) * ‖E‖ := fun W' hW' E ↦ by
      have hWX : ‖W' - X‖ ≤ ‖E_star‖ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hW'
      calc ‖fderiv ℝ H W' E - fderiv ℝ H X E‖
          ≤ K * ‖W' - X‖ * ‖E‖ := hK_lip W' (hcb_sub hW') X hX_ball_r0 E
        _ ≤ (K * ‖E_star‖) * ‖E‖ := by gcongr
    have hmvt := norm_image_sub_fderiv_le_of_norm_fderiv_sub_le (convex_closedBall X ‖E_star‖)
      (fun W' hW' ↦ hdiff_ball W' (hcb_sub hW')) hbound_cb
      (Metric.mem_closedBall_self (norm_nonneg _)) hZ_cb
    rw [show Z_star - X = E_star by dsimp [Z_star]; abel] at hmvt; exact hmvt.trans_eq (by ring)
  have h_res_est : ‖newtonLinearMap H X Λ (E_star, D_star) - nepvNewtonRHS H X Λ‖ ≤
      C_res * θ ^ 2 := by
    have hfst : ‖(newtonLinearMap H X Λ (E_star, D_star)).1 - (nepvNewtonRHS H X Λ).1‖ ≤
        C_res * θ ^ 2 := by
      simp only [newtonLinearMap_apply, newtonOp_def, nepvNewtonRHS_def, nepvResidualMat_def]
      have hΛ_sub : Λ = Λ_star - D_star := by dsimp [D_star]; abel
      have hid : (fderiv ℝ H X E_star * X + H X * E_star - E_star * Λ - X * D_star) -
          -(H X * X - X * Λ) = (H Z_star * Z_star - Z_star * Λ_star) -
            (H Z_star - H X - fderiv ℝ H X E_star) * X -
            (H Z_star - H X) * E_star + E_star * D_star := by
        rw [hΛ_sub]; have hZmul : H Z_star * Z_star - Z_star * Λ_star =
            H Z_star * X + H Z_star * E_star - X * Λ_star - E_star * Λ_star := by
          change H Z_star * (X + E_star) - (X + E_star) * Λ_star = _
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
        rw [hZmul]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [hid]
      have hZX' : ‖Z_star - X_star‖ ≤ 2 * θ ^ 2 := by simpa [norm_sub_rev] using hX_star_XE
      have h_nepv_Z : ‖H Z_star * Z_star - Z_star * Λ_star‖ ≤
          (L_H * (Real.sqrt k + r₀) + ‖H X_star‖ + ‖Λ_star‖) * (2 * θ ^ 2) := by
        rw [show H Z_star * Z_star - Z_star * Λ_star =
            (H Z_star - H X_star) * Z_star + H X_star * (Z_star - X_star) -
              (Z_star - X_star) * Λ_star by
            simp only [Matrix.sub_mul, Matrix.mul_sub, hNEPv_star]; abel]
        have h1 : ‖(H Z_star - H X_star) * Z_star‖ ≤ L_H * (Real.sqrt k + r₀) * (2 * θ ^ 2) := by
          calc ‖(H Z_star - H X_star) * Z_star‖
              ≤ ‖H Z_star - H X_star‖ * ‖Z_star‖ := frobenius_norm_mul _ _
            _ ≤ (L_H * ‖Z_star - X_star‖) * (Real.sqrt k + r₀) :=
                mul_le_mul (hH_lip X_star hX_star_ball_r0 Z_star hZ_ball_r0) hZ_norm
                  (norm_nonneg _) (by positivity)
            _ ≤ (L_H * (2 * θ ^ 2)) * (Real.sqrt k + r₀) := by gcongr
            _ = L_H * (Real.sqrt k + r₀) * (2 * θ ^ 2) := by ring
        have h2 : ‖H X_star * (Z_star - X_star)‖ ≤ ‖H X_star‖ * (2 * θ ^ 2) :=
          (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left hZX' (norm_nonneg _))
        have h3 : ‖(Z_star - X_star) * Λ_star‖ ≤ ‖Λ_star‖ * (2 * θ ^ 2) :=
          (frobenius_norm_mul _ _).trans
            ((mul_le_mul_of_nonneg_right hZX' (norm_nonneg _)).trans_eq (mul_comm _ _))
        have htri1 := norm_sub_le ((H Z_star - H X_star) * Z_star + H X_star * (Z_star - X_star))
          ((Z_star - X_star) * Λ_star)
        have htri2 := norm_add_le ((H Z_star - H X_star) * Z_star) (H X_star * (Z_star - X_star))
        linarith
      have h_t2 : ‖(H Z_star - H X - fderiv ℝ H X E_star) * X‖ ≤ 4 * K * Real.sqrt k * θ ^ 2 := by
        calc ‖(H Z_star - H X - fderiv ℝ H X E_star) * X‖
            ≤ ‖H Z_star - H X - fderiv ℝ H X E_star‖ * ‖X‖ := frobenius_norm_mul _ _
          _ ≤ (K * ‖E_star‖ ^ 2) * Real.sqrt k := by
              rw [hX_norm_eq]; exact mul_le_mul_of_nonneg_right h_taylor (Real.sqrt_nonneg _)
          _ ≤ (K * (2 * θ) ^ 2) * Real.sqrt k := by gcongr
          _ = 4 * K * Real.sqrt k * θ ^ 2 := by ring
      have h_t3 : ‖(H Z_star - H X) * E_star‖ ≤ 4 * L_H * θ ^ 2 := by
        calc ‖(H Z_star - H X) * E_star‖
            ≤ ‖H Z_star - H X‖ * ‖E_star‖ := frobenius_norm_mul _ _
          _ ≤ (L_H * ‖Z_star - X‖) * ‖E_star‖ :=
              mul_le_mul_of_nonneg_right (hH_lip X hX_ball_r0 Z_star hZ_ball_r0) (norm_nonneg _)
          _ = L_H * ‖E_star‖ ^ 2 := by
              rw [show Z_star - X = E_star by dsimp [Z_star]; abel, sq]; ring
          _ ≤ L_H * (2 * θ) ^ 2 := by gcongr
          _ = 4 * L_H * θ ^ 2 := by ring
      have h_t4 : ‖E_star * D_star‖ ≤ 2 * C_D * θ ^ 2 :=
        (frobenius_norm_mul _ _).trans
          ((mul_le_mul hE_le hD_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have htri1 := norm_add_le
        (H Z_star * Z_star - Z_star * Λ_star - (H Z_star - H X - fderiv ℝ H X E_star) * X -
          (H Z_star - H X) * E_star) (E_star * D_star)
      have htri2 := norm_sub_le
        (H Z_star * Z_star - Z_star * Λ_star - (H Z_star - H X - fderiv ℝ H X E_star) * X)
        ((H Z_star - H X) * E_star)
      have htri3 := norm_sub_le
        (H Z_star * Z_star - Z_star * Λ_star) ((H Z_star - H X - fderiv ℝ H X E_star) * X)
      dsimp [C_res]; linarith
    have hsnd : ‖(newtonLinearMap H X Λ (E_star, D_star)).2 - (nepvNewtonRHS H X Λ).2‖ ≤
        C_res * θ ^ 2 := by
      simp only [newtonLinearMap_apply, newtonOp_def, nepvNewtonRHS_def, hXE, neg_zero, sub_self,
        norm_zero]; exact mul_nonneg hC_res_nn (sq_nonneg θ)
    exact max_le hfst hsnd
  have hstep_diff : ‖dX - E_star‖ ≤ C_step * θ ^ 2 := by
    have h1 := hinv_bound ((E_star, D_star) - (dX, dL))
    rw [map_sub, hsol] at h1
    have h3 : ‖dX - E_star‖ ≤ ‖(E_star, D_star) - (dX, dL)‖ := by
      rw [norm_sub_rev]; exact le_max_left ‖E_star - dX‖ ‖D_star - dL‖
    calc ‖dX - E_star‖ ≤ C_inv * ‖newtonLinearMap H X Λ (E_star, D_star) - nepvNewtonRHS H X Λ‖ :=
          h3.trans h1
      _ ≤ C_inv * (C_res * θ ^ 2) := mul_le_mul_of_nonneg_left h_res_est hC_inv_pos.le
      _ = C_step * θ ^ 2 := by dsimp [C_step]; ring
  have hXdX_ball : X + dX ∈ Metric.ball X_star r_orth := by
    rw [Metric.mem_ball, dist_eq_norm, show (X + dX) - X_star = (dX - E_star) + (Z_star - X_star) by
      dsimp [Z_star]; abel]
    have hZX' : ‖Z_star - X_star‖ ≤ 2 * θ ^ 2 := by simpa [norm_sub_rev] using hX_star_XE
    calc ‖(dX - E_star) + (Z_star - X_star)‖ ≤ ‖dX - E_star‖ + ‖Z_star - X_star‖ := norm_add_le _ _
      _ ≤ (C_step + 2) * θ ^ 2 := by linarith [hstep_diff, hZX']
      _ < r_orth := hθ_quad.trans_le (min_le_right _ _)
  have hpos_next : ((X + dX)ᴴ * (X + dX)).PosDef := hpos_orth (X + dX) hXdX_ball
  have hnext_st : orth (X + dX) ∈ stiefelSet 𝕜 n k := orth_mem_stiefelSet' hpos_next
  have hnext_main : ‖orth (X + dX) - X_star‖ ≤ C_main * θ ^ 2 := by
    have hle_orth := h_orth_lip (X + dX) hXdX_ball Z_star hZ_ball_orth
    rw [← hX_star_orth, show (X + dX) - Z_star = dX - E_star by dsimp [Z_star]; abel] at hle_orth
    exact hle_orth.trans ((mul_le_mul_of_nonneg_left hstep_diff hL_orth_nn).trans_eq
      (by dsimp [C_main]; ring))
  have hnext_norm : ‖orth (X + dX) - X_star‖ ≤ C * θ ^ 2 :=
    hnext_main.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg θ))
  have hnext_angle : canonAngleNorm (orth (X + dX)) X_star ≤ C * θ ^ 2 := by
    calc canonAngleNorm (orth (X + dX)) X_star
        ≤ (Real.pi / 2) * ‖orth (X + dX) - X_star‖ := by
          rw [norm_sub_rev]; exact canonAngleNorm_le_pi_div_two_mul_norm_sub hnext_st hX_star_st
      _ ≤ (Real.pi / 2 * C_main) * θ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnext_main (by positivity)
      _ ≤ C * θ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg θ)
  exact ⟨hpos_next, hnext_norm, hnext_angle⟩

private lemma det_conjTranspose_mul_ne_zero_of_frobenius_perp_lt_one {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hY : Y ∈ stiefelSet 𝕜 n k)
    (hlt : ‖(1 - X * Xᴴ) * Y‖ < 1) : (Xᴴ * Y).det ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv0, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  set vL : EuclideanSpace 𝕜 (Fin k) := WithLp.toLp 2 v
  have hvL0 : vL ≠ 0 := fun h ↦ hv0
    (by ext i; exact congrArg (fun u : EuclideanSpace 𝕜 (Fin k) ↦ u i) h)
  have hnv : 0 < ‖vL‖ := norm_pos_iff.mpr hvL0
  set w : EuclideanSpace 𝕜 (Fin k) := (‖vL‖⁻¹ : 𝕜) • vL
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
  have hw_ker : Matrix.toEuclideanLin (Xᴴ * Y) w = 0 := by
    change Matrix.toEuclideanLin (Xᴴ * Y) ((‖vL‖⁻¹ : 𝕜) • vL) = 0
    have hmul : Matrix.toEuclideanLin (Xᴴ * Y) vL = 0 := by
      ext i; change ((Xᴴ * Y) *ᵥ v) i = 0; rw [hv_eq, Pi.zero_apply]
    rw [map_smul, hmul, smul_zero]
  have hYw_norm : ‖Matrix.toEuclideanLin Y w‖ = 1 := by
    have hsq : ((‖Matrix.toEuclideanLin Y w‖ ^ 2 : ℝ) : 𝕜) = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← inner_conjTranspose_mul_basis Y w, conjTranspose_mul_self_of_mem_stiefelSet hY]
      simp [Matrix.toEuclideanLin, inner_self_eq_norm_sq_to_K]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (RCLike.ofReal_injective hsq)).trans hw_norm
  have hperp_w : Matrix.toEuclideanLin ((1 - X * Xᴴ) * Y) w = Matrix.toEuclideanLin Y w := by
    rw [show (1 - X * Xᴴ) * Y = Y - X * (Xᴴ * Y) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc],
      map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, hw_ker, map_zero, sub_zero]
  have hle_frob : ‖Matrix.toEuclideanLin ((1 - X * Xᴴ) * Y) w‖ ≤ ‖(1 - X * Xᴴ) * Y‖ * ‖w‖ := by
    set A := (1 - X * Xᴴ) * Y
    have hsq : ‖Matrix.toEuclideanLin A w‖ ^ 2 ≤ (‖A‖ * ‖w‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two]
      calc ∑ r : Fin n, ‖(Matrix.toEuclideanLin A w) r‖ ^ 2
          = ∑ r : Fin n, ‖∑ j : Fin k, A r j * w j‖ ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ by
              change ‖(A *ᵥ w.ofLp) r‖ ^ 2 = _; rw [Matrix.mulVec_apply_eq_sum]
        _ ≤ ∑ r : Fin n, (∑ j : Fin k, ‖A r j‖ * ‖w j‖) ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)) 2
        _ ≤ ∑ r : Fin n, (∑ j : Fin k, ‖A r j‖ ^ 2) * (∑ j : Fin k, ‖w j‖ ^ 2) :=
            Finset.sum_le_sum fun r _ ↦
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A r j‖) (fun j ↦ ‖w j‖)
        _ = (∑ r : Fin n, ∑ j : Fin k, ‖A r j‖ ^ 2) * ‖w‖ ^ 2 := by
            rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg A) (norm_nonneg w))).2
  rw [hperp_w, hYw_norm, hw_norm, mul_one] at hle_frob
  linarith

private lemma fderiv_mul_unitary_right' {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hInv : IsRightUnitaryInvariant H) {X : Matrix (Fin n) (Fin k) 𝕜}
    (hH : DifferentiableAt ℝ H X) {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) (E : Matrix (Fin n) (Fin k) 𝕜) :
    fderiv ℝ H (X * Q) E = fderiv ℝ H X (E * Qᴴ) := by
  have hQmul : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQinv_mem : Qᴴ ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']; simpa [star_eq_conjTranspose] using hQmul
  let R_Q : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
    let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
      { toFun := fun Y ↦ Y * Qᴴ
        map_add' := fun Y₁ Y₂ ↦ Matrix.add_mul Y₁ Y₂ Qᴴ
        map_smul' := fun r Y ↦ by simp [Matrix.smul_mul] }
    { L with cont := LinearMap.continuous_of_finiteDimensional L }
  have heq : H = fun Y ↦ H (R_Q Y) := by ext1 Y; exact (hInv Y Qᴴ hQinv_mem).symm
  have hR_at : R_Q (X * Q) = X := by simp [R_Q, Matrix.mul_assoc, hQmul]
  have hcomp : HasFDerivAt (fun Y ↦ H (R_Q Y)) ((fderiv ℝ H X).comp R_Q) (X * Q) :=
    (by simpa [hR_at] using hH.hasFDerivAt : HasFDerivAt H _ (R_Q (X * Q))).comp
      (X * Q) R_Q.hasFDerivAt
  have hcomp' : HasFDerivAt H ((fderiv ℝ H X).comp R_Q) (X * Q) := by convert hcomp using 1
  simpa [R_Q] using congrArg (fun L : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] _ ↦ L E) hcomp'.fderiv

/-- **Theorem 1(b) — Local quadratic convergence** (`thm:convergence`): given a QSPD solution
`(X_star, Λ_star)` of a right unitarily invariant `H` and `0 ≤ C_Λ`, there exist `δ > 0` and
`C > 0` such that for any `X ∈ stiefelSet 𝕜 n k` and `Λ` with `canonAngleNorm X X_star < δ` and
`‖Λ - Xᴴ * H X * X‖ ≤ C_Λ * canonAngleNorm X X_star`, `newtonLinearMap H X Λ` is bijective,
the unique Newton correction `(dX, dL)` keeps `(X + dX)ᴴ * (X + dX)` positive definite, and
`canonAngleNorm (orth (X + dX)) X_star ≤ C * canonAngleNorm X X_star ^ 2`. -/
theorem newton_local_quadratic_convergence {n k : ℕ} {hk₀ : 0 < k} {hk : k < n}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} (hInv : IsRightUnitaryInvariant H)
    {X_star : Matrix (Fin n) (Fin k) 𝕜} {X_perp : Matrix (Fin n) (Fin (n - k)) 𝕜}
    {Λ_star : Matrix (Fin k) (Fin k) 𝕜}
    (hq : IsQSPD hk₀ hk H hH X_star X_perp Λ_star) {C_Λ : ℝ} (hC_Λ : 0 ≤ C_Λ) :
    ∃ δ > 0, ∃ C > 0,
      ∀ (X : Matrix (Fin n) (Fin k) 𝕜) (Λ : Matrix (Fin k) (Fin k) 𝕜),
        X ∈ stiefelSet 𝕜 n k → canonAngleNorm X X_star < δ →
        ‖Λ - Xᴴ * H X * X‖ ≤ C_Λ * canonAngleNorm X X_star →
        Function.Bijective (newtonLinearMap H X Λ) ∧
          ∀ (dX : Matrix (Fin n) (Fin k) 𝕜) (dL : Matrix (Fin k) (Fin k) 𝕜),
            newtonLinearMap H X Λ (dX, dL) = nepvNewtonRHS H X Λ →
            ((X + dX)ᴴ * (X + dX)).PosDef ∧
              canonAngleNorm (orth (X + dX)) X_star ≤ C * canonAngleNorm X X_star ^ 2 := by
  obtain ⟨δ_al, hδ_al_pos, C, hC_pos, hconv⟩ := newton_local_quadratic_convergence_aligned hq hC_Λ
  have hX_star_st : X_star ∈ stiefelSet 𝕜 n k := (isLowestNEPvSol_isNEPvSol hq.isLowest).1
  obtain ⟨r₀, hr₀_pos, _, _, _, _, _, _, hdiff_ball, _, _, _⟩ :=
    exists_ball_lipschitz_H_of_isQSPD hq
  set δ : ℝ := min δ_al (min (1 / 2) (r₀ / 4))
  refine ⟨δ, lt_min hδ_al_pos (lt_min (by norm_num) (by positivity)), C, hC_pos,
    fun X Λ hX_st hθ_lt hΛ_bound ↦ ?_⟩
  have hθ_lt_al : canonAngleNorm X X_star < δ_al := hθ_lt.trans_le (min_le_left _ _)
  have hθ_half : canonAngleNorm X X_star ≤ 1 / 2 :=
    (hθ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hθ_r0 : canonAngleNorm X X_star < r₀ / 4 :=
    hθ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hperp_lt_one : ‖(1 - X * Xᴴ) * X_star‖ < 1 :=
    (frobenius_perp_mul_le_canonAngleNorm hX_st hX_star_st).trans_lt
      (hθ_half.trans_lt (by norm_num))
  have hdet : (Xᴴ * X_star).det ≠ 0 :=
    det_conjTranspose_mul_ne_zero_of_frobenius_perp_lt_one hX_star_st hperp_lt_one
  set B : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * X_star
  have hB_unit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hdet.isUnit
  have hP_pos : (Bᴴ * B).PosDef :=
    PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_of_isUnit hB_unit)
  set Q : Matrix (Fin k) (Fin k) 𝕜 := orth B
  have hQ_st : Q ∈ stiefelSet 𝕜 k k := orth_mem_stiefelSet' hP_pos
  have hQ_mem : Q ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose] using conjTranspose_mul_self_of_mem_stiefelSet hQ_st
  have hQmul : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ_mem
  have hQmul' : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ_mem
  set X' : Matrix (Fin n) (Fin k) 𝕜 := X * Q
  set Λ' : Matrix (Fin k) (Fin k) 𝕜 := Qᴴ * Λ * Q
  have hX'_st : X' ∈ stiefelSet 𝕜 n k := mul_mem_stiefelSet hX_st hQ_mem
  have hX'X_star_pos : (X'ᴴ * X_star).PosDef := by
    have hPow_herm : ((Bᴴ * B) ^ (-(1 / 2 : ℝ))).IsHermitian := by
      rw [CFC.rpow_eq_cfc_real hP_pos.posSemidef.nonneg]
      exact isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc
    have hP_sp : IsStrictlyPositive (Bᴴ * B) := isStrictlyPositive_iff_posDef.2 hP_pos
    have hEq : X'ᴴ * X_star = (Bᴴ * B) ^ (1 / 2 : ℝ) := by
      calc X'ᴴ * X_star = (B * (Bᴴ * B) ^ (-(1 / 2 : ℝ)))ᴴ * B := by
            simp only [X', B, Q, orth_def, conjTranspose_mul, Matrix.mul_assoc]
        _ = ((Bᴴ * B) ^ (-(1 / 2 : ℝ)))ᴴ * (Bᴴ * B) := by rw [conjTranspose_mul, Matrix.mul_assoc]
        _ = (Bᴴ * B) ^ (-(1 / 2 : ℝ)) * (Bᴴ * B) ^ (1 : ℝ) := by
            rw [hPow_herm.eq, CFC.rpow_one (Bᴴ * B) hP_pos.posSemidef.nonneg]
        _ = (Bᴴ * B) ^ (-(1 / 2 : ℝ) + 1) := (CFC.rpow_add hP_sp.isUnit).symm
        _ = (Bᴴ * B) ^ (1 / 2 : ℝ) := by norm_num
    rw [hEq]
    have h4_sp : IsStrictlyPositive ((Bᴴ * B) ^ (1 / 4 : ℝ)) := by
      refine ⟨CFC.rpow_nonneg, ⟨⟨(Bᴴ * B) ^ (1 / 4 : ℝ), (Bᴴ * B) ^ (-(1 / 4 : ℝ)), ?_, ?_⟩, rfl⟩⟩
      · rw [← CFC.rpow_add hP_sp.isUnit, add_neg_cancel, CFC.rpow_zero _ hP_pos.posSemidef.nonneg]
      · rw [← CFC.rpow_add hP_sp.isUnit, neg_add_cancel, CFC.rpow_zero _ hP_pos.posSemidef.nonneg]
    have h4_herm : ((Bᴴ * B) ^ (1 / 4 : ℝ)).IsHermitian := by
      rw [CFC.rpow_eq_cfc_real hP_pos.posSemidef.nonneg]
      exact isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc
    rw [show (Bᴴ * B) ^ (1 / 2 : ℝ) = ((Bᴴ * B) ^ (1 / 4 : ℝ))ᴴ * ((Bᴴ * B) ^ (1 / 4 : ℝ)) by
      rw [h4_herm.eq, ← CFC.rpow_add hP_sp.isUnit]; norm_num]
    exact PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit h4_sp.isUnit)
  have hθ'_eq : canonAngleNorm X' X_star = canonAngleNorm X X_star :=
    canonAngleNorm_mul_unitary_left X X_star hQ_mem
  have hΛ'_bound : ‖Λ' - X'ᴴ * H X' * X'‖ ≤ C_Λ * canonAngleNorm X' X_star := by
    have hmat : Λ' - X'ᴴ * H X' * X' = Qᴴ * (Λ - Xᴴ * H X * X) * Q := by
      dsimp [Λ', X']; rw [hInv X Q hQ_mem, conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hnorm_Q : ∀ M : Matrix (Fin k) (Fin k) 𝕜, ‖Qᴴ * M * Q‖ = ‖M‖ := fun M ↦ by
      have hinner : (⟪Qᴴ * M * Q, Qᴴ * M * Q⟫_𝕜 : 𝕜) = (⟪M, M⟫_𝕜 : 𝕜) := by
        rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        calc (Qᴴ * (Mᴴ * Q) * (Qᴴ * M * Q)).trace
            = (Qᴴ * (Mᴴ * (Q * Qᴴ) * M) * Q).trace := by congr 1; simp only [Matrix.mul_assoc]
          _ = (Qᴴ * (Mᴴ * M) * Q).trace := by rw [hQmul, Matrix.mul_one]
          _ = ((Mᴴ * M) * (Q * Qᴴ)).trace := by
              rw [Matrix.mul_assoc Qᴴ (Mᴴ * M) Q, trace_mul_comm Qᴴ _,
                Matrix.mul_assoc (Mᴴ * M) Q Qᴴ]
          _ = (Mᴴ * M).trace := by rw [hQmul, Matrix.mul_one]
      have hsq : ((‖Qᴴ * M * Q‖ ^ 2 : ℝ) : 𝕜) = ((‖M‖ ^ 2 : ℝ) : 𝕜) := by
        simpa [← inner_self_eq_norm_sq_to_K] using hinner
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_injective hsq)
    rw [hmat, hnorm_Q, hθ'_eq]; exact hΛ_bound
  obtain ⟨hbij', hconv'⟩ := hconv X' Λ' hX'_st hX'X_star_pos (hθ'_eq.symm ▸ hθ_lt_al) hΛ'_bound
  have hX'_ball : X' ∈ Metric.ball X_star r₀ := by
    obtain ⟨_, _, _, _, hX'_dist⟩ := aligned_correction_bounds_of_canonAngleNorm_le
      hX'_st hX_star_st hX'X_star_pos (hθ'_eq.symm ▸ hθ_half)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; linarith [hX'_dist, hθ'_eq, hθ_r0]
  have hX'_diff : DifferentiableAt ℝ H X' := hdiff_ball X' hX'_ball
  have hX_diff : DifferentiableAt ℝ H X := by
    let R_Q : Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
      let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
        { toFun := fun Y ↦ Y * Q, map_add' := fun Y₁ Y₂ ↦ Matrix.add_mul Y₁ Y₂ Q,
          map_smul' := fun r Y ↦ by simp [Matrix.smul_mul] }
      { L with cont := LinearMap.continuous_of_finiteDimensional L }
    rw [show H = fun Y ↦ H (R_Q Y) by ext1 Y; exact (hInv Y Q hQ_mem).symm]
    exact hX'_diff.comp X R_Q.differentiableAt
  let Φ : (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) ≃
      (Matrix (Fin n) (Fin k) 𝕜 × Matrix (Fin k) (Fin k) 𝕜) :=
    { toFun := fun p ↦ (p.1 * Q, Qᴴ * p.2 * Q), invFun := fun p ↦ (p.1 * Qᴴ, Q * p.2 * Qᴴ)
      left_inv := fun ⟨dX, dL⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mul_assoc, hQmul, Matrix.mul_one])
        (by dsimp only; rw [show Q * (Qᴴ * dL * Q) * Qᴴ = (Q * Qᴴ) * dL * (Q * Qᴴ) by
          simp only [Matrix.mul_assoc], hQmul, Matrix.one_mul, Matrix.mul_one])
      right_inv := fun ⟨dX, dL⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mul_assoc, hQmul', Matrix.mul_one])
        (by dsimp only; rw [show Qᴴ * (Q * dL * Qᴴ) * Q = (Qᴴ * Q) * dL * (Qᴴ * Q) by
          simp only [Matrix.mul_assoc], hQmul', Matrix.one_mul, Matrix.mul_one]) }
  have h_op_conj : ∀ p, newtonLinearMap H X' Λ' (Φ p) = Φ (newtonLinearMap H X Λ p) := by
    rintro ⟨dX, dL⟩; refine Prod.ext ?_ ?_
    · change (newtonOp H X' Λ' (dX * Q, Qᴴ * dL * Q)).1 = (newtonOp H X Λ (dX, dL)).1 * Q
      simp only [newtonOp_def, X', Λ']
      rw [hInv X Q hQ_mem, fderiv_mul_unitary_right' hInv hX_diff hQ_mem (dX * Q),
        Matrix.mul_assoc dX Q Qᴴ, hQmul, Matrix.mul_one]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᴴ, hQmul, Matrix.one_mul, ← Matrix.mul_assoc Q Qᴴ, hQmul,
        Matrix.one_mul]
    · change (newtonOp H X' Λ' (dX * Q, Qᴴ * dL * Q)).2 = Qᴴ * (newtonOp H X Λ (dX, dL)).2 * Q
      simp only [newtonOp_def, X']
      rw [conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
  have h_rhs_conj : nepvNewtonRHS H X' Λ' = Φ (nepvNewtonRHS H X Λ) := by
    refine Prod.ext ?_ ?_
    · change -(nepvResidualMat H (X * Q) (Qᴴ * Λ * Q)) = -(nepvResidualMat H X Λ) * Q
      simp only [nepvResidualMat_def]; rw [hInv X Q hQ_mem]
      calc -(H X * (X * Q) - (X * Q) * (Qᴴ * Λ * Q))
          = -(H X * (X * Q) - X * ((Q * Qᴴ) * Λ * Q)) := by simp only [Matrix.mul_assoc]
        _ = -(H X * X - X * Λ) * Q := by
            rw [hQmul, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    · change (0 : Matrix (Fin k) (Fin k) 𝕜) = Qᴴ * 0 * Q; simp
  have hbij : Function.Bijective (newtonLinearMap H X Λ) := by
    have hcomp : newtonLinearMap H X Λ = Φ.symm ∘ newtonLinearMap H X' Λ' ∘ Φ := by
      ext1 p; change newtonLinearMap H X Λ p = Φ.symm (newtonLinearMap H X' Λ' (Φ p))
      rw [h_op_conj p, Φ.symm_apply_apply]
    rw [hcomp]; exact Φ.symm.bijective.comp (hbij'.comp Φ.bijective)
  refine ⟨hbij, fun dX dL hsol ↦ ?_⟩
  have hsol' : newtonLinearMap H X' Λ' (dX * Q, Qᴴ * dL * Q) = nepvNewtonRHS H X' Λ' := by
    change newtonLinearMap H X' Λ' (Φ (dX, dL)) = nepvNewtonRHS H X' Λ'
    rw [h_op_conj, hsol, h_rhs_conj]
  obtain ⟨hpos', _, hangle'⟩ := hconv' (dX * Q) (Qᴴ * dL * Q) hsol'
  rw [show X' + dX * Q = (X + dX) * Q by dsimp [X']; rw [Matrix.add_mul]] at hpos' hangle'
  have hpos : ((X + dX)ᴴ * (X + dX)).PosDef := by
    have hconj : (X + dX)ᴴ * (X + dX) = Q * (((X + dX) * Q)ᴴ * ((X + dX) * Q)) * Qᴴ := by
      rw [show ((X + dX) * Q)ᴴ * ((X + dX) * Q) = Qᴴ * ((X + dX)ᴴ * (X + dX)) * Q by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]]
      rw [show Q * (Qᴴ * ((X + dX)ᴴ * (X + dX)) * Q) * Qᴴ =
        (Q * Qᴴ) * ((X + dX)ᴴ * (X + dX)) * (Q * Qᴴ) by simp only [Matrix.mul_assoc],
        hQmul, Matrix.one_mul, Matrix.mul_one]
    rw [hconj, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hpos'.isHermitian.eq]; simp only [Matrix.mul_assoc]
    · have hw : Qᴴ *ᵥ v ≠ 0 := fun h0 ↦ hv (by
        rw [← Matrix.one_mulVec v, ← hQmul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
      have hstar_vec : star v ᵥ* Q = star (Qᴴ *ᵥ v) := by
        ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, conjTranspose_apply, mul_comm]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        hstar_vec]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hpos').2 hw
  refine ⟨hpos, ?_⟩
  simpa [orth_mul_unitary hpos hQ_mem, canonAngleNorm_mul_unitary_left _ X_star hQ_mem,
    hθ'_eq] using hangle'

end LocalQuadraticConvergence

end Papers.arxiv_2611_22819

end
