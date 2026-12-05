module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Periodic fixed-points and their algebraic characteristics in discrete-time Lur'e
   feedback systems", arXiv:2609.14336v1, https://arxiv.org/abs/2609.14336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2609_14336.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Necessary Conditions for Nontrivial Periodic Fixed-Points in Lur'e Systems

This module formalizes Section V.A of Tong, Grussler, and Chong, *Periodic fixed-points and
their algebraic characteristics in discrete-time Lur'e feedback systems* (`arXiv:2609.14336v1`),
establishing the orthogonal pseudoinverse decomposition of finite-dimensional circulant Lur'e
fixed-points, `ℓ₂`-norm range bounds (`lem:2_norm_range`), sector crossing conditions
(`thm:necessary_cond_osci`), the `P = 1` equilibrium identity, and small-gain non-existence.

## Main declarations

- Orthogonal pseudoinverse decomposition: `isStarNormal_circulant_ofReal`, `kerComponent`,
  `mulVec_kerComponent_eq_zero`, `apply_eq_neg_pinv_add_kerComponent`,
  `dotProduct_kerComponent_eq_zero`, `dotProduct_apply_eq_neg_pinv`,
  `zero_isMatrixLureFixedPoint_iff`.
- `ℓ₂`-norm range bounds (repaired Lemma 1): `l2_norm_range_of_matrixLureFixedPoint`,
  `l2_norm_range_of_matrixLureFixedPoint_of_rank_eq`.
- Sector necessary conditions, equilibrium specialization, and small-gain non-existence
  (Theorem 1 and remarks): `exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint`,
  `equilibrium_abs_eq_of_one_periodic`, `no_nontrivial_matrixLureFixedPoint_of_strict_small_gain`,
  `exists_two_points_sector_crossing_of_passive`, `monotoneCompletion`,
  `continuousCompletion_subset_monotoneCompletion`,
  `exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign`,
  `exists_nonzero_sector_mem_continuousCompletion_of_continuous_passive_sameSign`,
  `exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd`.

## Source correspondence

`main.tex` (`arXiv:2609.14336v1`):
- Section V.A (`\eqref{eq:Lure_sys_mat}`–`\eqref{eq:Lure_sys_mat_pinv_prod}`, lines 385–397):
  `isStarNormal_circulant_ofReal`, `kerComponent`, `mulVec_kerComponent_eq_zero`,
  `apply_eq_neg_pinv_add_kerComponent`, `dotProduct_kerComponent_eq_zero`,
  `dotProduct_apply_eq_neg_pinv`, `zero_isMatrixLureFixedPoint_iff`.
- Lemma 1 (`\label{lem:2_norm_range}`, `\eqref{eq:2_norm_range}`, lines 403–409 & 681–698):
  `l2_norm_range_of_matrixLureFixedPoint`, `l2_norm_range_of_matrixLureFixedPoint_of_rank_eq`.
- Theorem 1 (`\label{thm:necessary_cond_osci}`, `\eqref{eq:2_norm_range_one_side}`,
  `\eqref{eq:2_norm_range_pos}`, lines 413–426 & 704–728), `P = 1` specialization (line 430),
  and small-gain non-existence (line 438):
  `exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint`,
  `equilibrium_abs_eq_of_one_periodic`, `no_nontrivial_matrixLureFixedPoint_of_strict_small_gain`,
  `exists_two_points_sector_crossing_of_passive`, `monotoneCompletion`,
  `continuousCompletion_subset_monotoneCompletion`,
  `exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign`,
  `exists_nonzero_sector_mem_continuousCompletion_of_continuous_passive_sameSign`,
  `exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd`.
-/

public section

namespace Papers.arxiv_2609_14336

open scoped InnerProductSpace Matrix

attribute [local instance] RCLike.toStarOrderedRing

/-! ### Orthogonal Pseudoinverse Decomposition for Matrix Lur'e Fixed-Points -/

/-- Every real circulant matrix `Matrix.circulant ḡ` is star-normal when embedded into `ℂ`. -/
theorem isStarNormal_circulant_ofReal {P : ℕ} (gbar : Fin P → ℝ) :
    IsStarNormal ((Matrix.circulant gbar).map Complex.ofReal) := by
  rw [isStarNormal_iff]
  change ((Matrix.circulant gbar).map Complex.ofReal)ᴴ *
      ((Matrix.circulant gbar).map Complex.ofReal) =
    ((Matrix.circulant gbar).map Complex.ofReal) *
      ((Matrix.circulant gbar).map Complex.ofReal)ᴴ
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · ext i
    exact Fin.elim0 i
  · have : NeZero P := ⟨Nat.ne_of_gt hP⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.circulant_apply, RCLike.star_def, Complex.conj_ofReal]
    norm_cast
    refine Fintype.sum_equiv (Equiv.subLeft (i + j)) _ _ fun k ↦ ?_
    have hki : i - (i + j - k) = k - j := by abel
    have hkj : j - (i + j - k) = k - i := by abel
    simp only [Equiv.subLeft_apply, hki, hkj, mul_comm]

/-- The kernel component `u_ker = ψ(v) + H† v` in the pseudoinverse decomposition of a matrix
Lur'e fixed-point `v = -H ψ(v)`. -/
@[expose] noncomputable def kerComponent {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ)
    (v : Fin P → ℝ) : Fin P → ℝ :=
  (ψ ∘ v) + H.pinv.mulVec v

theorem kerComponent_def {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ) (v : Fin P → ℝ) :
    kerComponent H ψ v = (ψ ∘ v) + H.pinv.mulVec v := rfl

@[simp]
theorem kerComponent_apply {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ) (v : Fin P → ℝ)
    (i : Fin P) :
    kerComponent H ψ v i = ψ (v i) + H.pinv.mulVec v i := rfl

/-- If `v` solves `v = -H ψ(v)`, then `kerComponent H ψ v` lies in `ker H`. -/
theorem mulVec_kerComponent_eq_zero {P : ℕ} {H : Matrix (Fin P) (Fin P) ℝ} {ψ : ℝ → ℝ}
    {v : Fin P → ℝ} (hv : IsMatrixLureFixedPoint H ψ v) :
    H.mulVec (kerComponent H ψ v) = 0 := by
  rw [isMatrixLureFixedPoint_def] at hv
  calc H.mulVec (kerComponent H ψ v)
      = H.mulVec (ψ ∘ v) + H.mulVec (H.pinv.mulVec v) := by
          rw [kerComponent_def, Matrix.mulVec_add]
    _ = H.mulVec (ψ ∘ v) + H.mulVec (H.pinv.mulVec (-H.mulVec (ψ ∘ v))) := by
          rw [congrArg H.pinv.mulVec hv.symm]
    _ = H.mulVec (ψ ∘ v) + -((H * H.pinv * H).mulVec (ψ ∘ v)) := by
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc]
    _ = 0 := by
          rw [Matrix.mul_pinv_mul_self, add_neg_cancel]

/-- Pseudoinverse decomposition `ψ(v) = -H† v + u_ker` of the nonlinear feedback output. -/
theorem apply_eq_neg_pinv_add_kerComponent {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ)
    (v : Fin P → ℝ) :
    ψ ∘ v = -H.pinv.mulVec v + kerComponent H ψ v := by
  rw [kerComponent_def]
  abel

private lemma transpose_mul_self_eq_self_mul_transpose_of_isStarNormal {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} (hH : IsStarNormal (H.map Complex.ofReal)) :
    Hᵀ * H = H * Hᵀ := by
  rw [isStarNormal_iff] at hH
  change (H.map Complex.ofReal)ᴴ * (H.map Complex.ofReal) =
    (H.map Complex.ofReal) * (H.map Complex.ofReal)ᴴ at hH
  ext i j
  have hij := congrArg (fun M : Matrix (Fin P) (Fin P) ℂ ↦ M i j) hH
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Matrix.transpose_apply, RCLike.star_def, Complex.conj_ofReal] at hij ⊢
  exact Complex.ofReal_injective (by simpa using hij)

private lemma transpose_mulVec_eq_zero_of_isStarNormal {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} (hH : IsStarNormal (H.map Complex.ofReal))
    {w : Fin P → ℝ} (hw : H.mulVec w = 0) :
    Hᵀ.mulVec w = 0 := by
  have hnorm : ∑ i : Fin P, (Hᵀ.mulVec w i) ^ 2 = ∑ i : Fin P, (H.mulVec w i) ^ 2 := by
    have h1 : ∑ i : Fin P, (Hᵀ.mulVec w i) ^ 2 = dotProduct w ((H * Hᵀ).mulVec w) := by
      calc ∑ i : Fin P, (Hᵀ.mulVec w i) ^ 2
          = dotProduct (Hᵀ.mulVec w) (Hᵀ.mulVec w) := by simp only [sq, dotProduct]
        _ = dotProduct (Matrix.vecMul (Hᵀ.mulVec w) Hᵀ) w := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (H.mulVec (Hᵀ.mulVec w)) w := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = dotProduct w ((H * Hᵀ).mulVec w) := by rw [Matrix.mulVec_mulVec, dotProduct_comm]
    have h2 : ∑ i : Fin P, (H.mulVec w i) ^ 2 = dotProduct w ((Hᵀ * H).mulVec w) := by
      calc ∑ i : Fin P, (H.mulVec w i) ^ 2
          = dotProduct (H.mulVec w) (H.mulVec w) := by simp only [sq, dotProduct]
        _ = dotProduct (Matrix.vecMul (H.mulVec w) H) w := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Hᵀ.mulVec (H.mulVec w)) w := by rw [← Matrix.mulVec_transpose]
        _ = dotProduct w ((Hᵀ * H).mulVec w) := by rw [Matrix.mulVec_mulVec, dotProduct_comm]
    rw [h1, h2, transpose_mul_self_eq_self_mul_transpose_of_isStarNormal hH]
  rw [hw] at hnorm
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hnorm
  ext i
  have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (Hᵀ.mulVec w j)) |>.mp hnorm
    i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- When `H` is normal, any matrix Lur'e fixed-point `v ∈ im H` is orthogonal to
`kerComponent H ψ v ∈ ker H`. -/
theorem dotProduct_kerComponent_eq_zero {P : ℕ} {H : Matrix (Fin P) (Fin P) ℝ}
    (hH : IsStarNormal (H.map Complex.ofReal)) {ψ : ℝ → ℝ} {v : Fin P → ℝ}
    (hv : IsMatrixLureFixedPoint H ψ v) :
    dotProduct v (kerComponent H ψ v) = 0 := by
  have hker : Hᵀ.mulVec (kerComponent H ψ v) = 0 :=
    transpose_mulVec_eq_zero_of_isStarNormal hH (mulVec_kerComponent_eq_zero hv)
  calc dotProduct v (kerComponent H ψ v)
      = dotProduct (-H.mulVec (ψ ∘ v)) (kerComponent H ψ v) := by rw [← hv]
    _ = -dotProduct (H.mulVec (ψ ∘ v)) (kerComponent H ψ v) := neg_dotProduct _ _
    _ = -dotProduct (ψ ∘ v) (Hᵀ.mulVec (kerComponent H ψ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = 0 := by rw [hker, dotProduct_zero, neg_zero]

/-- Inner product identity `v ⬝ᵥ ψ(v) = v ⬝ᵥ (-H† v)` for normal matrix Lur'e fixed-points. -/
theorem dotProduct_apply_eq_neg_pinv {P : ℕ} {H : Matrix (Fin P) (Fin P) ℝ}
    (hH : IsStarNormal (H.map Complex.ofReal)) {ψ : ℝ → ℝ} {v : Fin P → ℝ}
    (hv : IsMatrixLureFixedPoint H ψ v) :
    dotProduct v (ψ ∘ v) = dotProduct v (-H.pinv.mulVec v) := by
  rw [apply_eq_neg_pinv_add_kerComponent H ψ v, dotProduct_add,
    dotProduct_kerComponent_eq_zero hH hv, add_zero]

/-- The zero vector `0` is a matrix Lur'e fixed-point if and only if `H *ᵥ (fun _ ↦ ψ 0) = 0`. -/
theorem zero_isMatrixLureFixedPoint_iff {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) (ψ : ℝ → ℝ) :
    IsMatrixLureFixedPoint H ψ 0 ↔ H.mulVec (fun _ ↦ ψ 0) = 0 := by
  rw [isMatrixLureFixedPoint_def, eq_comm, neg_eq_zero]
  rfl

/-! ### Repaired Lemma 1: `ℓ₂`-Norm Range Bounds -/

private noncomputable def toComplexLp {P : ℕ} (v : Fin P → ℝ) : EuclideanSpace ℂ (Fin P) :=
  WithLp.toLp 2 fun i ↦ (v i : ℂ)

private lemma norm_toComplexLp_sq {P : ℕ} (v : Fin P → ℝ) :
    ‖toComplexLp v‖ ^ 2 = realVecL2Norm v ^ 2 := by
  rw [realVecL2Norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [toComplexLp, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma toComplexLp_mulVec {P : ℕ} (M : Matrix (Fin P) (Fin P) ℝ) (v : Fin P → ℝ) :
    toComplexLp (M.mulVec v) = (M.map Complex.ofReal).toEuclideanLin (toComplexLp v) := by
  ext i
  simp [toComplexLp, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma isMoorePenroseInverse_map_ofReal {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) :
    Matrix.IsMoorePenroseInverse (H.map Complex.ofReal) (H.pinv.map Complex.ofReal) := by
  have hmp := Matrix.isMoorePenroseInverse_pinv H
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    have h1 := congrArg (fun M : Matrix (Fin P) (Fin P) ℝ ↦ (M i j : ℂ)) hmp.1
    simpa [Matrix.mul_apply] using h1
  · ext i j
    have h2 := congrArg (fun M : Matrix (Fin P) (Fin P) ℝ ↦ (M i j : ℂ)) hmp.2.1
    simpa [Matrix.mul_apply] using h2
  · rw [Matrix.IsHermitian]
    ext i j
    have h3 := congrArg Complex.ofReal (hmp.2.2.1.apply i j)
    simpa [Matrix.conjTranspose_apply, Matrix.mul_apply] using h3
  · rw [Matrix.IsHermitian]
    ext i j
    have h4 := congrArg Complex.ofReal (hmp.2.2.2.apply i j)
    simpa [Matrix.conjTranspose_apply, Matrix.mul_apply] using h4

private lemma toEuclideanLin_pinv_map_ofReal {P : ℕ} (H : Matrix (Fin P) (Fin P) ℝ) :
    (H.pinv.map Complex.ofReal).toEuclideanLin =
      (H.map Complex.ofReal).toEuclideanLin.moorePenroseInverse := by
  have hmp := isMoorePenroseInverse_map_ofReal H
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse
    (A := (H.map Complex.ofReal).toEuclideanLin)).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2)

private lemma finrank_range_toEuclideanLin {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ) :
    Module.finrank ℂ (LinearMap.range M.toEuclideanLin) = M.rank := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin P → ℂ)).symm
  have hrange : LinearMap.range M.toEuclideanLin =
      (LinearMap.range M.mulVecLin).map e.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨M.mulVecLin (WithLp.ofLp x), ⟨WithLp.ofLp x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 v, rfl⟩
  rw [hrange, LinearEquiv.finrank_map_eq, Matrix.rank]

private lemma minPosSingularValue_pos_and_le_max {P : ℕ} {M : Matrix (Fin P) (Fin P) ℂ}
    (hM : M ≠ 0) :
    0 < minPosSingularValue M ∧ minPosSingularValue M ≤ maxSingularValue M := by
  have hT : M.toEuclideanLin ≠ 0 := by
    intro h0
    apply hM
    ext i j
    have := congrArg
      (fun f : EuclideanSpace ℂ (Fin P) →ₗ[ℂ] EuclideanSpace ℂ (Fin P) ↦
        WithLp.ofLp (f (EuclideanSpace.single j 1)) i) h0
    simpa [Matrix.toEuclideanLin] using this
  have hr_pos : 0 < M.rank := by
    rw [← finrank_range_toEuclideanLin]
    exact Nat.pos_of_ne_zero fun h0 ↦
      hT (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  have hr_lt : M.rank - 1 < Module.finrank ℂ (LinearMap.range M.toEuclideanLin) := by
    rw [finrank_range_toEuclideanLin]
    omega
  refine ⟨?_, ?_⟩
  · rw [minPosSingularValue_def, singularValueAt_def,
      LinearMap.singularValues_pos_iff_lt_finrank_range]
    exact hr_lt
  · rw [minPosSingularValue_def, maxSingularValue_def, singularValueAt_def, singularValueAt_def]
    exact M.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

private lemma norm_sq_eq_sum_norm_inner_of_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : ι → E} (hu : Orthonormal ℂ u)
    {c : ι → ℂ} :
    ‖∑ i : ι, c i • u i‖ ^ 2 = ∑ i : ι, ‖⟪u i, ∑ j : ι, c j • u j⟫_ℂ‖ ^ 2 := by
  classical
  have hcoeff : ∀ i : ι, ⟪u i, ∑ j : ι, c j • u j⟫_ℂ = c i := by
    intro i
    rw [inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp hu, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsq : (‖∑ i : ι, c i • u i‖ ^ 2 : ℂ) = ∑ i : ι, (‖c i‖ ^ 2 : ℂ) := by
    have hself : (‖∑ i : ι, c i • u i‖ ^ 2 : ℂ) =
        ⟪∑ i : ι, c i • u i, ∑ j : ι, c j • u j⟫_ℂ := by
      simp [sq]
    rw [hself, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, hcoeff i, RCLike.conj_mul]
    norm_cast
  have hsq' : (‖∑ i : ι, c i • u i‖ ^ 2 : ℂ) =
      ∑ i : ι, (‖⟪u i, ∑ j : ι, c j • u j⟫_ℂ‖ ^ 2 : ℂ) := by
    simpa only [hcoeff] using hsq
  exact_mod_cast hsq'

private lemma norm_moorePenroseInverse_sq_bounds {P : ℕ} {M : Matrix (Fin P) (Fin P) ℂ}
    (hM : M ≠ 0) {y : EuclideanSpace ℂ (Fin P)} (hy : y ∈ LinearMap.range M.toEuclideanLin) :
    ‖y‖ ^ 2 / maxSingularValue M ^ 2 ≤ ‖M.toEuclideanLin.moorePenroseInverse y‖ ^ 2 ∧
      ‖M.toEuclideanLin.moorePenroseInverse y‖ ^ 2 ≤ ‖y‖ ^ 2 / minPosSingularValue M ^ 2 := by
  classical
  let T := M.toEuclideanLin
  let d := Module.finrank ℂ (EuclideanSpace ℂ (Fin P))
  obtain ⟨x, rfl⟩ := hy
  have hy_expand : T x = ∑ i : {i : Fin d // T.singularValues i ≠ 0},
      (((T.singularValues i.1 : ℝ) : ℂ) * ⟪T.rightSingularBasis i.1, x⟫_ℂ) •
        T.leftSingularVector i.1 := by
    rw [T.apply_eq_sum_singularValues_smul x,
      ← Fintype.sum_subtype_add_sum_subtype (fun i : Fin d ↦ T.singularValues i ≠ 0)]
    have hzero : ∑ i : {i : Fin d // ¬ T.singularValues i ≠ 0},
        ((T.singularValues i.1 : ℝ) : ℂ) • ⟪T.rightSingularBasis i.1, x⟫_ℂ •
          T.leftSingularVector i.1 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsi : T.singularValues i.1 = 0 := not_not.mp i.2
      simp [hsi]
    refine (congrArg (fun z ↦
      (∑ i : {i : Fin d // T.singularValues i ≠ 0},
        ((T.singularValues i.1 : ℝ) : ℂ) • ⟪T.rightSingularBasis i.1, x⟫_ℂ •
          T.leftSingularVector i.1) + z) hzero).trans ?_
    rw [add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul]
  have hy_norm : ‖T x‖ ^ 2 =
      ∑ i : {i : Fin d // T.singularValues i ≠ 0}, ‖⟪T.leftSingularVector i.1, T x⟫_ℂ‖ ^ 2 := by
    conv_lhs => rw [hy_expand]
    rw [norm_sq_eq_sum_norm_inner_of_orthonormal T.orthonormal_leftSingularVector]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hy_expand]
  have hmp_norm : ‖T.moorePenroseInverse (T x)‖ ^ 2 =
      ∑ i : {i : Fin d // T.singularValues i ≠ 0},
        (T.singularValues i.1)⁻¹ ^ 2 * ‖⟪T.leftSingularVector i.1, T x⟫_ℂ‖ ^ 2 := by
    rw [T.moorePenroseInverse_apply]
    simp_rw [smul_smul]
    rw [norm_sq_eq_sum_norm_inner_of_orthonormal T.rightSingularBasis.orthonormal,
      ← Fintype.sum_subtype_add_sum_subtype (fun i : Fin d ↦ T.singularValues i ≠ 0)]
    have hzero : ∑ i : {i : Fin d // ¬ T.singularValues i ≠ 0},
        ‖⟪T.rightSingularBasis i.1, ∑ j : Fin d,
          (((T.singularValues j ^ 2 : ℝ) : ℂ)⁻¹ * ⟪T (T.rightSingularBasis j), T x⟫_ℂ) •
            T.rightSingularBasis j⟫_ℂ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsi : T.singularValues i.1 = 0 := not_not.mp i.2
      simp_rw [inner_sum, inner_smul_right,
        orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal]
      simp [hsi]
    refine (congrArg _ hzero).trans ?_
    rw [add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [T.apply_rightSingularBasis i.1, inner_smul_left, RCLike.conj_ofReal, norm_mul, norm_mul,
      norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal,
      _root_.abs_of_nonneg (sq_nonneg _), _root_.abs_of_nonneg (T.singularValues_nonneg _)]
    have hne : T.singularValues i.1 ≠ 0 := i.2
    have hcancel : (T.singularValues i.1 ^ 2)⁻¹ * T.singularValues i.1 =
        (T.singularValues i.1)⁻¹ := by
      field_simp
    rw [← mul_assoc, hcancel, mul_pow]
  obtain ⟨hmin_pos, hmin_le_max⟩ := minPosSingularValue_pos_and_le_max hM
  have hmax_pos : 0 < maxSingularValue M := lt_of_lt_of_le hmin_pos hmin_le_max
  have hterm : ∀ i : {i : Fin d // T.singularValues i ≠ 0},
      (maxSingularValue M)⁻¹ ^ 2 * ‖⟪T.leftSingularVector i.1, T x⟫_ℂ‖ ^ 2 ≤
        (T.singularValues i.1)⁻¹ ^ 2 * ‖⟪T.leftSingularVector i.1, T x⟫_ℂ‖ ^ 2 ∧
      (T.singularValues i.1)⁻¹ ^ 2 * ‖⟪T.leftSingularVector i.1, T x⟫_ℂ‖ ^ 2 ≤
        (minPosSingularValue M)⁻¹ ^ 2 * ‖⟪T.leftSingularVector i.1, T x⟫_ℂ‖ ^ 2 := by
    intro i
    have hsi_pos : 0 < T.singularValues i.1 :=
      lt_of_le_of_ne (T.singularValues_nonneg _) i.2.symm
    have hi_lt : (i.1 : ℕ) < M.rank := by
      rw [← finrank_range_toEuclideanLin]
      exact (LinearMap.singularValues_pos_iff_lt_finrank_range T).mp hsi_pos
    have hle_max : T.singularValues i.1 ≤ maxSingularValue M :=
      T.singularValues_antitone (Nat.zero_le _)
    have hge_min : minPosSingularValue M ≤ T.singularValues i.1 :=
      T.singularValues_antitone (Nat.le_sub_one_of_lt hi_lt)
    have hinv1 : (maxSingularValue M)⁻¹ ≤ (T.singularValues i.1)⁻¹ :=
      inv_anti₀ hsi_pos hle_max
    have hinv2 : (T.singularValues i.1)⁻¹ ≤ (minPosSingularValue M)⁻¹ :=
      inv_anti₀ hmin_pos hge_min
    have hsq1 : (maxSingularValue M)⁻¹ ^ 2 ≤ (T.singularValues i.1)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hmax_pos)) hinv1 2
    have hsq2 : (T.singularValues i.1)⁻¹ ^ 2 ≤ (minPosSingularValue M)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hsi_pos)) hinv2 2
    exact ⟨mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)⟩
  rw [hmp_norm, hy_norm, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow,
    mul_comm _ (_⁻¹ ^ 2), mul_comm _ (_⁻¹ ^ 2), Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hterm i).1, Finset.sum_le_sum fun i _ ↦ (hterm i).2⟩

private lemma dotProduct_pinv_mulVec_kerComponent_eq_zero {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} {ψ : ℝ → ℝ} {v : Fin P → ℝ}
    (hv : IsMatrixLureFixedPoint H ψ v) :
    dotProduct (H.pinv.mulVec v) (kerComponent H ψ v) = 0 := by
  have hherm : (H.pinv * H)ᵀ = H.pinv * H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul H).eq
  calc dotProduct (H.pinv.mulVec v) (kerComponent H ψ v)
      = dotProduct (H.pinv.mulVec (-H.mulVec (ψ ∘ v))) (kerComponent H ψ v) := by rw [← hv]
    _ = -dotProduct ((H.pinv * H).mulVec (ψ ∘ v)) (kerComponent H ψ v) := by
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, neg_dotProduct]
    _ = -dotProduct (ψ ∘ v) ((H.pinv * H)ᵀ.mulVec (kerComponent H ψ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = -dotProduct (ψ ∘ v) (H.pinv.mulVec (H.mulVec (kerComponent H ψ v))) := by
          rw [hherm, Matrix.mulVec_mulVec]
    _ = 0 := by rw [mulVec_kerComponent_eq_zero hv, Matrix.mulVec_zero, dotProduct_zero, neg_zero]

private lemma realVecL2Norm_apply_sq_sub_kerComponent_sq {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} {ψ : ℝ → ℝ} {v : Fin P → ℝ}
    (hv : IsMatrixLureFixedPoint H ψ v) :
    realVecL2Norm (ψ ∘ v) ^ 2 - realVecL2Norm (kerComponent H ψ v) ^ 2 =
      realVecL2Norm (H.pinv.mulVec v) ^ 2 := by
  have horth : dotProduct (-H.pinv.mulVec v) (kerComponent H ψ v) = 0 := by
    rw [neg_dotProduct, dotProduct_pinv_mulVec_kerComponent_eq_zero hv, neg_zero]
  have hpyth : realVecL2Norm (ψ ∘ v) ^ 2 =
      realVecL2Norm (-H.pinv.mulVec v) ^ 2 + realVecL2Norm (kerComponent H ψ v) ^ 2 := by
    rw [apply_eq_neg_pinv_add_kerComponent H ψ v, realVecL2Norm_sq, realVecL2Norm_sq,
      realVecL2Norm_sq, ← Finset.sum_add_distrib]
    have hdot : ∑ i : Fin P, (-H.pinv.mulVec v) i * kerComponent H ψ v i = 0 := horth
    have hsum : ∑ i : Fin P, (-H.pinv.mulVec v + kerComponent H ψ v) i ^ 2 =
        ∑ i : Fin P, ((-H.pinv.mulVec v) i ^ 2 + kerComponent H ψ v i ^ 2) +
          2 * ∑ i : Fin P, (-H.pinv.mulVec v) i * kerComponent H ψ v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply]
      ring
    rw [hsum, hdot, mul_zero, add_zero]
  have hneg : realVecL2Norm (-H.pinv.mulVec v) ^ 2 = realVecL2Norm (H.pinv.mulVec v) ^ 2 := by
    simp [realVecL2Norm_sq]
  linarith

private lemma map_ofReal_ne_zero_of_isMatrixLureFixedPoint {P : ℕ}
    {H : Matrix (Fin P) (Fin P) ℝ} {ψ : ℝ → ℝ} {v : Fin P → ℝ}
    (hv_ne : v ≠ 0) (hv : IsMatrixLureFixedPoint H ψ v) :
    H.map Complex.ofReal ≠ 0 := by
  intro h0
  apply hv_ne
  have hH0 : H = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin P) (Fin P) ℂ ↦ M i j) h0
    simpa using hij
  rw [hv, hH0, Matrix.zero_mulVec, neg_zero]

/-- **Repaired Lemma 1 (`\label{lem:2_norm_range}`)**: for any nontrivial matrix Lur'e fixed-point
`v ≠ 0` of `v = -H ψ(v)` with `H = Matrix.circulant ḡ`, the squared `ℓ₂`-norm of the range
component `ψ(v) - u_ker = -H† v` is sandwiched between `‖v‖₂² / σ₁(H)²` and `‖v‖₂² / σ_r(H)²`. -/
theorem l2_norm_range_of_matrixLureFixedPoint {P : ℕ} (_hP : 0 < P) (gbar : Fin P → ℝ)
    (ψ : ℝ → ℝ) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    realVecL2Norm v ^ 2 / maxSingularValue HC ^ 2 ≤
      realVecL2Norm (ψ ∘ v) ^ 2 - realVecL2Norm (kerComponent H ψ v) ^ 2 ∧
    realVecL2Norm (ψ ∘ v) ^ 2 - realVecL2Norm (kerComponent H ψ v) ^ 2 ≤
      realVecL2Norm v ^ 2 / minPosSingularValue HC ^ 2 := by
  intro H HC
  have hHC_ne : HC ≠ 0 := map_ofReal_ne_zero_of_isMatrixLureFixedPoint hv_ne hv
  have hy_range : toComplexLp v ∈ LinearMap.range HC.toEuclideanLin := by
    refine ⟨toComplexLp (-(ψ ∘ v)), ?_⟩
    rw [← toComplexLp_mulVec H (-(ψ ∘ v)), Matrix.mulVec_neg, ← hv]
  have hpinv_norm : realVecL2Norm (H.pinv.mulVec v) ^ 2 =
      ‖HC.toEuclideanLin.moorePenroseInverse (toComplexLp v)‖ ^ 2 := by
    rw [← norm_toComplexLp_sq, toComplexLp_mulVec, toEuclideanLin_pinv_map_ofReal]
  rw [realVecL2Norm_apply_sq_sub_kerComponent_sq hv, hpinv_norm, ← norm_toComplexLp_sq v]
  exact norm_moorePenroseInverse_sq_bounds hHC_ne hy_range

/-- Full-rank specialization of Lemma 1 (`rank H = P`): `kerComponent H ψ v = 0` and
`‖v‖₂ / σ₁(H) ≤ ‖ψ(v)‖₂ ≤ ‖v‖₂ / σ_P(H)`. -/
theorem l2_norm_range_of_matrixLureFixedPoint_of_rank_eq {P : ℕ} (hP : 0 < P) (gbar : Fin P → ℝ)
    (ψ : ℝ → ℝ) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v)
    (hrank : (Matrix.circulant gbar).rank = P) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    kerComponent H ψ v = 0 ∧
      realVecL2Norm v / maxSingularValue HC ≤ realVecL2Norm (ψ ∘ v) ∧
      realVecL2Norm (ψ ∘ v) ≤ realVecL2Norm v / minPosSingularValue HC := by
  intro H HC
  have hker_eq_bot : LinearMap.ker H.mulVecLin = ⊥ := by
    have hdim := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    have hrank' : Module.finrank ℝ (LinearMap.range H.mulVecLin) = P := by
      simpa [H, Matrix.rank] using hrank
    rw [hrank', Module.finrank_fin_fun] at hdim
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hker0 : kerComponent H ψ v = 0 :=
    (Submodule.mem_bot ℝ).mp (hker_eq_bot ▸ mulVec_kerComponent_eq_zero hv)
  have hHC_ne : HC ≠ 0 := map_ofReal_ne_zero_of_isMatrixLureFixedPoint hv_ne hv
  obtain ⟨hmin_pos, hmin_le_max⟩ := minPosSingularValue_pos_and_le_max hHC_ne
  have hmax_pos : 0 < maxSingularValue HC := lt_of_lt_of_le hmin_pos hmin_le_max
  obtain ⟨hlo, hhi⟩ := l2_norm_range_of_matrixLureFixedPoint hP gbar ψ hv_ne hv
  have hker_norm : realVecL2Norm (kerComponent H ψ v) ^ 2 = 0 := by
    simp [hker0, realVecL2Norm_sq]
  rw [hker_norm, sub_zero] at hlo hhi
  refine ⟨hker0, ?_, ?_⟩
  · have h1 := Real.sqrt_le_sqrt hlo
    rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (realVecL2Norm_nonneg _),
      Real.sqrt_sq (le_of_lt hmax_pos), Real.sqrt_sq (realVecL2Norm_nonneg _)] at h1
  · have h2 := Real.sqrt_le_sqrt hhi
    rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (realVecL2Norm_nonneg _),
      Real.sqrt_sq (le_of_lt hmin_pos), Real.sqrt_sq (realVecL2Norm_nonneg _)] at h2

/-! ### Theorem 1: Necessary Gain and Sector Conditions, `P = 1` Equilibrium, and Small-Gain -/

/-- **Theorem 1, Part 1 (`\label{thm:necessary_cond_osci}`, `\eqref{eq:2_norm_range_one_side}`)**:
if `ψ 0 = 0` and `v ≠ 0` solves `v = -H ψ(v)`, then `|x| / σ₁(H) ≤ |ψ(x)|` for at least one
`x ≠ 0`. -/
theorem exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint {P : ℕ} (hP : 0 < P)
    (gbar : Fin P → ℝ) (ψ : ℝ → ℝ) (hψ0 : ψ 0 = 0) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    ∃ x : ℝ, x ≠ 0 ∧ |x| / maxSingularValue HC ≤ |ψ x| := by
  intro H HC
  by_contra! hall
  have hHC_ne : HC ≠ 0 := map_ofReal_ne_zero_of_isMatrixLureFixedPoint hv_ne hv
  obtain ⟨hmin_pos, hmin_le_max⟩ := minPosSingularValue_pos_and_le_max hHC_ne
  have hmax_pos : 0 < maxSingularValue HC := lt_of_lt_of_le hmin_pos hmin_le_max
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hsum_lt :
      ∑ i : Fin P, ψ (v i) ^ 2 < ∑ i : Fin P, (v i) ^ 2 / maxSingularValue HC ^ 2 := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hvi : v i = 0
      · simp [hvi, hψ0]
      · have hlt := hall (v i) hvi
        have hsq := pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide : 2 ≠ 0)
        simpa [sq_abs, div_pow] using le_of_lt hsq
    · have hlt := hall (v i₀) hi₀
      have hsq := pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide : 2 ≠ 0)
      simpa [sq_abs, div_pow] using hsq
  obtain ⟨hlo, _⟩ := l2_norm_range_of_matrixLureFixedPoint hP gbar ψ hv_ne hv
  have hker_nonneg : 0 ≤ realVecL2Norm (kerComponent H ψ v) ^ 2 := sq_nonneg _
  rw [realVecL2Norm_sq, realVecL2Norm_sq, Finset.sum_div] at hlo
  simp only [Function.comp_apply] at hlo
  change ∑ i : Fin P, (v i) ^ 2 / maxSingularValue HC ^ 2 ≤
    ∑ i : Fin P, ψ (v i) ^ 2 - realVecL2Norm (kerComponent H ψ v) ^ 2 at hlo
  linarith

/-- **`P = 1` Equilibrium Specialization** (line 430): for a `1`-periodic fixed-point `v` with
`ḡ 0 ≠ 0`, `|ψ(v 0)| = |v 0| / |ḡ 0|`. -/
theorem equilibrium_abs_eq_of_one_periodic (gbar : Fin 1 → ℝ) (hg : gbar 0 ≠ 0) (ψ : ℝ → ℝ)
    {v : Fin 1 → ℝ} (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    |ψ (v 0)| = |v 0| / |gbar 0| := by
  have h0 := congrFun hv 0
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.circulant_apply, sub_self, Function.comp_apply] at h0
  have habs : |v 0| = |gbar 0| * |ψ (v 0)| := by
    conv_lhs => rw [h0]
    rw [abs_neg, abs_mul]
  exact eq_div_of_mul_eq (mt abs_eq_zero.mp hg) (by linarith [mul_comm |gbar 0| |ψ (v 0)|])

/-- **Small-Gain Non-Existence** (line 438): if `ψ 0 = 0` and `|ψ(x)| < |x| / σ₁(H)` for all
`x ≠ 0`, then `v = -H ψ(v)` admits no nontrivial solution `v ≠ 0`. -/
theorem no_nontrivial_matrixLureFixedPoint_of_strict_small_gain {P : ℕ} (hP : 0 < P)
    (gbar : Fin P → ℝ) (ψ : ℝ → ℝ) (hψ0 : ψ 0 = 0)
    (hsg : ∀ x : ℝ, x ≠ 0 →
      |ψ x| < |x| / maxSingularValue ((Matrix.circulant gbar).map Complex.ofReal)) :
    ¬∃ v : Fin P → ℝ, v ≠ 0 ∧ IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v := by
  rintro ⟨v, hv_ne, hv⟩
  obtain ⟨x, hx0, hle⟩ :=
    exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint hP gbar ψ hψ0 hv_ne hv
  exact not_lt_of_ge hle (hsg x hx0)

/-- **Repaired Theorem 1, Part 2a (two-point sector straddling)**: if `ψ` is passive with
`ψ 0 = 0` and `v ≠ 0` solves `v = -H ψ(v)`, then `Γ_ψ` contains a nonzero point on or above the
lower sector line `x y = x² / σ₁(H)` and a nonzero point on or below the upper sector line
`x y = x² / σ_r(H)`. -/
theorem exists_two_points_sector_crossing_of_passive {P : ℕ} (hP : 0 < P) (gbar : Fin P → ℝ)
    (ψ : ℝ → ℝ) (hpass : IsPassive ψ) (hψ0 : ψ 0 = 0) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    (∃ p₁ ∈ continuousCompletion ψ,
      p₁.1 ≠ 0 ∧ p₁.1 ^ 2 / maxSingularValue HC ≤ p₁.1 * p₁.2) ∧
    (∃ p₂ ∈ continuousCompletion ψ,
      p₂.1 ≠ 0 ∧ p₂.1 * p₂.2 ≤ p₂.1 ^ 2 / minPosSingularValue HC) := by
  intro H HC
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx0, hle⟩ :=
      exists_nonzero_abs_le_abs_apply_of_matrixLureFixedPoint hP gbar ψ hψ0 hv_ne hv
    refine ⟨(x, ψ x), mem_continuousCompletion_self ψ x, hx0, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg x)
    have hpos : 0 ≤ ψ x * x := hpass x
    have habs : |ψ x| * |x| = x * ψ x := by
      rw [← abs_mul, _root_.abs_of_nonneg hpos, mul_comm]
    have hsq : |x| / maxSingularValue HC * |x| = x ^ 2 / maxSingularValue HC := by
      rw [div_mul_eq_mul_div, ← sq, sq_abs]
    linarith [hmul, habs, hsq]
  · have hHC_ne : HC ≠ 0 := map_ofReal_ne_zero_of_isMatrixLureFixedPoint hv_ne hv
    obtain ⟨hmin_pos, _⟩ := minPosSingularValue_pos_and_le_max hHC_ne
    have hdot_eq : ∑ i : Fin P, v i * ψ (v i) = dotProduct v (-H.pinv.mulVec v) :=
      dotProduct_apply_eq_neg_pinv (isStarNormal_circulant_ofReal gbar) hv
    have hinner_eq : Complex.ofReal (dotProduct v (-H.pinv.mulVec v)) =
        ⟪toComplexLp (-H.pinv.mulVec v), toComplexLp v⟫_ℂ := by
      rw [PiLp.inner_apply, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [toComplexLp, RCLike.inner_apply]
    have hcs : dotProduct v (-H.pinv.mulVec v) ≤
        realVecL2Norm v * realVecL2Norm (H.pinv.mulVec v) := by
      have hre : dotProduct v (-H.pinv.mulVec v) =
          RCLike.re ⟪toComplexLp (-H.pinv.mulVec v), toComplexLp v⟫_ℂ := by
        rw [← hinner_eq]
        simp
      have h1 : RCLike.re ⟪toComplexLp (-H.pinv.mulVec v), toComplexLp v⟫_ℂ ≤
          ‖⟪toComplexLp (-H.pinv.mulVec v), toComplexLp v⟫_ℂ‖ := RCLike.re_le_norm _
      have h2 : ‖⟪toComplexLp (-H.pinv.mulVec v), toComplexLp v⟫_ℂ‖ ≤
          ‖toComplexLp (-H.pinv.mulVec v)‖ * ‖toComplexLp v‖ := norm_inner_le_norm _ _
      have hn1 : ‖toComplexLp (-H.pinv.mulVec v)‖ = realVecL2Norm (H.pinv.mulVec v) := by
        have hsq : ‖toComplexLp (-H.pinv.mulVec v)‖ ^ 2 = realVecL2Norm (H.pinv.mulVec v) ^ 2 := by
          rw [norm_toComplexLp_sq]
          simp [realVecL2Norm_sq]
        nlinarith [norm_nonneg (toComplexLp (-H.pinv.mulVec v)),
          realVecL2Norm_nonneg (H.pinv.mulVec v)]
      have hn2 : ‖toComplexLp v‖ = realVecL2Norm v := by
        have hsq : ‖toComplexLp v‖ ^ 2 = realVecL2Norm v ^ 2 := norm_toComplexLp_sq v
        nlinarith [norm_nonneg (toComplexLp v), realVecL2Norm_nonneg v]
      nlinarith [norm_nonneg (toComplexLp (-H.pinv.mulVec v)), norm_nonneg (toComplexLp v)]
    obtain ⟨_, hhi⟩ := l2_norm_range_of_matrixLureFixedPoint hP gbar ψ hv_ne hv
    rw [realVecL2Norm_apply_sq_sub_kerComponent_sq hv] at hhi
    have hpinv_le : realVecL2Norm (H.pinv.mulVec v) ≤
        realVecL2Norm v / minPosSingularValue HC := by
      have h1 := Real.sqrt_le_sqrt hhi
      rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (realVecL2Norm_nonneg _),
        Real.sqrt_sq (le_of_lt hmin_pos), Real.sqrt_sq (realVecL2Norm_nonneg _)] at h1
    have hsum_le : ∑ i : Fin P, v i * ψ (v i) ≤
        ∑ i : Fin P, (v i) ^ 2 / minPosSingularValue HC := by
      calc ∑ i : Fin P, v i * ψ (v i)
          = dotProduct v (-H.pinv.mulVec v) := hdot_eq
        _ ≤ realVecL2Norm v * realVecL2Norm (H.pinv.mulVec v) := hcs
        _ ≤ realVecL2Norm v * (realVecL2Norm v / minPosSingularValue HC) :=
              mul_le_mul_of_nonneg_left hpinv_le (realVecL2Norm_nonneg _)
        _ = realVecL2Norm v ^ 2 / minPosSingularValue HC := by ring
        _ = ∑ i : Fin P, (v i) ^ 2 / minPosSingularValue HC := by
              rw [realVecL2Norm_sq, Finset.sum_div]
    by_contra! hall
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hsum_gt : ∑ i : Fin P, (v i) ^ 2 / minPosSingularValue HC <
        ∑ i : Fin P, v i * ψ (v i) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · by_cases hvi : v i = 0
        · simp [hvi]
        · exact le_of_lt (hall (v i, ψ (v i)) (mem_continuousCompletion_self ψ (v i)) hvi)
      · exact hall (v i₀, ψ (v i₀)) (mem_continuousCompletion_self ψ (v i₀)) hi₀
    linarith

/-! ### Filled-In Monotone Graph and Same-Sign / Odd Sector Theorems -/

/-- The filled-in monotone graph `{(x, y) ∈ ℝ² | (∀ z < x, ψ z ≤ y) ∧ (∀ w > x, y ≤ ψ w)}`
connecting jump discontinuities of a monotone function `ψ` by vertical line segments. -/
@[expose] def monotoneCompletion (ψ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (∀ z < p.1, ψ z ≤ p.2) ∧ (∀ w > p.1, p.2 ≤ ψ w)}

theorem monotoneCompletion_def (ψ : ℝ → ℝ) :
    monotoneCompletion ψ =
      {p : ℝ × ℝ | (∀ z < p.1, ψ z ≤ p.2) ∧ (∀ w > p.1, p.2 ≤ ψ w)} := rfl

@[simp]
theorem mem_monotoneCompletion_iff (ψ : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ monotoneCompletion ψ ↔ (∀ z < p.1, ψ z ≤ p.2) ∧ (∀ w > p.1, p.2 ≤ ψ w) := Iff.rfl

private lemma graph_subset_monotoneCompletion {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    (Set.range fun x : ℝ ↦ (x, ψ x)) ⊆ monotoneCompletion ψ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨fun z hz ↦ hmono (le_of_lt hz), fun w hw ↦ hmono (le_of_lt hw)⟩

private lemma isClosed_monotoneCompletion (ψ : ℝ → ℝ) : IsClosed (monotoneCompletion ψ) := by
  have heq : monotoneCompletion ψ =
      (⋂ z : ℝ, ({p : ℝ × ℝ | p.1 ≤ z} ∪ {p : ℝ × ℝ | ψ z ≤ p.2})) ∩
      (⋂ w : ℝ, ({p : ℝ × ℝ | w ≤ p.1} ∪ {p : ℝ × ℝ | p.2 ≤ ψ w})) := by
    ext p
    simp only [monotoneCompletion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun z ↦ ?_, fun w ↦ ?_⟩
      · by_cases hz : z < p.1
        · exact Or.inr (h1 z hz)
        · exact Or.inl (not_lt.mp hz)
      · by_cases hw : p.1 < w
        · exact Or.inr (h2 w hw)
        · exact Or.inl (not_lt.mp hw)
    · rintro ⟨h1, h2⟩
      refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
      · rcases h1 z with hle | hge
        · linarith
        · exact hge
      · rcases h2 w with hle | hge
        · linarith
        · exact hge
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun z ↦ IsClosed.union ?_ ?_)
    (isClosed_iInter fun w ↦ IsClosed.union ?_ ?_)
  · exact isClosed_le continuous_fst continuous_const
  · exact isClosed_le continuous_const continuous_snd
  · exact isClosed_le continuous_const continuous_fst
  · exact isClosed_le continuous_snd continuous_const

private noncomputable def monotoneCompletionParam (ψ : ℝ → ℝ) (s : ℝ) : ℝ × ℝ :=
  let A : Set ℝ := {x : ℝ | x + ψ x ≤ s}
  let x := sSup A
  (x, s - x)

private lemma monotoneCompletionParam_mem {ψ : ℝ → ℝ} (hmono : Monotone ψ) (s : ℝ) :
    monotoneCompletionParam ψ s ∈ monotoneCompletion ψ := by
  dsimp only [monotoneCompletionParam, monotoneCompletion, Set.mem_ofPred_eq]
  let A : Set ℝ := {x : ℝ | x + ψ x ≤ s}
  have hne : A.Nonempty := by
    refine ⟨min 0 (s - ψ 0), ?_⟩
    change min 0 (s - ψ 0) + ψ (min 0 (s - ψ 0)) ≤ s
    have h1 : min 0 (s - ψ 0) ≤ 0 := min_le_left _ _
    have h2 : min 0 (s - ψ 0) ≤ s - ψ 0 := min_le_right _ _
    linarith [hmono h1]
  have hbdd : BddAbove A := by
    refine ⟨max 0 (s - ψ 0) + 1, fun x hx ↦ ?_⟩
    by_contra! hgt
    have h0 : (0 : ℝ) ≤ max 0 (s - ψ 0) := le_max_left 0 (s - ψ 0)
    have h1 : (0 : ℝ) ≤ x := by linarith
    have h2 : s - ψ 0 < x := by linarith [le_max_right 0 (s - ψ 0)]
    have hxA : x + ψ x ≤ s := hx
    linarith [hmono h1]
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : max z (sSup A - ε) < sSup A := max_lt hz (by linarith)
    obtain ⟨a, haA, hmax_lt⟩ := (lt_csSup_iff hbdd hne).mp hlt
    have hza : z < a := lt_of_le_of_lt (le_max_left _ _) hmax_lt
    have hxa : sSup A - ε < a := lt_of_le_of_lt (le_max_right _ _) hmax_lt
    have ha_le : a + ψ a ≤ s := haA
    linarith [hmono (le_of_lt hza)]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let w' := min w (sSup A + ε)
    have hw'_gt : sSup A < w' := lt_min hw (by linarith)
    have hw'_not : w' ∉ A := fun hmem ↦ not_lt_of_ge (le_csSup hbdd hmem) hw'_gt
    have hs_lt : s < w' + ψ w' := not_le.mp hw'_not
    have hw'_le_w : w' ≤ w := min_le_left _ _
    have hw'_le_eps : w' ≤ sSup A + ε := min_le_right _ _
    linarith [hmono hw'_le_w]

private lemma monotoneCompletionParam_sum (ψ : ℝ → ℝ) (s : ℝ) :
    (monotoneCompletionParam ψ s).1 + (monotoneCompletionParam ψ s).2 = s := by
  simp [monotoneCompletionParam]

private lemma monotoneCompletion_fst_le_of_sum_le {ψ : ℝ → ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ monotoneCompletion ψ) (hq : q ∈ monotoneCompletion ψ)
    (hsum : p.1 + p.2 ≤ q.1 + q.2) :
    p.1 ≤ q.1 := by
  by_contra! hlt
  let m := (q.1 + p.1) / 2
  have hm1 : q.1 < m := by dsimp [m]; linarith
  have hm2 : m < p.1 := by dsimp [m]; linarith
  have h1 : q.2 ≤ ψ m := hq.2 m hm1
  have h2 : ψ m ≤ p.2 := hp.1 m hm2
  linarith

private lemma monotoneCompletion_snd_le_of_sum_le {ψ : ℝ → ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ monotoneCompletion ψ) (hq : q ∈ monotoneCompletion ψ)
    (hsum : p.1 + p.2 ≤ q.1 + q.2) :
    p.2 ≤ q.2 := by
  have hfst : p.1 ≤ q.1 := monotoneCompletion_fst_le_of_sum_le hp hq hsum
  rcases eq_or_lt_of_le hfst with heq | hlt
  · linarith
  · let m := (p.1 + q.1) / 2
    have hm1 : p.1 < m := by dsimp [m]; linarith
    have hm2 : m < q.1 := by dsimp [m]; linarith
    exact le_trans (hp.2 m hm1) (hq.1 m hm2)

private lemma continuous_monotoneCompletionParam {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    Continuous (monotoneCompletionParam ψ) := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {s} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hdist_fst :
      |(monotoneCompletionParam ψ s).1 - (monotoneCompletionParam ψ s₀).1| ≤ |s - s₀| := by
    rcases le_total s s₀ with hle | hle
    · have h1 := monotoneCompletion_fst_le_of_sum_le (monotoneCompletionParam_mem hmono s)
        (monotoneCompletionParam_mem hmono s₀) (by simp [monotoneCompletionParam_sum, hle])
      have h2 := monotoneCompletion_snd_le_of_sum_le (monotoneCompletionParam_mem hmono s)
        (monotoneCompletionParam_mem hmono s₀) (by simp [monotoneCompletionParam_sum, hle])
      rw [_root_.abs_of_nonpos (sub_nonpos.mpr h1), _root_.abs_of_nonpos (sub_nonpos.mpr hle)]
      have hs1 := monotoneCompletionParam_sum ψ s
      have hs0 := monotoneCompletionParam_sum ψ s₀
      linarith
    · have h1 := monotoneCompletion_fst_le_of_sum_le (monotoneCompletionParam_mem hmono s₀)
        (monotoneCompletionParam_mem hmono s) (by simp [monotoneCompletionParam_sum, hle])
      have h2 := monotoneCompletion_snd_le_of_sum_le (monotoneCompletionParam_mem hmono s₀)
        (monotoneCompletionParam_mem hmono s) (by simp [monotoneCompletionParam_sum, hle])
      rw [_root_.abs_of_nonneg (sub_nonneg.mpr h1), _root_.abs_of_nonneg (sub_nonneg.mpr hle)]
      have hs1 := monotoneCompletionParam_sum ψ s
      have hs0 := monotoneCompletionParam_sum ψ s₀
      linarith
  have hdist_snd :
      |(monotoneCompletionParam ψ s).2 - (monotoneCompletionParam ψ s₀).2| ≤ |s - s₀| := by
    rcases le_total s s₀ with hle | hle
    · have h1 := monotoneCompletion_fst_le_of_sum_le (monotoneCompletionParam_mem hmono s)
        (monotoneCompletionParam_mem hmono s₀) (by simp [monotoneCompletionParam_sum, hle])
      have h2 := monotoneCompletion_snd_le_of_sum_le (monotoneCompletionParam_mem hmono s)
        (monotoneCompletionParam_mem hmono s₀) (by simp [monotoneCompletionParam_sum, hle])
      rw [_root_.abs_of_nonpos (sub_nonpos.mpr h2), _root_.abs_of_nonpos (sub_nonpos.mpr hle)]
      have hs1 := monotoneCompletionParam_sum ψ s
      have hs0 := monotoneCompletionParam_sum ψ s₀
      linarith
    · have h1 := monotoneCompletion_fst_le_of_sum_le (monotoneCompletionParam_mem hmono s₀)
        (monotoneCompletionParam_mem hmono s) (by simp [monotoneCompletionParam_sum, hle])
      have h2 := monotoneCompletion_snd_le_of_sum_le (monotoneCompletionParam_mem hmono s₀)
        (monotoneCompletionParam_mem hmono s) (by simp [monotoneCompletionParam_sum, hle])
      rw [_root_.abs_of_nonneg (sub_nonneg.mpr h2), _root_.abs_of_nonneg (sub_nonneg.mpr hle)]
      have hs1 := monotoneCompletionParam_sum ψ s
      have hs0 := monotoneCompletionParam_sum ψ s₀
      linarith
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨lt_of_le_of_lt hdist_fst hdist, lt_of_le_of_lt hdist_snd hdist⟩

private lemma range_monotoneCompletionParam {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    Set.range (monotoneCompletionParam ψ) = monotoneCompletion ψ := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨p.1 + p.2, ?_⟩⟩
  · rintro ⟨s, rfl⟩
    exact monotoneCompletionParam_mem hmono s
  · set q := monotoneCompletionParam ψ (p.1 + p.2)
    have hq := monotoneCompletionParam_mem hmono (p.1 + p.2)
    have hsum : q.1 + q.2 = p.1 + p.2 := monotoneCompletionParam_sum ψ (p.1 + p.2)
    have h1 := monotoneCompletion_fst_le_of_sum_le hp hq (by linarith)
    have h2 := monotoneCompletion_fst_le_of_sum_le hq hp (by linarith)
    ext <;> linarith

/-- For any monotone function `ψ`, its continuous completion `Γ_ψ` is contained in the vertical
jump completion `monotoneCompletion ψ`. -/
theorem continuousCompletion_subset_monotoneCompletion {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    continuousCompletion ψ ⊆ monotoneCompletion ψ := by
  refine continuousCompletion_subset_of_isClosed_isConnected (isClosed_monotoneCompletion ψ) ?_
    (graph_subset_monotoneCompletion hmono)
  rw [← range_monotoneCompletionParam hmono]
  exact isConnected_range (continuous_monotoneCompletionParam hmono)

private lemma isPreconnected_monotoneCompletion_pos {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    IsPreconnected (monotoneCompletion ψ ∩ {p : ℝ × ℝ | 0 < p.1}) := by
  have himg : monotoneCompletion ψ ∩ {p : ℝ × ℝ | 0 < p.1} =
      (monotoneCompletionParam ψ) '' {s : ℝ | 0 < (monotoneCompletionParam ψ s).1} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hp, hpos⟩
      have hmem : p ∈ Set.range (monotoneCompletionParam ψ) := by
        rwa [range_monotoneCompletionParam hmono]
      obtain ⟨s, rfl⟩ := hmem
      exact ⟨s, hpos, rfl⟩
    · rintro ⟨s, hpos, rfl⟩
      exact ⟨monotoneCompletionParam_mem hmono s, hpos⟩
  rw [himg]
  refine IsPreconnected.image ?_ (monotoneCompletionParam ψ)
    (continuous_monotoneCompletionParam hmono).continuousOn
  refine Set.OrdConnected.isPreconnected ⟨fun s₁ hs₁ s₂ hs₂ s hs ↦ ?_⟩
  have hle : (monotoneCompletionParam ψ s₁).1 ≤ (monotoneCompletionParam ψ s).1 :=
    monotoneCompletion_fst_le_of_sum_le (monotoneCompletionParam_mem hmono s₁)
      (monotoneCompletionParam_mem hmono s) (by simp [monotoneCompletionParam_sum, hs.1])
  exact lt_of_lt_of_le hs₁ hle

private lemma isPreconnected_monotoneCompletion_neg {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    IsPreconnected (monotoneCompletion ψ ∩ {p : ℝ × ℝ | p.1 < 0}) := by
  have himg : monotoneCompletion ψ ∩ {p : ℝ × ℝ | p.1 < 0} =
      (monotoneCompletionParam ψ) '' {s : ℝ | (monotoneCompletionParam ψ s).1 < 0} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hp, hneg⟩
      have hmem : p ∈ Set.range (monotoneCompletionParam ψ) := by
        rwa [range_monotoneCompletionParam hmono]
      obtain ⟨s, rfl⟩ := hmem
      exact ⟨s, hneg, rfl⟩
    · rintro ⟨s, hneg, rfl⟩
      exact ⟨monotoneCompletionParam_mem hmono s, hneg⟩
  rw [himg]
  refine IsPreconnected.image ?_ (monotoneCompletionParam ψ)
    (continuous_monotoneCompletionParam hmono).continuousOn
  refine Set.OrdConnected.isPreconnected ⟨fun s₁ hs₁ s₂ hs₂ s hs ↦ ?_⟩
  have hle : (monotoneCompletionParam ψ s).1 ≤ (monotoneCompletionParam ψ s₂).1 :=
    monotoneCompletion_fst_le_of_sum_le (monotoneCompletionParam_mem hmono s)
      (monotoneCompletionParam_mem hmono s₂) (by simp [monotoneCompletionParam_sum, hs.2])
  exact lt_of_le_of_lt hle hs₂

private lemma exists_sector_mem_of_isPreconnected {C : Set (ℝ × ℝ)} (hC : IsPreconnected C)
    (hC0 : ∀ p ∈ C, p.1 ≠ 0) {σ₁ σr : ℝ} (hσr : 0 < σr) (hσ : σr ≤ σ₁)
    {p₁ p₂ : ℝ × ℝ} (hp₁C : p₁ ∈ C) (hp₂C : p₂ ∈ C)
    (hp₁ : p₁.1 ^ 2 / σ₁ ≤ p₁.1 * p₁.2) (hp₂ : p₂.1 * p₂.2 ≤ p₂.1 ^ 2 / σr) :
    ∃ p ∈ C, p.1 ≠ 0 ∧ p.1 ^ 2 / σ₁ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ p.1 ^ 2 / σr := by
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le hσr hσ
  by_cases h1 : p₁.1 * p₁.2 ≤ p₁.1 ^ 2 / σr
  · exact ⟨p₁, hp₁C, hC0 p₁ hp₁C, hp₁, h1⟩
  by_cases h2 : p₂.1 ^ 2 / σ₁ ≤ p₂.1 * p₂.2
  · exact ⟨p₂, hp₂C, hC0 p₂ hp₂C, h2, hp₂⟩
  push Not at h1 h2
  let U₁ : Set (ℝ × ℝ) := {p | p.1 ^ 2 / σr < p.1 * p.2}
  let U₂ : Set (ℝ × ℝ) := {p | p.1 * p.2 < p.1 ^ 2 / σ₁}
  have hU₁ : IsOpen U₁ :=
    isOpen_lt (continuous_fst.pow 2 |>.div_const σr) (continuous_fst.mul continuous_snd)
  have hU₂ : IsOpen U₂ :=
    isOpen_lt (continuous_fst.mul continuous_snd) (continuous_fst.pow 2 |>.div_const σ₁)
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hle : p.1 ^ 2 / σ₁ ≤ p.1 ^ 2 / σr :=
      div_le_div_of_nonneg_left (sq_nonneg _) hσr hσ
    linarith [show p.1 ^ 2 / σr < p.1 * p.2 from hp1, show p.1 * p.2 < p.1 ^ 2 / σ₁ from hp2]
  by_contra! hnone
  have hsub : C ⊆ U₁ ∪ U₂ := by
    intro p hpC
    by_cases hlo : p.1 ^ 2 / σ₁ ≤ p.1 * p.2
    · exact Or.inl (hnone p hpC (hC0 p hpC) hlo)
    · exact Or.inr (not_le.mp hlo)
  rcases hC.subset_or_subset hU₁ hU₂ hdisj hsub with hC1 | hC2
  · exact Set.disjoint_left.mp hdisj (hC1 hp₂C) h2
  · exact Set.disjoint_left.mp hdisj h1 (hC2 hp₁C)

/-- **Repaired Theorem 1, Part 2b (same-sign sector crossing for monotone passive `ψ`)**: if `ψ`
is monotone and `p₁, p₂ ∈ monotoneCompletion ψ` lie on the same side of `0` (`0 < p₁.1 * p₂.1`)
with `p₁.1² / σ₁(H) ≤ p₁.1 * p₁.2` and `p₂.1 * p₂.2 ≤ p₂.1² / σ_r(H)`, then `monotoneCompletion ψ`
contains a nonzero point `(x, y)` inside the sector `x² / σ₁(H) ≤ x y ≤ x² / σ_r(H)`. -/
theorem exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign {P : ℕ}
    (gbar : Fin P → ℝ) (ψ : ℝ → ℝ) (hmono : Monotone ψ) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v)
    {p₁ p₂ : ℝ × ℝ} (hp₁_mem : p₁ ∈ monotoneCompletion ψ) (hp₂_mem : p₂ ∈ monotoneCompletion ψ)
    (hsign : 0 < p₁.1 * p₂.1)
    (hp₁ : p₁.1 ^ 2 / maxSingularValue ((Matrix.circulant gbar).map Complex.ofReal) ≤ p₁.1 * p₁.2)
    (hp₂ :
      p₂.1 * p₂.2 ≤ p₂.1 ^ 2 / minPosSingularValue ((Matrix.circulant gbar).map Complex.ofReal)) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    ∃ p ∈ monotoneCompletion ψ,
      p.1 ≠ 0 ∧ p.1 ^ 2 / maxSingularValue HC ≤ p.1 * p.2 ∧
        p.1 * p.2 ≤ p.1 ^ 2 / minPosSingularValue HC := by
  intro H HC
  have hHC_ne : HC ≠ 0 := map_ofReal_ne_zero_of_isMatrixLureFixedPoint hv_ne hv
  obtain ⟨hmin_pos, hmin_le_max⟩ := minPosSingularValue_pos_and_le_max hHC_ne
  rcases mul_pos_iff.mp hsign with ⟨h1_pos, h2_pos⟩ | ⟨h1_neg, h2_neg⟩
  · obtain ⟨p, ⟨hp_fill, hp_pos⟩, hp0, hlo, hhi⟩ :=
      exists_sector_mem_of_isPreconnected (isPreconnected_monotoneCompletion_pos hmono)
        (fun q hq ↦ ne_of_gt hq.2) hmin_pos hmin_le_max ⟨hp₁_mem, h1_pos⟩ ⟨hp₂_mem, h2_pos⟩
        hp₁ hp₂
    exact ⟨p, hp_fill, hp0, hlo, hhi⟩
  · obtain ⟨p, ⟨hp_fill, hp_neg⟩, hp0, hlo, hhi⟩ :=
      exists_sector_mem_of_isPreconnected (isPreconnected_monotoneCompletion_neg hmono)
        (fun q hq ↦ ne_of_lt hq.2) hmin_pos hmin_le_max ⟨hp₁_mem, h1_neg⟩ ⟨hp₂_mem, h2_neg⟩
        hp₁ hp₂
    exact ⟨p, hp_fill, hp0, hlo, hhi⟩

/-- **Same-sign sector crossing on the graph of a continuous `ψ`**: if `ψ` is continuous on the
closed interval between `x₁` and `x₂` with `0 < x₁ * x₂`, `x₁² / σ₁(H) ≤ x₁ ψ(x₁)`, and
`x₂ ψ(x₂) ≤ x₂² / σ_r(H)`, then `(x, ψ(x)) ∈ Γ_ψ` satisfies `x² / σ₁(H) ≤ x ψ(x) ≤ x² / σ_r(H)`
for some `x ≠ 0`. -/
theorem exists_nonzero_sector_mem_continuousCompletion_of_continuous_passive_sameSign {P : ℕ}
    (gbar : Fin P → ℝ) (ψ : ℝ → ℝ) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v)
    {x₁ x₂ : ℝ} (hcont : ContinuousOn ψ (Set.uIcc x₁ x₂)) (hsign : 0 < x₁ * x₂)
    (hx₁ : x₁ ^ 2 / maxSingularValue ((Matrix.circulant gbar).map Complex.ofReal) ≤ x₁ * ψ x₁)
    (hx₂ : x₂ * ψ x₂ ≤ x₂ ^ 2 / minPosSingularValue ((Matrix.circulant gbar).map Complex.ofReal)) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    ∃ p ∈ continuousCompletion ψ,
      p.1 ≠ 0 ∧ p.1 ^ 2 / maxSingularValue HC ≤ p.1 * p.2 ∧
        p.1 * p.2 ≤ p.1 ^ 2 / minPosSingularValue HC := by
  intro H HC
  have hHC_ne : HC ≠ 0 := map_ofReal_ne_zero_of_isMatrixLureFixedPoint hv_ne hv
  obtain ⟨hmin_pos, hmin_le_max⟩ := minPosSingularValue_pos_and_le_max hHC_ne
  let σ₁ := maxSingularValue HC
  let σr := minPosSingularValue HC
  by_cases h1 : x₁ * ψ x₁ ≤ x₁ ^ 2 / σr
  · exact ⟨(x₁, ψ x₁), mem_continuousCompletion_self ψ x₁, left_ne_zero_of_mul (ne_of_gt hsign),
      hx₁, h1⟩
  by_cases h2 : x₂ ^ 2 / σ₁ ≤ x₂ * ψ x₂
  · exact ⟨(x₂, ψ x₂), mem_continuousCompletion_self ψ x₂, right_ne_zero_of_mul (ne_of_gt hsign),
      h2, hx₂⟩
  push Not at h1 h2
  let f : ℝ → ℝ := fun x ↦ x * ψ x - x ^ 2 / σr
  have hf_cont : ContinuousOn f (Set.uIcc x₁ x₂) :=
    (continuousOn_id.mul hcont).sub ((continuousOn_id.pow 2).div_const σr)
  have hf1 : 0 ≤ f x₁ := by dsimp [f]; linarith
  have hf2 : f x₂ ≤ 0 := by
    dsimp [f]
    have hle : x₂ ^ 2 / σ₁ ≤ x₂ ^ 2 / σr :=
      div_le_div_of_nonneg_left (sq_nonneg _) hmin_pos hmin_le_max
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f x₂) (f x₁) := ⟨hf2, hf1⟩
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_uIcc hf_cont (Set.Icc_subset_uIcc' hzero_mem)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rcases mul_pos_iff.mp hsign with ⟨h1p, h2p⟩ | ⟨h1n, h2n⟩
    · rcases Set.mem_uIcc.mp hx_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    · rcases Set.mem_uIcc.mp hx_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have heq : x * ψ x = x ^ 2 / σr := sub_eq_zero.mp hfx
  refine ⟨(x, ψ x), mem_continuousCompletion_self ψ x, hx0, ?_, le_of_eq heq⟩
  rw [heq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hmin_pos hmin_le_max

private lemma neg_mem_monotoneCompletion_of_odd {ψ : ℝ → ℝ} (hodd : ∀ x : ℝ, ψ (-x) = -ψ x)
    {p : ℝ × ℝ} (hp : p ∈ monotoneCompletion ψ) :
    (-p.1, -p.2) ∈ monotoneCompletion ψ := by
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · have h1 := hp.2 (-z) (by linarith)
    have h2 : ψ (-z) = -ψ z := hodd z
    linarith
  · have h1 := hp.1 (-w) (by linarith)
    have h2 : ψ (-w) = -ψ w := hodd w
    linarith

/-- **Repaired Theorem 1, Part 2c (odd monotone passive nonlinearity, covering `relayFn χ₀`)**:
if `ψ` is passive, monotone, and odd (`∀ x, ψ (-x) = -ψ x`), and `v ≠ 0` solves `v = -H ψ(v)`,
then `monotoneCompletion ψ` contains a nonzero point `(x, y)` inside the sector
`x² / σ₁(H) ≤ x y ≤ x² / σ_r(H)`. -/
theorem exists_nonzero_sector_mem_monotoneCompletion_of_passive_odd {P : ℕ} (hP : 0 < P)
    (gbar : Fin P → ℝ) (ψ : ℝ → ℝ) (hpass : IsPassive ψ) (hmono : Monotone ψ)
    (hodd : ∀ x : ℝ, ψ (-x) = -ψ x) {v : Fin P → ℝ} (hv_ne : v ≠ 0)
    (hv : IsMatrixLureFixedPoint (Matrix.circulant gbar) ψ v) :
    let H := Matrix.circulant gbar;
    let HC := H.map Complex.ofReal;
    ∃ p ∈ monotoneCompletion ψ,
      p.1 ≠ 0 ∧ p.1 ^ 2 / maxSingularValue HC ≤ p.1 * p.2 ∧
        p.1 * p.2 ≤ p.1 ^ 2 / minPosSingularValue HC := by
  have hψ0 : ψ 0 = 0 := by
    have h0 := hodd 0
    simp only [neg_zero] at h0
    linarith
  obtain ⟨⟨p₁, hp₁_mem, hp₁_ne, hp₁_lo⟩, ⟨p₂, hp₂_mem, hp₂_ne, hp₂_hi⟩⟩ :=
    exists_two_points_sector_crossing_of_passive hP gbar ψ hpass hψ0 hv_ne hv
  have hp₁_fill : p₁ ∈ monotoneCompletion ψ :=
    continuousCompletion_subset_monotoneCompletion hmono hp₁_mem
  have hp₂_fill : p₂ ∈ monotoneCompletion ψ :=
    continuousCompletion_subset_monotoneCompletion hmono hp₂_mem
  by_cases hsign : 0 < p₁.1 * p₂.1
  · exact exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign gbar ψ hmono
      hv_ne hv hp₁_fill hp₂_fill hsign hp₁_lo hp₂_hi
  · have hneg_prod : p₁.1 * p₂.1 < 0 :=
      lt_of_le_of_ne (not_lt.mp hsign) (mul_ne_zero hp₁_ne hp₂_ne)
    let p₂' : ℝ × ℝ := (-p₂.1, -p₂.2)
    have hp₂'_fill : p₂' ∈ monotoneCompletion ψ :=
      neg_mem_monotoneCompletion_of_odd hodd hp₂_fill
    have hsign' : 0 < p₁.1 * p₂'.1 := by
      dsimp [p₂']
      linarith [show p₁.1 * (-p₂.1) = -(p₁.1 * p₂.1) by ring, hneg_prod]
    have hp₂'_hi : p₂'.1 * p₂'.2 ≤
        p₂'.1 ^ 2 / minPosSingularValue ((Matrix.circulant gbar).map Complex.ofReal) := by
      dsimp [p₂']
      simpa [neg_mul_neg, neg_sq] using hp₂_hi
    exact exists_nonzero_sector_mem_monotoneCompletion_of_passive_sameSign gbar ψ hmono
      hv_ne hv hp₁_fill hp₂'_fill hsign' hp₁_lo hp₂'_hi

end Papers.arxiv_2609_14336
