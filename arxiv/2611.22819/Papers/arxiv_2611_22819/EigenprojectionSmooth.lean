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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Order
public import PaperLib.Analysis.Matrix.HermitianInverse

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Smooth Spectral Projections for Unitarily Invariant NEPv

This module establishes smoothness of the spectral projection onto the invariant subspace
corresponding to the $k$ smallest eigenvalues of a Hermitian matrix near an eigengap,
using the basis-free Bhatia–Bott formula over `[RCLike 𝕜]` (`ℝ` or `ℂ`) with the uniform
Frobenius norm (`Matrix.Norms.Frobenius`).

## Main declarations

* `Matrix.stiefelSet`: the complex/real Stiefel manifold `{X | Xᴴ * X = 1}` of $n \times k$
  orthonormal matrices.
* `Matrix.symPart`: the Hermitian symmetrization `((1 / 2 : ℝ) : 𝕜) • (A + Aᴴ)`.
* `Matrix.l2_opNorm_le_frobeniusNorm`: domination of the Euclidean operator norm by the
  Frobenius norm.
* `Matrix.contDiffOn_rpow_frobenius`: `C^r` smoothness of real powers on positive definite
  matrices with respect to the Frobenius norm.
* `Matrix.posDef_of_frobenius_norm_sub_lt`, `Matrix.isOpen_posDef_symPart`,
  `Matrix.isOpen_posDef_hermitian`: Frobenius stability and openness of positive definiteness.
* `Matrix.IsHermitian.eigengap`, `Matrix.IsEigenbasisLowestK`: eigengap between the $k$-th and
  $(k + 1)$-st ascending eigenvalues and orthonormal eigenbases for the $k$ smallest eigenvalues.
* `Matrix.exists_isEigenbasisLowestK`, `Matrix.isEigenbasisLowestK_eq_mul_unitary_of_eigengap`,
  `Matrix.isEigenbasisLowestK_mul_conjTranspose_eq_of_eigengap`,
  `Matrix.eigengap_of_l2OpNorm_sub_lt`, `Matrix.eigengap_of_frobenius_norm_sub_lt`: existence,
  uniqueness up to right unitary action, and Weyl stability of the lowest-$k$ eigenspace.
* `Matrix.bhatiaBottProj`, `Matrix.bhatiaBottProj_eq_mul_conjTranspose`,
  `Matrix.bhatiaBottProj_contDiffOn`, `Matrix.exists_nhds_contDiff_spectralProjBelow`,
  `Matrix.orth_mem_stiefelSet`, `Matrix.exists_nhds_contDiff_eigenbasis`: the
  Bhatia–Bott spectral projector, polar orthonormalization on the Stiefel manifold, and local
  `C^∞` smoothness of both the lowest-`k` spectral projection and an adapted orthonormal
  eigenbasis around a Hermitian matrix with an eigengap.

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 1 & Section 2.1–2.2 (`\label{eq:uinepv}`, `\label{lem:param_scf_smooth}`):
  `Matrix.stiefelSet`, `Matrix.IsHermitian.eigengap`, `Matrix.IsEigenbasisLowestK`,
  `Matrix.exists_nhds_contDiff_spectralProjBelow`, and
  `Matrix.exists_nhds_contDiff_eigenbasis`.

-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Private `L2Operator` Bridges for Frobenius Transport -/

section L2OpBridge

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private def L2OpMat (m 𝕜 : Type*) := Matrix m m 𝕜

private instance instL2OpMatNormedAddCommGroup (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m]
    [DecidableEq m] : NormedAddCommGroup (L2OpMat m 𝕜) :=
  inferInstanceAs (NormedAddCommGroup (Matrix m m 𝕜))

private instance instL2OpMatNormedSpace (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    NormedSpace 𝕜 (L2OpMat m 𝕜) :=
  inferInstanceAs (NormedSpace 𝕜 (Matrix m m 𝕜))

private instance instL2OpMatNormedSpaceReal (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m]
    [DecidableEq m] : NormedSpace ℝ (L2OpMat m 𝕜) :=
  NormedSpace.restrictScalars ℝ 𝕜 (L2OpMat m 𝕜)

private def L2OpMat.equiv (m 𝕜 : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    Matrix m m 𝕜 ≃ₗ[ℝ] L2OpMat m 𝕜 where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' r x := by
    change (r • x : Matrix m m 𝕜) = (r : 𝕜) • (x : Matrix m m 𝕜)
    ext i j
    simp [Algebra.smul_def]
  left_inv _ := rfl
  right_inv _ := rfl

private lemma l2OpMat_contDiffOn_rpow {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (s : ℝ) {r : ℕ∞ω} :
    ContDiffOn ℝ r (fun P : L2OpMat m 𝕜 ↦ L2OpMat.equiv m 𝕜 ((L2OpMat.equiv m 𝕜).symm P ^ s))
      {P : L2OpMat m 𝕜 | ((L2OpMat.equiv m 𝕜).symm P).PosDef} := by
  have h : ContDiffOn 𝕜 r
      (fun P : L2OpMat m 𝕜 ↦ L2OpMat.equiv m 𝕜 ((L2OpMat.equiv m 𝕜).symm P ^ s))
      {P : L2OpMat m 𝕜 | ((L2OpMat.equiv m 𝕜).symm P).PosDef} :=
    _root_.Matrix.contDiffOn_rpow (n := m) (𝕜 := 𝕜) s (k := r)
  have : IsScalarTower ℝ 𝕜 (L2OpMat m 𝕜) :=
    RestrictScalars.isScalarTower ℝ 𝕜 (L2OpMat m 𝕜)
  exact h.restrict_scalars ℝ

private lemma posDef_of_toEuclideanCLM_sub_lt {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Nonempty m] {P₀ P : Matrix m m 𝕜} (hP₀ : P₀.PosDef) (hP : P.IsHermitian)
    (hdist : ‖toEuclideanCLM (𝕜 := 𝕜) (P - P₀)‖ < hP₀.isHermitian.minEigenvalue) :
    P.PosDef := by
  have hmin : 0 < hP₀.isHermitian.minEigenvalue := hP₀.minEigenvalue_pos
  have hb : ‖P₀ - P‖ / hP₀.isHermitian.minEigenvalue < 1 := by
    rw [div_lt_one hmin, norm_sub_rev, ← l2_opNorm_toEuclideanCLM]
    exact hdist
  exact hP₀.posDef_of_l2_opNorm_sub_le hP hb (by rw [div_mul_cancel₀ _ hmin.ne'])

private lemma abs_eigenvaluesInc_sub_le_toEuclideanCLM {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card m)) :
    |hA.eigenvaluesInc i - hB.eigenvaluesInc i| ≤ ‖toEuclideanCLM (𝕜 := 𝕜) (A - B)‖ := by
  rw [l2_opNorm_toEuclideanCLM]
  exact hA.abs_eigenvaluesInc_sub_le_l2_opNorm hB i

end L2OpBridge

open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### Stiefel Carrier, Hermitian Symmetrization, and Frobenius–Operator Bridge -/

section StiefelAndSymPart

/-- The Stiefel manifold of `n × k` matrices with orthonormal columns (`Xᴴ * X = 1`). -/
def stiefelSet (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) : Set (Matrix (Fin n) (Fin k) 𝕜) :=
  {X | Xᴴ * X = 1}

/-- Definitional unfolding of `Matrix.stiefelSet`. -/
theorem stiefelSet_def (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) :
    stiefelSet 𝕜 n k = {X : Matrix (Fin n) (Fin k) 𝕜 | Xᴴ * X = 1} :=
  rfl

/-- Membership characterization for `Matrix.stiefelSet`. -/
@[simp, grind =]
theorem mem_stiefelSet_iff {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} :
    X ∈ stiefelSet 𝕜 n k ↔ Xᴴ * X = 1 :=
  Iff.rfl

/-- A matrix in `stiefelSet 𝕜 n k` satisfies `Xᴴ * X = 1`. -/
theorem conjTranspose_mul_self_of_mem_stiefelSet {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    Xᴴ * X = 1 :=
  hX

/-- Right multiplication by a unitary matrix preserves `stiefelSet`. -/
theorem mul_mem_stiefelSet {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    X * Q ∈ stiefelSet 𝕜 n k := by
  rw [mem_stiefelSet_iff, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X Q,
    hX, Matrix.one_mul]
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ

/-- Every matrix in `stiefelSet 𝕜 n k` has squared Frobenius norm `k`. -/
theorem frobenius_norm_sq_of_mem_stiefelSet {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    ‖X‖ ^ 2 = (k : ℝ) := by
  have hinner : (⟪X, X⟫_𝕜 : 𝕜) = ((k : ℝ) : 𝕜) := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, hX, trace_one, Fintype.card_fin,
      RCLike.ofReal_natCast]
  have hsq : ((‖X‖ ^ 2 : ℝ) : 𝕜) = ((k : ℝ) : 𝕜) := by
    simpa [← inner_self_eq_norm_sq_to_K] using hinner
  exact RCLike.ofReal_injective hsq

/-- The Hermitian part `((1 / 2 : ℝ) : 𝕜) • (A + Aᴴ)` of a square matrix `A`. -/
def symPart {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  ((1 / 2 : ℝ) : 𝕜) • (A + Aᴴ)

/-- Definitional unfolding of `symPart`. -/
theorem symPart_def {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) :
    symPart A = ((1 / 2 : ℝ) : 𝕜) • (A + Aᴴ) :=
  rfl

/-- `symPart A` is always Hermitian. -/
@[simp]
theorem isHermitian_symPart {𝕜 m : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) :
    (symPart A).IsHermitian := by
  rw [symPart_def, IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
    RCLike.star_def, RCLike.conj_ofReal, add_comm]

/-- A Hermitian matrix equals its own Hermitian part. -/
theorem IsHermitian.symPart_eq {𝕜 m : Type*} [RCLike 𝕜] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : symPart A = A := by
  rw [symPart_def, hA.eq, ← two_smul 𝕜 A, smul_smul, one_div, RCLike.ofReal_inv,
    RCLike.ofReal_ofNat, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `symPart` as a real linear map. -/
private def symPartLinearMap (𝕜 m : Type*) [RCLike 𝕜] :
    Matrix m m 𝕜 →ₗ[ℝ] Matrix m m 𝕜 where
  toFun := symPart
  map_add' A B := by
    simp only [symPart_def, conjTranspose_add]
    rw [add_add_add_comm, smul_add]
  map_smul' r A := by
    rw [symPart_def, RingHom.id_apply, conjTranspose_smul, star_trivial, symPart_def,
      ← smul_add, smul_comm r]

/-- Taking the Hermitian part does not increase the Frobenius norm. -/
theorem frobenius_norm_symPart_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (A : Matrix m m 𝕜) : ‖symPart A‖ ≤ ‖A‖ := by
  rw [symPart_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖A + Aᴴ‖ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖Aᴴ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖A‖ := by rw [frobenius_norm_conjTranspose]; ring

/-- `Matrix.symPart` is `C^r` in the Frobenius norm for every `r : ℕ∞ω`. -/
theorem contDiff_symPart {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {r : ℕ∞ω} :
    ContDiff ℝ r (symPart : Matrix m m 𝕜 → Matrix m m 𝕜) := by
  let L : Matrix m m 𝕜 →L[ℝ] Matrix m m 𝕜 :=
    { symPartLinearMap 𝕜 m with
      cont := LinearMap.continuous_of_finiteDimensional (symPartLinearMap 𝕜 m) }
  exact L.contDiff

end StiefelAndSymPart

section NormAndSmoothnessBridge

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Euclidean operator norm of a square matrix (via `Matrix.toEuclideanCLM`) is at most its
Frobenius norm. -/
theorem l2_opNorm_le_frobeniusNorm {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m 𝕜) : ‖toEuclideanCLM (𝕜 := 𝕜) A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have hsq : ‖toEuclideanCLM (𝕜 := 𝕜) A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
    calc ∑ i : m, ‖(toEuclideanCLM (𝕜 := 𝕜) A x) i‖ ^ 2
        = ∑ i : m, ‖∑ j : m, A i j * x j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ‖(A *ᵥ WithLp.ofLp x) i‖ ^ 2 = _
          rw [Matrix.mulVec_apply_eq_sum]
      _ ≤ ∑ i : m, (∑ j : m, ‖A i j‖ * ‖x j‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)) 2
      _ ≤ ∑ i : m, (∑ j : m, ‖A i j‖ ^ 2) * (∑ j : m, ‖x j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖)
      _ = (∑ i : m, ∑ j : m, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
          rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg A) (norm_nonneg x))).2

/-- Every real power `P ↦ P ^ s` is `C^r` on the positive definite matrices with respect to the
Frobenius norm, for every `r : ℕ∞ω`. -/
theorem contDiffOn_rpow_frobenius (s : ℝ) {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ∞ω} :
    ContDiffOn ℝ r (fun P : Matrix m m 𝕜 ↦ P ^ s) {P | P.PosDef} := by
  let : FiniteDimensional ℝ (L2OpMat m 𝕜) := Module.Finite.equiv (L2OpMat.equiv m 𝕜)
  let f_to : Matrix m m 𝕜 →ₗ[ℝ] L2OpMat m 𝕜 := L2OpMat.equiv m 𝕜
  let f_inv : L2OpMat m 𝕜 →ₗ[ℝ] Matrix m m 𝕜 := (L2OpMat.equiv m 𝕜).symm
  let e : Matrix m m 𝕜 ≃L[ℝ] L2OpMat m 𝕜 :=
    { toLinearEquiv := L2OpMat.equiv m 𝕜
      continuous_toFun := LinearMap.continuous_of_finiteDimensional f_to
      continuous_invFun := LinearMap.continuous_of_finiteDimensional f_inv }
  have hcomp : ContDiffOn ℝ r (fun P : Matrix m m 𝕜 ↦ P ^ s) {P | P.PosDef} :=
    (e.symm.contDiff (n := r)).comp_contDiffOn
      ((l2OpMat_contDiffOn_rpow (𝕜 := 𝕜) (m := m) s (r := r)).comp
        ((e.contDiff (n := r)).contDiffOn (s := {P : Matrix m m 𝕜 | P.PosDef}))
        fun P hP ↦ hP)
  exact hcomp

/-- A Hermitian matrix within `λ_min(P₀)` of a positive definite matrix `P₀` in the Frobenius
norm is positive definite. -/
theorem posDef_of_frobenius_norm_sub_lt {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {P₀ P : Matrix m m 𝕜} (hP₀ : P₀.PosDef) (hP : P.IsHermitian)
    (hdist : ‖P - P₀‖ < hP₀.isHermitian.minEigenvalue) :
    P.PosDef :=
  posDef_of_toEuclideanCLM_sub_lt hP₀ hP ((l2_opNorm_le_frobeniusNorm (P - P₀)).trans_lt hdist)

/-- The set of matrices whose Hermitian part `symPart P` is positive definite is open in the
native matrix topology (and hence in the Frobenius norm). -/
theorem isOpen_posDef_symPart {m : Type*} [Finite m] :
    IsOpen {P : Matrix m m 𝕜 | (symPart P).PosDef} := by
  have := Fintype.ofFinite m
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [show {P : Matrix m m 𝕜 | (symPart P).PosDef} = Set.univ from Set.eq_univ_iff_forall.mpr
      fun P ↦ ⟨isHermitian_symPart P, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩]
    exact isOpen_univ
  · rw [isOpen_iff_forall_mem_open]
    intro P₀ hP₀
    set δ : ℝ := hP₀.isHermitian.minEigenvalue / (Fintype.card m + 1)
    have hδ : 0 < δ := div_pos hP₀.minEigenvalue_pos (by positivity)
    let U : Set (Matrix m m 𝕜) := ⋂ i : m, ⋂ j : m, {P : Matrix m m 𝕜 | ‖P i j - P₀ i j‖ < δ}
    refine ⟨U, fun P hP ↦ ?_, ?_, ?_⟩
    · have hentry : ∀ i j, ‖P i j - P₀ i j‖ ≤ δ := fun i j ↦ by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hP
        exact (hP i j).le
      have hnorm : ‖P - P₀‖ ≤ (Fintype.card m : ℝ) * δ := by
        have hsq : ‖P - P₀‖ ^ 2 ≤ ((Fintype.card m : ℝ) * δ) ^ 2 := by
          rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
          simp only [Real.rpow_two, Matrix.sub_apply]
          calc ∑ i : m, ∑ j : m, ‖P i j - P₀ i j‖ ^ 2
              ≤ ∑ _i : m, ∑ _j : m, δ ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
            _ = ((Fintype.card m : ℝ) * δ) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                ring
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Nat.cast_nonneg _) hδ.le)).2
      have hlt : ‖symPart P - symPart P₀‖ < hP₀.isHermitian.minEigenvalue := by
        have hsym_sub : symPart P - symPart P₀ = symPart (P - P₀) := by
          ext i j
          simp only [symPart_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
            conjTranspose_apply, smul_eq_mul, star_sub]
          ring
        rw [hsym_sub]
        refine (frobenius_norm_symPart_le (P - P₀)).trans_lt (hnorm.trans_lt ?_)
        have hpos_m : (0 : ℝ) < (Fintype.card m : ℝ) + 1 := by positivity
        dsimp [δ]
        rw [← mul_div_assoc, div_lt_iff₀ hpos_m]
        nlinarith [hP₀.minEigenvalue_pos]
      exact posDef_of_frobenius_norm_sub_lt hP₀ (isHermitian_symPart P) hlt
    · refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
      have hcont : Continuous (fun P : Matrix m m 𝕜 ↦ ‖P i j - P₀ i j‖) :=
        ((continuous_apply_apply i j).sub continuous_const).norm
      exact isOpen_lt hcont continuous_const
    · simp [U, hδ]

/-- Positive definiteness defines an open subset of the space of Hermitian matrices. -/
theorem isOpen_posDef_hermitian {m : Type*} [Finite m] :
    IsOpen {P : {M : Matrix m m 𝕜 // M.IsHermitian} | P.1.PosDef} := by
  have hpre : {P : {M : Matrix m m 𝕜 // M.IsHermitian} | P.1.PosDef} =
      Subtype.val ⁻¹' {M : Matrix m m 𝕜 | (symPart M).PosDef} := by
    ext ⟨M, hM⟩
    simp [IsHermitian.symPart_eq hM]
  rw [hpre]
  exact isOpen_posDef_symPart.preimage continuous_subtype_val

end NormAndSmoothnessBridge

/-! ### Eigengap and Lowest-$k$ Orthonormal Eigenbases -/

section EigengapAndEigenbasis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `hA.eigengap hk₀ hk` states that the `k`-th ascending eigenvalue of a Hermitian matrix `A`
is strictly smaller than the `(k + 1)`-st ascending eigenvalue (`λ_{k-1} < λ_k`). -/
def IsHermitian.eigengap {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hk₀ : 0 < k) (hk : k < n) : Prop :=
  hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ <
    hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩

/-- Characterization of `Matrix.IsHermitian.eigengap`. -/
@[simp, grind =]
theorem IsHermitian.eigengap_def {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hk₀ : 0 < k) (hk : k < n) :
    IsHermitian.eigengap hA hk₀ hk ↔
      hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ <
        hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ :=
  Iff.rfl

/-- `IsEigenbasisLowestK A hA Y` says that `Y ∈ stiefelSet 𝕜 n k` spans an `A`-invariant
subspace (`A * Y = Y * (Yᴴ * A * Y)`) whose compressed Hermitian matrix `Yᴴ * A * Y` has
ascending eigenvalues matching the `k` smallest ascending eigenvalues of `A`. -/
def IsEigenbasisLowestK {n k : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsHermitian)
    (Y : Matrix (Fin n) (Fin k) 𝕜) : Prop :=
  Y ∈ stiefelSet 𝕜 n k ∧ A * Y = Y * (Yᴴ * A * Y) ∧
    ∃ (hk : k ≤ n) (hYA : (Yᴴ * A * Y).IsHermitian),
      ∀ i : Fin k,
        hYA.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i) =
          hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.2 hk⟩

/-- Characterization of `Matrix.IsEigenbasisLowestK`. -/
theorem isEigenbasisLowestK_def {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {Y : Matrix (Fin n) (Fin k) 𝕜} :
    IsEigenbasisLowestK A hA Y ↔
      Y ∈ stiefelSet 𝕜 n k ∧ A * Y = Y * (Yᴴ * A * Y) ∧
        ∃ (hk : k ≤ n) (hYA : (Yᴴ * A * Y).IsHermitian),
          ∀ i : Fin k,
            hYA.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm i) =
              hA.eigenvaluesInc ⟨i.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.2 hk⟩ :=
  Iff.rfl

/-- Right multiplication by a `k × k` unitary matrix preserves `IsEigenbasisLowestK`. -/
theorem isEigenbasisLowestK_mul_unitary {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {Y : Matrix (Fin n) (Fin k) 𝕜} {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hY : IsEigenbasisLowestK A hA Y) (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    IsEigenbasisLowestK A hA (Y * Q) := by
  rcases hY with ⟨hYst, hYinv, hk, hYA, hYeig⟩
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQmul' : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  refine ⟨mul_mem_stiefelSet hYst hQ, ?_, hk, isHermitian_conjTranspose_mul_mul (Y * Q) hA, ?_⟩
  · have hcomp : (Y * Q)ᴴ * A * (Y * Q) = Qᴴ * (Yᴴ * A * Y) * Q := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hcomp]
    calc A * (Y * Q) = (A * Y) * Q := (Matrix.mul_assoc A Y Q).symm
      _ = (Y * (Yᴴ * A * Y)) * Q := by rw [hYinv]
      _ = Y * (Q * Qᴴ) * (Yᴴ * A * Y) * Q := by rw [hQmul, Matrix.mul_one]
      _ = (Y * Q) * (Qᴴ * (Yᴴ * A * Y) * Q) := by simp only [Matrix.mul_assoc]
  · intro i
    have hcomp : (Y * Q)ᴴ * A * (Y * Q) = Qᴴ * (Yᴴ * A * Y) * Q := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have hcongr := IsHermitian.eigenvaluesInc_congr hcomp
      (isHermitian_conjTranspose_mul_mul (Y * Q) hA) (isHermitian_conjTranspose_mul_mul Q hYA)
    rw [congrFun hcongr (Fin.cast (Fintype.card_fin k).symm i),
      hYA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQmul'
        (Fin.cast (Fintype.card_fin k).symm i),
      hYeig i]

/-- Every Hermitian `n × n` matrix admits an orthonormal eigenbasis for its `k ≤ n` smallest
eigenvalues. -/
theorem exists_isEigenbasisLowestK {n k : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hk : k ≤ n) : ∃ Y : Matrix (Fin n) (Fin k) 𝕜, IsEigenbasisLowestK A hA Y := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let φ : Fin k → Fin (Fintype.card (Fin n)) := fun j ↦
    (⟨j.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le j.2 hk⟩ :
      Fin (Fintype.card (Fin n))).rev
  have hφ : Function.Injective φ := by
    intro i j hij
    have h1 := Fin.rev_inj.mp hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let Y : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun r j ↦ b (φ j) r
  have hYst : Y ∈ stiefelSet 𝕜 n k := by
    rw [mem_stiefelSet_iff]
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Y, Matrix.of_apply]
    have hinner : ∑ r : Fin n, star (b (φ i) r) * b (φ j) r = ⟪b (φ i), b (φ j)⟫_𝕜 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal (φ i) (φ j)]
    simp [hφ.eq_iff, Matrix.one_apply]
  let d : Fin k → ℝ := fun j ↦
    hA.eigenvaluesInc ⟨j.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le j.2 hk⟩
  let D : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun j ↦ (d j : 𝕜)
  have hAY : A * Y = Y * D := by
    have hcol : ∀ j : Fin k, A.toEuclideanLin (b (φ j)) = (d j : 𝕜) • b (φ j) := by
      intro j
      have happ := hT.apply_eigenvectorBasis finrank_euclideanSpace (φ j)
      simpa only [d, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀, φ, Fin.rev_rev]
        using happ
    ext r j
    have hr := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v r) (hcol j)
    have hmulVec : (A * Y) r j = (A.toEuclideanLin (b (φ j))) r := by
      change _ = (A *ᵥ (b (φ j)).ofLp) r
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y, Matrix.of_apply]
    rw [hmulVec, hr]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, D, Matrix.mul_diagonal, Y,
      Matrix.of_apply, mul_comm]
  have hYAY : Yᴴ * A * Y = D := by
    rw [Matrix.mul_assoc, hAY, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_stiefelSet hYst,
      Matrix.one_mul]
  have hD : D.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint, RCLike.star_def]
  have hd_mono : Monotone d := fun i j hij ↦
    hA.eigenvaluesInc_mono (Fin.le_def.mpr hij)
  refine ⟨Y, hYst, by rw [hYAY, hAY], hk, isHermitian_conjTranspose_mul_mul Y hA, fun i ↦ ?_⟩
  have hcongr := IsHermitian.eigenvaluesInc_congr hYAY
    (isHermitian_conjTranspose_mul_mul Y hA) hD
  rw [congrFun hcongr (Fin.cast (Fintype.card_fin k).symm i),
    hD.eigenvaluesInc_diagonal hd_mono]
  exact congrArg d (Fin.ext rfl)

private def stiefelToEuclideanLinearIsometry {n k : ℕ} {Y : Matrix (Fin n) (Fin k) 𝕜}
    (hY : Y ∈ stiefelSet 𝕜 n k) :
    EuclideanSpace 𝕜 (Fin k) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  LinearMap.isometryOfInner (toEuclideanLin Y) fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪x, (toEuclideanLin Yᴴ ∘ₗ toEuclideanLin Y) y⟫_𝕜 = ⟪x, y⟫_𝕜
    rw [toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same,
      conjTranspose_mul_self_of_mem_stiefelSet hY, toLpLin_one, LinearMap.id_apply]

/-- Under an eigengap `λ_{k-1} < λ_k`, any `Y` satisfying `IsEigenbasisLowestK A hA Y` has
column space equal to the point-spectral subspace of `A.toEuclideanLin` for
`(-∞, λ_{k-1}(A)]`. -/
private lemma range_toEuclideanLin_eq_pointSpectralSubspace_of_eigengap {n k : ℕ}
    (hk₀ : 0 < k) (hk : k < n) {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hgap : IsHermitian.eigengap hA hk₀ hk) {Y : Matrix (Fin n) (Fin k) 𝕜}
    (hY : IsEigenbasisLowestK A hA Y) :
    LinearMap.range (toEuclideanLin Y) =
      Module.End.pointSpectralSubspace (toEuclideanLin A)
        (Set.Iic (hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩)) := by
  classical
  rcases hY with ⟨hYst, hYinv, _, hYA, hYeig⟩
  set μmax : ℝ := hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩
  set W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    Module.End.pointSpectralSubspace (toEuclideanLin A) (Set.Iic μmax)
  set S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := LinearMap.range (toEuclideanLin Y)
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hS_inv : ∀ x ∈ S, A.toEuclideanLin x ∈ S := by
    rintro _ ⟨c, rfl⟩
    refine ⟨(Yᴴ * A * Y).toEuclideanLin c, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, toEuclideanLin, toEuclideanLin,
      toEuclideanLin, ← toLpLin_mul_same, ← toLpLin_mul_same, ← hYinv]
  let hiso := stiefelToEuclideanLinearIsometry hYst
  have hfinS : Module.finrank 𝕜 S = k := by
    rw [LinearMap.finrank_range_of_inj (f := toEuclideanLin Y) hiso.injective,
      finrank_euclideanSpace_fin]
  have hfinW : Module.finrank 𝕜 W = k := by
    rw [hT.finrank_pointSpectralSubspace finrank_euclideanSpace (Set.Iic μmax)]
    have hset : {i : Fin (Fintype.card (Fin n)) |
        hT.eigenvalues finrank_euclideanSpace i ∈ Set.Iic μmax} =
        Set.range (fun j : Fin k ↦
          (⟨j.1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))).rev) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_range]
      change hA.eigenvalues₀ i ≤ μmax ↔ _
      rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀]
      constructor
      · intro hi
        have hlt : i.rev.1 < k := by
          by_contra! hge
          have hle : (⟨k, by rw [Fintype.card_fin]; exact hk⟩ :
              Fin (Fintype.card (Fin n))) ≤ i.rev := Fin.le_def.mpr hge
          have hgap' : μmax < hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ := hgap
          linarith [hA.eigenvaluesInc_mono hle]
        refine ⟨⟨i.rev.1, hlt⟩, Fin.ext ?_⟩
        simp only [Fin.val_rev]
        have h1 := i.2
        omega
      · rintro ⟨j, rfl⟩
        rw [Fin.rev_rev]
        exact hA.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp; have := j.2; omega))
    rw [hset, Set.ncard_range_of_injective]
    · simp
    · intro a b hab
      have hrev := Fin.rev_inj.mp hab
      exact Fin.ext (by simpa using congrArg Fin.val hrev)
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hk₀⟩⟩
  have hYA_max : hYA.maxEigenvalue = μmax := by
    rw [hYA.maxEigenvalue_eq_eigenvaluesInc_last]
    have hk1 : k - 1 < k := Nat.sub_lt hk₀ Nat.one_pos
    have heq := hYeig ⟨k - 1, hk1⟩
    rw [show (Fin.cast (Fintype.card_fin k).symm ⟨k - 1, hk1⟩ : Fin (Fintype.card (Fin k))) =
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
        Fin.ext (by simp [Fintype.card_fin])] at heq
    exact heq
  have hbound : ∀ x ∈ S, RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ≤ μmax * ‖x‖ ^ 2 := by
    rintro _ ⟨c, rfl⟩
    have hnorm : ‖toEuclideanLin Y c‖ = ‖c‖ := hiso.norm_map c
    have hinner : ⟪A.toEuclideanLin (toEuclideanLin Y c), toEuclideanLin Y c⟫_𝕜 =
        ⟪(Yᴴ * A * Y).toEuclideanLin c, c⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_left (toEuclideanLin Y),
        ← toEuclideanLin_conjTranspose_eq_adjoint]
      congr 1
      change (toEuclideanLin Yᴴ ∘ₗ (toEuclideanLin A ∘ₗ toEuclideanLin Y)) c =
        (Yᴴ * A * Y).toEuclideanLin c
      rw [toEuclideanLin, toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same,
        ← toLpLin_mul_same, Matrix.mul_assoc]
    have hquad := hYA.re_inner_le_maxEigenvalue_mul_norm_sq c
    rw [hYA_max] at hquad
    have hsym : RCLike.re ⟪(Yᴴ * A * Y).toEuclideanLin c, c⟫_𝕜 =
        RCLike.re ⟪c, (Yᴴ * A * Y).toEuclideanLin c⟫_𝕜 := by
      rw [← inner_conj_symm, RCLike.conj_re]
    rw [hnorm, hinner, hsym]
    exact hquad
  have hPin : Module.End.PointSpectrumIn A.toEuclideanLin S (Set.Iic μmax) :=
    Module.End.pointSpectrumIn_Iic_of_re_inner_apply_self_le hbound
  have hSW : S ≤ W := by
    intro x hx
    set hS := hT.restrict_invariant hS_inv
    set bS := hS.eigenvectorBasis (rfl : Module.finrank 𝕜 S = Module.finrank 𝕜 S)
    have hdecomp := bS.toBasis.sum_repr ⟨x, hx⟩
    have hval := congrArg Subtype.val hdecomp
    simp only [Submodule.coe_sum, SetLike.val_smul, OrthonormalBasis.coe_toBasis] at hval
    rw [← hval]
    refine W.sum_mem fun i _ ↦ W.smul_mem _ ?_
    have heig_mem : hS.eigenvalues rfl i ∈ Set.Iic μmax := by
      refine (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp hPin)
        (Module.End.mem_restrictedPointSpectrum (bS i).2 ?_ ?_)
      · exact_mod_cast bS.orthonormal.ne_zero i
      · exact congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
    refine Module.End.eigenspace_le_pointSpectralSubspace heig_mem ?_
    rw [Module.End.mem_eigenspace_iff]
    exact congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  exact Submodule.eq_of_le_of_finrank_eq hSW (hfinS.trans hfinW.symm)

/-- Under an eigengap `λ_{k-1} < λ_k`, any two lowest-`k` orthonormal eigenbases `Y₁, Y₂`
differ only by right multiplication by a `k × k` unitary matrix. -/
theorem isEigenbasisLowestK_eq_mul_unitary_of_eigengap {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hgap : IsHermitian.eigengap hA hk₀ hk)
    {Y₁ Y₂ : Matrix (Fin n) (Fin k) 𝕜} (hY₁ : IsEigenbasisLowestK A hA Y₁)
    (hY₂ : IsEigenbasisLowestK A hA Y₂) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, Y₂ = Y₁ * Q := by
  have hrange : LinearMap.range (toEuclideanLin Y₁) = LinearMap.range (toEuclideanLin Y₂) :=
    (range_toEuclideanLin_eq_pointSpectralSubspace_of_eigengap hk₀ hk hA hgap hY₁).trans
      (range_toEuclideanLin_eq_pointSpectralSubspace_of_eigengap hk₀ hk hA hgap hY₂).symm
  have hmul : Y₁ * (Y₁ᴴ * Y₂) = Y₂ := by
    apply Matrix.toEuclideanLin.injective
    ext x : 1
    have hx₂ : toEuclideanLin Y₂ x ∈ LinearMap.range (toEuclideanLin Y₁) := by
      rw [hrange]
      exact ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := hx₂
    have hcomp : (toEuclideanLin Y₁ ∘ₗ toEuclideanLin Y₁ᴴ) (toEuclideanLin Y₂ x) =
        toEuclideanLin Y₂ x := by
      rw [← hc]
      change (toEuclideanLin Y₁ ∘ₗ (toEuclideanLin Y₁ᴴ ∘ₗ toEuclideanLin Y₁)) c = _
      rw [toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same,
        conjTranspose_mul_self_of_mem_stiefelSet hY₁.1, toLpLin_one, LinearMap.comp_id]
    rw [← LinearMap.comp_apply] at hcomp
    simpa only [toEuclideanLin, ← toLpLin_mul_same, Matrix.mul_assoc] using hcomp
  refine ⟨Y₁ᴴ * Y₂, ?_, hmul.symm⟩
  rw [mem_unitaryGroup_iff']
  calc star (Y₁ᴴ * Y₂) * (Y₁ᴴ * Y₂)
      = Y₂ᴴ * (Y₁ * (Y₁ᴴ * Y₂)) := by simp only [star_eq_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Y₂ᴴ * Y₂ := by rw [hmul]
    _ = 1 := conjTranspose_mul_self_of_mem_stiefelSet hY₂.1

/-- Under an eigengap `λ_{k-1} < λ_k`, the rank-`k` orthogonal projection `Y * Yᴴ` is
independent of the choice of lowest-`k` orthonormal eigenbasis `Y`. -/
theorem isEigenbasisLowestK_mul_conjTranspose_eq_of_eigengap {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hgap : IsHermitian.eigengap hA hk₀ hk)
    {Y₁ Y₂ : Matrix (Fin n) (Fin k) 𝕜} (hY₁ : IsEigenbasisLowestK A hA Y₁)
    (hY₂ : IsEigenbasisLowestK A hA Y₂) :
    Y₁ * Y₁ᴴ = Y₂ * Y₂ᴴ := by
  obtain ⟨Q, hQ, rfl⟩ := isEigenbasisLowestK_eq_mul_unitary_of_eigengap hk₀ hk hA hgap hY₁ hY₂
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  calc Y₁ * Y₁ᴴ = Y₁ * (Q * Qᴴ) * Y₁ᴴ := by rw [hQmul, Matrix.mul_one]
    _ = (Y₁ * Q) * (Y₁ * Q)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Weyl stability of the eigengap**: if `A₀` has an eigengap `λ_{k-1}(A₀) < λ_k(A₀)` and `A`
is a Hermitian matrix within `(λ_k(A₀) - λ_{k-1}(A₀)) / 2` of `A₀` in Euclidean operator norm,
then the midpoint `μ := (λ_{k-1}(A₀) + λ_k(A₀)) / 2` separates `λ_{k-1}(A)` from `λ_k(A)` and
`A` inherits the eigengap. -/
theorem eigengap_of_l2OpNorm_sub_lt {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A₀ A : Matrix (Fin n) (Fin n) 𝕜} (hA₀ : A₀.IsHermitian) (hA : A.IsHermitian)
    (hnorm : ‖toEuclideanCLM (𝕜 := 𝕜) (A - A₀)‖ <
      (hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ -
        hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩) / 2) :
    let μ := (hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ +
      hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩) / 2
    hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ < μ ∧
      μ < hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ ∧
      IsHermitian.eigengap hA hk₀ hk := by
  have hlow :=
    abs_eigenvaluesInc_sub_le_toEuclideanCLM hA hA₀ ⟨k - 1, by rw [Fintype.card_fin]; omega⟩
  have hhigh :=
    abs_eigenvaluesInc_sub_le_toEuclideanCLM hA hA₀ ⟨k, by rw [Fintype.card_fin]; exact hk⟩
  have hlow' : hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ <
      (hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ +
        hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩) / 2 := by
    linarith [(abs_le.mp hlow).2]
  have hhigh' : (hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ +
      hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩) / 2 <
      hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ := by
    linarith [(abs_le.mp hhigh).1]
  exact ⟨hlow', hhigh', hlow'.trans hhigh'⟩

/-- Frobenius-norm version of `Matrix.eigengap_of_l2OpNorm_sub_lt`. -/
theorem eigengap_of_frobenius_norm_sub_lt {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A₀ A : Matrix (Fin n) (Fin n) 𝕜} (hA₀ : A₀.IsHermitian) (hA : A.IsHermitian)
    (hnorm : ‖A - A₀‖ <
      (hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ -
        hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩) / 2) :
    let μ := (hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ +
      hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩) / 2
    hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ < μ ∧
      μ < hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ ∧
      IsHermitian.eigengap hA hk₀ hk :=
  eigengap_of_l2OpNorm_sub_lt hk₀ hk hA₀ hA
    ((l2_opNorm_le_frobeniusNorm (A - A₀)).trans_lt hnorm)

end EigengapAndEigenbasis

/-! ### Smoothness of the Bhatia–Bott Spectral Projection -/

section BhatiaBott

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **Bhatia–Bott spectral projector** at threshold `μ`, symmetrized via `A.symPart` so it
extends smoothly to arbitrary (not necessarily Hermitian) matrices near an eigengap:
`P_μ(A) = (1 / 2) • (I - (A_sym - μ I) * ((A_sym - μ I) ^ 2) ^ (-1 / 2))`. -/
def bhatiaBottProj {n : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  ((1 / 2 : ℝ) : 𝕜) •
    (1 - (symPart A - (μ : 𝕜) • 1) *
      ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `bhatiaBottProj`. -/
theorem bhatiaBottProj_def {n : ℕ} (μ : ℝ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    bhatiaBottProj μ A =
      ((1 / 2 : ℝ) : 𝕜) •
        (1 - (symPart A - (μ : 𝕜) • 1) *
          ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) ^ (-(1 / 2 : ℝ))) :=
  rfl

private lemma toEuclideanLin_mul_apply {l m r : ℕ} (M₁ : Matrix (Fin l) (Fin m) 𝕜)
    (M₂ : Matrix (Fin m) (Fin r) 𝕜) (x : EuclideanSpace 𝕜 (Fin r)) :
    toEuclideanLin (M₁ * M₂) x = toEuclideanLin M₁ (toEuclideanLin M₂ x) := by
  change (toEuclideanLin (M₁ * M₂)) x = (toEuclideanLin M₁ ∘ₗ toEuclideanLin M₂) x
  rw [toEuclideanLin, toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same]

private lemma posDef_sub_smul_sq_of_ne {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {μ : ℝ} (hμ : ∀ i : Fin n, hA.eigenvalues i ≠ μ) :
    ((A - (μ : 𝕜) • 1) * (A - (μ : 𝕜) • 1)).PosDef := by
  set B : Matrix (Fin n) (Fin n) 𝕜 := A - (μ : 𝕜) • 1
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, hA.eq, conjTranspose_smul, conjTranspose_one,
      RCLike.star_def, RCLike.conj_ofReal]
  have hBB_eq : B * B = Bᴴ * B := by rw [hB.eq]
  rw [hBB_eq]
  refine PosDef.conjTranspose_mul_self (A := B) fun x y hxy ↦ ?_
  by_contra hne
  have hBx : B *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  set v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 (x - y)
  have hv0 : v ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (congrArg WithLp.ofLp h))
  have heig : A.toEuclideanLin v = (μ : 𝕜) • v := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (x - y) = (μ : 𝕜) • (x - y)
    rw [← sub_eq_zero]
    simpa [B, sub_mulVec, smul_mulVec, one_mulVec] using hBx
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ⟪hA.eigenvectorBasis i, v⟫_𝕜 ≠ 0 := by
    by_contra! hzero
    exact hv0 (hA.eigenvectorBasis.repr.injective
      (by ext i; simp [OrthonormalBasis.repr_apply_apply, hzero]))
  have hlhs : ⟪hA.eigenvectorBasis i, A.toEuclideanLin v⟫_𝕜 =
      (μ : 𝕜) * ⟪hA.eigenvectorBasis i, v⟫_𝕜 := by
    rw [heig, inner_smul_right]
  have hrhs : ⟪hA.eigenvectorBasis i, A.toEuclideanLin v⟫_𝕜 =
      (hA.eigenvalues i : 𝕜) * ⟪hA.eigenvectorBasis i, v⟫_𝕜 := by
    rw [((isSymmetric_toEuclideanLin_iff.mpr hA) (hA.eigenvectorBasis i) v).symm]
    have hbi : A.toEuclideanLin (hA.eigenvectorBasis i) =
        (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      change A *ᵥ (hA.eigenvectorBasis i).ofLp = _
      rw [hA.mulVec_eigenvectorBasis i]
      ext r
      simp [Algebra.smul_def]
    rw [hbi, inner_smul_left, RCLike.conj_ofReal]
  exact hμ i (RCLike.ofReal_injective (mul_right_cancel₀ hi (hrhs.symm.trans hlhs)))

/-- When `A` is Hermitian and `λ_{k-1}(A) < μ < λ_k(A)`, the Bhatia–Bott formula
`bhatiaBottProj μ A` equals `Y * Yᴴ` for every lowest-`k` orthonormal eigenbasis `Y`. -/
theorem bhatiaBottProj_eq_mul_conjTranspose {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {μ : ℝ}
    (hμ₁ : hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ < μ)
    (hμ₂ : μ < hA.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩)
    {Y : Matrix (Fin n) (Fin k) 𝕜} (hY : IsEigenbasisLowestK A hA Y) :
    bhatiaBottProj μ A = Y * Yᴴ := by
  have hgap : IsHermitian.eigengap hA hk₀ hk := hμ₁.trans hμ₂
  have hrange := range_toEuclideanLin_eq_pointSpectralSubspace_of_eigengap hk₀ hk hA hgap hY
  have hne : ∀ i : Fin n, hA.eigenvalues i ≠ μ := by
    intro i hi
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hidx : hA.eigenvalues i = hA.eigenvaluesInc (e.symm i).rev := by
      rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, ← hA.eigenvalues_apply_equivOfCardEq,
        Equiv.apply_symm_apply]
    rcases lt_or_ge (e.symm i).rev.1 k with hlt | hge
    · have hle := hA.eigenvaluesInc_mono
        (Fin.le_def.mpr (by change (e.symm i).rev.1 ≤ k - 1; omega : (e.symm i).rev ≤
          (⟨k - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n)))))
      linarith [hidx, hi]
    · have hle := hA.eigenvaluesInc_mono
        (Fin.le_def.mpr (by exact hge :
          (⟨k, by rw [Fintype.card_fin]; exact hk⟩ : Fin (Fintype.card (Fin n))) ≤
            (e.symm i).rev))
      linarith [hidx, hi]
  set B : Matrix (Fin n) (Fin n) 𝕜 := A - (μ : 𝕜) • 1
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, hA.eq, conjTranspose_smul, conjTranspose_one,
      RCLike.star_def, RCLike.conj_ofReal]
  have hBB : (B * B).PosDef := posDef_sub_smul_sq_of_ne hA hne
  apply Matrix.toEuclideanLin.injective
  refine (hA.eigenvectorBasis).toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  set v : EuclideanSpace 𝕜 (Fin n) := hA.eigenvectorBasis i
  set lam : ℝ := hA.eigenvalues i
  have hv_eig : A.toEuclideanLin v = (lam : 𝕜) • v := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (hA.eigenvectorBasis i).ofLp = _
    rw [hA.mulVec_eigenvectorBasis i]
    ext r
    simp [v, lam, Algebra.smul_def]
  have hBv : B.toEuclideanLin v = ((lam - μ : ℝ) : 𝕜) • v := by
    change (A - (μ : 𝕜) • 1).toEuclideanLin v = _
    rw [map_sub, LinearMap.sub_apply, hv_eig, map_smul, toEuclideanLin, toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul, RCLike.ofReal_sub]
  have hBBv : (B * B).toEuclideanLin v = (((lam - μ) ^ 2 : ℝ) : 𝕜) • v := by
    rw [toEuclideanLin_mul_apply, hBv, map_smul, hBv, smul_smul, ← RCLike.ofReal_mul, sq]
  have hBB_rpow : ((B * B) ^ (-(1 / 2 : ℝ))).toEuclideanLin v =
      ((((lam - μ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) • v := by
    rw [CFC.rpow_eq_cfc_real hBB.posSemidef.nonneg]
    exact hBB.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) hBBv
  have hne_i : lam - μ ≠ 0 := sub_ne_zero.mpr (hne i)
  have hLHS : (bhatiaBottProj μ A).toEuclideanLin v =
      (if lam < μ then (1 : 𝕜) else 0) • v := by
    rw [bhatiaBottProj_def, IsHermitian.symPart_eq hA]
    rw [map_smul, map_sub, toEuclideanLin, toLpLin_one, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    have hprod : (B * (B * B) ^ (-(1 / 2 : ℝ))).toEuclideanLin v =
        (((lam - μ) * ((lam - μ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : 𝕜) • v := by
      rw [toEuclideanLin_mul_apply, hBB_rpow, map_smul, hBv, smul_smul, ← RCLike.ofReal_mul,
        mul_comm]
    change (((1 / 2 : ℝ) : 𝕜) • (v - (B * (B * B) ^ (-(1 / 2 : ℝ))).toEuclideanLin v)) = _
    rw [hprod]
    nth_rw 1 [← one_smul 𝕜 v]
    rw [← sub_smul, smul_smul]
    congr 1
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have hpos : 0 < -(lam - μ) := neg_pos.mpr hlt
      have hrpow : ((lam - μ) ^ 2) ^ (-(1 / 2 : ℝ)) = (-(lam - μ))⁻¹ := by
        rw [← neg_sq (lam - μ), ← Real.rpow_natCast (-(lam - μ)) 2, ← Real.rpow_mul hpos.le]
        norm_num [Real.rpow_neg_one]
      have hlt' : lam < μ := sub_lt_zero.mp hlt
      simp only [hlt', ↓reduceIte, hrpow]
      have hscalar : (1 / 2 : ℝ) * (1 - (lam - μ) * (-(lam - μ))⁻¹) = 1 := by
        have h1 : (lam - μ) * (-(lam - μ))⁻¹ = -1 := by
          field_simp [hpos.ne']
        linarith
      rw [show (1 : 𝕜) - ↑((lam - μ) * (-(lam - μ))⁻¹) =
          ↑(1 - (lam - μ) * (-(lam - μ))⁻¹) by simp,
        ← RCLike.ofReal_mul, hscalar, RCLike.ofReal_one]
    · have hrpow : ((lam - μ) ^ 2) ^ (-(1 / 2 : ℝ)) = (lam - μ)⁻¹ := by
        rw [← Real.rpow_natCast (lam - μ) 2, ← Real.rpow_mul hgt.le]
        norm_num [Real.rpow_neg_one]
      have hnot : ¬lam < μ := not_lt.mpr (sub_pos.mp hgt).le
      simp only [hnot, ↓reduceIte, hrpow]
      have hscalar : (1 / 2 : ℝ) * (1 - (lam - μ) * (lam - μ)⁻¹) = 0 := by
        rw [mul_inv_cancel₀ hgt.ne', sub_self, mul_zero]
      rw [show (1 : 𝕜) - ↑((lam - μ) * (lam - μ)⁻¹) =
          ↑(1 - (lam - μ) * (lam - μ)⁻¹) by simp,
        ← RCLike.ofReal_mul, hscalar, RCLike.ofReal_zero]
  have hRHS : (Y * Yᴴ).toEuclideanLin v = (if lam < μ then (1 : 𝕜) else 0) • v := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hidx : lam = hA.eigenvaluesInc (e.symm i).rev := by
      rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, ← hA.eigenvalues_apply_equivOfCardEq,
        Equiv.apply_symm_apply]
    by_cases hlt : lam < μ
    · simp only [hlt, ↓reduceIte, one_smul]
      have hle : lam ≤ hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ := by
        by_contra! hgt_min
        have hge : k ≤ (e.symm i).rev.1 := by
          by_contra! hlt_k
          have hle1 := hA.eigenvaluesInc_mono
            (Fin.le_def.mpr (by change (e.symm i).rev.1 ≤ k - 1; omega : (e.symm i).rev ≤
              (⟨k - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n)))))
          linarith [hidx]
        have hle2 := hA.eigenvaluesInc_mono
          (Fin.le_def.mpr (by exact hge :
            (⟨k, by rw [Fintype.card_fin]; exact hk⟩ : Fin (Fintype.card (Fin n))) ≤
              (e.symm i).rev))
        linarith [hidx]
      have hv_W : v ∈ LinearMap.range (toEuclideanLin Y) := by
        rw [hrange]
        exact Module.End.eigenspace_le_pointSpectralSubspace hle
          (Module.End.mem_eigenspace_iff.mpr hv_eig)
      obtain ⟨c, hc⟩ := hv_W
      rw [← hc, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
        conjTranspose_mul_self_of_mem_stiefelSet hY.1, Matrix.mul_one]
    · simp only [hlt, ↓reduceIte, zero_smul]
      have hgt : μ < lam := lt_of_le_of_ne (not_lt.mp hlt) (hne i).symm
      have hv_perp : v ∈ (LinearMap.range (toEuclideanLin Y))ᗮ := by
        rw [hrange]
        have hdisj : Disjoint (Set.Iic (hA.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩))
            {lam} := Set.disjoint_singleton_right.mpr (not_le.mpr (hμ₁.trans hgt))
        have hortho := (isSymmetric_toEuclideanLin_iff.mpr hA).isOrtho_pointSpectralSubspace hdisj
        exact hortho.symm (Module.End.eigenspace_le_pointSpectralSubspace (Set.mem_singleton lam)
          (Module.End.mem_eigenspace_iff.mpr hv_eig))
      have hYhv : Yᴴ.toEuclideanLin v = 0 := by
        rw [← inner_self_eq_zero (𝕜 := 𝕜)]
        have hinner := Submodule.inner_right_of_mem_orthogonal
          (⟨Yᴴ.toEuclideanLin v, rfl⟩ : Y.toEuclideanLin (Yᴴ.toEuclideanLin v) ∈
            LinearMap.range (toEuclideanLin Y)) hv_perp
        rwa [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint] at hinner
      rw [toEuclideanLin_mul_apply, hYhv, map_zero]
  rw [hLHS, hRHS]

/-- The Bhatia–Bott spectral projector `bhatiaBottProj μ` is `C^∞` (for `ℝ`-differentiability in
the Frobenius norm) on any open set `U` where `(A.symPart - μ • 1) ^ 2` is positive definite. -/
theorem bhatiaBottProj_contDiffOn {n : ℕ} (μ : ℝ) {U : Set (Matrix (Fin n) (Fin n) 𝕜)}
    (hU : ∀ A ∈ U, ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)).PosDef) :
    ContDiffOn ℝ ⊤ (bhatiaBottProj μ : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) U := by
  have hD : ContDiff ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦ symPart A - (μ : 𝕜) • 1) :=
    contDiff_symPart.sub contDiff_const
  have hQ : ContDiff ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦
      (symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) :=
    hD.mul hD
  have hrpow : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦
      ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) ^ (-(1 / 2 : ℝ))) U :=
    (contDiffOn_rpow_frobenius (-(1 / 2 : ℝ))).comp hQ.contDiffOn fun A hA ↦ hU A hA
  have hsub : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦
      1 - (symPart A - (μ : 𝕜) • 1) *
        ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) ^ (-(1 / 2 : ℝ))) U :=
    contDiffOn_const.sub (hD.contDiffOn.mul hrpow)
  have hsmul : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦
      (((1 / 2 : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) * (1 - (symPart A - (μ : 𝕜) • 1) *
        ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) ^ (-(1 / 2 : ℝ)))) U :=
    contDiffOn_const.mul hsub
  have heq : (bhatiaBottProj μ : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) =
      fun A ↦ (((1 / 2 : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) *
        (1 - (symPart A - (μ : 𝕜) • 1) *
          ((symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)) ^ (-(1 / 2 : ℝ))) := by
    ext1 A
    rw [bhatiaBottProj_def, Matrix.smul_mul, Matrix.one_mul]
  exact heq ▸ hsmul

/-- **Smoothness of the lowest-`k` spectral projection**: near any Hermitian matrix `A₀` with
eigengap `λ_{k-1}(A₀) < λ_k(A₀)`, there exist an open neighborhood `U` of `A₀` and a `C^∞` map
`Psel` on `U` (in the Frobenius norm) such that every Hermitian `A ∈ U` retains the eigengap and
satisfies `Psel A = Y * Yᴴ` for every lowest-`k` orthonormal eigenbasis `Y` of `A`. -/
theorem exists_nhds_contDiff_spectralProjBelow {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A₀ : Matrix (Fin n) (Fin n) 𝕜} (hA₀ : A₀.IsHermitian)
    (hgap : IsHermitian.eigengap hA₀ hk₀ hk) :
    ∃ U : Set (Matrix (Fin n) (Fin n) 𝕜), IsOpen U ∧ A₀ ∈ U ∧
      ∃ Psel : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜,
        ContDiffOn ℝ ⊤ Psel U ∧
        ∀ A ∈ U, ∀ hA : A.IsHermitian,
          IsHermitian.eigengap hA hk₀ hk ∧
          ∀ Y : Matrix (Fin n) (Fin k) 𝕜, IsEigenbasisLowestK A hA Y → Psel A = Y * Yᴴ := by
  set μ : ℝ := (hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ +
    hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩) / 2
  set r : ℝ := (hA₀.eigenvaluesInc ⟨k, by rw [Fintype.card_fin]; exact hk⟩ -
    hA₀.eigenvaluesInc ⟨k - 1, by rw [Fintype.card_fin]; omega⟩) / 2
  have hr : 0 < r := div_pos (sub_pos.mpr hgap) two_pos
  set δ : ℝ := r / (Fintype.card (Fin n) + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let U₁ : Set (Matrix (Fin n) (Fin n) 𝕜) :=
    ⋂ i : Fin n, ⋂ j : Fin n, {A : Matrix (Fin n) (Fin n) 𝕜 | ‖A i j - A₀ i j‖ < δ}
  have hU₁_open : IsOpen U₁ :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt ((continuous_apply_apply i j).sub continuous_const).norm continuous_const
  have hA₀_U₁ : A₀ ∈ U₁ := by simp [U₁, hδ]
  have hU₁_norm : ∀ A ∈ U₁, ‖A - A₀‖ < r := by
    intro A hA
    have hentry : ∀ i j, ‖A i j - A₀ i j‖ ≤ δ := fun i j ↦ by
      simp only [U₁, Set.mem_iInter, Set.mem_ofPred_eq] at hA
      exact (hA i j).le
    have hnorm : ‖A - A₀‖ ≤ (Fintype.card (Fin n) : ℝ) * δ := by
      have hsq : ‖A - A₀‖ ^ 2 ≤ ((Fintype.card (Fin n) : ℝ) * δ) ^ 2 := by
        rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [Real.rpow_two, Matrix.sub_apply]
        calc ∑ i : Fin n, ∑ j : Fin n, ‖A i j - A₀ i j‖ ^ 2
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
          _ = ((Fintype.card (Fin n) : ℝ) * δ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Nat.cast_nonneg _) hδ.le)).2
    refine hnorm.trans_lt ?_
    have hpos_n : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) + 1 := by positivity
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ hpos_n]
    nlinarith [hr]
  let Q : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 :=
    fun A ↦ (symPart A - (μ : 𝕜) • 1) * (symPart A - (μ : 𝕜) • 1)
  have hQ_herm : ∀ A, (Q A).IsHermitian := fun A ↦ by
    have hD : (symPart A - (μ : 𝕜) • 1).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, (isHermitian_symPart A).eq, conjTranspose_smul,
        conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
    calc (Q A)ᴴ = (symPart A - (μ : 𝕜) • 1)ᴴ * (symPart A - (μ : 𝕜) • 1)ᴴ :=
          conjTranspose_mul _ _
      _ = Q A := by rw [hD.eq]
  have hQ_cont : Continuous Q :=
    ((contDiff_symPart (r := ⊤).sub contDiff_const).mul
      (contDiff_symPart (r := ⊤).sub contDiff_const)).continuous
  let U₂ : Set (Matrix (Fin n) (Fin n) 𝕜) :=
    Q ⁻¹' {P : Matrix (Fin n) (Fin n) 𝕜 | (symPart P).PosDef}
  have hU₂_open : IsOpen U₂ := isOpen_posDef_symPart.preimage hQ_cont
  have hA₀_U₂ : A₀ ∈ U₂ := by
    simp only [U₂, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [IsHermitian.symPart_eq (hQ_herm A₀)]
    dsimp [Q]
    rw [IsHermitian.symPart_eq hA₀]
    refine posDef_sub_smul_sq_of_ne hA₀ fun i hi ↦ ?_
    rw [IsHermitian.eigengap_def] at hgap
    dsimp [μ] at hi
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hidx : hA₀.eigenvalues i = hA₀.eigenvaluesInc (e.symm i).rev := by
      rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, ← hA₀.eigenvalues_apply_equivOfCardEq,
        Equiv.apply_symm_apply]
    rcases lt_or_ge (e.symm i).rev.1 k with hlt | hge
    · have hle := hA₀.eigenvaluesInc_mono
        (Fin.le_def.mpr (by change (e.symm i).rev.1 ≤ k - 1; omega : (e.symm i).rev ≤
          (⟨k - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n)))))
      linarith [hidx, hi, hgap]
    · have hle := hA₀.eigenvaluesInc_mono
        (Fin.le_def.mpr (by exact hge :
          (⟨k, by rw [Fintype.card_fin]; exact hk⟩ : Fin (Fintype.card (Fin n))) ≤
            (e.symm i).rev))
      linarith [hidx, hi, hgap]
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hA₀_U₁, hA₀_U₂⟩, bhatiaBottProj μ, ?_, ?_⟩
  · refine bhatiaBottProj_contDiffOn μ fun A hA ↦ ?_
    have hmem := hA.2
    simp only [U₂, Set.mem_preimage, Set.mem_ofPred_eq, IsHermitian.symPart_eq (hQ_herm A),
      Q] at hmem
    exact hmem
  · intro A hA_mem hA
    obtain ⟨hμ₁, hμ₂, hAgap⟩ := eigengap_of_frobenius_norm_sub_lt hk₀ hk hA₀ hA
      (hU₁_norm A hA_mem.1)
    exact ⟨hAgap, fun Y hY ↦ bhatiaBottProj_eq_mul_conjTranspose hk₀ hk hA hμ₁ hμ₂ hY⟩

/-- Polar orthonormalization `B * (Bᴴ * B) ^ (-1 / 2)` of a matrix `B : Matrix (Fin n) (Fin k) 𝕜`
with `(Bᴴ * B).PosDef` lies in `stiefelSet 𝕜 n k`. -/
theorem orth_mem_stiefelSet {n k : ℕ} {B : Matrix (Fin n) (Fin k) 𝕜}
    (hB : (Bᴴ * B).PosDef) :
    B * (Bᴴ * B) ^ (-(1 / 2 : ℝ)) ∈ stiefelSet 𝕜 n k := by
  rw [mem_stiefelSet_iff]
  set P : Matrix (Fin k) (Fin k) 𝕜 := Bᴴ * B
  have hP_pos : IsStrictlyPositive P := isStrictlyPositive_iff_posDef.2 hB
  have hP_herm : (P ^ (-(1 / 2 : ℝ))).IsHermitian := by
    rw [CFC.rpow_eq_cfc_real hB.posSemidef.nonneg]
    exact isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc
  calc (B * P ^ (-(1 / 2 : ℝ)))ᴴ * (B * P ^ (-(1 / 2 : ℝ)))
      = (P ^ (-(1 / 2 : ℝ)))ᴴ * (Bᴴ * B) * P ^ (-(1 / 2 : ℝ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = P ^ (-(1 / 2 : ℝ)) * P ^ (1 : ℝ) * P ^ (-(1 / 2 : ℝ)) := by
        rw [hP_herm.eq, CFC.rpow_one P hB.posSemidef.nonneg]
    _ = P ^ (-(1 / 2 : ℝ) + 1) * P ^ (-(1 / 2 : ℝ)) := by
        rw [← CFC.rpow_add hP_pos.isUnit]
    _ = P ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by
        rw [← CFC.rpow_add hP_pos.isUnit]
    _ = 1 := by
        have hzero : -(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 0 := by ring
        rw [hzero, CFC.rpow_zero P hB.posSemidef.nonneg]

private def conjTransposeCLM (n k : ℕ) :
    Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
  let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by rw [RingHom.id_apply, conjTranspose_smul, star_trivial] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def matrixMulCLM (l m r : ℕ) :
    Matrix (Fin l) (Fin m) 𝕜 →L[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
  let L : Matrix (Fin l) (Fin m) 𝕜 →ₗ[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
    { toFun := fun A ↦
        let LA : Matrix (Fin m) (Fin r) 𝕜 →ₗ[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
          { toFun := fun B ↦ A * B
            map_add' := fun B C ↦ Matrix.mul_add A B C
            map_smul' := fun c B ↦ by simp [Matrix.mul_smul] }
        { LA with cont := LinearMap.continuous_of_finiteDimensional LA }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

/-- **Smoothness of an adapted lowest-`k` eigenbasis**: near any Hermitian matrix `A₀` with
eigengap `λ_{k-1}(A₀) < λ_k(A₀)` and any lowest-`k` orthonormal eigenbasis `Y₀`, there exist
an open neighborhood `U` of `A₀` and a `C^∞` map `Ysel` on `U` (in the Frobenius norm) with
`Ysel A₀ = Y₀` such that every Hermitian `A ∈ U` retains the eigengap and `Ysel A` is a
lowest-`k` orthonormal eigenbasis of `A`. -/
theorem exists_nhds_contDiff_eigenbasis {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A₀ : Matrix (Fin n) (Fin n) 𝕜} (hA₀ : A₀.IsHermitian)
    (hgap : IsHermitian.eigengap hA₀ hk₀ hk)
    {Y₀ : Matrix (Fin n) (Fin k) 𝕜} (hY₀ : IsEigenbasisLowestK A₀ hA₀ Y₀) :
    ∃ U : Set (Matrix (Fin n) (Fin n) 𝕜), IsOpen U ∧ A₀ ∈ U ∧
      ∃ Ysel : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin k) 𝕜,
        ContDiffOn ℝ ⊤ Ysel U ∧ Ysel A₀ = Y₀ ∧
        ∀ A ∈ U, ∀ hA : A.IsHermitian,
          IsHermitian.eigengap hA hk₀ hk ∧ IsEigenbasisLowestK A hA (Ysel A) := by
  obtain ⟨U₀, hU₀_open, hA₀_U₀, Psel, hPsel_smooth, hPsel_spec⟩ :=
    exists_nhds_contDiff_spectralProjBelow hk₀ hk hA₀ hgap
  let B : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 := fun A ↦ Psel A * Y₀
  let G : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 := fun A ↦ (B A)ᴴ * B A
  let Ysel : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
    fun A ↦ B A * (G A) ^ (-(1 / 2 : ℝ))
  have hB_smooth : ContDiffOn ℝ ⊤ B U₀ :=
    (matrixMulCLM (𝕜 := 𝕜) n n k).isBoundedBilinearMap.contDiff.comp_contDiffOn
      (hPsel_smooth.prodMk (contDiffOn_const (c := Y₀)))
  have hG_smooth : ContDiffOn ℝ ⊤ G U₀ :=
    (matrixMulCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff.comp_contDiffOn
      (((conjTransposeCLM (𝕜 := 𝕜) n k).contDiff.comp_contDiffOn hB_smooth).prodMk hB_smooth)
  let U : Set (Matrix (Fin n) (Fin n) 𝕜) :=
    U₀ ∩ G ⁻¹' {P : Matrix (Fin k) (Fin k) 𝕜 | (symPart P).PosDef}
  have hU_open : IsOpen U :=
    hG_smooth.continuousOn.isOpen_inter_preimage hU₀_open isOpen_posDef_symPart
  have hBA₀ : B A₀ = Y₀ := by
    have hPA₀ : Psel A₀ = Y₀ * Y₀ᴴ := (hPsel_spec A₀ hA₀_U₀ hA₀).2 Y₀ hY₀
    dsimp [B]
    rw [hPA₀, Matrix.mul_assoc, conjTranspose_mul_self_of_mem_stiefelSet hY₀.1, Matrix.mul_one]
  have hGA₀ : G A₀ = 1 := by
    dsimp [G]
    rw [hBA₀, conjTranspose_mul_self_of_mem_stiefelSet hY₀.1]
  have hA₀_U : A₀ ∈ U := by
    refine ⟨hA₀_U₀, ?_⟩
    have h1 : (1 : Matrix (Fin k) (Fin k) 𝕜).IsHermitian := isHermitian_one
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hGA₀, IsHermitian.symPart_eq h1]
    exact PosDef.one
  have hG_posDef : ∀ A ∈ U, (G A).PosDef := by
    intro A hA_mem
    have hsym : (symPart (G A)).PosDef := hA_mem.2
    have hGherm : (G A).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    rwa [IsHermitian.symPart_eq hGherm] at hsym
  have hrpow_smooth : ContDiffOn ℝ ⊤ (fun A ↦ (G A) ^ (-(1 / 2 : ℝ))) U :=
    (contDiffOn_rpow_frobenius (-(1 / 2 : ℝ))).comp (hG_smooth.mono Set.inter_subset_left)
      hG_posDef
  have hYsel_smooth : ContDiffOn ℝ ⊤ Ysel U :=
    (matrixMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.comp_contDiffOn
      ((hB_smooth.mono Set.inter_subset_left).prodMk hrpow_smooth)
  refine ⟨U, hU_open, hA₀_U, Ysel, hYsel_smooth, ?_, ?_⟩
  · dsimp [Ysel]
    rw [hBA₀, hGA₀, CFC.one_rpow, Matrix.mul_one]
  · intro A hA_mem hA
    obtain ⟨hAgap, hPsel_eq⟩ := hPsel_spec A hA_mem.1 hA
    obtain ⟨Y, hY⟩ := exists_isEigenbasisLowestK hA hk.le
    have hPA : Psel A = Y * Yᴴ := hPsel_eq Y hY
    set M : Matrix (Fin k) (Fin k) 𝕜 := Yᴴ * Y₀
    have hBA : B A = Y * M := by
      dsimp [B]
      rw [hPA, Matrix.mul_assoc]
    have hMM : Mᴴ * M = G A := calc
      Mᴴ * M = Mᴴ * 1 * M := by rw [Matrix.mul_one]
      _ = Mᴴ * (Yᴴ * Y) * M := by rw [conjTranspose_mul_self_of_mem_stiefelSet hY.1]
      _ = (Y * M)ᴴ * (Y * M) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = G A := by dsimp [G]; rw [hBA]
    set Q : Matrix (Fin k) (Fin k) 𝕜 := M * (G A) ^ (-(1 / 2 : ℝ))
    have hQ_mem : Q ∈ unitaryGroup (Fin k) 𝕜 := by
      rw [mem_unitaryGroup_iff']
      have hst : Q ∈ stiefelSet 𝕜 k k := by
        dsimp [Q]
        rw [← hMM]
        exact orth_mem_stiefelSet (hMM ▸ hG_posDef A hA_mem)
      simpa [star_eq_conjTranspose] using conjTranspose_mul_self_of_mem_stiefelSet hst
    have hYsel_eq : Ysel A = Y * Q := by
      dsimp [Ysel, Q]
      rw [hBA, Matrix.mul_assoc]
    refine ⟨hAgap, ?_⟩
    rw [hYsel_eq]
    exact isEigenbasisLowestK_mul_unitary hA hY hQ_mem

end BhatiaBott

end Papers.arxiv_2611_22819

