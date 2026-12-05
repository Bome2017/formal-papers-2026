module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.InnerProductSpace.RayleighTrace
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Foundations for Randomly Pivoted LU (RPLU)

Algebraic, spectral, PSD, and discrete probabilistic foundations for Randomly Pivoted LU
(`arXiv:2601.22344v1`) over complex matrices `A : Matrix m n ℂ`:
1. Partial LU updates (`rankOneUpdate`, `luStep`, `luResidualSeq`, `luApproxSeq`) and exact
   one-step Gram expansions (`luStep_gram_eq`, `luStep_gram_quadForm`).
2. Squared Frobenius norm (`frobNormSq`), tail SVD error (`tailFrobSq`), and Ky Fan lower
   variational bound (`tailFrobSq_le_sum_norm_apply_sq`).
3. Nonlinear PSD map `phiMap` (`Phi(C) = C - (tr C)⁻¹ • (C * C)`), PSD, Loewner, and unitary
   properties.
4. Discrete `PMF` probability model (`rpluPivotPMF`, `rpluStateStepPMF`, `rpluStatePMF`,
   `rpluStepPMF`, `rpluResidualPMF`, `rpluApproxPMF`), Chapman–Kolmogorov, and Bochner integrals.
5. Section 3.1 one-step expectations (`integral_rpluStepPMF_id`), Gram bound
   (`integral_rpluStepPMF_gram_le_two_phiMap`), and unitary step-1 optimality.

## Main declarations

- `rankOneUpdate`, `luStep`, `luResidualSeq`, `luApproxSeq`, `rpluFactorL`, `rpluFactorU`,
  `rpluFactorL_mul_rpluFactorU`, `luStep_gram_eq`, `luStep_gram_quadForm`
- `frobNormSq`, `tailFrobSq`, `tailFrobSq_le_sum_norm_apply_sq`,
  `tailFrobSq_le_sum_norm_apply_sq_of_le`, `tailFrobSq_eq_sum_norm_rightSingularBasis`
- `phiMap`, `phiMap_posSemidef`, `phiMap_le_self`, `phiMap_conj_unitary`,
  `loewner_printed_sign_counterexample`
- `rpluPivotPMF`, `rpluStateStepPMF`, `rpluStatePMF`, `rpluStepPMF`, `rpluResidualPMF`,
  `rpluApproxPMF`, `rpluResidualPMF_succ_eq_step_bind`, `integral_rpluStepPMF`,
  `integral_rpluResidualPMF_succ_eq_step`
- `integral_rpluStepPMF_id`, `integral_rpluStepPMF_gram_le_two_phiMap`,
  `integral_rpluStepPMF_gram_eq_two_phiMap_of_forall_ne_zero`,
  `integral_rpluStepPMF_frobNormSq_unitary`

## Source correspondence

- `\label{eq:residual_update}`, `\label{alg:rplu}`
  (`paper.tex`, lines 105–135): `rankOneUpdate`, `luStep`,
  `luResidualSeq`, `luApproxSeq`, `rpluFactorL`, `rpluFactorU`, `rpluFactorL_mul_rpluFactorU`,
  `rpluPivotPMF`, `rpluStateStepPMF`, `rpluStatePMF`, `rpluStepPMF`, `rpluResidualPMF`,
  `rpluApproxPMF`.
- `\label{eq:rpchol_schur_complement}` (lines 335–338): `phiMap`.
- Section 3.1 (lines 342–346): `integral_rpluStepPMF_id`.
- `\label{eq:G1_bound}` (lines 350–361): `integral_rpluStepPMF_gram_le_two_phiMap`,
  `integral_rpluStepPMF_gram_eq_two_phiMap_of_forall_ne_zero`.
- Section 3.1 unitary example (lines 381–390): `integral_rpluStepPMF_frobNormSq_unitary`.
- Section A.1 Ky Fan variational bound (lines 1086–1091): `tailFrobSq_le_sum_norm_apply_sq`.
- `\label{eq:C1-expanded}` (lines 1105–1118): `luStep_gram_eq`, `luStep_gram_quadForm`.

## Formalization Notes
- Section 2.1 (`paper.tex:162`, `arXiv:2601.22344v1`): the Loewner partial order is printed as
  `A ⪯ B if A - B ⪰ 0` instead of `B - A ⪰ 0` (`loewner_printed_sign_counterexample`).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2601_22344

/-! ### 1. Partial LU / Schur-complement updates -/

section PartialLU

variable {m n : Type*}

/-- The rank-one Gaussian elimination update `(A i j)⁻¹ • A_{:, j} A_{i, :}` at pivot `(i, j)`
(using totalized `0⁻¹ = 0`). -/
def rankOneUpdate (A : Matrix m n ℂ) (i : m) (j : n) : Matrix m n ℂ :=
  (A i j)⁻¹ • Matrix.vecMulVec (fun r ↦ A r j) (fun c ↦ A i c)

/-- Definitional formula for `rankOneUpdate`. -/
theorem rankOneUpdate_def (A : Matrix m n ℂ) (i : m) (j : n) :
    rankOneUpdate A i j = (A i j)⁻¹ • Matrix.vecMulVec (fun r ↦ A r j) (fun c ↦ A i c) := by rfl
@[simp] theorem rankOneUpdate_apply (A : Matrix m n ℂ) (i : m) (j : n) (r : m) (c : n) :
    rankOneUpdate A i j r c = (A i j)⁻¹ * (A r j * A i c) := by
  simp [rankOneUpdate_def, Matrix.vecMulVec_apply]
@[simp] theorem rankOneUpdate_zero (i : m) (j : n) :
    rankOneUpdate (0 : Matrix m n ℂ) i j = 0 := by ext r c; simp

/-- When the pivot entry vanishes, the rank-one update is `0`. -/
theorem rankOneUpdate_of_entry_eq_zero {A : Matrix m n ℂ} {i : m} {j : n} (h : A i j = 0) :
    rankOneUpdate A i j = 0 := by rw [rankOneUpdate_def, h, inv_zero, zero_smul]
/-- The rank-one update matrix has rank at most `1`. -/
theorem rank_rankOneUpdate_le_one [Fintype n] (A : Matrix m n ℂ) (i : m) (j : n) :
    (rankOneUpdate A i j).rank ≤ 1 := by
  by_cases h : A i j = 0
  · simp [rankOneUpdate_of_entry_eq_zero h]
  · rw [rankOneUpdate_def, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero h))]
    exact Matrix.rank_vecMulVec_le _ _

/-- One step of partial LU residual update at pivot `(i, j)`:
`luStep A i j = A - rankOneUpdate A i j`. -/
def luStep (A : Matrix m n ℂ) (i : m) (j : n) : Matrix m n ℂ := A - rankOneUpdate A i j
/-- Definitional formula for `luStep`. -/
theorem luStep_def (A : Matrix m n ℂ) (i : m) (j : n) :
    luStep A i j = A - rankOneUpdate A i j := by rfl
@[simp] theorem luStep_apply (A : Matrix m n ℂ) (i : m) (j : n) (r : m) (c : n) :
    luStep A i j r c = A r c - (A i j)⁻¹ * (A r j * A i c) := by simp [luStep_def]
@[simp] theorem luStep_zero (i : m) (j : n) : luStep (0 : Matrix m n ℂ) i j = 0 := by
  simp [luStep_def]
/-- When the pivot entry vanishes, `luStep A i j` leaves `A` unchanged. -/
theorem luStep_of_entry_eq_zero {A : Matrix m n ℂ} {i : m} {j : n} (h : A i j = 0) :
    luStep A i j = A := by rw [luStep_def, rankOneUpdate_of_entry_eq_zero h, sub_zero]
/-- When `A i j ≠ 0`, `luStep A i j` zeroes out the entire pivot row `i`. -/
theorem luStep_apply_pivot_row {A : Matrix m n ℂ} {i : m} {j : n} (h : A i j ≠ 0) (c : n) :
    luStep A i j i c = 0 := by rw [luStep_apply, ← mul_assoc, inv_mul_cancel₀ h, one_mul, sub_self]
/-- When `A i j ≠ 0`, `luStep A i j` zeroes out the entire pivot column `j`. -/
theorem luStep_apply_pivot_col {A : Matrix m n ℂ} {i : m} {j : n} (h : A i j ≠ 0) (r : m) :
    luStep A i j r j = 0 := by
  rw [luStep_apply, mul_comm (A r j) (A i j), ← mul_assoc, inv_mul_cancel₀ h, one_mul, sub_self]

/-- Multi-step deterministic partial LU residual matrix along a list of pivot pairs. -/
def luResidualSeq (A : Matrix m n ℂ) : List (m × n) → Matrix m n ℂ
  | [] => A | p :: ps => luResidualSeq (luStep A p.1 p.2) ps
/-- Definitional recursion equations for `luResidualSeq`. -/
theorem luResidualSeq_def (A : Matrix m n ℂ) (ps : List (m × n)) :
    luResidualSeq A ps = match ps with
      | [] => A | p :: ps' => luResidualSeq (luStep A p.1 p.2) ps' := by cases ps <;> rfl
@[simp] theorem luResidualSeq_nil (A : Matrix m n ℂ) : luResidualSeq A [] = A := by rfl
@[simp] theorem luResidualSeq_cons (A : Matrix m n ℂ) (p : m × n) (ps : List (m × n)) :
    luResidualSeq A (p :: ps) = luResidualSeq (luStep A p.1 p.2) ps := by rfl
/-- Concatenating pivot lists composes `luResidualSeq`. -/
theorem luResidualSeq_append (A : Matrix m n ℂ) (ps qs : List (m × n)) :
    luResidualSeq A (ps ++ qs) = luResidualSeq (luResidualSeq A ps) qs := by
  induction ps generalizing A with | nil => rfl | cons p ps ih => simpa using ih (luStep A p.1 p.2)
/-- Appending one pivot `q` at the end of `ps` applies `luStep _ q.1 q.2` to
`luResidualSeq A ps`. -/
theorem luResidualSeq_append_singleton (A : Matrix m n ℂ) (ps : List (m × n)) (q : m × n) :
    luResidualSeq A (ps ++ [q]) = luStep (luResidualSeq A ps) q.1 q.2 := by
  rw [luResidualSeq_append]; rfl

/-- Multi-step deterministic partial LU rank-`k` approximant along a list of pivot pairs. -/
def luApproxSeq (A : Matrix m n ℂ) : List (m × n) → Matrix m n ℂ
  | [] => 0 | p :: ps => rankOneUpdate A p.1 p.2 + luApproxSeq (luStep A p.1 p.2) ps
/-- Definitional recursion equations for `luApproxSeq`. -/
theorem luApproxSeq_def (A : Matrix m n ℂ) (ps : List (m × n)) :
    luApproxSeq A ps = match ps with
      | [] => 0 | p :: ps' => rankOneUpdate A p.1 p.2 + luApproxSeq (luStep A p.1 p.2) ps' := by
  cases ps <;> rfl
@[simp] theorem luApproxSeq_nil (A : Matrix m n ℂ) : luApproxSeq A [] = 0 := by rfl
@[simp] theorem luApproxSeq_cons (A : Matrix m n ℂ) (p : m × n) (ps : List (m × n)) :
    luApproxSeq A (p :: ps) = rankOneUpdate A p.1 p.2 + luApproxSeq (luStep A p.1 p.2) ps := by rfl
/-- Concatenating pivot lists decomposes `luApproxSeq` additively using `luResidualSeq`. -/
theorem luApproxSeq_append (A : Matrix m n ℂ) (ps qs : List (m × n)) :
    luApproxSeq A (ps ++ qs) = luApproxSeq A ps + luApproxSeq (luResidualSeq A ps) qs := by
  induction ps generalizing A with
  | nil => simp
  | cons p ps ih =>
    simp only [List.cons_append, luApproxSeq_cons, luResidualSeq_cons, ih, add_assoc]
/-- Appending one pivot `q` at the end of `ps` adds
`rankOneUpdate (luResidualSeq A ps) q.1 q.2`. -/
theorem luApproxSeq_append_singleton (A : Matrix m n ℂ) (ps : List (m × n)) (q : m × n) :
    luApproxSeq A (ps ++ [q]) =
      luApproxSeq A ps + rankOneUpdate (luResidualSeq A ps) q.1 q.2 := by
  rw [luApproxSeq_append, luApproxSeq_cons, luApproxSeq_nil, add_zero]
/-- The approximation and residual sequences sum to the original matrix at every step. -/
theorem luApproxSeq_add_luResidualSeq (A : Matrix m n ℂ) (ps : List (m × n)) :
    luApproxSeq A ps + luResidualSeq A ps = A := by
  induction ps generalizing A with
  | nil => simp
  | cons p ps ih =>
    rw [luApproxSeq_cons, luResidualSeq_cons, add_assoc, ih (luStep A p.1 p.2)]; simp [luStep_def]
/-- The partial LU approximant along a pivot list `ps` has matrix rank at most `ps.length`. -/
theorem rank_luApproxSeq_le [Fintype n] (A : Matrix m n ℂ) (ps : List (m × n)) :
    (luApproxSeq A ps).rank ≤ ps.length := by
  induction ps generalizing A with
  | nil => simp
  | cons p ps ih =>
    exact (Matrix.rank_add_le _ _).trans ((Nat.add_le_add (rank_rankOneUpdate_le_one A p.1 p.2)
      (ih _)).trans_eq (Nat.add_comm 1 ps.length))

/-- Left factor matrix `L : Matrix m (Fin ps.length) ℂ` constructed by Algorithm 1
(`\label{alg:rplu}`, lines 121–135), whose `k`-th column is the normalized pivot column of the
`k`-th residual. -/
def rpluFactorL (A : Matrix m n ℂ) (ps : List (m × n)) : Matrix m (Fin ps.length) ℂ :=
  Matrix.of fun r k ↦
    (luResidualSeq A (ps.take k.1) ps[k].1 ps[k].2)⁻¹ *
      luResidualSeq A (ps.take k.1) r ps[k].2

/-- Definitional formula for `rpluFactorL`. -/
theorem rpluFactorL_def (A : Matrix m n ℂ) (ps : List (m × n)) :
    rpluFactorL A ps = Matrix.of fun r k ↦
      (luResidualSeq A (ps.take k.1) ps[k].1 ps[k].2)⁻¹ *
        luResidualSeq A (ps.take k.1) r ps[k].2 := by rfl

@[simp] theorem rpluFactorL_apply (A : Matrix m n ℂ) (ps : List (m × n))
    (r : m) (k : Fin ps.length) :
    rpluFactorL A ps r k =
      (luResidualSeq A (ps.take k.1) ps[k].1 ps[k].2)⁻¹ *
        luResidualSeq A (ps.take k.1) r ps[k].2 := by rfl

/-- Right factor matrix `U : Matrix (Fin ps.length) n ℂ` constructed by Algorithm 1
(`\label{alg:rplu}`, lines 121–135), whose `k`-th row is the pivot row of the `k`-th residual. -/
def rpluFactorU (A : Matrix m n ℂ) (ps : List (m × n)) : Matrix (Fin ps.length) n ℂ :=
  Matrix.of fun k c ↦ luResidualSeq A (ps.take k.1) ps[k].1 c

/-- Definitional formula for `rpluFactorU`. -/
theorem rpluFactorU_def (A : Matrix m n ℂ) (ps : List (m × n)) :
    rpluFactorU A ps = Matrix.of fun k c ↦
      luResidualSeq A (ps.take k.1) ps[k].1 c := by rfl

@[simp] theorem rpluFactorU_apply (A : Matrix m n ℂ) (ps : List (m × n))
    (k : Fin ps.length) (c : n) :
    rpluFactorU A ps k c = luResidualSeq A (ps.take k.1) ps[k].1 c := by rfl

/-- Algorithm 1 (`\label{alg:rplu}`, lines 121–135) recovers the partial LU approximant
`rpluFactorL A ps * rpluFactorU A ps = luApproxSeq A ps`. -/
theorem rpluFactorL_mul_rpluFactorU (A : Matrix m n ℂ) (ps : List (m × n)) :
    rpluFactorL A ps * rpluFactorU A ps = luApproxSeq A ps := by
  induction ps generalizing A with
  | nil => ext r c; simp
  | cons p ps ih =>
    ext r c
    rw [luApproxSeq_cons, Matrix.add_apply, Matrix.mul_apply]
    change ∑ j : Fin (ps.length + 1),
        rpluFactorL A (p :: ps) r (j.cast (List.length_cons).symm) *
          rpluFactorU A (p :: ps) (j.cast (List.length_cons).symm) c = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_cast, Fin.val_zero, List.take_zero, luResidualSeq_nil, List.length_cons,
      Fin.val_succ, Fin.getElem_fin, List.getElem_cons_zero, List.take_succ_cons,
      luResidualSeq_cons, List.getElem_cons_succ, rpluFactorL_apply, rpluFactorU_apply,
      rankOneUpdate_apply, mul_assoc]
    have hih := congrFun (congrFun (ih (luStep A p.1 p.2)) r) c
    rw [Matrix.mul_apply] at hih
    simp only [rpluFactorL_apply, rpluFactorU_apply, mul_assoc] at hih
    exact congrArg (_ + ·) hih

private lemma complex_normSq_mul_inv (z : ℂ) : (Complex.normSq z : ℂ) * z⁻¹ = star z := by
  by_cases hz : z = 0; · simp [hz]
  · rw [Complex.normSq_eq_conj_mul_self, RCLike.star_def, mul_assoc, mul_inv_cancel₀ hz, mul_one]
private lemma complex_normSq_mul_conj_inv (z : ℂ) : (Complex.normSq z : ℂ) * (star z)⁻¹ = z := by
  by_cases hz : z = 0; · simp [hz]
  · rw [Complex.normSq_eq_conj_mul_self, mul_comm ((starRingEnd ℂ) z) z, mul_assoc]; simp [hz]

/-- Exact one-step Gram matrix expansion `(luStep A r c)ᴴ * luStep A r c` for pivot `(r, c)`,
holding unconditionally for every `(r, c)` and collapsing to `Aᴴ * A` when `A r c = 0`. -/
theorem luStep_gram_eq [Fintype m] (A : Matrix m n ℂ) (r : m) (c : n) :
    (luStep A r c)ᴴ * luStep A r c =
      Aᴴ * A - (A r c)⁻¹ • Matrix.vecMulVec (fun i ↦ (Aᴴ * A) i c) (fun j ↦ A r j)
        - (star (A r c))⁻¹ • Matrix.vecMulVec (fun i ↦ star (A r i)) (fun j ↦ (Aᴴ * A) c j)
        + (((Complex.normSq (A r c))⁻¹ * ∑ i : m, Complex.normSq (A i c) : ℝ) : ℂ) •
            Matrix.vecMulVec (fun i ↦ star (A r i)) (fun j ↦ A r j) := by
  let R := rankOneUpdate A r c
  have hL : Aᴴ * R = (A r c)⁻¹ • Matrix.vecMulVec (fun i ↦ (Aᴴ * A) i c) (fun j ↦ A r j) := by
    ext a b; simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneUpdate_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hR : Rᴴ * A =
      (star (A r c))⁻¹ • Matrix.vecMulVec (fun i ↦ star (A r i)) (fun j ↦ (Aᴴ * A) c j) := by
    ext a b; simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneUpdate_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_mul, star_inv₀]
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hRR : Rᴴ * R = (((Complex.normSq (A r c))⁻¹ * ∑ i : m, Complex.normSq (A i c) : ℝ) : ℂ) •
      Matrix.vecMulVec (fun i ↦ star (A r i)) (fun j ↦ A r j) := by
    have hinv : (star (A r c))⁻¹ * (A r c)⁻¹ = ((Complex.normSq (A r c))⁻¹ : ℂ) := by
      by_cases h : A r c = 0; · simp [h]
      · rw [← mul_inv, Complex.normSq_eq_conj_mul_self, RCLike.star_def, mul_comm]
    have hcol : ∑ i : m, star (A i c) * A i c = (∑ i : m, Complex.normSq (A i c) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Complex.normSq_eq_conj_mul_self, RCLike.star_def]
    ext a b; simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneUpdate_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_mul, star_inv₀]
    push_cast; rw [← hinv, ← hcol]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [luStep_def, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hL, hR, hRR]; abel

/-- Action of `luStep A r c` on a vector `v : EuclideanSpace ℂ n`. -/
theorem luStep_toEuclideanLin_apply [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (r : m) (c : n) (v : EuclideanSpace ℂ n) :
    (luStep A r c).toEuclideanLin v = A.toEuclideanLin v -
        ((A r c)⁻¹ * A.toEuclideanLin v r) • A.toEuclideanLin (EuclideanSpace.single c 1) := by
  ext i; simp only [Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, luStep_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_mul, Finset.sum_sub_distrib]
  congr 1; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic-form version of the one-step Gram expansion: computes
`‖(luStep A r c).toEuclideanLin v‖ ^ 2` for any vector `v : EuclideanSpace ℂ n`. -/
theorem luStep_gram_quadForm [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (r : m) (c : n) (v : EuclideanSpace ℂ n) :
    ‖(luStep A r c).toEuclideanLin v‖ ^ 2 = ‖A.toEuclideanLin v‖ ^ 2
      - 2 * Complex.re ((A r c)⁻¹ * A.toEuclideanLin v r *
          ⟪A.toEuclideanLin v, A.toEuclideanLin (EuclideanSpace.single c 1)⟫_ℂ)
      + (Complex.normSq (A r c))⁻¹ * Complex.normSq (A.toEuclideanLin v r) *
          ‖A.toEuclideanLin (EuclideanSpace.single c 1)‖ ^ 2 := by
  rw [luStep_toEuclideanLin_apply, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, norm_mul,
    norm_inv, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  change ‖A.toEuclideanLin v‖ ^ 2 - 2 * Complex.re _ + _ = _; ring

end PartialLU

/-! ### 2. Squared Frobenius norm, singular-value tail error, and Ky Fan bound -/

section FrobeniusAndTail

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Frobenius norm of a complex matrix: `∑ i, ∑ j, Complex.normSq (A i j)`. -/
def frobNormSq (A : Matrix m n ℂ) : ℝ := ∑ i : m, ∑ j : n, Complex.normSq (A i j)

/-- Definitional formula for `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix m n ℂ) :
    frobNormSq A = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by rfl
@[simp] theorem frobNormSq_zero : frobNormSq (0 : Matrix m n ℂ) = 0 := by simp [frobNormSq_def]
/-- `frobNormSq A` coincides with `‖A‖ ^ 2` under `Matrix.Norms.Frobenius`. -/
theorem frobNormSq_eq_frobenius_norm_sq (A : Matrix m n ℂ) :
    open scoped Matrix.Norms.Frobenius in frobNormSq A = ‖A‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in rw [frobNormSq_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
/-- As a complex number, `frobNormSq A` equals `(Aᴴ * A).trace`. -/
theorem ofReal_frobNormSq (A : Matrix m n ℂ) : ((frobNormSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNormSq_eq_frobenius_norm_sq, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl
/-- `frobNormSq A` equals the real part of the trace of the Gram matrix `Aᴴ * A`. -/
theorem frobNormSq_eq_re_trace_gram (A : Matrix m n ℂ) : frobNormSq A = ((Aᴴ * A).trace).re := by
  rw [← Complex.ofReal_re (frobNormSq A), ofReal_frobNormSq]
/-- `frobNormSq` is invariant under conjugate transpose. -/
@[simp] theorem frobNormSq_conjTranspose (A : Matrix m n ℂ) : frobNormSq Aᴴ = frobNormSq A := by
  rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
/-- `frobNormSq` is always nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix m n ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
/-- `frobNormSq A = 0` if and only if `A = 0`. -/
theorem frobNormSq_eq_zero_iff (A : Matrix m n ℂ) : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by subst h; simp⟩; ext i j
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j))
private lemma frobNormSq_pos {A : Matrix m n ℂ} (hA : A ≠ 0) : 0 < frobNormSq A :=
  lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm ((frobNormSq_eq_zero_iff A).not.mpr hA))
private lemma sum_normSq_div_frobNormSq {A : Matrix m n ℂ} (hA : A ≠ 0) :
    ∑ i : m, ∑ j : n, Complex.normSq (A i j) / frobNormSq A = 1 := by
  simp_rw [← Finset.sum_div]; rw [← frobNormSq_def, div_self (frobNormSq_pos hA).ne']

section TailFrob

variable [DecidableEq n]

/-- Tail squared Frobenius singular-value error `∑_{j ≥ k} σ_j(A)²`. -/
def tailFrobSq (A : Matrix m n ℂ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
    ((Matrix.toEuclideanLin A).singularValues j) ^ 2
/-- Definitional formula for `tailFrobSq`. -/
theorem tailFrobSq_def (A : Matrix m n ℂ) (k : ℕ) :
    tailFrobSq A k = ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin A).singularValues j) ^ 2 := by rfl
/-- `tailFrobSq A k` equals the squared Frobenius distance to the rank-`k` truncated SVD
`‖A - A.truncatedSVD k‖ ^ 2`. -/
theorem tailFrobSq_eq_frobenius_norm_sub_truncatedSVD_sq (A : Matrix m n ℂ) (k : ℕ) :
    open scoped Matrix.Norms.Frobenius in tailFrobSq A k = ‖A - A.truncatedSVD k‖ ^ 2 :=
  (A.frobenius_norm_sub_truncatedSVD_sq k).symm
@[simp] theorem tailFrobSq_zero (A : Matrix m n ℂ) : tailFrobSq A 0 = frobNormSq A := by
  open scoped Matrix.Norms.Frobenius in
  rw [tailFrobSq_eq_frobenius_norm_sub_truncatedSVD_sq, Matrix.truncatedSVD_zero, sub_zero,
    frobNormSq_eq_frobenius_norm_sq]
@[simp] theorem tailFrobSq_zero_matrix (k : ℕ) : tailFrobSq (0 : Matrix m n ℂ) k = 0 := by
  simp [tailFrobSq_def]
/-- `tailFrobSq A k` is always nonnegative. -/
theorem tailFrobSq_nonneg (A : Matrix m n ℂ) (k : ℕ) : 0 ≤ tailFrobSq A k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- When `min (Fintype.card n) (Fintype.card m) ≤ k`, the tail singular-value sum vanishes. -/
theorem tailFrobSq_eq_zero_of_card_le (A : Matrix m n ℂ) {k : ℕ}
    (hk : min (Fintype.card n) (Fintype.card m) ≤ k) : tailFrobSq A k = 0 := by
  rw [tailFrobSq_def,
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le_of_gt (lt_of_lt_of_le j.isLt hk)]
  simp

private lemma tailFrobSq_eq_sum_fin_n (A : Matrix m n ℂ) (r : ℕ) :
    tailFrobSq A r = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ r ≤ (j : ℕ)),
      (A.toEuclideanLin.singularValues j) ^ 2 := by
  have hM : Module.finrank ℂ (EuclideanSpace ℂ m) = Fintype.card m := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤ Fintype.card n := Nat.min_le_left _ _
  rw [tailFrobSq_def]
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j)
    (fun j hj _ ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castLE] using hj)
    (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hle h) (fun i hi hne ↦ ?_) fun _ _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨⟨i, lt_min i.isLt (lt_of_not_ge fun hge ↦ hne (by
    rw [A.toEuclideanLin.singularValues_of_finrank_le_right (hM ▸ hge), zero_pow two_ne_zero]))⟩,
    by simp [hi], hne, by ext; rfl⟩

private lemma tailFrobSq_eq_sum_eigenvaluesAsc (A : Matrix m n ℂ) (r : ℕ) :
    tailFrobSq A r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < Fintype.card n - r),
        (A.toEuclideanLin.isSymmetric_adjoint_comp_self).eigenvaluesAsc
          finrank_euclideanSpace j := by
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  have hsym := A.toEuclideanLin.isSymmetric_adjoint_comp_self
  rw [tailFrobSq_eq_sum_fin_n]; symm
  refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) ?_ fun j _ ↦
    by rw [hsym.eigenvaluesAsc_def, ← A.toEuclideanLin.sq_singularValues_fin hN j.rev]
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.rev, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega,
      Fin.rev_rev j⟩

/-- **Ky Fan lower variational bound (oversized family)**: for any orthonormal family `u` in
`EuclideanSpace ℂ n` of size at least `Fintype.card n - r`, `tailFrobSq A r` is at most
`∑ i, ‖A.toEuclideanLin (u i)‖ ^ 2`. -/
theorem tailFrobSq_le_sum_norm_apply_sq_of_le (A : Matrix m n ℂ) (r : ℕ)
    {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℂ n} (hu : Orthonormal ℂ u)
    (hcard : Fintype.card n - r ≤ Fintype.card ι) :
    tailFrobSq A r ≤ ∑ i : ι, ‖A.toEuclideanLin (u i)‖ ^ 2 := by
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  have hsym := A.toEuclideanLin.isSymmetric_adjoint_comp_self
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < Fintype.card n - r),
          hsym.eigenvaluesAsc hN j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < Fintype.card ι),
          hsym.eigenvaluesAsc hN j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ ?_
    · rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hcard⟩
    · rw [hsym.eigenvaluesAsc_def, ← A.toEuclideanLin.sq_singularValues_fin hN j.rev]
      exact sq_nonneg _
  have hinner : ∑ i : ι, RCLike.re ⟪(LinearMap.adjoint A.toEuclideanLin ∘ₗ
      A.toEuclideanLin) (u i), u i⟫_ℂ = ∑ i : ι, ‖A.toEuclideanLin (u i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  rw [tailFrobSq_eq_sum_eigenvaluesAsc]
  exact hsub.trans ((hsym.sum_eigenvaluesAsc_le_sum_re_inner_apply_self hN hu).trans_eq hinner)

/-- **Ky Fan lower variational bound**: for any orthonormal family `u` in `EuclideanSpace ℂ n` of
cardinality `Fintype.card n - r`, `tailFrobSq A r ≤ ∑ i, ‖A.toEuclideanLin (u i)‖ ^ 2`. -/
theorem tailFrobSq_le_sum_norm_apply_sq (A : Matrix m n ℂ) (r : ℕ)
    {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace ℂ n} (hu : Orthonormal ℂ u)
    (hcard : Fintype.card ι = Fintype.card n - r) :
    tailFrobSq A r ≤ ∑ i : ι, ‖A.toEuclideanLin (u i)‖ ^ 2 :=
  tailFrobSq_le_sum_norm_apply_sq_of_le A r hu hcard.ge

/-- Exact attainment of `tailFrobSq A r` on the trailing right singular vectors `j ≥ r`. -/
theorem tailFrobSq_eq_sum_norm_rightSingularBasis (A : Matrix m n ℂ) (r : ℕ) :
    tailFrobSq A r = ∑ j ∈ Finset.univ.filter
        (fun j : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) ↦ r ≤ (j : ℕ)),
      ‖A.toEuclideanLin (A.toEuclideanLin.rightSingularBasis j)‖ ^ 2 := by
  have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  simp_rw [LinearMap.norm_apply_rightSingularBasis]; rw [tailFrobSq_eq_sum_fin_n]
  exact Finset.sum_bij (fun j _ ↦ Fin.cast hN.symm j)
    (fun j hj ↦ by simpa [Fin.val_cast] using hj) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
    (fun i hi ↦ ⟨Fin.cast hN i, by simpa [Fin.val_cast] using hi, by ext; rfl⟩) fun _ _ ↦ rfl

/-- For a unitary matrix `A` on a nonempty index type `n`, `tailFrobSq A 1 = Fintype.card n - 1`.
-/
theorem tailFrobSq_unitary_one [Nonempty n] (A : Matrix.unitaryGroup n ℂ) :
    tailFrobSq (A : Matrix n n ℂ) 1 = (Fintype.card n : ℝ) - 1 := by
  have hsv : (Matrix.toEuclideanLin (A : Matrix n n ℂ)).singularValues =
      (Matrix.toEuclideanLin (1 : Matrix n n ℂ)).singularValues := by
    simpa only [Matrix.mul_one] using
      Matrix.singularValues_toEuclideanLin_unitary_mul (1 : Matrix n n ℂ) A
  have hone (j : Fin (Fintype.card n)) :
      (Matrix.toEuclideanLin (1 : Matrix n n ℂ)).singularValues j = 1 := by
    have hN : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
    have hsq := (Matrix.toEuclideanLin (1 : Matrix n n ℂ)).sq_singularValues_fin hN j
    have heig :
        ((Matrix.toEuclideanLin (1 : Matrix n n ℂ)).isSymmetric_adjoint_comp_self).eigenvalues hN =
          fun _ ↦ (1 : ℝ) :=
      LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis _ hN
        ((EuclideanSpace.basisFun n ℂ).reindex (Fintype.equivFin n)) (fun _ _ _ ↦ le_rfl)
        fun k ↦ by simp [Matrix.toLpLin_one]
    rw [heig] at hsq
    nlinarith [(Matrix.toEuclideanLin (1 : Matrix n n ℂ)).singularValues_nonneg j]
  rw [tailFrobSq_eq_sum_fin_n]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ 1 ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin (A : Matrix n n ℂ)).singularValues j) ^ 2 =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ 1 ≤ (j : ℕ)), (1 : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hsv, hone j, one_pow]
  have hcomp : Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ 1 ≤ (j : ℕ)) =
      Finset.univ \ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hcomp,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt, min_eq_right Fintype.card_pos, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]

end TailFrob

end FrobeniusAndTail

/-! ### 3. The nonlinear PSD map `phiMap` -/

section PhiMap

variable {n : Type*} [Fintype n]

/-- The nonlinear RPCholesky / Schur-complement expectation map
`Φ(C) = C - (tr C)⁻¹ • (C * C)` (totalized to `0` when `C.trace = 0`). -/
def phiMap (C : Matrix n n ℂ) : Matrix n n ℂ :=
  if C.trace = 0 then 0 else C - (C.trace)⁻¹ • (C * C)

/-- Definitional formula for `phiMap`. -/
theorem phiMap_def (C : Matrix n n ℂ) :
    phiMap C = if C.trace = 0 then 0 else C - (C.trace)⁻¹ • (C * C) := by rfl
@[simp] theorem phiMap_zero : phiMap (0 : Matrix n n ℂ) = 0 := by simp [phiMap_def]
/-- When `C.trace = 0`, `phiMap C = 0`. -/
theorem phiMap_eq_zero_of_trace_eq_zero {C : Matrix n n ℂ} (hC : C.trace = 0) :
    phiMap C = 0 := by rw [phiMap_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hC h
/-- When `C.trace ≠ 0`, `phiMap C = C - (C.trace)⁻¹ • (C * C)`. -/
theorem phiMap_eq_sub {C : Matrix n n ℂ} (hC : C.trace ≠ 0) :
    phiMap C = C - (C.trace)⁻¹ • (C * C) := by
  rw [phiMap_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hC
/-- `phiMap` preserves Hermiticity. -/
theorem phiMap_isHermitian {C : Matrix n n ℂ} (hC : C.IsHermitian) : (phiMap C).IsHermitian := by
  by_cases htr : C.trace = 0
  · rw [phiMap_eq_zero_of_trace_eq_zero htr]; exact Matrix.isHermitian_zero
  · rw [phiMap_eq_sub htr]; refine hC.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hC.eq,
      star_inv₀, show star C.trace = C.trace by rw [← Matrix.trace_conjTranspose, hC.eq]]

/-- `phiMap C` is positive semidefinite whenever `C` is positive semidefinite. -/
theorem phiMap_posSemidef {C : Matrix n n ℂ} (hC : C.PosSemidef) : (phiMap C).PosSemidef := by
  classical
  by_cases htr : C.trace = 0
  · rw [phiMap_eq_zero_of_trace_eq_zero htr]; exact Matrix.PosSemidef.zero
  · rw [phiMap_eq_sub htr]
    let hH := hC.isHermitian; let U : Matrix n n ℂ := hH.eigenvectorUnitary
    let μ := hH.eigenvalues; let t : ℝ := ∑ i : n, μ i
    have hspec : C = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
      conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    have htr_eq : C.trace = (t : ℂ) := by simpa [t, μ] using hH.trace_eq_sum_eigenvalues
    have ht_pos : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hC.eigenvalues_nonneg i)
      fun h0 ↦ htr (htr_eq.trans (by simp [← h0]))
    have hmul : C * C = U * Matrix.diagonal (fun i ↦ ((μ i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc (U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i ↦ (μ i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i ↦ (μ i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ ((μ i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp_rw [← Complex.ofReal_mul, ← sq]
    have hdiag : Matrix.diagonal (fun i ↦ (μ i : ℂ)) -
        (t : ℂ)⁻¹ • Matrix.diagonal (fun i ↦ ((μ i ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i ↦ ((μ i - t⁻¹ * μ i ^ 2 : ℝ) : ℂ)) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [htr_eq, hmul, hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc U,
      Matrix.mul_assoc U, ← Matrix.mul_sub, ← Matrix.sub_mul, hdiag, ← Matrix.mul_assoc]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i ↦ ?_) U
    dsimp only [Pi.zero_apply]
    have hle := Finset.single_le_sum (fun j _ ↦ hC.eigenvalues_nonneg j) (Finset.mem_univ i)
    have hreal : 0 ≤ μ i - t⁻¹ * μ i ^ 2 := by
      rw [show μ i - t⁻¹ * μ i ^ 2 = μ i * (1 - μ i / t) by field_simp [ht_pos.ne']]
      exact mul_nonneg (hC.eigenvalues_nonneg i) (sub_nonneg.mpr ((div_le_one ht_pos).mpr hle))
    exact_mod_cast hreal

/-- For any positive-semidefinite matrix `C`, `phiMap C ≤ C` in the Loewner order. -/
theorem phiMap_le_self {C : Matrix n n ℂ} (hC : C.PosSemidef) : phiMap C ≤ C := by
  rw [Matrix.le_iff]
  by_cases htr : C.trace = 0
  · rw [phiMap_eq_zero_of_trace_eq_zero htr, sub_zero]; exact hC
  · rw [phiMap_eq_sub htr, sub_sub_cancel]
    have hmul : (C * C).PosSemidef := by
      simpa only [hC.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self C
    have htr_nn := hC.trace_nonneg; rw [Complex.nonneg_iff] at htr_nn
    exact hmul.smul (Complex.nonneg_iff.mpr
      ⟨by rw [Complex.inv_re]; exact div_nonneg htr_nn.1 (Complex.normSq_nonneg _),
        by rw [Complex.inv_im, ← htr_nn.2, neg_zero, zero_div]⟩)

/-- `phiMap` is equivariant under conjugation by any unitary matrix. -/
theorem phiMap_conj_unitary [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) (C : Matrix n n ℂ) :
    phiMap ((U : Matrix n n ℂ) * C * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * phiMap C * (U : Matrix n n ℂ)ᴴ := by
  have hU2 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have htr : ((U : Matrix n n ℂ) * C * (U : Matrix n n ℂ)ᴴ).trace = C.trace := by
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  by_cases hC : C.trace = 0
  · rw [phiMap_eq_zero_of_trace_eq_zero (htr ▸ hC), phiMap_eq_zero_of_trace_eq_zero hC,
      Matrix.mul_zero, Matrix.zero_mul]
  · rw [phiMap_eq_sub (htr ▸ hC), phiMap_eq_sub hC, htr, show ((U : Matrix n n ℂ) * C *
      (U : Matrix n n ℂ)ᴴ) * ((U : Matrix n n ℂ) * C * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * (C * C) * (U : Matrix n n ℂ)ᴴ by
        calc _ = (U : Matrix n n ℂ) * C * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * C *
            (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Source erratum counterexample (`paper.tex:162`, Section 2.1)**: `paper.tex:162` defines
the Loewner partial order as `A ⪯ B` when `(A - B).PosSemidef` (reversed from the standard order
`(B - A).PosSemidef` used in the paper's proofs, e.g. `Φ(G) ⪯ G` at `paper.tex:1100`). For
`C = (1 : Matrix (Fin 2) (Fin 2) ℂ)`, `C.PosSemidef` and `(C - phiMap C).PosSemidef` hold, while
`(phiMap C - C).PosSemidef` fails. -/
theorem loewner_printed_sign_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    C.PosSemidef ∧ (C - phiMap C).PosSemidef ∧ ¬ (phiMap C - C).PosSemidef := by
  intro C
  refine ⟨Matrix.PosSemidef.one, Matrix.le_iff.mp (phiMap_le_self Matrix.PosSemidef.one),
    fun h ↦ ?_⟩
  have htr : C.trace = 2 := by simp [C]
  have hphi : phiMap C = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [phiMap_eq_sub (by rw [htr]; norm_num), htr]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C] <;> norm_num
  have hv := h.re_dotProduct_nonneg ![1, 0]
  rw [hphi] at hv
  simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv
  norm_num at hv

end PhiMap

/-! ### 4. Exact discrete probability model for RPLU via `PMF` -/

section RpluPMF

variable {m n : Type*} [Fintype m] [Fintype n]

/-- One-step pivot distribution for RPLU from a nonzero matrix `A : Matrix m n ℂ`:
pivot `(i, j)` is sampled with probability `|A i j|² / ‖A‖_F²`. -/
def rpluPivotPMF (A : Matrix m n ℂ) (hA : A ≠ 0) : PMF (m × n) :=
  PMF.ofFintype (fun p : m × n ↦ ENNReal.ofReal (Complex.normSq (A p.1 p.2) / frobNormSq A)) <|
    by rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (Complex.normSq_nonneg _)
        (frobNormSq_pos hA).le, Fintype.sum_prod_type]
       dsimp only; rw [sum_normSq_div_frobNormSq hA, ENNReal.ofReal_one]

/-- Definitional formula for `rpluPivotPMF`. -/
theorem rpluPivotPMF_def (A : Matrix m n ℂ) (hA : A ≠ 0)
    (hsum : ∑ p : m × n, ENNReal.ofReal (Complex.normSq (A p.1 p.2) / frobNormSq A) = 1) :
    rpluPivotPMF A hA = PMF.ofFintype
      (fun p : m × n ↦ ENNReal.ofReal (Complex.normSq (A p.1 p.2) / frobNormSq A)) hsum := by rfl
@[simp] theorem rpluPivotPMF_apply (A : Matrix m n ℂ) (hA : A ≠ 0) (p : m × n) :
    rpluPivotPMF A hA p = ENNReal.ofReal (Complex.normSq (A p.1 p.2) / frobNormSq A) := by rfl
theorem mem_support_rpluPivotPMF_iff (A : Matrix m n ℂ) (hA : A ≠ 0) (p : m × n) :
    p ∈ (rpluPivotPMF A hA).support ↔ A p.1 p.2 ≠ 0 := by
  rw [PMF.mem_support_iff, rpluPivotPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right (frobNormSq_pos hA), Complex.normSq_pos]

/-- One-step state transition `(Ahat, R) ↦ (Ahat + rankOneUpdate R i j, luStep R i j)` for RPLU,
absorbing at `R = 0`. -/
def rpluStateStepPMF (s : Matrix m n ℂ × Matrix m n ℂ) : PMF (Matrix m n ℂ × Matrix m n ℂ) :=
  if h : s.2 = 0 then PMF.pure s
  else (rpluPivotPMF s.2 h).map fun p ↦ (s.1 + rankOneUpdate s.2 p.1 p.2, luStep s.2 p.1 p.2)
/-- Definitional formula for `rpluStateStepPMF`. -/
theorem rpluStateStepPMF_def (s : Matrix m n ℂ × Matrix m n ℂ) : rpluStateStepPMF s =
    if h : s.2 = 0 then PMF.pure s
    else (rpluPivotPMF s.2 h).map fun p ↦ (s.1 + rankOneUpdate s.2 p.1 p.2, luStep s.2 p.1 p.2) :=
  by rfl
@[simp] theorem rpluStateStepPMF_of_snd_eq_zero {s : Matrix m n ℂ × Matrix m n ℂ} (hs : s.2 = 0) :
    rpluStateStepPMF s = PMF.pure s := by simp [rpluStateStepPMF_def, hs]
/-- Expansion of `rpluStateStepPMF s` when the residual `s.2` is nonzero. -/
theorem rpluStateStepPMF_of_snd_ne_zero {s : Matrix m n ℂ × Matrix m n ℂ} (hs : s.2 ≠ 0) :
    rpluStateStepPMF s = (rpluPivotPMF s.2 hs).map
      fun p ↦ (s.1 + rankOneUpdate s.2 p.1 p.2, luStep s.2 p.1 p.2) := by
  simp [rpluStateStepPMF_def, hs]

/-- Joint state distribution `(Ahat^{(k)}, A^{(k)})` after `k` steps of RPLU from `A`. -/
def rpluStatePMF (A : Matrix m n ℂ) : ℕ → PMF (Matrix m n ℂ × Matrix m n ℂ)
  | 0 => PMF.pure (0, A) | k + 1 => (rpluStatePMF A k).bind rpluStateStepPMF
/-- Definitional recursion formula for `rpluStatePMF`. -/
theorem rpluStatePMF_def (A : Matrix m n ℂ) (k : ℕ) : rpluStatePMF A k = match k with
    | 0 => PMF.pure (0, A) | k' + 1 => (rpluStatePMF A k').bind rpluStateStepPMF := by
  cases k <;> rfl
@[simp] theorem rpluStatePMF_zero (A : Matrix m n ℂ) : rpluStatePMF A 0 = PMF.pure (0, A) := by rfl
@[simp] theorem rpluStatePMF_succ (A : Matrix m n ℂ) (k : ℕ) :
    rpluStatePMF A (k + 1) = (rpluStatePMF A k).bind rpluStateStepPMF := by rfl

/-- One-step residual distribution of RPLU applied to `A`. -/
def rpluStepPMF (A : Matrix m n ℂ) : PMF (Matrix m n ℂ) :=
  if h : A = 0 then PMF.pure 0 else (rpluPivotPMF A h).map fun p ↦ luStep A p.1 p.2
/-- Definitional formula for `rpluStepPMF`. -/
theorem rpluStepPMF_def (A : Matrix m n ℂ) : rpluStepPMF A =
    if h : A = 0 then PMF.pure 0 else (rpluPivotPMF A h).map fun p ↦ luStep A p.1 p.2 := by rfl
@[simp] theorem rpluStepPMF_zero : rpluStepPMF (0 : Matrix m n ℂ) = PMF.pure 0 := by
  simp [rpluStepPMF_def]
/-- Explicit `PMF.map` formula for `rpluStepPMF A` when `A ≠ 0`. -/
theorem rpluStepPMF_of_ne_zero {A : Matrix m n ℂ} (hA : A ≠ 0) :
    rpluStepPMF A = (rpluPivotPMF A hA).map fun p ↦ luStep A p.1 p.2 := by
  simp [rpluStepPMF_def, hA]
@[simp] theorem rpluStateStepPMF_map_snd (s : Matrix m n ℂ × Matrix m n ℂ) :
    (rpluStateStepPMF s).map Prod.snd = rpluStepPMF s.2 := by
  by_cases hs : s.2 = 0
  · rw [rpluStateStepPMF_of_snd_eq_zero hs, PMF.pure_map, hs, rpluStepPMF_zero]
  · rw [rpluStateStepPMF_of_snd_ne_zero hs, PMF.map_comp, rpluStepPMF_of_ne_zero hs]; rfl

/-- Marginal distribution of the `k`-step residual matrix `A^{(k)}` of RPLU. -/
def rpluResidualPMF (A : Matrix m n ℂ) (k : ℕ) : PMF (Matrix m n ℂ) :=
  (rpluStatePMF A k).map Prod.snd

/-- Definitional formula for `rpluResidualPMF`. -/
theorem rpluResidualPMF_def (A : Matrix m n ℂ) (k : ℕ) :
    rpluResidualPMF A k = (rpluStatePMF A k).map Prod.snd := by rfl
@[simp] theorem rpluResidualPMF_zero (A : Matrix m n ℂ) :
    rpluResidualPMF A 0 = PMF.pure A := by rw [rpluResidualPMF_def, rpluStatePMF_zero, PMF.pure_map]
/-- One-step residual marginal agrees with `rpluStepPMF`. -/
theorem rpluResidualPMF_one (A : Matrix m n ℂ) : rpluResidualPMF A 1 = rpluStepPMF A := by
  rw [rpluResidualPMF_def, rpluStatePMF_succ, rpluStatePMF_zero, PMF.pure_bind,
    rpluStateStepPMF_map_snd]
/-- Markov property of the residual marginal: `rpluResidualPMF A (k + 1)` advances
`rpluResidualPMF A k` by `rpluStepPMF`. -/
theorem rpluResidualPMF_succ_eq_bind (A : Matrix m n ℂ) (k : ℕ) :
    rpluResidualPMF A (k + 1) = (rpluResidualPMF A k).bind rpluStepPMF := by
  rw [rpluResidualPMF_def, rpluStatePMF_succ, PMF.map_bind, rpluResidualPMF_def, PMF.bind_map]
  simp_rw [rpluStateStepPMF_map_snd]; rfl
/-- **Chapman–Kolmogorov relation** for the RPLU residual distribution: taking `k + 1` steps from
`A` equals taking one step to `B` and then `k` steps from `B`. -/
theorem rpluResidualPMF_succ_eq_step_bind (A : Matrix m n ℂ) (k : ℕ) :
    rpluResidualPMF A (k + 1) = (rpluStepPMF A).bind (fun B ↦ rpluResidualPMF B k) := by
  induction k generalizing A with
  | zero => simp [rpluResidualPMF_one]
  | succ k ih =>
    rw [rpluResidualPMF_succ_eq_bind, ih, PMF.bind_bind]
    exact congrArg _ (funext fun B ↦ (rpluResidualPMF_succ_eq_bind B k).symm)

/-- Marginal distribution of the `k`-step low-rank approximant `\hat{A}^{(k)}` of RPLU. -/
def rpluApproxPMF (A : Matrix m n ℂ) (k : ℕ) : PMF (Matrix m n ℂ) :=
  (rpluStatePMF A k).map Prod.fst
/-- Definitional formula for `rpluApproxPMF`. -/
theorem rpluApproxPMF_def (A : Matrix m n ℂ) (k : ℕ) :
    rpluApproxPMF A k = (rpluStatePMF A k).map Prod.fst := by rfl
@[simp] theorem rpluApproxPMF_zero (A : Matrix m n ℂ) :
    rpluApproxPMF A 0 = PMF.pure 0 := by rw [rpluApproxPMF_def, rpluStatePMF_zero, PMF.pure_map]

/-- Every state `(Ahat, R)` in the support of `rpluStatePMF A k` satisfies `Ahat + R = A` and
`Ahat.rank ≤ k`. -/
theorem rpluStatePMF_support_add_eq (A : Matrix m n ℂ) (k : ℕ) :
    ∀ s ∈ (rpluStatePMF A k).support, s.1 + s.2 = A ∧ s.1.rank ≤ k := by
  induction k with
  | zero =>
    intro s hs; rw [rpluStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs; simp
  | succ k ih =>
    intro s hs; rw [rpluStatePMF_succ, PMF.mem_support_bind_iff] at hs
    obtain ⟨t, ht, hst⟩ := hs; obtain ⟨ht_add, ht_rank⟩ := ih t ht
    by_cases h0 : t.2 = 0
    · rw [rpluStateStepPMF_of_snd_eq_zero h0, PMF.support_pure, Set.mem_singleton_iff] at hst
      subst hst; exact ⟨ht_add, ht_rank.trans (Nat.le_succ k)⟩
    · rw [rpluStateStepPMF_of_snd_ne_zero h0, PMF.mem_support_map_iff] at hst
      obtain ⟨p, _, rfl⟩ := hst
      exact ⟨by simp only [luStep_def, add_assoc, add_sub_cancel, ht_add],
        (Matrix.rank_add_le _ _).trans (Nat.add_le_add ht_rank (rank_rankOneUpdate_le_one ..))⟩

/-- Every approximant `Ahat` in the support of `rpluApproxPMF A k` has rank at most `k`. -/
theorem rank_le_of_mem_support_rpluApproxPMF (A : Matrix m n ℂ) (k : ℕ)
    {Ahat : Matrix m n ℂ} (hAhat : Ahat ∈ (rpluApproxPMF A k).support) : Ahat.rank ≤ k := by
  rw [rpluApproxPMF_def, PMF.mem_support_map_iff] at hAhat
  obtain ⟨s, hs, rfl⟩ := hAhat; exact (rpluStatePMF_support_add_eq A k s hs).2

/-- The one-step residual distribution `rpluStepPMF A` has finite support. -/
theorem finite_support_rpluStepPMF (A : Matrix m n ℂ) : (rpluStepPMF A).support.Finite := by
  by_cases hA : A = 0; · subst hA; simp
  · rw [rpluStepPMF_of_ne_zero hA, PMF.support_map]; exact (Set.toFinite _).image _
/-- The `k`-step joint state distribution `rpluStatePMF A k` has finite support. -/
theorem finite_support_rpluStatePMF (A : Matrix m n ℂ) (k : ℕ) :
    (rpluStatePMF A k).support.Finite := by
  induction k with
  | zero => rw [rpluStatePMF_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ k ih =>
    rw [rpluStatePMF_succ, PMF.support_bind]; refine ih.biUnion fun s _ ↦ ?_
    by_cases hs : s.2 = 0
    · rw [rpluStateStepPMF_of_snd_eq_zero hs, PMF.support_pure]; exact Set.finite_singleton _
    · rw [rpluStateStepPMF_of_snd_ne_zero hs, PMF.support_map]; exact (Set.toFinite _).image _
/-- The `k`-step residual distribution `rpluResidualPMF A k` has finite support. -/
theorem finite_support_rpluResidualPMF (A : Matrix m n ℂ) (k : ℕ) :
    (rpluResidualPMF A k).support.Finite := by
  rw [rpluResidualPMF_def, PMF.support_map]; exact (finite_support_rpluStatePMF A k).image _
/-- The `k`-step approximant distribution `rpluApproxPMF A k` has finite support. -/
theorem finite_support_rpluApproxPMF (A : Matrix m n ℂ) (k : ℕ) :
    (rpluApproxPMF A k).support.Finite := by
  rw [rpluApproxPMF_def, PMF.support_map]; exact (finite_support_rpluStatePMF A k).image _

/-- Any function into a normed group is integrable with respect to a `PMF` of finite support on a
`MeasurableSingletonClass` space. -/
theorem integrable_of_finite_support_pmf {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (p : PMF α) (hp : p.support.Finite) (f : α → E) : MeasureTheory.Integrable f p.toMeasure := by
  classical
  let s : Finset α := hp.toFinset
  let g : α → E := fun a ↦ ∑ x ∈ s, ({x} : Set α).indicator (fun _ ↦ f x) a
  have hg_int : MeasureTheory.Integrable g p.toMeasure :=
    MeasureTheory.integrable_finsetSum s fun x _ ↦
      (MeasureTheory.integrable_indicator_iff (measurableSet_singleton x)).mpr
        (MeasureTheory.integrableOn_const (μ := p.toMeasure) (C := f x)
          (hs := (MeasureTheory.measure_lt_top p.toMeasure {x}).ne))
  refine hg_int.congr ?_
  have hsub : {a | g a ≠ f a} ⊆ p.supportᶜ := fun a ha hmem ↦ ha (by
    simp only [g]
    rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Set.indicator_of_notMem, Ne.symm hxa])
      (fun hnot ↦ absurd (hp.mem_toFinset.mpr hmem) hnot)]; simp)
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  exact le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq
    ((p.toMeasure_apply_eq_zero_iff hp.measurableSet.compl).mpr disjoint_compl_right)) bot_le

private lemma integral_pure_of_finite {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : α) (f : α → E) : ∫ x, f x ∂(PMF.pure a).toMeasure = f a := by
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (PMF.pure a)
    (by rw [PMF.support_pure]; exact Set.finite_singleton _) f),
    tsum_eq_single a (fun b hb ↦ by simp [PMF.pure_apply_of_ne a b hb])]; simp

private lemma integral_bind_of_finite_support {α β E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ a ∈ p.support, (q a).support.Finite) (f : β → E) :
    ∫ b, f b ∂(p.bind q).toMeasure = ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  have hbind_fin : (p.bind q).support.Finite := by rw [PMF.support_bind]; exact hp.biUnion hq
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (p.bind q) hbind_fin f),
    PMF.integral_eq_tsum _ _ (integrable_of_finite_support_pmf p hp _)]
  let S : Finset β := hbind_fin.toFinset; let A : Finset α := hp.toFinset
  rw [tsum_eq_sum (s := S) fun b hb ↦ by
      rw [(p.bind q).apply_eq_zero_iff b |>.mpr (by simpa [S] using hb), ENNReal.toReal_zero,
        zero_smul],
    tsum_eq_sum (s := A) fun a ha ↦ by
      rw [p.apply_eq_zero_iff a |>.mpr (by simpa [A] using ha), ENNReal.toReal_zero, zero_smul]]
  have hbind_toReal (b : β) : ((p.bind q) b).toReal = ∑ a ∈ A, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := A) fun a ha ↦ by
        rw [p.apply_eq_zero_iff a |>.mpr (by simpa [A] using ha), zero_mul],
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [hbind_toReal, Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_supp : a ∈ p.support := hp.mem_toFinset.mp ha
  rw [PMF.integral_eq_tsum _ f (integrable_of_finite_support_pmf (q a) (hq a ha_supp) f),
    tsum_eq_sum (s := S) fun b hb ↦ ?_]
  · simp_rw [← smul_smul, ← Finset.smul_sum]
  · have hb' : b ∉ (p.bind q).support := by simpa [S] using hb
    rw [(q a).apply_eq_zero_iff b |>.mpr (fun hmem ↦ hb' ((PMF.mem_support_bind_iff p q b).mpr
      ⟨a, ha_supp, hmem⟩)), ENNReal.toReal_zero, zero_smul]

private lemma integral_map_of_finite_support {α β E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (hp : p.support.Finite) (g : α → β) (f : β → E) :
    ∫ b, f b ∂(p.map g).toMeasure = ∫ a, f (g a) ∂p.toMeasure := by
  change ∫ b, f b ∂(p.bind (fun a ↦ PMF.pure (g a))).toMeasure = _
  rw [integral_bind_of_finite_support p hp _ fun a _ ↦ by
    rw [PMF.support_pure]; exact Set.finite_singleton _]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦
    integral_pure_of_finite (g a) f)

/-- Expectation with respect to `rpluStepPMF 0` evaluates at `0`. -/
theorem integral_rpluStepPMF_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Matrix m n ℂ → E) :
    ∫ B, f B ∂(rpluStepPMF (0 : Matrix m n ℂ)).toMeasure = f 0 := by
  rw [rpluStepPMF_zero, integral_pure_of_finite]
/-- Exact one-step expectation formula for `rpluStepPMF A` when `A ≠ 0`:
`∫ B, f B ∂(rpluStepPMF A).toMeasure` equals
`∑ i, ∑ j, (Complex.normSq (A i j) / frobNormSq A) • f (luStep A i j)`. -/
theorem integral_rpluStepPMF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : Matrix m n ℂ} (hA : A ≠ 0) (f : Matrix m n ℂ → E) :
    ∫ B, f B ∂(rpluStepPMF A).toMeasure =
      ∑ i : m, ∑ j : n, (Complex.normSq (A i j) / frobNormSq A) • f (luStep A i j) := by
  let _ : MeasurableSpace (m × n) := ⊤
  have _ : MeasurableSingletonClass (m × n) := ⟨fun _ ↦ trivial⟩
  rw [rpluStepPMF_of_ne_zero hA,
    integral_map_of_finite_support (rpluPivotPMF A hA) (Set.toFinite _) _ f,
    PMF.integral_eq_sum (rpluPivotPMF A hA), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [rpluPivotPMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (Complex.normSq_nonneg _) (frobNormSq_nonneg _))]
/-- Expectation form of Chapman–Kolmogorov: the `(k + 1)`-step residual expectation splits into an
outer one-step expectation over `B` and an inner `k`-step expectation from `B`. -/
theorem integral_rpluResidualPMF_succ_eq_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : Matrix m n ℂ) (k : ℕ) (f : Matrix m n ℂ → E) :
    ∫ B, f B ∂(rpluResidualPMF A (k + 1)).toMeasure =
      ∫ B, (∫ C, f C ∂(rpluResidualPMF B k).toMeasure) ∂(rpluStepPMF A).toMeasure := by
  rw [rpluResidualPMF_succ_eq_step_bind]
  exact integral_bind_of_finite_support (rpluStepPMF A) (finite_support_rpluStepPMF A)
    (fun B ↦ rpluResidualPMF B k) (fun B _ ↦ finite_support_rpluResidualPMF B k) f
/-- Markov-step expectation decomposition: the `(k + 1)`-step residual expectation splits into an
outer `k`-step expectation over `R` and an inner one-step expectation from `R`. -/
theorem integral_rpluResidualPMF_succ_eq_bind {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : Matrix m n ℂ) (k : ℕ) (f : Matrix m n ℂ → E) :
    ∫ B, f B ∂(rpluResidualPMF A (k + 1)).toMeasure =
      ∫ R, (∫ B, f B ∂(rpluStepPMF R).toMeasure) ∂(rpluResidualPMF A k).toMeasure := by
  rw [rpluResidualPMF_succ_eq_bind]
  exact integral_bind_of_finite_support (rpluResidualPMF A k)
    (finite_support_rpluResidualPMF A k) rpluStepPMF (fun R _ ↦ finite_support_rpluStepPMF R) f
/-- Bridge between the approximant error `frobNormSq (A - Ahat)` under `rpluApproxPMF A k` and the
residual norm `frobNormSq R` under `rpluResidualPMF A k`. -/
theorem integral_rpluApproxPMF_frobNormSq_sub (A : Matrix m n ℂ) (k : ℕ) :
    ∫ Ahat, frobNormSq (A - Ahat) ∂(rpluApproxPMF A k).toMeasure =
      ∫ R, frobNormSq R ∂(rpluResidualPMF A k).toMeasure := by
  rw [rpluApproxPMF_def, rpluResidualPMF_def,
    integral_map_of_finite_support _ (finite_support_rpluStatePMF A k),
    integral_map_of_finite_support _ (finite_support_rpluStatePMF A k)]
  have hsupp := rpluStatePMF_support_add_eq A k
  rw [PMF.integral_eq_tsum _ _ (integrable_of_finite_support_pmf _
        (finite_support_rpluStatePMF A k) _),
      PMF.integral_eq_tsum _ _ (integrable_of_finite_support_pmf _
        (finite_support_rpluStatePMF A k) _)]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ (rpluStatePMF A k).support
  · rw [sub_eq_of_eq_add' (hsupp s hs).1.symm]
  · rw [(rpluStatePMF A k).apply_eq_zero_iff s |>.mpr hs, ENNReal.toReal_zero, zero_smul, zero_smul]

end RpluPMF

/-! ### 5. Section 3.1 exact one-step expectation formulas and Gram bound -/

section OneStepExpectation

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma real_normSq_div_mul_inv (z : ℂ) (w : ℝ) :
    ((Complex.normSq z / w : ℝ) : ℂ) * z⁻¹ = (w : ℂ)⁻¹ * star z := by
  push_cast; rw [div_eq_mul_inv, mul_comm _ (w : ℂ)⁻¹, mul_assoc (w : ℂ)⁻¹, complex_normSq_mul_inv]
private lemma real_normSq_div_mul_conj_inv (z : ℂ) (w : ℝ) :
    ((Complex.normSq z / w : ℝ) : ℂ) * (star z)⁻¹ = (w : ℂ)⁻¹ * z := by
  push_cast
  rw [div_eq_mul_inv, mul_comm _ (w : ℂ)⁻¹, mul_assoc (w : ℂ)⁻¹, complex_normSq_mul_conj_inv]

/-- Exact one-step expected residual matrix (Section 3.1): for `A ≠ 0`,
`𝔼[A^{(1)} | A] = A - (‖A‖_F²)⁻¹ • (A * Aᴴ * A)`. -/
theorem integral_rpluStepPMF_id {A : Matrix m n ℂ} (hA : A ≠ 0) :
    ∫ B, B ∂(rpluStepPMF A).toMeasure = A - ((frobNormSq A : ℂ)⁻¹) • (A * Aᴴ * A) := by
  rw [integral_rpluStepPMF hA (fun B ↦ B)]; ext r c
  simp only [luStep_def, smul_sub, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Complex.real_smul, rankOneUpdate_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  have h1 : (∑ i : m, ∑ j : n, ((Complex.normSq (A i j) / frobNormSq A : ℝ) : ℂ) * A r c) =
      A r c := by
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_normSq_div_frobNormSq hA,
      Complex.ofReal_one, one_mul]
  have h2 : (∑ i : m, ∑ j : n, ((Complex.normSq (A i j) / frobNormSq A : ℝ) : ℂ) *
        ((A i j)⁻¹ * (A r j * A i c))) =
      (frobNormSq A : ℂ)⁻¹ * ∑ i : m, (∑ j : n, A r j * star (A i j)) * A i c := by
    simp_rw [show ∀ i j, ((Complex.normSq (A i j) / frobNormSq A : ℝ) : ℂ) *
        ((A i j)⁻¹ * (A r j * A i c)) = (frobNormSq A : ℂ)⁻¹ * (A r j * star (A i j) * A i c) from
      fun i j ↦ by rw [← mul_assoc _ (A i j)⁻¹, real_normSq_div_mul_inv]; ring, ← Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
  rw [h1, h2]

private lemma expected_gram_diff_eq_sum {A : Matrix m n ℂ} (hA : A ≠ 0) :
    (2 : ℝ) • phiMap (Aᴴ * A) - ∫ B, Bᴴ * B ∂(rpluStepPMF A).toMeasure =
      (frobNormSq A)⁻¹ •
        ∑ i : m, ∑ j : n, (if A i j = 0 then (∑ r : m, Complex.normSq (A r j)) •
            Matrix.vecMulVec (fun a ↦ star (A i a)) (fun b ↦ A i b) else 0) := by
  let M (i : m) (j : n) : Matrix n n ℂ :=
    (∑ r : m, Complex.normSq (A r j)) • Matrix.vecMulVec (fun a ↦ star (A i a)) (fun b ↦ A i b)
  have hpos := frobNormSq_pos hA
  have htr : (Aᴴ * A).trace ≠ 0 := by
    rw [← ofReal_frobNormSq]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [phiMap_eq_sub htr, ← ofReal_frobNormSq, integral_rpluStepPMF hA (fun B ↦ Bᴴ * B)]
  simp_rw [luStep_gram_eq, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ i : m, ∑ j : n, (Complex.normSq (A i j) / frobNormSq A) • (Aᴴ * A) = Aᴴ * A := by
    simp_rw [← Finset.sum_smul, sum_normSq_div_frobNormSq hA, one_smul]
  have s2 : ∑ i : m, ∑ j : n, (Complex.normSq (A i j) / frobNormSq A) •
        ((A i j)⁻¹ • Matrix.vecMulVec (fun a ↦ (Aᴴ * A) a j) (fun b ↦ A i b)) =
      ((frobNormSq A : ℂ)⁻¹) • ((Aᴴ * A) * (Aᴴ * A)) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp_rw [show ∀ i j, ((Complex.normSq (A i j) / frobNormSq A : ℝ) : ℂ) *
        ((A i j)⁻¹ * ((Aᴴ * A) a j * A i b)) =
        (frobNormSq A : ℂ)⁻¹ * ((Aᴴ * A) a j * (star (A i j) * A i b)) from
      fun i j ↦ by rw [← mul_assoc _ (A i j)⁻¹, real_normSq_div_mul_inv]; ring, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  have s3 : ∑ i : m, ∑ j : n, (Complex.normSq (A i j) / frobNormSq A) •
        ((star (A i j))⁻¹ • Matrix.vecMulVec (fun a ↦ star (A i a)) (fun b ↦ (Aᴴ * A) j b)) =
      ((frobNormSq A : ℂ)⁻¹) • ((Aᴴ * A) * (Aᴴ * A)) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp_rw [show ∀ i j, ((Complex.normSq (A i j) / frobNormSq A : ℝ) : ℂ) *
        ((star (A i j))⁻¹ * (star (A i a) * (Aᴴ * A) j b)) =
        (frobNormSq A : ℂ)⁻¹ * (star (A i a) * A i j * (Aᴴ * A) j b) from
      fun i j ↦ by rw [← mul_assoc _ (star (A i j))⁻¹, real_normSq_div_mul_conj_inv]; ring,
      ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
  have s4 : ∑ i : m, ∑ j : n, (Complex.normSq (A i j) / frobNormSq A) •
        ((((Complex.normSq (A i j))⁻¹ * ∑ r : m, Complex.normSq (A r j) : ℝ) : ℂ) •
          Matrix.vecMulVec (fun a ↦ star (A i a)) (fun b ↦ A i b)) =
      (frobNormSq A)⁻¹ • ∑ i : m, ∑ j : n, (if A i j = 0 then 0 else M i j) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : A i j = 0; · simp [hij]
    · simp only [hij, ↓reduceIte, M, Complex.coe_smul, smul_smul]; congr 1
      field_simp [(Complex.normSq_pos.mpr hij).ne', hpos.ne']
  have hfull : (frobNormSq A)⁻¹ • ∑ i : m, ∑ j : n, M i j = Aᴴ * A := by
    ext a b; simp only [M, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [show ∑ i : m, ∑ j : n, ((∑ r : m, Complex.normSq (A r j) : ℝ) : ℂ) *
        (star (A i a) * A i b) = (frobNormSq A : ℂ) * ∑ i : m, star (A i a) * A i b from by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1; rw [frobNormSq_def, Finset.sum_comm]; push_cast; rfl,
      ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
  have hsplit : (frobNormSq A)⁻¹ • ∑ i : m, ∑ j : n, (if A i j = 0 then 0 else M i j) +
      (frobNormSq A)⁻¹ • ∑ i : m, ∑ j : n, (if A i j = 0 then M i j else 0) = Aᴴ * A := by
    rw [← smul_add, ← Finset.sum_add_distrib, show ∑ i : m, ((∑ j : n, if A i j = 0 then 0
        else M i j) + ∑ j : n, if A i j = 0 then M i j else 0) = ∑ i : m, ∑ j : n, M i j from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : A i j = 0 <;> simp [hij], hfull]
  rw [s1, s2, s3, s4, two_smul, two_smul]; nth_rw 1 [← hsplit]; abel

/-- **One-step Gram matrix bound** (Section 3.1): for every `A : Matrix m n ℂ`,
`𝔼[A^{(1)*} A^{(1)} | A] ≤ 2 Φ(A^* A)` in the Loewner order. -/
theorem integral_rpluStepPMF_gram_le_two_phiMap (A : Matrix m n ℂ) :
    ∫ B, Bᴴ * B ∂(rpluStepPMF A).toMeasure ≤ (2 : ℝ) • phiMap (Aᴴ * A) := by
  by_cases hA : A = 0; · subst hA; rw [integral_rpluStepPMF_zero]; simp
  · rw [Matrix.le_iff, expected_gram_diff_eq_sum hA]
    refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum Finset.univ fun i _ ↦
      Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_) (inv_nonneg.mpr (frobNormSq_pos hA).le)
    by_cases hij : A i j = 0
    · simp only [hij, ↓reduceIte]
      have heq : Matrix.vecMulVec (fun a ↦ star (A i a)) (fun b ↦ A i b) =
          (Matrix.replicateRow Unit (A i))ᴴ * Matrix.replicateRow Unit (A i) := by
        ext a b; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
      exact (heq ▸ Matrix.posSemidef_conjTranspose_mul_self _).smul
        (Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg _)
    · simp only [hij, ↓reduceIte]; exact Matrix.PosSemidef.zero

/-- Equality holds in the one-step Gram matrix bound when every entry of `A` is nonzero. -/
theorem integral_rpluStepPMF_gram_eq_two_phiMap_of_forall_ne_zero (A : Matrix m n ℂ)
    (hA : ∀ i j, A i j ≠ 0) :
    ∫ B, Bᴴ * B ∂(rpluStepPMF A).toMeasure = (2 : ℝ) • phiMap (Aᴴ * A) := by
  by_cases h0 : A = 0; · subst h0; rw [integral_rpluStepPMF_zero]; simp
  · have hdiff := expected_gram_diff_eq_sum h0
    have hzero : (frobNormSq A)⁻¹ • ∑ i : m, ∑ j : n, (if A i j = 0 then
        (∑ r : m, Complex.normSq (A r j)) •
          Matrix.vecMulVec (fun a ↦ star (A i a)) (fun b ↦ A i b) else 0) = 0 := by simp [hA]
    rw [hzero, sub_eq_zero] at hdiff; exact hdiff.symm

/-- For any entrywise nonzero unitary matrix `A` on a nonempty index type `n`, the expected
squared Frobenius norm after one step of RPLU equals `2 * ‖A - A.truncatedSVD 1‖ ^ 2` and
`2 * (Fintype.card n - 1)`. -/
theorem integral_rpluStepPMF_frobNormSq_unitary [DecidableEq n] [Nonempty n]
    (A : Matrix.unitaryGroup n ℂ) (hA : ∀ i j, (A : Matrix n n ℂ) i j ≠ 0) :
    ∫ B, ‖B‖ ^ 2 ∂(rpluStepPMF (A : Matrix n n ℂ)).toMeasure =
        2 * ‖(A : Matrix n n ℂ) - (A : Matrix n n ℂ).truncatedSVD 1‖ ^ 2 ∧
      ∫ B, ‖B‖ ^ 2 ∂(rpluStepPMF (A : Matrix n n ℂ)).toMeasure =
        2 * ((Fintype.card n : ℝ) - 1) := by
  let U : Matrix n n ℂ := A
  have hU_ne : U ≠ 0 := fun h0 ↦ let ⟨i⟩ := (inferInstance : Nonempty n); hA i i (by simp [U, h0])
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp A.property
  have hphi_tr : ((phiMap (Uᴴ * U)).trace).re = (Fintype.card n : ℝ) - 1 := by
    rw [hUU, phiMap_eq_sub (by simp), Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp
  have hLHS : ∫ B, ‖B‖ ^ 2 ∂(rpluStepPMF U).toMeasure =
      ((∫ B, Bᴴ * B ∂(rpluStepPMF U).toMeasure).trace).re := by
    simp_rw [show ∀ B : Matrix n n ℂ, ‖B‖ ^ 2 = ((Bᴴ * B).trace).re from
      fun B ↦ by rw [← frobNormSq_eq_frobenius_norm_sq, frobNormSq_eq_re_trace_gram],
      integral_rpluStepPMF hU_ne]
    simp only [smul_eq_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hval : ∫ B, ‖B‖ ^ 2 ∂(rpluStepPMF U).toMeasure = 2 * ((Fintype.card n : ℝ) - 1) := by
    rw [hLHS, integral_rpluStepPMF_gram_eq_two_phiMap_of_forall_ne_zero U hA, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hphi_tr]
  exact ⟨by rw [hval, ← tailFrobSq_eq_frobenius_norm_sub_truncatedSVD_sq, tailFrobSq_unitary_one],
    hval⟩
end OneStepExpectation
end Papers.arxiv_2601_22344
end
