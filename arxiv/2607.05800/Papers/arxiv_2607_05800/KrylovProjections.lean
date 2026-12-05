module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.Preconditioner
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EGGSV Sparse Block Projections and Inverse Factorization (Theorem 4.1)

This module formalizes **Theorem 4.1 (`thm:eggsv-projections`, `main.tex:562-601`)**, together with
the **strong block regularity** of the reversed block-Hankel (block-Toeplitz) matrix `T = J_q H`
needed by the superfast block-Hankel solver:

- `blockIdxEquiv`: explicit block indexing `Fin q × Fin s ≃ Fin (q * s)` (`(i, j) ↦ i * s + j`).
- `sparseProj`: sparse projection `u = [I_s, ..., I_s]ᵀ ∈ R^{(q*s) × s}` (`main.tex:547-555`),
  together with `O(q s t)` block application `applySparseProjTBlockM`.
- `blockDiagScalar`: block-diagonal scaling `D(d) = diag(d_0 I_s, ..., d_{q-1} I_s)`, with
  `O(q s t)` block application `applyBlockDiagBlockM` and inverse application.
- `rightBlockKrylov`, `leftBlockKrylov`, `blockHankel`, `blockRevMat`, `blockToeplitzOfHankel`.
- `eggsv_inverse_factorization`: algebraic factorization `A⁻¹ = K^{(r)} H⁻¹ K^{(\ell)}`.
- `det_rightBlockKrylov_poly_ne_zero`, `det_leftBlockKrylov_poly_ne_zero`,
  `det_leadingBlock_blockToeplitz_poly_ne_zero`: exact multivariate polynomial nonvanishing under
  leading block-minor regularity via zero-specialization of trailing block scalars.
- `eggsv_block_projections_failProb_le` and `eggsv_block_projections` (**Theorem 4.1**):
  combined Beneš + block-diagonal conditioning with failure probability `≤ ε` over an extension
  field of degree `O(log m + log(1/ε))`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Explicit block indexing, sparse projection `u`, and block-diagonal scaling `D(d)` -/

/-- Explicit block bijection `Fin q × Fin s ≃ Fin (q * s)` sending `(i, j) ↦ i * s + j`. -/
def blockIdxEquiv (q s : ℕ) : Fin q × Fin s ≃ Fin (q * s) where
  toFun p := ⟨p.1.1 * s + p.2.1, by
    have h1 : (p.1.1 + 1) * s ≤ q * s := Nat.mul_le_mul_right s p.1.2
    have h2 : p.1.1 * s + s = (p.1.1 + 1) * s := by ring
    omega⟩
  invFun r :=
    have hs : 0 < s := by
      cases s with
      | zero => exact Fin.elim0 (r.cast (Nat.mul_zero q))
      | succ s' => exact Nat.succ_pos s'
    (⟨r.1 / s, Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩, ⟨r.1 % s, Nat.mod_lt _ hs⟩)
  left_inv p := by
    have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 p.2)
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.1 s, Nat.mul_add_div hs, Nat.div_eq_of_lt p.2.2, add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm p.1.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv r := by
    apply Fin.ext
    dsimp only
    rw [mul_comm, Nat.div_add_mod]

/-- Forward value of `blockIdxEquiv q s (i, j)` is `i.1 * s + j.1`. -/
@[simp]
theorem blockIdxEquiv_val (q s : ℕ) (i : Fin q) (j : Fin s) :
    (blockIdxEquiv q s (i, j)).1 = i.1 * s + j.1 := by
  simp [blockIdxEquiv]

/-- First coordinate of `(blockIdxEquiv q s).symm r` has value `r.1 / s`. -/
@[simp]
theorem blockIdxEquiv_symm_fst_val (q s : ℕ) (r : Fin (q * s)) :
    ((blockIdxEquiv q s).symm r).1.1 = r.1 / s := by
  simp [blockIdxEquiv]

/-- Second coordinate of `(blockIdxEquiv q s).symm r` has value `r.1 % s`. -/
@[simp]
theorem blockIdxEquiv_symm_snd_val (q s : ℕ) (r : Fin (q * s)) :
    ((blockIdxEquiv q s).symm r).2.1 = r.1 % s := by
  simp [blockIdxEquiv]

/-- Sparse block projection `u = [I_s, ..., I_s]ᵀ ∈ R^{(q * s) × s}`. -/
def sparseProj {R : Type*} [CommRing R] (q s : ℕ) : Matrix (Fin (q * s)) (Fin s) R :=
  Matrix.of fun r c => if ((blockIdxEquiv q s).symm r).2 = c then 1 else 0

/-- Entry of `sparseProj q s` at block `(i, j)` and column `c`. -/
@[simp]
theorem sparseProj_block {R : Type*} [CommRing R] (q s : ℕ) (i : Fin q) (j c : Fin s) :
    sparseProj (R := R) q s (blockIdxEquiv q s (i, j)) c = if j = c then 1 else 0 := by
  simp [sparseProj]

/-- `sparseProj` commutes with every ring homomorphism. -/
theorem sparseProj_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q s : ℕ) :
    (sparseProj (R := R) q s).map φ = sparseProj (R := S) q s := by
  ext r c
  simp only [Matrix.map_apply, sparseProj, Matrix.of_apply]
  split_ifs <;> simp

/-- Block-diagonal scalar matrix `D(d) = diag(d_0 I_s, ..., d_{q-1} I_s)`. -/
def blockDiagScalar {R : Type*} [CommRing R] {q s : ℕ} (d : Fin q → R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  Matrix.diagonal fun r => d ((blockIdxEquiv q s).symm r).1

/-- Determinant of `blockDiagScalar d` is `∏ i, (d i)^s`. -/
theorem det_blockDiagScalar {R : Type*} [CommRing R] {q s : ℕ} (d : Fin q → R) :
    (blockDiagScalar (s := s) d).det = ∏ i : Fin q, (d i) ^ s := by
  rw [blockDiagScalar, Matrix.det_diagonal]
  rw [← Equiv.prod_comp (blockIdxEquiv q s)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `blockDiagScalar` is symmetric. -/
theorem transpose_blockDiagScalar {R : Type*} [CommRing R] {q s : ℕ} (d : Fin q → R) :
    (blockDiagScalar (s := s) d)ᵀ = blockDiagScalar (s := s) d := by
  simp [blockDiagScalar]

/-- `blockDiagScalar` commutes with every ring homomorphism. -/
theorem blockDiagScalar_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {q s : ℕ} (d : Fin q → R) :
    (blockDiagScalar (s := s) d).map φ = blockDiagScalar (s := s) (φ ∘ d) := by
  ext r c
  simp only [Matrix.map_apply, blockDiagScalar, Matrix.diagonal_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Multiplying two block-diagonal scalar matrices multiplies their entries. -/
theorem blockDiagScalar_mul {R : Type*} [CommRing R] {q s : ℕ} (d₁ d₂ : Fin q → R) :
    blockDiagScalar (s := s) d₁ * blockDiagScalar (s := s) d₂ =
      blockDiagScalar (s := s) (fun i => d₁ i * d₂ i) := by
  simp [blockDiagScalar, Matrix.diagonal_mul_diagonal]

/-- `blockDiagScalar (fun _ => 1) = 1`. -/
theorem blockDiagScalar_one {R : Type*} [CommRing R] {q s : ℕ} :
    blockDiagScalar (R := R) (q := q) (s := s) (fun _ => 1) = 1 := by
  simp [blockDiagScalar]

/-- Apply `uᵀ` to a `(q * s) × t` block in at most `q * s * t` field additions. -/
def applySparseProjTBlockM {F : Type} [Zero F] {q s t : ℕ}
    (X : Matrix (Fin (q * s)) (Fin t) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin s) (Fin t) F) :=
  buildMatrixM fun j col =>
    sumFinM fun i : Fin q => X (blockIdxEquiv q s (i, j)) col

/-- `applySparseProjTBlockM` computes `(sparseProj q s)ᵀ * X`. -/
theorem eval_applySparseProjTBlockM {F : Type} [Field F] [DecidableEq F] {q s t : ℕ}
    (X : Matrix (Fin (q * s)) (Fin t) F) :
    (applySparseProjTBlockM X).eval fieldOpOracle = (sparseProj q s)ᵀ * X := by
  ext j col
  simp only [applySparseProjTBlockM, eval_buildMatrixM, eval_sumFinM, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [← (blockIdxEquiv q s).sum_comp fun k => sparseProj q s k j * X k col, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [sparseProj]
  · intro b _ hbj
    simp [sparseProj, hbj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `applySparseProjTBlockM` uses at most `q * s * t` field operations. -/
theorem countQueries_applySparseProjTBlockM_le {F : Type} [Field F] [DecidableEq F] {q s t : ℕ}
    (X : Matrix (Fin (q * s)) (Fin t) F) :
    (applySparseProjTBlockM X).countQueries fieldOpOracle ≤ q * s * t := by
  simp only [applySparseProjTBlockM, countQueries_eq_cost_one, cost_buildMatrixM]
  have hsum : ∀ (j : Fin s) (col : Fin t),
      (sumFinM fun i : Fin q => X (blockIdxEquiv q s (i, j)) col).cost fieldOpOracle (fun _ => 1) =
        q :=
    fun j col => countQueries_sumFinM _
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Apply `blockDiagScalar d` to a `(q * s) × t` block in `q * s * t` field multiplications. -/
def applyBlockDiagBlockM {F : Type} {q s t : ℕ} (d : Fin q → F)
    (X : Matrix (Fin (q * s)) (Fin t) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin t) F) :=
  buildMatrixM fun r col => mulM (d ((blockIdxEquiv q s).symm r).1) (X r col)

/-- `applyBlockDiagBlockM` computes `blockDiagScalar d * X`. -/
theorem eval_applyBlockDiagBlockM {F : Type} [Field F] [DecidableEq F] {q s t : ℕ}
    (d : Fin q → F) (X : Matrix (Fin (q * s)) (Fin t) F) :
    (applyBlockDiagBlockM d X).eval fieldOpOracle = blockDiagScalar (s := s) d * X := by
  ext r col
  simp [applyBlockDiagBlockM, eval_buildMatrixM, eval_mulM, blockDiagScalar, Matrix.diagonal_mul]

/-- `applyBlockDiagBlockM` uses exactly `q * s * t` field operations. -/
theorem countQueries_applyBlockDiagBlockM {F : Type} [Field F] [DecidableEq F] {q s t : ℕ}
    (d : Fin q → F) (X : Matrix (Fin (q * s)) (Fin t) F) :
    (applyBlockDiagBlockM d X).countQueries fieldOpOracle = q * s * t := by
  simp only [applyBlockDiagBlockM, countQueries_eq_cost_one, cost_buildMatrixM]
  have hm : ∀ (r : Fin (q * s)) (col : Fin t),
      (mulM (d ((blockIdxEquiv q s).symm r).1) (X r col)).cost fieldOpOracle (fun _ => 1) = 1 :=
    fun r col => countQueries_mulM _ _
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-! ### Block Krylov matrices, block Hankel `H`, block Toeplitz `T = J_q H`, and factorization -/

/-- Right block Krylov matrix `K^{(r)} = [u, A u, ..., A^{q-1} u] ∈ R^{(q*s) × (q*s)}`. -/
@[expose] def rightBlockKrylov {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  Matrix.of fun r c => (A ^ ((blockIdxEquiv q s).symm c).1.1 * u) r ((blockIdxEquiv q s).symm c).2

/-- Entry of `rightBlockKrylov A u` at row `r` and block column `(j, b)`. -/
theorem rightBlockKrylov_block {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R)
    (r : Fin (q * s)) (j : Fin q) (b : Fin s) :
    rightBlockKrylov A u r (blockIdxEquiv q s (j, b)) = (A ^ j.1 * u) r b := by
  simp only [rightBlockKrylov, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Left block Krylov matrix `K^{(\ell)} = [uᵀ; uᵀ A; ...; uᵀ A^{q-1}] = (K^{(r)}(Aᵀ, u))ᵀ`. -/
def leftBlockKrylov {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  (rightBlockKrylov Aᵀ u)ᵀ

/-- Entry of `leftBlockKrylov A u` at block row `(i, a)` and column `c`. -/
theorem leftBlockKrylov_block {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R)
    (i : Fin q) (a : Fin s) (c : Fin (q * s)) :
    leftBlockKrylov A u (blockIdxEquiv q s (i, a)) c = (uᵀ * A ^ i.1) a c := by
  simp only [leftBlockKrylov, rightBlockKrylov, Matrix.transpose_apply, Matrix.of_apply,
    Equiv.symm_apply_apply]
  have h1 : (Aᵀ ^ i.1 * u) c a = (uᵀ * A ^ i.1) a c := by
    have ht : (uᵀ * A ^ i.1)ᵀ = Aᵀ ^ i.1 * u := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_pow]
    rw [← ht]; rfl
  exact h1

/-- `rightBlockKrylov` commutes with every ring homomorphism. -/
theorem rightBlockKrylov_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R) :
    (rightBlockKrylov A u).map φ = rightBlockKrylov (A.map φ) (u.map φ) := by
  ext r c
  simp only [Matrix.map_apply, rightBlockKrylov, Matrix.of_apply]
  have hpow : ∀ k : ℕ, (A ^ k).map φ = (A.map φ) ^ k := fun k => by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ k ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
  have hmul : (A ^ ((blockIdxEquiv q s).symm c).1.1 * u).map φ =
      (A ^ ((blockIdxEquiv q s).symm c).1.1).map φ * u.map φ := Matrix.map_mul
  have hm := congrFun (congrFun hmul r) ((blockIdxEquiv q s).symm c).2
  simpa only [Matrix.map_apply, hpow] using hm

/-- `leftBlockKrylov` commutes with every ring homomorphism. -/
theorem leftBlockKrylov_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R) :
    (leftBlockKrylov A u).map φ = leftBlockKrylov (A.map φ) (u.map φ) := by
  ext r c
  simp only [leftBlockKrylov, Matrix.map_apply, Matrix.transpose_apply]
  have h1 := congrFun (congrFun (rightBlockKrylov_map φ Aᵀ u) c) r
  simpa only [Matrix.map_apply, Matrix.transpose_map] using h1

/-- Block-Hankel matrix `H = K^{(\ell)} A K^{(r)}`. -/
def blockHankel {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  leftBlockKrylov A u * A * rightBlockKrylov A u

/-- The `(i, j)` `s × s` block of `blockHankel A u` equals `uᵀ A^{i + j + 1} u` (Hankel property,
Theorem 4.1(ii)). -/
theorem blockHankel_block {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R)
    (i j : Fin q) (a b : Fin s) :
    blockHankel A u (blockIdxEquiv q s (i, a)) (blockIdxEquiv q s (j, b)) =
      (uᵀ * A ^ (i.1 + j.1 + 1) * u) a b := by
  have h1 : (leftBlockKrylov A u * A) (blockIdxEquiv q s (i, a)) =
      fun x => (uᵀ * A ^ (i.1 + 1)) a x := by
    funext x
    rw [Matrix.mul_apply]
    have hpow : uᵀ * A ^ (i.1 + 1) = (uᵀ * A ^ i.1) * A := by
      rw [pow_succ, Matrix.mul_assoc]
    rw [hpow, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [leftBlockKrylov_block]
  rw [blockHankel, Matrix.mul_apply, h1]
  have h2 : uᵀ * A ^ (i.1 + j.1 + 1) * u = (uᵀ * A ^ (i.1 + 1)) * (A ^ j.1 * u) := by
    have heq : i.1 + j.1 + 1 = (i.1 + 1) + j.1 := by omega
    rw [heq, pow_add]
    simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rightBlockKrylov, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Block-reversal permutation matrix `J_q` sending block `i` to block `Fin.rev i`. -/
@[expose] def blockRevPerm (q s : ℕ) : Equiv.Perm (Fin (q * s)) :=
  (blockIdxEquiv q s).symm.trans ((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin s))).trans
    (blockIdxEquiv q s))

/-- `blockRevPerm q s` sends block index `(i, a)` to `(Fin.rev i, a)`. -/
theorem blockRevPerm_block (q s : ℕ) (i : Fin q) (a : Fin s) :
    blockRevPerm q s (blockIdxEquiv q s (i, a)) = blockIdxEquiv q s (Fin.rev i, a) := by
  simp [blockRevPerm]

/-- `blockRevPerm q s` is an involution. -/
theorem blockRevPerm_involutive (q s : ℕ) (x : Fin (q * s)) :
    blockRevPerm q s (blockRevPerm q s x) = x := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv q s).surjective x
  simp [blockRevPerm, Fin.rev_rev]

/-- Block-reversal matrix `J_q ∈ R^{(q*s) × (q*s)}` with `(J_q)_{i, j} = δ_{i, rev j} I_s`. -/
@[expose] def blockRevMat {R : Type*} [CommRing R] (q s : ℕ) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  Matrix.of fun r c => if r = blockRevPerm q s c then 1 else 0

/-- Entry formula for `blockRevMat q s`. -/
theorem blockRevMat_apply {R : Type*} [CommRing R] (q s : ℕ) (r c : Fin (q * s)) :
    blockRevMat (R := R) q s r c = if r = blockRevPerm q s c then 1 else 0 := rfl

/-- `blockRevMat q s` is an involution: `J_q * J_q = 1`. -/
theorem blockRevMat_mul_self {R : Type*} [CommRing R] (q s : ℕ) :
    blockRevMat (R := R) q s * blockRevMat (R := R) q s = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (blockRevPerm q s c)]
  · simp only [blockRevMat, Matrix.of_apply, ite_true, mul_one, blockRevPerm_involutive]
  · intro k _ hk
    simp only [blockRevMat, Matrix.of_apply, ite_eq_right hk, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `blockRevMat q s` is a unit (determinant `±1`). -/
theorem isUnit_blockRevMat {R : Type*} [CommRing R] (q s : ℕ) :
    IsUnit (blockRevMat (R := R) q s) :=
  ⟨⟨blockRevMat q s, blockRevMat q s, blockRevMat_mul_self q s, blockRevMat_mul_self q s⟩, rfl⟩

/-- `blockRevMat` commutes with every ring homomorphism. -/
theorem blockRevMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q s : ℕ) :
    (blockRevMat (R := R) q s).map φ = blockRevMat (R := S) q s := by
  ext r c
  simp only [Matrix.map_apply, blockRevMat, Matrix.of_apply]
  split_ifs <;> simp

/-- Reversed block-Hankel (block-Toeplitz) matrix `T = J_q * H`. -/
@[expose] def blockToeplitzOfHankel {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  blockRevMat q s * blockHankel A u

/-- The `(i, j)` `s × s` block of `T = J_q * H` equals `uᵀ A^{q - i + j} u` (Toeplitz property). -/
theorem blockToeplitzOfHankel_block {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R)
    (i j : Fin q) (a b : Fin s) :
    blockToeplitzOfHankel A u (blockIdxEquiv q s (i, a)) (blockIdxEquiv q s (j, b)) =
      (uᵀ * A ^ (q - i.1 + j.1) * u) a b := by
  rw [blockToeplitzOfHankel, Matrix.mul_apply,
    Finset.sum_eq_single (blockIdxEquiv q s (Fin.rev i, a))]
  · have hrev : blockIdxEquiv q s (i, a) = blockRevPerm q s (blockIdxEquiv q s (Fin.rev i, a)) := by
      simp [blockRevPerm, Fin.rev_rev]
    have hexp : (Fin.rev i).1 + j.1 + 1 = q - i.1 + j.1 := by
      have hi : i.1 < q := i.2
      simp only [Fin.val_rev]; omega
    simp only [blockRevMat, Matrix.of_apply, ite_eq_left hrev, one_mul, blockHankel_block, hexp]
  · intro k _ hk
    have hne : blockIdxEquiv q s (i, a) ≠ blockRevPerm q s k := by
      intro h; apply hk
      have := congrArg (blockRevPerm q s) h
      rw [blockRevPerm_involutive] at this
      simpa [blockRevPerm] using this.symm
    simp only [blockRevMat, Matrix.of_apply, ite_eq_right hne, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Theorem 4.1(ii)–(iii) algebraic core**: whenever `A`, `K^{(r)}`, and `K^{(\ell)}` are
invertible over a commutative ring `R`, `H = K^{(\ell)} A K^{(r)}` is invertible and
`A⁻¹ = K^{(r)} H⁻¹ K^{(\ell)}`. -/
theorem eggsv_inverse_factorization {R : Type*} [CommRing R] {q s : ℕ}
    (A : Matrix (Fin (q * s)) (Fin (q * s)) R) (u : Matrix (Fin (q * s)) (Fin s) R)
    (hA : IsUnit A) (hKr : IsUnit (rightBlockKrylov A u)) (hKl : IsUnit (leftBlockKrylov A u)) :
    IsUnit (blockHankel A u) ∧
      A⁻¹ = rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u := by
  have hH : IsUnit (blockHankel A u) := (hKl.mul hA).mul hKr
  refine ⟨hH, ?_⟩
  have hHmul : blockHankel A u * (blockHankel A u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have hAmul : A * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u) = 1 := by
    obtain ⟨uKl, huKl⟩ := hKl
    have h1 : (uKl : Matrix _ _ R) *
        (A * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u)) =
        (uKl : Matrix _ _ R) := by
      calc (uKl : Matrix _ _ R) *
            (A * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u))
          = (blockHankel A u * (blockHankel A u)⁻¹) * leftBlockKrylov A u := by
              rw [huKl, blockHankel]; simp only [Matrix.mul_assoc]
        _ = leftBlockKrylov A u := by rw [hHmul, Matrix.one_mul]
        _ = (uKl : Matrix _ _ R) := huKl.symm
    calc A * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u)
        = (↑uKl⁻¹ : Matrix _ _ R) * ((uKl : Matrix _ _ R) *
            (A * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u))) := by
            simp [← Matrix.mul_assoc]
      _ = (↑uKl⁻¹ : Matrix _ _ R) * (uKl : Matrix _ _ R) := by rw [h1]
      _ = 1 := Units.inv_mul uKl
  have hAinv_mul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹ * (A * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u)) := by
        rw [hAmul]
    _ = (A⁻¹ * A) * (rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u) := by
        rw [← Matrix.mul_assoc]
    _ = rightBlockKrylov A u * (blockHankel A u)⁻¹ * leftBlockKrylov A u := by
        rw [hAinv_mul, Matrix.one_mul]

/-! ### Polynomial nonvanishing via trailing zero-specialization -/

/-- Matrix `M ∈ F^{(q*s) × (q*s)}` has all `q` leading block principal minors (`k * s × k * s`,
`k ≤ q`) nonzero. -/
def LeadingBlockMinorsNonzero {F : Type*} [Field F] {q s : ℕ}
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ q), (leadingBlock (k * s) (Nat.mul_le_mul_right s hk) M).det ≠ 0

private noncomputable def evalTailZero {F : Type} [CommRing F] {q k : ℕ} (_hk : k ≤ q) :
    MvPolynomial (Fin q) F →+* MvPolynomial (Fin k) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin q =>
    if h : i.1 < k then MvPolynomial.X ⟨i.1, h⟩ else 0

private theorem evalTailZero_X {F : Type} [CommRing F] {q k : ℕ} (hk : k ≤ q) (i : Fin q) :
    evalTailZero (F := F) hk (MvPolynomial.X i) =
      if h : i.1 < k then MvPolynomial.X ⟨i.1, h⟩ else 0 := by
  simp [evalTailZero]

private theorem evalTailZero_C {F : Type} [CommRing F] {q k : ℕ} (hk : k ≤ q) (a : F) :
    evalTailZero (F := F) hk (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [evalTailZero]

private theorem sparseProj_prefix {R : Type*} [CommRing R] {q k s : ℕ} (hk : k ≤ q)
    (v : Fin (k * s)) (c : Fin s) :
    sparseProj (R := R) q s ⟨v.1, by have := Nat.mul_le_mul_right s hk; omega⟩ c =
      sparseProj (R := R) k s v c := by
  simp only [sparseProj, Matrix.of_apply]
  have hmod : ((blockIdxEquiv q s).symm ⟨v.1, by have := Nat.mul_le_mul_right s hk; omega⟩).2 =
      ((blockIdxEquiv k s).symm v).2 :=
    Fin.ext (by simp)
  rw [hmod]

private theorem blockScaledPoly_evalTailZero_pow {F : Type} [Field F] {q k s : ℕ} (hk : k ≤ q)
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) :
    let A : Matrix (Fin (q * s)) (Fin (q * s)) (MvPolynomial (Fin q) F) :=
      blockDiagScalar (s := s) MvPolynomial.X * M.map MvPolynomial.C *
        blockDiagScalar (s := s) MvPolynomial.X
    let Ak : Matrix (Fin (k * s)) (Fin (k * s)) (MvPolynomial (Fin k) F) :=
      blockDiagScalar (s := s) MvPolynomial.X *
        (leadingBlock (k * s) (Nat.mul_le_mul_right s hk) M).map MvPolynomial.C *
        blockDiagScalar (s := s) MvPolynomial.X
    ∀ (p : ℕ), 1 ≤ p → ∀ r c : Fin (q * s),
      ((A.map (evalTailZero hk)) ^ p) r c =
        if hr : r.1 < k * s then
          if hc : c.1 < k * s then
            (Ak ^ p) ⟨r.1, hr⟩ ⟨c.1, hc⟩
          else 0
        else 0 := by
  intro A Ak
  have h1 : ∀ r c : Fin (q * s),
      (A.map (evalTailZero hk)) r c =
        if hr : r.1 < k * s then
          if hc : c.1 < k * s then Ak ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
        else 0 := by
    intro r c
    have hA_entry : ∀ u v : Fin (q * s), A u v =
        MvPolynomial.X ((blockIdxEquiv q s).symm u).1 *
          MvPolynomial.C (M u v) * MvPolynomial.X ((blockIdxEquiv q s).symm v).1 := fun u v => by
      simp only [A, blockDiagScalar, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    have hAk_entry : ∀ u v : Fin (k * s), Ak u v =
        MvPolynomial.X ((blockIdxEquiv k s).symm u).1 *
          MvPolynomial.C (M ⟨u.1, by have := Nat.mul_le_mul_right s hk; omega⟩
            ⟨v.1, by have := Nat.mul_le_mul_right s hk; omega⟩) *
          MvPolynomial.X ((blockIdxEquiv k s).symm v).1 := fun u v => by
      simp only [Ak, blockDiagScalar, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply,
        leadingBlock_apply]
    rw [Matrix.map_apply, hA_entry r c, map_mul, map_mul, evalTailZero_X, evalTailZero_X,
      evalTailZero_C]
    have hdiv_lt : ∀ x : Fin (q * s), (((blockIdxEquiv q s).symm x).1).1 < k ↔ x.1 < k * s := by
      intro x
      have hs : 0 < s := by
        cases s with
        | zero => exact Fin.elim0 (x.cast (Nat.mul_zero q))
        | succ s' => exact Nat.succ_pos s'
      rw [blockIdxEquiv_symm_fst_val, Nat.div_lt_iff_lt_mul hs]
    by_cases hr : r.1 < k * s
    · have hr' : (((blockIdxEquiv q s).symm r).1).1 < k := (hdiv_lt r).mpr hr
      simp only [dite_eq_left hr, dite_eq_left hr']
      by_cases hc : c.1 < k * s
      · have hc' : (((blockIdxEquiv q s).symm c).1).1 < k := (hdiv_lt c).mpr hc
        simp only [dite_eq_left hc, dite_eq_left hc', hAk_entry]
        have hbi_eq : ∀ (x : Fin (q * s)) (hx : x.1 < k * s),
            (⟨(((blockIdxEquiv q s).symm x).1).1, (hdiv_lt x).mpr hx⟩ : Fin k) =
              ((blockIdxEquiv k s).symm ⟨x.1, hx⟩).1 := fun x hx => Fin.ext (by simp)
        rw [hbi_eq r hr, hbi_eq c hc]
      · have hc' : ¬ (((blockIdxEquiv q s).symm c).1).1 < k := fun h => hc ((hdiv_lt c).mp h)
        simp only [dite_eq_right hc, dite_eq_right hc', mul_zero]
    · have hr' : ¬ (((blockIdxEquiv q s).symm r).1).1 < k := fun h => hr ((hdiv_lt r).mp h)
      simp only [dite_eq_right hr, dite_eq_right hr', zero_mul]
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
        intro r c
        simpa using h1 r c
    | succ p' =>
        intro r c
        rw [pow_succ (A.map (evalTailZero hk)), Matrix.mul_apply]
        by_cases hr : r.1 < k * s
        · by_cases hc : c.1 < k * s
          · simp only [dite_eq_left hr, dite_eq_left hc]
            rw [pow_succ Ak (p' + 1), Matrix.mul_apply]
            have hks : k * s ≤ q * s := Nat.mul_le_mul_right s hk
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
              fun w : Fin (k * s) => (⟨w.1, by omega⟩ : Fin (q * s))))]
            · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [ih (Nat.succ_pos _) r ⟨w.1, by omega⟩, h1 ⟨w.1, by omega⟩ c]
              simp only [dite_eq_left hr, dite_eq_left hc, dite_eq_left w.2]
            · intro w _ hwn
              have hwge : ¬ w.1 < k * s := fun hlt =>
                hwn (Finset.mem_image.mpr ⟨⟨w.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              rw [h1 w c, dite_eq_right hwge, mul_zero]
          · simp only [dite_eq_left hr, dite_eq_right hc]
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [h1 w c]
            by_cases hw : w.1 < k * s <;> simp [hw, hc]
        · simp only [dite_eq_right hr]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [ih (Nat.succ_pos _) r w, dite_eq_right hr, zero_mul]

/-- **Right block-Krylov polynomial nonvanishing**: if `M ∈ F^{(q*s) × (q*s)}` has all leading
block principal minors nonzero, then `det K_q(D(X) M D(X), u)` is a nonzero polynomial in
`MvPolynomial (Fin q) F`. -/
theorem det_rightBlockKrylov_poly_ne_zero {F : Type} [Field F] {q s : ℕ}
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) (hM : LeadingBlockMinorsNonzero M) :
    (rightBlockKrylov
      (blockDiagScalar (s := s) (MvPolynomial.X : Fin q → MvPolynomial (Fin q) F) *
        M.map MvPolynomial.C *
        blockDiagScalar (s := s) MvPolynomial.X)
      (sparseProj q s)).det ≠ 0 := by
  induction q with
  | zero =>
      simp
  | succ m ih =>
      let A : Matrix (Fin ((m + 1) * s)) (Fin ((m + 1) * s)) (MvPolynomial (Fin (m + 1)) F) :=
        blockDiagScalar (s := s) MvPolynomial.X * M.map MvPolynomial.C *
          blockDiagScalar (s := s) MvPolynomial.X
      let M₁ : Matrix (Fin (m * s)) (Fin (m * s)) F :=
        leadingBlock (m * s) (Nat.mul_le_mul_right s (Nat.le_succ m)) M
      let A₁ : Matrix (Fin (m * s)) (Fin (m * s)) (MvPolynomial (Fin m) F) :=
        blockDiagScalar (s := s) MvPolynomial.X * M₁.map MvPolynomial.C *
          blockDiagScalar (s := s) MvPolynomial.X
      have hM₁ : LeadingBlockMinorsNonzero M₁ := by
        intro k hk
        have heq : leadingBlock (k * s) (Nat.mul_le_mul_right s hk) M₁ =
            leadingBlock (k * s) (Nat.mul_le_mul_right s (hk.trans (Nat.le_succ m))) M := by
          ext i j; simp [M₁]
        rw [heq]
        exact hM k (hk.trans (Nat.le_succ m))
      have hKm_ne : (rightBlockKrylov A₁ (sparseProj m s)).det ≠ 0 := ih M₁ hM₁
      have hA₁_ne : A₁.det ≠ 0 := by
        simp only [A₁, Matrix.det_mul, det_blockDiagScalar]
        rw [show (M₁.map (MvPolynomial.C (R := F) (σ := Fin m))).det = MvPolynomial.C M₁.det from
          (RingHom.map_det (MvPolynomial.C (R := F) (σ := Fin m)) M₁).symm]
        have hX : (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero s (MvPolynomial.X_ne_zero i)
        have hdetM₁ : (MvPolynomial.C M₁.det : MvPolynomial (Fin m) F) ≠ 0 :=
          fun h => hM m (Nat.le_succ m) (MvPolynomial.C_eq_zero.mp h)
        exact mul_ne_zero (mul_ne_zero hX hdetM₁) hX
      intro hdet0
      have heval0 : ((rightBlockKrylov A (sparseProj (m + 1) s)).map
          (evalTailZero (Nat.le_succ m))).det = 0 := by
        rw [show ((rightBlockKrylov A (sparseProj (m + 1) s)).map
              (evalTailZero (Nat.le_succ m))).det =
            evalTailZero (Nat.le_succ m) (rightBlockKrylov A (sparseProj (m + 1) s)).det from
          (RingHom.map_det _ _).symm, hdet0, map_zero]
      have hdim : m * s + s = (m + 1) * s := by ring
      let eRow : Fin (m * s) ⊕ Fin s ≃ Fin ((m + 1) * s) :=
        finSumFinEquiv.trans (finCongr hdim)
      let eCol : Fin (m * s) ⊕ Fin s ≃ Fin ((m + 1) * s) :=
        (Equiv.sumComm (Fin (m * s)) (Fin s)).trans
          (finSumFinEquiv.trans (finCongr (by omega : s + m * s = (m + 1) * s)))
      have hc₁_eq_all : ∀ c₁ : Fin (m * s),
          eCol (Sum.inl c₁) =
            blockIdxEquiv (m + 1) s (((blockIdxEquiv m s).symm c₁).1.succ,
              ((blockIdxEquiv m s).symm c₁).2) := by
        intro c₁
        apply Fin.ext
        have hp : ((blockIdxEquiv m s).symm c₁).1.1 * s + ((blockIdxEquiv m s).symm c₁).2.1 =
            c₁.1 := by
          have := blockIdxEquiv_val m s ((blockIdxEquiv m s).symm c₁).1
            ((blockIdxEquiv m s).symm c₁).2
          simpa using this.symm
        simp only [eCol, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
          blockIdxEquiv_val, Fin.val_succ, Nat.add_mul, one_mul]
        omega
      have hsub : ((rightBlockKrylov A (sparseProj (m + 1) s)).map
          (evalTailZero (Nat.le_succ m))).submatrix eRow eCol =
          Matrix.fromBlocks (A₁ * rightBlockKrylov A₁ (sparseProj m s))
            (sparseProj m s) 0 (1 : Matrix (Fin s) (Fin s) (MvPolynomial (Fin m) F)) := by
        have hpow := blockScaledPoly_evalTailZero_pow (Nat.le_succ m) M
        have hms : m * s ≤ (m + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ m)
        rw [rightBlockKrylov_map, sparseProj_map]
        refine Matrix.ext fun r c => ?_
        rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, rightBlockKrylov,
            Matrix.of_apply]
          set p := (blockIdxEquiv m s).symm c₁
          rw [hc₁_eq_all c₁, Equiv.symm_apply_apply]
          simp only [Fin.val_succ, Matrix.mul_apply]
          have hsum_eq : (∑ w : Fin ((m + 1) * s),
              ((A.map (evalTailZero (Nat.le_succ m))) ^ (p.1.1 + 1)) (eRow (Sum.inl r₁)) w *
                sparseProj (m + 1) s w p.2) =
              ∑ w : Fin (m * s),
                (A₁ ^ (p.1.1 + 1)) r₁ w * sparseProj m s w p.2 := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
              fun w : Fin (m * s) => (⟨w.1, by omega⟩ : Fin ((m + 1) * s))))]
            · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hr_val : (eRow (Sum.inl r₁)).1 = r₁.1 := by simp [eRow]
              have hrlt : (eRow (Sum.inl r₁)).1 < m * s := by rw [hr_val]; exact r₁.2
              rw [hpow (p.1.1 + 1) (Nat.succ_pos _) (eRow (Sum.inl r₁))
                ⟨w.1, lt_of_lt_of_le w.2 hms⟩]
              simp only [dite_eq_left hrlt, dite_eq_left w.2]
              have hr_fin : (⟨(eRow (Sum.inl r₁)).1, hrlt⟩ : Fin (m * s)) = r₁ := Fin.ext hr_val
              rw [hr_fin, sparseProj_prefix (Nat.le_succ m)]
            · intro w _ hwn
              have hwge : ¬ w.1 < m * s := fun hlt =>
                hwn (Finset.mem_image.mpr ⟨⟨w.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              rw [hpow (p.1.1 + 1) (Nat.succ_pos _) (eRow (Sum.inl r₁)) w]
              by_cases hrlt : (eRow (Sum.inl r₁)).1 < m * s <;> simp [hrlt, hwge]
          rw [hsum_eq]
          have hmul : (A₁ * (A₁ ^ p.1.1 * sparseProj (R := MvPolynomial (Fin m) F) m s)) r₁ p.2 =
              (A₁ ^ (p.1.1 + 1) * sparseProj (R := MvPolynomial (Fin m) F) m s) r₁ p.2 := by
            rw [← Matrix.mul_assoc, ← pow_succ']
          rw [← Matrix.mul_apply, ← hmul, Matrix.mul_apply]
          rfl
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, rightBlockKrylov,
            Matrix.of_apply]
          have hc₂_eq : eCol (Sum.inr c₂) = blockIdxEquiv (m + 1) s (0, c₂) := by
            apply Fin.ext; simp [eCol]
          rw [hc₂_eq, Equiv.symm_apply_apply]
          simp only [Fin.val_zero, pow_zero, Matrix.one_mul]
          have hr_eq : eRow (Sum.inl r₁) =
              ⟨r₁.1, by have := Nat.mul_le_mul_right s (Nat.le_succ m); omega⟩ := by
            apply Fin.ext; simp [eRow]
          rw [hr_eq, sparseProj_prefix (Nat.le_succ m)]
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            rightBlockKrylov, Matrix.of_apply]
          set p := (blockIdxEquiv m s).symm c₁
          rw [hc₁_eq_all c₁, Equiv.symm_apply_apply]
          simp only [Fin.val_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [hpow (p.1.1 + 1) (Nat.succ_pos _) (eRow (Sum.inr r₂)) w]
          have hrge : ¬ (eRow (Sum.inr r₂)).1 < m * s := by simp [eRow]
          simp [hrge]
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
            rightBlockKrylov, Matrix.of_apply]
          have hc₂_eq : eCol (Sum.inr c₂) = blockIdxEquiv (m + 1) s (0, c₂) := by
            apply Fin.ext; simp [eCol]
          have hr₂_eq : eRow (Sum.inr r₂) = blockIdxEquiv (m + 1) s (Fin.last m, r₂) := by
            apply Fin.ext; simp [eRow]
          rw [hc₂_eq, hr₂_eq, Equiv.symm_apply_apply]
          simp [sparseProj]
      have hdet_sub : (((rightBlockKrylov A (sparseProj (m + 1) s)).map
          (evalTailZero (Nat.le_succ m))).submatrix eRow eCol).det =
          (A₁ * rightBlockKrylov A₁ (sparseProj m s)).det := by
        rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      have hdet_perm : (((rightBlockKrylov A (sparseProj (m + 1) s)).map
          (evalTailZero (Nat.le_succ m))).submatrix eRow eCol).det =
          (Equiv.Perm.sign (eCol.symm.trans eRow) : ℤ) *
            ((rightBlockKrylov A (sparseProj (m + 1) s)).map
              (evalTailZero (Nat.le_succ m))).det := by
        let M' := (rightBlockKrylov A (sparseProj (m + 1) s)).map (evalTailZero (Nat.le_succ m))
        have hcomp : M'.submatrix eRow eCol =
            (M'.submatrix (eCol.symm.trans eRow) id).submatrix eCol eCol := by
          ext i j; simp
        rw [hcomp, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
      rw [hdet_perm, heval0, mul_zero] at hdet_sub
      rw [Matrix.det_mul] at hdet_sub
      exact mul_ne_zero hA₁_ne hKm_ne hdet_sub.symm

/-- **Left block-Krylov polynomial nonvanishing** (dual to `det_rightBlockKrylov_poly_ne_zero`). -/
theorem det_leftBlockKrylov_poly_ne_zero {F : Type} [Field F] {q s : ℕ}
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) (hM : LeadingBlockMinorsNonzero M) :
    (leftBlockKrylov
      (blockDiagScalar (s := s) (MvPolynomial.X : Fin q → MvPolynomial (Fin q) F) *
        M.map MvPolynomial.C *
        blockDiagScalar (s := s) MvPolynomial.X)
      (sparseProj q s)).det ≠ 0 := by
  have hMT : LeadingBlockMinorsNonzero Mᵀ := by
    intro k hk
    have h1 : leadingBlock (k * s) (Nat.mul_le_mul_right s hk) Mᵀ =
        (leadingBlock (k * s) (Nat.mul_le_mul_right s hk) M)ᵀ := by
      ext i j; simp
    rw [h1, Matrix.det_transpose]
    exact hM k hk
  have hne := det_rightBlockKrylov_poly_ne_zero Mᵀ hMT
  rw [leftBlockKrylov, Matrix.det_transpose]
  have hAt : (blockDiagScalar (s := s) (MvPolynomial.X : Fin q → MvPolynomial (Fin q) F) *
      M.map MvPolynomial.C * blockDiagScalar (s := s) MvPolynomial.X)ᵀ =
      blockDiagScalar (s := s) (MvPolynomial.X : Fin q → MvPolynomial (Fin q) F) *
        Mᵀ.map MvPolynomial.C * blockDiagScalar (s := s) MvPolynomial.X := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_blockDiagScalar,
      Matrix.transpose_map, Matrix.mul_assoc]
  rwa [hAt]

/-- **Strong block regularity polynomial nonvanishing**: if `M ∈ F^{(q*s) × (q*s)}` has all leading
block principal minors nonzero, then for every `k ≤ q` the leading `(k*s) × (k*s)` block of the
block-Toeplitz matrix `T = J_q H` has nonzero polynomial determinant in `MvPolynomial (Fin q) F`. -/
theorem det_leadingBlock_blockToeplitz_poly_ne_zero {F : Type} [Field F] {q s : ℕ}
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) (hM : LeadingBlockMinorsNonzero M)
    {k : ℕ} (hk : k ≤ q) :
    (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
      (blockToeplitzOfHankel
        (blockDiagScalar (s := s) (MvPolynomial.X : Fin q → MvPolynomial (Fin q) F) *
          M.map MvPolynomial.C *
          blockDiagScalar (s := s) MvPolynomial.X)
        (sparseProj q s))).det ≠ 0 := by
  cases k with
  | zero =>
      simp
  | succ k' =>
      set k := k' + 1
      let A : Matrix (Fin (q * s)) (Fin (q * s)) (MvPolynomial (Fin q) F) :=
        blockDiagScalar (s := s) MvPolynomial.X * M.map MvPolynomial.C *
          blockDiagScalar (s := s) MvPolynomial.X
      let Mk : Matrix (Fin (k * s)) (Fin (k * s)) F :=
        leadingBlock (k * s) (Nat.mul_le_mul_right s hk) M
      let Ak : Matrix (Fin (k * s)) (Fin (k * s)) (MvPolynomial (Fin k) F) :=
        blockDiagScalar (s := s) MvPolynomial.X * Mk.map MvPolynomial.C *
          blockDiagScalar (s := s) MvPolynomial.X
      have hMk : LeadingBlockMinorsNonzero Mk := by
        intro j hj
        have heq : leadingBlock (j * s) (Nat.mul_le_mul_right s hj) Mk =
            leadingBlock (j * s) (Nat.mul_le_mul_right s (hj.trans hk)) M := by
          ext u v; simp [Mk]
        rw [heq]; exact hM j (hj.trans hk)
      have hKr_ne : (rightBlockKrylov Ak (sparseProj k s)).det ≠ 0 :=
        det_rightBlockKrylov_poly_ne_zero Mk hMk
      have hKl_ne : (leftBlockKrylov Ak (sparseProj k s)).det ≠ 0 :=
        det_leftBlockKrylov_poly_ne_zero Mk hMk
      have hAk_ne : Ak.det ≠ 0 := by
        simp only [Ak, Matrix.det_mul, det_blockDiagScalar]
        rw [show (Mk.map (MvPolynomial.C (R := F) (σ := Fin k))).det = MvPolynomial.C Mk.det from
          (RingHom.map_det (MvPolynomial.C (R := F) (σ := Fin k)) Mk).symm]
        have hX : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) F) ^ s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero s (MvPolynomial.X_ne_zero i)
        have hdetMk : (MvPolynomial.C Mk.det : MvPolynomial (Fin k) F) ≠ 0 :=
          fun h => hM k hk (MvPolynomial.C_eq_zero.mp h)
        exact mul_ne_zero (mul_ne_zero hX hdetMk) hX
      have hJ_ne : (blockRevMat (R := MvPolynomial (Fin k) F) k s).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockRevMat k s)).ne_zero
      intro hdet0
      have heval0 : ((leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel A (sparseProj q s))).map (evalTailZero hk)).det = 0 := by
        rw [show ((leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
              (blockToeplitzOfHankel A (sparseProj q s))).map (evalTailZero hk)).det =
            evalTailZero hk (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
              (blockToeplitzOfHankel A (sparseProj q s))).det from
          (RingHom.map_det _ _).symm, hdet0, map_zero]
      have hfac : (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel A (sparseProj q s))).map (evalTailZero hk) =
          blockRevMat (R := MvPolynomial (Fin k) F) k s *
            leftBlockKrylov Ak (sparseProj k s) * Ak ^ (q - k + 1) *
            rightBlockKrylov Ak (sparseProj k s) := by
        have hpow := blockScaledPoly_evalTailZero_pow hk M
        have hTmap : (blockToeplitzOfHankel A (sparseProj q s)).map (evalTailZero hk) =
            blockToeplitzOfHankel (A.map (evalTailZero hk)) (sparseProj q s) := by
          simp only [blockToeplitzOfHankel, blockHankel, Matrix.map_mul, blockRevMat_map,
            leftBlockKrylov_map, rightBlockKrylov_map, sparseProj_map]
        refine Matrix.ext fun r c => ?_
        obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k s).surjective r
        obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k s).surjective c
        have hks : k * s ≤ q * s := Nat.mul_le_mul_right s hk
        have hlead : ((leadingBlock (k * s) hks
            (blockToeplitzOfHankel A (sparseProj q s))).map (evalTailZero hk))
            (blockIdxEquiv k s (i, a)) (blockIdxEquiv k s (j, b)) =
            blockToeplitzOfHankel (A.map (evalTailZero hk)) (sparseProj q s)
              (blockIdxEquiv q s (⟨i.1, by omega⟩, a))
              (blockIdxEquiv q s (⟨j.1, by omega⟩, b)) := by
          rw [Matrix.map_apply, leadingBlock_apply]
          have hia : (⟨(blockIdxEquiv k s (i, a)).1,
              lt_of_lt_of_le (blockIdxEquiv k s (i, a)).2 hks⟩ : Fin (q * s)) =
              blockIdxEquiv q s (⟨i.1, by omega⟩, a) := Fin.ext (by simp)
          have hjb : (⟨(blockIdxEquiv k s (j, b)).1,
              lt_of_lt_of_le (blockIdxEquiv k s (j, b)).2 hks⟩ : Fin (q * s)) =
              blockIdxEquiv q s (⟨j.1, by omega⟩, b) := Fin.ext (by simp)
          rw [hia, hjb]
          exact congrFun (congrFun hTmap _) _
        rw [hlead, blockToeplitzOfHankel_block]
        have hrhs : (blockRevMat (R := MvPolynomial (Fin k) F) k s *
            leftBlockKrylov Ak (sparseProj k s) * Ak ^ (q - k + 1) *
            rightBlockKrylov Ak (sparseProj k s))
            (blockIdxEquiv k s (i, a)) (blockIdxEquiv k s (j, b)) =
            ((sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ * Ak ^ (q - i.1 + j.1) *
              sparseProj (R := MvPolynomial (Fin k) F) k s) a b := by
          have hrev_mul : (blockRevMat (R := MvPolynomial (Fin k) F) k s *
              leftBlockKrylov Ak (sparseProj k s))
              (blockIdxEquiv k s (i, a)) =
              fun x => ((sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ *
                Ak ^ (Fin.rev i).1) a x := by
            funext x
            rw [Matrix.mul_apply, Finset.sum_eq_single (blockIdxEquiv k s (Fin.rev i, a))]
            · have hrev : blockIdxEquiv k s (i, a) =
                  blockRevPerm k s (blockIdxEquiv k s (Fin.rev i, a)) := by
                simp [blockRevPerm, Fin.rev_rev]
              simp only [blockRevMat, Matrix.of_apply, ite_eq_left hrev, one_mul,
                leftBlockKrylov_block]
            · intro w _ hw
              have hne : blockIdxEquiv k s (i, a) ≠ blockRevPerm k s w := by
                intro h; apply hw
                have := congrArg (blockRevPerm k s) h
                rw [blockRevPerm_involutive] at this; simpa [blockRevPerm] using this.symm
              simp only [blockRevMat, Matrix.of_apply, ite_eq_right hne, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hstep2 : (blockRevMat (R := MvPolynomial (Fin k) F) k s *
              leftBlockKrylov Ak (sparseProj k s) * Ak ^ (q - k + 1))
              (blockIdxEquiv k s (i, a)) =
              fun x => ((sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ *
                Ak ^ ((Fin.rev i).1 + (q - k + 1))) a x := by
            funext x
            rw [Matrix.mul_apply, hrev_mul]
            have hp : (sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ *
                Ak ^ ((Fin.rev i).1 + (q - k + 1)) =
                ((sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ * Ak ^ (Fin.rev i).1) *
                  Ak ^ (q - k + 1) := by
              rw [pow_add, Matrix.mul_assoc]
            rw [hp, Matrix.mul_apply]
          rw [Matrix.mul_apply, hstep2]
          have hp2 : (sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ * Ak ^ (q - i.1 + j.1) *
              sparseProj (R := MvPolynomial (Fin k) F) k s =
              ((sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ *
                Ak ^ ((Fin.rev i).1 + (q - k + 1))) *
                (Ak ^ j.1 * sparseProj (R := MvPolynomial (Fin k) F) k s) := by
            have heq : q - i.1 + j.1 = ((Fin.rev i).1 + (q - k + 1)) + j.1 := by
              have hi : i.1 < k := i.2
              simp only [Fin.val_rev]; omega
            rw [heq, pow_add]; simp only [Matrix.mul_assoc]
          rw [hp2, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [rightBlockKrylov, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [hrhs]
        have he_pos : 1 ≤ q - i.1 + j.1 := by have := i.2; omega
        set e := q - i.1 + j.1
        have hmid_mul : ∀ (w : Fin (k * s)),
            ((sparseProj (R := MvPolynomial (Fin k) F) q s)ᵀ *
              (A.map (evalTailZero hk)) ^ e) a ⟨w.1, by omega⟩ =
            ((sparseProj (R := MvPolynomial (Fin k) F) k s)ᵀ * Ak ^ e) a w := by
          intro w
          rw [Matrix.mul_apply, Matrix.mul_apply]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            fun v : Fin (k * s) => (⟨v.1, by omega⟩ : Fin (q * s))))]
          · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hpow e he_pos]
            simp only [dite_eq_left v.2, dite_eq_left w.2, Matrix.transpose_apply]
            rw [sparseProj_prefix hk]
          · intro v _ hvn
            have hvge : ¬ v.1 < k * s := fun hlt =>
              hvn (Finset.mem_image.mpr ⟨⟨v.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [hpow e he_pos, dite_eq_right hvge, mul_zero]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
          fun w : Fin (k * s) =>
            (⟨w.1, by have := Nat.mul_le_mul_right s hk; omega⟩ : Fin (q * s))))]
        · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hmid_mul w, sparseProj_prefix hk]
        · intro w _ hwn
          have hwge : ¬ w.1 < k * s := fun hlt =>
            hwn (Finset.mem_image.mpr ⟨⟨w.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          have h0 : ((sparseProj (R := MvPolynomial (Fin k) F) q s)ᵀ *
              (A.map (evalTailZero hk)) ^ e) a w = 0 := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun v _ => ?_
            rw [hpow e he_pos]
            by_cases hv : v.1 < k * s <;> simp [hv, hwge]
          rw [h0, zero_mul]
      rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow] at heval0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hJ_ne hKl_ne) (pow_ne_zero _ hAk_ne)) hKr_ne
        heval0

/-! ### Good EGGSV conditioning predicate, probability bounds, and Theorem 4.1 -/

/-- Conditioned matrix `Nhat = D(d) * P * N * Q * D(d)` for `N ∈ R^{(q*s) × (q*s)}`. -/
@[expose] def eggsvPreconditioned {R : Type*} [CommRing R] {q s : ℕ}
    (N : Matrix (Fin (q * s)) (Fin (q * s)) R)
    (θ₁ θ₂ : Fin (benesParamCount (q * s)) → R) (d : Fin q → R) :
    Matrix (Fin (q * s)) (Fin (q * s)) R :=
  blockDiagScalar (s := s) d * (benesMat (q * s) θ₁ * N * benesMat (q * s) θ₂) *
    blockDiagScalar (s := s) d

/-- Product expansion of `eggsvPreconditioned`. -/
theorem eggsvPreconditioned_eq {R : Type*} [CommRing R] {q s : ℕ}
    (N : Matrix (Fin (q * s)) (Fin (q * s)) R)
    (θ₁ θ₂ : Fin (benesParamCount (q * s)) → R) (d : Fin q → R) :
    eggsvPreconditioned N θ₁ θ₂ d =
      blockDiagScalar (s := s) d * (benesMat (q * s) θ₁ * N * benesMat (q * s) θ₂) *
        blockDiagScalar (s := s) d := rfl

/-- Good EGGSV conditioning event: every `d_i ≠ 0`, both block-Krylov matrices `K^{(r)}` and
`K^{(\ell)}` are invertible, and the reversed block-Hankel matrix `T = J_q H` is strongly
block-regular (every leading `(k*s) × (k*s)` block is invertible for `k ≤ q`). -/
@[expose] def IsGoodEggsvCond {F : Type*} [Field F] {q s : ℕ}
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F)
    (θ₁ θ₂ : Fin (benesParamCount (q * s)) → F) (d : Fin q → F) : Prop :=
  let Nhat := eggsvPreconditioned N θ₁ θ₂ d
  (∀ i : Fin q, d i ≠ 0) ∧
  IsUnit (rightBlockKrylov Nhat (sparseProj q s)) ∧
  IsUnit (leftBlockKrylov Nhat (sparseProj q s)) ∧
  ∀ (k : ℕ) (hk : k ≤ q),
    IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
      (blockToeplitzOfHankel Nhat (sparseProj q s)))

/-- Consequence of `IsGoodEggsvCond` for a nonsingular `N`: `Nhat` and `H` are invertible and
`Nhat⁻¹ = K^{(r)} H⁻¹ K^{(\ell)}`. -/
theorem eggsv_factorization_of_good {F : Type*} [Field F] {q s : ℕ}
    {N : Matrix (Fin (q * s)) (Fin (q * s)) F} (hN : IsUnit N)
    {θ₁ θ₂ : Fin (benesParamCount (q * s)) → F} {d : Fin q → F}
    (hgood : IsGoodEggsvCond N θ₁ θ₂ d) :
    let Nhat := eggsvPreconditioned N θ₁ θ₂ d
    IsUnit Nhat ∧
    IsUnit (rightBlockKrylov Nhat (sparseProj q s)) ∧
    IsUnit (leftBlockKrylov Nhat (sparseProj q s)) ∧
    IsUnit (blockHankel Nhat (sparseProj q s)) ∧
    Nhat⁻¹ = rightBlockKrylov Nhat (sparseProj q s) *
      (blockHankel Nhat (sparseProj q s))⁻¹ * leftBlockKrylov Nhat (sparseProj q s) := by
  rcases hgood with ⟨hd, hKr, hKl, _⟩
  have hD : IsUnit (blockDiagScalar (s := s) d) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_blockDiagScalar, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero s (hd i)
  have hNhat : IsUnit (eggsvPreconditioned N θ₁ θ₂ d) :=
    ((hD.mul (((isUnit_benesMat _ θ₁).mul hN).mul (isUnit_benesMat _ θ₂))).mul hD)
  obtain ⟨hH, hfac⟩ := eggsv_inverse_factorization _ (sparseProj q s) hNhat hKr hKl
  exact ⟨hNhat, hKr, hKl, hH, hfac⟩

private theorem totalDegree_blockDiag_mul_pow_le {F : Type} [Field F] {q s : ℕ}
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) :
    let A : Matrix (Fin (q * s)) (Fin (q * s)) (MvPolynomial (Fin q) F) :=
      blockDiagScalar (s := s) MvPolynomial.X * M.map MvPolynomial.C *
        blockDiagScalar (s := s) MvPolynomial.X
    ∀ (p : ℕ) (r c : Fin (q * s)), ((A ^ p) r c).totalDegree ≤ 2 * p := by
  intro A p
  have h1 : ∀ r c : Fin (q * s), (A r c).totalDegree ≤ 2 := by
    intro r c
    have hA : A r c = MvPolynomial.X ((blockIdxEquiv q s).symm r).1 * MvPolynomial.C (M r c) *
        MvPolynomial.X ((blockIdxEquiv q s).symm c).1 := by
      simp [A, blockDiagScalar, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hA]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      (le_of_eq (MvPolynomial.totalDegree_X _))
    simp [MvPolynomial.totalDegree_X]
  induction p with
  | zero =>
      intro r c
      simp [Matrix.one_apply]; split_ifs <;> simp
  | succ p ih =>
      intro r c
      rw [pow_succ, Matrix.mul_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have := add_le_add (ih r w) (h1 w c); omega)

private theorem failProb_poly_eval_ne_zero {F : Type} [Field F] [Fintype F] {k d : ℕ}
    (P : MvPolynomial (Fin k) F) (hP : P ≠ 0) (hd : P.totalDegree ≤ d) :
    failProb (fun x : Fin k → F => MvPolynomial.eval x P ≠ 0) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hP hd
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have htot : Fintype.card (Fin k → F) = Fintype.card F ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have htot_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos hqpos _
  rw [failProb_eq_card_div, htot]
  have hfilt : (Finset.univ.filter fun x : Fin k → F => ¬ MvPolynomial.eval x P ≠ 0) =
      Finset.univ.filter fun x : Fin k → F => MvPolynomial.eval x P = 0 := by
    ext x; simp
  rw [hfilt]
  push_cast
  rw [div_le_div_iff₀ htot_pos hqpos]
  exact_mod_cast hsz

/-- Conditional failure probability over uniform `d : Fin q → F` given
`LeadingBlockMinorsNonzero M`: at most `(q + 4 * q^2 * s + 2 * q^2 * (q + 1) * s) / |F|`. -/
theorem eggsv_diag_failProb_le {F : Type} [Field F] [Fintype F] {q s : ℕ}
    (M : Matrix (Fin (q * s)) (Fin (q * s)) F) (hM : LeadingBlockMinorsNonzero M) :
    failProb (fun d : Fin q → F =>
        let A := blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d
        (∀ i : Fin q, d i ≠ 0) ∧
        IsUnit (rightBlockKrylov A (sparseProj q s)) ∧
        IsUnit (leftBlockKrylov A (sparseProj q s)) ∧
        ∀ (k : ℕ) (hk : k ≤ q),
          IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
            (blockToeplitzOfHankel A (sparseProj q s)))) ≤
      ((q + 4 * q * q * s + 2 * q * q * (q + 1) * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  let Ap : Matrix (Fin (q * s)) (Fin (q * s)) (MvPolynomial (Fin q) F) :=
    blockDiagScalar (s := s) MvPolynomial.X * M.map MvPolynomial.C *
      blockDiagScalar (s := s) MvPolynomial.X
  have hAp_eval : ∀ d : Fin q → F,
      Ap.map (MvPolynomial.eval d) =
        blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d := by
    intro d
    simp only [Ap, Matrix.map_mul, blockDiagScalar_map]
    congr 1
    · congr 1
      · congr 1; funext i; simp
      · ext r c; simp
    · congr 1; funext i; simp
  have hpow_deg := totalDegree_blockDiag_mul_pow_le M
  -- 1. `∀ i, d i ≠ 0`: failure prob `≤ q / |F|`
  have hfp_d : failProb (fun d : Fin q → F => ∀ i : Fin q, d i ≠ 0) ≤
      (q : ℝ) / (Fintype.card F : ℝ) := by
    let Pd : MvPolynomial (Fin q) F := ∏ i : Fin q, MvPolynomial.X i
    have hPd_ne : Pd ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
    have hPd_deg : Pd.totalDegree ≤ q := by
      have hprod : ∀ (S : Finset (Fin q)),
          (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin q) F)).totalDegree ≤ S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S' ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_X]
            omega
      simpa [Pd] using hprod Finset.univ
    have hmono : failProb (fun d : Fin q → F => ∀ i : Fin q, d i ≠ 0) ≤
        failProb (fun d : Fin q → F => MvPolynomial.eval d Pd ≠ 0) := by
      apply failProb_mono
      intro d hne i
      have h1 : MvPolynomial.eval d Pd = ∏ j : Fin q, d j := by simp [Pd]
      rw [h1] at hne
      exact Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
    exact hmono.trans (failProb_poly_eval_ne_zero Pd hPd_ne hPd_deg)
  -- 2. `IsUnit K^{(r)}`: degree `≤ 2 * q * q * s`
  have hfp_Kr : failProb (fun d : Fin q → F =>
      IsUnit (rightBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
        (sparseProj q s))) ≤
      ((2 * q * q * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    let PKr : MvPolynomial (Fin q) F := (rightBlockKrylov Ap (sparseProj q s)).det
    have hne : PKr ≠ 0 := det_rightBlockKrylov_poly_ne_zero M hM
    have hdeg : PKr.totalDegree ≤ 2 * q * q * s := by
      have hent : ∀ r c : Fin (q * s), (rightBlockKrylov Ap (sparseProj q s) r c).totalDegree ≤
          2 * q := by
        intro r c
        simp only [rightBlockKrylov, Matrix.of_apply, Matrix.mul_apply]
        refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hsp : (sparseProj (R := MvPolynomial (Fin q) F) q s w
            ((blockIdxEquiv q s).symm c).2).totalDegree ≤ 0 := by
          simp only [sparseProj, Matrix.of_apply]; split_ifs <;> simp
        have hp1 : ((Ap ^ ((blockIdxEquiv q s).symm c).1.1) r w).totalDegree ≤
            2 * ((blockIdxEquiv q s).symm c).1.1 :=
          hpow_deg ((blockIdxEquiv q s).symm c).1.1 r w
        have hlt : ((blockIdxEquiv q s).symm c).1.1 < q := ((blockIdxEquiv q s).symm c).1.2
        omega
      have hd := MvPolynomial.totalDegree_det_le _ (2 * q) hent
      simp only [Fintype.card_fin] at hd
      calc PKr.totalDegree ≤ q * s * (2 * q) := hd
        _ = 2 * q * q * s := by ring
    have hmono : failProb (fun d : Fin q → F =>
        IsUnit (rightBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
          (sparseProj q s))) ≤
        failProb (fun d : Fin q → F => MvPolynomial.eval d PKr ≠ 0) := by
      apply failProb_mono
      intro d hne'
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hev : MvPolynomial.eval d PKr =
          (rightBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
            (sparseProj q s)).det := by
        rw [show MvPolynomial.eval d PKr =
            ((rightBlockKrylov Ap (sparseProj q s)).map (MvPolynomial.eval d)).det from
          RingHom.map_det _ _]
        rw [rightBlockKrylov_map, sparseProj_map, hAp_eval]
      rwa [← hev]
    exact hmono.trans (failProb_poly_eval_ne_zero PKr hne hdeg)
  -- 3. `IsUnit K^{(\ell)}`: degree `≤ 2 * q * q * s`
  have hfp_Kl : failProb (fun d : Fin q → F =>
      IsUnit (leftBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
        (sparseProj q s))) ≤
      ((2 * q * q * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    let PKl : MvPolynomial (Fin q) F := (leftBlockKrylov Ap (sparseProj q s)).det
    have hne : PKl ≠ 0 := det_leftBlockKrylov_poly_ne_zero M hM
    have hdeg : PKl.totalDegree ≤ 2 * q * q * s := by
      have hent : ∀ r c : Fin (q * s), (leftBlockKrylov Ap (sparseProj q s) r c).totalDegree ≤
          2 * q := by
        intro r c
        obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv q s).surjective r
        rw [leftBlockKrylov_block, Matrix.mul_apply]
        refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hsp : ((sparseProj (R := MvPolynomial (Fin q) F) q s)ᵀ a w).totalDegree ≤ 0 := by
          simp only [Matrix.transpose_apply, sparseProj, Matrix.of_apply]; split_ifs <;> simp
        have hp1 : ((Ap ^ i.1) w c).totalDegree ≤ 2 * i.1 := hpow_deg i.1 w c
        have hlt : i.1 < q := i.2
        omega
      have hd := MvPolynomial.totalDegree_det_le _ (2 * q) hent
      simp only [Fintype.card_fin] at hd
      calc PKl.totalDegree ≤ q * s * (2 * q) := hd
        _ = 2 * q * q * s := by ring
    have hmono : failProb (fun d : Fin q → F =>
        IsUnit (leftBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
          (sparseProj q s))) ≤
        failProb (fun d : Fin q → F => MvPolynomial.eval d PKl ≠ 0) := by
      apply failProb_mono
      intro d hne'
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hev : MvPolynomial.eval d PKl =
          (leftBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
            (sparseProj q s)).det := by
        rw [show MvPolynomial.eval d PKl =
            ((leftBlockKrylov Ap (sparseProj q s)).map (MvPolynomial.eval d)).det from
          RingHom.map_det _ _]
        rw [leftBlockKrylov_map, sparseProj_map, hAp_eval]
      rwa [← hev]
    exact hmono.trans (failProb_poly_eval_ne_zero PKl hne hdeg)
  -- 4. Strong block regularity of `T = J_q H`: union over `k = 1..q` of `4 * k * q * s / |F|`
  have hfp_T : failProb (fun d : Fin q → F =>
      ∀ (k : ℕ) (hk : k ≤ q),
        IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
            (sparseProj q s)))) ≤
      ((2 * q * q * (q + 1) * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hmono : failProb (fun d : Fin q → F =>
        ∀ (k : ℕ) (hk : k ≤ q),
          IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
            (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
              (sparseProj q s)))) ≤
        failProb (fun d : Fin q → F =>
          ∀ r ∈ (Finset.univ : Finset (Fin q)),
            IsUnit (leadingBlock ((r.1 + 1) * s) (Nat.mul_le_mul_right s (by omega))
              (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
                (sparseProj q s)))) := by
      apply failProb_mono
      intro d hall k hk
      cases k with
      | zero => rw [Matrix.isUnit_iff_isUnit_det]; simp
      | succ k' => exact hall ⟨k', by omega⟩ (Finset.mem_univ _)
    refine hmono.trans ((failProb_forall_le Finset.univ _).trans ?_)
    have heach : ∀ r : Fin q,
        failProb (fun d : Fin q → F =>
          IsUnit (leadingBlock ((r.1 + 1) * s) (Nat.mul_le_mul_right s (by omega))
            (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
              (sparseProj q s)))) ≤
          ((4 * (r.1 + 1) * q * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      intro r
      let k := r.1 + 1
      have hk : k ≤ q := by omega
      let PT : MvPolynomial (Fin q) F :=
        (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel Ap (sparseProj q s))).det
      have hne : PT ≠ 0 := det_leadingBlock_blockToeplitz_poly_ne_zero M hM hk
      have hdeg : PT.totalDegree ≤ 4 * k * q * s := by
        have hent : ∀ u v : Fin (k * s),
            (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
              (blockToeplitzOfHankel Ap (sparseProj q s)) u v).totalDegree ≤ 4 * q := by
          intro u v
          obtain ⟨⟨i, a⟩, rfl⟩ := (blockIdxEquiv k s).surjective u
          obtain ⟨⟨j, b⟩, rfl⟩ := (blockIdxEquiv k s).surjective v
          have hks : k * s ≤ q * s := Nat.mul_le_mul_right s hk
          have hent_eq : leadingBlock (k * s) hks
              (blockToeplitzOfHankel Ap (sparseProj q s))
              (blockIdxEquiv k s (i, a)) (blockIdxEquiv k s (j, b)) =
              ((sparseProj (R := MvPolynomial (Fin q) F) q s)ᵀ * Ap ^ (q - i.1 + j.1) *
                sparseProj (R := MvPolynomial (Fin q) F) q s) a b := by
            rw [leadingBlock_apply]
            have hia : (⟨(blockIdxEquiv k s (i, a)).1,
                lt_of_lt_of_le (blockIdxEquiv k s (i, a)).2 hks⟩ : Fin (q * s)) =
                blockIdxEquiv q s (⟨i.1, by omega⟩, a) := Fin.ext (by simp)
            have hjb : (⟨(blockIdxEquiv k s (j, b)).1,
                lt_of_lt_of_le (blockIdxEquiv k s (j, b)).2 hks⟩ : Fin (q * s)) =
                blockIdxEquiv q s (⟨j.1, by omega⟩, b) := Fin.ext (by simp)
            rw [hia, hjb]
            exact blockToeplitzOfHankel_block Ap (sparseProj q s)
              ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ a b
          rw [hent_eq, Matrix.mul_apply]
          refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hsp2 : (sparseProj (R := MvPolynomial (Fin q) F) q s w b).totalDegree ≤ 0 := by
            simp only [sparseProj, Matrix.of_apply]; split_ifs <;> simp
          rw [Matrix.mul_apply]
          have h1 : (∑ z : Fin (q * s), (sparseProj (R := MvPolynomial (Fin q) F) q s)ᵀ a z *
              (Ap ^ (q - i.1 + j.1)) z w).totalDegree ≤ 4 * q := by
            refine MvPolynomial.totalDegree_finsetSum_le fun z _ => ?_
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hsp1 : ((sparseProj (R := MvPolynomial (Fin q) F) q s)ᵀ a z).totalDegree ≤ 0 := by
              simp only [Matrix.transpose_apply, sparseProj, Matrix.of_apply]; split_ifs <;> simp
            have hp1 : ((Ap ^ (q - i.1 + j.1)) z w).totalDegree ≤ 2 * (q - i.1 + j.1) :=
              hpow_deg (q - i.1 + j.1) z w
            have hjlt : j.1 < q := by omega
            omega
          omega
        have hd := MvPolynomial.totalDegree_det_le _ (4 * q) hent
        simp only [Fintype.card_fin] at hd
        calc PT.totalDegree ≤ k * s * (4 * q) := hd
          _ = 4 * k * q * s := by ring
      have hmono' : failProb (fun d : Fin q → F =>
          IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
            (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
              (sparseProj q s)))) ≤
          failProb (fun d : Fin q → F => MvPolynomial.eval d PT ≠ 0) := by
        apply failProb_mono
        intro d hne'
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        have hev : MvPolynomial.eval d PT =
            (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
              (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
                (sparseProj q s))).det := by
          rw [show MvPolynomial.eval d PT =
              ((leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
                (blockToeplitzOfHankel Ap (sparseProj q s))).map (MvPolynomial.eval d)).det from
            RingHom.map_det _ _]
          rw [leadingBlock_map]
          have hTmap : (blockToeplitzOfHankel Ap (sparseProj q s)).map (MvPolynomial.eval d) =
              blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
                (sparseProj q s) := by
            simp only [blockToeplitzOfHankel, blockHankel, Matrix.map_mul, blockRevMat_map,
              leftBlockKrylov_map, rightBlockKrylov_map, sparseProj_map, hAp_eval]
          rw [hTmap]
        rwa [← hev]
      exact hmono'.trans (failProb_poly_eval_ne_zero PT hne hdeg)
    calc ∑ r : Fin q, failProb (fun d : Fin q → F =>
          IsUnit (leadingBlock ((r.1 + 1) * s) (Nat.mul_le_mul_right s (by omega))
            (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
              (sparseProj q s))))
        ≤ ∑ r : Fin q, ((4 * (r.1 + 1) * q * s : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
          Finset.sum_le_sum fun r _ => heach r
      _ = (∑ r : Fin q, ((r.1 + 1 : ℕ) : ℝ)) *
            (4 * (q : ℝ) * (s : ℝ) / (Fintype.card F : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          push_cast; ring
      _ = ((2 * q * q * (q + 1) * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
          have hsum_all : ∀ m : ℕ, (∑ r : Fin m, (r.1 + 1)) * 2 = m * (m + 1) := by
            intro m
            induction m with
            | zero => simp
            | succ m' ihm =>
                rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
          have hsumR : (∑ r : Fin q, ((r.1 + 1 : ℕ) : ℝ)) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
            have hcast : (∑ r : Fin q, ((r.1 + 1 : ℕ) : ℝ)) * 2 = (q : ℝ) * ((q : ℝ) + 1) := by
              exact_mod_cast hsum_all q
            linarith
          rw [hsumR]; push_cast; ring
  -- Combine the 4 union bounds!
  have hcomb := failProb_and_le (P := fun d : Fin q → F => ∀ i : Fin q, d i ≠ 0)
    (Q := fun d : Fin q → F =>
      let A := blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d
      IsUnit (rightBlockKrylov A (sparseProj q s)) ∧
      IsUnit (leftBlockKrylov A (sparseProj q s)) ∧
      ∀ (k : ℕ) (hk : k ≤ q),
        IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel A (sparseProj q s))))
  have hcomb2 := failProb_and_le
    (P := fun d : Fin q → F =>
      IsUnit (rightBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
        (sparseProj q s)))
    (Q := fun d : Fin q → F =>
      let A := blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d
      IsUnit (leftBlockKrylov A (sparseProj q s)) ∧
      ∀ (k : ℕ) (hk : k ≤ q),
        IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel A (sparseProj q s))))
  have hcomb3 := failProb_and_le
    (P := fun d : Fin q → F =>
      IsUnit (leftBlockKrylov (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
        (sparseProj q s)))
    (Q := fun d : Fin q → F =>
      ∀ (k : ℕ) (hk : k ≤ q),
        IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
          (blockToeplitzOfHankel (blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d)
            (sparseProj q s))))
  have htot : ((q : ℝ) + ((2 * q * q * s : ℕ) : ℝ) + ((2 * q * q * s : ℕ) : ℝ) +
      ((2 * q * q * (q + 1) * s : ℕ) : ℝ)) / (Fintype.card F : ℝ) =
      ((q + 4 * q * q * s + 2 * q * q * (q + 1) * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    push_cast; ring
  have hsum_le : failProb (fun d : Fin q → F =>
        let A := blockDiagScalar (s := s) d * M * blockDiagScalar (s := s) d
        (∀ i : Fin q, d i ≠ 0) ∧
        IsUnit (rightBlockKrylov A (sparseProj q s)) ∧
        IsUnit (leftBlockKrylov A (sparseProj q s)) ∧
        ∀ (k : ℕ) (hk : k ≤ q),
          IsUnit (leadingBlock (k * s) (Nat.mul_le_mul_right s hk)
            (blockToeplitzOfHankel A (sparseProj q s)))) ≤
      (q : ℝ) / (Fintype.card F : ℝ) +
        ((2 * q * q * s : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        ((2 * q * q * s : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        ((2 * q * q * (q + 1) * s : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    linarith
  refine hsum_le.trans (le_of_eq ?_)
  rw [← htot]; ring

/-- Numerator constant for the combined EGGSV conditioning failure probability bound. -/
@[expose] def eggsvFailNum (q s : ℕ) : ℕ :=
  6 * (q * s) * (q * s + 1) * Nat.clog 2 (q * s) +
    q + 4 * q * q * s + 2 * q * q * (q + 1) * s

/-- Monotonicity of `eggsvFailNum` in both `q` and `s`. -/
theorem eggsvFailNum_mono {q₁ q₂ s₁ s₂ : ℕ} (hq : q₁ ≤ q₂) (hs : s₁ ≤ s₂) :
    eggsvFailNum q₁ s₁ ≤ eggsvFailNum q₂ s₂ := by
  have hm := Nat.mul_le_mul hq hs
  have hlog := Nat.clog_mono_right 2 hm
  unfold eggsvFailNum; gcongr

/-- Combined failure probability bound over uniform `(θ₁, θ₂, d)` for any nonsingular
`N ∈ F^{(q*s) × (q*s)}`: `failProb (IsGoodEggsvCond N) ≤ eggsvFailNum q s / |F|`. -/
theorem eggsv_block_projections_failProb_le {F : Type} [Field F] [Fintype F] {q s : ℕ}
    (N : Matrix (Fin (q * s)) (Fin (q * s)) F) (hN : IsUnit N) :
    failProb (fun ω : ((Fin (benesParamCount (q * s)) → F) ×
        (Fin (benesParamCount (q * s)) → F)) × (Fin q → F) =>
        IsGoodEggsvCond N ω.1.1 ω.1.2 ω.2) ≤
      (eggsvFailNum q s : ℝ) / (Fintype.card F : ℝ) := by
  classical
  -- Step 1: full rank of `N`
  have hrank : N.rank = q * s := by
    have hinj : Function.Injective N.mulVecLin := by
      intro x y hxy
      have h1 : N⁻¹ *ᵥ (N *ᵥ x) = N⁻¹ *ᵥ (N *ᵥ y) := congrArg (N⁻¹.mulVec) hxy
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hN),
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    have hfr := LinearMap.finrank_range_of_inj hinj
    simpa [Matrix.rank, Module.finrank_fin_fun] using hfr
  let Ω₁ := (Fin (benesParamCount (q * s)) → F) × (Fin (benesParamCount (q * s)) → F)
  let Ω₂ := Fin q → F
  let GoodB : Ω₁ → Prop := fun θ =>
    LeadingBlockMinorsNonzero (benesMat (q * s) θ.1 * N * benesMat (q * s) θ.2)
  have hfpB : failProb GoodB ≤
      ((6 * (q * s) * (q * s + 1) * Nat.clog 2 (q * s) : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    have hgrp := generic_rank_profile_benes_failProb_le N (le_of_eq hrank.symm)
    have hmono : failProb GoodB ≤
        failProb (fun θ : Ω₁ => ∀ (r : ℕ) (hr : r ≤ q * s),
          (leadingBlock r (hr.trans ((le_of_eq hrank.symm).trans (rank_le_dim N)))
            (benesMat (q * s) θ.1 * N * benesMat (q * s) θ.2)).det ≠ 0) := by
      apply failProb_mono
      intro θ hall k hk
      exact hall (k * s) (Nat.mul_le_mul_right s hk)
    refine hmono.trans (hgrp.trans (le_of_eq ?_))
    push_cast; ring
  -- Step 2: law of total probability over `Ω₁ × Ω₂`
  let η₂ : ℝ := ((q + 4 * q * q * s + 2 * q * q * (q + 1) * s : ℕ) : ℝ) / (Fintype.card F : ℝ)
  have hcond : ∀ θ : Ω₁, GoodB θ →
      failProb (fun d : Ω₂ => IsGoodEggsvCond N θ.1 θ.2 d) ≤ η₂ := fun θ hθ =>
    eggsv_diag_failProb_le (benesMat (q * s) θ.1 * N * benesMat (q * s) θ.2) hθ
  have hcard1_pos : (0 : ℝ) < (Fintype.card Ω₁ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω₁)
  have hcard2_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ω₂)
  rw [failProb_eq_card_div]
  have hcard_split : ((Finset.univ.filter fun ω : Ω₁ × Ω₂ =>
      ¬ IsGoodEggsvCond N ω.1.1 ω.1.2 ω.2).card : ℝ) ≤
      ∑ θ : Ω₁, (if GoodB θ then
        ((Finset.univ.filter fun d : Ω₂ => ¬ IsGoodEggsvCond N θ.1 θ.2 d).card : ℝ)
      else (Fintype.card Ω₂ : ℝ)) := by
    have hsum_nat : (Finset.univ.filter fun ω : Ω₁ × Ω₂ =>
        ¬ IsGoodEggsvCond N ω.1.1 ω.1.2 ω.2).card =
        ∑ θ : Ω₁, (Finset.univ.filter fun d : Ω₂ => ¬ IsGoodEggsvCond N θ.1 θ.2 d).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ω _ => ⟨ω.1, ω.2⟩) ?_ ?_ ?_
      · intro ω hω; simp_all
      · intro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hab
        simp only [Sigma.mk.inj_iff] at hab
        rcases hab with ⟨rfl, h2⟩; cases eq_of_heq h2; rfl
      · intro x hx; exact ⟨(x.1, x.2), by simp_all, rfl⟩
    rw [hsum_nat, Nat.cast_sum]
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases hG : GoodB θ
    · simp [hG]
    · simp only [ite_eq_right hG]
      exact_mod_cast Finset.card_filter_le Finset.univ _
  have hsum_bound : (∑ θ : Ω₁, (if GoodB θ then
        ((Finset.univ.filter fun d : Ω₂ => ¬ IsGoodEggsvCond N θ.1 θ.2 d).card : ℝ)
      else (Fintype.card Ω₂ : ℝ))) ≤
      (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) * (failProb GoodB + η₂) := by
    have hstep1 : ∀ θ : Ω₁, (if GoodB θ then
          ((Finset.univ.filter fun d : Ω₂ => ¬ IsGoodEggsvCond N θ.1 θ.2 d).card : ℝ)
        else (Fintype.card Ω₂ : ℝ)) ≤
        (if ¬ GoodB θ then (Fintype.card Ω₂ : ℝ) else 0) + (Fintype.card Ω₂ : ℝ) * η₂ := by
      intro θ
      by_cases hG : GoodB θ
      · have hnot : ¬ (¬ GoodB θ) := not_not.mpr hG
        simp only [ite_eq_left hG, ite_eq_right hnot, zero_add]
        have hc := hcond θ hG
        rw [failProb_eq_card_div, div_le_iff₀ hcard2_pos] at hc
        linarith
      · simp only [ite_eq_right hG, ite_eq_left hG]
        have hη0 : 0 ≤ η₂ := by positivity
        nlinarith
    refine (Finset.sum_le_sum fun θ _ => hstep1 θ).trans ?_
    rw [Finset.sum_add_distrib]
    have hpart1 : (∑ θ : Ω₁, if ¬ GoodB θ then (Fintype.card Ω₂ : ℝ) else 0) =
        (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) * failProb GoodB := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, failProb_eq_card_div]
      field_simp [hcard1_pos.ne']
    have hpart2 : (∑ _θ : Ω₁, (Fintype.card Ω₂ : ℝ) * η₂) =
        (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) * η₂ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hpart1, hpart2, mul_add]
  rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hcard1_pos hcard2_pos)]
  calc ((Finset.univ.filter fun ω : Ω₁ × Ω₂ => ¬ IsGoodEggsvCond N ω.1.1 ω.1.2 ω.2).card : ℝ)
      ≤ (Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ) * (failProb GoodB + η₂) :=
        hcard_split.trans hsum_bound
    _ ≤ (eggsvFailNum q s : ℝ) / (Fintype.card F : ℝ) *
          ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) := by
        have hle : failProb GoodB + η₂ ≤ (eggsvFailNum q s : ℝ) / (Fintype.card F : ℝ) := by
          have heq : ((6 * (q * s) * (q * s + 1) * Nat.clog 2 (q * s) : ℕ) : ℝ) /
              (Fintype.card F : ℝ) + η₂ =
              (eggsvFailNum q s : ℝ) / (Fintype.card F : ℝ) := by
            simp only [η₂, eggsvFailNum]; push_cast; ring
          linarith
        nlinarith [mul_pos hcard1_pos hcard2_pos]

/-- **Theorem 4.1 (`thm:eggsv-projections`, `main.tex:562-601`)**:
Let `N ∈ (ZMod p)^{m × m}` be nonsingular with `m = q * s`, and let `ε > 0`. Over an explicit
extension field `F = ResField p f` of degree `d = O(log m + log(1/ε))`, sampling uniform fast
Beneš conditioners `(P, Q)` and block-diagonal scaling `D(d)` produces
`Nhat = D(d) * P * N_ext * Q * D(d)` satisfying simultaneously with failure probability `≤ ε`:
- (i) `K^{(r)} = [u, Nhat u, ..., Nhat^{q-1} u]` and `K^{(\ell)} = [uᵀ; ...; uᵀ Nhat^{q-1}]` are
  nonsingular;
- (ii) `H = K^{(\ell)} Nhat K^{(r)}` is nonsingular with `s × s` Hankel blocks `uᵀ Nhat^{i+j+1} u`,
  and `T = J_q H` is strongly block-regular;
- (iii) `Nhat⁻¹ = K^{(r)} H⁻¹ K^{(\ell)}`;
- and every conditioner and sparse projection applies to `m × s` blocks in near-linear time. -/
theorem eggsv_block_projections {p q s : ℕ} [Fact p.Prime]
    (N : Matrix (Fin (q * s)) (Fin (q * s)) (ZMod p)) (hN : IsUnit N) {ε : ℝ} (hε : 0 < ε) :
    let d := Nat.log p (Nat.ceil (((eggsvFailNum q s : ℝ) + 1) / ε)) + 1
    ∃ (f : Polynomial ℤ) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))),
      f.natDegree = d ∧
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      have : Finite (ResField p f) := finite_resField p f hf
      let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
      let Next : Matrix (Fin (q * s)) (Fin (q * s)) (ResField p f) := N.map (AdjoinRoot.of _)
      failProb (fun ω : ((Fin (benesParamCount (q * s)) → ResField p f) ×
          (Fin (benesParamCount (q * s)) → ResField p f)) × (Fin q → ResField p f) =>
          IsGoodEggsvCond Next ω.1.1 ω.1.2 ω.2) ≤ ε ∧
      (∀ ω : ((Fin (benesParamCount (q * s)) → ResField p f) ×
          (Fin (benesParamCount (q * s)) → ResField p f)) × (Fin q → ResField p f),
        IsGoodEggsvCond Next ω.1.1 ω.1.2 ω.2 →
        let Nhat := eggsvPreconditioned Next ω.1.1 ω.1.2 ω.2
        IsUnit Nhat ∧
        IsUnit (rightBlockKrylov Nhat (sparseProj q s)) ∧
        IsUnit (leftBlockKrylov Nhat (sparseProj q s)) ∧
        IsUnit (blockHankel Nhat (sparseProj q s)) ∧
        Nhat⁻¹ = rightBlockKrylov Nhat (sparseProj q s) *
          (blockHankel Nhat (sparseProj q s))⁻¹ * leftBlockKrylov Nhat (sparseProj q s)) ∧
      (∀ (θ : Fin (benesParamCount (q * s)) → ResField p f)
        (X : Matrix (Fin (q * s)) (Fin s) (ResField p f)),
        (applyBenesBlockM (q * s) θ X).eval fieldOpOracle = benesMat (q * s) θ * X ∧
        (applyBenesBlockM (q * s) θ X).countQueries fieldOpOracle ≤
          6 * (q * s) * s * Nat.clog 2 (q * s)) ∧
      (∀ (X : Matrix (Fin (q * s)) (Fin s) (ResField p f)),
        (applySparseProjTBlockM X).eval fieldOpOracle = (sparseProj q s)ᵀ * X ∧
        (applySparseProjTBlockM X).countQueries fieldOpOracle ≤ q * s * s) := by
  intro d
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨f, hf, hdeg, hirr⟩ := exists_monic_irreducible_mod_p p d hd
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  set Next : Matrix (Fin (q * s)) (Fin (q * s)) (ResField p f) := N.map (AdjoinRoot.of _)
  have hNext : IsUnit Next := by
    rw [Matrix.isUnit_iff_isUnit_det] at hN ⊢
    rw [show Next.det = (AdjoinRoot.of _) N.det from (RingHom.map_det _ N).symm]
    exact hN.map _
  refine ⟨f, hf, hirr, hdeg, ?_,
    fun ω hgood => eggsv_factorization_of_good hNext hgood,
    fun θ X => ⟨eval_applyBenesBlockM (q * s) θ X, countQueries_applyBenesBlockM_le (q * s) θ X⟩,
    fun X => ⟨eval_applySparseProjTBlockM X, countQueries_applySparseProjTBlockM_le X⟩⟩
  refine (eggsv_block_projections_failProb_le Next hNext).trans ?_
  have hcard : Fintype.card (ResField p f) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, ← hdeg]
    exact GaloisRing.natCard_adjoinRoot hf
  rw [hcard]
  have hpow_gt : (((eggsvFailNum q s : ℝ) + 1) / ε) ≤ (p ^ d : ℝ) := by
    have h1 : Nat.ceil (((eggsvFailNum q s : ℝ) + 1) / ε) < p ^ d :=
      Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
  have hpow_pos : (0 : ℝ) < ((p ^ d : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Fact.out : p.Prime).pos d
  rw [div_le_iff₀ hpow_pos]
  have hpow_gt' : ((eggsvFailNum q s : ℝ) + 1) ≤ ε * ((p ^ d : ℕ) : ℝ) := by
    have := (div_le_iff₀ hε).mp hpow_gt
    simpa [mul_comm, Nat.cast_pow] using this
  linarith

end Papers.arxiv_2607_05800
