module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17553.Defs
import Mathlib.Analysis.PSeries

/-!
# Limit-Circle Boson Polynomial, Deficiency State, and Generator Pairings

This module constructs an explicit limit-circle symmetric boson polynomial
$S_7 = i\bigl(a^\dagger (a a^\dagger)^7 - (a a^\dagger)^7 a\bigr)$ satisfying **H1–H2**,
a normalizable deficiency vector $\psi \in X$ with $O((n+1)^{-3})$ coefficient decay satisfying
$\langle \psi, S_7 u \rangle = i \langle \psi, u \rangle$ for all $u \in X_\infty$, and the
rank-one Hermitian Hilbert–Schmidt state $\sigma = |\psi\rangle\langle\psi| \in \mathrm{HS}$
together with its exact pairings against the Liouvillian `liouvillianOnCore` and symmetric
dissipator `symmetricDissipator`.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_17553

noncomputable section

open scoped InnerProductSpace ENNReal

universe u

/-! ### Limit-circle symmetric boson polynomial $S_7$ and pumping $A^e$ -/

/-- Boson polynomial $a a^\dagger$ acting diagonally on basis kets with eigenvalue $n + 1$. -/
def limitCircleJumpPoly : BosonPoly :=
  bpAnnihil * bpCreate

/-- Definitional unfolding of `limitCircleJumpPoly`. -/
theorem limitCircleJumpPoly_def : limitCircleJumpPoly = bpAnnihil * bpCreate := by rfl

/-- `limitCircleJumpPoly` is formally self-adjoint. -/
@[simp, grind =] theorem bosonPolyStar_limitCircleJumpPoly :
    bosonPolyStar limitCircleJumpPoly = limitCircleJumpPoly := by
  rw [limitCircleJumpPoly_def, bosonPolyStar_mul, bosonPolyStar_bpCreate, bosonPolyStar_bpAnnihil]

private lemma bosonPolyStar_pow (P : BosonPoly) (k : ℕ) :
    bosonPolyStar (P ^ k) = (bosonPolyStar P) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, bosonPolyStar_mul, ih, ← pow_succ']

/-- Symmetric limit-circle boson polynomial
$S_7 = i(a^\dagger (a a^\dagger)^7 - (a a^\dagger)^7 a)$. -/
def limitCirclePoly : BosonPoly :=
  Complex.I • (bpCreate * limitCircleJumpPoly ^ 7 - limitCircleJumpPoly ^ 7 * bpAnnihil)

/-- Definitional unfolding of `limitCirclePoly`. -/
theorem limitCirclePoly_def : limitCirclePoly =
    Complex.I • (bpCreate * limitCircleJumpPoly ^ 7 - limitCircleJumpPoly ^ 7 * bpAnnihil) := by
  rfl

/-- `limitCirclePoly` is formally self-adjoint. -/
@[simp, grind =] theorem bosonPolyStar_limitCirclePoly :
    bosonPolyStar limitCirclePoly = limitCirclePoly := by
  rw [limitCirclePoly_def, bosonPolyStar_smul, bosonPolyStar_sub, bosonPolyStar_mul,
    bosonPolyStar_mul, bosonPolyStar_pow, bosonPolyStar_limitCircleJumpPoly,
    bosonPolyStar_bpCreate, bosonPolyStar_bpAnnihil, RCLike.star_def, Complex.conj_I,
    neg_smul, smul_sub, smul_sub, neg_sub]

/-- Jacobi weight $w_n = (n + 1)^7 \sqrt{n + 1}$ appearing in $S_7$. -/
def limitCircleWeight (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ 7) * Real.sqrt (n + 1 : ℝ)

/-- Definitional unfolding of `limitCircleWeight`. -/
theorem limitCircleWeight_def (n : ℕ) :
    limitCircleWeight n = ((n + 1 : ℝ) ^ 7) * Real.sqrt (n + 1 : ℝ) := by rfl

/-- The initial Jacobi weight is `1`. -/
@[simp, grind =] theorem limitCircleWeight_zero : limitCircleWeight 0 = 1 := by
  simp [limitCircleWeight_def]

/-- Every Jacobi weight `limitCircleWeight n` is strictly positive. -/
theorem limitCircleWeight_pos (n : ℕ) : 0 < limitCircleWeight n := by
  rw [limitCircleWeight_def]
  positivity

/-- Limit-circle pumping polynomial `A^e` canceling $H_0$ and the spin-flip term for $p = 1$. -/
def limitCirclePumpingPoly (M ωc ωa : ℝ) : BosonPoly :=
  (M : ℂ) • limitCirclePoly - freeHamiltonianPoly ωc ωa -
    (bpAnnihil + bpCreate) * bpMat pauliSigma1Mat

/-- Definitional unfolding of `limitCirclePumpingPoly`. -/
theorem limitCirclePumpingPoly_def (M ωc ωa : ℝ) : limitCirclePumpingPoly M ωc ωa =
    (M : ℂ) • limitCirclePoly - freeHamiltonianPoly ωc ωa -
      (bpAnnihil + bpCreate) * bpMat pauliSigma1Mat := by rfl

/-- `limitCirclePumpingPoly M ωc ωa` is formally self-adjoint. -/
@[simp, grind =] theorem bosonPolyStar_limitCirclePumpingPoly (M ωc ωa : ℝ) :
    bosonPolyStar (limitCirclePumpingPoly M ωc ωa) = limitCirclePumpingPoly M ωc ωa := by
  rw [limitCirclePumpingPoly_def, bosonPolyStar_sub, bosonPolyStar_sub, bosonPolyStar_smul,
    bosonPolyStar_limitCirclePoly, RCLike.star_def, Complex.conj_ofReal,
    bosonPolyStar_freeHamiltonianPoly, bosonPolyStar_mul, bosonPolyStar_bpMat,
    conjTranspose_pauliSigma1Mat, bosonPolyStar_add, bosonPolyStar_bpAnnihil,
    bosonPolyStar_bpCreate, add_comm,
    (commute_bpMat_bpAnnihil pauliSigma1Mat).add_right (commute_bpMat_bpCreate pauliSigma1Mat)]

/-- For $p = 1$, `jcHamiltonianPoly` with `limitCirclePumpingPoly` collapses to $M S_7$. -/
@[simp, grind =] theorem jcHamiltonianPoly_limitCirclePumping (M ωc ωa : ℝ) :
    jcHamiltonianPoly ωc ωa 1 (limitCirclePumpingPoly M ωc ωa) = (M : ℂ) • limitCirclePoly := by
  rw [jcHamiltonianPoly_def, limitCirclePumpingPoly_def, Complex.ofReal_one, one_smul]
  abel

section LimitCircleAction

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)

/-- Eigenvalue action $(a a^\dagger) |n, s\rangle = (n + 1) |n, s\rangle$. -/
@[simp, grind =] theorem evalBosonPoly_limitCircleJumpPoly_basisKetMem (n : ℕ) (s : SpinSign) :
    evalBosonPoly ket limitCircleJumpPoly (basisKetMem ket n s) =
      ((n + 1 : ℝ) : ℂ) • basisKetMem ket n s := by
  rw [limitCircleJumpPoly_def, map_mul, mul_apply_eq_comp, evalBosonPoly_bpAnnihil,
    evalBosonPoly_bpCreate, createOp_basisKetMem, map_smul, annihilOp_basisKetMem_succ, smul_smul]
  congr 1
  have hsq : Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  exact_mod_cast hsq

/-- Eigenvalue action $(a a^\dagger)^k |n, s\rangle = (n + 1)^k |n, s\rangle$. -/
theorem evalBosonPoly_limitCircleJumpPoly_pow_basisKetMem (k n : ℕ) (s : SpinSign) :
    evalBosonPoly ket (limitCircleJumpPoly ^ k) (basisKetMem ket n s) =
      (((n + 1 : ℝ) ^ k : ℝ) : ℂ) • basisKetMem ket n s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, evalBosonPoly_limitCircleJumpPoly_basisKetMem,
      map_smul, ih, smul_smul, ← Complex.ofReal_mul, ← pow_succ']

/-- Action of `limitCirclePoly` on the vacuum basis ket $|0, s\rangle$. -/
theorem evalBosonPoly_limitCirclePoly_basisKetMem_zero (s : SpinSign) :
    evalBosonPoly ket limitCirclePoly (basisKetMem ket 0 s) =
      (Complex.I * limitCircleWeight 0) • basisKetMem ket 1 s := by
  rw [limitCirclePoly_def, evalBosonPoly_smul, LinearMap.smul_apply, map_sub,
    LinearMap.sub_apply, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
    evalBosonPoly_bpAnnihil, annihilOp_basisKetMem_zero, map_zero, sub_zero,
    evalBosonPoly_limitCircleJumpPoly_pow_basisKetMem, evalBosonPoly_bpCreate, map_smul,
    createOp_basisKetMem, smul_smul, smul_smul, limitCircleWeight_def]
  simp

/-- Action of `limitCirclePoly` on excited basis kets $|n + 1, s\rangle$. -/
theorem evalBosonPoly_limitCirclePoly_basisKetMem_succ (n : ℕ) (s : SpinSign) :
    evalBosonPoly ket limitCirclePoly (basisKetMem ket (n + 1) s) =
      (Complex.I * limitCircleWeight (n + 1)) • basisKetMem ket (n + 2) s -
        (Complex.I * limitCircleWeight n) • basisKetMem ket n s := by
  have h1 :
      evalBosonPoly ket (bpCreate * limitCircleJumpPoly ^ 7) (basisKetMem ket (n + 1) s) =
        (limitCircleWeight (n + 1) : ℂ) • basisKetMem ket (n + 2) s := by
    rw [map_mul, mul_apply_eq_comp, evalBosonPoly_limitCircleJumpPoly_pow_basisKetMem,
      map_smul, evalBosonPoly_bpCreate, createOp_basisKetMem, smul_smul,
      ← Complex.ofReal_mul, limitCircleWeight_def]
  have h2 :
      evalBosonPoly ket (limitCircleJumpPoly ^ 7 * bpAnnihil) (basisKetMem ket (n + 1) s) =
        (limitCircleWeight n : ℂ) • basisKetMem ket n s := by
    rw [map_mul, mul_apply_eq_comp, evalBosonPoly_bpAnnihil, annihilOp_basisKetMem_succ,
      map_smul, evalBosonPoly_limitCircleJumpPoly_pow_basisKetMem, smul_smul,
      ← Complex.ofReal_mul, mul_comm, limitCircleWeight_def]
  rw [limitCirclePoly_def, evalBosonPoly_smul, LinearMap.smul_apply, map_sub,
    LinearMap.sub_apply, h1, h2, smul_sub, smul_smul, smul_smul]

/-- `evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)` satisfies **H1**. -/
theorem isPolynomialPumping_limitCirclePumping (M ωc ωa : ℝ) :
    IsPolynomialPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) :=
  isPolynomialPumping_evalBosonPoly ket _

/-- `evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)` satisfies **H2**. -/
theorem isSymmetricPumping_limitCirclePumping (M ωc ωa : ℝ) :
    IsSymmetricPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) :=
  isSymmetricPumping_evalBosonPoly_of_star_eq ket (bosonPolyStar_limitCirclePumpingPoly M ωc ωa)

/-- For $p = 1$, `jcHamiltonianOp` with `limitCirclePumpingPoly` equals `M • eval S_7`. -/
@[simp, grind =] theorem jcHamiltonianOp_limitCirclePumping (M ωc ωa : ℝ) :
    jcHamiltonianOp ket ωc ωa 1 (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) =
      (M : ℂ) • evalBosonPoly ket limitCirclePoly := by
  rw [← evalBosonPoly_jcHamiltonianPoly ket ωc ωa 1 rfl, jcHamiltonianPoly_limitCirclePumping,
    evalBosonPoly_smul]

end LimitCircleAction

/-! ### Deficiency sequence `limitCircleSeq` and $O((n + 1)^{-3})$ decay -/

/-- Recursive sequence $(c_n)$ solving $w_{n+1} c_{n+2} - w_n c_n = c_{n+1}$ with
$c_0 = c_1 = 1$. -/
def limitCircleSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    (limitCircleSeq (n + 1) + limitCircleWeight n * limitCircleSeq n) / limitCircleWeight (n + 1)

/-- Initial value `limitCircleSeq 0 = 1`. -/
@[simp, grind =] theorem limitCircleSeq_zero : limitCircleSeq 0 = 1 := by rfl

/-- Second value `limitCircleSeq 1 = 1`. -/
@[simp, grind =] theorem limitCircleSeq_one : limitCircleSeq 1 = 1 := by rfl

/-- Recurrence relation defining `limitCircleSeq (n + 2)`. -/
theorem limitCircleSeq_succ_succ (n : ℕ) :
    limitCircleSeq (n + 2) =
      (limitCircleSeq (n + 1) + limitCircleWeight n * limitCircleSeq n) /
        limitCircleWeight (n + 1) := by rfl

/-- Every coefficient `limitCircleSeq n` is strictly positive. -/
theorem limitCircleSeq_pos (n : ℕ) : 0 < limitCircleSeq n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [limitCircleSeq_succ_succ]
      have hm : 0 < limitCircleSeq m := ih m (by omega)
      have hm1 : 0 < limitCircleSeq (m + 1) := ih (m + 1) (by omega)
      have hwm : 0 < limitCircleWeight m := limitCircleWeight_pos m
      have hwm1 : 0 < limitCircleWeight (m + 1) := limitCircleWeight_pos (m + 1)
      positivity

/-- Rapid cubic decay bound $c_n \le 8 / (n + 1)^3$ for all $n \in \mathbb{N}$. -/
theorem limitCircleSeq_le (n : ℕ) : limitCircleSeq n ≤ 8 / ((n + 1 : ℝ) ^ 3) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | m + 2 =>
      have ihm : limitCircleSeq m ≤ 8 / ((m + 1 : ℝ) ^ 3) := ih m (by omega)
      have ihm1 : limitCircleSeq (m + 1) ≤ 8 / ((m + 2 : ℝ) ^ 3) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          ih (m + 1) (by omega)
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hsq1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsq2 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) + 2) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 2) := by positivity
      have hstep1 : limitCircleSeq (m + 1) ≤ 8 * Real.sqrt ((m : ℝ) + 2) := by
        have h1 : (8 : ℝ) / ((m + 2 : ℝ) ^ 3) ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          have hpow : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
          linarith
        have h2 : (8 : ℝ) ≤ 8 * Real.sqrt ((m : ℝ) + 2) := by linarith
        exact ihm1.trans (h1.trans h2)
      have hstep2 :
          limitCircleWeight m * limitCircleSeq m ≤
            8 * ((m : ℝ) + 1) ^ 4 * Real.sqrt ((m : ℝ) + 2) := by
        rw [limitCircleWeight_def]
        have hmul :
            (((m : ℝ) + 1) ^ 7 * Real.sqrt ((m : ℝ) + 1)) * limitCircleSeq m ≤
              (((m : ℝ) + 1) ^ 7 * Real.sqrt ((m : ℝ) + 1)) * (8 / ((m : ℝ) + 1) ^ 3) := by
          gcongr
        have heq :
            (((m : ℝ) + 1) ^ 7 * Real.sqrt ((m : ℝ) + 1)) * (8 / ((m : ℝ) + 1) ^ 3) =
              8 * ((m : ℝ) + 1) ^ 4 * Real.sqrt ((m : ℝ) + 1) := by
          field_simp
        have hle :
            8 * ((m : ℝ) + 1) ^ 4 * Real.sqrt ((m : ℝ) + 1) ≤
              8 * ((m : ℝ) + 1) ^ 4 * Real.sqrt ((m : ℝ) + 2) := by
          gcongr
        exact hmul.trans (heq.le.trans hle)
      have hnum :
          limitCircleSeq (m + 1) + limitCircleWeight m * limitCircleSeq m ≤
            (8 * (((m : ℝ) + 1) ^ 4 + 1)) * Real.sqrt ((m : ℝ) + 2) := by
        linarith
      have hden : limitCircleWeight (m + 1) = ((m : ℝ) + 2) ^ 7 * Real.sqrt ((m : ℝ) + 2) := by
        rw [limitCircleWeight_def]
        push_cast
        ring
      have hpoly :
          (((m : ℝ) + 1) ^ 4 + 1) * ((m : ℝ) + 3) ^ 3 ≤ ((m : ℝ) + 2) ^ 7 := by
        have hdiff :
            ((m : ℝ) + 2) ^ 7 - (((m : ℝ) + 1) ^ 4 + 1) * ((m : ℝ) + 3) ^ 3 =
              (m : ℝ) ^ 6 + 15 * (m : ℝ) ^ 5 + 87 * (m : ℝ) ^ 4 + 252 * (m : ℝ) ^ 3 +
                384 * (m : ℝ) ^ 2 + 286 * (m : ℝ) + 74 := by
          ring
        have hpos :
            0 ≤ ((m : ℝ) + 2) ^ 7 - (((m : ℝ) + 1) ^ 4 + 1) * ((m : ℝ) + 3) ^ 3 := by
          rw [hdiff]
          positivity
        linarith
      rw [limitCircleSeq_succ_succ]
      calc (limitCircleSeq (m + 1) + limitCircleWeight m * limitCircleSeq m) /
            limitCircleWeight (m + 1)
          ≤ ((8 * (((m : ℝ) + 1) ^ 4 + 1)) * Real.sqrt ((m : ℝ) + 2)) /
              (((m : ℝ) + 2) ^ 7 * Real.sqrt ((m : ℝ) + 2)) := by
            rw [← hden]
            exact div_le_div_of_nonneg_right hnum (limitCircleWeight_pos (m + 1)).le
        _ = 8 * (((m : ℝ) + 1) ^ 4 + 1) / ((m : ℝ) + 2) ^ 7 := by
            field_simp
        _ ≤ 8 / (((m + 2 : ℕ) + 1 : ℝ) ^ 3) := by
            push_cast
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith

/-- Square summability of the weighted sequence `((n + 1) * limitCircleSeq n)^2`. -/
theorem summable_succ_mul_limitCircleSeq_sq :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) * limitCircleSeq n) ^ 2 := by
  have hbase : Summable fun n : ℕ ↦ (64 : ℝ) * (1 / ((n + 1 : ℝ) ^ 4)) := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 4) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 4) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hshift.mul_left (64 : ℝ)
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hbase
  have hc_pos : 0 < limitCircleSeq n := limitCircleSeq_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : (n + 1 : ℝ) * limitCircleSeq n ≤ 8 / ((n + 1 : ℝ) ^ 2) := by
    have hle := limitCircleSeq_le n
    have h1 : (n + 1 : ℝ) * limitCircleSeq n ≤ (n + 1 : ℝ) * (8 / ((n + 1 : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left hle hn_pos.le
    have h2 : (n + 1 : ℝ) * (8 / ((n + 1 : ℝ) ^ 3)) = 8 / ((n + 1 : ℝ) ^ 2) := by
      field_simp
    exact h1.trans h2.le
  have hsq : ((n + 1 : ℝ) * limitCircleSeq n) ^ 2 ≤ (8 / ((n + 1 : ℝ) ^ 2)) ^ 2 := by
    nlinarith [mul_nonneg hn_pos.le hc_pos.le]
  have heq : (8 / ((n + 1 : ℝ) ^ 2)) ^ 2 = (64 : ℝ) * (1 / ((n + 1 : ℝ) ^ 4)) := by
    field_simp; ring
  exact hsq.trans heq.le

/-- Square summability of the deficiency sequence `(limitCircleSeq n)^2`. -/
theorem summable_limitCircleSeq_sq :
    Summable fun n : ℕ ↦ (limitCircleSeq n) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    summable_succ_mul_limitCircleSeq_sq
  have hc_pos : 0 < limitCircleSeq n := limitCircleSeq_pos n
  have h1 : limitCircleSeq n ≤ (n + 1 : ℝ) * limitCircleSeq n := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  nlinarith

/-! ### Deficiency vector, rank-one state, and generator pairings -/

section DeficiencyVectors

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)

private lemma memℓp_plusSeq (a : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ (a n) ^ 2) :
    Memℓp (fun p : ℕ × SpinSign ↦ if p.2 = .plus then (a p.1 : ℂ) else 0) 2 := by
  refine memℓp_gen ?_
  rw [ENNReal.toReal_ofNat]
  have hinj : Function.Injective (fun n : ℕ ↦ (n, SpinSign.plus)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  rw [← hinj.summable_iff (fun p hp ↦ by
    rcases p with ⟨n, s⟩
    cases s
    · exact absurd ⟨n, rfl⟩ hp
    · simp)]
  simpa [Function.comp_def, Real.rpow_two, Complex.norm_real, sq_abs] using ha

private def plusSeqVec (a : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ (a n) ^ 2) : JCStateSpace F :=
  (jcHilbertBasis ket).repr.symm
    ⟨fun p : ℕ × SpinSign ↦ if p.2 = .plus then (a p.1 : ℂ) else 0, memℓp_plusSeq a ha⟩

private lemma inner_basisKet_plusSeqVec (a : ℕ → ℝ) (ha : Summable fun n : ℕ ↦ (a n) ^ 2)
    (n : ℕ) (s : SpinSign) :
    ⟪basisKet ket n s, plusSeqVec ket a ha⟫_ℂ = if s = .plus then (a n : ℂ) else 0 := by
  rw [← jcHilbertBasis_apply ket (n, s), ← HilbertBasis.repr_apply_apply, plusSeqVec,
    (jcHilbertBasis ket).repr.apply_symm_apply]

private lemma summable_createSeq_sq :
    Summable fun n : ℕ ↦
      (match n with | 0 => (0 : ℝ) | m + 1 => Real.sqrt (m + 1 : ℝ) * limitCircleSeq m) ^ 2 := by
  have hshift :
      Summable fun m : ℕ ↦ (Real.sqrt (m + 1 : ℝ) * limitCircleSeq m) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m ↦ sq_nonneg _) (fun m ↦ ?_)
      summable_succ_mul_limitCircleSeq_sq
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    have hm : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  rw [← summable_nat_add_iff 1]
  exact hshift

private lemma summable_annihilSeq_sq :
    Summable fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ) * limitCircleSeq (n + 1)) ^ 2 := by
  have hshift : Summable fun n : ℕ ↦ ((n + 2 : ℝ) * limitCircleSeq (n + 1)) ^ 2 := by
    have hs := (summable_nat_add_iff 1).mpr summable_succ_mul_limitCircleSeq_sq
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hs
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hshift
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
  have hn : (n : ℝ) + 1 ≤ ((n : ℝ) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)

private lemma summable_numberSeq_sq :
    Summable fun n : ℕ ↦ ((n : ℝ) * limitCircleSeq n) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    summable_succ_mul_limitCircleSeq_sq
  rw [mul_pow, mul_pow]
  have hn : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)

/-- Normalizable deficiency vector $\psi = \sum_{n=0}^\infty c_n |n, +\rangle \in X$. -/
def limitCircleVec : JCStateSpace F :=
  plusSeqVec ket limitCircleSeq summable_limitCircleSeq_sq

/-- Auxiliary vector $a^\dagger \psi = \sum_{m=0}^\infty \sqrt{m+1} c_m |m + 1, +\rangle \in X$. -/
def limitCircleCreateVec : JCStateSpace F :=
  plusSeqVec ket
    (fun n ↦ match n with | 0 => 0 | m + 1 => Real.sqrt (m + 1 : ℝ) * limitCircleSeq m)
    summable_createSeq_sq

/-- Auxiliary vector $a \psi = \sum_{n=0}^\infty \sqrt{n+1} c_{n+1} |n, +\rangle \in X$. -/
def limitCircleAnnihilVec : JCStateSpace F :=
  plusSeqVec ket (fun n ↦ Real.sqrt (n + 1 : ℝ) * limitCircleSeq (n + 1)) summable_annihilSeq_sq

/-- Auxiliary vector $a^\dagger a \psi = \sum_{n=0}^\infty n c_n |n, +\rangle \in X$. -/
def limitCircleNumberVec : JCStateSpace F :=
  plusSeqVec ket (fun n ↦ (n : ℝ) * limitCircleSeq n) summable_numberSeq_sq

/-- Auxiliary vector $a a^\dagger \psi = \sum_{n=0}^\infty (n + 1) c_n |n, +\rangle \in X$. -/
def limitCircleNumberSuccVec : JCStateSpace F :=
  plusSeqVec ket (fun n ↦ (n + 1 : ℝ) * limitCircleSeq n) summable_succ_mul_limitCircleSeq_sq

/-- Coordinates of `limitCircleVec ket` in the product basis `basisKet ket`. -/
@[simp, grind =] theorem inner_basisKet_limitCircleVec (n : ℕ) (s : SpinSign) :
    ⟪basisKet ket n s, limitCircleVec ket⟫_ℂ = if s = .plus then (limitCircleSeq n : ℂ) else 0 :=
  inner_basisKet_plusSeqVec ket limitCircleSeq summable_limitCircleSeq_sq n s

/-- Conjugate coordinates `⟪limitCircleVec ket, basisKet ket n s⟫_ℂ`. -/
@[simp, grind =] theorem inner_limitCircleVec_basisKet (n : ℕ) (s : SpinSign) :
    ⟪limitCircleVec ket, basisKet ket n s⟫_ℂ = if s = .plus then (limitCircleSeq n : ℂ) else 0 := by
  rw [← inner_conj_symm, inner_basisKet_limitCircleVec]
  cases s <;> simp

/-- Coordinates of `limitCircleCreateVec ket` at mode `0`. -/
@[simp, grind =] theorem inner_basisKet_zero_limitCircleCreateVec (s : SpinSign) :
    ⟪basisKet ket 0 s, limitCircleCreateVec ket⟫_ℂ = 0 := by
  rw [limitCircleCreateVec, inner_basisKet_plusSeqVec]
  cases s <;> simp

/-- Coordinates of `limitCircleCreateVec ket` at mode `m + 1`. -/
@[simp, grind =] theorem inner_basisKet_succ_limitCircleCreateVec (m : ℕ) (s : SpinSign) :
    ⟪basisKet ket (m + 1) s, limitCircleCreateVec ket⟫_ℂ =
      if s = .plus then ((Real.sqrt (m + 1 : ℝ) * limitCircleSeq m : ℝ) : ℂ) else 0 :=
  inner_basisKet_plusSeqVec ket _ summable_createSeq_sq (m + 1) s

/-- Coordinates of `limitCircleAnnihilVec ket` in `basisKet ket`. -/
@[simp, grind =] theorem inner_basisKet_limitCircleAnnihilVec (n : ℕ) (s : SpinSign) :
    ⟪basisKet ket n s, limitCircleAnnihilVec ket⟫_ℂ =
      if s = .plus then ((Real.sqrt (n + 1 : ℝ) * limitCircleSeq (n + 1) : ℝ) : ℂ) else 0 :=
  inner_basisKet_plusSeqVec ket _ summable_annihilSeq_sq n s

/-- Coordinates of `limitCircleNumberVec ket` in `basisKet ket`. -/
@[simp, grind =] theorem inner_basisKet_limitCircleNumberVec (n : ℕ) (s : SpinSign) :
    ⟪basisKet ket n s, limitCircleNumberVec ket⟫_ℂ =
      if s = .plus then (((n : ℝ) * limitCircleSeq n : ℝ) : ℂ) else 0 :=
  inner_basisKet_plusSeqVec ket _ summable_numberSeq_sq n s

/-- Coordinates of `limitCircleNumberSuccVec ket` in `basisKet ket`. -/
@[simp, grind =] theorem inner_basisKet_limitCircleNumberSuccVec (n : ℕ) (s : SpinSign) :
    ⟪basisKet ket n s, limitCircleNumberSuccVec ket⟫_ℂ =
      if s = .plus then (((n + 1 : ℝ) * limitCircleSeq n : ℝ) : ℂ) else 0 :=
  inner_basisKet_plusSeqVec ket _ summable_succ_mul_limitCircleSeq_sq n s

/-- Norm lower bound `1 ≤ ‖limitCircleVec ket‖`. -/
theorem one_le_norm_limitCircleVec : 1 ≤ ‖limitCircleVec ket‖ := by
  have h1 : (1 : ℝ) = ‖⟪basisKet ket 0 .plus, limitCircleVec ket⟫_ℂ‖ := by
    rw [inner_basisKet_limitCircleVec]
    simp
  calc (1 : ℝ) = ‖⟪basisKet ket 0 .plus, limitCircleVec ket⟫_ℂ‖ := h1
    _ ≤ ‖basisKet ket 0 .plus‖ * ‖limitCircleVec ket‖ := norm_inner_le_norm _ _
    _ = ‖limitCircleVec ket‖ := by rw [norm_basisKet, one_mul]

/-- The deficiency vector `limitCircleVec ket` is nonzero. -/
theorem limitCircleVec_ne_zero : limitCircleVec ket ≠ 0 := by
  intro h0
  have h1 := one_le_norm_limitCircleVec ket
  rw [h0, norm_zero] at h1
  linarith

/-- Deficiency identity $\langle \psi, S_7 u \rangle = i \langle \psi, u \rangle$ for all
$u \in X_\infty$. -/
theorem inner_limitCircleVec_evalBosonPoly_limitCirclePoly (u : finiteKetSubmodule ket) :
    ⟪limitCircleVec ket, (evalBosonPoly ket limitCirclePoly u : JCStateSpace F)⟫_ℂ =
      Complex.I * ⟪limitCircleVec ket, (u : JCStateSpace F)⟫_ℂ := by
  let f : ↥(finiteKetSubmodule ket) →ₗ[ℂ] ℂ :=
    { toFun x := ⟪limitCircleVec ket, (evalBosonPoly ket limitCirclePoly x : JCStateSpace F)⟫_ℂ
      map_add' x y := by simp [map_add, inner_add_right]
      map_smul' c x := by simp [map_smul, inner_smul_right] }
  let g : ↥(finiteKetSubmodule ket) →ₗ[ℂ] ℂ :=
    { toFun x := Complex.I * ⟪limitCircleVec ket, (x : JCStateSpace F)⟫_ℂ
      map_add' x y := by simp [inner_add_right, mul_add]
      map_smul' c x := by simp [inner_smul_right]; ring }
  have hfg : f = g := (finiteKetBasis ket).ext fun p ↦ by
    rcases p with ⟨k, s⟩
    rw [finiteKetBasis_apply]
    change ⟪limitCircleVec ket,
        (evalBosonPoly ket limitCirclePoly (basisKetMem ket k s) : JCStateSpace F)⟫_ℂ =
      Complex.I * ⟪limitCircleVec ket, (basisKetMem ket k s : JCStateSpace F)⟫_ℂ
    cases k with
    | zero =>
      rw [evalBosonPoly_limitCirclePoly_basisKetMem_zero, Submodule.coe_smul_of_tower,
        coe_basisKetMem, coe_basisKetMem, inner_smul_right, inner_limitCircleVec_basisKet,
        inner_limitCircleVec_basisKet, limitCircleWeight_zero, limitCircleSeq_zero,
        limitCircleSeq_one]
      cases s <;> simp
    | succ m =>
      rw [evalBosonPoly_limitCirclePoly_basisKetMem_succ, Submodule.coe_sub,
        Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, coe_basisKetMem,
        coe_basisKetMem, coe_basisKetMem, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_limitCircleVec_basisKet, inner_limitCircleVec_basisKet,
        inner_limitCircleVec_basisKet]
      cases s with
      | minus => simp
      | plus =>
        have hrec := limitCircleSeq_succ_succ m
        have hw : limitCircleWeight (m + 1) ≠ 0 := (limitCircleWeight_pos (m + 1)).ne'
        have hreal :
            limitCircleWeight (m + 1) * limitCircleSeq (m + 2) -
              limitCircleWeight m * limitCircleSeq m = limitCircleSeq (m + 1) := by
          rw [hrec]
          field_simp
          ring
        have hcomplex :
            (limitCircleWeight (m + 1) : ℂ) * (limitCircleSeq (m + 2) : ℂ) -
              (limitCircleWeight m : ℂ) * (limitCircleSeq m : ℂ) =
              (limitCircleSeq (m + 1) : ℂ) := by
          exact_mod_cast hreal
        simp only [↓reduceIte]
        calc (Complex.I * (limitCircleWeight (m + 1) : ℂ)) * (limitCircleSeq (m + 2) : ℂ) -
              (Complex.I * (limitCircleWeight m : ℂ)) * (limitCircleSeq m : ℂ)
            = Complex.I * ((limitCircleWeight (m + 1) : ℂ) * (limitCircleSeq (m + 2) : ℂ) -
                (limitCircleWeight m : ℂ) * (limitCircleSeq m : ℂ)) := by ring
          _ = Complex.I * (limitCircleSeq (m + 1) : ℂ) := by rw [hcomplex]
  exact LinearMap.congr_fun hfg u

/-- Deficiency identity for the Jaynes–Cummings Hamiltonian with `limitCirclePumpingPoly`. -/
theorem inner_limitCircleVec_jcHamiltonianOp (M ωc ωa : ℝ) (u : finiteKetSubmodule ket) :
    ⟪limitCircleVec ket,
      (jcHamiltonianOp ket ωc ωa 1
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) u : JCStateSpace F)⟫_ℂ =
      (M : ℂ) * Complex.I * ⟪limitCircleVec ket, (u : JCStateSpace F)⟫_ℂ := by
  rw [jcHamiltonianOp_limitCirclePumping, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
    inner_smul_right, inner_limitCircleVec_evalBosonPoly_limitCirclePoly]
  ring

/-! ### Rank-one state `limitCircleState` and exact Liouvillian / dissipator pairings -/

private def rankOneSelf (u : JCStateSpace F) : HermitianHS F where
  toHilbertSchmidtOp := TauCeti.HilbertSchmidtOp.rankOne u u
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, innerSL_apply_apply, inner_smul_right, inner_smul_left,
      inner_conj_symm, mul_comm]

private def rankOneSymm (u v : JCStateSpace F) : HermitianHS F where
  toHilbertSchmidtOp :=
    TauCeti.HilbertSchmidtOp.rankOne u v + TauCeti.HilbertSchmidtOp.rankOne v u
  isSelfAdjoint := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
      add_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_add_right, inner_add_left, inner_smul_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_conj_symm, inner_conj_symm]
    ring

include ket in
private lemma inner_rankOne_left (v w : JCStateSpace F) (T : ComplexHSOp F) :
    ⟪TauCeti.HilbertSchmidtOp.rankOne v w, T⟫_ℂ = ⟪w, T.toContinuousLinearMap v⟫_ℂ := by
  rw [TauCeti.HilbertSchmidtOp.inner_eq_tsum _ _ (jcHilbertBasis ket)]
  have hsum := ((jcHilbertBasis ket).hasSum_repr v).mapL
    ((innerSL ℂ w).comp T.toContinuousLinearMap)
  have hterm :
      (fun p : ℕ × SpinSign ↦
        ⟪(TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) v w).toContinuousLinearMap
            (jcHilbertBasis ket p),
          T.toContinuousLinearMap (jcHilbertBasis ket p)⟫_ℂ) =
        fun p : ℕ × SpinSign ↦
          ((innerSL ℂ w).comp T.toContinuousLinearMap)
            ((jcHilbertBasis ket).repr v p • jcHilbertBasis ket p) := by
    ext p
    calc ⟪(TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) v w).toContinuousLinearMap
              (jcHilbertBasis ket p),
            T.toContinuousLinearMap (jcHilbertBasis ket p)⟫_ℂ
        = ⟪⟪v, jcHilbertBasis ket p⟫_ℂ • w, T.toContinuousLinearMap (jcHilbertBasis ket p)⟫_ℂ := by
          rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      _ = ⟪jcHilbertBasis ket p, v⟫_ℂ * ⟪w, T.toContinuousLinearMap (jcHilbertBasis ket p)⟫_ℂ := by
          rw [inner_smul_left (𝕜 := ℂ), inner_conj_symm]
      _ = ((innerSL ℂ w).comp T.toContinuousLinearMap)
            ((jcHilbertBasis ket).repr v p • jcHilbertBasis ket p) := by
          rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
            smul_eq_mul, HilbertBasis.repr_apply_apply]
  rw [hterm]
  exact hsum.tsum_eq

include ket in
private lemma inner_rankOneSelf (u : JCStateSpace F) (η : HermitianHS F) :
    ⟪rankOneSelf u, η⟫_ℝ = (⟪u, η.toCLM u⟫_ℂ).re := by
  rw [HermitianHS.inner_def, HermitianHS.toCLM_def]
  change (⟪TauCeti.HilbertSchmidtOp.rankOne u u, η.toHilbertSchmidtOp⟫_ℂ).re = _
  rw [inner_rankOne_left ket]

/-- Rank-one Hermitian Hilbert–Schmidt state $|\psi\rangle\langle\psi| \in \mathrm{HS}$. -/
def limitCircleState : HermitianHS F :=
  rankOneSelf (limitCircleVec ket)

/-- Definitional formula for `(limitCircleState ket).toHilbertSchmidtOp`. -/
@[simp, grind =] theorem toHilbertSchmidtOp_limitCircleState :
    (limitCircleState ket).toHilbertSchmidtOp =
      TauCeti.HilbertSchmidtOp.rankOne (limitCircleVec ket) (limitCircleVec ket) := by rfl

/-- Action of `(limitCircleState ket).toCLM` on any vector in `JCStateSpace F`. -/
@[simp, grind =] theorem toCLM_limitCircleState (x : JCStateSpace F) :
    (limitCircleState ket).toCLM x = ⟪limitCircleVec ket, x⟫_ℂ • limitCircleVec ket := by
  rw [HermitianHS.toCLM_def, toHilbertSchmidtOp_limitCircleState,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

/-- Exact Hilbert–Schmidt norm identity `‖limitCircleState ket‖ = ‖limitCircleVec ket‖ ^ 2`. -/
theorem norm_limitCircleState : ‖limitCircleState ket‖ = ‖limitCircleVec ket‖ ^ 2 := by
  rw [HermitianHS.norm_def, toHilbertSchmidtOp_limitCircleState,
    TauCeti.HilbertSchmidtOp.norm_rankOne, sq]

/-- Norm lower bound `1 ≤ ‖limitCircleState ket‖`. -/
theorem one_le_norm_limitCircleState : 1 ≤ ‖limitCircleState ket‖ := by
  rw [norm_limitCircleState]
  have h1 := one_le_norm_limitCircleVec ket
  nlinarith

/-- The rank-one state `limitCircleState ket` is nonzero. -/
theorem limitCircleState_ne_zero : limitCircleState ket ≠ 0 := by
  intro h0
  have h1 := one_le_norm_limitCircleState ket
  rw [h0, norm_zero] at h1
  linarith

/-- Pairing of `limitCircleState ket` with any `η : HermitianHS F`. -/
theorem inner_limitCircleState_eq (η : HermitianHS F) :
    ⟪limitCircleState ket, η⟫_ℝ = (⟪limitCircleVec ket, η.toCLM (limitCircleVec ket)⟫_ℂ).re :=
  inner_rankOneSelf ket (limitCircleVec ket) η

private def limitCircleCutoff (N : ℕ) : finiteKetSubmodule ket :=
  ∑ n ∈ Finset.Iic N, (limitCircleSeq n : ℂ) • basisKetMem ket n .plus

private lemma inner_basisKet_limitCircleCutoff (N k : ℕ) (s : SpinSign) :
    ⟪basisKet ket k s, (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ =
      if k ≤ N then (if s = .plus then (limitCircleSeq k : ℂ) else 0) else 0 := by
  rw [limitCircleCutoff, Submodule.coe_sum, inner_sum]
  simp_rw [Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_right, inner_basisKet]
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by simp [hnk.symm])
      (fun hk' ↦ absurd (Finset.mem_Iic.mpr hk) hk')]
    cases s <;> simp [hk]
  · rw [Finset.sum_eq_zero fun n hn ↦ by
      have hnk : k ≠ n := fun h ↦ hk (h ▸ Finset.mem_Iic.mp hn)
      simp [hnk]]
    simp [hk]

private lemma inner_eq_of_bound_of_eq_on_Iic {B : ℕ} {z v w : JCStateSpace F}
    (hz : ∀ k : ℕ, ∀ s : SpinSign, B < k → ⟪basisKet ket k s, z⟫_ℂ = 0)
    (hvw : ∀ k ≤ B, ∀ s : SpinSign, ⟪basisKet ket k s, v⟫_ℂ = ⟪basisKet ket k s, w⟫_ℂ) :
    ⟪z, v⟫_ℂ = ⟪z, w⟫_ℂ := by
  conv_lhs => rw [eq_sum_basisKet_of_bound ket hz]
  conv_rhs => rw [eq_sum_basisKet_of_bound ket hz]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_left, inner_smul_left, hvw k (Finset.mem_Iic.mp hk) s]

private lemma inner_hermitian_eq_of_eq_on_Iic {ρ : HermitianHS F} {B : ℕ}
    (hB : ∀ k r k' r', B < max k k' → matrixEntry ket ρ k r k' r' = 0)
    {v₁ v₂ w₁ w₂ : JCStateSpace F}
    (h₁ : ∀ k ≤ B, ∀ s : SpinSign, ⟪basisKet ket k s, v₁⟫_ℂ = ⟪basisKet ket k s, w₁⟫_ℂ)
    (h₂ : ∀ k ≤ B, ∀ s : SpinSign, ⟪basisKet ket k s, v₂⟫_ℂ = ⟪basisKet ket k s, w₂⟫_ℂ) :
    ⟪v₁, ρ.toCLM v₂⟫_ℂ = ⟪w₁, ρ.toCLM w₂⟫_ℂ := by
  have hcol_zero (k : ℕ) (s : SpinSign) (hk : B < k) : ρ.toCLM (basisKet ket k s) = 0 := by
    apply (jcHilbertBasis ket).repr.injective
    ext q
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
      jcHilbertBasis_apply, ← matrixEntry_eq_inner]
    exact hB q.1 q.2 k s (lt_of_lt_of_le hk (le_max_right _ _))
  have hcol_bound (k : ℕ) (s : SpinSign) (m : ℕ) (r : SpinSign) (hm : B < m) :
      ⟪basisKet ket m r, ρ.toCLM (basisKet ket k s)⟫_ℂ = 0 := by
    rw [← matrixEntry_eq_inner]
    exact hB m r k s (lt_of_lt_of_le hm (le_max_left _ _))
  have hv₂_eq : ρ.toCLM v₂ = ρ.toCLM w₂ := by
    apply (jcHilbertBasis ket).repr.injective
    ext q
    rcases q with ⟨k, s⟩
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, jcHilbertBasis_apply,
      ← ρ.inner_toCLM_left, ← ρ.inner_toCLM_left]
    by_cases hk : k ≤ B
    · exact inner_eq_of_bound_of_eq_on_Iic ket (hcol_bound k s) h₂
    · rw [hcol_zero k s (not_le.mp hk), inner_zero_left, inner_zero_left]
  have hrhs_bound (m : ℕ) (r : SpinSign) (hm : B < m) :
      ⟪basisKet ket m r, ρ.toCLM w₂⟫_ℂ = 0 := by
    rw [← ρ.inner_toCLM_left, hcol_zero m r hm, inner_zero_left]
  rw [hv₂_eq, ← inner_conj_symm (x := v₁), ← inner_conj_symm (x := w₁)]
  exact congrArg (starRingEnd ℂ) (inner_eq_of_bound_of_eq_on_Iic ket hrhs_bound h₁)

private lemma eq_on_Iic_limitCircleCutoff (N B : ℕ) (hBN : B ≤ N) :
    ∀ k ≤ B, ∀ s : SpinSign,
      ⟪basisKet ket k s, limitCircleVec ket⟫_ℂ =
        ⟪basisKet ket k s, (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ := by
  intro k hk s
  rw [inner_basisKet_limitCircleVec, inner_basisKet_limitCircleCutoff,
    ite_eq_left_iff.mpr (fun h ↦ absurd (hk.trans hBN) h)]

private lemma eq_on_Iic_jcHamiltonianOp_apply (M ωc ωa : ℝ) (ρ : finiteRankCore ket) {B : ℕ}
    (hB : ∀ k r k' r', B < max k k' → matrixEntry ket (ρ : HermitianHS F) k r k' r' = 0)
    (u : finiteKetSubmodule ket) :
    ∀ k : ℕ, ∀ s : SpinSign, B + 1 < k →
      ⟪basisKet ket k s,
        (jcHamiltonianOp ket ωc ωa 1 (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))
          (applyComplexCore ket (toComplexCore ket ρ) u) : JCStateSpace F)⟫_ℂ = 0 := by
  intro k s hk
  rw [jcHamiltonianOp_limitCirclePumping, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
    inner_smul_right, ← coe_basisKetMem, ← bosonPolyStar_limitCirclePoly,
    ← inner_evalBosonPoly_eq_star, coe_applyComplexCore, coe_toComplexCore,
    ← HermitianHS.toCLM_def, ← (ρ : HermitianHS F).inner_toCLM_left]
  have hS7_zero :
      (ρ : HermitianHS F).toCLM (evalBosonPoly ket limitCirclePoly (basisKetMem ket k s) :
        JCStateSpace F) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [evalBosonPoly_limitCirclePoly_basisKetMem_succ, Submodule.coe_sub,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, coe_basisKetMem, coe_basisKetMem,
      map_sub, map_smul, map_smul]
    have hzero (j : ℕ) (hj : B < j) :
        (ρ : HermitianHS F).toCLM (basisKet ket j s) = 0 := by
      apply (jcHilbertBasis ket).repr.injective
      ext q
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
        jcHilbertBasis_apply, ← matrixEntry_eq_inner]
      exact hB q.1 q.2 j s (lt_of_lt_of_le hj (le_max_right _ _))
    rw [hzero (m + 2) (by omega), hzero m (by omega), smul_zero, smul_zero, sub_zero]
  rw [hS7_zero, inner_zero_left, mul_zero]

/-- Exact Liouvillian pairing
`⟪limitCircleState ket, liouvillianOnCore ... ρ⟫_ℝ = (2 * M) * ⟪limitCircleState ket, ρ⟫_ℝ`
for every `ρ : finiteRankCore ket` and all real parameters `M, ωc, ωa`. -/
theorem inner_limitCircleState_liouvillianOnCore (M ωc ωa : ℝ) (ρ : finiteRankCore ket)
    {hAe1 : IsPolynomialPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))}
    {hAe2 : IsSymmetricPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))} :
    ⟪limitCircleState ket,
      liouvillianOnCore ket ωc ωa 1
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) hAe1 hAe2 ρ⟫_ℝ =
      (2 * M) * ⟪limitCircleState ket, (ρ : HermitianHS F)⟫_ℝ := by
  let Ae := evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)
  let Kρ := liouvillianOnCore ket ωc ωa 1 Ae hAe1 hAe2 ρ
  obtain ⟨Bρ, hBρ⟩ := (mem_finiteRankCore_iff_exists_bound ket (ρ : HermitianHS F)).mp ρ.2
  obtain ⟨BK, hBK⟩ := (mem_finiteRankCore_iff_exists_bound ket Kρ).mp
    (liouvillianOnCore_mem_finiteRankCore ket ωc ωa 1 Ae hAe1 hAe2 ρ)
  let N : ℕ := max BK (Bρ + 1)
  let ψN := limitCircleCutoff ket N
  have hψN_eq : ∀ k ≤ max BK (Bρ + 1), ∀ s : SpinSign,
      ⟪basisKet ket k s, limitCircleVec ket⟫_ℂ = ⟪basisKet ket k s, (ψN : JCStateSpace F)⟫_ℂ :=
    eq_on_Iic_limitCircleCutoff ket N N (le_refl N)
  have hK :
      ⟪limitCircleVec ket, Kρ.toCLM (limitCircleVec ket)⟫_ℂ =
        ⟪(ψN : JCStateSpace F), Kρ.toCLM (ψN : JCStateSpace F)⟫_ℂ :=
    inner_hermitian_eq_of_eq_on_Iic ket
      (fun k r k' r' hk ↦ hBK k r k' r' (lt_of_le_of_lt (le_max_left _ _) hk))
      hψN_eq hψN_eq
  have hρ' :
      ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (ψN : JCStateSpace F)⟫_ℂ =
        ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ :=
    inner_hermitian_eq_of_eq_on_Iic ket
      (fun k r k' r' hk ↦ hBρ k r k' r' (lt_of_le_of_lt (le_trans (Nat.le_succ _)
        (le_max_right _ _)) hk))
      (fun _ _ _ ↦ rfl) (fun k hk s ↦ (hψN_eq k hk s).symm)
  let w : finiteKetSubmodule ket := applyComplexCore ket (toComplexCore ket ρ) ψN
  have hw_coe : (w : JCStateSpace F) = (ρ : HermitianHS F).toCLM (ψN : JCStateSpace F) := by
    rw [coe_applyComplexCore, coe_toComplexCore, ← HermitianHS.toCLM_def]
  have hHw_bound : ∀ k : ℕ, ∀ s : SpinSign, N < k →
      ⟪basisKet ket k s, (jcHamiltonianOp ket ωc ωa 1 Ae w : JCStateSpace F)⟫_ℂ = 0 :=
    fun k s hk ↦ eq_on_Iic_jcHamiltonianOp_apply ket M ωc ωa ρ hBρ ψN k s
      (lt_of_le_of_lt (le_max_right _ _) hk)
  have hHw :
      ⟪(ψN : JCStateSpace F), (jcHamiltonianOp ket ωc ωa 1 Ae w : JCStateSpace F)⟫_ℂ =
        (M : ℂ) * Complex.I *
          ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by
    have hswap := inner_eq_of_bound_of_eq_on_Iic ket hHw_bound
      (fun k hk s ↦ (hψN_eq k hk s).symm)
    rw [← inner_conj_symm (x := (ψN : JCStateSpace F)),
      ← inner_conj_symm (x := limitCircleVec ket), hswap, inner_conj_symm,
      inner_limitCircleVec_jcHamiltonianOp, hw_coe, hρ', ← inner_conj_symm]
  have hsym : ∀ u v : finiteKetSubmodule ket,
      ⟪(jcHamiltonianOp ket ωc ωa 1 Ae u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F), (jcHamiltonianOp ket ωc ωa 1 Ae v : JCStateSpace F)⟫_ℂ :=
    (isSymmetricPumping_iff ket _).mp (isSymmetric_jcHamiltonianOp ket ωc ωa 1 hAe2)
  have hterm1 :
      ⟪(jcHamiltonianOp ket ωc ωa 1 Ae ψN : JCStateSpace F),
        (ρ : HermitianHS F).toCLM (ψN : JCStateSpace F)⟫_ℂ =
        (M : ℂ) * Complex.I *
          ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by
    rw [← hw_coe, hsym ψN w, hHw]
  have hterm2 :
      ⟪(ψN : JCStateSpace F),
        (ρ : HermitianHS F).toCLM (jcHamiltonianOp ket ωc ωa 1 Ae ψN : JCStateSpace F)⟫_ℂ =
        -((M : ℂ) * Complex.I) *
          ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by
    have hreal :
        starRingEnd ℂ ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ =
          ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by
      rw [inner_conj_symm, (ρ : HermitianHS F).inner_toCLM_left]
    rw [← (ρ : HermitianHS F).inner_toCLM_left, ← hw_coe, ← hsym w ψN,
      ← inner_conj_symm (y := (ψN : JCStateSpace F)), hHw, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_I, hreal]
    ring
  rw [inner_limitCircleState_eq, inner_limitCircleState_eq]
  have hcomplex :
      ⟪limitCircleVec ket, Kρ.toCLM (limitCircleVec ket)⟫_ℂ =
        ((2 * M : ℝ) : ℂ) *
          ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by
    rw [hK, inner_liouvillianOnCore_apply, hterm1, hterm2]
    push_cast
    calc (-Complex.I) *
          ((M : ℂ) * Complex.I *
              ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ -
            -((M : ℂ) * Complex.I) *
              ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ)
        = (2 * (M : ℂ)) * (-(Complex.I * Complex.I)) *
            ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by ring
      _ = (2 * (M : ℂ)) *
            ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ := by
          rw [Complex.I_mul_I, neg_neg, mul_one]
  change (⟪limitCircleVec ket, Kρ.toCLM (limitCircleVec ket)⟫_ℂ).re = _
  rw [hcomplex, Complex.re_ofReal_mul]

/-- Explicit dual vector $D_{\mathrm{sym}}^\dagger(|\psi\rangle\langle\psi|) \in \mathrm{HS}$,
independent of `M`, `ωc`, and `ωa`. -/
def dissipatorDualVec : HermitianHS F :=
  rankOneSelf (limitCircleCreateVec ket) -
    (1 / 2 : ℝ) • rankOneSymm (limitCircleVec ket) (limitCircleNumberVec ket) +
    (rankOneSelf (limitCircleAnnihilVec ket) -
      (1 / 2 : ℝ) • rankOneSymm (limitCircleVec ket) (limitCircleNumberSuccVec ket))

/-- Definitional formula for `(dissipatorDualVec ket).toHilbertSchmidtOp`. -/
@[simp, grind =] theorem toHilbertSchmidtOp_dissipatorDualVec :
    (dissipatorDualVec ket).toHilbertSchmidtOp =
      TauCeti.HilbertSchmidtOp.rankOne (limitCircleCreateVec ket) (limitCircleCreateVec ket) -
        ((1 / 2 : ℝ) : ℂ) •
          (TauCeti.HilbertSchmidtOp.rankOne (limitCircleVec ket) (limitCircleNumberVec ket) +
            TauCeti.HilbertSchmidtOp.rankOne (limitCircleNumberVec ket) (limitCircleVec ket)) +
        (TauCeti.HilbertSchmidtOp.rankOne (limitCircleAnnihilVec ket) (limitCircleAnnihilVec ket) -
          ((1 / 2 : ℝ) : ℂ) •
            (TauCeti.HilbertSchmidtOp.rankOne
                (limitCircleVec ket) (limitCircleNumberSuccVec ket) +
              TauCeti.HilbertSchmidtOp.rankOne
                (limitCircleNumberSuccVec ket) (limitCircleVec ket))) := by
  rfl

/-- Exact inner product formula for `dissipatorDualVec ket` against any `ρ : HermitianHS F`. -/
theorem inner_dissipatorDualVec_eq (ρ : HermitianHS F) :
    ⟪dissipatorDualVec ket, ρ⟫_ℝ =
      (⟪limitCircleCreateVec ket, ρ.toCLM (limitCircleCreateVec ket)⟫_ℂ -
        (1 / 2 : ℂ) * (⟪limitCircleNumberVec ket, ρ.toCLM (limitCircleVec ket)⟫_ℂ +
          ⟪limitCircleVec ket, ρ.toCLM (limitCircleNumberVec ket)⟫_ℂ) +
        (⟪limitCircleAnnihilVec ket, ρ.toCLM (limitCircleAnnihilVec ket)⟫_ℂ -
          (1 / 2 : ℂ) * (⟪limitCircleNumberSuccVec ket, ρ.toCLM (limitCircleVec ket)⟫_ℂ +
            ⟪limitCircleVec ket, ρ.toCLM (limitCircleNumberSuccVec ket)⟫_ℂ))).re := by
  rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorDualVec, inner_add_left,
    inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left,
    inner_add_left, inner_rankOne_left ket, inner_rankOne_left ket, inner_rankOne_left ket,
    inner_rankOne_left ket, inner_rankOne_left ket, inner_rankOne_left ket,
    ← HermitianHS.toCLM_def]
  simp [Complex.mul_re]

private lemma eq_on_Iic_createOp_cutoff (N B : ℕ) (hBN : B ≤ N) :
    ∀ k ≤ B, ∀ s : SpinSign,
      ⟪basisKet ket k s, (createOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ =
        ⟪basisKet ket k s, limitCircleCreateVec ket⟫_ℂ := by
  intro k hk s
  rw [← coe_basisKetMem, ← inner_annihilOp_eq_createOp]
  cases k with
  | zero =>
    rw [annihilOp_basisKetMem_zero, Submodule.coe_zero, inner_zero_left, coe_basisKetMem,
      inner_basisKet_zero_limitCircleCreateVec]
  | succ m =>
    rw [annihilOp_basisKetMem_succ, Submodule.coe_smul_of_tower, coe_basisKetMem,
      coe_basisKetMem, inner_smul_left, Complex.conj_ofReal, inner_basisKet_limitCircleCutoff,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), inner_basisKet_succ_limitCircleCreateVec]
    cases s <;> simp [mul_comm]

private lemma eq_on_Iic_annihilOp_cutoff (N B : ℕ) (hBN : B + 1 ≤ N) :
    ∀ k ≤ B, ∀ s : SpinSign,
      ⟪basisKet ket k s, (annihilOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ =
        ⟪basisKet ket k s, limitCircleAnnihilVec ket⟫_ℂ := by
  intro k hk s
  rw [← coe_basisKetMem, ← inner_createOp_eq_annihilOp, createOp_basisKetMem,
    Submodule.coe_smul_of_tower, coe_basisKetMem, coe_basisKetMem, inner_smul_left,
    Complex.conj_ofReal, inner_basisKet_limitCircleCutoff,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), inner_basisKet_limitCircleAnnihilVec]
  cases s <;> simp

private lemma eq_on_Iic_numberOp_cutoff (N B : ℕ) (hBN : B ≤ N) :
    ∀ k ≤ B, ∀ s : SpinSign,
      ⟪basisKet ket k s, (numberOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ =
        ⟪basisKet ket k s, limitCircleNumberVec ket⟫_ℂ := by
  intro k hk s
  rw [← coe_basisKetMem, ← evalBosonPoly_bpNumber, ← bosonPolyStar_bpNumber,
    ← inner_evalBosonPoly_eq_star, evalBosonPoly_bpNumber,
    numberOp_basisKetMem, Submodule.coe_smul_of_tower, coe_basisKetMem,
    inner_smul_left, map_natCast, inner_basisKet_limitCircleCutoff,
    ite_eq_left_iff.mpr (fun h ↦ absurd (hk.trans hBN) h), inner_basisKet_limitCircleNumberVec]
  cases s <;> simp

private lemma eq_on_Iic_jumpPoly_cutoff (N B : ℕ) (hBN : B ≤ N) :
    ∀ k ≤ B, ∀ s : SpinSign,
      ⟪basisKet ket k s,
        (evalBosonPoly ket limitCircleJumpPoly (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ =
        ⟪basisKet ket k s, limitCircleNumberSuccVec ket⟫_ℂ := by
  intro k hk s
  rw [← coe_basisKetMem, ← bosonPolyStar_limitCircleJumpPoly, ← inner_evalBosonPoly_eq_star,
    evalBosonPoly_limitCircleJumpPoly_basisKetMem,
    Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_left,
    Complex.conj_ofReal, inner_basisKet_limitCircleCutoff,
    ite_eq_left_iff.mpr (fun h ↦ absurd (hk.trans hBN) h),
    inner_basisKet_limitCircleNumberSuccVec]
  cases s <;> simp

private lemma inner_basicDissipator_apply (T : finiteRankComplexCore ket)
    (u v : finiteKetSubmodule ket) :
    ⟪(u : JCStateSpace F),
      (basicDissipator ket T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ =
      ⟪(createOp ket u : JCStateSpace F),
        (T : ComplexHSOp F).toContinuousLinearMap (createOp ket v : JCStateSpace F)⟫_ℂ -
        (1 / 2 : ℂ) *
          (⟪(numberOp ket u : JCStateSpace F),
              (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ +
            ⟪(u : JCStateSpace F),
              (T : ComplexHSOp F).toContinuousLinearMap (numberOp ket v : JCStateSpace F)⟫_ℂ) := by
  have hs :
      (basicDissipator ket T : ComplexHSOp F).toContinuousLinearMap =
        (sandwichBosonPoly ket bpAnnihil bpCreate T : ComplexHSOp F).toContinuousLinearMap -
          (1 / 2 : ℂ) •
            (sandwichBosonPoly ket bpNumber 1 T : ComplexHSOp F).toContinuousLinearMap -
          (1 / 2 : ℂ) •
            (sandwichBosonPoly ket 1 bpNumber T : ComplexHSOp F).toContinuousLinearMap := by
    simp [basicDissipator_apply]
  rw [hs, sub_apply, sub_apply, smul_apply, smul_apply, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_sandwichBosonPoly_apply,
    inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply]
  simp [sub_eq_add_neg]
  ring

private lemma inner_adjointSwapDissipator_apply (T : finiteRankComplexCore ket)
    (u v : finiteKetSubmodule ket) :
    ⟪(u : JCStateSpace F),
      (adjointSwapDissipator ket T :
        ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ =
      ⟪(annihilOp ket u : JCStateSpace F),
        (T : ComplexHSOp F).toContinuousLinearMap (annihilOp ket v : JCStateSpace F)⟫_ℂ -
        (1 / 2 : ℂ) *
          (⟪(evalBosonPoly ket limitCircleJumpPoly u : JCStateSpace F),
              (T : ComplexHSOp F).toContinuousLinearMap (v : JCStateSpace F)⟫_ℂ +
            ⟪(u : JCStateSpace F),
              (T : ComplexHSOp F).toContinuousLinearMap
                (evalBosonPoly ket limitCircleJumpPoly v : JCStateSpace F)⟫_ℂ) := by
  have hs :
      (adjointSwapDissipator ket T : ComplexHSOp F).toContinuousLinearMap =
        (sandwichBosonPoly ket bpCreate bpAnnihil T : ComplexHSOp F).toContinuousLinearMap -
          (1 / 2 : ℂ) •
            (sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 T :
              ComplexHSOp F).toContinuousLinearMap -
          (1 / 2 : ℂ) •
            (sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) T :
              ComplexHSOp F).toContinuousLinearMap := by
    simp [adjointSwapDissipator_apply]
  rw [hs, sub_apply, sub_apply, smul_apply, smul_apply, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_sandwichBosonPoly_apply,
    inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply]
  simp [sub_eq_add_neg, ← limitCircleJumpPoly_def]
  ring

private lemma dissipatorOnCore_cutoff_expand
    (hD2 : IsSymmetricDissipator ket (symmetricDissipator ket))
    (ρ : finiteRankCore ket) (N : ℕ) :
    ⟪(limitCircleCutoff ket N : JCStateSpace F),
      (dissipatorOnCore ket (symmetricDissipator ket) hD2 ρ).toCLM
        (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ =
      (⟪(createOp ket (limitCircleCutoff ket N) : JCStateSpace F),
          (ρ : HermitianHS F).toCLM (createOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ -
        (1 / 2 : ℂ) *
          (⟪(numberOp ket (limitCircleCutoff ket N) : JCStateSpace F),
              (ρ : HermitianHS F).toCLM (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ +
            ⟪(limitCircleCutoff ket N : JCStateSpace F),
              (ρ : HermitianHS F).toCLM
                (numberOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ)) +
      (⟪(annihilOp ket (limitCircleCutoff ket N) : JCStateSpace F),
          (ρ : HermitianHS F).toCLM
            (annihilOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ -
        (1 / 2 : ℂ) *
          (⟪(evalBosonPoly ket limitCircleJumpPoly (limitCircleCutoff ket N) : JCStateSpace F),
              (ρ : HermitianHS F).toCLM (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ +
            ⟪(limitCircleCutoff ket N : JCStateSpace F),
              (ρ : HermitianHS F).toCLM
                (evalBosonPoly ket limitCircleJumpPoly
                  (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ)) := by
  have hsymD :
      (dissipatorOnCore ket (symmetricDissipator ket) hD2 ρ).toCLM =
        (basicDissipator ket (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap +
          (adjointSwapDissipator ket (toComplexCore ket ρ) :
            ComplexHSOp F).toContinuousLinearMap := by
    simp [toCLM_dissipatorOnCore, symmetricDissipator_apply]
  rw [hsymD, add_apply, inner_add_right, inner_basicDissipator_apply,
    inner_adjointSwapDissipator_apply, coe_toComplexCore, ← HermitianHS.toCLM_def]

private lemma dissipatorOnCore_cutoff_to_dual (ρ : finiteRankCore ket) (N Bρ : ℕ)
    (hBρ : ∀ k r k' r', Bρ < max k k' → matrixEntry ket (ρ : HermitianHS F) k r k' r' = 0)
    (hN_ρ1 : Bρ + 1 ≤ N) :
    (⟪(createOp ket (limitCircleCutoff ket N) : JCStateSpace F),
        (ρ : HermitianHS F).toCLM (createOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ -
      (1 / 2 : ℂ) *
        (⟪(numberOp ket (limitCircleCutoff ket N) : JCStateSpace F),
            (ρ : HermitianHS F).toCLM (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ +
          ⟪(limitCircleCutoff ket N : JCStateSpace F),
            (ρ : HermitianHS F).toCLM
              (numberOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ)) +
    (⟪(annihilOp ket (limitCircleCutoff ket N) : JCStateSpace F),
        (ρ : HermitianHS F).toCLM
          (annihilOp ket (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ -
      (1 / 2 : ℂ) *
        (⟪(evalBosonPoly ket limitCircleJumpPoly (limitCircleCutoff ket N) : JCStateSpace F),
            (ρ : HermitianHS F).toCLM (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ +
          ⟪(limitCircleCutoff ket N : JCStateSpace F),
            (ρ : HermitianHS F).toCLM
              (evalBosonPoly ket limitCircleJumpPoly
                (limitCircleCutoff ket N) : JCStateSpace F)⟫_ℂ)) =
      ⟪limitCircleCreateVec ket, (ρ : HermitianHS F).toCLM (limitCircleCreateVec ket)⟫_ℂ -
        (1 / 2 : ℂ) *
          (⟪limitCircleNumberVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ +
            ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleNumberVec ket)⟫_ℂ) +
      (⟪limitCircleAnnihilVec ket, (ρ : HermitianHS F).toCLM (limitCircleAnnihilVec ket)⟫_ℂ -
        (1 / 2 : ℂ) *
          (⟪limitCircleNumberSuccVec ket, (ρ : HermitianHS F).toCLM (limitCircleVec ket)⟫_ℂ +
            ⟪limitCircleVec ket, (ρ : HermitianHS F).toCLM (limitCircleNumberSuccVec ket)⟫_ℂ)) := by
  have hN_ρ : Bρ ≤ N := le_trans (Nat.le_succ _) hN_ρ1
  have hψN_ρ : ∀ k ≤ Bρ, ∀ s : SpinSign,
      ⟪basisKet ket k s, (limitCircleCutoff ket N : JCStateSpace F)⟫_ℂ =
        ⟪basisKet ket k s, limitCircleVec ket⟫_ℂ :=
    fun k hk s ↦ (eq_on_Iic_limitCircleCutoff ket N Bρ hN_ρ k hk s).symm
  have h1 := inner_hermitian_eq_of_eq_on_Iic ket hBρ
    (eq_on_Iic_createOp_cutoff ket N Bρ hN_ρ) (eq_on_Iic_createOp_cutoff ket N Bρ hN_ρ)
  have h2 := inner_hermitian_eq_of_eq_on_Iic ket hBρ
    (eq_on_Iic_numberOp_cutoff ket N Bρ hN_ρ) hψN_ρ
  have h3 := inner_hermitian_eq_of_eq_on_Iic ket hBρ
    hψN_ρ (eq_on_Iic_numberOp_cutoff ket N Bρ hN_ρ)
  have h4 := inner_hermitian_eq_of_eq_on_Iic ket hBρ
    (eq_on_Iic_annihilOp_cutoff ket N Bρ hN_ρ1) (eq_on_Iic_annihilOp_cutoff ket N Bρ hN_ρ1)
  have h5 := inner_hermitian_eq_of_eq_on_Iic ket hBρ
    (eq_on_Iic_jumpPoly_cutoff ket N Bρ hN_ρ) hψN_ρ
  have h6 := inner_hermitian_eq_of_eq_on_Iic ket hBρ
    hψN_ρ (eq_on_Iic_jumpPoly_cutoff ket N Bρ hN_ρ)
  rw [h1, h2, h3, h4, h5, h6]

/-- Exact pairing of `limitCircleState ket` with `symmetricDissipator ket` on
`finiteRankCore ket`. -/
theorem inner_limitCircleState_dissipatorOnCore
    (hD2 : IsSymmetricDissipator ket (symmetricDissipator ket)) (ρ : finiteRankCore ket) :
    ⟪limitCircleState ket, dissipatorOnCore ket (symmetricDissipator ket) hD2 ρ⟫_ℝ =
      ⟪dissipatorDualVec ket, (ρ : HermitianHS F)⟫_ℝ := by
  obtain ⟨Bρ, hBρ⟩ := (mem_finiteRankCore_iff_exists_bound ket (ρ : HermitianHS F)).mp ρ.2
  obtain ⟨BD, hBD⟩ := (mem_finiteRankCore_iff_exists_bound ket
    (dissipatorOnCore ket (symmetricDissipator ket) hD2 ρ)).mp
      (dissipatorOnCore_mem_finiteRankCore ket (symmetricDissipator ket) hD2 ρ)
  have hcut :
      ⟪limitCircleVec ket,
        (dissipatorOnCore ket (symmetricDissipator ket) hD2 ρ).toCLM (limitCircleVec ket)⟫_ℂ =
        ⟪(limitCircleCutoff ket (max BD (Bρ + 1)) : JCStateSpace F),
          (dissipatorOnCore ket (symmetricDissipator ket) hD2 ρ).toCLM
            (limitCircleCutoff ket (max BD (Bρ + 1)) : JCStateSpace F)⟫_ℂ :=
    inner_hermitian_eq_of_eq_on_Iic ket hBD
      (eq_on_Iic_limitCircleCutoff ket (max BD (Bρ + 1)) BD (le_max_left _ _))
      (eq_on_Iic_limitCircleCutoff ket (max BD (Bρ + 1)) BD (le_max_left _ _))
  rw [inner_limitCircleState_eq, inner_dissipatorDualVec_eq]
  congr 1
  exact (hcut.trans (dissipatorOnCore_cutoff_expand ket hD2 ρ (max BD (Bρ + 1)))).trans
    (dissipatorOnCore_cutoff_to_dual ket ρ (max BD (Bρ + 1)) Bρ hBρ (le_max_right _ _))

/-- Exact generator pairing of `limitCircleState ket` on `finiteRankCore ket` with
`limitCirclePumpingPoly` and `symmetricDissipator`. -/
theorem inner_limitCircleState_jcGeneratorPMap (M ωc ωa γ : ℝ)
    {hAe1 : IsPolynomialPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))}
    {hAe2 : IsSymmetricPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))}
    (hD2 : IsSymmetricDissipator ket (symmetricDissipator ket)) (ρ : finiteRankCore ket) :
    ⟪limitCircleState ket,
      jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))
        (symmetricDissipator ket) hAe1 hAe2 hD2 ρ⟫_ℝ =
      ⟪(2 * M) • limitCircleState ket + γ • dissipatorDualVec ket, (ρ : HermitianHS F)⟫_ℝ := by
  rw [jcGeneratorPMap_apply, inner_add_right, inner_smul_right,
    inner_limitCircleState_liouvillianOnCore, inner_limitCircleState_dissipatorOnCore,
    inner_add_left, real_inner_smul_left, real_inner_smul_left]

end DeficiencyVectors

end

end Papers.arxiv_2603_17553
