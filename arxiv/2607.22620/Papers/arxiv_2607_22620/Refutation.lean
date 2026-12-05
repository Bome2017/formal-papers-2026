module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng,
   "A Resolution of the SS--RS--GD Inequalities", arXiv:2607.22620 (v1),
   https://arxiv.org/abs/2607.22620. Original paper copyright (c) 2026 Binghui Peng,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2607_22620.Operators

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Refutation of the Single-Shuffle versus Random-Reshuffle Inequality

This module constructs the explicit family of three $4 \times 4$ real symmetric positive definite
matrices $A_i(q) = B_i(q) \otimes B_i(q)$ from $2 \times 2$ rank-one orthogonal projectors,
determines the exact characteristic polynomials and eigenvalues of the two-epoch operators
$W_{\mathrm{RS}}$ and $W_{\mathrm{SS}}$ via simultaneous similarity diagonalization, analyzes the
spectral gap $\lambda_{\mathrm{SS}}(q) - \lambda_{\mathrm{RS}}(q)$ and its unique threshold root
$q^\ast \in (0, 1)$, and refutes the single-shuffle versus random-reshuffle inequality and the
Yun--Sra--Jadbabaie SS--RS--GD conjecture for arbitrarily well-conditioned positive definite
matrices at $(n, K, d) = (3, 2, 4)$.

## Main declarations

* `Papers.arxiv_2607_22620.refuteVec`, `Papers.arxiv_2607_22620.refuteProj`,
  `Papers.arxiv_2607_22620.refuteFactor`, `Papers.arxiv_2607_22620.refuteMat`: the three planar
  unit vectors $u_i \in \mathbb{R}^2$, their rank-one orthogonal projectors $P_i = u_i u_i^\top$,
  the $2 \times 2$ factors $B_i(q) = q I_2 + (1 - q) P_i$, and the $4 \times 4$ Kronecker squares
  $A_i(q) = B_i(q) \otimes B_i(q)$.
* `Papers.arxiv_2607_22620.lamRS`, `Papers.arxiv_2607_22620.muRS`,
  `Papers.arxiv_2607_22620.lamSS`, `Papers.arxiv_2607_22620.muSS`: the exact rational-coefficient
  eigenvalue polynomials of $W_{\mathrm{RS}}$ and $W_{\mathrm{SS}}$ for
  `Papers.arxiv_2607_22620.refuteMat q`.
* `Papers.arxiv_2607_22620.gapFactor`, `Papers.arxiv_2607_22620.refuteThreshold`: the quartic gap
  factor $g(q) = 42 q^2 - q^4 - 4 q^3 - 4 q - 1$ and its unique root $q^\ast \in (0, 1)$
  ($0.212036 < q^\ast < 0.212037$).
* `Papers.arxiv_2607_22620.charpoly_randomReshuffleOp_refuteMat`,
  `Papers.arxiv_2607_22620.charpoly_singleShuffleOp_refuteMat`,
  `Papers.arxiv_2607_22620.norm_randomReshuffleOp_refuteMat`: factored characteristic polynomials
  of $W_{\mathrm{RS}}$ and $W_{\mathrm{SS}}$ and exact spectral norm
  $\|W_{\mathrm{RS}}\| = \lambda_{\mathrm{RS}}(q)$ on $[0, 1]$.
* `Papers.arxiv_2607_22620.norm_randomReshuffleOp_lt_singleShuffleOp_refuteMat`,
  `Papers.arxiv_2607_22620.exists_posDef_ss_gt_rs`,
  `Papers.arxiv_2607_22620.not_ssRsGdConjecture`: strict reversal
  $\|W_{\mathrm{RS}}\| < \|W_{\mathrm{SS}}\|$ for $q \in (q^\ast, 1)$, existence of arbitrarily
  well-conditioned $4 \times 4$ symmetric positive definite counterexamples at $(n, K) = (3, 2)$,
  and refutation of `Papers.arxiv_2607_22620.ssRsGdConjecture`.

## Source correspondence

* `arXiv:2607.22620v1`, Section 3.1 (eqs. (3)--(5)): `Papers.arxiv_2607_22620.refuteVec`,
  `Papers.arxiv_2607_22620.refuteProj`, `Papers.arxiv_2607_22620.refuteFactor`,
  `Papers.arxiv_2607_22620.refuteMat`, `Papers.arxiv_2607_22620.refuteProj_zero_eq`,
  `Papers.arxiv_2607_22620.refuteProj_one_eq`, `Papers.arxiv_2607_22620.refuteProj_two_eq`,
  `Papers.arxiv_2607_22620.isSymm_refuteProj`, `Papers.arxiv_2607_22620.refuteProj_mul_self`,
  `Papers.arxiv_2607_22620.posSemidef_refuteProj`, `Papers.arxiv_2607_22620.trace_refuteProj`,
  `Papers.arxiv_2607_22620.charpoly_refuteProj`,
  `Papers.arxiv_2607_22620.refuteProj_zero_mul_one_ne`,
  `Papers.arxiv_2607_22620.isSymm_refuteFactor`,
  `Papers.arxiv_2607_22620.charpoly_refuteFactor`, `Papers.arxiv_2607_22620.posDef_refuteFactor`,
  `Papers.arxiv_2607_22620.refuteFactor_loewner_bounds`,
  `Papers.arxiv_2607_22620.isSymm_refuteMat`, `Papers.arxiv_2607_22620.posDef_refuteMat`,
  `Papers.arxiv_2607_22620.charpoly_refuteMat`,
  `Papers.arxiv_2607_22620.refuteMat_loewner_bounds`,
  `Papers.arxiv_2607_22620.refuteMat_zero_mul_one_ne`.
* `arXiv:2607.22620v1`, Lemma 5 (eqs. (6)--(7)) and Appendix A: `Papers.arxiv_2607_22620.lamRS`,
  `Papers.arxiv_2607_22620.muRS`, `Papers.arxiv_2607_22620.lamSS`, `Papers.arxiv_2607_22620.muSS`,
  `Papers.arxiv_2607_22620.charpoly_randomReshuffleOp_refuteMat`,
  `Papers.arxiv_2607_22620.charpoly_singleShuffleOp_refuteMat`,
  `Papers.arxiv_2607_22620.lamRS_sub_pow_six`, `Papers.arxiv_2607_22620.lamRS_sub_muRS`,
  `Papers.arxiv_2607_22620.cofactor_one_sos`, `Papers.arxiv_2607_22620.cofactor_two_sos`,
  `Papers.arxiv_2607_22620.pow_six_le_lamRS`, `Papers.arxiv_2607_22620.muRS_le_lamRS`,
  `Papers.arxiv_2607_22620.norm_randomReshuffleOp_refuteMat`.
* `arXiv:2607.22620v1`, Lemma 6 (eq. (8)): `Papers.arxiv_2607_22620.gapFactor`,
  `Papers.arxiv_2607_22620.lamSS_sub_lamRS`,
  `Papers.arxiv_2607_22620.existsUnique_gapFactor_root_Ioo`,
  `Papers.arxiv_2607_22620.refuteThreshold`, `Papers.arxiv_2607_22620.refuteThreshold_mem_Ioo`,
  `Papers.arxiv_2607_22620.refuteThreshold_bounds`,
  `Papers.arxiv_2607_22620.gapFactor_refuteThreshold`,
  `Papers.arxiv_2607_22620.gapFactor_eq_zero_iff_of_mem_Ioc`,
  `Papers.arxiv_2607_22620.gapFactor_pos_of_mem_Ioc`, `Papers.arxiv_2607_22620.lamRS_lt_lamSS`.
* `arXiv:2607.22620v1`, Section 3.3 and Theorem 2:
  `Papers.arxiv_2607_22620.norm_randomReshuffleOp_lt_singleShuffleOp_refuteMat`,
  `Papers.arxiv_2607_22620.exists_posDef_ss_gt_rs`,
  `Papers.arxiv_2607_22620.not_ssRsGdConjecture`.
-/

public section

namespace Papers.arxiv_2607_22620

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker Polynomial

/-! ### Planar Unit Vectors and Rank-One Projectors -/

/-- Three planar unit vectors $u_0 = (1, 0)$, $u_1 = (1/2, \sqrt{3}/2)$, and
$u_2 = (-1/2, \sqrt{3}/2)$ in $\mathbb{R}^2$ separated by angles of $\pi / 3$. -/
noncomputable def refuteVec : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![(1 : ℝ) / 2, Real.sqrt 3 / 2]
  | 2 => ![-(1 : ℝ) / 2, Real.sqrt 3 / 2]

/-- Definitional formula for `Papers.arxiv_2607_22620.refuteVec 0`. -/
@[simp]
theorem refuteVec_zero_def : refuteVec 0 = ![1, 0] := by
  rfl

/-- Definitional formula for `Papers.arxiv_2607_22620.refuteVec 1`. -/
@[simp]
theorem refuteVec_one_def : refuteVec 1 = ![(1 : ℝ) / 2, Real.sqrt 3 / 2] := by
  rfl

/-- Definitional formula for `Papers.arxiv_2607_22620.refuteVec 2`. -/
@[simp]
theorem refuteVec_two_def : refuteVec 2 = ![-(1 : ℝ) / 2, Real.sqrt 3 / 2] := by
  rfl

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma mul_self_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private lemma pow_three_sqrt_three : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  calc
    Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [sq_sqrt_three]

private lemma pow_four_sqrt_three : Real.sqrt 3 ^ 4 = 9 := by
  calc
    Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [sq_sqrt_three]; norm_num

private lemma fin3_two : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
private lemma fin4_two : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
private lemma fin4_three : (⟨3, by decide⟩ : Fin 4) = 3 := rfl

/-- Each vector `Papers.arxiv_2607_22620.refuteVec i` has unit Euclidean dot product with itself. -/
theorem dotProduct_refuteVec_self (i : Fin 3) :
    dotProduct (refuteVec i) (refuteVec i) = 1 := by
  fin_cases i
  · simp [dotProduct, Fin.sum_univ_two]
  · rw [Fin.mk_one, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, refuteVec_one_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 : ℝ) / 4 * mul_self_sqrt_three
  · rw [fin3_two, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, refuteVec_two_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 : ℝ) / 4 * mul_self_sqrt_three

/-- Each vector `Papers.arxiv_2607_22620.refuteVec i` has unit Euclidean $\ell^2$ norm. -/
@[simp]
theorem norm_toLp_refuteVec (i : Fin 3) :
    ‖WithLp.toLp 2 (refuteVec i)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  fin_cases i
  · simp [Fin.sum_univ_two]
  · rw [Fin.mk_one, Fin.sum_univ_two]
    simp only [Fin.isValue, refuteVec_one_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination (1 : ℝ) / 4 * sq_sqrt_three
  · rw [fin3_two, Fin.sum_univ_two]
    simp only [Fin.isValue, refuteVec_two_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination (1 : ℝ) / 4 * sq_sqrt_three

/-- Rank-one orthogonal projector $P_i = u_i u_i^\top \in \mathbb{R}^{2 \times 2}$ onto the line
spanned by `Papers.arxiv_2607_22620.refuteVec i`. -/
noncomputable def refuteProj (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (refuteVec i) (refuteVec i)

/-- Definitional expansion of `Papers.arxiv_2607_22620.refuteProj` as `Matrix.vecMulVec`. -/
theorem refuteProj_def (i : Fin 3) :
    refuteProj i = Matrix.vecMulVec (refuteVec i) (refuteVec i) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_22620.refuteProj`. -/
@[simp, grind =]
theorem refuteProj_apply (i : Fin 3) (r c : Fin 2) :
    refuteProj i r c = refuteVec i r * refuteVec i c := by
  rfl

/-- Explicit $2 \times 2$ matrix formula for the first projector $P_0$. -/
theorem refuteProj_zero_eq :
    refuteProj 0 = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp

/-- Explicit $2 \times 2$ matrix formula for the second projector $P_1$. -/
theorem refuteProj_one_eq :
    refuteProj 1 =
      Matrix.of ![![(1 : ℝ) / 4, Real.sqrt 3 / 4], ![Real.sqrt 3 / 4, 3 / 4]] := by
  ext r c
  fin_cases r <;> fin_cases c
  · simp only [Fin.isValue, Fin.zero_eta, refuteProj_apply, refuteVec_one_def, Matrix.of_apply,
      Matrix.cons_val_zero]
    norm_num
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, refuteProj_apply, refuteVec_one_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, refuteProj_apply, refuteVec_one_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Fin.isValue, Fin.mk_one, refuteProj_apply, refuteVec_one_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 : ℝ) / 4 * mul_self_sqrt_three

/-- Explicit $2 \times 2$ matrix formula for the third projector $P_2$. -/
theorem refuteProj_two_eq :
    refuteProj 2 =
      Matrix.of ![![(1 : ℝ) / 4, -(Real.sqrt 3 / 4)], ![-(Real.sqrt 3 / 4), 3 / 4]] := by
  ext r c
  fin_cases r <;> fin_cases c
  · simp only [Fin.isValue, Fin.zero_eta, refuteProj_apply, refuteVec_two_def, Matrix.of_apply,
      Matrix.cons_val_zero]
    norm_num
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, refuteProj_apply, refuteVec_two_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, refuteProj_apply, refuteVec_two_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Fin.isValue, Fin.mk_one, refuteProj_apply, refuteVec_two_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 : ℝ) / 4 * mul_self_sqrt_three

/-- Every rank-one projector `Papers.arxiv_2607_22620.refuteProj i` is symmetric. -/
theorem isSymm_refuteProj (i : Fin 3) : (refuteProj i).IsSymm := by
  ext r c
  simp [mul_comm]

/-- Every rank-one projector `Papers.arxiv_2607_22620.refuteProj i` is idempotent. -/
@[simp]
theorem refuteProj_mul_self (i : Fin 3) : refuteProj i * refuteProj i = refuteProj i := by
  ext r c
  have hdot := dotProduct_refuteVec_self i
  simp only [dotProduct, Fin.sum_univ_two] at hdot
  simp only [Matrix.mul_apply, Fin.sum_univ_two, refuteProj_apply]
  calc
    refuteVec i r * refuteVec i 0 * (refuteVec i 0 * refuteVec i c) +
        refuteVec i r * refuteVec i 1 * (refuteVec i 1 * refuteVec i c)
      = refuteVec i r *
          (refuteVec i 0 * refuteVec i 0 + refuteVec i 1 * refuteVec i 1) *
          refuteVec i c := by ring
    _ = refuteVec i r * refuteVec i c := by rw [hdot, mul_one]

/-- Every rank-one projector `Papers.arxiv_2607_22620.refuteProj i` is positive semidefinite. -/
theorem posSemidef_refuteProj (i : Fin 3) : (refuteProj i).PosSemidef := by
  rw [refuteProj_def]
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (refuteVec i)

/-- The complementary projector $I_2 - P_i$ is positive semidefinite. -/
private lemma posSemidef_one_sub_refuteProj (i : Fin 3) :
    (1 - refuteProj i).PosSemidef := by
  have hsymm : (1 - refuteProj i).IsSymm := isSymm_one.sub (isSymm_refuteProj i)
  have hsq : (1 - refuteProj i)ᴴ * (1 - refuteProj i) = 1 - refuteProj i := by
    rw [conjTranspose_eq_transpose_of_trivial, hsymm.eq]
    calc
      (1 - refuteProj i) * (1 - refuteProj i)
        = 1 - refuteProj i - refuteProj i + refuteProj i * refuteProj i := by noncomm_ring
      _ = 1 - refuteProj i := by rw [refuteProj_mul_self, sub_add_cancel]
  rw [← hsq]
  exact posSemidef_conjTranspose_mul_self (1 - refuteProj i)

/-- Every rank-one projector `Papers.arxiv_2607_22620.refuteProj i` has trace `1`. -/
@[simp]
theorem trace_refuteProj (i : Fin 3) : (refuteProj i).trace = 1 := by
  rw [refuteProj_def, trace_vecMulVec, dotProduct_refuteVec_self]

/-- Characteristic polynomial $(X - 1) X$ of each rank-one projector
`Papers.arxiv_2607_22620.refuteProj i`. -/
theorem charpoly_refuteProj (i : Fin 3) :
    (refuteProj i).charpoly = (Polynomial.X - 1) * Polynomial.X := by
  rw [refuteProj_def, charpoly_vecMulVec, dotProduct_refuteVec_self]
  simp only [Fintype.card_fin, one_smul]
  ring

/-- The rank-one projectors `refuteProj 0` and `refuteProj 1` do not commute. -/
theorem refuteProj_zero_mul_one_ne :
    refuteProj 0 * refuteProj 1 ≠ refuteProj 1 * refuteProj 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, refuteProj_apply, refuteVec_zero_def,
    refuteVec_one_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### Two-Dimensional Factors and Four-Dimensional Kronecker Squares -/

/-- Well-conditioned $2 \times 2$ factor $B_i(q) = q I_2 + (1 - q) P_i$ with eigenvalues $1$ and
$q$. -/
noncomputable def refuteFactor (q : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  q • 1 + (1 - q) • refuteProj i

/-- Definitional expansion of `Papers.arxiv_2607_22620.refuteFactor`. -/
theorem refuteFactor_def (q : ℝ) (i : Fin 3) :
    refuteFactor q i = q • 1 + (1 - q) • refuteProj i := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_22620.refuteFactor`. -/
@[simp, grind =]
theorem refuteFactor_apply (q : ℝ) (i : Fin 3) (r c : Fin 2) :
    refuteFactor q i r c =
      q * (1 : Matrix (Fin 2) (Fin 2) ℝ) r c + (1 - q) * refuteProj i r c := by
  rfl

/-- Every factor `Papers.arxiv_2607_22620.refuteFactor q i` is symmetric. -/
theorem isSymm_refuteFactor (q : ℝ) (i : Fin 3) : (refuteFactor q i).IsSymm := by
  rw [refuteFactor_def]
  exact (isSymm_one.smul q).add ((isSymm_refuteProj i).smul (1 - q))

/-- Orthonormal basis matrix $U_i \in \mathbb{R}^{2 \times 2}$ with columns $u_i$ and
$u_i^\perp = (-u_{i,1}, u_{i,0})$. -/
private noncomputable def planarBasis (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if c = 0 then refuteVec i r else ![-refuteVec i 1, refuteVec i 0] r

private lemma planarBasis_mul_transpose (i : Fin 3) :
    planarBasis i * (planarBasis i)ᵀ = 1 := by
  have hvv : refuteVec i 0 * refuteVec i 0 + refuteVec i 1 * refuteVec i 1 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_two] using dotProduct_refuteVec_self i
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  refine mul_eq_one_comm.mpr ?_
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, h10, planarBasis,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hvv
  · ring
  · ring
  · linear_combination hvv

private lemma transpose_planarBasis_mul_refuteFactor (q : ℝ) (i : Fin 3) :
    (planarBasis i)ᵀ * refuteFactor q i * planarBasis i = Matrix.diagonal ![1, q] := by
  have hvv : refuteVec i 0 * refuteVec i 0 + refuteVec i 1 * refuteVec i 1 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_two] using dotProduct_refuteVec_self i
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, h10, planarBasis,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, refuteFactor_apply,
      Matrix.one_apply, refuteProj_apply, ite_true, ite_false]
  · linear_combination
      (q + (1 - q) * (refuteVec i 0 * refuteVec i 0 + refuteVec i 1 * refuteVec i 1 + 1)) * hvv
  · ring
  · ring
  · linear_combination q * hvv

/-- Characteristic polynomial $(X - 1)(X - q)$ of `Papers.arxiv_2607_22620.refuteFactor q i`. -/
theorem charpoly_refuteFactor (q : ℝ) (i : Fin 3) :
    (refuteFactor q i).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C q) := by
  have hcp :
      ((planarBasis i)ᵀ * refuteFactor q i * planarBasis i).charpoly =
        (refuteFactor q i).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, planarBasis_mul_transpose, Matrix.one_mul]
  rw [← hcp, transpose_planarBasis_mul_refuteFactor, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1]

/-- For $q \in (0, 1]$, each $2 \times 2$ factor `Papers.arxiv_2607_22620.refuteFactor q i` is
positive definite. -/
theorem posDef_refuteFactor {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (i : Fin 3) :
    (refuteFactor q i).PosDef := by
  rw [refuteFactor_def]
  exact (PosDef.one.smul hq.1).add_posSemidef
    ((posSemidef_refuteProj i).smul (sub_nonneg.mpr hq.2))

/-- For $q \in [0, 1]$, each $2 \times 2$ factor `Papers.arxiv_2607_22620.refuteFactor q i` is
positive semidefinite. -/
theorem posSemidef_refuteFactor {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    (refuteFactor q i).PosSemidef := by
  rw [refuteFactor_def]
  exact (PosSemidef.one.smul hq.1).add ((posSemidef_refuteProj i).smul (sub_nonneg.mpr hq.2))

/-- For $q \in [0, 1]$, each $2 \times 2$ factor satisfies $q I_2 \preceq B_i(q) \preceq I_2$ in
the Loewner order. -/
theorem refuteFactor_loewner_bounds {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    q • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ refuteFactor q i ∧ refuteFactor q i ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hdiff : refuteFactor q i - q • 1 = (1 - q) • refuteProj i := by
      rw [refuteFactor_def, add_sub_cancel_left]
    rw [hdiff]
    exact (posSemidef_refuteProj i).smul (sub_nonneg.mpr hq.2)
  · rw [Matrix.le_iff]
    have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℝ) - refuteFactor q i =
        (1 - q) • (1 - refuteProj i) := by
      rw [refuteFactor_def]
      ext r c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
    rw [hdiff]
    exact (posSemidef_one_sub_refuteProj i).smul (sub_nonneg.mpr hq.2)

/-- Kronecker-square counterexample matrix
$A_i(q) = B_i(q) \otimes B_i(q) \in \mathbb{R}^{4 \times 4}$, reindexed along
`finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4`. -/
noncomputable def refuteMat (q : ℝ) (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
    (refuteFactor q i ⊗ₖ refuteFactor q i)

/-- Definitional expansion of `Papers.arxiv_2607_22620.refuteMat`. -/
theorem refuteMat_def (q : ℝ) (i : Fin 3) :
    refuteMat q i =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
        (refuteFactor q i ⊗ₖ refuteFactor q i) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2607_22620.refuteMat` via `finProdFinEquiv.symm`. -/
@[simp, grind =]
theorem refuteMat_apply (q : ℝ) (i : Fin 3) (r c : Fin 4) :
    refuteMat q i r c =
      refuteFactor q i ((finProdFinEquiv (m := 2) (n := 2)).symm r).1
          ((finProdFinEquiv (m := 2) (n := 2)).symm c).1 *
        refuteFactor q i ((finProdFinEquiv (m := 2) (n := 2)).symm r).2
          ((finProdFinEquiv (m := 2) (n := 2)).symm c).2 := by
  rfl

private lemma finProdFinEquiv_symm_zero :
    (finProdFinEquiv (m := 2) (n := 2)).symm 0 = (0, 0) := by
  decide

private lemma finProdFinEquiv_symm_one :
    (finProdFinEquiv (m := 2) (n := 2)).symm 1 = (0, 1) := by
  decide

private lemma finProdFinEquiv_symm_two :
    (finProdFinEquiv (m := 2) (n := 2)).symm 2 = (1, 0) := by
  decide

private lemma finProdFinEquiv_symm_three :
    (finProdFinEquiv (m := 2) (n := 2)).symm 3 = (1, 1) := by
  decide

/-- Every Kronecker-square matrix `Papers.arxiv_2607_22620.refuteMat q i` is symmetric. -/
theorem isSymm_refuteMat (q : ℝ) (i : Fin 3) : (refuteMat q i).IsSymm := by
  ext r c
  rw [Matrix.transpose_apply, refuteMat_apply, refuteMat_apply,
    (isSymm_refuteFactor q i).apply ((finProdFinEquiv (m := 2) (n := 2)).symm c).1,
    (isSymm_refuteFactor q i).apply ((finProdFinEquiv (m := 2) (n := 2)).symm c).2]

/-- For $q \in (0, 1]$, every Kronecker-square matrix `Papers.arxiv_2607_22620.refuteMat q i` is
positive definite. -/
theorem posDef_refuteMat {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (i : Fin 3) :
    (refuteMat q i).PosDef := by
  rw [refuteMat_def, Matrix.reindex_apply]
  exact ((posDef_refuteFactor hq i).kronecker (posDef_refuteFactor hq i)).submatrix
    (finProdFinEquiv (m := 2) (n := 2)).symm.injective

/-- For $q \in [0, 1]$, every Kronecker-square matrix `Papers.arxiv_2607_22620.refuteMat q i`
satisfies the two-sided Loewner conditioning bounds $q^2 I_4 \preceq A_i(q) \preceq I_4$. -/
theorem refuteMat_loewner_bounds {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    (q ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ≤ refuteMat q i ∧ refuteMat q i ≤ 1 := by
  obtain ⟨hloB, hhiB⟩ := refuteFactor_loewner_bounds hq i
  have hBq_psd : (refuteFactor q i - q • 1).PosSemidef := Matrix.le_iff.mp hloB
  have h1B_psd : (1 - refuteFactor q i).PosSemidef := Matrix.le_iff.mp hhiB
  have hB_psd : (refuteFactor q i).PosSemidef := posSemidef_refuteFactor hq i
  have hq1_psd : (q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := PosSemidef.one.smul hq.1
  have hone4 :
      (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        Matrix.submatrix ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm := by
    rw [Matrix.one_kronecker_one]
    ext r c
    simp [Matrix.one_apply, (finProdFinEquiv (m := 2) (n := 2)).symm.injective.eq_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsub :
        refuteMat q i - (q ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
          Matrix.submatrix
            ((refuteFactor q i - q • 1) ⊗ₖ refuteFactor q i +
              (q • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ (refuteFactor q i - q • 1))
            (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm := by
      rw [refuteMat_def, Matrix.reindex_apply, hone4]
      ext r c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    rw [hsub, posSemidef_submatrix_equiv]
    exact (hBq_psd.kronecker hB_psd).add (hq1_psd.kronecker hBq_psd)
  · rw [Matrix.le_iff]
    have hsub :
        (1 : Matrix (Fin 4) (Fin 4) ℝ) - refuteMat q i =
          Matrix.submatrix
            ((1 - refuteFactor q i) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
              refuteFactor q i ⊗ₖ (1 - refuteFactor q i))
            (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm := by
      rw [refuteMat_def, Matrix.reindex_apply, hone4]
      ext r c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
      ring
    rw [hsub, posSemidef_submatrix_equiv]
    exact (h1B_psd.kronecker PosSemidef.one).add (hB_psd.kronecker h1B_psd)

/-! ### Simultaneous Similarity Basis and Eigenvalue Polynomials -/

/-- Explicit conjugate matrix $V^{-1} A_0(q) V$. -/
private noncomputable def conjRefuteZero (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(q ^ 2 + 1) / 2, (1 - q ^ 2) / 2, 0, 0],
      ![(1 - q ^ 2) / 2, (q ^ 2 + 1) / 2, 0, 0],
      ![0, 0, q, 0],
      ![0, 0, 0, q]]

/-- Explicit conjugate matrix $V^{-1} A_1(q) V$. -/
private noncomputable def conjRefuteOne (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt 3
  Matrix.of
    ![![(q ^ 2 + 1) / 2, (q ^ 2 - 1) / 4, s * (1 - q ^ 2) / 4, 0],
      ![(q ^ 2 - 1) / 4, (q ^ 2 + 6 * q + 1) / 8, s * (-q ^ 2 + 2 * q - 1) / 8, 0],
      ![s * (1 - q ^ 2) / 4, s * (-q ^ 2 + 2 * q - 1) / 8, (3 * q ^ 2 + 2 * q + 3) / 8, 0],
      ![0, 0, 0, q]]

/-- Explicit conjugate matrix $V^{-1} A_2(q) V$. -/
private noncomputable def conjRefuteTwo (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt 3
  Matrix.of
    ![![(q ^ 2 + 1) / 2, (q ^ 2 - 1) / 4, s * (q ^ 2 - 1) / 4, 0],
      ![(q ^ 2 - 1) / 4, (q ^ 2 + 6 * q + 1) / 8, s * (q ^ 2 - 2 * q + 1) / 8, 0],
      ![s * (q ^ 2 - 1) / 4, s * (q ^ 2 - 2 * q + 1) / 8, (3 * q ^ 2 + 2 * q + 3) / 8, 0],
      ![0, 0, 0, q]]

private noncomputable def conjRefute (q : ℝ) : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => conjRefuteZero q
  | 1 => conjRefuteOne q
  | 2 => conjRefuteTwo q

private lemma isSymm_conjRefute (q : ℝ) (i : Fin 3) : (conjRefute q i).IsSymm := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [conjRefute, conjRefuteZero, conjRefuteOne, conjRefuteTwo, fin4_two, fin4_three]

/-- Orthogonal-up-to-scale change-of-basis matrix decomposing
$\mathbb{R}^4 = \mathbb{R}^2 \otimes \mathbb{R}^2$ into three symmetric tensor coordinates and one
antisymmetric tensor coordinate. -/
private def refuteBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, -1], ![1, -1, 0, 0]]

/-- Explicit two-sided inverse $\frac{1}{2} V^\top$ of `refuteBasis`. -/
private noncomputable def refuteBasisInv : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • refuteBasisᵀ

private lemma refuteBasisInv_mul_refuteBasis :
    refuteBasisInv * refuteBasis = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [refuteBasisInv, refuteBasis, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

private lemma refuteBasis_mul_refuteBasisInv :
    refuteBasis * refuteBasisInv = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [refuteBasisInv, refuteBasis, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

private lemma charpoly_conj_refuteBasis (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (refuteBasisInv * M * refuteBasis).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, refuteBasis_mul_refuteBasisInv, Matrix.one_mul]

private lemma conj_refuteMat_eq (q : ℝ) (i : Fin 3) :
    refuteBasisInv * refuteMat q i * refuteBasis = conjRefute q i := by
  ext r c
  fin_cases i
  · rw [Fin.zero_eta]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, conjRefute,
        conjRefuteZero, refuteBasisInv, refuteBasis, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, refuteMat_apply,
        finProdFinEquiv_symm_zero, finProdFinEquiv_symm_one, finProdFinEquiv_symm_two,
        finProdFinEquiv_symm_three, refuteFactor_apply, Matrix.one_apply, refuteProj_apply,
        refuteVec_zero_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num <;> ring
  · rw [Fin.mk_one]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, conjRefute,
        conjRefuteOne, refuteBasisInv, refuteBasis, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, refuteMat_apply,
        finProdFinEquiv_symm_zero, finProdFinEquiv_symm_one, finProdFinEquiv_symm_two,
        finProdFinEquiv_symm_three, refuteFactor_apply, Matrix.one_apply, refuteProj_apply,
        refuteVec_one_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num <;>
      ring_nf <;>
      simp only [pow_four_sqrt_three, pow_three_sqrt_three, sq_sqrt_three] <;>
      ring
  · rw [fin3_two]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, conjRefute,
        conjRefuteTwo, refuteBasisInv, refuteBasis, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, refuteMat_apply,
        finProdFinEquiv_symm_zero, finProdFinEquiv_symm_one, finProdFinEquiv_symm_two,
        finProdFinEquiv_symm_three, refuteFactor_apply, Matrix.one_apply, refuteProj_apply,
        refuteVec_two_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num <;>
      ring_nf <;>
      simp only [pow_four_sqrt_three, pow_three_sqrt_three, sq_sqrt_three] <;>
      ring

/-- For every $q \ne 1$, the Kronecker-square matrices `refuteMat q 0` and `refuteMat q 1` do not
commute. -/
theorem refuteMat_zero_mul_one_ne {q : ℝ} (hq : q ≠ 1) :
    refuteMat q 0 * refuteMat q 1 ≠ refuteMat q 1 * refuteMat q 0 := by
  intro h
  have hconj : conjRefute q 0 * conjRefute q 1 = conjRefute q 1 * conjRefute q 0 := by
    rw [← conj_refuteMat_eq, ← conj_refuteMat_eq]
    calc
      refuteBasisInv * refuteMat q 0 * refuteBasis *
          (refuteBasisInv * refuteMat q 1 * refuteBasis)
        = refuteBasisInv * (refuteMat q 0 * (refuteBasis * refuteBasisInv) * refuteMat q 1) *
            refuteBasis := by simp only [Matrix.mul_assoc]
      _ = refuteBasisInv * (refuteMat q 0 * refuteMat q 1) * refuteBasis := by
            rw [refuteBasis_mul_refuteBasisInv, Matrix.mul_one]
      _ = refuteBasisInv * (refuteMat q 1 * refuteMat q 0) * refuteBasis := by rw [h]
      _ = refuteBasisInv * (refuteMat q 1 * (refuteBasis * refuteBasisInv) * refuteMat q 0) *
            refuteBasis := by rw [refuteBasis_mul_refuteBasisInv, Matrix.mul_one]
      _ = refuteBasisInv * refuteMat q 1 * refuteBasis *
            (refuteBasisInv * refuteMat q 0 * refuteBasis) := by simp only [Matrix.mul_assoc]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  by_cases hqneg : q = -1
  · subst hqneg
    have h12 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 2) hconj
    simp only [Fin.isValue, conjRefute, conjRefuteZero, conjRefuteOne, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h12
    have hzero : Real.sqrt 3 = 0 := by linarith
    exact hs3 hzero
  · have hadd : 1 + q ≠ 0 := fun h0 ↦ hqneg (by linarith)
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 1) hconj
    simp only [Fin.isValue, conjRefute, conjRefuteZero, conjRefuteOne, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h01
    have hdiff : (3 : ℝ) / 16 * (1 - q) ^ 3 * (1 + q) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · norm_num at h11
      · exact hsub ((pow_eq_zero_iff (by norm_num)).mp h12)
    · exact hadd h2

/-- Characteristic polynomial $(X - 1)(X - q)^2(X - q^2)$ of each Kronecker-square matrix
`Papers.arxiv_2607_22620.refuteMat q i`. -/
theorem charpoly_refuteMat (q : ℝ) (i : Fin 3) :
    (refuteMat q i).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C q) ^ 2 *
        (Polynomial.X - Polynomial.C (q ^ 2)) := by
  rw [refuteMat_def, Matrix.charpoly_reindex]
  have hW :
      (planarBasis i ⊗ₖ planarBasis i) * ((planarBasis i)ᵀ ⊗ₖ (planarBasis i)ᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, planarBasis_mul_transpose, Matrix.one_kronecker_one]
  have hcp :
      (((planarBasis i)ᵀ ⊗ₖ (planarBasis i)ᵀ) * (refuteFactor q i ⊗ₖ refuteFactor q i) *
          (planarBasis i ⊗ₖ planarBasis i)).charpoly =
        (refuteFactor q i ⊗ₖ refuteFactor q i).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hkdiag :
      ((planarBasis i)ᵀ ⊗ₖ (planarBasis i)ᵀ) * (refuteFactor q i ⊗ₖ refuteFactor q i) *
          (planarBasis i ⊗ₖ planarBasis i) =
        Matrix.diagonal fun p : Fin 2 × Fin 2 ↦ (![1, q] p.1) * (![1, q] p.2) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      transpose_planarBasis_mul_refuteFactor, Matrix.diagonal_kronecker_diagonal]
  rw [← hcp, hkdiag, Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    one_mul, Polynomial.C_1, ← sq]
  ring

/-- Principal eigenvalue polynomial
$\lambda_{\mathrm{RS}}(q) =
\bigl(\frac{q^6 - 6 q^5 + 15 q^4 + 12 q^3 + 15 q^2 - 6 q + 1}{32}\bigr)^2$
of the two-epoch random-reshuffle operator $W_{\mathrm{RS}}$ on
`Papers.arxiv_2607_22620.refuteMat q`. -/
noncomputable def lamRS (q : ℝ) : ℝ :=
  ((q ^ 6 - 6 * q ^ 5 + 15 * q ^ 4 + 12 * q ^ 3 + 15 * q ^ 2 - 6 * q + 1) / 32) ^ 2

/-- Definitional expansion of `Papers.arxiv_2607_22620.lamRS`. -/
theorem lamRS_def (q : ℝ) :
    lamRS q =
      ((q ^ 6 - 6 * q ^ 5 + 15 * q ^ 4 + 12 * q ^ 3 + 15 * q ^ 2 - 6 * q + 1) / 32) ^ 2 := by
  rfl

/-- Doubly degenerate eigenvalue polynomial
$\mu_{\mathrm{RS}}(q) = \frac{(q + 1)^4 (q^4 + 4 q^3 - 42 q^2 + 4 q + 1)^2}{16384}$
of the two-epoch random-reshuffle operator $W_{\mathrm{RS}}$ on
`Papers.arxiv_2607_22620.refuteMat q`. -/
noncomputable def muRS (q : ℝ) : ℝ :=
  (q + 1) ^ 4 * (q ^ 4 + 4 * q ^ 3 - 42 * q ^ 2 + 4 * q + 1) ^ 2 / 16384

/-- Definitional expansion of `Papers.arxiv_2607_22620.muRS`. -/
theorem muRS_def (q : ℝ) :
    muRS q = (q + 1) ^ 4 * (q ^ 4 + 4 * q ^ 3 - 42 * q ^ 2 + 4 * q + 1) ^ 2 / 16384 := by
  rfl

/-- Principal symmetric-subspace eigenvalue polynomial $\lambda_{\mathrm{SS}}(q)$ of the two-epoch
single-shuffle operator $W_{\mathrm{SS}}$ on `Papers.arxiv_2607_22620.refuteMat q`. -/
noncomputable def lamSS (q : ℝ) : ℝ :=
  (q ^ 12 - 24 * q ^ 11 + 186 * q ^ 10 - 504 * q ^ 9 + 399 * q ^ 8 + 528 * q ^ 7 +
      876 * q ^ 6 + 528 * q ^ 5 + 399 * q ^ 4 - 504 * q ^ 3 + 186 * q ^ 2 - 24 * q + 1) / 2048

/-- Definitional expansion of `Papers.arxiv_2607_22620.lamSS`. -/
theorem lamSS_def (q : ℝ) :
    lamSS q =
      (q ^ 12 - 24 * q ^ 11 + 186 * q ^ 10 - 504 * q ^ 9 + 399 * q ^ 8 + 528 * q ^ 7 +
          876 * q ^ 6 + 528 * q ^ 5 + 399 * q ^ 4 - 504 * q ^ 3 + 186 * q ^ 2 - 24 * q + 1) /
        2048 := by
  rfl

/-- Doubly degenerate eigenvalue polynomial $\mu_{\mathrm{SS}}(q)$ of the two-epoch single-shuffle
operator $W_{\mathrm{SS}}$ on `Papers.arxiv_2607_22620.refuteMat q`. -/
noncomputable def muSS (q : ℝ) : ℝ :=
  -(q ^ 12 - 12 * q ^ 11 - 78 * q ^ 10 + 1188 * q ^ 9 - 2001 * q ^ 8 - 1176 * q ^ 7 -
      4036 * q ^ 6 - 1176 * q ^ 5 - 2001 * q ^ 4 + 1188 * q ^ 3 - 78 * q ^ 2 - 12 * q + 1) /
    8192

/-- Definitional expansion of `Papers.arxiv_2607_22620.muSS`. -/
theorem muSS_def (q : ℝ) :
    muSS q =
      -(q ^ 12 - 12 * q ^ 11 - 78 * q ^ 10 + 1188 * q ^ 9 - 2001 * q ^ 8 - 1176 * q ^ 7 -
          4036 * q ^ 6 - 1176 * q ^ 5 - 2001 * q ^ 4 + 1188 * q ^ 3 - 78 * q ^ 2 - 12 * q + 1) /
        8192 := by
  rfl

private noncomputable def rLam (q : ℝ) : ℝ :=
  (q ^ 6 - 6 * q ^ 5 + 15 * q ^ 4 + 12 * q ^ 3 + 15 * q ^ 2 - 6 * q + 1) / 32

private noncomputable def rMu (q : ℝ) : ℝ :=
  -(q + 1) ^ 2 * (q ^ 4 + 4 * q ^ 3 - 42 * q ^ 2 + 4 * q + 1) / 128

private lemma sq_rLam (q : ℝ) : rLam q ^ 2 = lamRS q := by
  rfl

private lemma sq_rMu (q : ℝ) : rMu q ^ 2 = muRS q := by
  rw [rMu, muRS_def]
  ring

private lemma sum_perm_fin_three {M : Type*} [AddCommMonoid M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ σ : Equiv.Perm (Fin 3), f (σ 0) (σ 1) (σ 2)) =
      f 0 1 2 + f 0 2 1 + f 1 0 2 + f 1 2 0 + f 2 0 1 + f 2 1 0 := by
  have heq :
      (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
          Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by
    decide
  rw [heq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h0 : (1 : Equiv.Perm (Fin 3)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
  have h1 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
  have h3 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
      (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have h4 : (Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
      (Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 0 ∧
      (Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  have h5 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
    h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2]
  abel

private lemma conj_permProd_refuteMat (q : ℝ) (σ : Equiv.Perm (Fin 3)) :
    refuteBasisInv * permProd (refuteMat q) σ * refuteBasis =
      conjRefute q (σ 0) * conjRefute q (σ 1) * conjRefute q (σ 2) := by
  rw [permProd_fin_three, ← conj_refuteMat_eq, ← conj_refuteMat_eq, ← conj_refuteMat_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc refuteBasis refuteBasisInv, refuteBasis_mul_refuteBasisInv, Matrix.one_mul,
    ← Matrix.mul_assoc refuteBasis refuteBasisInv, refuteBasis_mul_refuteBasisInv, Matrix.one_mul]

private lemma conj_permProd_sq_refuteMat (q : ℝ) (σ : Equiv.Perm (Fin 3)) :
    refuteBasisInv * (permProd (refuteMat q) σ ^ 2) * refuteBasis =
      (conjRefute q (σ 0) * conjRefute q (σ 1) * conjRefute q (σ 2)) ^ 2 := by
  rw [sq, sq, ← conj_permProd_refuteMat]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc refuteBasis refuteBasisInv, refuteBasis_mul_refuteBasisInv, Matrix.one_mul]

/-- Sign-flip involution $\mathrm{diag}(1, 1, -1, 1)$ exchanging `conjRefute q 1` and
`conjRefute q 2` while fixing `conjRefute q 0`. -/
private def signFlip : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, -1, 1]

private lemma signFlip_mul_self : signFlip * signFlip = 1 := by
  rw [signFlip, Matrix.diagonal_mul_diagonal]
  ext r c
  fin_cases r <;> fin_cases c <;> simp

private lemma signFlip_conj_zero (q : ℝ) :
    signFlip * conjRefute q 0 * signFlip = conjRefute q 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [signFlip, conjRefute, conjRefuteZero, Matrix.mul_apply, Fin.sum_univ_four, fin4_two,
      fin4_three]

private lemma signFlip_conj_one (q : ℝ) :
    signFlip * conjRefute q 1 * signFlip = conjRefute q 2 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [signFlip, conjRefute, conjRefuteOne, conjRefuteTwo, Matrix.mul_apply, Fin.sum_univ_four,
      fin4_two, fin4_three] <;>
    ring

private lemma signFlip_conj_two (q : ℝ) :
    signFlip * conjRefute q 2 * signFlip = conjRefute q 1 := by
  rw [← signFlip_conj_one]
  simp only [Matrix.mul_assoc]
  rw [signFlip_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, signFlip_mul_self, Matrix.one_mul]

/-- Explicit polynomial entries of the conjugated triple product $M_0 M_1 M_2$. -/
private noncomputable def word012 (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt 3
  Matrix.of
    ![![(q ^ 6 - 6 * q ^ 5 + 15 * q ^ 4 + 12 * q ^ 3 + 15 * q ^ 2 - 6 * q + 1) / 32,
        (q ^ 6 - 3 * q ^ 4 + 3 * q ^ 2 - 1) / 64,
        s * (q ^ 6 - 8 * q ^ 5 + 13 * q ^ 4 - 13 * q ^ 2 + 8 * q - 1) / 64, 0],
      ![(-q ^ 6 + 6 * q ^ 5 - 9 * q ^ 4 + 9 * q ^ 2 - 6 * q + 1) / 32,
        (-q ^ 6 + 9 * q ^ 4 + 48 * q ^ 3 + 9 * q ^ 2 - 1) / 64,
        s * (-q ^ 6 + 8 * q ^ 5 - 7 * q ^ 4 - 7 * q ^ 2 + 8 * q - 1) / 64, 0],
      ![s * (-q ^ 5 + 2 * q ^ 4 - 2 * q ^ 2 + q) / 16,
        s * (-q ^ 5 - 4 * q ^ 4 + 10 * q ^ 3 - 4 * q ^ 2 - q) / 32,
        (-3 * q ^ 5 + 12 * q ^ 4 + 14 * q ^ 3 + 12 * q ^ 2 - 3 * q) / 32, 0],
      ![0, 0, 0, q ^ 3]]

/-- Explicit polynomial entries of the conjugated triple product $M_1 M_0 M_2$. -/
private noncomputable def word102 (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt 3
  Matrix.of
    ![![(q ^ 6 - 6 * q ^ 5 + 15 * q ^ 4 + 12 * q ^ 3 + 15 * q ^ 2 - 6 * q + 1) / 32,
        (q ^ 6 - 12 * q ^ 5 + 21 * q ^ 4 - 21 * q ^ 2 + 12 * q - 1) / 64,
        s * (q ^ 6 - 4 * q ^ 5 + 5 * q ^ 4 - 5 * q ^ 2 + 4 * q - 1) / 64, 0],
      ![(q ^ 6 - 12 * q ^ 5 + 21 * q ^ 4 - 21 * q ^ 2 + 12 * q - 1) / 64,
        (q ^ 6 - 18 * q ^ 5 + 63 * q ^ 4 + 36 * q ^ 3 + 63 * q ^ 2 - 18 * q + 1) / 128,
        s * (q ^ 6 - 10 * q ^ 5 - q ^ 4 + 20 * q ^ 3 - q ^ 2 - 10 * q + 1) / 128, 0],
      ![s * (-q ^ 6 + 4 * q ^ 5 - 5 * q ^ 4 + 5 * q ^ 2 - 4 * q + 1) / 64,
        s * (-q ^ 6 + 10 * q ^ 5 + q ^ 4 - 20 * q ^ 3 + q ^ 2 + 10 * q - 1) / 128,
        (-3 * q ^ 6 + 6 * q ^ 5 + 3 * q ^ 4 + 116 * q ^ 3 + 3 * q ^ 2 + 6 * q - 3) / 128, 0],
      ![0, 0, 0, q ^ 3]]

/-- Explicit polynomial entries of $(M_0 M_1 M_2)^2$. -/
private noncomputable def word012Sq (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt 3
  Matrix.of
    ![![(q ^ 12 - 24 * q ^ 11 + 186 * q ^ 10 - 504 * q ^ 9 + 399 * q ^ 8 + 528 * q ^ 7 +
          876 * q ^ 6 + 528 * q ^ 5 + 399 * q ^ 4 - 504 * q ^ 3 + 186 * q ^ 2 - 24 * q + 1) /
          2048,
        (q ^ 12 - 18 * q ^ 11 + 60 * q ^ 10 + 282 * q ^ 9 - 891 * q ^ 8 + 780 * q ^ 7 -
          780 * q ^ 5 + 891 * q ^ 4 - 282 * q ^ 3 - 60 * q ^ 2 + 18 * q - 1) / 4096,
        s * (q ^ 12 - 26 * q ^ 11 + 220 * q ^ 10 - 638 * q ^ 9 + 325 * q ^ 8 + 508 * q ^ 7 -
          508 * q ^ 5 - 325 * q ^ 4 + 638 * q ^ 3 - 220 * q ^ 2 + 26 * q - 1) / 4096, 0],
      ![(-q ^ 12 + 24 * q ^ 11 - 180 * q ^ 10 + 408 * q ^ 9 - 21 * q ^ 8 - 576 * q ^ 7 +
          576 * q ^ 5 + 21 * q ^ 4 - 408 * q ^ 3 + 180 * q ^ 2 - 24 * q + 1) / 2048,
        (-q ^ 12 + 18 * q ^ 11 - 54 * q ^ 10 - 342 * q ^ 9 + 801 * q ^ 8 + 324 * q ^ 7 +
          2604 * q ^ 6 + 324 * q ^ 5 + 801 * q ^ 4 - 342 * q ^ 3 - 54 * q ^ 2 + 18 * q - 1) /
          4096,
        s * (-q ^ 12 + 26 * q ^ 11 - 214 * q ^ 10 + 530 * q ^ 9 + 161 * q ^ 8 - 556 * q ^ 7 +
          108 * q ^ 6 - 556 * q ^ 5 + 161 * q ^ 4 + 530 * q ^ 3 - 214 * q ^ 2 + 26 * q - 1) /
          4096, 0],
      ![s * (-q ^ 11 + 20 * q ^ 10 - 115 * q ^ 9 + 152 * q ^ 8 - 34 * q ^ 7 + 34 * q ^ 5 -
          152 * q ^ 4 + 115 * q ^ 3 - 20 * q ^ 2 + q) / 1024,
        s * (-q ^ 11 + 14 * q ^ 10 - 13 * q ^ 9 - 280 * q ^ 8 + 14 * q ^ 7 + 532 * q ^ 6 +
          14 * q ^ 5 - 280 * q ^ 4 - 13 * q ^ 3 + 14 * q ^ 2 - q) / 2048,
        (-3 * q ^ 11 + 66 * q ^ 10 - 423 * q ^ 9 + 600 * q ^ 8 + 426 * q ^ 7 + 716 * q ^ 6 +
          426 * q ^ 5 + 600 * q ^ 4 - 423 * q ^ 3 + 66 * q ^ 2 - 3 * q) / 2048, 0],
      ![0, 0, 0, q ^ 6]]

/-- Explicit polynomial entries of $(M_1 M_0 M_2)^2$. -/
private noncomputable def word102Sq (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt 3
  Matrix.of
    ![![(q ^ 12 - 24 * q ^ 11 + 186 * q ^ 10 - 504 * q ^ 9 + 399 * q ^ 8 + 528 * q ^ 7 +
          876 * q ^ 6 + 528 * q ^ 5 + 399 * q ^ 4 - 504 * q ^ 3 + 186 * q ^ 2 - 24 * q + 1) /
          2048,
        (q ^ 12 - 30 * q ^ 11 + 300 * q ^ 10 - 1098 * q ^ 9 + 933 * q ^ 8 + 372 * q ^ 7 -
          372 * q ^ 5 - 933 * q ^ 4 + 1098 * q ^ 3 - 300 * q ^ 2 + 30 * q - 1) / 4096,
        s * (q ^ 12 - 22 * q ^ 11 + 140 * q ^ 10 - 178 * q ^ 9 - 283 * q ^ 8 + 644 * q ^ 7 -
          644 * q ^ 5 + 283 * q ^ 4 + 178 * q ^ 3 - 140 * q ^ 2 + 22 * q - 1) / 4096, 0],
      ![(q ^ 12 - 30 * q ^ 11 + 300 * q ^ 10 - 1098 * q ^ 9 + 933 * q ^ 8 + 372 * q ^ 7 -
          372 * q ^ 5 - 933 * q ^ 4 + 1098 * q ^ 3 - 300 * q ^ 2 + 30 * q - 1) / 4096,
        (q ^ 12 - 36 * q ^ 11 + 450 * q ^ 10 - 2196 * q ^ 9 + 2799 * q ^ 8 + 2232 * q ^ 7 +
          1692 * q ^ 6 + 2232 * q ^ 5 + 2799 * q ^ 4 - 2196 * q ^ 3 + 450 * q ^ 2 - 36 * q + 1) /
          8192,
        s * (q ^ 12 - 28 * q ^ 11 + 242 * q ^ 10 - 556 * q ^ 9 - 721 * q ^ 8 + 584 * q ^ 7 +
          956 * q ^ 6 + 584 * q ^ 5 - 721 * q ^ 4 - 556 * q ^ 3 + 242 * q ^ 2 - 28 * q + 1) /
          8192, 0],
      ![s * (-q ^ 12 + 22 * q ^ 11 - 140 * q ^ 10 + 178 * q ^ 9 + 283 * q ^ 8 - 644 * q ^ 7 +
          644 * q ^ 5 - 283 * q ^ 4 - 178 * q ^ 3 + 140 * q ^ 2 - 22 * q + 1) / 4096,
        s * (-q ^ 12 + 28 * q ^ 11 - 242 * q ^ 10 + 556 * q ^ 9 + 721 * q ^ 8 - 584 * q ^ 7 -
          956 * q ^ 6 - 584 * q ^ 5 + 721 * q ^ 4 + 556 * q ^ 3 - 242 * q ^ 2 + 28 * q - 1) /
          8192,
        (-3 * q ^ 12 + 60 * q ^ 11 - 294 * q ^ 10 - 180 * q ^ 9 + 1203 * q ^ 8 + 120 * q ^ 7 +
          6380 * q ^ 6 + 120 * q ^ 5 + 1203 * q ^ 4 - 180 * q ^ 3 - 294 * q ^ 2 + 60 * q - 3) /
          8192, 0],
      ![0, 0, 0, q ^ 6]]

private lemma conjRefute_zero_one_two (q : ℝ) :
    conjRefute q 0 * conjRefute q 1 * conjRefute q 2 = word012 q := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, conjRefute,
      conjRefuteZero, conjRefuteOne, conjRefuteTwo, word012, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num <;>
    ring_nf <;>
    simp only [sq_sqrt_three] <;>
    ring

private lemma conjRefute_one_zero_two (q : ℝ) :
    conjRefute q 1 * conjRefute q 0 * conjRefute q 2 = word102 q := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, conjRefute,
      conjRefuteZero, conjRefuteOne, conjRefuteTwo, word102, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num <;>
    ring_nf <;>
    simp only [sq_sqrt_three] <;>
    ring

private lemma sq_word012 (q : ℝ) : word012 q ^ 2 = word012Sq q := by
  rw [sq]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, word012, word012Sq,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num <;>
    ring_nf <;>
    simp only [sq_sqrt_three] <;>
    ring

private lemma sq_word102 (q : ℝ) : word102 q ^ 2 = word102Sq q := by
  rw [sq]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, word102, word102Sq,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num <;>
    ring_nf <;>
    simp only [sq_sqrt_three] <;>
    ring

private lemma conjRefute_zero_two_one (q : ℝ) :
    conjRefute q 0 * conjRefute q 2 * conjRefute q 1 = signFlip * word012 q * signFlip := by
  calc
    conjRefute q 0 * conjRefute q 2 * conjRefute q 1
      = (signFlip * conjRefute q 0 * signFlip) * (signFlip * conjRefute q 1 * signFlip) *
          (signFlip * conjRefute q 2 * signFlip) := by
          rw [signFlip_conj_zero, signFlip_conj_one, signFlip_conj_two]
    _ = signFlip * (conjRefute q 0 * conjRefute q 1 * conjRefute q 2) * signFlip := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc signFlip signFlip, signFlip_mul_self, Matrix.one_mul,
            ← Matrix.mul_assoc signFlip signFlip, signFlip_mul_self, Matrix.one_mul]
    _ = signFlip * word012 q * signFlip := by rw [conjRefute_zero_one_two]

private lemma conjRefute_two_zero_one (q : ℝ) :
    conjRefute q 2 * conjRefute q 0 * conjRefute q 1 = signFlip * word102 q * signFlip := by
  calc
    conjRefute q 2 * conjRefute q 0 * conjRefute q 1
      = (signFlip * conjRefute q 1 * signFlip) * (signFlip * conjRefute q 0 * signFlip) *
          (signFlip * conjRefute q 2 * signFlip) := by
          rw [signFlip_conj_one, signFlip_conj_zero, signFlip_conj_two]
    _ = signFlip * (conjRefute q 1 * conjRefute q 0 * conjRefute q 2) * signFlip := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc signFlip signFlip, signFlip_mul_self, Matrix.one_mul,
            ← Matrix.mul_assoc signFlip signFlip, signFlip_mul_self, Matrix.one_mul]
    _ = signFlip * word102 q * signFlip := by rw [conjRefute_one_zero_two]

private lemma conjRefute_two_one_zero (q : ℝ) :
    conjRefute q 2 * conjRefute q 1 * conjRefute q 0 = (word012 q)ᵀ := by
  rw [← conjRefute_zero_one_two]
  simp only [Matrix.transpose_mul, (isSymm_conjRefute q 0).eq, (isSymm_conjRefute q 1).eq,
    (isSymm_conjRefute q 2).eq, Matrix.mul_assoc]

private lemma conjRefute_one_two_zero (q : ℝ) :
    conjRefute q 1 * conjRefute q 2 * conjRefute q 0 = signFlip * (word012 q)ᵀ * signFlip := by
  have htr :
      (conjRefute q 0 * conjRefute q 2 * conjRefute q 1)ᵀ =
        conjRefute q 1 * conjRefute q 2 * conjRefute q 0 := by
    simp only [Matrix.transpose_mul, (isSymm_conjRefute q 0).eq, (isSymm_conjRefute q 1).eq,
      (isSymm_conjRefute q 2).eq, Matrix.mul_assoc]
  rw [← htr, conjRefute_zero_two_one]
  have hsf : signFlipᵀ = signFlip := isSymm_diagonal _
  simp only [Matrix.transpose_mul, hsf, Matrix.mul_assoc]

private lemma sq_signFlip_conj (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (signFlip * M * signFlip) ^ 2 = signFlip * (M ^ 2) * signFlip := by
  rw [sq, sq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc signFlip signFlip, signFlip_mul_self, Matrix.one_mul]

private lemma conj_shufAvg_refuteMat (q : ℝ) :
    refuteBasisInv * shufAvg (refuteMat q) * refuteBasis =
      Matrix.diagonal ![rLam q, rMu q, rMu q, q ^ 3] := by
  rw [shufAvg_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [conj_permProd_refuteMat]
  rw [sum_perm_fin_three fun a b c ↦ conjRefute q a * conjRefute q b * conjRefute q c,
    conjRefute_zero_one_two, conjRefute_zero_two_one, conjRefute_one_zero_two,
    conjRefute_one_two_zero, conjRefute_two_zero_one, conjRefute_two_one_zero]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, Matrix.smul_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, signFlip,
      word012, word102, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, rLam, rMu, smul_eq_mul] <;>
    norm_num <;>
    ring

private lemma conj_randomReshuffleOp_refuteMat (q : ℝ) :
    refuteBasisInv * randomReshuffleOp (refuteMat q) 2 * refuteBasis =
      Matrix.diagonal ![lamRS q, muRS q, muRS q, q ^ 6] := by
  rw [randomReshuffleOp_def, sq]
  have hmul :
      refuteBasisInv * (shufAvg (refuteMat q) * shufAvg (refuteMat q)) * refuteBasis =
        (refuteBasisInv * shufAvg (refuteMat q) * refuteBasis) *
          (refuteBasisInv * shufAvg (refuteMat q) * refuteBasis) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc refuteBasis refuteBasisInv, refuteBasis_mul_refuteBasisInv,
      Matrix.one_mul]
  rw [hmul, conj_shufAvg_refuteMat, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · simp [← sq, sq_rLam]
  · simp [← sq, sq_rMu]
  · rw [fin4_two]
    simp [← sq, sq_rMu]
  · rw [fin4_three]
    simp only [Fin.isValue, Matrix.cons_val]
    ring

private lemma conj_singleShuffleOp_refuteMat (q : ℝ) :
    refuteBasisInv * singleShuffleOp (refuteMat q) 2 * refuteBasis =
      Matrix.diagonal ![lamSS q, muSS q, muSS q, q ^ 6] := by
  rw [singleShuffleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [conj_permProd_sq_refuteMat]
  rw [sum_perm_fin_three fun a b c ↦ (conjRefute q a * conjRefute q b * conjRefute q c) ^ 2,
    conjRefute_zero_one_two, conjRefute_zero_two_one, conjRefute_one_zero_two,
    conjRefute_one_two_zero, conjRefute_two_zero_one, conjRefute_two_one_zero,
    sq_signFlip_conj, sq_signFlip_conj, sq_signFlip_conj, ← Matrix.transpose_pow, sq_word012,
    sq_word102]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, fin4_two, fin4_three, Matrix.smul_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, signFlip,
      word012Sq, word102Sq, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, lamSS_def, muSS_def, smul_eq_mul] <;>
    norm_num <;>
    ring

/-- Characteristic polynomial of the two-epoch random-reshuffle operator
`randomReshuffleOp (refuteMat q) 2`, factoring with roots `lamRS q`, `muRS q` (multiplicity `2`),
and `q ^ 6`. -/
theorem charpoly_randomReshuffleOp_refuteMat (q : ℝ) :
    (randomReshuffleOp (refuteMat q) 2).charpoly =
      (Polynomial.X - Polynomial.C (lamRS q)) *
        (Polynomial.X - Polynomial.C (muRS q)) ^ 2 *
        (Polynomial.X - Polynomial.C (q ^ 6)) := by
  rw [← charpoly_conj_refuteBasis, conj_randomReshuffleOp_refuteMat, Matrix.charpoly_diagonal,
    Fin.prod_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Characteristic polynomial of the two-epoch single-shuffle operator
`singleShuffleOp (refuteMat q) 2`, factoring with roots `lamSS q`, `muSS q` (multiplicity `2`),
and `q ^ 6`. -/
theorem charpoly_singleShuffleOp_refuteMat (q : ℝ) :
    (singleShuffleOp (refuteMat q) 2).charpoly =
      (Polynomial.X - Polynomial.C (lamSS q)) *
        (Polynomial.X - Polynomial.C (muSS q)) ^ 2 *
        (Polynomial.X - Polynomial.C (q ^ 6)) := by
  rw [← charpoly_conj_refuteBasis, conj_singleShuffleOp_refuteMat, Matrix.charpoly_diagonal,
    Fin.prod_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact polynomial factorization of $\lambda_{\mathrm{RS}}(q) - q^6$. -/
theorem lamRS_sub_pow_six (q : ℝ) :
    lamRS q - q ^ 6 =
      (1 - q) ^ 6 * (q + 1) ^ 2 * (q ^ 4 - 8 * q ^ 3 + 30 * q ^ 2 - 8 * q + 1) / 1024 := by
  rw [lamRS_def]
  ring

/-- Exact polynomial factorization of $\lambda_{\mathrm{RS}}(q) - \mu_{\mathrm{RS}}(q)$. -/
theorem lamRS_sub_muRS (q : ℝ) :
    lamRS q - muRS q =
      (1 - q) ^ 4 * (5 * q ^ 2 + 2 * q + 5) *
        (3 * q ^ 6 - 30 * q ^ 5 + 93 * q ^ 4 + 124 * q ^ 3 + 93 * q ^ 2 - 30 * q + 3) /
        16384 := by
  rw [lamRS_def, muRS_def]
  ring

/-- Sum-of-squares identity for the quartic cofactor $q^4 - 8 q^3 + 30 q^2 - 8 q + 1$. -/
theorem cofactor_one_sos (q : ℝ) :
    q ^ 4 - 8 * q ^ 3 + 30 * q ^ 2 - 8 * q + 1 = (q ^ 2 - 4 * q + 1) ^ 2 + 12 * q ^ 2 := by
  ring

/-- Sum-of-squares decomposition for the sextic cofactor
$3 q^6 - 30 q^5 + 93 q^4 + 124 q^3 + 93 q^2 - 30 q + 3$. -/
theorem cofactor_two_sos (q : ℝ) :
    3 * q ^ 6 - 30 * q ^ 5 + 93 * q ^ 4 + 124 * q ^ 3 + 93 * q ^ 2 - 30 * q + 3 =
      3 * q ^ 4 * ((q - 5) ^ 2 + 6) + 124 * q ^ 3 + 3 * (31 * q ^ 2 - 10 * q + 1) := by
  ring

/-- For every real $q$, $\lambda_{\mathrm{RS}}(q) \ge q^6$. -/
theorem pow_six_le_lamRS (q : ℝ) : q ^ 6 ≤ lamRS q := by
  suffices 0 ≤ lamRS q - q ^ 6 by linarith
  rw [lamRS_sub_pow_six, cofactor_one_sos]
  positivity

/-- For every $q \ge 0$, $\mu_{\mathrm{RS}}(q) \le \lambda_{\mathrm{RS}}(q)$. -/
theorem muRS_le_lamRS {q : ℝ} (hq : 0 ≤ q) : muRS q ≤ lamRS q := by
  suffices 0 ≤ lamRS q - muRS q by linarith
  rw [lamRS_sub_muRS, cofactor_two_sos]
  have hquad : 0 < 31 * q ^ 2 - 10 * q + 1 := by
    have hsq : 31 * q ^ 2 - 10 * q + 1 = 31 * (q - 5 / 31) ^ 2 + 6 / 31 := by ring
    rw [hsq]
    positivity
  positivity

private lemma conj_refuteBasis_posSemidef_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (refuteBasisInv * M * refuteBasis).PosSemidef ↔ M.PosSemidef := by
  have hbinvt : refuteBasisᴴ = (2 : ℝ) • refuteBasisInv := by
    rw [conjTranspose_eq_transpose_of_trivial, refuteBasisInv, smul_smul]
    norm_num
  constructor
  · intro h
    have h1 := h.mul_mul_conjTranspose_same refuteBasis
    rw [hbinvt] at h1
    have h2 :
        refuteBasis * (refuteBasisInv * M * refuteBasis) * ((2 : ℝ) • refuteBasisInv) =
          (2 : ℝ) • M := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
      rw [refuteBasis_mul_refuteBasisInv, Matrix.mul_one, ← Matrix.mul_assoc,
        refuteBasis_mul_refuteBasisInv, Matrix.one_mul]
    rw [h2] at h1
    have hhalf := h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [smul_smul] at hhalf
    simpa only [(by norm_num : (1 / 2 : ℝ) * 2 = 1), one_smul] using hhalf
  · intro h
    have h3 := h.conjTranspose_mul_mul_same ((1 / 2 : ℝ) • refuteBasis)
    have h4 :
        ((1 / 2 : ℝ) • refuteBasis)ᴴ * M * ((1 / 2 : ℝ) • refuteBasis) =
          (1 / 2 : ℝ) • (refuteBasisInv * M * refuteBasis) := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_smul]
      simp only [refuteBasisInv, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [h4] at h3
    have htwo := h3.smul (by norm_num : (0 : ℝ) ≤ 2)
    rw [smul_smul] at htwo
    simpa only [(by norm_num : (2 : ℝ) * (1 / 2) = 1), one_smul] using htwo

/-- For every $q \ge 0$, the Euclidean spectral norm of the two-epoch random-reshuffle operator
`randomReshuffleOp (refuteMat q) 2` equals `lamRS q`. -/
theorem norm_randomReshuffleOp_refuteMat {q : ℝ} (hq : 0 ≤ q) :
    ‖randomReshuffleOp (refuteMat q) 2‖ = lamRS q := by
  have hsymmA : ∀ i, (refuteMat q i).IsSymm := isSymm_refuteMat q
  have hsymmW : (randomReshuffleOp (refuteMat q) 2).IsSymm :=
    isSymm_randomReshuffleOp hsymmA 2
  have hnonnegW : 0 ≤ randomReshuffleOp (refuteMat q) 2 :=
    randomReshuffleOp_nonneg_of_even hsymmA even_two
  have hlam_nonneg : 0 ≤ lamRS q := by
    rw [lamRS_def]
    positivity
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_nonneg_of_le_smul_one hnonnegW hlam_nonneg ?_
    rw [Matrix.le_iff, ← conj_refuteBasis_posSemidef_iff]
    have hdiag :
        refuteBasisInv * (lamRS q • 1 - randomReshuffleOp (refuteMat q) 2) * refuteBasis =
          Matrix.diagonal
            ![0, lamRS q - muRS q, lamRS q - muRS q, lamRS q - q ^ 6] := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        refuteBasisInv_mul_refuteBasis, conj_randomReshuffleOp_refuteMat]
      ext r c
      fin_cases r <;> fin_cases c <;> simp
    rw [hdiag]
    refine PosSemidef.diagonal fun j ↦ ?_
    fin_cases j
    · exact le_rfl
    · exact sub_nonneg.mpr (muRS_le_lamRS hq)
    · exact sub_nonneg.mpr (muRS_le_lamRS hq)
    · exact sub_nonneg.mpr (pow_six_le_lamRS q)
  · have hroot : (randomReshuffleOp (refuteMat q) 2).charpoly.IsRoot (lamRS q) := by
      rw [Polynomial.IsRoot.def, charpoly_randomReshuffleOp_refuteMat]
      simp
    have habs := IsSymm.abs_le_l2_opNorm_of_isRoot_charpoly hsymmW hroot
    rwa [abs_of_nonneg hlam_nonneg] at habs

/-! ### Quartic Gap Factor and Threshold Root -/

/-- Quartic gap factor $g(q) = 42 q^2 - q^4 - 4 q^3 - 4 q - 1$ governing the sign of
$\lambda_{\mathrm{SS}}(q) - \lambda_{\mathrm{RS}}(q)$. -/
def gapFactor (q : ℝ) : ℝ :=
  42 * q ^ 2 - q ^ 4 - 4 * q ^ 3 - 4 * q - 1

/-- Definitional expansion of `Papers.arxiv_2607_22620.gapFactor`. -/
theorem gapFactor_def (q : ℝ) :
    gapFactor q = 42 * q ^ 2 - q ^ 4 - 4 * q ^ 3 - 4 * q - 1 := by
  rfl

/-- Exact polynomial factorization of the eigenvalue gap
$\lambda_{\mathrm{SS}}(q) - \lambda_{\mathrm{RS}}(q)$. -/
theorem lamSS_sub_lamRS (q : ℝ) :
    lamSS q - lamRS q = (1 - q) ^ 6 * (q + 1) ^ 2 * gapFactor q / 2048 := by
  rw [lamSS_def, lamRS_def, gapFactor_def]
  ring

private lemma continuous_gapFactor : Continuous gapFactor := by
  have heq : gapFactor = fun q : ℝ ↦ 42 * q ^ 2 - q ^ 4 - 4 * q ^ 3 - 4 * q - 1 := rfl
  rw [heq]
  fun_prop

private lemma gapFactor_secant_lt {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hlt : q₁ < q₂) (hq₂ : q₂ ≤ 1) :
    (gapFactor q₁ + 1) / q₁ < (gapFactor q₂ + 1) / q₂ := by
  have hq₂_pos : 0 < q₂ := hq₁.trans hlt
  have hdiff :
      (gapFactor q₂ + 1) / q₂ - (gapFactor q₁ + 1) / q₁ =
        (q₂ - q₁) * (42 - (q₂ ^ 2 + q₂ * q₁ + q₁ ^ 2) - 4 * (q₂ + q₁)) := by
    rw [gapFactor_def, gapFactor_def]
    field_simp [hq₁.ne', hq₂_pos.ne']
    ring
  suffices 0 < (gapFactor q₂ + 1) / q₂ - (gapFactor q₁ + 1) / q₁ by linarith
  rw [hdiff]
  refine mul_pos (sub_pos.mpr hlt) ?_
  have h1 : q₂ ^ 2 ≤ 1 := by nlinarith
  have h2 : q₂ * q₁ ≤ 1 := by nlinarith
  have h3 : q₁ ^ 2 ≤ 1 := by nlinarith
  linarith

private lemma gapFactor_lower_neg : gapFactor ((212036 : ℝ) / 1000000) < 0 := by
  rw [gapFactor_def]
  norm_num

private lemma gapFactor_upper_pos : 0 < gapFactor ((212037 : ℝ) / 1000000) := by
  rw [gapFactor_def]
  norm_num

private lemma exists_gapFactor_root_tight :
    ∃ q ∈ Set.Icc ((212036 : ℝ) / 1000000) ((212037 : ℝ) / 1000000), gapFactor q = 0 := by
  have hle : ((212036 : ℝ) / 1000000) ≤ (212037 : ℝ) / 1000000 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (gapFactor ((212036 : ℝ) / 1000000))
      (gapFactor ((212037 : ℝ) / 1000000)) :=
    ⟨gapFactor_lower_neg.le, gapFactor_upper_pos.le⟩
  exact intermediate_value_Icc hle continuous_gapFactor.continuousOn h0

/-- Unique threshold root $q^\ast \in (0, 1)$ of `Papers.arxiv_2607_22620.gapFactor`
($0.212036 < q^\ast < 0.212037$). -/
noncomputable def refuteThreshold : ℝ :=
  exists_gapFactor_root_tight.choose

/-- `Papers.arxiv_2607_22620.refuteThreshold` is a root of `Papers.arxiv_2607_22620.gapFactor`. -/
@[simp]
theorem gapFactor_refuteThreshold : gapFactor refuteThreshold = 0 :=
  exists_gapFactor_root_tight.choose_spec.2

/-- Tight six-decimal enclosure $0.212036 < q^\ast < 0.212037$ for
`Papers.arxiv_2607_22620.refuteThreshold`. -/
theorem refuteThreshold_bounds :
    (212036 : ℝ) / 1000000 < refuteThreshold ∧ refuteThreshold < (212037 : ℝ) / 1000000 := by
  obtain ⟨hlo, hhi⟩ := exists_gapFactor_root_tight.choose_spec.1
  refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
  · intro heq
    have h0 := gapFactor_refuteThreshold
    rw [← heq] at h0
    exact gapFactor_lower_neg.ne h0
  · intro heq
    have h0 := gapFactor_refuteThreshold
    rw [heq] at h0
    exact gapFactor_upper_pos.ne' h0

/-- `Papers.arxiv_2607_22620.refuteThreshold` lies strictly inside $(0, 1)$. -/
theorem refuteThreshold_mem_Ioo : refuteThreshold ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := refuteThreshold_bounds
  exact ⟨by linarith, by linarith⟩

/-- On $(0, 1]$, `Papers.arxiv_2607_22620.gapFactor` vanishes exclusively at
`Papers.arxiv_2607_22620.refuteThreshold`. -/
theorem gapFactor_eq_zero_iff_of_mem_Ioc {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    gapFactor q = 0 ↔ q = refuteThreshold := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ gapFactor_refuteThreshold⟩
  obtain ⟨ht0, ht1⟩ := refuteThreshold_mem_Ioo
  rcases lt_trichotomy q refuteThreshold with hlt | heq | hgt
  · have hsec := gapFactor_secant_lt hq.1 hlt ht1.le
    rw [h0, gapFactor_refuteThreshold, zero_add] at hsec
    have h1 : 1 / refuteThreshold < 1 / q := (one_div_lt_one_div ht0 hq.1).mpr hlt
    linarith
  · exact heq
  · have hsec := gapFactor_secant_lt ht0 hgt hq.2
    rw [h0, gapFactor_refuteThreshold, zero_add] at hsec
    have h1 : 1 / q < 1 / refuteThreshold := (one_div_lt_one_div hq.1 ht0).mpr hgt
    linarith

/-- Existence and uniqueness of the root of `Papers.arxiv_2607_22620.gapFactor` in $(0, 1)$. -/
theorem existsUnique_gapFactor_root_Ioo :
    ∃! q : ℝ, q ∈ Set.Ioo (0 : ℝ) 1 ∧ gapFactor q = 0 := by
  refine ⟨refuteThreshold, ⟨refuteThreshold_mem_Ioo, gapFactor_refuteThreshold⟩, ?_⟩
  rintro q ⟨hq, h0⟩
  exact (gapFactor_eq_zero_iff_of_mem_Ioc ⟨hq.1, hq.2.le⟩).mp h0

/-- For every $q \in (q^\ast, 1]$, the gap factor $g(q)$ is strictly positive. -/
theorem gapFactor_pos_of_mem_Ioc {q : ℝ} (hq : q ∈ Set.Ioc refuteThreshold 1) :
    0 < gapFactor q := by
  obtain ⟨ht0, _⟩ := refuteThreshold_mem_Ioo
  have hq0 : 0 < q := ht0.trans hq.1
  have hsec := gapFactor_secant_lt ht0 hq.1 hq.2
  rw [gapFactor_refuteThreshold, zero_add] at hsec
  have h1 : 1 / q < 1 / refuteThreshold := (one_div_lt_one_div hq0 ht0).mpr hq.1
  have h2 : 1 / q < (gapFactor q + 1) / q := h1.trans hsec
  have h3 : 1 < gapFactor q + 1 := (div_lt_div_iff_of_pos_right hq0).mp h2
  linarith

/-- For every $q \in (q^\ast, 1)$, the principal single-shuffle eigenvalue strictly exceeds the
principal random-reshuffle eigenvalue: $\lambda_{\mathrm{RS}}(q) < \lambda_{\mathrm{SS}}(q)$. -/
theorem lamRS_lt_lamSS {q : ℝ} (hq : q ∈ Set.Ioo refuteThreshold 1) :
    lamRS q < lamSS q := by
  suffices 0 < lamSS q - lamRS q by linarith
  rw [lamSS_sub_lamRS]
  have hg : 0 < gapFactor q := gapFactor_pos_of_mem_Ioc ⟨hq.1, hq.2.le⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hq1 : 0 < q + 1 := by
    have ht0 := refuteThreshold_mem_Ioo.1
    linarith [hq.1]
  positivity

/-! ### Refutation of the Single-Shuffle versus Random-Reshuffle Inequality -/

/-- For every $q \in (q^\ast, 1)$, the two-epoch single-shuffle operator on
`Papers.arxiv_2607_22620.refuteMat q` has strictly larger Euclidean spectral norm than the
two-epoch random-reshuffle operator. -/
theorem norm_randomReshuffleOp_lt_singleShuffleOp_refuteMat {q : ℝ}
    (hq : q ∈ Set.Ioo refuteThreshold 1) :
    ‖randomReshuffleOp (refuteMat q) 2‖ < ‖singleShuffleOp (refuteMat q) 2‖ := by
  have ht0 : 0 < refuteThreshold := refuteThreshold_mem_Ioo.1
  have hq_nonneg : 0 ≤ q := (ht0.trans hq.1).le
  rw [norm_randomReshuffleOp_refuteMat hq_nonneg]
  have hgap : lamRS q < lamSS q := lamRS_lt_lamSS hq
  have hsymmWss : (singleShuffleOp (refuteMat q) 2).IsSymm :=
    isSymm_singleShuffleOp (isSymm_refuteMat q) 2
  have hroot : (singleShuffleOp (refuteMat q) 2).charpoly.IsRoot (lamSS q) := by
    rw [Polynomial.IsRoot.def, charpoly_singleShuffleOp_refuteMat]
    simp
  have habs : |lamSS q| ≤ ‖singleShuffleOp (refuteMat q) 2‖ :=
    IsSymm.abs_le_l2_opNorm_of_isRoot_charpoly hsymmWss hroot
  exact hgap.trans_le ((le_abs_self (lamSS q)).trans habs)

/-- For every conditioning parameter $\eta \in (0, 1]$, there exist three $4 \times 4$ real
symmetric positive definite matrices $A_0, A_1, A_2$ satisfying
$(1 - \eta) I_4 \preceq A_i \preceq I_4$ for which $\|W_{\mathrm{RS}}\| < \|W_{\mathrm{SS}}\|$ at
$K = 2$ epochs. -/
theorem exists_posDef_ss_gt_rs {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ A : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i, (A i).IsSymm) ∧
      (∀ i, (A i).PosDef) ∧
      (∀ i, (1 - η) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ≤ A i ∧ A i ≤ 1) ∧
      ‖randomReshuffleOp A 2‖ < ‖singleShuffleOp A 2‖ := by
  let q : ℝ := max ((refuteThreshold + 1) / 2) (1 - η / 3)
  have ht : refuteThreshold ∈ Set.Ioo (0 : ℝ) 1 := refuteThreshold_mem_Ioo
  have hq_gt_t : refuteThreshold < q := by
    have hmid : refuteThreshold < (refuteThreshold + 1) / 2 := by linarith [ht.2]
    exact hmid.trans_le (le_max_left _ _)
  have hq_lt_one : q < 1 := by
    refine max_lt ?_ ?_
    · linarith [ht.2]
    · linarith [hη.1]
  have hq_Ioo : q ∈ Set.Ioo refuteThreshold 1 := ⟨hq_gt_t, hq_lt_one⟩
  have hq_pos : 0 < q := ht.1.trans hq_gt_t
  have hq_Ioc : q ∈ Set.Ioc (0 : ℝ) 1 := ⟨hq_pos, hq_lt_one.le⟩
  have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_pos.le, hq_lt_one.le⟩
  have hq_ge : 1 - η / 3 ≤ q := le_max_right _ _
  have hcond : 1 - η ≤ q ^ 2 := by
    nlinarith [hη.1, hη.2, hq_ge, hq_lt_one]
  refine ⟨refuteMat q, isSymm_refuteMat q, posDef_refuteMat hq_Ioc, fun i ↦ ?_,
    norm_randomReshuffleOp_lt_singleShuffleOp_refuteMat hq_Ioo⟩
  obtain ⟨hlo, hhi⟩ := refuteMat_loewner_bounds hq_Icc i
  refine ⟨?_, hhi⟩
  have hscalar : (1 - η) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ≤ (q ^ 2) • 1 := by
    rw [Matrix.le_iff, ← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr hcond)
  exact hscalar.trans hlo

/-- The Yun--Sra--Jadbabaie SS--RS--GD conjecture is false. -/
theorem not_ssRsGdConjecture : ¬ ssRsGdConjecture := by
  rw [ssRsGdConjecture_def]
  intro hconj
  obtain ⟨η, hη, hbound⟩ := hconj 3 2 4 (by omega) (by omega) (by omega)
  obtain ⟨A, hsymm, _, hloewner, hlt⟩ := exists_posDef_ss_gt_rs hη
  have hle := (hbound A hsymm hloewner).1
  exact hlt.not_ge hle

end Papers.arxiv_2607_22620
