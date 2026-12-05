module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.Optimization.Control.Controllability.OutputFeedback
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Explicit Vandermonde and Cauchy Inverses, Ackermann Pole Placement, and Lyapunov Bounds

This module develops the finite-dimensional matrix algebra and quantitative operator-norm estimates
underlying the modal feedback design and low-frequency Lyapunov analysis:

1. **Euclidean operator-norm estimates**: entrywise, column-sum, row-sum, list-product, and
   rank-one outer-product bounds for `Matrix` equipped with `Matrix.Norms.L2Operator`, together
   with the identity between the largest eigenvalue and the Euclidean operator norm for
   positive-semidefinite matrices.
2. **Lagrange inverse of Vandermonde matrices and Gautschi's bound**: explicit inverse matrix
   `vandermondeInvMat` of `Matrix.vandermonde` via Lagrange basis polynomial coefficients, exact
   left/right invertibility for injective nodes, polynomial absolute-coefficient product bounds,
   and Gautschi's column-sum and `ℓ²`-operator norm inequalities.
3. **Schechter's explicit inverse for Cauchy matrices**: closed-form inverse `schechterCauchyInv`
   for difference-denominator Cauchy matrices `Matrix.cauchySubMatrix`, proved via Lagrange
   interpolation, together with entrywise and `ℓ²`-operator norm estimates.
4. **SISO Kalman controllability matrix, Ackermann's formula, and eigenvector parameterization**:
   the SISO controllability matrix `sisoControllabilityMatrix`, diagonal-Vandermonde factorization,
   Ackermann's state-feedback gain `ackermannGainVec` realizing any monic characteristic polynomial
   of degree `N + 1` via similarity to the Brunovsky state-feedback companion form, Euclidean norm
   bounds on `ackermannGainVec`, and the closed-loop resolvent eigenvector identity
   `(A₀ + b K^⊤) (A₀ - z I)⁻¹ b = z (A₀ - z I)⁻¹ b`.
5. **Diagonalizable matrix exponentials and shifted Lyapunov singular-value bounds**: exact
   similarity diagonalization of `exp (t • F)`, exponential `ℓ²`-operator norm decay, and explicit
   integral upper bounds and resolvent-free quadratic lower bounds on the extremal eigenvalues of
   the shifted continuous Lyapunov solution `P = ∫₀^∞ e^{(F + λ I)^⊤ τ} e^{(F + λ I) τ} dτ`.

## Main declarations

* `Papers.arxiv_2607_03031.l2_opNorm_le_card_mul_of_entry_le`,
  `Papers.arxiv_2607_03031.l2_opNorm_le_card_mul_of_col_sum_le`,
  `Papers.arxiv_2607_03031.l2_opNorm_le_card_mul_of_row_sum_le`,
  `Papers.arxiv_2607_03031.l2_opNorm_vecMulVec_le`,
  `Papers.arxiv_2607_03031.eigenvalues₀_zero_eq_l2_opNorm`.
* `Papers.arxiv_2607_03031.vandermondeInvMat`,
  `Papers.arxiv_2607_03031.vandermonde_mul_vandermondeInvMat`,
  `Papers.arxiv_2607_03031.vandermondeInvMat_mul_vandermonde`,
  `Papers.arxiv_2607_03031.isUnit_vandermonde`,
  `Papers.arxiv_2607_03031.inv_vandermonde_eq_vandermondeInvMat`,
  `Papers.arxiv_2607_03031.sum_abs_vandermonde_inv_le`,
  `Papers.arxiv_2607_03031.vandermonde_inv_l2_opNorm_le`,
  `Papers.arxiv_2607_03031.vandermonde_inv_l2_opNorm_le_finset_sup'`.
* `Papers.arxiv_2607_03031.schechterProdLeft`,
  `Papers.arxiv_2607_03031.schechterProdRight`,
  `Papers.arxiv_2607_03031.schechterCauchyInv`,
  `Papers.arxiv_2607_03031.schechterCauchyInv_mul_cauchySubMatrix`,
  `Papers.arxiv_2607_03031.cauchySubMatrix_mul_schechterCauchyInv`,
  `Papers.arxiv_2607_03031.inv_cauchySubMatrix_eq_schechterCauchyInv`,
  `Papers.arxiv_2607_03031.cauchySubMatrix_inv_l2_opNorm_le`.
* `Papers.arxiv_2607_03031.sisoControllabilityMatrix`,
  `Papers.arxiv_2607_03031.sisoControllabilityMatrix_diagonal`,
  `Papers.arxiv_2607_03031.isUnit_sisoControllabilityMatrix_diagonal`,
  `Papers.arxiv_2607_03031.inv_sisoControllabilityMatrix_diagonal`,
  `Papers.arxiv_2607_03031.sisoAckermannGainVec`,
  `Papers.arxiv_2607_03031.charpoly_add_vecMulVec_ackermann`,
  `Papers.arxiv_2607_03031.norm_toLp_sisoAckermannGainVec_le`,
  `Papers.arxiv_2607_03031.norm_toLp_sisoAckermannGainVec_prod_le`,
  `Papers.arxiv_2607_03031.closedLoop_eigenvector_of_det_eq_zero`,
  `Papers.arxiv_2607_03031.closedLoop_similarity_cauchy`.
* `Papers.arxiv_2607_03031.exp_smul_eq_conj_diagonal`,
  `Papers.arxiv_2607_03031.l2_opNorm_exp_smul_le_of_conj_diagonal`,
  `Papers.arxiv_2607_03031.shiftedLyapunovGramian`,
  `Papers.arxiv_2607_03031.posDef_shiftedLyapunovGramian`,
  `Papers.arxiv_2607_03031.lyapunov_eq_shiftedLyapunovGramian`,
  `Papers.arxiv_2607_03031.l2_opNorm_shiftedLyapunovGramian_le_integral`,
  `Papers.arxiv_2607_03031.l2_opNorm_shiftedLyapunovGramian_le_of_exp_decay`,
  `Papers.arxiv_2607_03031.lt_eigenvalues₀_last_shiftedLyapunovGramian`.

## Source correspondence

* Section 2 (Ackermann's formula and diagonal Kalman matrix factorization):
  `sisoControllabilityMatrix`, `sisoControllabilityMatrix_diagonal`, `sisoAckermannGainVec`,
  `charpoly_add_vecMulVec_ackermann`.
* Section 3.1 (shifted Lyapunov equation and singular-value upper and lower estimates):
  `shiftedLyapunovGramian`, `lyapunov_eq_shiftedLyapunovGramian`,
  `l2_opNorm_shiftedLyapunovGramian_le_integral`,
  `l2_opNorm_shiftedLyapunovGramian_le_of_exp_decay`,
  `lt_eigenvalues₀_last_shiftedLyapunovGramian`.
* Section 3.2 (gain norm estimate, Lagrange Vandermonde inverse, and Gautschi's inequality):
  `vandermondeInvMat`, `inv_vandermonde_eq_vandermondeInvMat`,
  `vandermonde_inv_l2_opNorm_le`, `norm_toLp_sisoAckermannGainVec_prod_le`.
* Section 3.3 (closed-loop Cauchy eigenvector matrix, Schechter's inverse formula, and semigroup
  decay): `closedLoop_eigenvector_of_det_eq_zero`, `schechterCauchyInv`,
  `inv_cauchySubMatrix_eq_schechterCauchyInv`, `cauchySubMatrix_inv_l2_opNorm_le`,
  `closedLoop_similarity_cauchy`, `l2_opNorm_exp_smul_le_of_conj_diagonal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2607_03031

/-! ### 1. Euclidean Operator-Norm Bounds and PSD Spectral Norm Identity -/

section OperatorNormBounds

/-- Entrywise upper bound on the Euclidean operator norm of a real square matrix: if every entry
satisfies `|M i j| ≤ C`, then `‖M‖ ≤ card ι * C`. -/
theorem l2_opNorm_le_card_mul_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  exact Matrix.norm_toEuclideanLin_le_of_entry_le_square
    (fun i j ↦ by simpa [Real.norm_eq_abs] using hM i j) x

/-- Column-sum upper bound on the Euclidean operator norm of a real square matrix: if every
column `ℓ¹`-sum satisfies `∑ i, |M i j| ≤ B`, then `‖M‖ ≤ card ι * B`. -/
theorem l2_opNorm_le_card_mul_of_col_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {B : ℝ} (hB : 0 ≤ B) (hcol : ∀ j, ∑ i : ι, |M i j| ≤ B) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * B := by
  refine l2_opNorm_le_card_mul_of_entry_le M hB fun i j ↦ ?_
  exact (Finset.single_le_sum (fun r _ ↦ abs_nonneg (M r j)) (Finset.mem_univ i)).trans (hcol j)

/-- Row-sum (`ℓ^∞`-induced) upper bound on the Euclidean operator norm of a real square matrix:
if every row `ℓ¹`-sum satisfies `∑ j, |M i j| ≤ B`, then `‖M‖ ≤ card ι * B`. -/
theorem l2_opNorm_le_card_mul_of_row_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i, ∑ j : ι, |M i j| ≤ B) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * B := by
  refine l2_opNorm_le_card_mul_of_entry_le M hB fun i j ↦ ?_
  exact (Finset.single_le_sum (fun c _ ↦ abs_nonneg (M i c)) (Finset.mem_univ j)).trans (hrow i)

/-- The Euclidean operator norm of a real transpose equals that of the original matrix. -/
@[simp]
theorem l2_opNorm_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Submultiplicativity of the Euclidean operator norm over a list product of real square
matrices. -/
theorem l2_opNorm_list_prod_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (l : List α) (f : α → Matrix ι ι ℝ) :
    ‖(l.map f).prod‖ ≤ (l.map fun a ↦ ‖f a‖).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℝ)
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- The Euclidean operator norm of a rank-one outer product `Matrix.vecMulVec u v` is bounded by
the product of the Euclidean `ℓ²`-norms of `u` and `v`. -/
theorem l2_opNorm_vecMulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℝ) :
    ‖Matrix.vecMulVec u v‖ ≤
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  set uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  set vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hact : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec u v) x = ⟪vE, x⟫_ℝ • uE := by
    ext i
    rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
    simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial, uE, vE]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hact, norm_smul, Real.norm_eq_abs]
  calc |⟪vE, x⟫_ℝ| * ‖uE‖
      ≤ (‖vE‖ * ‖x‖) * ‖uE‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm vE x) (norm_nonneg uE)
    _ = ‖uE‖ * ‖vE‖ * ‖x‖ := by ring

/-- For a positive-semidefinite matrix `B` on a nonempty finite index type `ι`, its largest
eigenvalue `hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩` equals its Euclidean operator norm
`‖B‖`. -/
theorem eigenvalues₀_zero_eq_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = ‖B‖ := by
  set lamMax := hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hlam_nn : 0 ≤ lamMax := hB.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩
  refine le_antisymm ?_ ?_
  · have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set u := b ⟨0, Fintype.card_pos⟩
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
    have heig : B.toEuclideanLin u = lamMax • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
    have hle := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B).le_opNorm u
    rw [Matrix.toEuclideanCLM_apply, heig, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_nn,
      hu_norm, mul_one, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hle
    exact hle
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hlam_nn fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    exact hB.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x

end OperatorNormBounds

/-! ### 2. Explicit Lagrange Inverse of Vandermonde Matrices and Gautschi's Inequality -/

section VandermondeInverse

/-- Explicit Lagrange-interpolation inverse candidate for `Matrix.vandermonde v`: its `(i, j)`
entry is the `i`-th coefficient of the `j`-th Lagrange basis polynomial
`Lagrange.basis Finset.univ v j = ∏ k ∈ Finset.univ.erase j, C (v j - v k)⁻¹ * (X - C (v k))`. -/
def vandermondeInvMat {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (Lagrange.basis Finset.univ v j).coeff i.1

/-- Definitional unfolding of `vandermondeInvMat`. -/
theorem vandermondeInvMat_def {m : ℕ} (v : Fin m → ℝ) :
    vandermondeInvMat v = Matrix.of fun i j ↦ (Lagrange.basis Finset.univ v j).coeff i.1 := by rfl

/-- Entrywise evaluation of `vandermondeInvMat`. -/
@[simp, grind =]
theorem vandermondeInvMat_apply {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    vandermondeInvMat v i j = (Lagrange.basis Finset.univ v j).coeff i.1 := by rfl

/-- Right-inverse identity `Matrix.vandermonde v * vandermondeInvMat v = 1` for injective nodes
`v : Fin m → ℝ`. -/
theorem vandermonde_mul_vandermondeInvMat {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v) :
    Matrix.vandermonde v * vandermondeInvMat v = 1 := by
  have hvs : Set.InjOn v (Finset.univ : Finset (Fin m)) := hv.injOn
  ext r j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdeg : (Lagrange.basis Finset.univ v j).natDegree < m := by
    rw [Lagrange.natDegree_basis hvs (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ j)) Nat.one_pos
  have heval : (Lagrange.basis Finset.univ v j).eval (v r) =
      ∑ i : Fin m, v r ^ i.1 * (Lagrange.basis Finset.univ v j).coeff i.1 := by
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum : ∑ i : Fin m, Matrix.vandermonde v r i * vandermondeInvMat v i j =
      (Lagrange.basis Finset.univ v j).eval (v r) := by
    rw [heval]
    rfl
  rw [hsum]
  by_cases hrj : r = j
  · subst hrj
    simp [Lagrange.eval_basis_self hvs (Finset.mem_univ r)]
  · rw [ite_eq_right hrj, Lagrange.eval_basis_of_ne (Ne.symm hrj) (Finset.mem_univ r)]

/-- Left-inverse identity `vandermondeInvMat v * Matrix.vandermonde v = 1` for injective nodes
`v : Fin m → ℝ`. -/
theorem vandermondeInvMat_mul_vandermonde {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v) :
    vandermondeInvMat v * Matrix.vandermonde v = 1 :=
  mul_eq_one_comm.mp (vandermonde_mul_vandermondeInvMat hv)

/-- For injective `v : Fin m → ℝ`, `Matrix.vandermonde v` is a unit in `Matrix (Fin m) (Fin m) ℝ`.
-/
theorem isUnit_vandermonde {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v) :
    IsUnit (Matrix.vandermonde v) :=
  Matrix.isUnit_iff_isUnit_det _ |>.mpr ((Matrix.det_vandermonde_ne_zero_iff.mpr hv).isUnit)

/-- Explicit inverse formula `(Matrix.vandermonde v)⁻¹ = vandermondeInvMat v` for injective nodes
`v : Fin m → ℝ`. -/
theorem inv_vandermonde_eq_vandermondeInvMat {m : ℕ} {v : Fin m → ℝ}
    (hv : Function.Injective v) :
    (Matrix.vandermonde v)⁻¹ = vandermondeInvMat v :=
  Matrix.inv_eq_right_inv (vandermonde_mul_vandermondeInvMat hv)

private lemma sum_range_abs_coeff_mul_X_sub_C {d : ℕ} {p : ℝ[X]} (hp : ∀ k ≥ d + 1, p.coeff k = 0)
    (a : ℝ) :
    ∑ i ∈ Finset.range (d + 2), |(p * (X - C a)).coeff i| ≤
      (1 + |a|) * ∑ i ∈ Finset.range (d + 1), |p.coeff i| := by
  rw [Finset.sum_range_succ']
  have hzero : |(p * (X - C a)).coeff 0| = |a| * |p.coeff 0| := by
    rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, zero_sub, abs_neg, abs_mul, mul_comm]
  have hsucc : ∑ k ∈ Finset.range (d + 1), |(p * (X - C a)).coeff (k + 1)| ≤
      ∑ k ∈ Finset.range (d + 1), (|p.coeff k| + |a| * |p.coeff (k + 1)|) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    calc |p.coeff k - p.coeff (k + 1) * a|
        ≤ |p.coeff k| + |p.coeff (k + 1) * a| := abs_sub _ _
      _ = |p.coeff k| + |a| * |p.coeff (k + 1)| := by rw [abs_mul, mul_comm]
  have hshift : |a| * |p.coeff 0| + ∑ k ∈ Finset.range (d + 1), |a| * |p.coeff (k + 1)| =
      |a| * ∑ k ∈ Finset.range (d + 1), |p.coeff k| := by
    have hlast : p.coeff (d + 1) = 0 := hp (d + 1) le_rfl
    rw [Finset.sum_range_succ, hlast, abs_zero, mul_zero, add_zero, add_comm (|a| * |p.coeff 0|),
      ← Finset.sum_range_succ' (fun i ↦ |a| * |p.coeff i|) d, ← Finset.mul_sum]
  calc ∑ k ∈ Finset.range (d + 1), |(p * (X - C a)).coeff (k + 1)| + |(p * (X - C a)).coeff 0|
      ≤ (∑ k ∈ Finset.range (d + 1), (|p.coeff k| + |a| * |p.coeff (k + 1)|)) +
          |a| * |p.coeff 0| := by rw [hzero]; gcongr
    _ = (∑ k ∈ Finset.range (d + 1), |p.coeff k|) +
          (|a| * |p.coeff 0| + ∑ k ∈ Finset.range (d + 1), |a| * |p.coeff (k + 1)|) := by
        rw [Finset.sum_add_distrib]; ring
    _ = (1 + |a|) * ∑ k ∈ Finset.range (d + 1), |p.coeff k| := by rw [hshift]; ring

private lemma natDegree_prod_X_sub_C_finset {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ l ∈ s, (X - C (a l))).natDegree = #s := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k t hkt ih =>
    rw [Finset.prod_cons, Finset.card_cons,
      (Polynomial.monic_X_sub_C (a k)).natDegree_mul
        (Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (a l)),
      Polynomial.natDegree_X_sub_C, ih, add_comm]

/-- Product bound on the `ℓ¹`-sum of coefficients of a monic linear-factor product
`∏ k ∈ s, (X - C (a k))`: `∑ i ∈ range (#s + 1), |coeff i| ≤ ∏ k ∈ s, (1 + |a k|)`. -/
theorem sum_abs_coeff_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ Finset.range (#s + 1), |(∏ k ∈ s, (X - C (a k))).coeff i| ≤
      ∏ k ∈ s, (1 + |a k|) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons k t hkt ih =>
    set p : ℝ[X] := ∏ l ∈ t, (X - C (a l))
    have hp_vanish : ∀ r ≥ #t + 1, p.coeff r = 0 := by
      intro r hr
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg : p.natDegree = #t := natDegree_prod_X_sub_C_finset t a
      omega
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, mul_comm (X - C (a k)) p]
    calc ∑ i ∈ Finset.range (#t + 1 + 1), |(p * (X - C (a k))).coeff i|
        ≤ (1 + |a k|) * ∑ i ∈ Finset.range (#t + 1), |p.coeff i| :=
          sum_range_abs_coeff_mul_X_sub_C hp_vanish (a k)
      _ ≤ (1 + |a k|) * ∏ l ∈ t, (1 + |a l|) :=
          mul_le_mul_of_nonneg_left ih (by positivity)

/-- **Gautschi's column-sum inequality** for the inverse Vandermonde matrix: for injective nodes
`v : Fin m → ℝ` and every column index `j : Fin m`,
`∑ i : Fin m, |(Matrix.vandermonde v)⁻¹ i j| ≤`
`∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j|`. -/
theorem sum_abs_vandermonde_inv_le {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    (j : Fin m) :
    ∑ i : Fin m, |(Matrix.vandermonde v)⁻¹ i j| ≤
      ∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j| := by
  rw [inv_vandermonde_eq_vandermondeInvMat hv]
  set s : Finset (Fin m) := Finset.univ.erase j
  set c : ℝ := ∏ k ∈ s, (v j - v k)⁻¹
  set q : ℝ[X] := ∏ k ∈ s, (X - C (v k))
  have hbasis : Lagrange.basis Finset.univ v j = C c * q := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, s, c, q, Finset.prod_mul_distrib, map_prod]
  have hcard : #s + 1 = m := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hlhs : ∑ i : Fin m, |vandermondeInvMat v i j| =
      |c| * ∑ i ∈ Finset.range (#s + 1), |q.coeff i| := by
    have hentry : ∀ i : Fin m, |vandermondeInvMat v i j| = |c| * |q.coeff i.1| := fun i ↦ by
      rw [vandermondeInvMat_apply, hbasis, coeff_C_mul, abs_mul]
    simp_rw [hentry, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ |q.coeff r|) m]
    exact congrArg (fun k ↦ |c| * ∑ i ∈ Finset.range k, |q.coeff i|) hcard.symm
  have hc_abs : |c| = ∏ k ∈ s, |v k - v j|⁻¹ := by
    simp only [c, Finset.abs_prod, abs_inv, abs_sub_comm]
  rw [hlhs]
  calc |c| * ∑ i ∈ Finset.range (#s + 1), |q.coeff i|
      ≤ |c| * ∏ k ∈ s, (1 + |v k|) :=
        mul_le_mul_of_nonneg_left (sum_abs_coeff_prod_X_sub_C_le s v) (abs_nonneg c)
    _ = ∏ k ∈ s, (1 + |v k|) / |v k - v j| := by
        rw [hc_abs, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [div_eq_mul_inv, mul_comm]

/-- **Gautschi's `ℓ²`-operator norm bound** on `(Matrix.vandermonde v)⁻¹`: if every column factor
product `∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j|` is bounded by `B ≥ 0`, then
`‖(Matrix.vandermonde v)⁻¹‖ ≤ m * B`. -/
theorem vandermonde_inv_l2_opNorm_le {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v)
    {B : ℝ} (hB : 0 ≤ B)
    (hprod : ∀ j : Fin m, (∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j|) ≤ B) :
    ‖(Matrix.vandermonde v)⁻¹‖ ≤ (m : ℝ) * B := by
  simpa [Fintype.card_fin] using
    l2_opNorm_le_card_mul_of_col_sum_le (Matrix.vandermonde v)⁻¹ hB fun j ↦
      (sum_abs_vandermonde_inv_le hv j).trans (hprod j)

/-- Explicit `Finset.sup'` form of Gautschi's `ℓ²`-operator norm bound on
`(Matrix.vandermonde v)⁻¹` for `m = N + 1` injective nodes `v : Fin (N + 1) → ℝ`:
`‖(Matrix.vandermonde v)⁻¹‖ ≤ (N + 1) * max_{0 ≤ j ≤ N} ∏_{k ≠ j} (1 + |v k|) / |v k - v j|`. -/
theorem vandermonde_inv_l2_opNorm_le_finset_sup' {N : ℕ} {v : Fin (N + 1) → ℝ}
    (hv : Function.Injective v) :
    ‖(Matrix.vandermonde v)⁻¹‖ ≤
      ((N + 1 : ℕ) : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (N + 1) ↦ ∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j|) := by
  set B := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (N + 1) ↦ ∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j|)
  have hB : 0 ≤ B := by
    have h0 : 0 ≤ ∏ k ∈ Finset.univ.erase (0 : Fin (N + 1)), (1 + |v k|) / |v k - v 0| :=
      Finset.prod_nonneg fun k _ ↦ div_nonneg (by positivity) (abs_nonneg _)
    exact h0.trans (Finset.le_sup' (fun j : Fin (N + 1) ↦
      ∏ k ∈ Finset.univ.erase j, (1 + |v k|) / |v k - v j|) (Finset.mem_univ 0))
  exact vandermonde_inv_l2_opNorm_le hv hB fun j ↦
    Finset.le_sup' (fun r : Fin (N + 1) ↦
      ∏ k ∈ Finset.univ.erase r, (1 + |v k|) / |v k - v r|) (Finset.mem_univ j)

end VandermondeInverse

/-! ### 3. Schechter's Explicit Inverse Formula for Cauchy Matrices -/

section SchechterCauchyInverse

/-- Left nodal difference product `A_j = ∏_{l ≠ j} (x j - x l)` in Schechter's Cauchy inverse
formula. -/
def schechterProdLeft {m : ℕ} (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∏ l ∈ Finset.univ.erase j, (x j - x l)

/-- Definitional unfolding of `schechterProdLeft`. -/
theorem schechterProdLeft_def {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    schechterProdLeft x j = ∏ l ∈ Finset.univ.erase j, (x j - x l) := by rfl

/-- Right nodal difference product `B_k = ∏_{l ≠ k} (-y k + y l) = ∏_{l ≠ k} (y l - y k)` in
Schechter's Cauchy inverse formula. -/
def schechterProdRight {m : ℕ} (y : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∏ l ∈ Finset.univ.erase k, (-y k + y l)

/-- Definitional unfolding of `schechterProdRight`. -/
theorem schechterProdRight_def {m : ℕ} (y : Fin m → ℝ) (k : Fin m) :
    schechterProdRight y k = ∏ l ∈ Finset.univ.erase k, (-y k + y l) := by rfl

/-- Schechter's explicit inverse matrix for the difference-denominator Cauchy matrix
`Matrix.cauchySubMatrix x y` (`S_{i, k} = (x i - y k)⁻¹`), with `(k, j)`-entry
`(∏ l, (x j - y l) * (x l - y k)) / (A_j * B_k * (x j - y k))`. -/
def schechterCauchyInv {m : ℕ} (x y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k j ↦
    (∏ l : Fin m, (x j - y l) * (x l - y k)) /
      (schechterProdLeft x j * schechterProdRight y k * (x j - y k))

/-- Definitional unfolding of `schechterCauchyInv`. -/
theorem schechterCauchyInv_def {m : ℕ} (x y : Fin m → ℝ) :
    schechterCauchyInv x y = Matrix.of fun k j ↦
      (∏ l : Fin m, (x j - y l) * (x l - y k)) /
        (schechterProdLeft x j * schechterProdRight y k * (x j - y k)) := by rfl

/-- Entrywise evaluation of `schechterCauchyInv`. -/
@[simp, grind =]
theorem schechterCauchyInv_apply {m : ℕ} (x y : Fin m → ℝ) (k j : Fin m) :
    schechterCauchyInv x y k j =
      (∏ l : Fin m, (x j - y l) * (x l - y k)) /
        (schechterProdLeft x j * schechterProdRight y k * (x j - y k)) := by rfl

/-- Nonvanishing of `schechterProdLeft x j` for injective `x`. -/
theorem schechterProdLeft_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x)
    (j : Fin m) :
    schechterProdLeft x j ≠ 0 := by
  rw [schechterProdLeft_def]
  refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_
  exact fun hEq ↦ (Finset.mem_erase.mp hl).1 (hx hEq).symm

/-- Nonvanishing of `schechterProdRight y k` for injective `y`. -/
theorem schechterProdRight_ne_zero {m : ℕ} {y : Fin m → ℝ} (hy : Function.Injective y)
    (k : Fin m) :
    schechterProdRight y k ≠ 0 := by
  rw [schechterProdRight_def]
  refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
  rw [neg_add_eq_sub, sub_ne_zero]
  exact fun hEq ↦ (Finset.mem_erase.mp hl).1 (hy hEq)

private lemma prod_sub_sign_flip {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∏ l ∈ s, (f l - g l) = (-1 : ℝ) ^ #s * ∏ l ∈ s, (g l - f l) := by
  have hterm : ∀ l ∈ s, f l - g l = (-1 : ℝ) * (g l - f l) := fun l _ ↦ by ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Schechter's left-inverse identity** `schechterCauchyInv x y * Matrix.cauchySubMatrix x y = 1`
proved via Lagrange polynomial interpolation at the distinct nodes `x`. -/
theorem schechterCauchyInv_mul_cauchySubMatrix {m : ℕ} {x y : Fin m → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i - y j ≠ 0) :
    schechterCauchyInv x y * Matrix.cauchySubMatrix x y = 1 := by
  have hxs : Set.InjOn x (Finset.univ : Finset (Fin m)) := hx.injOn
  ext k r
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ k)
  set sr : Finset (Fin m) := Finset.univ.erase r
  set Q : ℝ[X] := ∏ l ∈ sr, (X - C (y l))
  have hQ_deg : Q.degree < #(Finset.univ : Finset (Fin m)) := by
    have hmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, natDegree_prod_X_sub_C_finset sr y,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hm Nat.one_pos)
  have hinterp : Q.eval (y k) =
      ∑ j : Fin m, Q.eval (x j) * (Lagrange.basis Finset.univ x j).eval (y k) := by
    conv_lhs => rw [Lagrange.eq_interpolate hxs hQ_deg]
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  have hQ_xj : ∀ j : Fin m, Q.eval (x j) = (∏ l : Fin m, (x j - y l)) / (x j - y r) := by
    intro j
    have hmul : (x j - y r) * Q.eval (x j) = ∏ l : Fin m, (x j - y l) := by
      have heval : Q.eval (x j) = ∏ l ∈ sr, (x j - y l) := by
        simp [Q, Polynomial.eval_prod]
      rw [heval, Finset.mul_prod_erase Finset.univ (fun l ↦ x j - y l) (Finset.mem_univ r)]
    exact eq_div_of_mul_eq (hxy j r) (by rw [mul_comm]; exact hmul)
  have hL_yk : ∀ j : Fin m,
      (Lagrange.basis Finset.univ x j).eval (y k) =
        (-1 : ℝ) ^ (m - 1) * (∏ l : Fin m, (x l - y k)) /
          (schechterProdLeft x j * (x j - y k)) := by
    intro j
    set sj : Finset (Fin m) := Finset.univ.erase j
    have hcard_sj : #sj = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have heval : (Lagrange.basis Finset.univ x j).eval (y k) =
        (∏ l ∈ sj, (y k - x l)) / schechterProdLeft x j := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, sj, schechterProdLeft_def,
        Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Finset.prod_mul_distrib]
      rw [Finset.prod_inv_distrib, ← div_eq_inv_mul]
    have hnum : (x j - y k) * ∏ l ∈ sj, (y k - x l) =
        (-1 : ℝ) ^ (m - 1) * ∏ l : Fin m, (x l - y k) := by
      rw [prod_sub_sign_flip sj (fun _ ↦ y k) x, hcard_sj, mul_left_comm,
        Finset.mul_prod_erase Finset.univ (fun l ↦ x l - y k) (Finset.mem_univ j)]
    have hAj : schechterProdLeft x j ≠ 0 := schechterProdLeft_ne_zero hx j
    have hxjyk : x j - y k ≠ 0 := hxy j k
    rw [heval, div_eq_div_iff hAj (mul_ne_zero hAj hxjyk)]
    calc (∏ l ∈ sj, (y k - x l)) * (schechterProdLeft x j * (x j - y k))
        = ((x j - y k) * ∏ l ∈ sj, (y k - x l)) * schechterProdLeft x j := by ring
      _ = (-1 : ℝ) ^ (m - 1) * (∏ l : Fin m, (x l - y k)) * schechterProdLeft x j := by rw [hnum]
  have hBk_ne : schechterProdRight y k ≠ 0 := schechterProdRight_ne_zero hy k
  have hsign_ne : (-1 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hterm : ∀ j : Fin m,
      schechterCauchyInv x y k j * Matrix.cauchySubMatrix x y j r =
        (Q.eval (x j) * (Lagrange.basis Finset.univ x j).eval (y k)) /
          ((-1 : ℝ) ^ (m - 1) * schechterProdRight y k) := by
    intro j
    rw [schechterCauchyInv_apply, Matrix.cauchySubMatrix_apply, hQ_xj j, hL_yk j,
      Finset.prod_mul_distrib]
    have hAj : schechterProdLeft x j ≠ 0 := schechterProdLeft_ne_zero hx j
    have hxjyr : x j - y r ≠ 0 := hxy j r
    have hxjyk : x j - y k ≠ 0 := hxy j k
    field_simp
  simp_rw [hterm, ← Finset.sum_div, ← hinterp]
  by_cases hkr : k = r
  · subst hkr
    rw [ite_eq_left rfl]
    have hQ_self : Q.eval (y k) = (-1 : ℝ) ^ (m - 1) * schechterProdRight y k := by
      have heval : Q.eval (y k) = ∏ l ∈ sr, (y k - y l) := by
        simp [Q, Polynomial.eval_prod]
      have hcard_sr : #sr = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      rw [heval, prod_sub_sign_flip sr (fun _ ↦ y k) y, hcard_sr, schechterProdRight_def]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      ring
    rw [hQ_self, div_self (mul_ne_zero hsign_ne hBk_ne)]
  · rw [ite_eq_right hkr]
    have hQ_ne : Q.eval (y k) = 0 := by
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩) (by simp)
    rw [hQ_ne, zero_div]

/-- **Schechter's right-inverse identity**
`Matrix.cauchySubMatrix x y * schechterCauchyInv x y = 1`. -/
theorem cauchySubMatrix_mul_schechterCauchyInv {m : ℕ} {x y : Fin m → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i - y j ≠ 0) :
    Matrix.cauchySubMatrix x y * schechterCauchyInv x y = 1 :=
  mul_eq_one_comm.mp (schechterCauchyInv_mul_cauchySubMatrix hx hy hxy)

/-- **Schechter's explicit Cauchy inverse theorem**: for injective `x y : Fin m → ℝ` with
`∀ i j, x i - y j ≠ 0`, `(Matrix.cauchySubMatrix x y)⁻¹ = schechterCauchyInv x y`. -/
theorem inv_cauchySubMatrix_eq_schechterCauchyInv {m : ℕ} {x y : Fin m → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i - y j ≠ 0) :
    (Matrix.cauchySubMatrix x y)⁻¹ = schechterCauchyInv x y :=
  Matrix.inv_eq_left_inv (schechterCauchyInv_mul_cauchySubMatrix hx hy hxy)

/-- Entrywise and `ℓ²`-operator norm bound on `(Matrix.cauchySubMatrix x y)⁻¹`: if every entry of
`schechterCauchyInv x y` is bounded in absolute value by `C ≥ 0`, then
`‖(Matrix.cauchySubMatrix x y)⁻¹‖ ≤ m * C`. -/
theorem cauchySubMatrix_inv_l2_opNorm_le {m : ℕ} {x y : Fin m → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i - y j ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k j : Fin m, |schechterCauchyInv x y k j| ≤ C) :
    ‖(Matrix.cauchySubMatrix x y)⁻¹‖ ≤ (m : ℝ) * C := by
  rw [inv_cauchySubMatrix_eq_schechterCauchyInv hx hy hxy]
  simpa [Fintype.card_fin] using
    l2_opNorm_le_card_mul_of_entry_le (schechterCauchyInv x y) hC hbound

end SchechterCauchyInverse

/-! ### 4. SISO Kalman Matrix, Ackermann's Formula, and Cauchy Eigenvectors -/

section AckermannAndEigenvectors

/-- The `m × m` SISO Kalman controllability matrix `[b, A₀ b, …, A₀^{m-1} b]` whose `j`-th column
is `(A₀ ^ j.1) *ᵥ b`. -/
def sisoControllabilityMatrix {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ((A₀ ^ j.1) *ᵥ b) i

/-- Definitional unfolding of `sisoControllabilityMatrix`. -/
theorem sisoControllabilityMatrix_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    sisoControllabilityMatrix A₀ b = Matrix.of fun i j ↦ ((A₀ ^ j.1) *ᵥ b) i := by rfl

/-- Entrywise evaluation of `sisoControllabilityMatrix`. -/
@[simp, grind =]
theorem sisoControllabilityMatrix_apply {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i j : Fin m) :
    sisoControllabilityMatrix A₀ b i j = ((A₀ ^ j.1) *ᵥ b) i := by rfl

/-- Diagonal-Vandermonde factorization of the SISO controllability matrix for a diagonal state
matrix `A₀ = Matrix.diagonal μ`:
`sisoControllabilityMatrix (Matrix.diagonal μ) b = Matrix.diagonal b * Matrix.vandermonde μ`. -/
theorem sisoControllabilityMatrix_diagonal {m : ℕ} (μ b : Fin m → ℝ) :
    sisoControllabilityMatrix (Matrix.diagonal μ) b =
      Matrix.diagonal b * Matrix.vandermonde μ := by
  ext i j
  rw [sisoControllabilityMatrix_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
    Pi.pow_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro r _ hri
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hri), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Kalman rank / invertibility criterion for a diagonal SISO pair `(Matrix.diagonal μ, b)`: if `μ`
is injective and every entry of `b` is nonzero, then
`sisoControllabilityMatrix (Matrix.diagonal μ) b` is invertible. -/
theorem isUnit_sisoControllabilityMatrix_diagonal {m : ℕ} {μ b : Fin m → ℝ}
    (hμ : Function.Injective μ) (hb : ∀ i, b i ≠ 0) :
    IsUnit (sisoControllabilityMatrix (Matrix.diagonal μ) b) := by
  rw [sisoControllabilityMatrix_diagonal]
  have hdiag : IsUnit (Matrix.diagonal b) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (by rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i).isUnit)
  exact hdiag.mul (isUnit_vandermonde hμ)

/-- Explicit inverse factorization of `sisoControllabilityMatrix (Matrix.diagonal μ) b`:
`(sisoControllabilityMatrix (Matrix.diagonal μ) b)⁻¹ =`
`(Matrix.vandermonde μ)⁻¹ * Matrix.diagonal (b⁻¹)`. -/
theorem inv_sisoControllabilityMatrix_diagonal {m : ℕ} {μ b : Fin m → ℝ}
    (hμ : Function.Injective μ) (hb : ∀ i, b i ≠ 0) :
    (sisoControllabilityMatrix (Matrix.diagonal μ) b)⁻¹ =
      (Matrix.vandermonde μ)⁻¹ * Matrix.diagonal (fun i ↦ (b i)⁻¹) := by
  have hdiag_inv : Matrix.diagonal b * Matrix.diagonal (fun i ↦ (b i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hb i)
  refine Matrix.inv_eq_right_inv ?_
  rw [sisoControllabilityMatrix_diagonal, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.vandermonde μ),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vandermonde hμ)),
    Matrix.one_mul, hdiag_inv]

/-- Invertibility of `sisoControllabilityMatrix A₀ b` implies Kalman controllability
`A₀.IsControllable (Matrix.replicateCol (Fin 1) b)`. -/
theorem isControllable_of_isUnit_sisoControllabilityMatrix {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hC : IsUnit (sisoControllabilityMatrix A₀ b)) :
    A₀.IsControllable (Matrix.replicateCol (Fin 1) b) := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin, eq_top_iff]
  intro y _
  have hCdet : IsUnit (sisoControllabilityMatrix A₀ b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hC
  set α : Fin m → ℝ := (sisoControllabilityMatrix A₀ b)⁻¹ *ᵥ y
  have hy : y = ∑ j : Fin m, α j • ((A₀ ^ j.1) *ᵥ b) := by
    ext i
    have hmul : ((sisoControllabilityMatrix A₀ b * (sisoControllabilityMatrix A₀ b)⁻¹) *ᵥ y) i =
        y i := by
      rw [Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmul
    rw [← hmul, Matrix.mulVec, dotProduct]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sisoControllabilityMatrix_apply, α]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hy]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (α j) ?_
  rw [Matrix.reachableSubmoduleUpTo_def]
  have hj_mem : j.1 ∈ Finset.range m := Finset.mem_range.mpr j.2
  have hle : LinearMap.range ((A₀ ^ j.1 * Matrix.replicateCol (Fin 1) b).mulVecLin) ≤
      ⨆ k ∈ Finset.range m,
        LinearMap.range ((A₀ ^ k * Matrix.replicateCol (Fin 1) b).mulVecLin) :=
    le_biSup (fun k ↦ LinearMap.range ((A₀ ^ k * Matrix.replicateCol (Fin 1) b).mulVecLin)) hj_mem
  refine hle ⟨fun _ : Fin 1 ↦ 1, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply]

/-- **Ackermann's state-feedback gain vector** `K : Fin (N + 1) → ℝ` associated with `(A₀, b)` and
target characteristic polynomial `p : ℝ[X]`, representing the row `-e_{N+1}^⊤ C(A₀, b)⁻¹ p(A₀)`. -/
def sisoAckermannGainVec {N : ℕ} (A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (b : Fin (N + 1) → ℝ)
    (p : ℝ[X]) : Fin (N + 1) → ℝ :=
  -((fun k ↦ (sisoControllabilityMatrix A₀ b)⁻¹ (Fin.last N) k) ᵥ* Polynomial.aeval A₀ p)

/-- Definitional unfolding of `sisoAckermannGainVec`. -/
theorem sisoAckermannGainVec_def {N : ℕ} (A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (b : Fin (N + 1) → ℝ) (p : ℝ[X]) :
    sisoAckermannGainVec A₀ b p =
      -((fun k ↦ (sisoControllabilityMatrix A₀ b)⁻¹ (Fin.last N) k) ᵥ* Polynomial.aeval A₀ p) := by
  rfl

/-- Coordinatewise evaluation of `sisoAckermannGainVec`. -/
@[simp, grind =]
theorem sisoAckermannGainVec_apply {N : ℕ} (A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (b : Fin (N + 1) → ℝ) (p : ℝ[X]) (j : Fin (N + 1)) :
    sisoAckermannGainVec A₀ b p j =
      -∑ k : Fin (N + 1),
        (sisoControllabilityMatrix A₀ b)⁻¹ (Fin.last N) k * (Polynomial.aeval A₀ p) k j := by
  simp [sisoAckermannGainVec_def, Matrix.vecMul, dotProduct]

/-- **Ackermann's pole-placement formula**: if the SISO controllability matrix
`sisoControllabilityMatrix A₀ b` is invertible and `p : ℝ[X]` is monic of degree `N + 1`, then the
closed-loop matrix `A₀ + Matrix.vecMulVec b (sisoAckermannGainVec A₀ b p)` has characteristic
polynomial equal to `p`. -/
theorem charpoly_add_vecMulVec_ackermann {N : ℕ}
    (A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (b : Fin (N + 1) → ℝ)
    (hC : IsUnit (sisoControllabilityMatrix A₀ b))
    {p : ℝ[X]} (hp_monic : p.Monic) (hp_deg : p.natDegree = N + 1) :
    (A₀ + Matrix.vecMulVec b (sisoAckermannGainVec A₀ b p)).charpoly = p := by
  set Cmat := sisoControllabilityMatrix A₀ b
  have hCdet : IsUnit Cmat.det := (Matrix.isUnit_iff_isUnit_det Cmat).mp hC
  set q₀ : Fin (N + 1) → ℝ := fun k ↦ Cmat⁻¹ (Fin.last N) k
  have hq₀_pow : ∀ j : Fin (N + 1), q₀ ⬝ᵥ ((A₀ ^ j.1) *ᵥ b) = if j.1 = N then 1 else 0 := by
    intro j
    have hmul : (Cmat⁻¹ * Cmat) (Fin.last N) j =
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (Fin.last N) j := by
      rw [Matrix.nonsing_inv_mul Cmat hCdet]
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    have hdot : q₀ ⬝ᵥ ((A₀ ^ j.1) *ᵥ b) =
        ∑ k : Fin (N + 1), Cmat⁻¹ (Fin.last N) k * Cmat k j := rfl
    rw [hdot, hmul]
    by_cases hj : j.1 = N
    · have hjeq : Fin.last N = j := Fin.ext hj.symm
      simp [hj, hjeq]
    · have hjne : Fin.last N ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
      simp [hj, hjne]
  have hq₀_le : ∀ m : ℕ, m ≤ N → q₀ ⬝ᵥ ((A₀ ^ m) *ᵥ b) = if m = N then 1 else 0 :=
    fun m hm ↦ hq₀_pow ⟨m, Nat.lt_succ_of_le hm⟩
  set Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i k ↦ (q₀ ᵥ* (A₀ ^ i.1)) k
  have hQC_entry : ∀ i j : Fin (N + 1), (Q * Cmat) i j = q₀ ⬝ᵥ ((A₀ ^ (i.1 + j.1)) *ᵥ b) := by
    intro i j
    change (q₀ ᵥ* (A₀ ^ i.1)) ⬝ᵥ ((A₀ ^ j.1) *ᵥ b) = _
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← pow_add]
  set Mtri : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (Q * Cmat).submatrix id Fin.revPerm
  have hMtri_low : Mtri.IsLowerTriangular := by
    intro i j hij
    have hij_lt : i.1 < j.1 := hij
    change (Q * Cmat) i (Fin.rev j) = 0
    rw [hQC_entry, Fin.val_rev]
    have hj_bound : j.1 < N + 1 := j.2
    have hsum_lt : i.1 + (N + 1 - (j.1 + 1)) < N := by omega
    rw [hq₀_le _ hsum_lt.le, ite_eq_right hsum_lt.ne]
  have hMtri_det : Mtri.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Mtri hMtri_low]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change (Q * Cmat) i (Fin.rev i) = 1
    rw [hQC_entry, Fin.val_rev]
    have hi_bound : i.1 < N + 1 := i.2
    have hsum_eq : i.1 + (N + 1 - (i.1 + 1)) = N := by omega
    rw [hq₀_le _ hsum_eq.le, ite_eq_left hsum_eq]
  have hQ_unit : IsUnit Q := by
    have hQC_det_ne : (Q * Cmat).det ≠ 0 := by
      let σ : Equiv.Perm (Fin (N + 1)) := Fin.revPerm
      have hperm : Mtri.det = Equiv.Perm.sign σ * (Q * Cmat).det := by
        simpa [Mtri, σ] using Matrix.det_permute' σ (Q * Cmat)
      intro h0
      rw [h0, mul_zero, hMtri_det] at hperm
      exact one_ne_zero hperm
    have hQ_det_ne : Q.det ≠ 0 := fun hQ0 ↦ hQC_det_ne (by rw [Matrix.det_mul, hQ0, zero_mul])
    exact (Matrix.isUnit_iff_isUnit_det Q).mpr hQ_det_ne.isUnit
  have hp_expand : p = X ^ (N + 1) + ∑ r : Fin (N + 1), C (p.coeff r.1) * X ^ r.1 := by
    ext m
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rcases lt_trichotomy m (N + 1) with hm | rfl | hm
    · rw [ite_eq_right hm.ne, zero_add, Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro r _ hrm
        exact ite_eq_right fun hEq ↦ hrm (Fin.ext hEq.symm)
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_left rfl, Finset.sum_eq_zero (fun r _ ↦ ite_eq_right (Nat.ne_of_lt r.2).symm),
        add_zero, ← hp_deg, hp_monic.coeff_natDegree]
    · rw [ite_eq_right hm.ne', zero_add,
        Finset.sum_eq_zero (fun r _ ↦ ite_eq_right (Nat.ne_of_lt (r.2.trans hm)).symm),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hm)]
  have haeval_p : Polynomial.aeval A₀ p =
      A₀ ^ (N + 1) + ∑ r : Fin (N + 1), p.coeff r.1 • A₀ ^ r.1 := by
    conv_lhs => rw [hp_expand]
    simp [map_add, map_pow, map_sum, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  set c : Fin (N + 1) → ℝ := fun r ↦ p.coeff r.1
  set Bcomp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.brunovskyStateFeedbackMatrix (N + 1) c
  set K := sisoAckermannGainVec A₀ b p
  have hQ_vecMulVec : ∀ (i j : Fin (N + 1)),
      (Q * Matrix.vecMulVec b K) i j = ((q₀ ᵥ* (A₀ ^ i.1)) ⬝ᵥ b) * K j := by
    intro i j
    simp only [Q, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, dotProduct,
      Finset.sum_mul, mul_assoc]
  have hintertwine : Q * (A₀ + Matrix.vecMulVec b K) = Bcomp * Q := by
    ext i j
    by_cases hilt : i.1 < N
    · have hi_succ : i.1 + 1 < N + 1 := by omega
      have hi_ne_last : i.1 + 1 ≠ N + 1 := Nat.ne_of_lt hi_succ
      have hqb_zero : (q₀ ᵥ* (A₀ ^ i.1)) ⬝ᵥ b = 0 := by
        rw [← Matrix.dotProduct_mulVec, hq₀_le i.1 hilt.le, ite_eq_right hilt.ne]
      have hlhs : (Q * (A₀ + Matrix.vecMulVec b K)) i j = (q₀ ᵥ* (A₀ ^ (i.1 + 1))) j := by
        rw [Matrix.mul_add, Matrix.add_apply, hQ_vecMulVec, hqb_zero, zero_mul, add_zero]
        have hQA : (Q * A₀) i j = ((q₀ ᵥ* (A₀ ^ i.1)) ᵥ* A₀) j := rfl
        rw [hQA, Matrix.vecMul_vecMul, ← pow_succ]
      have hrhs : (Bcomp * Q) i j = (q₀ ᵥ* (A₀ ^ (i.1 + 1))) j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1 + 1, hi_succ⟩]
        · dsimp only [Bcomp, Q]
          rw [Matrix.brunovskyStateFeedbackMatrix_apply, ite_eq_left rfl, ite_eq_right hi_ne_last,
            zero_mul, sub_zero, one_mul, Matrix.of_apply]
        · intro r _ hri
          have hne1 : i.1 + 1 ≠ r.1 := fun hEq ↦ hri (Fin.ext hEq.symm)
          dsimp only [Bcomp]
          rw [Matrix.brunovskyStateFeedbackMatrix_apply, ite_eq_right hne1,
            ite_eq_right hi_ne_last, zero_mul, sub_zero, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hlhs, hrhs]
    · have hiN : i.1 = N := by have := i.2; omega
      have hqb_one : (q₀ ᵥ* (A₀ ^ i.1)) ⬝ᵥ b = 1 := by
        rw [← Matrix.dotProduct_mulVec, hiN, hq₀_le N le_rfl, ite_eq_left rfl]
      have hlhs : (Q * (A₀ + Matrix.vecMulVec b K)) i j =
          -∑ r : Fin (N + 1), c r * (q₀ ᵥ* (A₀ ^ r.1)) j := by
        rw [Matrix.mul_add, Matrix.add_apply, hQ_vecMulVec, hqb_one, one_mul]
        have hQA : (Q * A₀) i j = (q₀ ᵥ* (A₀ ^ (N + 1))) j := by
          change ((q₀ ᵥ* (A₀ ^ i.1)) ᵥ* A₀) j = _
          rw [Matrix.vecMul_vecMul, ← pow_succ, hiN]
        rw [hQA]
        dsimp only [K]
        rw [sisoAckermannGainVec_def, haeval_p, Pi.neg_apply, Matrix.vecMul_add, Pi.add_apply]
        have hsum_vecMul : (q₀ ᵥ* ∑ r : Fin (N + 1), c r • A₀ ^ r.1) j =
            ∑ r : Fin (N + 1), c r * (q₀ ᵥ* (A₀ ^ r.1)) j := by
          simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [hsum_vecMul]
        ring
      have hrhs : (Bcomp * Q) i j = -∑ r : Fin (N + 1), c r * (q₀ ᵥ* (A₀ ^ r.1)) j := by
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hne1 : i.1 + 1 ≠ r.1 := by have := r.2; omega
        have hi_last : i.1 + 1 = N + 1 := by omega
        dsimp only [Bcomp, Q]
        rw [Matrix.brunovskyStateFeedbackMatrix_apply, ite_eq_right hne1, ite_eq_left hi_last,
          Matrix.of_apply]
        ring
      rw [hlhs, hrhs]
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
  have hconj : A₀ + Matrix.vecMulVec b K = (Q⁻¹ * Bcomp) * Q := by
    calc A₀ + Matrix.vecMulVec b K
        = Q⁻¹ * (Q * (A₀ + Matrix.vecMulVec b K)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQdet, Matrix.one_mul]
      _ = (Q⁻¹ * Bcomp) * Q := by rw [hintertwine, ← Matrix.mul_assoc]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQdet,
    Matrix.one_mul]
  dsimp only [Bcomp, c]
  rw [Matrix.charpoly_brunovskyStateFeedbackMatrix, ← hp_expand]

/-- Euclidean `ℓ²`-norm bound on Ackermann's state-feedback gain vector:
`‖K‖₂ ≤ ‖(sisoControllabilityMatrix A₀ b)⁻¹‖ * ‖Polynomial.aeval A₀ p‖`. -/
theorem norm_toLp_sisoAckermannGainVec_le {N : ℕ}
    (A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (b : Fin (N + 1) → ℝ) (p : ℝ[X]) :
    ‖(WithLp.toLp 2 (sisoAckermannGainVec A₀ b p) : EuclideanSpace ℝ (Fin (N + 1)))‖ ≤
      ‖(sisoControllabilityMatrix A₀ b)⁻¹‖ * ‖Polynomial.aeval A₀ p‖ := by
  set M := (sisoControllabilityMatrix A₀ b)⁻¹ * Polynomial.aeval A₀ p
  set eLast : EuclideanSpace ℝ (Fin (N + 1)) := PiLp.single 2 (Fin.last N) (1 : ℝ)
  have he_norm : ‖eLast‖ = 1 := by simp [eLast, PiLp.norm_single]
  have hEq : (WithLp.toLp 2 (sisoAckermannGainVec A₀ b p) : EuclideanSpace ℝ (Fin (N + 1))) =
      -(Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) Mᵀ eLast) := by
    ext j
    rw [PiLp.neg_apply, Matrix.toEuclideanCLM_apply_apply]
    change sisoAckermannGainVec A₀ b p j = -∑ r : Fin (N + 1), Mᵀ j r * eLast r
    have hsum_rhs : ∑ r : Fin (N + 1), Mᵀ j r * eLast r = M (Fin.last N) j := by
      rw [Finset.sum_eq_single (Fin.last N)]
      · dsimp only [eLast]
        rw [Matrix.transpose_apply, PiLp.single_eq_same, mul_one]
      · intro r _ hr
        dsimp only [eLast]
        rw [PiLp.single_eq_of_ne 2 hr, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum_rhs, sisoAckermannGainVec_apply]
    rfl
  rw [hEq, norm_neg]
  calc ‖Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) Mᵀ eLast‖
      ≤ ‖Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℝ) Mᵀ‖ * ‖eLast‖ :=
        ContinuousLinearMap.le_opNorm _ eLast
    _ = ‖M‖ := by rw [he_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_transpose]
    _ ≤ ‖(sisoControllabilityMatrix A₀ b)⁻¹‖ * ‖Polynomial.aeval A₀ p‖ :=
        Matrix.l2_opNorm_mul _ _

private lemma aeval_list_prod_X_sub_C_norm_le {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (l : List ℝ) :
    ‖Polynomial.aeval A₀ ((l.map fun r ↦ X - C r).prod)‖ ≤
      (l.map fun r ↦ ‖A₀ - r • (1 : Matrix (Fin n) (Fin n) ℝ)‖).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one]
    exact Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- Factored Euclidean `ℓ²`-norm bound on Ackermann's state-feedback gain vector when the target
characteristic polynomial is `∏ i : Fin (N + 1), (X - C (lam i))`:
`‖K‖₂ ≤ ‖C(A₀, b)⁻¹‖ * ∏ i : Fin (N + 1), ‖A₀ - lam i • 1‖`. -/
theorem norm_toLp_sisoAckermannGainVec_prod_le {N : ℕ}
    (A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (b : Fin (N + 1) → ℝ)
    (lam : Fin (N + 1) → ℝ) :
    ‖(WithLp.toLp 2 (sisoAckermannGainVec A₀ b (∏ i : Fin (N + 1), (X - C (lam i)))) :
        EuclideanSpace ℝ (Fin (N + 1)))‖ ≤
      ‖(sisoControllabilityMatrix A₀ b)⁻¹‖ *
        ∏ i : Fin (N + 1), ‖A₀ - lam i • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖ := by
  set l : List ℝ := (List.finRange (N + 1)).map lam
  have hpoly : (∏ i : Fin (N + 1), (X - C (lam i))) = (l.map fun r ↦ X - C r).prod := by
    rw [Fin.prod_univ_def, List.map_map]
    rfl
  have hscal : (∏ i : Fin (N + 1), ‖A₀ - lam i • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖) =
      (l.map fun r ↦ ‖A₀ - r • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)‖).prod := by
    rw [Fin.prod_univ_def, List.map_map]
    rfl
  refine (norm_toLp_sisoAckermannGainVec_le A₀ b _).trans ?_
  rw [hpoly, hscal]
  exact mul_le_mul_of_nonneg_left (aeval_list_prod_X_sub_C_norm_le A₀ l) (norm_nonneg _)

/-- **Closed-loop resolvent eigenvector identity**: if `A₀ - z • 1` is invertible and `z` is a
characteristic root of `F = A₀ + Matrix.vecMulVec b K` (i.e. `det (F - z • 1) = 0`), then
`v := (A₀ - z • 1)⁻¹ *ᵥ b` satisfies `1 + K ⬝ᵥ v = 0` and
`(A₀ + Matrix.vecMulVec b K) *ᵥ v = z • v`. -/
theorem closedLoop_eigenvector_of_det_eq_zero {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (b K : Fin m → ℝ) (z : ℝ)
    (hAz : IsUnit (A₀ - z • (1 : Matrix (Fin m) (Fin m) ℝ)))
    (hdet : (A₀ + Matrix.vecMulVec b K - z • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0) :
    1 + K ⬝ᵥ ((A₀ - z • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b) = 0 ∧
      (A₀ + Matrix.vecMulVec b K) *ᵥ ((A₀ - z • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b) =
        z • ((A₀ - z • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b) := by
  set M := A₀ - z • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hAz
  set v := M⁻¹ *ᵥ b
  have hshift : A₀ + Matrix.vecMulVec b K - z • (1 : Matrix (Fin m) (Fin m) ℝ) =
      M + Matrix.vecMulVec b K := by
    dsimp only [M]
    abel
  have hfactor : M + Matrix.vecMulVec b K = M * (1 + Matrix.vecMulVec v K) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    have hmulv : (M *ᵥ v) i = b i := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [← hmulv, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hdet_one : (1 + Matrix.vecMulVec v K).det = 1 + K ⬝ᵥ v := by
    rw [Matrix.det_add_vecMulVec_eq_add_adjugate, Matrix.det_one, Matrix.adjugate_one,
      Matrix.one_mulVec]
  have hscalar : 1 + K ⬝ᵥ v = 0 := by
    rw [hshift, hfactor, Matrix.det_mul, hdet_one] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left hMdet.ne_zero
  refine ⟨hscalar, ?_⟩
  have hAv : A₀ *ᵥ v = b + z • v := by
    have hMv : M *ᵥ v = b := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
    have hsub : A₀ *ᵥ v - z • v = b := by
      simpa [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hMv
    exact eq_add_of_sub_eq hsub
  have hvecMul : Matrix.vecMulVec b K *ᵥ v = (K ⬝ᵥ v) • b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [Matrix.add_mulVec, hAv, hvecMul]
  have hKb : (1 + K ⬝ᵥ v) • b = 0 := by rw [hscalar, zero_smul]
  rw [add_smul, one_smul] at hKb
  calc b + z • v + (K ⬝ᵥ v) • b
      = (b + (K ⬝ᵥ v) • b) + z • v := by abel
    _ = z • v := by rw [hKb, zero_add]

/-- **Cauchy eigenvector similarity diagonalization** for diagonal SISO pole placement:
let `A₀ = Matrix.diagonal μ` with injective `μ : Fin m → ℝ`, `∀ i, b i ≠ 0`, and distinct target
poles `lam : Fin m → ℝ` disjoint from `μ` (`∀ i j, μ i - lam j ≠ 0`). If `F = A₀ + vecMulVec b K`
has characteristic polynomial `∏ j : Fin m, (X - C (lam j))`, then the eigenvector matrix
`S := Matrix.diagonal b * Matrix.cauchySubMatrix μ lam` is invertible (`IsUnit S`), satisfies
`S.col j = (A₀ - lam j • 1)⁻¹ *ᵥ b`, and diagonalizes `F`:
`F = S * Matrix.diagonal lam * S⁻¹`. -/
theorem closedLoop_similarity_cauchy {m : ℕ} {μ b K lam : Fin m → ℝ}
    (hμ : Function.Injective μ) (hlam : Function.Injective lam)
    (hb : ∀ i, b i ≠ 0) (hdisj : ∀ i j, μ i - lam j ≠ 0)
    (hchar : (Matrix.diagonal μ + Matrix.vecMulVec b K).charpoly =
      ∏ j : Fin m, (X - C (lam j))) :
    let S := Matrix.diagonal b * Matrix.cauchySubMatrix μ lam
    IsUnit S ∧
      (∀ i j, S i j = (((Matrix.diagonal μ - lam j • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ b) i) ∧
      Matrix.diagonal μ + Matrix.vecMulVec b K = S * Matrix.diagonal lam * S⁻¹ := by
  intro S
  have hdiag_unit : IsUnit (Matrix.diagonal b) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (by rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i).isUnit)
  have hcauchy_unit : IsUnit (Matrix.cauchySubMatrix μ lam) :=
    (Matrix.isUnit_cauchySubMatrix_iff hdisj).mpr ⟨hμ, hlam⟩
  have hS_unit : IsUnit S := hdiag_unit.mul hcauchy_unit
  have hShift_eq : ∀ j : Fin m,
      Matrix.diagonal μ - lam j • (1 : Matrix (Fin m) (Fin m) ℝ) =
        Matrix.diagonal (fun i ↦ μ i - lam j) := by
    intro j
    ext i r
    by_cases hir : i = r <;> simp [hir]
  have hShift_inv : ∀ j : Fin m,
      (Matrix.diagonal μ - lam j • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
        Matrix.diagonal (fun i ↦ (μ i - lam j)⁻¹) := by
    intro j
    rw [hShift_eq j]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    exact mul_inv_cancel₀ (hdisj i j)
  have hS_cols : ∀ i j : Fin m,
      S i j = (((Matrix.diagonal μ - lam j • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ b) i := by
    intro i j
    rw [hShift_inv j, Matrix.mulVec_diagonal]
    dsimp only [S]
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro r _ hri
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hri), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  set F := Matrix.diagonal μ + Matrix.vecMulVec b K
  have hFS : F * S = S * Matrix.diagonal lam := by
    ext i j
    have hAz : IsUnit (Matrix.diagonal μ - lam j • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      rw [hShift_eq j]
      exact Matrix.isUnit_iff_isUnit_det _ |>.mpr
        (by rw [Matrix.det_diagonal]
            exact (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hdisj r j).isUnit)
    have hdet_zero : (F - lam j • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 := by
      have heval : F.charpoly.eval (lam j) = 0 := by
        rw [hchar, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [Matrix.eval_charpoly] at heval
      have hscal : Matrix.scalar (Fin m) (lam j) = lam j • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext r s
        by_cases hrs : r = s <;> simp [hrs]
      rw [hscal] at heval
      have hneg : F - lam j • (1 : Matrix (Fin m) (Fin m) ℝ) =
          -(lam j • (1 : Matrix (Fin m) (Fin m) ℝ) - F) := by abel
      rw [hneg, Matrix.det_neg, heval, mul_zero]
    have heig := (closedLoop_eigenvector_of_det_eq_zero (Matrix.diagonal μ) b K (lam j)
      hAz hdet_zero).2
    have hcol_eq : (fun r ↦ S r j) =
        ((Matrix.diagonal μ - lam j • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ b :=
      funext fun r ↦ hS_cols r j
    have hlhs : (F * S) i j = (F *ᵥ fun r ↦ S r j) i := rfl
    have hrhs : (S * Matrix.diagonal lam) i j = lam j * S i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro r _ hrj
        rw [Matrix.diagonal_apply_ne _ hrj, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hlhs, hcol_eq, heig, Pi.smul_apply, smul_eq_mul, ← hS_cols i j, hrhs]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  refine ⟨hS_unit, hS_cols, ?_⟩
  calc F = (F * S) * S⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
    _ = S * Matrix.diagonal lam * S⁻¹ := by rw [hFS]

end AckermannAndEigenvectors

/-! ### 5. Diagonalizable Matrix Exponential Decay and Shifted Lyapunov Singular-Value Bounds -/

section ExponentialAndLyapunovBounds

/-- Exact diagonalization of `NormedSpace.exp (t • F)` when `F = S * Matrix.diagonal d * S⁻¹`
with `IsUnit S`. -/
theorem exp_smul_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S : Matrix ι ι ℝ} {d : ι → ℝ} (hS : IsUnit S)
    (hF : F = S * Matrix.diagonal d * S⁻¹) (t : ℝ) :
    NormedSpace.exp (t • F) =
      S * Matrix.diagonal (fun i ↦ Real.exp (t * d i)) * S⁻¹ := by
  have hsmul : t • F = S * Matrix.diagonal (fun i ↦ t * d i) * S⁻¹ := by
    rw [hF, ← Matrix.smul_mul, ← Matrix.mul_smul S (t : ℝ), ← Matrix.diagonal_smul]
    rfl
  rw [hsmul, Matrix.exp_conj S (Matrix.diagonal fun i ↦ t * d i) hS, Matrix.exp_diagonal,
    Pi.exp_def]
  simp only [Real.exp_eq_exp_ℝ]

/-- **Quantitative `ℓ²`-operator norm bound** on `NormedSpace.exp (t • F)` for diagonalizable
`F = S * Matrix.diagonal d * S⁻¹`: if every eigenvalue satisfies `d i ≤ -μ` and `0 ≤ t`, then
`‖NormedSpace.exp (t • F)‖ ≤ ‖S⁻¹‖ * ‖S‖ * Real.exp (-μ * t)` (valid even on empty index types). -/
theorem l2_opNorm_exp_smul_le_of_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S : Matrix ι ι ℝ} {d : ι → ℝ} {μ : ℝ} (hS : IsUnit S)
    (hF : F = S * Matrix.diagonal d * S⁻¹) (hd : ∀ i, d i ≤ -μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • F)‖ ≤ ‖S⁻¹‖ * ‖S‖ * Real.exp (-μ * t) := by
  by_cases hne : Nonempty ι
  · rw [exp_smul_eq_conj_diagonal hS hF t]
    have hdiag_le : ‖(Matrix.diagonal (fun i ↦ Real.exp (t * d i)) : Matrix ι ι ℝ)‖ ≤
        Real.exp (-μ * t) := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [hd i])
    calc ‖S * Matrix.diagonal (fun i ↦ Real.exp (t * d i)) * S⁻¹‖
        ≤ ‖S * Matrix.diagonal (fun i ↦ Real.exp (t * d i))‖ * ‖S⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖(Matrix.diagonal (fun i ↦ Real.exp (t * d i)) : Matrix ι ι ℝ)‖) * ‖S⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖S‖ * Real.exp (-μ * t)) * ‖S⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiag_le (norm_nonneg _)) (norm_nonneg _)
      _ = ‖S⁻¹‖ * ‖S‖ * Real.exp (-μ * t) := by ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hzero : NormedSpace.exp (t • F) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- The shifted infinite-horizon observability/Lyapunov Gramian
`P = ∫ τ in Set.Ici 0, exp (τ • (F + lam • 1)ᵀ) * exp (τ • (F + lam • 1))`, realized as
`Matrix.infiniteControllabilityGramian (F + lam • 1)ᵀ 1`. -/
def shiftedLyapunovGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (lam : ℝ) : Matrix ι ι ℝ :=
  Matrix.infiniteControllabilityGramian (F + lam • (1 : Matrix ι ι ℝ))ᵀ (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `shiftedLyapunovGramian`. -/
theorem shiftedLyapunovGramian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (lam : ℝ) :
    shiftedLyapunovGramian F lam =
      Matrix.infiniteControllabilityGramian (F + lam • (1 : Matrix ι ι ℝ))ᵀ (1 : Matrix ι ι ℝ) := by
  rfl

/-- Symmetry of `shiftedLyapunovGramian F lam`. -/
theorem isSymm_shiftedLyapunovGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (lam : ℝ) :
    (shiftedLyapunovGramian F lam).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian _ _

/-- Positive semidefiniteness of `shiftedLyapunovGramian F lam`. -/
theorem posSemidef_shiftedLyapunovGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (lam : ℝ) :
    (shiftedLyapunovGramian F lam).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian _ _

/-- Strict positive definiteness of `shiftedLyapunovGramian F lam` when `F + lam • 1` is Hurwitz
stable. -/
theorem posDef_shiftedLyapunovGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} {lam : ℝ}
    (hHurw : (F + lam • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    (shiftedLyapunovGramian F lam).PosDef := by
  rw [shiftedLyapunovGramian_def, hHurw.transpose.posDef_infiniteControllabilityGramian_iff]
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card]
  by_cases hne : Nonempty ι
  · rw [eq_top_iff]
    intro x _
    rw [Matrix.reachableSubmoduleUpTo_def]
    have h0_mem : 0 ∈ Finset.range (Fintype.card ι) := Finset.mem_range.mpr Fintype.card_pos
    have hle : LinearMap.range (((F + lam • (1 : Matrix ι ι ℝ))ᵀ ^ 0 * 1).mulVecLin) ≤
        ⨆ k ∈ Finset.range (Fintype.card ι),
          LinearMap.range (((F + lam • (1 : Matrix ι ι ℝ))ᵀ ^ k * 1).mulVecLin) :=
      le_biSup (fun k ↦ LinearMap.range (((F + lam • (1 : Matrix ι ι ℝ))ᵀ ^ k * 1).mulVecLin))
        h0_mem
    exact hle ⟨x, by simp⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact Subsingleton.elim _ _

/-- **Shifted continuous Lyapunov equation**: if `F + lam • 1` is Hurwitz stable, then
`P := shiftedLyapunovGramian F lam` solves `Fᵀ * P + P * F + (2 * lam) • P = -1`, or equivalently
`(F + lam • 1)ᵀ * P + P * (F + lam • 1) = -1`. -/
theorem lyapunov_eq_shiftedLyapunovGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} {lam : ℝ}
    (hHurw : (F + lam • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    (F + lam • (1 : Matrix ι ι ℝ))ᵀ * shiftedLyapunovGramian F lam +
        shiftedLyapunovGramian F lam * (F + lam • (1 : Matrix ι ι ℝ)) = -1 ∧
      Fᵀ * shiftedLyapunovGramian F lam + shiftedLyapunovGramian F lam * F +
        (2 * lam) • shiftedLyapunovGramian F lam = -1 := by
  have h1 := hHurw.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
    (1 : Matrix ι ι ℝ)
  rw [Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one,
    ← shiftedLyapunovGramian_def] at h1
  refine ⟨h1, ?_⟩
  have hexpand : Fᵀ * shiftedLyapunovGramian F lam + shiftedLyapunovGramian F lam * F +
        (2 * lam) • shiftedLyapunovGramian F lam =
      (F + lam • (1 : Matrix ι ι ℝ))ᵀ * shiftedLyapunovGramian F lam +
        shiftedLyapunovGramian F lam * (F + lam • (1 : Matrix ι ι ℝ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_eq_mul]
    ring
  rw [hexpand, h1]

/-- Integral identity `exp (τ • (F + lam • 1)) = Real.exp (lam * τ) • exp (τ • F)` for real
square matrices. -/
theorem exp_smul_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (lam τ : ℝ) :
    NormedSpace.exp (τ • (F + lam • (1 : Matrix ι ι ℝ))) =
      Real.exp (lam * τ) • NormedSpace.exp (τ • F) := by
  have hcomm : Commute (τ • F) ((τ * lam) • (1 : Matrix ι ι ℝ)) :=
    ((Commute.one_right F).smul_left τ).smul_right (τ * lam)
  have hsplit : τ • (F + lam • (1 : Matrix ι ι ℝ)) =
      τ • F + (τ * lam) • (1 : Matrix ι ι ℝ) := by
    rw [smul_add, smul_smul]
  have hone : NormedSpace.exp ((τ * lam) • (1 : Matrix ι ι ℝ)) =
      Real.exp (lam * τ) • (1 : Matrix ι ι ℝ) := by
    have hdiag1 : ((τ * lam) • (1 : Matrix ι ι ℝ)) = Matrix.diagonal (fun _ : ι ↦ τ * lam) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hdiag2 : Real.exp (lam * τ) • (1 : Matrix ι ι ℝ) =
        Matrix.diagonal (fun _ : ι ↦ Real.exp (lam * τ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag1, hdiag2, Matrix.exp_diagonal]
    congr 1
    ext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ, mul_comm]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hone, Matrix.mul_smul, Matrix.mul_one]

/-- **Lyapunov maximum singular-value integral bound**: if `F + lam • 1` is Hurwitz stable, then
the operator norm `‖shiftedLyapunovGramian F lam‖` (which equals `λ_max(P)` when `Nonempty ι`) is
bounded above by `∫ τ in Set.Ici 0, Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2`. -/
theorem l2_opNorm_shiftedLyapunovGramian_le_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} {lam : ℝ}
    (hHurw : (F + lam • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2)
        (Set.Ici (0 : ℝ)) ∧
      ‖shiftedLyapunovGramian F lam‖ ≤
        ∫ τ in Set.Ici (0 : ℝ), Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2 := by
  let : NormedSpace ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  set A := F + lam • (1 : Matrix ι ι ℝ)
  have hint_mat : IntegrableOn
      (fun τ : ℝ ↦ NormedSpace.exp (τ • Aᵀ) * (1 * (1 : Matrix ι ι ℝ)ᵀ) *
        NormedSpace.exp (τ • Aᵀᵀ))
      (Set.Ici (0 : ℝ)) :=
    hHurw.transpose.integrableOn_exp_smul_mul_exp_smul_transpose (1 * (1 : Matrix ι ι ℝ)ᵀ)
  have hnorm_eq : ∀ τ : ℝ,
      ‖NormedSpace.exp (τ • Aᵀ) * (1 * (1 : Matrix ι ι ℝ)ᵀ) * NormedSpace.exp (τ • Aᵀᵀ)‖ =
        Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2 := by
    intro τ
    rw [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, Matrix.transpose_transpose,
      ← Matrix.transpose_smul, Matrix.exp_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, exp_smul_add_smul_one, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hint_scal : IntegrableOn
      (fun τ : ℝ ↦ Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2)
      (Set.Ici (0 : ℝ)) := by
    change Integrable _ _
    simpa only [hnorm_eq] using hint_mat.norm
  refine ⟨hint_scal, ?_⟩
  rw [shiftedLyapunovGramian_def, Matrix.infiniteControllabilityGramian_def]
  calc ‖∫ τ in Set.Ici (0 : ℝ),
        NormedSpace.exp (τ • Aᵀ) * (1 * (1 : Matrix ι ι ℝ)ᵀ) * NormedSpace.exp (τ • Aᵀᵀ)‖
      ≤ ∫ τ in Set.Ici (0 : ℝ),
          ‖NormedSpace.exp (τ • Aᵀ) * (1 * (1 : Matrix ι ι ℝ)ᵀ) * NormedSpace.exp (τ • Aᵀᵀ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ τ in Set.Ici (0 : ℝ), Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2 := by
        simp only [hnorm_eq]

/-- **Quantitative upper bound on `‖shiftedLyapunovGramian F lam‖`**: if `F + lam • 1` is Hurwitz
stable, `0 < lam`, and `‖NormedSpace.exp (τ • F)‖ ≤ C * Real.exp (-3 * lam * τ)` for all `τ ≥ 0`,
then `‖shiftedLyapunovGramian F lam‖ ≤ C ^ 2 / (4 * lam)`. -/
theorem l2_opNorm_shiftedLyapunovGramian_le_of_exp_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} {lam C : ℝ}
    (hHurw : (F + lam • (1 : Matrix ι ι ℝ)).IsHurwitzStable)
    (hlam : 0 < lam)
    (hdecay : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp (τ • F)‖ ≤ C * Real.exp (-3 * lam * τ)) :
    ‖shiftedLyapunovGramian F lam‖ ≤ C ^ 2 / (4 * lam) := by
  obtain ⟨hint, hle⟩ := l2_opNorm_shiftedLyapunovGramian_le_integral hHurw
  have hdom_ioi : IntegrableOn (fun τ : ℝ ↦ C ^ 2 * Real.exp (-(4 * lam) * τ))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(4 * lam)) (by linarith) 0).const_mul (C ^ 2)
  have hdom_ici : IntegrableOn (fun τ : ℝ ↦ C ^ 2 * Real.exp (-(4 * lam) * τ))
      (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hdom_ioi
  have hint_le : (∫ τ in Set.Ici (0 : ℝ),
      Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2) ≤
      ∫ τ in Set.Ici (0 : ℝ), C ^ 2 * Real.exp (-(4 * lam) * τ) := by
    refine setIntegral_mono_on hint hdom_ici measurableSet_Ici fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := hτ
    have hsq : ‖NormedSpace.exp (τ • F)‖ ^ 2 ≤ (C * Real.exp (-3 * lam * τ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdecay τ hτ0) 2
    calc Real.exp (2 * lam * τ) * ‖NormedSpace.exp (τ • F)‖ ^ 2
        ≤ Real.exp (2 * lam * τ) * (C * Real.exp (-3 * lam * τ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
      _ = C ^ 2 * (Real.exp (2 * lam * τ) * (Real.exp (-3 * lam * τ) * Real.exp (-3 * lam * τ))) :=
          by ring
      _ = C ^ 2 * Real.exp (-(4 * lam) * τ) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  have heval : (∫ τ in Set.Ici (0 : ℝ), C ^ 2 * Real.exp (-(4 * lam) * τ)) =
      C ^ 2 / (4 * lam) := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (a := -(4 * lam)) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  exact hle.trans (hint_le.trans_eq heval)

/-- **Strict lower bound on the smallest eigenvalue of `shiftedLyapunovGramian F lam`**:
if `ι` is nonempty and `F + lam • 1` is Hurwitz stable, then `‖F + lam • 1‖ > 0` and the smallest
eigenvalue `λ_min(P)` of `P := shiftedLyapunovGramian F lam` satisfies
`1 / (4 * ‖F + lam • 1‖) < λ_min(P)` (and the sharper bound `√3 / (4 * ‖F + lam • 1‖) ≤ λ_min(P)`).
-/
theorem lt_eigenvalues₀_last_shiftedLyapunovGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : Matrix ι ι ℝ} {lam : ℝ}
    (hHurw : (F + lam • (1 : Matrix ι ι ℝ)).IsHurwitzStable)
    (hP : (shiftedLyapunovGramian F lam).PosSemidef := posSemidef_shiftedLyapunovGramian F lam) :
    0 < ‖F + lam • (1 : Matrix ι ι ℝ)‖ ∧
      1 / (4 * ‖F + lam • (1 : Matrix ι ι ℝ)‖) <
        hP.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set P := shiftedLyapunovGramian F lam
  set A : Matrix ι ι ℝ := F + lam • (1 : Matrix ι ι ℝ)
  have hlyap : Aᵀ * P + P * A = -1 := (lyapunov_eq_shiftedLyapunovGramian hHurw).1
  have hPsym : Pᵀ = P := isSymm_shiftedLyapunovGramian F lam
  let M : Matrix ι ι ℝ := (2 : ℝ) • (Aᵀ * P) + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)
  have hM_expand : Mᵀ * M =
      (4 : ℝ) • (P * A * Aᵀ * P) - (3 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
    have hMT : Mᵀ = (2 : ℝ) • (P * A) + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      dsimp only [M]
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_mul, hPsym, Matrix.transpose_transpose, Matrix.transpose_one]
    have hlin : P * A + Aᵀ * P = -(1 : Matrix ι ι ℝ) := by
      rw [add_comm, hlyap]
    have hquad_mul :
        ((2 : ℝ) • (P * A) + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) *
          ((2 : ℝ) • (Aᵀ * P) + (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) =
        (4 : ℝ) • ((P * A) * (Aᵀ * P)) + ((P * A) + (Aᵀ * P)) +
          (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hMT]
    dsimp only [M]
    rw [hquad_mul, hlin]
    have hPA_assoc : (P * A) * (Aᵀ * P) = P * A * Aᵀ * P := by
      simp only [Matrix.mul_assoc]
    rw [hPA_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hunit_bound : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
      (3 / 16 : ℝ) ≤ ‖A‖ ^ 2 * ‖P.toEuclideanLin u‖ ^ 2 := by
    intro u hu
    have hpsd : 0 ≤ ⟪u, (Mᵀ * M).toEuclideanLin u⟫_ℝ := by
      have hm1 : Mᵀ * M = Mᴴ * (1 : Matrix ι ι ℝ) * M := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
      rw [hm1, ← Matrix.inner_toEuclideanLin_toEuclideanLin M 1 u,
        show (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id by ext x i; simp,
        LinearMap.id_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hquad_PAA : ⟪u, (P * A * Aᵀ * P).toEuclideanLin u⟫_ℝ =
        ‖Aᵀ.toEuclideanLin (P.toEuclideanLin u)‖ ^ 2 := by
      have h1 : P * A * Aᵀ * P = (Aᵀ * P)ᴴ * (1 : Matrix ι ι ℝ) * (Aᵀ * P) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hPsym,
          Matrix.transpose_transpose, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [h1, ← Matrix.inner_toEuclideanLin_toEuclideanLin (Aᵀ * P) 1 u]
      have hmul_act : (Aᵀ * P).toEuclideanLin u = Aᵀ.toEuclideanLin (P.toEuclideanLin u) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hone_act : (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := by
        ext x i
        simp [Matrix.toEuclideanLin]
      rw [hmul_act, hone_act, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    have hone_act : (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [hM_expand, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hquad_PAA, hone_act, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hpsd
    have h316 : (3 / 16 : ℝ) ≤ ‖Aᵀ.toEuclideanLin (P.toEuclideanLin u)‖ ^ 2 := by linarith
    have hAT_le : ‖Aᵀ.toEuclideanLin (P.toEuclideanLin u)‖ ≤ ‖A‖ * ‖P.toEuclideanLin u‖ := by
      have hclm := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Aᵀ).le_opNorm (P.toEuclideanLin u)
      rwa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_transpose]
        at hclm
    exact h316.trans (pow_le_pow_left₀ (norm_nonneg _) hAT_le 2 |>.trans_eq (mul_pow _ _ _))
  set idx : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set u := b idx
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
  have heig : P.toEuclideanLin u = hP.isHermitian.eigenvalues₀ idx • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx
  have hlam_nn : 0 ≤ hP.isHermitian.eigenvalues₀ idx := hP.eigenvalues₀_nonneg idx
  have hPu_norm : ‖P.toEuclideanLin u‖ = hP.isHermitian.eigenvalues₀ idx := by
    rw [heig, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_nn, hu_norm, mul_one]
  have hprod_sq : (3 / 16 : ℝ) ≤ (‖A‖ * hP.isHermitian.eigenvalues₀ idx) ^ 2 := by
    rw [mul_pow, ← hPu_norm]
    exact hunit_bound u hu_norm
  have hA_pos : 0 < ‖A‖ := by
    by_contra hle
    have hA0 : ‖A‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg A)
    rw [hA0, zero_mul, zero_pow two_ne_zero] at hprod_sq
    linarith
  refine ⟨hA_pos, ?_⟩
  have h116 : (1 / 4 : ℝ) ^ 2 < (‖A‖ * hP.isHermitian.eigenvalues₀ idx) ^ 2 := by
    calc (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
      _ < 3 / 16 := by norm_num
      _ ≤ (‖A‖ * hP.isHermitian.eigenvalues₀ idx) ^ 2 := hprod_sq
  have hprod_gt : (1 / 4 : ℝ) < ‖A‖ * hP.isHermitian.eigenvalues₀ idx := by
    by_contra hle
    have hsq_le : (‖A‖ * hP.isHermitian.eigenvalues₀ idx) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hA_pos.le hlam_nn) (not_lt.mp hle) 2
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

end ExponentialAndLyapunovBounds

end Papers.arxiv_2607_03031
