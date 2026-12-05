module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Truncated Positive Spectral Powers and Endpoint Signs for Path Perturbations

This module develops the truncated positive spectral functional calculus $Q_+^s$ for real
symmetric matrices and proves, in Lean with standard axioms, that the endpoint entry of
$(I + c A(P_k))_+^{p - 3}$ is strictly negative both for noninteger exponents $p > 2$ (with
$k = \lfloor p \rfloor$ and $c$ below the spectral-radius reciprocal) and for integer exponents
$p = m \ge 3$ (with $k = m$ and $c$ chosen across the first spectral threshold).

## Main declarations

- **Truncated positive spectral power and eigenbasis invariance**:
  `Papers.arxiv_2609_13476.posSpectralPower`,
  `Papers.arxiv_2609_13476.posSpectralPower_eq_sum_orthonormalBasis`,
  `Papers.arxiv_2609_13476.posSpectralPower_zero_mul_self`,
  `Papers.arxiv_2609_13476.pow_eq_sum_orthonormalBasis`.
- **Path-graph walk powers, explicit sine eigenbasis, and limit quotient $Q = I_k + c A(P_k)$**:
  `Papers.arxiv_2609_13476.adjMatrix_pathGraph_pow_nonneg`,
  `Papers.arxiv_2609_13476.adjMatrix_pathGraph_pow_end_eq_zero`,
  `Papers.arxiv_2609_13476.adjMatrix_pathGraph_pow_pred_end_eq_one`,
  `Papers.arxiv_2609_13476.pathSineVec`, `Papers.arxiv_2609_13476.pathSineBasis`,
  `Papers.arxiv_2609_13476.adjMatrix_pathGraph_mulVec_pathSineVec`,
  `Papers.arxiv_2609_13476.orthonormal_pathSineVec`,
  `Papers.arxiv_2609_13476.limitQuotient`, `Papers.arxiv_2609_13476.limitQuotientEigenvalue`,
  `Papers.arxiv_2609_13476.range_eigenvalues_limitQuotient`,
  `Papers.arxiv_2609_13476.eigenvalues_limitQuotient_ne_zero_iff`,
  `Papers.arxiv_2609_13476.eigenvalues₀_limitQuotient_of_nonneg`.
- **Noninteger exponents $p > 2$**:
  `Papers.arxiv_2609_13476.rwindow_of_two_lt_not_int`,
  `Papers.arxiv_2609_13476.exists_rat_nonint_threshold`, `Papers.arxiv_2609_13476.pathSignDiag`,
  `Papers.arxiv_2609_13476.posSpectralPower_limitQuotient_eq_conj_neg`,
  `Papers.arxiv_2609_13476.hasSum_posSpectralPower_limitQuotient_neg`,
  `Papers.arxiv_2609_13476.neg_one_pow_mul_choose_mul_neg_one_pow_pos`,
  `Papers.arxiv_2609_13476.posSpectralPower_limitQuotient_end_neg_of_not_int`.
- **Integer exponents $p = m \ge 3$**:
  `Papers.arxiv_2609_13476.exists_rat_int_threshold`,
  `Papers.arxiv_2609_13476.limitQuotientEigenvalue_last_neg`,
  `Papers.arxiv_2609_13476.limitQuotientEigenvalue_pos_of_ne_last`,
  `Papers.arxiv_2609_13476.limitQuotient_pow_sub_three_end_eq_zero`,
  `Papers.arxiv_2609_13476.pathSineVec_last_mul_end`,
  `Papers.arxiv_2609_13476.posSpectralPower_limitQuotient_end_neg_of_int`.

## Source correspondence

Corresponds to `arXiv:2609.13476`:
- Section 2 (`main.tex` lines 100–110): definition of $Q_+^s$ (`posSpectralPower`), projector
  idempotence at $s = 0$ (`posSpectralPower_zero_mul_self`), and limit matrix $Q = I_k + c A(P_k)$
  (`limitQuotient`, `limitQuotientEigenvalue`).
- Section 3 (`main.tex` lines 241–307): fractional-exponent window (`rwindow_of_two_lt_not_int`),
  rational parameter existence (`exists_rat_nonint_threshold`), alternating sign similarity
  $Q^r = D M^r D$ (`posSpectralPower_limitQuotient_eq_conj_neg`), generalized binomial series
  expansion (`hasSum_posSpectralPower_limitQuotient_neg`), uniform summand sign
  (`neg_one_pow_mul_choose_mul_neg_one_pow_pos`), and strict endpoint negativity
  $(Q_+^{p - 3})_{1 k} < 0$ (`posSpectralPower_limitQuotient_end_neg_of_not_int`).
- Section 4 (`main.tex` lines 316–363): threshold parameter existence
  (`exists_rat_int_threshold`), single negative eigenvalue separation
  (`limitQuotientEigenvalue_last_neg`, `limitQuotientEigenvalue_pos_of_ne_last`), locality
  $(Q^{m - 3})_{1 m} = 0$ (`limitQuotient_pow_sub_three_end_eq_zero`), sine endpoint product
  (`pathSineVec_last_mul_end`), and strict endpoint negativity $(Q_+^{m - 3})_{1 m} < 0$
  (`posSpectralPower_limitQuotient_end_neg_of_int`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_13476

/-! ### 1. Truncated Positive Spectral Power and Basis Independence -/

section PosSpectralPower

/-- The truncated positive spectral power $Q_+^s = \sum_{\theta_j > 0} \theta_j^s w_j w_j^\top$ of
a finite-dimensional real Hermitian matrix $Q$ at a real exponent $s$. -/
noncomputable def posSpectralPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (s : ℝ) : Matrix ι ι ℝ :=
  ∑ j : ι, (if 0 < hQ.eigenvalues j then (hQ.eigenvalues j) ^ s else 0) •
    Matrix.vecMulVec ⇑(hQ.eigenvectorBasis j) ⇑(hQ.eigenvectorBasis j)

/-- Definitional expansion of `posSpectralPower`. -/
theorem posSpectralPower_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (s : ℝ) :
    posSpectralPower hQ s = ∑ j : ι, (if 0 < hQ.eigenvalues j then (hQ.eigenvalues j) ^ s else 0) •
      Matrix.vecMulVec ⇑(hQ.eigenvectorBasis j) ⇑(hQ.eigenvectorBasis j) := by rfl

/-- Matrix-entry formula for `posSpectralPower hQ s`. -/
@[simp, grind =]
theorem posSpectralPower_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (s : ℝ) (u v : ι) :
    posSpectralPower hQ s u v = ∑ j : ι,
      (if 0 < hQ.eigenvalues j then (hQ.eigenvalues j) ^ s else 0) *
        (⇑(hQ.eigenvectorBasis j) u * ⇑(hQ.eigenvectorBasis j) v) := by
  rw [posSpectralPower_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.vecMulVec_apply]

/-- The truncated positive spectral power `posSpectralPower hQ s` is symmetric. -/
theorem isSymm_posSpectralPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (s : ℝ) : (posSpectralPower hQ s).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, posSpectralPower_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The truncated positive spectral power `posSpectralPower hQ s` is Hermitian. -/
theorem isHermitian_posSpectralPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (s : ℝ) : (posSpectralPower hQ s).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_posSpectralPower hQ s

private lemma vecMulVec_mulVec_real {ι : Type*} [Fintype ι] (u v x : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = dotProduct v x • u := by
  ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = dotProduct ⇑x ⇑y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_eq_zero_of_isHermitian_eigenvector {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) {u v : ι → ℝ} {μ₁ μ₂ : ℝ}
    (hu : Q *ᵥ u = μ₁ • u) (hv : Q *ᵥ v = μ₂ • v) (hne : μ₁ ≠ μ₂) : dotProduct u v = 0 := by
  have hsymm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have h1 : dotProduct (Q *ᵥ u) v = μ₁ * dotProduct u v := by rw [hu, smul_dotProduct, smul_eq_mul]
  have h2 : dotProduct (Q *ᵥ u) v = μ₂ * dotProduct u v := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hv,
      smul_dotProduct, smul_eq_mul, dotProduct_comm]
  exact (mul_eq_zero.mp (show (μ₁ - μ₂) * dotProduct u v = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma matrix_eq_of_mulVec_orthonormalBasis_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) {M₁ M₂ : Matrix ι ι ℝ}
    (h : ∀ j : κ, M₁ *ᵥ ⇑(b j) = M₂ *ᵥ ⇑(b j)) : M₁ = M₂ := by
  classical
  have hvec : ∀ y : ι → ℝ, M₁ *ᵥ y = M₂ *ᵥ y := fun y ↦ by
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 y
    have hx : y = ∑ j : κ, ⟪b j, x⟫_ℝ • ⇑(b j) := by
      simpa [x] using congrArg WithLp.ofLp (b.sum_repr' x).symm
    rw [hx, Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h j]
  ext row col; simpa [Matrix.mulVec_single_one] using congrFun (hvec (Pi.single col 1)) row

private lemma sum_spectral_vecMulVec_mulVec_eigenvector {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (f : ℝ → ℝ)
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (θ : κ → ℝ)
    (hb : ∀ j : κ, Q *ᵥ ⇑(b j) = θ j • ⇑(b j))
    {x : EuclideanSpace ℝ ι} {μ : ℝ} (hx : Q *ᵥ ⇑x = μ • ⇑x) :
    (∑ j : κ, f (θ j) • Matrix.vecMulVec ⇑(b j) ⇑(b j)) *ᵥ ⇑x = f μ • ⇑x := by
  rw [Matrix.sum_mulVec]
  have hterm : ∀ j : κ,
      (f (θ j) • Matrix.vecMulVec ⇑(b j) ⇑(b j)) *ᵥ ⇑x = (f μ * ⟪b j, x⟫_ℝ) • ⇑(b j) := fun j ↦ by
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_real, smul_smul, euclidean_inner_eq_dotProduct]
    congr 1; by_cases hθ : θ j = μ
    · rw [hθ]
    · rw [dotProduct_eq_zero_of_isHermitian_eigenvector hQ (hb j) hx hθ, mul_zero, mul_zero]
  simp_rw [hterm, ← smul_smul, ← Finset.smul_sum]
  simpa using congrArg (f μ • ·) (congrArg WithLp.ofLp (b.sum_repr' x))

/-- Basis-independence of the truncated positive spectral power: for any finite orthonormal
eigenbasis `b` of `Q` with eigenvalues `θ`, `posSpectralPower hQ s` coincides with
`∑ j, (if 0 < θ j then (θ j) ^ s else 0) • vecMulVec (b j) (b j)`. -/
theorem posSpectralPower_eq_sum_orthonormalBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (s : ℝ)
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (θ : κ → ℝ)
    (hb : ∀ j : κ, Q *ᵥ ⇑(b j) = θ j • ⇑(b j)) :
    posSpectralPower hQ s =
      ∑ j : κ, (if 0 < θ j then (θ j) ^ s else 0) • Matrix.vecMulVec ⇑(b j) ⇑(b j) := by
  let f : ℝ → ℝ := fun t ↦ if 0 < t then t ^ s else 0
  refine matrix_eq_of_mulVec_orthonormalBasis_eq hQ.eigenvectorBasis fun k ↦ ?_
  exact (sum_spectral_vecMulVec_mulVec_eigenvector hQ f hQ.eigenvectorBasis hQ.eigenvalues
    hQ.mulVec_eigenvectorBasis (hQ.mulVec_eigenvectorBasis k)).trans
    (sum_spectral_vecMulVec_mulVec_eigenvector hQ f b θ hb (hQ.mulVec_eigenvectorBasis k)).symm

/-- At exponent `s = 0`, `posSpectralPower hQ 0` is an idempotent matrix (the orthogonal projector
onto the positive eigenspace of `Q`). -/
theorem posSpectralPower_zero_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) :
    posSpectralPower hQ 0 * posSpectralPower hQ 0 = posSpectralPower hQ 0 := by
  let f : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (0 : ℝ) else 0
  refine matrix_eq_of_mulVec_orthonormalBasis_eq hQ.eigenvectorBasis fun k ↦ ?_
  have hk : posSpectralPower hQ 0 *ᵥ ⇑(hQ.eigenvectorBasis k) =
      f (hQ.eigenvalues k) • ⇑(hQ.eigenvectorBasis k) :=
    sum_spectral_vecMulVec_mulVec_eigenvector hQ f hQ.eigenvectorBasis hQ.eigenvalues
      hQ.mulVec_eigenvectorBasis (hQ.mulVec_eigenvectorBasis k)
  rw [← Matrix.mulVec_mulVec, hk, Matrix.mulVec_smul, hk, smul_smul]
  congr 1; simp only [f, Real.rpow_zero]; split_ifs <;> ring

private lemma pow_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {v : ι → ℝ} {μ : ℝ} (hv : Q *ᵥ v = μ • v) (r : ℕ) :
    (Q ^ r) *ᵥ v = (μ ^ r) • v := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ']

/-- Natural-power spectral decomposition: for any finite orthonormal basis `b` of eigenvectors of
`Q` with eigenvalues `θ` and any `r : ℕ`, `Q ^ r = ∑ j, (θ j ^ r) • vecMulVec (b j) (b j)`. -/
theorem pow_eq_sum_orthonormalBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (θ : κ → ℝ)
    (hb : ∀ j : κ, Q *ᵥ ⇑(b j) = θ j • ⇑(b j)) (r : ℕ) :
    Q ^ r = ∑ j : κ, (θ j ^ r) • Matrix.vecMulVec ⇑(b j) ⇑(b j) := by
  classical
  refine matrix_eq_of_mulVec_orthonormalBasis_eq b fun m ↦ ?_
  rw [pow_mulVec_eigenvector Q (hb m) r, Matrix.sum_mulVec]
  have hterm : ∀ j : κ, ((θ j ^ r) • Matrix.vecMulVec ⇑(b j) ⇑(b j)) *ᵥ ⇑(b m) =
      if j = m then (θ m ^ r) • ⇑(b m) else 0 := fun j ↦ by
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_real, ← euclidean_inner_eq_dotProduct,
      orthonormal_iff_ite.mp b.orthonormal j m]
    split_ifs with hjm <;> simp [hjm]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end PosSpectralPower

/-! ### 2. Path Endpoint Powers, Explicit Sine Eigenbasis, and Limit Quotient -/

section PathSpectrumAndQuotient

/-- Every matrix power of `(SimpleGraph.pathGraph k).adjMatrix ℝ` has nonnegative entries. -/
theorem adjMatrix_pathGraph_pow_nonneg {k : ℕ} (j : ℕ) (u v : Fin k) :
    0 ≤ (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) u v := by
  induction j generalizing u v with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) ?_
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> positivity

private lemma adjMatrix_pathGraph_pow_eq_zero_of_lt {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (v : Fin k)
    (hj : j < v.val) : (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) ⟨0, hk⟩ v = 0 := by
  induction j generalizing v with
  | zero =>
    simp [show (⟨0, hk⟩ : Fin k) ≠ v from fun h ↦ by
      have hv := congrArg Fin.val h; simp only at hv; omega]
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs with hadj
    · rw [SimpleGraph.pathGraph_adj] at hadj; rw [ih w (by omega), zero_mul]
    · ring

/-- For `k ≥ 2` and `j < k - 1`, the `(0, k - 1)` endpoint entry of
`((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j` vanishes because the path distance is `k - 1`. -/
theorem adjMatrix_pathGraph_pow_end_eq_zero {k : ℕ} (hk : 2 ≤ k) {j : ℕ} (hj : j < k - 1) :
    (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) ⟨0, by omega⟩ ⟨k - 1, by omega⟩ = 0 :=
  adjMatrix_pathGraph_pow_eq_zero_of_lt (by omega) j ⟨k - 1, by omega⟩ hj

private lemma adjMatrix_pathGraph_pow_step_eq_one {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (hj : j < k) :
    (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) ⟨0, hk⟩ ⟨j, hj⟩ = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]; have hj_lt : j < k := by omega
    rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
    · have hadj : (SimpleGraph.pathGraph k).Adj ⟨j, hj_lt⟩ ⟨j + 1, hj⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      simp [ih hj_lt, SimpleGraph.adjMatrix_apply, hadj]
    · intro w _ hwne; simp only [SimpleGraph.adjMatrix_apply]; split_ifs with hadj
      · rw [SimpleGraph.pathGraph_adj] at hadj; dsimp only at hadj
        have hw_ne_val : w.val ≠ j := fun h ↦ hwne (Fin.ext h)
        rw [adjMatrix_pathGraph_pow_eq_zero_of_lt hk j w (by omega), zero_mul]
      · ring
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- For `k ≥ 1`, the `(0, k - 1)` endpoint entry of
`((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ (k - 1)` equals `1`. -/
theorem adjMatrix_pathGraph_pow_pred_end_eq_one {k : ℕ} (hk : 1 ≤ k) :
    (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ (k - 1)) ⟨0, hk⟩ ⟨k - 1, by omega⟩ = 1 :=
  adjMatrix_pathGraph_pow_step_eq_one hk (k - 1) (by omega)

/-- The `j`-th normalized sine eigenvector of `(SimpleGraph.pathGraph k).adjMatrix ℝ`, with entries
`√(2 / (k + 1)) * sin ((a + 1)(j + 1)π / (k + 1))`. -/
noncomputable def pathSineVec (k : ℕ) (j : Fin k) : Fin k → ℝ :=
  fun a ↦ Real.sqrt (2 / ((k : ℝ) + 1)) *
    Real.sin (((a.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((k : ℝ) + 1))

/-- Definitional expansion of `pathSineVec`. -/
theorem pathSineVec_def (k : ℕ) (j : Fin k) :
    pathSineVec k j = fun a ↦ Real.sqrt (2 / ((k : ℝ) + 1)) *
      Real.sin (((a.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((k : ℝ) + 1)) := by rfl

/-- Coordinate formula for `pathSineVec k j a`. -/
@[simp, grind =]
theorem pathSineVec_apply (k : ℕ) (j a : Fin k) :
    pathSineVec k j a = Real.sqrt (2 / ((k : ℝ) + 1)) *
      Real.sin (((a.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((k : ℝ) + 1)) := by rfl

/-- Each vector `pathSineVec k j` is an eigenvector of `(SimpleGraph.pathGraph k).adjMatrix ℝ`
with eigenvalue `SimpleGraph.pathAdjEigenvalue k j`. -/
theorem adjMatrix_pathGraph_mulVec_pathSineVec {k : ℕ} (j : Fin k) :
    (SimpleGraph.pathGraph k).adjMatrix ℝ *ᵥ pathSineVec k j =
      SimpleGraph.pathAdjEigenvalue k j • pathSineVec k j := by
  ext a
  let φ : ℝ := ((j.val : ℝ) + 1) * Real.pi / ((k : ℝ) + 1)
  let c₀ : ℝ := Real.sqrt (2 / ((k : ℝ) + 1))
  have hvec : ∀ b : Fin k, pathSineVec k j b = c₀ * Real.sin (((b.val : ℝ) + 1) * φ) := fun b ↦ by
    simp only [pathSineVec_apply, c₀, φ]; congr 2; ring
  have hadj_split : ∀ b : Fin k, ((SimpleGraph.pathGraph k).adjMatrix ℝ a b) =
      (if b.val + 1 = a.val then (1 : ℝ) else 0) +
        (if a.val + 1 = b.val then (1 : ℝ) else 0) := fun b ↦ by
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
    by_cases h1 : b.val + 1 = a.val
    · simp [h1, show ¬ (a.val + 1 = b.val) by omega]
    · by_cases h2 : a.val + 1 = b.val <;> simp [h1, h2]
  simp only [Pi.smul_apply, smul_eq_mul, SimpleGraph.pathAdjEigenvalue_apply]
  change ∑ b : Fin k, (SimpleGraph.pathGraph k).adjMatrix ℝ a b * pathSineVec k j b =
    2 * Real.cos φ * pathSineVec k j a
  simp_rw [hadj_split, add_mul, Finset.sum_add_distrib]
  have hleft : ∑ b : Fin k, (if b.val + 1 = a.val then (1 : ℝ) else 0) * pathSineVec k j b =
      c₀ * Real.sin ((a.val : ℝ) * φ) := by
    by_cases ha0 : a.val = 0
    · rw [Finset.sum_eq_zero]; · simp [ha0]
      intro b _; simp [show b.val + 1 ≠ a.val by omega]
    · have hb_lt : a.val - 1 < k := by omega
      rw [Finset.sum_eq_single ⟨a.val - 1, hb_lt⟩]
      · have hval : (a.val - 1) + 1 = a.val := by omega
        rw [hvec ⟨a.val - 1, hb_lt⟩]; simp only [hval, ↓reduceIte, one_mul]; congr 2
        have hcast : ((a.val - 1 : ℕ) : ℝ) + 1 = (a.val : ℝ) := by exact_mod_cast hval
        rw [hcast]
      · intro b _ hbne
        simp [show b.val + 1 ≠ a.val from fun h ↦ hbne (Fin.ext (by dsimp only; omega))]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hright : ∑ b : Fin k, (if a.val + 1 = b.val then (1 : ℝ) else 0) * pathSineVec k j b =
      c₀ * Real.sin (((a.val : ℝ) + 2) * φ) := by
    by_cases hak : a.val + 1 = k
    · rw [Finset.sum_eq_zero]
      · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have ha_cast : (a.val : ℝ) + 2 = (k : ℝ) + 1 := by
          exact_mod_cast (show a.val + 2 = k + 1 by omega)
        have harg : ((a.val : ℝ) + 2) * φ = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
          rw [ha_cast]; simp only [φ, Nat.cast_add, Nat.cast_one]; field_simp
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
      · intro b _; simp [show a.val + 1 ≠ b.val by omega]
    · have hb_lt : a.val + 1 < k := by omega
      rw [Finset.sum_eq_single ⟨a.val + 1, hb_lt⟩]
      · rw [hvec ⟨a.val + 1, hb_lt⟩]; simp only [↓reduceIte, one_mul, Nat.cast_add, Nat.cast_one]
        congr 2; ring
      · intro b _ hbne; simp [show a.val + 1 ≠ b.val from fun h ↦ hbne (Fin.ext h.symm)]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [hleft, hright, hvec a]
  have htrig : Real.sin ((a.val : ℝ) * φ) + Real.sin (((a.val : ℝ) + 2) * φ) =
      2 * Real.cos φ * Real.sin (((a.val : ℝ) + 1) * φ) := by
    rw [show (a.val : ℝ) * φ = ((a.val : ℝ) + 1) * φ - φ by ring,
      show ((a.val : ℝ) + 2) * φ = ((a.val : ℝ) + 1) * φ + φ by ring, Real.sin_sub, Real.sin_add]
    ring
  linear_combination c₀ * htrig

private lemma two_mul_sin_sq (θ : ℝ) : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [two_mul, Real.cos_add]; ring
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma sum_pathSineVec_sq (k : ℕ) (j : Fin k) : ∑ a : Fin k, pathSineVec k j a ^ 2 = 1 := by
  let φ : ℝ := ((j.val : ℝ) + 1) * Real.pi / ((k : ℝ) + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hφ_lt_pi : φ < Real.pi := by
    dsimp [φ]; rw [div_lt_iff₀ hk_pos]
    have hj_lt : (j.val : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by positivity) hφ_lt_pi
  have hsq : ∀ a : Fin k, pathSineVec k j a ^ 2 =
      (1 / ((k : ℝ) + 1)) * (1 - Real.cos ((2 * (a.val : ℝ) + 2) * φ)) := fun a ↦ by
    rw [pathSineVec_apply, show ((a.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((k : ℝ) + 1) =
      ((a.val : ℝ) + 1) * φ by dsimp [φ]; ring, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 := two_mul_sin_sq (((a.val : ℝ) + 1) * φ)
    rw [show 2 * (((a.val : ℝ) + 1) * φ) = (2 * (a.val : ℝ) + 2) * φ by ring] at h2
    linear_combination (1 / ((k : ℝ) + 1)) * h2
  simp_rw [hsq, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun a : ℕ ↦ 1 - Real.cos ((2 * (a : ℝ) + 2) * φ))]
  have htel : ∀ a : ℕ, 2 * Real.sin φ * Real.cos ((2 * (a : ℝ) + 2) * φ) =
      Real.sin ((2 * ((a + 1 : ℕ) : ℝ) + 1) * φ) - Real.sin ((2 * (a : ℝ) + 1) * φ) := fun a ↦ by
    rw [show (2 * ((a + 1 : ℕ) : ℝ) + 1) * φ = (2 * (a : ℝ) + 2) * φ + φ by push_cast; ring,
      show (2 * (a : ℝ) + 1) * φ = (2 * (a : ℝ) + 2) * φ - φ by ring, Real.sin_add, Real.sin_sub]
    ring
  have hcos_sum : ∑ a ∈ Finset.range k, Real.cos ((2 * (a : ℝ) + 2) * φ) = -1 := by
    refine mul_left_cancel₀ (ne_of_gt (by positivity : 0 < 2 * Real.sin φ)) ?_
    rw [Finset.mul_sum]; simp_rw [htel]
    rw [Finset.sum_range_sub (fun a : ℕ ↦ Real.sin ((2 * (a : ℝ) + 1) * φ)) k]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [show (2 * (k : ℝ) + 1) * φ = -φ + ((j.val + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      dsimp [φ]; push_cast; field_simp; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcos_sum]
  field_simp; ring

/-- The family of sine eigenvectors `pathSineVec k` forms an orthonormal family in
`EuclideanSpace ℝ (Fin k)`. -/
theorem orthonormal_pathSineVec (k : ℕ) :
    Orthonormal ℝ (fun j : Fin k ↦ WithLp.toLp 2 (pathSineVec k j)) := by
  rw [orthonormal_iff_ite]; intro i j; rw [euclidean_inner_eq_dotProduct]; split_ifs with hij
  · subst hij; simpa [dotProduct, sq] using sum_pathSineVec_sq k i
  · exact dotProduct_eq_zero_of_isHermitian_eigenvector
      (SimpleGraph.pathGraph k).isHermitian_adjMatrix_real
      (adjMatrix_pathGraph_mulVec_pathSineVec i) (adjMatrix_pathGraph_mulVec_pathSineVec j)
      ((SimpleGraph.pathAdjEigenvalue_strictAnti k).injective.ne hij)

private noncomputable def orthonormalBasisOfFin (k : ℕ) {f : Fin k → Fin k → ℝ}
    (hon : Orthonormal ℝ (fun j ↦ WithLp.toLp 2 (f j))) :
    OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
  OrthonormalBasis.mk hon (by
    rcases k with _ | k
    · intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · have hsp := (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent
        (by simp [finrank_euclideanSpace])).span_eq
      rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp; exact hsp.ge)

private lemma coe_orthonormalBasisOfFin (k : ℕ) {f : Fin k → Fin k → ℝ}
    (hon : Orthonormal ℝ (fun j ↦ WithLp.toLp 2 (f j))) (j : Fin k) :
    ⇑(orthonormalBasisOfFin k hon j) = f j := by rw [orthonormalBasisOfFin, OrthonormalBasis.coe_mk]

/-- The explicit normalized sine `OrthonormalBasis` of `EuclideanSpace ℝ (Fin k)` diagonalizing
`(SimpleGraph.pathGraph k).adjMatrix ℝ`. -/
noncomputable def pathSineBasis (k : ℕ) : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
  orthonormalBasisOfFin k (orthonormal_pathSineVec k)

/-- Coercion of `pathSineBasis k j` to a function `Fin k → ℝ` yields `pathSineVec k j`. -/
@[simp, grind =]
theorem coe_pathSineBasis (k : ℕ) (j : Fin k) : ⇑(pathSineBasis k j) = pathSineVec k j := by
  exact coe_orthonormalBasisOfFin k (orthonormal_pathSineVec k) j

/-- Eigenvalue action of `(SimpleGraph.pathGraph k).adjMatrix ℝ` on `pathSineBasis k`. -/
theorem adjMatrix_pathGraph_mulVec_pathSineBasis {k : ℕ} (j : Fin k) :
    (SimpleGraph.pathGraph k).adjMatrix ℝ *ᵥ ⇑(pathSineBasis k j) =
      SimpleGraph.pathAdjEigenvalue k j • ⇑(pathSineBasis k j) := by
  simpa using adjMatrix_pathGraph_mulVec_pathSineVec j

/-- The affine path perturbation matrix $Q = I_k + c A(P_k)$ arising as the scaled equitable
quotient limit of the clique-chain graph family. -/
noncomputable def limitQuotient (k : ℕ) (c : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 + c • (SimpleGraph.pathGraph k).adjMatrix ℝ

/-- Definitional expansion of `limitQuotient`. -/
theorem limitQuotient_def (k : ℕ) (c : ℝ) :
    limitQuotient k c = 1 + c • (SimpleGraph.pathGraph k).adjMatrix ℝ := by rfl

/-- Matrix-entry formula for `limitQuotient k c`. -/
@[simp, grind =]
theorem limitQuotient_apply (k : ℕ) (c : ℝ) (u v : Fin k) :
    limitQuotient k c u v =
      (if u = v then 1 else 0) + c * (SimpleGraph.pathGraph k).adjMatrix ℝ u v := by
  simp [limitQuotient, Matrix.one_apply]

/-- The `j`-th explicit eigenvalue $1 + c \lambda_j(P_k)$ of `limitQuotient k c`. -/
noncomputable def limitQuotientEigenvalue (k : ℕ) (c : ℝ) (j : Fin k) : ℝ :=
  1 + c * SimpleGraph.pathAdjEigenvalue k j

/-- Definitional expansion of `limitQuotientEigenvalue`. -/
theorem limitQuotientEigenvalue_def (k : ℕ) (c : ℝ) (j : Fin k) :
    limitQuotientEigenvalue k c j = 1 + c * SimpleGraph.pathAdjEigenvalue k j := by rfl

/-- Coordinate formula for `limitQuotientEigenvalue k c j`. -/
@[simp, grind =]
theorem limitQuotientEigenvalue_apply (k : ℕ) (c : ℝ) (j : Fin k) :
    limitQuotientEigenvalue k c j = 1 + c * SimpleGraph.pathAdjEigenvalue k j := by rfl

/-- The matrix `limitQuotient k c` is symmetric. -/
theorem isSymm_limitQuotient (k : ℕ) (c : ℝ) : (limitQuotient k c).IsSymm := by
  rw [Matrix.IsSymm, limitQuotient_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, SimpleGraph.transpose_adjMatrix]

/-- The matrix `limitQuotient k c` is Hermitian. -/
theorem isHermitian_limitQuotient (k : ℕ) (c : ℝ) : (limitQuotient k c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_limitQuotient k c

/-- Each sine vector `pathSineVec k j` is an eigenvector of `limitQuotient k c` with eigenvalue
`limitQuotientEigenvalue k c j`. -/
theorem limitQuotient_mulVec_pathSineVec {k : ℕ} (c : ℝ) (j : Fin k) :
    limitQuotient k c *ᵥ pathSineVec k j =
      limitQuotientEigenvalue k c j • pathSineVec k j := by
  rw [limitQuotient_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    adjMatrix_pathGraph_mulVec_pathSineVec, smul_smul, limitQuotientEigenvalue_def, add_smul,
    one_smul]

/-- Eigenvalue action of `limitQuotient k c` on `pathSineBasis k`. -/
theorem limitQuotient_mulVec_pathSineBasis {k : ℕ} (c : ℝ) (j : Fin k) :
    limitQuotient k c *ᵥ ⇑(pathSineBasis k j) =
      limitQuotientEigenvalue k c j • ⇑(pathSineBasis k j) := by
  simpa using limitQuotient_mulVec_pathSineVec c j

/-- Expansion of `posSpectralPower (isHermitian_limitQuotient k c) s` in `pathSineVec k`. -/
theorem posSpectralPower_limitQuotient_eq_sum (k : ℕ) (c s : ℝ) :
    posSpectralPower (isHermitian_limitQuotient k c) s = ∑ j : Fin k,
      (if 0 < limitQuotientEigenvalue k c j then (limitQuotientEigenvalue k c j) ^ s else 0) •
        Matrix.vecMulVec (pathSineVec k j) (pathSineVec k j) := by
  simpa using posSpectralPower_eq_sum_orthonormalBasis (isHermitian_limitQuotient k c) s
    (pathSineBasis k) (limitQuotientEigenvalue k c) (limitQuotient_mulVec_pathSineBasis c)

private lemma range_eigenvalues_subset_of_orthonormalBasis {ι κ₁ κ₂ : Type*} [Fintype ι]
    [Fintype κ₁] [Fintype κ₂] {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (b₁ : OrthonormalBasis κ₁ ℝ (EuclideanSpace ℝ ι)) (θ₁ : κ₁ → ℝ)
    (hb₁ : ∀ i : κ₁, Q *ᵥ ⇑(b₁ i) = θ₁ i • ⇑(b₁ i))
    (b₂ : OrthonormalBasis κ₂ ℝ (EuclideanSpace ℝ ι)) (θ₂ : κ₂ → ℝ)
    (hb₂ : ∀ j : κ₂, Q *ᵥ ⇑(b₂ j) = θ₂ j • ⇑(b₂ j)) : Set.range θ₁ ⊆ Set.range θ₂ := by
  rintro x ⟨i, rfl⟩
  have hex : ∃ j : κ₂, ⟪b₂ j, b₁ i⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall; apply b₁.orthonormal.ne_zero i
    rw [← b₂.sum_repr' (b₁ i)]; simp [hall]
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩; by_contra hne; apply hj; rw [euclidean_inner_eq_dotProduct]
  exact dotProduct_eq_zero_of_isHermitian_eigenvector hQ (hb₂ j) (hb₁ i) hne

/-- The set of Hermitian eigenvalues of `limitQuotient k c` coincides with the range of
`limitQuotientEigenvalue k c`. -/
theorem range_eigenvalues_limitQuotient (k : ℕ) (c : ℝ) :
    Set.range (isHermitian_limitQuotient k c).eigenvalues =
      Set.range (limitQuotientEigenvalue k c) := by
  let hQ := isHermitian_limitQuotient k c
  exact Set.Subset.antisymm
    (range_eigenvalues_subset_of_orthonormalBasis hQ hQ.eigenvectorBasis hQ.eigenvalues
      hQ.mulVec_eigenvectorBasis (pathSineBasis k) (limitQuotientEigenvalue k c)
      (limitQuotient_mulVec_pathSineBasis c))
    (range_eigenvalues_subset_of_orthonormalBasis hQ (pathSineBasis k)
      (limitQuotientEigenvalue k c) (limitQuotient_mulVec_pathSineBasis c)
      hQ.eigenvectorBasis hQ.eigenvalues hQ.mulVec_eigenvectorBasis)

/-- The Hermitian eigenvalues of `limitQuotient k c` are all nonzero if and only if all explicit
eigenvalues `limitQuotientEigenvalue k c j` are nonzero. -/
theorem eigenvalues_limitQuotient_ne_zero_iff (k : ℕ) (c : ℝ) :
    (∀ j : Fin k, (isHermitian_limitQuotient k c).eigenvalues j ≠ 0) ↔
      ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0 := by
  have h0 : (0 : ℝ) ∉ Set.range (isHermitian_limitQuotient k c).eigenvalues ↔
      (0 : ℝ) ∉ Set.range (limitQuotientEigenvalue k c) := by rw [range_eigenvalues_limitQuotient]
  simpa [Set.mem_range, eq_comm] using h0

/-- For `c > 0`, `limitQuotientEigenvalue k c` is strictly decreasing on `Fin k`. -/
theorem limitQuotientEigenvalue_strictAnti_of_pos {k : ℕ} {c : ℝ} (hc : 0 < c) :
    StrictAnti (limitQuotientEigenvalue k c) := fun i j hij ↦ by
  simp only [limitQuotientEigenvalue_apply]
  linarith [mul_lt_mul_of_pos_left (SimpleGraph.pathAdjEigenvalue_strictAnti k hij) hc]

/-- For `c ≥ 0`, `limitQuotientEigenvalue k c` is antitone on `Fin k`. -/
theorem limitQuotientEigenvalue_antitone_of_nonneg {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    Antitone (limitQuotientEigenvalue k c) := fun i j hij ↦ by
  simp only [limitQuotientEigenvalue_apply]
  linarith [mul_le_mul_of_nonneg_left (SimpleGraph.pathAdjEigenvalue_antitone k hij) hc]

private lemma strictAnti_eq_of_range_eq_fin {k : ℕ} {f g : Fin k → ℝ}
    (hf : StrictAnti f) (hg : StrictAnti g) (hr : Set.range f = Set.range g) : f = g := by
  have hex : ∀ i : Fin k, ∃ j : Fin k, g j = f i := fun i ↦ by
    have hi : f i ∈ Set.range g := hr ▸ Set.mem_range_self i; exact hi
  choose e he using hex
  have hmono : StrictMono e := fun i₁ i₂ hi ↦ by
    by_contra hle; linarith [hg.antitone (le_of_not_gt hle), hf hi, he i₁, he i₂]
  have hid : ∀ i : Fin k, e i = i := by
    have hle₁ : ∀ i : Fin k, i ≤ e i := hmono.id_le
    have hbij : Function.Bijective e := ⟨hmono.injective,
      Finite.injective_iff_surjective.mp hmono.injective⟩
    intro i; by_contra hne
    have hlt : i < e i := lt_of_le_of_ne (hle₁ i) (Ne.symm hne)
    have hsum_lt : ∑ x : Fin k, x.val < ∑ x : Fin k, (e x).val :=
      Finset.sum_lt_sum (fun x _ ↦ hle₁ x) ⟨i, Finset.mem_univ i, hlt⟩
    have hsum_eq : ∑ x : Fin k, (e x).val = ∑ x : Fin k, x.val :=
      Equiv.sum_comp (Equiv.ofBijective e hbij) Fin.val
    omega
  funext i; rw [← he i, hid i]

/-- When `0 ≤ c`, the nonincreasing ordered tuple `(isHermitian_limitQuotient k c).eigenvalues₀`
coincides with `limitQuotientEigenvalue k c` up to `Fin.cast`. -/
theorem eigenvalues₀_limitQuotient_of_nonneg {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (j : Fin k) :
    (isHermitian_limitQuotient k c).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) =
      limitQuotientEigenvalue k c j := by
  classical
  let hQ := isHermitian_limitQuotient k c
  let g : Fin k → ℝ := fun i ↦ hQ.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  have hrange_g : Set.range g = Set.range (limitQuotientEigenvalue k c) := by
    rw [← range_eigenvalues_limitQuotient k c]; ext x
    simp only [g, Matrix.IsHermitian.eigenvalues, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e (Fin.cast (Fintype.card_fin k).symm i), by simpa [e] using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast (Fintype.card_fin k) (e.symm i), by simpa [e] using hi⟩⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨m, hm⟩ : g j ∈ Set.range (limitQuotientEigenvalue k 0) :=
      hrange_g ▸ Set.mem_range_self j
    simpa [g] using hm.symm
  · have hg_anti : Antitone g := fun _ _ hi ↦ hQ.eigenvalues₀_antitone (by simpa using hi)
    have hf_strict := limitQuotientEigenvalue_strictAnti_of_pos (k := k) hc_pos
    have himg : Finset.univ.image g = Finset.univ.image (limitQuotientEigenvalue k c) := by
      ext x; simpa [Finset.mem_image] using Set.ext_iff.mp hrange_g x
    have hcard : (Finset.univ.image g).card = (Finset.univ : Finset (Fin k)).card := by
      rw [himg, Finset.card_image_of_injective _ hf_strict.injective]
    have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦
      Finset.injOn_of_card_image_eq hcard (Finset.mem_coe.mpr (Finset.mem_univ i₁))
        (Finset.mem_coe.mpr (Finset.mem_univ i₂)) heq
    exact congrFun (strictAnti_eq_of_range_eq_fin (hg_anti.strictAnti_of_injective hg_inj)
      hf_strict hrange_g) j

end PathSpectrumAndQuotient

/-! ### 3. Noninteger Exponents $p > 2$ -/

section NonintegerExponents

private lemma two_le_floor_of_two_lt {p : ℝ} (hp : 2 < p) : 2 ≤ ⌊p⌋₊ :=
  Nat.le_floor (by norm_num; linarith)

/-- For a noninteger real `p > 2`, setting `k = ⌊p⌋₊` and `r = p - 3` places `r` strictly inside
the open unit interval `(k - 3, k - 2)`. -/
theorem rwindow_of_two_lt_not_int {p : ℝ} (hp : 2 < p) (hnotint : ∀ m : ℤ, p ≠ (m : ℝ)) :
    (⌊p⌋₊ : ℝ) - 3 < p - 3 ∧ p - 3 < (⌊p⌋₊ : ℝ) - 2 := by
  have hle : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le (by linarith)
  have hne : (⌊p⌋₊ : ℝ) ≠ p := fun h ↦ hnotint (⌊p⌋₊ : ℤ) (by exact_mod_cast h.symm)
  have hlt1 : (⌊p⌋₊ : ℝ) < p := lt_of_le_of_ne hle hne
  have hlt2 : p < (⌊p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one p
  constructor <;> linarith

private lemma one_le_two_mul_cos_pi_div_succ {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ 2 * Real.cos (Real.pi / ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle_pi3 : Real.pi / ((k : ℝ) + 1) ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    nlinarith [Real.pi_pos]
  have hcos := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hle_pi3
  rw [Real.cos_pi_div_three] at hcos; linarith

/-- For `k ≥ 2`, every `c < 1 / (2 * cos (π / (k + 1)))` satisfies `c < 1`. -/
theorem lt_one_of_lt_nonint_threshold {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) : c < 1 := by
  have hden := one_le_two_mul_cos_pi_div_succ hk
  exact lt_of_lt_of_le hc (div_le_one_of_le₀ hden (by linarith))

/-- Every parameter `c` below `1 / (2 * cos (π / (k + 1)))` for `k ≥ 2` satisfies `c ≤ 1`. -/
theorem le_one_of_lt_nonint_threshold {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) : c ≤ 1 :=
  (lt_one_of_lt_nonint_threshold hk hc).le

/-- Existence of a rational parameter `q` in `(0, 1)` below `1 / (2 * cos (π / (k + 1)))` for
every `k ≥ 2`. -/
theorem exists_rat_nonint_threshold {k : ℕ} (hk : 2 ≤ k) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧
      (q : ℝ) < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1))) ∧ (q : ℝ) < 1 := by
  have hden := one_le_two_mul_cos_pi_div_succ hk
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / (2 * Real.cos (Real.pi /
    ((k : ℝ) + 1))) by positivity)
  exact ⟨q, by simpa using hq0, hq1, lt_one_of_lt_nonint_threshold hk hq1⟩

/-- Every adjacency eigenvalue of `pathGraph k` is bounded in absolute value by the spectral radius
`2 * cos (π / (k + 1))`. -/
theorem abs_pathAdjEigenvalue_le {k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    |SimpleGraph.pathAdjEigenvalue k j| ≤ 2 * Real.cos (Real.pi / ((k : ℝ) + 1)) := by
  have htop : SimpleGraph.pathAdjEigenvalue k j ≤ 2 * Real.cos (Real.pi / ((k : ℝ) + 1)) := by
    simpa [SimpleGraph.pathAdjEigenvalue_apply] using SimpleGraph.pathAdjEigenvalue_antitone k
      (show (⟨0, hk⟩ : Fin k) ≤ j from Fin.le_def.mpr (Nat.zero_le j.val))
  have hbot : -(2 * Real.cos (Real.pi / ((k : ℝ) + 1))) ≤ SimpleGraph.pathAdjEigenvalue k j := by
    have hlast := SimpleGraph.pathAdjEigenvalue_antitone k
      (show j ≤ ⟨k - 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have harg : (k : ℝ) * Real.pi / ((k : ℝ) + 1) = Real.pi - Real.pi / ((k : ℝ) + 1) := by
      field_simp; ring
    have hval : SimpleGraph.pathAdjEigenvalue k ⟨k - 1, by omega⟩ =
        -(2 * Real.cos (Real.pi / ((k : ℝ) + 1))) := by
      simp only [SimpleGraph.pathAdjEigenvalue_apply, hcast, harg, Real.cos_pi_sub]; ring
    linarith
  exact abs_le.mpr ⟨hbot, htop⟩

private lemma abs_mul_pathAdjEigenvalue_lt_one {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) (j : Fin k) :
    |c * SimpleGraph.pathAdjEigenvalue k j| < 1 := by
  have hden : 0 < 2 * Real.cos (Real.pi / ((k : ℝ) + 1)) := by
    linarith [one_le_two_mul_cos_pi_div_succ hk]
  rw [abs_mul, abs_of_pos hc0]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_pathAdjEigenvalue_le (by omega) j) hc0.le)
    ((lt_div_iff₀ hden).mp hc)

/-- For `k ≥ 2` and `0 < c < 1 / (2 * cos (π / (k + 1)))`, every eigenvalue of
`limitQuotient k c = 1 + c • A(P_k)` is strictly positive. -/
theorem limitQuotientEigenvalue_pos_of_lt_threshold {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) (j : Fin k) :
    0 < limitQuotientEigenvalue k c j := by
  rw [limitQuotientEigenvalue_apply]
  linarith [(abs_lt.mp (abs_mul_pathAdjEigenvalue_lt_one hk hc0 hc j)).1]

/-- For `k ≥ 2` and `0 < c < 1 / (2 * cos (π / (k + 1)))`, every eigenvalue of
`limitQuotient k (-c) = 1 - c • A(P_k)` is strictly positive. -/
theorem limitQuotientEigenvalue_neg_pos_of_lt_threshold {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) (j : Fin k) :
    0 < limitQuotientEigenvalue k (-c) j := by
  rw [limitQuotientEigenvalue_apply]
  linarith [(abs_lt.mp (abs_mul_pathAdjEigenvalue_lt_one hk hc0 hc j)).2]

/-- For `k ≥ 2` and `0 < c < 1 / (2 * cos (π / (k + 1)))`, `limitQuotient k c` has no zero
Hermitian eigenvalue. -/
theorem eigenvalues_limitQuotient_ne_zero_of_lt_threshold {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) (j : Fin k) :
    (isHermitian_limitQuotient k c).eigenvalues j ≠ 0 :=
  (eigenvalues_limitQuotient_ne_zero_iff k c).mpr
    (fun i ↦ (limitQuotientEigenvalue_pos_of_lt_threshold hk hc0 hc i).ne') j

/-- The alternating diagonal sign matrix $\mathrm{diag}(1, -1, 1, -1, \dots)$ on `Fin k`
implementing the bipartite sign similarity between $I + c A(P_k)$ and $I - c A(P_k)$. -/
def pathSignDiag (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i : Fin k ↦ (-1 : ℝ) ^ i.val

/-- Definitional expansion of `pathSignDiag`. -/
theorem pathSignDiag_def (k : ℕ) :
    pathSignDiag k = Matrix.diagonal fun i : Fin k ↦ (-1 : ℝ) ^ i.val := by rfl

/-- Matrix-entry formula for `pathSignDiag k`. -/
@[simp, grind =]
theorem pathSignDiag_apply (k : ℕ) (u v : Fin k) :
    pathSignDiag k u v = if u = v then (-1 : ℝ) ^ u.val else 0 := by
  exact Matrix.diagonal_apply _ u v

/-- `pathSignDiag k` is involutive: `pathSignDiag k * pathSignDiag k = 1`. -/
@[simp]
theorem pathSignDiag_mul_self (k : ℕ) : pathSignDiag k * pathSignDiag k = 1 := by
  rw [pathSignDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := Fin k) (α := ℝ) with i
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma pathSignDiag_conj_adjMatrix (k : ℕ) :
    pathSignDiag k * (SimpleGraph.pathGraph k).adjMatrix ℝ * pathSignDiag k =
      -(SimpleGraph.pathGraph k).adjMatrix ℝ := by
  ext u v
  simp only [pathSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    SimpleGraph.adjMatrix_apply, Matrix.neg_apply]
  split_ifs with hadj
  · rw [SimpleGraph.pathGraph_adj] at hadj
    have hodd : Odd (u.val + v.val) := hadj.elim (fun _ ↦ ⟨u.val, by omega⟩)
      (fun _ ↦ ⟨v.val, by omega⟩)
    calc (-1 : ℝ) ^ u.val * 1 * (-1 : ℝ) ^ v.val
        = (-1 : ℝ) ^ (u.val + v.val) := by rw [pow_add]; ring
      _ = -1 := hodd.neg_one_pow
  · ring

/-- Alternating sign similarity `D * limitQuotient k (-c) * D = limitQuotient k c`. -/
theorem pathSignDiag_conj_limitQuotient_neg (k : ℕ) (c : ℝ) :
    pathSignDiag k * limitQuotient k (-c) * pathSignDiag k = limitQuotient k c := by
  rw [limitQuotient_def, limitQuotient_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    pathSignDiag_mul_self, Matrix.mul_smul, Matrix.smul_mul, pathSignDiag_conj_adjMatrix,
    smul_neg, neg_smul, neg_neg]

/-- Functional-calculus similarity `Q_+^r = D M_+^r D` between `limitQuotient k c` and
`limitQuotient k (-c)` under `D = pathSignDiag k`. -/
theorem posSpectralPower_limitQuotient_eq_conj_neg (k : ℕ) (c r : ℝ) :
    posSpectralPower (isHermitian_limitQuotient k c) r =
      pathSignDiag k * posSpectralPower (isHermitian_limitQuotient k (-c)) r * pathSignDiag k := by
  let D : Matrix (Fin k) (Fin k) ℝ := pathSignDiag k
  have hDT : Dᵀ = D := by simp [D, pathSignDiag_def]
  have hDD : D * D = 1 := pathSignDiag_mul_self k
  have hon : Orthonormal ℝ (fun j : Fin k ↦ WithLp.toLp 2 (D *ᵥ pathSineVec k j)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [euclidean_inner_eq_dotProduct]
    change dotProduct (D *ᵥ pathSineVec k i) (D *ᵥ pathSineVec k j) = _
    rw [Matrix.dotProduct_mulVec, ← hDT, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hDT, hDD,
      Matrix.one_mulVec, ← euclidean_inner_eq_dotProduct]
    exact orthonormal_iff_ite.mp (orthonormal_pathSineVec k) i j
  let b' := orthonormalBasisOfFin k hon
  have hb'_coe : ∀ j : Fin k, ⇑(b' j) = D *ᵥ pathSineVec k j := coe_orthonormalBasisOfFin k hon
  have hb'_eig : ∀ j : Fin k,
      limitQuotient k c *ᵥ ⇑(b' j) = limitQuotientEigenvalue k (-c) j • ⇑(b' j) := fun j ↦ by
    have hcomm : limitQuotient k c * D = D * limitQuotient k (-c) := by
      rw [← pathSignDiag_conj_limitQuotient_neg k c, Matrix.mul_assoc, hDD, Matrix.mul_one]
    rw [hb'_coe, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
      limitQuotient_mulVec_pathSineVec, Matrix.mulVec_smul]
  rw [posSpectralPower_eq_sum_orthonormalBasis (isHermitian_limitQuotient k c) r b'
      (limitQuotientEigenvalue k (-c)) hb'_eig,
    posSpectralPower_limitQuotient_eq_sum k (-c) r, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hb'_coe, Matrix.mul_smul, Matrix.smul_mul]; congr 1; ext u v
  simp only [D, pathSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMulVec_apply,
    Matrix.mulVec_diagonal]; ring

/-- Endpoint parity relation `(Q_+^r)_{0, k - 1} = (-1) ^ (k - 1) * (M_+^r)_{0, k - 1}` for
`k ≥ 1`. -/
theorem posSpectralPower_limitQuotient_end_eq_neg_one_pow_mul {k : ℕ} (hk : 1 ≤ k) (c r : ℝ) :
    posSpectralPower (isHermitian_limitQuotient k c) r ⟨0, hk⟩ ⟨k - 1, by omega⟩ =
      (-1 : ℝ) ^ (k - 1) *
        posSpectralPower (isHermitian_limitQuotient k (-c)) r ⟨0, hk⟩ ⟨k - 1, by omega⟩ := by
  have hent := congrFun (congrFun (posSpectralPower_limitQuotient_eq_conj_neg k c r)
    ⟨0, hk⟩) ⟨k - 1, by omega⟩
  rw [pathSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
  dsimp only at hent; rw [hent]; ring

private lemma hasSum_binomialSeries_real {r x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ Ring.choose r j * x ^ j) ((1 + x) ^ r) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa [Real.dist_eq] using hx
  have hs := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r) |>.hasSum hmem
  simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] using hs

/-- Generalized binomial series expansion for every matrix entry of
`posSpectralPower (isHermitian_limitQuotient k (-c)) r` when `k ≥ 2` and
`0 < c < 1 / (2 * cos (π / (k + 1)))`. -/
theorem hasSum_posSpectralPower_limitQuotient_neg {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) (r : ℝ) (u v : Fin k) :
    HasSum (fun j : ℕ ↦ Ring.choose r j * (-c) ^ j *
      (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) u v)
      (posSpectralPower (isHermitian_limitQuotient k (-c)) r u v) := by
  have hmode : ∀ m : Fin k,
      HasSum (fun j : ℕ ↦ Ring.choose r j * (-c * SimpleGraph.pathAdjEigenvalue k m) ^ j *
        (pathSineVec k m u * pathSineVec k m v))
        ((limitQuotientEigenvalue k (-c) m) ^ r * (pathSineVec k m u * pathSineVec k m v)) := by
    intro m
    have habs : |-c * SimpleGraph.pathAdjEigenvalue k m| < 1 := by
      simpa [neg_mul] using abs_mul_pathAdjEigenvalue_lt_one hk hc0 hc m
    simpa [limitQuotientEigenvalue_apply, neg_mul] using
      (hasSum_binomialSeries_real (r := r) habs).mul_right (pathSineVec k m u * pathSineVec k m v)
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin k))) fun m _ ↦ hmode m
  have hrhs : ∑ m : Fin k, (limitQuotientEigenvalue k (-c) m) ^ r *
      (pathSineVec k m u * pathSineVec k m v) =
      posSpectralPower (isHermitian_limitQuotient k (-c)) r u v := by
    rw [posSpectralPower_limitQuotient_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [limitQuotientEigenvalue_neg_pos_of_lt_threshold hk hc0 hc m, ↓reduceIte]
  have hlhs : ∀ j : ℕ, (∑ m : Fin k, Ring.choose r j *
      (-c * SimpleGraph.pathAdjEigenvalue k m) ^ j * (pathSineVec k m u * pathSineVec k m v)) =
      Ring.choose r j * (-c) ^ j * (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) u v := fun j ↦ by
    have hpow := congrFun (congrFun (pow_eq_sum_orthonormalBasis (pathSineBasis k)
      (SimpleGraph.pathAdjEigenvalue k) adjMatrix_pathGraph_mulVec_pathSineBasis j) u) v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, coe_pathSineBasis,
      smul_eq_mul] at hpow
    rw [hpow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  rw [hrhs] at hsum; simpa only [hlhs] using hsum

private lemma choose_real_eq_prod_div_factorial (r : ℝ) (j : ℕ) :
    Ring.choose r j = (∏ i ∈ Finset.range j, (r - (i : ℝ))) / (j.factorial : ℝ) := by
  have hpoch : ∀ n : ℕ,
      (descPochhammer ℤ n).smeval r = ∏ i ∈ Finset.range n, (r - (i : ℝ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
  rw [Ring.choose_eq_smul, hpoch j, smul_eq_mul, inv_mul_eq_div]

/-- For `k ≥ 2`, `k - 3 < r < k - 2`, and `j ≥ k - 1`, `Ring.choose r j` has strict sign
`(-1) ^ (k + j)`: equivalently, `0 < (-1 : ℝ) ^ k * (Ring.choose r j * (-1 : ℝ) ^ j)`. -/
theorem neg_one_pow_mul_choose_mul_neg_one_pow_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr₁ : (k : ℝ) - 3 < r) (hr₂ : r < (k : ℝ) - 2) {j : ℕ} (hj : k - 1 ≤ j) :
    0 < (-1 : ℝ) ^ k * (Ring.choose r j * (-1 : ℝ) ^ j) := by
  rw [choose_real_eq_prod_div_factorial]
  let m : ℕ := j - (k - 2)
  have hsplit : j = (k - 2) + m := by omega
  have hprod_pos : 0 < ∏ i ∈ Finset.range (k - 2), (r - (i : ℝ)) :=
    Finset.prod_pos fun i hi ↦ by
      have hi_le : (i : ℝ) + 3 ≤ (k : ℝ) :=
        by exact_mod_cast (show i + 3 ≤ k by rw [Finset.mem_range] at hi; omega)
      linarith
  have hprod_neg : ∏ l ∈ Finset.range m, (r - (((k - 2) + l : ℕ) : ℝ)) =
      (-1 : ℝ) ^ m * ∏ l ∈ Finset.range m, ((((k - 2) + l : ℕ) : ℝ) - r) := by
    simp_rw [show ∀ l : ℕ, r - (((k - 2) + l : ℕ) : ℝ) =
      (-1 : ℝ) * ((((k - 2) + l : ℕ) : ℝ) - r) from fun _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hprod_neg_pos : 0 < ∏ l ∈ Finset.range m, ((((k - 2) + l : ℕ) : ℝ) - r) :=
    Finset.prod_pos fun l _ ↦ by
      have hcast : ((k - 2 : ℕ) : ℝ) ≤ (((k - 2) + l : ℕ) : ℝ) :=
        by exact_mod_cast Nat.le_add_right (k - 2) l
      have hk_sub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk]; norm_num
      linarith
  have heven : Even (k + m + j) := ⟨k + m - 1, by omega⟩
  have hsign : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ j) = 1 := by
    rw [show (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ j) = (-1 : ℝ) ^ (k + m + j) by
      rw [pow_add, pow_add]; ring]
    exact heven.neg_one_pow
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hprod_split : ∏ i ∈ Finset.range j, (r - (i : ℝ)) =
      (∏ i ∈ Finset.range (k - 2), (r - (i : ℝ))) *
        ((-1 : ℝ) ^ m * ∏ l ∈ Finset.range m, ((((k - 2) + l : ℕ) : ℝ) - r)) := by
    rw [hsplit, Finset.prod_range_add, hprod_neg]
  rw [hprod_split]
  have hpos : 0 < (∏ i ∈ Finset.range (k - 2), (r - (i : ℝ))) *
      (∏ l ∈ Finset.range m, ((((k - 2) + l : ℕ) : ℝ) - r)) / (j.factorial : ℝ) := by positivity
  convert hpos using 1
  linear_combination ((∏ i ∈ Finset.range (k - 2), (r - (i : ℝ))) *
    (∏ l ∈ Finset.range m, ((((k - 2) + l : ℕ) : ℝ) - r)) / (j.factorial : ℝ)) * hsign

/-- For `k ≥ 2`, `k - 3 < r < k - 2`, and `0 < c < 1 / (2 * cos (π / (k + 1)))`, the endpoint
entry of `posSpectralPower (isHermitian_limitQuotient k (-c)) r` has strict sign `(-1) ^ k`. -/
theorem neg_one_pow_mul_posSpectralPower_limitQuotient_neg_end_pos {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr₁ : (k : ℝ) - 3 < r) (hr₂ : r < (k : ℝ) - 2) {c : ℝ} (hc0 : 0 < c)
    (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) :
    0 < (-1 : ℝ) ^ k *
      posSpectralPower (isHermitian_limitQuotient k (-c)) r ⟨0, by omega⟩ ⟨k - 1, by omega⟩ := by
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  let f : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ k * (Ring.choose r j * (-c) ^ j * (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) u v)
  have hf_sum := (hasSum_posSpectralPower_limitQuotient_neg hk hc0 hc r u v).mul_left ((-1 : ℝ) ^ k)
  have hf_rewrite : ∀ j : ℕ, f j = ((-1 : ℝ) ^ k * (Ring.choose r j * (-1 : ℝ) ^ j)) * c ^ j *
      (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ j) u v := fun j ↦ by
    dsimp [f]; rw [show (-c) ^ j = (-1 : ℝ) ^ j * c ^ j by rw [← mul_pow, neg_one_mul]]; ring
  have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
    by_cases hj : j < k - 1
    · dsimp [f, u, v]; rw [adjMatrix_pathGraph_pow_end_eq_zero hk hj]; ring_nf; norm_num
    · rw [hf_rewrite j]
      exact mul_nonneg (mul_nonneg
        (neg_one_pow_mul_choose_mul_neg_one_pow_pos hk hr₁ hr₂ (by omega)).le (pow_pos hc0 j).le)
        (adjMatrix_pathGraph_pow_nonneg j u v)
  have hf_pos_lead : 0 < f (k - 1) := by
    rw [hf_rewrite (k - 1), show (((SimpleGraph.pathGraph k).adjMatrix ℝ) ^ (k - 1)) u v = 1 from
      adjMatrix_pathGraph_pow_pred_end_eq_one (by omega), mul_one]
    exact mul_pos (neg_one_pow_mul_choose_mul_neg_one_pow_pos hk hr₁ hr₂ (le_refl _))
      (pow_pos hc0 _)
  linarith [hasSum_le (fun j ↦ by split_ifs with hj <;> [exact hj ▸ le_rfl; exact hf_nonneg j])
    (hasSum_ite_eq (k - 1) (f (k - 1))) hf_sum]

/-- For `k ≥ 2`, `k - 3 < r < k - 2`, and `0 < c < 1 / (2 * cos (π / (k + 1)))`, the `(0, k - 1)`
endpoint entry of `posSpectralPower (isHermitian_limitQuotient k c) r` is strictly negative. -/
theorem posSpectralPower_limitQuotient_end_neg_of_rwindow {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr₁ : (k : ℝ) - 3 < r) (hr₂ : r < (k : ℝ) - 2) {c : ℝ} (hc0 : 0 < c)
    (hc : c < 1 / (2 * Real.cos (Real.pi / ((k : ℝ) + 1)))) :
    posSpectralPower (isHermitian_limitQuotient k c) r ⟨0, by omega⟩ ⟨k - 1, by omega⟩ < 0 := by
  have hpos := neg_one_pow_mul_posSpectralPower_limitQuotient_neg_end_pos hk hr₁ hr₂ hc0 hc
  rw [posSpectralPower_limitQuotient_end_eq_neg_one_pow_mul (by omega) c r]
  have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hsign] at hpos; linarith

/-- For every noninteger real exponent `p > 2` and every `0 < c < 1 / (2 * cos (π / (⌊p⌋₊ + 1)))`,
the `(0, ⌊p⌋₊ - 1)` endpoint entry of `(I + c A(P_{⌊p⌋₊}))_+^{p - 3}` is strictly negative. -/
theorem posSpectralPower_limitQuotient_end_neg_of_not_int {p : ℝ} (hp : 2 < p)
    (hnotint : ∀ m : ℤ, p ≠ (m : ℝ)) {c : ℝ} (hc0 : 0 < c)
    (hc : c < 1 / (2 * Real.cos (Real.pi / ((⌊p⌋₊ : ℝ) + 1)))) :
    posSpectralPower (isHermitian_limitQuotient ⌊p⌋₊ c) (p - 3)
      ⟨0, by have : 2 ≤ ⌊p⌋₊ := Nat.le_floor (by norm_num; linarith); omega⟩
      ⟨⌊p⌋₊ - 1, by have : 2 ≤ ⌊p⌋₊ := Nat.le_floor (by norm_num; linarith); omega⟩ < 0 := by
  obtain ⟨hr₁, hr₂⟩ := rwindow_of_two_lt_not_int hp hnotint
  exact posSpectralPower_limitQuotient_end_neg_of_rwindow (two_le_floor_of_two_lt hp) hr₁ hr₂ hc0 hc

end NonintegerExponents

/-! ### 4. Integer Exponents $p = m \ge 3$ -/

section IntegerExponents

private lemma one_lt_two_mul_cos_pi_div_succ {m : ℕ} (hm : 3 ≤ m) :
    1 < 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt_pi3 : Real.pi / ((m : ℝ) + 1) < Real.pi / 3 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt_pi3
  rw [Real.cos_pi_div_three] at hcos; linarith

/-- For every integer `m ≥ 3`, there exists a rational parameter `q ∈ (0, 1)` strictly between the
first and second positive spectral thresholds of `A(P_m)`:
`1 / (2 * cos (π / (m + 1))) < q` and `0 < 1 - 2 * q * cos (2π / (m + 1))`. -/
theorem exists_rat_int_threshold {m : ℕ} (hm : 3 ≤ m) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      1 / (2 * Real.cos (Real.pi / ((m : ℝ) + 1))) < (q : ℝ) ∧
      0 < 1 - 2 * (q : ℝ) * Real.cos (2 * Real.pi / ((m : ℝ) + 1)) := by
  let ϑ : ℝ := Real.pi / ((m : ℝ) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hϑ_pos : 0 < ϑ := by positivity
  have hden : 1 < 2 * Real.cos ϑ := one_lt_two_mul_cos_pi_div_succ hm
  have hlow_pos : 0 < 1 / (2 * Real.cos ϑ) := by positivity
  have hlow_lt_one : 1 / (2 * Real.cos ϑ) < 1 := (div_lt_one (by linarith)).mpr hden
  have h2ϑ_le_pi : 2 * ϑ ≤ Real.pi := by
    dsimp [ϑ]
    rw [show 2 * (Real.pi / ((m : ℝ) + 1)) = 2 * Real.pi / ((m : ℝ) + 1) by ring,
      div_le_iff₀ hm_pos]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * ϑ) < Real.cos ϑ :=
    Real.strictAntiOn_cos ⟨hϑ_pos.le, by linarith⟩ ⟨by linarith, h2ϑ_le_pi⟩ (by linarith)
  rw [show 2 * Real.pi / ((m : ℝ) + 1) = 2 * ϑ by dsimp [ϑ]; ring]
  by_cases hcos2 : Real.cos (2 * ϑ) ≤ 0
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlow_lt_one
    have hq_pos : 0 < (q : ℝ) := lt_trans hlow_pos hq1
    have hnonpos : 2 * (q : ℝ) * Real.cos (2 * ϑ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos2
    exact ⟨q, hq_pos, hq2, hq1, by linarith⟩
  · push Not at hcos2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlow_lt_one
      (one_div_lt_one_div_of_lt (by positivity) (by linarith) :
        1 / (2 * Real.cos ϑ) < 1 / (2 * Real.cos (2 * ϑ))))
    have hprod : (q : ℝ) * (2 * Real.cos (2 * ϑ)) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hq2 (min_le_right _ _))
    exact ⟨q, lt_trans hlow_pos hq1, lt_of_lt_of_le hq2 (min_le_left _ _), hq1, by linarith⟩

/-- When `m ≥ 3` and `1 / (2 * cos (π / (m + 1))) < c`, the smallest eigenvalue
`limitQuotientEigenvalue m c ⟨m - 1, _⟩` is strictly negative. -/
theorem limitQuotientEigenvalue_last_neg {m : ℕ} (hm : 3 ≤ m) {c : ℝ}
    (hc₁ : 1 / (2 * Real.cos (Real.pi / ((m : ℝ) + 1))) < c) :
    limitQuotientEigenvalue m c ⟨m - 1, by omega⟩ < 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hden_pos : 0 < 2 * Real.cos (Real.pi / ((m : ℝ) + 1)) := by
    linarith [one_lt_two_mul_cos_pi_div_succ hm]
  have hprod : 1 < c * (2 * Real.cos (Real.pi / ((m : ℝ) + 1))) := (div_lt_iff₀ hden_pos).mp hc₁
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have harg : (m : ℝ) * Real.pi / ((m : ℝ) + 1) = Real.pi - Real.pi / ((m : ℝ) + 1) := by
    field_simp; ring
  simp only [limitQuotientEigenvalue_apply, SimpleGraph.pathAdjEigenvalue_apply, hcast, harg,
    Real.cos_pi_sub]
  linarith

/-- When `m ≥ 3`, `0 < c`, and `0 < 1 - 2 * c * cos (2π / (m + 1))`, every eigenvalue
`limitQuotientEigenvalue m c j` except `j = ⟨m - 1, _⟩` is strictly positive. -/
theorem limitQuotientEigenvalue_pos_of_ne_last {m : ℕ} (hm : 3 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hc₂ : 0 < 1 - 2 * c * Real.cos (2 * Real.pi / ((m : ℝ) + 1)))
    {j : Fin m} (hj : j ≠ ⟨m - 1, by omega⟩) :
    0 < limitQuotientEigenvalue m c j := by
  have hj_le : j ≤ ⟨m - 2, by omega⟩ := Fin.le_def.mpr (by
    dsimp only; have : j.val ≠ m - 1 := fun h ↦ hj (Fin.ext h); omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcast : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num; ring
  have harg : ((m : ℝ) - 1) * Real.pi / ((m : ℝ) + 1) =
      Real.pi - 2 * Real.pi / ((m : ℝ) + 1) := by field_simp; ring
  have hprev : limitQuotientEigenvalue m c ⟨m - 2, by omega⟩ =
      1 - 2 * c * Real.cos (2 * Real.pi / ((m : ℝ) + 1)) := by
    simp only [limitQuotientEigenvalue_apply, SimpleGraph.pathAdjEigenvalue_apply, hcast, harg,
      Real.cos_pi_sub]; ring
  linarith [limitQuotientEigenvalue_antitone_of_nonneg hc0.le hj_le]

/-- Under the integer-exponent spectral threshold conditions, `limitQuotient m c` has no zero
Hermitian eigenvalue. -/
theorem eigenvalues_limitQuotient_ne_zero_of_int_threshold {m : ℕ} (hm : 3 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hc₁ : 1 / (2 * Real.cos (Real.pi / ((m : ℝ) + 1))) < c)
    (hc₂ : 0 < 1 - 2 * c * Real.cos (2 * Real.pi / ((m : ℝ) + 1))) (j : Fin m) :
    (isHermitian_limitQuotient m c).eigenvalues j ≠ 0 := by
  refine (eigenvalues_limitQuotient_ne_zero_iff m c).mpr (fun i ↦ ?_) j
  by_cases hi : i = ⟨m - 1, by omega⟩
  · exact hi ▸ (limitQuotientEigenvalue_last_neg hm hc₁).ne
  · exact (limitQuotientEigenvalue_pos_of_ne_last hm hc0 hc₂ hi).ne'

private lemma limitQuotient_pow_eq_zero_of_lt {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (r : ℕ) (v : Fin m)
    (hr : r < v.val) : ((limitQuotient m c) ^ r) ⟨0, hm⟩ v = 0 := by
  induction r generalizing v with
  | zero =>
    simp [show (⟨0, hm⟩ : Fin m) ≠ v from fun h ↦ by
      have hv := congrArg Fin.val h; simp only at hv; omega]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [limitQuotient_apply]
    by_cases hwv : w = v
    · subst hwv; rw [ih w (by omega), zero_mul]
    · simp only [hwv, ↓reduceIte, zero_add, SimpleGraph.adjMatrix_apply]; split_ifs with hadj
      · rw [SimpleGraph.pathGraph_adj] at hadj; rw [ih w (by omega), zero_mul]
      · ring

/-- Path locality for `limitQuotient m c`: for `m ≥ 3`, the `(0, m - 1)` endpoint entry of
`(limitQuotient m c) ^ (m - 3)` vanishes because `m - 3 < m - 1`. -/
theorem limitQuotient_pow_sub_three_end_eq_zero {m : ℕ} (hm : 3 ≤ m) (c : ℝ) :
    ((limitQuotient m c) ^ (m - 3)) ⟨0, by omega⟩ ⟨m - 1, by omega⟩ = 0 :=
  limitQuotient_pow_eq_zero_of_lt (by omega) c (m - 3) ⟨m - 1, by omega⟩ (by dsimp only; omega)

private lemma sin_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.sin (x + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x + ((n + 1 : ℕ) : ℝ) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi by push_cast; ring,
      Real.sin_add_pi, ih, pow_succ]; ring

/-- Endpoint coordinate product of the bottom sine eigenvector `pathSineVec m ⟨m - 1, _⟩` for
`m ≥ 1`: `w_m(0) * w_m(m - 1) = (2 / (m + 1)) * (-1) ^ (m + 1) * sin (π / (m + 1)) ^ 2`. -/
theorem pathSineVec_last_mul_end {m : ℕ} (hm : 1 ≤ m) :
    pathSineVec m ⟨m - 1, by omega⟩ ⟨0, by omega⟩ *
      pathSineVec m ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ =
      (2 / ((m : ℝ) + 1)) * (-1 : ℝ) ^ (m + 1) * Real.sin (Real.pi / ((m : ℝ) + 1)) ^ 2 := by
  let ϑ : ℝ := Real.pi / ((m : ℝ) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  have harg0 : ((0 : ℝ) + 1) * (m : ℝ) * Real.pi / ((m : ℝ) + 1) = Real.pi - ϑ := by
    dsimp [ϑ]; field_simp; ring
  have harg_last : (m : ℝ) * (m : ℝ) * Real.pi / ((m : ℝ) + 1) =
      ϑ + ((m - 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [ϑ]; rw [Nat.cast_sub hm, Nat.cast_one]; field_simp; ring
  have hsign : (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (m + 1) := by
    conv_rhs => rw [show m + 1 = (m - 1) + 2 by omega]
    rw [pow_add]; norm_num
  simp only [pathSineVec_apply, Nat.cast_zero, hcast]
  rw [harg0, harg_last, Real.sin_pi_sub, sin_add_nat_mul_pi, hsign]
  have hsqrt := Real.mul_self_sqrt (show 0 ≤ 2 / ((m : ℝ) + 1) by positivity)
  linear_combination ((-1 : ℝ) ^ (m + 1) * Real.sin ϑ ^ 2) * hsqrt

/-- For every integer `m ≥ 3` and every coupling `c > 0` satisfying
`1 / (2 * cos (π / (m + 1))) < c` and `0 < 1 - 2 * c * cos (2π / (m + 1))`, the `(0, m - 1)`
endpoint entry of `(I_m + c A(P_m))_+^{m - 3}` is strictly negative. -/
theorem posSpectralPower_limitQuotient_end_neg_of_int {m : ℕ} (hm : 3 ≤ m) {c : ℝ}
    (hc0 : 0 < c) (hc₁ : 1 / (2 * Real.cos (Real.pi / ((m : ℝ) + 1))) < c)
    (hc₂ : 0 < 1 - 2 * c * Real.cos (2 * Real.pi / ((m : ℝ) + 1))) :
    posSpectralPower (isHermitian_limitQuotient m c) ((m : ℝ) - 3)
      ⟨0, by omega⟩ ⟨m - 1, by omega⟩ < 0 := by
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := ⟨m - 1, by omega⟩
  let θ := limitQuotientEigenvalue m c
  let w := pathSineVec m
  have hloc : ∑ j : Fin m, (θ j ^ (m - 3)) * (w j u * w j v) = 0 := by
    have hpow := congrFun (congrFun (pow_eq_sum_orthonormalBasis (pathSineBasis m) θ
      (limitQuotient_mulVec_pathSineBasis c) (m - 3)) u) v
    rw [limitQuotient_pow_sub_three_end_eq_zero hm c] at hpow
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, coe_pathSineBasis,
      smul_eq_mul, w] using hpow.symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hloc
  have hv_neg : θ v < 0 := limitQuotientEigenvalue_last_neg hm hc₁
  have hpos_sum : posSpectralPower (isHermitian_limitQuotient m c) ((m : ℝ) - 3) u v =
      ∑ j ∈ Finset.univ.erase v, (θ j ^ (m - 3)) * (w j u * w j v) := by
    rw [posSpectralPower_limitQuotient_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    change ∑ j : Fin m, (if 0 < θ j then (θ j) ^ ((m : ℝ) - 3) else 0) * (w j u * w j v) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [not_lt_of_ge hv_neg.le, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < θ j :=
      limitQuotientEigenvalue_pos_of_ne_last hm hc0 hc₂ (Finset.mem_erase.mp hj).1
    have hexp : (m : ℝ) - 3 = ((m - 3 : ℕ) : ℝ) := by rw [Nat.cast_sub hm]; norm_num
    simp only [hj_pos, ↓reduceIte, hexp, Real.rpow_natCast]
  have hlast_pos : 0 < (θ v ^ (m - 3)) * (w v u * w v v) := by
    have hθ_pow : θ v ^ (m - 3) = (-1 : ℝ) ^ (m - 3) * (-θ v) ^ (m - 3) := by
      conv_lhs => rw [show θ v = (-1 : ℝ) * (-θ v) by ring]
      rw [mul_pow]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsin_pos : 0 < Real.sin (Real.pi / ((m : ℝ) + 1)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hm_pos).mpr ?_)
      have hm4 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      nlinarith [Real.pi_pos]
    have heven : Even ((m - 3) + (m + 1)) := ⟨m - 1, by omega⟩
    have hsign : (-1 : ℝ) ^ (m - 3) * (-1 : ℝ) ^ (m + 1) = 1 := by
      rw [← pow_add]; exact heven.neg_one_pow
    rw [hθ_pow, show w v u * w v v =
      (2 / ((m : ℝ) + 1)) * (-1 : ℝ) ^ (m + 1) * Real.sin (Real.pi / ((m : ℝ) + 1)) ^ 2 from
      pathSineVec_last_mul_end (by omega)]
    have hneg_pos : 0 < -θ v := by linarith
    have hpos : 0 < (-θ v) ^ (m - 3) * (2 / ((m : ℝ) + 1)) *
        Real.sin (Real.pi / ((m : ℝ) + 1)) ^ 2 := by positivity
    convert hpos using 1
    linear_combination ((-θ v) ^ (m - 3) * (2 / ((m : ℝ) + 1)) *
      Real.sin (Real.pi / ((m : ℝ) + 1)) ^ 2) * hsign
  linarith

end IntegerExponents

end Papers.arxiv_2609_13476
