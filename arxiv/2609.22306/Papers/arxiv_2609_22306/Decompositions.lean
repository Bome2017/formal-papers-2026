module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amerah M. Dibagulun, Charles B. Montero,
   Mahid M. Mangontarum, "On the Unified Generalized $q$-Stirling Matrices and Their Matrix
   Decompositions", arXiv:2609.22306 (v1), https://arxiv.org/abs/2609.22306v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22306.MatrixRelations

import Mathlib.Algebra.Polynomial.Roots

/-!
# Matrix Decompositions of Unified Generalized $q$-Stirling Matrices

This module proves Theorem 3.1 of Dibagulun, Montero,
and Mangontarum (`arXiv:2609.22306v1`), establishing the lower-triangular matrix factorizations
$$\sigma^1_{\alpha,\beta,\gamma} =
    \sigma^1_{\alpha,0,0} \sigma^1_{0,0,\gamma} \sigma^1_{0,\beta,0},
  \qquad
  \sigma^2_{\alpha,\beta,\gamma} =
    \sigma^2_{0,\beta,0} \sigma^2_{0,0,\gamma} \sigma^2_{\alpha,0,0}$$
in `Matrix ℕ ℕ ℝ` via `Matrix.ltMul`, together with explicit entrywise non-recursive formulas,
diagonal normalization, and concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2609_22306.eq_of_isLowerTriangular_of_ltMulVec_polyBasis_eq`: uniqueness of an
  infinite lower-triangular matrix `Matrix ℕ ℕ ℝ` acting on a polynomial basis evaluated on an
  infinite subset of `ℝ`.
- `Papers.arxiv_2609_22306.sigmaOneMatrix_decomposition`,
  `sigmaTwoMatrix_decomposition`: Theorem 3.1, the three-factor matrix decompositions of
  $\sigma^1_{\alpha,\beta,\gamma}$ and $\sigma^2_{\alpha,\beta,\gamma}$.
- `Papers.arxiv_2609_22306.sigmaOne_eq_sum_decomposition`,
  `Papers.arxiv_2609_22306.sigmaTwo_eq_sum_decomposition`: explicit non-recursive entrywise
  double-sum formulas obtained by expanding Theorem 3.1 with Corollaries 2.4–2.6.
- `Papers.arxiv_2609_22306.sigmaOne_self`, `Papers.arxiv_2609_22306.sigmaTwo_self`: diagonal
  entries $\sigma^1[n,n;\alpha,\beta,\gamma]_q = \sigma^2[n,n;\alpha,\beta,\gamma]_q = 1$.
- `Papers.arxiv_2609_22306.exists_nondegenerate_qStirling_witness`: non-degenerate witness
  with $q = 2, \alpha = 1, \beta = 2, \gamma = 1$.

## Source correspondence

Compiled source
`On_the_Unified_Generalized__q_-Stirling_Matrices_and_Their_Matrix_Decompositions.tex`
(`arXiv:2609.22306v1`):
- Polynomial-basis uniqueness for lower-triangular matrices (Section 3, lines 723–733):
  `eq_of_isLowerTriangular_of_ltMulVec_polyBasis_eq`.
- Theorem `\label{thm6}` (`\eqref{finalresult1}`, `\eqref{finalresult2}`, lines 737–746):
  `sigmaOneMatrix_decomposition`, `sigmaTwoMatrix_decomposition`.
- Non-recursive entrywise representation (lines 889–890): `sigmaOne_eq_sum_decomposition`,
  `sigmaTwo_eq_sum_decomposition`.

## Formalization Notes

Two minor typographical discrepancies in the introductory background review of Corcino et al.
(2006) (`\eqref{recqgenstir}` at line 217 and the unnumbered display at line 221) are documented
in `README.md#formalization-notes` and verified in `errata_corcino_recurrence_counterexample` and
`errata_corcino_explicit_zero_factor`.
-/

public section

namespace Papers.arxiv_2609_22306

open Polynomial

/-! ### 1. Polynomial-Basis Uniqueness for Infinite Lower-Triangular Matrices -/

/-- Uniqueness of lower-triangular matrix representation between polynomial bases (Section 3,
lines 723–733): if `A B : Matrix ℕ ℕ ℝ` are lower triangular, `{P_k}_{k ≥ 0}` satisfies
`deg P_k = k` and `(P_k).coeff k ≠ 0`, and `A.ltMulVec (fun k ↦ (P_k).eval u)` agrees with
`B.ltMulVec (fun k ↦ (P_k).eval u)` on an infinite set `S : Set ℝ`, then `A = B`. -/
theorem eq_of_isLowerTriangular_of_ltMulVec_polyBasis_eq {A B : Matrix ℕ ℕ ℝ}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) {P : ℕ → ℝ[X]}
    (hP : ∀ k : ℕ, (P k).natDegree = k ∧ (P k).coeff k ≠ 0) {S : Set ℝ} (hS : S.Infinite)
    (hact : ∀ u ∈ S, A.ltMulVec (fun k ↦ (P k).eval u) = B.ltMulVec (fun k ↦ (P k).eval u)) :
    A = B := by
  ext n k
  by_cases hkn : k ≤ n
  · have hpoly :
        ∑ j ∈ Finset.range (n + 1), C (A n j) * P j =
          ∑ j ∈ Finset.range (n + 1), C (B n j) * P j := by
      refine eq_of_infinite_eval_eq _ _ (hS.mono fun u hu ↦ ?_)
      have hrow := congrFun (hact u hu) n
      simp only [Matrix.ltMulVec_apply] at hrow
      change evalRingHom u _ = evalRingHom u _
      simp only [map_sum, map_mul, coe_evalRingHom, eval_C]
      exact hrow
    have hdiff : ∑ j ∈ Finset.range (n + 1), C (A n j - B n j) * P j = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hpoly, sub_self]
    exact sub_eq_zero.mp
      (eq_zero_of_sum_C_mul_eq_zero (fun j _ ↦ hP j) hdiff k hkn)
  · have hlt : OrderDual.toDual k < OrderDual.toDual n :=
      OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_not_ge hkn)
    rw [hA hlt, hB hlt]

private lemma genQFactorialVec_zero_param_eq_sigmaOneMatrix_ltMulVec {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≠ 1) (β u : ℝ) :
    genQFactorialVec q 0 u =
      (sigmaOneMatrix q 0 β 0).ltMulVec (genQFactorialVec q β u) := by
  ext n
  have hpoly := genQFactorialPoly_eq_sum_sigmaOne hq0 hq1 0 β 0 n
  simp only [qBracket_zero, map_zero, sub_zero, genQFactorialPoly_zero_param, comp_X] at hpoly
  have heval := congrArg (evalRingHom u) hpoly
  rw [map_sum] at heval
  simp only [coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C,
    eval_genQFactorialPoly] at heval
  simpa [genQFactorialVec_apply, Matrix.ltMulVec_apply] using heval

private lemma genQFactorialVec_zero_param_eq_sigmaTwoMatrix_ltMulVec {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≠ 1) (α u : ℝ) :
    genQFactorialVec q 0 u =
      (sigmaTwoMatrix q α 0 0).ltMulVec (genQFactorialVec q α u) := by
  ext n
  have hpoly := genQFactorialPoly_eq_sum_sigmaTwo hq0 hq1 α 0 0 n
  simp only [qBracket_zero, map_zero, add_zero, genQFactorialPoly_zero_param, comp_X] at hpoly
  have heval := congrArg (evalRingHom u) hpoly
  rw [map_sum] at heval
  simp only [coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C,
    eval_genQFactorialPoly] at heval
  simpa [genQFactorialVec_apply, Matrix.ltMulVec_apply] using heval

private lemma shifted_genQFactorialPoly_basis (q β c : ℝ) (k : ℕ) :
    ((genQFactorialPoly q β k).comp (X - C c)).natDegree = k ∧
      ((genQFactorialPoly q β k).comp (X - C c)).coeff k ≠ 0 := by
  have hmonic : ((genQFactorialPoly q β k).comp (X - C c)).Monic :=
    (monic_genQFactorialPoly q β k).comp (monic_X_sub_C c) (by simp)
  have hdeg : ((genQFactorialPoly q β k).comp (X - C c)).natDegree = k := by
    rw [natDegree_comp, natDegree_genQFactorialPoly, natDegree_X_sub_C, mul_one]
  refine ⟨hdeg, ?_⟩
  have hlead := hmonic.leadingCoeff
  rw [leadingCoeff, hdeg] at hlead
  rw [hlead]
  exact one_ne_zero

/-! ### 2. Theorem 3.1: Matrix Decompositions -/

/-- Theorem 3.1 (`\eqref{finalresult1}`): Matrix decomposition of $\sigma^1_{\alpha,\beta,\gamma}$:
$$\sigma^1_{\alpha,\beta,\gamma} =
  \sigma^1_{\alpha,0,0} \sigma^1_{0,0,\gamma} \sigma^1_{0,\beta,0}.$$ -/
theorem sigmaOneMatrix_decomposition {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ : ℝ) :
    sigmaOneMatrix q α β γ =
      ((sigmaOneMatrix q α 0 0).ltMul (sigmaOneMatrix q 0 0 γ)).ltMul
        (sigmaOneMatrix q 0 β 0) := by
  have hlt1 : (sigmaOneMatrix q α β γ).IsLowerTriangular :=
    sigmaOneMatrix_isLowerTriangular q α β γ
  have hlt_gamma : (sigmaOneMatrix q 0 0 γ).IsLowerTriangular :=
    sigmaOneMatrix_isLowerTriangular q 0 0 γ
  have hlt_beta : (sigmaOneMatrix q 0 β 0).IsLowerTriangular :=
    sigmaOneMatrix_isLowerTriangular q 0 β 0
  have hlt_rhs :
      (((sigmaOneMatrix q α 0 0).ltMul (sigmaOneMatrix q 0 0 γ)).ltMul
        (sigmaOneMatrix q 0 β 0)).IsLowerTriangular :=
    hlt_beta.ltMul
  refine eq_of_isLowerTriangular_of_ltMulVec_polyBasis_eq hlt1 hlt_rhs
    (P := fun k ↦ (genQFactorialPoly q β k).comp (X - C (qBracket q γ)))
    (shifted_genQFactorialPoly_basis q β (qBracket q γ))
    (infinite_range_qBracket hq0 hq1) ?_
  rintro _ ⟨t, rfl⟩
  have hvec :
      (fun k ↦ ((genQFactorialPoly q β k).comp (X - C (qBracket q γ))).eval (qBracket q t)) =
        genQFactorialVec q β (qBracket q t - qBracket q γ) := by
    ext k
    simp [eval_comp]
  rw [hvec]
  have hstep1 := genQFactorialVec_eq_sigmaOneMatrix_ltMulVec hq0 hq1 α 0 0 t
  have hstep2 := genQFactorialVec_eq_sigmaOneMatrix_ltMulVec hq0 hq1 0 0 γ t
  have hstep3 := genQFactorialVec_zero_param_eq_sigmaOneMatrix_ltMulVec hq0 hq1 β
    (qBracket q t - qBracket q γ)
  simp only [qBracket_zero, sub_zero] at hstep1 hstep2
  have hlhs := genQFactorialVec_eq_sigmaOneMatrix_ltMulVec hq0 hq1 α β γ t
  rw [← hlhs, hstep1, hstep2, hstep3,
    ← hlt_gamma.ltMulVec_ltMul, ← hlt_beta.ltMulVec_ltMul]

/-- Right-associated form of Theorem 3.1 (`\eqref{finalresult1}`). -/
theorem sigmaOneMatrix_decomposition_assoc {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ : ℝ) :
    sigmaOneMatrix q α β γ =
      (sigmaOneMatrix q α 0 0).ltMul
        ((sigmaOneMatrix q 0 0 γ).ltMul (sigmaOneMatrix q 0 β 0)) := by
  rw [sigmaOneMatrix_decomposition hq0 hq1 α β γ,
    (sigmaOneMatrix_isLowerTriangular q 0 0 γ).ltMul_assoc]

/-- Theorem 3.1 (`\eqref{finalresult2}`): Matrix decomposition of $\sigma^2_{\alpha,\beta,\gamma}$:
$$\sigma^2_{\alpha,\beta,\gamma} =
  \sigma^2_{0,\beta,0} \sigma^2_{0,0,\gamma} \sigma^2_{\alpha,0,0}.$$ -/
theorem sigmaTwoMatrix_decomposition {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ : ℝ) :
    sigmaTwoMatrix q α β γ =
      ((sigmaTwoMatrix q 0 β 0).ltMul (sigmaTwoMatrix q 0 0 γ)).ltMul
        (sigmaTwoMatrix q α 0 0) := by
  have hlt2 : (sigmaTwoMatrix q α β γ).IsLowerTriangular :=
    sigmaTwoMatrix_isLowerTriangular q α β γ
  have hlt_gamma : (sigmaTwoMatrix q 0 0 γ).IsLowerTriangular :=
    sigmaTwoMatrix_isLowerTriangular q 0 0 γ
  have hlt_alpha : (sigmaTwoMatrix q α 0 0).IsLowerTriangular :=
    sigmaTwoMatrix_isLowerTriangular q α 0 0
  have hlt_rhs :
      (((sigmaTwoMatrix q 0 β 0).ltMul (sigmaTwoMatrix q 0 0 γ)).ltMul
        (sigmaTwoMatrix q α 0 0)).IsLowerTriangular :=
    hlt_alpha.ltMul
  refine eq_of_isLowerTriangular_of_ltMulVec_polyBasis_eq hlt2 hlt_rhs
    (P := fun k ↦ (genQFactorialPoly q α k).comp (X - C (-(qBracket q γ))))
    (shifted_genQFactorialPoly_basis q α (-(qBracket q γ)))
    (infinite_range_qBracket hq0 hq1) ?_
  rintro _ ⟨t, rfl⟩
  have hvec :
      (fun k ↦ ((genQFactorialPoly q α k).comp (X - C (-(qBracket q γ)))).eval (qBracket q t)) =
        genQFactorialVec q α (qBracket q t + qBracket q γ) := by
    ext k
    simp [eval_comp, sub_neg_eq_add]
  rw [hvec]
  have hstep1 := genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec hq0 hq1 0 β 0 t
  have hstep2 := genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec hq0 hq1 0 0 γ t
  have hstep3 := genQFactorialVec_zero_param_eq_sigmaTwoMatrix_ltMulVec hq0 hq1 α
    (qBracket q t + qBracket q γ)
  simp only [qBracket_zero, add_zero] at hstep1 hstep2
  have hlhs := genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec hq0 hq1 α β γ t
  rw [← hlhs, hstep1, hstep2, hstep3,
    ← hlt_gamma.ltMulVec_ltMul, ← hlt_alpha.ltMulVec_ltMul]

/-- Right-associated form of Theorem 3.1 (`\eqref{finalresult2}`). -/
theorem sigmaTwoMatrix_decomposition_assoc {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ : ℝ) :
    sigmaTwoMatrix q α β γ =
      (sigmaTwoMatrix q 0 β 0).ltMul
        ((sigmaTwoMatrix q 0 0 γ).ltMul (sigmaTwoMatrix q α 0 0)) := by
  rw [sigmaTwoMatrix_decomposition hq0 hq1 α β γ,
    (sigmaTwoMatrix_isLowerTriangular q 0 0 γ).ltMul_assoc]

/-! ### 3. Explicit Non-Recursive Entrywise Formulas & Sanity Witnesses -/

/-- Explicit non-recursive formula for $\sigma^1[n, k; \alpha, \beta, \gamma]_q$ (lines 889–890)
obtained by expanding Theorem 3.1 via Corollaries 2.4–2.6. -/
theorem sigmaOne_eq_sum_decomposition {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (α β γ : ℝ) (n k : ℕ) :
    sigmaOne q α β γ n k =
      ∑ j ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1),
          q ^ (α * (n.choose 2 : ℝ)) * transQWhitneyFirst q α n i *
            ((qBracket q γ) ^ (i - j) * (i.choose j : ℝ))) *
          (q ^ (-(β * (k.choose 2 : ℝ))) * transQWhitneySecond q β j k) := by
  have h := congrFun (congrFun (sigmaOneMatrix_decomposition hq0 hq1 α β γ) n) k
  simp only [sigmaOneMatrix_apply, Matrix.ltMul_apply,
    sigmaOne_alpha_zero_zero hq0 hq1, sigmaOne_zero_zero_gamma hq0 hq1,
    sigmaOne_zero_beta_zero hq0 hq1] at h
  exact h

/-- Explicit non-recursive formula for $\sigma^2[n, k; \alpha, \beta, \gamma]_q$ (lines 889–890)
obtained by expanding Theorem 3.1 via Corollaries 2.4–2.6. -/
theorem sigmaTwo_eq_sum_decomposition {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (α β γ : ℝ) (n k : ℕ) :
    sigmaTwo q α β γ n k =
      ∑ j ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1),
          q ^ (β * (n.choose 2 : ℝ)) * transQWhitneyFirst q β n i *
            ((-(qBracket q γ)) ^ (i - j) * (i.choose j : ℝ))) *
          (q ^ (-(α * (k.choose 2 : ℝ))) * transQWhitneySecond q α j k) := by
  have h := congrFun (congrFun (sigmaTwoMatrix_decomposition hq0 hq1 α β γ) n) k
  simp only [sigmaTwoMatrix_apply, Matrix.ltMul_apply,
    sigmaTwo_zero_beta_zero hq0 hq1, sigmaTwo_zero_zero_gamma hq0 hq1,
    sigmaTwo_alpha_zero_zero hq0 hq1] at h
  exact h

/-- Diagonal normalization: $\sigma^1[n, n; \alpha, \beta, \gamma]_q = 1$. -/
theorem sigmaOne_self {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ : ℝ) (n : ℕ) :
    sigmaOne q α β γ n n = 1 := by
  have hpoly := genQFactorialPoly_eq_sum_sigmaOne hq0 hq1 α β γ n
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff n) hpoly
  rw [coeff_genQFactorialPoly_self] at hc
  change _ = (lcoeff ℝ n) _ at hc
  rw [map_sum, Finset.sum_eq_single n] at hc
  · have hmonic : ((genQFactorialPoly q β n).comp (X - C (qBracket q γ))).Monic :=
      (monic_genQFactorialPoly q β n).comp (monic_X_sub_C _) (by simp)
    have hdeg : ((genQFactorialPoly q β n).comp (X - C (qBracket q γ))).natDegree = n := by
      rw [natDegree_comp, natDegree_genQFactorialPoly, natDegree_X_sub_C, mul_one]
    have hlead := hmonic.leadingCoeff
    rw [leadingCoeff, hdeg] at hlead
    simp only [lcoeff_apply, coeff_C_mul, hlead, mul_one] at hc
    exact hc.symm
  · intro j hj hjn
    have hjlt : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
    have hdeg : ((genQFactorialPoly q β j).comp (X - C (qBracket q γ))).natDegree = j := by
      rw [natDegree_comp, natDegree_genQFactorialPoly, natDegree_X_sub_C, mul_one]
    simp only [lcoeff_apply, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega :
      ((genQFactorialPoly q β j).comp (X - C (qBracket q γ))).natDegree < n), mul_zero]
  · intro hnmem
    exact False.elim (hnmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- Diagonal normalization: $\sigma^2[n, n; \alpha, \beta, \gamma]_q = 1$. -/
theorem sigmaTwo_self {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ : ℝ) (n : ℕ) :
    sigmaTwo q α β γ n n = 1 := by
  have hpoly := genQFactorialPoly_eq_sum_sigmaTwo hq0 hq1 α β γ n
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff n) hpoly
  rw [coeff_genQFactorialPoly_self] at hc
  change _ = (lcoeff ℝ n) _ at hc
  rw [map_sum, Finset.sum_eq_single n] at hc
  · have hmonic : ((genQFactorialPoly q α n).comp (X + C (qBracket q γ))).Monic :=
      (monic_genQFactorialPoly q α n).comp (monic_X_add_C _) (by simp)
    have hdeg : ((genQFactorialPoly q α n).comp (X + C (qBracket q γ))).natDegree = n := by
      rw [natDegree_comp, natDegree_genQFactorialPoly, natDegree_X_add_C, mul_one]
    have hlead := hmonic.leadingCoeff
    rw [leadingCoeff, hdeg] at hlead
    simp only [lcoeff_apply, coeff_C_mul, hlead, mul_one] at hc
    exact hc.symm
  · intro j hj hjn
    have hjlt : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
    have hdeg : ((genQFactorialPoly q α j).comp (X + C (qBracket q γ))).natDegree = j := by
      rw [natDegree_comp, natDegree_genQFactorialPoly, natDegree_X_add_C, mul_one]
    simp only [lcoeff_apply, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega :
      ((genQFactorialPoly q α j).comp (X + C (qBracket q γ))).natDegree < n), mul_zero]
  · intro hnmem
    exact False.elim (hnmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- Concrete non-degenerate intended-domain sanity witness at $q = 2, \alpha = 1, \beta = 2,
\gamma = 1$: $\sigma^1[1, 0; 1, 2, 1]_2 = 1$ and $\sigma^1[2, 1; 1, 2, 1]_2 = 4$, and the matrix
decomposition of Theorem 3.1 holds with non-trivial lower-triangular factors. -/
theorem nondegenerate_witness_qTwo :
    sigmaOne 2 1 2 1 1 0 = 1 ∧
      sigmaOne 2 1 2 1 2 1 = 4 ∧
      sigmaOneMatrix 2 1 2 1 =
        ((sigmaOneMatrix 2 1 0 0).ltMul (sigmaOneMatrix 2 0 0 1)).ltMul
          (sigmaOneMatrix 2 0 2 0) := by
  have hq0 : (0 : ℝ) < 2 := by norm_num
  have hq1 : (2 : ℝ) ≠ 1 := by norm_num
  have h10 : sigmaOne 2 1 2 1 1 0 = 1 := by
    have h1 := sigmaOne_horizontal_gf hq0 hq1 1 2 1 0 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genQFactorial_def, Finset.prod_range_one, Finset.prod_range_zero,
      Nat.cast_zero, mul_zero, qBracket_zero, sub_self, qBracket_one hq1] at h1
    have h11 : sigmaOne 2 1 2 1 1 1 = 1 := sigmaOne_self hq0 hq1 1 2 1 1
    rw [h11] at h1
    linarith
  have h20 : sigmaOne 2 1 2 1 2 0 = 0 := by
    have h2' := sigmaOne_horizontal_gf hq0 hq1 1 2 1 1 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genQFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, qBracket_zero,
      qBracket_one hq1] at h2'
    rw [sigmaOne_self hq0 hq1 1 2 1 2] at h2'
    linarith
  have h21 : sigmaOne 2 1 2 1 2 1 = 4 := by
    have h2 := sigmaOne_horizontal_gf hq0 hq1 1 2 1 0 2
    have hqb2 : qBracket 2 2 = 3 := by
      rw [qBracket_def]
      norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genQFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, qBracket_zero,
      qBracket_one hq1, hqb2] at h2
    rw [h20, sigmaOne_self hq0 hq1 1 2 1 2] at h2
    linarith
  exact ⟨h10, h21, sigmaOneMatrix_decomposition hq0 hq1 1 2 1⟩

/-- Verification of the introductory background discrepancy in Equation `\eqref{recqgenstir}`
(line 217, quoted from Corcino et al. 2006): at $q = 2, \alpha = \beta = \gamma = 1, n = 1,
k = 1$, $\sigma^1[2, 1; 1, 1, 1]_2 = 2$, whereas the quoted recurrence with $-[\gamma]_q$ yields
$0 \neq 2$. -/
theorem errata_corcino_recurrence_counterexample :
    sigmaOne 2 1 1 1 2 1 ≠
      sigmaOne 2 1 1 1 1 0 +
        (qBracket 2 (1 * 1) - qBracket 2 (1 * 1) - qBracket 2 1) * sigmaOne 2 1 1 1 1 1 := by
  have hq0 : (0 : ℝ) < 2 := by norm_num
  have hq1 : (2 : ℝ) ≠ 1 := by norm_num
  have h10 : sigmaOne 2 1 1 1 1 0 = 1 := by
    have h1 := sigmaOne_horizontal_gf hq0 hq1 1 1 1 0 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genQFactorial_def, Finset.prod_range_one, Finset.prod_range_zero,
      Nat.cast_zero, mul_zero, qBracket_zero, sub_self, qBracket_one hq1] at h1
    rw [sigmaOne_self hq0 hq1 1 1 1 1] at h1
    linarith
  have h20 : sigmaOne 2 1 1 1 2 0 = 0 := by
    have h2' := sigmaOne_horizontal_gf hq0 hq1 1 1 1 1 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genQFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, qBracket_zero,
      qBracket_one hq1] at h2'
    rw [sigmaOne_self hq0 hq1 1 1 1 2] at h2'
    linarith
  have h21 : sigmaOne 2 1 1 1 2 1 = 2 := by
    have h2 := sigmaOne_horizontal_gf hq0 hq1 1 1 1 0 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genQFactorial_def, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, qBracket_zero,
      qBracket_one hq1] at h2
    rw [h20, sigmaOne_self hq0 hq1 1 1 1 2] at h2
    linarith
  rw [h21, h10, sigmaOne_self hq0 hq1 1 1 1 1, mul_one, qBracket_one hq1]
  norm_num

/-- Verification of the introductory background discrepancy in line 221 (quoted from Corcino et al.
2006): starting the product $\prod_{i=0}^k [\beta i]_q$ at $i = 0$ includes $[\beta \cdot 0]_q =
[0]_q = 0$, making the product zero for every $k \in \mathbb{N}$. -/
theorem errata_corcino_explicit_zero_factor (q β : ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range (k + 1), qBracket q (β * (i : ℝ)) = 0 := by
  rw [Finset.prod_range_succ']
  simp

end Papers.arxiv_2609_22306
