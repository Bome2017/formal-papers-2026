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

public import Papers.arxiv_2609_22306.Defs

import Mathlib.Algebra.Polynomial.Roots

/-!
# Horizontal Generating Functions, Matrix Relations, and Special Cases

This module proves Theorem 2.1, the lower-triangularity and diagonal properties of Definition 2.2,
Theorem 2.3, and Corollaries 2.4–2.6 of Dibagulun, Montero, and Mangontarum (`arXiv:2609.22306v1`).

## Main declarations

- `Papers.arxiv_2609_22306.sigmaOne_horizontal_gf`,
  `Papers.arxiv_2609_22306.sigmaTwo_horizontal_gf`: Theorem 2.1,
  horizontal generating functions for $\sigma^1[n,k;\alpha,\beta,\gamma]_q$ and
  $\sigma^2[n,k;\alpha,\beta,\gamma]_q$.
- `Papers.arxiv_2609_22306.sigmaOneMatrix_isLowerTriangular`,
  `Papers.arxiv_2609_22306.sigmaTwoMatrix_isLowerTriangular`: lower triangularity of
  $\sigma^1_{\alpha,\beta,\gamma}$ and $\sigma^2_{\alpha,\beta,\gamma}$ (Definition 2.2).
- `Papers.arxiv_2609_22306.genQFactorialVec_eq_sigmaOneMatrix_ltMulVec`,
  `genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec`: Theorem 2.3, infinite matrix-vector
  transformation relations.
- `Papers.arxiv_2609_22306.sigmaOne_alpha_zero_zero`,
  `sigmaTwo_alpha_zero_zero`: Corollary 2.4, entries when $\beta = \gamma = 0$.
- `Papers.arxiv_2609_22306.sigmaOne_zero_beta_zero`,
  `sigmaTwo_zero_beta_zero`: Corollary 2.5, entries when $\alpha = \gamma = 0$.
- `Papers.arxiv_2609_22306.sigmaOne_zero_zero_gamma`,
  `sigmaTwo_zero_zero_gamma`: Corollary 2.6, entries when $\alpha = \beta = 0$.

## Source correspondence

Compiled source
`On_the_Unified_Generalized__q_-Stirling_Matrices_and_Their_Matrix_Decompositions.tex`
(`arXiv:2609.22306v1`):
- Theorem `\label{thm1}` (`\eqref{result1}`, `\eqref{result2}`, lines 265–274):
  `sigmaOne_horizontal_gf`, `sigmaTwo_horizontal_gf`.
- Definition `\label{defnmajor}` (lines 278–304): `sigmaOneMatrix_isLowerTriangular`,
  `sigmaTwoMatrix_isLowerTriangular`.
- Theorem `\label{thm2}` (`\eqref{result3}`, `\eqref{result4}`, lines 308–320):
  `genQFactorialVec_eq_sigmaOneMatrix_ltMulVec`, `genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec`.
- Corollary `\label{thm3}` (`\eqref{result5}`, `\eqref{result6}`, lines 381–391):
  `sigmaOne_alpha_zero_zero`, `sigmaTwo_alpha_zero_zero`.
- Corollary `\label{thm4}` (`\eqref{result7}`, `\eqref{result8}`, lines 455–465):
  `sigmaOne_zero_beta_zero`, `sigmaTwo_zero_beta_zero`.
- Corollary `\label{thm5}` (`\eqref{result9}`, `\eqref{result10}`, lines 678–698):
  `sigmaOne_zero_zero_gamma`, `sigmaTwo_zero_zero_gamma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_22306

open Polynomial

/-! ### 1. Rescaling Identities Between Exponential and Generalized $q$-Factorials -/

private lemma rpow_pow_natCast {q : ℝ} (hq0 : 0 < q) (α : ℝ) (j : ℕ) :
    (q ^ α) ^ j = q ^ (α * (j : ℝ)) := by
  rw [← Real.rpow_natCast (q ^ α) j, ← Real.rpow_mul (le_of_lt hq0)]

private lemma prod_rpow_sub_rpow_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α t : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (q ^ t - (q ^ α) ^ j) =
      (q - 1) ^ n * genQFactorial q α (qBracket q t) n := by
  have hpow : (q - 1) ^ n = ∏ _ ∈ Finset.range n, (q - 1) := by simp
  rw [genQFactorial_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [rpow_pow_natCast hq0, qBracket_sub_qBracket, mul_div_cancel₀ _ (sub_ne_zero.mpr hq1)]

private lemma prod_rpow_sub_shift_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (β γ t : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (q ^ t - (q ^ γ - 1) - (q ^ β) ^ j) =
      (q - 1) ^ k * genQFactorial q β (qBracket q t - qBracket q γ) k := by
  have hpow : (q - 1) ^ k = ∏ _ ∈ Finset.range k, (q - 1) := by simp
  rw [genQFactorial_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdiff : qBracket q t - qBracket q γ - qBracket q (β * (j : ℝ)) =
      (q ^ t - (q ^ γ - 1) - (q ^ β) ^ j) / (q - 1) := by
    rw [rpow_pow_natCast hq0]
    simp only [qBracket_def]
    ring
  rw [hdiff, mul_div_cancel₀ _ (sub_ne_zero.mpr hq1)]

private lemma prod_rpow_sub_neg_shift_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α γ t : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (q ^ t - (1 - q ^ γ) - (q ^ α) ^ j) =
      (q - 1) ^ k * genQFactorial q α (qBracket q t + qBracket q γ) k := by
  have hpow : (q - 1) ^ k = ∏ _ ∈ Finset.range k, (q - 1) := by simp
  rw [genQFactorial_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdiff : qBracket q t + qBracket q γ - qBracket q (α * (j : ℝ)) =
      (q ^ t - (1 - q ^ γ) - (q ^ α) ^ j) / (q - 1) := by
    rw [rpow_pow_natCast hq0]
    simp only [qBracket_def]
    ring
  rw [hdiff, mul_div_cancel₀ _ (sub_ne_zero.mpr hq1)]

private lemma pow_natCast_mul_zpow_sub {r : ℝ} (hr : r ≠ 0) (k n : ℕ) :
    r ^ n * r ^ ((k : ℤ) - (n : ℤ)) = r ^ k := by
  rw [← zpow_natCast r n, ← zpow_add₀ hr, add_sub_cancel, zpow_natCast]

/-! ### 2. Theorem 2.1: Horizontal Generating Functions -/

/-- Theorem 2.1 (`\eqref{result1}`): Horizontal generating function for
$\sigma^1[n,k;\alpha,\beta,\gamma]_q$:
$$\langle [t]_q \mid [\alpha]_q \rangle_n =
  \sum_{k=0}^n \sigma^1[n,k;\alpha,\beta,\gamma]_q
    \langle [t]_q - [\gamma]_q \mid [\beta]_q \rangle_k.$$ -/
theorem sigmaOne_horizontal_gf {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ t : ℝ) (n : ℕ) :
    genQFactorial q α (qBracket q t) n =
      ∑ k ∈ Finset.range (n + 1),
        sigmaOne q α β γ n k * genQFactorial q β (qBracket q t - qBracket q γ) k := by
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hpow : (q - 1) ^ n ≠ 0 := pow_ne_zero n hsub
  have hexp := prod_sub_pow_eq_sum_expStirling (q ^ α) (q ^ β) (q ^ γ - 1) (q ^ t) n
  have hconv :
      (q - 1) ^ n * genQFactorial q α (qBracket q t) n =
        (q - 1) ^ n *
          ∑ k ∈ Finset.range (n + 1),
            sigmaOne q α β γ n k * genQFactorial q β (qBracket q t - qBracket q γ) k := by
    rw [← prod_rpow_sub_rpow_eq hq0 hq1 α t n, hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [prod_rpow_sub_shift_eq hq0 hq1 β γ t k, sigmaOne_of_le q α β γ hkn]
    have hexp_eq :
        (q - 1) ^ k = (q - 1) ^ n * (q - 1) ^ ((k : ℤ) - (n : ℤ)) :=
      (pow_natCast_mul_zpow_sub hsub k n).symm
    rw [hexp_eq]
    ring
  exact mul_left_cancel₀ hpow hconv

/-- Theorem 2.1 (`\eqref{result2}`): Horizontal generating function for
$\sigma^2[n,k;\alpha,\beta,\gamma]_q$:
$$\langle [t]_q \mid [\beta]_q \rangle_n =
  \sum_{k=0}^n \sigma^2[n,k;\alpha,\beta,\gamma]_q
    \langle [t]_q + [\gamma]_q \mid [\alpha]_q \rangle_k.$$ -/
theorem sigmaTwo_horizontal_gf {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α β γ t : ℝ) (n : ℕ) :
    genQFactorial q β (qBracket q t) n =
      ∑ k ∈ Finset.range (n + 1),
        sigmaTwo q α β γ n k * genQFactorial q α (qBracket q t + qBracket q γ) k := by
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hpow : (q - 1) ^ n ≠ 0 := pow_ne_zero n hsub
  have hexp := prod_sub_pow_eq_sum_expStirling (q ^ β) (q ^ α) (1 - q ^ γ) (q ^ t) n
  have hconv :
      (q - 1) ^ n * genQFactorial q β (qBracket q t) n =
        (q - 1) ^ n *
          ∑ k ∈ Finset.range (n + 1),
            sigmaTwo q α β γ n k * genQFactorial q α (qBracket q t + qBracket q γ) k := by
    rw [← prod_rpow_sub_rpow_eq hq0 hq1 β t n, hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [prod_rpow_sub_neg_shift_eq hq0 hq1 α γ t k, sigmaTwo_of_le q α β γ hkn]
    have hexp_eq :
        (q - 1) ^ k = (q - 1) ^ n * (q - 1) ^ ((k : ℤ) - (n : ℤ)) :=
      (pow_natCast_mul_zpow_sub hsub k n).symm
    rw [hexp_eq]
    ring
  exact mul_left_cancel₀ hpow hconv

/-- Polynomial identity corresponding to `\eqref{result1}` in `ℝ[X]`. -/
theorem genQFactorialPoly_eq_sum_sigmaOne {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (α β γ : ℝ) (n : ℕ) :
    genQFactorialPoly q α n =
      ∑ k ∈ Finset.range (n + 1),
        C (sigmaOne q α β γ n k) * (genQFactorialPoly q β k).comp (X - C (qBracket q γ)) := by
  refine eq_of_infinite_eval_eq _ _ ((infinite_range_qBracket hq0 hq1).mono ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_genQFactorialPoly, sigmaOne_horizontal_gf hq0 hq1 α β γ t n]
  change _ = evalRingHom (qBracket q t) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [eval_comp]

/-- Polynomial identity corresponding to `\eqref{result2}` in `ℝ[X]`. -/
theorem genQFactorialPoly_eq_sum_sigmaTwo {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (α β γ : ℝ) (n : ℕ) :
    genQFactorialPoly q β n =
      ∑ k ∈ Finset.range (n + 1),
        C (sigmaTwo q α β γ n k) * (genQFactorialPoly q α k).comp (X + C (qBracket q γ)) := by
  refine eq_of_infinite_eval_eq _ _ ((infinite_range_qBracket hq0 hq1).mono ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_genQFactorialPoly, sigmaTwo_horizontal_gf hq0 hq1 α β γ t n]
  change _ = evalRingHom (qBracket q t) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [eval_comp]

/-! ### 3. Definition 2.2 & Theorem 2.3: Infinite Lower-Triangular Matrix Relations -/

/-- Definition 2.2: $\sigma^1_{\alpha,\beta,\gamma}$ is lower triangular in `Matrix ℕ ℕ ℝ`. -/
theorem sigmaOneMatrix_isLowerTriangular (q α β γ : ℝ) :
    (sigmaOneMatrix q α β γ).IsLowerTriangular := by
  intro i j hij
  exact sigmaOne_of_gt q α β γ (OrderDual.toDual_lt_toDual.mp hij)

/-- Definition 2.2: $\sigma^2_{\alpha,\beta,\gamma}$ is lower triangular in `Matrix ℕ ℕ ℝ`. -/
theorem sigmaTwoMatrix_isLowerTriangular (q α β γ : ℝ) :
    (sigmaTwoMatrix q α β γ).IsLowerTriangular := by
  intro i j hij
  exact sigmaTwo_of_gt q α β γ (OrderDual.toDual_lt_toDual.mp hij)

/-- Theorem 2.3 (`\eqref{result3}`): Matrix relation
$\mathbf{v}_\alpha([t]_q) = \sigma^1_{\alpha,\beta,\gamma} \mathbf{v}_\beta([t]_q - [\gamma]_q)$. -/
theorem genQFactorialVec_eq_sigmaOneMatrix_ltMulVec {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (α β γ t : ℝ) :
    genQFactorialVec q α (qBracket q t) =
      (sigmaOneMatrix q α β γ).ltMulVec (genQFactorialVec q β (qBracket q t - qBracket q γ)) := by
  ext n
  rw [genQFactorialVec_apply, Matrix.ltMulVec_apply, sigmaOne_horizontal_gf hq0 hq1 α β γ t n]
  rfl

/-- Theorem 2.3 (`\eqref{result4}`): Matrix relation
$\mathbf{v}_\beta([t]_q) = \sigma^2_{\alpha,\beta,\gamma} \mathbf{v}_\alpha([t]_q + [\gamma]_q)$. -/
theorem genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (α β γ t : ℝ) :
    genQFactorialVec q β (qBracket q t) =
      (sigmaTwoMatrix q α β γ).ltMulVec (genQFactorialVec q α (qBracket q t + qBracket q γ)) := by
  ext n
  rw [genQFactorialVec_apply, Matrix.ltMulVec_apply, sigmaTwo_horizontal_gf hq0 hq1 α β γ t n]
  rfl

/-! ### 4. Corollaries 2.4, 2.5, and 2.6: Parameter Specializations -/

/-- Corollary 2.4 (`\eqref{result5}`): When $\beta = \gamma = 0$,
$\sigma^1[n, k; \alpha, 0, 0]_q = q^{\alpha \binom{n}{2}} w^1_{(\alpha)}[n, k]_q$. -/
theorem sigmaOne_alpha_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α : ℝ) (n k : ℕ) :
    sigmaOne q α 0 0 n k = q ^ (α * (n.choose 2 : ℝ)) * transQWhitneyFirst q α n k := by
  by_cases hkn : k ≤ n
  · have hpoly := genQFactorialPoly_eq_sum_sigmaOne hq0 hq1 α 0 0 n
    simp only [qBracket_zero, map_zero, sub_zero, genQFactorialPoly_zero_param,
      X_pow_comp] at hpoly
    have hcoeff : (genQFactorialPoly q α n).coeff k = sigmaOne q α 0 0 n k := by
      rw [hpoly]
      change (lcoeff ℝ k) _ = _
      rw [map_sum, Finset.sum_eq_single k]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro j _ hjk
        simp [coeff_C_mul, coeff_X_pow, hjk.symm]
      · intro hkmem
        exact False.elim (hkmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
    have hw : transQWhitneyFirst q α n k =
        q ^ (-(α * (n.choose 2 : ℝ))) * (genQFactorialPoly q α n).coeff k := by
      rw [transQWhitneyFirst_def, transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq0, coeff_C_mul]
    rw [hw, hcoeff, ← mul_assoc, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero, one_mul]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [sigmaOne_of_gt q α 0 0 hlt, transQWhitneyFirst_def,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_transQWhitneyPoly hq0]; exact hlt),
      mul_zero]

/-- Corollary 2.4 (`\eqref{result6}`): When $\beta = \gamma = 0$,
$\sigma^2[n, k; \alpha, 0, 0]_q = q^{-\alpha \binom{k}{2}} w^2_{(\alpha)}[n, k]_q$. -/
theorem sigmaTwo_alpha_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (α : ℝ) (n k : ℕ) :
    sigmaTwo q α 0 0 n k = q ^ (-(α * (k.choose 2 : ℝ))) * transQWhitneySecond q α n k := by
  by_cases hkn : k ≤ n
  · have hpoly := genQFactorialPoly_eq_sum_sigmaTwo hq0 hq1 α 0 0 n
    simp only [qBracket_zero, map_zero, add_zero, genQFactorialPoly_zero_param, comp_X] at hpoly
    have hrew :
        (X : ℝ[X]) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            C (sigmaTwo q α 0 0 n j * q ^ (α * (j.choose 2 : ℝ))) * transQWhitneyPoly q α j := by
      rw [hpoly]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq0, map_mul, mul_assoc,
        ← mul_assoc (C (q ^ _)), ← map_mul, ← Real.rpow_add hq0, add_neg_cancel,
        Real.rpow_zero, map_one, one_mul]
    have huniq := polyBasisCoeff_eq_of_eq (P := transQWhitneyPoly q α) (n := n)
      (c := fun j ↦ sigmaTwo q α 0 0 n j * q ^ (α * (j.choose 2 : ℝ)))
      (fun j _ ↦ ⟨natDegree_transQWhitneyPoly hq0 α j,
        coeff_transQWhitneyPoly_self_ne_zero hq0 α j⟩)
      k hkn
    rw [← hrew] at huniq
    rw [transQWhitneySecond_of_le q α hkn, huniq, mul_left_comm,
      ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero, mul_one]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [sigmaTwo_of_gt q α 0 0 hlt, transQWhitneySecond_of_gt q α hlt, mul_zero]

/-- Corollary 2.5 (`\eqref{result7}`): When $\alpha = \gamma = 0$,
$\sigma^1[n, k; 0, \beta, 0]_q = q^{-\beta \binom{k}{2}} w^2_{(\beta)}[n, k]_q$. -/
theorem sigmaOne_zero_beta_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (β : ℝ) (n k : ℕ) :
    sigmaOne q 0 β 0 n k = q ^ (-(β * (k.choose 2 : ℝ))) * transQWhitneySecond q β n k := by
  by_cases hkn : k ≤ n
  · have hpoly := genQFactorialPoly_eq_sum_sigmaOne hq0 hq1 0 β 0 n
    simp only [qBracket_zero, map_zero, sub_zero, genQFactorialPoly_zero_param, comp_X] at hpoly
    have hrew :
        (X : ℝ[X]) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            C (sigmaOne q 0 β 0 n j * q ^ (β * (j.choose 2 : ℝ))) * transQWhitneyPoly q β j := by
      rw [hpoly]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq0, map_mul, mul_assoc,
        ← mul_assoc (C (q ^ _)), ← map_mul, ← Real.rpow_add hq0, add_neg_cancel,
        Real.rpow_zero, map_one, one_mul]
    have huniq := polyBasisCoeff_eq_of_eq (P := transQWhitneyPoly q β) (n := n)
      (c := fun j ↦ sigmaOne q 0 β 0 n j * q ^ (β * (j.choose 2 : ℝ)))
      (fun j _ ↦ ⟨natDegree_transQWhitneyPoly hq0 β j,
        coeff_transQWhitneyPoly_self_ne_zero hq0 β j⟩)
      k hkn
    rw [← hrew] at huniq
    rw [transQWhitneySecond_of_le q β hkn, huniq, mul_left_comm,
      ← Real.rpow_add hq0, neg_add_cancel, Real.rpow_zero, mul_one]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [sigmaOne_of_gt q 0 β 0 hlt, transQWhitneySecond_of_gt q β hlt, mul_zero]

/-- Corollary 2.5 (`\eqref{result8}`): When $\alpha = \gamma = 0$,
$\sigma^2[n, k; 0, \beta, 0]_q = q^{\beta \binom{n}{2}} w^1_{(\beta)}[n, k]_q$. -/
theorem sigmaTwo_zero_beta_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (β : ℝ) (n k : ℕ) :
    sigmaTwo q 0 β 0 n k = q ^ (β * (n.choose 2 : ℝ)) * transQWhitneyFirst q β n k := by
  by_cases hkn : k ≤ n
  · have hpoly := genQFactorialPoly_eq_sum_sigmaTwo hq0 hq1 0 β 0 n
    simp only [qBracket_zero, map_zero, add_zero, genQFactorialPoly_zero_param,
      X_pow_comp] at hpoly
    have hcoeff : (genQFactorialPoly q β n).coeff k = sigmaTwo q 0 β 0 n k := by
      rw [hpoly]
      change (lcoeff ℝ k) _ = _
      rw [map_sum, Finset.sum_eq_single k]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro j _ hjk
        simp [coeff_C_mul, coeff_X_pow, hjk.symm]
      · intro hkmem
        exact False.elim (hkmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
    have hw : transQWhitneyFirst q β n k =
        q ^ (-(β * (n.choose 2 : ℝ))) * (genQFactorialPoly q β n).coeff k := by
      rw [transQWhitneyFirst_def, transQWhitneyPoly_eq_C_mul_genQFactorialPoly hq0, coeff_C_mul]
    rw [hw, hcoeff, ← mul_assoc, ← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero, one_mul]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [sigmaTwo_of_gt q 0 β 0 hlt, transQWhitneyFirst_def,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_transQWhitneyPoly hq0]; exact hlt),
      mul_zero]

private lemma monic_X_sub_C_pow (c : ℝ) (k : ℕ) : ((X - C c : ℝ[X]) ^ k).Monic :=
  (monic_X_sub_C c).pow k

private lemma natDegree_X_sub_C_pow (c : ℝ) (k : ℕ) : ((X - C c : ℝ[X]) ^ k).natDegree = k := by
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma coeff_X_sub_C_pow_self (c : ℝ) (k : ℕ) : ((X - C c : ℝ[X]) ^ k).coeff k = 1 := by
  have h := (monic_X_sub_C_pow c k).leadingCoeff
  rwa [leadingCoeff, natDegree_X_sub_C_pow] at h

/-- Corollary 2.6 (`\eqref{result9}`): When $\alpha = \beta = 0$,
$\sigma^1[n, k; 0, 0, \gamma]_q = [\gamma]_q^{n - k} \binom{n}{k}$. -/
theorem sigmaOne_zero_zero_gamma {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (γ : ℝ) (n k : ℕ) :
    sigmaOne q 0 0 γ n k = (qBracket q γ) ^ (n - k) * (n.choose k : ℝ) := by
  by_cases hkn : k ≤ n
  · have hpoly := genQFactorialPoly_eq_sum_sigmaOne hq0 hq1 0 0 γ n
    simp only [genQFactorialPoly_zero_param, X_pow_comp] at hpoly
    have hbinom :
        (X : ℝ[X]) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            C ((qBracket q γ) ^ (n - j) * (n.choose j : ℝ)) * (X - C (qBracket q γ)) ^ j := by
      have hsplit : (X : ℝ[X]) = (X - C (qBracket q γ)) + C (qBracket q γ) := by ring
      conv_lhs => rw [hsplit, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, map_natCast]
      ring
    have hP : ∀ j ≤ n,
        ((X - C (qBracket q γ) : ℝ[X]) ^ j).natDegree = j ∧
          ((X - C (qBracket q γ) : ℝ[X]) ^ j).coeff j ≠ 0 :=
      fun j _ ↦ ⟨natDegree_X_sub_C_pow _ j, by rw [coeff_X_sub_C_pow_self]; exact one_ne_zero⟩
    have h1 := polyBasisCoeff_eq_of_eq hP k hkn (c := fun j ↦ sigmaOne q 0 0 γ n j)
    have h2 := polyBasisCoeff_eq_of_eq hP k hkn
      (c := fun j ↦ (qBracket q γ) ^ (n - j) * (n.choose j : ℝ))
    rw [← hpoly] at h1
    rw [← hbinom] at h2
    exact h1.symm.trans h2
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [sigmaOne_of_gt q 0 0 γ hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Corollary 2.6 (`\eqref{result10}`): When $\alpha = \beta = 0$,
$\sigma^2[n, k; 0, 0, \gamma]_q = (-[\gamma]_q)^{n - k} \binom{n}{k}$. -/
theorem sigmaTwo_zero_zero_gamma {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (γ : ℝ) (n k : ℕ) :
    sigmaTwo q 0 0 γ n k = (-(qBracket q γ)) ^ (n - k) * (n.choose k : ℝ) := by
  by_cases hkn : k ≤ n
  · have hpoly := genQFactorialPoly_eq_sum_sigmaTwo hq0 hq1 0 0 γ n
    simp only [genQFactorialPoly_zero_param, X_pow_comp] at hpoly
    have hbinom :
        (X : ℝ[X]) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            C ((-(qBracket q γ)) ^ (n - j) * (n.choose j : ℝ)) *
              (X - C (-(qBracket q γ))) ^ j := by
      have hsplit : (X : ℝ[X]) = (X - C (-(qBracket q γ))) + C (-(qBracket q γ)) := by ring
      conv_lhs => rw [hsplit, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, map_natCast]
      ring
    have hpoly' :
        (X : ℝ[X]) ^ n =
          ∑ j ∈ Finset.range (n + 1),
            C (sigmaTwo q 0 0 γ n j) * (X - C (-(qBracket q γ))) ^ j := by
      rw [hpoly]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_neg, sub_neg_eq_add]
    have hP : ∀ j ≤ n,
        ((X - C (-(qBracket q γ)) : ℝ[X]) ^ j).natDegree = j ∧
          ((X - C (-(qBracket q γ)) : ℝ[X]) ^ j).coeff j ≠ 0 :=
      fun j _ ↦ ⟨natDegree_X_sub_C_pow _ j, by rw [coeff_X_sub_C_pow_self]; exact one_ne_zero⟩
    have h1 := polyBasisCoeff_eq_of_eq hP k hkn (c := fun j ↦ sigmaTwo q 0 0 γ n j)
    have h2 := polyBasisCoeff_eq_of_eq hP k hkn
      (c := fun j ↦ (-(qBracket q γ)) ^ (n - j) * (n.choose j : ℝ))
    rw [← hpoly'] at h1
    rw [← hbinom] at h2
    exact h1.symm.trans h2
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [sigmaTwo_of_gt q 0 0 γ hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

end Papers.arxiv_2609_22306
