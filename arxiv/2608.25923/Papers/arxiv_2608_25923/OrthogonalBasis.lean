module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Ryszard Smarzewski,
   "Efficient tensor bases for pairwise comparisons", arXiv:2608.25923 (v1),
   https://arxiv.org/abs/2608.25923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25923.TensorBasis
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Gram–Schmidt Orthogonal Tensor Basis for Additively Consistent Matrices and PC Windowing

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
pairwise Frobenius inner products of $\{A_1, \dots, A_{n-1}\}$, the Gram–Schmidt orthogonalization
recurrence and closed-form orthogonal basis $\{B_1, \dots, B_{n-1}\}$ ($B_k = x^k \ominus x^k$)
solving Problem 1.1, the orthogonal projection expansion onto $\mathcal{A}_n$, low-dimensional
benchmarks ($n = 3, 4$), and the orthogonal inner-power windowing decomposition of
$\mathcal{P}_{\mathcal{C}} M$ from Sections 1, 5, 6, and 7 of Konrad Kułakowski and Ryszard
Smarzewski, *"Efficient tensor bases for pairwise comparisons"*, `arXiv:2608.25923v1` (2026).

## Formalization Notes

- Lemma 6.1: the two branches of $\langle A_k, A_j \rangle$ are
  transposed and missing the minus sign on the off-diagonal branch; true values are $2(n - 1)$
  ($k = j$) and $-2$ ($k \ne j$) (`errata_lem_5_1_counterexample`).
- Example 6.1 ($n = 4$): the displayed $B_2$ coefficient has denominator $4$ instead of $8$ and
  the displayed $B_3$ coefficient omits $-s_{13} + s_{14} + s_{24}$ with denominator $2$ instead
  of $4$ (`errata_ex_6_1_b2_coeff_counterexample`, `errata_ex_6_1_b3_coeff_counterexample`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2608_25923

/-! ### Section 1: Frobenius Inner Products of Tensor Differences and Basis Matrices -/

/-- General Frobenius inner product formula
$\langle x \ominus x, y \ominus y \rangle_F =
2n \sum_{i=1}^n x_i y_i - 2 \left(\sum_{i=1}^n x_i\right)\left(\sum_{j=1}^n y_j\right)$. -/
theorem frobInner_tensorDiff {n : ℕ} (x y : Fin n → ℝ) :
    frobInner (tensorDiff x) (tensorDiff y) =
      2 * (n : ℝ) * (∑ i, x i * y i) - 2 * (∑ i, x i) * (∑ j, y j) := by
  rw [frobInner_def]
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, (tensorDiff x i j) * (tensorDiff y i j)) =
        (∑ i : Fin n, ∑ _j : Fin n, x i * y i) - (∑ i : Fin n, ∑ j : Fin n, x i * y j) -
        (∑ i : Fin n, ∑ j : Fin n, x j * y i) + (∑ _i : Fin n, ∑ j : Fin n, x j * y j) := by
    simp only [tensorDiff_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : (∑ i : Fin n, ∑ _j : Fin n, x i * y i) = (n : ℝ) * ∑ i : Fin n, x i * y i := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : (∑ _i : Fin n, ∑ j : Fin n, x j * y j) = (n : ℝ) * ∑ j : Fin n, x j * y j := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, x i * y j) = (∑ i : Fin n, x i) * (∑ j : Fin n, y j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have h4 : (∑ i : Fin n, ∑ j : Fin n, x j * y i) = (∑ i : Fin n, x i) * (∑ j : Fin n, y j) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp, h1, h2, h3, h4]; ring

private lemma sum_stdBasisVec (n : ℕ) (k : Fin n) : ∑ i : Fin n, stdBasisVec n k i = 1 := by
  simp [stdBasisVec_apply]

private lemma sum_stdBasisVec_mul (n : ℕ) (k j : Fin n) :
    ∑ i : Fin n, stdBasisVec n k i * stdBasisVec n j i = if k = j then 1 else 0 := by
  simp [stdBasisVec_apply, eq_comm]

/-- Self Frobenius inner product $\langle A_k, A_k \rangle_F = 2m$ for
$A_k \in \mathcal{A}_{m+1}$. -/
theorem frobInner_basisMatrix_self (m : ℕ) (k : Fin (m + 1)) :
    frobInner (basisMatrix (m + 1) k) (basisMatrix (m + 1) k) = 2 * (m : ℝ) := by
  rw [basisMatrix_def, frobInner_tensorDiff, sum_stdBasisVec_mul, sum_stdBasisVec]
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring

/-- Off-diagonal Frobenius inner product $\langle A_k, A_j \rangle_F = -2$ for $k \ne j$. -/
theorem frobInner_basisMatrix_of_ne {n : ℕ} {k j : Fin n} (h : k ≠ j) :
    frobInner (basisMatrix n k) (basisMatrix n j) = -2 := by
  rw [basisMatrix_def, basisMatrix_def, frobInner_tensorDiff, sum_stdBasisVec_mul,
    ite_eq_right_iff.mpr fun hkj ↦ absurd hkj h, sum_stdBasisVec, sum_stdBasisVec]; ring

/-- Unified Frobenius inner product $\langle A_k, A_j \rangle_F = 2m$ if $k = j$, else $-2$. -/
theorem frobInner_basisMatrix (m : ℕ) (k j : Fin (m + 1)) :
    frobInner (basisMatrix (m + 1) k) (basisMatrix (m + 1) j) =
      if k = j then 2 * (m : ℝ) else -2 := by
  by_cases h : k = j
  · subst h; simp [frobInner_basisMatrix_self]
  · simp [h, frobInner_basisMatrix_of_ne h]

/-- Counterexample for $n = 3$: $\langle A_1, A_1 \rangle_F = 4 \ne 2$ and
$\langle A_1, A_2 \rangle_F = -2 \ne 2(3 - 1)$, refuting the transposed Lemma 6.1 display. -/
theorem errata_lem_5_1_counterexample :
    frobInner (basisMatrix 3 0) (basisMatrix 3 0) = 4 ∧ (4 : ℝ) ≠ 2 ∧
      frobInner (basisMatrix 3 0) (basisMatrix 3 1) = -2 ∧
      (-2 : ℝ) ≠ 2 * ((3 : ℝ) - 1) := by
  have hself : frobInner (basisMatrix 3 0) (basisMatrix 3 0) = 4 := by
    have h := frobInner_basisMatrix_self 2 0; norm_num at h ⊢; exact h
  refine ⟨hself, by norm_num, frobInner_basisMatrix_of_ne (by decide), by norm_num⟩

/-! ### Section 2: Gram–Schmidt Recurrence and Closed-Form Orthogonal Basis $\{B_k\}$ -/

/-- The Gram–Schmidt sequence $\{B_k\}$ from $\{A_k\}$ under the Frobenius inner product:
$B_k = A_k - \sum_{i < k} \frac{\langle A_k, B_i \rangle_F}{\langle B_i, B_i \rangle_F} B_i$
for $k < n$, and $0$ for $k \ge n$. -/
noncomputable def gramSchmidtBasisMatrix (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  fun k ↦ Nat.strongRecOn (motive := fun _ ↦ Matrix (Fin n) (Fin n) ℝ) k fun m ih ↦
    if hm : m < n then basisMatrix n ⟨m, hm⟩ - ∑ i ∈ (Finset.range m).attach, if i.1 < n then
      (frobInner (basisMatrix n ⟨m, hm⟩) (ih i.1 (Finset.mem_range.mp i.2)) /
        frobInner (ih i.1 (Finset.mem_range.mp i.2)) (ih i.1 (Finset.mem_range.mp i.2))) •
        ih i.1 (Finset.mem_range.mp i.2) else 0
    else 0

/-- Unfolded strong-recursion equation for `gramSchmidtBasisMatrix`. -/
theorem gramSchmidtBasisMatrix_def (n k : ℕ) : gramSchmidtBasisMatrix n k =
    if hk : k < n then basisMatrix n ⟨k, hk⟩ - ∑ i ∈ Finset.range k, if i < n then
      (frobInner (basisMatrix n ⟨k, hk⟩) (gramSchmidtBasisMatrix n i) /
        frobInner (gramSchmidtBasisMatrix n i) (gramSchmidtBasisMatrix n i)) •
        gramSchmidtBasisMatrix n i else 0
    else 0 := by
  have hfix : gramSchmidtBasisMatrix n k =
      if hk : k < n then basisMatrix n ⟨k, hk⟩ - ∑ i ∈ (Finset.range k).attach, if i.1 < n then
        (frobInner (basisMatrix n ⟨k, hk⟩) (gramSchmidtBasisMatrix n i.1) /
          frobInner (gramSchmidtBasisMatrix n i.1) (gramSchmidtBasisMatrix n i.1)) •
          gramSchmidtBasisMatrix n i.1 else 0
      else 0 := by unfold gramSchmidtBasisMatrix Nat.strongRecOn; rw [WellFounded.fix_eq]
  rw [hfix]; split_ifs with hk
  · congr 1
    exact Finset.sum_attach (Finset.range k) fun i ↦ if i < n then
      (frobInner (basisMatrix n ⟨k, hk⟩) (gramSchmidtBasisMatrix n i) /
        frobInner (gramSchmidtBasisMatrix n i) (gramSchmidtBasisMatrix n i)) •
        gramSchmidtBasisMatrix n i else 0
  · rfl

/-- Base case $B_0 = A_0$ of the Gram–Schmidt recurrence. -/
theorem gramSchmidtBasisMatrix_zero (n : ℕ) :
    gramSchmidtBasisMatrix n 0 = if h0 : 0 < n then basisMatrix n ⟨0, h0⟩ else 0 := by
  rw [gramSchmidtBasisMatrix_def]; split_ifs with h0
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
  · rfl

/-- Inductive step $B_{k+1} = A_{k+1} - \sum_{i=0}^k \frac{\langle A_{k+1}, B_i \rangle_F}
{\langle B_i, B_i \rangle_F} B_i$ for $k + 1 < n$. -/
theorem gramSchmidtBasisMatrix_succ (n k : ℕ) (hk : k + 1 < n) :
    gramSchmidtBasisMatrix n (k + 1) = basisMatrix n ⟨k + 1, hk⟩ - ∑ i ∈ Finset.range (k + 1),
      (frobInner (basisMatrix n ⟨k + 1, hk⟩) (gramSchmidtBasisMatrix n i) /
        frobInner (gramSchmidtBasisMatrix n i) (gramSchmidtBasisMatrix n i)) •
        gramSchmidtBasisMatrix n i := by
  rw [gramSchmidtBasisMatrix_def]; simp only [hk, ↓reduceDIte]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Nat.lt_trans (Finset.mem_range.mp hi) hk]

/-- Generating vector $x^k \in \mathbb{R}^n$ of $B_k$: $x^k_i = \frac{1}{n - k}$ for $i < k$,
$x^k_k = 1$, and $x^k_i = 0$ for $i > k$. -/
noncomputable def orthBasisVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun i ↦ if i < k then 1 / ((n : ℝ) - (k.1 : ℝ)) else if i = k then 1 else 0

/-- Unfolded definition of `orthBasisVec`. -/
theorem orthBasisVec_def (n : ℕ) (k : Fin n) : orthBasisVec n k =
    fun i ↦ if i < k then 1 / ((n : ℝ) - (k.1 : ℝ)) else if i = k then 1 else 0 := by rfl

/-- Coordinate evaluation of `orthBasisVec`. -/
@[simp, grind =] theorem orthBasisVec_apply (n : ℕ) (k i : Fin n) : orthBasisVec n k i =
    if i < k then 1 / ((n : ℝ) - (k.1 : ℝ)) else if i = k then 1 else 0 := by rfl

/-- Decomposition $x^k = e_k + \frac{1}{n - k} \sum_{i < k} e_i$ in the standard basis. -/
theorem orthBasisVec_eq_add_sum_stdBasisVec (n : ℕ) (k : Fin n) : orthBasisVec n k =
    stdBasisVec n k +
      (1 / ((n : ℝ) - (k.1 : ℝ))) • ∑ i ∈ Finset.univ.filter (· < k), stdBasisVec n i := by
  ext i
  simp only [orthBasisVec_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, stdBasisVec_apply,
    smul_eq_mul, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hik : i < k
  · simp [hik, hik.ne]
  · simp [hik]

/-- The $k$-th orthogonal basis matrix $B_k = x^k \ominus x^k \in \mathcal{A}_n$. -/
noncomputable def orthBasisMatrix (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  tensorDiff (orthBasisVec n k)

/-- Unfolded definition of `orthBasisMatrix`. -/
theorem orthBasisMatrix_def (n : ℕ) (k : Fin n) :
    orthBasisMatrix n k = tensorDiff (orthBasisVec n k) := by rfl

/-- Entrywise evaluation of `orthBasisMatrix`. -/
@[simp, grind =] theorem orthBasisMatrix_apply (n : ℕ) (k i j : Fin n) :
    orthBasisMatrix n k i j = orthBasisVec n k i - orthBasisVec n k j := by
  rw [orthBasisMatrix_def, tensorDiff_apply]

/-- Outer-product representation $B_k = x^k \otimes e - e \otimes x^k$. -/
theorem orthBasisMatrix_eq_tensorProd_sub (n : ℕ) (k : Fin n) : orthBasisMatrix n k =
    tensorProd (orthBasisVec n k) (onesVec n) - tensorProd (onesVec n) (orthBasisVec n k) := by
  ext i j; simp

/-- Every orthogonal basis matrix $B_k$ is additively consistent. -/
theorem isAddConsistentMatrix_orthBasisMatrix (n : ℕ) (k : Fin n) :
    IsAddConsistentMatrix (orthBasisMatrix n k) := by
  rw [orthBasisMatrix_def]; exact isAddConsistentMatrix_tensorDiff (orthBasisVec n k)

/-- Every orthogonal basis matrix $B_k$ belongs to `addConsistentSubmodule n`. -/
theorem orthBasisMatrix_mem_addConsistentSubmodule (n : ℕ) (k : Fin n) :
    orthBasisMatrix n k ∈ addConsistentSubmodule n :=
  mem_addConsistentSubmodule_iff.mpr (isAddConsistentMatrix_orthBasisMatrix n k)

/-- Every orthogonal basis matrix $B_k$ is skew-symmetric. -/
theorem isSkewSymmMatrix_orthBasisMatrix (n : ℕ) (k : Fin n) :
    IsSkewSymmMatrix (orthBasisMatrix n k) :=
  (isAddConsistentMatrix_orthBasisMatrix n k).isSkewSymmMatrix

/-- Expansion $B_k = A_k + \frac{1}{n - k} \sum_{i < k} A_i$ in terms of $\{A_i\}$. -/
theorem orthBasisMatrix_eq_add_sum_basisMatrix (n : ℕ) (k : Fin n) : orthBasisMatrix n k =
    basisMatrix n k +
      (1 / ((n : ℝ) - (k.1 : ℝ))) • ∑ i ∈ Finset.univ.filter (· < k), basisMatrix n i := by
  rw [orthBasisMatrix_def, ← tensorDiffLin_apply, orthBasisVec_eq_add_sum_stdBasisVec,
    map_add, map_smul, map_sum]
  simp only [tensorDiffLin_stdBasisVec]

private lemma sub_Index_pos (n : ℕ) (k : Fin n) : 0 < (n : ℝ) - (k.1 : ℝ) := by
  have hk : (k.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.2; linarith

private lemma sub_Index_ne_zero (n : ℕ) (k : Fin n) : (n : ℝ) - (k.1 : ℝ) ≠ 0 :=
  (sub_Index_pos n k).ne'

private lemma card_filter_lt (n : ℕ) (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ i < k)).card = k.1 := by
  have hEq : Finset.univ.filter (fun i : Fin n ↦ i < k) = Finset.Iio k := by ext i; simp
  rw [hEq, Fin.card_Iio]

private lemma sum_orthBasisVec (n : ℕ) (k : Fin n) :
    ∑ i : Fin n, orthBasisVec n k i = (n : ℝ) / ((n : ℝ) - (k.1 : ℝ)) := by
  have hne := sub_Index_ne_zero n k
  rw [orthBasisVec_eq_add_sum_stdBasisVec]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, sum_stdBasisVec, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ ↦ sum_stdBasisVec n i, Finset.sum_const, card_filter_lt,
    nsmul_eq_mul, mul_one]
  field_simp [hne]; ring

private lemma sum_stdBasisVec_mul_orthBasisVec_of_lt {n : ℕ} {j k : Fin n} (hjk : j < k) :
    ∑ i : Fin n, stdBasisVec n k i * orthBasisVec n j i = 0 := by
  simp only [stdBasisVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, orthBasisVec_apply, not_lt_of_gt hjk, hjk.ne']

/-- Inner product $\langle A_k, B_j \rangle_F = -\frac{2n}{n - j}$ for $j < k$. -/
theorem frobInner_basisMatrix_orthBasisMatrix_of_lt {n : ℕ} {j k : Fin n} (hjk : j < k) :
    frobInner (basisMatrix n k) (orthBasisMatrix n j) = -(2 * (n : ℝ)) / ((n : ℝ) - (j.1 : ℝ)) := by
  rw [basisMatrix_def, orthBasisMatrix_def, frobInner_tensorDiff,
    sum_stdBasisVec_mul_orthBasisVec_of_lt hjk, sum_stdBasisVec, sum_orthBasisVec]; ring

private lemma sum_orthBasisVec_mul_of_lt {n : ℕ} {j k : Fin n} (hjk : j < k) :
    ∑ i : Fin n, orthBasisVec n k i * orthBasisVec n j i =
      (n : ℝ) / (((n : ℝ) - (k.1 : ℝ)) * ((n : ℝ) - (j.1 : ℝ))) := by
  have hPoint (i : Fin n) :
      orthBasisVec n k i * orthBasisVec n j i =
        (1 / ((n : ℝ) - (k.1 : ℝ))) * orthBasisVec n j i := by
    by_cases hij : i < j
    · simp [orthBasisVec_apply, hij, hij.trans hjk]
    · by_cases heq : i = j
      · subst heq; simp [orthBasisVec_apply, hjk]
      · simp [orthBasisVec_apply, hij, heq]
  simp_rw [hPoint, ← Finset.mul_sum, sum_orthBasisVec]; rw [one_div_mul_eq_div, div_div]; ring

/-- Mutual Frobenius orthogonality $\langle B_k, B_j \rangle_F = 0$ for $k \ne j$. -/
theorem frobInner_orthBasisMatrix_of_ne {n : ℕ} {k j : Fin n} (h : k ≠ j) :
    frobInner (orthBasisMatrix n k) (orthBasisMatrix n j) = 0 := by
  have hlt_zero {a b : Fin n} (hab : a < b) :
      frobInner (orthBasisMatrix n b) (orthBasisMatrix n a) = 0 := by
    have ha := sub_Index_ne_zero n a; have hb := sub_Index_ne_zero n b
    rw [orthBasisMatrix_def, orthBasisMatrix_def, frobInner_tensorDiff,
      sum_orthBasisVec_mul_of_lt hab, sum_orthBasisVec, sum_orthBasisVec]
    field_simp [ha, hb]; ring
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have hcomm : frobInner (orthBasisMatrix n k) (orthBasisMatrix n j) =
        frobInner (orthBasisMatrix n j) (orthBasisMatrix n k) := by
          simp only [frobInner_def, mul_comm]
    rw [hcomm, hlt_zero hkj]
  · exact absurd rfl h
  · exact hlt_zero hjk

private lemma sum_orthBasisVec_sq (n : ℕ) (k : Fin n) :
    ∑ i : Fin n, orthBasisVec n k i * orthBasisVec n k i =
      ((k.1 : ℝ) + ((n : ℝ) - (k.1 : ℝ)) ^ 2) / ((n : ℝ) - (k.1 : ℝ)) ^ 2 := by
  have hne := sub_Index_ne_zero n k
  have hPoint (i : Fin n) : orthBasisVec n k i * orthBasisVec n k i = stdBasisVec n k i +
      (1 / ((n : ℝ) - (k.1 : ℝ)) ^ 2) * ∑ j ∈ Finset.univ.filter (· < k), stdBasisVec n j i := by
    simp only [orthBasisVec_apply, stdBasisVec_apply, Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte, hik.ne, zero_add, mul_one]; rw [div_mul_div_comm, one_mul, sq]
    · by_cases heq : i = k <;> simp [hik, heq]
  simp_rw [hPoint]
  rw [Finset.sum_add_distrib, sum_stdBasisVec, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ ↦ sum_stdBasisVec n j, Finset.sum_const, card_filter_lt,
    nsmul_eq_mul, mul_one]
  field_simp [hne]; ring

/-- Squared Frobenius norm $\langle B_k, B_k \rangle_F = \frac{2n(n - k - 1)}{n - k}$. -/
theorem frobInner_orthBasisMatrix_self (n : ℕ) (k : Fin n) :
    frobInner (orthBasisMatrix n k) (orthBasisMatrix n k) =
      2 * (n : ℝ) * ((n : ℝ) - (k.1 : ℝ) - 1) / ((n : ℝ) - (k.1 : ℝ)) := by
  have hne := sub_Index_ne_zero n k
  rw [orthBasisMatrix_def, frobInner_tensorDiff, sum_orthBasisVec_sq, sum_orthBasisVec]
  field_simp [hne]; ring

private lemma sum_scaled_orthBasisMatrix_eq_scaled_sum_basisMatrix (n m : ℕ) (hm : m < n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
      (1 / ((n : ℝ) - (j.1 : ℝ) - 1)) • orthBasisMatrix n j =
    (1 / ((n : ℝ) - (m : ℝ))) •
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), basisMatrix n j := by
  induction m with
  | zero => simp
  | succ m ih =>
    let km : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    have hfilter_eq : Finset.univ.filter (fun j : Fin n ↦ j.1 < m + 1) =
        insert km (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, km]; omega
    have hnot_mem : km ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < m) := by simp [km]
    have hsub1 : (n : ℝ) - (m : ℝ) ≠ 0 := sub_Index_ne_zero n km
    have hsub2 : (n : ℝ) - (m : ℝ) - 1 ≠ 0 := by
      have hlt : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hm; push_cast at hlt; linarith
    have hcoeff : (1 / ((n : ℝ) - (m : ℝ) - 1)) * (1 / ((n : ℝ) - (m : ℝ))) +
        (1 / ((n : ℝ) - (m : ℝ)) : ℝ) = 1 / ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      have hsub3 : (n : ℝ) - ((m : ℝ) + 1) ≠ 0 := by
        have heq : (n : ℝ) - ((m : ℝ) + 1) = (n : ℝ) - (m : ℝ) - 1 := by ring
        rw [heq]; exact hsub2
      field_simp [hsub1, hsub2, hsub3]; ring
    have hcoeff_km : (1 / ((n : ℝ) - (m : ℝ) - 1) : ℝ) = 1 / ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hfilter_eq, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem,
      ih (Nat.lt_of_succ_lt hm), orthBasisMatrix_eq_add_sum_basisMatrix n km]
    change (1 / ((n : ℝ) - (m : ℝ) - 1)) • (basisMatrix n km + (1 / ((n : ℝ) - (m : ℝ))) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), basisMatrix n j) +
      (1 / ((n : ℝ) - (m : ℝ))) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), basisMatrix n j = _
    rw [smul_add, smul_smul, add_assoc, ← add_smul, hcoeff, hcoeff_km, smul_add]

/-- Expansion $B_k = A_k + \sum_{j < k} \frac{1}{n - j - 1} B_j$. -/
theorem orthBasisMatrix_eq_add_sum_orthBasisMatrix (n : ℕ) (k : Fin n) : orthBasisMatrix n k =
    basisMatrix n k + ∑ j ∈ Finset.univ.filter (· < k),
      (1 / ((n : ℝ) - (j.1 : ℝ) - 1)) • orthBasisMatrix n j := by
  rw [orthBasisMatrix_eq_add_sum_basisMatrix n k]
  congr 1; exact (sum_scaled_orthBasisMatrix_eq_scaled_sum_basisMatrix n k.1 k.2).symm

/-- Closed-form orthogonal matrices satisfy the Gram–Schmidt recurrence
$B_k = A_k - \sum_{j < k} \frac{\langle A_k, B_j \rangle_F}{\langle B_j, B_j \rangle_F} B_j$. -/
theorem orthBasisMatrix_eq_gramSchmidt (n : ℕ) (k : Fin n) : orthBasisMatrix n k =
    basisMatrix n k - ∑ j ∈ Finset.univ.filter (· < k),
      (frobInner (basisMatrix n k) (orthBasisMatrix n j) /
        frobInner (orthBasisMatrix n j) (orthBasisMatrix n j)) • orthBasisMatrix n j := by
  rw [orthBasisMatrix_eq_add_sum_orthBasisMatrix n k, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := (Finset.mem_filter.mp hj).2
  rw [frobInner_basisMatrix_orthBasisMatrix_of_lt hjk, frobInner_orthBasisMatrix_self, ← neg_smul]
  congr 1
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.2).ne'
  have hj1 : (n : ℝ) - (j.1 : ℝ) ≠ 0 := sub_Index_ne_zero n j
  have hj2 : (n : ℝ) - (j.1 : ℝ) - 1 ≠ 0 := by
    have hlt : ((j.1 + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_le_of_lt hjk k.2)
    push_cast at hlt; linarith
  field_simp [hn, hj1, hj2]

/-- Identification of the Gram–Schmidt sequence with the closed-form basis:
`gramSchmidtBasisMatrix (m + 1) k.1 = orthBasisMatrix (m + 1) k.castSucc`. -/
theorem gramSchmidtBasisMatrix_eq_orthBasisMatrix (m : ℕ) (k : Fin m) :
    gramSchmidtBasisMatrix (m + 1) k.1 = orthBasisMatrix (m + 1) k.castSucc := by
  have hstrong : ∀ idx : ℕ, ∀ hidx : idx < m,
      gramSchmidtBasisMatrix (m + 1) idx =
        orthBasisMatrix (m + 1) ⟨idx, Nat.lt_succ_of_lt hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      let k' : Fin (m + 1) := ⟨idx, Nat.lt_succ_of_lt hidx⟩
      rw [gramSchmidtBasisMatrix_def (m + 1) idx, orthBasisMatrix_eq_gramSchmidt (m + 1) k']
      simp only [Nat.lt_succ_of_lt hidx, ↓reduceDIte]; congr 1
      refine Finset.sum_bij (fun (i : ℕ) (hi : i ∈ Finset.range idx) ↦
          (⟨i, Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_of_lt hidx)⟩ : Fin (m + 1)))
        ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, k']
        exact Finset.mem_range.mp hi
      · intro i₁ _ i₂ _ heq; exact congr_arg Fin.val heq
      · intro j hj
        have hj' : j.1 < idx := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, k'] using hj
        exact ⟨j.1, Finset.mem_range.mpr hj', Fin.ext rfl⟩
      · intro i hi
        have hi_lt : i < idx := Finset.mem_range.mp hi; have hi_m : i < m := Nat.lt_trans hi_lt hidx
        simp [Nat.lt_succ_of_lt hi_m, ih i hi_lt hi_m, k']
  exact hstrong k.1 k.2

/-! ### Section 3: Solution to Problem 1.1 and Orthogonal Basis of $\mathcal{A}_{m+1}$ -/

/-- Prefix-span equality $\mathrm{span}\{B_0, \dots, B_k\} = \mathrm{span}\{A_0, \dots, A_k\}$. -/
theorem span_orthBasisMatrix_prefix_eq (n : ℕ) (k : Fin n) :
    Submodule.span ℝ (orthBasisMatrix n '' {i : Fin n | i ≤ k}) =
      Submodule.span ℝ (basisMatrix n '' {i : Fin n | i ≤ k}) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; rw [Set.mem_ofPred_eq] at hj
    rw [orthBasisMatrix_eq_add_sum_basisMatrix n j]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_))
    exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2.le.trans hj, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; rw [Set.mem_ofPred_eq] at hj
    have hA : basisMatrix n j = orthBasisMatrix n j - ∑ i ∈ Finset.univ.filter (· < j),
        (1 / ((n : ℝ) - (i.1 : ℝ) - 1)) • orthBasisMatrix n i := by
      rw [orthBasisMatrix_eq_add_sum_orthBasisMatrix n j, add_sub_cancel_right]
    rw [hA]; refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2.le.trans hj, rfl⟩

private lemma frobInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (∑ k ∈ s, f k) Y = ∑ k ∈ s, frobInner (f k) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_smul_left {n : ℕ} (c : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • X) Y = c * frobInner X Y := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma frobInner_sub_left {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (X - Y) Z = frobInner X Z - frobInner Y Z := by
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma frobInner_orthBasisMatrix_self_pos (m : ℕ) (k : Fin m) :
    0 < frobInner (orthBasisMatrix (m + 1) k.castSucc) (orthBasisMatrix (m + 1) k.castSucc) := by
  rw [frobInner_orthBasisMatrix_self]
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hk_lt : (k.1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.2
  have hnum : 0 < 2 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - (k.1 : ℝ) - 1) := by
    have hdiff : 0 < ((m + 1 : ℕ) : ℝ) - (k.1 : ℝ) - 1 := by push_cast; linarith
    positivity
  exact div_pos hnum (sub_Index_pos (m + 1) k.castSucc)

/-- Linear independence of $\{B_1, \dots, B_m\} \subset \mathcal{A}_{m+1}$ over $\mathbb{R}$. -/
theorem linearIndependent_orthBasisMatrix (m : ℕ) :
    LinearIndependent ℝ (fun k : Fin m ↦ orthBasisMatrix (m + 1) k.castSucc) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hinner : frobInner (∑ k : Fin m, g k • orthBasisMatrix (m + 1) k.castSucc)
      (orthBasisMatrix (m + 1) i.castSucc) = 0 := by rw [hg]; simp [frobInner_def]
  rw [frobInner_sum_left] at hinner
  have hterm (k : Fin m) :
      frobInner (g k • orthBasisMatrix (m + 1) k.castSucc) (orthBasisMatrix (m + 1) i.castSucc) =
        if k = i then
          g i * frobInner (orthBasisMatrix (m + 1) i.castSucc) (orthBasisMatrix (m + 1) i.castSucc)
        else 0 := by
    rw [frobInner_smul_left]; by_cases hki : k = i
    · subst hki; simp
    · simp [hki, frobInner_orthBasisMatrix_of_ne (Fin.castSucc_inj.not.mpr hki)]
  simp_rw [hterm] at hinner; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right (frobInner_orthBasisMatrix_self_pos m i).ne'

/-- Spanning property $\mathrm{span}\{B_1, \dots, B_m\} = \mathcal{A}_{m+1}$. -/
theorem span_orthBasisMatrix_eq_addConsistentSubmodule (m : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin m ↦ orthBasisMatrix (m + 1) k.castSucc) =
      addConsistentSubmodule (m + 1) := by
  rw [← span_basisMatrix_eq_addConsistentSubmodule m]; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    rw [orthBasisMatrix_eq_add_sum_basisMatrix (m + 1) k.castSucc]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_))
    let i' : Fin m := ⟨i.1, Nat.lt_trans (Finset.mem_filter.mp hi).2 k.2⟩
    have hi_eq : i'.castSucc = i := Fin.ext rfl
    rw [← hi_eq]; exact Submodule.subset_span ⟨i', rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    have hA : basisMatrix (m + 1) k.castSucc = orthBasisMatrix (m + 1) k.castSucc -
        ∑ i ∈ Finset.univ.filter (· < k.castSucc),
          (1 / (((m + 1 : ℕ) : ℝ) - (i.1 : ℝ) - 1)) • orthBasisMatrix (m + 1) i := by
      rw [orthBasisMatrix_eq_add_sum_orthBasisMatrix (m + 1) k.castSucc, add_sub_cancel_right]
    rw [hA]; refine Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_)
    let i' : Fin m := ⟨i.1, Nat.lt_trans (Finset.mem_filter.mp hi).2 k.2⟩
    have hi_eq : i'.castSucc = i := Fin.ext rfl
    rw [← hi_eq]; exact Submodule.subset_span ⟨i', rfl⟩

/-- The orthogonal basis $\{B_1, \dots, B_m\}$ of $\mathcal{A}_{m+1}$. -/
noncomputable def orthAddConsistentBasis (m : ℕ) :
    Module.Basis (Fin m) ℝ (addConsistentSubmodule (m + 1)) :=
  Module.Basis.mk
    (v := fun k : Fin m ↦
      ⟨orthBasisMatrix (m + 1) k.castSucc,
        orthBasisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc⟩)
    (LinearIndependent.of_comp (addConsistentSubmodule (m + 1)).subtype
      (linearIndependent_orthBasisMatrix m))
    (by
      rintro ⟨A, hA⟩ _
      have hA_mem :
          A ∈ Submodule.span ℝ (Set.range fun k : Fin m ↦ orthBasisMatrix (m + 1) k.castSucc) := by
        rw [span_orthBasisMatrix_eq_addConsistentSubmodule m]; exact hA
      have hmap : Submodule.map (addConsistentSubmodule (m + 1)).subtype
          (Submodule.span ℝ (Set.range fun k : Fin m ↦
            (⟨orthBasisMatrix (m + 1) k.castSucc,
              orthBasisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc⟩ :
              addConsistentSubmodule (m + 1)))) =
          Submodule.span ℝ (Set.range fun k : Fin m ↦ orthBasisMatrix (m + 1) k.castSucc) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap] at hA_mem; rcases hA_mem with ⟨x, hx, hval⟩
      exact (Subtype.ext hval : x = ⟨A, hA⟩) ▸ hx)

/-- Coercion of the $k$-th element of `orthAddConsistentBasis m` to the ambient matrix space. -/
@[simp, grind =] theorem coe_orthAddConsistentBasis (m : ℕ) (k : Fin m) :
    (orthAddConsistentBasis m k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      orthBasisMatrix (m + 1) k.castSucc := by simp [orthAddConsistentBasis]

/-- Complete solution to Problem 1.1 on $\mathcal{A}_{m+1}$ ($n = m + 1$). -/
theorem problem_1_1_solution (m : ℕ) :
    (∀ k : Fin m, orthBasisMatrix (m + 1) k.castSucc ∈ addConsistentSubmodule (m + 1)) ∧
      (∀ j k : Fin m, j ≠ k → frobInner (orthBasisMatrix (m + 1) j.castSucc)
        (orthBasisMatrix (m + 1) k.castSucc) = 0) ∧
      (∀ k : Fin m,
        Submodule.span ℝ (orthBasisMatrix (m + 1) '' {i : Fin (m + 1) | i ≤ k.castSucc}) =
          Submodule.span ℝ (basisMatrix (m + 1) '' {i : Fin (m + 1) | i ≤ k.castSucc})) ∧
      LinearIndependent ℝ (fun k : Fin m ↦ orthBasisMatrix (m + 1) k.castSucc) ∧
      Submodule.span ℝ (Set.range fun k : Fin m ↦ orthBasisMatrix (m + 1) k.castSucc) =
        addConsistentSubmodule (m + 1) ∧
      (∀ k : Fin m,
        orthBasisMatrix (m + 1) k.castSucc = tensorDiff (orthBasisVec (m + 1) k.castSucc)) :=
  ⟨fun k ↦ orthBasisMatrix_mem_addConsistentSubmodule (m + 1) k.castSucc,
    fun _ _ hjk ↦ frobInner_orthBasisMatrix_of_ne (Fin.castSucc_inj.not.mpr hjk),
    fun k ↦ span_orthBasisMatrix_prefix_eq (m + 1) k.castSucc,
    linearIndependent_orthBasisMatrix m, span_orthBasisMatrix_eq_addConsistentSubmodule m,
    fun k ↦ orthBasisMatrix_def (m + 1) k.castSucc⟩

/-! ### Section 4: Orthogonal Projection Formula (Corollary 6.4) -/

/-- Orthogonal expansion $\mathcal{P}_{\mathcal{A}} S = \sum_{k=1}^m
\frac{\langle S, B_k \rangle_F}{\langle B_k, B_k \rangle_F} B_k$ for $S \in \mathcal{S}_{m+1}$. -/
theorem unweightedAddConsistentProj_eq_sum_orthBasisMatrix {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : IsSkewSymmMatrix S) :
    unweightedAddConsistentProj S = ∑ k : Fin m,
      (frobInner S (orthBasisMatrix (m + 1) k.castSucc) /
        frobInner (orthBasisMatrix (m + 1) k.castSucc) (orthBasisMatrix (m + 1) k.castSucc)) •
        orthBasisMatrix (m + 1) k.castSucc := by
  let B := orthAddConsistentBasis m
  let P_sub : addConsistentSubmodule (m + 1) :=
    ⟨unweightedAddConsistentProj S, mem_addConsistentSubmodule_iff.mpr
      (unweightedAddConsistentProj_def S ▸
        isAddConsistentMatrix_addConsistentProj (onesVec (m + 1)) S)⟩
  have hP_sum : unweightedAddConsistentProj S =
      ∑ k : Fin m, (B.repr P_sub k) • orthBasisMatrix (m + 1) k.castSucc := by
    have hrepr := congr_arg (addConsistentSubmodule (m + 1)).subtype (B.sum_repr P_sub).symm
    rw [map_sum] at hrepr
    simpa only [P_sub, B, Submodule.coe_subtype, SetLike.val_smul,
      coe_orthAddConsistentBasis] using hrepr
  have hcoeff (j : Fin m) : B.repr P_sub j =
      frobInner S (orthBasisMatrix (m + 1) j.castSucc) /
        frobInner (orthBasisMatrix (m + 1) j.castSucc) (orthBasisMatrix (m + 1) j.castSucc) := by
    have horth :
        frobInner (S - unweightedAddConsistentProj S) (orthBasisMatrix (m + 1) j.castSucc) = 0 := by
      rw [← weightedFrobInner_onesVec, unweightedAddConsistentProj_def, orthBasisMatrix_def]
      exact weightedFrobInner_sub_addConsistentProj_tensorDiff_eq_zero
        (isPosVec_onesVec (m + 1)) hS (orthBasisVec (m + 1) j.castSucc)
    have hPS : frobInner (unweightedAddConsistentProj S) (orthBasisMatrix (m + 1) j.castSucc) =
        frobInner S (orthBasisMatrix (m + 1) j.castSucc) := by
      rw [frobInner_sub_left] at horth; linarith
    rw [hP_sum, frobInner_sum_left] at hPS
    have hterm (k : Fin m) :
        frobInner ((B.repr P_sub k) • orthBasisMatrix (m + 1) k.castSucc)
          (orthBasisMatrix (m + 1) j.castSucc) = if k = j then B.repr P_sub j *
            frobInner (orthBasisMatrix (m + 1) j.castSucc) (orthBasisMatrix (m + 1) j.castSucc)
          else 0 := by
      rw [frobInner_smul_left]; by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, frobInner_orthBasisMatrix_of_ne (Fin.castSucc_inj.not.mpr hkj)]
    simp_rw [hterm] at hPS; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hPS
    exact eq_div_of_mul_eq (frobInner_orthBasisMatrix_self_pos m j).ne' hPS
  rw [hP_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]

/-- Closed-form orthogonal projection expansion
$\mathcal{P}_{\mathcal{A}} S = \frac{1}{2(m+1)} \sum_{k=0}^{m-1}
\frac{(m + 1 - k)\langle S, B_k \rangle_F}{m - k} B_k$ for $S \in \mathcal{S}_{m+1}$. -/
theorem unweightedAddConsistentProj_eq_explicit_sum_orthBasisMatrix {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : IsSkewSymmMatrix S) :
    unweightedAddConsistentProj S = (1 / (2 * ((m : ℝ) + 1))) • ∑ k : Fin m,
      ((((m : ℝ) + 1 - (k.1 : ℝ)) * frobInner S (orthBasisMatrix (m + 1) k.castSucc)) /
        ((m : ℝ) - (k.1 : ℝ))) • orthBasisMatrix (m + 1) k.castSucc := by
  rw [unweightedAddConsistentProj_eq_sum_orthBasisMatrix hS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, frobInner_orthBasisMatrix_self]; congr 1
  simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hk_lt : (k.1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.2
  have hsub1 : (m : ℝ) + 1 - (k.1 : ℝ) ≠ 0 := by linarith
  have hsub2 : (m : ℝ) - (k.1 : ℝ) ≠ 0 := by linarith
  have hsub3 : (m : ℝ) + 1 - (k.1 : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hm1, hsub1, hsub2, hsub3]; ring

/-! ### Section 5: Examples 5.1 ($n = 3$) and 6.1 ($n = 4$) and Errata Counterexamples -/

private lemma frobInner_skewSymm_three {S B : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : IsSkewSymmMatrix S) (hB : IsSkewSymmMatrix B) :
    frobInner S B = 2 * (S 0 1 * B 0 1 + S 0 2 * B 0 2 + S 1 2 * B 1 2) := by
  have hS' := isSkewSymmMatrix_iff.mp hS; have hB' := isSkewSymmMatrix_iff.mp hB
  simp only [frobInner_def, Fin.sum_univ_three, hS.diag_eq_zero 0, hS.diag_eq_zero 1,
    hS.diag_eq_zero 2, hS' 1 0, hS' 2 0, hS' 2 1, hB' 1 0, hB' 2 0, hB' 2 1]; ring

private lemma frobInner_skewSymm_four {S B : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : IsSkewSymmMatrix S) (hB : IsSkewSymmMatrix B) :
    frobInner S B = 2 * (S 0 1 * B 0 1 + S 0 2 * B 0 2 + S 0 3 * B 0 3 +
      S 1 2 * B 1 2 + S 1 3 * B 1 3 + S 2 3 * B 2 3) := by
  have hS' := isSkewSymmMatrix_iff.mp hS; have hB' := isSkewSymmMatrix_iff.mp hB
  simp only [frobInner_def, Fin.sum_univ_four, hS.diag_eq_zero 0, hS.diag_eq_zero 1,
    hS.diag_eq_zero 2, hS.diag_eq_zero 3, hS' 1 0, hS' 2 0, hS' 3 0, hS' 2 1, hS' 3 1, hS' 3 2,
    hB' 1 0, hB' 2 0, hB' 3 0, hB' 2 1, hB' 3 1, hB' 3 2]; ring

/-- Explicit entry verification for $B_1 \in \mathcal{A}_3$ in Example 5.1. -/
theorem example_5_1_orthBasisMatrix_zero :
    orthBasisMatrix 3 0 = !![(0 : ℝ), 1, 1; -1, 0, 0; -1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [orthBasisMatrix_apply, orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- Explicit entry verification for $B_2 \in \mathcal{A}_3$ in Example 5.1. -/
theorem example_5_1_orthBasisMatrix_one :
    orthBasisMatrix 3 1 = !![(0 : ℝ), -(1 / 2), 1 / 2; 1 / 2, 0, 1; -(1 / 2), -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [orthBasisMatrix_apply, orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- First orthogonal projection coefficient $\frac{s_{12} + s_{13}}{2}$ in Example 5.1. -/
theorem example_5_1_b1_coeff {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : IsSkewSymmMatrix S) :
    frobInner S (orthBasisMatrix 3 0) / frobInner (orthBasisMatrix 3 0) (orthBasisMatrix 3 0) =
      (S 0 1 + S 0 2) / 2 := by
  rw [frobInner_skewSymm_three hS (isSkewSymmMatrix_orthBasisMatrix 3 0),
    frobInner_orthBasisMatrix_self, example_5_1_orthBasisMatrix_zero]; norm_num; ring

/-- Second orthogonal projection coefficient $\frac{-s_{12} + s_{13} + 2 s_{23}}{3}$ in
Example 5.1. -/
theorem example_5_1_b2_coeff {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : IsSkewSymmMatrix S) :
    frobInner S (orthBasisMatrix 3 1) / frobInner (orthBasisMatrix 3 1) (orthBasisMatrix 3 1) =
      (-S 0 1 + S 0 2 + 2 * S 1 2) / 3 := by
  rw [frobInner_skewSymm_three hS (isSkewSymmMatrix_orthBasisMatrix 3 1),
    frobInner_orthBasisMatrix_self, example_5_1_orthBasisMatrix_one]; norm_num; ring

/-- Explicit orthogonal projection formula $\mathcal{P}_{\mathcal{A}} S$ for $S \in \mathcal{S}_3$
in Example 5.1. -/
theorem example_5_1_proj_eq {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : IsSkewSymmMatrix S) :
    unweightedAddConsistentProj S = ((S 0 1 + S 0 2) / 2) • orthBasisMatrix 3 0 +
      ((-S 0 1 + S 0 2 + 2 * S 1 2) / 3) • orthBasisMatrix 3 1 := by
  rw [unweightedAddConsistentProj_eq_sum_orthBasisMatrix hS, Fin.sum_univ_two,
    Fin.castSucc_zero, Fin.castSucc_one, example_5_1_b1_coeff hS, example_5_1_b2_coeff hS]

/-- Explicit coordinate verification for $x^1 = (1, 0, 0, 0)^T$ in Example 6.1. -/
theorem example_6_1_orthBasisVec_zero : orthBasisVec 4 0 = ![(1 : ℝ), 0, 0, 0] := by
  ext i; fin_cases i <;> norm_num [orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- Explicit coordinate verification for $x^2 = (1/3, 1, 0, 0)^T$ in Example 6.1. -/
theorem example_6_1_orthBasisVec_one : orthBasisVec 4 1 = ![(1 / 3 : ℝ), 1, 0, 0] := by
  ext i; fin_cases i <;> norm_num [orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- Explicit coordinate verification for $x^3 = (1/2, 1/2, 1, 0)^T$ in Example 6.1. -/
theorem example_6_1_orthBasisVec_two : orthBasisVec 4 2 = ![(1 / 2 : ℝ), 1 / 2, 1, 0] := by
  ext i; fin_cases i <;> norm_num [orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- Explicit entry verification for $B_1 \in \mathcal{A}_4$ in Example 6.1. -/
theorem example_6_1_orthBasisMatrix_zero :
    orthBasisMatrix 4 0 = !![(0 : ℝ), 1, 1, 1; -1, 0, 0, 0; -1, 0, 0, 0; -1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [orthBasisMatrix_apply, orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- Explicit entry verification for $B_2 \in \mathcal{A}_4$ in Example 6.1. -/
theorem example_6_1_orthBasisMatrix_one :
    orthBasisMatrix 4 1 = !![(0 : ℝ), -(2 / 3), 1 / 3, 1 / 3; 2 / 3, 0, 1, 1;
      -(1 / 3), -1, 0, 0; -(1 / 3), -1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [orthBasisMatrix_apply, orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- Explicit entry verification for $B_3 \in \mathcal{A}_4$ in Example 6.1. -/
theorem example_6_1_orthBasisMatrix_two :
    orthBasisMatrix 4 2 = !![(0 : ℝ), 0, -(1 / 2), 1 / 2; 0, 0, -(1 / 2), 1 / 2;
      1 / 2, 1 / 2, 0, 1; -(1 / 2), -(1 / 2), -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [orthBasisMatrix_apply, orthBasisVec_apply, Fin.ext_iff, Fin.lt_def]

/-- First orthogonal projection coefficient $\frac{s_{12} + s_{13} + s_{14}}{3}$ in Example 6.1. -/
theorem example_6_1_b1_coeff {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : IsSkewSymmMatrix S) :
    frobInner S (orthBasisMatrix 4 0) / frobInner (orthBasisMatrix 4 0) (orthBasisMatrix 4 0) =
      (S 0 1 + S 0 2 + S 0 3) / 3 := by
  rw [frobInner_skewSymm_four hS (isSkewSymmMatrix_orthBasisMatrix 4 0),
    frobInner_orthBasisMatrix_self, example_6_1_orthBasisMatrix_zero]; norm_num; ring

/-- Second orthogonal projection coefficient
$\frac{-2 s_{12} + s_{13} + s_{14} + 3 s_{23} + 3 s_{24}}{8}$ in Example 6.1. -/
theorem example_6_1_b2_coeff {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : IsSkewSymmMatrix S) :
    frobInner S (orthBasisMatrix 4 1) / frobInner (orthBasisMatrix 4 1) (orthBasisMatrix 4 1) =
      (-2 * S 0 1 + S 0 2 + S 0 3 + 3 * S 1 2 + 3 * S 1 3) / 8 := by
  rw [frobInner_skewSymm_four hS (isSkewSymmMatrix_orthBasisMatrix 4 1),
    frobInner_orthBasisMatrix_self, example_6_1_orthBasisMatrix_one]; norm_num; ring

/-- Third orthogonal projection coefficient
$\frac{-s_{13} + s_{14} - s_{23} + s_{24} + 2 s_{34}}{4}$ in Example 6.1. -/
theorem example_6_1_b3_coeff {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : IsSkewSymmMatrix S) :
    frobInner S (orthBasisMatrix 4 2) / frobInner (orthBasisMatrix 4 2) (orthBasisMatrix 4 2) =
      (-S 0 2 + S 0 3 - S 1 2 + S 1 3 + 2 * S 2 3) / 4 := by
  rw [frobInner_skewSymm_four hS (isSkewSymmMatrix_orthBasisMatrix 4 2),
    frobInner_orthBasisMatrix_self, example_6_1_orthBasisMatrix_two]; norm_num; ring

/-- Explicit orthogonal projection formula $\mathcal{P}_{\mathcal{A}} S$ for $S \in \mathcal{S}_4$
in Example 6.1. -/
theorem example_6_1_proj_eq {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : IsSkewSymmMatrix S) :
    unweightedAddConsistentProj S = ((S 0 1 + S 0 2 + S 0 3) / 3) • orthBasisMatrix 4 0 +
      ((-2 * S 0 1 + S 0 2 + S 0 3 + 3 * S 1 2 + 3 * S 1 3) / 8) • orthBasisMatrix 4 1 +
      ((-S 0 2 + S 0 3 - S 1 2 + S 1 3 + 2 * S 2 3) / 4) • orthBasisMatrix 4 2 := by
  rw [unweightedAddConsistentProj_eq_sum_orthBasisMatrix hS, Fin.sum_univ_three,
    Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl,
    example_6_1_b1_coeff hS, example_6_1_b2_coeff hS, example_6_1_b3_coeff hS, add_assoc]

/-- Counterexample on $n = 4$ with $S = B_2$: the true $B_2$ coefficient is $1$, whereas the
Example 6.1 display with denominator $4$ evaluates to $2 \ne 1$. -/
theorem errata_ex_6_1_b2_coeff_counterexample :
    ∃ S : Matrix (Fin 4) (Fin 4) ℝ, IsSkewSymmMatrix S ∧
      frobInner S (orthBasisMatrix 4 1) /
        frobInner (orthBasisMatrix 4 1) (orthBasisMatrix 4 1) = 1 ∧
      (-2 * S 0 1 + S 0 2 + S 0 3 + 3 * S 1 2 + 3 * S 1 3) / 4 = 2 ∧
      frobInner S (orthBasisMatrix 4 1) / frobInner (orthBasisMatrix 4 1) (orthBasisMatrix 4 1) ≠
        (-2 * S 0 1 + S 0 2 + S 0 3 + 3 * S 1 2 + 3 * S 1 3) / 4 := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := orthBasisMatrix 4 1
  have hS : IsSkewSymmMatrix S := isSkewSymmMatrix_orthBasisMatrix 4 1
  have h1 : frobInner S (orthBasisMatrix 4 1) /
      frobInner (orthBasisMatrix 4 1) (orthBasisMatrix 4 1) = 1 := by
    rw [example_6_1_b2_coeff hS]; norm_num [S, example_6_1_orthBasisMatrix_one]
  have h2 : (-2 * S 0 1 + S 0 2 + S 0 3 + 3 * S 1 2 + 3 * S 1 3) / 4 = 2 := by
    norm_num [S, example_6_1_orthBasisMatrix_one]
  exact ⟨S, hS, h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample on $n = 4$ with $S = B_3$: the true $B_3$ coefficient is $1$, whereas the
Example 6.1 display $(-s_{12} + s_{13} - s_{23} + 3 s_{24}) / 2$ evaluates to
$\frac{3}{4} \ne 1$. -/
theorem errata_ex_6_1_b3_coeff_counterexample :
    ∃ S : Matrix (Fin 4) (Fin 4) ℝ, IsSkewSymmMatrix S ∧
      frobInner S (orthBasisMatrix 4 2) /
        frobInner (orthBasisMatrix 4 2) (orthBasisMatrix 4 2) = 1 ∧
      (-S 0 1 + S 0 2 - S 1 2 + 3 * S 1 3) / 2 = 3 / 4 ∧
      frobInner S (orthBasisMatrix 4 2) / frobInner (orthBasisMatrix 4 2) (orthBasisMatrix 4 2) ≠
        (-S 0 1 + S 0 2 - S 1 2 + 3 * S 1 3) / 2 := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := orthBasisMatrix 4 2
  have hS : IsSkewSymmMatrix S := isSkewSymmMatrix_orthBasisMatrix 4 2
  have h1 : frobInner S (orthBasisMatrix 4 2) /
      frobInner (orthBasisMatrix 4 2) (orthBasisMatrix 4 2) = 1 := by
    rw [example_6_1_b3_coeff hS]; norm_num [S, example_6_1_orthBasisMatrix_two]
  have h2 : (-S 0 1 + S 0 2 - S 1 2 + 3 * S 1 3) / 2 = 3 / 4 := by
    norm_num [S, example_6_1_orthBasisMatrix_two]
  exact ⟨S, hS, h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### Section 6: Orthogonal Windowing of PC Matrices (Theorem 7.3) and Non-Vacuity -/

/-- The inner power $[M, B] = \prod_{i,j=1}^n (m_{ij})^{b_{ij}}$ of two $n \times n$ matrices. -/
noncomputable def innerPower {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, (M i j) ^ (B i j)

/-- Unfolded definition of `innerPower`. -/
theorem innerPower_def {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) :
    innerPower M B = ∏ i : Fin n, ∏ j : Fin n, (M i j) ^ (B i j) := by rfl

/-- Positivity of $[M, B]$ when $M > 0$. -/
theorem innerPower_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M)
    (B : Matrix (Fin n) (Fin n) ℝ) : 0 < innerPower M B :=
  have hM' := isPosMatrix_iff.mp hM
  Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hM' i j) (B i j)

/-- Logarithm identity $\ln [M, B] = \langle \ln M, B \rangle_F$ for $M > 0$. -/
theorem log_innerPower_eq_frobInner {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPosMatrix M)
    (B : Matrix (Fin n) (Fin n) ℝ) : Real.log (innerPower M B) = frobInner (matrixLog M) B := by
  have hM' := isPosMatrix_iff.mp hM
  rw [innerPower_def, frobInner_def,
    Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hM' i j) (B i j)).ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (hM' i j) (B i j)).ne']
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_rpow (hM' i j), matrixLog_apply, mul_comm]

/-- Entrywise scalar-to-matrix power $s^B = [s^{b_{ij}}]$. -/
noncomputable def matrixRpow {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ s ^ (B i j)

/-- Unfolded definition of `matrixRpow`. -/
theorem matrixRpow_def {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    matrixRpow s B = Matrix.of fun i j ↦ s ^ (B i j) := by rfl

/-- Entrywise evaluation of `matrixRpow`. -/
@[simp, grind =] theorem matrixRpow_apply {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : matrixRpow s B i j = s ^ (B i j) := by rfl

/-- Finite Hadamard (entrywise) product $\prod_{k \in s} f(k)$ of $n \times n$ real matrices. -/
def hadamardProd {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∏ k ∈ s, f k i j

/-- Unfolded definition of `hadamardProd`. -/
theorem hadamardProd_def {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    hadamardProd s f = Matrix.of fun i j ↦ ∏ k ∈ s, f k i j := by rfl

/-- Entrywise evaluation of `hadamardProd`. -/
@[simp, grind =] theorem hadamardProd_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hadamardProd s f i j = ∏ k ∈ s, f k i j := by rfl

/-- Orthogonal windowing decomposition $\mathcal{P}_{\mathcal{C}} M = \prod_{k=0}^{m-1}
[M, B_k]^{\frac{m + 1 - k}{2(m + 1)(m - k)} B_k}$ for any PC matrix $M \in \mathcal{M}_{m+1}$. -/
theorem unweightedPcProj_eq_hadamardProd_innerPower {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : IsPCMatrix M) :
    unweightedPcProj M = hadamardProd Finset.univ fun k : Fin m ↦
      matrixRpow (innerPower M (orthBasisMatrix (m + 1) k.castSucc))
        ((((m : ℝ) + 1 - (k.1 : ℝ)) / (2 * ((m : ℝ) + 1) * ((m : ℝ) - (k.1 : ℝ)))) •
          orthBasisMatrix (m + 1) k.castSucc) := by
  have hPos : IsPosMatrix M := hM.isPosMatrix
  have hSkew : IsSkewSymmMatrix (matrixLog M) := (isSkewSymmMatrix_matrixLog_iff hPos).mpr hM
  rw [unweightedPcProj_def, pcProj_eq_matrixExp_addConsistentProj_matrixLog (onesVec (m + 1)) hPos,
    ← unweightedAddConsistentProj_def,
    unweightedAddConsistentProj_eq_explicit_sum_orthBasisMatrix hSkew]
  ext i j
  simp only [matrixExp_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
    Real.exp_sum, hadamardProd_apply, matrixRpow_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_def_of_pos (innerPower_pos hPos _), log_innerPower_eq_frobInner hPos]
  congr 1; simp only [div_mul_eq_div_div]; ring

/-- Non-vacuity witness theorem in dimension $n = 4$: exhibits concrete non-degenerate matrices
for `IsSkewSymmMatrix` (non-zero and not additively consistent), `IsAddConsistentMatrix`
(non-zero orthogonal basis element $B_2$), and `IsPCMatrix` (positive reciprocal and not
multiplicatively consistent). -/
theorem orthogonalBasis_nonvacuous_witnesses :
    ∃ (S A M : Matrix (Fin 4) (Fin 4) ℝ),
      IsSkewSymmMatrix S ∧ S ≠ 0 ∧ ¬IsAddConsistentMatrix S ∧
      IsAddConsistentMatrix A ∧ A ≠ 0 ∧ IsPCMatrix M ∧ ¬IsConsistentMatrix M := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := !![(0 : ℝ), 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  let A : Matrix (Fin 4) (Fin 4) ℝ := orthBasisMatrix 4 1
  let M : Matrix (Fin 4) (Fin 4) ℝ := matrixExp S
  have hS : IsSkewSymmMatrix S := by
    rw [isSkewSymmMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> norm_num [S]
  have hS_ne : S ≠ 0 := by intro h0; have h := congr_fun (congr_fun h0 0) 1; norm_num [S] at h
  have hS_not_add : ¬IsAddConsistentMatrix S := by
    intro hadd; have h := (isAddConsistentMatrix_iff.mp hadd).2 0 1 2; norm_num [S] at h
  have hA_ne : A ≠ 0 := by
    intro h0; have h := congr_fun (congr_fun h0 0) 1
    norm_num [A, example_6_1_orthBasisMatrix_one] at h
  have hM_not_cons : ¬IsConsistentMatrix M := by
    intro hcons
    have hlog := (isAddConsistentMatrix_matrixLog_iff hcons.isPosMatrix).mpr hcons
    rw [matrixLog_matrixExp S] at hlog; exact hS_not_add hlog
  exact ⟨S, A, M, hS, hS_ne, hS_not_add, isAddConsistentMatrix_orthBasisMatrix 4 1, hA_ne,
    isPCMatrix_matrixExp_iff.mpr hS, hM_not_cons⟩

end Papers.arxiv_2608_25923
