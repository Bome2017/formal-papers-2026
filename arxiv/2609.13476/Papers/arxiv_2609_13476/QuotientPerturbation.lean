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

public import Papers.arxiv_2609_13476.ChainConstruction
public import Papers.arxiv_2609_13476.PathSpectralSigns
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Scaled Quotient Matrices, Uniform Perturbation Bounds, and Weyl Eigenvalue Limits

This module formalizes the scaled quotient matrix setup and uniform Weyl spectral convergence from
Section 2 of Koyar Afrasyab, *"Edge-addition monotonicity of positive $p$-energy fails for every
$p \ge 1$"* (`arXiv:2609.13476`).

## Main declarations

- **Scaled and padded quotient matrices**:
  `Papers.arxiv_2609_13476.scaledCoreMatrix`,
  `Papers.arxiv_2609_13476.scaledQuotientMatrix`,
  `Papers.arxiv_2609_13476.unperturbedScaledMatrix`,
  `Papers.arxiv_2609_13476.limitPaddedMatrix`.
- **Uniform perturbation bounds**:
  `Papers.arxiv_2609_13476.l2_opNorm_scaledQuotientMatrix_sub_unperturbedScaledMatrix_le_sqrt`,
  `Papers.arxiv_2609_13476.l2_opNorm_scaledQuotientMatrix_sub_unperturbedScaledMatrix_le`,
  `Papers.arxiv_2609_13476.tendsto_l2_opNorm_unperturbedScaledMatrix_sub_limitPaddedMatrix`.
- **Sorted limit eigenvalues and uniform Weyl convergence**:
  `Papers.arxiv_2609_13476.limitPosCount`,
  `Papers.arxiv_2609_13476.limitPosCount_le`,
  `Papers.arxiv_2609_13476.limitQuotientEigenvalue_pos_iff`,
  `Papers.arxiv_2609_13476.eigenvalues₀_limitPaddedMatrix_eq`,
  `Papers.arxiv_2609_13476.eigenvalues₀_limitPaddedMatrix_pos`,
  `Papers.arxiv_2609_13476.eigenvalues₀_limitPaddedMatrix_zero`,
  `Papers.arxiv_2609_13476.eigenvalues₀_limitPaddedMatrix_neg`,
  `Papers.arxiv_2609_13476.tendsto_uniform_eigenvalues₀_scaledQuotientMatrix`.

## Source correspondence

Corresponds to `arXiv:2609.13476` (`main.tex`, Section 2, lines 121–152):
- Scaled quotient and padded matrices $Q_n, \widetilde{B}_t, S_n$ (`main.tex`, lines 121–128).
- Uniform Euclidean operator-norm bound `eq:uniform-matrix-pert` (`main.tex`, lines 129–136).
- Uniform Weyl eigenvalue convergence `eq:uniform-large-eigs` and zero-mode clustering
  (`main.tex`, lines 138–152).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_13476

/-! ### 1. Scaled Quotient Matrices and Uniform Perturbation Bounds -/

section ScaledMatrices

/-- The scaled core matrix $Q_n = (1 - 1/n) I_k + (d/n) A(P_k)$ on `Fin k`. -/
noncomputable def scaledCoreMatrix (k n d : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 - (1 : ℝ) / (n : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) +
    ((d : ℝ) / (n : ℝ)) • (SimpleGraph.pathGraph k).adjMatrix ℝ

/-- Definitional expansion of `scaledCoreMatrix`. -/
theorem scaledCoreMatrix_def (k n d : ℕ) :
    scaledCoreMatrix k n d =
      (1 - (1 : ℝ) / (n : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) +
        ((d : ℝ) / (n : ℝ)) • (SimpleGraph.pathGraph k).adjMatrix ℝ := by rfl

/-- Entry formula for `scaledCoreMatrix k n d`. -/
@[simp, grind =]
theorem scaledCoreMatrix_apply (k n d : ℕ) (i j : Fin k) :
    scaledCoreMatrix k n d i j =
      (if i = j then 1 - (1 : ℝ) / (n : ℝ) else 0) +
        ((d : ℝ) / (n : ℝ)) * (SimpleGraph.pathGraph k).adjMatrix ℝ i j := by
  simp [scaledCoreMatrix_def, Matrix.one_apply]

/-- `scaledCoreMatrix k n d` is symmetric. -/
theorem isSymm_scaledCoreMatrix (k n d : ℕ) : (scaledCoreMatrix k n d).IsSymm := by
  rw [Matrix.IsSymm, scaledCoreMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, SimpleGraph.transpose_adjMatrix]

/-- `scaledCoreMatrix k n d` is Hermitian. -/
theorem isHermitian_scaledCoreMatrix (k n d : ℕ) : (scaledCoreMatrix k n d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_scaledCoreMatrix k n d

/-- The scaled quotient matrix $\widetilde{B}_t = \frac{1}{n} B_t(n, d)$ on `Fin (k + 2)`. -/
noncomputable def scaledQuotientMatrix (k n d : ℕ) (t : ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  ((1 : ℝ) / (n : ℝ)) • chainQuotientMatrix k n d t

/-- Definitional expansion of `scaledQuotientMatrix`. -/
theorem scaledQuotientMatrix_def (k n d : ℕ) (t : ℝ) :
    scaledQuotientMatrix k n d t = ((1 : ℝ) / (n : ℝ)) • chainQuotientMatrix k n d t := by rfl

/-- Entry formula for `scaledQuotientMatrix k n d t`. -/
@[simp, grind =]
theorem scaledQuotientMatrix_apply (k n d : ℕ) (t : ℝ) (p q : Fin (k + 2)) :
    scaledQuotientMatrix k n d t p q = ((1 : ℝ) / (n : ℝ)) * chainQuotientMatrix k n d t p q := by
  rfl

/-- `scaledQuotientMatrix k n d t` is symmetric. -/
theorem isSymm_scaledQuotientMatrix (k n d : ℕ) (t : ℝ) :
    (scaledQuotientMatrix k n d t).IsSymm := by
  rw [Matrix.IsSymm, scaledQuotientMatrix_def, Matrix.transpose_smul,
    (isSymm_chainQuotientMatrix k n d t).eq]

/-- `scaledQuotientMatrix k n d t` is Hermitian. -/
theorem isHermitian_scaledQuotientMatrix (k n d : ℕ) (t : ℝ) :
    (scaledQuotientMatrix k n d t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_scaledQuotientMatrix k n d t

private noncomputable def padZeroMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun p q ↦
    if _h : (1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k) then
      M ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩
    else 0

/-- The unperturbed padded matrix $S_n = 0 \oplus Q_n \oplus 0$ on `Fin (k + 2)`. -/
noncomputable def unperturbedScaledMatrix (k n d : ℕ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  padZeroMatrix (scaledCoreMatrix k n d)

/-- Definitional expansion of `unperturbedScaledMatrix`. -/
theorem unperturbedScaledMatrix_def (k n d : ℕ) :
    unperturbedScaledMatrix k n d =
      Matrix.of fun p q : Fin (k + 2) ↦
        if _h : (1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k) then
          scaledCoreMatrix k n d ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩
        else 0 := by rfl

/-- Entry formula for `unperturbedScaledMatrix k n d`. -/
@[simp, grind =]
theorem unperturbedScaledMatrix_apply (k n d : ℕ) (p q : Fin (k + 2)) :
    unperturbedScaledMatrix k n d p q =
      if _h : (1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k) then
        scaledCoreMatrix k n d ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩
      else 0 := by rfl

private lemma isSymm_padZeroMatrix {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm) :
    (padZeroMatrix M).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, padZeroMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · have := congrFun (congrFun hM.eq ⟨p.val - 1, by omega⟩) ⟨q.val - 1, by omega⟩
    simpa using this
  · omega
  · omega
  · rfl

/-- `unperturbedScaledMatrix k n d` is symmetric. -/
theorem isSymm_unperturbedScaledMatrix (k n d : ℕ) :
    (unperturbedScaledMatrix k n d).IsSymm :=
  isSymm_padZeroMatrix (isSymm_scaledCoreMatrix k n d)

/-- `unperturbedScaledMatrix k n d` is Hermitian. -/
theorem isHermitian_unperturbedScaledMatrix (k n d : ℕ) :
    (unperturbedScaledMatrix k n d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_unperturbedScaledMatrix k n d

/-- The limit padded matrix $S = 0 \oplus (I_k + c A(P_k)) \oplus 0$ on `Fin (k + 2)`. -/
noncomputable def limitPaddedMatrix (k : ℕ) (c : ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  padZeroMatrix (limitQuotient k c)

/-- Definitional expansion of `limitPaddedMatrix`. -/
theorem limitPaddedMatrix_def (k : ℕ) (c : ℝ) :
    limitPaddedMatrix k c =
      Matrix.of fun p q : Fin (k + 2) ↦
        if _h : (1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k) then
          limitQuotient k c ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩
        else 0 := by rfl

/-- Entry formula for `limitPaddedMatrix k c`. -/
@[simp, grind =]
theorem limitPaddedMatrix_apply (k : ℕ) (c : ℝ) (p q : Fin (k + 2)) :
    limitPaddedMatrix k c p q =
      if _h : (1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k) then
        limitQuotient k c ⟨p.val - 1, by omega⟩ ⟨q.val - 1, by omega⟩
      else 0 := by rfl

/-- `limitPaddedMatrix k c` is symmetric. -/
theorem isSymm_limitPaddedMatrix (k : ℕ) (c : ℝ) : (limitPaddedMatrix k c).IsSymm :=
  isSymm_padZeroMatrix (isSymm_limitQuotient k c)

/-- `limitPaddedMatrix k c` is Hermitian. -/
theorem isHermitian_limitPaddedMatrix (k : ℕ) (c : ℝ) : (limitPaddedMatrix k c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_limitPaddedMatrix k c

/-- Splits a sum over `Fin (k + 2)` into index `0`, the interior `Fin k`, and index `k + 1`. -/
theorem sum_fin_add_two {k : ℕ} (f : Fin (k + 2) → ℝ) :
    ∑ p : Fin (k + 2), f p =
      f 0 + (∑ i : Fin k, f ⟨i.val + 1, by omega⟩) + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
  have hl : Fin.last (k + 1) = (⟨k + 1, by omega⟩ : Fin (k + 2)) := rfl
  have hs : ∀ i : Fin k, (i.succ).castSucc = (⟨i.val + 1, by omega⟩ : Fin (k + 2)) :=
    fun _ ↦ rfl
  rw [h0, hl]; simp_rw [hs]

section NormBounds

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖A‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    calc ∑ i : ι, (A *ᵥ x.ofLp) i ^ 2
        = ∑ i : ι, (∑ j : ι, A i j * x j) ^ 2 := rfl
      _ ≤ ∑ i : ι, (∑ j : ι, A i j ^ 2) * (∑ j : ι, x j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j ↦ x j)
      _ = (∑ i : ι, ∑ j : ι, A i j ^ 2) * ∑ j : ι, x j ^ 2 := (Finset.sum_mul _ _ _).symm
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma sq_sum_scaledQuotientMatrix_sub_unperturbed_le {k n d : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ p : Fin (k + 2), ∑ q : Fin (k + 2),
        (scaledQuotientMatrix k n d t p q - unperturbedScaledMatrix k n d p q) ^ 2 ≤
      4 / (n : ℝ) + 2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_sq : ((1 : ℝ) / (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le]; field_simp
  have ht_sq : ((1 : ℝ) / (n : ℝ) * t) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, one_pow]; exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have hsum_single : ∀ (m : ℕ) (f : Fin k → ℝ),
      (∀ i, f i = if i.val = m then 1 / (n : ℝ) else 0) → ∑ i : Fin k, f i ≤ 1 / (n : ℝ) := by
    intro m f hf
    by_cases hm : m < k
    · refine le_of_eq (Finset.sum_eq_single (⟨m, hm⟩ : Fin k)
        (fun i _ hi ↦ by simp [hf i, show i.val ≠ m from fun h ↦ hi (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h) |>.trans (by simp [hf ⟨m, hm⟩]))
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [hf i, show i.val ≠ m by omega]]; positivity
  have hblock : ∀ i j : Fin k,
      scaledQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        unperturbedScaledMatrix k n d ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
    intro i j
    rw [scaledQuotientMatrix_apply, chainQuotientMatrix_block_block,
      unperturbedScaledMatrix_apply, dite_eq_left
        (show (1 ≤ i.val + 1 ∧ i.val + 1 ≤ k) ∧ 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k by omega)]
    rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin k) = i from Fin.ext (Nat.add_sub_cancel i.val 1),
      show (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j from Fin.ext (Nat.add_sub_cancel j.val 1),
      scaledCoreMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.adjMatrix_apply]; field_simp; ring
    · simp [hij, SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
  simp_rw [sum_fin_add_two]
  have h00 : (scaledQuotientMatrix k n d t 0 0 - unperturbedScaledMatrix k n d 0 0) ^ 2 = 0 := by
    simp
  have hll : (scaledQuotientMatrix k n d t ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ -
      unperturbedScaledMatrix k n d ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩) ^ 2 = 0 := by simp
  have h0l : (scaledQuotientMatrix k n d t 0 ⟨k + 1, by omega⟩ -
      unperturbedScaledMatrix k n d 0 ⟨k + 1, by omega⟩) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    simpa [scaledQuotientMatrix_apply, unperturbedScaledMatrix_apply] using ht_sq
  have hl0 : (scaledQuotientMatrix k n d t ⟨k + 1, by omega⟩ 0 -
      unperturbedScaledMatrix k n d ⟨k + 1, by omega⟩ 0) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    simpa [scaledQuotientMatrix_apply, unperturbedScaledMatrix_apply] using ht_sq
  have h0i : ∑ i : Fin k, (scaledQuotientMatrix k n d t 0 ⟨i.val + 1, by omega⟩ -
      unperturbedScaledMatrix k n d 0 ⟨i.val + 1, by omega⟩) ^ 2 ≤ 1 / (n : ℝ) :=
    hsum_single 0 _ fun i ↦ by
      simp only [scaledQuotientMatrix_apply, chainQuotientMatrix_zero_block,
        unperturbedScaledMatrix_apply]
      rw [dite_eq_right (by simp), sub_zero]; split_ifs <;> [simpa [one_div] using hsqrt_sq; simp]
  have hi0 : ∑ i : Fin k, (scaledQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ 0 -
      unperturbedScaledMatrix k n d ⟨i.val + 1, by omega⟩ 0) ^ 2 ≤ 1 / (n : ℝ) :=
    hsum_single 0 _ fun i ↦ by
      simp only [scaledQuotientMatrix_apply, chainQuotientMatrix_block_zero,
        unperturbedScaledMatrix_apply]
      rw [dite_eq_right (by simp), sub_zero]; split_ifs <;> [simpa [one_div] using hsqrt_sq; simp]
  have hli : ∑ i : Fin k, (scaledQuotientMatrix k n d t ⟨k + 1, by omega⟩ ⟨i.val + 1, by omega⟩ -
      unperturbedScaledMatrix k n d ⟨k + 1, by omega⟩ ⟨i.val + 1, by omega⟩) ^ 2 ≤ 1 / (n : ℝ) :=
    hsum_single (k - 1) _ fun i ↦ by
      simp only [scaledQuotientMatrix_apply, chainQuotientMatrix_last_block,
        unperturbedScaledMatrix_apply]
      rw [dite_eq_right
        (show ¬ ((1 ≤ k + 1 ∧ k + 1 ≤ k) ∧ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ k) by omega),
        sub_zero]
      split_ifs <;> [simpa [one_div] using hsqrt_sq; simp]
  have hil : ∑ i : Fin k, (scaledQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ ⟨k + 1, by omega⟩ -
      unperturbedScaledMatrix k n d ⟨i.val + 1, by omega⟩ ⟨k + 1, by omega⟩) ^ 2 ≤ 1 / (n : ℝ) :=
    hsum_single (k - 1) _ fun i ↦ by
      simp only [scaledQuotientMatrix_apply, chainQuotientMatrix_block_last,
        unperturbedScaledMatrix_apply]
      rw [dite_eq_right
        (show ¬ ((1 ≤ i.val + 1 ∧ i.val + 1 ≤ k) ∧ 1 ≤ k + 1 ∧ k + 1 ≤ k) by omega),
        sub_zero]
      split_ifs <;> [simpa [one_div] using hsqrt_sq; simp]
  have hij_sum : ∑ i : Fin k, ∑ j : Fin k,
      (scaledQuotientMatrix k n d t ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        unperturbedScaledMatrix k n d ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hblock i j]; ring
  simp only [Finset.sum_add_distrib, hij_sum, add_zero]
  linarith [show 4 / (n : ℝ) + 2 / (n : ℝ) ^ 2 =
    (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) + (1 / (n : ℝ) + 1 / (n : ℝ)) +
      (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) by ring]

/-- Uniform Euclidean operator-norm perturbation bound (`main.tex`, eq. (2)):
for `1 ≤ n` and `t ∈ [0, 1]`, `‖\widetilde{B}_t - S_n‖ ≤ √(4 / n + 2 / n²)`. -/
theorem l2_opNorm_scaledQuotientMatrix_sub_unperturbedScaledMatrix_le_sqrt
    (k n d : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖scaledQuotientMatrix k n d t - unperturbedScaledMatrix k n d‖ ≤
      Real.sqrt (4 / (n : ℝ) + 2 / (n : ℝ) ^ 2) :=
  (l2_opNorm_le_sqrt_sum_sq _).trans
    (Real.sqrt_le_sqrt (sq_sum_scaledQuotientMatrix_sub_unperturbed_le hn ht.1 ht.2))

/-- Uniform Euclidean operator-norm bound `‖\widetilde{B}_t - S_n‖ ≤ 3 / √n` for `1 ≤ n` and
`t ∈ [0, 1]`. -/
theorem l2_opNorm_scaledQuotientMatrix_sub_unperturbedScaledMatrix_le
    (k n d : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖scaledQuotientMatrix k n d t - unperturbedScaledMatrix k n d‖ ≤ 3 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : 2 / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hn_pos (by nlinarith)
  have hle : 4 / (n : ℝ) + 2 / (n : ℝ) ^ 2 ≤ 9 / (n : ℝ) := by
    have h6 : 6 / (n : ℝ) ≤ 9 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith [show 4 / (n : ℝ) + 2 / (n : ℝ) = 6 / (n : ℝ) by ring]
  calc ‖scaledQuotientMatrix k n d t - unperturbedScaledMatrix k n d‖
      ≤ Real.sqrt (4 / (n : ℝ) + 2 / (n : ℝ) ^ 2) :=
        l2_opNorm_scaledQuotientMatrix_sub_unperturbedScaledMatrix_le_sqrt k n d hn ht
    _ ≤ Real.sqrt (9 / (n : ℝ)) := Real.sqrt_le_sqrt hle
    _ = 3 / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- Convergence of `unperturbedScaledMatrix k n (d n)` to `limitPaddedMatrix k c` in L2 norm. -/
theorem tendsto_l2_opNorm_unperturbedScaledMatrix_sub_limitPaddedMatrix
    (k : ℕ) {d : ℕ → ℕ} {c : ℝ} (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n ↦ ‖unperturbedScaledMatrix k n (d n) - limitPaddedMatrix k c‖)
      atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, ‖unperturbedScaledMatrix k n (d n) - limitPaddedMatrix k c‖ ≤
      (k : ℝ) * (1 / (n : ℝ) + |(d n : ℝ) / (n : ℝ) - c|) := fun n ↦ by
    have hterm : ∀ i j : Fin k, (scaledCoreMatrix k n (d n) i j - limitQuotient k c i j) ^ 2 ≤
        (1 / (n : ℝ) + |(d n : ℝ) / (n : ℝ) - c|) ^ 2 := fun i j ↦ by
      rw [scaledCoreMatrix_apply, limitQuotient_apply]
      have hdiff : ((if i = j then 1 - (1 : ℝ) / (n : ℝ) else 0) +
            ((d n : ℝ) / (n : ℝ)) * (SimpleGraph.pathGraph k).adjMatrix ℝ i j) -
          ((if i = j then 1 else 0) + c * (SimpleGraph.pathGraph k).adjMatrix ℝ i j) =
          (if i = j then -((1 : ℝ) / (n : ℝ)) else 0) +
            ((d n : ℝ) / (n : ℝ) - c) * (SimpleGraph.pathGraph k).adjMatrix ℝ i j := by
        split_ifs <;> ring
      have h1 : |if i = j then -((1 : ℝ) / (n : ℝ)) else 0| ≤ 1 / (n : ℝ) := by
        split_ifs <;> simp [abs_of_nonneg]
      have h2 : |((d n : ℝ) / (n : ℝ) - c) * (SimpleGraph.pathGraph k).adjMatrix ℝ i j| ≤
          |(d n : ℝ) / (n : ℝ) - c| := by
        rw [abs_mul]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdiff ▸ (abs_add_le _ _).trans (add_le_add h1 h2)) 2
    have hzero : ∀ p q : Fin (k + 2),
        ¬ ((1 ≤ p.val ∧ p.val ≤ k) ∧ (1 ≤ q.val ∧ q.val ≤ k)) →
        (unperturbedScaledMatrix k n (d n) p q - limitPaddedMatrix k c p q) ^ 2 = 0 := by
      intro p q hpq; simp [hpq]
    have hinner : ∀ i : Fin k, ∑ q : Fin (k + 2),
        (unperturbedScaledMatrix k n (d n) ⟨i.val + 1, by omega⟩ q -
          limitPaddedMatrix k c ⟨i.val + 1, by omega⟩ q) ^ 2 =
        ∑ j : Fin k, (scaledCoreMatrix k n (d n) i j - limitQuotient k c i j) ^ 2 := by
      intro i; rw [sum_fin_add_two]
      have hz0 : (unperturbedScaledMatrix k n (d n) ⟨i.val + 1, by omega⟩ 0 -
          limitPaddedMatrix k c ⟨i.val + 1, by omega⟩ 0) ^ 2 = 0 := hzero _ _ (by simp)
      have hzl : (unperturbedScaledMatrix k n (d n) ⟨i.val + 1, by omega⟩ ⟨k + 1, by omega⟩ -
          limitPaddedMatrix k c ⟨i.val + 1, by omega⟩ ⟨k + 1, by omega⟩) ^ 2 = 0 :=
        hzero _ _ (by dsimp; omega)
      rw [hz0, hzl, zero_add, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [unperturbedScaledMatrix_apply, limitPaddedMatrix_apply, dite_eq_left
        (show (1 ≤ i.val + 1 ∧ i.val + 1 ≤ k) ∧ 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k by omega),
        dite_eq_left
        (show (1 ≤ i.val + 1 ∧ i.val + 1 ≤ k) ∧ 1 ≤ j.val + 1 ∧ j.val + 1 ≤ k by omega),
        show (⟨i.val + 1 - 1, by omega⟩ : Fin k) = i from Fin.ext (Nat.add_sub_cancel _ 1),
        show (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j from Fin.ext (Nat.add_sub_cancel _ 1)]
    have hsub : ∑ p : Fin (k + 2), ∑ q : Fin (k + 2),
        (unperturbedScaledMatrix k n (d n) p q - limitPaddedMatrix k c p q) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k,
          (scaledCoreMatrix k n (d n) i j - limitQuotient k c i j) ^ 2 := by
      rw [sum_fin_add_two]
      have h0 : ∑ q : Fin (k + 2),
          (unperturbedScaledMatrix k n (d n) 0 q - limitPaddedMatrix k c 0 q) ^ 2 = 0 :=
        Finset.sum_eq_zero fun q _ ↦ hzero 0 q (by simp)
      have hl : ∑ q : Fin (k + 2),
          (unperturbedScaledMatrix k n (d n) ⟨k + 1, by omega⟩ q -
            limitPaddedMatrix k c ⟨k + 1, by omega⟩ q) ^ 2 = 0 :=
        Finset.sum_eq_zero fun q _ ↦ hzero _ q (by dsimp; omega)
      rw [h0, hl, zero_add, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ hinner i
    have hsq : ∑ p : Fin (k + 2), ∑ q : Fin (k + 2),
        (unperturbedScaledMatrix k n (d n) p q - limitPaddedMatrix k c p q) ^ 2 ≤
        ((k : ℝ) * (1 / (n : ℝ) + |(d n : ℝ) / (n : ℝ) - c|)) ^ 2 := by
      rw [hsub]
      calc ∑ i : Fin k, ∑ j : Fin k, (scaledCoreMatrix k n (d n) i j - limitQuotient k c i j) ^ 2
          ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 / (n : ℝ) + |(d n : ℝ) / (n : ℝ) - c|) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = ((k : ℝ) * (1 / (n : ℝ) + |(d n : ℝ) / (n : ℝ) - c|)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact (l2_opNorm_le_sqrt_sum_sq _).trans
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hlim : Tendsto (fun n : ℕ ↦ (k : ℝ) * (1 / (n : ℝ) + |(d n : ℝ) / (n : ℝ) - c|))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun n ↦ |(d n : ℝ) / (n : ℝ) - c|) atTop (nhds 0) := by
      simpa only [sub_self, abs_zero] using (hd.sub (tendsto_const_nhds (x := c))).abs
    simpa using tendsto_const_nhds.mul (hinv.add hdiff)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end NormBounds

end ScaledMatrices

/-! ### 2. Sorted Eigenvalues of `limitPaddedMatrix` and Uniform Weyl Convergence -/

section EigenvalueLimits

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_padZeroMatrix {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) : (padZeroMatrix M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_padZeroMatrix (Matrix.isHermitian_iff_isSymm.mp hM)

private lemma padZeroMatrix_eigenvalues₀_multiset {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) :
    Multiset.ofList (List.ofFn (isHermitian_padZeroMatrix hM).eigenvalues₀) =
      Multiset.ofList (List.ofFn hM.eigenvalues₀) + {0, 0} := by
  let f1 : Fin k ⊕ Fin 2 → Fin (k + 2) :=
    Sum.elim (fun i ↦ ⟨i.val + 1, by omega⟩) (fun c ↦ if c = 0 then 0 else ⟨k + 1, by omega⟩)
  let f2 : Fin (k + 2) → Fin k ⊕ Fin 2 := fun p ↦
    if hp : 1 ≤ p.val ∧ p.val ≤ k then Sum.inl ⟨p.val - 1, by omega⟩
    else if p.val = 0 then Sum.inr 0 else Sum.inr 1
  let e : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
    { toFun := f1
      invFun := f2
      left_inv := by
        rintro (i | c)
        · dsimp only [f1, f2, Sum.elim_inl]
          rw [dite_eq_left ⟨Nat.succ_pos _, i.isLt⟩]
          exact congrArg Sum.inl (Fin.ext (Nat.add_sub_cancel i.val 1))
        · fin_cases c
          · simp [f1, f2]
          · dsimp only [f1, f2, Sum.elim_inr]
            rw [ite_eq_right (by decide : ¬ (⟨1, by decide⟩ : Fin 2) = 0),
              dite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]; rfl
      right_inv := fun p ↦ by
        dsimp only [f1, f2]
        by_cases hp : 1 ≤ p.val ∧ p.val ≤ k
        · rw [dite_eq_left hp]; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right hp]
          by_cases hp0 : p.val = 0
          · rw [ite_eq_left hp0]; exact Fin.ext hp0.symm
          · rw [ite_eq_right hp0]
            simp only [Sum.elim_inr, ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)]
            exact Fin.ext (by have := p.isLt; dsimp; omega) }
  have hre : Matrix.reindex e.symm e.symm (padZeroMatrix M) =
      Matrix.fromBlocks M (0 : Matrix (Fin k) (Fin 2) ℝ) 0 0 := by
    ext x y; rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
    rcases x with i | a <;> rcases y with j | b
    · change padZeroMatrix M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = M i j
      dsimp only [padZeroMatrix, Matrix.of_apply]
      rw [dite_eq_left ⟨⟨Nat.succ_pos _, i.isLt⟩, ⟨Nat.succ_pos _, j.isLt⟩⟩,
        show (⟨i.val + 1 - 1, by omega⟩ : Fin k) = i from Fin.ext (Nat.add_sub_cancel _ 1),
        show (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j from Fin.ext (Nat.add_sub_cancel _ 1)]
    · fin_cases b <;>
        simp [e, f1, padZeroMatrix, Matrix.fromBlocks_apply₁₂, show ¬ (k + 1 ≤ k) by omega]
    · fin_cases a <;>
        simp [e, f1, padZeroMatrix, Matrix.fromBlocks_apply₂₁, show ¬ (k + 1 ≤ k) by omega]
    · fin_cases a <;> fin_cases b <;>
        simp [e, f1, padZeroMatrix, Matrix.fromBlocks_apply₂₂, show ¬ (k + 1 ≤ k) by omega]
  have hchar : (padZeroMatrix M).charpoly = M.charpoly * Polynomial.X ^ 2 := by
    rw [← Matrix.charpoly_reindex e.symm (padZeroMatrix M), hre,
      Matrix.charpoly_fromBlocks_zero₁₂ M 0 0, Matrix.charpoly_zero, Fintype.card_fin]
  have hroots : (padZeroMatrix M).charpoly.roots = M.charpoly.roots + {0, 0} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic M).ne_zero
      (pow_ne_zero 2 Polynomial.X_ne_zero)), Polynomial.roots_pow Polynomial.X 2,
      Polynomial.roots_X]; simp [two_nsmul, Multiset.singleton_add]
  have hmap : ((padZeroMatrix M).charpoly.roots.map RCLike.re) =
      (M.charpoly.roots.map RCLike.re) + {0, 0} := by rw [hroots, Multiset.map_add]; simp
  rw [← (isHermitian_padZeroMatrix hM).sort_roots_charpoly_eq_eigenvalues₀,
    ← hM.sort_roots_charpoly_eq_eigenvalues₀, Multiset.sort_eq, Multiset.sort_eq, hmap]

private lemma list_ofFn_eq_of_sortedGE {n : ℕ} {f g : Fin n → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hmult : Multiset.ofList (List.ofFn f) = Multiset.ofList (List.ofFn g)) : f = g :=
  List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp hmult).eq_of_sortedGE hf.sortedGE_ofFn hg.sortedGE_ofFn)

/-- Number of positive eigenvalues of `limitQuotient k c`. -/
noncomputable def limitPosCount (k : ℕ) (c : ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ 0 < limitQuotientEigenvalue k c j).card

/-- `limitPosCount k c` is at most `k`. -/
theorem limitPosCount_le (k : ℕ) (c : ℝ) : limitPosCount k c ≤ k :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- For `c > 0`, `limitQuotientEigenvalue k c j` is positive iff `j.val < limitPosCount k c`. -/
theorem limitQuotientEigenvalue_pos_iff {k : ℕ} {c : ℝ} (hc : 0 < c) (j : Fin k) :
    0 < limitQuotientEigenvalue k c j ↔ j.val < limitPosCount k c := by
  classical
  have hanti := limitQuotientEigenvalue_antitone_of_nonneg (k := k) hc.le
  constructor
  · intro hj
    have hsub :
        Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin k ↦ 0 < limitQuotientEigenvalue k c i) :=
      fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hj (hanti (Finset.mem_Iic.mp hx))⟩
    have hle := (Finset.card_le_card hsub).trans_eq rfl
    rw [Fin.card_Iic] at hle; exact Nat.lt_of_succ_le hle
  · intro hj; by_contra hle; push Not at hle
    have hsub :
        Finset.univ.filter (fun i : Fin k ↦ 0 < limitQuotientEigenvalue k c i) ⊆ Finset.Iio j :=
      fun x hx ↦ Finset.mem_Iio.mpr
        (by by_contra hge; linarith [hanti (not_lt.mp hge), (Finset.mem_filter.mp hx).2])
    have hlt := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
    change j.val <
      (Finset.univ.filter (fun i : Fin k ↦ 0 < limitQuotientEigenvalue k c i)).card at hj
    omega

/-- Explicit piecewise formula for the sorted eigenvalues of `limitPaddedMatrix k c`
when `0 < c` and every `limitQuotientEigenvalue k c j` is nonzero. -/
theorem eigenvalues₀_limitPaddedMatrix_eq {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0)
    (m : Fin (Fintype.card (Fin (k + 2)))) :
    (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m =
      if hm : m.val < limitPosCount k c then
        limitQuotientEigenvalue k c ⟨m.val, lt_of_lt_of_le hm (limitPosCount_le k c)⟩
      else if hm2 : m.val < limitPosCount k c + 2 then 0
      else
        limitQuotientEigenvalue k c ⟨m.val - 2, by have := m.isLt; simp at this; omega⟩ := by
  classical
  set r := limitPosCount k c; have hr_le : r ≤ k := limitPosCount_le k c
  have hanti := limitQuotientEigenvalue_antitone_of_nonneg (k := k) hc.le
  have hpos_iff := fun j ↦ limitQuotientEigenvalue_pos_iff (k := k) hc j
  let f : Fin (Fintype.card (Fin (k + 2))) → ℝ := fun p ↦
    if hp : p.val < r then limitQuotientEigenvalue k c ⟨p.val, by omega⟩
    else if hp2 : p.val < r + 2 then 0
    else limitQuotientEigenvalue k c ⟨p.val - 2, by have := p.isLt; simp at this; omega⟩
  have hpos : ∀ {j : Fin k}, j.val < r → 0 < limitQuotientEigenvalue k c j :=
    fun {j} hj ↦ (hpos_iff j).mpr hj
  have hneg : ∀ {j : Fin k}, r ≤ j.val → limitQuotientEigenvalue k c j < 0 := fun hj ↦
    lt_of_le_of_ne (by by_contra hgt; push Not at hgt; have := (hpos_iff _).mp hgt; omega) (hQ _)
  have hf_anti : Antitone f := fun p q hpq ↦ by
    have hpq' : p.val ≤ q.val := hpq
    by_cases hp : p.val < r <;> by_cases hq : q.val < r
    · simp only [f, hp, hq, ↓reduceDIte]
      exact hanti (Fin.le_def.mpr hpq')
    · by_cases hq2 : q.val < r + 2
      · simp only [f, hp, hq, hq2, ↓reduceDIte]
        exact (hpos (j := ⟨p.val, by omega⟩) hp).le
      · simp only [f, hp, hq, hq2, ↓reduceDIte]
        exact (hneg (j := ⟨q.val - 2, by have := q.isLt; simp at this; omega⟩)
          (by dsimp; omega)).le.trans (hpos (j := ⟨p.val, by omega⟩) hp).le
    · omega
    · by_cases hp2 : p.val < r + 2 <;> by_cases hq2 : q.val < r + 2
      · simp only [f, hp, hq, hp2, hq2, ↓reduceDIte, le_refl]
      · simp only [f, hp, hq, hp2, hq2, ↓reduceDIte]
        exact (hneg (j := ⟨q.val - 2, by have := q.isLt; simp at this; omega⟩) (by dsimp; omega)).le
      · omega
      · simp only [f, hp, hq, hp2, hq2, ↓reduceDIte]
        exact hanti (Fin.le_def.mpr (by dsimp; omega))
  have hQ_list : List.ofFn (isHermitian_limitQuotient k c).eigenvalues₀ =
      List.ofFn (fun j : Fin k ↦ limitQuotientEigenvalue k c j) :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hik : i < k := by simpa using hi
      exact eigenvalues₀_limitQuotient_of_nonneg hc.le ⟨i, hik⟩
  have hmult : Multiset.ofList (List.ofFn (isHermitian_limitPaddedMatrix k c).eigenvalues₀) =
      Multiset.ofList (List.ofFn f) := by
    have hpad := padZeroMatrix_eigenvalues₀_multiset (isHermitian_limitQuotient k c)
    change Multiset.ofList (List.ofFn (isHermitian_limitPaddedMatrix k c).eigenvalues₀) =
      Multiset.ofList (List.ofFn (isHermitian_limitQuotient k c).eigenvalues₀) + {0, 0} at hpad
    rw [hpad, hQ_list]
    have hf_split : List.ofFn f =
        (List.ofFn fun i : Fin r ↦ limitQuotientEigenvalue k c ⟨i.val, by omega⟩) ++ [0, 0] ++
        (List.ofFn fun i : Fin (k - r) ↦ limitQuotientEigenvalue k c ⟨r + i.val, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      simp only [Fintype.card_fin] at hi; dsimp only [f]; rw [List.getElem_ofFn]
      by_cases h1 : i < r
      · simp only [h1, ↓reduceDIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_ofFn]
      · by_cases h2 : i < r + 2
        · simp only [h1, h2, ↓reduceDIte]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          rcases (show i - r = 0 ∨ i - r = 1 by omega) with h | h <;> simp [h]
        · simp only [h1, h2, ↓reduceDIte]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
          rw [List.getElem_ofFn]; congr 1; ext; dsimp; omega
    have hQ_split : List.ofFn (fun j : Fin k ↦ limitQuotientEigenvalue k c j) =
        (List.ofFn fun i : Fin r ↦ limitQuotientEigenvalue k c ⟨i.val, by omega⟩) ++
        (List.ofFn fun i : Fin (k - r) ↦ limitQuotientEigenvalue k c ⟨r + i.val, by omega⟩) := by
      refine List.ext_getElem (by simp; omega) fun i _ _ ↦ ?_; rw [List.getElem_ofFn]
      by_cases h1 : i < r
      · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [List.length_ofFn]; congr 1; ext; dsimp; omega
    rw [hf_split, hQ_split]; have h00 : Multiset.ofList ([0, 0] : List ℝ) = {0, 0} := rfl
    simp only [← Multiset.coe_add, h00]; abel
  exact congrFun (list_ofFn_eq_of_sortedGE (isHermitian_limitPaddedMatrix k c).eigenvalues₀_antitone
    hf_anti hmult) m

/-- For `m < limitPosCount k c`, `(isHermitian_limitPaddedMatrix k c).eigenvalues₀ m > 0`. -/
theorem eigenvalues₀_limitPaddedMatrix_pos {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0)
    {m : Fin (Fintype.card (Fin (k + 2)))} (hm : m.val < limitPosCount k c) :
    0 < (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m := by
  rw [eigenvalues₀_limitPaddedMatrix_eq hc hQ m, dite_eq_left hm,
    limitQuotientEigenvalue_pos_iff hc]
  exact hm

/-- For `m ∈ {limitPosCount k c, limitPosCount k c + 1}`, the `m`-th eigenvalue equals `0`. -/
theorem eigenvalues₀_limitPaddedMatrix_zero {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0)
    {m : Fin (Fintype.card (Fin (k + 2)))} (hm1 : limitPosCount k c ≤ m.val)
    (hm2 : m.val < limitPosCount k c + 2) :
    (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m = 0 := by
  rw [eigenvalues₀_limitPaddedMatrix_eq hc hQ m]
  simp only [show ¬ m.val < limitPosCount k c by omega, hm2, ↓reduceDIte]

/-- For `limitPosCount k c + 2 ≤ m`, `(isHermitian_limitPaddedMatrix k c).eigenvalues₀ m < 0`. -/
theorem eigenvalues₀_limitPaddedMatrix_neg {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k c j ≠ 0)
    {m : Fin (Fintype.card (Fin (k + 2)))} (hm : limitPosCount k c + 2 ≤ m.val) :
    (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m < 0 := by
  rw [eigenvalues₀_limitPaddedMatrix_eq hc hQ m,
    dite_eq_right (show ¬ m.val < limitPosCount k c by omega),
    dite_eq_right (show ¬ m.val < limitPosCount k c + 2 by omega)]
  refine lt_of_le_of_ne ?_ (hQ _)
  by_contra hgt; push Not at hgt
  have := (limitQuotientEigenvalue_pos_iff (k := k) hc
    ⟨m.val - 2, by have := m.isLt; simp at this; omega⟩).mp hgt
  dsimp at this; omega

/-- **Uniform Weyl eigenvalue convergence** (`main.tex`, eqs. (3) and (6)):
for every `ε > 0`, eventually in `n`, for all `t ∈ [0, 1]` and every index `m`,
`|(isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m -`
`  (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m| < ε`. -/
theorem tendsto_uniform_eigenvalues₀_scaledQuotientMatrix
    (k : ℕ) {d : ℕ → ℕ} {c : ℝ} (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin (Fintype.card (Fin (k + 2))),
      |(isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m -
        (isHermitian_limitPaddedMatrix k c).eigenvalues₀ m| < ε := by
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦
      ⟨Nat.ceil (max B 0 ^ 2), fun n hn ↦ (le_max_left B 0).trans (by
        rw [← Real.sqrt_sq (le_max_right B 0)]
        exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hn)))⟩)
  have h2 : ∀ᶠ n : ℕ in atTop, 3 / Real.sqrt (n : ℝ) < ε / 2 :=
    hinv_sqrt.eventually (gt_mem_nhds (half_pos hε))
  have h3 : ∀ᶠ n : ℕ in atTop,
      ‖unperturbedScaledMatrix k n (d n) - limitPaddedMatrix k c‖ < ε / 2 :=
    (tendsto_l2_opNorm_unperturbedScaledMatrix_sub_limitPaddedMatrix k hd).eventually
      (gt_mem_nhds (half_pos hε))
  filter_upwards [Filter.eventually_ge_atTop 1, h2, h3] with n hn h2n h3n t ht m
  have hw1 := (isHermitian_scaledQuotientMatrix k n (d n) t).abs_eigenvalues₀_sub_le_norm
    (isHermitian_unperturbedScaledMatrix k n (d n)) m
  have hw2 := (isHermitian_unperturbedScaledMatrix k n (d n)).abs_eigenvalues₀_sub_le_norm
    (isHermitian_limitPaddedMatrix k c) m
  have hpert := l2_opNorm_scaledQuotientMatrix_sub_unperturbedScaledMatrix_le k n (d n) hn ht
  linarith [abs_sub_le ((isHermitian_scaledQuotientMatrix k n (d n) t).eigenvalues₀ m)
    ((isHermitian_unperturbedScaledMatrix k n (d n)).eigenvalues₀ m)
    ((isHermitian_limitPaddedMatrix k c).eigenvalues₀ m)]

end EigenvalueLimits

end Papers.arxiv_2609_13476
