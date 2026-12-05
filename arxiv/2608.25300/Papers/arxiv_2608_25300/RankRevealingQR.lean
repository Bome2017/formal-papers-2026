module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Constructive Column-Pivoted Rank-Revealing QR (CPQR) and Adaptive Rank Selection

This module formalizes constructive greedy max-column-norm Householder column-pivoted
rank-revealing QR (CPQR) factorizations in both general rectangular and oversampled thin forms,
adaptive relative-threshold effective rank selection $K$, nonsingularity of the leading
$K \times K$ upper-triangular factor, and quantitative spectral-norm tail bounds.

## Main declarations

- `IsGreedyCPQR`, `IsThinCPQR`, `exists_greedy_cpqr`, `exists_cpqr`: constructive greedy
  max-column-norm Householder CPQR factorizations in rectangular and oversampled $M \le N$ thin
  forms with monotonically nonincreasing diagonal pivot magnitudes.
- `cpqrThresholdSet`, `cpqrEffectiveDim`, `cpqrEffectiveDim_threshold_bounds`,
  `isUnit_leading_of_cpqrEffectiveDim`: adaptive threshold effective dimension
  $K = \max\{k \mid |R_{kk}| / |R_{11}| \ge \tau_{\mathrm{QR}}\}$ and invertibility of the
  retained leading $K \times K$ triangular factor $\mathsf{R}_K$.
- `opNorm_sub_proj_le_of_isThinCPQR`, `opNorm_sub_proj_le_of_isGreedyCPQR`: quantitative
  $\sqrt{M - K}\,\tau |R_{0,0}|$ spectral-norm bounds on the discarded CPQR tail.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 3.2 (CPQR factorization and adaptive rank selection, Eq. (3.5), lines 336--355):
    `IsGreedyCPQR`, `IsThinCPQR`, `exists_greedy_cpqr`, `exists_cpqr`, `cpqrThresholdSet`,
    `cpqrEffectiveDim`, `cpqrEffectiveDim_threshold_bounds`, `isUnit_leading_of_cpqrEffectiveDim`,
    `opNorm_sub_proj_le_of_isThinCPQR`, `opNorm_sub_proj_le_of_isGreedyCPQR`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2608_25300

section CPQRAndCARE

private def liftOrthogonal {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftOrthogonal_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    liftOrthogonal U 0 0 = 1 := rfl
@[simp] private lemma liftOrthogonal_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    liftOrthogonal U 0 j.succ = 0 := rfl
@[simp] private lemma liftOrthogonal_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    liftOrthogonal U i.succ 0 = 0 := rfl
@[simp] private lemma liftOrthogonal_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) : liftOrthogonal U i.succ j.succ = U i j := rfl

private lemma liftOrthogonal_transpose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    (liftOrthogonal U)ᵀ = liftOrthogonal Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftOrthogonal_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    liftOrthogonal U * liftOrthogonal V = liftOrthogonal (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftOrthogonal_one {m : ℕ} :
    liftOrthogonal (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftOrthogonal_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    liftOrthogonal U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, liftOrthogonal_transpose, liftOrthogonal_mul]
  have hU' : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hU', liftOrthogonal_one]

private def liftColPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv j := by cases j using Fin.cases <;> simp
  right_inv j := by cases j using Fin.cases <;> simp

@[simp] private lemma liftColPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftColPerm σ 0 = 0 := rfl
@[simp] private lemma liftColPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftColPerm σ j.succ = (σ j).succ := rfl

private lemma mul_permMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (A * P.permMatrix ℝ) i j = A i (P.symm j) := by
  have h := congrFun (Matrix.vecMul_permMatrix P (v := fun k ↦ A i k)) j
  simpa only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Function.comp_apply] using h

private lemma exists_orthogonal_transpose_mulVec_eq_norm {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ,
      Uᵀ *ᵥ x = ‖WithLp.toLp 2 x‖ • Pi.single 0 1 := by
  let xL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  let H := Matrix.householder (Matrix.householderElimVec 0 xL)
  let ω := -Matrix.householderPhase (x 0)
  have hω_norm : ‖ω‖ = 1 := by simp [ω]
  have hω_sq : ω * ω = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by rw [hω_norm, one_pow]
    simpa [Real.norm_eq_abs, sq] using hsq
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (Fin.cases ω (fun _ ↦ 1))
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (m + 1)) (α := ℝ) with i
    cases i using Fin.cases <;> simp [hω_sq]
  refine ⟨H * D, Submonoid.mul_mem _ (Matrix.householder_mem_unitaryGroup _) hD_mem, ?_⟩
  have hHT : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_householder (Matrix.householderElimVec 0 xL)
  rw [Matrix.transpose_mul, hHT, ← Matrix.mulVec_mulVec]
  have hHx : H *ᵥ x = (ω * ‖xL‖) • Pi.single 0 1 := by
    simpa [H, xL, ω, Matrix.toLpLin_apply, Matrix.householderTarget_def] using
      congrArg WithLp.ofLp (Matrix.householder_householderElimVec_toEuclideanLin 0 xL)
  rw [hHx]; ext i; cases i using Fin.cases
  · simp only [D, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Fin.cases_zero,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← mul_assoc, hω_sq, one_mul, xL]
  · simp only [D, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Fin.cases_succ,
      Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _), smul_zero, mul_zero]

/-- Full rectangular greedy column-pivoted rank-revealing QR (CPQR) specification:
`A * P.permMatrix ℝ = Q * R` with `Q ∈ Matrix.unitaryGroup (Fin N) ℝ`, `R.IsUpperTrapezoidal`,
nonnegative diagonal entries, and greedy residual dominance ensuring that at each pivot step `k`,
 every column `j ≥ k` has trailing residual Euclidean norm squared bounded by `R k k ^ 2`. -/
def IsGreedyCPQR {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (P : Equiv.Perm (Fin M)) (Q : Matrix (Fin N) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  Q ∈ Matrix.unitaryGroup (Fin N) ℝ ∧
    R.IsUpperTrapezoidal ∧
    (∀ (i : Fin N) (j : Fin M), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
    (∀ (i : Fin N) (j k : Fin M), (i : ℕ) = (k : ℕ) → k ≤ j →
      (∑ r : Fin N, if (k : ℕ) ≤ (r : ℕ) then R r j ^ 2 else 0) ≤ R i k ^ 2) ∧
    A * P.permMatrix ℝ = Q * R

/-- Definitional expansion of `IsGreedyCPQR`. -/
theorem isGreedyCPQR_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (P : Equiv.Perm (Fin M)) (Q : Matrix (Fin N) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin M) ℝ) :
    IsGreedyCPQR A P Q R ↔
      Q ∈ Matrix.unitaryGroup (Fin N) ℝ ∧
        R.IsUpperTrapezoidal ∧
        (∀ (i : Fin N) (j : Fin M), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
        (∀ (i : Fin N) (j k : Fin M), (i : ℕ) = (k : ℕ) → k ≤ j →
          (∑ r : Fin N, if (k : ℕ) ≤ (r : ℕ) then R r j ^ 2 else 0) ≤ R i k ^ 2) ∧
        A * P.permMatrix ℝ = Q * R := Iff.rfl

/-- Under `IsGreedyCPQR A P Q R`, diagonal magnitudes decrease monotonically along the pivot
order: for `(i₁ : ℕ) = (k₁ : ℕ)`, `(i₂ : ℕ) = (k₂ : ℕ)`, and `k₁ ≤ k₂`, `|R i₂ k₂| ≤ |R i₁ k₁|`. -/
theorem IsGreedyCPQR.abs_diag_antitone {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {P : Equiv.Perm (Fin M)} {Q : Matrix (Fin N) (Fin N) ℝ} {R : Matrix (Fin N) (Fin M) ℝ}
    (h : IsGreedyCPQR A P Q R) {i₁ i₂ : Fin N} {k₁ k₂ : Fin M}
    (hi₁ : (i₁ : ℕ) = (k₁ : ℕ)) (hi₂ : (i₂ : ℕ) = (k₂ : ℕ)) (hle : k₁ ≤ k₂) :
    |R i₂ k₂| ≤ |R i₁ k₁| := by
  have hres := h.2.2.2.1 i₁ k₂ k₁ hi₁ hle
  have hsingle : R i₂ k₂ ^ 2 ≤ ∑ r : Fin N, if (k₁ : ℕ) ≤ (r : ℕ) then R r k₂ ^ 2 else 0 := by
    have hk : (k₁ : ℕ) ≤ (i₂ : ℕ) := hi₂ ▸ Fin.le_def.mp hle
    calc
      R i₂ k₂ ^ 2 = (if (k₁ : ℕ) ≤ (i₂ : ℕ) then R i₂ k₂ ^ 2 else 0) := by simp [hk]
      _ ≤ ∑ r : Fin N, if (k₁ : ℕ) ≤ (r : ℕ) then R r k₂ ^ 2 else 0 :=
        Finset.single_le_sum (f := fun r : Fin N ↦ if (k₁ : ℕ) ≤ (r : ℕ) then R r k₂ ^ 2 else 0)
          (fun r _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₂)
  have hsq : |R i₂ k₂| ^ 2 ≤ |R i₁ k₁| ^ 2 := by
    rw [sq_abs, sq_abs]; exact hsingle.trans hres
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq

/-- Constructive existence of a full rectangular greedy column-pivoted QR factorization for every
real matrix `A : Matrix (Fin N) (Fin M) ℝ` (covering all `N, M : ℕ`, including `N < M`). -/
theorem exists_greedy_cpqr {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ (P : Equiv.Perm (Fin M)) (Q : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ),
      IsGreedyCPQR A P Q R := by
  induction M generalizing N with
  | zero =>
    refine ⟨1, 1, A, Submonoid.one_mem _, Matrix.isUpperTrapezoidal_iff.mpr fun _ j ↦ Fin.elim0 j,
      fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j, ?_⟩
    simp
  | succ M ih =>
    cases N with
    | zero =>
      refine ⟨1, 1, A, Submonoid.one_mem _, Matrix.isUpperTrapezoidal_iff.mpr fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      simp
    | succ N =>
      let colNormSq : Fin (M + 1) → ℝ := fun j ↦ ∑ r : Fin (N + 1), A r j ^ 2
      obtain ⟨j_max, -, hj_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty colNormSq
      have hcol_le : ∀ j : Fin (M + 1), colNormSq j ≤ colNormSq j_max := fun j ↦
        hj_max ▸ Finset.le_sup' colNormSq (Finset.mem_univ j)
      let P₀ : Equiv.Perm (Fin (M + 1)) := Equiv.swap 0 j_max
      let A₀ : Matrix (Fin (N + 1)) (Fin (M + 1)) ℝ := A * P₀.permMatrix ℝ
      have hA₀_col0 : ∀ r : Fin (N + 1), A₀ r 0 = A r j_max := fun r ↦ by
        rw [show A₀ = A * P₀.permMatrix ℝ from rfl, mul_permMatrix_apply]
        simp [P₀]
      obtain ⟨U₀, hU₀, hU₀_col⟩ :=
        exists_orthogonal_transpose_mulVec_eq_norm (fun r ↦ A₀ r 0)
      let M₀ : Matrix (Fin (N + 1)) (Fin (M + 1)) ℝ := U₀ᵀ * A₀
      let B₁ : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ M₀ i.succ j.succ
      obtain ⟨P₁, Q₁, R₁, hQ₁, hR₁_trap, hR₁_diag, hR₁_greedy, hB₁⟩ := ih B₁
      let P : Equiv.Perm (Fin (M + 1)) := liftColPerm P₁ * P₀
      have hP_mat : P.permMatrix ℝ = P₀.permMatrix ℝ * (liftColPerm P₁).permMatrix ℝ :=
        Matrix.permMatrix_mul (liftColPerm P₁) P₀
      let Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := U₀ * liftOrthogonal Q₁
      have hQ : Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ :=
        Submonoid.mul_mem _ hU₀ (liftOrthogonal_mem_unitaryGroup hQ₁)
      let R : Matrix (Fin (N + 1)) (Fin (M + 1)) ℝ := Qᵀ * (A * P.permMatrix ℝ)
      have hR_eq : R = (liftOrthogonal Q₁)ᵀ * (M₀ * (liftColPerm P₁).permMatrix ℝ) := by
        simp only [R, Q, M₀, A₀, hP_mat, Matrix.transpose_mul, Matrix.mul_assoc]
      have hM₀_col0 : ∀ r : Fin (N + 1), M₀ r 0 =
          (‖WithLp.toLp 2 (fun s ↦ A₀ s 0)‖ • Pi.single (0 : Fin (N + 1)) (1 : ℝ)) r :=
        fun r ↦ by simpa [M₀, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun hU₀_col r
      have hMP_col0 : ∀ r : Fin (N + 1), (M₀ * (liftColPerm P₁).permMatrix ℝ) r 0 = M₀ r 0 :=
        fun r ↦ by rw [mul_permMatrix_apply]; simp [liftColPerm]
      have hMP_succ : ∀ (r : Fin (N + 1)) (j : Fin M),
          (M₀ * (liftColPerm P₁).permMatrix ℝ) r j.succ = M₀ r (P₁.symm j).succ := fun r j ↦ by
        rw [mul_permMatrix_apply]; simp [liftColPerm]
      have hR_00 : R 0 0 = ‖WithLp.toLp 2 (fun s ↦ A₀ s 0)‖ := by
        rw [hR_eq, liftOrthogonal_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hMP_col0, hM₀_col0]
      have hR_succ_0 : ∀ i : Fin N, R i.succ 0 = 0 := fun i ↦ by
        rw [hR_eq, liftOrthogonal_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hMP_col0, hM₀_col0]
      have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.mem_unitaryGroup_iff'.mp hQ₁
      have hQ₁B₁ : Q₁ᵀ * (B₁ * P₁.permMatrix ℝ) = R₁ := by
        rw [hB₁, ← Matrix.mul_assoc, hQ₁_orth, Matrix.one_mul]
      have hR_succ_succ : ∀ (i : Fin N) (j : Fin M), R i.succ j.succ = R₁ i j := fun i j ↦ by
        rw [← hQ₁B₁, hR_eq, liftOrthogonal_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftOrthogonal_succ_zero, zero_mul, zero_add, liftOrthogonal_succ_succ,
          hMP_succ]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_permMatrix_apply]; rfl
      have hQ_orth_right : Q * Qᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.mem_unitaryGroup_iff.mp hQ
      have hQ_orth_left : Qᵀ * Q = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.mem_unitaryGroup_iff'.mp hQ
      have hAP_eq : A * P.permMatrix ℝ = Q * R := by
        dsimp only [R]
        rw [← Matrix.mul_assoc, hQ_orth_right, Matrix.one_mul]
      have hcol_iso : ∀ j : Fin (M + 1),
          (∑ r : Fin (N + 1), R r j ^ 2) = colNormSq (P.symm j) := fun j ↦ by
        have hcol : (fun r ↦ (A * P.permMatrix ℝ) r j) = Q *ᵥ (fun r ↦ R r j) := by
          ext r
          have hentry := congrFun (congrFun hAP_eq r) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hentry
        have hdot : (Q *ᵥ fun r ↦ R r j) ⬝ᵥ (Q *ᵥ fun r ↦ R r j) =
            (fun r ↦ R r j) ⬝ᵥ (fun r ↦ R r j) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ_orth_left, Matrix.vecMul_one]
        calc
          ∑ r : Fin (N + 1), R r j ^ 2 = (fun r ↦ R r j) ⬝ᵥ (fun r ↦ R r j) := by
            simp [dotProduct, sq]
          _ = (Q *ᵥ fun r ↦ R r j) ⬝ᵥ (Q *ᵥ fun r ↦ R r j) := hdot.symm
          _ = ∑ r : Fin (N + 1), (A * P.permMatrix ℝ) r j ^ 2 := by
            rw [← hcol]; simp [dotProduct, sq]
          _ = colNormSq (P.symm j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_permMatrix_apply]
      have hR_00_sq : R 0 0 ^ 2 = colNormSq j_max := by
        rw [hR_00, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs, hA₀_col0]
      refine ⟨P, Q, R, hQ, ?_, ?_, ?_, hAP_eq⟩
      · rw [Matrix.isUpperTrapezoidal_iff]
        intro i j hji
        cases i using Fin.cases with
        | zero => simp at hji
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact hR_succ_0 i'
          | succ j' =>
            rw [hR_succ_succ]
            exact Matrix.isUpperTrapezoidal_iff.mp hR₁_trap i' j' (Nat.succ_lt_succ_iff.mp hji)
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rw [hR_00]; exact norm_nonneg _
          | succ _ => simp at hij
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' => rw [hR_succ_succ]; exact hR₁_diag i' j' (Nat.succ.inj hij)
      · intro i j k hik hkj
        cases k using Fin.cases with
        | zero =>
          have hi0 : i = 0 := Fin.ext (by simpa using hik)
          subst hi0
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
          rw [hcol_iso j, hR_00_sq]
          exact hcol_le (P.symm j)
        | succ k' =>
          cases i using Fin.cases with
          | zero => simp at hik
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact absurd hkj (by simp)
            | succ j' =>
              have hik' : (i' : ℕ) = (k' : ℕ) := Nat.succ.inj hik
              have hkj' : k' ≤ j' := Fin.succ_le_succ_iff.mp hkj
              rw [Fin.sum_univ_succ]
              have h0 : ¬ ((k'.succ : ℕ) ≤ (0 : Fin (N + 1))) := by simp
              rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h0 hc), zero_add]
              simp only [Fin.val_succ, Nat.succ_le_succ_iff, hR_succ_succ]
              exact hR₁_greedy i' j' k' hik' hkj'

/-- Thin oversampled (`M ≤ N`) column-pivoted rank-revealing QR specification:
`Q : Matrix (Fin N) (Fin M) ℝ` has orthonormal columns (`Q.IsUnitaryCols`), `R : Matrix (Fin M)
(Fin M) ℝ` is upper triangular with nonnegative diagonal entries, greedy residual bounds hold at
every pivot step `k` (`∑_{r ≥ k} R_{r,j}^2 ≤ R_{k,k}^2` for `k ≤ j`), and `A * P.permMatrix ℝ =
Q * R`. -/
def IsThinCPQR {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (P : Equiv.Perm (Fin M)) (Q : Matrix (Fin N) (Fin M) ℝ)
    (R : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  Q.IsUnitaryCols ∧
    R.IsUpperTriangular ∧
    (∀ k : Fin M, 0 ≤ R k k) ∧
    (∀ k j : Fin M, k ≤ j →
      (∑ r : Fin M, if k ≤ r then R r j ^ 2 else 0) ≤ R k k ^ 2) ∧
    A * P.permMatrix ℝ = Q * R

/-- Definitional expansion of `IsThinCPQR`. -/
theorem isThinCPQR_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (P : Equiv.Perm (Fin M)) (Q : Matrix (Fin N) (Fin M) ℝ)
    (R : Matrix (Fin M) (Fin M) ℝ) :
    IsThinCPQR A P Q R ↔
      Q.IsUnitaryCols ∧
        R.IsUpperTriangular ∧
        (∀ k : Fin M, 0 ≤ R k k) ∧
        (∀ k j : Fin M, k ≤ j →
          (∑ r : Fin M, if k ≤ r then R r j ^ 2 else 0) ≤ R k k ^ 2) ∧
        A * P.permMatrix ℝ = Q * R := Iff.rfl

/-- Under `IsThinCPQR A P Q R`, diagonal magnitudes are nonincreasing:
`i ≤ j → |R j j| ≤ |R i i|`. -/
theorem IsThinCPQR.abs_diag_antitone {N M : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {P : Equiv.Perm (Fin M)} {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (h : IsThinCPQR A P Q R) {i j : Fin M} (hij : i ≤ j) :
    |R j j| ≤ |R i i| := by
  have hres := h.2.2.2.1 i j hij
  have hsingle : R j j ^ 2 ≤ ∑ r : Fin M, if i ≤ r then R r j ^ 2 else 0 := by
    calc
      R j j ^ 2 = (if i ≤ j then R j j ^ 2 else 0) := by simp [hij]
      _ ≤ ∑ r : Fin M, if i ≤ r then R r j ^ 2 else 0 :=
        Finset.single_le_sum (f := fun r : Fin M ↦ if i ≤ r then R r j ^ 2 else 0)
          (fun r _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j)
  have hsq : |R j j| ^ 2 ≤ |R i i| ^ 2 := by
    rw [sq_abs, sq_abs]; exact hsingle.trans hres
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq

/-- Constructive existence of a thin column-pivoted rank-revealing QR factorization
`A * P.permMatrix ℝ = Q * R` for every `A : Matrix (Fin N) (Fin M) ℝ` in the oversampled regime
`M ≤ N`, with `Q.IsUnitaryCols`, `R.IsUpperTriangular`, greedy residual bounds, and nonincreasing
diagonal magnitudes `|R j j| ≤ |R i i|` (`i ≤ j`). -/
theorem exists_cpqr {N M : ℕ} (hMN : M ≤ N) (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ (P : Equiv.Perm (Fin M)) (Q : Matrix (Fin N) (Fin M) ℝ) (R : Matrix (Fin M) (Fin M) ℝ),
      IsThinCPQR A P Q R ∧ ∀ i j : Fin M, i ≤ j → |R j j| ≤ |R i i| := by
  obtain ⟨P, Qfull, Rfull, hQfull, hR_trap, hR_diag, hR_greedy, hAP⟩ := exists_greedy_cpqr A
  let Q : Matrix (Fin N) (Fin M) ℝ := Qfull.submatrix id (Fin.castLE hMN)
  let R : Matrix (Fin M) (Fin M) ℝ := Rfull.submatrix (Fin.castLE hMN) id
  have hQ_cols : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    have hQQ : (Qfullᴴ * Qfull) (Fin.castLE hMN i) (Fin.castLE hMN j) =
        (1 : Matrix (Fin N) (Fin N) ℝ) (Fin.castLE hMN i) (Fin.castLE hMN j) := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQfull]
    simpa only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using hQQ
  have hR_tri : R.IsUpperTriangular := fun i j hji ↦
    Matrix.isUpperTrapezoidal_iff.mp hR_trap (Fin.castLE hMN i) j
      (show (j : ℕ) < ((Fin.castLE hMN i : Fin N) : ℕ) from hji)
  have hR_nonneg : ∀ k : Fin M, 0 ≤ R k k := fun k ↦ hR_diag (Fin.castLE hMN k) k rfl
  have hR_res : ∀ k j : Fin M, k ≤ j →
      (∑ r : Fin M, if k ≤ r then R r j ^ 2 else 0) ≤ R k k ^ 2 := fun k j hkj ↦ by
    have hg := hR_greedy (Fin.castLE hMN k) j k rfl hkj
    refine le_trans ?_ hg
    have hinj : Function.Injective (Fin.castLE hMN) := Fin.castLE_injective hMN
    calc
      (∑ r : Fin M, if k ≤ r then R r j ^ 2 else 0)
        = ∑ r ∈ Finset.univ.image (Fin.castLE hMN),
            if (k : ℕ) ≤ (r : ℕ) then Rfull r j ^ 2 else 0 := by
          rw [Finset.sum_image fun a _ b _ hab ↦ hinj hab]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [R, Matrix.submatrix_apply, id_eq, Fin.val_castLE]
          rfl
      _ ≤ ∑ r : Fin N, if (k : ℕ) ≤ (r : ℕ) then Rfull r j ^ 2 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ by
          split_ifs <;> positivity
  have hAP_thin : A * P.permMatrix ℝ = Q * R := by
    rw [hAP]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hMN) ⊆ (Finset.univ : Finset (Fin N)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hMN hab]; rfl
    · intro r _ hr
      have hrM : M ≤ (r : ℕ) := by
        by_contra hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [Matrix.isUpperTrapezoidal_iff.mp hR_trap r j (lt_of_lt_of_le j.isLt hrM), mul_zero]
  have hthin : IsThinCPQR A P Q R := ⟨hQ_cols, hR_tri, hR_nonneg, hR_res, hAP_thin⟩
  exact ⟨P, Q, R, hthin, fun i j hij ↦ hthin.abs_diag_antitone hij⟩

/-- Finite set of pivot indices passing the relative CPQR diagonal threshold
$\{k \in \mathrm{Fin}\,M \mid \tau \le |R_{k,k}| / |R_{0,0}|\}$. -/
noncomputable def cpqrThresholdSet {M : ℕ} [NeZero M] (R : Matrix (Fin M) (Fin M) ℝ)
    (τ : ℝ) : Finset (Fin M) :=
  @Finset.filter (Fin M) (fun k : Fin M ↦ τ ≤ |R k k| / |R 0 0|)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `cpqrThresholdSet`. -/
@[simp, grind =]
theorem mem_cpqrThresholdSet_iff {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} {k : Fin M} :
    k ∈ cpqrThresholdSet R τ ↔ τ ≤ |R k k| / |R 0 0| := by
  unfold cpqrThresholdSet
  exact @Finset.mem_filter (Fin M) (fun k : Fin M ↦ τ ≤ |R k k| / |R 0 0|)
    (Classical.decPred _) Finset.univ k |>.trans (and_iff_right (Finset.mem_univ k))

/-- When `R 0 0 ≠ 0` and `τ ≤ 1`, index `0` belongs to `cpqrThresholdSet R τ`. -/
theorem zero_mem_cpqrThresholdSet {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ1 : τ ≤ 1) :
    (0 : Fin M) ∈ cpqrThresholdSet R τ := by
  rw [mem_cpqrThresholdSet_iff, div_self (abs_ne_zero.mpr hR0)]
  exact hτ1

/-- Consequently, `cpqrThresholdSet R τ` is nonempty whenever `R 0 0 ≠ 0` and `τ ≤ 1`. -/
theorem cpqrThresholdSet_nonempty {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ1 : τ ≤ 1) :
    (cpqrThresholdSet R τ).Nonempty :=
  ⟨0, zero_mem_cpqrThresholdSet hR0 hτ1⟩

/-- Downward closure of `cpqrThresholdSet R τ` when diagonal magnitudes are antitone. -/
theorem mem_cpqrThresholdSet_of_le {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} (hanti : ∀ i j : Fin M, i ≤ j → |R j j| ≤ |R i i|)
    {i j : Fin M} (hij : i ≤ j) (hj : j ∈ cpqrThresholdSet R τ) :
    i ∈ cpqrThresholdSet R τ := by
  rw [mem_cpqrThresholdSet_iff] at hj ⊢
  exact hj.trans (div_le_div_of_nonneg_right (hanti i j hij) (abs_nonneg _))

/-- Adaptive CPQR effective dimension $K \in \{0, \dots, M\}$, defined for `[NeZero M]`
as `(cpqrThresholdSet R τ).max' ... + 1` when `cpqrThresholdSet R τ` is nonempty and `0` otherwise.
In 1-based indexing $k \in \{1, \dots, M\}$, `max' + 1` equals $\max\{k \mid |R_{kk}| / |R_{11}|
\ge \tau_{\mathrm{QR}}\}$. -/
noncomputable def cpqrEffectiveDim {M : ℕ} [NeZero M] (R : Matrix (Fin M) (Fin M) ℝ)
    (τ : ℝ) : ℕ :=
  if hne : (cpqrThresholdSet R τ).Nonempty then
    ((cpqrThresholdSet R τ).max' hne : ℕ) + 1
  else 0

/-- Definitional formula for `cpqrEffectiveDim`. -/
theorem cpqrEffectiveDim_def {M : ℕ} [NeZero M] (R : Matrix (Fin M) (Fin M) ℝ) (τ : ℝ) :
    cpqrEffectiveDim R τ =
      if hne : (cpqrThresholdSet R τ).Nonempty then
        ((cpqrThresholdSet R τ).max' hne : ℕ) + 1
      else 0 := rfl

/-- On `R 0 0 ≠ 0` and `τ ≤ 1`, `cpqrEffectiveDim R τ` equals `max' + 1`. -/
theorem cpqrEffectiveDim_eq_max_add_one {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ1 : τ ≤ 1) :
    cpqrEffectiveDim R τ =
      (((cpqrThresholdSet R τ).max' (cpqrThresholdSet_nonempty hR0 hτ1) : Fin M) : ℕ) + 1 := by
  rw [cpqrEffectiveDim_def]
  split_ifs with hne
  · rfl
  · exact False.elim (hne (cpqrThresholdSet_nonempty hR0 hτ1))

/-- `cpqrEffectiveDim R τ` never exceeds the candidate dimension `M`. -/
theorem cpqrEffectiveDim_le {M : ℕ} [NeZero M] (R : Matrix (Fin M) (Fin M) ℝ) (τ : ℝ) :
    cpqrEffectiveDim R τ ≤ M := by
  rw [cpqrEffectiveDim_def]
  split_ifs with hne
  · exact Nat.succ_le_of_lt ((cpqrThresholdSet R τ).max' hne).isLt
  · exact Nat.zero_le M

/-- Under `R 0 0 ≠ 0` and `τ ≤ 1`, `1 ≤ cpqrEffectiveDim R τ`. -/
theorem one_le_cpqrEffectiveDim {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ1 : τ ≤ 1) :
    1 ≤ cpqrEffectiveDim R τ := by
  rw [cpqrEffectiveDim_eq_max_add_one hR0 hτ1]
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- Every retained index `k < cpqrEffectiveDim R τ` satisfies `τ * |R 0 0| ≤ |R k k|` when
diagonal magnitudes of `R` are antitone, while every discarded index `k ≥ cpqrEffectiveDim R τ`
satisfies `|R k k| < τ * |R 0 0|`. -/
theorem cpqrEffectiveDim_threshold_bounds {M : ℕ} [NeZero M] {R : Matrix (Fin M) (Fin M) ℝ}
    {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ1 : τ ≤ 1)
    (hanti : ∀ i j : Fin M, i ≤ j → |R j j| ≤ |R i i|) :
    (∀ k : Fin M, (k : ℕ) < cpqrEffectiveDim R τ → τ * |R 0 0| ≤ |R k k|) ∧
      (∀ k : Fin M, cpqrEffectiveDim R τ ≤ (k : ℕ) → |R k k| < τ * |R 0 0|) := by
  have hpos0 : 0 < |R 0 0| := abs_pos.mpr hR0
  set hne := cpqrThresholdSet_nonempty hR0 hτ1
  set k_max := (cpqrThresholdSet R τ).max' hne
  have hk_max_mem : k_max ∈ cpqrThresholdSet R τ := Finset.max'_mem _ hne
  have hK : cpqrEffectiveDim R τ = (k_max : ℕ) + 1 := cpqrEffectiveDim_eq_max_add_one hR0 hτ1
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkle : k ≤ k_max := Fin.le_def.mpr (Nat.lt_succ_iff.mp (by rw [hK] at hk; exact hk))
    have hk_mem := mem_cpqrThresholdSet_of_le hanti hkle hk_max_mem
    exact (le_div_iff₀ hpos0).mp (mem_cpqrThresholdSet_iff.mp hk_mem)
  · have hk_not : k ∉ cpqrThresholdSet R τ := fun hmem ↦ by
      have hle : (k : ℕ) ≤ (k_max : ℕ) := Fin.le_def.mpr (Finset.le_max' _ k hmem)
      omega
    rw [mem_cpqrThresholdSet_iff, not_le] at hk_not
    exact (div_lt_iff₀ hpos0).mp hk_not

/-- Leading $K \times K$ upper-triangular submatrix $\mathsf{R}_K$ of an upper-triangular
`R : Matrix (Fin M) (Fin M) ℝ` for $K \le M$, shown to be upper triangular with diagonal bounded
below by $\tau |R_{0,0}| > 0$ and therefore invertible (`IsUnit R_K`). -/
theorem isUnit_leading_of_cpqrEffectiveDim {M : ℕ} [NeZero M]
    {R : Matrix (Fin M) (Fin M) ℝ} (hR_tri : R.IsUpperTriangular)
    (hanti : ∀ i j : Fin M, i ≤ j → |R j j| ≤ |R i i|)
    {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let K := cpqrEffectiveDim R τ
    let hKM : K ≤ M := cpqrEffectiveDim_le R τ
    let R_K : Matrix (Fin K) (Fin K) ℝ := R.submatrix (Fin.castLE hKM) (Fin.castLE hKM)
    R_K.IsUpperTriangular ∧
      (∀ j : Fin K, τ * |R 0 0| ≤ |R_K j j| ∧ 0 < |R_K j j|) ∧
      IsUnit R_K := by
  dsimp only
  set K := cpqrEffectiveDim R τ
  have hKM : K ≤ M := cpqrEffectiveDim_le R τ
  set R_K : Matrix (Fin K) (Fin K) ℝ := R.submatrix (Fin.castLE hKM) (Fin.castLE hKM)
  have htri_K : R_K.IsUpperTriangular := fun i j hji ↦
    hR_tri (show Fin.castLE hKM j < Fin.castLE hKM i by
      simp only [Fin.lt_def, Fin.val_castLE] at hji ⊢; exact hji)
  have hpos_prod : 0 < τ * |R 0 0| := mul_pos hτ0 (abs_pos.mpr hR0)
  have hbounds := (cpqrEffectiveDim_threshold_bounds hR0 hτ1 hanti).1
  have hdiag : ∀ j : Fin K, τ * |R 0 0| ≤ |R_K j j| ∧ 0 < |R_K j j| := fun j ↦ by
    have hle : τ * |R 0 0| ≤ |R_K j j| := hbounds (Fin.castLE hKM j) j.isLt
    exact ⟨hle, hpos_prod.trans_le hle⟩
  refine ⟨htri_K, hdiag, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri_K, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_ne_zero.mp (hdiag j).2.ne'

section TailBoundCPQR
open scoped Matrix.Norms.L2Operator

/-- Quantitative spectral-norm tail bound for greedy column-pivoted QR: for any `IsThinCPQR A P Q R`
and `K ≤ M`, let `Q_K : Matrix (Fin N) (Fin K) ℝ` be the first `K` columns of `Q`. If `K = M`,
`(1 - Q_K * Q_Kᵀ) * A = 0` (`‖(1 - Q_K * Q_Kᵀ) * A‖ = 0`); if `K < M` (`hKM_lt`), every trailing
column `j ≥ K` has residual norm squared at most `R ⟨K, hKM_lt⟩ ⟨K, hKM_lt⟩ ^ 2`, giving
`‖(1 - Q_K * Q_Kᵀ) * A‖ ≤ √(M - K) * |R ⟨K, hKM_lt⟩ ⟨K, hKM_lt⟩|`. Combined with
`K = cpqrEffectiveDim R τ`, this yields `‖(1 - Q_K * Q_Kᵀ) * A‖ ≤ √(M - K) * (τ * |R 0 0|)`. -/
theorem opNorm_sub_proj_le_of_isThinCPQR {N M K : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {P : Equiv.Perm (Fin M)} {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hcpqr : IsThinCPQR A P Q R) (hKM : K ≤ M) :
    let Q_K : Matrix (Fin N) (Fin K) ℝ := Q.submatrix id (Fin.castLE hKM)
    (K = M → (1 - Q_K * Q_Kᵀ) * A = 0 ∧ ‖(1 - Q_K * Q_Kᵀ) * A‖ = 0) ∧
      (∀ hlt : K < M,
        ‖(1 - Q_K * Q_Kᵀ) * A‖ ≤
          Real.sqrt (M - K : ℝ) * |R ⟨K, hlt⟩ ⟨K, hlt⟩|) := by
  dsimp only
  set Q_K : Matrix (Fin N) (Fin K) ℝ := Q.submatrix id (Fin.castLE hKM)
  obtain ⟨hQ_cols, hR_tri, -, hR_greedy, hAP⟩ := hcpqr
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ_cols
  have hQKT_Q : ∀ (i : Fin K) (r : Fin M), (Q_Kᵀ * Q) i r = if (i : ℕ) = (r : ℕ) then 1 else 0 :=
    fun i r ↦ by
      have hentry := congrFun (congrFun hQTQ (Fin.castLE hKM i)) r
      simpa only [Q_K, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using hentry
  have hproj_Q : ((1 - Q_K * Q_Kᵀ) * Q) =
      Matrix.of fun p (r : Fin M) ↦ if K ≤ (r : ℕ) then Q p r else 0 := by
    ext p r
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.sub_apply, Matrix.of_apply]
    have hmul : (Q_K * (Q_Kᵀ * Q)) p r = if (r : ℕ) < K then Q p r else 0 := by
      rw [Matrix.mul_apply]
      simp_rw [hQKT_Q]
      by_cases hrK : (r : ℕ) < K
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hrK)), Finset.sum_eq_single ⟨r, hrK⟩]
        · simp [Q_K]
        · intro i _ hi
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi (Fin.ext (by simpa using h)))), mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrK h))]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [ite_eq_right_iff.mpr (by intro h; omega), mul_zero]
    rw [hmul]
    by_cases hKr : K ≤ (r : ℕ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hKr)),
        ite_eq_right_iff.mpr (by intro h; omega), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hKr h)),
        ite_eq_left_iff.mpr (by intro h; omega), sub_self]
  have htail_AP : (1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ) =
      Q * Matrix.of fun (r : Fin M) (j : Fin M) ↦ if K ≤ (r : ℕ) then R r j else 0 := by
    rw [hAP, ← Matrix.mul_assoc, hproj_Q]
    ext p j; simp only [Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  have hP_inv : P.permMatrix ℝ * (P⁻¹).permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hA_recover : (1 - Q_K * Q_Kᵀ) * A =
      ((1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)) * (P⁻¹).permMatrix ℝ := by
    simp only [Matrix.mul_assoc, hP_inv, Matrix.mul_one]
  refine ⟨fun hEq ↦ ?_, fun hlt ↦ ?_⟩
  · have hzero_R : (Matrix.of fun (r : Fin M) (j : Fin M) ↦
        if K ≤ (r : ℕ) then R r j else 0) = 0 := by
      ext r j; simp [show ¬ (K ≤ (r : ℕ)) by omega]
    have h0 : (1 - Q_K * Q_Kᵀ) * A = 0 := by
      rw [hA_recover, htail_AP, hzero_R, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨h0, by rw [h0, norm_zero]⟩
  · set R_tail : Matrix (Fin M) (Fin M) ℝ :=
      Matrix.of fun r j ↦ if K ≤ (r : ℕ) then R r j else 0
    have hQ_iso : ∀ v : EuclideanSpace ℝ (Fin M), ‖Q.toEuclideanLin v‖ = ‖v‖ := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQTQ, Matrix.vecMul_one]
    have hQR_norm : ‖Q * R_tail‖ = ‖R_tail‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R_tail) fun v ↦ ?_
        have hact :
            ((Q * R_tail).toEuclideanLin v) = Q.toEuclideanLin (R_tail.toEuclideanLin v) := by
          ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        change ‖(Q * R_tail).toEuclideanLin v‖ ≤ ‖R_tail‖ * ‖v‖
        rw [hact, hQ_iso]
        exact R_tail.l2_opNorm_mulVec v
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Q * R_tail)) fun v ↦ ?_
        have hact :
            ((Q * R_tail).toEuclideanLin v) = Q.toEuclideanLin (R_tail.toEuclideanLin v) := by
          ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        change ‖R_tail.toEuclideanLin v‖ ≤ ‖Q * R_tail‖ * ‖v‖
        rw [← hQ_iso (R_tail.toEuclideanLin v), ← hact]
        exact (Q * R_tail).l2_opNorm_mulVec v
    have hfrob := (R_tail.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul).1
    have hsum_cols : (∑ r : Fin M, ∑ j : Fin M, ‖R_tail r j‖ ^ 2) ≤
        (M - K : ℝ) * R ⟨K, hlt⟩ ⟨K, hlt⟩ ^ 2 := by
      rw [Finset.sum_comm]
      have hsplit : ∀ j : Fin M, (∑ r : Fin M, ‖R_tail r j‖ ^ 2) =
          if K ≤ (j : ℕ) then ∑ r : Fin M, if K ≤ (r : ℕ) then R r j ^ 2 else 0 else 0 := by
        intro j
        by_cases hKj : K ≤ (j : ℕ)
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hKj))]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [R_tail, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
          split_ifs <;> simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hKj h))]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp only [R_tail, Matrix.of_apply]
          split_ifs with hKr
          · rw [hR_tri (show j < r from Fin.lt_def.mpr (by omega)), norm_zero, zero_pow two_ne_zero]
          · simp
      simp_rw [hsplit]
      let S_tail : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ K ≤ (j : ℕ)
      have hcard_S : S_tail.card = M - K := by
        have hbij : S_tail.card = (Finset.Ico K M).card := by
          refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_)
            (fun a _ b _ hab ↦ Fin.ext hab) (fun m hm ↦ ?_)
          · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
          · obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
            exact ⟨⟨m, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      calc
        (∑ j : Fin M, if K ≤ (j : ℕ) then ∑ r : Fin M, if K ≤ (r : ℕ) then R r j ^ 2 else 0 else 0)
          = ∑ j ∈ S_tail, ∑ r : Fin M, if K ≤ (r : ℕ) then R r j ^ 2 else 0 := by
            rw [Finset.sum_filter]
        _ ≤ ∑ _j ∈ S_tail, R ⟨K, hlt⟩ ⟨K, hlt⟩ ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hKj : (⟨K, hlt⟩ : Fin M) ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
            simpa [Fin.le_def] using hR_greedy ⟨K, hlt⟩ j hKj
        _ = (M - K : ℝ) * R ⟨K, hlt⟩ ⟨K, hlt⟩ ^ 2 := by
            rw [Finset.sum_const, hcard_S, nsmul_eq_mul, Nat.cast_sub hKM]
    have hmul_sub : ‖(1 - Q_K * Q_Kᵀ) * A‖ ≤
        ‖(1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)‖ * ‖(P⁻¹).permMatrix ℝ‖ := by
      rw [hA_recover]
      exact Matrix.l2_opNorm_mul ((1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)) ((P⁻¹).permMatrix ℝ)
    calc
      ‖(1 - Q_K * Q_Kᵀ) * A‖
        ≤ ‖(1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)‖ * ‖(P⁻¹).permMatrix ℝ‖ := hmul_sub
      _ ≤ ‖(1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)‖ * 1 :=
        mul_le_mul_of_nonneg_left (Matrix.permMatrix_l2_opNorm_le P⁻¹) (norm_nonneg _)
      _ = ‖R_tail‖ := by rw [mul_one, htail_AP, hQR_norm]
      _ ≤ Real.sqrt (∑ r : Fin M, ∑ j : Fin M, ‖R_tail r j‖ ^ 2) := hfrob
      _ ≤ Real.sqrt ((M - K : ℝ) * R ⟨K, hlt⟩ ⟨K, hlt⟩ ^ 2) := Real.sqrt_le_sqrt hsum_cols
      _ = Real.sqrt (M - K : ℝ) * |R ⟨K, hlt⟩ ⟨K, hlt⟩| := by
        rw [Real.sqrt_mul (sub_nonneg.mpr (Nat.cast_le.mpr hKM)), Real.sqrt_sq_eq_abs]

/-- Threshold corollary of `opNorm_sub_proj_le_of_isThinCPQR`: at the adaptive effective rank
`K = cpqrEffectiveDim R τ` (`[NeZero M]`, `R 0 0 ≠ 0`, `0 < τ ≤ 1`),
`‖(1 - Q_K * Q_Kᵀ) * A‖ ≤ √(M - K) * (τ * |R 0 0|)` unconditionally for all `K ≤ M`
(vanishing when `K = M`). -/
theorem opNorm_sub_proj_le_of_cpqrEffectiveDim {N M : ℕ} [NeZero M]
    {A : Matrix (Fin N) (Fin M) ℝ} {P : Equiv.Perm (Fin M)}
    {Q : Matrix (Fin N) (Fin M) ℝ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hcpqr : IsThinCPQR A P Q R) {τ : ℝ} (hR0 : R 0 0 ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let K := cpqrEffectiveDim R τ
    let hKM : K ≤ M := cpqrEffectiveDim_le R τ
    let Q_K : Matrix (Fin N) (Fin K) ℝ := Q.submatrix id (Fin.castLE hKM)
    ‖(1 - Q_K * Q_Kᵀ) * A‖ ≤ Real.sqrt (M - K : ℝ) * (τ * |R 0 0|) := by
  dsimp only
  set K := cpqrEffectiveDim R τ
  have hKM : K ≤ M := cpqrEffectiveDim_le R τ
  obtain ⟨heq0, hlt_bound⟩ := opNorm_sub_proj_le_of_isThinCPQR hcpqr hKM
  rcases eq_or_lt_of_le hKM with hEq | hlt
  · rw [(heq0 hEq).2]
    have hpos : 0 ≤ Real.sqrt (M - K : ℝ) * (τ * |R 0 0|) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hτ0.le (abs_nonneg _))
    exact hpos
  · have hdisc := (cpqrEffectiveDim_threshold_bounds hR0 hτ1
      (fun i j hij ↦ hcpqr.abs_diag_antitone hij)).2 ⟨K, hlt⟩ (le_rfl)
    exact (hlt_bound hlt).trans
      (mul_le_mul_of_nonneg_left hdisc.le (Real.sqrt_nonneg _))

/-- General-`N, M` spectral-norm tail bound for `IsGreedyCPQR A P Q R`: for any `K ≤ min N M`,
let `Q_K : Matrix (Fin N) (Fin K) ℝ` be the first `K` columns of `Q ∈ O(N)`. Whenever `K < N` and
`K < M`, `‖(1 - Q_K * Q_Kᵀ) * A‖ ≤ √(M - K) * |R ⟨K, _⟩ ⟨K, _⟩|`. -/
theorem opNorm_sub_proj_le_of_isGreedyCPQR {N M K : ℕ} {A : Matrix (Fin N) (Fin M) ℝ}
    {P : Equiv.Perm (Fin M)} {Q : Matrix (Fin N) (Fin N) ℝ} {R : Matrix (Fin N) (Fin M) ℝ}
    (hcpqr : IsGreedyCPQR A P Q R) (hKN : K ≤ N) (hKM : K ≤ M)
    (hltN : K < N) (hltM : K < M) :
    let Q_K : Matrix (Fin N) (Fin K) ℝ := Q.submatrix id (Fin.castLE hKN)
    ‖(1 - Q_K * Q_Kᵀ) * A‖ ≤
      Real.sqrt (M - K : ℝ) * |R ⟨K, hltN⟩ ⟨K, hltM⟩| := by
  dsimp only
  set Q_K : Matrix (Fin N) (Fin K) ℝ := Q.submatrix id (Fin.castLE hKN)
  obtain ⟨hQ, hR_trap, -, hR_greedy, hAP⟩ := hcpqr
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQKT_Q : ∀ (i : Fin K) (r : Fin N), (Q_Kᵀ * Q) i r = if (i : ℕ) = (r : ℕ) then 1 else 0 :=
    fun i r ↦ by
      have hentry := congrFun (congrFun hQTQ (Fin.castLE hKN i)) r
      simpa only [Q_K, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using hentry
  have hproj_Q : ((1 - Q_K * Q_Kᵀ) * Q) =
      Matrix.of fun p (r : Fin N) ↦ if K ≤ (r : ℕ) then Q p r else 0 := by
    ext p r
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.sub_apply, Matrix.of_apply]
    have hmul : (Q_K * (Q_Kᵀ * Q)) p r = if (r : ℕ) < K then Q p r else 0 := by
      rw [Matrix.mul_apply]
      simp_rw [hQKT_Q]
      by_cases hrK : (r : ℕ) < K
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hrK)), Finset.sum_eq_single ⟨r, hrK⟩]
        · simp [Q_K]
        · intro i _ hi
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi (Fin.ext (by simpa using h)))), mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hrK h))]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [ite_eq_right_iff.mpr (by intro h; omega), mul_zero]
    rw [hmul]
    by_cases hKr : K ≤ (r : ℕ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hKr)),
        ite_eq_right_iff.mpr (by intro h; omega), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hKr h)),
        ite_eq_left_iff.mpr (by intro h; omega), sub_self]
  set R_tail : Matrix (Fin N) (Fin M) ℝ :=
    Matrix.of fun r j ↦ if K ≤ (r : ℕ) then R r j else 0
  have htail_AP : (1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ) = Q * R_tail := by
    rw [hAP, ← Matrix.mul_assoc, hproj_Q]
    ext p j; simp only [R_tail, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  have hP_inv : P.permMatrix ℝ * (P⁻¹).permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hA_recover : (1 - Q_K * Q_Kᵀ) * A =
      ((1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)) * (P⁻¹).permMatrix ℝ := by
    simp only [Matrix.mul_assoc, hP_inv, Matrix.mul_one]
  have hQR_norm : ‖Q * R_tail‖ ≤ ‖R_tail‖ := by
    have hmul : ‖Q * R_tail‖ ≤ ‖Q‖ * ‖R_tail‖ := Matrix.l2_opNorm_mul Q R_tail
    have hQ1 : ‖Q‖ ≤ 1 := by
      have : Nonempty (Fin N) := ⟨⟨K, hltN⟩⟩
      have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ = 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
      have hnormQ : ‖Q‖ = 1 := by
        have hq1 : Q = (⟨Q, hQ⟩ : unitary (Matrix (Fin N) (Fin N) ℝ)) * 1 := by simp
        calc
          ‖Q‖ = ‖((⟨Q, hQ⟩ : unitary (Matrix (Fin N) (Fin N) ℝ)) :
              Matrix (Fin N) (Fin N) ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ)‖ := congrArg norm hq1
          _ = ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ := CStarRing.norm_coe_unitary_mul _ _
          _ = 1 := h1
      exact hnormQ.le
    exact hmul.trans ((mul_le_mul_of_nonneg_right hQ1 (norm_nonneg _)).trans_eq (one_mul _))
  have hfrob := (R_tail.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul).1
  have hsum_cols : (∑ r : Fin N, ∑ j : Fin M, ‖R_tail r j‖ ^ 2) ≤
      (M - K : ℝ) * R ⟨K, hltN⟩ ⟨K, hltM⟩ ^ 2 := by
    rw [Finset.sum_comm]
    have hsplit : ∀ j : Fin M, (∑ r : Fin N, ‖R_tail r j‖ ^ 2) =
        if K ≤ (j : ℕ) then ∑ r : Fin N, if K ≤ (r : ℕ) then R r j ^ 2 else 0 else 0 := by
      intro j
      by_cases hKj : K ≤ (j : ℕ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hKj))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [R_tail, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
        split_ifs <;> simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hKj h))]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [R_tail, Matrix.of_apply]
        split_ifs with hKr
        · rw [Matrix.isUpperTrapezoidal_iff.mp hR_trap r j (by omega), norm_zero,
            zero_pow two_ne_zero]
        · simp
    simp_rw [hsplit]
    let S_tail : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ K ≤ (j : ℕ)
    have hcard_S : S_tail.card = M - K := by
      have hbij : S_tail.card = (Finset.Ico K M).card := by
        refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_)
          (fun a _ b _ hab ↦ Fin.ext hab) (fun m hm ↦ ?_)
        · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
          exact ⟨⟨m, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    calc
      (∑ j : Fin M, if K ≤ (j : ℕ) then ∑ r : Fin N, if K ≤ (r : ℕ) then R r j ^ 2 else 0 else 0)
        = ∑ j ∈ S_tail, ∑ r : Fin N, if K ≤ (r : ℕ) then R r j ^ 2 else 0 := by
          rw [Finset.sum_filter]
      _ ≤ ∑ _j ∈ S_tail, R ⟨K, hltN⟩ ⟨K, hltM⟩ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hKj : (⟨K, hltM⟩ : Fin M) ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
          exact hR_greedy ⟨K, hltN⟩ j ⟨K, hltM⟩ rfl hKj
      _ = (M - K : ℝ) * R ⟨K, hltN⟩ ⟨K, hltM⟩ ^ 2 := by
          rw [Finset.sum_const, hcard_S, nsmul_eq_mul, Nat.cast_sub hKM]
  have hmul_sub : ‖(1 - Q_K * Q_Kᵀ) * A‖ ≤
      ‖(1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)‖ * ‖(P⁻¹).permMatrix ℝ‖ := by
    rw [hA_recover]
    exact Matrix.l2_opNorm_mul ((1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)) ((P⁻¹).permMatrix ℝ)
  calc
    ‖(1 - Q_K * Q_Kᵀ) * A‖
      ≤ ‖(1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)‖ * ‖(P⁻¹).permMatrix ℝ‖ := hmul_sub
    _ ≤ ‖(1 - Q_K * Q_Kᵀ) * (A * P.permMatrix ℝ)‖ * 1 :=
      mul_le_mul_of_nonneg_left (Matrix.permMatrix_l2_opNorm_le P⁻¹) (norm_nonneg _)
    _ = ‖Q * R_tail‖ := by rw [mul_one, htail_AP]
    _ ≤ ‖R_tail‖ := hQR_norm
    _ ≤ Real.sqrt (∑ r : Fin N, ∑ j : Fin M, ‖R_tail r j‖ ^ 2) := hfrob
    _ ≤ Real.sqrt ((M - K : ℝ) * R ⟨K, hltN⟩ ⟨K, hltM⟩ ^ 2) := Real.sqrt_le_sqrt hsum_cols
    _ = Real.sqrt (M - K : ℝ) * |R ⟨K, hltN⟩ ⟨K, hltM⟩| := by
      rw [Real.sqrt_mul (sub_nonneg.mpr (Nat.cast_le.mpr hKM)), Real.sqrt_sq_eq_abs]

end TailBoundCPQR

end CPQRAndCARE

end Papers.arxiv_2608_25300
