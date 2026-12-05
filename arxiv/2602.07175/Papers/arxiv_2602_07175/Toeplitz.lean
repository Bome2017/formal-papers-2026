module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao You Chen, Ali Reza Moghaddamfar,
   Kambiz Moghaddamfar, "Factorizations of Matrices With Recursive Entries and Related Topics",
   arXiv:2602.07175 (v1), https://arxiv.org/abs/2602.07175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2602_07175.Basic

/-!
# Toeplitz Matrices, Degenerate Geometric Cases, and Determinant Evaluations

This module establishes the structural and determinant identities for unweighted Toeplitz matrices
$P_{\gamma, \delta}^{[0, 1, 0]}$ and degenerate $y + x z = 0$ geometric weighted recurrence matrices
underlying Section 4 (and the all-ones Toeplitz core of Section 3) of Xiao You Chen,
Ali Reza Moghaddamfar, and Kambiz Moghaddamfar,
*Factorizations of Matrices With Recursive Entries and Related Topics* (`arXiv:2602.07175v1`).

All ring-level results are proved over an arbitrary commutative ring `R`, with the rational
Kronecker-delta determinant specialization stated over an arbitrary field `K`.

## Main declarations

- **Diagonality, canonical Toeplitz bridges, and constant-entry special cases**:
  - `Papers.arxiv_2602_07175.isToeplitz_weightedRecMatrix_toeplitz` and
    `Papers.arxiv_2602_07175.weightedRecMatrix_toeplitz_eq_toeplitz`: identification of
    $P_{\alpha, \beta}^{[0, 1, 0]}(n)$ with the canonical `Matrix.IsToeplitz` and
    `Matrix.toeplitz` carriers.
  - `Papers.arxiv_2602_07175.isDiag_weightedRecMatrix_toeplitz_iff`: an $n \times n$
    Toeplitz matrix $P_{\gamma, \delta}^{[0, 1, 0]}(n)$ is diagonal if and only if
    $\gamma_i = 0$ and $\delta_j = 0$ for all $1 \le i, j < n$.
  - `Papers.arxiv_2602_07175.isDiag_weightedRecInfinite_toeplitz_iff`: the infinite Toeplitz
    matrix $P_{\gamma, \delta}^{[0, 1, 0]}$ is diagonal if and only if $\gamma_i = 0$ and
    $\delta_j = 0$ for all $i, j \ge 1$.
  - `Papers.arxiv_2602_07175.weightedRecMatrix_toeplitz_eq_smul_one` and
    `Papers.arxiv_2602_07175.det_weightedRecMatrix_toeplitz_of_zero_tail`: when $\gamma_0 = c$
    and the positive entries below $n$ vanish, $P_{\gamma, \delta}^{[0, 1, 0]}(n) = c I_n$ with
    determinant $c^n$.
  - `Papers.arxiv_2602_07175.weightedRecMatrix_toeplitz_const_one`: the $n \times n$ Toeplitz
    matrix with constant boundary sequences equal to `1` is the all-ones matrix $J_n$.
- **Degenerate $y + x z = 0$ geometric weighted recurrence matrices**:
  - `Papers.arxiv_2602_07175.weightedRecInfinite_geom_of_add_mul_eq_zero`: when $y + x z = 0$,
    the infinite matrix $P_{(c z^k), (c x^k)}^{[x, y, z]}$ has rank-at-most-one entries
    $c z^i x^j$.
  - `Papers.arxiv_2602_07175.det_weightedRecMatrix_geom_of_add_mul_eq_zero`: when $y + x z = 0$,
    $\det P_{(c z^k), (c x^k)}^{[x, y, z]}(n) = c^n (y + x z)^{\binom{n}{2}}$.
- **Geometric and tridiagonal Toeplitz determinants**:
  - `Papers.arxiv_2602_07175.det_weightedRecMatrix_succ_toeplitz_geom` and
    `Papers.arxiv_2602_07175.det_weightedRecMatrix_toeplitz_geom`: for geometric boundary
    sequences $\lambda_u$ and $\lambda_v$,
    $\det P_{\lambda_u, \lambda_v}^{[0, 1, 0]}(n) = (1 - u v)^{n - 1}$ for $n \ge 1$.
  - `Papers.arxiv_2602_07175.det_weightedRecMatrix_toeplitz_subSuperDiag_even`: for an even-order
    $2n \times 2n$ Toeplitz matrix supported only on the first subdiagonal ($\gamma_1 = c$) and
    first superdiagonal ($\delta_1 = d$), the determinant equals $(-c d)^n$.
  - `Papers.arxiv_2602_07175.det_weightedRecMatrix_toeplitz_kronecker_even`: specialization to
    $\gamma_i = \delta_{i, 1}$ and $\delta_i = -\delta_{i, 1} / (1 + y)^i$ for $y \neq -1$,
    giving determinant $1 / (1 + y)^n$.

## Source correspondence

- Section 1 (`Factorizations_of_Matrices.tex`, lines 67–76):
  `isToeplitz_weightedRecMatrix_toeplitz`, `weightedRecMatrix_toeplitz_eq_toeplitz`.
- Section 3, Example 2 (`Factorizations_of_Matrices.tex`, line 348):
  `weightedRecMatrix_toeplitz_const_one`.
- Section 4 (`\label{pro3}`, lines 395–409):
  `isDiag_weightedRecMatrix_toeplitz_iff`, `isDiag_weightedRecInfinite_toeplitz_iff`,
  `weightedRecMatrix_toeplitz_eq_smul_one`, `det_weightedRecMatrix_toeplitz_of_zero_tail`.
- Section 4 (`\label{cor2}`, lines 411–415, degenerate $y + x z = 0$ branch):
  `weightedRecInfinite_geom_of_add_mul_eq_zero`, `det_weightedRecMatrix_geom_of_add_mul_eq_zero`.
- Section 4 (`\label{cor3}`, line 440):
  `det_weightedRecMatrix_succ_toeplitz_geom`, `det_weightedRecMatrix_toeplitz_geom`.
- Section 4 (`\label{cor4}`, line 457):
  `det_weightedRecMatrix_toeplitz_subSuperDiag_even`,
  `det_weightedRecMatrix_toeplitz_kronecker_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07175

open Matrix

/-! ### 1. Diagonality and constant-entry special cases of Toeplitz matrices -/

section ToeplitzDiag

variable {R : Type*} [CommRing R]

/-- The $n \times n$ unweighted Toeplitz matrix $P_{\alpha, \beta}^{[0, 1, 0]}(n)$ satisfies the
canonical `Matrix.IsToeplitz` predicate. -/
theorem isToeplitz_weightedRecMatrix_toeplitz (n : ℕ) (α β : ℕ → R) :
    (weightedRecMatrix n 0 1 0 α β).IsToeplitz := by
  rw [isToeplitz_def]
  intro i₁ j₁ i₂ j₂ hdiff
  rw [weightedRecMatrix_toeplitz_apply, weightedRecMatrix_toeplitz_apply]
  split_ifs with h₁ h₂ h₂
  · congr 1
    omega
  · omega
  · omega
  · congr 1
    omega

/-- Identification of $P_{\alpha, \beta}^{[0, 1, 0]}(n)$ with the canonical `Matrix.toeplitz`
carrier. -/
theorem weightedRecMatrix_toeplitz_eq_toeplitz (n : ℕ) (α β : ℕ → R) :
    weightedRecMatrix n 0 1 0 α β =
      Matrix.toeplitz n (fun k : ℤ ↦ if k ≤ 0 then α k.natAbs else β k.natAbs) := by
  ext i j
  rw [weightedRecMatrix_toeplitz_apply, toeplitz_apply]
  split_ifs with hle hk
  · have hnat : ((j : ℤ) - (i : ℤ)).natAbs = i.1 - j.1 := by omega
    rw [hnat]
  · omega
  · omega
  · have hnat : ((j : ℤ) - (i : ℤ)).natAbs = j.1 - i.1 := by omega
    rw [hnat]

/-- The $n \times n$ unweighted Toeplitz matrix $P_{\gamma, \delta}^{[0, 1, 0]}(n)$ is diagonal if
and only if $\gamma_i = 0$ for all $1 \le i < n$ and $\delta_j = 0$ for all $1 \le j < n$. -/
theorem isDiag_weightedRecMatrix_toeplitz_iff (n : ℕ) (γ δ : ℕ → R) :
    (weightedRecMatrix n 0 1 0 γ δ).IsDiag ↔
      (∀ i, 1 ≤ i → i < n → γ i = 0) ∧ (∀ j, 1 ≤ j → j < n → δ j = 0) := by
  constructor
  · intro hD
    refine ⟨fun i hi1 hin ↦ ?_, fun j hj1 hjn ↦ ?_⟩
    · have hne : (⟨i, hin⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simpa using hD hne
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨k + 1, hjn⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simpa using hD hne
  · rintro ⟨hγ, hδ⟩ i j hij
    have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rw [weightedRecMatrix_toeplitz_apply]
    split_ifs with hle
    · exact hγ (i.1 - j.1) (by omega) (by omega)
    · exact hδ (j.1 - i.1) (by omega) (by omega)

/-- The infinite unweighted Toeplitz matrix $P_{\gamma, \delta}^{[0, 1, 0]}$ is diagonal if and
only if $\gamma_i = 0$ for all $i \ge 1$ and $\delta_j = 0$ for all $j \ge 1$. -/
theorem isDiag_weightedRecInfinite_toeplitz_iff (γ δ : ℕ → R) :
    (weightedRecInfinite 0 1 0 γ δ).IsDiag ↔
      (∀ i, 1 ≤ i → γ i = 0) ∧ (∀ j, 1 ≤ j → δ j = 0) := by
  constructor
  · intro hD
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hne : i ≠ 0 := by omega
      simpa using hD hne
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hne : 0 ≠ k + 1 := by omega
      simpa using hD hne
  · rintro ⟨hγ, hδ⟩ i j hij
    rw [weightedRecInfinite_toeplitz_apply]
    split_ifs with hle
    · exact hγ (i - j) (by omega)
    · exact hδ (j - i) (by omega)

/-- When $\gamma_0 = c$ and all off-corner entries of $\gamma$ and $\delta$ at indices below $n$
vanish, the $n \times n$ Toeplitz matrix $P_{\gamma, \delta}^{[0, 1, 0]}(n)$ equals $c I_n$. -/
theorem weightedRecMatrix_toeplitz_eq_smul_one (n : ℕ) (c : R) {γ δ : ℕ → R}
    (hγ0 : γ 0 = c) (hγ : ∀ i, 1 ≤ i → i < n → γ i = 0)
    (hδ : ∀ j, 1 ≤ j → j < n → δ j = 0) :
    weightedRecMatrix n 0 1 0 γ δ = c • (1 : Matrix (Fin n) (Fin n) R) := by
  have hD : (weightedRecMatrix n 0 1 0 γ δ).IsDiag :=
    (isDiag_weightedRecMatrix_toeplitz_iff n γ δ).mpr ⟨hγ, hδ⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [weightedRecInfinite_toeplitz_apply, hγ0]
  · rw [hD hij]
    simp [hij]

/-- When $\gamma_0 = c$ and all off-corner entries of $\gamma$ and $\delta$ at indices below $n$
vanish, the determinant of $P_{\gamma, \delta}^{[0, 1, 0]}(n)$ equals $c^n$. -/
theorem det_weightedRecMatrix_toeplitz_of_zero_tail (n : ℕ) (c : R) {γ δ : ℕ → R}
    (hγ0 : γ 0 = c) (hγ : ∀ i, 1 ≤ i → i < n → γ i = 0)
    (hδ : ∀ j, 1 ≤ j → j < n → δ j = 0) :
    (weightedRecMatrix n 0 1 0 γ δ).det = c ^ n := by
  rw [weightedRecMatrix_toeplitz_eq_smul_one n c hγ0 hγ hδ, det_smul, Fintype.card_fin, det_one,
    mul_one]

/-- The $n \times n$ unweighted Toeplitz matrix with constant-one boundary sequences is the
all-ones matrix. -/
theorem weightedRecMatrix_toeplitz_const_one (n : ℕ) :
    weightedRecMatrix n (0 : R) 1 0 (fun _ ↦ 1) (fun _ ↦ 1) = Matrix.of fun _ _ ↦ (1 : R) := by
  ext i j
  rw [weightedRecMatrix_toeplitz_apply]
  split_ifs <;> simp

end ToeplitzDiag

/-! ### 2. Degenerate $y + x z = 0$ rank-at-most-one weighted recurrence matrices -/

section DegenerateGeom

variable {R : Type*} [CommRing R]

/-- When $y + x z = 0$, the infinite weighted recurrence matrix associated with geometric boundary
sequences $\alpha_k = c z^k$ and $\beta_k = c x^k$ has closed-form entry $c z^i x^j$. -/
theorem weightedRecInfinite_geom_of_add_mul_eq_zero {x y z : R} (hy : y + x * z = 0) (c : R)
    (i j : ℕ) :
    weightedRecInfinite x y z (fun k ↦ c * z ^ k) (fun k ↦ c * x ^ k) i j =
      c * z ^ i * x ^ j := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp
  | succ i ih_i =>
    induction j with
    | zero => simp
    | succ j ih_j =>
      rw [weightedRecInfinite_succ_succ, ih_j, ih_i j, ih_i (j + 1), pow_succ z i, pow_succ x j]
      calc
        x * (c * (z ^ i * z) * x ^ j) + y * (c * z ^ i * x ^ j) +
            z * (c * z ^ i * (x ^ j * x))
          = c * z ^ i * x ^ j * (y + x * z) + c * (z ^ i * z) * (x ^ j * x) := by ring
        _ = c * (z ^ i * z) * (x ^ j * x) := by rw [hy, mul_zero, zero_add]

/-- When $y + x z = 0$, the $n \times n$ weighted recurrence matrix associated with geometric
boundary sequences $\alpha_k = c z^k$ and $\beta_k = c x^k$ has determinant
$c^n (y + x z)^{\binom{n}{2}}$. -/
theorem det_weightedRecMatrix_geom_of_add_mul_eq_zero (n : ℕ) {x y z : R} (hy : y + x * z = 0)
    (c : R) :
    (weightedRecMatrix n x y z (fun k ↦ c * z ^ k) (fun k ↦ c * x ^ k)).det =
      c ^ n * (y + x * z) ^ n.choose 2 := by
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hchoose : (m + 2).choose 2 ≠ 0 :=
      Nat.ne_of_gt (Nat.choose_pos (by omega : 2 ≤ m + 2))
    rw [hy, zero_pow hchoose, mul_zero]
    let M := weightedRecMatrix (m + 2) x y z (fun k ↦ c * z ^ k) (fun k ↦ c * x ^ k)
    rw [← det_updateRow_add_smul_self M Fin.zero_ne_one.symm (-z)]
    refine det_eq_zero_of_row_eq_zero (1 : Fin (m + 2)) fun k ↦ ?_
    simp only [M, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      weightedRecMatrix_apply, weightedRecInfinite_geom_of_add_mul_eq_zero hy,
      Fin.val_one, Fin.val_zero, pow_one, pow_zero]
    ring

end DegenerateGeom

/-! ### 3. Geometric Toeplitz determinants -/

section GeomToeplitzDet

variable {R : Type*} [CommRing R]

/-- The $(m + 1) \times (m + 1)$ unweighted Toeplitz matrix $P_{\lambda_u, \lambda_v}^{[0, 1, 0]}$
with geometric boundary sequences $\lambda_u$ and $\lambda_v$ has determinant $(1 - u v)^m$. -/
theorem det_weightedRecMatrix_succ_toeplitz_geom (m : ℕ) (u v : R) :
    (weightedRecMatrix (m + 1) 0 1 0 (geomSeq u) (geomSeq v)).det = (1 - u * v) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let T := weightedRecMatrix (m + 2) 0 1 0 (geomSeq u) (geomSeq v)
    let T' := T.updateRow 0 (T 0 + (-v) • T 1)
    have hdet : T'.det = T.det :=
      det_updateRow_add_smul_self T Fin.zero_ne_one (-v)
    rw [← hdet, det_succ_row_zero, Fin.sum_univ_succ]
    have h00 : T' 0 0 = 1 - u * v := by
      simp only [T', T, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        weightedRecMatrix_apply, Fin.val_zero, Fin.val_one, weightedRecInfinite_zero_col,
        geomSeq_apply, pow_zero, pow_one]
      ring
    have h0succ : ∀ k : Fin (m + 1), T' 0 k.succ = 0 := by
      intro k
      have hrow0 : weightedRecInfinite 0 1 0 (geomSeq u) (geomSeq v) 0 k.1 = v ^ k.1 := by
        rw [weightedRecInfinite_zero_row (by simp) k.1, geomSeq_apply]
      simp only [T', T, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        weightedRecMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_succ,
        weightedRecInfinite_zero_row_succ, geomSeq_apply]
      have h1k : weightedRecInfinite 0 1 0 (geomSeq u) (geomSeq v) 1 (k.1 + 1) = v ^ k.1 := by
        simpa using hrow0
      rw [h1k, pow_succ]
      ring
    have hsub : T'.submatrix Fin.succ (Fin.succAbove 0) =
        weightedRecMatrix (m + 1) 0 1 0 (geomSeq u) (geomSeq v) := by
      rw [Fin.succAbove_zero]
      ext i j
      simp [T', T]
    have hrest : ∑ k : Fin (m + 1),
        (-1 : R) ^ (k.succ : ℕ) * T' 0 k.succ * (T'.submatrix Fin.succ k.succ.succAbove).det =
          0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [h0succ k, mul_zero, zero_mul]
    rw [h00, hsub, ih, hrest, add_zero, Fin.val_zero, pow_zero, one_mul, pow_succ']

/-- For $n \ge 1$, the $n \times n$ unweighted Toeplitz matrix
$P_{\lambda_u, \lambda_v}^{[0, 1, 0]}(n)$ with geometric boundary sequences $\lambda_u$ and
$\lambda_v$ has determinant $(1 - u v)^{n - 1}$. -/
theorem det_weightedRecMatrix_toeplitz_geom {n : ℕ} (hn : 1 ≤ n) (u v : R) :
    (weightedRecMatrix n 0 1 0 (geomSeq u) (geomSeq v)).det = (1 - u * v) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => simpa using det_weightedRecMatrix_succ_toeplitz_geom m u v

end GeomToeplitzDet

/-! ### 4. Even-order sub- and superdiagonal tridiagonal Toeplitz determinants -/

section SubSuperDiagEven

variable {R : Type*} [CommRing R]

/-- An even-order $2n \times 2n$ unweighted Toeplitz matrix $P_{\gamma, \delta}^{[0, 1, 0]}(2n)$
supported on the first subdiagonal ($\gamma_1 = c$, $\gamma_0 = 0$, $\gamma_i = 0$ for $i \ge 2$)
and the first superdiagonal ($\delta_1 = d$, $\delta_j = 0$ for $j \ge 2$) has determinant
$(-c d)^n$. -/
theorem det_weightedRecMatrix_toeplitz_subSuperDiag_even (n : ℕ) (c d : R) {γ δ : ℕ → R}
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = c) (hγ2 : ∀ i, 2 ≤ i → γ i = 0)
    (hδ1 : δ 1 = d) (hδ2 : ∀ j, 2 ≤ j → δ j = 0) :
    (weightedRecMatrix (2 * n) 0 1 0 γ δ).det = (-c * d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let M : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) R :=
      weightedRecMatrix (2 * n + 2) 0 1 0 γ δ
    change M.det = (-c * d) ^ (n + 1)
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hM00 : M 0 0 = 0 := by
      simp only [M, weightedRecMatrix_apply, Fin.val_zero, weightedRecInfinite_zero_col, hγ0]
    have hM01 : M 0 (Fin.succ 0) = d := by
      simp only [M, weightedRecMatrix_apply, Fin.val_succ, Fin.val_zero, zero_add,
        weightedRecInfinite_zero_row_succ, hδ1]
    have hM0rest : ∑ k : Fin (2 * n),
        (-1 : R) ^ (k.succ.succ : ℕ) * M 0 k.succ.succ *
          (M.submatrix Fin.succ k.succ.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : M 0 k.succ.succ = 0 := by
        simp only [M, weightedRecMatrix_apply, Fin.val_zero, Fin.val_succ,
          weightedRecInfinite_zero_row_succ]
        exact hδ2 (k.1 + 1 + 1) (by omega)
      rw [hk, mul_zero, zero_mul]
    rw [hM00, hM01, hM0rest, mul_zero, zero_mul, zero_add, add_zero]
    let N : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
      M.submatrix Fin.succ (Fin.succ 0).succAbove
    change (-1 : R) ^ ((Fin.succ (0 : Fin (2 * n + 1)) : Fin (2 * n + 2)) : ℕ) * d * N.det =
      (-c * d) ^ (n + 1)
    have hNdet : N.det = c * (weightedRecMatrix (2 * n) 0 1 0 γ δ).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      have hsucc0 : (Fin.succ (0 : Fin (2 * n + 1))).succAbove 0 = 0 := by
        simp
      have hN00 : N 0 0 = c := by
        simp only [N, M, submatrix_apply, hsucc0, weightedRecMatrix_apply, Fin.val_succ,
          Fin.val_zero, zero_add, weightedRecInfinite_zero_col, hγ1]
      have hNrest : ∑ r : Fin (2 * n),
          (-1 : R) ^ (r.succ : ℕ) * N r.succ 0 * (N.submatrix r.succ.succAbove Fin.succ).det =
            0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr : N r.succ 0 = 0 := by
          simp only [N, M, submatrix_apply, hsucc0, weightedRecMatrix_apply, Fin.val_succ,
            Fin.val_zero, weightedRecInfinite_zero_col]
          exact hγ2 (r.1 + 1 + 1) (by omega)
        rw [hr, mul_zero, zero_mul]
      have hNsub : N.submatrix (0 : Fin (2 * n + 1)).succAbove Fin.succ =
          weightedRecMatrix (2 * n) 0 1 0 γ δ := by
        ext r l
        have hsucc_l : (Fin.succ (0 : Fin (2 * n + 1))).succAbove l.succ = l.succ.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          simp [Fin.le_def, Fin.val_castSucc]
        simp only [N, M, submatrix_apply, Fin.succAbove_zero, hsucc_l, weightedRecMatrix_apply,
          Fin.val_succ]
        simp
      rw [hN00, hNsub, hNrest, add_zero, Fin.val_zero, pow_zero, one_mul]
    rw [hNdet, ih, Fin.val_succ, Fin.val_zero, zero_add, pow_one, pow_succ']
    ring

end SubSuperDiagEven

section KroneckerEven

/-- Over a field `K` with $y \neq -1$, the even-order $2n \times 2n$ unweighted Toeplitz matrix
$P_{\gamma, \delta}^{[0, 1, 0]}(2n)$ with $\gamma_i = \delta_{i, 1}$ and
$\delta_i = -\delta_{i, 1} / (1 + y)^i$ has determinant $1 / (1 + y)^n$. -/
theorem det_weightedRecMatrix_toeplitz_kronecker_even {K : Type*} [Field K] (n : ℕ) {y : K}
    (hy : y ≠ -1) {γ δ : ℕ → K} (hγ : ∀ i, γ i = if i = 1 then 1 else 0)
    (hδ : ∀ i, δ i = -(if i = 1 then 1 else 0) / (1 + y) ^ i) :
    (weightedRecMatrix (2 * n) 0 1 0 γ δ).det = 1 / (1 + y) ^ n := by
  have h1y : 1 + y ≠ 0 := fun h ↦ hy (eq_neg_of_add_eq_zero_right h)
  have hγ0 : γ 0 = 0 := by simp [hγ 0]
  have hγ1 : γ 1 = 1 := by simp [hγ 1]
  have hγ2 : ∀ i, 2 ≤ i → γ i = 0 := by
    intro i hi
    have hne : i ≠ 1 := by omega
    simp [hγ i, hne]
  have hδ1 : δ 1 = -1 / (1 + y) := by simp [hδ 1]
  have hδ2 : ∀ j, 2 ≤ j → δ j = 0 := by
    intro j hj
    have hne : j ≠ 1 := by omega
    simp [hδ j, hne]
  rw [det_weightedRecMatrix_toeplitz_subSuperDiag_even n 1 (-1 / (1 + y)) hγ0 hγ1 hγ2 hδ1 hδ2,
    eq_div_iff (pow_ne_zero n h1y), ← mul_pow, neg_mul, one_mul, neg_div, neg_neg,
    one_div_mul_cancel h1y, one_pow]

end KroneckerEven

end Papers.arxiv_2602_07175

end
