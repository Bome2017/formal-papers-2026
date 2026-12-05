module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Lei-Hong Zhang,
   Zhaojun Bai, "NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm
   Regularization", arXiv:2609.26675, https://arxiv.org/abs/2609.26675. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26675.NEPvCore

import PaperLib.Analysis.Matrix.VonNeumannTrace
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Atomic Trace-Power Functions and Convexity Sign Counterexample

Formalization of the scalar and positive semidefinite power-trace Young inequalities, the Table 2.1
(`\label{tbl:AF-NEPv}`) atomic trace-power functions for NEPv on `Matrix.stiefelMatrixSet` and
`stiefelPosSelectorSet`, and the explicit counterexample showing that Theorem 2.2(b) fails without
the partial-derivative nonnegativity condition on inequality-type atomic indices, under standard
Lean axioms (`arXiv:2609.26675v1`).

## Main declarations

* `posSemidef_trace_mul_pow_le`, `posSemidef_trace_mul_pow_stiefel_le`.
* `selectorPowNEPvMatrix`, `isSymm_selectorPowNEPvMatrix`,
  `isAtomicNEPv_trace_transpose_mul_pow`, `isAtomicNEPv_trace_transpose_mul`.
* `isEqAtomicNEPv_trace_quad_stiefel`, `isEqAtomicNEPv_trace_quad_posSelector`,
  `quadPowNEPvMatrix`, `isSymm_quadPowNEPvMatrix`, `isAtomicNEPv_trace_quad_pow_stiefel`,
  `isAtomicNEPv_trace_quad_pow_posSelector`.
* `thm_main_NEPv_cvx_part_b_counterexample`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* `\eqref{eq:cond4AF-NEPv}`, `\label{tbl:AF-NEPv}`: `posSemidef_trace_mul_pow_le`,
  `selectorPowNEPvMatrix`, `isAtomicNEPv_trace_transpose_mul_pow`,
  `isAtomicNEPv_trace_transpose_mul`, `isEqAtomicNEPv_trace_quad_stiefel`,
  `isEqAtomicNEPv_trace_quad_posSelector`, `quadPowNEPvMatrix`,
  `isAtomicNEPv_trace_quad_pow_stiefel`, `isAtomicNEPv_trace_quad_pow_posSelector`.
* `\label{thm:main-NEPv-cvx}` (item (b) sign omission): `thm_main_NEPv_cvx_part_b_counterexample`.

## Formalization notes

In `\label{thm:main-NEPv-cvx}` (`NEPvL21rep.tex`, lines 683--696), the nonnegativity hypothesis
$\psi_i(x) \ge 0$ for inequality-type atomic indices $i$ is placed inside item (a) rather than in
the theorem preamble. `thm_main_NEPv_cvx_part_b_counterexample` exhibits a positive semidefinite
$2 \times 2$ matrix $A = \mathrm{diag}(2, 1)$, the inequality-type atomic function
$T_0(P) = \mathrm{tr}((P^\top A P)^2)$, and the convex linear function $\psi(x) = -x_0$ for which
the global Stiefel maximizer $P_* = [0, 1]^\top$ has compression eigenvalue $-4$ rather than the
largest eigenvalue $0$ of $H(P_*) = \mathrm{diag}(0, -4)$.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2609_26675

/-! ### 1. Scalar and symmetric positive semidefinite power-trace Young inequalities -/

section PowerTraceYoung

private lemma scalar_young_pow_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (m : ℝ) * a * b ^ (m - 1) ≤ a ^ m + ((m - 1 : ℕ) : ℝ) * b ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  clear hm
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Nat.cast_add, Nat.cast_one]
    have hmul : (((d : ℝ) + 1) * a * b ^ d) * b ≤ (a ^ (d + 1) + (d : ℝ) * b ^ (d + 1)) * b :=
      mul_le_mul_of_nonneg_right ih hb
    have hmon : 0 ≤ (a ^ (d + 1) - b ^ (d + 1)) * (a - b) := by
      rcases le_total a b with hab | hba
      · have hp : a ^ (d + 1) ≤ b ^ (d + 1) := pow_le_pow_left₀ ha hab (d + 1)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp) (sub_nonpos.mpr hab)
      · have hp : b ^ (d + 1) ≤ a ^ (d + 1) := pow_le_pow_left₀ hb hba (d + 1)
        exact mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hba)
    have hid : a ^ (d + 1 + 1) + ((d : ℝ) + 1) * b ^ (d + 1 + 1) -
        ((d : ℝ) + 1 + 1) * a * b ^ (d + 1) =
        (a ^ (d + 1) - b ^ (d + 1)) * (a - b) +
          ((a ^ (d + 1) + (d : ℝ) * b ^ (d + 1)) * b - (((d : ℝ) + 1) * a * b ^ d) * b) := by
      ring
    linarith

private lemma spectral_pow_eq {d : Type*} [Fintype d] [DecidableEq d]
    {Y : Matrix d d ℝ} (hY : Y.IsHermitian) :
    ∀ r : ℕ, Y ^ r =
      (hY.eigenvectorUnitary : Matrix d d ℝ) *
        Matrix.diagonal (fun j ↦ (hY.eigenvalues j) ^ r) *
        (hY.eigenvectorUnitary : Matrix d d ℝ)ᵀ
  | 0 => by
      set V : Matrix d d ℝ := hY.eigenvectorUnitary.1
      have hVtV : Vᵀ * V = 1 := by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using Unitary.coe_star_mul_self hY.eigenvectorUnitary
      have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hVtV
      simp [V, hVVt]
  | r + 1 => by
      set V : Matrix d d ℝ := hY.eigenvectorUnitary.1
      have hVtV : Vᵀ * V = 1 := by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using Unitary.coe_star_mul_self hY.eigenvectorUnitary
      have hspec : Y = V * Matrix.diagonal hY.eigenvalues * Vᵀ := by
        simpa only [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
          Function.id_comp] using hY.spectral_theorem
      have hlhs : Y ^ (r + 1) =
          (V * Matrix.diagonal (fun j ↦ (hY.eigenvalues j) ^ r) * Vᵀ) *
            (V * Matrix.diagonal hY.eigenvalues * Vᵀ) := by
        rw [pow_succ, spectral_pow_eq hY r]
        exact congrArg (_ * ·) hspec
      rw [hlhs]
      have hmid : (V * Matrix.diagonal (fun j ↦ (hY.eigenvalues j) ^ r) * Vᵀ) *
          (V * Matrix.diagonal hY.eigenvalues * Vᵀ) =
          V * (Matrix.diagonal (fun j ↦ (hY.eigenvalues j) ^ r) * (Vᵀ * V) *
            Matrix.diagonal hY.eigenvalues) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp_rw [← pow_succ]

private lemma trace_diagonal_mul_four {d : Type*} [Fintype d] [DecidableEq d]
    (a b : d → ℝ) (W₁ W₂ : Matrix d d ℝ) :
    (Matrix.diagonal a * W₁ * Matrix.diagonal b * W₂).trace =
      ∑ i : d, ∑ j : d, a i * b j * (W₁ i j * W₂ j i) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Stiefel-coupled positive semidefinite power-trace Young inequality: for positive semidefinite
$X, Y \in \mathbb{R}^{d \times d}$, orthonormal matrices $P_1, P_2 \in \mathbb{O}^{n \times d}$,
and integer $m \ge 1$,
$m \, \mathrm{tr}(X Y^{m - 1} P_1^\top P_2) \le \mathrm{tr}(X^m) + (m - 1)\,\mathrm{tr}(Y^m)$. -/
theorem posSemidef_trace_mul_pow_stiefel_le {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq d] {X Y : Matrix d d ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {P₁ P₂ : Matrix n d ℝ} (hP₁ : P₁ᵀ * P₁ = 1) (hP₂ : P₂ᵀ * P₂ = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (X * Y ^ (m - 1) * (P₁ᵀ * P₂)).trace ≤
      (X ^ m).trace + ((m - 1 : ℕ) : ℝ) * (Y ^ m).trace := by
  have hXh := hX.isHermitian
  have hYh := hY.isHermitian
  set U : Matrix d d ℝ := hXh.eigenvectorUnitary.1
  set V : Matrix d d ℝ := hYh.eigenvectorUnitary.1
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hXh.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    simpa only [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hYh.eigenvectorUnitary
  have hX_spec : X = U * Matrix.diagonal hXh.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hXh.spectral_theorem
  have hY_pow : Y ^ (m - 1) =
      V * Matrix.diagonal (fun j ↦ (hYh.eigenvalues j) ^ (m - 1)) * Vᵀ :=
    spectral_pow_eq hYh (m - 1)
  set W₁ : Matrix d d ℝ := Uᵀ * V
  set A₁ : Matrix n d ℝ := P₁ * V
  set A₂ : Matrix n d ℝ := P₂ * U
  set W₂ : Matrix d d ℝ := A₁ᵀ * A₂
  have hA₁ : A₁ᵀ * A₁ = 1 := by
    simp only [A₁, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P₁ᵀ, hP₁,
      Matrix.one_mul, hVtV]
  have hA₂ : A₂ᵀ * A₂ = 1 := by
    simp only [A₂, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P₂ᵀ, hP₂,
      Matrix.one_mul, hUtU]
  have htr_eq : (X * Y ^ (m - 1) * (P₁ᵀ * P₂)).trace =
      ∑ i : d, ∑ j : d,
        hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1) * (W₁ i j * W₂ j i) := by
    calc (X * Y ^ (m - 1) * (P₁ᵀ * P₂)).trace
        = ((U * Matrix.diagonal hXh.eigenvalues * Uᵀ) *
            (V * Matrix.diagonal (fun j ↦ (hYh.eigenvalues j) ^ (m - 1)) * Vᵀ) *
            (P₁ᵀ * P₂)).trace := by rw [← hX_spec, ← hY_pow]
      _ = (U * (Matrix.diagonal hXh.eigenvalues * W₁ *
            Matrix.diagonal (fun j ↦ (hYh.eigenvalues j) ^ (m - 1)) *
            (Vᵀ * (P₁ᵀ * P₂)))).trace := by
            simp only [W₁, Matrix.mul_assoc]
      _ = ((Matrix.diagonal hXh.eigenvalues * W₁ *
            Matrix.diagonal (fun j ↦ (hYh.eigenvalues j) ^ (m - 1)) *
            (Vᵀ * (P₁ᵀ * P₂))) * U).trace := Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal hXh.eigenvalues * W₁ *
            Matrix.diagonal (fun j ↦ (hYh.eigenvalues j) ^ (m - 1)) * W₂).trace := by
            simp only [W₂, A₁, A₂, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := trace_diagonal_mul_four _ _ W₁ W₂
  have hDS₁ := Matrix.isDoublySubstochastic_sq_transpose_mul hUtU hVtV
  have hDS₂ := Matrix.isDoublySubstochastic_sq_transpose_mul hA₁ hA₂
  have hpt : ∀ (i j : d),
      2 * ((m : ℝ) * (hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1) * (W₁ i j * W₂ j i))) ≤
        ((hXh.eigenvalues i) ^ m + ((m - 1 : ℕ) : ℝ) * (hYh.eigenvalues j) ^ m) *
          ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) := fun i j ↦ by
    have hla := hX.eigenvalues_nonneg i
    have hmu := hY.eigenvalues_nonneg j
    have hyoung := scalar_young_pow_le hm hla hmu
    have hcoef_nn : 0 ≤ (m : ℝ) * hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hla) (pow_nonneg hmu (m - 1))
    have hcs : 2 * (W₁ i j * W₂ j i) ≤ (W₁ i j) ^ 2 + (W₂ j i) ^ 2 := by
      linarith [sq_nonneg (W₁ i j - W₂ j i)]
    have hsq_nn : 0 ≤ (W₁ i j) ^ 2 + (W₂ j i) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc 2 * ((m : ℝ) * (hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1) * (W₁ i j * W₂ j i)))
        = ((m : ℝ) * hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1)) *
            (2 * (W₁ i j * W₂ j i)) := by ring
      _ ≤ ((m : ℝ) * hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1)) *
            ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) := mul_le_mul_of_nonneg_left hcs hcoef_nn
      _ ≤ ((hXh.eigenvalues i) ^ m + ((m - 1 : ℕ) : ℝ) * (hYh.eigenvalues j) ^ m) *
            ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) := mul_le_mul_of_nonneg_right hyoung hsq_nn
  have hsum_X : ∑ i : d, ∑ j : d, (hXh.eigenvalues i) ^ m * ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) ≤
      2 * (X ^ m).trace := by
    have hrow : ∀ i : d, ∑ j : d, ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) ≤ 2 := fun i ↦ by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j : d, (W₁ i j) ^ 2 ≤ 1 := hDS₁.sum_row_le i
      have h2 : ∑ j : d, (W₂ j i) ^ 2 ≤ 1 := hDS₂.sum_col_le i
      linarith
    have htrX : (X ^ m).trace = ∑ i : d, (hXh.eigenvalues i) ^ m :=
      hXh.trace_pow_eq_sum_eigenvalues_pow m
    rw [htrX, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hlam : 0 ≤ (hXh.eigenvalues i) ^ m := pow_nonneg (hX.eigenvalues_nonneg i) m
    linarith [mul_le_mul_of_nonneg_left (hrow i) hlam]
  have hsum_Y : ∑ i : d, ∑ j : d,
      ((m - 1 : ℕ) : ℝ) * (hYh.eigenvalues j) ^ m * ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) ≤
      2 * (((m - 1 : ℕ) : ℝ) * (Y ^ m).trace) := by
    rw [Finset.sum_comm]
    have hcol : ∀ j : d, ∑ i : d, ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) ≤ 2 := fun j ↦ by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : d, (W₁ i j) ^ 2 ≤ 1 := hDS₁.sum_col_le j
      have h2 : ∑ i : d, (W₂ j i) ^ 2 ≤ 1 := hDS₂.sum_row_le j
      linarith
    have htrY : (Y ^ m).trace = ∑ j : d, (hYh.eigenvalues j) ^ m :=
      hYh.trace_pow_eq_sum_eigenvalues_pow m
    rw [htrY, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hmum : 0 ≤ ((m - 1 : ℕ) : ℝ) * (hYh.eigenvalues j) ^ m :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hY.eigenvalues_nonneg j) m)
    linarith [mul_le_mul_of_nonneg_left (hcol j) hmum]
  have h2le : 2 * ((m : ℝ) * (X * Y ^ (m - 1) * (P₁ᵀ * P₂)).trace) ≤
      2 * (X ^ m).trace + 2 * (((m - 1 : ℕ) : ℝ) * (Y ^ m).trace) := by
    rw [htr_eq, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc ∑ i : d, ∑ j : d,
            2 * ((m : ℝ) * (hXh.eigenvalues i * (hYh.eigenvalues j) ^ (m - 1) *
              (W₁ i j * W₂ j i)))
        ≤ ∑ i : d, ∑ j : d,
            ((hXh.eigenvalues i) ^ m + ((m - 1 : ℕ) : ℝ) * (hYh.eigenvalues j) ^ m) *
              ((W₁ i j) ^ 2 + (W₂ j i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : d, ∑ j : d, (hXh.eigenvalues i) ^ m * ((W₁ i j) ^ 2 + (W₂ j i) ^ 2)) +
          (∑ i : d, ∑ j : d,
            ((m - 1 : ℕ) : ℝ) * (hYh.eigenvalues j) ^ m * ((W₁ i j) ^ 2 + (W₂ j i) ^ 2)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ ≤ 2 * (X ^ m).trace + 2 * (((m - 1 : ℕ) : ℝ) * (Y ^ m).trace) :=
          add_le_add hsum_X hsum_Y
  linarith

/-- Symmetric positive semidefinite trace-power Young inequality: for real positive semidefinite
matrices $X, Y \in \mathbb{R}^{d \times d}$ and any integer $m \ge 1$,
$m \, \mathrm{tr}(X Y^{m - 1}) \le \mathrm{tr}(X^m) + (m - 1) \mathrm{tr}(Y^m)$. -/
theorem posSemidef_trace_mul_pow_le {d : Type*} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (X * Y ^ (m - 1)).trace ≤
      (X ^ m).trace + ((m - 1 : ℕ) : ℝ) * (Y ^ m).trace := by
  have hone : (1 : Matrix d d ℝ)ᵀ * 1 = 1 := by rw [Matrix.transpose_one, Matrix.mul_one]
  simpa only [Matrix.transpose_one, Matrix.mul_one] using
    posSemidef_trace_mul_pow_stiefel_le hX hY hone hone hm

end PowerTraceYoung

/-! ### 2. Atomic trace-power functions for NEPv -/

section AtomicTraceTable

/-- Symmetric NEPv matrix $H(P) = m [D (P^\top D)^{m - 1} P^\top + P (D^\top P)^{m - 1} D^\top]$
associated with the selector trace power $g(P) = \mathrm{tr}((P^\top D)^m)$. -/
def selectorPowNEPvMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) : Matrix n n ℝ :=
  (m : ℝ) • (D * (Pᵀ * D) ^ (m - 1) * Pᵀ + P * (Dᵀ * P) ^ (m - 1) * Dᵀ)

/-- Definitional expansion of `selectorPowNEPvMatrix`. -/
theorem selectorPowNEPvMatrix_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) :
    selectorPowNEPvMatrix D m P =
      (m : ℝ) • (D * (Pᵀ * D) ^ (m - 1) * Pᵀ + P * (Dᵀ * P) ^ (m - 1) * Dᵀ) := by rfl

/-- At $m = 1$, `selectorPowNEPvMatrix D 1 P` reduces to $D P^\top + P D^\top$. -/
@[simp]
theorem selectorPowNEPvMatrix_one {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) (P : Matrix n k ℝ) :
    selectorPowNEPvMatrix D 1 P = D * Pᵀ + P * Dᵀ := by
  simp [selectorPowNEPvMatrix_def]

/-- For all $D$, $m$, and $P$, `selectorPowNEPvMatrix D m P` is symmetric. -/
theorem isSymm_selectorPowNEPvMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) (m : ℕ) (P : Matrix n k ℝ) :
    (selectorPowNEPvMatrix D m P).IsSymm := by
  rw [selectorPowNEPvMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add]
  congr 1
  have ht1 : (D * (Pᵀ * D) ^ (m - 1) * Pᵀ)ᵀ = P * (Dᵀ * P) ^ (m - 1) * Dᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have ht2 : (P * (Dᵀ * P) ^ (m - 1) * Dᵀ)ᵀ = D * (Pᵀ * D) ^ (m - 1) * Pᵀ := by
    rw [← ht1, Matrix.transpose_transpose]
  rw [ht1, ht2, add_comm]

/-- For $m \ge 1$ and $D \in \mathbb{R}^{n \times k}$, $g(P) = \mathrm{tr}((P^\top D)^m)$ is an
atomic function for NEPv on `stiefelPosSelectorSet D` with `selectorPowNEPvMatrix D m` and
$(\underline{\alpha}, \underline{\beta}) = (2, 2(m - 1))$. -/
theorem isAtomicNEPv_trace_transpose_mul_pow {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (D : Matrix n k ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IsAtomicNEPv (fun P ↦ ((Pᵀ * D) ^ m).trace) (selectorPowNEPvMatrix D m)
      (stiefelPosSelectorSet D) 2 (2 * ((m - 1 : ℕ) : ℝ)) := by
  have hm_cast : (2 : ℝ) + 2 * ((m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.mpr hm
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have htr_symm : ∀ (M P : Matrix n k ℝ),
      (Mᵀ * selectorPowNEPvMatrix D m P * M).trace =
        2 * (m : ℝ) * ((Mᵀ * D) * (Pᵀ * D) ^ (m - 1) * (Pᵀ * M)).trace := fun M P ↦ by
    set L : Matrix n n ℝ := D * (Pᵀ * D) ^ (m - 1) * Pᵀ
    have hLt : Lᵀ = P * (Dᵀ * P) ^ (m - 1) * Dᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [selectorPowNEPvMatrix_def, ← hLt, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    have htrLt : (Mᵀ * L * M)ᵀ = Mᵀ * Lᵀ * M := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have h2 : (Mᵀ * Lᵀ * M).trace = (Mᵀ * L * M).trace := by
      rw [← htrLt, Matrix.trace_transpose]
    have hassoc : Mᵀ * L * M = (Mᵀ * D) * (Pᵀ * D) ^ (m - 1) * (Pᵀ * M) := by
      simp only [L, Matrix.mul_assoc]
    rw [h2, hassoc]
    ring
  rw [isAtomicNEPv_def]
  refine ⟨stiefelPosSelectorSet_subset_stiefelMatrixSet D, by norm_num, by positivity,
    fun P _ ↦ isSymm_selectorPowNEPvMatrix D m P, fun P hP ↦ ?_, fun P_hat hPh P hP ↦ ?_⟩
  · have hPtP : Pᵀ * P = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP.1)
    rw [htr_symm P P, hPtP, Matrix.mul_one, ← pow_succ', Nat.sub_add_cancel hm, hm_cast]
  · obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hPh
    refine ⟨Q, hQ, hPQ, ?_⟩
    set P_tilde : Matrix n k ℝ := P_hat * Q
    have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    have hPh_eq : P_hat = P_tilde * Qᵀ := by
      simp only [P_tilde, Matrix.mul_assoc, hQQt, Matrix.mul_one]
    have htr_inv : (P_hatᵀ * selectorPowNEPvMatrix D m P * P_hat).trace =
        (P_tildeᵀ * selectorPowNEPvMatrix D m P * P_tilde).trace := by
      conv_lhs => rw [hPh_eq]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Q * P_tildeᵀ * selectorPowNEPvMatrix D m P * (P_tilde * Qᵀ)).trace
          = (Q * (P_tildeᵀ * selectorPowNEPvMatrix D m P * P_tilde * Qᵀ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((P_tildeᵀ * selectorPowNEPvMatrix D m P * P_tilde * Qᵀ) * Q).trace :=
              Matrix.trace_mul_comm Q _
        _ = (P_tildeᵀ * selectorPowNEPvMatrix D m P * P_tilde * (Qᵀ * Q)).trace := by
              rw [Matrix.mul_assoc]
        _ = (P_tildeᵀ * selectorPowNEPvMatrix D m P * P_tilde).trace := by
              rw [hQ, Matrix.mul_one]
    have hP_orth : Pᵀ * P = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP.1)
    have hPt_orth : P_tildeᵀ * P_tilde = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hPQ.1)
    have hbound := posSemidef_trace_mul_pow_stiefel_le hPQ.2 hP.2 hP_orth hPt_orth hm
    rw [htr_inv, htr_symm P_tilde P]
    linarith

/-- Specialization of `isAtomicNEPv_trace_transpose_mul_pow` at $m = 1$:
$g(P) = \mathrm{tr}(P^\top D)$ is an atomic function on `stiefelPosSelectorSet D` with
$H(P) = D P^\top + P D^\top$ and $(\underline{\alpha}, \underline{\beta}) = (2, 0)$. -/
theorem isAtomicNEPv_trace_transpose_mul {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) :
    IsAtomicNEPv (fun P ↦ (Pᵀ * D).trace) (fun P ↦ D * Pᵀ + P * Dᵀ)
      (stiefelPosSelectorSet D) 2 0 := by
  have hH : selectorPowNEPvMatrix D 1 = fun P ↦ D * Pᵀ + P * Dᵀ :=
    funext (selectorPowNEPvMatrix_one D)
  simpa only [pow_one, hH, Nat.sub_self, Nat.cast_zero, mul_zero] using
    isAtomicNEPv_trace_transpose_mul_pow D le_rfl

private lemma trace_quad_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    ((P * Q)ᵀ * A * (P * Q)).trace = (Pᵀ * A * P).trace := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  calc ((P * Q)ᵀ * A * (P * Q)).trace
      = (Qᵀ * (Pᵀ * A * P * Q)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((Pᵀ * A * P * Q) * Qᵀ).trace := Matrix.trace_mul_comm Qᵀ _
    _ = ((Pᵀ * A * P) * (Q * Qᵀ)).trace := by rw [Matrix.mul_assoc]
    _ = (Pᵀ * A * P).trace := by rw [hQQt, Matrix.mul_one]

/-- For symmetric $A \in \mathbb{R}^{n \times n}$, $g(P) = \mathrm{tr}(P^\top A P)$ is an
equality-type atomic function on `Matrix.stiefelMatrixSet n k` with $H(P) = 2 A$ and
$(\underline{\alpha}, \underline{\beta}) = (2, 0)$. -/
theorem isEqAtomicNEPv_trace_quad_stiefel {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    IsEqAtomicNEPv (fun P ↦ (Pᵀ * A * P).trace) (fun _ ↦ (2 : ℝ) • A)
      (Matrix.stiefelMatrixSet n k) 2 0 := by
  rw [isEqAtomicNEPv_def]
  refine ⟨Set.Subset.rfl, by norm_num, le_rfl,
    fun _ _ ↦ by rw [Matrix.IsSymm, Matrix.transpose_smul, hA.eq],
    fun P _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, add_zero],
    fun P_hat hPh _ _ ↦ ⟨1, by rw [Matrix.transpose_one, Matrix.mul_one],
      by simpa only [Matrix.mul_one] using hPh, ?_⟩⟩
  rw [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul,
    add_zero]

/-- For symmetric $A \in \mathbb{R}^{n \times n}$ and any selector $D \in \mathbb{R}^{n \times k}$,
$g(P) = \mathrm{tr}(P^\top A P)$ is an equality-type atomic function on `stiefelPosSelectorSet D`
with $H(P) = 2 A$ and $(\underline{\alpha}, \underline{\beta}) = (2, 0)$. -/
theorem isEqAtomicNEPv_trace_quad_posSelector {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n k ℝ) :
    IsEqAtomicNEPv (fun P ↦ (Pᵀ * A * P).trace) (fun _ ↦ (2 : ℝ) • A)
      (stiefelPosSelectorSet D) 2 0 := by
  rw [isEqAtomicNEPv_def]
  refine ⟨stiefelPosSelectorSet_subset_stiefelMatrixSet D, by norm_num, le_rfl,
    fun _ _ ↦ by rw [Matrix.IsSymm, Matrix.transpose_smul, hA.eq],
    fun P _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, add_zero],
    fun P_hat hPh _ _ ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hPh
  refine ⟨Q, hQ, hPQ, ?_⟩
  rw [trace_quad_mul_orthogonal A P_hat hQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, zero_mul, add_zero]

/-- Symmetric NEPv matrix $H(P) = 2 m \, A (P P^\top A)^{m - 1}$ associated with the quadratic
trace power $g(P) = \mathrm{tr}((P^\top A P)^m)$. -/
def quadPowNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (m : ℕ) (P : Matrix n k ℝ) : Matrix n n ℝ :=
  ((2 * m : ℕ) : ℝ) • (A * (P * Pᵀ * A) ^ (m - 1))

/-- Definitional expansion of `quadPowNEPvMatrix`. -/
theorem quadPowNEPvMatrix_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (m : ℕ) (P : Matrix n k ℝ) :
    quadPowNEPvMatrix A m P = ((2 * m : ℕ) : ℝ) • (A * (P * Pᵀ * A) ^ (m - 1)) := by rfl

/-- At $m = 1$, `quadPowNEPvMatrix A 1 P` reduces to $2 A$. -/
@[simp]
theorem quadPowNEPvMatrix_one {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) :
    quadPowNEPvMatrix A 1 P = (2 : ℝ) • A := by
  simp [quadPowNEPvMatrix_def]

private lemma isSymm_mul_symm_mul_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A G : Matrix n n ℝ} (hA : A.IsSymm) (hG : G.IsSymm) :
    ∀ d : ℕ, (A * (G * A) ^ d).IsSymm
  | 0 => by simpa using hA
  | d + 1 => by
      have ih := isSymm_mul_symm_mul_pow hA hG d
      have hsplit : A * (G * A) ^ (d + 1) = (A * (G * A) ^ d) * (G * A) := by
        rw [pow_succ, Matrix.mul_assoc]
      rw [Matrix.IsSymm, hsplit, Matrix.transpose_mul, ih.eq, Matrix.transpose_mul, hG.eq, hA.eq]
      have hassoc : (A * G) * (A * (G * A) ^ d) = A * ((G * A) * (G * A) ^ d) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, ← pow_succ', hsplit]

/-- Whenever $A$ is symmetric, `quadPowNEPvMatrix A m P` is symmetric. -/
theorem isSymm_quadPowNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (m : ℕ) (P : Matrix n k ℝ) :
    (quadPowNEPvMatrix A m P).IsSymm := by
  have hPPt : (P * Pᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [quadPowNEPvMatrix_def, Matrix.IsSymm, Matrix.transpose_smul,
    (isSymm_mul_symm_mul_pow hA hPPt (m - 1)).eq]

private lemma exists_symm_sq_eq_of_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∃ R : Matrix n n ℝ, Rᵀ = R ∧ R * R = A := by
  classical
  have hAh := hA.isHermitian
  set U : Matrix n n ℝ := hAh.eigenvectorUnitary.1
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hAh.spectral_theorem
  set s : n → ℝ := fun i ↦ Real.sqrt (hAh.eigenvalues i)
  have hs : (fun i ↦ s i * s i) = hAh.eigenvalues :=
    funext fun i ↦ Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  refine ⟨U * Matrix.diagonal s * Uᵀ, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · calc (U * Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Uᵀ)
        = U * (Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ s i * s i) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = A := by rw [hs, ← hspec]

private lemma mul_pow_succ_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (L : Matrix n k ℝ) (M : Matrix k n ℝ) :
    ∀ d : ℕ, (L * M) ^ (d + 1) = L * (M * L) ^ d * M
  | 0 => by simp
  | d + 1 => by
      rw [pow_succ (L * M) (d + 1), mul_pow_succ_eq L M d]
      calc (L * (M * L) ^ d * M) * (L * M)
          = L * ((M * L) ^ d * (M * L)) * M := by simp only [Matrix.mul_assoc]
        _ = L * (M * L) ^ (d + 1) * M := by rw [← pow_succ]

private lemma posSemidef_mul_transpose {n k : Type*} [Finite n] [Fintype k]
    (B : Matrix n k ℝ) : (B * Bᵀ).PosSemidef := by
  have h : Bᵀᴴ * Bᵀ = B * Bᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self Bᵀ

private lemma mul_orthogonal_mul_transpose {n k : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    (B * Q) * (B * Q)ᵀ = B * Bᵀ := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [Matrix.transpose_mul, Matrix.mul_assoc B Q (Qᵀ * Bᵀ), ← Matrix.mul_assoc Q Qᵀ Bᵀ,
    hQQt, Matrix.one_mul]

/-- Diagonal equality and cross-trace inequality for `quadPowNEPvMatrix A m` when
$A \succeq 0$ and $m \ge 1$. -/
theorem quadPow_cross_trace_le_and_diag {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {m : ℕ} (hm : 1 ≤ m) (P_hat P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    (Pᵀ * quadPowNEPvMatrix A m P * P).trace =
        (2 + 2 * ((m - 1 : ℕ) : ℝ)) * ((Pᵀ * A * P) ^ m).trace ∧
      (P_hatᵀ * quadPowNEPvMatrix A m P * P_hat).trace ≤
        2 * (((P_hat * Q)ᵀ * A * (P_hat * Q)) ^ m).trace +
          2 * ((m - 1 : ℕ) : ℝ) * ((Pᵀ * A * P) ^ m).trace := by
  obtain ⟨R, hRt, hRR⟩ := exists_symm_sq_eq_of_posSemidef hA
  set X : Matrix n n ℝ := (R * P_hat) * (R * P_hat)ᵀ
  set Y : Matrix n n ℝ := (R * P) * (R * P)ᵀ
  have hX_psd : X.PosSemidef := posSemidef_mul_transpose (R * P_hat)
  have hY_psd : Y.PosSemidef := posSemidef_mul_transpose (R * P)
  have hRYR : ∀ d : ℕ, R * Y ^ d * R = A * (P * Pᵀ * A) ^ d := by
    intro d
    induction d with
    | zero => simp [hRR]
    | succ d ih =>
      have hy : Y = R * P * Pᵀ * R := by
        simp only [Y, Matrix.transpose_mul, hRt, Matrix.mul_assoc]
      calc R * Y ^ (d + 1) * R
          = (R * Y ^ d * R) * (P * Pᵀ * (R * R)) := by
              rw [pow_succ, hy]
              simp only [Matrix.mul_assoc]
        _ = (A * (P * Pᵀ * A) ^ d) * (P * Pᵀ * A) := by rw [ih, hRR, Matrix.mul_assoc]
        _ = A * (P * Pᵀ * A) ^ (d + 1) := by rw [Matrix.mul_assoc, ← pow_succ]
  have htr_pow : ∀ M : Matrix n k ℝ,
      (((R * M) * (R * M)ᵀ) ^ m).trace = ((Mᵀ * A * M) ^ m).trace := fun M ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.mpr hm
    set L : Matrix n k ℝ := R * M
    set K : Matrix k n ℝ := (R * M)ᵀ
    have hKL : K * L = Mᵀ * A * M := by
      simp only [K, L, Matrix.transpose_mul, hRt]
      calc Mᵀ * R * (R * M) = Mᵀ * (R * R) * M := by simp only [Matrix.mul_assoc]
        _ = Mᵀ * A * M := by rw [hRR]
    calc ((L * K) ^ (d + 1)).trace
        = (L * (K * L) ^ d * K).trace := by rw [mul_pow_succ_eq L K d]
      _ = (K * (L * (K * L) ^ d)).trace := Matrix.trace_mul_comm _ K
      _ = ((K * L) * (K * L) ^ d).trace := by rw [← Matrix.mul_assoc K L]
      _ = ((Mᵀ * A * M) ^ (d + 1)).trace := by rw [← pow_succ', hKL]
  have htr_quad : ∀ M : Matrix n k ℝ,
      (Mᵀ * quadPowNEPvMatrix A m P * M).trace =
        2 * ((m : ℝ) * (((R * M) * (R * M)ᵀ) * Y ^ (m - 1)).trace) := fun M ↦ by
    rw [quadPowNEPvMatrix_def, ← hRYR (m - 1), Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    congr 2
    calc (Mᵀ * (R * Y ^ (m - 1) * R) * M).trace
        = ((R * M)ᵀ * (Y ^ (m - 1) * (R * M))).trace := by
            simp only [Matrix.transpose_mul, hRt, Matrix.mul_assoc]
      _ = ((Y ^ (m - 1) * (R * M)) * (R * M)ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (((R * M) * (R * M)ᵀ) * Y ^ (m - 1)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Y ^ (m - 1)) _]
  have hm_cast : (2 : ℝ) + 2 * ((m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.mpr hm
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨?_, ?_⟩
  · rw [htr_quad P, ← pow_succ', Nat.sub_add_cancel hm, htr_pow P, hm_cast]
    ring
  · have hXQ : (R * (P_hat * Q)) * (R * (P_hat * Q))ᵀ = X := by
      rw [← Matrix.mul_assoc R P_hat Q]
      exact mul_orthogonal_mul_transpose (R * P_hat) hQ
    have hyoung := posSemidef_trace_mul_pow_le hX_psd hY_psd hm
    rw [htr_quad P_hat, ← htr_pow (P_hat * Q), hXQ, ← htr_pow P]
    linarith

/-- For $A \succeq 0$ and $m \ge 1$, $g(P) = \mathrm{tr}((P^\top A P)^m)$ is an atomic function on
`Matrix.stiefelMatrixSet n k` with `quadPowNEPvMatrix A m` and
$(\underline{\alpha}, \underline{\beta}) = (2, 2(m - 1))$. -/
theorem isAtomicNEPv_trace_quad_pow_stiefel {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    IsAtomicNEPv (fun P ↦ ((Pᵀ * A * P) ^ m).trace) (quadPowNEPvMatrix A m)
      (Matrix.stiefelMatrixSet n k) 2 (2 * ((m - 1 : ℕ) : ℝ)) := by
  have hAsymm : A.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eq
  have hone : (1 : Matrix k k ℝ)ᵀ * 1 = 1 := by rw [Matrix.transpose_one, Matrix.mul_one]
  rw [isAtomicNEPv_def]
  refine ⟨Set.Subset.rfl, by norm_num, by positivity,
    fun P _ ↦ isSymm_quadPowNEPvMatrix hAsymm m P,
    fun P _ ↦ (quadPow_cross_trace_le_and_diag hA hm P P hone).1,
    fun P_hat hPh P _ ↦ ⟨1, hone, by simpa only [Matrix.mul_one] using hPh,
      (quadPow_cross_trace_le_and_diag hA hm P_hat P hone).2⟩⟩

/-- For $A \succeq 0$, any selector $D \in \mathbb{R}^{n \times k}$, and $m \ge 1$,
$g(P) = \mathrm{tr}((P^\top A P)^m)$ is an atomic function on `stiefelPosSelectorSet D` with
`quadPowNEPvMatrix A m` and $(\underline{\alpha}, \underline{\beta}) = (2, 2(m - 1))$. -/
theorem isAtomicNEPv_trace_quad_pow_posSelector {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (D : Matrix n k ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IsAtomicNEPv (fun P ↦ ((Pᵀ * A * P) ^ m).trace) (quadPowNEPvMatrix A m)
      (stiefelPosSelectorSet D) 2 (2 * ((m - 1 : ℕ) : ℝ)) := by
  have hAsymm : A.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eq
  rw [isAtomicNEPv_def]
  refine ⟨stiefelPosSelectorSet_subset_stiefelMatrixSet D, by norm_num, by positivity,
    fun P _ ↦ isSymm_quadPowNEPvMatrix hAsymm m P,
    fun P _ ↦ (quadPow_cross_trace_le_and_diag hA hm P P
      (by rw [Matrix.transpose_one, Matrix.mul_one])).1,
    fun P_hat hPh P _ ↦ ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hPh
  exact ⟨Q, hQ, hPQ, (quadPow_cross_trace_le_and_diag hA hm P_hat P hQ).2⟩

end AtomicTraceTable

/-! ### 3. Counterexample when the partial-derivative sign hypothesis is omitted -/

section ErrataCounterexample

private def errataMatA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

private def errataPStar : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0

private lemma trace_sq_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (M ^ 2).trace = (M 0 0) ^ 2 := by
  simp [sq, Matrix.trace, Matrix.mul_apply]

/-- Explicit counterexample showing that global-maximizer top-eigenvalue optimality fails for an
inequality-type atomic trace composition when the partial-derivative nonnegativity condition
$\psi_i(x) \ge 0$ is omitted: for $A = \mathrm{diag}(2, 1) \succeq 0$,
$T_0(P)_0 = \mathrm{tr}((P^\top A P)^2)$ on $\mathbb{O}^{2 \times 1}$, and $\psi(x) = -x_0$
($\psi_0(x) = -1 < 0$), the global maximizer $P_* = [0, 1]^\top$ has
$H(P_*) = \mathrm{diag}(0, -4)$ and compression eigenvalue $(P_*^\top H(P_*) P_*)_{0, 0} = -4$,
whereas the largest eigenvalue of $H(P_*)$ is $0$. -/
theorem thm_main_NEPv_cvx_part_b_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let T₀ : Matrix (Fin 2) (Fin 1) ℝ → Fin 1 → ℝ := fun P _ ↦ ((Pᵀ * A * P) ^ 2).trace
    let H_fam : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ quadPowNEPvMatrix A 2
    let ψ : (Fin 1 → ℝ) → ℝ := fun x ↦ -x 0
    let P_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
    A.PosSemidef ∧
      IsAtomicNEPvFamily T₀ H_fam (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) 2
        (fun _ ↦ 2) (fun _ ↦ False) ∧
      (ConvexOn ℝ Set.univ ψ ∧ ∀ x, DifferentiableAt ℝ ψ x) ∧
      (P_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
        IsMaxOn (ψ ∘ T₀) (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) P_star) ∧
      compositeNEPvMatrix ψ T₀ H_fam P_star = Matrix.diagonal ![0, -4] ∧
      (P_starᵀ * compositeNEPvMatrix ψ T₀ H_fam P_star * P_star) 0 0 = -4 ∧
      ∃ hH : (compositeNEPvMatrix ψ T₀ H_fam P_star).IsHermitian,
        hH.eigenvalues₀ 0 = 0 := by
  let T₀ : Matrix (Fin 2) (Fin 1) ℝ → Fin 1 → ℝ := fun P _ ↦ ((Pᵀ * errataMatA * P) ^ 2).trace
  let H_fam : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ quadPowNEPvMatrix errataMatA 2
  let ψ : (Fin 1 → ℝ) → ℝ := fun x ↦ -x 0
  change errataMatA.PosSemidef ∧
    IsAtomicNEPvFamily T₀ H_fam (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) 2
      (fun _ ↦ 2) (fun _ ↦ False) ∧
    (ConvexOn ℝ Set.univ ψ ∧ ∀ x, DifferentiableAt ℝ ψ x) ∧
    (errataPStar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      IsMaxOn (ψ ∘ T₀) (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) errataPStar) ∧
    compositeNEPvMatrix ψ T₀ H_fam errataPStar = Matrix.diagonal ![0, -4] ∧
    (errataPStarᵀ * compositeNEPvMatrix ψ T₀ H_fam errataPStar * errataPStar) 0 0 = -4 ∧
    ∃ hH : (compositeNEPvMatrix ψ T₀ H_fam errataPStar).IsHermitian,
      hH.eigenvalues₀ 0 = 0
  have hA_psd : errataMatA.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hatom := (isAtomicNEPv_def _ _ _ _ _).mp
    (isAtomicNEPv_trace_quad_pow_stiefel (k := Fin 1) hA_psd (m := 2) (by norm_num))
  have h2 : (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at hatom
  have hfam : IsAtomicNEPvFamily T₀ H_fam (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) 2
      (fun _ ↦ 2) (fun _ ↦ False) := by
    rw [isAtomicNEPvFamily_def]
    refine ⟨Set.Subset.rfl, by norm_num, fun _ ↦ by norm_num,
      fun _ P hP ↦ hatom.2.2.2.1 P hP,
      fun _ P hP ↦ hatom.2.2.2.2.1 P hP,
      fun P_hat hPh P hP ↦ ?_⟩
    obtain ⟨Q, hQ, hPQ, hle⟩ := hatom.2.2.2.2.2 hPh hP
    exact ⟨Q, hQ, hPQ, fun _ ↦ hle, fun _ hf ↦ False.elim hf⟩
  set Lψ : (Fin 1 → ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))
  have hfderiv_ψ : ∀ x, HasFDerivAt ψ Lψ x := fun x ↦ Lψ.hasFDerivAt
  have hψ_cvx : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hP_star : errataPStar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [errataPStar, Matrix.mul_apply]
  have hT₀_eval : ∀ P : Matrix (Fin 2) (Fin 1) ℝ,
      T₀ P 0 = (2 * (P 0 0) ^ 2 + (P 1 0) ^ 2) ^ 2 := fun P ↦ by
    have h1 : (Pᵀ * errataMatA * P) 0 0 = 2 * (P 0 0) ^ 2 + (P 1 0) ^ 2 := by
      simp [errataMatA, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    dsimp only [T₀]
    rw [trace_sq_fin_one, h1]
  have hmax : IsMaxOn (ψ ∘ T₀) (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) errataPStar := by
    rw [isMaxOn_iff]
    intro P hP
    have h := congr_fun (congr_fun
      (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)) 0) 0
    have horth : (P 0 0) ^ 2 + (P 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
    simp only [Function.comp_apply, ψ, hT₀_eval]
    have hP_star_val : 2 * (errataPStar 0 0) ^ 2 + (errataPStar 1 0) ^ 2 = 1 := by
      simp [errataPStar]
    rw [hP_star_val]
    nlinarith [sq_nonneg (P 0 0)]
  have hcomp_mat : compositeNEPvMatrix ψ T₀ H_fam errataPStar = Matrix.diagonal ![0, -4] := by
    rw [compositeNEPvMatrix_def, Fin.sum_univ_one, partialDeriv_apply,
      (hfderiv_ψ (T₀ errataPStar)).fderiv]
    have hL : Lψ (Pi.single 0 1) = -1 := by simp [Lψ]
    rw [hL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H_fam, quadPowNEPvMatrix_def, errataMatA, errataPStar, Matrix.mul_apply]
  have hΩ_val : (errataPStarᵀ * compositeNEPvMatrix ψ T₀ H_fam errataPStar * errataPStar) 0 0 =
      -4 := by
    rw [hcomp_mat]
    simp [errataPStar, Matrix.mul_apply]
  have hH_herm : (compositeNEPvMatrix ψ T₀ H_fam errataPStar).IsHermitian := by
    rw [hcomp_mat, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have heig0 : hH_herm.eigenvalues₀ 0 = 0 := by
    have hk12 : Fintype.card (Fin 1) ≤ Fintype.card (Fin 2) := by simp
    let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    have he₀ : e₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      ext i j
      fin_cases i
      fin_cases j
      simp [e₀, Matrix.mul_apply]
    have hky_eq : kyFanTopSum hH_herm (Fintype.card (Fin 1)) hk12 =
        hH_herm.eigenvalues₀ 0 := by
      let e1 : Fin 1 ≃ Fin (Fintype.card (Fin 1)) := finCongr (Fintype.card_fin 1).symm
      rw [kyFanTopSum_def, ← e1.sum_comp, Fin.sum_univ_one]
      exact congrArg hH_herm.eigenvalues₀ (Fin.ext rfl)
    have hle_ky := trace_transpose_mul_mul_le_kyFanTopSum hH_herm he₀ hk12
    have htr_e₀ : (e₀ᵀ * compositeNEPvMatrix ψ T₀ H_fam errataPStar * e₀).trace = 0 := by
      rw [hcomp_mat]
      simp [e₀, Matrix.trace, Matrix.mul_apply]
    obtain ⟨P_hat, _, _, _, _, htr_hat⟩ :=
      exists_stiefel_eigenbasis_kyFanTopSum (k := Fin 1) hH_herm hk12
    have htr_hat_le :
        (P_hatᵀ * compositeNEPvMatrix ψ T₀ H_fam errataPStar * P_hat).trace ≤ 0 := by
      rw [hcomp_mat]
      have hexp : (P_hatᵀ * Matrix.diagonal ![0, (-4 : ℝ)] * P_hat).trace =
          -4 * (P_hat 1 0) ^ 2 := by
        simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hexp]
      nlinarith [sq_nonneg (P_hat 1 0)]
    linarith
  exact ⟨hA_psd, hfam, ⟨hψ_cvx, fun x ↦ (hfderiv_ψ x).differentiableAt⟩,
    ⟨hP_star, hmax⟩, hcomp_mat, hΩ_val, ⟨hH_herm, heig0⟩⟩

end ErrataCounterexample

end Papers.arxiv_2609_26675
