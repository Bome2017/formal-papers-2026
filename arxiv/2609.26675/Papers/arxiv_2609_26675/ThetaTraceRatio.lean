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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_26675.NEPvCore

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Regularized `Θ`-Trace Ratio (`0 ≤ θ ≤ 1/2` and `1/2 < θ ≤ 1`)

Formalization of Subsection 6.2 (`\label{ssec:ThetaTR+L21}`) of `arXiv:2609.26675v1` under
standard Lean axioms:

1. Positive-trace rank criteria `pos_trace_quad_of_posSemidef_of_sub_lt_rank` and
   `pos_trace_quad_sq_of_isSymm_of_sub_lt_rank`.
2. Squared `Θ`-trace ratio `thetaTRObj` and convex domain `thetaTRDomain` for
   $0 \le \theta \le 1/2$, convexity `convexOn_thetaTROuterFn`, closed-form gradient
   `thetaTRSmoothedGrad`, NEPv matrix `thetaTRSmoothedNEPvMatrix`, KKT-to-NEPv equivalences
   `isStiefelKKT_thetaTR_iff_of_ne_zero`, LOCG reduced NEPv `locg_thetaTRSmoothedNEPvMatrix`,
   `NEPvAnsatz` (`nepvAnsatz_thetaTR`), and the unconditional maximizer dichotomy
   `isMaxOn_thetaTR_dichotomy_and_nepv`.
3. Modified squared `Θ`-trace ratio `modifiedThetaTRObj` (`1 / 2 < θ ≤ 1`) with `A₁ ^ 2` and
   `θ / 2` (`nepvAnsatz_modifiedThetaTR`, `isMaxOn_modifiedThetaTR_dichotomy_and_nepv`).
4. Source discrepancy counterexamples and repairs for Subsection 6.2.1:
   `thetaTR_kkt_nonsymm_counterexample` ($\psi_3(T_0(P)) = 0$),
   `thetaTR_xi_nonpos_counterexample` (missing absolute value on $\psi_1(x)$ in the stopping
   normalization $\xi$), and `thetaTR_xi_abs_pos` (repaired $|\psi_1|$-normalization positivity).

## Main declarations

* `pos_trace_quad_of_posSemidef_of_sub_lt_rank`, `pos_trace_quad_sq_of_isSymm_of_sub_lt_rank`.
* `thetaTRDomain`, `thetaTROuterFn`, `convexOn_thetaTROuterFn`, `thetaTRCoeff1`, `thetaTRCoeff2`,
  `hasFDerivAt_thetaTROuterFn`, `thetaTRObj`, `thetaTRTraceMap`, `thetaTRNEPvMatrixFam`,
  `isAtomicNEPvFamily_thetaTRTraceMap`, `thetaTRSmoothedGrad`, `thetaTRSmoothedNEPvMatrix`,
  `isSymm_thetaTRSmoothedNEPvMatrix`, `smoothedNEPvMatrix_thetaTR_eq`,
  `euclideanGrad_smoothedRegObj_thetaTRObj`, `thetaTRSmoothedNEPvMatrix_mul_sub_grad`,
  `isStiefelKKT_thetaTR_iff`, `isStiefelKKT_thetaTR_iff_of_ne_zero`,
  `locg_thetaTRSmoothedNEPvMatrix`, `nepvAnsatz_thetaTR`, `isMaxOn_thetaTR_dichotomy_and_nepv`.
* `modifiedThetaTRObj`, `modifiedThetaTRSmoothedNEPvMatrix`, `nepvAnsatz_modifiedThetaTR`,
  `isMaxOn_modifiedThetaTR_dichotomy_and_nepv`.
* `thetaTR_kkt_nonsymm_counterexample`, `thetaTR_xi_printed`, `thetaTR_xi_abs`,
  `thetaTR_xi_nonpos_counterexample`, `thetaTR_xi_abs_pos`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* Subsection 6.2.1 (`\label{sssec:TTR-1}`,
  `\eqref{eq:obj-ThetaTR}`--`\eqref{eq:NEPv-LOCG:ThetaTR}`),
  Subsection 6.2.2 (`\label{sssec:TTR-2}`, `\eqref{eq:obj-ThetaTR-modified}`).

## Formalization notes

1. Section 6 intro (lines 1526--1527) states $P_* \in \mathbb{O}_{D+}^{n \times k}$ for all
   maximizers of Section 6 objectives; for `Θ`TR with $A_2 P_* = 0$,
   $-P_* \in \mathbb{O}_{D+}^{n \times k}$ can occur instead
   (`isMaxOn_thetaTR_dichotomy_and_nepv`).
2. Section 6.2.1 (lines 1663--1666) omits $\psi_3(T_0(P)) \ne 0$ in stating symmetry of $D^\top P$
   at KKT points (`thetaTR_kkt_nonsymm_counterexample`).
3. Section 6.2.1 (lines 1667--1670) writes the stopping normalization factor
   $\xi = \psi_1(x) 2\|A_1\|_{\mathrm{F}} + \psi_2(x) 2\|A_2\|_{\mathrm{F}} +
   \psi_3(x)\|D\|_{\mathrm{F}} + n\alpha$ without $|\cdot|$ around $\psi_1(x) \le 0$, allowing
   $\xi < 0$ (`thetaTR_xi_nonpos_counterexample`); replacing $\psi_1(x)$ by $|\psi_1(x)|$ (as in
   line 912) ensures $\xi > 0$ (`thetaTR_xi_abs_pos`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2609_26675

private lemma isHermitian_of_isSymm_real {n : Type*} {M : Matrix n n ℝ} (h : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.eq

private lemma isSymm_of_posSemidef_real {n : Type*} {M : Matrix n n ℝ} (h : M.PosSemidef) :
    M.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian

private lemma trace_quad_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) :
    ((P * Q)ᵀ * A * (P * Q)).trace = (Pᵀ * A * P).trace := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  calc ((P * Q)ᵀ * A * (P * Q)).trace
      = ((Qᵀ * (Pᵀ * A * P)) * Q).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Q * (Qᵀ * (Pᵀ * A * P))).trace := Matrix.trace_mul_comm _ Q
    _ = ((Q * Qᵀ) * (Pᵀ * A * P)).trace := by rw [← Matrix.mul_assoc]
    _ = (Pᵀ * A * P).trace := by rw [hQr, Matrix.one_mul]

private lemma isSymm_selector_add {n k : Type*} [Fintype k] (D P : Matrix n k ℝ) :
    (D * Pᵀ + P * Dᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

private lemma trace_selector_diag {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    (Pᵀ * (D * Pᵀ + P * Dᵀ) * P).trace = 2 * (Pᵀ * D).trace := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  have hexp : Pᵀ * (D * Pᵀ + P * Dᵀ) * P = Pᵀ * D + Dᵀ * P := by
    calc Pᵀ * (D * Pᵀ + P * Dᵀ) * P
        = Pᵀ * D * (Pᵀ * P) + (Pᵀ * P) * (Dᵀ * P) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Pᵀ * D + Dᵀ * P := by rw [horth, Matrix.mul_one, Matrix.one_mul]
  have htr2 : (Dᵀ * P).trace = (Pᵀ * D).trace := by
    rw [← Matrix.trace_transpose (Dᵀ * P), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hexp, Matrix.trace_add, htr2, two_mul]

private lemma trace_selector_cross_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D : Matrix n k ℝ) {P_hat P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) (hPQ : P_hat * Q ∈ stiefelPosSelectorSet D) :
    (P_hatᵀ * (D * Pᵀ + P * Dᵀ) * P_hat).trace ≤ 2 * ((P_hat * Q)ᵀ * D).trace := by
  set P_tilde : Matrix n k ℝ := P_hat * Q
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hPtP : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  have hPtPt : P_tildeᵀ * P_tilde = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hPQ.1)
  have hPh_eq : P_hat = P_tilde * Qᵀ := by
    simp only [P_tilde, Matrix.mul_assoc, hQr, Matrix.mul_one]
  set X : Matrix k k ℝ := P_tildeᵀ * D
  have hX : X.PosSemidef := hPQ.2
  have htr_eq : (P_hatᵀ * (D * Pᵀ + P * Dᵀ) * P_hat).trace = 2 * (X * (Pᵀ * P_tilde)).trace := by
    have h1 : (P_hatᵀ * (D * Pᵀ + P * Dᵀ) * P_hat).trace =
        2 * (P_hatᵀ * D * Pᵀ * P_hat).trace := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      have hsym : (P_hatᵀ * (P * Dᵀ) * P_hat).trace = (P_hatᵀ * (D * Pᵀ) * P_hat).trace := by
        rw [← Matrix.trace_transpose (P_hatᵀ * (P * Dᵀ) * P_hat)]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hsym, two_mul]; simp only [Matrix.mul_assoc]
    have h2 : (P_hatᵀ * D * Pᵀ * P_hat).trace = (X * (Pᵀ * P_tilde)).trace := by
      calc (P_hatᵀ * D * Pᵀ * P_hat).trace
          = (Q * (X * (Pᵀ * P_tilde) * Qᵀ)).trace := by
              conv_lhs => rw [hPh_eq]
              simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((X * (Pᵀ * P_tilde) * Qᵀ) * Q).trace := Matrix.trace_mul_comm Q _
        _ = (X * (Pᵀ * P_tilde)).trace := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
    rw [h1, h2]
  rw [htr_eq]
  have hbound : (X * (Pᵀ * P_tilde)).trace ≤ X.trace := by
    set U : Matrix k k ℝ := hX.1.eigenvectorUnitary.1
    have hUtU : Uᵀ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hX.1.eigenvectorUnitary
    have hspec : X = U * Matrix.diagonal hX.1.eigenvalues * Uᵀ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hX.1.spectral_theorem
    have htr_lhs : (X * (Pᵀ * P_tilde)).trace =
        ∑ i : k, hX.1.eigenvalues i * ((P * U)ᵀ * (P_tilde * U)) i i := by
      calc (X * (Pᵀ * P_tilde)).trace
          = (U * (Matrix.diagonal hX.1.eigenvalues * (Uᵀ * (Pᵀ * P_tilde)))).trace := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal hX.1.eigenvalues * ((P * U)ᵀ * (P_tilde * U))).trace := by
              rw [Matrix.trace_mul_comm U]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ∑ i : k, hX.1.eigenvalues i * ((P * U)ᵀ * (P_tilde * U)) i i := by
              simp [Matrix.trace, Matrix.diagonal_mul]
    have htr_rhs : X.trace = ∑ i : k, hX.1.eigenvalues i := by
      calc X.trace = (U * (Matrix.diagonal hX.1.eigenvalues * Uᵀ)).trace := by
              conv_lhs => rw [hspec]; rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal hX.1.eigenvalues * (Uᵀ * U)).trace := by
              rw [Matrix.trace_mul_comm U, Matrix.mul_assoc]
        _ = ∑ i : k, hX.1.eigenvalues i := by rw [hUtU, Matrix.mul_one, Matrix.trace_diagonal]
    rw [htr_lhs, htr_rhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcol_sq : ∀ M : Matrix n k ℝ, Mᵀ * M = 1 → ∑ r : n, (M * U) r i ^ 2 = 1 := by
      intro M hM
      have horth : (M * U)ᵀ * (M * U) = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, hM,
          Matrix.one_mul, hUtU]
      have h1 : ((M * U)ᵀ * (M * U)) i i = 1 := by rw [horth, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at h1
      simpa only [Matrix.transpose_apply, sq] using h1
    have hdiag_le : ((P * U)ᵀ * (P_tilde * U)) i i ≤ 1 := by
      have hcs : ∑ r : n, (P * U) r i * (P_tilde * U) r i ≤
          ∑ r : n, ((P * U) r i ^ 2 + (P_tilde * U) r i ^ 2) / 2 :=
        Finset.sum_le_sum fun r _ ↦ by nlinarith [sq_nonneg ((P * U) r i - (P_tilde * U) r i)]
      have hrhs : ∑ r : n, ((P * U) r i ^ 2 + (P_tilde * U) r i ^ 2) / 2 = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hcol_sq P hPtP, hcol_sq P_tilde hPtPt]
        norm_num
      rw [Matrix.mul_apply]
      simpa only [Matrix.transpose_apply] using hcs.trans_eq hrhs
    exact mul_le_of_le_one_right (hX.eigenvalues_nonneg i) hdiag_le
  linarith

private lemma smoothed_reg_term_mul_eq_grad {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (ε₀ : ℝ) (P : Matrix n k ℝ) :
    (∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i) * P =
      smoothedRowL2L1Grad ε₀ P := by
  rw [smoothedRowL2L1Grad_def, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mul, rowL2Norm_sq_eq_trace_rowRankOne]

private lemma kyFanTopSum_mono_of_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hsub : (H₂ - H₁).PosSemidef) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFanTopSum hH₁ r hr ≤ kyFanTopSum hH₂ r hr := by
  have hr' : Fintype.card (Fin r) ≤ Fintype.card n := by simpa using hr
  obtain ⟨P_hat, _, hP_hat, _, _, htr₁⟩ := exists_stiefel_eigenbasis_kyFanTopSum hH₁ hr'
  have hpsd : (P_hatᵀ * (H₂ - H₁) * P_hat).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hsub.conjTranspose_mul_mul_same P_hat
  have hle : (P_hatᵀ * H₁ * P_hat).trace ≤ (P_hatᵀ * H₂ * P_hat).trace := by
    have hnn := hpsd.trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub] at hnn
    linarith
  have htop := trace_transpose_mul_mul_le_kyFanTopSum hH₂ hP_hat hr'
  simpa only [Fintype.card_fin] using htr₁.symm.trans_le (hle.trans htop)

/-! ### 1. Positive-trace rank conditions -/

section RankPositivity

private lemma mul_eq_zero_of_posSemidef_of_trace_quad_eq_zero {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {P : Matrix n k ℝ}
    (htr : (Pᵀ * A * P).trace = 0) : A * P = 0 := by
  have hpsd : (Pᵀ * A * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same P
  have hmat0 : Pᵀ * A * P = 0 := hpsd.trace_eq_zero_iff.mp htr
  ext i j
  have hjj : star (P.col j) ⬝ᵥ (A *ᵥ P.col j) = 0 := by
    have h1 := congr_fun (congr_fun hmat0 j) j
    rw [Matrix.mul_assoc] at h1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, star_trivial,
      Matrix.col_apply, Matrix.mulVec, dotProduct] using h1
  have hcol0 : A *ᵥ P.col j = 0 := hA.dotProduct_mulVec_zero_iff.mp hjj
  have hi := congr_fun hcol0 i
  simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply, Matrix.zero_apply,
    Pi.zero_apply] using hi

/-- Rank-positivity lemma: if $A_1 \succeq 0$ satisfies $|n| - |k| < \mathrm{rank}(A_1)$, then
$\mathrm{tr}(P^\top A_1 P) > 0$ for every $P \in \mathbb{O}^{n \times k}$. -/
theorem pos_trace_quad_of_posSemidef_of_sub_lt_rank {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {A₁ : Matrix n n ℝ} (hA₁ : A₁.PosSemidef)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    0 < (Pᵀ * A₁ * P).trace := by
  have hpsd : (Pᵀ * A₁ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA₁.conjTranspose_mul_mul_same P
  by_contra hle; push Not at hle
  have hAP0 := mul_eq_zero_of_posSemidef_of_trace_quad_eq_zero hA₁
    (le_antisymm hle hpsd.trace_nonneg)
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAP0
  have hPrank : P.rank = Fintype.card k := by
    rw [← Matrix.rank_transpose_mul_self P,
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP), Matrix.rank_one]
  omega

/-- For any symmetric matrix $A_1$, $A_1^2 \succeq 0$ and
$\mathrm{rank}(A_1^2) = \mathrm{rank}(A_1)$. -/
theorem posSemidef_and_rank_sq_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) :
    (A₁ ^ 2).PosSemidef ∧ (A₁ ^ 2).rank = A₁.rank := by
  have hsq : A₁ ^ 2 = A₁ᵀ * A₁ := by rw [sq, hA₁.eq]
  refine ⟨?_, by rw [hsq, Matrix.rank_transpose_mul_self]⟩
  rw [hsq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A₁

/-- Squared rank-positivity lemma: if symmetric $A_1$ satisfies
$|n| - |k| < \mathrm{rank}(A_1)$, then $\mathrm{tr}(P^\top A_1^2 P) > 0$ for every
$P \in \mathbb{O}^{n \times k}$. -/
theorem pos_trace_quad_sq_of_isSymm_of_sub_lt_rank {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A₁ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    0 < (Pᵀ * A₁ ^ 2 * P).trace := by
  obtain ⟨hpsd, hr2⟩ := posSemidef_and_rank_sq_of_isSymm hA₁
  exact pos_trace_quad_of_posSemidef_of_sub_lt_rank hpsd (hr2.symm ▸ hrank) hP

end RankPositivity

/-! ### 2. Subsection 6.2.1: Regularized `Θ`-trace ratio (`0 ≤ θ ≤ 1/2`) -/

section RegularizedThetaTR

/-- Convex domain $\mathfrak{D} = \{x \in \mathbb{R}^3 \mid x_1 > 0,\, x_2 + x_3 \ge 0\}$
(`\eqref{eq:frakD-TTR}`). -/
def thetaTRDomain : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 ≤ x 1 + x 2}

theorem thetaTRDomain_def :
    thetaTRDomain = {x : Fin 3 → ℝ | 0 < x 0 ∧ 0 ≤ x 1 + x 2} := by rfl

@[simp, grind =]
theorem mem_thetaTRDomain_iff {x : Fin 3 → ℝ} :
    x ∈ thetaTRDomain ↔ 0 < x 0 ∧ 0 ≤ x 1 + x 2 := by rfl

/-- Outer function $\psi(x) = (x_2 + x_3)^2 / x_1^{2 \theta}$ (`\eqref{eq:obj-ThetaTR-2}`). -/
noncomputable def thetaTROuterFn (θ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 1 + x 2) ^ 2 / (x 0) ^ (2 * θ)

theorem thetaTROuterFn_def (θ : ℝ) (x : Fin 3 → ℝ) :
    thetaTROuterFn θ x = (x 1 + x 2) ^ 2 / (x 0) ^ (2 * θ) := by rfl

@[simp, grind =]
theorem thetaTROuterFn_apply (θ : ℝ) (x : Fin 3 → ℝ) :
    thetaTROuterFn θ x = (x 1 + x 2) ^ 2 / (x 0) ^ (2 * θ) := by rfl

private lemma convex_combo_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
  by_cases ha0 : a = 0
  · subst ha0; have : b = 1 := by linarith
    subst this; simpa using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hu)
      (mul_nonneg hb hv.le)

/-- Convexity of `thetaTROuterFn θ` on `thetaTRDomain` for $0 \le \theta \le 1/2$. -/
theorem convexOn_thetaTROuterFn {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    ConvexOn ℝ thetaTRDomain (thetaTROuterFn θ) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · simp only [mem_thetaTRDomain_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨convex_combo_pos ha hb hab hx.1 hy.1, by nlinarith⟩
  · simp only [mem_thetaTRDomain_iff] at hx hy
    simp only [thetaTROuterFn_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set p : ℝ := 2 * θ; set u : ℝ := x 0; set v : ℝ := y 0
    set s : ℝ := x 1 + x 2; set t : ℝ := y 1 + y 2
    have hup : 0 < u ^ p := Real.rpow_pos_of_pos hx.1 p
    have hvp : 0 < v ^ p := Real.rpow_pos_of_pos hy.1 p
    have hden : 0 < a * u ^ p + b * v ^ p := convex_combo_pos ha hb hab hup hvp
    have hconc : a * u ^ p + b * v ^ p ≤ (a * u + b * v) ^ p := by
      simpa only [smul_eq_mul] using
        (Real.concaveOn_rpow (p := p) (by linarith) (by linarith)).2 hx.1.le hy.1.le ha hb hab
    rw [show a * x 1 + b * y 1 + (a * x 2 + b * y 2) = a * s + b * t by ring]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) hden hconc).trans ?_
    rw [div_le_iff₀ hden]
    have hdiff : (a * (s ^ 2 / u ^ p) + b * (t ^ 2 / v ^ p)) * (a * u ^ p + b * v ^ p) -
        (a * s + b * t) ^ 2 = a * b * (s * v ^ p - t * u ^ p) ^ 2 / (u ^ p * v ^ p) := by
      field_simp [hup.ne', hvp.ne']; ring
    have hnn : 0 ≤ a * b * (s * v ^ p - t * u ^ p) ^ 2 / (u ^ p * v ^ p) := by positivity
    linarith

/-- First partial derivative coefficient $\psi_1(x) = -2 \theta (x_2 + x_3)^2 / x_1^{2\theta+1}$. -/
noncomputable def thetaTRCoeff1 (θ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -2 * θ * (x 1 + x 2) ^ 2 / (x 0) ^ (2 * θ + 1)

theorem thetaTRCoeff1_def (θ : ℝ) (x : Fin 3 → ℝ) :
    thetaTRCoeff1 θ x = -2 * θ * (x 1 + x 2) ^ 2 / (x 0) ^ (2 * θ + 1) := by rfl

@[simp, grind =]
theorem thetaTRCoeff1_apply (θ : ℝ) (x : Fin 3 → ℝ) :
    thetaTRCoeff1 θ x = -2 * θ * (x 1 + x 2) ^ 2 / (x 0) ^ (2 * θ + 1) := by rfl

/-- Second/third partial derivative coefficient
$\psi_2(x) = \psi_3(x) = 2(x_2 + x_3)/x_1^{2\theta}$. -/
noncomputable def thetaTRCoeff2 (θ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  2 * (x 1 + x 2) / (x 0) ^ (2 * θ)

theorem thetaTRCoeff2_def (θ : ℝ) (x : Fin 3 → ℝ) :
    thetaTRCoeff2 θ x = 2 * (x 1 + x 2) / (x 0) ^ (2 * θ) := by rfl

@[simp, grind =]
theorem thetaTRCoeff2_apply (θ : ℝ) (x : Fin 3 → ℝ) :
    thetaTRCoeff2 θ x = 2 * (x 1 + x 2) / (x 0) ^ (2 * θ) := by rfl

/-- Differentiability and closed-form coordinate partial derivatives of `thetaTROuterFn θ` at
every point $x \in \mathbb{R}^3$ with $x_0 > 0$. -/
theorem hasFDerivAt_thetaTROuterFn (θ : ℝ) {x : Fin 3 → ℝ} (hx : 0 < x 0) :
    DifferentiableAt ℝ (thetaTROuterFn θ) x ∧
      partialDeriv (thetaTROuterFn θ) 0 x = thetaTRCoeff1 θ x ∧
      partialDeriv (thetaTROuterFn θ) 1 x = thetaTRCoeff2 θ x ∧
      partialDeriv (thetaTROuterFn θ) 2 x = thetaTRCoeff2 θ x := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hnum : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1 + y 2) ^ 2)
      ((2 * (x 1 + x 2)) • (p1 + p2)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (x 1 + x 2)) (x 1 + x 2) := by
      simpa using hasDerivAt_pow 2 (x 1 + x 2)
    exact hsq.comp_hasFDerivAt x (p1.hasFDerivAt.add p2.hasFDerivAt)
  have hden : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 0) ^ (-(2 * θ)))
      ((-(2 * θ) * (x 0) ^ (-(2 * θ) - 1)) • p0) x := by
    simpa only [Function.comp_def, p0, ContinuousLinearMap.proj_apply] using
      (Real.hasDerivAt_rpow_const (p := -(2 * θ)) (Or.inl hx.ne')).comp_hasFDerivAt x
        p0.hasFDerivAt
  have hev : (fun y : Fin 3 → ℝ ↦ (y 1 + y 2) ^ 2 * (y 0) ^ (-(2 * θ))) =ᶠ[nhds x]
      thetaTROuterFn θ := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hx] with y hy
    rw [thetaTROuterFn_apply, Real.rpow_neg (le_of_lt hy), div_eq_mul_inv]
  have hf := (hnum.mul hden).congr_of_eventuallyEq hev.symm
  have hfd := hf.fderiv
  refine ⟨hf.differentiableAt, ?_, ?_, ?_⟩
  · rw [partialDeriv_apply, hfd, thetaTRCoeff1_apply]
    simp only [add_apply, smul_apply, p0, p1, p2, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero, smul_eq_mul, mul_one]
    rw [show (x 0) ^ (-(2 * θ) - 1) = ((x 0) ^ (2 * θ + 1))⁻¹ by
      rw [show -(2 * θ) - 1 = -(2 * θ + 1) by ring, Real.rpow_neg hx.le], div_eq_mul_inv]; ring
  · rw [partialDeriv_apply, hfd, thetaTRCoeff2_apply]
    simp only [add_apply, smul_apply, p0, p1, p2, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, smul_eq_mul, mul_zero, mul_one]
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]; ring
  · rw [partialDeriv_apply, hfd, thetaTRCoeff2_apply]
    simp only [add_apply, smul_apply, p0, p1, p2, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), zero_add, smul_eq_mul, mul_zero, mul_one]
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]; ring

/-- Squared `Θ`-trace ratio objective (`\eqref{eq:obj-ThetaTR-1}`). -/
noncomputable def thetaTRObj {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) : ℝ :=
  ((Pᵀ * A₂ * P).trace + (Pᵀ * D).trace) ^ 2 / ((Pᵀ * A₁ * P).trace) ^ (2 * θ)

theorem thetaTRObj_def {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRObj θ A₁ A₂ D P =
      ((Pᵀ * A₂ * P).trace + (Pᵀ * D).trace) ^ 2 / ((Pᵀ * A₁ * P).trace) ^ (2 * θ) := by rfl

@[simp, grind =]
theorem thetaTRObj_apply {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRObj θ A₁ A₂ D P =
      ((Pᵀ * A₂ * P).trace + (Pᵀ * D).trace) ^ 2 / ((Pᵀ * A₁ * P).trace) ^ (2 * θ) := by rfl

/-- Atomic trace map $T_0(P) = [\mathrm{tr}(P^\top A_1 P),\, \mathrm{tr}(P^\top A_2 P),\,
\mathrm{tr}(P^\top D)]^\top$ (`\eqref{eq:obj-ThetaTR-2}`). -/
def thetaTRTraceMap {n k : Type*} [Fintype n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) : Fin 3 → ℝ :=
  ![(Pᵀ * A₁ * P).trace, (Pᵀ * A₂ * P).trace, (Pᵀ * D).trace]

theorem thetaTRTraceMap_def {n k : Type*} [Fintype n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRTraceMap A₁ A₂ D P =
      ![(Pᵀ * A₁ * P).trace, (Pᵀ * A₂ * P).trace, (Pᵀ * D).trace] := by rfl

@[simp, grind =]
theorem thetaTRTraceMap_zero {n k : Type*} [Fintype n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRTraceMap A₁ A₂ D P 0 = (Pᵀ * A₁ * P).trace := by rfl

@[simp, grind =]
theorem thetaTRTraceMap_one {n k : Type*} [Fintype n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRTraceMap A₁ A₂ D P 1 = (Pᵀ * A₂ * P).trace := by rfl

@[simp, grind =]
theorem thetaTRTraceMap_two {n k : Type*} [Fintype n] [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRTraceMap A₁ A₂ D P 2 = (Pᵀ * D).trace := by rfl

/-- Composition identity `thetaTROuterFn θ ∘ thetaTRTraceMap A₁ A₂ D = thetaTRObj θ A₁ A₂ D`. -/
theorem thetaTROuterFn_comp_traceMap {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) :
    thetaTROuterFn θ ∘ thetaTRTraceMap A₁ A₂ D = thetaTRObj θ A₁ A₂ D := by ext P; rfl

/-- Atomic NEPv matrix family $[2 A_1,\, 2 A_2,\, D P^\top + P D^\top]$ for `Θ`-trace ratio. -/
def thetaTRNEPvMatrixFam {n k : Type*} [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) : Fin 3 → Matrix n k ℝ → Matrix n n ℝ :=
  ![fun _ ↦ (2 : ℝ) • A₁, fun _ ↦ (2 : ℝ) • A₂, fun P ↦ D * Pᵀ + P * Dᵀ]

theorem thetaTRNEPvMatrixFam_def {n k : Type*} [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) :
    thetaTRNEPvMatrixFam A₁ A₂ D =
      ![fun _ ↦ (2 : ℝ) • A₁, fun _ ↦ (2 : ℝ) • A₂, fun P ↦ D * Pᵀ + P * Dᵀ] := by rfl

@[simp, grind =]
theorem thetaTRNEPvMatrixFam_zero {n k : Type*} [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRNEPvMatrixFam A₁ A₂ D 0 P = (2 : ℝ) • A₁ := by rfl

@[simp, grind =]
theorem thetaTRNEPvMatrixFam_one {n k : Type*} [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRNEPvMatrixFam A₁ A₂ D 1 P = (2 : ℝ) • A₂ := by rfl

@[simp, grind =]
theorem thetaTRNEPvMatrixFam_two {n k : Type*} [Fintype k]
    (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    thetaTRNEPvMatrixFam A₁ A₂ D 2 P = D * Pᵀ + P * Dᵀ := by rfl

/-- The `Θ`-trace ratio trace map forms a consistent atomic NEPv family on
`stiefelPosSelectorSet D` with $\underline{\alpha} = 2$, $\underline{\beta} = [0, 0, 0]$, and
indices `0, 1` of equality type. -/
theorem isAtomicNEPvFamily_thetaTRTraceMap {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (D : Matrix n k ℝ) :
    IsAtomicNEPvFamily (thetaTRTraceMap A₁ A₂ D) (thetaTRNEPvMatrixFam A₁ A₂ D)
      (stiefelPosSelectorSet D) 2 ![0, 0, 0] (fun i ↦ i = 0 ∨ i = 1) := by
  rw [isAtomicNEPvFamily_def]
  refine ⟨stiefelPosSelectorSet_subset_stiefelMatrixSet D, by norm_num,
    fun i ↦ by fin_cases i <;> simp, fun i P _ ↦ ?_, fun i P hP ↦ ?_, fun P_hat hPh P hP ↦ ?_⟩
  · fin_cases i
    · change ((2 : ℝ) • A₁).IsSymm; exact hA₁.smul (2 : ℝ)
    · change ((2 : ℝ) • A₂).IsSymm; exact hA₂.smul (2 : ℝ)
    · exact isSymm_selector_add D P
  · fin_cases i
    · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    · simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    · simpa using trace_selector_diag D hP.1
  · obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hPh
    have hq1 := trace_quad_mul_orthogonal A₁ P_hat hQ
    have hq2 := trace_quad_mul_orthogonal A₂ P_hat hQ
    refine ⟨Q, hQ, hPQ, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · change (P_hatᵀ * ((2 : ℝ) • A₁) * P_hat).trace ≤
          2 * ((P_hat * Q)ᵀ * A₁ * (P_hat * Q)).trace + 0 * (Pᵀ * A₁ * P).trace
        rw [hq1, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul,
          add_zero]
      · change (P_hatᵀ * ((2 : ℝ) • A₂) * P_hat).trace ≤
          2 * ((P_hat * Q)ᵀ * A₂ * (P_hat * Q)).trace + 0 * (Pᵀ * A₂ * P).trace
        rw [hq2, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul,
          add_zero]
      · simpa using trace_selector_cross_le D hP.1 hQ hPQ
    · rcases hi with rfl | rfl
      · change (P_hatᵀ * ((2 : ℝ) • A₁) * P_hat).trace =
          2 * ((P_hat * Q)ᵀ * A₁ * (P_hat * Q)).trace + 0 * (Pᵀ * A₁ * P).trace
        rw [hq1, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul,
          add_zero]
      · change (P_hatᵀ * ((2 : ℝ) • A₂) * P_hat).trace =
          2 * ((P_hat * Q)ᵀ * A₂ * (P_hat * Q)).trace + 0 * (Pᵀ * A₂ * P).trace
        rw [hq2, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, zero_mul,
          add_zero]

/-- Closed-form Euclidean gradient $\mathscr{H}_{\varepsilon_0}(P)$ for regularized `Θ`-trace
ratio (`\eqref{eq:partD-ThetaTR+L21:scrH-eps}`). -/
noncomputable def thetaTRSmoothedGrad {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    Matrix n k ℝ :=
  let x := thetaTRTraceMap A₁ A₂ D P
  thetaTRCoeff1 θ x • ((2 : ℝ) • (A₁ * P)) + thetaTRCoeff2 θ x • ((2 : ℝ) • (A₂ * P)) +
    thetaTRCoeff2 θ x • D - α • smoothedRowL2L1Grad ε₀ P

theorem thetaTRSmoothedGrad_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    thetaTRSmoothedGrad θ A₁ A₂ D α ε₀ P =
      thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D P) • ((2 : ℝ) • (A₁ * P)) +
        thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • ((2 : ℝ) • (A₂ * P)) +
        thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • D - α • smoothedRowL2L1Grad ε₀ P := by rfl

/-- Closed-form symmetric NEPv matrix $H_{\varepsilon_0}(P)$ for regularized `Θ`-trace ratio
(`\eqref{eq:opt-ThetaTR+L21:H(P)-eps}`). -/
noncomputable def thetaTRSmoothedNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    Matrix n n ℝ :=
  let x := thetaTRTraceMap A₁ A₂ D P
  thetaTRCoeff1 θ x • ((2 : ℝ) • A₁) + thetaTRCoeff2 θ x • ((2 : ℝ) • A₂) +
    thetaTRCoeff2 θ x • (D * Pᵀ + P * Dᵀ) -
      α • ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i

theorem thetaTRSmoothedNEPvMatrix_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P =
      thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D P) • ((2 : ℝ) • A₁) +
        thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • ((2 : ℝ) • A₂) +
        thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • (D * Pᵀ + P * Dᵀ) -
          α • ∑ i : n, (Real.sqrt ((Pᵀ * rowRankOne i * P).trace + ε₀ ^ 2))⁻¹ • rowRankOne i := by
  rfl

/-- Symmetry of `thetaTRSmoothedNEPvMatrix` whenever `A₁` and `A₂` are symmetric. -/
theorem isSymm_thetaTRSmoothedNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (D : Matrix n k ℝ) (α ε₀ : ℝ) (P : Matrix n k ℝ) :
    (thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P).IsSymm := by
  rw [thetaTRSmoothedNEPvMatrix_def]
  refine ((((hA₁.smul (2 : ℝ)).smul _).add ((hA₂.smul (2 : ℝ)).smul _)).add
    ((isSymm_selector_add D P).smul _)).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (isSymm_rowRankOne i).eq]

/-- Identification of `smoothedNEPvMatrix` for `Θ`-trace ratio with `thetaTRSmoothedNEPvMatrix`. -/
theorem smoothedNEPvMatrix_thetaTR_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ) {P : Matrix n k ℝ}
    (hpos : 0 < (Pᵀ * A₁ * P).trace) :
    smoothedNEPvMatrix (thetaTROuterFn θ) (thetaTRTraceMap A₁ A₂ D)
      (thetaTRNEPvMatrixFam A₁ A₂ D) α ε₀ P = thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P := by
  have ⟨_, h0, h1, h2⟩ := hasFDerivAt_thetaTROuterFn θ (x := thetaTRTraceMap A₁ A₂ D P) hpos
  rw [smoothedNEPvMatrix_def, compositeNEPvMatrix_def, Fin.sum_univ_three, h0, h1, h2,
    thetaTRNEPvMatrixFam_zero, thetaTRNEPvMatrixFam_one, thetaTRNEPvMatrixFam_two,
    thetaTRSmoothedNEPvMatrix_def]

/-- Differentiability and closed-form Euclidean gradient of regularized `Θ`-trace ratio. -/
theorem euclideanGrad_smoothedRegObj_thetaTRObj {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (θ : ℝ) {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (hA₂ : A₂.IsSymm) (D : Matrix n k ℝ) (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) {P : Matrix n k ℝ}
    (hpos : 0 < (Pᵀ * A₁ * P).trace) :
    DifferentiableAt ℝ (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀) P ∧
      euclideanGrad (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀) P =
        thetaTRSmoothedGrad θ A₁ A₂ D α ε₀ P := by
  have hfun : smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀ =
      fun Q ↦ thetaTRObj θ A₁ A₂ D Q - α * smoothedRowL2L1 ε₀ Q :=
    funext (smoothedRegObj_def _ _ _)
  have hT₀ : ∀ r : Fin 3, DifferentiableAt ℝ (fun Q ↦ thetaTRTraceMap A₁ A₂ D Q r) P := fun r ↦ by
    fin_cases r
    · exact (hasFDerivAt_trace_quad hA₁ P).differentiableAt
    · exact (hasFDerivAt_trace_quad hA₂ P).differentiableAt
    · exact (hasFDerivAt_trace_transpose_mul D P).differentiableAt
  have ⟨hψ_diff, h0, h1, h2⟩ := hasFDerivAt_thetaTROuterFn θ (x := thetaTRTraceMap A₁ A₂ D P) hpos
  have ⟨hcomp_diff, hcomp_grad⟩ := euclideanGrad_comp_pi hT₀ hψ_diff
  rw [thetaTROuterFn_comp_traceMap] at hcomp_diff hcomp_grad
  have hsm := (hasFDerivAt_smoothedRowL2L1 hε₀ P).differentiableAt
  have hreg_grad : euclideanGrad (smoothedRowL2L1 ε₀) P = smoothedRowL2L1Grad ε₀ P :=
    (euclideanGrad_eq_of_hasFDerivAt (hasFDerivAt_smoothedRowL2L1 hε₀ P) fun E ↦ by
      rw [smoothedRowL2L1FDeriv_apply, ← smoothedRowL2L1Grad_def]).2
  rw [hfun]
  refine ⟨hcomp_diff.fun_sub (hsm.const_mul α), ?_⟩
  rw [euclideanGrad_sub hcomp_diff (hsm.const_mul α), hcomp_grad, Fin.sum_univ_three,
    ← partialDeriv_apply, ← partialDeriv_apply, ← partialDeriv_apply, h0, h1, h2,
    show (fun Q ↦ thetaTRTraceMap A₁ A₂ D Q 0) = (fun Q ↦ (Qᵀ * A₁ * Q).trace) from rfl,
    show (fun Q ↦ thetaTRTraceMap A₁ A₂ D Q 1) = (fun Q ↦ (Qᵀ * A₂ * Q).trace) from rfl,
    show (fun Q ↦ thetaTRTraceMap A₁ A₂ D Q 2) = (fun Q ↦ (Qᵀ * D).trace) from rfl,
    euclideanGrad_trace_quad hA₁ P, euclideanGrad_trace_quad hA₂ P,
    euclideanGrad_trace_transpose_mul D P, euclideanGrad_smul α, hreg_grad,
    thetaTRSmoothedGrad_def]

/-- Structural identity $H_{\varepsilon_0}(P) P - \mathscr{H}_{\varepsilon_0}(P) =
P (\psi_3(T_0(P)) D^\top P)$ for $P \in \mathbb{O}^{n \times k}$. -/
theorem thetaTRSmoothedNEPvMatrix_mul_sub_grad {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ)
    (α ε₀ : ℝ) {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P * P - thetaTRSmoothedGrad θ A₁ A₂ D α ε₀ P =
      P * (thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • (Dᵀ * P)) := by
  have horth : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  rw [thetaTRSmoothedNEPvMatrix_def, thetaTRSmoothedGrad_def, Matrix.sub_mul, Matrix.add_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, smoothed_reg_term_mul_eq_grad, Matrix.add_mul,
    Matrix.mul_assoc D Pᵀ P, horth, Matrix.mul_one, Matrix.mul_assoc P Dᵀ P, smul_add,
    Matrix.mul_smul]
  abel

/-- Exact KKT-to-NEPv equivalence for regularized `Θ`-trace ratio. -/
theorem isStiefelKKT_thetaTR_iff {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (θ : ℝ) {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (D : Matrix n k ℝ) (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) (hpos : 0 < (Pᵀ * A₁ * P).trace) :
    IsStiefelKKT (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀) P ↔
      IsNEPvSolution (thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀) P ∧
        (thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • (Dᵀ * P)).IsSymm := by
  have hrel : thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P * P -
      euclideanGrad (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀) P =
      P * (fun Q ↦ thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D Q) • (Dᵀ * Q)) P := by
    rw [(euclideanGrad_smoothedRegObj_thetaTRObj θ hA₁ hA₂ D α hε₀ hpos).2]
    exact thetaTRSmoothedNEPvMatrix_mul_sub_grad θ A₁ A₂ D α ε₀ hP
  exact isStiefelKKT_iff_isNEPvSolution_and_isSymm
    (ℳ := fun Q ↦ thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D Q) • (Dᵀ * Q)) hP
    (isSymm_thetaTRSmoothedNEPvMatrix θ hA₁ hA₂ D α ε₀ P) hrel

/-- Non-degenerate KKT-to-NEPv equivalence for regularized `Θ`-trace ratio when
`thetaTRObj θ A₁ A₂ D P ≠ 0`. -/
theorem isStiefelKKT_thetaTR_iff_of_ne_zero {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (θ : ℝ) {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (D : Matrix n k ℝ) (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) (hpos : 0 < (Pᵀ * A₁ * P).trace)
    (hne : thetaTRObj θ A₁ A₂ D P ≠ 0) :
    IsStiefelKKT (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀) P ↔
      IsNEPvSolution (thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀) P ∧ (Dᵀ * P).IsSymm := by
  rw [isStiefelKKT_thetaTR_iff θ hA₁ hA₂ D α hε₀ hP hpos]
  have hsum_ne : (Pᵀ * A₂ * P).trace + (Pᵀ * D).trace ≠ 0 := fun h0 ↦
    hne (by simp [thetaTRObj_apply, h0])
  have hc_ne : thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) ≠ 0 := by
    rw [thetaTRCoeff2_apply, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two]
    exact div_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hsum_ne) (Real.rpow_pos_of_pos hpos _).ne'
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.smul _⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] using
    h.smul (thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P))⁻¹

/-- LOCG reduced NEPv matrix formula for regularized `Θ`-trace ratio
(`\eqref{eq:NEPv-LOCG:ThetaTR}`), assuming $W \in \mathbb{O}^{n \times m}$ ($W^\top W = I_m$). -/
theorem locg_thetaTRSmoothedNEPvMatrix {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype k] (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ)
    {W : Matrix n m ℝ} (hW : W ∈ Matrix.stiefelMatrixSet n m) (Z : Matrix m k ℝ) :
    Wᵀ * thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ (W * Z) * W =
      let x := thetaTRTraceMap A₁ A₂ D (W * Z)
      thetaTRCoeff1 θ x • ((2 : ℝ) • (Wᵀ * A₁ * W)) +
        thetaTRCoeff2 θ x • ((2 : ℝ) • (Wᵀ * A₂ * W)) +
        thetaTRCoeff2 θ x • ((Wᵀ * D) * Zᵀ + Z * (Wᵀ * D)ᵀ) -
          α • ∑ i : n, (Real.sqrt ((Zᵀ * (Wᵀ * rowRankOne i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
            (Wᵀ * rowRankOne i * W) := by
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hW)
  have hsel : Wᵀ * (D * (W * Z)ᵀ + W * Z * Dᵀ) * W = (Wᵀ * D) * Zᵀ + Z * (Wᵀ * D)ᵀ := by
    calc Wᵀ * (D * (W * Z)ᵀ + W * Z * Dᵀ) * W
        = Wᵀ * D * Zᵀ * (Wᵀ * W) + (Wᵀ * W) * (Z * (Dᵀ * W)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Wᵀ * D) * Zᵀ + Z * (Wᵀ * D)ᵀ := by
            rw [hWtW, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [thetaTRSmoothedNEPvMatrix_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hsel' : Wᵀ * (D * (Zᵀ * (Wᵀ * W))) + Wᵀ * (W * (Z * (Dᵀ * W))) =
      Wᵀ * (D * Zᵀ) + Z * (Dᵀ * W) := by
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc] using hsel
  simp only [Matrix.transpose_transpose, ← hsel']

/-- Regularized `Θ`-trace ratio satisfies `NEPvAnsatz` on `stiefelPosSelectorSet D` with constant
`1 / 2` for $0 \le \theta \le 1/2$. -/
theorem nepvAnsatz_thetaTR {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.PosSemidef)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank) (hA₂ : A₂.PosSemidef)
    (D : Matrix n k ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀)
      (thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀) (stiefelPosSelectorSet D) (1 / 2) := by
  have hmemD : ∀ P ∈ stiefelPosSelectorSet D, thetaTRTraceMap A₁ A₂ D P ∈ thetaTRDomain := by
    intro P hP
    rw [mem_thetaTRDomain_iff, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two]
    have h2 : 0 ≤ (Pᵀ * A₂ * P).trace := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA₂.conjTranspose_mul_mul_same P).trace_nonneg
    exact ⟨pos_trace_quad_of_posSemidef_of_sub_lt_rank hA₁ hrank hP.1,
      add_nonneg h2 hP.2.trace_nonneg⟩
  have hans := smoothedRegObj_nepvAnsatz
    (isAtomicNEPvFamily_thetaTRTraceMap (isSymm_of_posSemidef_real hA₁)
      (isSymm_of_posSemidef_real hA₂) D)
    hmemD (convexOn_thetaTROuterFn hθ0 hθ1)
    (fun P hP ↦ (hasFDerivAt_thetaTROuterFn θ (hmemD P hP).1).1)
    (fun P hP i hi ↦ by
      fin_cases i
      · exact absurd (Or.inl rfl) hi
      · exact absurd (Or.inr rfl) hi
      · change 0 ≤ partialDeriv (thetaTROuterFn θ) 2 (thetaTRTraceMap A₁ A₂ D P)
        rw [(hasFDerivAt_thetaTROuterFn θ (hmemD P hP).1).2.2.2, thetaTRCoeff2_apply]
        exact div_nonneg (mul_nonneg zero_le_two (hmemD P hP).2)
          (Real.rpow_pos_of_pos (hmemD P hP).1 _).le)
    hα hε₀
  rw [thetaTROuterFn_comp_traceMap, nepvAnsatz_iff] at hans
  obtain ⟨hsub, hω, hsymm, hstep⟩ := hans
  have hEq : ∀ P ∈ stiefelPosSelectorSet D,
      smoothedNEPvMatrix (thetaTROuterFn θ) (thetaTRTraceMap A₁ A₂ D)
        (thetaTRNEPvMatrixFam A₁ A₂ D) α ε₀ P = thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P :=
    fun P hP ↦ smoothedNEPvMatrix_thetaTR_eq θ A₁ A₂ D α ε₀ (hmemD P hP).1
  refine nepvAnsatz_iff.mpr ⟨hsub, hω, fun P hP ↦ hEq P hP ▸ hsymm P hP,
    fun P_hat hPh P hP η htr ↦ ?_⟩
  rw [← hEq P hP] at htr
  exact hstep hPh hP η htr

/-- Strengthened unconditional maximizer dichotomy and NEPv/top-eigenvalue optimality for
regularized `Θ`-trace ratio ($0 \le \theta \le 1/2$). -/
theorem isMaxOn_thetaTR_dichotomy_and_nepv {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.PosSemidef)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank) (hA₂ : A₂.PosSemidef)
    (D : Matrix n k ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P_star : Matrix n k ℝ}
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    ((P_star ∈ stiefelPosSelectorSet D ∧ thetaTRTraceMap A₁ A₂ D P_star ∈ thetaTRDomain) ∨
        (-P_star ∈ stiefelPosSelectorSet D ∧ A₂ * P_star = 0 ∧
          thetaTRTraceMap A₁ A₂ D (-P_star) ∈ thetaTRDomain)) ∧
      IsNEPvSolution (thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀) P_star ∧
      ∀ (hH : (thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P_star * P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hans := nepvAnsatz_thetaTR hθ0 hθ1 hA₁ hrank hA₂ D hα hε₀
  have hA₁s := isSymm_of_posSemidef_real hA₁
  have hA₂s := isSymm_of_posSemidef_real hA₂
  obtain ⟨Q, hQ, hPQ⟩ := exists_orthogonal_mul_mem_stiefelPosSelectorSet D hP_star
  set a₁ : ℝ := (P_starᵀ * A₁ * P_star).trace
  set a₂ : ℝ := (P_starᵀ * A₂ * P_star).trace
  set d : ℝ := (P_starᵀ * D).trace
  set d_tilde : ℝ := ((P_star * Q)ᵀ * D).trace
  have ha₁ : 0 < a₁ := pos_trace_quad_of_posSemidef_of_sub_lt_rank hA₁ hrank hP_star
  have ha₂ : 0 ≤ a₂ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hA₂.conjTranspose_mul_mul_same P_star).trace_nonneg
  have habs_d : |d| ≤ d_tilde := abs_trace_transpose_mul_le_of_mem_stiefelPosSelectorSet hQ hPQ
  have hd_tilde_nn : 0 ≤ d_tilde := (abs_nonneg d).trans habs_d
  have hle_max := isMaxOn_iff.mp hmax (P_star * Q) hPQ.1
  rw [smoothedRegObj_apply, smoothedRegObj_apply, thetaTRObj_apply, thetaTRObj_apply,
    trace_quad_mul_orthogonal A₁ P_star hQ, trace_quad_mul_orthogonal A₂ P_star hQ,
    smoothedRowL2L1_mul_orthogonal ε₀ P_star hQ] at hle_max
  have hpow_pos : 0 < a₁ ^ (2 * θ) := Real.rpow_pos_of_pos ha₁ (2 * θ)
  have hsq_le : (a₂ + d_tilde) ^ 2 ≤ (a₂ + d) ^ 2 :=
    (div_le_div_iff_of_pos_right hpow_pos).mp (by linarith)
  have hsq_ge : (a₂ + d) ^ 2 ≤ (a₂ + d_tilde) ^ 2 := by
    have h1 : -(a₂ + d_tilde) ≤ a₂ + d := by linarith [(abs_le.mp habs_d).1]
    have h2 : a₂ + d ≤ a₂ + d_tilde := by linarith [(abs_le.mp habs_d).2]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (le_antisymm hsq_ge hsq_le) with hpos_case | hneg_case
  · have hmem : P_star ∈ stiefelPosSelectorSet D :=
      (trace_transpose_mul_eq_iff_mem_stiefelPosSelectorSet hQ hPQ).mp (by linarith)
    have hmemD : thetaTRTraceMap A₁ A₂ D P_star ∈ thetaTRDomain :=
      ⟨ha₁, by dsimp [thetaTRTraceMap]; linarith⟩
    have hres := isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hmem
      (isMaxOn_iff.mpr fun R hR ↦ isMaxOn_iff.mp hmax R hR.1)
    exact ⟨Or.inl ⟨hmem, hmemD⟩, hres.1, hres.2⟩
  · have hd_lb : -d_tilde ≤ d := (abs_le.mp habs_d).1
    have ha₂0 : a₂ = 0 := by linarith
    have hA₂P0 : A₂ * P_star = 0 := mul_eq_zero_of_posSemidef_of_trace_quad_eq_zero hA₂ ha₂0
    have hneg_mem : -P_star ∈ stiefelPosSelectorSet D :=
      (neg_trace_transpose_mul_eq_iff_neg_mem_stiefelPosSelectorSet hQ hPQ).mp (by linarith)
    have hneg_trA₁ : ((-P_star)ᵀ * A₁ * (-P_star)).trace = a₁ := by simp [a₁]
    have hneg_trA₂ : ((-P_star)ᵀ * A₂ * (-P_star)).trace = 0 := by simp [ha₂0, a₂]
    have hneg_trD : ((-P_star)ᵀ * D).trace = -d := by simp [d]
    have hneg_memD : thetaTRTraceMap A₁ A₂ D (-P_star) ∈ thetaTRDomain := by
      rw [mem_thetaTRDomain_iff, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two,
        hneg_trA₁, hneg_trA₂, hneg_trD]
      exact ⟨ha₁, by linarith⟩
    have hneg_val : smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀ (-P_star) =
        smoothedRegObj (thetaTRObj θ A₁ A₂ D) α ε₀ P_star := by
      rw [smoothedRegObj_apply, smoothedRegObj_apply, thetaTRObj_apply, thetaTRObj_apply,
        hneg_trA₁, hneg_trA₂, hneg_trD, smoothedRowL2L1_neg_matrix]
      have : (0 + -d) ^ 2 = (a₂ + d) ^ 2 := by rw [ha₂0]; ring
      rw [this]
    have hres_neg := isMaxOn_imp_isNEPvSolution_and_eigenvalues₀_eq hans hneg_mem
      (isMaxOn_iff.mpr fun R hR ↦ hneg_val.symm ▸ isMaxOn_iff.mp hmax R hR.1)
    set H_pos := thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P_star
    set H_neg := thetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ (-P_star)
    have hH_pos_symm := isSymm_thetaTRSmoothedNEPvMatrix θ hA₁s hA₂s D α ε₀ P_star
    have hH_neg_symm := isSymm_thetaTRSmoothedNEPvMatrix θ hA₁s hA₂s D α ε₀ (-P_star)
    have hH_pos_herm := isHermitian_of_isSymm_real hH_pos_symm
    have hH_neg_herm := isHermitian_of_isSymm_real hH_neg_symm
    have hc1_eq : thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D (-P_star)) =
        thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D P_star) := by
      simp only [thetaTRCoeff1_apply, thetaTRTraceMap_zero, thetaTRTraceMap_one,
        thetaTRTraceMap_two, hneg_trA₁, hneg_trA₂, hneg_trD]
      change -2 * θ * (0 + -d) ^ 2 / a₁ ^ (2 * θ + 1) = -2 * θ * (a₂ + d) ^ 2 / a₁ ^ (2 * θ + 1)
      rw [ha₂0]; ring
    have hc2_neg : thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star)) =
        -thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P_star) := by
      simp only [thetaTRCoeff2_apply, thetaTRTraceMap_zero, thetaTRTraceMap_one,
        thetaTRTraceMap_two, hneg_trA₁, hneg_trA₂, hneg_trD]
      change 2 * (0 + -d) / a₁ ^ (2 * θ) = -(2 * (a₂ + d) / a₁ ^ (2 * θ))
      rw [ha₂0]; ring
    have hc2_neg_nn : 0 ≤ thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star)) := by
      rw [thetaTRCoeff2_apply, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two,
        hneg_trA₁, hneg_trA₂, hneg_trD]
      exact div_nonneg (by linarith) hpow_pos.le
    have hH_diff : H_neg - H_pos =
        (4 * thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star))) • A₂ := by
      have hsel_neg : thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star)) •
          (D * (-P_star)ᵀ + (-P_star) * Dᵀ) =
          thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P_star) • (D * P_starᵀ + P_star * Dᵀ) := by
        rw [hc2_neg, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, smul_neg,
          neg_smul, neg_neg]
      have hreg_neg :
          (∑ i : n, (Real.sqrt (((-P_star)ᵀ * rowRankOne i * (-P_star)).trace + ε₀ ^ 2))⁻¹ •
            rowRankOne i) =
          ∑ i : n, (Real.sqrt ((P_starᵀ * rowRankOne i * P_star).trace + ε₀ ^ 2))⁻¹ •
            rowRankOne i := Finset.sum_congr rfl fun i _ ↦ by simp
      simp only [H_neg, H_pos, thetaTRSmoothedNEPvMatrix_def, hc1_eq, hsel_neg, hreg_neg]
      have hsub_A₂ : thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star)) • ((2 : ℝ) • A₂) -
          thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P_star) • ((2 : ℝ) • A₂) =
          (4 * thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star))) • A₂ := by
        rw [show thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P_star) =
            -thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D (-P_star)) by linarith,
          smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      rw [← hsub_A₂]; abel
    have hk0 : Fintype.card k ≤ Fintype.card n :=
      (Matrix.mem_stiefelMatrixSet_iff.mp hP_star).card_le
    have htr_eq_neg : (P_starᵀ * H_pos * P_star).trace =
        ((-P_star)ᵀ * H_neg * (-P_star)).trace := by
      have hHP_eq : H_pos * P_star = H_neg * P_star :=
        (sub_eq_zero.mp (by rw [← Matrix.sub_mul, hH_diff, Matrix.smul_mul, hA₂P0, smul_zero])).symm
      calc (P_starᵀ * H_pos * P_star).trace
          = (P_starᵀ * (H_neg * P_star)).trace := by rw [Matrix.mul_assoc, hHP_eq]
        _ = ((-P_star)ᵀ * H_neg * (-P_star)).trace := by simp [Matrix.mul_assoc]
    have hneg_top : ((-P_star)ᵀ * H_neg * (-P_star)).trace =
        kyFanTopSum hH_neg_herm (Fintype.card k) hk0 := by
      have hΩ_neg : ((-P_star)ᵀ * H_neg * (-P_star)).IsHermitian := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_mul (-P_star) hH_neg_herm
      rw [hΩ_neg.trace_eq_sum_eigenvalues, kyFanTopSum_def]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card k))
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hΩ_neg.eigenvalues_apply_equivOfCardEq j]
      exact hres_neg.2 hH_neg_herm hΩ_neg hk0 j
    have hkf_mono := kyFanTopSum_mono_of_sub_posSemidef hH_pos_herm hH_neg_herm
      (hH_diff ▸ hA₂.smul (by linarith)) (Fintype.card k) hk0
    have htr_top : (P_starᵀ * H_pos * P_star).trace =
        kyFanTopSum hH_pos_herm (Fintype.card k) hk0 :=
      le_antisymm (trace_transpose_mul_mul_le_kyFanTopSum hH_pos_herm hP_star hk0)
        (hkf_mono.trans_eq (htr_eq_neg.trans hneg_top).symm)
    obtain ⟨hHP, heig⟩ :=
      eq_mul_compression_and_eigenvalues₀_eq_of_trace_eq_kyFanTopSum hH_pos_herm hP_star hk0 htr_top
    refine ⟨Or.inr ⟨hneg_mem, hA₂P0, hneg_memD⟩,
      (isNEPvSolution_iff_mul_eq_compression hP_star hH_pos_symm).mpr hHP, ?_⟩
    intro _ hΩ _ j; exact heig hΩ j

end RegularizedThetaTR

/-! ### 3. Subsection 6.2.2: Workaround for `1/2 < θ ≤ 1` -/

section ModifiedThetaTR

/-- Modified squared `Θ`-trace ratio objective for the workaround $1/2 < \theta \le 1$
(`\eqref{eq:obj-ThetaTR-modified}`). -/
noncomputable def modifiedThetaTRObj {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) : ℝ :=
  thetaTRObj (θ / 2) (A₁ ^ 2) A₂ D P

theorem modifiedThetaTRObj_def {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    modifiedThetaTRObj θ A₁ A₂ D P = thetaTRObj (θ / 2) (A₁ ^ 2) A₂ D P := by rfl

@[simp, grind =]
theorem modifiedThetaTRObj_apply {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) :
    modifiedThetaTRObj θ A₁ A₂ D P = thetaTRObj (θ / 2) (A₁ ^ 2) A₂ D P := by rfl

/-- Symmetric NEPv matrix for the modified `Θ`-trace ratio workaround ($1/2 < \theta \le 1$). -/
noncomputable def modifiedThetaTRSmoothedNEPvMatrix {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ)
    (P : Matrix n k ℝ) : Matrix n n ℝ :=
  thetaTRSmoothedNEPvMatrix (θ / 2) (A₁ ^ 2) A₂ D α ε₀ P

theorem modifiedThetaTRSmoothedNEPvMatrix_def {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D : Matrix n k ℝ) (α ε₀ : ℝ)
    (P : Matrix n k ℝ) :
    modifiedThetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P =
      thetaTRSmoothedNEPvMatrix (θ / 2) (A₁ ^ 2) A₂ D α ε₀ P := by rfl

/-- The modified `Θ`-trace ratio workaround satisfies `NEPvAnsatz` on `stiefelPosSelectorSet D`
with constant `1 / 2` for $1/2 < \theta \le 1$. -/
theorem nepvAnsatz_modifiedThetaTR {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] {θ : ℝ} (hθ0 : 1 / 2 < θ) (hθ1 : θ ≤ 1)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank) (hA₂ : A₂.PosSemidef)
    (D : Matrix n k ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) :
    NEPvAnsatz (smoothedRegObj (modifiedThetaTRObj θ A₁ A₂ D) α ε₀)
      (modifiedThetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀) (stiefelPosSelectorSet D) (1 / 2) := by
  obtain ⟨hpsd, hr2⟩ := posSemidef_and_rank_sq_of_isSymm hA₁
  exact nepvAnsatz_thetaTR (θ := θ / 2) (by linarith) (by linarith) hpsd (hr2.symm ▸ hrank)
    hA₂ D hα hε₀

/-- Strengthened unconditional maximizer dichotomy and NEPv/top-eigenvalue optimality for the
modified `Θ`-trace ratio workaround ($1/2 < \theta \le 1$). -/
theorem isMaxOn_modifiedThetaTR_dichotomy_and_nepv {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {θ : ℝ} (hθ0 : 1 / 2 < θ) (hθ1 : θ ≤ 1)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (hrank : Fintype.card n - Fintype.card k < A₁.rank) (hA₂ : A₂.PosSemidef)
    (D : Matrix n k ℝ) {α ε₀ : ℝ} (hα : 0 ≤ α) (hε₀ : ε₀ ≠ 0) {P_star : Matrix n k ℝ}
    (hP_star : P_star ∈ Matrix.stiefelMatrixSet n k)
    (hmax : IsMaxOn (smoothedRegObj (modifiedThetaTRObj θ A₁ A₂ D) α ε₀)
      (Matrix.stiefelMatrixSet n k) P_star) :
    ((P_star ∈ stiefelPosSelectorSet D ∧ thetaTRTraceMap (A₁ ^ 2) A₂ D P_star ∈ thetaTRDomain) ∨
        (-P_star ∈ stiefelPosSelectorSet D ∧ A₂ * P_star = 0 ∧
          thetaTRTraceMap (A₁ ^ 2) A₂ D (-P_star) ∈ thetaTRDomain)) ∧
      IsNEPvSolution (modifiedThetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀) P_star ∧
      ∀ (hH : (modifiedThetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P_star).IsHermitian)
        (hΩ : (P_starᵀ * modifiedThetaTRSmoothedNEPvMatrix θ A₁ A₂ D α ε₀ P_star *
          P_star).IsHermitian)
        (hk : Fintype.card k ≤ Fintype.card n) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  obtain ⟨hpsd, hr2⟩ := posSemidef_and_rank_sq_of_isSymm hA₁
  exact isMaxOn_thetaTR_dichotomy_and_nepv (θ := θ / 2) (by linarith) (by linarith) hpsd
    (hr2.symm ▸ hrank) hA₂ D hα hε₀ hP_star hmax

end ModifiedThetaTR

/-! ### 4. Subsection 6.2.1 KKT-symmetry and `ξ`-normalization errata -/

section ThetaTRErrata

/-- Counterexample showing that at a Stiefel KKT point with $\psi_3(T_0(P)) = 0$ in Section 6.2.1,
`IsStiefelKKT` and `IsNEPvSolution` hold while $D^\top P$ is not symmetric. -/
theorem thetaTR_kkt_nonsymm_counterexample :
    ∃ (A₁ A₂ D P : Matrix (Fin 2) (Fin 2) ℝ),
      A₁.PosSemidef ∧ Fintype.card (Fin 2) - Fintype.card (Fin 2) < A₁.rank ∧
        A₂.PosSemidef ∧ P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
        IsStiefelKKT (smoothedRegObj (thetaTRObj (1 / 4) A₁ A₂ D) 1 1) P ∧
        IsNEPvSolution (thetaTRSmoothedNEPvMatrix (1 / 4) A₁ A₂ D 1 1) P ∧
        ¬ (Dᵀ * P).IsSymm := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) :=
    Matrix.isOrthonormalCols_one
  have htr1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 * 1).trace = 2 := by simp [Matrix.trace]
  have htrD : D.trace = 0 := by simp [D, Matrix.trace]
  have hc0 : thetaTRCoeff2 (1 / 4) (thetaTRTraceMap (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 D 1) = 0 := by
    simp [thetaTRCoeff2_apply, thetaTRTraceMap_def, htrD]
  have hnepv : IsNEPvSolution (thetaTRSmoothedNEPvMatrix (1 / 4) 1 0 D 1 1) 1 :=
    (isNEPvSolution_iff_mul_eq_compression hP
      (isSymm_thetaTRSmoothedNEPvMatrix (1 / 4) Matrix.isSymm_one Matrix.isSymm_zero D 1 1 1)).mpr
      (by simp)
  have hkkt : IsStiefelKKT (smoothedRegObj (thetaTRObj (1 / 4) 1 0 D) 1 1) 1 := by
    rw [isStiefelKKT_thetaTR_iff (1 / 4) Matrix.isSymm_one Matrix.isSymm_zero D 1 one_ne_zero hP
      (by linarith)]
    exact ⟨hnepv, by rw [hc0, zero_smul]; exact Matrix.isSymm_zero⟩
  refine ⟨1, 0, D, 1, Matrix.PosSemidef.one, by simp [Matrix.rank_one], Matrix.PosSemidef.zero,
    hP, hkkt, hnepv, fun hsymm ↦ ?_⟩
  have h01 := congr_fun (congr_fun hsymm.eq 0) 1
  simp [D, Function.swap] at h01

/-- Printed KKT normalization factor $\xi$ from Section 6.2.1 (`NEPvL21rep.tex`, line 1669):
$\psi_1(x) 2\|A_1\|_{\mathrm{F}} + \psi_2(x) 2\|A_2\|_{\mathrm{F}} + \psi_3(x) \|D\|_{\mathrm{F}}
+ n \alpha$, which omits absolute values around $\psi_1(x) \le 0$. -/
noncomputable def thetaTR_xi_printed {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) (α : ℝ) : ℝ :=
  let x := thetaTRTraceMap A₁ A₂ D P
  thetaTRCoeff1 θ x * (2 * ‖A₁‖) + thetaTRCoeff2 θ x * (2 * ‖A₂‖) +
    thetaTRCoeff2 θ x * ‖D‖ + (Fintype.card n : ℝ) * α

theorem thetaTR_xi_printed_def {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) (α : ℝ) :
    thetaTR_xi_printed θ A₁ A₂ D P α =
      thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D P) * (2 * ‖A₁‖) +
        thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) * (2 * ‖A₂‖) +
        thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) * ‖D‖ +
        (Fintype.card n : ℝ) * α := by rfl

/-- Repaired KKT normalization factor $\xi$ for `Θ`-trace ratio using $|\psi_i(x)|$ (matching
line 912): $|\psi_1(x)| 2\|A_1\|_{\mathrm{F}} + |\psi_2(x)| 2\|A_2\|_{\mathrm{F}} +
|\psi_3(x)| \|D\|_{\mathrm{F}} + n \alpha$. -/
noncomputable def thetaTR_xi_abs {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) (α : ℝ) : ℝ :=
  let x := thetaTRTraceMap A₁ A₂ D P
  |thetaTRCoeff1 θ x| * (2 * ‖A₁‖) + |thetaTRCoeff2 θ x| * (2 * ‖A₂‖) +
    |thetaTRCoeff2 θ x| * ‖D‖ + (Fintype.card n : ℝ) * α

theorem thetaTR_xi_abs_def {n k : Type*} [Fintype n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) (α : ℝ) :
    thetaTR_xi_abs θ A₁ A₂ D P α =
      |thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D P)| * (2 * ‖A₁‖) +
        |thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P)| * (2 * ‖A₂‖) +
        |thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P)| * ‖D‖ +
        (Fintype.card n : ℝ) * α := by rfl

/-- Counterexample showing that the printed normalization formula `thetaTR_xi_printed` in
Section 6.2.1 (`NEPvL21rep.tex`, line 1669) can be strictly negative even under all standing
hypotheses ($0 < \theta \le 1/2$, $A_1, A_2 \succ 0$, $\alpha > 0$,
$P \in \mathbb{O}_{D+}^{n \times k}$): with $n = 2$, $k = 1$, $\theta = 1/2$,
$A_1 = \mathrm{diag}(10, 1)$, $A_2 = I_2$, $D = 0$, $\alpha = 1$, and $P = [0, 1]^\top$,
$\psi_1 = -1$ and `thetaTR_xi_printed = 4√2 + 2 - 2√101 < 0`. -/
theorem thetaTR_xi_nonpos_counterexample :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (D P : Matrix (Fin 2) (Fin 1) ℝ),
      A₁.PosDef ∧ A₂.PosDef ∧ P ∈ stiefelPosSelectorSet D ∧
        thetaTRTraceMap A₁ A₂ D P ∈ thetaTRDomain ∧
        thetaTR_xi_printed (1 / 2) A₁ A₂ D P 1 < 0 := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let D : Matrix (Fin 2) (Fin 1) ℝ := 0
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
  have hA₁_pd : A₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₂_pd : A₂.PosDef := Matrix.PosDef.one
  have hP_st : P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [P, Matrix.mul_apply]
  have hP_sel : P ∈ stiefelPosSelectorSet D := by
    simpa only [D, stiefelPosSelectorSet_zero] using hP_st
  have htr1 : (Pᵀ * A₁ * P).trace = 1 := by
    simp [P, A₁, Matrix.trace, Matrix.mul_apply]
  have htr2 : (Pᵀ * A₂ * P).trace = 1 := by
    simp [P, A₂, Matrix.trace, Matrix.mul_apply]
  have htrD : (Pᵀ * D).trace = 0 := by simp [D]
  have hmemD : thetaTRTraceMap A₁ A₂ D P ∈ thetaTRDomain := by
    rw [mem_thetaTRDomain_iff, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two,
      htr1, htr2, htrD]
    norm_num
  have hc1 : thetaTRCoeff1 (1 / 2) (thetaTRTraceMap A₁ A₂ D P) = -1 := by
    rw [thetaTRCoeff1_apply, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two,
      htr1, htr2, htrD]
    norm_num
  have hc2 : thetaTRCoeff2 (1 / 2) (thetaTRTraceMap A₁ A₂ D P) = 2 := by
    rw [thetaTRCoeff2_apply, thetaTRTraceMap_zero, thetaTRTraceMap_one, thetaTRTraceMap_two,
      htr1, htr2, htrD]
    norm_num
  have hn1 : ‖A₁‖ = Real.sqrt 101 := by
    have hsq : ‖A₁‖ ^ 2 = 101 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [A₁, Fin.sum_univ_two]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg A₁), hsq]
  have hn2 : ‖A₂‖ = Real.sqrt 2 := by
    have hsq : ‖A₂‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [A₂, Fin.sum_univ_two]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg A₂), hsq]
  have hxi : thetaTR_xi_printed (1 / 2) A₁ A₂ D P 1 = 4 * Real.sqrt 2 + 2 - 2 * Real.sqrt 101 := by
    rw [thetaTR_xi_printed_def, hc1, hc2, hn1, hn2]
    simp [D]
    ring
  have hneg : 4 * Real.sqrt 2 + 2 - 2 * Real.sqrt 101 < 0 := by
    have hs2 : Real.sqrt 2 < 1.42 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs101 : 10 < Real.sqrt 101 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  exact ⟨A₁, A₂, D, P, hA₁_pd, hA₂_pd, hP_sel, hmemD, hxi ▸ hneg⟩

/-- Positivity of the repaired normalization factor `thetaTR_xi_abs` whenever `0 < n` and `0 < α`.
-/
theorem thetaTR_xi_abs_pos {n k : Type*} [Fintype n] [Nonempty n] [Fintype k]
    (θ : ℝ) (A₁ A₂ : Matrix n n ℝ) (D P : Matrix n k ℝ) {α : ℝ} (hα : 0 < α) :
    0 < thetaTR_xi_abs θ A₁ A₂ D P α := by
  rw [thetaTR_xi_abs_def]
  have h1 : 0 ≤ |thetaTRCoeff1 θ (thetaTRTraceMap A₁ A₂ D P)| * (2 * ‖A₁‖) := by positivity
  have h2 : 0 ≤ |thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P)| * (2 * ‖A₂‖) := by positivity
  have h3 : 0 ≤ |thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P)| * ‖D‖ := by positivity
  have h4 : 0 < (Fintype.card n : ℝ) * α := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hα
  linarith

end ThetaTRErrata

end Papers.arxiv_2609_26675
