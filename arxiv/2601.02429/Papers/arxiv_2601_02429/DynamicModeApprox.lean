module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parham Oveissi, Gohar T. Khokhar, Kyle
   Hanquist, Ankit Goel, "Thrust Regulation in a Solid Fuel Ramjet using Dynamic Mode Adaptive
   Control", arXiv:2601.02429, https://arxiv.org/abs/2601.02429. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Block

/-!
# Dynamic Mode Approximation and Matrix Recursive Least Squares

This module formalizes Section 3.1 (`\label{sec:DynApprox}`, Fig. `\ref{fig:DMAC_architecture}`,
Eqs. (1)–(7), Proposition 3.1, persistency of excitation, residual contraction, and the
compiled-source discrepancy counterexamples) of Oveissi, Khokhar, Hanquist, and Goel (2026),
*Thrust Regulation in a Solid Fuel Ramjet using Dynamic Mode Adaptive Control*
(`arXiv:2601.02429v1`). All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `dmacRegressor`, `dmacParamMatrix`, `dmacStateMat`, `dmacInputMat`,
  `dmacParamMatrix_mulVec_dmacRegressor`: block regressor $\phi_k = [\xi_k^\top, u_k^\top]^\top$
  and parameter matrix $\Theta = [A\ B]$ (Eqs. (1)–(2)).
* `rlsCost`, `rlsCost_zero`, `rlsCost_succ`: exponentially weighted regularized least-squares
  objective $J_k(\Theta)$ (repaired Eq. (3)) and its one-step recurrence.
* `rlsInfoMat`, `rlsCrossMat`, `rlsGainScalar`, `rlsCovMat`, `rlsEstimate`,
  `rlsEstimate_succ_eq_replicateCol`: recursive matrix least-squares update (Eqs. (6)–(7),
  Proposition 3.1) and column-matrix form.
* `posDef_rlsInfoMat`, `rlsCovMat_eq_inv_rlsInfoMat`, `posDef_rlsCovMat`, `rlsGainScalar_pos`:
  positive definiteness of $Q_k$ and $\mathcal{P}_k$, $\mathcal{P}_k = Q_k^{-1}$, and
  $\gamma_{k+1} \ge \lambda > 0$.
* `rlsCost_eq_add_trace_quad`, `isMinOn_rlsCost_univ_iff`, `existsUnique_isMinOn_rlsCost_univ`,
  `rls_minimizer_recursion`: exact completion-of-squares decomposition, global optimality, and
  forward minimizer-to-recursion characterization of $\Theta_k$ (Proposition 3.1).
* `rlsEstimate_sub_true_of_linear`, `rlsCovMat_le_of_persistency`,
  `tendsto_rlsEstimate_of_persistency`, `rls_posteriori_error_eq`,
  `rlsCovMat_zero_regressor`, `tendsto_rlsCovMat_diag_atTop_of_zero_regressor`: closed-form
  error on exact linear trajectories, covariance bound and convergence under persistency of
  excitation, a posteriori residual contraction, and covariance divergence without excitation.
* `rlsLiteralCost`, `rls_errata_counterexample_index`, `rls_errata_counterexample_nonsymm`:
  compiled-source counterexamples for the Eq. (3) index discrepancy and symmetry of $R_\Theta$.

## Source correspondence

* Section 3.1, Eqs. (1)–(2) (lines 304–319): `dmacRegressor`, `dmacParamMatrix`, `dmacStateMat`,
  `dmacInputMat`, `dmacParamMatrix_mulVec_dmacRegressor`.
* Section 3.1, Eq. (3) (lines 322–335): `rlsCost`, `rlsCost_zero`, `rlsCost_succ`.
* Section 3.1, Proposition 3.1 & Eqs. (6)–(7) (lines 341–374): `rlsGainScalar`, `rlsCovMat`,
  `rlsEstimate`, `rlsCovMat_eq_inv_rlsInfoMat`, `isMinOn_rlsCost_univ_iff`,
  `existsUnique_isMinOn_rlsCost_univ`, `rls_minimizer_recursion`.
* Section 3.1, persistency & residual contraction (lines 380–383): `rlsEstimate_sub_true_of_linear`,
  `rlsCovMat_le_of_persistency`, `tendsto_rlsEstimate_of_persistency`, `rls_posteriori_error_eq`,
  `rlsCovMat_zero_regressor`, `tendsto_rlsCovMat_diag_atTop_of_zero_regressor`.

## Formalization Notes

1. **Index and summation-limit discrepancy in Eq. (3)**: The literal TeX expression
   $\sum_{i=0}^{k} \lambda^{k-i} \|\xi_k - \Theta \phi_{k-1}\|_2^2 + \lambda^k
   \mathrm{tr}(\Theta^\top R_\Theta \Theta)$ holds the residual index fixed at $k$ instead of $i$
   and uses lower limit $i = 0$ instead of $i = 1$ (summing $k + 1$ identical terms);
   `rls_errata_counterexample_index` shows for $k = 1, \lambda = 1, R_\Theta = I_1, \xi_0 = 0,
   \xi_1 = 1, \phi_0 = 1$ that the literal cost is uniquely minimized at $2/3$ whereas
   Proposition 3.1 yields $1/2$.
2. **Trace product conformability and symmetry of $R_\Theta$**: For $\Theta \in \mathbb{R}^{l_\xi
   \times (l_\xi + l_u)}$ with $l_u > 0$, $\Theta^\top R_\Theta \Theta$ is non-conformable (the
   conformable form is $\mathrm{tr}(\Theta R_\Theta \Theta^\top)$). Moreover, if $R_\Theta$ has
   $x^\top R_\Theta x > 0$ ($x \ne 0$) without symmetry, `rls_errata_counterexample_nonsymm`
   shows on $\mathrm{Fin}\,2$ that the RLS recursion from $\mathcal{P}_0 = R_\Theta^{-1}$ differs
   from the true minimizer of $J_1$.
-/

@[expose] public section

namespace Papers.arxiv_2601_02429

open Filter Matrix
open scoped MatrixOrder Topology

section RegressorAndParam

variable {ιξ ιu : Type*}

/-- Block regressor $\phi_k = [\xi_k^\top, u_k^\top]^\top \in \mathbb{R}^{l_\xi + l_u}$. -/
def dmacRegressor (ξ : ιξ → ℝ) (u : ιu → ℝ) : ιξ ⊕ ιu → ℝ := Sum.elim ξ u

theorem dmacRegressor_def (ξ : ιξ → ℝ) (u : ιu → ℝ) :
    dmacRegressor ξ u = Sum.elim ξ u := rfl

@[simp, grind =]
theorem dmacRegressor_apply_inl (ξ : ιξ → ℝ) (u : ιu → ℝ) (i : ιξ) :
    dmacRegressor ξ u (Sum.inl i) = ξ i := rfl

@[simp, grind =]
theorem dmacRegressor_apply_inr (ξ : ιξ → ℝ) (u : ιu → ℝ) (j : ιu) :
    dmacRegressor ξ u (Sum.inr j) = u j := rfl

/-- Block parameter matrix $\Theta = [A\ B] \in \mathbb{R}^{l_\xi \times (l_\xi + l_u)}$. -/
def dmacParamMatrix (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) : Matrix ιξ (ιξ ⊕ ιu) ℝ :=
  Matrix.fromCols A B

theorem dmacParamMatrix_def (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) :
    dmacParamMatrix A B = Matrix.fromCols A B := rfl

@[simp, grind =]
theorem dmacParamMatrix_apply_inl (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (i j : ιξ) :
    dmacParamMatrix A B i (Sum.inl j) = A i j := rfl

@[simp, grind =]
theorem dmacParamMatrix_apply_inr (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (i : ιξ) (j : ιu) :
    dmacParamMatrix A B i (Sum.inr j) = B i j := rfl

/-- Left state block $A \in \mathbb{R}^{l_\xi \times l_\xi}$ extracted from $\Theta = [A\ B]$. -/
def dmacStateMat (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) : Matrix ιξ ιξ ℝ := Θ.submatrix id Sum.inl

theorem dmacStateMat_def (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    dmacStateMat Θ = Θ.submatrix id Sum.inl := rfl

@[simp, grind =]
theorem dmacStateMat_apply (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) (i j : ιξ) :
    dmacStateMat Θ i j = Θ i (Sum.inl j) := rfl

/-- Right input block $B \in \mathbb{R}^{l_\xi \times l_u}$ extracted from $\Theta = [A\ B]$. -/
def dmacInputMat (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) : Matrix ιξ ιu ℝ := Θ.submatrix id Sum.inr

theorem dmacInputMat_def (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    dmacInputMat Θ = Θ.submatrix id Sum.inr := rfl

@[simp, grind =]
theorem dmacInputMat_apply (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) (i : ιξ) (j : ιu) :
    dmacInputMat Θ i j = Θ i (Sum.inr j) := rfl

@[simp]
theorem dmacStateMat_dmacParamMatrix (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) :
    dmacStateMat (dmacParamMatrix A B) = A := rfl

@[simp]
theorem dmacInputMat_dmacParamMatrix (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) :
    dmacInputMat (dmacParamMatrix A B) = B := rfl

@[simp]
theorem dmacParamMatrix_state_input (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    dmacParamMatrix (dmacStateMat Θ) (dmacInputMat Θ) = Θ := by
  ext i (j | j) <;> rfl

/-- Equivalence between $\xi_{k+1} = A \xi_k + B u_k$ and $\xi_{k+1} = \Theta \phi_k$. -/
theorem dmacParamMatrix_mulVec_dmacRegressor [Fintype ιξ] [Fintype ιu]
    (A : Matrix ιξ ιξ ℝ) (B : Matrix ιξ ιu ℝ) (ξ : ιξ → ℝ) (u : ιu → ℝ) :
    dmacParamMatrix A B *ᵥ dmacRegressor ξ u = A *ᵥ ξ + B *ᵥ u :=
  Matrix.fromCols_mulVec_sumElim A B ξ u

/-- Action of a general parameter matrix $\Theta$ on the block regressor `dmacRegressor ξ u`. -/
theorem mulVec_dmacRegressor [Fintype ιξ] [Fintype ιu]
    (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) (ξ : ιξ → ℝ) (u : ιu → ℝ) :
    Θ *ᵥ dmacRegressor ξ u = dmacStateMat Θ *ᵥ ξ + dmacInputMat Θ *ᵥ u := by
  conv_lhs => rw [← dmacParamMatrix_state_input Θ]
  exact dmacParamMatrix_mulVec_dmacRegressor (dmacStateMat Θ) (dmacInputMat Θ) ξ u

end RegressorAndParam

section RlsCost

variable {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]

/-- Exponentially weighted regularized least-squares objective $J_k(\Theta)$ at step $k \ge 0$,
evaluating one-step prediction residuals $\xi_{i+1} - \Theta \phi_i$ for $0 \le i < k$ with
conformable regularization trace $\mathrm{tr}(\Theta R_\Theta \Theta^\top)$. -/
def rlsCost (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) * (∑ r : ιξ, (ξ (i + 1) r - (Θ *ᵥ φ i) r) ^ 2) +
    lam ^ k * (Θ * RΘ * Θᵀ).trace

theorem rlsCost_def (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    rlsCost lam RΘ ξ φ k Θ =
      ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) * (∑ r : ιξ, (ξ (i + 1) r - (Θ *ᵥ φ i) r) ^ 2) +
        lam ^ k * (Θ * RΘ * Θᵀ).trace := rfl

@[simp]
theorem rlsCost_zero (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    rlsCost lam RΘ ξ φ 0 Θ = (Θ * RΘ * Θᵀ).trace := by
  simp [rlsCost]

/-- One-step recursion $J_{k+1}(\Theta) = \lambda J_k(\Theta) + \|\xi_{k+1} - \Theta \phi_k\|_2^2$
for the exponentially weighted least-squares cost. -/
theorem rlsCost_succ (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    rlsCost lam RΘ ξ φ (k + 1) Θ =
      lam * rlsCost lam RΘ ξ φ k Θ + ∑ r : ιξ, (ξ (k + 1) r - (Θ *ᵥ φ k) r) ^ 2 := by
  simp only [rlsCost_def, Finset.sum_range_succ, Nat.add_sub_cancel_right, tsub_self, pow_zero,
    one_mul]
  have hsum :
      ∑ i ∈ Finset.range k, lam ^ (k - i) * (∑ r : ιξ, (ξ (i + 1) r - (Θ *ᵥ φ i) r) ^ 2) =
        lam * ∑ i ∈ Finset.range k,
          lam ^ (k - 1 - i) * (∑ r : ιξ, (ξ (i + 1) r - (Θ *ᵥ φ i) r) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k - i = (k - 1 - i) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]
  rw [hsum, pow_succ']
  ring

end RlsCost

section RlsRecursion

/-- Regularized information matrix $Q_k = \lambda^k R_\Theta +
\sum_{i=0}^{k-1} \lambda^{k-1-i} \phi_i \phi_i^\top$. -/
def rlsInfoMat {ιξ ιu : Type*} (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) : ℕ → Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ
  | 0 => RΘ
  | k + 1 => lam • rlsInfoMat lam RΘ φ k + Matrix.vecMulVec (φ k) (φ k)

@[simp]
theorem rlsInfoMat_zero {ιξ ιu : Type*} (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) : rlsInfoMat lam RΘ φ 0 = RΘ := rfl

@[simp]
theorem rlsInfoMat_succ {ιξ ιu : Type*} (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsInfoMat lam RΘ φ (k + 1) =
      lam • rlsInfoMat lam RΘ φ k + Matrix.vecMulVec (φ k) (φ k) := rfl

/-- Closed-form sum representation of `rlsInfoMat`. -/
theorem rlsInfoMat_eq_sum {ιξ ιu : Type*} (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsInfoMat lam RΘ φ k =
      lam ^ k • RΘ + ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • Matrix.vecMulVec (φ i) (φ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsInfoMat_succ, ih, smul_add, smul_smul, ← pow_succ', Finset.sum_range_succ,
      Nat.add_sub_cancel_right, tsub_self, pow_zero, one_smul, Finset.smul_sum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k - i = (k - 1 - i) + 1 := by omega
    rw [smul_smul, hexp, pow_succ']

/-- Cross-moment matrix $S_k = \sum_{i=0}^{k-1} \lambda^{k-1-i} \xi_{i+1} \phi_i^\top$. -/
def rlsCrossMat {ιξ ιu : Type*} (lam : ℝ) (ξ : ℕ → ιξ → ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) : ℕ → Matrix ιξ (ιξ ⊕ ιu) ℝ
  | 0 => 0
  | k + 1 => lam • rlsCrossMat lam ξ φ k + Matrix.vecMulVec (ξ (k + 1)) (φ k)

@[simp]
theorem rlsCrossMat_zero {ιξ ιu : Type*} (lam : ℝ) (ξ : ℕ → ιξ → ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) : rlsCrossMat lam ξ φ 0 = 0 := rfl

@[simp]
theorem rlsCrossMat_succ {ιξ ιu : Type*} (lam : ℝ) (ξ : ℕ → ιξ → ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsCrossMat lam ξ φ (k + 1) =
      lam • rlsCrossMat lam ξ φ k + Matrix.vecMulVec (ξ (k + 1)) (φ k) := rfl

/-- Closed-form sum representation of `rlsCrossMat`. -/
theorem rlsCrossMat_eq_sum {ιξ ιu : Type*} (lam : ℝ) (ξ : ℕ → ιξ → ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsCrossMat lam ξ φ k =
      ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • Matrix.vecMulVec (ξ (i + 1)) (φ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsCrossMat_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel_right, tsub_self,
      pow_zero, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hexp : k - i = (k - 1 - i) + 1 := by omega
    rw [smul_smul, hexp, pow_succ']

/-- Scalar innovation denominator $\gamma_{k+1} = \lambda + \phi_k^\top \mathcal{P}_k \phi_k$. -/
def rlsGainScalar {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    (lam : ℝ) (P : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) (φ : ιξ ⊕ ιu → ℝ) : ℝ :=
  lam + φ ⬝ᵥ (P *ᵥ φ)

theorem rlsGainScalar_def {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    (lam : ℝ) (P : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) (φ : ιξ ⊕ ιu → ℝ) :
    rlsGainScalar lam P φ = lam + φ ⬝ᵥ (P *ᵥ φ) := rfl

/-- Recursive covariance matrix $\mathcal{P}_k$ initialized at $\mathcal{P}_0 = R_\Theta^{-1}$. -/
noncomputable def rlsCovMat {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) : ℕ → Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ
  | 0 => RΘ⁻¹
  | k + 1 =>
      let P := rlsCovMat lam RΘ φ k
      lam⁻¹ • P -
        lam⁻¹ • (rlsGainScalar lam P (φ k))⁻¹ • (P * Matrix.vecMulVec (φ k) (φ k) * P)

@[simp]
theorem rlsCovMat_zero {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) : rlsCovMat lam RΘ φ 0 = RΘ⁻¹ := rfl

theorem rlsCovMat_succ {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsCovMat lam RΘ φ (k + 1) =
      lam⁻¹ • rlsCovMat lam RΘ φ k -
        lam⁻¹ • (rlsGainScalar lam (rlsCovMat lam RΘ φ k) (φ k))⁻¹ •
          (rlsCovMat lam RΘ φ k * Matrix.vecMulVec (φ k) (φ k) * rlsCovMat lam RΘ φ k) := rfl

/-- Recursive parameter matrix estimate $\Theta_k$ initialized at $\Theta_0 = 0$. -/
noncomputable def rlsEstimate {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) : ℕ → Matrix ιξ (ιξ ⊕ ιu) ℝ
  | 0 => 0
  | k + 1 =>
      let Θ := rlsEstimate lam RΘ ξ φ k
      Θ + Matrix.vecMulVec (ξ (k + 1) - Θ *ᵥ φ k) (φ k) * rlsCovMat lam RΘ φ (k + 1)

@[simp]
theorem rlsEstimate_zero {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) : rlsEstimate lam RΘ ξ φ 0 = 0 := rfl

theorem rlsEstimate_succ {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsEstimate lam RΘ ξ φ (k + 1) =
      rlsEstimate lam RΘ ξ φ k +
        Matrix.vecMulVec (ξ (k + 1) - rlsEstimate lam RΘ ξ φ k *ᵥ φ k) (φ k) *
          rlsCovMat lam RΘ φ (k + 1) := rfl

/-- Column-matrix form $(\xi_{k+1} - \Theta_k \phi_k) \phi_k^\top \mathcal{P}_{k+1}$ of the
recursive parameter update. -/
theorem rlsEstimate_succ_eq_replicateCol {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsEstimate lam RΘ ξ φ (k + 1) =
      rlsEstimate lam RΘ ξ φ k +
        Matrix.replicateCol (Fin 1) (ξ (k + 1) - rlsEstimate lam RΘ ξ φ k *ᵥ φ k) *
          (Matrix.replicateCol (Fin 1) (φ k))ᵀ *
          rlsCovMat lam RΘ φ (k + 1) := by
  rw [rlsEstimate_succ, Matrix.transpose_replicateCol, Matrix.vecMulVec_eq (Fin 1)]
  rfl

private lemma posSemidef_vecMulVec_self_real {n : Type*} [Finite n] (v : n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  have _ := Fintype.ofFinite n
  simpa using Matrix.posSemidef_vecMulVec_self_star v

/-- Positive definiteness of $Q_k$ for $\lambda > 0$ and $R_\Theta \succ 0$. -/
theorem posDef_rlsInfoMat {ιξ ιu : Type*} [Finite ιξ] [Finite ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) : (rlsInfoMat lam RΘ φ k).PosDef := by
  induction k with
  | zero => exact hRΘ
  | succ k ih =>
    rw [rlsInfoMat_succ]
    exact (ih.smul hlam).add_posSemidef (posSemidef_vecMulVec_self_real (φ k))

/-- Lower bound $\lambda \le \gamma_{k+1}$ for any positive semidefinite matrix $P$. -/
theorem lam_le_rlsGainScalar {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    {P : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hP : P.PosSemidef) (lam : ℝ) (φ : ιξ ⊕ ιu → ℝ) :
    lam ≤ rlsGainScalar lam P φ := by
  rw [rlsGainScalar_def]
  exact le_add_of_nonneg_right (by simpa using hP.dotProduct_mulVec_nonneg φ)

/-- Strict positivity $0 < \gamma_{k+1}$ for $\lambda > 0$ and $P \succeq 0$. -/
theorem rlsGainScalar_pos {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    {lam : ℝ} (hlam : 0 < lam) {P : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hP : P.PosSemidef)
    (φ : ιξ ⊕ ιu → ℝ) : 0 < rlsGainScalar lam P φ :=
  lt_of_lt_of_le hlam (lam_le_rlsGainScalar hP lam φ)

private lemma mul_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) : Q * Q⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)

private lemma inv_mul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) : Q⁻¹ * Q = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)

private lemma rankOne_right_inv {n : Type*} [Fintype n] [DecidableEq n]
    {lam : ℝ} (hlam : 0 < lam) {Q P : Matrix n n ℝ} (hQP : Q * P = 1)
    (hP : P.PosSemidef) (v : n → ℝ) :
    (lam • Q + Matrix.vecMulVec v v) *
      (lam⁻¹ • P - lam⁻¹ • (lam + v ⬝ᵥ (P *ᵥ v))⁻¹ • (P * Matrix.vecMulVec v v * P)) = 1 := by
  set γ := lam + v ⬝ᵥ (P *ᵥ v)
  have hγ_pos : 0 < γ :=
    lt_of_lt_of_le hlam (le_add_of_nonneg_right (by simpa using hP.dotProduct_mulVec_nonneg v))
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hQP_assoc : Q * (P * Matrix.vecMulVec v v * P) = Matrix.vecMulVec v v * P := by
    calc Q * (P * Matrix.vecMulVec v v * P)
        = (Q * P) * Matrix.vecMulVec v v * P := by simp only [Matrix.mul_assoc]
      _ = Matrix.vecMulVec v v * P := by rw [hQP, Matrix.one_mul]
  have hquad : Matrix.vecMulVec v v * P * Matrix.vecMulVec v v * P =
      (v ⬝ᵥ (P *ᵥ v)) • (Matrix.vecMulVec v v * P) := by
    calc Matrix.vecMulVec v v * P * Matrix.vecMulVec v v * P
        = (Matrix.vecMulVec v v * (P * Matrix.vecMulVec v v)) * P := by
          simp only [Matrix.mul_assoc]
      _ = ((v ⬝ᵥ (P *ᵥ v)) • Matrix.vecMulVec v v) * P := by
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
      _ = (v ⬝ᵥ (P *ᵥ v)) • (Matrix.vecMulVec v v * P) := Matrix.smul_mul _ _ _
  have hzero : lam⁻¹ - lam⁻¹ * γ⁻¹ * (v ⬝ᵥ (P *ᵥ v)) - γ⁻¹ = 0 := by
    have hγ_def : v ⬝ᵥ (P *ᵥ v) = γ - lam := by simp [γ]
    rw [hγ_def]
    calc lam⁻¹ - lam⁻¹ * γ⁻¹ * (γ - lam) - γ⁻¹
        = lam⁻¹ - lam⁻¹ * (γ⁻¹ * γ) + (lam⁻¹ * lam) * γ⁻¹ - γ⁻¹ := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hγ_ne, inv_mul_cancel₀ hlam_ne]; ring
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    hQP, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, hQP_assoc, smul_smul, smul_smul, Matrix.mul_smul,
    Matrix.mul_smul]
  simp only [← Matrix.mul_assoc] at hquad ⊢
  rw [hquad, smul_smul, smul_smul]
  have hzero' : lam⁻¹ - lam * lam⁻¹ * γ⁻¹ - lam⁻¹ * γ⁻¹ * (v ⬝ᵥ (P *ᵥ v)) = 0 := by
    rw [mul_inv_cancel₀ hlam_ne, one_mul]
    linarith
  rw [← sub_sub, add_sub_assoc (1 : Matrix n n ℝ), add_sub_assoc (1 : Matrix n n ℝ),
    ← sub_smul, ← sub_smul, hzero', zero_smul, add_zero]

/-- Exact matrix-inversion identity $\mathcal{P}_k = Q_k^{-1}$. -/
theorem rlsCovMat_eq_inv_rlsInfoMat {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) : rlsCovMat lam RΘ φ k = (rlsInfoMat lam RΘ φ k)⁻¹ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hQ : (rlsInfoMat lam RΘ φ k).PosDef := posDef_rlsInfoMat hlam hRΘ φ k
    have hP : (rlsCovMat lam RΘ φ k).PosSemidef := ih ▸ hQ.inv.posSemidef
    have hQP : rlsInfoMat lam RΘ φ k * rlsCovMat lam RΘ φ k = 1 := ih ▸ mul_inv_of_posDef hQ
    exact (Matrix.inv_eq_right_inv (rankOne_right_inv hlam hQP hP (φ k))).symm

/-- Positive definiteness of the recursive covariance matrix $\mathcal{P}_k$. -/
theorem posDef_rlsCovMat {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) : (rlsCovMat lam RΘ φ k).PosDef := by
  rw [rlsCovMat_eq_inv_rlsInfoMat hlam hRΘ φ k]
  exact (posDef_rlsInfoMat hlam hRΘ φ k).inv

/-- Normal equation identity $\Theta_k Q_k = S_k$ satisfied by the recursive RLS estimate. -/
theorem rlsEstimate_mul_rlsInfoMat {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsEstimate lam RΘ ξ φ k * rlsInfoMat lam RΘ φ k = rlsCrossMat lam ξ φ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hQ1 : (rlsInfoMat lam RΘ φ (k + 1)).PosDef := posDef_rlsInfoMat hlam hRΘ φ (k + 1)
    have hPQ1 : rlsCovMat lam RΘ φ (k + 1) * rlsInfoMat lam RΘ φ (k + 1) = 1 := by
      rw [rlsCovMat_eq_inv_rlsInfoMat hlam hRΘ φ (k + 1)]
      exact inv_mul_of_posDef hQ1
    rw [rlsEstimate_succ, rlsCrossMat_succ, Matrix.add_mul, Matrix.mul_assoc, hPQ1,
      Matrix.mul_one, rlsInfoMat_succ, Matrix.mul_add, Matrix.mul_smul, ih,
      Matrix.sub_vecMulVec, Matrix.mul_vecMulVec]
    abel

/-- Batch closed-form expression $\Theta_k = S_k \mathcal{P}_k$ for the RLS estimate. -/
theorem rlsEstimate_eq_rlsCrossMat_mul_rlsCovMat {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    rlsEstimate lam RΘ ξ φ k = rlsCrossMat lam ξ φ k * rlsCovMat lam RΘ φ k := by
  have hQ : (rlsInfoMat lam RΘ φ k).PosDef := posDef_rlsInfoMat hlam hRΘ φ k
  rw [← rlsEstimate_mul_rlsInfoMat hlam hRΘ ξ φ k, Matrix.mul_assoc,
    rlsCovMat_eq_inv_rlsInfoMat hlam hRΘ φ k, mul_inv_of_posDef hQ, Matrix.mul_one]

private def rlsSignalEnergy {ιξ : Type*} [Fintype ιξ] (lam : ℝ) (ξ : ℕ → ιξ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => lam * rlsSignalEnergy lam ξ k + ∑ r : ιξ, ξ (k + 1) r ^ 2

private lemma sum_sq_sub_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (Θ : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    ∑ r : m, (y r - (Θ *ᵥ x) r) ^ 2 =
      (∑ r : m, y r ^ 2) - 2 * (Θ * (Matrix.vecMulVec y x)ᵀ).trace +
        (Θ * Matrix.vecMulVec x x * Θᵀ).trace := by
  have hcross : (Θ * (Matrix.vecMulVec y x)ᵀ).trace = ∑ r : m, (Θ *ᵥ x) r * y r := by
    rw [Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]; rfl
  have hquad : (Θ * Matrix.vecMulVec x x * Θᵀ).trace = ∑ r : m, (Θ *ᵥ x) r * (Θ *ᵥ x) r := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.trace_vecMulVec]
    rfl
  rw [hcross, hquad, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_; ring

private lemma rlsCost_eq_quad_expansion {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    rlsCost lam RΘ ξ φ k Θ =
      rlsSignalEnergy lam ξ k - 2 * (Θ * (rlsCrossMat lam ξ φ k)ᵀ).trace +
        (Θ * rlsInfoMat lam RΘ φ k * Θᵀ).trace := by
  induction k with
  | zero => simp [rlsSignalEnergy]
  | succ k ih =>
    rw [rlsCost_succ, ih, sum_sq_sub_mulVec]
    simp only [rlsSignalEnergy, rlsCrossMat_succ, rlsInfoMat_succ, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring

private lemma trace_mul_mul_transpose_diag_eq {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    (Δ * Q * Δᵀ).trace = ∑ i : m, (Δ i) ⬝ᵥ (Q *ᵥ Δ i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_; ring

private lemma trace_mul_mul_transpose_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (Δ : Matrix m n ℝ) : 0 ≤ (Δ * Q * Δᵀ).trace := by
  rw [trace_mul_mul_transpose_diag_eq]
  exact Finset.sum_nonneg fun i _ => by simpa using hQ.dotProduct_mulVec_nonneg (Δ i)

private lemma trace_mul_mul_transpose_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (Δ : Matrix m n ℝ) :
    (Δ * Q * Δᵀ).trace = 0 ↔ Δ = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hnn : ∀ i ∈ (Finset.univ : Finset m), 0 ≤ (Δ i) ⬝ᵥ (Q *ᵥ Δ i) :=
    fun i _ => by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (Δ i)
  rw [trace_mul_mul_transpose_diag_eq, Finset.sum_eq_zero_iff_of_nonneg hnn] at h
  ext i j
  have hi : Δ i = 0 := by
    by_contra hne
    exact (hQ.dotProduct_mulVec_pos hne).ne' (by simpa using h i (Finset.mem_univ i))
  exact congrFun hi j

/-- Exact completion-of-squares decomposition of $J_k(\Theta)$ around $\Theta_k$. -/
theorem rlsCost_eq_add_trace_quad {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    rlsCost lam RΘ ξ φ k Θ =
      rlsCost lam RΘ ξ φ k (rlsEstimate lam RΘ ξ φ k) +
        ((Θ - rlsEstimate lam RΘ ξ φ k) * rlsInfoMat lam RΘ φ k *
          (Θ - rlsEstimate lam RΘ ξ φ k)ᵀ).trace := by
  set Θ₀ := rlsEstimate lam RΘ ξ φ k
  set Q := rlsInfoMat lam RΘ φ k
  set S := rlsCrossMat lam ξ φ k
  set Δ := Θ - Θ₀
  have hΘ : Θ = Θ₀ + Δ := (add_sub_cancel Θ₀ Θ).symm
  have hQ_symm : Qᵀ = Q := (posDef_rlsInfoMat hlam hRΘ φ k).isHermitian.isSymm.eq
  have hS : Sᵀ = Q * Θ₀ᵀ := by
    have hmul : Θ₀ * Q = S := rlsEstimate_mul_rlsInfoMat hlam hRΘ ξ φ k
    rw [← hmul, Matrix.transpose_mul, hQ_symm]
  have hsym_cross : (Θ₀ * Q * Δᵀ).trace = (Δ * Sᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQ_symm, ← hS]
  have hquad_exp :
      (Θ * Q * Θᵀ).trace =
        (Θ₀ * Q * Θ₀ᵀ).trace + 2 * (Δ * Sᵀ).trace + (Δ * Q * Δᵀ).trace := by
    simp only [hΘ, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_assoc, ← hS]
    rw [← Matrix.mul_assoc Θ₀ Q Δᵀ, hsym_cross]
    ring
  rw [rlsCost_eq_quad_expansion lam RΘ ξ φ k Θ,
    rlsCost_eq_quad_expansion lam RΘ ξ φ k Θ₀, hquad_exp]
  nth_rw 1 [hΘ]
  rw [Matrix.add_mul, Matrix.trace_add]
  ring

/-- Global optimality characterization of the recursive RLS estimate $\Theta_k$. -/
theorem isMinOn_rlsCost_univ_iff {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) (Θ : Matrix ιξ (ιξ ⊕ ιu) ℝ) :
    IsMinOn (rlsCost lam RΘ ξ φ k) Set.univ Θ ↔ Θ = rlsEstimate lam RΘ ξ φ k := by
  have hQ : (rlsInfoMat lam RΘ φ k).PosDef := posDef_rlsInfoMat hlam hRΘ φ k
  refine ⟨fun hmin => ?_, fun hEq Θ' _ => ?_⟩
  · have hle : rlsCost lam RΘ ξ φ k Θ ≤ rlsCost lam RΘ ξ φ k (rlsEstimate lam RΘ ξ φ k) :=
      hmin (Set.mem_univ _)
    rw [rlsCost_eq_add_trace_quad hlam hRΘ ξ φ k Θ] at hle
    have hnn := trace_mul_mul_transpose_nonneg hQ.posSemidef (Θ - rlsEstimate lam RΘ ξ φ k)
    have hzero : ((Θ - rlsEstimate lam RΘ ξ φ k) * rlsInfoMat lam RΘ φ k *
        (Θ - rlsEstimate lam RΘ ξ φ k)ᵀ).trace = 0 := by linarith
    exact sub_eq_zero.mp ((trace_mul_mul_transpose_eq_zero_iff hQ _).mp hzero)
  · change rlsCost lam RΘ ξ φ k Θ ≤ rlsCost lam RΘ ξ φ k Θ'
    rw [hEq, rlsCost_eq_add_trace_quad hlam hRΘ ξ φ k Θ']
    exact le_add_of_nonneg_right
      (trace_mul_mul_transpose_nonneg hQ.posSemidef (Θ' - rlsEstimate lam RΘ ξ φ k))

/-- Existence and uniqueness of the global minimizer $\Theta_k$ of $J_k(\Theta)$. -/
theorem existsUnique_isMinOn_rlsCost_univ {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    ∃! Θ, IsMinOn (rlsCost lam RΘ ξ φ k) Set.univ Θ := by
  classical
  exact ⟨rlsEstimate lam RΘ ξ φ k, (isMinOn_rlsCost_univ_iff hlam hRΘ ξ φ k _).mpr rfl,
    fun _ hΘ => (isMinOn_rlsCost_univ_iff hlam hRΘ ξ φ k _).mp hΘ⟩

/-- Proposition 3.1 (forward direction): any sequence `Θ` of global minimizers of `rlsCost`
satisfies `Θ 0 = 0` and the recursive RLS update with covariance `rlsCovMat`. -/
theorem rls_minimizer_recursion {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ)
    (Θ : ℕ → Matrix ιξ (ιξ ⊕ ιu) ℝ)
    (hmin : ∀ k : ℕ, IsMinOn (rlsCost lam RΘ ξ φ k) Set.univ (Θ k)) :
    Θ 0 = 0 ∧
      ∀ k : ℕ, Θ (k + 1) = Θ k +
        Matrix.vecMulVec (ξ (k + 1) - Θ k *ᵥ φ k) (φ k) * rlsCovMat lam RΘ φ (k + 1) := by
  have heq : ∀ k : ℕ, Θ k = rlsEstimate lam RΘ ξ φ k :=
    fun k => (isMinOn_rlsCost_univ_iff hlam hRΘ ξ φ k (Θ k)).mp (hmin k)
  refine ⟨by rw [heq 0, rlsEstimate_zero], fun k => ?_⟩
  rw [heq (k + 1), heq k, rlsEstimate_succ]

end RlsRecursion

section ConvergenceAndContraction

/-- Exact closed-form parameter error $\Theta_k - \Theta_{\mathrm{true}} =
-\lambda^k \Theta_{\mathrm{true}} R_\Theta \mathcal{P}_k$ on noise-free linear trajectories. -/
theorem rlsEstimate_sub_true_of_linear {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (Θ_true : Matrix ιξ (ιξ ⊕ ιu) ℝ) (k : ℕ)
    (hlin : ∀ i < k, ξ (i + 1) = Θ_true *ᵥ φ i) :
    rlsEstimate lam RΘ ξ φ k - Θ_true = -(lam ^ k) • (Θ_true * RΘ * rlsCovMat lam RΘ φ k) := by
  have hQ : (rlsInfoMat lam RΘ φ k).PosDef := posDef_rlsInfoMat hlam hRΘ φ k
  have hQP : rlsInfoMat lam RΘ φ k * rlsCovMat lam RΘ φ k = 1 := by
    rw [rlsCovMat_eq_inv_rlsInfoMat hlam hRΘ φ k]; exact mul_inv_of_posDef hQ
  have hS : rlsCrossMat lam ξ φ k = Θ_true * rlsInfoMat lam RΘ φ k - lam ^ k • (Θ_true * RΘ) := by
    rw [rlsCrossMat_eq_sum, rlsInfoMat_eq_sum, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_sum, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hlin i (Finset.mem_range.mp hi), Matrix.mul_smul, Matrix.mul_vecMulVec]
  rw [rlsEstimate_eq_rlsCrossMat_mul_rlsCovMat hlam hRΘ ξ φ k, hS, Matrix.sub_mul,
    Matrix.mul_assoc, hQP, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc, neg_smul,
    sub_eq_add_neg]
  abel

private lemma matrix_inv_le_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hab : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hB : B.PosDef := by simpa using hA.add_posSemidef (Matrix.le_iff.mp hab)
  have hAA : A⁻¹ * A = 1 := inv_mul_of_posDef hA
  have hAA_r : A * A⁻¹ = 1 := mul_inv_of_posDef hA
  have hBB : B⁻¹ * B = 1 := inv_mul_of_posDef hB
  have hA_symm : (A⁻¹)ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  have hB_symm : (B⁻¹)ᵀ = B⁻¹ := by simpa using hB.inv.isHermitian.eq
  set D := A⁻¹ - B⁻¹
  have hD_symm : Dᵀ = D := by simp [D, hA_symm, hB_symm]
  have h1 : (D * A * Dᵀ).PosSemidef := by
    simpa using hA.posSemidef.mul_mul_conjTranspose_same D
  have h2 : (B⁻¹ * (B - A) * (B⁻¹)ᵀ).PosSemidef := by
    simpa using (Matrix.le_iff.mp hab).mul_mul_conjTranspose_same B⁻¹
  have heq : D * A * Dᵀ + B⁻¹ * (B - A) * (B⁻¹)ᵀ = A⁻¹ - B⁻¹ := by
    rw [hD_symm, hB_symm]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, hAA, hBB, Matrix.one_mul, Matrix.mul_assoc,
      hAA_r, Matrix.mul_one]
    abel
  rw [Matrix.le_iff, ← heq]
  exact h1.add h2

private lemma inv_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma smul_one_le_smul_one {n : Type*} [DecidableEq n] {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix n n ℝ) ≤ b • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private lemma geom_sum_ge_one {q : ℝ} (hq : 0 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) ≤ ∑ p ∈ Finset.range m, q ^ p := by
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  calc (1 : ℝ) = q ^ 0 := (pow_zero _).symm
    _ ≤ ∑ p ∈ Finset.range m, q ^ p := Finset.single_le_sum (fun p _ => pow_nonneg hq p) h0

private lemma weighted_sum_vecMulVec_ge {ιξ ιu : Type*} [Finite ιξ] [Finite ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1)
    {φ : ℕ → ιξ ⊕ ιu → ℝ} {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hpe : ∀ j : ℕ, α • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
      ∑ i ∈ Finset.Ico j (j + N), Matrix.vecMulVec (φ i) (φ i)) (m r : ℕ) :
    (α * lam ^ (N - 1) * ∑ p ∈ Finset.range m, (lam ^ N) ^ p) •
      (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
      ∑ i ∈ Finset.range (r + m * N),
        lam ^ ((r + m * N) - 1 - i) • Matrix.vecMulVec (φ i) (φ i) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_smul, zero_mul, add_zero]
    rw [Matrix.le_iff, sub_zero]
    exact Matrix.posSemidef_sum _ fun i _ =>
      (posSemidef_vecMulVec_self_real (φ i)).smul (pow_nonneg hlam₀.le _)
  | succ m ih =>
    set A := r + m * N
    have hidx : r + (m + 1) * N = A + N := by
      simp only [A, Nat.add_mul, one_mul, Nat.add_assoc]
    rw [hidx,
      Finset.sum_range_add (fun i => lam ^ (A + N - 1 - i) • Matrix.vecMulVec (φ i) (φ i)) A N]
    have hfirst :
        (α * lam ^ (N - 1) * ∑ p ∈ Finset.range m, (lam ^ N) ^ (p + 1)) •
          (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
          ∑ i ∈ Finset.range A, lam ^ (A + N - 1 - i) • Matrix.vecMulVec (φ i) (φ i) := by
      have hfactor :
          ∑ i ∈ Finset.range A, lam ^ (A + N - 1 - i) • Matrix.vecMulVec (φ i) (φ i) =
            lam ^ N • ∑ i ∈ Finset.range A,
              lam ^ (A - 1 - i) • Matrix.vecMulVec (φ i) (φ i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiA : i < A := Finset.mem_range.mp hi
        have hexp : A + N - 1 - i = (A - 1 - i) + N := by omega
        rw [smul_smul, hexp, pow_add, mul_comm]
      rw [hfactor]
      have hsmul :
          lam ^ N • ((α * lam ^ (N - 1) * ∑ p ∈ Finset.range m, (lam ^ N) ^ p) •
            (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ)) ≤
            lam ^ N • ∑ i ∈ Finset.range A,
              lam ^ (A - 1 - i) • Matrix.vecMulVec (φ i) (φ i) := by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp ih).smul (pow_nonneg hlam₀.le N)
      refine le_trans (le_of_eq ?_) hsmul
      rw [smul_smul]
      congr 1
      calc α * lam ^ (N - 1) * ∑ p ∈ Finset.range m, (lam ^ N) ^ (p + 1)
          = α * lam ^ (N - 1) * ∑ p ∈ Finset.range m, lam ^ N * (lam ^ N) ^ p := by
            simp only [pow_succ']
        _ = lam ^ N * (α * lam ^ (N - 1) * ∑ p ∈ Finset.range m, (lam ^ N) ^ p) := by
            rw [← Finset.mul_sum]; ring
    have hsecond :
        (α * lam ^ (N - 1)) • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
          ∑ j ∈ Finset.range N,
            lam ^ (A + N - 1 - (A + j)) • Matrix.vecMulVec (φ (A + j)) (φ (A + j)) := by
      have hpe_shift :
          (α * lam ^ (N - 1)) • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
            lam ^ (N - 1) • ∑ j ∈ Finset.range N, Matrix.vecMulVec (φ (A + j)) (φ (A + j)) := by
        have hpeA := hpe A
        simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hpeA
        rw [Matrix.le_iff, mul_comm α _, ← smul_smul, ← smul_sub]
        exact (Matrix.le_iff.mp hpeA).smul (pow_nonneg hlam₀.le (N - 1))
      refine hpe_shift.trans ?_
      rw [Finset.smul_sum, Matrix.le_iff, ← Finset.sum_sub_distrib]
      refine Matrix.posSemidef_sum _ fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hexp : A + N - 1 - (A + j) = N - 1 - j := by omega
      rw [hexp, ← sub_smul]
      exact (posSemidef_vecMulVec_self_real (φ (A + j))).smul
        (sub_nonneg.mpr (pow_le_pow_of_le_one hlam₀.le hlam₁ (Nat.sub_le (N - 1) j)))
    refine le_trans (le_of_eq ?_) (add_le_add hfirst hsecond)
    rw [← add_smul, Finset.sum_range_succ', add_comm]
    congr 1
    simp only [pow_zero]
    ring

private lemma rlsInfoMat_ge_persistency_sum {ιξ ιu : Type*} [Finite ιξ] [Finite ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1)
    {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    {φ : ℕ → ιξ ⊕ ιu → ℝ} {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hpe : ∀ j : ℕ, α • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
      ∑ i ∈ Finset.Ico j (j + N), Matrix.vecMulVec (φ i) (φ i)) (k : ℕ) :
    (α * lam ^ (N - 1) * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p) •
      (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
      rlsInfoMat lam RΘ φ k := by
  have hk_eq : k % N + (k / N) * N = k := by rw [mul_comm]; exact Nat.mod_add_div k N
  have hsum := weighted_sum_vecMulVec_ge hlam₀ hlam₁ hN hpe (k / N) (k % N)
  rw [hk_eq] at hsum
  refine hsum.trans ?_
  rw [rlsInfoMat_eq_sum, Matrix.le_iff, add_sub_cancel_right]
  exact (hRΘ.smul (pow_pos hlam₀ k)).posSemidef

/-- Uniform covariance upper bound $\mathcal{P}_k \preceq (\alpha \lambda^{N-1})^{-1} I$
for $k \ge N$ under persistency of excitation over windows of length $N$. -/
theorem rlsCovMat_le_of_persistency {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1)
    {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    {φ : ℕ → ιξ ⊕ ιu → ℝ} {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (hpe : ∀ j : ℕ, α • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
      ∑ i ∈ Finset.Ico j (j + N), Matrix.vecMulVec (φ i) (φ i))
    {k : ℕ} (hk : N ≤ k) :
    rlsCovMat lam RΘ φ k ≤ (α * lam ^ (N - 1))⁻¹ • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) := by
  have hgeom := geom_sum_ge_one (pow_nonneg hlam₀.le N) (Nat.div_pos hk hN)
  have hbase_pos : 0 < α * lam ^ (N - 1) := mul_pos hα (pow_pos hlam₀ (N - 1))
  have hlo : (α * lam ^ (N - 1)) • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤ rlsInfoMat lam RΘ φ k :=
    (smul_one_le_smul_one (le_mul_of_one_le_right hbase_pos.le hgeom)).trans
      (rlsInfoMat_ge_persistency_sum hlam₀ hlam₁ hRΘ hN hpe k)
  rw [rlsCovMat_eq_inv_rlsInfoMat hlam₀ hRΘ φ k, ← inv_smul_one_eq hbase_pos.ne']
  exact matrix_inv_le_inv_of_posDef (Matrix.PosDef.one.smul hbase_pos) hlo

private lemma abs_entry_le_of_nonneg_le_smul_one {n : Type*} [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {d : ℝ} (hle : P ≤ d • (1 : Matrix n n ℝ)) (i j : n) :
    |P i j| ≤ d := by
  have hdiff : (d • (1 : Matrix n n ℝ) - P).PosSemidef := Matrix.le_iff.mp hle
  have hdiag (a : n) : P a a ≤ d := by
    have ha := hdiff.diag_nonneg (i := a)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_nonneg] at ha
    exact ha
  have hsym : P j i = P i j := by simpa using (hP.isHermitian.apply j i).symm
  have hsub := hP.submatrix ![i, j]
  have h1 := hsub.dotProduct_mulVec_nonneg ![1, 1]
  have h2 := hsub.dotProduct_mulVec_nonneg ![1, -1]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at h1 h2
  rw [abs_le]
  constructor <;> linarith [hdiag i, hdiag j]

private lemma tendsto_rls_decay_scalar {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1)
    {N : ℕ} (hN : 0 < N) {c : ℝ} (hc_pos : 0 < c) :
    Tendsto (fun k : ℕ => lam ^ k * (c * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p)⁻¹)
      atTop (𝓝 0) := by
  have hdiv_tendsto : Tendsto (fun k : ℕ => k / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * N, fun k hk => (Nat.le_div_iff_mul_le hN).mpr hk⟩
  have hq₀ : 0 < lam ^ N := pow_pos hlam₀ N
  have hnn (k : ℕ) :
      0 ≤ lam ^ k * (c * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p)⁻¹ :=
    mul_nonneg (pow_nonneg hlam₀.le k) (inv_nonneg.mpr (mul_nonneg hc_pos.le
      (Finset.sum_nonneg fun p _ => pow_nonneg hq₀.le p)))
  rcases lt_or_eq_of_le (pow_le_one₀ hlam₀.le hlam₁) with hq_lt | hq_eq
  · have hlim : Tendsto (fun k : ℕ => c⁻¹ * (lam ^ N) ^ (k / N)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c⁻¹)).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq_lt).comp hdiv_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hnn) ((eventually_ge_atTop N).mono fun k hk => ?_)
    have hsk : c ≤ c * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p :=
      le_mul_of_one_le_right hc_pos.le (geom_sum_ge_one hq₀.le (Nat.div_pos hk hN))
    have hpow_le : lam ^ k ≤ (lam ^ N) ^ (k / N) := by
      rw [← pow_mul, mul_comm N (k / N)]
      exact pow_le_pow_of_le_one hlam₀.le hlam₁ (Nat.div_mul_le_self k N)
    calc lam ^ k * (c * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p)⁻¹
        ≤ (lam ^ N) ^ (k / N) * c⁻¹ :=
          mul_le_mul hpow_le (inv_anti₀ hc_pos hsk)
            (inv_nonneg.mpr (hc_pos.trans_le hsk).le) (pow_nonneg hq₀.le _)
      _ = c⁻¹ * (lam ^ N) ^ (k / N) := mul_comm _ _
  · have hlim : Tendsto (fun k : ℕ => c⁻¹ * (1 / ((k / N : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c⁻¹)).mul
        (tendsto_one_div_atTop_nhds_zero_nat.comp hdiv_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hnn) ((eventually_ge_atTop N).mono fun k hk => ?_)
    have hlam_eq : lam = 1 := by
      by_contra hne
      exact (pow_lt_one₀ hlam₀.le (lt_of_le_of_ne hlam₁ hne) hN.ne').ne hq_eq
    have hsk_eq : c * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p = c * ((k / N : ℕ) : ℝ) := by
      simp [hq_eq]
    rw [hsk_eq, hlam_eq, one_pow, one_mul, mul_inv, one_div, mul_comm]

/-- Parameter convergence $\lim_{k \to \infty} \Theta_k = \Theta_{\mathrm{true}}$ under
persistency of excitation for any forgetting factor $\lambda \in (0, 1]$. -/
theorem tendsto_rlsEstimate_of_persistency {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1)
    {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    {ξ : ℕ → ιξ → ℝ} {φ : ℕ → ιξ ⊕ ιu → ℝ} {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (hpe : ∀ j : ℕ, α • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) ≤
      ∑ i ∈ Finset.Ico j (j + N), Matrix.vecMulVec (φ i) (φ i))
    (Θ_true : Matrix ιξ (ιξ ⊕ ιu) ℝ) (hlin : ∀ k : ℕ, ξ (k + 1) = Θ_true *ᵥ φ k) :
    Tendsto (fun k => rlsEstimate lam RΘ ξ φ k) atTop (𝓝 Θ_true) := by
  set c := α * lam ^ (N - 1)
  have hc_pos : 0 < c := mul_pos hα (pow_pos hlam₀ (N - 1))
  set s : ℕ → ℝ := fun k => c * ∑ p ∈ Finset.range (k / N), (lam ^ N) ^ p
  have hscalar_tendsto : Tendsto (fun k : ℕ => lam ^ k * (s k)⁻¹) atTop (𝓝 0) :=
    tendsto_rls_decay_scalar hlam₀ hlam₁ hN hc_pos
  refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun col_idx => ?_
  rw [← tendsto_sub_nhds_zero_iff]
  set M := Θ_true * RΘ
  set B : ℝ := ∑ l : ιξ ⊕ ιu, |M r l|
  have hlim_pos : Tendsto (fun k : ℕ => B * (lam ^ k * (s k)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul hscalar_tendsto
  have hbound : ∀ᶠ k in atTop,
      |rlsEstimate lam RΘ ξ φ k r col_idx - Θ_true r col_idx| ≤ B * (lam ^ k * (s k)⁻¹) := by
    refine (eventually_ge_atTop N).mono fun k hk => ?_
    have hsk_pos : 0 < s k := mul_pos hc_pos
      (lt_of_lt_of_le zero_lt_one (geom_sum_ge_one (pow_nonneg hlam₀.le N) (Nat.div_pos hk hN)))
    have hcov_le : rlsCovMat lam RΘ φ k ≤ (s k)⁻¹ • (1 : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) := by
      rw [rlsCovMat_eq_inv_rlsInfoMat hlam₀ hRΘ φ k, ← inv_smul_one_eq hsk_pos.ne']
      exact matrix_inv_le_inv_of_posDef (Matrix.PosDef.one.smul hsk_pos)
        (rlsInfoMat_ge_persistency_sum hlam₀ hlam₁ hRΘ hN hpe k)
    have hcov_pos := (posDef_rlsCovMat hlam₀ hRΘ φ k).posSemidef
    have hsub := congrFun₂
      (rlsEstimate_sub_true_of_linear hlam₀ hRΘ ξ φ Θ_true k (fun i _ => hlin i)) r col_idx
    calc |rlsEstimate lam RΘ ξ φ k r col_idx - Θ_true r col_idx|
        = |(-(lam ^ k) • (M * rlsCovMat lam RΘ φ k)) r col_idx| := by
          change |(rlsEstimate lam RΘ ξ φ k - Θ_true) r col_idx| = _
          rw [hsub]
      _ = lam ^ k * |∑ l, M r l * rlsCovMat lam RΘ φ k l col_idx| := by
          simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg,
            abs_of_pos (pow_pos hlam₀ k), Matrix.mul_apply, M]
      _ ≤ lam ^ k * ∑ l, |M r l * rlsCovMat lam RΘ φ k l col_idx| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hlam₀.le k)
      _ ≤ lam ^ k * ∑ l, |M r l| * (s k)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_)
            (pow_nonneg hlam₀.le k)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_entry_le_of_nonneg_le_smul_one hcov_pos hcov_le l col_idx) (abs_nonneg _)
      _ = B * (lam ^ k * (s k)⁻¹) := by rw [← Finset.sum_mul]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_pos.neg) hlim_pos
    (hbound.mono fun _ h => (abs_le.mp h).1) (hbound.mono fun _ h => (abs_le.mp h).2)

/-- Exact a posteriori prediction residual contraction identity:
$\xi_{k+1} - \Theta_{k+1} \phi_k = (\lambda / \gamma_{k+1}) (\xi_{k+1} - \Theta_k \phi_k)$. -/
theorem rls_posteriori_error_eq {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu]
    {lam : ℝ} (hlam : 0 < lam) {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef)
    (ξ : ℕ → ιξ → ℝ) (φ : ℕ → ιξ ⊕ ιu → ℝ) (k : ℕ) :
    ξ (k + 1) - rlsEstimate lam RΘ ξ φ (k + 1) *ᵥ φ k =
      (lam / rlsGainScalar lam (rlsCovMat lam RΘ φ k) (φ k)) •
        (ξ (k + 1) - rlsEstimate lam RΘ ξ φ k *ᵥ φ k) := by
  set P := rlsCovMat lam RΘ φ k
  set v := φ k
  set γ := rlsGainScalar lam P v
  set e := ξ (k + 1) - rlsEstimate lam RΘ ξ φ k *ᵥ v
  have hP_pos : P.PosDef := posDef_rlsCovMat hlam hRΘ φ k
  have hγ_pos : 0 < γ := rlsGainScalar_pos hlam hP_pos.posSemidef v
  have hdot : v ⬝ᵥ (P *ᵥ v) = γ - lam := by simp [γ, rlsGainScalar_def]
  have hPv : rlsCovMat lam RΘ φ (k + 1) *ᵥ v = γ⁻¹ • (P *ᵥ v) := by
    rw [rlsCovMat_succ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_smul, smul_smul, smul_smul,
      ← sub_smul]
    congr 1
    rw [hdot]
    calc lam⁻¹ - lam⁻¹ * (rlsGainScalar lam (rlsCovMat lam RΘ φ k) (φ k))⁻¹ * (γ - lam)
        = lam⁻¹ - lam⁻¹ * (γ⁻¹ * γ) + (lam⁻¹ * lam) * γ⁻¹ := by
          change lam⁻¹ - lam⁻¹ * γ⁻¹ * (γ - lam) = _
          ring
      _ = γ⁻¹ := by rw [inv_mul_cancel₀ hγ_pos.ne', inv_mul_cancel₀ hlam.ne']; ring
  have hΘv : rlsEstimate lam RΘ ξ φ (k + 1) *ᵥ v =
      rlsEstimate lam RΘ ξ φ k *ᵥ v + (1 - lam / γ) • e := by
    rw [rlsEstimate_succ, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_smul,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    congr 2
    rw [hdot, mul_sub, inv_mul_cancel₀ hγ_pos.ne', div_eq_mul_inv, mul_comm]
  calc ξ (k + 1) - rlsEstimate lam RΘ ξ φ (k + 1) *ᵥ v
      = e - (1 - lam / γ) • e := by rw [hΘv]; simp only [e]; abel
    _ = (lam / γ) • e := by rw [sub_smul, one_smul, sub_sub_cancel]

/-- Closed-form covariance evolution $\mathcal{P}_k = \lambda^{-k} R_\Theta^{-1}$ when the
regressor vanishes identically ($\phi \equiv 0$). -/
theorem rlsCovMat_zero_regressor {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] (lam : ℝ) (RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ) (k : ℕ) :
    rlsCovMat lam RΘ 0 k = (lam⁻¹) ^ k • RΘ⁻¹ := by
  have hzero : Matrix.vecMulVec (0 : ιξ ⊕ ιu → ℝ) (0 : ιξ ⊕ ιu → ℝ) = 0 := by ext; simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsCovMat_succ, ih, Pi.zero_apply, hzero, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero, smul_zero, sub_zero, smul_smul, ← pow_succ']

/-- Sharpness of persistency of excitation: when $0 < \lambda < 1$ and $\phi \equiv 0$, every
diagonal entry of the recursive covariance matrix $\mathcal{P}_k$ diverges to $+\infty$. -/
theorem tendsto_rlsCovMat_diag_atTop_of_zero_regressor {ιξ ιu : Type*} [Fintype ιξ] [Fintype ιu]
    [DecidableEq ιξ] [DecidableEq ιu] {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    {RΘ : Matrix (ιξ ⊕ ιu) (ιξ ⊕ ιu) ℝ} (hRΘ : RΘ.PosDef) (i : ιξ ⊕ ιu) :
    Tendsto (fun k ↦ rlsCovMat lam RΘ 0 k i i) atTop atTop := by
  have hdiag : 0 < RΘ⁻¹ i i := by
    have hne : (Pi.single i (1 : ℝ) : ιξ ⊕ ιu → ℝ) ≠ 0 := by
      intro h
      have h0 := congrFun h i
      simp at h0
    simpa using hRΘ.inv.dotProduct_mulVec_pos hne
  have hpow : Tendsto (fun k : ℕ ↦ (lam⁻¹) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hlam₀).mpr hlam₁)
  have hmul : Tendsto (fun k : ℕ ↦ (lam⁻¹) ^ k * RΘ⁻¹ i i) atTop atTop :=
    hpow.atTop_mul_const hdiag
  simpa [rlsCovMat_zero_regressor, Matrix.smul_apply, smul_eq_mul] using hmul

end ConvergenceAndContraction

section ErrataCounterexamples

/-- Literal transcription of the unshifted least-squares objective on conformable square parameter
matrices $\Theta \in \mathbb{R}^{l_\xi \times l_\xi}$, holding the residual index fixed at $k$
(with $\varphi_{\mathrm{prev}}(k)$ representing $\phi_{k-1}$) and summing over $i = 0, \dots, k$. -/
def rlsLiteralCost {ιξ : Type*} [Fintype ιξ] (lam : ℝ) (RΘ : Matrix ιξ ιξ ℝ)
    (ξ : ℕ → ιξ → ℝ) (φ_prev : ℕ → ιξ → ℝ) (k : ℕ) (Θ : Matrix ιξ ιξ ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), lam ^ (k - i) * (∑ r : ιξ, (ξ k r - (Θ *ᵥ φ_prev k) r) ^ 2) +
    lam ^ k * (Θᵀ * RΘ * Θ).trace

/-- Compiled-source erratum counterexample for the summation index and limit: for
$\iota_\xi = \mathrm{Fin}\,1$, $k = 1$, $\lambda = 1$, $R_\Theta = I_1$, $\xi_0 = 0$, $\xi_1 = 1$,
$\phi_0 = 1$, `rlsLiteralCost` is uniquely minimized at $(2/3) I_1$, whereas `rlsEstimate` yields
$(1/2) I_1$. -/
theorem rls_errata_counterexample_index :
    let RΘ_sq : Matrix (Fin 1) (Fin 1) ℝ := 1
    let RΘ : Matrix (Fin 1 ⊕ Empty) (Fin 1 ⊕ Empty) ℝ := 1
    let ξ : ℕ → Fin 1 → ℝ := fun k => if k = 0 then 0 else 1
    let φ_sq : ℕ → Fin 1 → ℝ := fun _ => 1
    let φ : ℕ → Fin 1 ⊕ Empty → ℝ := fun k => dmacRegressor (φ_sq k) Empty.elim
    RΘ_sq.PosDef ∧ RΘ.PosDef ∧
      (∀ Θ : Matrix (Fin 1) (Fin 1) ℝ,
        IsMinOn (rlsLiteralCost 1 RΘ_sq ξ φ_sq 1) Set.univ Θ ↔ Θ = (2 / 3 : ℝ) • 1) ∧
      dmacStateMat (rlsEstimate 1 RΘ ξ φ 1) = (1 / 2 : ℝ) • 1 ∧
      (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ (1 / 2 : ℝ) • 1 := by
  intro RΘ_sq RΘ ξ φ_sq φ
  have hcost_eval (Θ : Matrix (Fin 1) (Fin 1) ℝ) :
      rlsLiteralCost 1 RΘ_sq ξ φ_sq 1 Θ = 3 * (Θ 0 0 - 2 / 3) ^ 2 + 2 / 3 := by
    simp only [rlsLiteralCost, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, one_pow, one_mul, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, RΘ_sq, ξ, φ_sq,
      Matrix.one_apply_eq, Pi.one_apply, one_ne_zero, ↓reduceIte]
    ring
  have hmin : ∀ Θ : Matrix (Fin 1) (Fin 1) ℝ,
      IsMinOn (rlsLiteralCost 1 RΘ_sq ξ φ_sq 1) Set.univ Θ ↔ Θ = (2 / 3 : ℝ) • 1 := by
    intro Θ
    refine ⟨fun h => ?_, fun hEq Θ' _ => ?_⟩
    · have hle := h (Set.mem_univ ((2 / 3 : ℝ) • 1))
      change rlsLiteralCost 1 RΘ_sq ξ φ_sq 1 Θ ≤
        rlsLiteralCost 1 RΘ_sq ξ φ_sq 1 ((2 / 3 : ℝ) • 1) at hle
      rw [hcost_eval, hcost_eval] at hle
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hle
      have h0 : Θ 0 0 = 2 / 3 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      ext i j; fin_cases i; fin_cases j; simp [h0]
    · change rlsLiteralCost 1 RΘ_sq ξ φ_sq 1 Θ ≤ rlsLiteralCost 1 RΘ_sq ξ φ_sq 1 Θ'
      rw [hEq, hcost_eval, hcost_eval]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      linarith [sq_nonneg (Θ' 0 0 - 2 / 3)]
  have hest : dmacStateMat (rlsEstimate 1 RΘ ξ φ 1) = (1 / 2 : ℝ) • 1 := by
    have hcov0 : rlsCovMat 1 RΘ φ 0 = 1 := by simp [rlsCovMat, RΘ]
    have hgain : rlsGainScalar 1 (rlsCovMat 1 RΘ φ 0) (φ 0) = 2 := by
      rw [hcov0, rlsGainScalar_def]
      simp only [Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, φ, φ_sq, dmacRegressor_apply_inl,
        Pi.one_apply, mul_one]
      norm_num
    have hcov1 : rlsCovMat 1 RΘ φ 1 (Sum.inl 0) (Sum.inl 0) = 1 / 2 := by
      rw [rlsCovMat_succ, hgain, hcov0]
      simp only [inv_one, one_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_mul, Matrix.vecMulVec_apply, φ, φ_sq, dmacRegressor_apply_inl, Pi.one_apply,
        mul_one, smul_eq_mul]
      norm_num
    ext i j; fin_cases i; fin_cases j
    change rlsEstimate 1 RΘ ξ φ 1 0 (Sum.inl 0) =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    rw [rlsEstimate_succ, rlsEstimate_zero, zero_add]
    simp only [zero_add, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [hcov1]
    simp [ξ, φ, φ_sq]
  have hneq : (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ (1 / 2 : ℝ) • 1 := by
    intro h
    have h00 := congrFun₂ h 0 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00
  exact ⟨Matrix.PosDef.one, Matrix.PosDef.one, hmin, hest, hneq⟩

/-- Compiled-source erratum counterexample for symmetry of $R_\Theta$: on $\mathrm{Fin}\,2$,
$R_\Theta = \begin{bmatrix} 1 & 1 \\ -1 & 1 \end{bmatrix}$ satisfies $x^\top R_\Theta x > 0$
($x \ne 0$) without being symmetric. For $k = 1, \lambda = 1, \xi_1 = [1], \phi_0 = [1, 0]^\top$,
`rlsCost` is uniquely minimized at $[1/2, 0]$, whereas the RLS recursion initialized at
$\mathcal{P}_0 = R_\Theta^{-1}$ yields $[1/3, -1/3]$ and fails to minimize `rlsCost`. -/
theorem rls_errata_counterexample_nonsymm :
    let RΘ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]
    let RΘ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      RΘ₂.submatrix finSumFinEquiv finSumFinEquiv
    let ξ : ℕ → Fin 1 → ℝ := fun _ => ![1]
    let φ : ℕ → Fin 1 ⊕ Fin 1 → ℝ := fun _ => dmacRegressor ![1] ![0]
    let Θ_min : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      dmacParamMatrix (Matrix.of ![![1 / 2]]) (Matrix.of ![![0]])
    (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (RΘ₂ *ᵥ x)) ∧
      ¬ RΘ₂.IsSymm ∧
      (∀ Θ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
        IsMinOn (rlsCost 1 RΘ ξ φ 1) Set.univ Θ ↔ Θ = Θ_min) ∧
      (rlsEstimate 1 RΘ ξ φ 1).submatrix id finSumFinEquiv.symm = Matrix.of ![![1 / 3, -1 / 3]] ∧
      rlsEstimate 1 RΘ ξ φ 1 ≠ Θ_min ∧
      ¬ IsMinOn (rlsCost 1 RΘ ξ φ 1) Set.univ (rlsEstimate 1 RΘ ξ φ 1) := by
  intro RΘ₂ RΘ ξ φ Θ_min
  have hquad_pos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (RΘ₂ *ᵥ x) := by
    intro x hx
    have hval : x ⬝ᵥ (RΘ₂ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, RΘ₂, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hx; ext i; fin_cases i
      · exact hboth.1
      · exact hboth.2
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hnonsymm : ¬ RΘ₂.IsSymm := by
    intro hsym
    have h01 := congrFun₂ hsym.eq 0 1
    simp only [Matrix.transpose_apply, RΘ₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    norm_num at h01
  have hRΘ_blk : RΘ = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (-1) 1 := by
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [RΘ, RΘ₂, finSumFinEquiv])
  have hcost_eval (Θ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
      rlsCost 1 RΘ ξ φ 1 Θ =
        2 * (Θ 0 (Sum.inl 0) - 1 / 2) ^ 2 + Θ 0 (Sum.inr 0) ^ 2 + 1 / 2 := by
    rw [hRΘ_blk]
    simp only [rlsCost_def, Finset.sum_range_one, tsub_self, pow_zero, pow_one, one_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      ξ, φ, dmacRegressor_apply_inl, dmacRegressor_apply_inr, Matrix.cons_val_zero,
      mul_one, mul_zero, add_zero]
    ring
  have hmin : ∀ Θ : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      IsMinOn (rlsCost 1 RΘ ξ φ 1) Set.univ Θ ↔ Θ = Θ_min := by
    intro Θ
    have hmin_val : 2 * (Θ_min 0 (Sum.inl 0) - 1 / 2) ^ 2 + Θ_min 0 (Sum.inr 0) ^ 2 + 1 / 2 =
        1 / 2 := by
      simp [Θ_min, dmacParamMatrix_apply_inl, dmacParamMatrix_apply_inr]
    refine ⟨fun h => ?_, fun hEq Θ' _ => ?_⟩
    · have hle := h (Set.mem_univ Θ_min)
      change rlsCost 1 RΘ ξ φ 1 Θ ≤ rlsCost 1 RΘ ξ φ 1 Θ_min at hle
      rw [hcost_eval, hcost_eval, hmin_val] at hle
      have hl : Θ 0 (Sum.inl 0) = 1 / 2 :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Θ 0 (Sum.inr 0))])
          (sq_nonneg _)))
      have hr : Θ 0 (Sum.inr 0) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Θ 0 (Sum.inl 0) - 1 / 2)])
          (sq_nonneg _))
      ext i (j | j)
      · fin_cases i; fin_cases j; simp [Θ_min, hl]
      · fin_cases i; fin_cases j; simp [Θ_min, hr]
    · change rlsCost 1 RΘ ξ φ 1 Θ ≤ rlsCost 1 RΘ ξ φ 1 Θ'
      rw [hEq, hcost_eval, hcost_eval, hmin_val]
      linarith [sq_nonneg (Θ' 0 (Sum.inl 0) - 1 / 2), sq_nonneg (Θ' 0 (Sum.inr 0))]
  have hRΘ_inv : RΘ⁻¹ =
      Matrix.fromBlocks ((1 / 2 : ℝ) • 1) ((-1 / 2 : ℝ) • 1)
        ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) := by
    rw [hRΘ_blk]
    refine Matrix.inv_eq_right_inv ?_
    ext (i | i) (j | j) <;>
      · fin_cases i; fin_cases j
        simp only [Fin.zero_eta, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.smul_apply, Matrix.one_apply_eq, Matrix.neg_apply, smul_eq_mul, mul_one]
        norm_num
  have hgain : rlsGainScalar 1 (rlsCovMat 1 RΘ φ 0) (φ 0) = 3 / 2 := by
    rw [rlsCovMat_zero, hRΘ_inv, rlsGainScalar_def]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, φ, dmacRegressor_apply_inl,
      dmacRegressor_apply_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
    norm_num
  have hsymm0 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl 0 :=
    (finSumFinEquiv (m := 1) (n := 1)).symm_apply_eq.mpr (by decide)
  have hsymm1 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr 0 :=
    (finSumFinEquiv (m := 1) (n := 1)).symm_apply_eq.mpr (by decide)
  have hcov1 : rlsCovMat 1 RΘ φ 1 =
      Matrix.fromBlocks ((1 / 3 : ℝ) • 1) ((-1 / 3 : ℝ) • 1)
        ((1 / 3 : ℝ) • 1) ((2 / 3 : ℝ) • 1) := by
    ext (i | i) (j | j) <;>
      · fin_cases i; fin_cases j
        rw [rlsCovMat_succ, hgain, rlsCovMat_zero, hRΘ_inv]
        simp only [Fin.zero_eta, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
          φ, dmacRegressor_apply_inl, dmacRegressor_apply_inr,
          Matrix.cons_val_zero, smul_eq_mul]
        norm_num
  have hest_sub :
      (rlsEstimate 1 RΘ ξ φ 1).submatrix id finSumFinEquiv.symm =
        Matrix.of ![![1 / 3, -1 / 3]] := by
    ext i j; fin_cases i; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [Matrix.submatrix_apply, id_eq, hsymm0, rlsEstimate_succ, rlsEstimate_zero, zero_add,
        hcov1, Matrix.mul_apply]
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.vecMulVec_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
        ξ, φ, dmacRegressor_apply_inl, dmacRegressor_apply_inr, Matrix.cons_val_zero, smul_eq_mul]
      norm_num
    · rw [Matrix.submatrix_apply, id_eq, hsymm1, rlsEstimate_succ, rlsEstimate_zero, zero_add,
        hcov1, Matrix.mul_apply]
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.vecMulVec_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
        ξ, φ, dmacRegressor_apply_inl, dmacRegressor_apply_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      norm_num
  have hneq : rlsEstimate 1 RΘ ξ φ 1 ≠ Θ_min := by
    intro h
    have h0 := congrFun₂ (congrArg (fun M => M.submatrix id finSumFinEquiv.symm) h) 0 0
    rw [hest_sub, Matrix.submatrix_apply, id_eq, hsymm0] at h0
    simp [Θ_min] at h0
  exact ⟨hquad_pos, hnonsymm, hmin, hest_sub, hneq, fun hm => hneq ((hmin _).mp hm)⟩

end ErrataCounterexamples

end Papers.arxiv_2601_02429
