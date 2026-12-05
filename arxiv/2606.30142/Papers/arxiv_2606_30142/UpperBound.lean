module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Duong Khanh Ly, "Minimizing
   cumulative infections in SIS epidemic models over networks via an edge deletion algorithm",
   arXiv:2606.30142 (v2), https://arxiv.org/abs/2606.30142. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2606_30142.Convergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surrogate Upper Bound Objective and Theorem 2 for D-SIS Networks

Formalizes the subcritical spectral monotonicity, Neumann partial-sum domination, surrogate
objective $\hat{\sigma}(P)$ (Equation (7)), and **Theorem 2** (Appendix Equations (8)–(10)) of
Hoang Phi Dung and Duong Khanh Ly, *"Minimizing cumulative infections in SIS epidemic models over
networks via an edge deletion algorithm"* (`arXiv:2606.30142v2`):

1. **Subcritical edge-deletion monotonicity and Neumann partial-sum bound**:
   - Reuses `Matrix.perronRoot_le_of_entrywise_le` (`PaperLib.LinearAlgebra.Matrix.SmallGain`)
     and `Matrix.hasSum_inv_smul_one_sub_apply` (`PaperLib.LinearAlgebra.Matrix.Substochastic`)
     to prove $\rho(\mathbf{M}_{-Q}) \le \rho(\mathbf{M}_{-P}) < 1$ for $P \subseteq Q$
     (`perronRoot_deletedTransitionMatrix_anti`, `perronRoot_deletedTransitionMatrix_lt_one`) and
     $\sum_{l=0}^{t-1} (A^l)_{ij} \le ((\mathbf{I} - A)^{-1})_{ij}$ (`sum_pow_le_inv_one_sub`).
2. **Surrogate objective $\hat{\sigma}(P)$ and Theorem 2**:
   - Surrogate objective
     $\hat{\sigma}(P) := \mathbf{1}^T(\mathbf{M}_{-P} + h \mathbf{D} - \mathbf{I})
     (\mathbf{I} - \mathbf{M}_{-P})^{-1}\mathbf{x}(0)$ (`sigmaHat`, `sigmaHat_eq_sum_mulVec`).
   - Unconditional headline upper bound $\sigma(P) \le \hat{\sigma}(P)$ (`sigma_le_sigmaHat`) and
     positive cumulative infection variation chain $\sigma(P) \le \sigma'_+(P) \le \hat{\sigma}(P)$
     (`sigma_le_sigmaPrimePosInf_le_sigmaHat`, `sum_pos_sub_le_sigmaPrimePos_le_sigmaHat`),
     holding without requiring Assumption 3 irreducibility.
   - Monotone-trajectory chain
     $\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1 \le \sigma'(P, t) \le \hat{\sigma}(P)$
     (`l1Norm_sub_le_sigmaPrime_le_sigmaHat_of_mono`), general finite- and infinite-horizon
     two-sided bounds including the recovery term
     (`l1Norm_sub_le_sigmaPrime_le_sigmaHat_add_recovery`, `sigma_le_sigmaPrimeInf`,
     `sigmaPrimeInf_le_sigmaHat_add_recovery`).

## Main declarations

* `Papers.arxiv_2606_30142.perronRoot_deletedTransitionMatrix_anti`,
  `Papers.arxiv_2606_30142.perronRoot_deletedTransitionMatrix_lt_one`,
  `Papers.arxiv_2606_30142.sum_pow_le_inv_one_sub`
* `Papers.arxiv_2606_30142.sigmaHat`, `Papers.arxiv_2606_30142.sigmaHat_eq_sum_mulVec`,
  `Papers.arxiv_2606_30142.sum_deletedTrajectory_le_inv_mulVec`,
  `Papers.arxiv_2606_30142.pos_sub_deletedTrajectory_le`,
  `Papers.arxiv_2606_30142.abs_sub_deletedTrajectory_le`
* `Papers.arxiv_2606_30142.sum_pos_sub_le_sigmaPrimePos_le_sigmaHat`,
  `Papers.arxiv_2606_30142.sigma_le_sigmaPrimePosInf_le_sigmaHat`,
  `Papers.arxiv_2606_30142.sigma_le_sigmaHat`
* `Papers.arxiv_2606_30142.l1Norm_sub_le_sigmaPrime`,
  `Papers.arxiv_2606_30142.l1Norm_sub_le_sigmaPrime_le_sigmaHat_of_mono`,
  `Papers.arxiv_2606_30142.l1Norm_sub_le_sigmaPrime_le_sigmaHat_add_recovery`,
  `Papers.arxiv_2606_30142.sigma_le_sigmaPrimeInf`,
  `Papers.arxiv_2606_30142.sigmaPrimeInf_le_sigmaHat_add_recovery`

## Source correspondence

* `Final_ICMEET2026.tex`, Section 3:
  Theorem 2 (lines 177–183; Equation (7), line 180) and
  Appendix (lines 321–361, Equations (8)–(10)).

## Formalization notes

In Theorem 2 (Equation (7), line 180 and Appendix line 347), chaining the two-sided $\ell_1$
cumulative variation $\sigma'(P, t)$ as $\sigma(P) \le \sigma'(P, t) \le \hat{\sigma}(P)$ has two
obstructions: (i) for finite $t$, the triangle inequality bounds
$\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1$ rather than the peak variation $\sigma(P)$ (passing to
$t \to \infty$ gives $\sigma(P) \le \sigma'(P, \infty)$); (ii) the upper bound
$\sigma'(P) \le \hat{\sigma}(P)$ fails for both finite $t \ge 1$ and $t = \infty$ when recovery
exceeds new infections, whereas the headline bound $\sigma(P) \le \hat{\sigma}(P)$ and
positive-variation chain $\sigma(P) \le \sigma'_+(P) \le \hat{\sigma}(P)$ hold unconditionally.
Counterexamples are proved in `Papers.arxiv_2606_30142.Witnesses`; see `## Formalization Notes`
in `Papers/arxiv_2606_30142/README.md`.
-/

public section

namespace Papers.arxiv_2606_30142

open scoped Matrix BigOperators

/-! ### 1. Subcritical Edge-Deletion Spectral Monotonicity and Neumann Partial Sums -/

section SubcriticalNeumann

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting additional edges $P_1 \subseteq P_2$ does not increase the Perron root of the state
transition matrix $\mathbf{M}_{-P}$. -/
theorem perronRoot_deletedTransitionMatrix_anti {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) {P₁ P₂ : Finset (Sym2 V)}
    (hP : P₁ ⊆ P₂) :
    Matrix.perronRoot (deletedTransitionMatrix h D B P₂) ≤
      Matrix.perronRoot (deletedTransitionMatrix h D B P₁) :=
  Matrix.perronRoot_le_of_entrywise_le (deletedTransitionMatrix_nonneg hassp P₂)
    (deletedTransitionMatrix_anti hassp hP)

/-- If $\rho(\mathbf{M}) < 1$, then $\rho(\mathbf{M}_{-P}) < 1$ for every edge subset $P$. -/
theorem perronRoot_deletedTransitionMatrix_lt_one {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (hρ : Matrix.perronRoot (transitionMatrix h D B) < 1) (P : Finset (Sym2 V)) :
    Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1 := by
  have hle := perronRoot_deletedTransitionMatrix_anti hassp (Finset.empty_subset P)
  rw [deletedTransitionMatrix_empty] at hle
  exact hle.trans_lt hρ

/-- If $A$ is entrywise nonnegative and `Matrix.perronRoot A < 1`, every finite partial sum of
matrix powers is bounded entrywise by $(\mathbf{I} - A)^{-1}$ (Appendix lines 331–337):
$$\sum_{l=0}^{t-1} (A^l)_{ij} \le ((\mathbf{I} - A)^{-1})_{ij}.$$ -/
theorem sum_pow_le_inv_one_sub {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot A < 1) (t : ℕ) (i j : V) :
    ∑ l ∈ Finset.range t, (A ^ l) i j ≤ (1 - A)⁻¹ i j := by
  have hsum : HasSum (fun k : ℕ ↦ (A ^ k) i j) ((1 - A)⁻¹ i j) := by
    simpa [one_smul] using Matrix.hasSum_inv_smul_one_sub_apply hρ i j
  rw [← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum (Finset.range t) fun k _ ↦ Matrix.pow_apply_nonneg hA k i j

end SubcriticalNeumann

/-! ### 2. Surrogate Objective $\hat{\sigma}(P)$ and Theorem 2 -/

section UpperBoundTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Surrogate upper-bound objective function $\hat{\sigma}(P)$** (Theorem 2, Equation (7),
line 180):
$$\hat{\sigma}(P) := \mathbf{1}^T (\mathbf{M}_{-P} + h \mathbf{D} - \mathbf{I})
  (\mathbf{I} - \mathbf{M}_{-P})^{-1} \mathbf{x}(0).$$ -/
noncomputable def sigmaHat (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) : ℝ :=
  let M := deletedTransitionMatrix h D B P
  (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (((M + h • Matrix.diagonal D - 1) * (1 - M)⁻¹) *ᵥ x₀)

/-- Definitional expansion of `sigmaHat`. -/
theorem sigmaHat_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) :
    sigmaHat h D B x₀ P =
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ
        (((deletedTransitionMatrix h D B P + h • Matrix.diagonal D - 1) *
          (1 - deletedTransitionMatrix h D B P)⁻¹) *ᵥ x₀) := by rfl

/-- Because $\mathbf{M}_{-P} + h \mathbf{D} - \mathbf{I} = h \mathbf{B}_{-P}$, $\hat{\sigma}(P)$
simplifies to
$\sum_{i \in V} ((h \mathbf{B}_{-P})(\mathbf{I} - \mathbf{M}_{-P})^{-1}\mathbf{x}(0))_i$. -/
theorem sigmaHat_eq_sum_mulVec (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) :
    sigmaHat h D B x₀ P =
      ∑ i : V, (((h • deleteEdgesB B P) * (1 - deletedTransitionMatrix h D B P)⁻¹) *ᵥ x₀) i := by
  rw [sigmaHat_def, deletedTransitionMatrix_add_diag_sub_one]
  simp [dotProduct]

/-- **Appendix Equation (8) (line 332)**: cumulative infection state sum up to
time $t$ is bounded entrywise by $(\mathbf{I} - \mathbf{M}_{-P})^{-1}\mathbf{x}(0)$. -/
theorem sum_deletedTrajectory_le_inv_mulVec {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    ∑ l ∈ Finset.range t, deletedTrajectory h D B P x₀ l i ≤
      ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) i := by
  have hMnn := deletedTransitionMatrix_nonneg hassp P
  calc
    ∑ l ∈ Finset.range t, deletedTrajectory h D B P x₀ l i
        ≤ ∑ l ∈ Finset.range t, ((deletedTransitionMatrix h D B P ^ l) *ᵥ x₀) i :=
      Finset.sum_le_sum fun l _ ↦
        deletedTrajectory_le_pow_deletedTransitionMatrix_mulVec hassp P hx₀ l i
    _ = ∑ j : V, (∑ l ∈ Finset.range t, (deletedTransitionMatrix h D B P ^ l) i j) * x₀ j := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ j : V, (1 - deletedTransitionMatrix h D B P)⁻¹ i j * x₀ j :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (sum_pow_le_inv_one_sub hMnn hρ t i j) (hx₀ j).1
    _ = ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) i := rfl

/-- Single-step positive increment bound (Appendix lines 337–344):
$$\max(x_{P, i}(l+1) - x_{P, i}(l), 0) \le ((h \mathbf{B}_{-P})\mathbf{x}_P(l))_i.$$ -/
theorem pos_sub_deletedTrajectory_le {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) (i : V) :
    max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 ≤
      ((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i := by
  have hxl := deletedTrajectory_mem_Icc hassp P hx₀ l
  have hBnn := deleteEdgesB_nonneg hassp.B_nonneg P
  have hsum_nn : 0 ≤ ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hBnn i j) (hxl j).1
  have hrhs_nn : 0 ≤ ((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct]
    exact mul_nonneg hassp.h_pos.le hsum_nn
  refine max_le ?_ hrhs_nn
  rw [deletedTrajectory_succ, dsisStep_apply]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  have hD_nn : 0 ≤ h * D i * deletedTrajectory h D B P x₀ l i :=
    mul_nonneg (mul_nonneg hassp.h_pos.le (hassp.D_nonneg i)) (hxl i).1
  have hle : (1 - deletedTrajectory h D B P x₀ l i) *
      ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j ≤
      ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j :=
    mul_le_of_le_one_left hsum_nn (sub_le_self 1 (hxl i).1)
  have hmul : h * (1 - deletedTrajectory h D B P x₀ l i) *
      ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j ≤
      h * ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j := by
    calc
      h * (1 - deletedTrajectory h D B P x₀ l i) *
          ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j =
        h * ((1 - deletedTrajectory h D B P x₀ l i) *
          ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j) := by ring
      _ ≤ h * ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j :=
        mul_le_mul_of_nonneg_left hle hassp.h_pos.le
  linarith

/-- Single-step two-sided increment bound:
$$|x_{P, i}(l) - x_{P, i}(l+1)| \le ((h \mathbf{B}_{-P})\mathbf{x}_P(l))_i
  + h D_i x_{P, i}(l).$$ -/
theorem abs_sub_deletedTrajectory_le {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) (i : V) :
    |deletedTrajectory h D B P x₀ l i - deletedTrajectory h D B P x₀ (l + 1) i| ≤
      ((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i +
        h * D i * deletedTrajectory h D B P x₀ l i := by
  have hxl := deletedTrajectory_mem_Icc hassp P hx₀ l
  have hBnn := deleteEdgesB_nonneg hassp.B_nonneg P
  have hsum_nn : 0 ≤ ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hBnn i j) (hxl j).1
  have hD_nn : 0 ≤ h * D i * deletedTrajectory h D B P x₀ l i :=
    mul_nonneg (mul_nonneg hassp.h_pos.le (hassp.D_nonneg i)) (hxl i).1
  have hpos := pos_sub_deletedTrajectory_le hassp P hx₀ l i
  rw [abs_sub_comm, abs_le]
  refine ⟨?_, (le_max_left _ 0).trans (by linarith)⟩
  rw [deletedTrajectory_succ, dsisStep_apply]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  have hnew_nn : 0 ≤ h * (1 - deletedTrajectory h D B P x₀ l i) *
      ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j :=
    mul_nonneg (mul_nonneg hassp.h_pos.le (sub_nonneg.mpr (hxl i).2)) hsum_nn
  have hrhs_nn : 0 ≤ h * ∑ j : V, deleteEdgesB B P i j * deletedTrajectory h D B P x₀ l j :=
    mul_nonneg hassp.h_pos.le hsum_nn
  linarith

/-- Nodewise positive variation bound up to time $t$:
$$x_{P, i}(t) - x_i(0) \le \sum_{l=0}^{t-1} \max(x_{P, i}(l+1) - x_{P, i}(l), 0)
  \le (((h \mathbf{B}_{-P})(\mathbf{I} - \mathbf{M}_{-P})^{-1})\mathbf{x}(0))_i.$$ -/
theorem node_sub_le_sum_pos_le_inv_mulVec {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    max (deletedTrajectory h D B P x₀ t i - x₀ i) 0 ≤
        ∑ l ∈ Finset.range t,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 ∧
      ∑ l ∈ Finset.range t,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 ≤
        (((h • deleteEdgesB B P) * (1 - deletedTransitionMatrix h D B P)⁻¹) *ᵥ x₀) i := by
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hmax_nn : 0 ≤
          max (deletedTrajectory h D B P x₀ (t + 1) i - deletedTrajectory h D B P x₀ t i) 0 :=
        le_max_right _ 0
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.range t,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 :=
        (le_max_right _ 0).trans ih
      refine max_le ?_ (add_nonneg hsum_nn hmax_nn)
      have h1 : deletedTrajectory h D B P x₀ t i - x₀ i ≤
          ∑ l ∈ Finset.range t,
            max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 :=
        (le_max_left _ 0).trans ih
      have h2 : deletedTrajectory h D B P x₀ (t + 1) i - deletedTrajectory h D B P x₀ t i ≤
          max (deletedTrajectory h D B P x₀ (t + 1) i - deletedTrajectory h D B P x₀ t i) 0 :=
        le_max_left _ 0
      linarith
  · calc
      ∑ l ∈ Finset.range t,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0
          ≤ ∑ l ∈ Finset.range t,
              ((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i :=
        Finset.sum_le_sum fun l _ ↦ pos_sub_deletedTrajectory_le hassp P hx₀ l i
      _ = ∑ j : V, (h • deleteEdgesB B P) i j *
            (∑ l ∈ Finset.range t, deletedTrajectory h D B P x₀ l j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ j : V, (h • deleteEdgesB B P) i j *
            ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) j := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (sum_deletedTrajectory_le_inv_mulVec hassp P hρ hx₀ t j) ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg hassp.h_pos.le (deleteEdgesB_nonneg hassp.B_nonneg P i j)
      _ = (((h • deleteEdgesB B P) * (1 - deletedTransitionMatrix h D B P)⁻¹) *ᵥ x₀) i := by
        rw [← Matrix.mulVec_mulVec]
        rfl

/-- **Finite-horizon positive cumulative variation chain** (Appendix Equations (9)–(10),
lines 346–359): for every $t \in \mathbb{N}$,
$$\sum_{i \in V} \max(x_{P, i}(t) - x_i(0), 0) \le \sigma'_+(P, t) \le \hat{\sigma}(P).$$ -/
theorem sum_pos_sub_le_sigmaPrimePos_le_sigmaHat {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ∑ i : V, max (deletedTrajectory h D B P x₀ t i - x₀ i) 0 ≤ sigmaPrimePos h D B x₀ P t ∧
      sigmaPrimePos h D B x₀ P t ≤ sigmaHat h D B x₀ P := by
  rw [sigmaPrimePos_def, Finset.sum_comm, sigmaHat_eq_sum_mulVec]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (node_sub_le_sum_pos_le_inv_mulVec hassp P hρ hx₀ t i).1,
    Finset.sum_le_sum fun i _ ↦ (node_sub_le_sum_pos_le_inv_mulVec hassp P hρ hx₀ t i).2⟩

/-- Summability of the positive infection increments over all time steps $l \in \mathbb{N}$ when
$\rho(\mathbf{M}_{-P}) < 1$. -/
theorem summable_pos_sub_deletedTrajectory {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun l : ℕ ↦ ∑ i : V,
      max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0) :=
  summable_of_sum_range_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)
    (fun t ↦ by
      rw [← sigmaPrimePos_def]
      exact (sum_pos_sub_le_sigmaPrimePos_le_sigmaHat hassp P hρ hx₀ t).2)

/-- **Theorem 2 (Section 3, lines 177–183 & Appendix lines 321–361)**:
Under `IsAdmissibleDSIS` (Assumptions 1–2) and $\rho(\mathbf{M}_{-P}) < 1$ (holding without
requiring Assumption 3 irreducibility), the increased number of infections $\sigma(P)$ and the
positive cumulative infection variation $\sigma'_+(P)$ satisfy
$$\sigma(P) \le \sigma'_+(P) \le \hat{\sigma}(P) =
  \mathbf{1}^T (\mathbf{M}_{-P} + h \mathbf{D} - \mathbf{I})(\mathbf{I} - \mathbf{M}_{-P})^{-1}
  \mathbf{x}(0).$$ -/
theorem sigma_le_sigmaPrimePosInf_le_sigmaHat {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (P : Finset (Sym2 V)) (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1)
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    sigma h D B x₀ P ≤ sigmaPrimePosInf h D B x₀ P ∧
      sigmaPrimePosInf h D B x₀ P ≤ sigmaHat h D B x₀ P := by
  have hsum_node (i : V) : Summable (fun l : ℕ ↦
      max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0) :=
    summable_of_sum_range_le (fun _ ↦ le_max_right _ 0)
      (fun t ↦ (node_sub_le_sum_pos_le_inv_mulVec hassp P hρ hx₀ t i).2)
  have hnode_le (i : V) : peakInfectionVector h D B P x₀ i - x₀ i ≤
      ∑' l : ℕ,
        max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 := by
    rw [sub_le_iff_le_add, peakInfectionVector_def]
    refine ciSup_le fun t ↦ ?_
    have h1 : deletedTrajectory h D B P x₀ t i - x₀ i ≤
        ∑ l ∈ Finset.range t,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 :=
      (le_max_left _ 0).trans (node_sub_le_sum_pos_le_inv_mulVec hassp P hρ hx₀ t i).1
    have h2 : ∑ l ∈ Finset.range t,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 ≤
        ∑' l : ℕ,
          max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 :=
      (hsum_node i).sum_le_tsum (Finset.range t) fun _ _ ↦ le_max_right _ 0
    linarith
  refine ⟨?_, ?_⟩
  · calc
      sigma h D B x₀ P = ∑ i : V, (peakInfectionVector h D B P x₀ i - x₀ i) :=
        sigma_eq_sum_sub hassp hx₀ P
      _ ≤ ∑ i : V, ∑' l : ℕ,
            max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 :=
        Finset.sum_le_sum fun i _ ↦ hnode_le i
      _ = sigmaPrimePosInf h D B x₀ P := by
        rw [sigmaPrimePosInf_def, ← Summable.tsum_finsetSum (fun i _ ↦ hsum_node i)]
  · rw [sigmaPrimePosInf_def]
    exact (summable_pos_sub_deletedTrajectory hassp P hρ hx₀).tsum_le_of_sum_range_le
      fun t ↦ by
        rw [← sigmaPrimePos_def]
        exact (sum_pos_sub_le_sigmaPrimePos_le_sigmaHat hassp P hρ hx₀ t).2

/-- **Headline upper bound of Theorem 2 (Equation (7), line 180)**:
under `IsAdmissibleDSIS` (Assumptions 1–2) and $\rho(\mathbf{M}_{-P}) < 1$,
$$\sigma(P) \le \hat{\sigma}(P).$$ -/
theorem sigma_le_sigmaHat {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    sigma h D B x₀ P ≤ sigmaHat h D B x₀ P :=
  (sigma_le_sigmaPrimePosInf_le_sigmaHat hassp P hρ hx₀).1.trans
    (sigma_le_sigmaPrimePosInf_le_sigmaHat hassp P hρ hx₀).2

/-- By triangle inequality, $\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1 \le \sigma'(P, t)$ holds for
every time horizon $t \in \mathbb{N}$ (Appendix line 356). -/
theorem l1Norm_sub_le_sigmaPrime (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) (t : ℕ) :
    l1Norm (deletedTrajectory h D B P x₀ t - x₀) ≤ sigmaPrime h D B x₀ P t := by
  induction t with
  | zero => simp [sigmaPrime_def]
  | succ t ih =>
    rw [sigmaPrime_def, Finset.sum_range_succ, ← sigmaPrime_def]
    have hsplit : deletedTrajectory h D B P x₀ (t + 1) - x₀ =
        (deletedTrajectory h D B P x₀ t - x₀) +
          (deletedTrajectory h D B P x₀ (t + 1) - deletedTrajectory h D B P x₀ t) := by
      ext i; simp
    rw [hsplit]
    have htri := l1Norm_add_le (deletedTrajectory h D B P x₀ t - x₀)
      (deletedTrajectory h D B P x₀ (t + 1) - deletedTrajectory h D B P x₀ t)
    rw [l1Norm_sub_comm (deletedTrajectory h D B P x₀ (t + 1))
      (deletedTrajectory h D B P x₀ t)] at htri
    linarith

/-- Whenever the trajectory is entrywise non-decreasing up to time $t$
($\mathbf{x}_P(l) \le \mathbf{x}_P(l+1)$ for all $l < t$), $\sigma'(P, t) = \sigma'_+(P, t)$ and
the literal two-sided chain
$\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1 \le \sigma'(P, t) \le \hat{\sigma}(P)$ holds. -/
theorem l1Norm_sub_le_sigmaPrime_le_sigmaHat_of_mono {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) {t : ℕ}
    (hmono : ∀ l < t, ∀ i,
      deletedTrajectory h D B P x₀ l i ≤ deletedTrajectory h D B P x₀ (l + 1) i) :
    l1Norm (deletedTrajectory h D B P x₀ t - x₀) ≤ sigmaPrime h D B x₀ P t ∧
      sigmaPrime h D B x₀ P t ≤ sigmaHat h D B x₀ P := by
  refine ⟨l1Norm_sub_le_sigmaPrime h D B x₀ P t, ?_⟩
  have heq : sigmaPrime h D B x₀ P t = sigmaPrimePos h D B x₀ P t := by
    rw [sigmaPrime_def, sigmaPrimePos_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [l1Norm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := hmono l (Finset.mem_range.mp hl) i
    rw [Pi.sub_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
      max_eq_left (sub_nonneg.mpr hle)]
  rw [heq]
  exact (sum_pos_sub_le_sigmaPrimePos_le_sigmaHat hassp P hρ hx₀ t).2

/-- For every trajectory and time horizon $t \in \mathbb{N}$, the two-sided cumulative variation
$\sigma'(P, t)$ satisfies
$$\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1 \le \sigma'(P, t) \le
  \hat{\sigma}(P) +
    \mathbf{1}^T (h \mathbf{D})(\mathbf{I} - \mathbf{M}_{-P})^{-1}\mathbf{x}(0).$$ -/
theorem l1Norm_sub_le_sigmaPrime_le_sigmaHat_add_recovery {G : SimpleGraph V} {h : ℝ}
    {D : V → ℝ} {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B)
    (P : Finset (Sym2 V)) (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1)
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    l1Norm (deletedTrajectory h D B P x₀ t - x₀) ≤ sigmaPrime h D B x₀ P t ∧
      sigmaPrime h D B x₀ P t ≤
        sigmaHat h D B x₀ P +
          ∑ i : V, (h * D i) * ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) i := by
  refine ⟨l1Norm_sub_le_sigmaPrime h D B x₀ P t, ?_⟩
  rw [sigmaPrime_def, sigmaHat_eq_sum_mulVec]
  calc
    ∑ l ∈ Finset.range t,
        l1Norm (deletedTrajectory h D B P x₀ l - deletedTrajectory h D B P x₀ (l + 1))
        ≤ ∑ l ∈ Finset.range t, ∑ i : V,
            (((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i +
              h * D i * deletedTrajectory h D B P x₀ l i) :=
      Finset.sum_le_sum fun l _ ↦ by
        rw [l1Norm_def]
        exact Finset.sum_le_sum fun i _ ↦ abs_sub_deletedTrajectory_le hassp P hx₀ l i
    _ = (∑ i : V, ∑ l ∈ Finset.range t,
          ((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i) +
        (∑ i : V, (h * D i) * ∑ l ∈ Finset.range t, deletedTrajectory h D B P x₀ l i) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ i : V,
          (((h • deleteEdgesB B P) * (1 - deletedTransitionMatrix h D B P)⁻¹) *ᵥ x₀) i) +
        (∑ i : V, (h * D i) * ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) i) := by
      refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (sum_deletedTrajectory_le_inv_mulVec hassp P hρ hx₀ t i)
          (mul_nonneg hassp.h_pos.le (hassp.D_nonneg i)))
      calc
        ∑ l ∈ Finset.range t, ((h • deleteEdgesB B P) *ᵥ deletedTrajectory h D B P x₀ l) i
            = ∑ j : V, (h • deleteEdgesB B P) i j *
                (∑ l ∈ Finset.range t, deletedTrajectory h D B P x₀ l j) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_comm
        _ ≤ ∑ j : V, (h • deleteEdgesB B P) i j *
              ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (sum_deletedTrajectory_le_inv_mulVec hassp P hρ hx₀ t j)
            (by
              rw [Matrix.smul_apply, smul_eq_mul]
              exact mul_nonneg hassp.h_pos.le (deleteEdgesB_nonneg hassp.B_nonneg P i j))
        _ = (((h • deleteEdgesB B P) * (1 - deletedTransitionMatrix h D B P)⁻¹) *ᵥ x₀) i := by
          rw [← Matrix.mulVec_mulVec]
          rfl

/-- Summability of the two-sided $\ell_1$ increments $\|\mathbf{x}_P(l) - \mathbf{x}_P(l+1)\|_1$
over all $l \in \mathbb{N}$ when $\rho(\mathbf{M}_{-P}) < 1$. -/
theorem summable_l1Norm_sub_deletedTrajectory {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun l : ℕ ↦
      l1Norm (deletedTrajectory h D B P x₀ l - deletedTrajectory h D B P x₀ (l + 1))) :=
  summable_of_sum_range_le (fun _ ↦ l1Norm_nonneg _)
    (fun t ↦ by
      rw [← sigmaPrime_def]
      exact (l1Norm_sub_le_sigmaPrime_le_sigmaHat_add_recovery hassp P hρ hx₀ t).2)

/-- For the infinite-horizon two-sided cumulative variation $\sigma'(P, \infty)$, the lower bound
$\sigma(P) \le \sigma'(P, \infty)$ holds unconditionally whenever $\rho(\mathbf{M}_{-P}) < 1$. -/
theorem sigma_le_sigmaPrimeInf {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    sigma h D B x₀ P ≤ sigmaPrimeInf h D B x₀ P := by
  have h1 := (sigma_le_sigmaPrimePosInf_le_sigmaHat hassp P hρ hx₀).1
  refine h1.trans ?_
  rw [sigmaPrimePosInf_def, sigmaPrimeInf_def]
  refine (summable_pos_sub_deletedTrajectory hassp P hρ hx₀).tsum_le_tsum (fun l ↦ ?_)
    (summable_l1Norm_sub_deletedTrajectory hassp P hρ hx₀)
  rw [l1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply, abs_sub_comm]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- Every finite-horizon two-sided cumulative variation $\sigma'(P, t)$ is bounded above by the
infinite-horizon total $\sigma'(P, \infty)$ when $\rho(\mathbf{M}_{-P}) < 1$. -/
theorem sigmaPrime_le_sigmaPrimeInf {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    sigmaPrime h D B x₀ P t ≤ sigmaPrimeInf h D B x₀ P := by
  rw [sigmaPrime_def, sigmaPrimeInf_def]
  exact (summable_l1Norm_sub_deletedTrajectory hassp P hρ hx₀).sum_le_tsum (Finset.range t)
    fun _ _ ↦ l1Norm_nonneg _

/-- Infinite-horizon two-sided cumulative variation bound including the recovery term:
$$\sigma(P) \le \sigma'(P, \infty) \le
  \hat{\sigma}(P) +
    \mathbf{1}^T (h \mathbf{D})(\mathbf{I} - \mathbf{M}_{-P})^{-1}\mathbf{x}(0).$$ -/
theorem sigmaPrimeInf_le_sigmaHat_add_recovery {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    (hρ : Matrix.perronRoot (deletedTransitionMatrix h D B P) < 1) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    sigmaPrimeInf h D B x₀ P ≤
      sigmaHat h D B x₀ P +
        ∑ i : V, (h * D i) * ((1 - deletedTransitionMatrix h D B P)⁻¹ *ᵥ x₀) i := by
  rw [sigmaPrimeInf_def]
  exact (summable_l1Norm_sub_deletedTrajectory hassp P hρ hx₀).tsum_le_of_sum_range_le
    fun t ↦ by
      rw [← sigmaPrime_def]
      exact (l1Norm_sub_le_sigmaPrime_le_sigmaHat_add_recovery hassp P hρ hx₀ t).2

end UpperBoundTheorem

end Papers.arxiv_2606_30142
