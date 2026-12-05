module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Parham Oveissi and Ankit Goel, "Asymptotically Vanishing Excitation Without Loss of Parameter
Convergence", arXiv:2610.12353 (v1), https://arxiv.org/abs/2610.12353. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Recursive Least Squares, Fisher Information, and Persistent Excitation

This module formalizes the recursive least-squares (RLS) estimator, Fisher information matrix,
covariance recursion, persistent excitation, and monotone spectral properties from Section II.A
and Section IV of Oveissi and Goel, *Asymptotically Vanishing Excitation Without Loss of Parameter
Convergence* (`arXiv:2610.12353`).

## Main declarations

* `Papers.«arxiv-2610.12353».fisherInfo`: Fisher information matrix
  $\mathcal{F}_k = \sum_{i=0}^{k-1} \phi_i \phi_i^\top$.
* `Papers.«arxiv-2610.12353».rlsCov`: RLS covariance recursion
  $P_{k+1} = P_k - (1 + \phi_k^\top P_k \phi_k)^{-1} P_k \phi_k \phi_k^\top P_k$.
* `Papers.«arxiv-2610.12353».rlsEstimate`: RLS parameter estimate recursion
  $\hat\theta_{k+1} = \hat\theta_k + (1 + \phi_k^\top P_k \phi_k)^{-1} P_k \phi_k
  (y_k - \phi_k^\top \hat\theta_k)$.
* `Papers.«arxiv-2610.12353».predictionError`: one-step prediction error
  $z_k = y_k - \phi_k^\top \hat\theta_k$.
* `Papers.«arxiv-2610.12353».IsPersistentlyExciting`: persistent excitation of a deterministic
  regressor sequence $\{\phi_k\}$.
* `Papers.«arxiv-2610.12353».fisherInfo_mono`,
  `Papers.«arxiv-2610.12353».minEigenvalue_fisherInfo_mono`:
  monotonicity of $\mathcal{F}_k$ in the Loewner order and monotonicity of
  $\lambda_{\min}(\mathcal{F}_k)$ (Lemma `\label{lem:F_monotone}`).
* `Papers.«arxiv-2610.12353».rlsCov_posDef`,
  `Papers.«arxiv-2610.12353».rlsCov_inv_eq_add_fisherInfo`:
  positive definiteness and the information-form identity $P_k^{-1} = P_0^{-1} + \mathcal{F}_k$.
* `Papers.«arxiv-2610.12353».rlsEstimate_sub_eq`: exact parameter error identity
  $\hat\theta_k - \theta = P_k P_0^{-1} (\hat\theta_0 - \theta)$ for noiseless regression
  $y_k = \phi_k^\top \theta$.
* `Papers.«arxiv-2610.12353».rlsCovMaxEig_antitone`,
  `Papers.«arxiv-2610.12353».exists_tendsto_rlsCovMaxEig`,
  `Papers.«arxiv-2610.12353».rlsCovMaxEig_le_inv_add_minEigenvalue`,
  `Papers.«arxiv-2610.12353».minEigenvalue_fisherInfo_ge_inv_sub`: spectral comparison and
  convergence of $p_k = \lambda_{\max}(P_k)$.
* `Papers.«arxiv-2610.12353».predictionError_zero_not_implies_param_convergence`: explicit witness
  showing $z_k \to 0 \not\Rightarrow \hat\theta_k \to \theta$.

## Source correspondence

Corresponds to `2026_09_13_main.tex`:
* Equations `\label{eq:rls_theta}`–`\label{eq:rls_P}`, `\label{eq:PE_condition}`,
  `\label{eq:prediction_not_parameter_convergence}`, `\label{eq:fisher_information}`,
  `\label{eq:P_F_relation}`: core definitions and algebraic identities.
* Lemma `\label{lem:F_monotone}`: `Papers.«arxiv-2610.12353».fisherInfo_le_succ`,
  `Papers.«arxiv-2610.12353».fisherInfo_mono`,
  `Papers.«arxiv-2610.12353».minEigenvalue_fisherInfo_mono`.
* Appendix `\label{proof:self_regulating}` (deterministic RLS steps):
  `Papers.«arxiv-2610.12353».rlsEstimate_sub_eq`,
  `Papers.«arxiv-2610.12353».rlsCovMaxEig_antitone`,
  `Papers.«arxiv-2610.12353».exists_tendsto_rlsCovMaxEig`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12353

open Filter Finset Matrix Topology
open scoped MatrixOrder

/-! ### Core Definitions -/

section Defs

variable {m : Type*}

/-- The Fisher information matrix $\mathcal{F}_k = \sum_{i=0}^{k-1} \phi_i \phi_i^\top$
accumulated from regressors $\phi_0, \ldots, \phi_{k-1} \in \mathbb{R}^m$. -/
def fisherInfo (φ : ℕ → m → ℝ) (k : ℕ) : Matrix m m ℝ :=
  ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i)

/-- Definitional expansion of `Papers.«arxiv-2610.12353».fisherInfo`. -/
theorem fisherInfo_def (φ : ℕ → m → ℝ) (k : ℕ) :
    fisherInfo φ k = ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i) := rfl

/-- At `k = 0`, the Fisher information matrix is zero. -/
@[simp, grind =]
theorem fisherInfo_zero (φ : ℕ → m → ℝ) : fisherInfo φ 0 = 0 := by
  simp [fisherInfo_def]

/-- One-step recurrence for the Fisher information matrix:
$\mathcal{F}_{k+1} = \mathcal{F}_k + \phi_k \phi_k^\top$. -/
@[simp, grind =]
theorem fisherInfo_succ (φ : ℕ → m → ℝ) (k : ℕ) :
    fisherInfo φ (k + 1) = fisherInfo φ k + Matrix.vecMulVec (φ k) (φ k) := by
  rw [fisherInfo_def, Finset.sum_range_succ, ← fisherInfo_def]

/-- Window increment of the Fisher information matrix:
$\mathcal{F}_{k+N} - \mathcal{F}_k = \sum_{i=k}^{k+N-1} \phi_i \phi_i^\top$. -/
theorem fisherInfo_sub_of_le (φ : ℕ → m → ℝ) {k l : ℕ} (hkl : k ≤ l) :
    fisherInfo φ l - fisherInfo φ k = ∑ i ∈ Finset.Ico k l, Matrix.vecMulVec (φ i) (φ i) := by
  rw [fisherInfo_def, fisherInfo_def,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ Matrix.vecMulVec (φ i) (φ i)) hkl,
    add_sub_cancel_left]

/-- One-step prediction error $z_k = y_k - \phi_k^\top \hat\theta_k$. -/
def predictionError [Fintype m] (y : ℕ → ℝ) (φ : ℕ → m → ℝ) (θHat : ℕ → m → ℝ) (k : ℕ) : ℝ :=
  y k - φ k ⬝ᵥ θHat k

/-- Definitional expansion of `Papers.«arxiv-2610.12353».predictionError`. -/
theorem predictionError_def [Fintype m] (y : ℕ → ℝ) (φ : ℕ → m → ℝ) (θHat : ℕ → m → ℝ)
    (k : ℕ) : predictionError y φ θHat k = y k - φ k ⬝ᵥ θHat k := rfl

section FintypeDefs

variable [Fintype m]

/-- Recursive least-squares covariance update step:
$P \mapsto P - (1 + \phi^\top P \phi)^{-1} (P \phi) (P \phi)^\top$. -/
noncomputable def rlsCovStep (P : Matrix m m ℝ) (φ : m → ℝ) : Matrix m m ℝ :=
  P - (1 + φ ⬝ᵥ (P *ᵥ φ))⁻¹ • Matrix.vecMulVec (P *ᵥ φ) (φ ᵥ* P)

/-- Definitional expansion of `Papers.«arxiv-2610.12353».rlsCovStep`. -/
theorem rlsCovStep_def (P : Matrix m m ℝ) (φ : m → ℝ) :
    rlsCovStep P φ = P - (1 + φ ⬝ᵥ (P *ᵥ φ))⁻¹ • Matrix.vecMulVec (P *ᵥ φ) (φ ᵥ* P) := rfl

/-- Recursive least-squares covariance sequence $P_k$ starting from $P_0$. -/
noncomputable def rlsCov (P₀ : Matrix m m ℝ) (φ : ℕ → m → ℝ) : ℕ → Matrix m m ℝ
  | 0 => P₀
  | k + 1 => rlsCovStep (rlsCov P₀ φ k) (φ k)

/-- At `k = 0`, the RLS covariance equals `P₀`. -/
@[simp, grind =]
theorem rlsCov_zero (P₀ : Matrix m m ℝ) (φ : ℕ → m → ℝ) :
    rlsCov P₀ φ 0 = P₀ := rfl

/-- One-step recurrence for the RLS covariance sequence. -/
@[simp, grind =]
theorem rlsCov_succ (P₀ : Matrix m m ℝ) (φ : ℕ → m → ℝ) (k : ℕ) :
    rlsCov P₀ φ (k + 1) = rlsCovStep (rlsCov P₀ φ k) (φ k) := rfl

/-- Recursive least-squares parameter estimate sequence $\hat\theta_k$ starting from $\hat\theta_0$,
updated via
$\hat\theta_{k+1} = \hat\theta_k + (1 + \phi_k^\top P_k \phi_k)^{-1} P_k \phi_k
(y_k - \phi_k^\top \hat\theta_k)$. -/
noncomputable def rlsEstimate (P₀ : Matrix m m ℝ) (θ₀ : m → ℝ) (φ : ℕ → m → ℝ) (y : ℕ → ℝ) :
    ℕ → m → ℝ
  | 0 => θ₀
  | k + 1 =>
    let P := rlsCov P₀ φ k
    let θ := rlsEstimate P₀ θ₀ φ y k
    θ + ((1 + φ k ⬝ᵥ (P *ᵥ φ k))⁻¹ * (y k - φ k ⬝ᵥ θ)) • (P *ᵥ φ k)

/-- At `k = 0`, the RLS estimate equals `θ₀`. -/
@[simp, grind =]
theorem rlsEstimate_zero (P₀ : Matrix m m ℝ) (θ₀ : m → ℝ) (φ : ℕ → m → ℝ) (y : ℕ → ℝ) :
    rlsEstimate P₀ θ₀ φ y 0 = θ₀ := rfl

/-- One-step recurrence for the RLS parameter estimate. -/
@[simp, grind =]
theorem rlsEstimate_succ (P₀ : Matrix m m ℝ) (θ₀ : m → ℝ) (φ : ℕ → m → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsEstimate P₀ θ₀ φ y (k + 1) =
      rlsEstimate P₀ θ₀ φ y k +
        ((1 + φ k ⬝ᵥ (rlsCov P₀ φ k *ᵥ φ k))⁻¹ *
          (y k - φ k ⬝ᵥ rlsEstimate P₀ θ₀ φ y k)) • (rlsCov P₀ φ k *ᵥ φ k) := rfl

end FintypeDefs

/-- A deterministic regressor sequence $\phi : \mathbb{N} \to \mathbb{R}^m$ is *persistently
exciting* if there exist an integer $N > 0$ and a scalar $\alpha > 0$ such that
$\sum_{i=k}^{k+N-1} \phi_i \phi_i^\top \succeq \alpha I$ for all $k \in \mathbb{N}$. -/
def IsPersistentlyExciting [DecidableEq m] (φ : ℕ → m → ℝ) : Prop :=
  ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧
    ∀ k : ℕ, α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i) (φ i)

/-- Definitional expansion of `Papers.«arxiv-2610.12353».IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def [DecidableEq m] (φ : ℕ → m → ℝ) :
    IsPersistentlyExciting φ =
      ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧
        ∀ k : ℕ, α • (1 : Matrix m m ℝ) ≤
          ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i) (φ i) := rfl

/-- Characterization of `Papers.«arxiv-2610.12353».IsPersistentlyExciting`. -/
@[simp, grind =]
theorem isPersistentlyExciting_iff [DecidableEq m] (φ : ℕ → m → ℝ) :
    IsPersistentlyExciting φ ↔
      ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧
        ∀ k : ℕ, α • (1 : Matrix m m ℝ) ≤
          ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i) (φ i) := Iff.rfl

end Defs

/-! ### Loewner Monotonicity and Spectral Properties of Fisher Information -/

section FisherMonotonicity

variable {m : Type*}

private lemma posSemidef_vecMulVec_self [Finite m] (v : m → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

/-- The quadratic form of `vecMulVec v v` at `x` is `(x ⬝ᵥ v) ^ 2`. -/
theorem dotProduct_vecMulVec_mulVec [Fintype m] (v x : m → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
    dotProduct_comm v x, sq]

/-- The Fisher information matrix $\mathcal{F}_k$ is positive semidefinite for all $k$. -/
theorem fisherInfo_posSemidef [Finite m] (φ : ℕ → m → ℝ) (k : ℕ) :
    (fisherInfo φ k).PosSemidef := by
  induction k with
  | zero => rw [fisherInfo_zero]; exact Matrix.PosSemidef.zero
  | succ k ih => rw [fisherInfo_succ]; exact ih.add (posSemidef_vecMulVec_self (φ k))

/-- The Fisher information matrix $\mathcal{F}_k$ is Hermitian (real symmetric) for all $k$. -/
theorem fisherInfo_isHermitian [Finite m] (φ : ℕ → m → ℝ) (k : ℕ) :
    (fisherInfo φ k).IsHermitian :=
  (fisherInfo_posSemidef φ k).isHermitian

/-- Quadratic form of the Fisher information matrix:
$x^\top \mathcal{F}_k x = \sum_{i=0}^{k-1} (x^\top \phi_i)^2$. -/
theorem dotProduct_fisherInfo_mulVec [Fintype m] (φ : ℕ → m → ℝ) (k : ℕ) (x : m → ℝ) :
    x ⬝ᵥ (fisherInfo φ k *ᵥ x) = ∑ i ∈ Finset.range k, (x ⬝ᵥ φ i) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fisherInfo_succ, Matrix.add_mulVec, dotProduct_add, ih,
      dotProduct_vecMulVec_mulVec, Finset.sum_range_succ]

/-- One-step Loewner monotonicity of Fisher information: $\mathcal{F}_k \preceq \mathcal{F}_{k+1}$
(first part of Lemma `\label{lem:F_monotone}`). -/
theorem fisherInfo_le_succ [Finite m] (φ : ℕ → m → ℝ) (k : ℕ) :
    fisherInfo φ k ≤ fisherInfo φ (k + 1) := by
  rw [Matrix.le_iff, fisherInfo_succ, add_sub_cancel_left]
  exact posSemidef_vecMulVec_self (φ k)

/-- Global Loewner monotonicity of Fisher information: $k \le l \implies \mathcal{F}_k \preceq
\mathcal{F}_l$. -/
theorem fisherInfo_mono [Finite m] (φ : ℕ → m → ℝ) : Monotone (fisherInfo φ) :=
  monotone_nat_of_le_succ (fisherInfo_le_succ φ)

private lemma isHermitian_smul_real {n : Type*} {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma isHermitian_maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

variable [Fintype m] [DecidableEq m] [Nonempty m]

/-- Loewner monotonicity of `minEigenvalue` for real symmetric matrices:
$A \preceq B \implies \lambda_{\min}(A) \le \lambda_{\min}(B)$. -/
theorem minEigenvalue_mono_of_le {A B : Matrix m m ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hA.minEigenvalue ≤ hB.minEigenvalue := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnn : 0 ≤ hdiff.isHermitian.minEigenvalue :=
    hdiff.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hdiff
  have hadd := hA.le_minEigenvalue_add hdiff.isHermitian
  rw [(hA.add hdiff.isHermitian).minEigenvalue_congr (add_sub_cancel A B) hB] at hadd
  linarith

/-- Loewner monotonicity of `maxEigenvalue` for real symmetric matrices:
$A \preceq B \implies \lambda_{\max}(A) \le \lambda_{\max}(B)$. -/
theorem maxEigenvalue_mono_of_le {A B : Matrix m m ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hA.maxEigenvalue ≤ hB.maxEigenvalue := by
  have hneg := minEigenvalue_mono_of_le hB.neg hA.neg (neg_le_neg hAB)
  rw [hB.minEigenvalue_neg, hA.minEigenvalue_neg] at hneg
  linarith

private lemma minEigenvalue_smul_one_eq (c : ℝ) :
    (isHermitian_smul_real (Matrix.isHermitian_one (n := m) (α := ℝ)) c).minEigenvalue = c := by
  have hI : (c • (1 : Matrix m m ℝ)).IsHermitian := isHermitian_smul_real Matrix.isHermitian_one c
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty m›
    let e : m → ℝ := Pi.single i₀ 1
    have he : e ⬝ᵥ e = 1 := by
      simp only [e, dotProduct]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hq := hI.minEigenvalue_mul_dotProduct_le e
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, he, smul_eq_mul, mul_one,
      mul_one] at hq
    exact hq
  · obtain ⟨i, hi⟩ := hI.isLeast_range_eigenvalues_minEigenvalue.1
    have hmul := hI.mulVec_eigenvectorBasis i
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hne : (hI.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have hn := hI.eigenvectorBasis.norm_eq_one i
      rw [show hI.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
      exact zero_ne_one hn
    have heq := smul_left_injective ℝ hne hmul
    rw [← hi, ← heq]

/-- Positive real scaling of `minEigenvalue`: for $c \ge 0$ and symmetric $A$,
$\lambda_{\min}(c A) = c \lambda_{\min}(A)$. -/
theorem minEigenvalue_smul_of_nonneg {A : Matrix m m ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (show (c • A).IsHermitian by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]).minEigenvalue =
      c * hA.minEigenvalue := by
  rcases hc.eq_or_lt with rfl | _hcpos
  · rw [(isHermitian_smul_real hA 0).minEigenvalue_congr (zero_smul ℝ A) Matrix.isHermitian_zero,
      Matrix.IsHermitian.minEigenvalue_zero, zero_mul]
  · refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
      let v : EuclideanSpace ℝ m := hA.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        rw [← hsq, hv_norm, one_pow]
      have hmul : A *ᵥ v.ofLp = hA.eigenvalues i • v.ofLp := hA.mulVec_eigenvectorBasis i
      have hlow := (isHermitian_smul_real hA c).minEigenvalue_mul_dotProduct_le v.ofLp
      rw [hv_dot, mul_one, Matrix.smul_mulVec, hmul, smul_smul, dotProduct_smul, hv_dot,
        smul_eq_mul, mul_one, hi] at hlow
      exact hlow
    · have hpsd : (c • A - (c * hA.minEigenvalue) • (1 : Matrix m m ℝ)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨(isHermitian_smul_real hA c).sub
          (isHermitian_smul_real Matrix.isHermitian_one (c * hA.minEigenvalue)), fun x ↦ ?_⟩
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hq := hA.minEigenvalue_mul_dotProduct_le x
        nlinarith
      have hle : (c * hA.minEigenvalue) • (1 : Matrix m m ℝ) ≤ c • A := Matrix.le_iff.mpr hpsd
      have hmono := minEigenvalue_mono_of_le
        (isHermitian_smul_real Matrix.isHermitian_one (c * hA.minEigenvalue))
        (isHermitian_smul_real hA c) hle
      rw [minEigenvalue_smul_one_eq] at hmono
      exact hmono

/-- Lower Loewner bound from `minEigenvalue`: for any symmetric real matrix $A$,
$\lambda_{\min}(A) I \preceq A$. -/
theorem minEigenvalue_smul_one_le {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    hA.minEigenvalue • (1 : Matrix m m ℝ) ≤ A := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.sub (isHermitian_smul_real Matrix.isHermitian_one hA.minEigenvalue), fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact hA.minEigenvalue_mul_dotProduct_le x

/-- Upper Loewner bound from `maxEigenvalue`: for any symmetric real matrix $A$,
$A \preceq \lambda_{\max}(A) I$. -/
theorem le_maxEigenvalue_smul_one {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    A ≤ hA.maxEigenvalue • (1 : Matrix m m ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_real Matrix.isHermitian_one hA.maxEigenvalue).sub hA, fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact hA.dotProduct_le_maxEigenvalue_mul x

/-- Characterization of Loewner lower bound by a scalar multiple of the identity via
`minEigenvalue`: $c I \preceq A \iff c \le \lambda_{\min}(A)$. -/
theorem smul_one_le_iff_le_minEigenvalue {A : Matrix m m ℝ} (hA : A.IsHermitian) (c : ℝ) :
    c • (1 : Matrix m m ℝ) ≤ A ↔ c ≤ hA.minEigenvalue := by
  constructor
  · intro hle
    have hpsd : (A - c • (1 : Matrix m m ℝ)).PosSemidef := Matrix.le_iff.mp hle
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℝ m := hA.eigenvectorBasis i
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      rw [← hsq, hA.eigenvectorBasis.norm_eq_one i, one_pow]
    have hq := hpsd.2 v.ofLp
    have hmul : A *ᵥ v.ofLp = hA.minEigenvalue • v.ofLp := by
      rw [hA.mulVec_eigenvectorBasis i, hi]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hmul, hv_dot, mul_one, sub_nonneg] at hq
    exact hq
  · intro hc
    have h1 : c • (1 : Matrix m m ℝ) ≤ hA.minEigenvalue • (1 : Matrix m m ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc)
    exact h1.trans (minEigenvalue_smul_one_le hA)

/-- **Lemma `\label{lem:F_monotone}`**: the minimum eigenvalue $\lambda_{\min}(\mathcal{F}_k)$ of
the Fisher information matrix is a nondecreasing real-valued sequence. -/
theorem minEigenvalue_fisherInfo_mono (φ : ℕ → m → ℝ) :
    Monotone (fun k ↦ (fisherInfo_isHermitian φ k).minEigenvalue) :=
  fun _ _ hkl ↦ minEigenvalue_mono_of_le (fisherInfo_isHermitian φ _)
    (fisherInfo_isHermitian φ _) (fisherInfo_mono φ hkl)

end FisherMonotonicity

/-! ### RLS Covariance, Information Form, and Exact Parameter Error Identity -/

section RLSCovariance

variable {m : Type*} [Fintype m]

private lemma posDef_quad_nonneg {A : Matrix m m ℝ} (hA : A.PosDef) (x : m → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) :=
  (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 x

/-- One-step Sherman–Morrison equivalence for RLS: if $P$ is positive definite, then
`rlsCovStep P φ = (P⁻¹ + vecMulVec φ φ)⁻¹`. -/
theorem rlsCovStep_eq_inv_add_vecMulVec [DecidableEq m] {P : Matrix m m ℝ} (hP : P.PosDef)
    (φ : m → ℝ) : rlsCovStep P φ = (P⁻¹ + Matrix.vecMulVec φ φ)⁻¹ := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hSM := hP.inv.inv_add_vecMulVec_self_star φ
  rw [Matrix.nonsing_inv_nonsing_inv P hdetP, star_trivial] at hSM
  exact hSM.symm

/-- One-step preservation of positive definiteness for the RLS covariance update. -/
theorem rlsCovStep_posDef {P : Matrix m m ℝ} (hP : P.PosDef) (φ : m → ℝ) :
    (rlsCovStep P φ).PosDef := by
  classical
  rw [rlsCovStep_eq_inv_add_vecMulVec hP φ]
  exact (hP.inv.add_posSemidef (posSemidef_vecMulVec_self φ)).inv

/-- One-step information-form update: $(P_{k+1})^{-1} = P_k^{-1} + \phi_k \phi_k^\top$. -/
theorem rlsCovStep_inv [DecidableEq m] {P : Matrix m m ℝ} (hP : P.PosDef) (φ : m → ℝ) :
    (rlsCovStep P φ)⁻¹ = P⁻¹ + Matrix.vecMulVec φ φ := by
  rw [rlsCovStep_eq_inv_add_vecMulVec hP φ]
  have hdet : IsUnit (P⁻¹ + Matrix.vecMulVec φ φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (hP.inv.add_posSemidef (posSemidef_vecMulVec_self φ)).isUnit
  exact Matrix.nonsing_inv_nonsing_inv _ hdet

/-- The RLS covariance matrix $P_k$ remains positive definite for every $k \in \mathbb{N}$. -/
theorem rlsCov_posDef {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) (k : ℕ) :
    (rlsCov P₀ φ k).PosDef := by
  induction k with
  | zero => exact hP₀
  | succ k ih => rw [rlsCov_succ]; exact rlsCovStep_posDef ih (φ k)

/-- **Information-form identity** (`\label{eq:P_F_relation}`): for positive definite $P_0$,
$P_k^{-1} = P_0^{-1} + \mathcal{F}_k$ for all $k \in \mathbb{N}$. -/
theorem rlsCov_inv_eq_add_fisherInfo [DecidableEq m] {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → m → ℝ) (k : ℕ) :
    (rlsCov P₀ φ k)⁻¹ = P₀⁻¹ + fisherInfo φ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsCov_succ, rlsCovStep_inv (rlsCov_posDef hP₀ φ k) (φ k), ih, fisherInfo_succ, add_assoc]

/-- Direct closed form $P_k = (P_0^{-1} + \mathcal{F}_k)^{-1}$ for positive definite $P_0$. -/
theorem rlsCov_eq_inv_add_fisherInfo [DecidableEq m] {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → m → ℝ) (k : ℕ) :
    rlsCov P₀ φ k = (P₀⁻¹ + fisherInfo φ k)⁻¹ := by
  have hdet : IsUnit (rlsCov P₀ φ k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (rlsCov_posDef hP₀ φ k).isUnit
  rw [← rlsCov_inv_eq_add_fisherInfo hP₀ φ k, Matrix.nonsing_inv_nonsing_inv _ hdet]

/-- Push-through gain identity:
$P_{k+1} \phi_k = (1 + \phi_k^\top P_k \phi_k)^{-1} (P_k \phi_k)$. -/
theorem rlsCovStep_mulVec_eq {P : Matrix m m ℝ} (hP : P.PosDef) (φ : m → ℝ) :
    rlsCovStep P φ *ᵥ φ = (1 + φ ⬝ᵥ (P *ᵥ φ))⁻¹ • (P *ᵥ φ) := by
  have hden : 0 < 1 + φ ⬝ᵥ (P *ᵥ φ) := by
    have hnn := posDef_quad_nonneg hP φ
    linarith
  have hmul : (φ ᵥ* P) ⬝ᵥ φ = φ ⬝ᵥ (P *ᵥ φ) := by rw [Matrix.dotProduct_mulVec]
  rw [rlsCovStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hmul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
  field_simp [hden.ne']
  ring

/-- One-step error propagation identity for noiseless regression $y_k = \phi_k^\top \theta$:
$P_{k+1}^{-1} (\hat\theta_{k+1} - \theta) = P_k^{-1} (\hat\theta_k - \theta)$. -/
theorem rlsCov_inv_mulVec_estimate_sub_succ [DecidableEq m] {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (θ₀ θ : m → ℝ) (φ : ℕ → m → ℝ) (k : ℕ) :
    (rlsCov P₀ φ (k + 1))⁻¹ *ᵥ
        (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) (k + 1) - θ) =
      (rlsCov P₀ φ k)⁻¹ *ᵥ (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ) := by
  set P := rlsCov P₀ φ k
  set e := rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ
  have hP : P.PosDef := rlsCov_posDef hP₀ φ k
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hden : 0 < 1 + φ k ⬝ᵥ (P *ᵥ φ k) := by
    have hnn := posDef_quad_nonneg hP (φ k)
    linarith
  have hPinv : (rlsCov P₀ φ (k + 1))⁻¹ = P⁻¹ + Matrix.vecMulVec (φ k) (φ k) := by
    rw [rlsCov_succ, rlsCovStep_inv hP (φ k)]
  have herr : φ k ⬝ᵥ θ - φ k ⬝ᵥ rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k = -(φ k ⬝ᵥ e) := by
    simp only [e, dotProduct_sub]; ring
  have he_succ : rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) (k + 1) - θ =
      e - ((1 + φ k ⬝ᵥ (P *ᵥ φ k))⁻¹ * (φ k ⬝ᵥ e)) • (P *ᵥ φ k) := by
    rw [rlsEstimate_succ, herr]
    ext i
    simp only [e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hPinv, he_succ, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdetP, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
  field_simp [hden.ne']
  ring

/-- **Exact RLS parameter error formula** (Appendix `\label{proof:self_regulating}`):
for noiseless regression $y_k = \phi_k^\top \theta$ and positive definite $P_0$,
$\hat\theta_k - \theta = P_k P_0^{-1} (\hat\theta_0 - \theta)$ for all $k \in \mathbb{N}$. -/
theorem rlsEstimate_sub_eq [DecidableEq m] {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (θ₀ θ : m → ℝ) (φ : ℕ → m → ℝ) (k : ℕ) :
    rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ =
      (rlsCov P₀ φ k * P₀⁻¹) *ᵥ (θ₀ - θ) := by
  have hinv : (rlsCov P₀ φ k)⁻¹ *ᵥ (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ) =
      P₀⁻¹ *ᵥ (θ₀ - θ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [rlsCov_inv_mulVec_estimate_sub_succ hP₀ θ₀ θ φ k, ih]
  have hPk := rlsCov_posDef hP₀ φ k
  have hdetPk : IsUnit (rlsCov P₀ φ k).det := (Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit
  calc rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ
      = (rlsCov P₀ φ k * (rlsCov P₀ φ k)⁻¹) *ᵥ
          (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ) := by
        rw [Matrix.mul_nonsing_inv _ hdetPk, Matrix.one_mulVec]
    _ = rlsCov P₀ φ k *ᵥ ((rlsCov P₀ φ k)⁻¹ *ᵥ
          (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ)) := by
        rw [Matrix.mulVec_mulVec]
    _ = rlsCov P₀ φ k *ᵥ (P₀⁻¹ *ᵥ (θ₀ - θ)) := by rw [hinv]
    _ = (rlsCov P₀ φ k * P₀⁻¹) *ᵥ (θ₀ - θ) := by rw [Matrix.mulVec_mulVec]

end RLSCovariance

/-! ### Monotonicity and Spectral Bounds for $p_k = \lambda_{\max}(P_k)$ -/

section CovarianceMeasure

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

/-- The online covariance measure $p_k = \lambda_{\max}(P_k)$ for a positive-definite RLS
covariance sequence. -/
noncomputable def rlsCovMaxEig {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) (k : ℕ) : ℝ :=
  (rlsCov_posDef hP₀ φ k).isHermitian.maxEigenvalue

/-- Definitional expansion of `Papers.«arxiv-2610.12353».rlsCovMaxEig`. -/
theorem rlsCovMaxEig_def {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) (k : ℕ) :
    rlsCovMaxEig hP₀ φ k = (rlsCov_posDef hP₀ φ k).isHermitian.maxEigenvalue := rfl

/-- Exact reciprocal relation $p_k = (\lambda_{\min}(P_k^{-1}))^{-1}$. -/
theorem rlsCovMaxEig_eq_inv_minEigenvalue_inv {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → m → ℝ) (k : ℕ) :
    rlsCovMaxEig hP₀ φ k = ((rlsCov_posDef hP₀ φ k).inv.isHermitian.minEigenvalue)⁻¹ := by
  rw [rlsCovMaxEig_def]
  have hdet : IsUnit (rlsCov P₀ φ k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (rlsCov_posDef hP₀ φ k).isUnit
  have h1 := (rlsCov_posDef hP₀ φ k).inv.maxEigenvalue_inv
  rw [isHermitian_maxEigenvalue_congr (Matrix.nonsing_inv_nonsing_inv _ hdet)
    (rlsCov_posDef hP₀ φ k).inv.inv.isHermitian (rlsCov_posDef hP₀ φ k).isHermitian] at h1
  exact h1

/-- Positivity of the covariance measure: $p_k > 0$ for every $k \in \mathbb{N}$. -/
theorem rlsCovMaxEig_pos {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) (k : ℕ) :
    0 < rlsCovMaxEig hP₀ φ k := by
  rw [rlsCovMaxEig_eq_inv_minEigenvalue_inv]
  exact inv_pos.mpr (rlsCov_posDef hP₀ φ k).inv.minEigenvalue_pos

/-- Monotonicity of $p_k = \lambda_{\max}(P_k)$: the covariance measure is nonincreasing on every
sample path. -/
theorem rlsCovMaxEig_antitone {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) :
    Antitone (rlsCovMaxEig hP₀ φ) := by
  intro k l hkl
  rw [rlsCovMaxEig_eq_inv_minEigenvalue_inv, rlsCovMaxEig_eq_inv_minEigenvalue_inv]
  have hle_inv : (rlsCov P₀ φ k)⁻¹ ≤ (rlsCov P₀ φ l)⁻¹ := by
    rw [rlsCov_inv_eq_add_fisherInfo hP₀ φ k, rlsCov_inv_eq_add_fisherInfo hP₀ φ l,
      Matrix.le_iff, add_sub_add_left_eq_sub]
    exact Matrix.le_iff.mp (fisherInfo_mono φ hkl)
  exact inv_anti₀ (rlsCov_posDef hP₀ φ k).inv.minEigenvalue_pos
    (minEigenvalue_mono_of_le (rlsCov_posDef hP₀ φ k).inv.isHermitian
      (rlsCov_posDef hP₀ φ l).inv.isHermitian hle_inv)

/-- Pathwise convergence of $p_k = \lambda_{\max}(P_k)$ to a nonnegative limit $p_\infty \ge 0$. -/
theorem exists_tendsto_rlsCovMaxEig {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) :
    ∃ pInf : ℝ, 0 ≤ pInf ∧ Tendsto (rlsCovMaxEig hP₀ φ) atTop (𝓝 pInf) := by
  have hbdd : BddBelow (Set.range (rlsCovMaxEig hP₀ φ)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (rlsCovMaxEig_pos hP₀ φ k).le⟩
  refine ⟨⨅ k, rlsCovMaxEig hP₀ φ k, ?_, tendsto_atTop_ciInf (rlsCovMaxEig_antitone hP₀ φ) hbdd⟩
  exact le_ciInf fun k ↦ (rlsCovMaxEig_pos hP₀ φ k).le

/-- Spectral upper bound $p_k \le (\lambda_{\min}(P_0^{-1}) + \lambda_{\min}(\mathcal{F}_k))^{-1}$.
-/
theorem rlsCovMaxEig_le_inv_add_minEigenvalue {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → m → ℝ) (k : ℕ) :
    rlsCovMaxEig hP₀ φ k ≤
      (hP₀.inv.isHermitian.minEigenvalue + (fisherInfo_isHermitian φ k).minEigenvalue)⁻¹ := by
  rw [rlsCovMaxEig_eq_inv_minEigenvalue_inv]
  have hpos : 0 < hP₀.inv.isHermitian.minEigenvalue +
      (fisherInfo_isHermitian φ k).minEigenvalue := by
    have h1 := hP₀.inv.minEigenvalue_pos
    have h2 := (fisherInfo_isHermitian φ k).posSemidef_iff_minEigenvalue_nonneg.mp
      (fisherInfo_posSemidef φ k)
    linarith
  refine inv_anti₀ hpos ?_
  have hsum := hP₀.inv.isHermitian.le_minEigenvalue_add (fisherInfo_isHermitian φ k)
  rw [(hP₀.inv.isHermitian.add (fisherInfo_isHermitian φ k)).minEigenvalue_congr
    (rlsCov_inv_eq_add_fisherInfo hP₀ φ k).symm (rlsCov_posDef hP₀ φ k).inv.isHermitian] at hsum
  exact hsum

/-- Lower bound $\lambda_{\min}(\mathcal{F}_k) \ge p_k^{-1} - \lambda_{\max}(P_0^{-1})$. -/
theorem minEigenvalue_fisherInfo_ge_inv_sub {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → m → ℝ) (k : ℕ) :
    (rlsCovMaxEig hP₀ φ k)⁻¹ - hP₀.inv.isHermitian.maxEigenvalue ≤
      (fisherInfo_isHermitian φ k).minEigenvalue := by
  rw [rlsCovMaxEig_eq_inv_minEigenvalue_inv, inv_inv]
  have hP0_inv_le : P₀⁻¹ ≤ hP₀.inv.isHermitian.maxEigenvalue • (1 : Matrix m m ℝ) :=
    le_maxEigenvalue_smul_one hP₀.inv.isHermitian
  have hle : (rlsCov P₀ φ k)⁻¹ ≤ hP₀.inv.isHermitian.maxEigenvalue • (1 : Matrix m m ℝ) +
      fisherInfo φ k := by
    rw [rlsCov_inv_eq_add_fisherInfo hP₀ φ k, Matrix.le_iff]
    simpa only [add_sub_add_right_eq_sub] using Matrix.le_iff.mp hP0_inv_le
  let hS : (hP₀.inv.isHermitian.maxEigenvalue • (1 : Matrix m m ℝ)).IsHermitian :=
    isHermitian_smul_real Matrix.isHermitian_one hP₀.inv.isHermitian.maxEigenvalue
  have hmono := minEigenvalue_mono_of_le (rlsCov_posDef hP₀ φ k).inv.isHermitian
    (hS.add (fisherInfo_isHermitian φ k)) hle
  have hshift :
      (hS.add (fisherInfo_isHermitian φ k)).minEigenvalue =
        hP₀.inv.isHermitian.maxEigenvalue + (fisherInfo_isHermitian φ k).minEigenvalue := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := (fisherInfo_isHermitian φ k).isLeast_range_eigenvalues_minEigenvalue.1
      let v := (fisherInfo_isHermitian φ k).eigenvectorBasis i
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        rw [← hsq, (fisherInfo_isHermitian φ k).eigenvectorBasis.norm_eq_one i, one_pow]
      have hq := (hS.add (fisherInfo_isHermitian φ k)).minEigenvalue_mul_dotProduct_le v.ofLp
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        (fisherInfo_isHermitian φ k).mulVec_eigenvectorBasis i, dotProduct_add,
        dotProduct_smul, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        mul_one, hi] at hq
      exact hq
    · have h1 := hS.le_minEigenvalue_add (fisherInfo_isHermitian φ k)
      have h2 : hS.minEigenvalue = hP₀.inv.isHermitian.maxEigenvalue :=
        minEigenvalue_smul_one_eq hP₀.inv.isHermitian.maxEigenvalue
      linarith
  linarith

/-- Euclidean norm bound on RLS parameter error:
$\|\hat\theta_k - \theta\|_2 \le p_k \|P_0^{-1}\|_2 \|\hat\theta_0 - \theta\|_2$. -/
theorem norm_rlsEstimate_sub_le {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (θ₀ θ : m → ℝ) (φ : ℕ → m → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ)‖ ≤
      rlsCovMaxEig hP₀ φ k * hP₀.inv.isHermitian.maxEigenvalue *
        ‖WithLp.toLp 2 (θ₀ - θ)‖ := by
  open Matrix.Norms.L2Operator in
  have herr := rlsEstimate_sub_eq hP₀ θ₀ θ φ k
  have hP := rlsCov_posDef hP₀ φ k
  have h1 : ‖WithLp.toLp 2 (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ)‖ =
      ‖(rlsCov P₀ φ k * P₀⁻¹).toEuclideanLin (WithLp.toLp 2 (θ₀ - θ))‖ := by
    rw [herr]; rfl
  rw [h1]
  have hclm := (Matrix.toEuclideanCLM (𝕜 := ℝ) (rlsCov P₀ φ k * P₀⁻¹)).le_opNorm
    (WithLp.toLp 2 (θ₀ - θ))
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hclm
  have hmul : ‖rlsCov P₀ φ k * P₀⁻¹‖ ≤ ‖rlsCov P₀ φ k‖ * ‖P₀⁻¹‖ := norm_mul_le _ _
  rw [hP.posSemidef.l2_opNorm_eq_maxEigenvalue,
    hP₀.inv.posSemidef.l2_opNorm_eq_maxEigenvalue] at hmul
  exact hclm.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))

/-- If the RLS covariance measure satisfies $p_k \to 0$, then the parameter estimate converges
to the true parameter: $\hat\theta_k \to \theta$. -/
theorem tendsto_rlsEstimate_of_tendsto_rlsCovMaxEig_zero {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef)
    (θ₀ θ : m → ℝ) (φ : ℕ → m → ℝ)
    (hp : Tendsto (rlsCovMaxEig hP₀ φ) atTop (𝓝 0)) :
    Tendsto (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ)) atTop (𝓝 θ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htoLp : Tendsto (fun k ↦ ‖WithLp.toLp 2 (rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k - θ)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) (norm_rlsEstimate_sub_le hP₀ θ₀ θ φ) ?_
    simpa only [zero_mul] using
      (hp.mul_const hP₀.inv.isHermitian.maxEigenvalue).mul_const ‖WithLp.toLp 2 (θ₀ - θ)‖
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) htoLp
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  have hi := PiLp.norm_apply_le (WithLp.toLp 2 (rlsEstimate P₀ θ₀ φ (fun j ↦ φ j ⬝ᵥ θ) k - θ)) i
  simpa using hi

/-- **Equation `\label{eq:prediction_not_parameter_convergence}` witness**: vanishing one-step
prediction error $z_k \to 0$ does not imply parameter convergence $\hat\theta_k \to \theta$ when
the regressor lacks excitation in some direction. -/
theorem predictionError_zero_not_implies_param_convergence :
    ∃ (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ θ : Fin 2 → ℝ) (φ : ℕ → Fin 2 → ℝ),
      P₀.PosDef ∧
      Tendsto (predictionError (fun k ↦ φ k ⬝ᵥ θ) φ
        (rlsEstimate P₀ θ₀ φ (fun k ↦ φ k ⬝ᵥ θ))) atTop (𝓝 0) ∧
      ¬ Tendsto (rlsEstimate P₀ θ₀ φ (fun k ↦ φ k ⬝ᵥ θ)) atTop (𝓝 θ) := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let θ₀ : Fin 2 → ℝ := 0
  let θ : Fin 2 → ℝ := ![0, 1]
  let φ : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  have hP₀ : P₀.PosDef := Matrix.PosDef.one
  have hy : ∀ k, φ k ⬝ᵥ θ = 0 := fun _ ↦ by simp [φ, θ, dotProduct, Fin.sum_univ_two]
  have hθHat : ∀ k, rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rlsEstimate_succ, ih, hy k]
      simp
  refine ⟨P₀, θ₀, θ, φ, hP₀, ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [predictionError_def, hy k, hθHat k]
    simp
  · intro hconv
    have h1 := tendsto_pi_nhds.mp hconv 1
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (θ 1)) :=
      h1.congr fun k ↦ by change rlsEstimate P₀ θ₀ φ (fun i ↦ φ i ⬝ᵥ θ) k 1 = 0; rw [hθHat k]; rfl
    have h01 : (0 : ℝ) = θ 1 := tendsto_nhds_unique tendsto_const_nhds h0
    simp [θ] at h01

end CovarianceMeasure

end Papers.arxiv_2610_12353
