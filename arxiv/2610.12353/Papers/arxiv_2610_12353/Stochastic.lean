module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Parham Oveissi and Ankit Goel, "Asymptotically Vanishing Excitation Without Loss of Parameter
Convergence", arXiv:2610.12353 (v1), https://arxiv.org/abs/2610.12353. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_12353.LTI
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Excitation, Persistent Excitation in Expectation, and Information Bounds

This module formalizes Section II.C (Propositions `\label{prop:whitenoise_rank}` and
`\label{prop:constant_sigma}`) and Proposition `\label{prop:information_bound}` of
Oveissi and Goel, *Asymptotically Vanishing Excitation Without Loss of Parameter Convergence*
(`arXiv:2610.12353`), using genuine measure-theoretic random processes, filtrations,
conditional expectations, and SISO LTI plant regressors:

1. `Papers.«arxiv-2610.12353».IsPersistentlyExcitingInExpectation`: persistent excitation in
   expectation $\mathbb{E}[\sum_{i=k}^{k+N-1} \phi_i \phi_i^\top] \succeq \alpha I$.
2. `Papers.«arxiv-2610.12353».isPersistentlyExcitingInExpectation_of_steadyState_cov`:
   **Proposition `\label{prop:whitenoise_rank}`** — if the steady-state regressor covariance
   $R_\phi = \mathbb{E}[\phi_k \phi_k^\top] \succ 0$, then $\{\phi_k\}$ is persistently
   exciting in expectation.
3. `Papers.«arxiv-2610.12353».constant_sigma_pe_and_decay`:
   **Proposition `\label{prop:constant_sigma}`** — under plant input
   $u_k = \bar u_k + \sigma w_k$ ($\sigma > 0$), (a)
   $\mathbb{E}[\phi_k \phi_k^\top] \succeq \sigma^2 R_w$ and $\{\phi_k\}$ is persistently
   exciting in expectation; (b) $\mathbb{E}[\mathcal{F}_k^w] = k \sigma^2 R_w$ and
   $\lambda_{\max}(\bar P_k) \le (\lambda_{\min}(P_0^{-1}) + k \sigma^2
   \lambda_{\min}(R_w))^{-1} = \mathcal{O}((k \sigma^2)^{-1})$.
4. `Papers.«arxiv-2610.12353».selfRegulatingSigma`: the self-regulating excitation law
   $\sigma_k = \sigma_0 (p_k / p_0)^\beta$ with $0 < \beta < 1$, $\sigma_0 > 0$,
   $p_k = \lambda_{\max}(P_k)$.
5. `Papers.«arxiv-2610.12353».SISOPlant.selfRegulating_info_bound`:
   **Proposition `\label{prop:information_bound}`** — for an asymptotically stable minimal
   $n$th-order SISO LTI plant driven by $u_k = \bar u_k + \sigma_k w_k$ with bounded nominal
   input $\bar u_k$ and bounded independent zero-mean unit-variance noise $w_k$, the regressor
   norm is uniformly bounded ($\|\phi_k\|_2^2 \le B$) and the conditional Fisher information
   increment over $N = 2n + 1$ steps satisfies
   $$\mathbb{E}[\mathcal{F}_{k+2n+1} - \mathcal{F}_k \mid \mathcal{H}_{k-1}] \succeq
   c\,\sigma_{k-1}^2 I_{2n}$$
   almost surely for all $k \ge 1$.

## Source correspondence

Corresponds to `2026_09_13_main.tex`:
* Section II.C, Proposition `\label{prop:whitenoise_rank}`,
  Appendix `\label{proof:whitenoise_rank}`.
* Equation `\label{eq:nominal_plus_white_noise}`, Proposition `\label{prop:constant_sigma}`,
  Appendix `\label{proof:constant_sigma}`.
* Equation `\label{eq:self_regulating_sigma}`, Proposition `\label{prop:information_bound}`,
  Appendix `\label{proof:information_bound}` (see `README.md#formalization-notes` for the
  minimality hypothesis invoked in Appendix `\label{proof:information_bound}`).
-/

@[expose] public section

namespace Papers.arxiv_2610_12353

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped MatrixOrder

private lemma isHermitian_smul_real {n : Type*} {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-! ### Expected Outer-Product Matrices and Persistent Excitation in Expectation -/

section ExpectedCov

variable {Ω m : Type*} {mΩ : MeasurableSpace Ω}

/-- Entrywise expectation $\mathbb{E}[A(\omega)]_{ij} = \int_\Omega A(\omega)_{ij}\,d\mathbb{P}$
of a random matrix $A : \Omega \to M_m(\mathbb{R})$. -/
noncomputable def expectedMatrix (μ : Measure Ω) (A : Ω → Matrix m m ℝ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ ∫ ω, A ω i j ∂μ

/-- Entrywise evaluation of `expectedMatrix`. -/
@[simp, grind =]
theorem expectedMatrix_apply (μ : Measure Ω) (A : Ω → Matrix m m ℝ) (i j : m) :
    expectedMatrix μ A i j = ∫ ω, A ω i j ∂μ := rfl

/-- Entrywise conditional expectation $\mathbb{E}[A \mid \mathcal{G}]_{ij} =
\mathbb{E}[A_{ij} \mid \mathcal{G}]$. -/
noncomputable def condExpMatrix (μ : Measure Ω) (mG : MeasurableSpace Ω)
    (A : Ω → Matrix m m ℝ) (ω : Ω) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ μ[fun ω' ↦ A ω' i j | mG] ω

/-- Entrywise evaluation of `condExpMatrix`. -/
@[simp, grind =]
theorem condExpMatrix_apply (μ : Measure Ω) (mG : MeasurableSpace Ω)
    (A : Ω → Matrix m m ℝ) (ω : Ω) (i j : m) :
    condExpMatrix μ mG A ω i j = μ[fun ω' ↦ A ω' i j | mG] ω := rfl

/-- A random regressor process $\phi : \mathbb{N} \to \Omega \to \mathbb{R}^m$ is *persistently
exciting in expectation* if there exist an integer $N > 0$ and a scalar $\alpha > 0$ such that
for all $k \in \mathbb{N}$,
$$\mathbb{E}\left[\sum_{i=k}^{k+N-1} \phi_i \phi_i^\top\right] \succeq \alpha I.$$ -/
def IsPersistentlyExcitingInExpectation [DecidableEq m] (μ : Measure Ω)
    (φ : ℕ → Ω → m → ℝ) : Prop :=
  ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧
    ∀ k : ℕ, α • (1 : Matrix m m ℝ) ≤
      expectedMatrix μ (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω))

/-- Definitional expansion of `IsPersistentlyExcitingInExpectation`. -/
theorem isPersistentlyExcitingInExpectation_def [DecidableEq m] (μ : Measure Ω)
    (φ : ℕ → Ω → m → ℝ) :
    IsPersistentlyExcitingInExpectation μ φ =
      ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧
        ∀ k : ℕ, α • (1 : Matrix m m ℝ) ≤
          expectedMatrix μ
            (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω)) := rfl

/-- Characterization of `IsPersistentlyExcitingInExpectation`. -/
@[simp, grind =]
theorem isPersistentlyExcitingInExpectation_iff [DecidableEq m] (μ : Measure Ω)
    (φ : ℕ → Ω → m → ℝ) :
    IsPersistentlyExcitingInExpectation μ φ ↔
      ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧
        ∀ k : ℕ, α • (1 : Matrix m m ℝ) ≤
          expectedMatrix μ
            (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω)) := Iff.rfl

private lemma expectedMatrix_sum {ι : Type*} (μ : Measure Ω) (s : Finset ι)
    (A : ι → Ω → Matrix m m ℝ)
    (hInt : ∀ k ∈ s, ∀ i j, Integrable (fun ω ↦ A k ω i j) μ) :
    expectedMatrix μ (fun ω ↦ ∑ k ∈ s, A k ω) = ∑ k ∈ s, expectedMatrix μ (A k) := by
  ext i j
  simp only [expectedMatrix, Matrix.of_apply, Matrix.sum_apply]
  exact integral_finsetSum s fun k hk ↦ hInt k hk i j

private lemma expectedMatrix_smul (μ : Measure Ω) (c : ℝ) (A : Ω → Matrix m m ℝ) :
    expectedMatrix μ (fun ω ↦ c • A ω) = c • expectedMatrix μ A := by
  ext i j
  simp only [expectedMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

end ExpectedCov

/-! ### White-Noise Persistent Excitation (Proposition `\label{prop:whitenoise_rank}`) -/

section WhiteNoisePE

variable {Ω m : Type*} {mΩ : MeasurableSpace Ω} [Fintype m] [DecidableEq m] [Nonempty m]

/-- **Proposition `\label{prop:whitenoise_rank}`**: if a random regressor sequence
$\{\phi_k\}$ has positive-definite steady-state covariance $R_\phi = \mathbb{E}[\phi_k \phi_k^\top]
\succ 0$ independent of $k$, then $\{\phi_k\}$ is persistently exciting in expectation:
$$\mathbb{E}\left[\sum_{i=k}^{k+N-1} \phi_i \phi_i^\top\right] \succeq N \lambda_{\min}(R_\phi) I.$$
-/
theorem isPersistentlyExcitingInExpectation_of_steadyState_cov (μ : Measure Ω)
    (φ : ℕ → Ω → m → ℝ) (Rφ : Matrix m m ℝ) (hRφ : Rφ.PosDef)
    (hInt : ∀ k i j, Integrable (fun ω ↦ φ k ω i * φ k ω j) μ)
    (hCov : ∀ k, expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (φ k ω) (φ k ω)) = Rφ) :
    ∀ N : ℕ, 0 < N →
      (∀ k : ℕ, ((N : ℝ) * hRφ.isHermitian.minEigenvalue) • (1 : Matrix m m ℝ) ≤
        expectedMatrix μ
          (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω))) ∧
      IsPersistentlyExcitingInExpectation μ φ := by
  intro N hN
  have hbound : ∀ k : ℕ,
      ((N : ℝ) * hRφ.isHermitian.minEigenvalue) • (1 : Matrix m m ℝ) ≤
        expectedMatrix μ
          (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω)) := by
    intro k
    have hsum : expectedMatrix μ
        (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω)) =
        (N : ℝ) • Rφ := by
      rw [expectedMatrix_sum μ (Finset.Ico k (k + N))
        (fun i ω ↦ Matrix.vecMulVec (φ i ω) (φ i ω)) (fun i _ p q ↦ hInt i p q)]
      simp_rw [hCov, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left]
      exact (Nat.cast_smul_eq_nsmul ℝ N Rφ).symm
    rw [hsum]
    have hlow : hRφ.isHermitian.minEigenvalue • (1 : Matrix m m ℝ) ≤ Rφ :=
      minEigenvalue_smul_one_le hRφ.isHermitian
    rw [Matrix.le_iff] at hlow ⊢
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    simpa only [smul_sub, smul_smul] using hlow.smul hN_nn
  refine ⟨hbound, ⟨N, (N : ℝ) * hRφ.isHermitian.minEigenvalue, hN,
    mul_pos (Nat.cast_pos.mpr hN) hRφ.minEigenvalue_pos, hbound⟩⟩

end WhiteNoisePE

/-! ### Constant-Amplitude White-Noise Excitation (Proposition `\label{prop:constant_sigma}`) -/

section ConstantSigma

variable {Ω m : Type*} {mΩ : MeasurableSpace Ω} [Fintype m] [DecidableEq m] [Nonempty m]

/-- **Proposition `\label{prop:constant_sigma}`**: for an additive excitation model
$\phi_k(\omega) = \bar\phi_k + \sigma \phi_k^w(\omega)$ where $\bar\phi_k$ is deterministic,
$\sigma > 0$ is constant, $\mathbb{E}[\phi_k^w] = 0$, and
$R_w = \mathbb{E}[\phi_k^w (\phi_k^w)^\top] \succ 0$:
(a) $\mathbb{E}[\phi_k \phi_k^\top] \succeq \sigma^2 R_w$ for all $k$, and for every $N > 0$,
$\mathbb{E}[\sum_{i=k}^{k+N-1} \phi_i \phi_i^\top] \succeq N \sigma^2 \lambda_{\min}(R_w) I$,
so $\{\phi_k\}$ is persistently exciting in expectation;
(b) with $\mathcal{F}_k^w = \sum_{i=0}^{k-1} \sigma^2 \phi_i^w (\phi_i^w)^\top$ and
$\bar P_k = (P_0^{-1} + \mathbb{E}[\mathcal{F}_k^w])^{-1}$, we have
$\mathbb{E}[\mathcal{F}_k^w] = (k \sigma^2) R_w$,
$$\lambda_{\max}(\bar P_k) \le \frac{1}{\lambda_{\min}(P_0^{-1}) +
k \sigma^2 \lambda_{\min}(R_w)},$$
and $\lambda_{\max}(\bar P_k) = \mathcal{O}((k \sigma^2)^{-1})$ (`\label{eq:P_decay_rate}`). -/
theorem constant_sigma_pe_and_decay (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φBar : ℕ → m → ℝ) (φw : ℕ → Ω → m → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (Rw : Matrix m m ℝ) (hRw : Rw.PosDef)
    (hInt1 : ∀ k i, Integrable (fun ω ↦ φw k ω i) μ)
    (hInt2 : ∀ k i j, Integrable (fun ω ↦ φw k ω i * φw k ω j) μ)
    (hMean : ∀ k i, ∫ ω, φw k ω i ∂μ = 0)
    (hCov : ∀ k, expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (φw k ω) (φw k ω)) = Rw)
    (P₀ : Matrix m m ℝ) (hP₀ : P₀.PosDef) :
    let φ : ℕ → Ω → m → ℝ := fun k ω ↦ φBar k + σ • φw k ω
    let Fw : ℕ → Ω → Matrix m m ℝ :=
      fun k ω ↦ ∑ i ∈ Finset.range k, (σ ^ 2) • Matrix.vecMulVec (φw i ω) (φw i ω)
    let PBar : ℕ → Matrix m m ℝ := fun k ↦ (P₀⁻¹ + expectedMatrix μ (Fw k))⁻¹
    (∀ k, (σ ^ 2) • Rw ≤ expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (φ k ω) (φ k ω))) ∧
    (∀ (N : ℕ), 0 < N → ∀ k,
      ((N : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue) • (1 : Matrix m m ℝ) ≤
        expectedMatrix μ
          (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω))) ∧
    IsPersistentlyExcitingInExpectation μ φ ∧
    (∀ k, expectedMatrix μ (Fw k) = (k : ℝ) • ((σ ^ 2) • Rw)) ∧
    (∃ hPBar : ∀ k, (PBar k).PosDef,
      (∀ k, (hPBar k).isHermitian.maxEigenvalue ≤
        (hP₀.inv.isHermitian.minEigenvalue +
          (k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue)⁻¹) ∧
      (fun k : ℕ ↦ (hPBar k).isHermitian.maxEigenvalue) =O[atTop]
        (fun k : ℕ ↦ ((k : ℝ) * σ ^ 2)⁻¹)) := by
  intro φ Fw PBar
  have hIntφ : ∀ k i j, Integrable (fun ω ↦ φ k ω i * φ k ω j) μ := by
    intro k i j
    have hfun : (fun ω ↦ φ k ω i * φ k ω j) =
        fun ω ↦ φBar k i * φBar k j + (σ * φBar k i) * φw k ω j +
          (σ * φBar k j) * φw k ω i + (σ ^ 2) * (φw k ω i * φw k ω j) := by
      ext ω
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact (((integrable_const _).add ((hInt1 k j).const_mul _)).add
      ((hInt1 k i).const_mul _)).add ((hInt2 k i j).const_mul _)
  have hCovφ : ∀ k, expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (φ k ω) (φ k ω)) =
      Matrix.vecMulVec (φBar k) (φBar k) + (σ ^ 2) • Rw := by
    intro k
    ext i j
    simp only [expectedMatrix, Matrix.of_apply, Matrix.vecMulVec, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← hCov k]
    simp only [expectedMatrix, Matrix.of_apply, Matrix.vecMulVec]
    have hi1 : Integrable (fun _ : Ω ↦ φBar k i * φBar k j) μ := integrable_const _
    have hi2 : Integrable (fun ω ↦ (σ * φBar k i) * φw k ω j) μ := (hInt1 k j).const_mul _
    have hi3 : Integrable (fun ω ↦ (σ * φBar k j) * φw k ω i) μ := (hInt1 k i).const_mul _
    have hi4 : Integrable (fun ω ↦ σ ^ 2 * (φw k ω i * φw k ω j)) μ := (hInt2 k i j).const_mul _
    have hcongr : ∫ ω, φ k ω i * φ k ω j ∂μ =
        ∫ ω, ((φBar k i * φBar k j + (σ * φBar k i) * φw k ω j) +
          (σ * φBar k j) * φw k ω i) + σ ^ 2 * (φw k ω i * φw k ω j) ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    have ha1 := integral_add ((hi1.add hi2).add hi3) hi4
    have ha2 := integral_add (hi1.add hi2) hi3
    have ha3 := integral_add hi1 hi2
    simp only [Pi.add_apply] at ha1 ha2 ha3
    rw [hcongr, ha1, ha2, ha3, integral_const, integral_const_mul, integral_const_mul,
      integral_const_mul, hMean k j, hMean k i]
    simp only [probReal_univ, one_smul, mul_zero, add_zero]
  have hpart_a1 : ∀ k, (σ ^ 2) • Rw ≤
      expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (φ k ω) (φ k ω)) := by
    intro k
    rw [hCovφ k, Matrix.le_iff, add_sub_cancel_right]
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (φBar k)
  have hpart_a2 : ∀ (N : ℕ), 0 < N → ∀ k,
      ((N : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue) • (1 : Matrix m m ℝ) ≤
        expectedMatrix μ
          (fun ω ↦ ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω) (φ i ω)) := by
    intro N _ k
    rw [expectedMatrix_sum μ (Finset.Ico k (k + N))
      (fun i ω ↦ Matrix.vecMulVec (φ i ω) (φ i ω)) (fun i _ p q ↦ hIntφ i p q)]
    have hsum_ge : ∑ _i ∈ Finset.Ico k (k + N), (σ ^ 2) • Rw ≤
        ∑ i ∈ Finset.Ico k (k + N),
          expectedMatrix μ (fun ω ↦ Matrix.vecMulVec (φ i ω) (φ i ω)) :=
      Finset.sum_le_sum fun i _ ↦ hpart_a1 i
    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
      ← Nat.cast_smul_eq_nsmul ℝ N] at hsum_ge
    have hlow : hRw.isHermitian.minEigenvalue • (1 : Matrix m m ℝ) ≤ Rw :=
      minEigenvalue_smul_one_le hRw.isHermitian
    have hlow_scaled : ((N : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue) • (1 : Matrix m m ℝ) ≤
        (N : ℝ) • ((σ ^ 2) • Rw) := by
      rw [Matrix.le_iff] at hlow ⊢
      have hc : 0 ≤ (N : ℝ) * σ ^ 2 := by positivity
      simpa only [smul_sub, smul_smul, mul_assoc] using hlow.smul hc
    exact hlow_scaled.trans hsum_ge
  have hPE : IsPersistentlyExcitingInExpectation μ φ :=
    ⟨1, ((1 : ℕ) : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue, one_pos,
      mul_pos (mul_pos (Nat.cast_pos.mpr one_pos) (sq_pos_of_pos hσ)) hRw.minEigenvalue_pos,
      hpart_a2 1 one_pos⟩
  have hFw_exp : ∀ k, expectedMatrix μ (Fw k) = (k : ℝ) • ((σ ^ 2) • Rw) := by
    intro k
    dsimp only [Fw]
    rw [expectedMatrix_sum μ (Finset.range k)
      (fun i ω ↦ (σ ^ 2) • Matrix.vecMulVec (φw i ω) (φw i ω))
      (fun i _ p q ↦ (hInt2 i p q).const_mul (σ ^ 2))]
    have hterm : ∀ i, expectedMatrix μ (fun ω ↦ (σ ^ 2) • Matrix.vecMulVec (φw i ω) (φw i ω)) =
        (σ ^ 2) • Rw := fun i ↦ by
      rw [expectedMatrix_smul, hCov i]
    simp_rw [hterm, Finset.sum_const, Finset.card_range]
    exact (Nat.cast_smul_eq_nsmul ℝ k ((σ ^ 2) • Rw)).symm
  have hPBar_pd : ∀ k, (PBar k).PosDef := by
    intro k
    dsimp only [PBar]
    rw [hFw_exp k]
    have hpsd : ((k : ℝ) • ((σ ^ 2) • Rw)).PosSemidef :=
      (hRw.posSemidef.smul (sq_nonneg σ)).smul (by positivity : (0 : ℝ) ≤ (k : ℝ))
    exact (hP₀.inv.add_posSemidef hpsd).inv
  have hPBar_decay : ∀ k,
      (hPBar_pd k).isHermitian.maxEigenvalue ≤
        (hP₀.inv.isHermitian.minEigenvalue +
          (k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue)⁻¹ := by
    intro k
    have hPk := hPBar_pd k
    have hdet : IsUnit (PBar k).det := (Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit
    have hmax := hPk.inv.maxEigenvalue_inv
    have hcong : hPk.inv.inv.isHermitian.maxEigenvalue = hPk.isHermitian.maxEigenvalue :=
      maxEigenvalue_congr (Matrix.nonsing_inv_nonsing_inv _ hdet) _ _
    rw [← hcong, hmax]
    have hpos : 0 < hP₀.inv.isHermitian.minEigenvalue +
        (k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue := by
      have h1 := hP₀.inv.minEigenvalue_pos
      have h2 := hRw.minEigenvalue_pos
      have h3 : 0 ≤ (k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue := by positivity
      linarith
    refine inv_anti₀ hpos ?_
    have hPinv_eq : (PBar k)⁻¹ = P₀⁻¹ + (k : ℝ) • ((σ ^ 2) • Rw) := by
      have hdet_rhs : IsUnit (P₀⁻¹ + expectedMatrix μ (Fw k)).det := by
        rw [hFw_exp k]
        exact (Matrix.isUnit_iff_isUnit_det _).mp
          (hP₀.inv.add_posSemidef ((hRw.posSemidef.smul (sq_nonneg σ)).smul
            (by positivity : (0 : ℝ) ≤ (k : ℝ)))).isUnit
      dsimp only [PBar]
      rw [Matrix.nonsing_inv_nonsing_inv _ hdet_rhs, hFw_exp k]
    have hterm_herm : ((k : ℝ) • ((σ ^ 2) • Rw)).IsHermitian :=
      isHermitian_smul_real (isHermitian_smul_real hRw.isHermitian (σ ^ 2)) (k : ℝ)
    have hsum_eig := hP₀.inv.isHermitian.le_minEigenvalue_add hterm_herm
    rw [(hP₀.inv.isHermitian.add hterm_herm).minEigenvalue_congr hPinv_eq.symm
      hPk.inv.isHermitian] at hsum_eig
    have hterm_eig : hterm_herm.minEigenvalue =
        (k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue := by
      have h1 := minEigenvalue_smul_of_nonneg (isHermitian_smul_real hRw.isHermitian (σ ^ 2))
        (by positivity : (0 : ℝ) ≤ (k : ℝ))
      have h2 := minEigenvalue_smul_of_nonneg hRw.isHermitian (sq_nonneg σ)
      rw [h1, h2]
      ring
    linarith
  have hBigO : (fun k : ℕ ↦ (hPBar_pd k).isHermitian.maxEigenvalue) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ) * σ ^ 2)⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨hRw.isHermitian.minEigenvalue⁻¹, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmin_pos : 0 < hRw.isHermitian.minEigenvalue := hRw.minEigenvalue_pos
    have hks_pos : 0 < (k : ℝ) * σ ^ 2 := mul_pos hk_pos (sq_pos_of_pos hσ)
    have hmax_pos : 0 ≤ (hPBar_pd k).isHermitian.maxEigenvalue :=
      ((hPBar_pd k).minEigenvalue_pos.trans_le
        (hPBar_pd k).isHermitian.minEigenvalue_le_maxEigenvalue).le
    rw [Real.norm_eq_abs, abs_of_nonneg hmax_pos, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hks_pos.le)]
    calc (hPBar_pd k).isHermitian.maxEigenvalue
        ≤ (hP₀.inv.isHermitian.minEigenvalue +
            (k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue)⁻¹ := hPBar_decay k
      _ ≤ ((k : ℝ) * σ ^ 2 * hRw.isHermitian.minEigenvalue)⁻¹ :=
          inv_anti₀ (mul_pos hks_pos hmin_pos) (by linarith [hP₀.inv.minEigenvalue_pos])
      _ = hRw.isHermitian.minEigenvalue⁻¹ * ((k : ℝ) * σ ^ 2)⁻¹ :=
          _root_.mul_inv_rev ((k : ℝ) * σ ^ 2) hRw.isHermitian.minEigenvalue
  exact ⟨hpart_a1, hpart_a2, hPE, hFw_exp, ⟨hPBar_pd, hPBar_decay, hBigO⟩⟩

end ConstantSigma

/-! ### Self-Regulating Excitation Law and Conditional Fisher Information Bound -/

section SelfRegulatingBound

/-- Self-regulating excitation amplitude law (`\label{eq:self_regulating_sigma}`):
$$\sigma_k = \sigma_0 \left(\frac{p_k}{p_0}\right)^\beta.$$ -/
noncomputable def selfRegulatingSigma (σ₀ p₀ β p : ℝ) : ℝ :=
  σ₀ * (p / p₀) ^ β

/-- Definitional expansion of `Papers.«arxiv-2610.12353».selfRegulatingSigma`. -/
theorem selfRegulatingSigma_def (σ₀ p₀ β p : ℝ) :
    selfRegulatingSigma σ₀ p₀ β p = σ₀ * (p / p₀) ^ β := rfl

/-- Monotonicity of `selfRegulatingSigma` in $p \ge 0$ when $\sigma_0 \ge 0, p_0 > 0, \beta \ge 0$.
-/
theorem selfRegulatingSigma_mono {σ₀ p₀ β p₁ p₂ : ℝ} (hσ₀ : 0 ≤ σ₀) (hp₀ : 0 < p₀)
    (hβ : 0 ≤ β) (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) :
    selfRegulatingSigma σ₀ p₀ β p₁ ≤ selfRegulatingSigma σ₀ p₀ β p₂ := by
  unfold selfRegulatingSigma
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hp₁ hp₀.le) (div_le_div_of_nonneg_right h12 hp₀.le) hβ)
    hσ₀

/-- Upper bound $\sigma_k \le \sigma_0$ whenever $0 \le p_k \le p_0$ and $\sigma_0, \beta \ge 0$. -/
theorem selfRegulatingSigma_le_sigma0 {σ₀ p₀ β p : ℝ} (hσ₀ : 0 ≤ σ₀) (hp₀ : 0 < p₀)
    (hβ : 0 ≤ β) (hp : 0 ≤ p) (hpp₀ : p ≤ p₀) :
    selfRegulatingSigma σ₀ p₀ β p ≤ σ₀ := by
  calc selfRegulatingSigma σ₀ p₀ β p
      ≤ selfRegulatingSigma σ₀ p₀ β p₀ := selfRegulatingSigma_mono hσ₀ hp₀ hβ hp hpp₀
    _ = σ₀ := by
        unfold selfRegulatingSigma
        rw [div_self hp₀.ne', Real.one_rpow, mul_one]

/-- Positivity of `selfRegulatingSigma` when $\sigma_0 > 0, p_0 > 0, p > 0$. -/
theorem selfRegulatingSigma_pos {σ₀ p₀ β p : ℝ} (hσ₀ : 0 < σ₀) (hp₀ : 0 < p₀) (hp : 0 < p) :
    0 < selfRegulatingSigma σ₀ p₀ β p := by
  unfold selfRegulatingSigma
  exact mul_pos hσ₀ (Real.rpow_pos_of_pos (div_pos hp hp₀) β)

/-- Lower Loewner step bound for RLS covariance across $l \ge k - 1$:
if $\|\phi_i\|_2^2 \le B$ for all $i$, then
$P_l^{-1} \preceq (1 + (l - (k - 1)) B p_0) P_{k-1}^{-1}$ and hence
$p_l \ge p_{k-1} / (1 + (l - (k - 1)) B p_0)$ (Appendix `\label{proof:information_bound}`). -/
theorem rlsCovMaxEig_window_lower_bound {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {P₀ : Matrix m m ℝ} (hP₀ : P₀.PosDef) (φ : ℕ → m → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ i, φ i ⬝ᵥ φ i ≤ B) {k l : ℕ} (hkl : k - 1 ≤ l) :
    rlsCovMaxEig hP₀ φ (k - 1) / (1 + ((l - (k - 1) : ℕ) : ℝ) * B * rlsCovMaxEig hP₀ φ 0) ≤
      rlsCovMaxEig hP₀ φ l := by
  let p₀ := rlsCovMaxEig hP₀ φ 0
  have hp₀ : 0 < p₀ := rlsCovMaxEig_pos hP₀ φ 0
  have hP0_inv_le : P₀⁻¹ ≤ (rlsCov P₀ φ (k - 1))⁻¹ := by
    rw [rlsCov_inv_eq_add_fisherInfo hP₀ φ (k - 1), Matrix.le_iff, add_sub_cancel_left]
    exact fisherInfo_posSemidef φ (k - 1)
  have hp0_inv_le : p₀⁻¹ • (1 : Matrix m m ℝ) ≤ P₀⁻¹ := by
    have hP0_eig := hP₀.minEigenvalue_inv
    have hlow := minEigenvalue_smul_one_le hP₀.inv.isHermitian
    have hp0_eq : p₀ = hP₀.isHermitian.maxEigenvalue := by
      simp [p₀, rlsCovMaxEig_def, rlsCov_zero]
    rw [hp0_eq, ← hP0_eig]
    exact hlow
  have hone_le : (1 : Matrix m m ℝ) ≤ p₀ • (rlsCov P₀ φ (k - 1))⁻¹ := by
    have h1 : p₀⁻¹ • (1 : Matrix m m ℝ) ≤ (rlsCov P₀ φ (k - 1))⁻¹ := hp0_inv_le.trans hP0_inv_le
    rw [Matrix.le_iff] at h1 ⊢
    have h2 := h1.smul hp₀.le
    simpa only [smul_sub, smul_smul, mul_inv_cancel₀ hp₀.ne', one_smul] using h2
  have hvec_le : ∀ i, Matrix.vecMulVec (φ i) (φ i) ≤ B • (1 : Matrix m m ℝ) := by
    intro i
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_smul_real Matrix.isHermitian_one B).sub
      (show (Matrix.vecMulVec (φ i) (φ i)).PosSemidef by
        simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (φ i)).isHermitian,
      fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec, sub_nonneg]
    have hcs : (x ⬝ᵥ φ i) ^ 2 ≤ (x ⬝ᵥ x) * (φ i ⬝ᵥ φ i) := by
      let xL : EuclideanSpace ℝ m := WithLp.toLp 2 x
      let φL : EuclideanSpace ℝ m := WithLp.toLp 2 (φ i)
      have hcauchy := abs_real_inner_le_norm xL φL
      have hnn : - (‖xL‖ * ‖φL‖) ≤ @inner ℝ _ _ xL φL := by
        linarith [neg_abs_le (@inner ℝ _ _ xL φL)]
      have hle_top : @inner ℝ _ _ xL φL ≤ ‖xL‖ * ‖φL‖ :=
        (le_abs_self _).trans hcauchy
      have hsq := sq_le_sq' hnn hle_top
      rw [mul_pow] at hsq
      have hx_sq : ‖xL‖ ^ 2 = x ⬝ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
      have hφ_sq : ‖φL‖ ^ 2 = φ i ⬝ᵥ φ i := by
        rw [EuclideanSpace.norm_sq_eq]; simp [φL, dotProduct, Real.norm_eq_abs, sq]
      have hin : @inner ℝ _ _ xL φL = x ⬝ᵥ φ i := by
        simp only [xL, φL, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        exact dotProduct_comm (φ i) x
      rw [hx_sq, hφ_sq, hin] at hsq
      exact hsq
    calc (x ⬝ᵥ φ i) ^ 2 ≤ (x ⬝ᵥ x) * (φ i ⬝ᵥ φ i) := hcs
      _ ≤ (x ⬝ᵥ x) * B :=
          mul_le_mul_of_nonneg_left (hφ i) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      _ = B * (x ⬝ᵥ x) := mul_comm _ _
  have hdiff_le : fisherInfo φ l - fisherInfo φ (k - 1) ≤
      (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) := by
    rw [fisherInfo_sub_of_le φ hkl]
    calc ∑ i ∈ Finset.Ico (k - 1) l, Matrix.vecMulVec (φ i) (φ i)
        ≤ ∑ _i ∈ Finset.Ico (k - 1) l, B • (1 : Matrix m m ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hvec_le i
      _ = (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ (l - (k - 1)), smul_smul]
  have hPl_inv_le : (rlsCov P₀ φ l)⁻¹ ≤
      (1 + ((l - (k - 1) : ℕ) : ℝ) * B * p₀) • (rlsCov P₀ φ (k - 1))⁻¹ := by
    have hdiff_inv : (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) -
        (fisherInfo φ l - fisherInfo φ (k - 1)) =
        (rlsCov P₀ φ (k - 1))⁻¹ + (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) -
          (rlsCov P₀ φ l)⁻¹ := by
      rw [rlsCov_inv_eq_add_fisherInfo hP₀ φ l, rlsCov_inv_eq_add_fisherInfo hP₀ φ (k - 1)]
      abel
    have h1 : (rlsCov P₀ φ l)⁻¹ ≤ (rlsCov P₀ φ (k - 1))⁻¹ +
        (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) := by
      rw [Matrix.le_iff] at hdiff_le ⊢
      rwa [← hdiff_inv]
    have h2 : (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) ≤
        (((l - (k - 1) : ℕ) : ℝ) * B * p₀) • (rlsCov P₀ φ (k - 1))⁻¹ := by
      rw [Matrix.le_iff] at hone_le ⊢
      have hc : 0 ≤ ((l - (k - 1) : ℕ) : ℝ) * B := by positivity
      simpa only [smul_sub, smul_smul, mul_assoc] using hone_le.smul hc
    have h3 : (rlsCov P₀ φ (k - 1))⁻¹ + (((l - (k - 1) : ℕ) : ℝ) * B) • (1 : Matrix m m ℝ) ≤
        (rlsCov P₀ φ (k - 1))⁻¹ +
          (((l - (k - 1) : ℕ) : ℝ) * B * p₀) • (rlsCov P₀ φ (k - 1))⁻¹ :=
      add_le_add_right h2 (rlsCov P₀ φ (k - 1))⁻¹
    refine h1.trans (h3.trans_eq ?_)
    rw [add_smul, one_smul]
  have hc_pos : 0 < 1 + ((l - (k - 1) : ℕ) : ℝ) * B * p₀ := by positivity
  have hPl_eig := (rlsCov_posDef hP₀ φ l).inv.isHermitian
  have hPk_eig := (rlsCov_posDef hP₀ φ (k - 1)).inv.isHermitian
  have hmono := minEigenvalue_mono_of_le hPl_eig
    (isHermitian_smul_real hPk_eig (1 + ((l - (k - 1) : ℕ) : ℝ) * B * p₀)) hPl_inv_le
  rw [minEigenvalue_smul_of_nonneg hPk_eig hc_pos.le] at hmono
  change rlsCovMaxEig hP₀ φ (k - 1) / (1 + ((l - (k - 1) : ℕ) : ℝ) * B * p₀) ≤
    rlsCovMaxEig hP₀ φ l
  rw [rlsCovMaxEig_eq_inv_minEigenvalue_inv hP₀ φ (k - 1),
    rlsCovMaxEig_eq_inv_minEigenvalue_inv hP₀ φ l, div_eq_mul_inv, ← _root_.mul_inv_rev]
  exact inv_anti₀ (rlsCov_posDef hP₀ φ l).inv.minEigenvalue_pos hmono

/-! #### Measurability of RLS Covariance Measure and Adaptedness of Self-Regulating Excitation -/

private lemma measurable_rlsCovStep {Ω m : Type*} [Fintype m]
    (mG : MeasurableSpace Ω) {P : Ω → Matrix m m ℝ} {φ : Ω → m → ℝ}
    (hP : ∀ i j, Measurable[mG] (fun ω ↦ P ω i j))
    (hφ : ∀ i, Measurable[mG] (fun ω ↦ φ ω i)) :
    ∀ i j, Measurable[mG] (fun ω ↦ rlsCovStep (P ω) (φ ω) i j) := by
  intro i j
  have hmulVec : ∀ a, Measurable[mG] (fun ω ↦ (P ω *ᵥ φ ω) a) := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun b _ ↦ (hP a b).mul (hφ b)
  have hvecMul : ∀ a, Measurable[mG] (fun ω ↦ (φ ω ᵥ* P ω) a) := fun a ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.measurable_sum Finset.univ fun b _ ↦ (hφ b).mul (hP b a)
  have hden : Measurable[mG] (fun ω ↦ 1 + φ ω ⬝ᵥ (P ω *ᵥ φ ω)) :=
    measurable_const.add
      (Finset.measurable_sum Finset.univ fun a _ ↦ (hφ a).mul (hmulVec a))
  have hfun : (fun ω ↦ rlsCovStep (P ω) (φ ω) i j) =
      fun ω ↦ P ω i j - (1 + φ ω ⬝ᵥ (P ω *ᵥ φ ω))⁻¹ *
        ((P ω *ᵥ φ ω) i * (φ ω ᵥ* P ω) j) := by
    ext ω
    simp [rlsCovStep_def, Matrix.vecMulVec_apply]
  rw [hfun]
  exact (hP i j).sub (hden.inv.mul ((hmulVec i).mul (hvecMul j)))

private lemma symmPart_isHermitian {m : Type*} (A : Matrix m m ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_add, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, add_comm]

private lemma continuous_maxEigenvalue_symm {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    Continuous (fun A : m → m → ℝ ↦ (symmPart_isHermitian (Matrix.of A)).maxEigenvalue) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  let c : ℝ := max 1 (Fintype.card m : ℝ)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ε / c, div_pos hε hc_pos, fun B hBA ↦ ?_⟩
  rw [Real.dist_eq]
  have hentry : ∀ i j, ‖((1 / 2 : ℝ) • (Matrix.of B + (Matrix.of B)ᵀ)) i j -
      ((1 / 2 : ℝ) • (Matrix.of A + (Matrix.of A)ᵀ)) i j‖ < ε / c := fun i j ↦ by
    have hij : ∀ p q, ‖B p q - A p q‖ < ε / c := fun p q ↦
      ((dist_eq_norm _ _).symm.le.trans ((dist_le_pi_dist _ _ q).trans (dist_le_pi_dist B A p)))
        |>.trans_lt hBA
    have hdiff : ((1 / 2 : ℝ) • (Matrix.of B + (Matrix.of B)ᵀ)) i j -
        ((1 / 2 : ℝ) • (Matrix.of A + (Matrix.of A)ᵀ)) i j =
        (1 / 2 : ℝ) * ((B i j - A i j) + (B j i - A j i)) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
        smul_eq_mul]; ring
    rw [hdiff, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith [hij i j, hij j i, norm_add_le (B i j - A i j) (B j i - A j i)]
  let S := Finset.univ.image (fun p : m × m ↦
    ‖((1 / 2 : ℝ) • (Matrix.of B + (Matrix.of B)ᵀ)) p.1 p.2 -
      ((1 / 2 : ℝ) • (Matrix.of A + (Matrix.of A)ᵀ)) p.1 p.2‖)
  have hSne : S.Nonempty := Finset.univ_nonempty.image _
  have hδ_lt : S.max' hSne < ε / c := (Finset.max'_lt_iff S hSne).mpr fun _ hx ↦ by
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hentry i j
  have hδ_le : ∀ i j, ‖((1 / 2 : ℝ) • (Matrix.of B + (Matrix.of B)ᵀ)) i j -
      ((1 / 2 : ℝ) • (Matrix.of A + (Matrix.of A)ᵀ)) i j‖ ≤ S.max' hSne := fun i j ↦
    Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  have hbound := (symmPart_isHermitian (Matrix.of B)).abs_maxEigenvalue_sub_le_of_entry_le
    (symmPart_isHermitian (Matrix.of A)) hδ_le
  calc |(symmPart_isHermitian (Matrix.of B)).maxEigenvalue -
          (symmPart_isHermitian (Matrix.of A)).maxEigenvalue|
      ≤ c * S.max' hSne := hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          ((norm_nonneg _).trans (hδ_le (Classical.arbitrary m) (Classical.arbitrary m))))
    _ < c * (ε / c) := mul_lt_mul_of_pos_left hδ_lt hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

private lemma measurable_maxEigenvalue_of_isHermitian {Ω m : Type*}
    [Fintype m] [DecidableEq m] [Nonempty m] (mG : MeasurableSpace Ω)
    {P : Ω → Matrix m m ℝ} (hP_herm : ∀ ω, (P ω).IsHermitian)
    (hP_meas : ∀ i j, Measurable[mG] (fun ω ↦ P ω i j)) :
    Measurable[mG] (fun ω ↦ (hP_herm ω).maxEigenvalue) := by
  have hsym_eq : ∀ ω, (1 / 2 : ℝ) • (P ω + (P ω)ᵀ) = P ω := fun ω ↦ by
    have hT : (P ω)ᵀ = P ω := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP_herm ω
    rw [hT]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hfun : (fun ω ↦ (hP_herm ω).maxEigenvalue) =
      (fun A : m → m → ℝ ↦ (symmPart_isHermitian (Matrix.of A)).maxEigenvalue) ∘
        (fun ω i j ↦ P ω i j) := funext fun ω ↦ (maxEigenvalue_congr (hsym_eq ω) _ (hP_herm ω)).symm
  rw [hfun]
  exact continuous_maxEigenvalue_symm.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hP_meas i j)

private lemma measurable_output_of_measurable_input {Ω : Type*} {n : ℕ}
    (G : SISOPlant n) (mG : MeasurableSpace Ω) (u : ℕ → Ω → ℝ) (k : ℕ)
    (hu : ∀ t < k, Measurable[mG] (u t)) :
    Measurable[mG] (fun ω ↦ G.output (fun t ↦ u t ω) k) := by
  rw [show (fun ω ↦ G.output (fun t ↦ u t ω) k) =
    fun ω ↦ ∑ l ∈ Finset.range k, G.impulse (k - l) * u l ω from
    funext fun ω ↦ G.output_eq_sum_impulse (fun t ↦ u t ω) k]
  exact Finset.measurable_sum (Finset.range k) fun l hl ↦
    measurable_const.mul (hu l (Finset.mem_range.mp hl))

private lemma measurable_regressor_of_measurable_input {Ω : Type*}
    {n : ℕ} (G : SISOPlant n) (mG : MeasurableSpace Ω) (u : ℕ → Ω → ℝ) (k : ℕ)
    (hu : ∀ t < k, Measurable[mG] (u t)) :
    ∀ p, Measurable[mG] (fun ω ↦ regressorVec n (fun t ↦ u t ω)
      (G.output (fun t ↦ u t ω)) k p) := by
  rintro (j | j) <;> simp only [regressorVec_inl, regressorVec_inr] <;> by_cases hj : j.1 < k
  · simp only [hj, ↓reduceIte]
    exact (measurable_output_of_measurable_input G mG u (k - 1 - j.1)
      (fun t ht ↦ hu t (by omega))).neg
  · simp only [hj, ↓reduceIte]; exact measurable_const
  · simp only [hj, ↓reduceIte]; exact hu (k - 1 - j.1) (by omega)
  · simp only [hj, ↓reduceIte]; exact measurable_const

/-- Mutual causal measurability of the closed-loop self-regulating process:
given `w_k` $\mathcal{H}_k$-measurable, for all $k \ge 0$, `u_k` is $\mathcal{H}_k$-measurable,
while `φ_k`, `P_k`, `p_k`, `σ_k` are $\mathcal{H}_{k-1}$-measurable for $k \ge 1$ (and deterministic
at $k = 0$). -/
theorem selfRegulating_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (G : SISOPlant n) (hn : 0 < n) (ℋ : Filtration ℕ mΩ)
    (P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hP₀ : P₀.PosDef)
    (uBar : ℕ → ℝ) (w : ℕ → Ω → ℝ) (hw_meas : ∀ k, Measurable[ℋ k] (w k)) (σ₀ β : ℝ)
    (u : ℕ → Ω → ℝ) (φ : ℕ → Ω → Fin n ⊕ Fin n → ℝ) (σ : ℕ → Ω → ℝ)
    (hφ_def : ∀ k ω, φ k ω = regressorVec n (fun t ↦ u t ω) (G.output (fun t ↦ u t ω)) k)
    (hσ_def : ∀ k ω,
      σ k ω = selfRegulatingSigma σ₀
        (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hn⟩⟩ P₀ hP₀ (fun t ↦ φ t ω) 0) β
        (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hn⟩⟩ P₀ hP₀ (fun t ↦ φ t ω) k))
    (hu_def : ∀ k ω, u k ω = uBar k + σ k ω * w k ω) :
    (∀ k, Measurable[ℋ k] (u k)) ∧
    (∀ k, 1 ≤ k → ∀ p, Measurable[ℋ (k - 1)] (fun ω ↦ φ k ω p)) ∧
    (∀ k, 1 ≤ k → Measurable[ℋ (k - 1)] (σ k)) ∧
    (∀ k, ∀ p, Measurable[ℋ k] (fun ω ↦ φ k ω p)) ∧
    (∀ k, Measurable[ℋ k] (σ k)) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  let p₀Val := rlsCovMaxEig hP₀ (fun _ ↦ (0 : Fin n ⊕ Fin n → ℝ)) 0
  have hp₀_eq : ∀ ψ, rlsCovMaxEig hP₀ ψ 0 = p₀Val := fun _ ↦ rfl
  have hmain : ∀ k : ℕ, (∀ t ≤ k, Measurable[ℋ t] (u t)) ∧
      (∀ t ≤ k, ∀ p, Measurable[ℋ (t - 1)] (fun ω ↦ φ t ω p)) ∧
      (∀ t ≤ k, ∀ i j, Measurable[ℋ (t - 1)] (fun ω ↦ rlsCov P₀ (fun s ↦ φ s ω) t i j)) ∧
      (∀ t ≤ k, Measurable[ℋ (t - 1)] (σ t)) := by
    intro k
    induction k with
    | zero =>
      have hφ0 : ∀ p, Measurable[ℋ 0] (fun ω ↦ φ 0 ω p) := fun p ↦ by
        rw [show (fun ω ↦ φ 0 ω p) = fun _ ↦ 0 from
          funext fun ω ↦ by rw [hφ_def 0 ω, regressorVec_zero_right]; rfl]
        exact measurable_const
      have hσ0 : Measurable[ℋ 0] (σ 0) := by
        rw [show σ 0 = fun _ ↦ selfRegulatingSigma σ₀ p₀Val β p₀Val from
          funext fun ω ↦ by rw [hσ_def 0 ω, hp₀_eq]]
        exact measurable_const
      have hu0 : Measurable[ℋ 0] (u 0) := by
        rw [show u 0 = fun ω ↦ uBar 0 + σ 0 ω * w 0 ω from funext (hu_def 0)]
        exact measurable_const.add (hσ0.mul (hw_meas 0))
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
        obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      · exact hu0
      · exact hφ0
      · intro i j; simp only [rlsCov_zero]; exact measurable_const
      · exact hσ0
    | succ k ih =>
      obtain ⟨ihu, ihφ, ihP, ihσ⟩ := ih
      have hφ_succ : ∀ p, Measurable[ℋ k] (fun ω ↦ φ (k + 1) ω p) := fun p ↦ by
        rw [show (fun ω ↦ φ (k + 1) ω p) =
          fun ω ↦ regressorVec n (fun t ↦ u t ω) (G.output (fun t ↦ u t ω)) (k + 1) p from
          funext fun ω ↦ congrFun (hφ_def (k + 1) ω) p]
        exact measurable_regressor_of_measurable_input G (ℋ k) u (k + 1)
          (fun t ht ↦ (ihu t (Nat.lt_succ_iff.mp ht)).mono
            (ℋ.mono (Nat.lt_succ_iff.mp ht)) le_rfl) p
      have hP_succ : ∀ i j, Measurable[ℋ k] (fun ω ↦ rlsCov P₀ (fun s ↦ φ s ω) (k + 1) i j) := by
        intro i j
        rw [show (fun ω ↦ rlsCov P₀ (fun s ↦ φ s ω) (k + 1) i j) =
          fun ω ↦ rlsCovStep (rlsCov P₀ (fun s ↦ φ s ω) k) (φ k ω) i j from
          funext fun ω ↦ by rw [rlsCov_succ]]
        exact measurable_rlsCovStep (ℋ k)
          (fun a b ↦ (ihP k le_rfl a b).mono (ℋ.mono (Nat.sub_le k 1)) le_rfl)
          (fun p ↦ (ihφ k le_rfl p).mono (ℋ.mono (Nat.sub_le k 1)) le_rfl) i j
      have hσ_succ : Measurable[ℋ k] (σ (k + 1)) := by
        have hp_meas := measurable_maxEigenvalue_of_isHermitian (ℋ k)
          (fun ω ↦ (rlsCov_posDef hP₀ (fun s ↦ φ s ω) (k + 1)).isHermitian) hP_succ
        rw [show σ (k + 1) =
          fun ω ↦ σ₀ * (rlsCovMaxEig hP₀ (fun s ↦ φ s ω) (k + 1) / p₀Val) ^ β from
          funext fun ω ↦ by rw [hσ_def (k + 1) ω, hp₀_eq, selfRegulatingSigma_def]]
        exact measurable_const.mul ((hp_meas.div_const p₀Val).pow_const β)
      have hu_succ : Measurable[ℋ (k + 1)] (u (k + 1)) := by
        rw [show u (k + 1) = fun ω ↦ uBar (k + 1) + σ (k + 1) ω * w (k + 1) ω from
          funext (hu_def (k + 1))]
        exact measurable_const.add
          ((hσ_succ.mono (ℋ.mono (Nat.le_succ k)) le_rfl).mul (hw_meas (k + 1)))
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact ihu t (Nat.lt_succ_iff.mp hlt)
        · exact hu_succ
      · rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact ihφ t (Nat.lt_succ_iff.mp hlt)
        · simpa only [Nat.add_sub_cancel] using hφ_succ
      · rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact ihP t (Nat.lt_succ_iff.mp hlt)
        · simpa only [Nat.add_sub_cancel] using hP_succ
      · rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact ihσ t (Nat.lt_succ_iff.mp hlt)
        · simpa only [Nat.add_sub_cancel] using hσ_succ
  refine ⟨fun k ↦ (hmain k).1 k le_rfl, fun k _ ↦ (hmain k).2.1 k le_rfl,
    fun k _ ↦ (hmain k).2.2.2 k le_rfl,
    fun k p ↦ ((hmain k).2.1 k le_rfl p).mono (ℋ.mono (Nat.sub_le k 1)) le_rfl,
    fun k ↦ ((hmain k).2.2.2 k le_rfl).mono (ℋ.mono (Nat.sub_le k 1)) le_rfl⟩

/-! #### Conditional Expectation Helpers for Independent Zero-Mean Unit-Variance Noise -/

private lemma condExp_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {mG : MeasurableSpace Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | mG] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | mG] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change μ[(0 : Ω → ℝ) | mG] =ᵐ[μ] 0
    rw [condExp_zero]
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    filter_upwards [condExp_add ha_int hs_int mG,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hsum
    simp only [Pi.add_apply] at hadd
    rw [hadd, hsum, Finset.sum_insert ha]

private lemma integrable_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : Measurable f)
    (hbdd : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hbdd ω)

private lemma condExp_mul_indep_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℋ : Filtration ℕ mΩ}
    {k l : ℕ} (hkl : k ≤ l)
    {g w : Ω → ℝ}
    (hg_meas : Measurable[ℋ (l - 1)] g) (hg_bdd : ∃ C, ∀ ω, |g ω| ≤ C)
    (hw_meas : Measurable[ℋ l] w) (hw_bdd : ∃ C, ∀ ω, |w ω| ≤ C)
    (hw_indep : Indep (MeasurableSpace.comap w inferInstance) (ℋ (l - 1)) μ)
    (hw_mean : ∫ ω, w ω ∂μ = 0) :
    μ[fun ω ↦ g ω * w ω | ℋ (k - 1)] =ᵐ[μ] 0 := by
  obtain ⟨Cg, hCg⟩ := hg_bdd
  obtain ⟨Cw, hCw⟩ := hw_bdd
  have hle_kl : ℋ (k - 1) ≤ ℋ (l - 1) := ℋ.mono (by omega)
  have hle_l1 : ℋ (l - 1) ≤ mΩ := ℋ.le (l - 1)
  have hle_w : MeasurableSpace.comap w inferInstance ≤ mΩ :=
    (hw_meas.mono (ℋ.le l) le_rfl).comap_le
  have hw_int : Integrable w μ :=
    integrable_of_bounded (hw_meas.mono (ℋ.le l) le_rfl) hCw
  have hgw_int : Integrable (g * w) μ := by
    refine integrable_of_bounded
      ((hg_meas.mono hle_l1 le_rfl).mul (hw_meas.mono (ℋ.le l) le_rfl))
      (C := max 0 Cg * max 0 Cw) fun ω ↦ ?_
    change |g ω * w ω| ≤ max 0 Cg * max 0 Cw
    rw [abs_mul]
    exact mul_le_mul ((hCg ω).trans (le_max_right _ _)) ((hCw ω).trans (le_max_right _ _))
      (abs_nonneg _) (le_max_left _ _)
  have hw_comap : StronglyMeasurable[MeasurableSpace.comap w inferInstance] w :=
    (comap_measurable w).stronglyMeasurable
  have hinner : μ[fun ω ↦ g ω * w ω | ℋ (l - 1)] =ᵐ[μ] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgw_int hw_int
    have hind := condExp_indep_eq hle_w hle_l1 hw_comap hw_indep
    filter_upwards [hpull, hind] with ω hp hi
    change μ[g * w | ℋ (l - 1)] ω = 0
    rw [hp]
    simp only [Pi.mul_apply, hi, hw_mean, mul_zero]
  have htower := condExp_condExp_of_le (μ := μ) (f := fun ω ↦ g ω * w ω) hle_kl hle_l1
  filter_upwards [htower.symm, condExp_congr_ae (m := ℋ (k - 1)) hinner] with ω ht hc
  rw [ht, hc, condExp_zero]

private lemma condExp_mul_indep_sq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℋ : Filtration ℕ mΩ}
    {k l : ℕ} (hkl : k ≤ l)
    {g w : Ω → ℝ}
    (hg_meas : Measurable[ℋ (l - 1)] g) (hg_bdd : ∃ C, ∀ ω, |g ω| ≤ C)
    (hw_meas : Measurable[ℋ l] w) (hw_bdd : ∃ C, ∀ ω, |w ω| ≤ C)
    (hw_indep : Indep (MeasurableSpace.comap w inferInstance) (ℋ (l - 1)) μ)
    (hw_var : ∫ ω, w ω ^ 2 ∂μ = 1) :
    μ[fun ω ↦ g ω * w ω ^ 2 | ℋ (k - 1)] =ᵐ[μ] μ[g | ℋ (k - 1)] := by
  obtain ⟨Cg, hCg⟩ := hg_bdd
  obtain ⟨Cw, hCw⟩ := hw_bdd
  have hle_kl : ℋ (k - 1) ≤ ℋ (l - 1) := ℋ.mono (by omega)
  have hle_l1 : ℋ (l - 1) ≤ mΩ := ℋ.le (l - 1)
  have hle_w : MeasurableSpace.comap w inferInstance ≤ mΩ :=
    (hw_meas.mono (ℋ.le l) le_rfl).comap_le
  have hw2_int : Integrable (fun ω ↦ w ω ^ 2) μ := by
    refine integrable_of_bounded ((hw_meas.mono (ℋ.le l) le_rfl).pow_const 2)
      (C := max 0 Cw ^ 2) fun ω ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact sq_le_sq'
      (by linarith [abs_nonneg (w ω), le_max_left (0 : ℝ) Cw, le_max_right (0 : ℝ) Cw, hCw ω])
      ((hCw ω).trans (le_max_right _ _))
  have hgw2_int : Integrable (g * fun ω ↦ w ω ^ 2) μ := by
    refine integrable_of_bounded
      ((hg_meas.mono hle_l1 le_rfl).mul ((hw_meas.mono (ℋ.le l) le_rfl).pow_const 2))
      (C := max 0 Cg * max 0 Cw ^ 2) fun ω ↦ ?_
    change |g ω * w ω ^ 2| ≤ max 0 Cg * max 0 Cw ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (w ω)), ← sq_abs]
    exact mul_le_mul ((hCg ω).trans (le_max_right _ _))
      (sq_le_sq'
        (by linarith [abs_nonneg (w ω), le_max_left (0 : ℝ) Cw, le_max_right (0 : ℝ) Cw, hCw ω])
        ((hCw ω).trans (le_max_right _ _)))
      (sq_nonneg _) (le_max_left _ _)
  have hw2_comap : StronglyMeasurable[MeasurableSpace.comap w inferInstance] (fun ω ↦ w ω ^ 2) :=
    ((comap_measurable w).pow_const 2).stronglyMeasurable
  have hinner : μ[fun ω ↦ g ω * w ω ^ 2 | ℋ (l - 1)] =ᵐ[μ] g := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgw2_int hw2_int
    have hind := condExp_indep_eq hle_w hle_l1 hw2_comap hw_indep
    filter_upwards [hpull, hind] with ω hp hi
    change μ[g * (fun ω' ↦ w ω' ^ 2) | ℋ (l - 1)] ω = g ω
    rw [hp]
    simp only [Pi.mul_apply, hi, hw_var, mul_one]
  have htower := condExp_condExp_of_le (μ := μ) (f := fun ω ↦ g ω * w ω ^ 2) hle_kl hle_l1
  filter_upwards [htower.symm, condExp_congr_ae (m := ℋ (k - 1)) hinner] with ω ht hc
  rw [ht, hc]

private lemma ae_all_finset {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (s : Finset ι) (P : ι → Ω → Prop) (hP : ∀ i ∈ s, ∀ᵐ ω ∂μ, P i ω) :
    ∀ᵐ ω ∂μ, ∀ i ∈ s, P i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ae_of_all _ fun _ _ h ↦ (Finset.notMem_empty _ h).elim
  | @insert a s ha ih =>
    filter_upwards [hP a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)] with ω hPa hPs i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hPa
    · exact hPs i his

private lemma continuous_sum_fin {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Proposition `\label{prop:information_bound}`**: consider an asymptotically stable, minimal
$n$th-order SISO LTI plant $G(q)$ under self-regulating additive white-noise excitation
$u_k(\omega) = \bar u_k + \sigma_k(\omega) w_k(\omega)$, where:
- $\{\bar u_k\}$ is uniformly bounded ($|\bar u_k| \le M_{\bar u}$),
- $\{w_k\}$ has bounded support ($|w_k(\omega)| \le \bar w$), zero mean, unit variance, and $w_k$
  is $\mathcal{H}_k$-measurable and independent of $\mathcal{H}_{k-1}$ for all $k \ge 1$,
- the RLS covariance $P_k(\omega)$ and online measure $p_k(\omega) = \lambda_{\max}(P_k(\omega))$
  drive $\sigma_k(\omega) = \sigma_0 (p_k(\omega) / p_0)^\beta$ with $0 < \beta < 1$,
  $\sigma_0 > 0$.

Then:
1. There exists $B > 0$ such that $\|\phi_k(\omega)\|_2^2 \le B$ for all $k$ and all $\omega$.
2. With $N = 2n + 1$, there exists $c > 0$ such that for all $k \ge 1$, almost surely
   $$\mathbb{E}[\mathcal{F}_{k+N} - \mathcal{F}_k \mid \mathcal{H}_{k-1}](\omega) \succeq
   c\,\sigma_{k-1}(\omega)^2 I_{2n}.$$ -/
theorem SISOPlant.selfRegulating_info_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (G : SISOPlant n) (hG_stable : G.IsStable) (hG_minimal : G.IsMinimal)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℋ : Filtration ℕ mΩ)
    (P₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hP₀ : P₀.PosDef)
    (uBar : ℕ → ℝ) (Mu : ℝ) (hMu : 0 ≤ Mu) (huBar : ∀ k, |uBar k| ≤ Mu)
    (w : ℕ → Ω → ℝ) (wBar : ℝ) (hwBar : 0 < wBar) (hw_bdd : ∀ k ω, |w k ω| ≤ wBar)
    (hw_meas : ∀ k, Measurable[ℋ k] (w k))
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_var : ∀ k, ∫ ω, w k ω ^ 2 ∂μ = 1)
    (hw_indep : ∀ k, Indep (MeasurableSpace.comap (w (k + 1)) inferInstance) (ℋ k) μ)
    (σ₀ β : ℝ) (hσ₀ : 0 < σ₀) (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : ℕ → Ω → ℝ) (φ : ℕ → Ω → Fin n ⊕ Fin n → ℝ)
    (σ : ℕ → Ω → ℝ)
    (hφ_def : ∀ k ω, φ k ω = regressorVec n (fun t ↦ u t ω) (G.output (fun t ↦ u t ω)) k)
    (hσ_def : ∀ k ω,
      σ k ω = selfRegulatingSigma σ₀
        (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩ P₀ hP₀ (fun t ↦ φ t ω) 0) β
        (@rlsCovMaxEig _ _ _ ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩ P₀ hP₀ (fun t ↦ φ t ω) k))
    (hu_def : ∀ k ω, u k ω = uBar k + σ k ω * w k ω) :
    let F : ℕ → Ω → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun k ω ↦ fisherInfo (fun t ↦ φ t ω) k
    (∃ B : ℝ, 0 < B ∧ ∀ k ω, φ k ω ⬝ᵥ φ k ω ≤ B) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ᵐ ω ∂μ,
        (c * σ (k - 1) ω ^ 2) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ≤
          condExpMatrix μ (ℋ (k - 1))
            (fun ω' ↦ F (k + (2 * n + 1)) ω' - F k ω') ω) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hG_minimal.1⟩⟩
  let p₀Val := rlsCovMaxEig hP₀ (fun _ ↦ (0 : Fin n ⊕ Fin n → ℝ)) 0
  have hp₀_eq : ∀ (ψ : ℕ → Fin n ⊕ Fin n → ℝ), rlsCovMaxEig hP₀ ψ 0 = p₀Val := fun _ ↦ rfl
  have hp₀_pos : 0 < p₀Val := rlsCovMaxEig_pos hP₀ _ 0
  have hσ_le : ∀ k ω, 0 ≤ σ k ω ∧ σ k ω ≤ σ₀ := by
    intro k ω
    rw [hσ_def k ω, hp₀_eq]
    have hpk_pos := rlsCovMaxEig_pos hP₀ (fun t ↦ φ t ω) k
    have hpk_le := rlsCovMaxEig_antitone hP₀ (fun t ↦ φ t ω) (Nat.zero_le k)
    rw [hp₀_eq] at hpk_le
    exact ⟨(selfRegulatingSigma_pos hσ₀ hp₀_pos hpk_pos).le,
      selfRegulatingSigma_le_sigma0 hσ₀.le hp₀_pos hβ0.le hpk_pos.le hpk_le⟩
  let U : ℝ := Mu + σ₀ * wBar
  have hU : 0 < U := by positivity
  have hu_bdd : ∀ k ω, |u k ω| ≤ U := by
    intro k ω
    rw [hu_def k ω]
    have h1 := abs_add_le (uBar k) (σ k ω * w k ω)
    have h2 : |σ k ω * w k ω| ≤ σ₀ * wBar := by
      rw [abs_mul, abs_of_nonneg (hσ_le k ω).1]
      exact mul_le_mul (hσ_le k ω).2 (hw_bdd k ω) (abs_nonneg _) hσ₀.le
    linarith [huBar k]
  let B : ℝ := max 1 ((n : ℝ) * ((∑' d, |G.impulse d|) ^ 2 + 1) * U ^ 2)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_bdd : ∀ k ω, φ k ω ⬝ᵥ φ k ω ≤ B := by
    intro k ω
    rw [hφ_def k ω]
    exact (G.regressor_norm_sq_le_of_isStable hG_stable hU.le (fun t ↦ hu_bdd t ω) k).trans
      (le_max_right _ _)
  have hφ_entry_bdd : ∀ k ω p, |φ k ω p| ≤ Real.sqrt B := fun k ω p ↦ by
    have hsq : φ k ω p ^ 2 ≤ B := by
      have h1 : φ k ω p * φ k ω p ≤ φ k ω ⬝ᵥ φ k ω :=
        Finset.single_le_sum (f := fun q ↦ φ k ω q * φ k ω q)
          (fun q _ ↦ mul_self_nonneg _) (Finset.mem_univ p)
      rw [sq]
      exact h1.trans (hφ_bdd k ω)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨hu_meas, hφ_meas_prev, hσ_meas_prev, hφ_meas, hσ_meas⟩ :=
    selfRegulating_adapted G hG_minimal.1 ℋ P₀ hP₀ uBar w hw_meas σ₀ β u φ σ hφ_def hσ_def hu_def
  refine ⟨⟨B, hB_pos, hφ_bdd⟩, ?_⟩
  obtain ⟨r, hr_pos, hr_min⟩ := G.exists_pos_channelCoeff_sum_min hG_minimal
  let N : ℕ := 2 * n + 1
  let ρ : ℝ := (1 + (N : ℝ) * B * p₀Val) ^ (-β)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  let c : ℝ := ρ ^ 2 * r
  have hc_pos : 0 < c := mul_pos (sq_pos_of_ne_zero hρ_pos.ne') hr_pos
  have hσ_window : ∀ k l ω, 1 ≤ k → k - 1 ≤ l → l ≤ k + N - 1 →
      ρ * σ (k - 1) ω ≤ σ l ω := by
    intro k l ω hk hkl hlu
    have hlb := rlsCovMaxEig_window_lower_bound hP₀ (fun t ↦ φ t ω) hB_pos.le
      (fun i ↦ hφ_bdd i ω) hkl
    rw [hp₀_eq] at hlb
    have hstep_le : ((l - (k - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show l - (k - 1) ≤ N by omega)
    have hden_le : 1 + ((l - (k - 1) : ℕ) : ℝ) * B * p₀Val ≤ 1 + (N : ℝ) * B * p₀Val := by
      have hBp : 0 ≤ B * p₀Val := mul_nonneg hB_pos.le hp₀_pos.le
      nlinarith
    have hden_pos1 : 0 < 1 + ((l - (k - 1) : ℕ) : ℝ) * B * p₀Val := by positivity
    have hden_pos2 : 0 < 1 + (N : ℝ) * B * p₀Val := by positivity
    have hpk1_pos : 0 < rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) :=
      rlsCovMaxEig_pos hP₀ (fun t ↦ φ t ω) (k - 1)
    have hpl_lb : rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) / (1 + (N : ℝ) * B * p₀Val) ≤
        rlsCovMaxEig hP₀ (fun t ↦ φ t ω) l :=
      (div_le_div_of_nonneg_left hpk1_pos.le hden_pos1 hden_le).trans hlb
    rw [hσ_def l ω, hσ_def (k - 1) ω, hp₀_eq, selfRegulatingSigma_def, selfRegulatingSigma_def]
    have hpow := Real.rpow_le_rpow (div_nonneg (div_nonneg hpk1_pos.le hden_pos2.le) hp₀_pos.le)
      (div_le_div_of_nonneg_right hpl_lb hp₀_pos.le) hβ0.le
    have hrhs : (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) / (1 + (N : ℝ) * B * p₀Val) / p₀Val) ^ β =
        ρ * (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) / p₀Val) ^ β := by
      rw [div_right_comm, div_eq_mul_inv (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) / p₀Val),
        Real.mul_rpow (div_nonneg hpk1_pos.le hp₀_pos.le) (inv_nonneg.mpr hden_pos2.le),
        Real.inv_rpow hden_pos2.le, ← Real.rpow_neg hden_pos2.le, mul_comm]
    rw [hrhs] at hpow
    calc ρ * (σ₀ * (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) / p₀Val) ^ β)
        = σ₀ * (ρ * (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) (k - 1) / p₀Val) ^ β) := by ring
      _ ≤ σ₀ * (rlsCovMaxEig hP₀ (fun t ↦ φ t ω) l / p₀Val) ^ β :=
          mul_le_mul_of_nonneg_left hpow hσ₀.le
  -- Fixed-vector conditional lower bound
  have hvec_bound : ∀ k : ℕ, 1 ≤ k → ∀ v : Fin n ⊕ Fin n → ℝ,
      ∀ᵐ ω ∂μ,
        c * σ (k - 1) ω ^ 2 * (v ⬝ᵥ v) ≤
          v ⬝ᵥ (condExpMatrix μ (ℋ (k - 1))
            (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (k + N) -
              fisherInfo (fun t ↦ φ t ω') k) ω *ᵥ v) := by
    intro k hk v
    have hF_diff : ∀ ω',
        fisherInfo (fun t ↦ φ t ω') (k + N) - fisherInfo (fun t ↦ φ t ω') k =
          ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (φ i ω') (φ i ω') := fun ω' ↦
      fisherInfo_sub_of_le (fun t ↦ φ t ω') (Nat.le_add_right k N)
    have hφ_int : ∀ i p q, Integrable (fun ω' ↦ φ i ω' p * φ i ω' q) μ := fun i p q ↦ by
      refine integrable_of_bounded
        (((hφ_meas i p).mono (ℋ.le i) le_rfl).mul ((hφ_meas i q).mono (ℋ.le i) le_rfl))
        (C := B) fun ω' ↦ ?_
      rw [abs_mul]
      calc |φ i ω' p| * |φ i ω' q| ≤ Real.sqrt B * Real.sqrt B :=
            mul_le_mul (hφ_entry_bdd i ω' p) (hφ_entry_bdd i ω' q) (abs_nonneg _)
              (Real.sqrt_nonneg B)
        _ = B := Real.mul_self_sqrt hB_pos.le
    have hF_int : ∀ p q, Integrable (fun ω' ↦
        (fisherInfo (fun t ↦ φ t ω') (k + N) - fisherInfo (fun t ↦ φ t ω') k) p q) μ :=
      fun p q ↦ by
        rw [show (fun ω' ↦ (fisherInfo (fun t ↦ φ t ω') (k + N) -
          fisherInfo (fun t ↦ φ t ω') k) p q) =
          fun ω' ↦ ∑ i ∈ Finset.Ico k (k + N), φ i ω' p * φ i ω' q from funext fun ω' ↦ by
            rw [hF_diff ω', Matrix.sum_apply]; rfl]
        exact integrable_finsetSum _ fun i _ ↦ hφ_int i p q
    have hquad_ae :
        (fun ω ↦ v ⬝ᵥ (condExpMatrix μ (ℋ (k - 1))
          (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (k + N) -
            fisherInfo (fun t ↦ φ t ω') k) ω *ᵥ v)) =ᵐ[μ]
        fun ω ↦ ∑ i ∈ Finset.Ico k (k + N),
          μ[fun ω' ↦ (v ⬝ᵥ φ i ω') ^ 2 | ℋ (k - 1)] ω := by
      have hsum_quad : (fun ω' ↦ ∑ p, ∑ q, (v p * v q) * (fisherInfo (fun t ↦ φ t ω') (k + N) -
            fisherInfo (fun t ↦ φ t ω') k) p q) =
          fun ω' ↦ ∑ i ∈ Finset.Ico k (k + N), (v ⬝ᵥ φ i ω') ^ 2 := funext fun ω' ↦ by
        have h1 : v ⬝ᵥ ((fisherInfo (fun t ↦ φ t ω') (k + N) -
            fisherInfo (fun t ↦ φ t ω') k) *ᵥ v) =
            ∑ p, ∑ q, (v p * v q) * (fisherInfo (fun t ↦ φ t ω') (k + N) -
              fisherInfo (fun t ↦ φ t ω') k) p q := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : v ⬝ᵥ ((fisherInfo (fun t ↦ φ t ω') (k + N) -
            fisherInfo (fun t ↦ φ t ω') k) *ᵥ v) =
            ∑ i ∈ Finset.Ico k (k + N), (v ⬝ᵥ φ i ω') ^ 2 := by
          rw [hF_diff ω', Matrix.sum_mulVec, dotProduct_sum]
          exact Finset.sum_congr rfl fun i _ ↦ dotProduct_vecMulVec_mulVec (φ i ω') v
        exact h1.symm.trans h2
      have hL : μ[fun ω' ↦ ∑ p, ∑ q, (v p * v q) * (fisherInfo (fun t ↦ φ t ω') (k + N) -
          fisherInfo (fun t ↦ φ t ω') k) p q | ℋ (k - 1)] =ᵐ[μ]
          fun ω ↦ v ⬝ᵥ (condExpMatrix μ (ℋ (k - 1))
            (fun ω' ↦ fisherInfo (fun t ↦ φ t ω') (k + N) -
              fisherInfo (fun t ↦ φ t ω') k) ω *ᵥ v) := by
        have houter := condExp_finset_sum (μ := μ) (mG := ℋ (k - 1)) Finset.univ
          (fun p ω' ↦ ∑ q, (v p * v q) * (fisherInfo (fun t ↦ φ t ω') (k + N) -
            fisherInfo (fun t ↦ φ t ω') k) p q)
          (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hF_int p q).const_mul _)
        have hinner : ∀ p, μ[fun ω' ↦ ∑ q, (v p * v q) * (fisherInfo (fun t ↦ φ t ω') (k + N) -
            fisherInfo (fun t ↦ φ t ω') k) p q | ℋ (k - 1)] =ᵐ[μ]
            fun ω ↦ ∑ q, (v p * v q) * μ[fun ω' ↦ (fisherInfo (fun t ↦ φ t ω') (k + N) -
              fisherInfo (fun t ↦ φ t ω') k) p q | ℋ (k - 1)] ω := fun p ↦ by
          filter_upwards [condExp_finset_sum (μ := μ) (mG := ℋ (k - 1)) Finset.univ
            (fun q ω' ↦ (v p * v q) * (fisherInfo (fun t ↦ φ t ω') (k + N) -
              fisherInfo (fun t ↦ φ t ω') k) p q) (fun q _ ↦ (hF_int p q).const_mul _),
            ae_all_iff.mpr fun q ↦ condExp_smul (μ := μ) (v p * v q)
              (fun ω' ↦ (fisherInfo (fun t ↦ φ t ω') (k + N) -
                fisherInfo (fun t ↦ φ t ω') k) p q) (ℋ (k - 1))] with ω h1 h2
          rw [h1]; exact Finset.sum_congr rfl fun q _ ↦ h2 q
        filter_upwards [houter, ae_all_iff.mpr hinner] with ω h1 h2
        rw [h1]; simp only [dotProduct, Matrix.mulVec, condExpMatrix, Matrix.of_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [h2 p]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hR : μ[fun ω' ↦ ∑ i ∈ Finset.Ico k (k + N), (v ⬝ᵥ φ i ω') ^ 2 | ℋ (k - 1)] =ᵐ[μ]
          fun ω ↦ ∑ i ∈ Finset.Ico k (k + N),
            μ[fun ω' ↦ (v ⬝ᵥ φ i ω') ^ 2 | ℋ (k - 1)] ω := by
        refine condExp_finset_sum (Finset.Ico k (k + N)) _ fun i _ ↦ ?_
        rw [show (fun ω' ↦ (v ⬝ᵥ φ i ω') ^ 2) =
          fun ω' ↦ ∑ p, ∑ q, (v p * v q) * (φ i ω' p * φ i ω' q) from funext fun ω' ↦ by
            simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
        exact integrable_finsetSum _ fun p _ ↦
          integrable_finsetSum _ fun q _ ↦ (hφ_int i p q).const_mul _
      rw [hsum_quad] at hL; exact hL.symm.trans hR
    have hstep_ae : ∀ i ∈ Finset.Ico k (k + N), ∀ᵐ ω ∂μ,
        ∑ l ∈ Finset.Ico k i, G.channelCoeff v (i - l) ^ 2 * (ρ ^ 2 * σ (k - 1) ω ^ 2) ≤
          μ[fun ω' ↦ (v ⬝ᵥ φ i ω') ^ 2 | ℋ (k - 1)] ω := by
      intro i hi; rw [Finset.mem_Ico] at hi
      let uPast : ℕ → Ω → ℝ := fun t ω ↦ if t < k then u t ω else uBar t
      let uFut : ℕ → Ω → ℝ := fun t ω ↦ if k ≤ t then σ t ω * w t ω else 0
      let m_i : Ω → ℝ := fun ω ↦ v ⬝ᵥ regressorVec n (fun t ↦ uPast t ω)
        (G.output (fun t ↦ uPast t ω)) i
      have huPast_meas : ∀ t, Measurable[ℋ (k - 1)] (uPast t) := fun t ↦ by
        dsimp only [uPast]; by_cases htk : t < k <;> simp only [htk, ↓reduceIte]
        · exact (hu_meas t).mono (ℋ.mono (by omega)) le_rfl
        · exact measurable_const
      have huPast_bdd : ∀ t ω, |uPast t ω| ≤ U := fun t ω ↦ by
        dsimp only [uPast]; split_ifs
        · exact hu_bdd t ω
        · exact (huBar t).trans (by linarith [mul_nonneg hσ₀.le hwBar.le])
      have hm_meas : Measurable[ℋ (k - 1)] m_i :=
        Finset.measurable_sum Finset.univ fun p _ ↦ measurable_const.mul
          (measurable_regressor_of_measurable_input G (ℋ (k - 1)) uPast i
            (fun t _ ↦ huPast_meas t) p)
      have hm_bdd : ∃ C, ∀ ω, |m_i ω| ≤ C := by
        refine ⟨(Fintype.card (Fin n ⊕ Fin n) : ℝ) *
            (Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |v p|)) * Real.sqrt B, fun ω ↦ ?_⟩
        dsimp only [m_i, dotProduct]
        have hreg_sq : regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i ⬝ᵥ
            regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i ≤ B :=
          (G.regressor_norm_sq_le_of_isStable hG_stable hU.le
            (fun t ↦ huPast_bdd t ω) i).trans (le_max_right _ _)
        calc |∑ p, v p * regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i p|
            ≤ ∑ p, |v p * regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i p| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Fin n ⊕ Fin n,
                (Finset.univ.sup' Finset.univ_nonempty (fun q ↦ |v q|)) * Real.sqrt B := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul (Finset.le_sup' (fun q ↦ |v q|) (Finset.mem_univ p)) ?_
                (abs_nonneg _) ((abs_nonneg (v p)).trans
                  (Finset.le_sup' (fun q ↦ |v q|) (Finset.mem_univ p)))
              have h1 : regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i p *
                  regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i p ≤
                  regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i ⬝ᵥ
                    regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i :=
                Finset.single_le_sum (f := fun q ↦ regressorVec n (fun t ↦ uPast t ω)
                  (G.output (fun t ↦ uPast t ω)) i q * regressorVec n (fun t ↦ uPast t ω)
                    (G.output (fun t ↦ uPast t ω)) i q)
                  (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ p)
              rw [← Real.sqrt_sq_eq_abs, sq]; exact Real.sqrt_le_sqrt (h1.trans hreg_sq)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      have hdecomp : ∀ ω, v ⬝ᵥ φ i ω =
          m_i ω + ∑ l ∈ Finset.Ico k i, G.channelCoeff v (i - l) * (σ l ω * w l ω) := fun ω ↦ by
        have hu_split : (fun t ↦ u t ω) = fun t ↦ 1 * uPast t ω + 1 * uFut t ω := funext fun t ↦ by
          simp only [uPast, uFut, one_mul]
          by_cases htk : t < k
          · have hnot : ¬ (k ≤ t) := by omega
            simp only [htk, hnot, ↓reduceIte, add_zero]
          · have hle : k ≤ t := by omega
            simp only [htk, hle, ↓reduceIte, hu_def t ω]
        rw [show φ i ω = regressorVec n (fun t ↦ uPast t ω) (G.output (fun t ↦ uPast t ω)) i +
          regressorVec n (fun t ↦ uFut t ω) (G.output (fun t ↦ uFut t ω)) i by
            rw [hφ_def i ω, hu_split, G.regressor_add_smul, one_smul, one_smul], dotProduct_add]
        congr 1
        have hfut_split := G.dotProduct_regressor_split v (fun t ↦ uFut t ω) k i
        have hfut_zero : (fun t ↦ if t < k then uFut t ω else 0) = fun _ ↦ 0 := funext fun t ↦ by
          dsimp only [uFut]; by_cases htk : t < k
          · have hnot : ¬ (k ≤ t) := by omega
            simp only [htk, hnot, ↓reduceIte]
          · simp only [htk, ↓reduceIte]
        have hreg_zero : regressorVec n (fun _ ↦ 0) (G.output (fun _ ↦ 0)) i = 0 := by
          have hout0 : G.output (fun _ ↦ 0) = fun _ ↦ 0 := funext fun s ↦ by
            rw [G.output_eq_sum_impulse]; simp
          rw [hout0, regressorVec_zero_signals]
        rw [hfut_zero, hreg_zero, dotProduct_zero, zero_add] at hfut_split
        rw [hfut_split]
        exact Finset.sum_congr rfl fun l hl ↦ by
          simp only [uFut, (Finset.mem_Ico.mp hl).1, ↓reduceIte]
      let term : ℕ → Ω → ℝ := fun l ω ↦ G.channelCoeff v (i - l) * (σ l ω * w l ω)
      have hterm_meas : ∀ l, Measurable[ℋ l] (term l) := fun l ↦
        measurable_const.mul ((hσ_meas l).mul (hw_meas l))
      have hterm_bdd : ∀ l, ∃ C, ∀ ω, |term l ω| ≤ C := fun l ↦
        ⟨|G.channelCoeff v (i - l)| * (σ₀ * wBar), fun ω ↦ by
          dsimp only [term]; rw [abs_mul, abs_mul, abs_of_nonneg (hσ_le l ω).1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hσ_le l ω).2 (hw_bdd l ω) (abs_nonneg _) hσ₀.le) (abs_nonneg _)⟩
      have hsq_expand : (fun ω ↦ (v ⬝ᵥ φ i ω) ^ 2) = (fun ω ↦ m_i ω ^ 2) +
          (fun ω ↦ ∑ l ∈ Finset.Ico k i, 2 * m_i ω * term l ω) +
          (fun ω ↦ ∑ l₁ ∈ Finset.Ico k i, ∑ l₂ ∈ Finset.Ico k i,
            if l₁ = l₂ then term l₁ ω ^ 2 else term l₁ ω * term l₂ ω) := funext fun ω ↦ by
        simp only [Pi.add_apply, hdecomp ω]
        have hsq_sum : (∑ l ∈ Finset.Ico k i, term l ω) ^ 2 =
            ∑ l₁ ∈ Finset.Ico k i, ∑ l₂ ∈ Finset.Ico k i,
              if l₁ = l₂ then term l₁ ω ^ 2 else term l₁ ω * term l₂ ω := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
          split_ifs with heq <;> [rw [heq, sq]; rfl]
        rw [show (m_i ω + ∑ l ∈ Finset.Ico k i, term l ω) ^ 2 =
          m_i ω ^ 2 + 2 * m_i ω * (∑ l ∈ Finset.Ico k i, term l ω) +
            (∑ l ∈ Finset.Ico k i, term l ω) ^ 2 by ring, Finset.mul_sum, hsq_sum]
      have hm2_int : Integrable (fun ω ↦ m_i ω ^ 2) μ := by
        obtain ⟨Cm, hCm⟩ := hm_bdd
        refine integrable_of_bounded
          ((hm_meas.mono (ℋ.le (k - 1)) le_rfl).pow_const 2) (C := max 0 Cm ^ 2) fun ω ↦ ?_
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq'
          (by linarith [abs_nonneg (m_i ω), le_max_left (0 : ℝ) Cm, le_max_right (0 : ℝ) Cm, hCm ω])
          ((hCm ω).trans (le_max_right _ _))
      have hlin_int : ∀ l ∈ Finset.Ico k i, Integrable (fun ω ↦ 2 * m_i ω * term l ω) μ := by
        intro l _; obtain ⟨Cm, hCm⟩ := hm_bdd; obtain ⟨Ct, hCt⟩ := hterm_bdd l
        refine integrable_of_bounded
          ((measurable_const.mul (hm_meas.mono (ℋ.le (k - 1)) le_rfl)).mul
            ((hterm_meas l).mono (ℋ.le l) le_rfl)) (C := 2 * max 0 Cm * max 0 Ct) fun ω ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 := mul_le_mul_of_nonneg_left ((hCm ω).trans (le_max_right (0 : ℝ) Cm))
          (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul h1 ((hCt ω).trans (le_max_right (0 : ℝ) Ct)) (abs_nonneg _) (by positivity)
      have hpair_int : ∀ l₁ ∈ Finset.Ico k i, ∀ l₂ ∈ Finset.Ico k i,
          Integrable (fun ω ↦ if l₁ = l₂ then term l₁ ω ^ 2 else term l₁ ω * term l₂ ω) μ := by
        intro l₁ _ l₂ _; obtain ⟨C₁, hC₁⟩ := hterm_bdd l₁; obtain ⟨C₂, hC₂⟩ := hterm_bdd l₂
        by_cases heq : l₁ = l₂
        · simp only [heq, ↓reduceIte]
          refine integrable_of_bounded
            (((hterm_meas l₂).mono (ℋ.le l₂) le_rfl).pow_const 2) (C := max 0 C₂ ^ 2) fun ω ↦ ?_
          rw [abs_of_nonneg (sq_nonneg (term l₂ ω)), ← sq_abs]
          have hlo : -max 0 C₂ ≤ |term l₂ ω| := by
            linarith [abs_nonneg (term l₂ ω), le_max_left (0 : ℝ) C₂]
          exact sq_le_sq' hlo ((hC₂ ω).trans (le_max_right _ _))
        · simp only [heq, ↓reduceIte]
          refine integrable_of_bounded
            (((hterm_meas l₁).mono (ℋ.le l₁) le_rfl).mul ((hterm_meas l₂).mono (ℋ.le l₂) le_rfl))
            (C := max 0 C₁ * max 0 C₂) fun ω ↦ ?_
          rw [abs_mul]
          exact mul_le_mul ((hC₁ ω).trans (le_max_right _ _)) ((hC₂ ω).trans (le_max_right _ _))
            (abs_nonneg _) (le_max_left _ _)
      have hlin_zero : ∀ l ∈ Finset.Ico k i,
          μ[fun ω ↦ 2 * m_i ω * term l ω | ℋ (k - 1)] =ᵐ[μ] 0 := by
        intro l hl; have hkl : k ≤ l := (Finset.mem_Ico.mp hl).1; obtain ⟨Cm, hCm⟩ := hm_bdd
        rw [show (fun ω ↦ 2 * m_i ω * term l ω) =
          fun ω ↦ (2 * m_i ω * G.channelCoeff v (i - l) * σ l ω) * w l ω from
          funext fun ω ↦ by dsimp only [term]; ring]
        refine condExp_mul_indep_zero hkl
          (((measurable_const.mul (hm_meas.mono (ℋ.mono (by omega)) le_rfl)).mul
            measurable_const).mul (hσ_meas_prev l (by omega)))
          ⟨2 * max 0 Cm * |G.channelCoeff v (i - l)| * σ₀, fun ω ↦ ?_⟩ (hw_meas l)
          ⟨wBar, hw_bdd l⟩ (by simpa only [show l - 1 + 1 = l by omega] using hw_indep (l - 1))
          (hw_mean l)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (hσ_le l ω).1]
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hCm ω).trans (le_max_right (0 : ℝ) Cm))
            (by norm_num : (0 : ℝ) ≤ 2))
          (abs_nonneg (G.channelCoeff v (i - l)))
        exact mul_le_mul h1 (hσ_le l ω).2 (hσ_le l ω).1 (by positivity)
      have hoff_zero : ∀ l₁ ∈ Finset.Ico k i, ∀ l₂ ∈ Finset.Ico k i, l₁ ≠ l₂ →
          μ[fun ω ↦ term l₁ ω * term l₂ ω | ℋ (k - 1)] =ᵐ[μ] 0 := by
        intro l₁ hl₁ l₂ hl₂ hne
        have haux : ∀ a b : ℕ, k ≤ a → a < b →
            μ[fun ω ↦ term a ω * term b ω | ℋ (k - 1)] =ᵐ[μ] 0 := fun a b hka hab ↦ by
          obtain ⟨Ca, hCa⟩ := hterm_bdd a
          rw [show (fun ω ↦ term a ω * term b ω) =
            fun ω ↦ (term a ω * G.channelCoeff v (i - b) * σ b ω) * w b ω from
            funext fun ω ↦ by dsimp only [term]; ring]
          refine condExp_mul_indep_zero (by omega)
            ((((hterm_meas a).mono (ℋ.mono (by omega)) le_rfl).mul measurable_const).mul
              (hσ_meas_prev b (by omega)))
            ⟨max 0 Ca * |G.channelCoeff v (i - b)| * σ₀, fun ω ↦ ?_⟩ (hw_meas b) ⟨wBar, hw_bdd b⟩
            (by simpa only [show b - 1 + 1 = b by omega] using hw_indep (b - 1)) (hw_mean b)
          rw [abs_mul, abs_mul, abs_of_nonneg (hσ_le b ω).1]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right ((hCa ω).trans (le_max_right (0 : ℝ) Ca)) (abs_nonneg _))
            (hσ_le b ω).2 (hσ_le b ω).1 (by positivity)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact haux l₁ l₂ (Finset.mem_Ico.mp hl₁).1 hlt
        · rw [show (fun ω ↦ term l₁ ω * term l₂ ω) = fun ω ↦ term l₂ ω * term l₁ ω from
            funext fun _ ↦ mul_comm _ _]
          exact haux l₂ l₁ (Finset.mem_Ico.mp hl₂).1 hgt
      have hdiag_ge : ∀ l ∈ Finset.Ico k i, ∀ᵐ ω ∂μ,
          G.channelCoeff v (i - l) ^ 2 * (ρ ^ 2 * σ (k - 1) ω ^ 2) ≤
            μ[fun ω' ↦ term l ω' ^ 2 | ℋ (k - 1)] ω := by
        intro l hl
        have hkl := (Finset.mem_Ico.mp hl).1; have hli := (Finset.mem_Ico.mp hl).2
        let g_l : Ω → ℝ := fun ω' ↦ G.channelCoeff v (i - l) ^ 2 * σ l ω' ^ 2
        let f_low : Ω → ℝ := fun ω' ↦ G.channelCoeff v (i - l) ^ 2 * (ρ ^ 2 * σ (k - 1) ω' ^ 2)
        rw [show (fun ω' ↦ term l ω' ^ 2) = fun ω' ↦ g_l ω' * w l ω' ^ 2 from
          funext fun _ ↦ by dsimp only [term, g_l]; ring]
        have hg_meas : Measurable[ℋ (l - 1)] g_l :=
          measurable_const.mul ((hσ_meas_prev l (by omega)).pow_const 2)
        have hg_bdd : ∃ C, ∀ ω, |g_l ω| ≤ C :=
          ⟨G.channelCoeff v (i - l) ^ 2 * σ₀ ^ 2, fun ω ↦ by
            dsimp only [g_l]; rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [(hσ_le l ω).1, hσ₀]) (hσ_le l ω).2) (sq_nonneg _)⟩
        have hsq_eq := condExp_mul_indep_sq_one (g := g_l) hkl hg_meas hg_bdd
          (hw_meas l) ⟨wBar, hw_bdd l⟩
          (by simpa only [show l - 1 + 1 = l by omega] using hw_indep (l - 1)) (hw_var l)
        have hlow_int : Integrable f_low μ := integrable_of_bounded
          (measurable_const.mul (measurable_const.mul
            (((hσ_meas (k - 1)).mono (ℋ.le (k - 1)) le_rfl).pow_const 2)))
          (C := G.channelCoeff v (i - l) ^ 2 * (ρ ^ 2 * σ₀ ^ 2)) fun ω' ↦ by
            dsimp only [f_low]; rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [(hσ_le (k - 1) ω').1, hσ₀]) (hσ_le (k - 1) ω').2)
              (sq_nonneg ρ)) (sq_nonneg _)
        have hhigh_int : Integrable g_l μ := integrable_of_bounded
          (measurable_const.mul (((hσ_meas l).mono (ℋ.le l) le_rfl).pow_const 2))
          (C := G.channelCoeff v (i - l) ^ 2 * σ₀ ^ 2) fun ω' ↦ by
            dsimp only [g_l]; rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [(hσ_le l ω').1, hσ₀]) (hσ_le l ω').2) (sq_nonneg _)
        have hmono := condExp_mono (m := ℋ (k - 1)) hlow_int hhigh_int (ae_of_all _ fun ω' ↦ by
          dsimp only [f_low, g_l]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa only [mul_pow] using sq_le_sq'
            (by linarith [mul_nonneg hρ_pos.le (hσ_le (k - 1) ω').1, (hσ_le l ω').1])
            (hσ_window k l ω' hk (by omega) (by omega)))
        have hlow_sm : StronglyMeasurable[ℋ (k - 1)] f_low :=
          (measurable_const.mul (measurable_const.mul
            ((hσ_meas (k - 1)).pow_const 2))).stronglyMeasurable
        have hself := condExp_of_stronglyMeasurable (ℋ.le (k - 1)) hlow_sm hlow_int
        filter_upwards [hsq_eq, hmono] with ω h1 h2
        rw [h1]; have hself_ω : μ[f_low | ℋ (k - 1)] ω = f_low ω := congrFun hself ω
        dsimp only [f_low] at hself_ω; linarith
      have hadd1 := condExp_add (hm2_int.add (integrable_finsetSum _ hlin_int))
        (integrable_finsetSum _ fun l₁ hl₁ ↦ integrable_finsetSum _ fun l₂ hl₂ ↦
          hpair_int l₁ hl₁ l₂ hl₂) (ℋ (k - 1))
      have hadd2 := condExp_add hm2_int (integrable_finsetSum _ hlin_int) (ℋ (k - 1))
      have hm2_nn : 0 ≤ᵐ[μ] μ[fun ω ↦ m_i ω ^ 2 | ℋ (k - 1)] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hlin_sum := condExp_finset_sum (μ := μ) (mG := ℋ (k - 1)) (Finset.Ico k i)
        (fun l ω ↦ 2 * m_i ω * term l ω) hlin_int
      have hpair_sum1 := condExp_finset_sum (μ := μ) (mG := ℋ (k - 1)) (Finset.Ico k i)
        (fun l₁ ω ↦ ∑ l₂ ∈ Finset.Ico k i,
          if l₁ = l₂ then term l₁ ω ^ 2 else term l₁ ω * term l₂ ω)
        (fun l₁ hl₁ ↦ integrable_finsetSum _ fun l₂ hl₂ ↦ hpair_int l₁ hl₁ l₂ hl₂)
      have hpair_sum2 : ∀ l₁ ∈ Finset.Ico k i,
          μ[fun ω ↦ ∑ l₂ ∈ Finset.Ico k i,
            if l₁ = l₂ then term l₁ ω ^ 2 else term l₁ ω * term l₂ ω | ℋ (k - 1)] =ᵐ[μ]
          fun ω ↦ ∑ l₂ ∈ Finset.Ico k i,
            μ[fun ω' ↦ if l₁ = l₂ then term l₁ ω' ^ 2 else term l₁ ω' * term l₂ ω' |
              ℋ (k - 1)] ω :=
        fun l₁ hl₁ ↦ condExp_finset_sum (Finset.Ico k i) _ fun l₂ hl₂ ↦ hpair_int l₁ hl₁ l₂ hl₂
      have hall_lin := ae_all_finset μ (Finset.Ico k i)
        (fun l ω ↦ μ[fun ω' ↦ 2 * m_i ω' * term l ω' | ℋ (k - 1)] ω = 0) hlin_zero
      have hall_off := ae_all_finset μ (Finset.Ico k i)
        (fun l₁ ω ↦ ∀ l₂ ∈ Finset.Ico k i, l₁ ≠ l₂ →
          μ[fun ω' ↦ term l₁ ω' * term l₂ ω' | ℋ (k - 1)] ω = 0)
        fun l₁ hl₁ ↦ ae_all_finset μ (Finset.Ico k i)
          (fun l₂ ω ↦ l₁ ≠ l₂ → μ[fun ω' ↦ term l₁ ω' * term l₂ ω' | ℋ (k - 1)] ω = 0)
          fun l₂ hl₂ ↦ by
            by_cases hne : l₁ = l₂
            · exact ae_of_all _ fun _ h ↦ (h hne).elim
            · exact (hoff_zero l₁ hl₁ l₂ hl₂ hne).mono fun ω hω _ ↦ hω
      have hall_diag := ae_all_finset μ (Finset.Ico k i)
        (fun l ω ↦ G.channelCoeff v (i - l) ^ 2 * (ρ ^ 2 * σ (k - 1) ω ^ 2) ≤
          μ[fun ω' ↦ term l ω' ^ 2 | ℋ (k - 1)] ω) hdiag_ge
      have hall_p2 := ae_all_finset μ (Finset.Ico k i)
        (fun l₁ ω ↦ μ[fun ω' ↦ ∑ l₂ ∈ Finset.Ico k i,
            if l₁ = l₂ then term l₁ ω' ^ 2 else term l₁ ω' * term l₂ ω' | ℋ (k - 1)] ω =
          ∑ l₂ ∈ Finset.Ico k i,
            μ[fun ω' ↦ if l₁ = l₂ then term l₁ ω' ^ 2 else term l₁ ω' * term l₂ ω' |
              ℋ (k - 1)] ω) hpair_sum2
      rw [hsq_expand]
      filter_upwards [hadd1, hadd2, hm2_nn, hlin_sum, hpair_sum1, hall_lin, hall_off, hall_diag,
        hall_p2] with ω ha1 ha2 hm2 hls hps1 hlin0 hoff0 hdg hp2
      simp only [Pi.add_apply] at ha1 ha2
      have hls0 : μ[fun ω' ↦ ∑ l ∈ Finset.Ico k i, 2 * m_i ω' * term l ω' | ℋ (k - 1)] ω = 0 := by
        rw [hls]; exact Finset.sum_eq_zero fun l hl ↦ hlin0 l hl
      have hps_eq : μ[fun ω' ↦ ∑ l₁ ∈ Finset.Ico k i, ∑ l₂ ∈ Finset.Ico k i,
          if l₁ = l₂ then term l₁ ω' ^ 2 else term l₁ ω' * term l₂ ω' | ℋ (k - 1)] ω =
          ∑ l ∈ Finset.Ico k i, μ[fun ω' ↦ term l ω' ^ 2 | ℋ (k - 1)] ω := by
        rw [hps1]; refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
        rw [hp2 l₁ hl₁, Finset.sum_eq_single l₁]
        · simp
        · intro l₂ hl₂ hne
          simp only [Ne.symm hne, ↓reduceIte]; exact hoff0 l₁ hl₁ l₂ hl₂ (Ne.symm hne)
        · intro hnot; exact (hnot hl₁).elim
      have hge_sum := Finset.sum_le_sum fun l hl ↦ hdg l hl
      have hm2_nonneg : 0 ≤ μ[fun ω' ↦ m_i ω' ^ 2 | ℋ (k - 1)] ω := hm2
      linarith
    have hall_steps := ae_all_finset μ (Finset.Ico k (k + N))
      (fun i ω ↦ ∑ l ∈ Finset.Ico k i,
        G.channelCoeff v (i - l) ^ 2 * (ρ ^ 2 * σ (k - 1) ω ^ 2) ≤
        μ[fun ω' ↦ (v ⬝ᵥ φ i ω') ^ 2 | ℋ (k - 1)] ω) hstep_ae
    have hreindex : ∀ s : ℝ,
        ∑ i ∈ Finset.Ico k (k + N), ∑ l ∈ Finset.Ico k i,
          G.channelCoeff v (i - l) ^ 2 * s =
        (∑ d ∈ Finset.Icc 1 (2 * n), ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2) * s := by
      intro s
      have h1 : ∑ i ∈ Finset.Ico k (k + N), ∑ l ∈ Finset.Ico k i, G.channelCoeff v (i - l) ^ 2 =
          ∑ d ∈ Finset.Icc 1 (2 * n), ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2 := by
        have hstep1 : ∑ i ∈ Finset.Ico k (k + N), ∑ l ∈ Finset.Ico k i,
            G.channelCoeff v (i - l) ^ 2 =
            ∑ i ∈ Finset.Ico k (k + N), ∑ d ∈ Finset.Icc 1 (2 * n),
              if d ≤ i - k then G.channelCoeff v d ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun l _ ↦ i - l) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · intro l₁ hl₁ l₂ hl₂ _; rw [Finset.mem_Ico] at hl₁ hl₂; omega
          · intro d hd; rw [Finset.mem_filter, Finset.mem_Icc] at hd
            exact ⟨i - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have heq : (Finset.Ico k (k + N)).filter (fun i ↦ d ≤ i - k) =
            Finset.Ico (k + d) (k + N) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [heq, Nat.card_Ico]; exact_mod_cast (by omega : k + N - (k + d) = 2 * n + 1 - d)
      simp_rw [← Finset.sum_mul, h1]
    have hv_min : r * (v ⬝ᵥ v) ≤
        ∑ d ∈ Finset.Icc 1 (2 * n), ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2 := by
      by_cases hv0 : v = 0
      · subst hv0; rw [dotProduct_zero, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      · have hvv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          fun h0 ↦ hv0 (funext fun p ↦ mul_self_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0.symm p
              (Finset.mem_univ p)))
        let s := Real.sqrt (v ⬝ᵥ v)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hvv_pos
        let uvec : Fin n ⊕ Fin n → ℝ := s⁻¹ • v
        have huvec_unit : uvec ⬝ᵥ uvec = 1 := by
          simp only [uvec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hs2 : s * s = v ⬝ᵥ v := Real.mul_self_sqrt hvv_pos.le
          field_simp [hs_pos.ne']; linarith
        have hchan_smul : ∀ d, G.channelCoeff uvec d = s⁻¹ * G.channelCoeff v d :=
          fun d ↦ G.channelCoeff_smul s⁻¹ v d
        have hmin_u := hr_min uvec huvec_unit
        rw [show ∑ d ∈ Finset.Icc 1 (2 * n),
          ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff uvec d ^ 2 =
          (v ⬝ᵥ v)⁻¹ * ∑ d ∈ Finset.Icc 1 (2 * n),
            ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [hchan_smul d, mul_pow, inv_pow, Real.sq_sqrt hvv_pos.le]; ring] at hmin_u
        have hmul := mul_le_mul_of_nonneg_left hmin_u hvv_pos.le
        rwa [mul_comm (v ⬝ᵥ v) r, ← mul_assoc, mul_inv_cancel₀ hvv_pos.ne', one_mul] at hmul
    filter_upwards [hquad_ae, hall_steps] with ω hq hs
    rw [hq]
    have hsum_le := Finset.sum_le_sum fun i hi ↦ hs i hi
    rw [hreindex] at hsum_le
    calc c * σ (k - 1) ω ^ 2 * (v ⬝ᵥ v)
        = r * (v ⬝ᵥ v) * (ρ ^ 2 * σ (k - 1) ω ^ 2) := by dsimp only [c]; ring
      _ ≤ (∑ d ∈ Finset.Icc 1 (2 * n), ((2 * n + 1 - d : ℕ) : ℝ) * G.channelCoeff v d ^ 2) *
            (ρ ^ 2 * σ (k - 1) ω ^ 2) :=
          mul_le_mul_of_nonneg_right hv_min (mul_nonneg (sq_nonneg ρ) (sq_nonneg (σ (k - 1) ω)))
      _ ≤ ∑ i ∈ Finset.Ico k (k + N), μ[fun ω' ↦ (v ⬝ᵥ φ i ω') ^ 2 | ℋ (k - 1)] ω := hsum_le
  refine ⟨c, hc_pos, fun k hk ↦ ?_⟩
  let A : Ω → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun ω' ↦
    fisherInfo (fun t ↦ φ t ω') (k + N) - fisherInfo (fun t ↦ φ t ω') k
  have hA_symm : ∀ p q,
      μ[fun ω' ↦ A ω' p q | ℋ (k - 1)] =ᵐ[μ] μ[fun ω' ↦ A ω' q p | ℋ (k - 1)] := fun p q ↦
    condExp_congr_ae (ae_of_all _ fun ω' ↦ by
      have hH : (A ω')ᴴ = A ω' := (fisherInfo_isHermitian (fun t ↦ φ t ω') (k + N)).sub
        (fisherInfo_isHermitian (fun t ↦ φ t ω') k)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
      simpa only [Matrix.transpose_apply] using congrFun (congrFun hH q) p)
  have hsymm_all : ∀ᵐ ω ∂μ, (condExpMatrix μ (ℋ (k - 1)) A ω).IsHermitian := by
    filter_upwards [ae_all_iff.mpr fun pq : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) ↦
      hA_symm pq.1 pq.2] with ω hω
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p q; exact hω (q, p)
  have hrat_all : ∀ᵐ ω ∂μ, ∀ q : Fin n ⊕ Fin n → ℚ,
      c * σ (k - 1) ω ^ 2 * ((fun i ↦ (q i : ℝ)) ⬝ᵥ (fun i ↦ (q i : ℝ))) ≤
        (fun i ↦ (q i : ℝ)) ⬝ᵥ (condExpMatrix μ (ℋ (k - 1)) A ω *ᵥ (fun i ↦ (q i : ℝ))) :=
    ae_all_iff.mpr fun q ↦ hvec_bound k hk (fun i ↦ (q i : ℝ))
  filter_upwards [hsymm_all, hrat_all] with ω hsymm hrat
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm.sub (isHermitian_smul_real Matrix.isHermitian_one _), fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hcoord : ∀ i : Fin n ⊕ Fin n, ∃ r : ℕ → ℚ,
      Tendsto (fun m ↦ (r m : ℝ)) atTop (𝓝 (v i)) := fun i ↦ by
    have hex : ∀ m : ℕ, ∃ q : ℚ, |v i - (q : ℝ)| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (v i) hpos)
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose r hr using hex
    refine ⟨r, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hr m).trans ((inv_lt_comm₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) hε).mpr
      (hM.trans (by exact_mod_cast Nat.lt_succ_of_le hm)))
  choose r hr using hcoord
  have hq : Tendsto (fun m i ↦ (r i m : ℝ)) atTop (𝓝 v) := tendsto_pi_nhds.mpr hr
  have hcont_dot : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ x ⬝ᵥ x) :=
    continuous_sum_fin Finset.univ _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
  have hcont_quad : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦
      x ⬝ᵥ (condExpMatrix μ (ℋ (k - 1)) A ω *ᵥ x)) :=
    continuous_sum_fin Finset.univ _ fun i _ ↦ (continuous_apply i).mul
      (continuous_sum_fin Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j))
  exact le_of_tendsto_of_tendsto (((hcont_dot.tendsto v).comp hq).const_mul _)
    ((hcont_quad.tendsto v).comp hq) (Eventually.of_forall fun m ↦ hrat fun i ↦ r i m)

end SelfRegulatingBound

end Papers.arxiv_2610_12353
