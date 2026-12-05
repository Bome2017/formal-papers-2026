module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjiao Zhu, Xianchao Xiu, Yongyang Xiong,
   Wanquan Liu, "An Alternating Minimization Algorithm for Federated Sparse Orthogonal
   Nonnegative Matrix Factorization", arXiv:2610.21455 (v1), https://arxiv.org/abs/2610.21455.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21455.AlgorithmSetup

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Client Drift Bound, Drift-Correction Recursion, and Auxiliary Lyapunov Function

Formalizes Lemmas 2 and 3 (and their Appendices A.1 and A.2 proofs) together with the virtual
proximal subgradients, drift discrepancy `C_s`, basis step energy `A_s`, global `V`-stationarity
residual `R_V^s`, and auxiliary Lyapunov function `Φ^s` of
*An Alternating Minimization Algorithm for Federated Sparse Orthogonal Nonnegative Matrix
Factorization* (`arXiv:2610.21455v1`, Section 3.4 and Appendices A.1–A.2).

## Main declarations

- `Papers.«arxiv-2610.21455».FedSONMFSeq.Vpgd`,
  `Papers.«arxiv-2610.21455».FedSONMFSeq.vpgdSubgrad`,
  `Papers.«arxiv-2610.21455».FedSONMFSeq.vtildeSubgrad`: exact proximal reference iterates and
  canonical proximal subgradients in `\partial h`.
- `Papers.«arxiv-2610.21455».HasBoundedAnalysisProxSubgrad`: Assumption 3 subgradient norm bound
  for the virtual proximal evaluations used in Appendix A.1.
- `Papers.«arxiv-2610.21455».FedSONMFSeq.driftCs`,
  `Papers.«arxiv-2610.21455».FedSONMFSeq.basisAs`,
  `Papers.«arxiv-2610.21455».FedSONMFSeq.resV`,
  `Papers.«arxiv-2610.21455».FedSONMFSeq.lyapunov`: auxiliary convergence quantities `C_s`, `A_s`,
  `R_V^s`, and `Φ^s`.
- `Papers.«arxiv-2610.21455».local_drift_bound`,
  `Papers.«arxiv-2610.21455».avg_local_drift_bound`: Lemma 2 (`\label{LeA.12}`) client `V`-drift
  bound proved via discrete Grönwall recursion and `exp (2 / 5) < 3 / 2`.
- `Papers.«arxiv-2610.21455».lambda_recursion`,
  `Papers.«arxiv-2610.21455».lambda_recursion_expanded`: Lemma 3 (`\label{LeA.21}`) recursion for
  the client drift-correction discrepancy `C_{s+1}`.

## Source correspondence

Read against `JOTA.tex` (`arXiv:2610.21455v1`):

- `Lemma 2` (`\label{LeA.12}`, L714–733, Appendix A.1 L1410–1549): `local_drift_bound`,
  `avg_local_drift_bound`.
- `Lemma 3` (`\label{LeA.21}`, L738–746, Appendix A.2 L1551–1622): `lambda_recursion`,
  `lambda_recursion_expanded`.
- `\eqref{finalauxiliaryfunction}`–`\eqref{defRVS}` (L786–799): `FedSONMFSeq.lyapunov`,
  `FedSONMFSeq.driftCs`, `FedSONMFSeq.basisAs`, `FedSONMFSeq.resV`.

All proofs use standard Lean axioms. See `README.md#formalization-notes` for notes on
Assumption 3 vs. Appendix A.1 virtual proximal evaluations.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section AlgebraicInequalities

/-- Squared norm of a sum: `‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2`. -/
theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (A B : E) :
    ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have htri : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
  have hsq : 0 ≤ (‖A‖ - ‖B‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (A + B)]

/-- Three-term squared norm bound: `‖A + B + C‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 4 * ‖B‖ ^ 2 + 4 * ‖C‖ ^ 2`. -/
theorem norm_add_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (A B C : E) :
    ‖A + B + C‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 4 * ‖B‖ ^ 2 + 4 * ‖C‖ ^ 2 := by
  rw [add_assoc]
  calc ‖A + (B + C)‖ ^ 2
      ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B + C‖ ^ 2 := norm_add_sq_le_two A (B + C)
    _ ≤ 2 * ‖A‖ ^ 2 + 2 * (2 * ‖B‖ ^ 2 + 2 * ‖C‖ ^ 2) := by
        linarith [norm_add_sq_le_two B C]
    _ = 2 * ‖A‖ ^ 2 + 4 * ‖B‖ ^ 2 + 4 * ‖C‖ ^ 2 := by ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have dinner : ∀ i : ι,
      ∑ j ∈ s, (a i - a j) ^ 2 =
        (s.card : ℝ) * a i ^ 2 + (∑ j ∈ s, a j ^ 2) - 2 * a i * ∑ j ∈ s, a j := by
    intro i
    have hexp : ∑ j ∈ s, (a i - a j) ^ 2 =
        ∑ j ∈ s, ((a i ^ 2 + a j ^ 2) - 2 * a i * a j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hmul : ∑ i ∈ s, 2 * a i * ∑ j ∈ s, a j = 2 * (∑ i ∈ s, a i) ^ 2 := by
    have h1 : ∑ i ∈ s, 2 * a i * ∑ j ∈ s, a j =
        (∑ i ∈ s, 2 * a i) * ∑ j ∈ s, a j := (Finset.sum_mul _ _ _).symm
    rw [h1, ← Finset.mul_sum]
    ring
  have houter : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
    simp_rw [dinner]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hmul]
    ring
  linarith

/-- Finite Cauchy–Schwarz / Jensen norm-squared inequality:
`‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (sq_sum_le_card_mul_sum_sq s fun i ↦ ‖f i‖)

private lemma sum_sq_sub_avg_le_real {m : ℕ} (y : Fin m → ℝ) :
    ∑ p : Fin m, (y p - (m : ℝ)⁻¹ * ∑ q : Fin m, y q) ^ 2 ≤ ∑ p : Fin m, y p ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set ybar : ℝ := (m : ℝ)⁻¹ * ∑ q : Fin m, y q
    have hsum_y : ∑ p : Fin m, y p = (m : ℝ) * ybar := by
      dsimp [ybar]
      field_simp [hm_ne]
    have hexp : ∑ p : Fin m, (y p - ybar) ^ 2 = (∑ p : Fin m, y p ^ 2) - (m : ℝ) * ybar ^ 2 := by
      have hterm : ∑ p : Fin m, (y p - ybar) ^ 2 =
          ∑ p : Fin m, ((y p ^ 2 + ybar ^ 2) - 2 * ybar * y p) :=
        Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_y]
      ring
    linarith [mul_nonneg hm_nn (sq_nonneg ybar)]

private lemma matrix_frobenius_norm_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Frobenius-norm empirical variance bound on `Matrix ι κ ℝ`:
`∑ p : Fin m, ‖Y p - m⁻¹ • ∑ q, Y q‖ ^ 2 ≤ ∑ p : Fin m, ‖Y p‖ ^ 2`. -/
theorem sum_norm_sub_avg_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m : ℕ} (Y : Fin m → Matrix ι κ ℝ) :
    ∑ p : Fin m, ‖Y p - (m : ℝ)⁻¹ • ∑ q : Fin m, Y q‖ ^ 2 ≤ ∑ p : Fin m, ‖Y p‖ ^ 2 := by
  simp_rw [matrix_frobenius_norm_sq_eq]
  rw [Finset.sum_comm]
  have hrhs : ∑ p : Fin m, ∑ i : ι, ∑ j : κ, Y p i j ^ 2 =
      ∑ i : ι, ∑ j : κ, ∑ p : Fin m, Y p i j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hlhs : ∑ i : ι, ∑ p : Fin m, ∑ j : κ, (Y p - (m : ℝ)⁻¹ • ∑ q : Fin m, Y q) i j ^ 2 =
      ∑ i : ι, ∑ j : κ, ∑ p : Fin m, (Y p i j - (m : ℝ)⁻¹ * ∑ q : Fin m, Y q i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    sum_sq_sub_avg_le_real fun p ↦ Y p i j

/-- Numerical bound `Real.exp (2 / 5) < 3 / 2` used in the discrete Grönwall drift estimate. -/
theorem exp_two_fifths_lt_three_halves : Real.exp (2 / 5) < 3 / 2 := by
  have hexp5 : Real.exp (2 / 5) ^ 5 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have he1 : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hpow5 : Real.exp (2 / 5) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
    rw [hexp5]
    nlinarith
  by_contra! hge
  have hle : (3 / 2 : ℝ) ^ 5 ≤ Real.exp (2 / 5) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hge 5
  linarith

/-- Discrete Grönwall inequality for `S (k + 1) - S k ≤ c * S k + B + E k` with `S 0 = 0`. -/
theorem discrete_gronwall_range {S E : ℕ → ℝ} {c B : ℝ} {K : ℕ}
    (hS0 : S 0 = 0) (hc : 0 ≤ c) (hB : 0 ≤ B) (hE : ∀ k < K, 0 ≤ E k)
    (hstep : ∀ k < K, S (k + 1) - S k ≤ c * S k + B + E k) :
    S K ≤ (1 + c) ^ K * ((K : ℝ) * B + ∑ k ∈ Finset.range K, E k) := by
  induction K with
  | zero =>
    simp [hS0]
  | succ K ih =>
    have ihK := ih (fun k hk ↦ hE k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hK := hstep K (Nat.lt_succ_self K)
    have hrec : S (K + 1) ≤ (1 + c) * S K + (B + E K) := by linarith
    have hmul : (1 + c) * S K ≤
        (1 + c) ^ (K + 1) * ((K : ℝ) * B + ∑ k ∈ Finset.range K, E k) := by
      have h1 : (1 + c) * S K ≤
          (1 + c) * ((1 + c) ^ K * ((K : ℝ) * B + ∑ k ∈ Finset.range K, E k)) :=
        mul_le_mul_of_nonneg_left ihK (by linarith)
      rwa [pow_succ', mul_assoc]
    have h1pow : 1 ≤ (1 + c) ^ (K + 1) := one_le_pow₀ (by linarith)
    have hBE_nn : 0 ≤ B + E K := add_nonneg hB (hE K (Nat.lt_succ_self K))
    have hBE : B + E K ≤ (1 + c) ^ (K + 1) * (B + E K) :=
      le_mul_of_one_le_left hBE_nn h1pow
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    calc S (K + 1)
        ≤ (1 + c) ^ (K + 1) * ((K : ℝ) * B + ∑ k ∈ Finset.range K, E k) +
            (1 + c) ^ (K + 1) * (B + E K) := by linarith
      _ = (1 + c) ^ (K + 1) * (((K : ℝ) + 1) * B + (∑ k ∈ Finset.range K, E k + E K)) := by ring

private lemma one_add_pow_pred_le_three_halves {c : ℝ} {τ : ℕ}
    (hc : 0 ≤ c) (hcτ : c * (τ : ℝ) ≤ 2 / 5) :
    (1 + c) ^ (τ - 1) ≤ 3 / 2 := by
  have h1c : 1 ≤ 1 + c := by linarith
  have hexp_c : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  calc (1 + c) ^ (τ - 1)
      ≤ (1 + c) ^ τ := pow_le_pow_right₀ h1c (Nat.sub_le τ 1)
    _ ≤ Real.exp c ^ τ := pow_le_pow_left₀ (by linarith) hexp_c τ
    _ = Real.exp ((τ : ℝ) * c) := (Real.exp_nat_mul c τ).symm
    _ ≤ Real.exp (2 / 5) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 3 / 2 := exp_two_fifths_lt_three_halves.le

private lemma sum_range_sub_one_eq (τ : ℕ) :
    ∑ k ∈ Finset.range τ, ((τ : ℝ) - (k : ℝ) - 1) = (τ : ℝ) * ((τ : ℝ) - 1) / 2 := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hsum : ∑ k ∈ Finset.range τ, ((τ : ℝ) + 1 - (k : ℝ) - 1) =
        ∑ k ∈ Finset.range τ, (((τ : ℝ) - (k : ℝ) - 1) + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

end AlgebraicInequalities

section ProximalSubgradientsAndLyapunov

namespace FedSONMFSeq

variable {m : ℕ} {d : Fin m → ℕ} {r n : ℕ} (seq : FedSONMFSeq m d r n)

/-- Step-`k` exact proximal gradient reference iterate
`\widetilde{V}_{pgd}^{s,k} = P_{(k+1)α μ}(V^s - (k+1)α H^s)`. -/
def Vpgd (s k : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  sparseNonnegProx seq.μ (((k : ℝ) + 1) * seq.α)
    (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s)

/-- Definitional formula for `FedSONMFSeq.Vpgd`. -/
theorem Vpgd_def (s k : ℕ) :
    seq.Vpgd s k = sparseNonnegProx seq.μ (((k : ℝ) + 1) * seq.α)
      (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s) := (rfl)

/-- Proximal subgradient `\widetilde{\nabla} h(\widetilde{V}_{pgd}^{s,k})`. -/
def vpgdSubgrad (s k : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  proxRowSubgrad seq.μ (((k : ℝ) + 1) * seq.α)
    (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s)

/-- Definitional formula for `FedSONMFSeq.vpgdSubgrad`. -/
theorem vpgdSubgrad_def (s k : ℕ) :
    seq.vpgdSubgrad s k = proxRowSubgrad seq.μ (((k : ℝ) + 1) * seq.α)
      (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s) := (rfl)

/-- Proximal subgradient `\widetilde{\nabla} h(\widetilde{V}^{s+1})`. -/
def vtildeSubgrad (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  proxRowSubgrad seq.μ seq.ηTilde (seq.V s - seq.ηTilde • seq.H_global s)

/-- Definitional formula for `FedSONMFSeq.vtildeSubgrad`. -/
theorem vtildeSubgrad_def (s : ℕ) :
    seq.vtildeSubgrad s =
      proxRowSubgrad seq.μ seq.ηTilde (seq.V s - seq.ηTilde • seq.H_global s) := (rfl)

private lemma sparseNonnegProx_sub_eq_neg_smul {μ η : ℝ} (hη : 0 < η)
    (V H : Matrix (Fin r) (Fin n) ℝ) :
    sparseNonnegProx μ η (V - η • H) - V =
      -(η • (Matrix.of (proxRowSubgrad μ η (V - η • H)) + H)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.of_apply, proxRowSubgrad_def, smul_eq_mul]
  field_simp [hη.ne']
  ring

/-- Subdifferential membership
`\widetilde{\nabla} h(\widetilde{V}^{s+1}) ∈ \partial h(\widetilde{V}^{s+1})`. -/
theorem vtildeSubgrad_mem_subdifferential (hμ : 0 ≤ seq.μ) (hη : 0 < seq.ηTilde) (s : ℕ) :
    seq.vtildeSubgrad s ∈
      TauCeti.subdifferential (Matrix.frobeniusBilin (Fin r) (Fin n))
        (sparseNonnegReg seq.μ) (seq.Vtilde s) := by
  rw [vtildeSubgrad_def, seq.Vtilde_def]
  exact proxRowSubgrad_mem_subdifferential hμ hη _

/-- Subdifferential membership
`\widetilde{\nabla} h(\widetilde{V}_{pgd}^{s,k}) ∈ \partial h(\widetilde{V}_{pgd}^{s,k})`. -/
theorem vpgdSubgrad_mem_subdifferential (hμ : 0 ≤ seq.μ) (hα : 0 < seq.α) (s k : ℕ) :
    seq.vpgdSubgrad s k ∈
      TauCeti.subdifferential (Matrix.frobeniusBilin (Fin r) (Fin n))
        (sparseNonnegReg seq.μ) (seq.Vpgd s k) := by
  have hstep : 0 < ((k : ℝ) + 1) * seq.α := mul_pos (by positivity) hα
  rw [vpgdSubgrad_def, Vpgd_def]
  exact proxRowSubgrad_mem_subdifferential hμ hstep _

/-- Optimality displacement identity
`\widetilde{V}^{s+1} - V^s = -\tilde{η} (\widetilde{\nabla} h(\widetilde{V}^{s+1}) + H^s)`. -/
theorem Vtilde_sub_V_eq (hη : 0 < seq.ηTilde) (s : ℕ) :
    seq.Vtilde s - seq.V s = -(seq.ηTilde • (seq.vtildeSubgrad s + seq.H_global s)) := by
  have heq : seq.vtildeSubgrad s =
      Matrix.of (proxRowSubgrad seq.μ seq.ηTilde (seq.V s - seq.ηTilde • seq.H_global s)) := by
    ext i j; rw [vtildeSubgrad_def]; rfl
  rw [seq.Vtilde_def, heq]
  exact sparseNonnegProx_sub_eq_neg_smul hη (seq.V s) (seq.H_global s)

/-- Optimality displacement identity for `\widetilde{V}_{pgd}^{s,k}`:
`\widetilde{V}_{pgd}^{s,k} - V^s = -(k+1)α (\widetilde{\nabla} h(\widetilde{V}_{pgd}^{s,k}) + H^s)`.
-/
theorem Vpgd_sub_V_eq (hα : 0 < seq.α) (s k : ℕ) :
    seq.Vpgd s k - seq.V s =
      -((((k : ℝ) + 1) * seq.α) • (seq.vpgdSubgrad s k + seq.H_global s)) := by
  have hstep : 0 < ((k : ℝ) + 1) * seq.α := mul_pos (by positivity) hα
  have heq : seq.vpgdSubgrad s k = Matrix.of (proxRowSubgrad seq.μ (((k : ℝ) + 1) * seq.α)
      (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s)) := by
    ext i j; rw [vpgdSubgrad_def]; rfl
  rw [Vpgd_def, heq]
  exact sparseNonnegProx_sub_eq_neg_smul hstep (seq.V s) (seq.H_global s)

/-- Squared norm identity for `\widetilde{V}^{s+1} - V^s`:
`‖\widetilde{V}^{s+1} - V^s‖^2 = \tilde{η}^2 ‖\widetilde{\nabla} h(\widetilde{V}^{s+1}) + H^s‖^2`.
-/
theorem norm_Vtilde_sub_V_sq_eq (hη : 0 < seq.ηTilde) (s : ℕ) :
    ‖seq.Vtilde s - seq.V s‖ ^ 2 =
      seq.ηTilde ^ 2 * ‖seq.vtildeSubgrad s + seq.H_global s‖ ^ 2 := by
  rw [seq.Vtilde_sub_V_eq hη s, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]

/-- Client drift-correction discrepancy `C_s = m⁻¹ ∑_p ‖Λ_p^s - Λ_a^s‖_F^2`. -/
def driftCs (s : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2

/-- Definitional formula for `FedSONMFSeq.driftCs`. -/
theorem driftCs_def (s : ℕ) :
    seq.driftCs s = (m : ℝ)⁻¹ * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 := (rfl)

/-- `0 ≤ seq.driftCs s`. -/
theorem driftCs_nonneg (s : ℕ) : 0 ≤ seq.driftCs s := by
  rw [driftCs_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Weighted local basis step energy `A_s = m⁻¹ ∑_p ∑_{k=0}^{τ-1} L_{3,p}^2 ‖ΔU_p^{s,k}‖_F^2`. -/
def basisAs (s : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
    localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2

/-- Definitional formula for `FedSONMFSeq.basisAs`. -/
theorem basisAs_def (s : ℕ) :
    seq.basisAs s = (m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
      localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := (rfl)

/-- `0 ≤ seq.basisAs s`. -/
theorem basisAs_nonneg (s : ℕ) : 0 ≤ seq.basisAs s := by
  rw [basisAs_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Global `V`-stationarity residual
`R_V^s = ‖\widetilde{\nabla} h(\widetilde{V}^{s+1}) + ∇_V f(\{U_p^{s,0}\}, V^s)‖_F^2`. -/
def resV (s : ℕ) : ℝ :=
  ‖seq.vtildeSubgrad s + seq.H_global s‖ ^ 2

/-- Definitional formula for `FedSONMFSeq.resV`. -/
theorem resV_def (s : ℕ) :
    seq.resV s = ‖seq.vtildeSubgrad s + seq.H_global s‖ ^ 2 := (rfl)

/-- `0 ≤ seq.resV s`. -/
theorem resV_nonneg (s : ℕ) : 0 ≤ seq.resV s :=
  sq_nonneg _

/-- Squared virtual step norm in terms of `resV`:
`‖\widetilde{V}^{s+1} - V^s‖_F^2 = \tilde{η}^2 R_V^s`. -/
theorem norm_Vtilde_sub_V_sq_eq_resV (hη : 0 < seq.ηTilde) (s : ℕ) :
    ‖seq.Vtilde s - seq.V s‖ ^ 2 = seq.ηTilde ^ 2 * seq.resV s := by
  rw [seq.norm_Vtilde_sub_V_sq_eq hη s, resV_def]

/-- Auxiliary Lyapunov function
`Φ^s = F(\{U_p^{s,0}\}, V^s) - F^\star + \tilde{η}⁻¹ C_s`. -/
def lyapunov (s : ℕ) : ℝ :=
  globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V s) - optimalValue r n seq.X seq.μ +
    seq.ηTilde⁻¹ * seq.driftCs s

/-- Definitional formula for `FedSONMFSeq.lyapunov`. -/
theorem lyapunov_def (s : ℕ) :
    seq.lyapunov s =
      globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V s) - optimalValue r n seq.X seq.μ +
        seq.ηTilde⁻¹ * seq.driftCs s := (rfl)

/-- `0 ≤ seq.lyapunov s` for `1 ≤ s` along a trajectory satisfying `IsAlg2Trajectory`. -/
theorem lyapunov_nonneg (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    0 ≤ seq.lyapunov s := by
  rw [lyapunov_def]
  have hopt : optimalValue r n seq.X seq.μ ≤
      globalObj seq.X seq.μ (fun p ↦ seq.U p s 0) (seq.V s) :=
    optimalValue_le_globalObj seq.X htraj.μ_pos.le (fun p ↦ htraj.U_mem p s 0 hs (Nat.zero_le _))
      (htraj.V_mem_nonneg hs)
  have hdrift : 0 ≤ seq.ηTilde⁻¹ * seq.driftCs s :=
    mul_nonneg (inv_nonneg.2 htraj.ηTilde_pos.le) (seq.driftCs_nonneg s)
  linarith

/-- Telescoping identity `U_p^{s, K} - U_p^{s, 0} = ∑_{j=0}^{K-1} ΔU_p^{s, j}`. -/
theorem U_sub_zero_eq_sum_ΔU (p : Fin m) (s K : ℕ) :
    seq.U p s K - seq.U p s 0 = ∑ j ∈ Finset.range K, seq.ΔU p s j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, seq.ΔU_def]
    abel

private lemma sum_range_add_one_eq (τ : ℕ) :
    ∑ k ∈ Finset.range τ, ((k : ℝ) + 1) = (τ : ℝ) * ((τ : ℝ) + 1) / 2 := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Round cumulative `U`-drift bound:
`∑_{k=0}^{τ-1} ‖U_p^{s, k+1} - U_p^{s, 0}‖_F^2 ≤ (τ (τ + 1) / 2) ∑_{l=0}^{τ-1} ‖ΔU_p^{s, l}‖_F^2`.
-/
theorem sum_norm_U_sub_zero_sq_le (p : Fin m) (s : ℕ) :
    ∑ k ∈ Finset.range seq.τ, ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 ≤
      ((seq.τ : ℝ) * ((seq.τ : ℝ) + 1) / 2) *
        ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 := by
  have hk_le : ∀ k ∈ Finset.range seq.τ,
      ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2 ≤
        ((k : ℝ) + 1) * ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 := by
    intro k hk
    have hk1_le : k + 1 ≤ seq.τ := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
    rw [seq.U_sub_zero_eq_sum_ΔU p s (k + 1)]
    have hcs := norm_sum_sq_le_card_mul_sum (Finset.range (k + 1)) (seq.ΔU p s)
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
    have hsub : ∑ l ∈ Finset.range (k + 1), ‖seq.ΔU p s l‖ ^ 2 ≤
        ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk1_le) fun _ _ _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  calc ∑ k ∈ Finset.range seq.τ, ‖seq.U p s (k + 1) - seq.U p s 0‖ ^ 2
      ≤ ∑ k ∈ Finset.range seq.τ,
          ((k : ℝ) + 1) * ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 :=
        Finset.sum_le_sum hk_le
    _ = ((seq.τ : ℝ) * ((seq.τ : ℝ) + 1) / 2) *
          ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 := by
        rw [← Finset.sum_mul, sum_range_add_one_eq]

end FedSONMFSeq

/-- Proximal subgradient norm bound applied to the virtual exact proximal evaluations
`\widetilde{V}^{s+1}` and `\widetilde{V}_{pgd}^{s,k}`. -/
def HasBoundedAnalysisProxSubgrad {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (ch : ℝ) : Prop :=
  0 < ch ∧
    (∀ s, 1 ≤ s → ‖seq.vtildeSubgrad s‖ ≤ ch) ∧
    (∀ s k, 1 ≤ s → k < seq.τ → ‖seq.vpgdSubgrad s k‖ ≤ ch)

/-- Definitional formula for `HasBoundedAnalysisProxSubgrad`. -/
theorem hasBoundedAnalysisProxSubgrad_def {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (ch : ℝ) :
    HasBoundedAnalysisProxSubgrad seq ch =
      (0 < ch ∧
        (∀ s, 1 ≤ s → ‖seq.vtildeSubgrad s‖ ≤ ch) ∧
        (∀ s k, 1 ≤ s → k < seq.τ → ‖seq.vpgdSubgrad s k‖ ≤ ch)) := (rfl)

/-- Membership characterization for `HasBoundedAnalysisProxSubgrad`. -/
@[simp]
theorem hasBoundedAnalysisProxSubgrad_iff {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ} :
    HasBoundedAnalysisProxSubgrad seq ch ↔
      0 < ch ∧
        (∀ s, 1 ≤ s → ‖seq.vtildeSubgrad s‖ ≤ ch) ∧
        (∀ s k, 1 ≤ s → k < seq.τ → ‖seq.vpgdSubgrad s k‖ ≤ ch) := Iff.rfl

/-- Positivity of `ch` under `HasBoundedAnalysisProxSubgrad`. -/
theorem HasBoundedAnalysisProxSubgrad.ch_pos {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ} (hch : HasBoundedAnalysisProxSubgrad seq ch) :
    0 < ch :=
  hch.1

/-- Bound `‖seq.vtildeSubgrad s‖ ≤ ch` under `HasBoundedAnalysisProxSubgrad` (`1 ≤ s`). -/
theorem HasBoundedAnalysisProxSubgrad.norm_vtildeSubgrad_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ} (hch : HasBoundedAnalysisProxSubgrad seq ch)
    {s : ℕ} (hs : 1 ≤ s) :
    ‖seq.vtildeSubgrad s‖ ≤ ch :=
  hch.2.1 s hs

/-- Bound `‖seq.vpgdSubgrad s k‖ ≤ ch` under `HasBoundedAnalysisProxSubgrad`
(`1 ≤ s`, `k < seq.τ`). -/
theorem HasBoundedAnalysisProxSubgrad.norm_vpgdSubgrad_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ} (hch : HasBoundedAnalysisProxSubgrad seq ch)
    {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    ‖seq.vpgdSubgrad s k‖ ≤ ch :=
  hch.2.2 s k hs hk

end ProximalSubgradientsAndLyapunov

section DriftAndLambdaProofs

private structure Alg2TrajFacts {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) : Prop where
  hm : 0 < m
  hτ : 1 ≤ seq.τ
  hα : 0 < seq.α
  hηg : 0 < seq.ηg
  hμ : 0 < seq.μ
  U_round : ∀ p s, 1 ≤ s → seq.U p (s + 1) 0 = seq.U p s seq.τ
  Vloc_zero : ∀ p s, 1 ≤ s → seq.Vloc p s 0 = seq.V s
  Vloc_succ : ∀ p s k, 1 ≤ s → k < seq.τ →
    seq.Vloc p s (k + 1) =
      sparseNonnegProx seq.μ (((k : ℝ) + 1) * seq.α) (seq.Vhat p s (k + 1))

private lemma alg2TrajFacts_of_trajectory {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) :
    Alg2TrajFacts seq :=
  ⟨htraj.m_pos, htraj.tau_pos, htraj.α_pos, htraj.ηg_pos, htraj.μ_pos,
    fun p _ hs ↦ htraj.U_succ_zero p hs, fun p _ hs ↦ htraj.Vloc_zero_eq p hs,
    fun p _ _ hs hk ↦ htraj.Vloc_step_eq p hs hk⟩

private lemma U_sub_eq_sum_Ico_ΔU {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (p : Fin m) (s a b : ℕ) (hab : a ≤ b) :
    seq.U p s b - seq.U p s a = ∑ j ∈ Finset.Ico a b, seq.ΔU p s j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih, seq.ΔU_def]
    abel

private lemma eight_tau_sq_alpha_sq_L2_sq_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (hα : 0 < seq.α) (hηg : 0 < seq.ηg) (hτ : 1 ≤ seq.τ)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) :
    (8 * (seq.τ : ℝ) * seq.α ^ 2 * L2 ^ 2) * (seq.τ : ℝ) ≤ 2 / 5 := by
  have hsqrt_pos : 0 < Real.sqrt 20 := Real.sqrt_pos.2 (by norm_num)
  have hL2_pos : 0 < L2 := L2_pos
  have hdenom_pos : 0 < Real.sqrt 20 * L2 := mul_pos hsqrt_pos hL2_pos
  have hτ_pos : (0 : ℝ) < seq.τ := Nat.cast_pos.2 hτ
  have hmul_le : seq.ηTilde * (Real.sqrt 20 * L2) ≤ seq.ηg :=
    (le_div_iff₀ hdenom_pos).1 hη
  rw [seq.ηTilde_def] at hmul_le
  have hprod_le : seq.ηg * (Real.sqrt 20 * (seq.α * (seq.τ : ℝ) * L2)) ≤ seq.ηg * 1 := by
    linarith
  have hstep_le : Real.sqrt 20 * (seq.α * (seq.τ : ℝ) * L2) ≤ 1 :=
    le_of_mul_le_mul_left hprod_le hηg
  have hstep_nn : 0 ≤ Real.sqrt 20 * (seq.α * (seq.τ : ℝ) * L2) := by positivity
  have hsq : (Real.sqrt 20 * (seq.α * (seq.τ : ℝ) * L2)) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ hstep_nn hstep_le 2
  have h20 : 20 * (seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2) ≤ 1 := by
    have hrew : (Real.sqrt 20 * (seq.α * (seq.τ : ℝ) * L2)) ^ 2 =
        Real.sqrt 20 ^ 2 * (seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2) := by ring
    rw [hrew, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  linarith

private lemma single_step_client_drift_bound {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hf : Alg2TrajFacts seq)
    (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (p : Fin m) {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    ‖seq.Vloc p s (k + 1) - seq.V s‖ ^ 2 ≤
      8 * (seq.τ : ℝ) * seq.α ^ 2 * L2 ^ 2 *
        (∑ l ∈ Finset.range (k + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2) +
      (4 * ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
        16 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * ch ^ 2 +
        4 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * seq.resV s) +
      8 * ((k : ℝ) + 1) * seq.α ^ 2 * localUGradLip (seq.X p) ^ 2 *
        ∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2 := by
  have hα_pos : 0 < seq.α := hf.hα
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_le_τ : (k : ℝ) + 1 ≤ (seq.τ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hτ_pos : (0 : ℝ) < seq.τ := Nat.cast_pos.2 hf.hτ
  have hηk_pos : 0 < ((k : ℝ) + 1) * seq.α := mul_pos hk1_pos hα_pos
  have hsplit : ‖seq.Vloc p s (k + 1) - seq.V s‖ ^ 2 ≤
      2 * ‖seq.Vloc p s (k + 1) - seq.Vpgd s k‖ ^ 2 +
        2 * ‖seq.Vpgd s k - seq.V s‖ ^ 2 := by
    have heq : seq.Vloc p s (k + 1) - seq.V s =
        (seq.Vloc p s (k + 1) - seq.Vpgd s k) + (seq.Vpgd s k - seq.V s) := by abel
    rw [heq]
    exact norm_add_sq_le_two _ _
  have hch_iff := hasBoundedAnalysisProxSubgrad_iff.1 hch
  have hnorm_sub_g : ‖seq.vpgdSubgrad s k - seq.vtildeSubgrad s‖ ^ 2 ≤ 4 * ch ^ 2 := by
    have htri : ‖seq.vpgdSubgrad s k - seq.vtildeSubgrad s‖ ≤ 2 * ch := by
      calc ‖seq.vpgdSubgrad s k - seq.vtildeSubgrad s‖
          ≤ ‖seq.vpgdSubgrad s k‖ + ‖seq.vtildeSubgrad s‖ := norm_sub_le _ _
        _ ≤ ch + ch := add_le_add (hch_iff.2.2 s k hs hk) (hch_iff.2.1 s hs)
        _ = 2 * ch := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [show (2 * ch) ^ 2 = 4 * ch ^ 2 by ring]
  have hIV : 2 * ‖seq.Vpgd s k - seq.V s‖ ^ 2 ≤
      16 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * ch ^ 2 +
        4 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * seq.resV s := by
    rw [seq.Vpgd_sub_V_eq hα_pos s k, norm_neg, norm_smul, Real.norm_of_nonneg hηk_pos.le, mul_pow]
    have hg_split : ‖seq.vpgdSubgrad s k + seq.H_global s‖ ^ 2 ≤
        2 * ‖seq.vpgdSubgrad s k - seq.vtildeSubgrad s‖ ^ 2 + 2 * seq.resV s := by
      have heq : seq.vpgdSubgrad s k + seq.H_global s =
          (seq.vpgdSubgrad s k - seq.vtildeSubgrad s) +
            (seq.vtildeSubgrad s + seq.H_global s) := by abel
      rw [heq, seq.resV_def]
      exact norm_add_sq_le_two _ _
    have hk_sq : (((k : ℝ) + 1) * seq.α) ^ 2 ≤ ((seq.τ : ℝ) * seq.α) ^ 2 := by
      refine pow_le_pow_left₀ hηk_pos.le ?_ 2
      exact mul_le_mul_of_nonneg_right hk1_le_τ hα_pos.le
    have hcomb : ‖seq.vpgdSubgrad s k + seq.H_global s‖ ^ 2 ≤
        8 * ch ^ 2 + 2 * seq.resV s := by linarith
    calc 2 * ((((k : ℝ) + 1) * seq.α) ^ 2 * ‖seq.vpgdSubgrad s k + seq.H_global s‖ ^ 2)
        ≤ 2 * (((seq.τ : ℝ) * seq.α) ^ 2 * (8 * ch ^ 2 + 2 * seq.resV s)) := by
          gcongr
      _ = 16 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * ch ^ 2 +
            4 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * seq.resV s := by ring
  have hprox_nonexp : ‖seq.Vloc p s (k + 1) - seq.Vpgd s k‖ ≤
      seq.α * ‖∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
          seq.C p s - seq.H_global s)‖ := by
    rw [hf.Vloc_succ p s k hs hk,
      htraj.Vhat_eq_sub_sum p hs (k + 1) (Nat.succ_le_of_lt hk), seq.Vpgd_def]
    have hne := norm_sparseNonnegProx_sub_le hf.hμ.le hηk_pos
      (seq.V s - seq.α • ∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) + seq.C p s))
      (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s)
    have hrew : seq.V s - seq.α • ∑ l ∈ Finset.range (k + 1),
          (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) + seq.C p s) -
          (seq.V s - (((k : ℝ) + 1) * seq.α) • seq.H_global s) =
        -(seq.α • ∑ l ∈ Finset.range (k + 1),
          (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
            seq.C p s - seq.H_global s)) := by
      have hconst : ∑ _l ∈ Finset.range (k + 1), seq.H_global s =
          ((k : ℝ) + 1) • seq.H_global s := by
        ext i j; simp [Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_sub_distrib, hconst, smul_sub, smul_smul, mul_comm seq.α]
      abel
    rwa [hrew, norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le] at hne
  have hprox_sq : 2 * ‖seq.Vloc p s (k + 1) - seq.Vpgd s k‖ ^ 2 ≤
      2 * seq.α ^ 2 * ‖∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
          seq.C p s - seq.H_global s)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hprox_nonexp 2
    linarith [show (seq.α * ‖∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
          seq.C p s - seq.H_global s)‖) ^ 2 =
      seq.α ^ 2 * ‖∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
          seq.C p s - seq.H_global s)‖ ^ 2 by ring]
  have hsum_decomp : ∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
          seq.C p s - seq.H_global s) =
      (∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) - seq.H_local p s)) +
        ((k : ℝ) + 1) • ((seq.α * (seq.τ : ℝ))⁻¹ • (seq.Λ p s - seq.Λ_avg s)) := by
    have hterm : ∀ l : ℕ,
        gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) +
          seq.C p s - seq.H_global s =
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) - seq.H_local p s) +
          (seq.H_local p s + seq.C p s - seq.H_global s) := fun _ ↦ by abel
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [htraj.H_local_add_C_sub_H_global p hs]
    ext i j
    simp [Nat.cast_add, Nat.cast_one]
  have hΛ_term : 4 * seq.α ^ 2 *
      ‖((k : ℝ) + 1) • ((seq.α * (seq.τ : ℝ))⁻¹ • (seq.Λ p s - seq.Λ_avg s))‖ ^ 2 ≤
      4 * ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 := by
    have hατ_pos : 0 < seq.α * (seq.τ : ℝ) := mul_pos hα_pos hτ_pos
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hk1_pos.le,
      Real.norm_of_nonneg (inv_nonneg.2 hατ_pos.le)]
    have hfrac_le : ((k : ℝ) + 1) * (seq.α * (seq.τ : ℝ))⁻¹ * seq.α ≤ 1 := by
      have heq : ((k : ℝ) + 1) * (seq.α * (seq.τ : ℝ))⁻¹ * seq.α =
          ((k : ℝ) + 1) / (seq.τ : ℝ) := by field_simp [hα_pos.ne', hτ_pos.ne']
      rw [heq]
      exact (div_le_one hτ_pos).2 hk1_le_τ
    have hfrac_nn : 0 ≤ ((k : ℝ) + 1) * (seq.α * (seq.τ : ℝ))⁻¹ * seq.α := by positivity
    have hsq_le : (((k : ℝ) + 1) * (seq.α * (seq.τ : ℝ))⁻¹ * seq.α) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hfrac_nn hfrac_le 2
    have hrew : 4 * seq.α ^ 2 *
        (((k : ℝ) + 1) * ((seq.α * (seq.τ : ℝ))⁻¹ * ‖seq.Λ p s - seq.Λ_avg s‖)) ^ 2 =
        4 * (((k : ℝ) + 1) * (seq.α * (seq.τ : ℝ))⁻¹ * seq.α) ^ 2 *
          ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 := by ring
    rw [hrew]
    nlinarith [sq_nonneg ‖seq.Λ p s - seq.Λ_avg s‖]
  have hgrad_drift : ∀ l ∈ Finset.range (k + 1),
      ‖gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) - seq.H_local p s‖ ^ 2 ≤
        2 * L2 ^ 2 * ‖seq.Vloc p s l - seq.V s‖ ^ 2 +
          2 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2 := by
    intro l hl
    have hl_lt : l < k + 1 := Finset.mem_range.1 hl
    have hl1_le : l + 1 ≤ seq.τ := Nat.le_trans hl_lt (Nat.succ_le_of_lt hk)
    have hUl1 : (seq.U p s (l + 1)).IsOrthonormalCols :=
      (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s (l + 1) hs hl1_le)).2
    have hU0 : (seq.U p s 0).IsOrthonormalCols :=
      (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s 0 hs (Nat.zero_le _))).2
    rw [seq.H_local_def]
    have hsplit_g : gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) -
          gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) =
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) -
          gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.V s)) +
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s)) := by abel
    rw [hsplit_g]
    have hv := norm_gradVLocalLoss_sub_V_le (seq.X p) hUl1 (seq.Vloc p s l) (seq.V s)
    have hu := norm_gradVLocalLoss_sub_U_le (seq.X p) hUl1 hU0 (seq.V s)
    have hv_sq : ‖gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) -
        gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.V s)‖ ^ 2 ≤
        L2 ^ 2 * ‖seq.Vloc p s l - seq.V s‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hu_sq : ‖gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.V s) -
        gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s)‖ ^ 2 ≤
        localUGradLip (seq.X p) ^ 2 * ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hu 2
    linarith [norm_add_sq_le_two
      (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) -
        gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.V s))
      (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.V s) -
        gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s))]
  have hIII : 2 * ‖seq.Vloc p s (k + 1) - seq.Vpgd s k‖ ^ 2 ≤
      8 * (seq.τ : ℝ) * seq.α ^ 2 * L2 ^ 2 *
        (∑ l ∈ Finset.range (k + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2) +
      8 * ((k : ℝ) + 1) * seq.α ^ 2 * localUGradLip (seq.X p) ^ 2 *
        (∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2) +
      4 * ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 := by
    have hcs := norm_sum_sq_le_card_mul_sum (Finset.range (k + 1))
      fun l ↦ gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) - seq.H_local p s
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
    have hsum_le := Finset.sum_le_sum hgrad_drift
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have htwo := norm_add_sq_le_two
      (∑ l ∈ Finset.range (k + 1),
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) - seq.H_local p s))
      (((k : ℝ) + 1) • ((seq.α * (seq.τ : ℝ))⁻¹ • (seq.Λ p s - seq.Λ_avg s)))
    rw [hsum_decomp] at hprox_sq
    have hprod_g : 4 * seq.α ^ 2 *
        ‖∑ l ∈ Finset.range (k + 1),
          (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) - seq.H_local p s)‖ ^ 2 ≤
        8 * ((k : ℝ) + 1) * seq.α ^ 2 * L2 ^ 2 *
          (∑ l ∈ Finset.range (k + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2) +
        8 * ((k : ℝ) + 1) * seq.α ^ 2 * localUGradLip (seq.X p) ^ 2 *
          (∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hsum_le hk1_pos.le))
        (by positivity : 0 ≤ 4 * seq.α ^ 2)
      linarith
    have hVsum_nn : 0 ≤ ∑ l ∈ Finset.range (k + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hk_to_τ : 8 * ((k : ℝ) + 1) * seq.α ^ 2 * L2 ^ 2 *
          (∑ l ∈ Finset.range (k + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2) ≤
        8 * (seq.τ : ℝ) * seq.α ^ 2 * L2 ^ 2 *
          (∑ l ∈ Finset.range (k + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2) := by
      gcongr
    have hmul_two := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ 2 * seq.α ^ 2)
    linarith
  linarith

private lemma local_drift_bound_of_facts {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hf : Alg2TrajFacts seq)
    (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    ∑ k ∈ Finset.range seq.τ, ∑ p : Fin m, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      6 * (seq.τ : ℝ) * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
      24 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
      6 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
      12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
          localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
  have hτ_nn : (0 : ℝ) ≤ seq.τ := Nat.cast_nonneg seq.τ
  have hper_client : ∀ p : Fin m,
      ∑ l ∈ Finset.range seq.τ, ‖seq.Vloc p s l - seq.V s‖ ^ 2 ≤
        6 * (seq.τ : ℝ) * ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
        24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
        6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
        12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
          ∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
    intro p
    let S : ℕ → ℝ := fun K ↦ ∑ l ∈ Finset.range (K + 1), ‖seq.Vloc p s l - seq.V s‖ ^ 2
    let c : ℝ := 8 * (seq.τ : ℝ) * seq.α ^ 2 * L2 ^ 2
    let B : ℝ := 4 * ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
      16 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * ch ^ 2 +
      4 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 * seq.resV s
    let E : ℕ → ℝ := fun k ↦ 8 * ((k : ℝ) + 1) * seq.α ^ 2 * localUGradLip (seq.X p) ^ 2 *
      ∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2
    have hS0 : S 0 = 0 := by
      simp [S, hf.Vloc_zero p s hs]
    have hc_nn : 0 ≤ c := by dsimp [c]; positivity
    have hB_nn : 0 ≤ B := by
      dsimp [B]
      exact add_nonneg (add_nonneg (by positivity) (by positivity))
        (mul_nonneg (by positivity) (seq.resV_nonneg s))
    have hE_nn : ∀ k < seq.τ - 1, 0 ≤ E k := fun k _ ↦ by
      dsimp [E]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hstep : ∀ k < seq.τ - 1, S (k + 1) - S k ≤ c * S k + B + E k := by
      intro k hk
      have hk_lt_τ : k < seq.τ := lt_of_lt_of_le hk (Nat.sub_le seq.τ 1)
      have hdiff : S (k + 1) - S k = ‖seq.Vloc p s (k + 1) - seq.V s‖ ^ 2 := by
        dsimp [S]
        rw [Finset.sum_range_succ]
        ring
      rw [hdiff]
      exact single_step_client_drift_bound htraj hf hch p hs hk_lt_τ
    have hgron := discrete_gronwall_range hS0 hc_nn hB_nn hE_nn hstep
    have hS_end : S (seq.τ - 1) = ∑ l ∈ Finset.range seq.τ, ‖seq.Vloc p s l - seq.V s‖ ^ 2 := by
      dsimp [S]
      rw [Nat.sub_add_cancel hf.hτ]
    rw [hS_end] at hgron
    have hpow_le : (1 + c) ^ (seq.τ - 1) ≤ 3 / 2 :=
      one_add_pow_pred_le_three_halves hc_nn
        (eight_tau_sq_alpha_sq_L2_sq_le hf.hα hf.hηg hf.hτ hη)
    have hpred_le : ((seq.τ - 1 : ℕ) : ℝ) ≤ (seq.τ : ℝ) := by
      exact_mod_cast Nat.sub_le seq.τ 1
    have hsumE_nn : 0 ≤ ∑ k ∈ Finset.range (seq.τ - 1), E k :=
      Finset.sum_nonneg fun k hk ↦ hE_nn k (Finset.mem_range.1 hk)
    have hB_pred : ((seq.τ - 1 : ℕ) : ℝ) * B + ∑ k ∈ Finset.range (seq.τ - 1), E k ≤
        (seq.τ : ℝ) * B + ∑ k ∈ Finset.range (seq.τ - 1), E k := by
      linarith [mul_le_mul_of_nonneg_right hpred_le hB_nn]
    have hgron2 : ∑ l ∈ Finset.range seq.τ, ‖seq.Vloc p s l - seq.V s‖ ^ 2 ≤
        (3 / 2) * ((seq.τ : ℝ) * B + ∑ k ∈ Finset.range (seq.τ - 1), E k) := by
      calc ∑ l ∈ Finset.range seq.τ, ‖seq.Vloc p s l - seq.V s‖ ^ 2
          ≤ (1 + c) ^ (seq.τ - 1) *
              (((seq.τ - 1 : ℕ) : ℝ) * B + ∑ k ∈ Finset.range (seq.τ - 1), E k) := hgron
        _ ≤ (3 / 2) * ((seq.τ : ℝ) * B + ∑ k ∈ Finset.range (seq.τ - 1), E k) := by
            refine mul_le_mul hpow_le hB_pred ?_ (by norm_num)
            exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn) hsumE_nn
    let D : ℝ := ∑ j ∈ Finset.range seq.τ, ‖seq.ΔU p s j‖ ^ 2
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hE_bound : ∀ k ∈ Finset.range (seq.τ - 1),
        E k ≤ 8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3 * localUGradLip (seq.X p) ^ 2 * D := by
      intro k hk
      have hk_lt : k < seq.τ := lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.sub_le seq.τ 1)
      have hk1_le : (k : ℝ) + 1 ≤ (seq.τ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
      have hl_bound : ∀ l ∈ Finset.range (k + 1),
          ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2 ≤ (seq.τ : ℝ) * D := by
        intro l hl
        have hl1_le_nat : l + 1 ≤ seq.τ :=
          Nat.le_trans (Finset.mem_range.1 hl) (Nat.succ_le_of_lt hk_lt)
        have hl1_le : (l : ℝ) + 1 ≤ (seq.τ : ℝ) := by exact_mod_cast hl1_le_nat
        rw [seq.U_sub_zero_eq_sum_ΔU p s (l + 1)]
        have hcs := norm_sum_sq_le_card_mul_sum (Finset.range (l + 1)) (seq.ΔU p s)
        rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
        have hsub : ∑ j ∈ Finset.range (l + 1), ‖seq.ΔU p s j‖ ^ 2 ≤ D :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl1_le_nat)
            fun _ _ _ ↦ sq_nonneg _
        exact hcs.trans (mul_le_mul hl1_le hsub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hτ_nn)
      have hsum_l : ∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2 ≤
          (seq.τ : ℝ) ^ 2 * D := by
        calc ∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2
            ≤ ∑ _l ∈ Finset.range (k + 1), (seq.τ : ℝ) * D := Finset.sum_le_sum hl_bound
          _ = ((k : ℝ) + 1) * ((seq.τ : ℝ) * D) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          _ ≤ (seq.τ : ℝ) * ((seq.τ : ℝ) * D) :=
              mul_le_mul_of_nonneg_right hk1_le (mul_nonneg hτ_nn hD_nn)
          _ = (seq.τ : ℝ) ^ 2 * D := by ring
      dsimp [E]
      calc 8 * ((k : ℝ) + 1) * seq.α ^ 2 * localUGradLip (seq.X p) ^ 2 *
              ∑ l ∈ Finset.range (k + 1), ‖seq.U p s (l + 1) - seq.U p s 0‖ ^ 2
          ≤ 8 * (seq.τ : ℝ) * seq.α ^ 2 * localUGradLip (seq.X p) ^ 2 *
              ((seq.τ : ℝ) ^ 2 * D) := by
            refine mul_le_mul ?_ hsum_l
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            gcongr
        _ = 8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3 * localUGradLip (seq.X p) ^ 2 * D := by ring
    have hsumE_le : ∑ k ∈ Finset.range (seq.τ - 1), E k ≤
        8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
          ∑ j ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s j‖ ^ 2 := by
      calc ∑ k ∈ Finset.range (seq.τ - 1), E k
          ≤ ∑ _k ∈ Finset.range (seq.τ - 1),
              8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3 * localUGradLip (seq.X p) ^ 2 * D :=
            Finset.sum_le_sum hE_bound
        _ = ((seq.τ - 1 : ℕ) : ℝ) *
              (8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3 * localUGradLip (seq.X p) ^ 2 * D) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (seq.τ : ℝ) *
              (8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 3 * localUGradLip (seq.X p) ^ 2 * D) :=
            mul_le_mul_of_nonneg_right hpred_le (by positivity)
        _ = 8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * (localUGradLip (seq.X p) ^ 2 * D) := by ring
        _ = 8 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
              ∑ j ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s j‖ ^ 2 := by
            dsimp [D]; rw [Finset.mul_sum]
    dsimp [B] at hgron2
    linarith
  rw [Finset.sum_comm]
  calc ∑ p : Fin m, ∑ l ∈ Finset.range seq.τ, ‖seq.Vloc p s l - seq.V s‖ ^ 2
      ≤ ∑ p : Fin m,
          (6 * (seq.τ : ℝ) * ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
            24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
            6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
            12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
              ∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hper_client p
    _ = 6 * (seq.τ : ℝ) * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
          24 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
          6 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
          12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
            ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
              localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
        ring

private lemma avg_local_drift_bound_of_facts {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hf : Alg2TrajFacts seq)
    (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    (m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      6 * (seq.τ : ℝ) * seq.driftCs s +
      24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
      6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
      12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hf.hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdr := local_drift_bound_of_facts htraj hf hch hη hs
  rw [Finset.sum_comm] at hdr
  have hscaled := mul_le_mul_of_nonneg_left hdr (inv_nonneg.2 hm_pos.le)
  have hrew : (m : ℝ)⁻¹ *
      (6 * (seq.τ : ℝ) * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
        24 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
        6 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
        12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2) =
      6 * (seq.τ : ℝ) * seq.driftCs s +
        24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
        6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
        12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s := by
    rw [seq.driftCs_def, seq.basisAs_def]
    field_simp [hm_ne]
  rwa [hrew] at hscaled

private lemma lambda_recursion_of_facts {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n}
    (htraj : IsAlg2Trajectory seq) (hf : Alg2TrajFacts seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.driftCs (s + 1) -
        2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 ≤
      (4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2 / (m : ℝ)) *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
      2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) * seq.basisAs s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hf.hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hτ_pos : (0 : ℝ) < seq.τ := Nat.cast_pos.2 hf.hτ
  have hτ_ne : (seq.τ : ℝ) ≠ 0 := hτ_pos.ne'
  let g : Fin m → ℕ → Matrix (Fin r) (Fin n) ℝ := fun p k ↦
    gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) -
      gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)
  let Y : Fin m → Matrix (Fin r) (Fin n) ℝ := fun p ↦
    seq.α • ∑ k ∈ Finset.range seq.τ, g p k
  let Kconst : Matrix (Fin r) (Fin n) ℝ :=
    (seq.α * (seq.τ : ℝ)) • ((m : ℝ)⁻¹ • ∑ q : Fin m, seq.localAvgGrad q s)
  have hΛ_eq : ∀ p : Fin m, seq.Λ p (s + 1) = Y p + Kconst := by
    intro p
    rw [seq.Λ_def, Nat.add_sub_cancel, seq.H_local_def, seq.localAvgGrad_of_pos p hs]
    have hconst_H : ∑ _k ∈ Finset.range seq.τ,
        gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) =
        (seq.τ : ℝ) • gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) := by
      ext i j; simp
    dsimp [Y, g, Kconst]
    rw [Finset.sum_sub_distrib, hconst_H]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [hτ_ne]
    ring
  have hΛ_diff : ∀ p : Fin m,
      seq.Λ p (s + 1) - seq.Λ_avg (s + 1) = Y p - (m : ℝ)⁻¹ • ∑ q : Fin m, Y q := by
    intro p
    rw [seq.Λ_avg_def]
    simp_rw [hΛ_eq]
    have hconst_m : ∑ _q : Fin m, Kconst = (m : ℝ) • Kconst := by
      ext i j; simp
    rw [Finset.sum_add_distrib, hconst_m, smul_add, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    abel
  have hvar : seq.driftCs (s + 1) ≤
      (seq.α ^ 2 * (seq.τ : ℝ) / (m : ℝ)) *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2 := by
    rw [seq.driftCs_def]
    simp_rw [hΛ_diff]
    have hv := sum_norm_sub_avg_sq_le Y
    have hY_sq : ∀ p ∈ (Finset.univ : Finset (Fin m)),
        ‖Y p‖ ^ 2 ≤ seq.α ^ 2 * (seq.τ : ℝ) * ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2 := by
      intro p _
      dsimp [Y]
      rw [norm_smul, Real.norm_of_nonneg hf.hα.le, mul_pow]
      have hcs := norm_sum_sq_le_card_mul_sum (Finset.range seq.τ) (g p)
      rw [Finset.card_range] at hcs
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg seq.α)
      linarith
    have hsumY := hv.trans (Finset.sum_le_sum hY_sq)
    rw [← Finset.mul_sum] at hsumY
    have hdiv := mul_le_mul_of_nonneg_left hsumY (inv_nonneg.2 hm_pos.le)
    have hrew_div : (m : ℝ)⁻¹ *
        (seq.α ^ 2 * (seq.τ : ℝ) * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2) =
        (seq.α ^ 2 * (seq.τ : ℝ) / (m : ℝ)) *
          ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2 := by ring
    rwa [hrew_div] at hdiv
  have hterm_bound : ∀ p : Fin m,
      ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2 ≤
      (seq.τ : ℝ) * (2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2) +
        4 * L2 ^ 2 * (∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
        2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
          ∑ l ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 := by
    intro p
    have hUs1 : (seq.U p (s + 1) 0).IsOrthonormalCols :=
      (mem_orthogonalNonnegSet_iff.1
        (htraj.U_mem p (s + 1) 0 (Nat.le_add_left 1 s) (Nat.zero_le _))).2
    have hstep3 : ∀ k ∈ Finset.range seq.τ,
        ‖g p k‖ ^ 2 ≤
        2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
          4 * L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
          4 * localUGradLip (seq.X p) ^ 2 * ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2 := by
      intro k hk
      dsimp [g]
      have hk1_le : k + 1 ≤ seq.τ := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
      have hUk1 : (seq.U p s (k + 1)).IsOrthonormalCols :=
        (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s (k + 1) hs hk1_le)).2
      have hdecomp : gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) -
            gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k) =
          (gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) -
            gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V s)) +
          (gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
            gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)) +
          (gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V s) -
            gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s)) := by abel
      rw [hdecomp]
      have h1 := norm_gradVLocalLoss_sub_V_le (seq.X p) hUs1 (seq.V (s + 1)) (seq.V s)
      have h2 := norm_gradVLocalLoss_sub_V_le (seq.X p) hUk1 (seq.V s) (seq.Vloc p s k)
      rw [norm_sub_rev (seq.V s) (seq.Vloc p s k)] at h2
      have h3 := norm_gradVLocalLoss_sub_U_le (seq.X p) hUs1 hUk1 (seq.V s)
      have h1_sq : ‖gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) -
          gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V s)‖ ^ 2 ≤
          L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2_sq : ‖gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)‖ ^ 2 ≤
          L2 ^ 2 * ‖seq.Vloc p s k - seq.V s‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h3_sq : ‖gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s)‖ ^ 2 ≤
          localUGradLip (seq.X p) ^ 2 * ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h3 2
      linarith [norm_add_add_sq_le
        (gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V (s + 1)) -
          gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V s))
        (gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k))
        (gradVLocalLoss (seq.X p) (seq.U p (s + 1) 0) (seq.V s) -
          gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s))]
    have hU_term : ∑ k ∈ Finset.range seq.τ, ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2 ≤
        ((seq.τ : ℝ) * ((seq.τ : ℝ) - 1) / 2) *
          ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 := by
      have hk_term : ∀ k ∈ Finset.range seq.τ,
          ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2 ≤
            ((seq.τ : ℝ) - (k : ℝ) - 1) * ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 := by
        intro k hk
        have hk1_le : k + 1 ≤ seq.τ := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
        rw [hf.U_round p s hs, U_sub_eq_sum_Ico_ΔU seq p s (k + 1) seq.τ hk1_le]
        have hcs := norm_sum_sq_le_card_mul_sum (Finset.Ico (k + 1) seq.τ) (seq.ΔU p s)
        have hcard : ((Finset.Ico (k + 1) seq.τ).card : ℝ) = (seq.τ : ℝ) - (k : ℝ) - 1 := by
          rw [Nat.card_Ico, Nat.cast_sub hk1_le, Nat.cast_add, Nat.cast_one]
          ring
        rw [hcard] at hcs
        have hsub : ∑ l ∈ Finset.Ico (k + 1) seq.τ, ‖seq.ΔU p s l‖ ^ 2 ≤
            ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hl).2)
            fun _ _ _ ↦ sq_nonneg _
        have hlen_nn : 0 ≤ (seq.τ : ℝ) - (k : ℝ) - 1 := by rw [← hcard]; positivity
        exact hcs.trans (mul_le_mul_of_nonneg_left hsub hlen_nn)
      calc ∑ k ∈ Finset.range seq.τ, ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2
          ≤ ∑ k ∈ Finset.range seq.τ,
              ((seq.τ : ℝ) - (k : ℝ) - 1) * ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 :=
            Finset.sum_le_sum hk_term
        _ = ((seq.τ : ℝ) * ((seq.τ : ℝ) - 1) / 2) *
              ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2 := by
            rw [← Finset.sum_mul, sum_range_sub_one_eq]
    have hsum_k := Finset.sum_le_sum hstep3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
    have hU_scaled : 4 * localUGradLip (seq.X p) ^ 2 *
        (∑ k ∈ Finset.range seq.τ, ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2) ≤
        2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
          ∑ l ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 := by
      calc 4 * localUGradLip (seq.X p) ^ 2 *
              ∑ k ∈ Finset.range seq.τ, ‖seq.U p (s + 1) 0 - seq.U p s (k + 1)‖ ^ 2
          ≤ 4 * localUGradLip (seq.X p) ^ 2 *
              (((seq.τ : ℝ) * ((seq.τ : ℝ) - 1) / 2) *
                ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hU_term (by positivity)
        _ = 2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
              (localUGradLip (seq.X p) ^ 2 * ∑ l ∈ Finset.range seq.τ, ‖seq.ΔU p s l‖ ^ 2) := by
            ring
        _ = 2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
              ∑ l ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 := by
            rw [Finset.mul_sum]
    linarith
  have hsum_p : ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2 ≤
      (m : ℝ) * ((seq.τ : ℝ) * (2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2)) +
        4 * L2 ^ 2 * (∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
        2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
          ∑ p : Fin m, ∑ l ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 := by
    calc ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖g p k‖ ^ 2
        ≤ ∑ p : Fin m,
            ((seq.τ : ℝ) * (2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2) +
              4 * L2 ^ 2 * (∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
              2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
                ∑ l ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ hterm_bound p
      _ = (m : ℝ) * ((seq.τ : ℝ) * (2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2)) +
            4 * L2 ^ 2 * (∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
            2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
              ∑ p : Fin m, ∑ l ∈ Finset.range seq.τ,
                localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcomb := hvar.trans (mul_le_mul_of_nonneg_left hsum_p (by positivity))
  have hrew : (seq.α ^ 2 * (seq.τ : ℝ) / (m : ℝ)) *
      ((m : ℝ) * ((seq.τ : ℝ) * (2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2)) +
        4 * L2 ^ 2 * (∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
        2 * (seq.τ : ℝ) * ((seq.τ : ℝ) - 1) *
          ∑ p : Fin m, ∑ l ∈ Finset.range seq.τ,
            localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s l‖ ^ 2) =
      2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 +
        (4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2 / (m : ℝ)) *
          (∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
        2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) * seq.basisAs s := by
    rw [seq.basisAs_def]
    field_simp [hm_ne]
  rw [hrew] at hcomb
  linarith

private lemma lambda_recursion_expanded_of_facts {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hf : Alg2TrajFacts seq)
    (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    seq.driftCs (s + 1) -
        2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 ≤
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * seq.driftCs s +
      96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * ch ^ 2 +
      24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * seq.resV s +
      (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) * seq.basisAs s := by
  have hrec := lambda_recursion_of_facts htraj hf hs
  have havg := avg_local_drift_bound_of_facts htraj hf hch hη hs
  have hcoeff_nn : 0 ≤ 4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left havg hcoeff_nn
  have hrewL : (4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2 / (m : ℝ)) *
      ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 =
      (4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2) *
        ((m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) := by
    ring
  rw [hrewL] at hrec
  have hrewR : (4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2) *
      (6 * (seq.τ : ℝ) * seq.driftCs s +
        24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
        6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
        12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s) +
      2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) * seq.basisAs s =
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * seq.driftCs s +
      96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * ch ^ 2 +
      24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * seq.resV s +
      (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) * seq.basisAs s := by ring
  linarith

/-- **Client `V`-drift bound**: under the effective step-size bound
`seq.ηTilde ≤ seq.ηg / (√20 * L2)`, the cumulative local copy drift over round `s ≥ 1` is bounded
in terms of the drift-correction discrepancy, `ch ^ 2`, `seq.resV s`, and the basis step energy. -/
theorem local_drift_bound {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    ∑ k ∈ Finset.range seq.τ, ∑ p : Fin m, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      6 * (seq.τ : ℝ) * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
      24 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
      6 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
      12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
          localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 :=
  local_drift_bound_of_facts htraj (alg2TrajFacts_of_trajectory htraj) hch hη hs

/-- Client-averaged `V`-drift bound expressed directly in terms of `driftCs`, `resV`, and
`basisAs`. -/
theorem avg_local_drift_bound {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    (m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      6 * (seq.τ : ℝ) * seq.driftCs s + 24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * ch ^ 2 +
        6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
        12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s :=
  avg_local_drift_bound_of_facts htraj (alg2TrajFacts_of_trajectory htraj) hch hη hs

/-- **Client drift-correction recursion**: one-step contraction-plus-perturbation bound for
`seq.driftCs (s + 1)` (`s ≥ 1`). -/
theorem lambda_recursion {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.driftCs (s + 1) -
        2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 ≤
      (4 * seq.α ^ 2 * (seq.τ : ℝ) * L2 ^ 2 / (m : ℝ)) *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 +
      2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) * seq.basisAs s :=
  lambda_recursion_of_facts htraj (alg2TrajFacts_of_trajectory htraj) hs

/-- Expanded drift-correction recursion substituting `avg_local_drift_bound` into
`lambda_recursion`. -/
theorem lambda_recursion_expanded {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ}
    (htraj : IsAlg2Trajectory seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    seq.driftCs (s + 1) -
        2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 ≤
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * seq.driftCs s +
      96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * ch ^ 2 +
      24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * seq.resV s +
      (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) * seq.basisAs s :=
  lambda_recursion_expanded_of_facts htraj (alg2TrajFacts_of_trajectory htraj) hch hη hs

section UnconditionalSubgradAndDrift

/-- Canonical virtual proximal-subgradient norm bound `max 1 (√r * seq.μ)` along any trajectory. -/
def FedSONMFSeq.chBound {m : ℕ} {d : Fin m → ℕ} {r n : ℕ} (seq : FedSONMFSeq m d r n) : ℝ :=
  max 1 (Real.sqrt (r : ℝ) * seq.μ)

/-- Definitional formula for `FedSONMFSeq.chBound`. -/
theorem FedSONMFSeq.chBound_def {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) :
    seq.chBound = max 1 (Real.sqrt (r : ℝ) * seq.μ) := (rfl)

private lemma preprox_H_global_mem_nonneg {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ2 : 2 * γ ≤ 1) :
    seq.V s - γ • seq.H_global s ∈ nonnegMatrices (Fin r) (Fin n) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 htraj.m_pos
  have hVs : ∀ i j, 0 ≤ seq.V s i j := mem_nonnegMatrices_iff.1 (htraj.V_mem_nonneg hs)
  have hU_orth : ∀ p : Fin m, (seq.U p s 0).IsOrthonormalCols := fun p ↦
    (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s 0 hs (Nat.zero_le _))).2
  have hX_nn : ∀ p i j, 0 ≤ seq.X p i j := fun p ↦
    mem_nonnegMatrices_iff.1 ((isAlg2Trajectory_iff.1 htraj).2.2.2.2.2.2.1 p)
  have hU_nn : ∀ p i j, 0 ≤ seq.U p s 0 i j := fun p ↦
    mem_nonnegMatrices_iff.1
      (mem_orthogonalNonnegSet_iff.1 (htraj.U_mem p s 0 hs (Nat.zero_le _))).1
  have hUX_nn : ∀ (p : Fin m) (i : Fin r) (j : Fin n),
      0 ≤ ((seq.U p s 0)ᵀ * seq.X p) i j := fun p i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hU_nn p a i) (hX_nn p a j)
  rw [mem_nonnegMatrices_iff]
  intro i j
  have hH : seq.H_global s i j =
      2 * seq.V s i j - 2 * (m : ℝ)⁻¹ * ∑ p : Fin m, ((seq.U p s 0)ᵀ * seq.X p) i j := by
    rw [seq.H_global_def]
    simp_rw [FedSONMFSeq.H_local_def, gradVLocalLoss_of_isOrthonormalCols _ (hU_orth _) _]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hH]
  have h1 : 0 ≤ (1 - 2 * γ) * seq.V s i j := mul_nonneg (by linarith) (hVs i j)
  have h2 : 0 ≤ 2 * γ * (m : ℝ)⁻¹ * ∑ p : Fin m, ((seq.U p s 0)ᵀ * seq.X p) i j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ hUX_nn p i j)
  linarith

private lemma norm_proxRowSubgrad_le_sqrt_mul_mu {r n : ℕ} {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    {Z : Matrix (Fin r) (Fin n) ℝ} (hZ : Z ∈ nonnegMatrices (Fin r) (Fin n)) :
    ‖Matrix.of (proxRowSubgrad μ η Z)‖ ≤ Real.sqrt (r : ℝ) * μ := by
  have hsq : ‖Matrix.of (proxRowSubgrad μ η Z)‖ ^ 2 ≤ (Real.sqrt (r : ℝ) * μ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hrow : ∀ i : Fin r,
        ∑ j : Fin n, proxRowSubgrad μ η Z i j * proxRowSubgrad μ η Z i j ≤ μ ^ 2 := by
      intro i
      have hi := norm_proxRowSubgrad_le_of_nonneg hμ hη hZ i
      have hi_sq :
          ‖(WithLp.toLp 2 (proxRowSubgrad μ η Z i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ μ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hi 2
      rw [EuclideanSpace.norm_sq_eq] at hi_sq
      calc ∑ j : Fin n, proxRowSubgrad μ η Z i j * proxRowSubgrad μ η Z i j
          = ∑ j : Fin n, ‖proxRowSubgrad μ η Z i j‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs, sq]
        _ ≤ μ ^ 2 := hi_sq
    calc ∑ i : Fin r, ∑ j : Fin n,
            Matrix.of (proxRowSubgrad μ η Z) i j * Matrix.of (proxRowSubgrad μ η Z) i j
        ≤ ∑ _i : Fin r, μ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (r : ℝ) * μ ^ 2 := by simp
      _ = (Real.sqrt (r : ℝ) * μ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Whenever `2 * seq.ηTilde ≤ 1` and `2 * (seq.α * seq.τ) ≤ 1`, the virtual pre-proximal inputs
`V^s - ηTilde • H^s` and `V^s - ((k + 1) α) • H^s` lie in `nonnegMatrices`, so
`HasBoundedAnalysisProxSubgrad seq seq.chBound` holds unconditionally. -/
theorem hasBoundedAnalysisProxSubgrad_of_step_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq)
    (h2η : 2 * seq.ηTilde ≤ 1) (h2ατ : 2 * (seq.α * (seq.τ : ℝ)) ≤ 1) :
    HasBoundedAnalysisProxSubgrad seq seq.chBound := by
  have hμ : 0 ≤ seq.μ := htraj.μ_pos.le
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hα : 0 < seq.α := htraj.α_pos
  rw [hasBoundedAnalysisProxSubgrad_iff, FedSONMFSeq.chBound_def]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs ↦ ?_, fun s k hs hk ↦ ?_⟩
  · rw [seq.vtildeSubgrad_def]
    exact (norm_proxRowSubgrad_le_sqrt_mul_mu hμ hη
      (preprox_H_global_mem_nonneg htraj hs hη.le h2η)).trans (le_max_right _ _)
  · rw [seq.vpgdSubgrad_def]
    have hstep_pos : 0 < ((k : ℝ) + 1) * seq.α := mul_pos (by positivity) hα
    have hk_le : (k : ℝ) + 1 ≤ (seq.τ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have hstep_le : 2 * (((k : ℝ) + 1) * seq.α) ≤ 1 := by
      have hmul : ((k : ℝ) + 1) * seq.α ≤ seq.α * (seq.τ : ℝ) := by
        calc ((k : ℝ) + 1) * seq.α
            ≤ (seq.τ : ℝ) * seq.α := mul_le_mul_of_nonneg_right hk_le hα.le
          _ = seq.α * (seq.τ : ℝ) := mul_comm _ _
      linarith
    exact (norm_proxRowSubgrad_le_sqrt_mul_mu hμ hstep_pos
      (preprox_H_global_mem_nonneg htraj hs hstep_pos.le hstep_le)).trans (le_max_right _ _)

private lemma two_mul_alpha_tau_le_one_of_ηTilde_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) :
    2 * (seq.α * (seq.τ : ℝ)) ≤ 1 := by
  have hηg : 0 < seq.ηg := htraj.ηg_pos
  have hsq20 : (4 : ℝ) ≤ Real.sqrt 20 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hden : 0 < Real.sqrt 20 * L2 := by rw [L2_eq]; positivity
  have hmul := (le_div_iff₀ hden).1 hη
  rw [seq.ηTilde_def, L2_eq] at hmul
  have hατ_nn : 0 ≤ seq.α * (seq.τ : ℝ) := mul_nonneg htraj.α_pos.le (Nat.cast_nonneg _)
  have h8 : seq.ηg * (8 * (seq.α * (seq.τ : ℝ))) ≤
      seq.ηg * (seq.α * (seq.τ : ℝ) * (Real.sqrt 20 * 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hηg.le
  have hle1 : 8 * (seq.α * (seq.τ : ℝ)) ≤ 1 :=
    le_of_mul_le_mul_left (by linarith) hηg
  linarith

/-- Unconditional client `V`-drift bound with `c_h = seq.chBound` (`2 * seq.ηTilde ≤ 1`). -/
theorem local_drift_bound_unconditional {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) (h2η : 2 * seq.ηTilde ≤ 1)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    ∑ k ∈ Finset.range seq.τ, ∑ p : Fin m, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      6 * (seq.τ : ℝ) * ∑ p : Fin m, ‖seq.Λ p s - seq.Λ_avg s‖ ^ 2 +
      24 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.chBound ^ 2 +
      6 * (m : ℝ) * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
      12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 *
        ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ,
          localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 :=
  local_drift_bound htraj
    (hasBoundedAnalysisProxSubgrad_of_step_le htraj h2η
      (two_mul_alpha_tau_le_one_of_ηTilde_le htraj hη)) hη hs

/-- Unconditional client-averaged `V`-drift bound with `c_h = seq.chBound` (`2 * seq.ηTilde ≤ 1`).
-/
theorem avg_local_drift_bound_unconditional {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) (h2η : 2 * seq.ηTilde ≤ 1)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    (m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 ≤
      6 * (seq.τ : ℝ) * seq.driftCs s +
      24 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.chBound ^ 2 +
      6 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * seq.resV s +
      12 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * seq.basisAs s :=
  avg_local_drift_bound htraj
    (hasBoundedAnalysisProxSubgrad_of_step_le htraj h2η
      (two_mul_alpha_tau_le_one_of_ηTilde_le htraj hη)) hη hs

/-- Unconditional expanded drift-correction recursion with `c_h = seq.chBound`
(`2 * seq.ηTilde ≤ 1`). -/
theorem lambda_recursion_expanded_unconditional {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (htraj : IsAlg2Trajectory seq) (h2η : 2 * seq.ηTilde ≤ 1)
    (hη : seq.ηTilde ≤ seq.ηg / (Real.sqrt 20 * L2)) {s : ℕ} (hs : 1 ≤ s) :
    seq.driftCs (s + 1) -
        2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * ‖seq.V (s + 1) - seq.V s‖ ^ 2 ≤
      24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * L2 ^ 2 * seq.driftCs s +
      96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * seq.chBound ^ 2 +
      24 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 * seq.resV s +
      (2 * seq.α ^ 2 * (seq.τ : ℝ) ^ 2 * ((seq.τ : ℝ) - 1) +
        48 * seq.α ^ 4 * (seq.τ : ℝ) ^ 5 * L2 ^ 2) * seq.basisAs s :=
  lambda_recursion_expanded htraj
    (hasBoundedAnalysisProxSubgrad_of_step_le htraj h2η
      (two_mul_alpha_tau_le_one_of_ηTilde_le htraj hη)) hη hs

end UnconditionalSubgradAndDrift

end DriftAndLambdaProofs

end Papers.arxiv_2610_21455
