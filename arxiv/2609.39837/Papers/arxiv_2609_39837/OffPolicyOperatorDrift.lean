module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.OffPolicyDecomposition

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Off-Policy TD--PMD: Exponential Batch Weights and Weighted Operator Drift

Formalization of exponential batch weights and the exponentially weighted operator drift lemma
of Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Main declarations

- Exponential batch weights: `expBatchWeights`, `isOffPolicyBatchParams_expBatchWeights`,
  `sum_expBatchWeights_mul_pow_eq`, `sum_expBatchWeights_mul_pow_le`.
- Operator drift: `weightedPowerDiff`,
  `norm_sum_pow_mul_diag_mulVec_le`, `criticPropOp_sub_eq`,
  `norm_stateActionTransitionMatrix_sub_mulVec_le`, `norm_weightedPowerDiff_mulVec_le`,
  `weighted_expected_termE_eq`, `abs_weighted_expected_termE_le`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex` and `appendix.tex` §B.3.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Exponential Batch Weights (`eq:exponential-batch-weights-value-section`) -/

section ExpBatchWeights

/-- Exponentially weighted constant-batch coefficients
$c_t^k := \vartheta^{B - t - 1} / \sum_{\ell=0}^{B-1} \vartheta^\ell$, with $0^0 = 1$. -/
def expBatchWeights (ϑ : ℝ) (B : ℕ) : ℕ → ℕ → ℝ :=
  fun _ t ↦ ϑ ^ (B - t - 1) / ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ

lemma expBatchWeights_def (ϑ : ℝ) (B : ℕ) :
    expBatchWeights ϑ B = fun _ t ↦ ϑ ^ (B - t - 1) / ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ := by
  unfold expBatchWeights; rfl

@[simp]
lemma expBatchWeights_apply (ϑ : ℝ) (B k t : ℕ) :
    expBatchWeights ϑ B k t = ϑ ^ (B - t - 1) / ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ := by
  rw [expBatchWeights_def]

lemma one_le_sum_range_pow {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {B : ℕ} (hB : 1 ≤ B) :
    1 ≤ ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ := by
  calc (1 : ℝ) = ϑ ^ 0 := (pow_zero ϑ).symm
    _ ≤ ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ :=
      Finset.single_le_sum (f := fun ℓ ↦ ϑ ^ ℓ) (fun _ _ ↦ pow_nonneg hϑ _)
        (Finset.mem_range.mpr hB)

/-- Exponential batch weights with $1 \le B$, $0 \le \vartheta$, and $0 < \alpha \le 1$ satisfy
`IsOffPolicyBatchParams`. -/
theorem isOffPolicyBatchParams_expBatchWeights {ϑ α : ℝ} (hϑ : 0 ≤ ϑ) {B : ℕ} (hB : 1 ≤ B)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsOffPolicyBatchParams (fun _ ↦ B) (expBatchWeights ϑ B) α := by
  have hden : 0 < ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ :=
    zero_lt_one.trans_le (one_le_sum_range_pow hϑ hB)
  refine isOffPolicyBatchParams_iff.mpr ⟨hα₀, hα₁, fun _ ↦ hB, fun _ _ _ ↦
    div_nonneg (pow_nonneg hϑ _) hden.le, fun _ ↦ ?_⟩
  simp only [expBatchWeights_apply, ← Finset.sum_div]
  have href : ∑ t ∈ Finset.range B, ϑ ^ (B - t - 1) = ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ := by
    simpa only [Nat.sub_sub, add_comm 1] using
      (Finset.sum_range_reflect (fun ℓ ↦ ϑ ^ ℓ) B)
  rw [href, div_self hden.ne']

/-- Exact formula for the exponentially weighted mixing sum. -/
theorem sum_expBatchWeights_mul_pow_eq {ϑ κ_b : ℝ} (hϑκ : ϑ < κ_b) {B : ℕ} (k : ℕ) :
    ∑ t ∈ Finset.range B, expBatchWeights ϑ B k t * κ_b ^ t =
      (κ_b ^ B - ϑ ^ B) / ((κ_b - ϑ) * ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ) := by
  have hdiff : κ_b - ϑ ≠ 0 := (sub_pos.mpr hϑκ).ne'
  simp only [expBatchWeights_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  have hnum : ∑ t ∈ Finset.range B, ϑ ^ (B - t - 1) * κ_b ^ t = (κ_b ^ B - ϑ ^ B) / (κ_b - ϑ) := by
    have hgeom : (∑ t ∈ Finset.range B, κ_b ^ t * ϑ ^ (B - 1 - t)) * (κ_b - ϑ) =
        κ_b ^ B - ϑ ^ B := geom_sum₂_mul κ_b ϑ B
    have hcongr : ∑ t ∈ Finset.range B, ϑ ^ (B - t - 1) * κ_b ^ t =
        ∑ t ∈ Finset.range B, κ_b ^ t * ϑ ^ (B - 1 - t) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm, Nat.sub_right_comm]
    rw [hcongr, eq_div_iff hdiff, hgeom]
  rw [hnum, div_div, mul_comm (κ_b - ϑ)]

/-- Geometric decay bound for the exponentially weighted mixing sum: for $0 \le \vartheta <
\kappa_b$ and $1 \le B$,
$\sum_{t=0}^{B-1} c_t^k \kappa_b^t \le \kappa_b^B / (\kappa_b - \vartheta)$. -/
theorem sum_expBatchWeights_mul_pow_le {ϑ κ_b : ℝ} (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b) {B : ℕ}
    (hB : 1 ≤ B) (k : ℕ) :
    ∑ t ∈ Finset.range B, expBatchWeights ϑ B k t * κ_b ^ t ≤ κ_b ^ B / (κ_b - ϑ) := by
  rw [sum_expBatchWeights_mul_pow_eq hϑκ]
  have hdiff : 0 < κ_b - ϑ := sub_pos.mpr hϑκ
  have hden : 1 ≤ ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ := one_le_sum_range_pow hϑ hB
  have hκ₀ : 0 ≤ κ_b := hϑ.trans hϑκ.le
  calc (κ_b ^ B - ϑ ^ B) / ((κ_b - ϑ) * ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ)
      ≤ κ_b ^ B / ((κ_b - ϑ) * ∑ ℓ ∈ Finset.range B, ϑ ^ ℓ) :=
        div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hϑ B)) (by positivity)
    _ ≤ κ_b ^ B / (κ_b - ϑ) := by
        rw [div_le_div_iff₀ (by positivity) hdiff]
        nlinarith [mul_nonneg (pow_nonneg hκ₀ B) hdiff.le]

end ExpBatchWeights

/-! ### 2. Exponentially Weighted Operator Drift (`lem:weighted-operator-drift`) -/

section OperatorDrift
variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- Weighted matrix power difference
$S_N(r, A_1, A_0) := \sum_{n=1}^N r^n (A_1^n - A_0^n)$
used in the proof of . -/
def weightedPowerDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (A₁ A₀ : Matrix ι ι ℝ) (N : ℕ) : Matrix ι ι ℝ :=
  ∑ n ∈ Finset.Icc 1 N, r ^ n • (A₁ ^ n - A₀ ^ n)

lemma weightedPowerDiff_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (A₁ A₀ : Matrix ι ι ℝ) (N : ℕ) :
    weightedPowerDiff r A₁ A₀ N = ∑ n ∈ Finset.Icc 1 N, r ^ n • (A₁ ^ n - A₀ ^ n) := by
  unfold weightedPowerDiff; rfl

private lemma matrix_pow_sub_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℝ) (n : ℕ) :
    X ^ n - Y ^ n = ∑ m ∈ Finset.range n, X ^ (n - 1 - m) * (X - Y) * Y ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    have hsplit : ∑ m ∈ Finset.range n, X ^ (n - m) * (X - Y) * Y ^ m =
        X * ∑ m ∈ Finset.range n, X ^ (n - 1 - m) * (X - Y) * Y ^ m := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hpos : n - m = (n - 1 - m) + 1 := by omega
      rw [hpos, pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (X ^ (n - 1 - m))]
    rw [hsplit, ← ih, pow_succ', pow_succ']
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel

private lemma matrix_nonneg_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (ℓ : ℕ) (i j : ι) :
    0 ≤ (M ^ ℓ) i j := by
  induction ℓ generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [h]
  | succ ℓ ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (hM k j)

/-- Resolvent-diagonal partial sum bound:
whenever $r > 1$ and $r q_b < 1$, for every $L \ge 0$ and vector $x$,
$\left\|\left(\sum_{\ell=0}^L (r A^\pi)^\ell (\alpha \Sigma_b)\right) x\right\|_\infty \le
\frac{\alpha \widetilde{\sigma}_b}{1 - r q_b} \|x\|_\infty$. -/
theorem norm_sum_pow_mul_diag_mulVec_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α r : ℝ} (hγ₀ : 0 ≤ γ)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hr₁ : 1 ≤ r) (hrq : r * criticContraction P π_b hErg γ α < 1)
    (π : S → PMF A) (L : ℕ) (x : S × A → ℝ) :
    ‖((∑ ℓ ∈ Finset.range (L + 1), (r • criticPropOp P π_b hErg γ α π) ^ ℓ) *
        Matrix.diagonal (fun sa ↦ α * behaviorStatSA P π_b hErg sa)) *ᵥ x‖ ≤
      (α * behaviorSigmaMin P π_b hErg / (1 - r * criticContraction P π_b hErg γ α)) * ‖x‖ := by
  let M : Matrix (S × A) (S × A) ℝ := r • criticPropOp P π_b hErg γ α π
  let D : Matrix (S × A) (S × A) ℝ := Matrix.diagonal (fun sa ↦ α * behaviorStatSA P π_b hErg sa)
  let c : ℝ := α * behaviorSigmaMin P π_b hErg / (1 - r * criticContraction P π_b hErg γ α)
  have hden : 0 < 1 - r * criticContraction P π_b hErg γ α := sub_pos.mpr hrq
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hc₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hMnn : ∀ sa sa', 0 ≤ M sa sa' := fun sa sa' ↦
    mul_nonneg (zero_le_one.trans hr₁) (criticPropOp_nonneg P π_b hErg hγ₀ hα₀.le hα₁ π sa sa')
  have hDnn : ∀ sa sa', 0 ≤ D sa sa' := fun sa sa' ↦ by
    by_cases h : sa = sa'
    · subst h; simp only [D, Matrix.diagonal_apply_eq]
      exact mul_nonneg hα₀.le (behaviorStatSA_pos P π_b hErg sa).le
    · simp [D, Matrix.diagonal_apply_ne _ h]
  have hSnn : ∀ sa sa', 0 ≤ ((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * D) sa sa' := fun sa sa' ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by
      rw [Matrix.sum_apply]; exact Finset.sum_nonneg fun ℓ _ ↦ matrix_nonneg_pow hMnn ℓ sa k)
      (hDnn k sa')
  have hdom : ∀ sa, (D *ᵥ (1 : S × A → ℝ)) sa ≤ ((1 - M) *ᵥ (c • (1 : S × A → ℝ))) sa := by
    intro sa
    have hD1 : (D *ᵥ (1 : S × A → ℝ)) sa = α * behaviorStatSA P π_b hErg sa := by
      simp [D, Matrix.mulVec_diagonal]
    have hM1 : (M *ᵥ (1 : S × A → ℝ)) sa =
        r * (1 - α * (1 - γ) * behaviorStatSA P π_b hErg sa) := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, criticPropOp_mulVec_ones]
    have hIM : ((1 - M) *ᵥ (c • (1 : S × A → ℝ))) sa =
        c * (1 - r * (1 - α * (1 - γ) * behaviorStatSA P π_b hErg sa)) := by
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
        Pi.one_apply, smul_eq_mul, hM1]
    rw [hD1, hIM]
    have hge := behaviorSigmaMin_le P π_b hErg sa
    dsimp only [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    rw [criticContraction_def]
    nlinarith [mul_nonneg hα₀.le (sub_nonneg.mpr hr₁)]
  have hrow : ∀ sa, (((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * D) *ᵥ (1 : S × A → ℝ)) sa ≤ c := by
    intro sa
    rw [← Matrix.mulVec_mulVec]
    have hmono : ((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) *ᵥ (D *ᵥ (1 : S × A → ℝ))) sa ≤
        ((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) *ᵥ ((1 - M) *ᵥ (c • (1 : S × A → ℝ)))) sa := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun sa' _ ↦ mul_le_mul_of_nonneg_left (hdom sa') ?_
      rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun ℓ _ ↦ matrix_nonneg_pow hMnn ℓ sa sa'
    have htel : (∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * (1 - M) = 1 - M ^ (L + 1) := by
      rw [Matrix.sum_mul]
      have hterm : ∀ ℓ, M ^ ℓ * (1 - M) = M ^ ℓ - M ^ (ℓ + 1) := fun ℓ ↦ by
        rw [Matrix.mul_sub, Matrix.mul_one, pow_succ]
      rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_range_sub', pow_zero]
    have hrhs : ((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) *ᵥ
        ((1 - M) *ᵥ (c • (1 : S × A → ℝ)))) sa ≤ c := by
      rw [Matrix.mulVec_mulVec, htel, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
      have hpow_nn : 0 ≤ (M ^ (L + 1) *ᵥ (1 : S × A → ℝ)) sa := by
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
        exact Finset.sum_nonneg fun sa' _ ↦ matrix_nonneg_pow hMnn (L + 1) sa sa'
      nlinarith
    exact hmono.trans hrhs
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc₀ (norm_nonneg x))).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ sa' : S × A, ((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * D) sa sa' * x sa'|
      ≤ ∑ sa' : S × A, |((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * D) sa sa' * x sa'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ sa' : S × A, ((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * D) sa sa' * ‖x‖ :=
        Finset.sum_le_sum fun sa' _ ↦ by
          rw [abs_mul, abs_of_nonneg (hSnn sa sa')]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm x sa') (hSnn sa sa')
    _ = (((∑ ℓ ∈ Finset.range (L + 1), M ^ ℓ) * D) *ᵥ (1 : S × A → ℝ)) sa * ‖x‖ := by
        rw [← Finset.sum_mul]; simp [Matrix.mulVec, dotProduct]
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right (hrow sa) (norm_nonneg x)

omit [Nonempty A] in
/-- Policy difference identity for the critic propagation operator:
$A^{\pi_1} - A^{\pi_0} = \alpha \gamma \Sigma_b (P_{\mathcal{S} \times \mathcal{A}}^{\pi_1} -
P_{\mathcal{S} \times \mathcal{A}}^{\pi_0})$. -/
theorem criticPropOp_sub_eq (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) (γ α : ℝ) (π₁ π₀ : S → PMF A) :
    criticPropOp P π_b hErg γ α π₁ - criticPropOp P π_b hErg γ α π₀ =
      γ • (Matrix.diagonal (fun sa ↦ α * behaviorStatSA P π_b hErg sa) *
        (stateActionTransitionMatrix P π₁ - stateActionTransitionMatrix P π₀)) := by
  ext sa sa'
  simp only [Matrix.sub_apply, criticPropOp_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul]
  ring

omit [DecidableEq S] [DecidableEq A] [Nonempty A] in
/-- Operator $\ell_\infty$ bound on the state-action transition matrix difference:
$\|(P_{\mathcal{S} \times \mathcal{A}}^{\pi_1} - P_{\mathcal{S} \times \mathcal{A}}^{\pi_0})
x\|_\infty \le \|\pi_1 - \pi_0\|_{1, \infty} \|x\|_\infty$. -/
theorem norm_stateActionTransitionMatrix_sub_mulVec_le (P : S → A → PMF S)
    (π₁ π₀ : S → PMF A) (x : S × A → ℝ) :
    ‖(stateActionTransitionMatrix P π₁ - stateActionTransitionMatrix P π₀) *ᵥ x‖ ≤
      policyL1InfDist π₁ π₀ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (policyL1InfDist_nonneg π₁ π₀)
    (norm_nonneg x))).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hsum : ∑ sa' : S × A, (stateActionTransitionMatrix P π₁ -
      stateActionTransitionMatrix P π₀) sa sa' * x sa' =
      ∑ s' : S, (P sa.1 sa.2 s').toReal *
        ∑ a' : A, ((π₁ s' a').toReal - (π₀ s' a').toReal) * x (s', a') := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp only [Matrix.sub_apply, stateActionTransitionMatrix_apply]
    ring
  rw [hsum]
  calc |∑ s' : S, (P sa.1 sa.2 s').toReal *
          ∑ a' : A, ((π₁ s' a').toReal - (π₀ s' a').toReal) * x (s', a')|
      ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal *
          ∑ a' : A, ((π₁ s' a').toReal - (π₀ s' a').toReal) * x (s', a')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * (policyL1InfDist π₁ π₀ * ‖x‖) := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc |∑ a' : A, ((π₁ s' a').toReal - (π₀ s' a').toReal) * x (s', a')|
            ≤ ∑ a' : A, |((π₁ s' a').toReal - (π₀ s' a').toReal) * x (s', a')| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a' : A, |(π₁ s' a').toReal - (π₀ s' a').toReal| * ‖x‖ :=
              Finset.sum_le_sum fun a' _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (Real.norm_eq_abs _ ▸ norm_le_pi_norm x (s', a')) (abs_nonneg _)
          _ = l1VecNorm ((π₁ s').toProbDist - (π₀ s').toProbDist) * ‖x‖ := by
              rw [← Finset.sum_mul, l1VecNorm_def]; rfl
          _ ≤ policyL1InfDist π₁ π₀ * ‖x‖ :=
              mul_le_mul_of_nonneg_right (l1VecNorm_le_policyL1InfDist π₁ π₀ s') (norm_nonneg x)
    _ = policyL1InfDist π₁ π₀ * ‖x‖ := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Weighted power-difference expansion and
operator $\ell_\infty$ bound:
$\|S_N(r, A^{\pi_1}, A^{\pi_0}) x\|_\infty \le
\frac{r \alpha \gamma \widetilde{\sigma}_b}{(1 - r q_b)^2} \|\pi_1 - \pi_0\|_{1, \infty}
\|x\|_\infty$. -/
theorem norm_weightedPowerDiff_mulVec_le (P : S → A → PMF S) (π_b : S → PMF A)
    (hErg : IsErgodicBehavior P π_b) {γ α r : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hr₁ : 1 ≤ r) (hrq : r * criticContraction P π_b hErg γ α < 1)
    (π₁ π₀ : S → PMF A) (N : ℕ) (x : S × A → ℝ) :
    ‖weightedPowerDiff r (criticPropOp P π_b hErg γ α π₁)
        (criticPropOp P π_b hErg γ α π₀) N *ᵥ x‖ ≤
      (r * α * γ * behaviorSigmaMin P π_b hErg /
          (1 - r * criticContraction P π_b hErg γ α) ^ 2) *
        policyL1InfDist π₁ π₀ * ‖x‖ := by
  let A₁ := criticPropOp P π_b hErg γ α π₁
  let A₀ := criticPropOp P π_b hErg γ α π₀
  let D : Matrix (S × A) (S × A) ℝ := Matrix.diagonal (fun sa ↦ α * behaviorStatSA P π_b hErg sa)
  let ΔP : Matrix (S × A) (S × A) ℝ :=
    stateActionTransitionMatrix P π₁ - stateActionTransitionMatrix P π₀
  let q := criticContraction P π_b hErg γ α
  have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
  have hq₀ : 0 ≤ q := criticContraction_nonneg P π_b hErg hγ₀ hγ₁ hα₁
  have hden : 0 < 1 - r * q := sub_pos.mpr hrq
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hexp : weightedPowerDiff r A₁ A₀ N =
      (r * γ) • ∑ m ∈ Finset.range N,
        ((∑ ℓ ∈ Finset.range (N - m), (r • A₁) ^ ℓ) * D) * ΔP * (r • A₀) ^ m := by
    rw [weightedPowerDiff_def]
    have hstep1 : ∑ n ∈ Finset.Icc 1 N, r ^ n • (A₁ ^ n - A₀ ^ n) =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range n,
          (r * γ) • ((r • A₁) ^ (n - 1 - m) * D * ΔP * (r • A₀) ^ m) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [matrix_pow_sub_pow, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hexp_n : (n - 1 - m) + m + 1 = n := by omega
      rw [criticPropOp_sub_eq]
      simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      have hrpow : r ^ n * γ = r * γ * (r ^ m * r ^ (n - 1 - m)) := by
        conv_lhs => rw [← hexp_n]
        rw [pow_add, pow_add, pow_one]; ring
      exact hrpow
    rw [hstep1]
    simp_rw [← Finset.smul_sum]
    congr 1
    have hswap : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range n,
          (r • A₁) ^ (n - 1 - m) * D * ΔP * (r • A₀) ^ m =
        ∑ m ∈ Finset.range N, ∑ ℓ ∈ Finset.range (N - m),
          (r • A₁) ^ ℓ * D * ΔP * (r • A₀) ^ m := by
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          ∑ m ∈ Finset.range n, (r • A₁) ^ (n - 1 - m) * D * ΔP * (r • A₀) ^ m =
          ∑ m ∈ Finset.range N, if m < n then
            (r • A₁) ^ (n - 1 - m) * D * ΔP * (r • A₀) ^ m else 0 := fun n hn ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp only [Finset.mem_range, Finset.mem_filter]
        have hle := (Finset.mem_Icc.mp hn).2
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m < N := Finset.mem_range.mp hm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ ↦ n - 1 - m) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro ℓ hℓ
        refine ⟨ℓ + m + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ ⊢
        omega
      · intro _ _; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.sum_mul]
  rw [hexp, Matrix.smul_mulVec, norm_smul, Real.norm_of_nonneg (mul_nonneg hr₀ hγ₀)]
  have hsum_bd : ‖(∑ m ∈ Finset.range N,
      ((∑ ℓ ∈ Finset.range (N - m), (r • A₁) ^ ℓ) * D) * ΔP * (r • A₀) ^ m) *ᵥ x‖ ≤
      ((α * behaviorSigmaMin P π_b hErg / (1 - r * q)) * policyL1InfDist π₁ π₀ * ‖x‖) *
        ∑ m ∈ Finset.range N, (r * q) ^ m := by
    have hmv : (∑ m ∈ Finset.range N,
        ((∑ ℓ ∈ Finset.range (N - m), (r • A₁) ^ ℓ) * D) * ΔP * (r • A₀) ^ m) *ᵥ x =
        ∑ m ∈ Finset.range N,
          (((∑ ℓ ∈ Finset.range (N - m), (r • A₁) ^ ℓ) * D) * ΔP * (r • A₀) ^ m) *ᵥ x := by
      ext sa; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmv, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hNm : 1 ≤ N - m := Nat.sub_pos_of_lt (Finset.mem_range.mp hm)
    have hNm_eq : N - m = (N - m - 1) + 1 := by omega
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hNm_eq]
    have h1 := norm_sum_pow_mul_diag_mulVec_le P π_b hErg hγ₀ hα₀ hα₁ hr₁ hrq π₁
      (N - m - 1) (ΔP *ᵥ (((r • A₀) ^ m) *ᵥ x))
    have h2 := norm_stateActionTransitionMatrix_sub_mulVec_le P π₁ π₀ (((r • A₀) ^ m) *ᵥ x)
    have h3 : ‖((r • A₀) ^ m) *ᵥ x‖ ≤ (r * q) ^ m * ‖x‖ := by
      rw [smul_pow, Matrix.smul_mulVec, norm_smul, Real.norm_of_nonneg (pow_nonneg hr₀ m),
        mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_pow_criticPropOp_mulVec_le P π_b hErg hγ₀ hγ₁ hα₀.le hα₁ π₀ m x) (pow_nonneg hr₀ m)
    have hbd1 : ‖((∑ ℓ ∈ Finset.range (N - m - 1 + 1), (r • A₁) ^ ℓ) * D) *ᵥ
        (ΔP *ᵥ (((r • A₀) ^ m) *ᵥ x))‖ ≤
        (α * behaviorSigmaMin P π_b hErg / (1 - r * q)) *
          (policyL1InfDist π₁ π₀ * ((r * q) ^ m * ‖x‖)) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 (policyL1InfDist_nonneg π₁ π₀))) (by positivity))
    exact hbd1.trans_eq (by ring)
  have hgeom : ∑ m ∈ Finset.range N, (r * q) ^ m ≤ (1 - r * q)⁻¹ := by
    rw [geom_sum_eq hrq.ne, inv_eq_one_div]
    have hsub_ne : r * q - 1 ≠ 0 := sub_ne_zero.mpr hrq.ne
    have heq : ((r * q) ^ N - 1) / (r * q - 1) = (1 - (r * q) ^ N) / (1 - r * q) := by
      field_simp [hsub_ne, hden.ne']; ring
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have hpow : 0 ≤ (r * q) ^ N := pow_nonneg (mul_nonneg hr₀ hq₀) N
    linarith
  calc r * γ * ‖(∑ m ∈ Finset.range N,
          ((∑ ℓ ∈ Finset.range (N - m), (r • A₁) ^ ℓ) * D) * ΔP * (r • A₀) ^ m) *ᵥ x‖
      ≤ r * γ * (((α * behaviorSigmaMin P π_b hErg / (1 - r * q)) *
          policyL1InfDist π₁ π₀ * ‖x‖) * (1 - r * q)⁻¹) :=
        mul_le_mul_of_nonneg_left (hsum_bd.trans (mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (mul_nonneg (by positivity) (policyL1InfDist_nonneg π₁ π₀))
            (norm_nonneg x)))) (mul_nonneg hr₀ hγ₀)
    _ = (r * α * γ * behaviorSigmaMin P π_b hErg / (1 - r * q) ^ 2) *
          policyL1InfDist π₁ π₀ * ‖x‖ := by
        field_simp [hden.ne']

/-- Reindexing identity:
for any $K \ge 1$ and $s \in \mathcal{S}$,
$\mathbb{E}\left[\sum_{j=1}^{\widehat{K}} E_j^{(\widehat{K})}(s)\right] =
\frac{\rho^{-1} - 1}{\rho^{-K} - 1} \sum_{j=1}^{K-1} \rho^{-(j-1)}
\mathbb{E}\left[\langle J_s(\pi_\tau^* - \pi_{j-1}),
S_{j, K-j} (Q_\tau^{\pi_{j-1}} - Q_\tau^{j-1}) \rangle\right]$. -/
theorem weighted_expected_termE_eq {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) (r : S → A → ℝ) {h : (A → ℝ) → EReal}
    (hh : IsSimplexMirror h) {τ γ η : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π₀ : S → PMF A) (hη : 0 < η) (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ)
    {K : ℕ} (hK : 0 < K) (s : S) :
    ∫ p : BehaviorPath A S × Fin K,
        (∑ j ∈ Finset.Icc 1 p.2.1,
          termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α p.2.1 j p.1 s)
        ∂(offPolicyProdMeasure P π_b s₀ K hK hη hτ) =
      (((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1)) *
        ∑ j ∈ Finset.Icc 1 (K - 1), (pmdContraction η τ)⁻¹ ^ (j - 1) *
          ∫ ω, dotProduct
            (stateSelectVec s (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
            (weightedPowerDiff (pmdContraction η τ)⁻¹
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω))
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
              (K - j) *ᵥ
              (regPolicyQValue P r h τ hγ₀ hγ₁
                  (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
                stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
            ∂(behaviorPathMeasure P π_b s₀) := by
  let μp := behaviorPathMeasure P π_b s₀
  let rInv := (pmdContraction η τ)⁻¹
  let πStar := regOptPolicy P r hh hτ.le hγ₀ hγ₁
  have hE_int (k : ℕ) : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 k,
      termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s) μp :=
    integrable_finsetSum _ fun j _ ↦
      integrable_termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α μp k j s
  rw [(integral_offPolicyProdMeasure P π_b s₀ K hK hη hτ (fun k ↦ hE_int k.1)).2]
  simp_rw [kHatPMF_toReal_eq_inv_pow K hK hη hτ, mul_assoc, ← Finset.mul_sum]
  congr 1
  have hfin_eq : ∑ k : Fin K, rInv ^ k.1 * ∫ ω, (∑ j ∈ Finset.Icc 1 k.1,
        termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k.1 j ω s) ∂μp =
      ∑ k ∈ Finset.range K, rInv ^ k * ∫ ω, (∑ j ∈ Finset.Icc 1 k,
        termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s) ∂μp :=
    Fin.sum_univ_eq_sum_range (fun k ↦ rInv ^ k * ∫ ω, (∑ j ∈ Finset.Icc 1 k,
      termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s) ∂μp) K
  rw [hfin_eq]
  have hpull_k : ∀ k ∈ Finset.range K,
      rInv ^ k * ∫ ω, (∑ j ∈ Finset.Icc 1 k,
        termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s) ∂μp =
      ∫ ω, (∑ j ∈ Finset.Icc 1 k,
        rInv ^ k * termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s) ∂μp := fun k _ ↦ by
    rw [← integral_const_mul]
    congr 1; ext ω; rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hpull_k, ← integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun j _ ↦
      (integrable_termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α μp k j s).const_mul _]
  have hS_int (j : ℕ) : Integrable (fun ω ↦ dotProduct
      (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
      (weightedPowerDiff rInv
        (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω))
        (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
        (K - j) *ᵥ
        (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
          stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))) μp := by
    obtain ⟨Fπj, hFπj⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α j
    obtain ⟨Fπm, hFπm⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α (j - 1)
    obtain ⟨FQm, hFQm⟩ := stochCritic_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α (j - 1)
    have hle : batchOffset B (j - 1) ≤ batchOffset B j := batchOffset_mono B (Nat.sub_le j 1)
    obtain ⟨Fπm', hFπm'⟩ := factors_prefix_of_le hle ⟨Fπm, hFπm⟩
    obtain ⟨FQm', hFQm'⟩ := factors_prefix_of_le hle ⟨FQm, hFQm⟩
    exact integrable_of_factors_prefix μp (batchOffset B j)
      ⟨fun w ↦ dotProduct (stateSelectVec s πStar (Fπm' w))
          (weightedPowerDiff rInv (criticPropOp P π_b hErg γ α (Fπj w))
            (criticPropOp P π_b hErg γ α (Fπm' w)) (K - j) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπm' w) - FQm' w)),
        fun ω ↦ by dsimp only; rw [hFπj ω, hFπm' ω, hFQm' ω]⟩
  have hpull_j : ∀ j ∈ Finset.Icc 1 (K - 1),
      rInv ^ (j - 1) * ∫ ω, dotProduct
        (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
        (weightedPowerDiff rInv
          (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω))
          (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
          (K - j) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
            stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) ∂μp =
      ∫ ω, rInv ^ (j - 1) * dotProduct
        (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
        (weightedPowerDiff rInv
          (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω))
          (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
          (K - j) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
            stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) ∂μp := fun j _ ↦
    (integral_const_mul _ _).symm
  rw [Finset.sum_congr rfl hpull_j, ← integral_finsetSum _ fun j _ ↦ (hS_int j).const_mul _]
  congr 1; ext ω
  have hswap : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 k,
        rInv ^ k * termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s =
      ∑ j ∈ Finset.Icc 1 (K - 1), ∑ k ∈ Finset.Icc j (K - 1),
        rInv ^ k * termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s := by
    have h1 : ∀ k ∈ Finset.range K,
        ∑ j ∈ Finset.Icc 1 k,
          rInv ^ k * termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s =
        ∑ j ∈ Finset.Icc 1 (K - 1), if j ≤ k then
          rInv ^ k * termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s else 0 := by
      intro k hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
      have hkK : k < K := Finset.mem_range.mp hk
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hj).2
    omega
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ K - 1 := (Finset.mem_Icc.mp hj).2
  have hbij : ∑ k ∈ Finset.Icc j (K - 1),
        rInv ^ k * termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α k j ω s =
      ∑ n ∈ Finset.Icc 1 (K - j),
        rInv ^ (j - 1) * (rInv ^ n *
          dotProduct (stateSelectVec s πStar
            (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
          (((criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω) ^ n) -
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) ^ n)) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
              stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))) := by
    refine Finset.sum_bij (fun k _ ↦ k - j + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro n hn
      refine ⟨j + n - 1, ?_, by simp only [Finset.mem_Icc] at hn; omega⟩
      simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [termE_def, ← mul_assoc, ← pow_add]
      have hexp : j - 1 + (k - j + 1) = k := by omega
      rw [hexp]
  rw [hbij, ← Finset.mul_sum]
  congr 1
  rw [weightedPowerDiff_def]
  have hmv : (∑ n ∈ Finset.Icc 1 (K - j), rInv ^ n •
      ((criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω) ^ n) -
        (criticPropOp P π_b hErg γ α
          (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) ^ n))) *ᵥ
      (regPolicyQValue P r h τ hγ₀ hγ₁
          (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
        stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) =
      ∑ n ∈ Finset.Icc 1 (K - j), rInv ^ n •
        (((criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω) ^ n) -
            (criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) ^ n)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
            stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) := by
    ext sa
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hmv, dotProduct_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]

/-- **Exponentially weighted operator drift**: whenever $\rho^{-1} q_b < 1$, for every $K \ge 1$
(and in particular $K \ge 2$) and $s \in \mathcal{S}$,
$\left|\mathbb{E}\left[\sum_{j=1}^{\widehat{K}} E_j^{(\widehat{K})}(s)\right]\right| \le
\frac{4 \alpha \gamma \widetilde{\sigma}_b \eta (1 + \tau\gamma H_h)}
{\lambda (1 - \gamma) (1 - \rho^{-1} q_b)^2}
\left(\frac{1 + \tau\gamma H_h}{1 - \gamma} + \tau L_h\right)$. -/
theorem abs_weighted_expected_termE_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) {r : S → A → ℝ} (hr : IsNormalizedReward r)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {lam : ℝ}
    (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀)
    {τ γ η : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hη : 0 < η)
    {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α)
    (hrq : (pmdContraction η τ)⁻¹ * criticContraction P π_b hErg γ α < 1)
    {K : ℕ} (hK : 0 < K) (s : S) :
    |∫ p : BehaviorPath A S × Fin K,
        (∑ j ∈ Finset.Icc 1 p.2.1,
          termE P π_b hErg r h hh hτ.le hγ₀ hγ₁ π₀ hη B c α p.2.1 j p.1 s)
        ∂(offPolicyProdMeasure P π_b s₀ K hK hη hτ)| ≤
      (4 * α * γ * behaviorSigmaMin P π_b hErg * η * (1 + τ * γ * simplexMirrorBound h) /
        (lam * (1 - γ) * (1 - (pmdContraction η τ)⁻¹ * criticContraction P π_b hErg γ α) ^ 2)) *
        ((1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ) := by
  let μp := behaviorPathMeasure P π_b s₀
  let ρ := pmdContraction η τ
  let rInv := ρ⁻¹
  let πStar := regOptPolicy P r hh hτ.le hγ₀ hγ₁
  let M : ℝ := (1 + τ * γ * simplexMirrorBound h) / (1 - γ) + τ * trajLipschitz h π₀ τ γ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hα₀ : 0 < α := hB.alpha_pos
  have hH := hh.mirrorBound_nonneg
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hρ₀ : 0 < ρ := pmdContraction_pos hη hτ.le
  have hρ₁ : ρ < 1 := pmdContraction_lt_one hη hτ
  have hrInv_gt : 1 < rInv := by dsimp only [rInv, ρ]; rw [inv_pmdContraction]; nlinarith
  have hrInv₀ : 0 < rInv := zero_lt_one.trans hrInv_gt
  have hrInv_sub_pos : 0 < rInv - 1 := sub_pos.mpr hrInv_gt
  have hrInvK_sub_pos : 0 < rInv ^ K - 1 := sub_pos.mpr (one_lt_pow₀ hrInv_gt hK.ne')
  have hden : 0 < 1 - rInv * criticContraction P π_b hErg γ α := sub_pos.mpr hrq
  let C_S : ℝ := (4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ)) *
    ((rInv * α * γ * behaviorSigmaMin P π_b hErg /
        (1 - rInv * criticContraction P π_b hErg γ α) ^ 2) * ((η / lam) * M))
  have hCS₀ : 0 ≤ C_S := by dsimp only [C_S]; positivity
  rw [weighted_expected_termE_eq hErg s₀ r hh hτ hγ₀ hγ₁ π₀ hη B c α hK s, abs_mul,
    abs_of_pos (div_pos hrInv_sub_pos hrInvK_sub_pos)]
  have hpt : ∀ j ∈ Finset.Icc 1 (K - 1),
      |rInv ^ (j - 1) * ∫ ω, dotProduct
          (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
          (weightedPowerDiff rInv
            (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω))
            (criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) (K - j) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
              stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) ∂μp| ≤
        rInv ^ (j - 1) * C_S := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hj1
    simp only [Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hrInv₀.le m)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hrInv₀.le m)
    have hfn_int : Integrable (fun ω ↦ dotProduct
        (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω))
        (weightedPowerDiff rInv
          (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (m + 1) ω))
          (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω))
          (K - (m + 1)) *ᵥ
          (regPolicyQValue P r h τ hγ₀ hγ₁ (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω) -
            stochCritic P r h hh τ γ hτ.le π₀ η hη B c α m ω))) μp := by
      obtain ⟨Fπj, hFπj⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α (m + 1)
      obtain ⟨Fπm, hFπm⟩ := stochPolicy_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α m
      obtain ⟨FQm, hFQm⟩ := stochCritic_factors_prefix P r h hh τ γ hτ.le π₀ η hη B c α m
      have hle : batchOffset B m ≤ batchOffset B (m + 1) := batchOffset_mono B (Nat.le_succ m)
      obtain ⟨Fπm', hFπm'⟩ := factors_prefix_of_le hle ⟨Fπm, hFπm⟩
      obtain ⟨FQm', hFQm'⟩ := factors_prefix_of_le hle ⟨FQm, hFQm⟩
      exact integrable_of_factors_prefix μp (batchOffset B (m + 1))
        ⟨fun w ↦ dotProduct (stateSelectVec s πStar (Fπm' w))
            (weightedPowerDiff rInv (criticPropOp P π_b hErg γ α (Fπj w))
              (criticPropOp P π_b hErg γ α (Fπm' w)) (K - (m + 1)) *ᵥ
              (regPolicyQValue P r h τ hγ₀ hγ₁ (Fπm' w) - FQm' w)),
          fun ω ↦ by dsimp only; rw [hFπj ω, hFπm' ω, hFQm' ω]⟩
    calc |∫ ω, dotProduct
            (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω))
            (weightedPowerDiff rInv
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (m + 1) ω))
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω)) (K - (m + 1)) *ᵥ
              (regPolicyQValue P r h τ hγ₀ hγ₁
                  (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω) -
                stochCritic P r h hh τ γ hτ.le π₀ η hη B c α m ω)) ∂μp|
        ≤ ∫ ω, |dotProduct
            (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω))
            (weightedPowerDiff rInv
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (m + 1) ω))
              (criticPropOp P π_b hErg γ α
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω)) (K - (m + 1)) *ᵥ
              (regPolicyQValue P r h τ hγ₀ hγ₁
                  (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω) -
                stochCritic P r h hh τ γ hτ.le π₀ η hη B c α m ω))| ∂μp :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω : BehaviorPath A S, C_S ∂μp := by
          refine integral_mono hfn_int.abs (integrable_const C_S) fun ω ↦ ?_
          let π_j := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (m + 1) ω
          let π_m := stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α m ω
          let Q_m := stochCritic P r h hh τ γ hτ.le π₀ η hη B c α m ω
          have hcrit : ‖regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m‖ ≤
              2 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) := by
            rw [norm_sub_rev]
            exact uniform_stochCritic_error_norm_le hr hh hτ.le hγ₀ hγ₁ π₀ hη hB m ω
          have hpol : policyL1InfDist π_j π_m ≤ (η / lam) * M :=
            policy_l1_inf_sub_le hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hB m ω
          have hSbd := norm_weightedPowerDiff_mulVec_le P π_b hErg hγ₀ hγ₁ hB.alpha_pos
            hB.alpha_le_one hrInv_gt.le hrq π_j π_m (K - (m + 1))
            (regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m)
          calc |dotProduct (stateSelectVec s πStar π_m)
                  (weightedPowerDiff rInv (criticPropOp P π_b hErg γ α π_j)
                    (criticPropOp P π_b hErg γ α π_m) (K - (m + 1)) *ᵥ
                    (regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m))|
              ≤ l1VecNorm (stateSelectVec s πStar π_m) *
                  ‖weightedPowerDiff rInv (criticPropOp P π_b hErg γ α π_j)
                    (criticPropOp P π_b hErg γ α π_m) (K - (m + 1)) *ᵥ
                    (regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m)‖ :=
                abs_dotProduct_le_l1VecNorm_mul_norm _ _
            _ ≤ 2 * ((rInv * α * γ * behaviorSigmaMin P π_b hErg /
                    (1 - rInv * criticContraction P π_b hErg γ α) ^ 2) *
                  policyL1InfDist π_j π_m * ‖regPolicyQValue P r h τ hγ₀ hγ₁ π_m - Q_m‖) :=
                mul_le_mul (l1VecNorm_stateSelectVec_le_two s πStar π_m) hSbd
                  (norm_nonneg _) zero_le_two
            _ ≤ 2 * ((rInv * α * γ * behaviorSigmaMin P π_b hErg /
                    (1 - rInv * criticContraction P π_b hErg γ α) ^ 2) *
                  ((η / lam) * M) * (2 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul
                  (mul_le_mul_of_nonneg_left hpol (by positivity))
                  hcrit (norm_nonneg _) (by positivity)) zero_le_two
            _ = C_S := by dsimp only [C_S]; ring
      _ = C_S := by simp [integral_const]
  have hsum_j : ∑ j ∈ Finset.Icc 1 (K - 1), rInv ^ (j - 1) = (rInv ^ (K - 1) - 1) / (rInv - 1) := by
    have hbij : ∑ j ∈ Finset.Icc 1 (K - 1), rInv ^ (j - 1) =
        ∑ m ∈ Finset.range (K - 1), rInv ^ m := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm
        refine ⟨m + 1, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro _ _; rfl
    rw [hbij, geom_sum_eq hrInv_gt.ne']
  have hwt_le_rho : ((rInv - 1) / (rInv ^ K - 1)) * ∑ j ∈ Finset.Icc 1 (K - 1), rInv ^ (j - 1) ≤
      ρ := by
    rw [hsum_j, show (rInv - 1) / (rInv ^ K - 1) * ((rInv ^ (K - 1) - 1) / (rInv - 1)) =
        (rInv ^ (K - 1) - 1) / (rInv ^ K - 1) by
          field_simp [hrInv_sub_pos.ne', hrInvK_sub_pos.ne'],
      div_le_iff₀ hrInvK_sub_pos]
    have hpow : ρ * rInv ^ K = rInv ^ (K - 1) := by
      have hK_eq : K = (K - 1) + 1 := by omega
      conv_lhs => rw [hK_eq, pow_succ']
      rw [← mul_assoc, mul_inv_cancel₀ hρ₀.ne', one_mul]
    nlinarith [hpow, hρ₁]
  calc ((rInv - 1) / (rInv ^ K - 1)) *
        |∑ j ∈ Finset.Icc 1 (K - 1), rInv ^ (j - 1) * ∫ ω, dotProduct
          (stateSelectVec s πStar (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω))
          (weightedPowerDiff rInv
            (criticPropOp P π_b hErg γ α (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α j ω))
            (criticPropOp P π_b hErg γ α
              (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) (K - j) *ᵥ
            (regPolicyQValue P r h τ hγ₀ hγ₁
                (stochPolicy P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω) -
              stochCritic P r h hh τ γ hτ.le π₀ η hη B c α (j - 1) ω)) ∂μp|
      ≤ ((rInv - 1) / (rInv ^ K - 1)) * ∑ j ∈ Finset.Icc 1 (K - 1), rInv ^ (j - 1) * C_S :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hpt)) (div_nonneg hrInv_sub_pos.le hrInvK_sub_pos.le)
    _ = (((rInv - 1) / (rInv ^ K - 1)) * ∑ j ∈ Finset.Icc 1 (K - 1), rInv ^ (j - 1)) * C_S := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ ρ * C_S := mul_le_mul_of_nonneg_right hwt_le_rho hCS₀
    _ = (4 * α * γ * behaviorSigmaMin P π_b hErg * η * (1 + τ * γ * simplexMirrorBound h) /
          (lam * (1 - γ) * (1 - rInv * criticContraction P π_b hErg γ α) ^ 2)) * M := by
        dsimp only [C_S, rInv]
        field_simp [hρ₀.ne', hlam.ne', h1γ.ne', hden.ne']

end OperatorDrift

end Papers.arxiv_2609_39837

end
end
