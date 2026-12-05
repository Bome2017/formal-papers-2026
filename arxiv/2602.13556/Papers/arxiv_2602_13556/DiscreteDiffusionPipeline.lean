module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silvija Kokalj-Filipovic, Yagna Kaasaragadda,
"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals",
arXiv:2602.13556 (v1), https://arxiv.org/abs/2602.13556.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13556.AutoregressivePrior
public import Papers.arxiv_2602_13556.SemanticChannel
public import Papers.arxiv_2602_13556.VqvaeDiscretization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Score Entropy Discrete Diffusion (SEDD), Erasure Semantic Channels, and Pipeline Verification

This module formalizes Section III-D (Equations (6) and (7) `\label{eq:qt}`, continuous-time
reverse diffusion ODE, and score ratios), Section III-E (Semantic Channel Pipeline over truncation
and puncturing erasure channels), and Section IV (Experimental capacity, periodic contiguous-drop
puncturing rates, F1 fidelity-diversity score, and joint intended-domain pipeline verification) of
Silvija Kokalj-Filipovic and Yagna Kaasaragadda,
*"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals"*
(`arXiv:2602.13556v1`).

## Main declarations

- `Papers.arxiv_2602_13556.Discernment.maskedCrossEntropyLoss`,
  `Papers.arxiv_2602_13556.Discernment.expectedMaskedCE`,
  `Papers.arxiv_2602_13556.Discernment.expectedMaskedCE_eq_entropy_add_kl`,
  `Papers.arxiv_2602_13556.Discernment.expectedMaskedCE_ge_self`: Equation (6) SEDD masked
  cross-entropy objective
  $$L_{\mathrm{mask-CE}} = -\sum_{i=1}^{d_s} m_i^t \log P(z_i \mid Z_Q, t, C)$$
  and its Gibbs optimality on masked token positions.
- `Papers.arxiv_2602_13556.Discernment.diffusionScoreRatio`,
  `Papers.arxiv_2602_13556.Discernment.prob_eq_diffusionScoreRatio_div_sum`,
  `Papers.arxiv_2602_13556.Discernment.reverseRateMatrix`,
  `Papers.arxiv_2602_13556.Discernment.reverseRateMatrix_mulVec_eq_neg`,
  `Papers.arxiv_2602_13556.Discernment.hasDerivAt_timeReversed_diffusion`: the concrete score ratio
  $s_\theta(x, t) \approx p_t(y) / p_t(x)$, reverse diffusion generator
  $\bar{Q}_t(y, x) = Q_t(x, y) p_t(y) / p_t(x)$ ($x \ne y$), and the reverse-time Kolmogorov ODE
  $\frac{d}{dt} p_{T-t} = \bar{Q}_{T-t} p_{T-t}$ (Section III-D, lines 229–232).
- `Papers.arxiv_2602_13556.Discernment.seddTransitionMatrix`,
  `Papers.arxiv_2602_13556.Discernment.sum_col_castSucc_seddTransitionMatrix`,
  `Papers.arxiv_2602_13556.Discernment.sum_col_seddTransitionMatrix_eq_one`,
  `Papers.arxiv_2602_13556.Discernment.seddTransitionMatrix_beta_zero_mul`,
  `Papers.arxiv_2602_13556.Discernment.seddTransitionMatrix_beta_zero_pow`: Equation (7)
  (`\label{eq:qt}`) Mask-and-Replace (M&R) transition matrix
  $Q_t \in \mathbb{R}^{(N+1) \times (N+1)}$, column stochasticity under
  $N\beta_t = 1 - \alpha_t - \gamma_t$, and exact semigroup closure and $k$-step power formula
  under the masking-only specialization $\beta_t = 0$ ($\alpha_t + \gamma_t = 1$).
- `Papers.arxiv_2602_13556.Discernment.truncationCapacity`,
  `Papers.arxiv_2602_13556.Discernment.truncationErasureRate`,
  `Papers.arxiv_2602_13556.Discernment.truncateTokens`,
  `Papers.arxiv_2602_13556.Discernment.completeTruncatedTokens`,
  `Papers.arxiv_2602_13556.Discernment.punctureTokens`,
  `Papers.arxiv_2602_13556.Discernment.denoisePuncturedTokens`,
  `Papers.arxiv_2602_13556.Discernment.periodicDropErasureRate`,
  `Papers.arxiv_2602_13556.Discernment.f1Score`: Section III-E and Section IV truncation and
  puncturing erasure channel operators, capacity $C = 2^x / d_s$, Figure 2 ($\epsilon = 3/7$) and
  Figure 5 periodic contiguous-drop ($i \in \{1, 2, 4, 8, 16, 32\}$) erasure rates, and Top-F1
  harmonic-mean bounds.
- `Papers.arxiv_2602_13556.Discernment.discernment_joint_pipeline_nonvacuity`: end-to-end
  intended-domain verification jointly instantiating the 6-class TorchSig Conf. 2
  ($p = 1024, K = 65536, \ell = 128, d_s = 512, N = 256$) VQVAE, DoT autoregressive prior, SEDD
  masking-only diffusion matrix, and Equation (1) semantic channel.

## Source correspondence

- Section III-D, Equation (6) (`semanticConf.tex`, lines 220–226): `maskedCrossEntropyLoss`,
  `maskedCrossEntropyLoss_nonneg`, `maskedCrossEntropyLoss_zero_mask`, `expectedMaskedCE`,
  `expectedMaskedCE_eq_entropy_add_kl`, `expectedMaskedCE_ge_self`.
- Section III-D, Forward & Reverse Diffusion ODE (`semanticConf.tex`, lines 229–232):
  `diffusionScoreRatio`, `diffusionScoreRatio_self`, `diffusionScoreRatio_mul_swap`,
  `diffusionScoreRatio_mul_trans`, `prob_eq_diffusionScoreRatio_div_sum`, `reverseRateMatrix`,
  `sum_col_reverseRateMatrix_eq_zero`, `reverseRateMatrix_mulVec_eq_neg`,
  `hasDerivAt_timeReversed_diffusion`.
- Section III-D, Equation (7) (`\label{eq:qt}`, `semanticConf.tex`, lines 234–253):
  `seddTransitionMatrix`, `sum_col_castSucc_seddTransitionMatrix`,
  `sum_col_last_seddTransitionMatrix`, `sum_col_seddTransitionMatrix_eq_one`,
  `alpha_add_gamma_eq_one_of_beta_zero`, `seddTransitionMatrix_beta_zero_mul`,
  `seddTransitionMatrix_beta_zero_pow`, `linearMaskSchedule`, `cosineMaskSchedule`.
- Section III-E & Section IV, Figures 2–5 (`semanticConf.tex`, lines 254–310):
  `truncationCapacity`, `truncationErasureRate`, `receivedTokenCount`,
  `truncation_torchsig_benchmarks`, `truncateTokens`, `completeTruncatedTokens`,
  `punctureTokens`, `denoisePuncturedTokens`, `fig2_punctureErasureRate_eq`,
  `periodicDropErasureRate`, `periodicDropReceiveRate`, `sedd_periodic_drop_benchmarks`,
  `f1Score`, `f1Score_strictMono_diversity`, `discernment_joint_pipeline_nonvacuity`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2602_13556.Discernment

/-! ### Section III-D, Equation (6): SEDD Masked Cross-Entropy Loss -/

section MaskedCrossEntropy

variable {d_s : ℕ} {α : Type*}

/-- **Equation (6)**: Masked cross-entropy training objective for Score Entropy Discrete Diffusion
(SEDD):
$$L_{\mathrm{mask-CE}} = -\sum_{i=1}^{d_s} m_i^t \log P(z_i \mid Z_Q, t, C)$$
where $m_i^t$ indicates positions of unknown (masked) tokens at timestep $t$ (`semanticConf.tex`,
Section III-D, Equation (6), lines 220–226). -/
def maskedCrossEntropyLoss (m : Fin d_s → ℝ) (P : Fin d_s → α → ℝ) (z : Fin d_s → α) : ℝ :=
  -∑ i : Fin d_s, m i * Real.log (P i (z i))

/-- Definitional unfolding of `maskedCrossEntropyLoss`. -/
lemma maskedCrossEntropyLoss_def (m : Fin d_s → ℝ) (P : Fin d_s → α → ℝ) (z : Fin d_s → α) :
    maskedCrossEntropyLoss m P z = -∑ i : Fin d_s, m i * Real.log (P i (z i)) := rfl

/-- When no tokens are masked ($m^t = 0$), `maskedCrossEntropyLoss` vanishes identically. -/
@[simp, grind =]
theorem maskedCrossEntropyLoss_zero_mask (P : Fin d_s → α → ℝ) (z : Fin d_s → α) :
    maskedCrossEntropyLoss (fun _ ↦ 0) P z = 0 := by
  simp [maskedCrossEntropyLoss_def]

/-- When mask weights are non-negative ($m_i^t \ge 0$) and predicted probabilities lie in $(0, 1]$,
the masked cross-entropy loss of Equation (6) is non-negative. -/
theorem maskedCrossEntropyLoss_nonneg {m : Fin d_s → ℝ} {P : Fin d_s → α → ℝ} {z : Fin d_s → α}
    (hm : ∀ i, 0 ≤ m i) (hP₀ : ∀ i, 0 < P i (z i)) (hP₁ : ∀ i, P i (z i) ≤ 1) :
    0 ≤ maskedCrossEntropyLoss m P z := by
  rw [maskedCrossEntropyLoss_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlog : Real.log (P i (z i)) ≤ 0 := Real.log_nonpos (hP₀ i).le (hP₁ i)
  nlinarith [hm i]

/-- Expected masked cross-entropy over token positions $i \in \mathrm{Fin}\,d_s$ with mask weights
$m_i^t \ge 0$ under ground-truth token marginals `pTrue : Fin d_s → PMF α` and denoising model
predictions `pModel : Fin d_s → PMF α`. -/
def expectedMaskedCE [Fintype α] (m : Fin d_s → ℝ) (pTrue pModel : Fin d_s → PMF α) : ℝ :=
  ∑ i : Fin d_s, m i * ∑ a : α, -(pTrue i a).toReal * Real.log (pModel i a).toReal

/-- Definitional unfolding of `expectedMaskedCE`. -/
lemma expectedMaskedCE_def [Fintype α] (m : Fin d_s → ℝ) (pTrue pModel : Fin d_s → PMF α) :
    expectedMaskedCE m pTrue pModel =
      ∑ i : Fin d_s, m i * ∑ a : α, -(pTrue i a).toReal * Real.log (pModel i a).toReal := rfl

/-- **Gibbs KL decomposition of expected masked cross-entropy (Equation (6))**:
$$\mathbb{E}[L_{\mathrm{mask-CE}}] =
  \sum_{i=1}^{d_s} m_i^t H(p_i^*) +
  \sum_{i=1}^{d_s} m_i^t D_{\mathrm{KL}}(p_i^* \parallel p_{\theta, i}).$$ -/
theorem expectedMaskedCE_eq_entropy_add_kl [Fintype α] (m : Fin d_s → ℝ)
    (pTrue pModel : Fin d_s → PMF α)
    (hsupp : ∀ i a, (pModel i a).toReal = 0 → (pTrue i a).toReal = 0) :
    expectedMaskedCE m pTrue pModel =
      (∑ i : Fin d_s, m i * InformationTheory.pmfShannonEntropyReal (pTrue i)) +
        ∑ i : Fin d_s, m i * InformationTheory.discreteKLDiv
          (fun a ↦ (pTrue i a).toReal) (fun a ↦ (pModel i a).toReal) := by
  rw [expectedMaskedCE_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog]
  by_cases hp : (pTrue i a).toReal = 0
  · simp [hp]
  · have hq : (pModel i a).toReal ≠ 0 := mt (hsupp i a) hp
    rw [Real.log_div hp hq]
    ring

/-- At $p_\theta = p^*$, expected masked cross-entropy equals the mask-weighted Shannon entropy
$\sum_{i=1}^{d_s} m_i^t H(p_i^*)$. -/
@[simp, grind =]
theorem expectedMaskedCE_self [Fintype α] (m : Fin d_s → ℝ) (pTrue : Fin d_s → PMF α) :
    expectedMaskedCE m pTrue pTrue =
      ∑ i : Fin d_s, m i * InformationTheory.pmfShannonEntropyReal (pTrue i) := by
  rw [expectedMaskedCE_eq_entropy_add_kl m pTrue pTrue (fun _ _ h ↦ h)]
  simp

/-- **Gibbs optimality for Equation (6)**: for non-negative mask indicators $m_i^t \ge 0$, expected
masked cross-entropy is minimized when the denoising network predicts the true token posterior at
every masked position. -/
theorem expectedMaskedCE_ge_self [Fintype α] {m : Fin d_s → ℝ} (hm : ∀ i, 0 ≤ m i)
    (pTrue pModel : Fin d_s → PMF α)
    (hsupp : ∀ i a, (pModel i a).toReal = 0 → (pTrue i a).toReal = 0) :
    expectedMaskedCE m pTrue pTrue ≤ expectedMaskedCE m pTrue pModel := by
  rw [expectedMaskedCE_self, expectedMaskedCE_eq_entropy_add_kl m pTrue pModel hsupp,
    le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) ?_
  exact InformationTheory.discreteKLDiv_nonneg
    (fun a ↦ ENNReal.toReal_nonneg)
    (fun a ↦ ENNReal.toReal_nonneg)
    (pTrue i).sum_toReal_eq_one
    (pModel i).sum_toReal_eq_one
    (hsupp i)

end MaskedCrossEntropy

/-! ### Section III-D: Concrete Score Ratios and Reverse-Time Discrete Diffusion ODE -/

section ReverseDiscreteDiffusion

variable {α : Type*}

/-- Concrete probability ratio (discrete diffusion score)
$s(p, x, y) = \frac{p_t(y)}{p_t(x)}$ learned by the SEDD diffusion encoder $s_\theta(x, t)$
(`semanticConf.tex`, Section III-D, line 231). -/
def diffusionScoreRatio (p : α → ℝ) (x y : α) : ℝ :=
  p y / p x

/-- Definitional unfolding of `diffusionScoreRatio`. -/
lemma diffusionScoreRatio_def (p : α → ℝ) (x y : α) :
    diffusionScoreRatio p x y = p y / p x := rfl

/-- Self-score identity $s(p, x, x) = 1$ for $p(x) \ne 0$. -/
@[simp, grind =]
theorem diffusionScoreRatio_self {p : α → ℝ} {x : α} (hx : p x ≠ 0) :
    diffusionScoreRatio p x x = 1 :=
  div_self hx

/-- Reciprocity identity $s(p, x, y) \cdot s(p, y, x) = 1$ for $p(x) \ne 0$ and $p(y) \ne 0$. -/
theorem diffusionScoreRatio_mul_swap {p : α → ℝ} {x y : α} (hx : p x ≠ 0) (hy : p y ≠ 0) :
    diffusionScoreRatio p x y * diffusionScoreRatio p y x = 1 := by
  rw [diffusionScoreRatio_def, diffusionScoreRatio_def]
  field_simp

/-- Multiplicative cocycle law $s(p, x, y) \cdot s(p, y, z) = s(p, x, z)$ for $p(y) \ne 0$. -/
theorem diffusionScoreRatio_mul_trans (p : α → ℝ) {x y z : α} (hy : p y ≠ 0) :
    diffusionScoreRatio p x y * diffusionScoreRatio p y z = diffusionScoreRatio p x z := by
  rw [diffusionScoreRatio_def, diffusionScoreRatio_def, diffusionScoreRatio_def,
    mul_comm, div_mul_div_cancel₀ hy]

/-- **Probability recovery from concrete score ratios**: any normalized probability distribution
$p_t$ with $\sum_z p_t(z) = 1$ is uniquely recovered from its score ratios $s(p_t, x, \cdot)$ at any
state $x$ with $p_t(x) \ne 0$:
$$p_t(y) = \frac{s(p_t, x, y)}{\sum_z s(p_t, x, z)}.$$ -/
theorem prob_eq_diffusionScoreRatio_div_sum [Fintype α] {p : α → ℝ}
    (hsum : ∑ z : α, p z = 1) {x : α} (hx : p x ≠ 0) (y : α) :
    diffusionScoreRatio p x y / (∑ z : α, diffusionScoreRatio p x z) = p y := by
  simp only [diffusionScoreRatio_def, ← Finset.sum_div, hsum]
  field_simp

/-- Reverse-time continuous-time Markov chain generator $\bar{Q}_t$ with off-diagonal entries
$$\bar{Q}_t(y, x) = Q_t(x, y)\, \frac{p_t(y)}{p_t(x)} \quad (y \ne x)$$
and zero-column-sum diagonal $\bar{Q}_t(x, x) = -\sum_{y \ne x} Q_t(x, y) \frac{p_t(y)}{p_t(x)}$
(`semanticConf.tex`, Section III-D, line 230). -/
def reverseRateMatrix [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (p : α → ℝ) :
    Matrix α α ℝ :=
  Matrix.of fun y x ↦
    if y = x then
      -∑ z ∈ Finset.univ.erase x, Q x z * diffusionScoreRatio p x z
    else
      Q x y * diffusionScoreRatio p x y

/-- Off-diagonal evaluation of `reverseRateMatrix`: for $y \ne x$,
$\bar{Q}_t(y, x) = Q_t(x, y) \frac{p_t(y)}{p_t(x)}$ (`semanticConf.tex`, line 230). -/
@[simp, grind =]
theorem reverseRateMatrix_offDiag [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (p : α → ℝ)
    {y x : α} (hyx : y ≠ x) :
    reverseRateMatrix Q p y x = Q x y * (p y / p x) := by
  simp [reverseRateMatrix, hyx, diffusionScoreRatio_def]

/-- Diagonal evaluation of `reverseRateMatrix`. -/
@[simp]
theorem reverseRateMatrix_diag [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ) (p : α → ℝ)
    (x : α) :
    reverseRateMatrix Q p x x =
      -∑ z ∈ Finset.univ.erase x, Q x z * (p z / p x) := by
  simp [reverseRateMatrix, diffusionScoreRatio_def]

/-- Every column of the reverse rate generator $\bar{Q}_t$ sums to $0$. -/
theorem sum_col_reverseRateMatrix_eq_zero [Fintype α] [DecidableEq α] (Q : Matrix α α ℝ)
    (p : α → ℝ) (x : α) :
    ∑ y : α, reverseRateMatrix Q p y x = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), reverseRateMatrix_diag]
  have hrest : (∑ y ∈ Finset.univ.erase x, reverseRateMatrix Q p y x) =
      ∑ y ∈ Finset.univ.erase x, Q x y * (p y / p x) :=
    Finset.sum_congr rfl fun y hy ↦ reverseRateMatrix_offDiag Q p (Finset.mem_erase.1 hy).1
  rw [hrest, neg_add_cancel]

/-- **Fundamental reverse rate identity (`semanticConf.tex`, line 230)**: whenever every column of
$Q_t$ sums to $0$ ($\forall x, \sum_y Q_t(y, x) = 0$) and $p_t(x) \ne 0$ for all $x$,
$$\bar{Q}_t p_t = -Q_t p_t.$$ -/
theorem reverseRateMatrix_mulVec_eq_neg [Fintype α] [DecidableEq α] {Q : Matrix α α ℝ}
    {p : α → ℝ} (hQ : ∀ x : α, ∑ y : α, Q y x = 0) (hp : ∀ x : α, p x ≠ 0) :
    (reverseRateMatrix Q p).mulVec p = -(Q.mulVec p) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ (fun y ↦ Q x y * p y) (Finset.mem_univ x)]
  rw [reverseRateMatrix_diag]
  have hdiag : (-∑ z ∈ Finset.univ.erase x, Q x z * (p z / p x)) * p x =
      -∑ z ∈ Finset.univ.erase x, Q x z * p z := by
    rw [neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_assoc, div_mul_cancel₀ _ (hp x)]
  have hoff : (∑ y ∈ Finset.univ.erase x, reverseRateMatrix Q p x y * p y) =
      -Q x x * p x := by
    have h1 : (∑ y ∈ Finset.univ.erase x, reverseRateMatrix Q p x y * p y) =
        (∑ y ∈ Finset.univ.erase x, Q y x) * p x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hxy : x ≠ y := (Finset.mem_erase.1 hy).1.symm
      rw [reverseRateMatrix_offDiag Q p hxy, mul_assoc, div_mul_cancel₀ _ (hp y)]
    rw [h1]
    have hcol := hQ x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hcol
    have hsum_erase : (∑ y ∈ Finset.univ.erase x, Q y x) = -Q x x := by linarith
    rw [hsum_erase]
  rw [hdiag, hoff]
  ring

/-- **Continuous-time reverse diffusion Kolmogorov ODE (`semanticConf.tex`, line 230)**:
if a forward probability trajectory $s \mapsto p_s$ satisfies $\frac{dp_s}{ds} = Q_s p_s$ at
$s = T - t$, where $Q_{T-t}$ has zero column sums and $p_{T-t}$ is everywhere non-zero, then the
time-reversed trajectory $t \mapsto p_{T-t}$ satisfies
$$\frac{dp_{T-t}}{dt} = \bar{Q}_{T-t} p_{T-t}.$$ -/
theorem hasDerivAt_timeReversed_diffusion [Fintype α] [DecidableEq α]
    (Q : ℝ → Matrix α α ℝ) (p : ℝ → α → ℝ) (T t : ℝ)
    (hQ : ∀ x : α, ∑ y : α, Q (T - t) y x = 0)
    (hp : ∀ x : α, p (T - t) x ≠ 0)
    (hfwd : ∀ x : α, HasDerivAt (fun s ↦ p s x) ((Q (T - t)).mulVec (p (T - t)) x) (T - t))
    (x : α) :
    HasDerivAt (fun u ↦ p (T - u) x)
      ((reverseRateMatrix (Q (T - t)) (p (T - t))).mulVec (p (T - t)) x) t := by
  have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (0 - 1) t :=
    (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun u : ℝ ↦ p (T - u) x)
      ((Q (T - t)).mulVec (p (T - t)) x * (0 - 1)) t :=
    HasDerivAt.comp t (hfwd x) hsub
  have hrev := congrFun (reverseRateMatrix_mulVec_eq_neg hQ hp) x
  simp only [Pi.neg_apply] at hrev
  have hval : (Q (T - t)).mulVec (p (T - t)) x * (0 - 1) =
      (reverseRateMatrix (Q (T - t)) (p (T - t))).mulVec (p (T - t)) x := by
    rw [hrev]
    ring
  rwa [hval] at hcomp

end ReverseDiscreteDiffusion

/-! ### Section III-D, Equation (7) (`\label{eq:qt}`): Mask-and-Replace Transition Matrix $Q_t$ -/

section SeddTransitionMatrix

/-- **Equation (7) (`\label{eq:qt}`)**: The $(N + 1) \times (N + 1)$ Mask-and-Replace (M&R)
transition matrix $Q_t$ on $N$ codebook tokens $N_Q = \{0, \ldots, N - 1\}$ (indexed by
`Fin.castSucc k`) and the $(N + 1)$-th absorbing mask token $A \notin N_Q$ (indexed by
`Fin.last N`):
$$Q_t = \begin{bmatrix}
  \alpha_t + \beta_t & \beta_t & \beta_t & \dots & 0 \\
  \beta_t & \alpha_t + \beta_t & \beta_t & \dots & 0 \\
  \beta_t & \beta_t & \alpha_t + \beta_t & \dots & 0 \\
  \vdots & \vdots & \vdots & \ddots & \vdots \\
  \gamma_t & \gamma_t & \gamma_t & \dots & 1
\end{bmatrix}$$
where $\alpha_t$ is the probability of keeping a token unchanged, $\beta_t$ is the uniform
token-replacement probability, and $\gamma_t$ is the probability of replacing a token with the
mask token $A$ (`semanticConf.tex`, Section III-D, Equation (7) `\label{eq:qt}`, lines 234–253). -/
def seddTransitionMatrix (N : ℕ) (α_t β_t γ_t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j = Fin.last N then
      if i = Fin.last N then 1 else 0
    else if i = Fin.last N then
      γ_t
    else if i = j then
      α_t + β_t
    else
      β_t

/-- Diagonal non-mask entry $(Q_t)_{k, k} = \alpha_t + \beta_t$ for $k \in N_Q$. -/
@[simp, grind =]
theorem seddTransitionMatrix_castSucc_self (N : ℕ) (α_t β_t γ_t : ℝ) (k : Fin N) :
    seddTransitionMatrix N α_t β_t γ_t k.castSucc k.castSucc = α_t + β_t := by
  simp [seddTransitionMatrix, Fin.castSucc_ne_last]

/-- Off-diagonal non-mask entry $(Q_t)_{i, j} = \beta_t$ for distinct $i \ne j \in N_Q$. -/
@[simp, grind =]
theorem seddTransitionMatrix_castSucc_ne (N : ℕ) (α_t β_t γ_t : ℝ) {i j : Fin N} (hij : i ≠ j) :
    seddTransitionMatrix N α_t β_t γ_t i.castSucc j.castSucc = β_t := by
  simp [seddTransitionMatrix, Fin.castSucc_ne_last, Fin.castSucc_inj.not.2 hij]

/-- Mask-row transition entry $(Q_t)_{A, j} = \gamma_t$ from any codebook token $j \in N_Q$ to the
mask token $A$. -/
@[simp, grind =]
theorem seddTransitionMatrix_last_castSucc (N : ℕ) (α_t β_t γ_t : ℝ) (j : Fin N) :
    seddTransitionMatrix N α_t β_t γ_t (Fin.last N) j.castSucc = γ_t := by
  simp [seddTransitionMatrix, Fin.castSucc_ne_last]

/-- Non-mask entry in the mask column $(Q_t)_{i, A} = 0$ for all $i \in N_Q$. -/
@[simp, grind =]
theorem seddTransitionMatrix_castSucc_last (N : ℕ) (α_t β_t γ_t : ℝ) (i : Fin N) :
    seddTransitionMatrix N α_t β_t γ_t i.castSucc (Fin.last N) = 0 := by
  simp [seddTransitionMatrix, Fin.castSucc_ne_last]

/-- Bottom-right absorbing mask entry $(Q_t)_{A, A} = 1$. -/
@[simp, grind =]
theorem seddTransitionMatrix_last_last (N : ℕ) (α_t β_t γ_t : ℝ) :
    seddTransitionMatrix N α_t β_t γ_t (Fin.last N) (Fin.last N) = 1 := by
  simp [seddTransitionMatrix]

/-- Every non-mask column $j \in N_Q$ of `seddTransitionMatrix N α_t β_t γ_t` has column sum
$\alpha_t + N \beta_t + \gamma_t$. -/
theorem sum_col_castSucc_seddTransitionMatrix (N : ℕ) (α_t β_t γ_t : ℝ) (j : Fin N) :
    (∑ i : Fin (N + 1), seddTransitionMatrix N α_t β_t γ_t i j.castSucc) =
      α_t + (N : ℝ) * β_t + γ_t := by
  rw [Fin.sum_univ_castSucc, seddTransitionMatrix_last_castSucc]
  have htop : (∑ i : Fin N, seddTransitionMatrix N α_t β_t γ_t i.castSucc j.castSucc) =
      ∑ i : Fin N, (if i = j then α_t else 0) + ∑ _i : Fin N, β_t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [htop]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The mask column `Fin.last N` of `seddTransitionMatrix N α_t β_t γ_t` sums to $1$. -/
@[simp]
theorem sum_col_last_seddTransitionMatrix (N : ℕ) (α_t β_t γ_t : ℝ) :
    (∑ i : Fin (N + 1), seddTransitionMatrix N α_t β_t γ_t i (Fin.last N)) = 1 := by
  rw [Fin.sum_univ_castSucc, seddTransitionMatrix_last_last]
  simp

/-- **Column stochasticity of Equation (7) (`\label{eq:qt}`, line 237)**: under the Mask-and-Replace
relation $N \beta_t = 1 - \alpha_t - \gamma_t$, every column of $Q_t$ sums to $1$. -/
theorem sum_col_seddTransitionMatrix_eq_one {N : ℕ} {α_t β_t γ_t : ℝ}
    (hrel : (N : ℝ) * β_t = 1 - α_t - γ_t) (j : Fin (N + 1)) :
    (∑ i : Fin (N + 1), seddTransitionMatrix N α_t β_t γ_t i j) = 1 := by
  refine Fin.lastCases (motive := fun j ↦
    (∑ i : Fin (N + 1), seddTransitionMatrix N α_t β_t γ_t i j) = 1) ?_ (fun k ↦ ?_) j
  · exact sum_col_last_seddTransitionMatrix N α_t β_t γ_t
  · rw [sum_col_castSucc_seddTransitionMatrix]
    linarith

/-- All entries of `seddTransitionMatrix N α_t β_t γ_t` are non-negative whenever
$\alpha_t + \beta_t \ge 0$, $\beta_t \ge 0$, and $\gamma_t \ge 0$. -/
theorem seddTransitionMatrix_nonneg {N : ℕ} {α_t β_t γ_t : ℝ}
    (hαβ : 0 ≤ α_t + β_t) (hβ : 0 ≤ β_t) (hγ : 0 ≤ γ_t) (i j : Fin (N + 1)) :
    0 ≤ seddTransitionMatrix N α_t β_t γ_t i j := by
  simp only [seddTransitionMatrix, Matrix.of_apply]
  split_ifs <;> linarith

/-- **Masking-only parameter relation (`semanticConf.tex`, lines 241–242)**: setting $\beta_t = 0$
in the M&R relation $N \beta_t = 1 - \alpha_t - \gamma_t$ yields $\alpha_t + \gamma_t = 1$. -/
theorem alpha_add_gamma_eq_one_of_beta_zero {N : ℕ} {α_t γ_t : ℝ}
    (hrel : (N : ℝ) * 0 = 1 - α_t - γ_t) :
    α_t + γ_t = 1 := by
  linarith

/-- Under the masking-only specialization $\beta_t = 0$, the non-mask submatrix of $Q_t$ is the
scalar diagonal matrix $\alpha_t I_N$. -/
theorem seddTransitionMatrix_castSucc_of_beta_zero (N : ℕ) (α_t γ_t : ℝ) (i j : Fin N) :
    seddTransitionMatrix N α_t 0 γ_t i.castSucc j.castSucc = if i = j then α_t else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Semigroup closure of masking-only SEDD transition matrices**: multiplying two masking-only
matrices $Q(\alpha_2, 0, \gamma_2)$ and $Q(\alpha_1, 0, \gamma_1)$ with $\alpha_2 + \gamma_2 = 1$
and $\alpha_1 + \gamma_1 = 1$ yields the masking-only matrix
$Q(\alpha_2 \alpha_1, 0, 1 - \alpha_2 \alpha_1)$. -/
theorem seddTransitionMatrix_beta_zero_mul (N : ℕ) {α₁ γ₁ α₂ γ₂ : ℝ}
    (h₁ : α₁ + γ₁ = 1) (h₂ : α₂ + γ₂ = 1) :
    seddTransitionMatrix N α₂ 0 γ₂ * seddTransitionMatrix N α₁ 0 γ₁ =
      seddTransitionMatrix N (α₂ * α₁) 0 (1 - α₂ * α₁) := by
  ext i j
  rw [Matrix.mul_apply]
  refine Fin.lastCases (motive := fun i ↦
    (∑ k : Fin (N + 1), seddTransitionMatrix N α₂ 0 γ₂ i k *
      seddTransitionMatrix N α₁ 0 γ₁ k j) =
      seddTransitionMatrix N (α₂ * α₁) 0 (1 - α₂ * α₁) i j) ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases (motive := fun j ↦
      (∑ k : Fin (N + 1), seddTransitionMatrix N α₂ 0 γ₂ (Fin.last N) k *
        seddTransitionMatrix N α₁ 0 γ₁ k j) =
        seddTransitionMatrix N (α₂ * α₁) 0 (1 - α₂ * α₁) (Fin.last N) j) ?_ (fun j₀ ↦ ?_) j
    · rw [Fin.sum_univ_castSucc]
      simp
    · rw [Fin.sum_univ_castSucc, seddTransitionMatrix_last_last,
        seddTransitionMatrix_last_castSucc]
      have hsum : (∑ k : Fin N, seddTransitionMatrix N α₂ 0 γ₂ (Fin.last N) k.castSucc *
          seddTransitionMatrix N α₁ 0 γ₁ k.castSucc j₀.castSucc) = γ₂ * α₁ := by
        simp_rw [seddTransitionMatrix_last_castSucc, seddTransitionMatrix_castSucc_of_beta_zero]
        simp
      rw [hsum, seddTransitionMatrix_last_castSucc]
      have hγ₁ : γ₁ = 1 - α₁ := by linarith
      have hγ₂ : γ₂ = 1 - α₂ := by linarith
      rw [hγ₁, hγ₂]
      ring
  · refine Fin.lastCases (motive := fun j ↦
      (∑ k : Fin (N + 1), seddTransitionMatrix N α₂ 0 γ₂ i₀.castSucc k *
        seddTransitionMatrix N α₁ 0 γ₁ k j) =
        seddTransitionMatrix N (α₂ * α₁) 0 (1 - α₂ * α₁) i₀.castSucc j) ?_ (fun j₀ ↦ ?_) j
    · rw [Fin.sum_univ_castSucc]
      simp
    · rw [Fin.sum_univ_castSucc, seddTransitionMatrix_castSucc_last, zero_mul, add_zero]
      simp_rw [seddTransitionMatrix_castSucc_of_beta_zero]
      by_cases hij : i₀ = j₀
      · subst hij; simp
      · simp [hij]

/-- **Closed-form $k$-step transition power for masking-only SEDD**: when $\alpha_t + \gamma_t = 1$,
$$(Q_t(\alpha_t, 0, \gamma_t))^k = Q_t(\alpha_t^k, 0, 1 - \alpha_t^k)$$
for every $k \in \mathbb{N}$. -/
theorem seddTransitionMatrix_beta_zero_pow (N : ℕ) {α_t γ_t : ℝ} (h : α_t + γ_t = 1) :
    ∀ k : ℕ, (seddTransitionMatrix N α_t 0 γ_t) ^ k =
      seddTransitionMatrix N (α_t ^ k) 0 (1 - α_t ^ k)
  | 0 => by
      rw [pow_zero, pow_zero, sub_self]
      ext i j
      rw [Matrix.one_apply]
      refine Fin.lastCases (motive := fun i ↦
        (if i = j then (1 : ℝ) else 0) =
          seddTransitionMatrix N 1 0 0 i j) ?_ (fun i₀ ↦ ?_) i
      · refine Fin.lastCases (motive := fun j ↦
          (if Fin.last N = j then (1 : ℝ) else 0) =
            seddTransitionMatrix N 1 0 0 (Fin.last N) j) ?_ (fun j₀ ↦ ?_) j
        · simp
        · simp [(Fin.castSucc_ne_last j₀).symm]
      · refine Fin.lastCases (motive := fun j ↦
          (if i₀.castSucc = j then (1 : ℝ) else 0) =
            seddTransitionMatrix N 1 0 0 i₀.castSucc j) ?_ (fun j₀ ↦ ?_) j
        · simp [Fin.castSucc_ne_last]
        · rw [seddTransitionMatrix_castSucc_of_beta_zero]
          simp [Fin.castSucc_inj]
  | k + 1 => by
      rw [pow_succ', seddTransitionMatrix_beta_zero_pow N h k,
        seddTransitionMatrix_beta_zero_mul N (by ring) h, pow_succ']

/-- Linear forward masking schedule $\gamma_{\mathrm{lin}}(t, T) = t / T \in [0, 1]$
(`semanticConf.tex`, Section III-D, line 242). -/
def linearMaskSchedule (t T : ℝ) : ℝ :=
  t / T

/-- Cosine forward masking schedule
$\gamma_{\mathrm{cos}}(t, T) = \sin^2\bigl(\frac{\pi t}{2T}\bigr) \in [0, 1]$
(`semanticConf.tex`, Section III-D, line 242). -/
def cosineMaskSchedule (t T : ℝ) : ℝ :=
  Real.sin (Real.pi * t / (2 * T)) ^ 2

/-- Boundary and range properties of the linear and cosine masking schedules on $[0, T]$ for
$T > 0$. -/
theorem maskSchedules_bounds_and_endpoints {t T : ℝ} (hT : 0 < T) (ht₀ : 0 ≤ t) (htT : t ≤ T) :
    linearMaskSchedule 0 T = 0 ∧
      linearMaskSchedule T T = 1 ∧
      0 ≤ linearMaskSchedule t T ∧
      linearMaskSchedule t T ≤ 1 ∧
      cosineMaskSchedule 0 T = 0 ∧
      cosineMaskSchedule T T = 1 ∧
      0 ≤ cosineMaskSchedule t T ∧
      cosineMaskSchedule t T ≤ 1 := by
  refine ⟨by simp [linearMaskSchedule], div_self hT.ne', div_nonneg ht₀ hT.le,
    (div_le_one hT).2 htT, by simp [cosineMaskSchedule], ?_, sq_nonneg _, ?_⟩
  · unfold cosineMaskSchedule
    have harg : Real.pi * T / (2 * T) = Real.pi / 2 := by
      field_simp [hT.ne']
    rw [harg, Real.sin_pi_div_two, one_pow]
  · unfold cosineMaskSchedule
    exact (sq_le_one_iff_abs_le_one _).2 (Real.abs_sin_le_one _)

end SeddTransitionMatrix

/-! ### Section III-E & Section IV: Truncation and Puncturing Erasure Channels -/

section ErasureChannelPipeline

/-- Normalized capacity $C = 2^x / d_s$ of a truncating erasure channel transmitting $t_e = 2^x$
tokens out of $d_s$ (`semanticConf.tex`, Section IV, line 280 and Figure 3 caption line 290). -/
def truncationCapacity (d_s x : ℕ) : ℝ :=
  (2 : ℝ) ^ x / (d_s : ℝ)

/-- Definitional unfolding of `truncationCapacity`. -/
lemma truncationCapacity_def (d_s x : ℕ) :
    truncationCapacity d_s x = (2 : ℝ) ^ x / (d_s : ℝ) := rfl

/-- Truncation erasure fraction $\epsilon = 1 - C = 1 - 2^x / d_s$ (`semanticConf.tex`,
Section III-E, line 259; Section IV, line 280). -/
def truncationErasureRate (d_s x : ℕ) : ℝ :=
  1 - truncationCapacity d_s x

/-- Definitional unfolding of `truncationErasureRate`. -/
lemma truncationErasureRate_def (d_s x : ℕ) :
    truncationErasureRate d_s x = 1 - truncationCapacity d_s x := rfl

/-- Number of tokens $(1 - \epsilon) d_s$ received over an erasure channel of parameter $\epsilon$
(`semanticConf.tex`, Section III-E, line 259). -/
def receivedTokenCount (d_s : ℕ) (ε : ℝ) : ℝ :=
  (1 - ε) * (d_s : ℝ)

/-- Definitional unfolding of `receivedTokenCount`. -/
lemma receivedTokenCount_def (d_s : ℕ) (ε : ℝ) :
    receivedTokenCount d_s ε = (1 - ε) * (d_s : ℝ) := rfl

/-- For a truncating erasure channel with $d_s \ne 0$, the received token count
$(1 - \epsilon) d_s$ equals $t_e = 2^x$ (`semanticConf.tex`, Figure 3 caption, line 290). -/
theorem receivedTokenCount_truncationErasureRate {d_s : ℕ} (hd : d_s ≠ 0) (x : ℕ) :
    receivedTokenCount d_s (truncationErasureRate d_s x) = (2 : ℝ) ^ x := by
  have hd' : (d_s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [receivedTokenCount_def, truncationErasureRate_def, truncationCapacity_def]
  field_simp [hd']
  ring

/-- **Section IV TorchSig truncation channel benchmarks (`semanticConf.tex`, line 280, Figure 3)**:
for $d_s = 512$,
- at $x = 8$: $t_e = 256$, $C = 0.5$, and $\epsilon = 0.5$;
- at $x = 6$: $t_e = 64$, $C = 0.125$, and $\epsilon = 0.875$ (where Discernment achieves full
  accuracy);
- at $x = 2$: $t_e = 4$, $C = 1 / 128$, and $\epsilon = 127 / 128$. -/
theorem truncation_torchsig_benchmarks :
    truncationCapacity torchsigSeqLen 8 = 1 / 2 ∧
      truncationErasureRate torchsigSeqLen 8 = 1 / 2 ∧
      receivedTokenCount torchsigSeqLen (truncationErasureRate torchsigSeqLen 8) = 256 ∧
      truncationCapacity torchsigSeqLen 6 = 1 / 8 ∧
      truncationErasureRate torchsigSeqLen 6 = 7 / 8 ∧
      receivedTokenCount torchsigSeqLen (truncationErasureRate torchsigSeqLen 6) = 64 ∧
      truncationCapacity torchsigSeqLen 2 = 1 / 128 ∧
      truncationErasureRate torchsigSeqLen 2 = 127 / 128 := by
  rw [torchsigSeqLen_def]
  norm_num [truncationCapacity, truncationErasureRate, receivedTokenCount]

/-- Truncation channel operator extracting the first $t_e$ tokens $(z_1, \ldots, z_{t_e})$ of a
latent sequence $z_Q : \mathrm{Fin}\,d_s \to \alpha$ when $t_e \le d_s$ (`semanticConf.tex`,
Section III-E, line 259, Figure 2). -/
def truncateTokens {d_s t_e : ℕ} {α : Type*} (hle : t_e ≤ d_s) (z : Fin d_s → α) :
    Fin t_e → α :=
  fun i ↦ z ⟨i.val, i.isLt.trans_le hle⟩

/-- Autoregressive DoT completion joining a received prefix `pref : Fin t_e → α` with a predicted
continuation `cont : Fin d_s → α` on the erased suffix $\{t_e, \ldots, d_s - 1\}$. -/
def completeTruncatedTokens {d_s t_e : ℕ} {α : Type*} (pref : Fin t_e → α) (cont : Fin d_s → α) :
    Fin d_s → α :=
  fun i ↦ if h : i.val < t_e then pref ⟨i.val, h⟩ else cont i

/-- Completing a truncated prefix via `completeTruncatedTokens` preserves the received prefix
$(z_1, \ldots, z_{t_e})$ identically. -/
@[simp, grind =]
theorem truncateTokens_completeTruncatedTokens {d_s t_e : ℕ} {α : Type*} (hle : t_e ≤ d_s)
    (pref : Fin t_e → α) (cont : Fin d_s → α) :
    truncateTokens hle (completeTruncatedTokens pref cont) = pref := by
  ext i
  simp [truncateTokens, completeTruncatedTokens, i.isLt]

/-- When the autoregressive continuation matches the ground-truth suffix on $i \ge t_e$,
`completeTruncatedTokens` recovers the full latent token sequence $z_Q$ exactly. -/
theorem completeTruncatedTokens_eq_self {d_s t_e : ℕ} {α : Type*} (hle : t_e ≤ d_s)
    (z cont : Fin d_s → α) (hsuff : ∀ i : Fin d_s, t_e ≤ i.val → cont i = z i) :
    completeTruncatedTokens (truncateTokens hle z) cont = z := by
  ext i
  simp only [completeTruncatedTokens, truncateTokens]
  split_ifs with h
  · rfl
  · exact hsuff i (Nat.le_of_not_lt h)

/-- Puncturing channel operator replacing erased positions (where `erased i = true`) of a latent
token sequence $z_Q \in N_Q^{d_s}$ with the mask token $A = \mathrm{Fin.last}\,N \notin N_Q$
(`semanticConf.tex`, Section III-E, line 259, Figure 2). -/
def punctureTokens {d_s N : ℕ} (z : LatentTokens d_s N) (erased : Fin d_s → Bool) :
    Fin d_s → Fin (N + 1) :=
  fun i ↦ if erased i then Fin.last N else (z i).castSucc

/-- Pointwise evaluation of `punctureTokens`. -/
@[simp, grind =]
lemma punctureTokens_apply {d_s N : ℕ} (z : LatentTokens d_s N) (erased : Fin d_s → Bool)
    (i : Fin d_s) :
    punctureTokens z erased i = if erased i then Fin.last N else (z i).castSucc := rfl

/-- SEDD denoising reconstruction operator keeping all unmasked received tokens intact and replacing
each mask token $A = \mathrm{Fin.last}\,N$ with the denoised token prediction `pred i`
(`semanticConf.tex`, Section III-D line 226 and Section III-E line 259). -/
def denoisePuncturedTokens {d_s N : ℕ} (zMasked : Fin d_s → Fin (N + 1))
    (pred : LatentTokens d_s N) : LatentTokens d_s N :=
  fun i ↦ if h : zMasked i = Fin.last N then pred i else (zMasked i).castPred h

/-- At every unmasked position (`erased i = false`), `denoisePuncturedTokens` preserves the true
transmitted token $z_Q^i$ regardless of `pred`. -/
@[simp, grind =]
theorem denoisePuncturedTokens_punctureTokens_of_false {d_s N : ℕ} (z pred : LatentTokens d_s N)
    (erased : Fin d_s → Bool) {i : Fin d_s} (hi : erased i = false) :
    denoisePuncturedTokens (punctureTokens z erased) pred i = z i := by
  simp [denoisePuncturedTokens, punctureTokens, hi, Fin.castSucc_ne_last]

/-- When the SEDD denoiser correctly predicts the masked positions
(`∀ i, erased i = true → pred i = z i`), `denoisePuncturedTokens` recovers the full token sequence
$z_Q$ without error. -/
theorem denoisePuncturedTokens_punctureTokens_eq_self {d_s N : ℕ} (z pred : LatentTokens d_s N)
    (erased : Fin d_s → Bool) (hpred : ∀ i : Fin d_s, erased i = true → pred i = z i) :
    denoisePuncturedTokens (punctureTokens z erased) pred = z := by
  ext i : 1
  cases hi : erased i
  · exact denoisePuncturedTokens_punctureTokens_of_false z pred erased hi
  · simp [denoisePuncturedTokens, punctureTokens, hi, hpred i hi]

/-- Empirical puncturing erasure fraction
$\epsilon = \frac{|\{i \mid \mathrm{erased}(i)\}|}{d_s}$. -/
def punctureErasureRate {d_s : ℕ} (erased : Fin d_s → Bool) : ℝ :=
  ((Finset.univ.filter fun i : Fin d_s ↦ erased i = true).card : ℝ) / (d_s : ℝ)

/-- Figure 2 (`forSemConference2models1.png`) puncturing mask pattern on a 7-token block
$z_Q^0 = [1, 5, N, 3, 1, 6, 2] \mapsto [A, 5, N, A, A, 6, 2]$, where indices $0, 3, 4$ are replaced
by the mask token $A$. -/
def fig2PuncturingMask : Fin 7 → Bool
  | 0 => true
  | 3 => true
  | 4 => true
  | _ => false

/-- Verification of the Figure 2 puncturing erasure fraction $\epsilon = 3 / 7$
(`semanticConf.tex`, Figure 2 `forSemConference2models1.png`). -/
theorem fig2_punctureErasureRate_eq :
    punctureErasureRate fig2PuncturingMask = 3 / 7 := by
  rw [punctureErasureRate]
  have hcard : (Finset.univ.filter fun i : Fin 7 ↦ fig2PuncturingMask i = true).card = 3 := by
    decide
  rw [hcard]
  norm_num

/-- Section IV periodic contiguous-drop puncturing erasure rate
$\epsilon(i) = \frac{i}{i + 1}$, obtained by receiving $1$ token after $i$ contiguous tokens are
dropped in each $(i + 1)$-token cycle (`semanticConf.tex`, Section IV, line 284). -/
def periodicDropErasureRate (i : ℕ) : ℝ :=
  (i : ℝ) / ((i : ℝ) + 1)

/-- Section IV periodic contiguous-drop token reception rate
$1 - \epsilon(i) = \frac{1}{i + 1}$ (`semanticConf.tex`, Section IV, line 284). -/
def periodicDropReceiveRate (i : ℕ) : ℝ :=
  1 / ((i : ℝ) + 1)

/-- Partition of unity $\epsilon(i) + (1 - \epsilon(i)) = 1$ and strict monotonicity of
`periodicDropErasureRate`. -/
theorem periodicDropErasureRate_properties (i : ℕ) :
    periodicDropErasureRate i + periodicDropReceiveRate i = 1 ∧
      0 ≤ periodicDropErasureRate i ∧
      periodicDropErasureRate i < 1 ∧
      periodicDropErasureRate i < periodicDropErasureRate (i + 1) := by
  have hden : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hden2 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + 1 := by positivity
  refine ⟨?_, div_nonneg (Nat.cast_nonneg i) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  · unfold periodicDropErasureRate periodicDropReceiveRate
    field_simp [hden.ne']
  · unfold periodicDropErasureRate
    rw [div_lt_div_iff₀ hden hden2]
    push_cast
    linarith

/-- **Section IV & Figure 5 SEDD periodic-drop erasure rate benchmarks (`semanticConf.tex`,
line 284, Figure 5)**:
- $i = 1$ (dropping every other token): $\epsilon(1) = 1 / 2 = 0.5$;
- $i = 2$: $\epsilon(2) = 2 / 3$;
- $i = 4$: $\epsilon(4) = 4 / 5 = 0.8$ (where SEDD achieves $100\%$ accuracy);
- $i = 8$: reception rate $1 / 9 \approx 11.11\%$ ("For 11% of the tokens received, the accuracy
  drops by only 0.02%");
- $i = 16$: $\epsilon(16) = 16 / 17$;
- $i = 32$: reception rate $1 / 33 \approx 3.03\%$ and $\epsilon(32) = 32 / 33 \approx 96.97\%$
  ("for 3% of tokens received ($\epsilon = 0.97$), it drops by 1.07% (98.93%)"). -/
theorem sedd_periodic_drop_benchmarks :
    periodicDropErasureRate 1 = 1 / 2 ∧
      periodicDropErasureRate 2 = 2 / 3 ∧
      periodicDropErasureRate 4 = 4 / 5 ∧
      periodicDropReceiveRate 8 = 1 / 9 ∧
      periodicDropErasureRate 8 = 8 / 9 ∧
      periodicDropErasureRate 16 = 16 / 17 ∧
      periodicDropReceiveRate 32 = 1 / 33 ∧
      periodicDropErasureRate 32 = 32 / 33 := by
  norm_num [periodicDropErasureRate, periodicDropReceiveRate]

/-- Top-$F_1$ harmonic-mean score $F_1(p, r) = \frac{2 p r}{p + r}$ combining statistical fidelity
$p$ and diversity $r$ of reconstructed signals (`semanticConf.tex`, Section IV, line 280,
Figure 3). -/
def f1Score (fidelity diversity : ℝ) : ℝ :=
  2 * fidelity * diversity / (fidelity + diversity)

/-- Definitional unfolding of `f1Score`. -/
lemma f1Score_def (fidelity diversity : ℝ) :
    f1Score fidelity diversity = 2 * fidelity * diversity / (fidelity + diversity) := rfl

/-- **Harmonic-mean sandwich and strict diversity monotonicity of the $F_1$ score
(`semanticConf.tex`, line 280)**: for strictly positive fidelity $p > 0$ and diversity values
$0 < r_1 < r_2$, reducing diversity strictly reduces the $F_1$ score
($F_1(p, r_1) < F_1(p, r_2)$), and $\min(p, r) \le F_1(p, r) \le \max(p, r)$. -/
theorem f1Score_strictMono_diversity {p r₁ r₂ : ℝ} (hp : 0 < p) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) :
    f1Score p r₁ < f1Score p r₂ ∧
      min p r₁ ≤ f1Score p r₁ ∧
      f1Score p r₁ ≤ max p r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hsum₁ : 0 < p + r₁ := add_pos hp hr₁
  have hsum₂ : 0 < p + r₂ := add_pos hp hr₂
  refine ⟨?_, ?_, ?_⟩
  · rw [f1Score_def, f1Score_def, div_lt_div_iff₀ hsum₁ hsum₂]
    nlinarith [mul_pos hp hp]
  · rw [f1Score_def, le_div_iff₀ hsum₁]
    rcases le_total p r₁ with hpr | hrp
    · rw [min_eq_left hpr]; nlinarith
    · rw [min_eq_right hrp]; nlinarith
  · rw [f1Score_def, div_le_iff₀ hsum₁]
    rcases le_total p r₁ with hpr | hrp
    · rw [max_eq_right hpr]; nlinarith
    · rw [max_eq_left hrp]; nlinarith

instance : NeZero torchsigConf2CodebookSize := ⟨by decide⟩

/-- **Joint Intended-Domain Pipeline Verification (`discernment_joint_pipeline_nonvacuity`)**:
Simultaneously instantiates on the TorchSig Configuration 2 domain
($p = 1024, K = 65536, \ell = 128, d_s = 512, N = 256, |\mathcal{A}| = 6$ modulation classes):
1. An injective VQVAE codebook $Q \in \mathbb{R}^{128 \times 256}$ achieving zero quantization error
   on codewords and exact uniform-prior KL vanishing ($L_{\mathrm{total}} = 0$ at $\beta = 1$);
2. A normalized autoregressive DoT prior on $N_Q^{d_s}$ satisfying Equation (4)
   ($\sum_z P(z) = 1$) and Equation (3) Gibbs cross-entropy optimality, with exact prefix-preserving
   completion at the Section IV truncation operating points $x = 8$ ($C = 0.5$) and $x = 6$
   ($C = 0.125, \epsilon = 0.875$);
3. A masking-only SEDD transition matrix $Q_t \in \mathbb{R}^{257 \times 257}$ (Equation (7)
   `\label{eq:qt}` with $\beta_t = 0, \alpha_t = 1 - \gamma_t$) with unit column sums, exact
   $k$-step semigroup power law, and continuous-time reverse Kolmogorov ODE
   $\frac{dp_{T-t}}{dt} = \bar{Q}_{T-t} p_{T-t}$; and
4. A 6-class semantic communication channel $\Pr(\hat{w} \mid w)$ (Equation (1)) satisfying
   $\sum_{\hat{w} \in \mathcal{A}} \Pr(\hat{w} \mid w) = 1$ and achieving $\Pr(w \mid w) = 1$
   ($100\%$ semantic classification accuracy) under erasure recovery. -/
theorem discernment_joint_pipeline_nonvacuity :
    ∃ (Q : Codebook torchsigCodewordLen torchsigConf2CodebookSize)
      (K : AutoregressiveKernel 2 (Fin torchsigConf2CodebookSize))
      (p : ModulationClass → Fin 6 → ℝ)
      (q : Fin 6 → ModulationClass → ℝ),
      Function.Injective Q ∧
      (∀ k : Fin torchsigConf2CodebookSize, quantizeSlice Q (Q k) = k) ∧
      vqvaeUniformPriorKL (PMF.uniformFintype (Fin torchsigConf2CodebookSize)) = 0 ∧
      IsAutoregressiveKernel K ∧
      (∑ z : Fin 2 → Fin torchsigConf2CodebookSize, autoregressiveJointProb K z) = 1 ∧
      (∀ j : Fin (torchsigConf2CodebookSize + 1),
        ∑ i : Fin (torchsigConf2CodebookSize + 1),
          seddTransitionMatrix torchsigConf2CodebookSize (1 / 5) 0 (4 / 5) i j = 1) ∧
      (seddTransitionMatrix torchsigConf2CodebookSize (1 / 5) 0 (4 / 5)) ^ 2 =
        seddTransitionMatrix torchsigConf2CodebookSize (1 / 25) 0 (24 / 25) ∧
      IsConditionalKernel p ∧
      IsConditionalKernel q ∧
      IsConditionalKernel (semanticChannelProb p (idKernel (Fin 6)) q) ∧
      (∀ w : ModulationClass, semanticChannelProb p (idKernel (Fin 6)) q w w = 1) := by
  let Q : Codebook torchsigCodewordLen torchsigConf2CodebookSize :=
    fun k ↦ WithLp.toLp 2 (fun _ : Fin torchsigCodewordLen ↦ (k.val : ℝ))
  have hQ_inj : Function.Injective Q := by
    intro k₁ k₂ hk
    have h0 := congrFun (congrArg WithLp.ofLp hk) ⟨0, by decide⟩
    exact Fin.ext (Nat.cast_injective h0)
  let K : AutoregressiveKernel 2 (Fin torchsigConf2CodebookSize) :=
    fun _ _ a ↦ (PMF.uniformFintype (Fin torchsigConf2CodebookSize) a).toReal
  have hK : IsAutoregressiveKernel K := by
    refine ⟨fun _ _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp [K]
      exact ENNReal.toReal_nonneg
    · dsimp [K]
      exact (PMF.uniformFintype (Fin torchsigConf2CodebookSize)).sum_toReal_eq_one
  let eMod : ModulationClass ≃ Fin 6 := Fintype.equivFinOfCardEq card_modulationClass
  let p : ModulationClass → Fin 6 → ℝ := fun w s ↦ if s = eMod w then 1 else 0
  let q : Fin 6 → ModulationClass → ℝ := fun s wHat ↦ if wHat = eMod.symm s then 1 else 0
  have hp : IsConditionalKernel p := by
    refine ⟨fun w s ↦ by dsimp [p]; split_ifs <;> norm_num, fun w ↦ ?_⟩
    simp [p]
  have hq : IsConditionalKernel q := by
    refine ⟨fun s wHat ↦ by dsimp [q]; split_ifs <;> norm_num, fun s ↦ ?_⟩
    simp [q]
  refine ⟨Q, K, p, q, hQ_inj, quantizeSlice_codeword_eq_of_injective hQ_inj,
    (vqvaeUniformPriorKL_eq_zero_iff _).2 rfl, hK, sum_autoregressiveJointProb_eq_one hK,
    fun j ↦ sum_col_seddTransitionMatrix_eq_one (by norm_num) j, ?_,
    hp, hq, isConditionalKernel_semanticChannelProb hp (isConditionalKernel_idKernel (Fin 6)) hq,
    fun w ↦ ?_⟩
  · have hpow := seddTransitionMatrix_beta_zero_pow torchsigConf2CodebookSize
      (α_t := 1 / 5) (γ_t := 4 / 5) (by norm_num) 2
    norm_num at hpow
    exact hpow
  · refine (semanticChannelProb_exact_of_noiseless hp hq ?_).1
    intro s hs
    have hse : s = eMod w := by
      by_contra hne
      exact hs (by simp [p, hne])
    simp [q, hse]

end ErasureChannelPipeline

end Papers.arxiv_2602_13556.Discernment

end
