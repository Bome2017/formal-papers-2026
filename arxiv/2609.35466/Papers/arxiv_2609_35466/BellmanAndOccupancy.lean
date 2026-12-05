module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2609_35466.PolicyAndAlgorithm

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# EMA Replay Unrolling, Replay Covariance Comparison, and Soft Bellman Contraction

Background replay-buffer unrolling and soft Bellman fixed-point theory for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* Exponentially weighted replay distribution unrolling and Lemma 5: lower
  bound $\rho_n \ge (1 - \gamma)\rho$ and minimum feature-covariance eigenvalue bound
  $\lambda_{\min}(\int_S x(s)x(s)^\top \rho_n(ds)) \ge (1 - \gamma)\lambda_P$.
* Soft Bellman contraction on $B_b(S)$, unique optimal Bellman value function `optBellmanValue`
  $V_\tau^*$, optimal state-action value `optQValue` $Q_\tau^*$, and optimal Boltzmann–Gibbs policy
  `optPolicy` $\pi^*$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Replay unrolling and Lemma 5 (`def:ema_replay`, `lem:replay_measure_comparison`) -/

private lemma measure_smul_mono_right {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞)
    {μ ν : Measure α} (h : μ ≤ ν) : c • μ ≤ c • ν :=
  Measure.le_intro fun B _ _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h B) zero_le

private lemma measure_smul_mono_left {α : Type*} [MeasurableSpace α] {c₁ c₂ : ℝ≥0∞}
    (hc : c₁ ≤ c₂) (μ : Measure α) : c₁ • μ ≤ c₂ • μ :=
  Measure.le_intro fun B _ _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    gcongr

/-- The $n = 0$ term of `occKernel` yields $(1 - \gamma)\delta_s \le d^\pi(\cdot \mid s)$. -/
theorem occKernel_ge_one_sub_discount_smul_dirac {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) (s : S) :
    ENNReal.ofReal (1 - mdp.discount) • Measure.dirac s ≤ occKernel mdp π s := by
  refine Measure.le_intro fun B hB _ ↦ ?_
  rw [occKernel_apply, Measure.sum_apply _ hB]
  calc (ENNReal.ofReal (1 - mdp.discount) • Measure.dirac s) B
      = (ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ 0) •
          iterStateKernel mdp π 0 s) B := by
        simp [iterStateKernel_zero, Kernel.id_apply]
    _ ≤ ∑' n, (ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n) •
          iterStateKernel mdp π n s) B :=
        le_tsum (fun n ↦ (ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n) •
          iterStateKernel mdp π n s) B) 0

/-- Lower bound $d_\rho^\pi \ge (1 - \gamma)\rho$ for every policy kernel $\pi$ and initial
measure $\rho$. -/
theorem occMeasure_ge_one_sub_discount_smul {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (π : Kernel S (ActionSpace M)) (ρ : Measure S) :
    ENNReal.ofReal (1 - mdp.discount) • ρ ≤ occMeasure mdp π ρ := by
  refine Measure.le_intro fun B hB _ ↦ ?_
  rw [occMeasure_def, Measure.bind_apply hB (Kernel.aemeasurable _)]
  have hlhs : (ENNReal.ofReal (1 - mdp.discount) • ρ) B =
      ∫⁻ s, (ENNReal.ofReal (1 - mdp.discount) • Measure.dirac s) B ∂ρ := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    rw [lintegral_const_mul (ENNReal.ofReal (1 - mdp.discount)) (measurable_one.indicator hB),
      lintegral_indicator_one hB]
  rw [hlhs]
  exact lintegral_mono fun s ↦ (occKernel_ge_one_sub_discount_smul_dirac mdp π s) B

/-- When $\rho \in \mathcal{P}(S)$ and $0 \le \chi\lambda \le 1$, every EMA replay iterate
$\rho_n$ is a probability measure. -/
theorem isProbabilityMeasure_emaReplaySeq {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1)
    (πSeq : ℕ → Kernel S (ActionSpace M)) [∀ k, IsMarkovKernel (πSeq k)] (n : ℕ) :
    IsProbabilityMeasure (emaReplaySeq mdp ρ χ lam πSeq n) := by
  induction n with
  | zero => rw [emaReplaySeq_zero]; infer_instance
  | succ n ih =>
      constructor
      rw [emaReplaySeq_succ]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        @measure_univ _ _ _ ih, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr h₁) h₀, sub_add_cancel, ENNReal.ofReal_one]

/-- Every replay component of `projectedSACState` is a probability measure when $0 \le \chi\lambda
\le 1$. -/
theorem isProbabilityMeasure_projectedSACState_snd {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (targetSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    IsProbabilityMeasure (projectedSACState mdp x hx σ R χ lam h ρ w₀ targetSeq n).2 := by
  rw [projectedSACState_snd_eq_emaReplaySeq]
  exact isProbabilityMeasure_emaReplaySeq mdp ρ h₀ h₁ _ n

/-- Every mirror-descent replay iterate `replayIter` is a probability measure. -/
theorem isProbabilityMeasure_replayIter {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    IsProbabilityMeasure (replayIter mdp x hx σ R χ lam h ρ w₀ QHat n) := by
  rw [replayIter_def]
  exact isProbabilityMeasure_projectedSACState_snd mdp x hx σ R h₀ h₁ h ρ w₀ _ n

/-- Every Gibbs replay iterate `gibbsReplayIter` is a probability measure. -/
theorem isProbabilityMeasure_gibbsReplayIter {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) (x : S → Matrix (Fin d) (Fin M) ℝ) (hx : Measurable x)
    (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    IsProbabilityMeasure (gibbsReplayIter mdp x hx σ R χ lam h ρ w₀ QHat n) := by
  rw [gibbsReplayIter_def]
  exact isProbabilityMeasure_projectedSACState_snd mdp x hx σ R h₀ h₁ h ρ w₀ _ n

/-- Explicit unrolled formula for the EMA replay distribution:
$\rho_n = (1 - \chi\lambda)^n \rho + \sum_{j=0}^{n-1} \chi\lambda (1 - \chi\lambda)^{n-1-j}
d_\rho^{\pi^{(j)}}$. -/
theorem emaReplaySeq_eq_explicit {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) {χ lam : ℝ} (h₁ : χ * lam ≤ 1)
    (πSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    emaReplaySeq mdp ρ χ lam πSeq n =
      ENNReal.ofReal ((1 - χ * lam) ^ n) • ρ +
        ∑ j ∈ Finset.range n,
          ENNReal.ofReal (χ * lam * (1 - χ * lam) ^ (n - 1 - j)) •
            occMeasure mdp (πSeq j) ρ := by
  have hβ : 0 ≤ 1 - χ * lam := sub_nonneg.mpr h₁
  induction n with
  | zero => simp
  | succ n ih =>
      rw [emaReplaySeq_succ, ih, smul_add, smul_smul, ← ENNReal.ofReal_mul hβ, ← pow_succ',
        Finset.smul_sum, add_assoc, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, tsub_self, pow_zero, mul_one]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [smul_smul, ← ENNReal.ofReal_mul hβ, hexp, pow_succ]
      ring_nf

/-- Unrolled lower bound (`\label{eq:ema_replay_unrolled}` and Eq. (629)):
$\rho_n \ge ((1 - \chi\lambda)^n + (1 - \gamma)(1 - (1 - \chi\lambda)^n))\rho$. -/
theorem emaReplaySeq_ge_unrolled_smul {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1)
    (πSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    ENNReal.ofReal ((1 - χ * lam) ^ n + (1 - mdp.discount) * (1 - (1 - χ * lam) ^ n)) • ρ ≤
      emaReplaySeq mdp ρ χ lam πSeq n := by
  have hβ : 0 ≤ 1 - χ * lam := sub_nonneg.mpr h₁
  have hγ : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
  induction n with
  | zero => simp
  | succ n ih =>
      rw [emaReplaySeq_succ]
      have hstep₁ := measure_smul_mono_right (ENNReal.ofReal (1 - χ * lam)) ih
      have hstep₂ := measure_smul_mono_right (ENNReal.ofReal (χ * lam))
        (occMeasure_ge_one_sub_discount_smul mdp (πSeq n) ρ)
      refine le_trans ?_ (add_le_add hstep₁ hstep₂)
      have hnn₁ : 0 ≤ (1 - χ * lam) ^ n + (1 - mdp.discount) * (1 - (1 - χ * lam) ^ n) := by
        have hpow : (1 - χ * lam) ^ n ≤ 1 := pow_le_one₀ hβ (by linarith)
        nlinarith [pow_nonneg hβ n]
      rw [smul_smul, smul_smul, ← add_smul, ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul h₀,
        ← ENNReal.ofReal_add (mul_nonneg hβ hnn₁) (mul_nonneg h₀ hγ)]
      exact le_of_eq (by congr 2; ring)

/-- **Lemma 5, part 1 (`\label{lem:replay_measure_comparison}`, Eq. (615))**:
for every $n \ge 0$, $\rho_n \ge (1 - \gamma)\rho$. -/
theorem emaReplaySeq_ge_one_sub_discount_smul {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (ρ : Measure S) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1)
    (πSeq : ℕ → Kernel S (ActionSpace M)) (n : ℕ) :
    ENNReal.ofReal (1 - mdp.discount) • ρ ≤ emaReplaySeq mdp ρ χ lam πSeq n := by
  refine le_trans ?_ (emaReplaySeq_ge_unrolled_smul mdp ρ h₀ h₁ πSeq n)
  have hβ : 0 ≤ 1 - χ * lam := sub_nonneg.mpr h₁
  have hle : 1 - mdp.discount ≤
      (1 - χ * lam) ^ n + (1 - mdp.discount) * (1 - (1 - χ * lam) ^ n) := by
    have hpow : 0 ≤ (1 - χ * lam) ^ n := pow_nonneg hβ n
    nlinarith [mdp.discount_pos]
  exact measure_smul_mono_left (ENNReal.ofReal_le_ofReal hle) ρ

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [integral_add (hf j (Finset.mem_insert_self j s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_featureCov_entry {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (μ : Measure S) [IsFiniteMeasure μ] (i j : Fin d) :
    Integrable (fun s ↦ (x s * (x s)ᵀ) i j) μ := by
  have hentry_meas : ∀ (a : Fin d) (k : Fin M), Measurable fun s ↦ x s a k := fun a k ↦
    (measurable_pi_apply k).comp ((measurable_pi_apply a).comp (isBoundedFeatureMap_iff.mp hx).1)
  have hentry_bdd : ∀ (s : S) (a : Fin d) (k : Fin M), |x s a k| ≤ 1 := by
    intro s a k
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a 1
    have hcoord : (actorMean x e s).ofLp k = x s a k := by
      rw [actorMean_ofLp]
      simp [e, EuclideanSpace.single]
    calc |x s a k| = ‖(actorMean x e s).ofLp k‖ := by rw [hcoord, Real.norm_eq_abs]
      _ ≤ ‖actorMean x e s‖ := PiLp.norm_apply_le (actorMean x e s) k
      _ ≤ ‖e‖ := norm_actorMean_le hx e s
      _ = 1 := by simp [e]
  have hmeas : Measurable fun s ↦ (x s * (x s)ᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (hentry_meas i k).mul (hentry_meas j k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (M : ℝ) (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  calc |∑ k : Fin M, x s i k * (x s)ᵀ k j|
      ≤ ∑ k : Fin M, |x s i k * x s j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        simpa using mul_le_mul (hentry_bdd s i k) (hentry_bdd s j k) (abs_nonneg _) zero_le_one
    _ = (M : ℝ) := by simp

/-- Quadratic form identity for `featureCovMatrix`:
$\langle v, (\int_S x(s)x(s)^\top \mu(ds)) v \rangle = \int_S |x(s)^\top v|_2^2 \, \mu(ds)$. -/
theorem inner_featureCovMatrix_eq_integral {S : Type*} [MeasurableSpace S] {M d : ℕ}
    {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (μ : Measure S) [IsFiniteMeasure μ] (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanLin (featureCovMatrix x μ) v⟫ = ∫ s, ‖actorMean x v s‖ ^ 2 ∂μ := by
  have hpoint : ∀ s : S,
      ∑ i : Fin d, v.ofLp i * ∑ j : Fin d, (x s * (x s)ᵀ) i j * v.ofLp j =
        ‖actorMean x v s‖ ^ 2 := by
    intro s
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [actorMean_ofLp, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ i : Fin d, v.ofLp i * ∑ j : Fin d, (∑ k : Fin M, x s i k * x s j k) * v.ofLp j
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin M,
            (x s i k * v.ofLp i) * (x s j k * v.ofLp j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin d, ∑ k : Fin M, ∑ j : Fin d,
            (x s i k * v.ofLp i) * (x s j k * v.ofLp j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin M, ∑ i : Fin d, ∑ j : Fin d,
            (x s i k * v.ofLp i) * (x s j k * v.ofLp j) := Finset.sum_comm
      _ = ∑ k : Fin M, (∑ i : Fin d, x s i k * v.ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, featureCovMatrix_apply]
  trans ∫ s, (∑ i : Fin d, v.ofLp i * ∑ j : Fin d, (x s * (x s)ᵀ) i j * v.ofLp j) ∂μ
  · rw [integral_finset_sum_fun Finset.univ fun i _ ↦
        (integrable_finset_sum_fun Finset.univ fun j _ ↦
          (integrable_featureCov_entry hx μ i j).mul_const (v.ofLp j)).const_mul (v.ofLp i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, mul_comm (v.ofLp i),
      integral_finset_sum_fun Finset.univ fun j _ ↦
        (integrable_featureCov_entry hx μ i j).mul_const (v.ofLp j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (integral_mul_const _ _).symm
  · exact integral_congr_ae (Eventually.of_forall hpoint)

/-- Rayleigh quotient lower bound: for any real symmetric $d \times d$ matrix $H$ (`d ≥ 1`) and
$v \in \mathbb{R}^d$, $\lambda_{\min}(H) |v|_2^2 \le \langle v, H v \rangle$. -/
theorem symmMinEigenvalue_mul_norm_sq_le_inner {d : ℕ} [NeZero d]
    (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    symmMinEigenvalue H hH * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin H v⟫ := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d)
  let kMin : Fin (Fintype.card (Fin d)) :=
    ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hinner : ⟪v, Matrix.toEuclideanLin H v⟫ =
      RCLike.re (inner ℝ (Matrix.toEuclideanLin H v) v) := by
    rw [real_inner_comm]; rfl
  rw [hinner, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn v]
  have hnorm : ‖v‖ ^ 2 =
      ∑ i : Fin (Fintype.card (Fin d)), ‖(hT.eigenvectorBasis hn).repr v i‖ ^ 2 := by
    symm
    simpa only [(hT.eigenvectorBasis hn).repr_apply_apply] using
      (hT.eigenvectorBasis hn).sum_sq_norm_inner_right v
  rw [hnorm, Finset.mul_sum, symmMinEigenvalue_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hik : i ≤ kMin := by
    rw [Fin.le_def]
    have hi : (i : ℕ) < d := by simpa only [Fintype.card_fin] using i.2
    exact Nat.le_sub_one_of_lt hi
  exact hT.eigenvalues_antitone hn hik

/-- Lower-bounding the quadratic form $\langle v, H v \rangle \ge c |v|_2^2$ on all $v \in
\mathbb{R}^d$ yields $c \le \lambda_{\min}(H)$. -/
theorem le_symmMinEigenvalue_of_forall_inner {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {c : ℝ}
    (hc : ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin H v⟫) :
    c ≤ symmMinEigenvalue H hH := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d)
  let kMin : Fin (Fintype.card (Fin d)) :=
    ⟨d - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  let u : EuclideanSpace ℝ (Fin d) := hT.eigenvectorBasis hn kMin
  have hu_norm : ‖u‖ = 1 := (hT.eigenvectorBasis hn).orthonormal.1 kMin
  have hu_eig : Matrix.toEuclideanLin H u = (symmMinEigenvalue H hH) • u := by
    rw [symmMinEigenvalue_def]
    exact hT.apply_eigenvectorBasis hn kMin
  have hval : ⟪u, Matrix.toEuclideanLin H u⟫ = symmMinEigenvalue H hH := by
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have h := hc u
  rwa [hu_norm, one_pow, mul_one, hval] at h

/-- **Lemma 5, part 2 (`\label{lem:replay_measure_comparison}`, Eq. (618))**:
for every $n \ge 0$, $\lambda_{\min}(\int_S x(s)x(s)^\top \rho_n(ds)) \ge (1 - \gamma)\lambda_P$. -/
theorem featureMinEigenvalue_emaReplaySeq_ge {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1)
    (πSeq : ℕ → Kernel S (ActionSpace M)) [∀ k, IsMarkovKernel (πSeq k)] (n : ℕ) :
    (1 - mdp.discount) * featureMinEigenvalue x ρ ≤
      featureMinEigenvalue x (emaReplaySeq mdp ρ χ lam πSeq n) := by
  have : IsProbabilityMeasure (emaReplaySeq mdp ρ χ lam πSeq n) :=
    isProbabilityMeasure_emaReplaySeq mdp ρ h₀ h₁ πSeq n
  rw [featureMinEigenvalue_def, featureMinEigenvalue_def]
  refine le_symmMinEigenvalue_of_forall_inner _ fun v ↦ ?_
  rw [inner_featureCovMatrix_eq_integral hx]
  have hγ : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
  have hf_meas : Measurable fun s ↦ ‖actorMean x v s‖ ^ 2 :=
    ((continuous_pow 2).comp continuous_norm).measurable.comp
      (measurable_actorMean (isBoundedFeatureMap_iff.mp hx).1 v)
  have hf_int : Integrable (fun s ↦ ‖actorMean x v s‖ ^ 2)
      (emaReplaySeq mdp ρ χ lam πSeq n) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (‖v‖ ^ 2)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_actorMean_le hx v s) 2
  calc (1 - mdp.discount) * symmMinEigenvalue (featureCovMatrix x ρ)
        (isHermitian_featureCovMatrix x ρ) * ‖v‖ ^ 2
      = (1 - mdp.discount) * (symmMinEigenvalue (featureCovMatrix x ρ)
          (isHermitian_featureCovMatrix x ρ) * ‖v‖ ^ 2) := by ring
    _ ≤ (1 - mdp.discount) * ⟪v, Matrix.toEuclideanLin (featureCovMatrix x ρ) v⟫ :=
          mul_le_mul_of_nonneg_left (symmMinEigenvalue_mul_norm_sq_le_inner _ _ v) hγ
    _ = ∫ s, ‖actorMean x v s‖ ^ 2 ∂(ENNReal.ofReal (1 - mdp.discount) • ρ) := by
          rw [inner_featureCovMatrix_eq_integral hx, integral_smul_measure,
            ENNReal.toReal_ofReal hγ, smul_eq_mul]
    _ ≤ ∫ s, ‖actorMean x v s‖ ^ 2 ∂(emaReplaySeq mdp ρ χ lam πSeq n) :=
          integral_mono_measure (emaReplaySeq_ge_one_sub_discount_smul mdp ρ h₀ h₁ πSeq n)
            (Eventually.of_forall fun _ ↦ sq_nonneg _) hf_int

/-- Specialization of `featureMinEigenvalue_emaReplaySeq_ge` to Algorithm 1 mirror-descent replay
iterates `replayIter`. -/
theorem featureMinEigenvalue_replayIter_ge {S : Type*} [MeasurableSpace S] {M d : ℕ} [NeZero d]
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam) (h₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    (1 - mdp.discount) * featureMinEigenvalue x ρ ≤
      featureMinEigenvalue x (replayIter mdp x (isBoundedFeatureMap_iff.mp hx).1 σ R χ lam h ρ w₀
        QHat n) := by
  rw [replayIter_def, projectedSACState_snd_eq_emaReplaySeq]
  exact featureMinEigenvalue_emaReplaySeq_ge mdp hx ρ h₀ h₁ _ n

/-- Specialization of `featureMinEigenvalue_emaReplaySeq_ge` to Algorithm 1 Gibbs replay iterates
`gibbsReplayIter`. -/
theorem featureMinEigenvalue_gibbsReplayIter_ge {S : Type*} [MeasurableSpace S] {M d : ℕ}
    [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (h₀ : 0 ≤ χ * lam)
    (h₁ : χ * lam ≤ 1) (h : ℝ) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (w₀ : EuclideanSpace ℝ (Fin d)) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    (1 - mdp.discount) * featureMinEigenvalue x ρ ≤
      featureMinEigenvalue x (gibbsReplayIter mdp x (isBoundedFeatureMap_iff.mp hx).1 σ R χ lam h
        ρ w₀ QHat n) := by
  rw [gibbsReplayIter_def, projectedSACState_snd_eq_emaReplaySeq]
  exact featureMinEigenvalue_emaReplaySeq_ge mdp hx ρ h₀ h₁ _ n

/-! ### Soft Bellman contraction and optimal policy (`thm:dynamics_programming`) -/

/-- Bellman state-action lookahead map
$(Q_V)(s, a) = c(s, a) + \gamma \int_S V(s') P(ds' \mid s, a)$ on $B_b(S)$. -/
def bellmanQMap {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (V : BoundedBorelMap S ℝ) : BoundedBorelMap (S × ActionSpace M) ℝ :=
  mdp.cost + mdp.discount •
    BoundedBorelMap.ofFunction (fun sa ↦ ∫ s', V s' ∂(mdp.P sa))
      (V.measurable.stronglyMeasurable.integral_kernel.measurable)
      ⟨‖V‖, norm_nonneg V, fun sa ↦ by
        simpa [mul_one] using norm_integral_le_of_norm_le_const (μ := mdp.P sa) (C := ‖V‖)
          (Eventually.of_forall fun s' ↦ V.norm_coe_le_norm s')⟩

@[simp]
theorem bellmanQMap_apply {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (V : BoundedBorelMap S ℝ) (sa : S × ActionSpace M) :
    bellmanQMap mdp V sa = mdp.cost sa + mdp.discount * ∫ s', V s' ∂(mdp.P sa) := by
  simp [bellmanQMap, smul_eq_mul]

theorem norm_bellmanQMap_sub_le {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (V₁ V₂ : BoundedBorelMap S ℝ) :
    ‖bellmanQMap mdp V₁ - bellmanQMap mdp V₂‖ ≤ mdp.discount * ‖V₁ - V₂‖ := by
  refine (BoundedBorelMap.norm_le (mul_nonneg mdp.discount_pos.le (norm_nonneg _))).mpr fun sa ↦ ?_
  rw [BoundedBorelMap.sub_apply, bellmanQMap_apply, bellmanQMap_apply,
    show mdp.cost sa + mdp.discount * ∫ s', V₁ s' ∂mdp.P sa -
        (mdp.cost sa + mdp.discount * ∫ s', V₂ s' ∂mdp.P sa) =
      mdp.discount * (∫ s', V₁ s' ∂mdp.P sa - ∫ s', V₂ s' ∂mdp.P sa) by ring,
    ← integral_sub (V₁.integrable (mdp.P sa)) (V₂.integrable (mdp.P sa)), Real.norm_eq_abs,
    abs_mul, abs_of_pos mdp.discount_pos]
  refine mul_le_mul_of_nonneg_left ?_ mdp.discount_pos.le
  simpa [Real.norm_eq_abs, mul_one] using
    norm_integral_le_of_norm_le_const (μ := mdp.P sa) (C := ‖V₁ - V₂‖)
      (Eventually.of_forall fun s' ↦ (V₁ - V₂).norm_coe_le_norm s')

/-- Soft Bellman operator:
$(\mathcal{B}_\tau V)(s) = -\tau \log \int_A \exp(-\frac{1}{\tau}(c(s, a) +
\gamma \int_S V(s') P(ds' \mid s, a))) \Lambda(da)$. -/
def softBellmanOp {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (V : BoundedBorelMap S ℝ) : BoundedBorelMap S ℝ :=
  BoundedBorelMap.ofFunction
    (fun s ↦ -mdp.tau *
      Real.log (∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M))
    (by
      have hexp : StronglyMeasurable fun sa : S × ActionSpace M ↦
          Real.exp (-bellmanQMap mdp V sa / mdp.tau) :=
        ((Real.continuous_exp.comp (continuous_neg.div_const mdp.tau)).measurable.comp
          (bellmanQMap mdp V).measurable).stronglyMeasurable
      exact ((Real.measurable_log.comp hexp.integral_prod_right'.measurable).const_mul
        (-mdp.tau)))
    ⟨‖bellmanQMap mdp V‖, norm_nonneg _, fun s ↦ by
      set B := ‖bellmanQMap mdp V‖ / mdp.tau
      have hB_nn : 0 ≤ B := div_nonneg (norm_nonneg _) mdp.tau_pos.le
      have hQ_abs : ∀ a : ActionSpace M, |bellmanQMap mdp V (s, a) / mdp.tau| ≤ B := fun a ↦ by
        rw [abs_div, abs_of_pos mdp.tau_pos]
        exact div_le_div_of_nonneg_right ((bellmanQMap mdp V).norm_coe_le_norm (s, a))
          mdp.tau_pos.le
      have hexp_int : Integrable (fun a ↦ Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau))
          (actionLebesgue M) := by
        have hm : Measurable fun a : ActionSpace M ↦
            Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) :=
          (Real.continuous_exp.comp (continuous_neg.div_const mdp.tau)).measurable.comp
            ((bellmanQMap mdp V).measurable.comp (measurable_const.prodMk measurable_id))
        refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp B)
          (Eventually.of_forall fun a ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, neg_div]
        linarith [(abs_le.mp (hQ_abs a)).1]
      have hZ_lo : Real.exp (-B) ≤
          ∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M := by
        calc Real.exp (-B)
            = ∫ _, Real.exp (-B) ∂actionLebesgue M := by simp
          _ ≤ ∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M :=
              integral_mono (integrable_const _) hexp_int fun a ↦ by
                rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
                exact (abs_le.mp (hQ_abs a)).2
      have hZ_hi : ∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M ≤
          Real.exp B := by
        calc ∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M
            ≤ ∫ _, Real.exp B ∂actionLebesgue M :=
              integral_mono hexp_int (integrable_const _) fun a ↦ by
                rw [Real.exp_le_exp, neg_div]
                linarith [(abs_le.mp (hQ_abs a)).1]
          _ = Real.exp B := by simp
      have hZ_pos : 0 < ∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M :=
        lt_of_lt_of_le (Real.exp_pos _) hZ_lo
      have hlog_lo : -B ≤
          Real.log (∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hZ_lo
      have hlog_hi :
          Real.log (∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M) ≤ B := by
        simpa [Real.log_exp] using Real.log_le_log hZ_pos hZ_hi
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos mdp.tau_pos]
      calc mdp.tau *
            |Real.log (∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M)|
          ≤ mdp.tau * B := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlog_lo, hlog_hi⟩) mdp.tau_pos.le
        _ = ‖bellmanQMap mdp V‖ := mul_div_cancel₀ _ mdp.tau_pos.ne'⟩

@[simp]
theorem softBellmanOp_apply {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (V : BoundedBorelMap S ℝ) (s : S) :
    softBellmanOp mdp V s =
      -mdp.tau *
        Real.log (∫ a, Real.exp (-bellmanQMap mdp V (s, a) / mdp.tau) ∂actionLebesgue M) :=
  BoundedBorelMap.ofFunction_apply _ _ _ s

theorem softBellmanOp_eq_neg_tau_mul_log_gibbsPartition {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (V : BoundedBorelMap S ℝ) (s : S) :
    softBellmanOp mdp V s =
      -mdp.tau *
        Real.log (gibbsPartition (actionLebesgue M)
          (fun a ↦ mdp.tau⁻¹ * bellmanQMap mdp V (s, a))) := by
  rw [softBellmanOp_apply, gibbsPartition_eq_integral]
  congr 3; ext a; congr 1; ring

/-- The soft Bellman operator is a $\gamma$-contraction on $(B_b(S), \|\cdot\|_{B_b})$. -/
theorem contractingWith_softBellmanOp {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) :
    ContractingWith (⟨mdp.discount, mdp.discount_pos.le⟩ : ℝ≥0) (softBellmanOp mdp) := by
  refine ⟨by exact_mod_cast mdp.discount_lt_one, LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hone : ∀ (U₁ U₂ : BoundedBorelMap S ℝ) (s : S),
      softBellmanOp mdp U₁ s - softBellmanOp mdp U₂ s ≤ mdp.discount * ‖U₁ - U₂‖ := by
    intro U₁ U₂ s
    set δ := mdp.discount * ‖U₁ - U₂‖
    have hQ : ∀ a : ActionSpace M,
        bellmanQMap mdp U₁ (s, a) ≤ bellmanQMap mdp U₂ (s, a) + δ := fun a ↦ by
      have h := ((bellmanQMap mdp U₁ - bellmanQMap mdp U₂).norm_coe_le_norm (s, a)).trans
        (norm_bellmanQMap_sub_le mdp U₁ U₂)
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs] at h
      linarith [le_abs_self (bellmanQMap mdp U₁ (s, a) - bellmanQMap mdp U₂ (s, a))]
    have hm₁ : AEMeasurable (fun a ↦ mdp.tau⁻¹ * bellmanQMap mdp U₁ (s, a))
        (actionLebesgue M) :=
      (((bellmanQMap mdp U₁).measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul mdp.tau⁻¹).aemeasurable
    have hm₂ : AEMeasurable (fun a ↦ mdp.tau⁻¹ * bellmanQMap mdp U₂ (s, a))
        (actionLebesgue M) :=
      (((bellmanQMap mdp U₂).measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul mdp.tau⁻¹).aemeasurable
    have hb₁ : ∃ C : ℝ, ∀ᵐ a ∂actionLebesgue M, C ≤ mdp.tau⁻¹ * bellmanQMap mdp U₁ (s, a) :=
      ⟨-(mdp.tau⁻¹ * ‖bellmanQMap mdp U₁‖), Eventually.of_forall fun a ↦ by
        have h := neg_le_of_abs_le ((bellmanQMap mdp U₁).norm_coe_le_norm (s, a))
        nlinarith [inv_pos.mpr mdp.tau_pos]⟩
    have hb₂ : ∃ C : ℝ, ∀ᵐ a ∂actionLebesgue M, C ≤ mdp.tau⁻¹ * bellmanQMap mdp U₂ (s, a) :=
      ⟨-(mdp.tau⁻¹ * ‖bellmanQMap mdp U₂‖), Eventually.of_forall fun a ↦ by
        have h := neg_le_of_abs_le ((bellmanQMap mdp U₂).norm_coe_le_norm (s, a))
        nlinarith [inv_pos.mpr mdp.tau_pos]⟩
    have hZ₁_pos := gibbsPartition_pos_of_bddBelow hm₁ hb₁
    have hZ₂_pos := gibbsPartition_pos_of_bddBelow hm₂ hb₂
    have hZ_ineq : Real.exp (-δ / mdp.tau) *
        gibbsPartition (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * bellmanQMap mdp U₂ (s, a)) ≤
        gibbsPartition (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * bellmanQMap mdp U₁ (s, a)) := by
      rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_const_mul]
      refine integral_mono ((integrable_exp_neg_of_bddBelow hm₂ hb₂).const_mul _)
        (integrable_exp_neg_of_bddBelow hm₁ hb₁) fun a ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hQa := div_le_div_of_nonneg_right (hQ a) mdp.tau_pos.le
      have htau := mdp.tau_pos.ne'
      calc -δ / mdp.tau + -(mdp.tau⁻¹ * bellmanQMap mdp U₂ (s, a))
          = -((bellmanQMap mdp U₂ (s, a) + δ) / mdp.tau) := by field_simp; ring
        _ ≤ -(bellmanQMap mdp U₁ (s, a) / mdp.tau) := neg_le_neg hQa
        _ = -(mdp.tau⁻¹ * bellmanQMap mdp U₁ (s, a)) := by field_simp
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hZ₂_pos) hZ_ineq
    rw [Real.log_mul (Real.exp_pos _).ne' hZ₂_pos.ne', Real.log_exp] at hlog
    rw [softBellmanOp_eq_neg_tau_mul_log_gibbsPartition,
      softBellmanOp_eq_neg_tau_mul_log_gibbsPartition]
    have hmul := mul_le_mul_of_nonneg_left hlog mdp.tau_pos.le
    have hδ : mdp.tau * (-δ / mdp.tau) = -δ := by field_simp [mdp.tau_pos.ne']
    linarith
  refine (BoundedBorelMap.norm_le (mul_nonneg mdp.discount_pos.le (norm_nonneg _))).mpr fun s ↦ ?_
  rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs, abs_le]
  refine ⟨?_, hone V₁ V₂ s⟩
  have h2 := hone V₂ V₁ s
  rw [norm_sub_rev] at h2
  linarith

/-- Optimal Bellman value function $V_\tau^* \in B_b(S)$, defined as the unique Banach fixed point
of `softBellmanOp mdp`. -/
def optBellmanValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) : BoundedBorelMap S ℝ :=
  (contractingWith_softBellmanOp mdp).fixedPoint (softBellmanOp mdp)

theorem optBellmanValue_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) :
    optBellmanValue mdp =
      (contractingWith_softBellmanOp mdp).fixedPoint (softBellmanOp mdp) := by rfl

/-- Fixed-point equation $\mathcal{B}_\tau V_\tau^* = V_\tau^*$. -/
@[simp]
theorem softBellmanOp_optBellmanValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) :
    softBellmanOp mdp (optBellmanValue mdp) = optBellmanValue mdp :=
  (contractingWith_softBellmanOp mdp).fixedPoint_isFixedPt

/-- **Theorem 4, uniqueness of $V_\tau^*$**:
$V \in B_b(S)$ satisfies the soft Bellman equation $\mathcal{B}_\tau V = V$ if and only if
$V = V_\tau^*$. -/
theorem softBellmanOp_eq_self_iff {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {V : BoundedBorelMap S ℝ} :
    softBellmanOp mdp V = V ↔ V = optBellmanValue mdp :=
  ⟨(contractingWith_softBellmanOp mdp).fixedPoint_unique,
    fun h ↦ h ▸ softBellmanOp_optBellmanValue mdp⟩

/-- Optimal state-action value function
$Q_\tau^*(s, a) = c(s, a) + \gamma \int_S V_\tau^*(s') P(ds' \mid s, a) \in B_b(S \times A)$. -/
def optQValue {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) : BoundedBorelMap (S × ActionSpace M) ℝ :=
  bellmanQMap mdp (optBellmanValue mdp)

theorem optQValue_def {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M) :
    optQValue mdp = bellmanQMap mdp (optBellmanValue mdp) := by rfl

@[simp]
theorem optQValue_apply {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (sa : S × ActionSpace M) :
    optQValue mdp sa = mdp.cost sa + mdp.discount * ∫ s', optBellmanValue mdp s' ∂(mdp.P sa) :=
  bellmanQMap_apply mdp (optBellmanValue mdp) sa

/-- Pointwise optimal Bellman equation
$V_\tau^*(s) = -\tau \log \int_A \exp(-\frac{1}{\tau} Q_\tau^*(s, a)) \Lambda(da)$. -/
theorem optBellmanValue_apply {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) :
    optBellmanValue mdp s =
      -mdp.tau * Real.log (∫ a, Real.exp (-optQValue mdp (s, a) / mdp.tau) ∂actionLebesgue M) := by
  conv_lhs => rw [← softBellmanOp_optBellmanValue mdp]
  exact softBellmanOp_apply mdp (optBellmanValue mdp) s

/-- Optimal Boltzmann–Gibbs policy $\pi^* \in \mathcal{P}(A \mid S)$. -/
def optPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) : Kernel S (ActionSpace M) :=
  gibbsKernel (mdp.tau⁻¹ • optQValue mdp)

theorem optPolicy_def {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M) :
    optPolicy mdp = gibbsKernel (mdp.tau⁻¹ • optQValue mdp) := by rfl

@[simp]
theorem optPolicy_apply {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)
    (s : S) :
    optPolicy mdp s =
      gibbsPosterior (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s, a)) := by
  rw [optPolicy_def, gibbsKernel_apply]
  congr 1

instance instIsMarkovKernelOptPolicy {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) : IsMarkovKernel (optPolicy mdp) := by
  rw [optPolicy_def]; infer_instance

private lemma gibbsPartition_optQValue_eq {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) :
    gibbsPartition (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s, a)) =
      Real.exp (-optBellmanValue mdp s / mdp.tau) := by
  have hm : AEMeasurable (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s, a)) (actionLebesgue M) :=
    (((optQValue mdp).measurable.comp
      (measurable_const.prodMk measurable_id)).const_mul mdp.tau⁻¹).aemeasurable
  have hb : ∃ C : ℝ, ∀ᵐ a ∂actionLebesgue M, C ≤ mdp.tau⁻¹ * optQValue mdp (s, a) :=
    ⟨-(mdp.tau⁻¹ * ‖optQValue mdp‖), Eventually.of_forall fun a ↦ by
      have h := neg_le_of_abs_le ((optQValue mdp).norm_coe_le_norm (s, a))
      nlinarith [inv_pos.mpr mdp.tau_pos]⟩
  have hZ_pos : 0 < gibbsPartition (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s, a)) :=
    gibbsPartition_pos_of_bddBelow hm hb
  have hV : optBellmanValue mdp s =
      -mdp.tau * Real.log
        (gibbsPartition (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s, a))) := by
    conv_lhs => rw [← softBellmanOp_optBellmanValue mdp]
    exact softBellmanOp_eq_neg_tau_mul_log_gibbsPartition mdp (optBellmanValue mdp) s
  have hlog : Real.log
      (gibbsPartition (actionLebesgue M) (fun a ↦ mdp.tau⁻¹ * optQValue mdp (s, a))) =
      -optBellmanValue mdp s / mdp.tau := by
    field_simp [mdp.tau_pos.ne'] at hV ⊢
    linarith
  rw [← hlog, Real.exp_log hZ_pos]

/-- Explicit density representation of the optimal policy:
$\pi^*(da \mid s) = \exp(-\frac{1}{\tau}(Q_\tau^*(s, a) - V_\tau^*(s))) \Lambda(da)$. -/
theorem optPolicy_eq_withDensity {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) :
    optPolicy mdp s =
      (actionLebesgue M).withDensity fun a ↦
        ENNReal.ofReal
          (Real.exp (-(optQValue mdp (s, a) - optBellmanValue mdp s) / mdp.tau)) := by
  rw [optPolicy_apply, gibbsPosterior_def, weightedGibbsPosterior_def]
  congr 1; ext a
  rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul, ← gibbsPartition_def,
    gibbsPartition_optQValue_eq, ← Real.exp_neg, ← Real.exp_add]
  congr 2
  field_simp [mdp.tau_pos.ne']
  ring

/-- Log-likelihood ratio of $\pi^*(\cdot \mid s)$ with respect to $\Lambda$. -/
theorem llr_optPolicy_ae_eq {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (s : S) :
    llr (optPolicy mdp s) (actionLebesgue M) =ᵐ[actionLebesgue M]
      fun a ↦ -(optQValue mdp (s, a) - optBellmanValue mdp s) / mdp.tau := by
  rw [optPolicy_eq_withDensity]
  refine TauCeti.llr_withDensity_exp ?_
  exact ((((optQValue mdp).measurable.comp (measurable_const.prodMk measurable_id)).sub
    measurable_const).neg.div_const mdp.tau).aemeasurable

end Papers.arxiv_2609_35466
