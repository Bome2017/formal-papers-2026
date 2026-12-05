module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2608_23066.Scheme

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Independence.CondExp

/-!
# Emergence of Global Consensus for Hilbert-Space Discrete CBO

Quantitative pairwise mean-square contraction, dimension-uniform stability relative to the
covariance trace `Q.operatorTrace`, exponential decay of the expected swarm variance, and
almost-sure and $L^2$ convergence of all particles to a common active-subspace consensus state
`X_∞ ∈ activeSubspace φ`.

## Main declarations

* **Contraction rate, swarm variance, and initial diameter**:
  `Papers.arxiv_2608_23066.consensusRate`,
  `Papers.arxiv_2608_23066.one_sub_mul_consensusRate`,
  `Papers.arxiv_2608_23066.swarmVariance`, and
  `Papers.arxiv_2608_23066.pairDiameter`.
* **Pairwise contraction and uniform-$M$ stability (Theorem 3.1, Remark 3.2)**:
  `Papers.arxiv_2608_23066.condExp_norm_sq_sub_ae_le`,
  `Papers.arxiv_2608_23066.pairwise_dist_sq_le`,
  `Papers.arxiv_2608_23066.strong_consensus`, and
  `Papers.arxiv_2608_23066.strong_consensus_uniform_of_traceClass`.
* **Swarm variance decay and common consensus state (Corollary 3.3, Theorem 3.4)**:
  `Papers.arxiv_2608_23066.variance_decay`,
  `Papers.arxiv_2608_23066.tendsto_swarmVariance`,
  `Papers.arxiv_2608_23066.cboTrajectory_telescope`, and
  `Papers.arxiv_2608_23066.common_consensus_state`.

## Source correspondence

Read against `main.tex`:

* Section 3, Theorem 3.1 (`\label{thm:strong_consensus}`, `\label{eq:consensus_expansion}`):
  `consensusRate`, `one_sub_mul_consensusRate`, `condExp_norm_sq_sub_ae_le`,
  `pairwise_dist_sq_le`, and `strong_consensus`.
* Section 3, Remark 3.2 (`\label{rmk:independent of M}`):
  `consensusRate_ge_of_traceClass` and `strong_consensus_uniform_of_traceClass`.
* Section 3, Corollary 3.3 (`\label{cor:variance_decay}`):
  `swarmVariance`, `pairDiameter`, `variance_decay`, and `tendsto_swarmVariance`.
* Section 3, Theorem 3.4 (`\label{thm:common_state}`):
  `cboTrajectory_telescope` and `common_consensus_state`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2608_23066

/-! ### Contraction rate, swarm variance, and initial pairwise diameter -/

section Definitions

/-- Quantitative pairwise contraction rate `m = 2λ - λ²h - σ² C_{Q,M}`. -/
def consensusRate {M : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) : ℝ :=
  2 * lam - lam ^ 2 * h - σ ^ 2 * truncatedTrace β

/-- Defining formula for `consensusRate`. -/
theorem consensusRate_def {M : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) :
    consensusRate lam σ h β = 2 * lam - lam ^ 2 * h - σ ^ 2 * truncatedTrace β := by rfl

/-- Fundamental algebraic identity `1 - h m = (1 - λh)² + σ² h C_{Q,M}`. -/
theorem one_sub_mul_consensusRate {M : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) :
    1 - h * consensusRate lam σ h β = (1 - lam * h) ^ 2 + σ ^ 2 * h * truncatedTrace β := by
  rw [consensusRate_def]
  ring

/-- Whenever `0 ≤ h` and `∀ k, 0 ≤ β k`, the one-step contraction multiplier
`1 - h * consensusRate lam σ h β` is nonnegative. -/
theorem one_sub_mul_consensusRate_nonneg {M : ℕ} (lam σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) :
    0 ≤ 1 - h * consensusRate lam σ h β := by
  rw [one_sub_mul_consensusRate]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) hh) (truncatedTrace_nonneg hβ))

/-- Under `σ² C_{Q,M} < 2λ` and `h < (2λ - σ² C_{Q,M}) / λ²`, we have
`0 < consensusRate lam σ h β`. -/
theorem consensusRate_pos {M : ℕ} {lam σ h : ℝ} {β : Fin M → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (h_param : σ ^ 2 * truncatedTrace β < 2 * lam)
    (hh_ub : h < (2 * lam - σ ^ 2 * truncatedTrace β) / lam ^ 2) :
    0 < consensusRate lam σ h β := by
  have htr_nn : 0 ≤ σ ^ 2 * truncatedTrace β := mul_nonneg (sq_nonneg _) (truncatedTrace_nonneg hβ)
  have hlam_pos : 0 < lam := by linarith
  have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  have hmul : lam ^ 2 * h < 2 * lam - σ ^ 2 * truncatedTrace β := by
    rw [mul_comm]
    exact (lt_div_iff₀ hlam_sq_pos).1 hh_ub
  rw [consensusRate_def]
  linarith

/-- Under `0 < h < (2λ - σ² C_{Q,M}) / λ²` and `σ² C_{Q,M} < 2λ`, the one-step factor satisfies
`0 ≤ 1 - h m < 1`. -/
theorem one_sub_mul_consensusRate_lt_one {M : ℕ} {lam σ h : ℝ} {β : Fin M → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hh_pos : 0 < h) (h_param : σ ^ 2 * truncatedTrace β < 2 * lam)
    (hh_ub : h < (2 * lam - σ ^ 2 * truncatedTrace β) / lam ^ 2) :
    1 - h * consensusRate lam σ h β < 1 := by
  have hm_pos : 0 < consensusRate lam σ h β := consensusRate_pos hβ h_param hh_ub
  linarith [mul_pos hh_pos hm_pos]

/-- Lower bound on `consensusRate` in terms of `Q.operatorTrace` (Remark 3.2). -/
theorem consensusRate_ge_of_traceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : ℕ} (lam σ h : ℝ) {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {β : Fin M → ℝ} (heig : ∀ k, Q (φ k) = β k • φ k) :
    2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace ≤ consensusRate lam σ h β := by
  rw [consensusRate_def]
  have htr : truncatedTrace β ≤ Q.operatorTrace :=
    truncatedTrace_le_operatorTrace hQ_tc hQ_pos hφ heig
  have hmul : σ ^ 2 * truncatedTrace β ≤ σ ^ 2 * Q.operatorTrace :=
    mul_le_mul_of_nonneg_left htr (sq_nonneg _)
  linarith

/-- Expected empirical swarm variance `V_n = (1 / N) ∑ i, E[‖X i - m(X)‖²]`. -/
noncomputable def swarmVariance {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {_ : MeasurableSpace Ω} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (X : Fin N → Ω → H) (μ : Measure Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, ‖X i ω - consensusPoint ℰ α (fun j ↦ X j ω)‖ ^ 2 ∂μ

/-- Defining formula for `swarmVariance`. -/
theorem swarmVariance_def {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {_ : MeasurableSpace Ω} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (X : Fin N → Ω → H) (μ : Measure Ω) :
    swarmVariance ℰ α X μ =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ∫ ω, ‖X i ω - consensusPoint ℰ α (fun j ↦ X j ω)‖ ^ 2 ∂μ := by
  rfl

/-- Nonnegativity of `swarmVariance`. -/
theorem swarmVariance_nonneg {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {_ : MeasurableSpace Ω} {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (X : Fin N → Ω → H) (μ : Measure Ω) :
    0 ≤ swarmVariance ℰ α X μ := by
  rw [swarmVariance_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Maximum initial expected squared pairwise distance `D_pair = max_{i,j} E[‖X₀ i - X₀ j‖²]`. -/
noncomputable def pairDiameter {H Ω : Type*} [NormedAddCommGroup H] {_ : MeasurableSpace Ω}
    {N : ℕ} (X₀ : Fin N → Ω → H) (μ : Measure Ω) : ℝ :=
  if hN : (Finset.univ : Finset (Fin N × Fin N)).Nonempty then
    Finset.univ.sup' hN fun p : Fin N × Fin N ↦ ∫ ω, ‖X₀ p.1 ω - X₀ p.2 ω‖ ^ 2 ∂μ
  else 0

/-- Defining formula for `pairDiameter` when `N ≠ 0`. -/
theorem pairDiameter_def {H Ω : Type*} [NormedAddCommGroup H] {_ : MeasurableSpace Ω}
    {N : ℕ} [NeZero N] (X₀ : Fin N → Ω → H) (μ : Measure Ω) :
    pairDiameter X₀ μ =
      Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ ∫ ω, ‖X₀ p.1 ω - X₀ p.2 ω‖ ^ 2 ∂μ := by
  simp only [pairDiameter, Finset.univ_nonempty, ↓reduceDIte]

/-- Every initial pairwise expected squared distance is bounded above by `pairDiameter`. -/
theorem integral_norm_sub_sq_le_pairDiameter {H Ω : Type*} [NormedAddCommGroup H]
    {_ : MeasurableSpace Ω} {N : ℕ} (X₀ : Fin N → Ω → H) (μ : Measure Ω) (i j : Fin N) :
    ∫ ω, ‖X₀ i ω - X₀ j ω‖ ^ 2 ∂μ ≤ pairDiameter X₀ μ := by
  by_cases hN : (Finset.univ : Finset (Fin N × Fin N)).Nonempty
  · simp only [pairDiameter, hN, ↓reduceDIte]
    exact Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ∫ ω, ‖X₀ p.1 ω - X₀ p.2 ω‖ ^ 2 ∂μ)
      (Finset.mem_univ (i, j))
  · exact (hN ⟨(i, j), Finset.mem_univ _⟩).elim

/-- Nonnegativity of `pairDiameter`. -/
theorem pairDiameter_nonneg {H Ω : Type*} [NormedAddCommGroup H] {_ : MeasurableSpace Ω}
    {N : ℕ} (X₀ : Fin N → Ω → H) (μ : Measure Ω) :
    0 ≤ pairDiameter X₀ μ := by
  by_cases hN : (Finset.univ : Finset (Fin N × Fin N)).Nonempty
  · obtain ⟨⟨i, j⟩, _⟩ := hN
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
      (integral_norm_sub_sq_le_pairDiameter X₀ μ i j)
  · simp only [pairDiameter, hN, ↓reduceDIte, le_refl]

end Definitions

/-! ### Pairwise contraction, variance decay, and common consensus limit -/

section ConsensusTheorems

open TopologicalSpace

variable {H Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SeparableSpace H]

private lemma measurable_fun_fin {α : Type*} {n : ℕ} (m : MeasurableSpace Ω) [MeasurableSpace α]
    {f : Ω → Fin n → α} (hf : ∀ k, @Measurable Ω α m inferInstance fun ω ↦ f ω k) :
    @Measurable Ω (Fin n → α) m inferInstance f := by
  let _ : MeasurableSpace Ω := m
  exact measurable_pi_iff.2 hf

private lemma isMartingaleDifference_noiseIncrement {M N : ℕ} [NeZero N] (lam σ h : ℝ)
    (β : Fin M → ℝ) (φ : Fin M → H) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (i : Fin N) :
    IsMartingaleDifference (fun n ω ↦
      noiseIncrement σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)
        (fun k ↦ ζ n k ω) i) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact stronglyMeasurable_noiseIncrement lam σ h β φ hℰ α hX₀_meas hζ_meas n i
  · intro n
    exact (memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n
      i).integrable one_le_two
  · intro n
    exact condExp_noiseIncrement_ae_eq_zero lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law
      hζ_indep n i

private lemma condExp_norm_sq_commonNoise_ae_eq {M : ℕ} {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ζ : ℕ → Fin M → Ω → ℝ}
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) :
    μ[fun ω ↦ ‖commonNoise β φ (fun k ↦ ζ n k ω)‖ ^ 2 | ℱ n] =ᵐ[μ]
      fun _ ↦ truncatedTrace β := by
  set Z : Ω → H := fun ω ↦ commonNoise β φ (fun k ↦ ζ n k ω)
  have hZ_meas_comap :
      Measurable[(MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance)] Z :=
    (measurable_commonNoise β φ).comp (comap_measurable (f := fun ω k ↦ ζ n k ω))
  have hZ_meas : Measurable Z :=
    (measurable_commonNoise β φ).comp
      (measurable_pi_iff.2 fun k ↦ ((hζ_meas n k).mono (ℱ.le (n + 1))).measurable)
  have hZ_indep : Indep (MeasurableSpace.comap Z inferInstance) (ℱ n) μ :=
    indep_of_indep_of_le_left (hζ_indep n) hZ_meas_comap.comap_le
  have hZ_L2 : MemLp Z 2 μ := memLp_commonNoise β φ (hζ_law n)
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ_L2.norm.integrable_sq
  have hZ_sq_cond : μ[fun ω ↦ ‖Z ω‖ ^ 2 | ℱ n] =ᵐ[μ] μ[fun ω ↦ ‖Z ω‖ ^ 2 | ⊥] := by
    refine ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup
      hZ_indep.symm bot_le (ℱ.le n) hZ_meas.comap_le ?_ hZ_sq_int
    rw [bot_sup_eq]
    have hZm : Measurable[MeasurableSpace.comap Z inferInstance] (fun ω ↦ ‖Z ω‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp (comap_measurable (f := Z))
    exact hZm.stronglyMeasurable
  have hZ_sq_bot : μ[fun ω ↦ ‖Z ω‖ ^ 2 | ⊥] = fun _ ↦ ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    condExp_bot (fun ω ↦ ‖Z ω‖ ^ 2)
  have hZ_sq_val : ∫ ω, ‖Z ω‖ ^ 2 ∂μ = truncatedTrace β :=
    integral_norm_sq_commonNoise_eq hφ hβ (hζ_law n)
  filter_upwards [hZ_sq_cond] with ω hω
  rw [hω, hZ_sq_bot, hZ_sq_val]

/-- Conditional one-step pairwise contraction estimate (`\label{eq:consensus_expansion}`):
when `0 ≤ h`, `∀ k, 0 ≤ β k`, and `Orthonormal ℝ φ`,
`μ[‖X_{n+1}^i - X_{n+1}^j‖² | ℱ n] ≤ᵐ[μ] (1 - h m) ‖X_n^i - X_n^j‖²`. -/
theorem condExp_norm_sq_sub_ae_le {M N : ℕ} [NeZero N] (lam σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i j : Fin N) :
    μ[fun ω ↦ ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) j ω‖ ^ 2 | ℱ n]
      ≤ᵐ[μ]
    fun ω ↦ (1 - h * consensusRate lam σ h β) *
      ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2 := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  have hd_i := isMartingaleDifference_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas
    hζ_law hζ_indep i
  have hd_j := isMartingaleDifference_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas
    hζ_law hζ_indep j
  have hd_ij : IsMartingaleDifference (fun p ω ↦
      noiseIncrement σ h β φ ℰ α (fun l ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p l ω)
        (fun k ↦ ζ p k ω) i -
      noiseIncrement σ h β φ ℰ α (fun l ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p l ω)
        (fun k ↦ ζ p k ω) j) ℱ μ := by
    simpa only [sub_eq_add_neg] using hd_i.add hd_j.neg
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  set mn : Ω → H := fun ω ↦ consensusPoint ℰ α (fun l ↦ Xn l ω)
  set A : Ω → H := fun ω ↦ (1 - lam * h) • (Xn i ω - Xn j ω)
  set c : Ω → ℝ := fun ω ↦ σ * Real.sqrt h * (‖Xn i ω - mn ω‖ - ‖Xn j ω - mn ω‖)
  set Z : Ω → H := fun ω ↦ commonNoise β φ (fun k ↦ ζ n k ω)
  set d : Ω → H := fun ω ↦ c ω • Z ω
  have hX_sm : ∀ l, StronglyMeasurable[ℱ n] (Xn l) := fun l ↦ hadp l n
  have hmn_sm : StronglyMeasurable[ℱ n] mn :=
    stronglyMeasurable_consensusPoint_trajectory lam σ h β φ hℰ α hX₀_meas hζ_meas n
  have hA_sm : StronglyMeasurable[ℱ n] A := ((hX_sm i).sub (hX_sm j)).const_smul (1 - lam * h)
  have hA_L2 : MemLp A 2 μ := ((htraj n i).sub (htraj n j)).const_smul (1 - lam * h)
  have hd_n_pt : ∀ ω,
      noiseIncrement σ h β φ ℰ α (fun l ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n l ω)
        (fun k ↦ ζ n k ω) i -
      noiseIncrement σ h β φ ℰ α (fun l ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n l ω)
        (fun k ↦ ζ n k ω) j = d ω := fun ω ↦ by
    simp only [d, noiseIncrement_def, c, Z, Xn, ← sub_smul]
    congr 1
    ring
  have hd_n_eq : (fun ω ↦
      noiseIncrement σ h β φ ℰ α (fun l ↦ Xn l ω) (fun k ↦ ζ n k ω) i -
      noiseIncrement σ h β φ ℰ α (fun l ↦ Xn l ω) (fun k ↦ ζ n k ω) j) = d :=
    funext hd_n_pt
  have hd_L2 : MemLp d 2 μ := by
    rw [← hd_n_eq]
    exact (memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n
      i).sub (memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n j)
  have hstep_eq : (fun ω ↦ ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω -
      cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) j ω‖ ^ 2) =
      (fun ω ↦ ‖A ω‖ ^ 2) + ((fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ) + fun ω ↦ ‖d ω‖ ^ 2) := by
    ext ω
    simp only [Pi.add_apply, cboTrajectory_succ, cboStep_sub_cboStep]
    have hlin : (1 - lam * h) • (Xn i ω - Xn j ω) +
        (σ * Real.sqrt h * (‖Xn i ω - mn ω‖ - ‖Xn j ω - mn ω‖)) • Z ω = A ω + d ω := rfl
    rw [hlin, norm_add_sq_real]
    ring
  have hA_sq_sm : StronglyMeasurable[ℱ n] (fun ω ↦ ‖A ω‖ ^ 2) := hA_sm.norm.pow 2
  have hA_sq_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := hA_L2.norm.integrable_sq
  have hin_int : Integrable (fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ) μ := by
    have hin := hd_ij.integrable_inner_left (n := n) hA_L2 (hd_n_eq ▸ hd_L2)
    simp_rw [hd_n_pt] at hin
    exact hin.const_mul 2
  have hd_sq_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) μ := hd_L2.norm.integrable_sq
  have hcond_add1 :
      μ[(fun ω ↦ ‖A ω‖ ^ 2) + ((fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ) + fun ω ↦ ‖d ω‖ ^ 2) | ℱ n] =ᵐ[μ]
      μ[fun ω ↦ ‖A ω‖ ^ 2 | ℱ n] +
        μ[(fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ) + fun ω ↦ ‖d ω‖ ^ 2 | ℱ n] :=
    condExp_add hA_sq_int (hin_int.add hd_sq_int) (ℱ n)
  have hcond_add2 :
      μ[(fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ) + fun ω ↦ ‖d ω‖ ^ 2 | ℱ n] =ᵐ[μ]
      μ[fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ | ℱ n] + μ[fun ω ↦ ‖d ω‖ ^ 2 | ℱ n] :=
    condExp_add hin_int hd_sq_int (ℱ n)
  have hcond_A : μ[fun ω ↦ ‖A ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun ω ↦ ‖A ω‖ ^ 2 :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n) hA_sq_sm hA_sq_int)
  have hcond_in : μ[fun ω ↦ 2 * ⟪A ω, d ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    have hsm : μ[fun ω ↦ (2 : ℝ) • ⟪A ω, d ω⟫_ℝ | ℱ n] =ᵐ[μ]
        (2 : ℝ) • μ[fun ω ↦ ⟪A ω, d ω⟫_ℝ | ℱ n] :=
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪A ω, d ω⟫_ℝ) (ℱ n)
    have h0 := hd_ij.condExp_inner_left_ae_eq_zero (n := n) hA_sm hA_L2 (hd_n_eq ▸ hd_L2)
    simp_rw [hd_n_pt] at h0
    refine hsm.trans ?_
    filter_upwards [h0] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hω ⊢
    rw [hω, mul_zero]
  have hc_sm : StronglyMeasurable[ℱ n] (fun ω ↦ c ω ^ 2) :=
    ((((((hX_sm i).sub hmn_sm).norm.sub ((hX_sm j).sub hmn_sm).norm).const_mul
      (σ * Real.sqrt h))).pow 2)
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ :=
    (memLp_commonNoise β φ (hζ_law n)).norm.integrable_sq
  have hd_sq_eq : (fun ω ↦ ‖d ω‖ ^ 2) = (fun ω ↦ c ω ^ 2) * (fun ω ↦ ‖Z ω‖ ^ 2) := by
    ext ω
    simp only [d, Pi.mul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcond_d : μ[fun ω ↦ ‖d ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun ω ↦ c ω ^ 2 * truncatedTrace β := by
    rw [hd_sq_eq]
    have hmul := condExp_mul_of_stronglyMeasurable_left hc_sm (hd_sq_eq ▸ hd_sq_int) hZ_sq_int
    have hZ_cond := condExp_norm_sq_commonNoise_ae_eq hβ hφ hζ_meas hζ_law hζ_indep n
    filter_upwards [hmul, hZ_cond] with ω hm_ω hz_ω
    simp only [Pi.mul_apply] at hm_ω ⊢
    rw [hm_ω, hz_ω]
  rw [hstep_eq]
  filter_upwards [hcond_add1, hcond_add2, hcond_A, hcond_in, hcond_d] with ω h1 h2 hAω hinω hdω
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 hAω hinω hdω
  rw [h1, h2, hAω, hinω, hdω, zero_add]
  have htri : |‖Xn i ω - mn ω‖ - ‖Xn j ω - mn ω‖| ≤ ‖Xn i ω - Xn j ω‖ := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_norm_sub_norm_le (Xn i ω - mn ω) (Xn j ω - mn ω)
  have htri_sq : (‖Xn i ω - mn ω‖ - ‖Xn j ω - mn ω‖) ^ 2 ≤ ‖Xn i ω - Xn j ω‖ ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _)])
  have hc_le : c ω ^ 2 ≤ σ ^ 2 * h * ‖Xn i ω - Xn j ω‖ ^ 2 := by
    have hce : c ω ^ 2 = σ ^ 2 * h * (‖Xn i ω - mn ω‖ - ‖Xn j ω - mn ω‖) ^ 2 := by
      simp only [c, mul_pow, Real.sq_sqrt hh]
    rw [hce]
    exact mul_le_mul_of_nonneg_left htri_sq (mul_nonneg (sq_nonneg _) hh)
  have htr_le : c ω ^ 2 * truncatedTrace β ≤ σ ^ 2 * h * truncatedTrace β * ‖Xn i ω - Xn j ω‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hc_le (truncatedTrace_nonneg hβ)).trans_eq (by ring)
  have hA_norm : ‖A ω‖ ^ 2 = (1 - lam * h) ^ 2 * ‖Xn i ω - Xn j ω‖ ^ 2 := by
    simp only [A, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hA_norm, one_sub_mul_consensusRate]
  linarith

/-- One-step unconditional pairwise expectation decay. -/
theorem integral_norm_sq_sub_succ_le {M N : ℕ} [NeZero N] (lam σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i j : Fin N) :
    ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) j ω‖ ^ 2 ∂μ
      ≤
    (1 - h * consensusRate lam σ h β) *
      ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2 ∂μ := by
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  have hint_n : Integrable (fun ω ↦ ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
      cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2) μ :=
    ((htraj n i).sub (htraj n j)).norm.integrable_sq
  rw [← integral_condExp (ℱ.le n), ← integral_const_mul]
  exact integral_mono_ae integrable_condExp (hint_n.const_mul _)
    (condExp_norm_sq_sub_ae_le lam σ hh hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n i j)

/-- Theorem 3.1 (`\label{thm:strong_consensus}`), Part 1: quantitative pairwise contraction over `n`
time steps: `E[‖X_n^i - X_n^j‖²] ≤ (1 - h m)^n E[‖X_0^i - X_0^j‖²]`. -/
theorem pairwise_dist_sq_le {M N : ℕ} [NeZero N] (lam σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i j : Fin N) :
    ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2 ∂μ
      ≤
    (1 - h * consensusRate lam σ h β) ^ n * ∫ ω, ‖X₀ i ω - X₀ j ω‖ ^ 2 ∂μ := by
  induction n with
  | zero => simp only [pow_zero, one_mul, cboTrajectory_zero, le_refl]
  | succ n ih =>
      calc
        ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω -
            cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) j ω‖ ^ 2 ∂μ
            ≤ (1 - h * consensusRate lam σ h β) *
                ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
                  cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2 ∂μ :=
              integral_norm_sq_sub_succ_le lam σ hh hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law
                hζ_indep n i j
        _ ≤ (1 - h * consensusRate lam σ h β) *
              ((1 - h * consensusRate lam σ h β) ^ n * ∫ ω, ‖X₀ i ω - X₀ j ω‖ ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left ih (one_sub_mul_consensusRate_nonneg lam σ hh hβ)
        _ = (1 - h * consensusRate lam σ h β) ^ (n + 1) * ∫ ω, ‖X₀ i ω - X₀ j ω‖ ^ 2 ∂μ := by
              rw [pow_succ', mul_assoc]

/-- Theorem 3.1 (`\label{thm:strong_consensus}`), Part 2: exponential pairwise decay and
mean-square global consensus `lim_{n → ∞} E[‖X_n^i - X_n^j‖²] = 0` for all `i, j`. -/
theorem strong_consensus {M N : ℕ} [NeZero N] {lam σ h : ℝ} {β : Fin M → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hh_pos : 0 < h) (h_param : σ ^ 2 * truncatedTrace β < 2 * lam)
    (hh_ub : h < (2 * lam - σ ^ 2 * truncatedTrace β) / lam ^ 2)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (i j : Fin N) :
    Tendsto (fun n ↦ ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hr_nn : 0 ≤ 1 - h * consensusRate lam σ h β :=
    one_sub_mul_consensusRate_nonneg lam σ hh_pos.le hβ
  have hr_lt : 1 - h * consensusRate lam σ h β < 1 :=
    one_sub_mul_consensusRate_lt_one hβ hh_pos h_param hh_ub
  have hpow : Tendsto (fun n : ℕ ↦ (1 - h * consensusRate lam σ h β) ^ n *
      ∫ ω, ‖X₀ i ω - X₀ j ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ pairwise_dist_sq_le lam σ hh_pos.le hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law
      hζ_indep n i j)

/-- Remark 3.2 (`\label{rmk:independent of M}`): replacing `truncatedTrace β` with the full
trace `Q.operatorTrace` gives a dimension-uniform stability threshold on `h` and uniform
exponential consensus bound valid for every truncation dimension `M`. -/
theorem strong_consensus_uniform_of_traceClass {M N : ℕ} [NeZero N] {lam σ h : ℝ}
    {Q : H →L[ℝ] H}
    (hQ_tc : Q ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hQ_pos : ∀ x : H, 0 ≤ ⟪x, Q x⟫_ℝ) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {β : Fin M → ℝ} (heig : ∀ k, Q (φ k) = β k • φ k)
    (hh_pos : 0 < h) (h_param : σ ^ 2 * Q.operatorTrace < 2 * lam)
    (hh_ub : h < (2 * lam - σ ^ 2 * Q.operatorTrace) / lam ^ 2)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) (i j : Fin N) :
    ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω‖ ^ 2 ∂μ
      ≤
    (1 - h * (2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace)) ^ n *
      ∫ ω, ‖X₀ i ω - X₀ j ω‖ ^ 2 ∂μ ∧
    1 - h * (2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace) < 1 := by
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ by
    have := hQ_pos (φ k)
    rwa [heig k, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ.1 k, one_pow, mul_one]
      at this
  have htr_le := truncatedTrace_le_operatorTrace hQ_tc hQ_pos hφ heig
  have hr_ge : consensusRate lam σ h β ≥ 2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace :=
    consensusRate_ge_of_traceClass lam σ h hQ_tc hQ_pos hφ heig
  have hbase_le : 1 - h * consensusRate lam σ h β ≤
      1 - h * (2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace) := by
    have := mul_le_mul_of_nonneg_left hr_ge hh_pos.le
    linarith
  have hnn_base := one_sub_mul_consensusRate_nonneg lam σ hh_pos.le hβ_nn
  have hlam_pos : 0 < lam := by
    have htr_nn : 0 ≤ σ ^ 2 * Q.operatorTrace :=
      mul_nonneg (sq_nonneg _) ((truncatedTrace_nonneg hβ_nn).trans htr_le)
    linarith
  have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  have hmul : lam ^ 2 * h < 2 * lam - σ ^ 2 * Q.operatorTrace := by
    rw [mul_comm]
    exact (lt_div_iff₀ hlam_sq_pos).1 hh_ub
  have hrate_pos : 0 < 2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace := by linarith
  refine ⟨?_, by linarith [mul_pos hh_pos hrate_pos]⟩
  have hdist := pairwise_dist_sq_le lam σ hh_pos.le hβ_nn hφ hℰ α hX₀_meas hX₀_L2 hζ_meas
    hζ_law hζ_indep n i j
  have hpow_le : (1 - h * consensusRate lam σ h β) ^ n ≤
      (1 - h * (2 * lam - lam ^ 2 * h - σ ^ 2 * Q.operatorTrace)) ^ n :=
    pow_le_pow_left₀ hnn_base hbase_le n
  exact hdist.trans (mul_le_mul_of_nonneg_right hpow_le (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Corollary 3.3 (`\label{cor:variance_decay}`): exponential decay of the expected swarm variance
`V_n ≤ N (1 - h m)^n D_pair`. -/
theorem variance_decay {M N : ℕ} [NeZero N] (lam σ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {β : Fin M → ℝ} (hβ : ∀ k, 0 ≤ β k) {φ : Fin M → H} (hφ : Orthonormal ℝ φ)
    {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H} {ζ : ℕ → Fin M → Ω → ℝ}
    (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i)) (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ)
    (n : ℕ) :
    swarmVariance ℰ α (cboTrajectory lam σ h β φ ℰ α X₀ ζ n) μ ≤
      (N : ℝ) * (1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ := by
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  set Xn := cboTrajectory lam σ h β φ ℰ α X₀ ζ n
  have hmn_L2 : MemLp (fun ω ↦ consensusPoint ℰ α (fun j ↦ Xn j ω)) 2 μ :=
    memLp_consensusPoint_of_memLp hℰ α
      (fun j ↦ ((hadp j n).mono (ℱ.le n)).aestronglyMeasurable) (htraj n)
  have hbound : ∀ i : Fin N,
      ∫ ω, ‖Xn i ω - consensusPoint ℰ α (fun j ↦ Xn j ω)‖ ^ 2 ∂μ ≤
        ∑ j : Fin N, ∫ ω, ‖Xn i ω - Xn j ω‖ ^ 2 ∂μ := fun i ↦ by
    have h1 : Integrable (fun ω ↦ ‖Xn i ω - consensusPoint ℰ α (fun j ↦ Xn j ω)‖ ^ 2) μ :=
      ((htraj n i).sub hmn_L2).norm.integrable_sq
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun ω ↦ ‖Xn i ω - Xn j ω‖ ^ 2) μ := fun j _ ↦
      ((htraj n i).sub (htraj n j)).norm.integrable_sq
    rw [← integral_finsetSum Finset.univ h2]
    exact integral_mono h1 (integrable_finsetSum Finset.univ h2) fun ω ↦
      norm_sub_consensusPoint_sq_le ℰ α (fun j ↦ Xn j ω) i
  have hpair : ∀ i j : Fin N,
      ∫ ω, ‖Xn i ω - Xn j ω‖ ^ 2 ∂μ ≤
        (1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ := fun i j ↦
    (pairwise_dist_sq_le lam σ hh hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n i j).trans
      (mul_le_mul_of_nonneg_left (integral_norm_sub_sq_le_pairDiameter X₀ μ i j)
        (pow_nonneg (one_sub_mul_consensusRate_nonneg lam σ hh hβ) n))
  rw [swarmVariance_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hsum_le : ∑ i : Fin N, ∫ ω, ‖Xn i ω - consensusPoint ℰ α (fun j ↦ Xn j ω)‖ ^ 2 ∂μ ≤
      (N : ℝ) * ((N : ℝ) * ((1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ)) := by
    calc
      ∑ i : Fin N, ∫ ω, ‖Xn i ω - consensusPoint ℰ α (fun j ↦ Xn j ω)‖ ^ 2 ∂μ
          ≤ ∑ i : Fin N, ∑ j : Fin N, ∫ ω, ‖Xn i ω - Xn j ω‖ ^ 2 ∂μ :=
            Finset.sum_le_sum fun i _ ↦ hbound i
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N,
            (1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = (N : ℝ) * ((N : ℝ) * ((1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, ‖Xn i ω - consensusPoint ℰ α (fun j ↦ Xn j ω)‖ ^ 2 ∂μ
        ≤ (1 / (N : ℝ)) *
            ((N : ℝ) * ((N : ℝ) * ((1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (N : ℝ) * (1 - h * consensusRate lam σ h β) ^ n * pairDiameter X₀ μ := by
          field_simp [hN_pos.ne']

/-- Exponential collapse `lim_{n → ∞} V_n = 0` under the consensus parameter condition. -/
theorem tendsto_swarmVariance {M N : ℕ} [NeZero N] {lam σ h : ℝ} {β : Fin M → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hh_pos : 0 < h) (h_param : σ ^ 2 * truncatedTrace β < 2 * lam)
    (hh_ub : h < (2 * lam - σ ^ 2 * truncatedTrace β) / lam ^ 2)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ) :
    Tendsto (fun n ↦ swarmVariance ℰ α (cboTrajectory lam σ h β φ ℰ α X₀ ζ n) μ)
      atTop (𝓝 0) := by
  have hr_nn := one_sub_mul_consensusRate_nonneg lam σ hh_pos.le hβ
  have hr_lt := one_sub_mul_consensusRate_lt_one hβ hh_pos h_param hh_ub
  have hpow : Tendsto (fun n : ℕ ↦ (N : ℝ) * (1 - h * consensusRate lam σ h β) ^ n *
      pairDiameter X₀ μ) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul (N : ℝ)
    simpa only [mul_zero, zero_mul] using h0.mul_const (pairDiameter X₀ μ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ swarmVariance_nonneg ℰ α _ μ)
    (fun n ↦ variance_decay lam σ hh_pos.le hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep n)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SeparableSpace H] in
/-- Telescoping decomposition of `cboTrajectory` into initial position, deterministic drift sum
`S_n^i`, and martingale noise sum `M_n^i` (proof of Theorem 3.4). -/
theorem cboTrajectory_telescope {M N : ℕ} (lam σ h : ℝ) (β : Fin M → ℝ) (φ : Fin M → H)
    (ℰ : H → ℝ) (α : ℝ) (X₀ : Fin N → Ω → H) (ζ : ℕ → Fin M → Ω → ℝ)
    (n : ℕ) (i : Fin N) (ω : Ω) :
    cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω =
      X₀ i ω -
        (lam * h) • ∑ p ∈ Finset.range n,
          (cboTrajectory lam σ h β φ ℰ α X₀ ζ p i ω -
            consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)) +
        martingaleSum (fun p ω' ↦ noiseIncrement σ h β φ ℰ α
          (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω') (fun k ↦ ζ p k ω') i) n ω := by
  induction n with
  | zero =>
      rw [cboTrajectory_zero, Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero,
        martingaleSum_zero, add_zero]
  | succ n ih =>
      calc
        cboTrajectory lam σ h β φ ℰ α X₀ ζ (n + 1) i ω
            = cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
                (lam * h) • (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
                  consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)) +
                noiseIncrement σ h β φ ℰ α
                  (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω) (fun k ↦ ζ n k ω) i := by
              rw [cboTrajectory_succ, cboStep_def]
        _ = (X₀ i ω -
              (lam * h) • ∑ p ∈ Finset.range n,
                (cboTrajectory lam σ h β φ ℰ α X₀ ζ p i ω -
                  consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)) +
              martingaleSum (fun p ω' ↦ noiseIncrement σ h β φ ℰ α
                (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω') (fun k ↦ ζ p k ω') i) n ω) -
              (lam * h) • (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
                consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω)) +
              noiseIncrement σ h β φ ℰ α
                (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n j ω) (fun k ↦ ζ n k ω) i := by
              congr 2
        _ = _ := by
              rw [Finset.sum_range_succ, smul_add, martingaleSum_succ]
              abel

private lemma integral_norm_le_sqrt_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E} (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  set c : ℝ := ∫ ω, ‖f ω‖ ∂μ
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hf1 : Integrable (fun ω ↦ ‖f ω‖) μ := (hf.integrable one_le_two).norm
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.norm.integrable_sq
  have hvar : 0 ≤ ∫ ω, (‖f ω‖ - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (‖f ω‖ - c) ^ 2 ∂μ = ∫ ω, ‖f ω‖ ^ 2 ∂μ - c ^ 2 := by
    have hpt : ∀ ω, (‖f ω‖ - c) ^ 2 = (‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) + c ^ 2 := fun _ ↦ by ring
    simp_rw [hpt]
    have hsub_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) μ :=
      hf2.sub (hf1.const_mul (2 * c))
    rw [integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, ‖f ω‖ ^ 2 ∂μ) - 2 * c * c + c ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ - c ^ 2
    ring
  have hsq : c ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := by linarith
  exact (Real.sqrt_sq hc_nn).symm.le.trans (Real.sqrt_le_sqrt hsq)

private lemma ae_summable_of_summable_integral_norm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {u : ℕ → Ω → E}
    (hu_meas : ∀ p, AEStronglyMeasurable (u p) μ)
    (hu_int : ∀ p, Integrable (fun ω ↦ ‖u p ω‖) μ)
    (hsum : Summable fun p ↦ ∫ ω, ‖u p ω‖ ∂μ) :
    ∀ᵐ ω ∂μ, Summable fun p ↦ ‖u p ω‖ := by
  have hlint : ∫⁻ ω, ∑' p, ENNReal.ofReal ‖u p ω‖ ∂μ =
      ∑' p, ∫⁻ ω, ENNReal.ofReal ‖u p ω‖ ∂μ :=
    lintegral_tsum fun p ↦ (hu_meas p).norm.aemeasurable.ennreal_ofReal
  have hterm : ∀ p, ∫⁻ ω, ENNReal.ofReal ‖u p ω‖ ∂μ = ENNReal.ofReal (∫ ω, ‖u p ω‖ ∂μ) :=
    fun p ↦ (ofReal_integral_eq_lintegral_ofReal (hu_int p)
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  have hsum_top : ∫⁻ ω, ∑' p, ENNReal.ofReal ‖u p ω‖ ∂μ ≠ ⊤ := by
    rw [hlint]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hae_meas : AEMeasurable (fun ω ↦ ∑' p, ENNReal.ofReal ‖u p ω‖) μ :=
    AEMeasurable.tsum fun p ↦ (hu_meas p).norm.aemeasurable.ennreal_ofReal
  filter_upwards [ae_lt_top' hae_meas hsum_top] with ω hω
  refine summable_of_sum_le (c := (∑' p, ENNReal.ofReal ‖u p ω‖).toReal)
    (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  have hle : ENNReal.ofReal (∑ p ∈ s, ‖u p ω‖) ≤ ∑' p, ENNReal.ofReal ‖u p ω‖ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ norm_nonneg _]
    exact sum_le_tsum s
  rw [← ENNReal.ofReal_toReal hω.ne] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hle

private lemma exists_memLp_two_and_ae_tendsto_sum {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℕ → Ω → E} (hu_L2 : ∀ p, MemLp (u p) 2 μ)
    {r C : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hC : 0 ≤ C)
    (hbound : ∀ p, ∫ ω, ‖u p ω‖ ^ 2 ∂μ ≤ C ^ 2 * r ^ p) :
    ∃ S : Ω → E, MemLp S 2 μ ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ (∑ p ∈ Finset.range n, u p ω) - S ω) 2 μ) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ p ∈ Finset.range n, u p ω) atTop (𝓝 (S ω)) := by
  let S_n : ℕ → Ω → E := fun n ω ↦ ∑ p ∈ Finset.range n, u p ω
  have hSn_L2 : ∀ n, MemLp (S_n n) 2 μ := fun n ↦ memLp_finsetSum _ fun p _ ↦ hu_L2 p
  have hsqrt_nn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr₀ hr₁
  have hsum_sqrt : Summable fun p : ℕ ↦ C * (Real.sqrt r) ^ p :=
    (summable_geometric_of_lt_one hsqrt_nn hsqrt_lt).mul_left C
  have hlp_cauchy : CauchySeq (fun n ↦ (hSn_L2 n).toLp (S_n n)) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have hnorm_le : ∀ p, eLpNorm (u p) 2 μ ≤ ENNReal.ofReal (C * (Real.sqrt r) ^ p) := fun p ↦ by
      rw [(hu_L2 p).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq_le : ∫ ω, ‖u p ω‖ ^ 2 ∂μ ≤ (C * (Real.sqrt r) ^ p) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt hr₀]
        exact hbound p
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (mul_nonneg hC (pow_nonneg hsqrt_nn p)))
    have hdist_le : ∀ m n : ℕ, m ≤ n →
        eLpNorm (S_n n - S_n m) 2 μ ≤
          ∑ p ∈ Finset.Ico m n, ENNReal.ofReal (C * (Real.sqrt r) ^ p) := fun m n hmn ↦ by
      have hdiff : S_n n - S_n m = ∑ p ∈ Finset.Ico m n, u p := by
        ext ω
        simp only [Pi.sub_apply, Finset.sum_apply, S_n]
        rw [← Finset.sum_Ico_eq_sub _ hmn]
      rw [hdiff]
      exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun p _ ↦ hnorm_le p)
    have htail : Tendsto (fun m ↦ ∑' k, C * (Real.sqrt r) ^ (k + m)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun p ↦ C * (Real.sqrt r) ^ p)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have htail0 : Tendsto (fun m ↦ ENNReal.ofReal (∑' k, C * (Real.sqrt r) ^ (k + m)))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htail
    have h_ev := htail0.eventually (gt_mem_nhds hε)
    obtain ⟨M, hM⟩ := eventually_atTop.1 h_ev
    rw [eventually_atTop]
    refine ⟨(M, M), fun p hp ↦ ?_⟩
    have hcoe : eLpNorm (⇑((hSn_L2 p.1).toLp (S_n p.1)) - ⇑((hSn_L2 p.2).toLp (S_n p.2))) 2 μ =
        eLpNorm (S_n p.1 - S_n p.2) 2 μ :=
      eLpNorm_congr_ae ((hSn_L2 p.1).coeFn_toLp.sub (hSn_L2 p.2).coeFn_toLp)
    rw [hcoe]
    have hIco_tsum : ∀ a b : ℕ,
        ∑ q ∈ Finset.Ico a b, C * (Real.sqrt r) ^ q ≤
          ∑' k, C * (Real.sqrt r) ^ (k + a) := fun a b ↦ by
      rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [Nat.add_comm a]
      exact (hsum_sqrt.comp_injective (add_left_injective a)).sum_le_tsum (Finset.range (b - a))
        fun k _ ↦ mul_nonneg hC (pow_nonneg hsqrt_nn (k + a))
    have hsub_le : eLpNorm (S_n p.1 - S_n p.2) 2 μ ≤
        ENNReal.ofReal (∑' k, C * (Real.sqrt r) ^ (k + min p.1 p.2)) := by
      rcases le_total p.1 p.2 with hnm | hmn
      · rw [min_eq_left hnm, eLpNorm_sub_comm]
        refine (hdist_le p.1 p.2 hnm).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg hC (pow_nonneg hsqrt_nn q)]
        exact ENNReal.ofReal_le_ofReal (hIco_tsum p.1 p.2)
      · rw [min_eq_right hmn]
        refine (hdist_le p.2 p.1 hmn).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg hC (pow_nonneg hsqrt_nn q)]
        exact ENNReal.ofReal_le_ofReal (hIco_tsum p.2 p.1)
    exact (hsub_le.trans_lt (hM (min p.1 p.2) (le_min hp.1 hp.2))).le
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hlp_cauchy
  let S : Ω → E := g
  have hS_L2 : MemLp S 2 μ := Lp.memLp g
  have hL2_lim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ S_n n ω - S ω) 2 μ) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hSn_L2 S hS_L2).mp ?_
    rwa [show hS_L2.toLp S = g from Lp.ext hS_L2.coeFn_toLp]
  have hint_norm_sum : Summable fun p ↦ ∫ ω, ‖u p ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      hsum_sqrt
    have hsq := integral_norm_le_sqrt_integral_norm_sq (hu_L2 p)
    have hsq2 : ∫ ω, ‖u p ω‖ ^ 2 ∂μ ≤ (C * (Real.sqrt r) ^ p) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt hr₀]
      exact hbound p
    exact hsq.trans ((Real.sqrt_le_sqrt hsq2).trans_eq
      (Real.sqrt_sq (mul_nonneg hC (pow_nonneg hsqrt_nn p))))
  have hae_sum : ∀ᵐ ω ∂μ, Summable fun p ↦ ‖u p ω‖ :=
    ae_summable_of_summable_integral_norm (fun p ↦ (hu_L2 p).aestronglyMeasurable)
      (fun p ↦ (hu_L2 p).integrable one_le_two |>.norm) hint_norm_sum
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨S, hS_L2, hL2_lim, ?_⟩
  filter_upwards [hae_sum, hns_ae, ae_all_iff.2 fun k ↦ (hSn_L2 (ns k)).coeFn_toLp] with ω
    hsum_ω hsub_ω hcoe_ω
  have htend : Tendsto (fun n ↦ S_n n ω) atTop (𝓝 (∑' p, u p ω)) :=
    (Summable.of_norm hsum_ω).hasSum.tendsto_sum_nat
  have hlim_eq : (∑' p, u p ω) = S ω :=
    tendsto_nhds_unique (htend.comp hns_mono.tendsto_atTop) (hsub_ω.congr hcoe_ω)
  exact hlim_eq ▸ htend

/-- Theorem 3.4 (`\label{thm:common_state}`): there exists a common random state `X_∞ : Ω → H`
lying everywhere in `activeSubspace φ`, with `MemLp X_∞ 2 μ`, such that every particle trajectory
`cboTrajectory ... n i` converges to `X_∞` both almost surely and in `L^2(μ; H)`. -/
theorem common_consensus_state {M N : ℕ} [NeZero N] {lam σ h : ℝ} {β : Fin M → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hh_pos : 0 < h) (h_param : σ ^ 2 * truncatedTrace β < 2 * lam)
    (hh_ub : h < (2 * lam - σ ^ 2 * truncatedTrace β) / lam ^ 2)
    {φ : Fin M → H} (hφ : Orthonormal ℝ φ) {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Fin N → Ω → H}
    {ζ : ℕ → Fin M → Ω → ℝ} (hX₀_meas : ∀ i, StronglyMeasurable[ℱ 0] (X₀ i))
    (hX₀_L2 : ∀ i, MemLp (X₀ i) 2 μ) (hX₀_mem : ∀ i ω, X₀ i ω ∈ activeSubspace φ)
    (hζ_meas : ∀ n k, StronglyMeasurable[ℱ (n + 1)] (ζ n k))
    (hζ_law : ∀ n k, HasLaw (ζ n k) (gaussianReal 0 1) μ)
    (hζ_indep : ∀ n, Indep (MeasurableSpace.comap (fun ω k ↦ ζ n k ω) inferInstance) (ℱ n) μ) :
    ∃ X_inf : Ω → H,
      StronglyMeasurable X_inf ∧
      MemLp X_inf 2 μ ∧
      (∀ ω, X_inf ω ∈ activeSubspace φ) ∧
      (∀ i : Fin N, ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) atTop (𝓝 (X_inf ω))) ∧
      (∀ i : Fin N,
        Tendsto (fun n ↦ eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i - X_inf) 2 μ)
          atTop (𝓝 0)) := by
  let i0 : Fin N := ⟨0, NeZero.pos N⟩
  set r : ℝ := 1 - h * consensusRate lam σ h β
  have hr₀ : 0 ≤ r := one_sub_mul_consensusRate_nonneg lam σ hh_pos.le hβ
  have hr₁ : r < 1 := one_sub_mul_consensusRate_lt_one hβ hh_pos h_param hh_ub
  have hD_nn : 0 ≤ pairDiameter X₀ μ := pairDiameter_nonneg X₀ μ
  have hadp := stronglyAdapted_cboTrajectory lam σ h β φ hℰ α hX₀_meas hζ_meas
  have htraj := memLp_cboTrajectory lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep
  set u₀ : ℕ → Ω → H := fun p ω ↦
    cboTrajectory lam σ h β φ ℰ α X₀ ζ p i0 ω -
      consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)
  have hu₀_L2 : ∀ p, MemLp (u₀ p) 2 μ := fun p ↦
    (htraj p i0).sub (memLp_consensusPoint_of_memLp hℰ α
      (fun j ↦ ((hadp j p).mono (ℱ.le p)).aestronglyMeasurable) (htraj p))
  have hu₀_bound : ∀ p, ∫ ω, ‖u₀ p ω‖ ^ 2 ∂μ ≤
      ((N : ℝ) * Real.sqrt (pairDiameter X₀ μ)) ^ 2 * r ^ p := fun p ↦ by
    have hV := variance_decay lam σ hh_pos.le hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep p
    have hterm_nn : ∀ i : Fin N, 0 ≤ ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ p i ω -
        consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)‖ ^ 2 ∂μ :=
      fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hle_sum : ∫ ω, ‖u₀ p ω‖ ^ 2 ∂μ ≤ ∑ i : Fin N,
        ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ p i ω -
          consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)‖ ^ 2 ∂μ :=
      Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i0)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    have hsum_eq : ∑ i : Fin N, ∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ p i ω -
          consensusPoint ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)‖ ^ 2 ∂μ =
        (N : ℝ) * swarmVariance ℰ α (cboTrajectory lam σ h β φ ℰ α X₀ ζ p) μ := by
      rw [swarmVariance_def, ← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul]
    rw [hsum_eq] at hle_sum
    have hmulV := mul_le_mul_of_nonneg_left hV hN_pos.le
    calc
      ∫ ω, ‖u₀ p ω‖ ^ 2 ∂μ ≤ (N : ℝ) * swarmVariance ℰ α _ μ := hle_sum
      _ ≤ (N : ℝ) * ((N : ℝ) * r ^ p * pairDiameter X₀ μ) := hmulV
      _ = ((N : ℝ) * Real.sqrt (pairDiameter X₀ μ)) ^ 2 * r ^ p := by
            rw [mul_pow, Real.sq_sqrt hD_nn]
            ring
  obtain ⟨S0, hS0_L2, hS0_lim_L2, hS0_lim_ae⟩ := exists_memLp_two_and_ae_tendsto_sum hu₀_L2 hr₀ hr₁
    (mul_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg _)) hu₀_bound
  set d₀ : ℕ → Ω → H := fun p ω ↦
    noiseIncrement σ h β φ ℰ α (fun j ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ p j ω)
      (fun k ↦ ζ p k ω) i0
  have hd₀_md : IsMartingaleDifference d₀ ℱ μ :=
    isMartingaleDifference_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law
      hζ_indep i0
  have hd₀_L2 : ∀ p, MemLp (fun ω ↦ (1 : ℝ) • d₀ p ω) 2 μ := fun p ↦ by
    simpa only [one_smul] using
      memLp_noiseIncrement lam σ h β φ hℰ α hX₀_meas hX₀_L2 hζ_meas hζ_law hζ_indep p i0
  have hd₀_sum : Summable fun p ↦ ∫ ω, (1 : ℝ) ^ 2 * ‖d₀ p ω‖ ^ 2 ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
      (sq_nonneg _)) (fun p ↦ ?_) ((summable_geometric_of_lt_one hr₀ hr₁).mul_left
        (σ ^ 2 * h * truncatedTrace β * ((N : ℝ) ^ 2 * pairDiameter X₀ μ)))
    have hcond := condExp_norm_sq_noiseIncrement_ae_eq lam σ hh_pos.le hβ hφ hℰ α hX₀_meas hX₀_L2
      hζ_meas hζ_law hζ_indep p i0
    have heq_int : ∫ ω, (1 : ℝ) ^ 2 * ‖d₀ p ω‖ ^ 2 ∂μ =
        σ ^ 2 * h * truncatedTrace β * ∫ ω, ‖u₀ p ω‖ ^ 2 ∂μ := by
      simp only [one_pow, one_mul]
      rw [← integral_condExp (ℱ.le p), integral_congr_ae hcond, integral_const_mul]
    rw [heq_int]
    have hu_le : ∫ ω, ‖u₀ p ω‖ ^ 2 ∂μ ≤ (N : ℝ) ^ 2 * pairDiameter X₀ μ * r ^ p := by
      simpa only [mul_pow, Real.sq_sqrt hD_nn] using hu₀_bound p
    calc
      σ ^ 2 * h * truncatedTrace β * ∫ ω, ‖u₀ p ω‖ ^ 2 ∂μ
          ≤ σ ^ 2 * h * truncatedTrace β * ((N : ℝ) ^ 2 * pairDiameter X₀ μ * r ^ p) :=
            mul_le_mul_of_nonneg_left hu_le (mul_nonneg (mul_nonneg (sq_nonneg _) hh_pos.le)
              (truncatedTrace_nonneg hβ))
      _ = σ ^ 2 * h * truncatedTrace β * ((N : ℝ) ^ 2 * pairDiameter X₀ μ) * r ^ p := by ring
  obtain ⟨M0, hM0_L2, hM0_lim_L2, hM0_lim_ae⟩ :=
    hd₀_md.exists_memLp_two_and_ae_tendsto_weightedNoiseSum (w := fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ stronglyMeasurable_const) hd₀_L2 hd₀_sum
  set X_raw : Ω → H := fun ω ↦ X₀ i0 ω - (lam * h) • S0 ω + M0 ω
  have hX_raw_L2 : MemLp X_raw 2 μ :=
    ((hX₀_L2 i0).sub (hS0_L2.const_smul (lam * h))).add hM0_L2
  have hX0_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω) atTop (𝓝 (X_raw ω)) := by
    filter_upwards [hS0_lim_ae, hM0_lim_ae] with ω hSω hMω
    have hEq : (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω) =
        fun n ↦ X₀ i0 ω - (lam * h) • ∑ p ∈ Finset.range n, u₀ p ω +
          weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d₀ n ω := by
      ext n
      rw [cboTrajectory_telescope, ← weightedNoiseSum_const_one]
    rw [hEq]
    exact (tendsto_const_nhds.sub (hSω.const_smul (lam * h))).add hMω
  have hX0_L2_lim :
      Tendsto (fun n ↦ eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 - X_raw) 2 μ)
        atTop (𝓝 0) := by
    have hbound_L2 : ∀ n, eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 - X_raw) 2 μ ≤
        ‖lam * h‖ₑ * eLpNorm (fun ω ↦ (∑ p ∈ Finset.range n, u₀ p ω) - S0 ω) 2 μ +
          eLpNorm (weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d₀ n - M0) 2 μ := fun n ↦ by
      have hdecomp : cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 - X_raw =
          (-(lam * h)) • (fun ω ↦ (∑ p ∈ Finset.range n, u₀ p ω) - S0 ω) +
            (weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d₀ n - M0) := by
        ext ω
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, X_raw]
        rw [cboTrajectory_telescope, ← weightedNoiseSum_const_one, neg_smul, smul_sub]
        abel
      rw [hdecomp]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_const_smul, eNorm_neg]
    have h0_sum : Tendsto (fun n ↦
        ‖lam * h‖ₑ * eLpNorm (fun ω ↦ (∑ p ∈ Finset.range n, u₀ p ω) - S0 ω) 2 μ +
          eLpNorm (weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d₀ n - M0) 2 μ) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ‖lam * h‖ₑ) hS0_lim_L2 (Or.inr ENNReal.coe_ne_top)
      simpa only [mul_zero, add_zero] using h1.add hM0_lim_L2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_sum (fun _ ↦ bot_le)
      hbound_L2
  have hV_mem_ae : ∀ᵐ ω ∂μ, X_raw ω ∈ activeSubspace φ := by
    filter_upwards [hX0_ae] with ω hω
    exact (isClosed_activeSubspace φ).mem_of_tendsto hω
      (Eventually.of_forall fun n ↦ cboTrajectory_mem_activeSubspace lam σ h β φ ℰ α X₀ ζ
        hX₀_mem n i0 ω)
  classical
  let X_mk : Ω → H := hX_raw_L2.aestronglyMeasurable.mk X_raw
  have hX_mk_sm : StronglyMeasurable X_mk := hX_raw_L2.aestronglyMeasurable.stronglyMeasurable_mk
  have hX_mk_ae : X_raw =ᵐ[μ] X_mk := hX_raw_L2.aestronglyMeasurable.ae_eq_mk
  let X_inf : Ω → H := fun ω ↦ if X_mk ω ∈ activeSubspace φ then X_mk ω else 0
  have hX_inf_ae_eq : X_inf =ᵐ[μ] X_raw := by
    filter_upwards [hV_mem_ae, hX_mk_ae] with ω hω hmk
    have hmk_mem : X_mk ω ∈ activeSubspace φ := hmk ▸ hω
    simp only [X_inf, hmk_mem, ↓reduceIte, hmk]
  have hX_inf_sm : StronglyMeasurable X_inf := by
    have hset : MeasurableSet (activeSubspace φ : Set H) :=
      (isClosed_activeSubspace φ).measurableSet
    exact StronglyMeasurable.ite (hX_mk_sm.measurable hset) hX_mk_sm stronglyMeasurable_const
  have hX_inf_L2 : MemLp X_inf 2 μ := hX_raw_L2.ae_eq hX_inf_ae_eq.symm
  have hX_inf_mem : ∀ ω, X_inf ω ∈ activeSubspace φ := fun ω ↦ by
    dsimp only [X_inf]
    split_ifs with hmem
    · exact hmem
    · exact (activeSubspace φ).zero_mem
  have hdiff_ae : ∀ i : Fin N, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω) atTop (𝓝 0) := fun i ↦ by
    let w : ℕ → Ω → H := fun n ω ↦
      cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω - cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω
    have hw_L2 : ∀ n, MemLp (w n) 2 μ := fun n ↦ (htraj n i).sub (htraj n i0)
    have hsqrt_nn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
    have hsqrt_lt : Real.sqrt r < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hr₀ hr₁
    have hsum_norm : Summable fun n ↦ ∫ ω, ‖w n ω‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ((summable_geometric_of_lt_one hsqrt_nn hsqrt_lt).mul_left
          (Real.sqrt (pairDiameter X₀ μ)))
      have h1 := integral_norm_le_sqrt_integral_norm_sq (hw_L2 n)
      have h2 := (pairwise_dist_sq_le lam σ hh_pos.le hβ hφ hℰ α hX₀_meas hX₀_L2 hζ_meas
        hζ_law hζ_indep n i i0).trans
        (mul_le_mul_of_nonneg_left (integral_norm_sub_sq_le_pairDiameter X₀ μ i i0)
          (pow_nonneg hr₀ n))
      have hr_eq : r ^ n * pairDiameter X₀ μ =
          (Real.sqrt (pairDiameter X₀ μ) * (Real.sqrt r) ^ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hD_nn, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hr₀,
          mul_comm]
      rw [hr_eq] at h2
      exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hsqrt_nn n))))
    have hae_sum : ∀ᵐ ω ∂μ, Summable fun n ↦ ‖w n ω‖ :=
      ae_summable_of_summable_integral_norm (fun n ↦ (hw_L2 n).aestronglyMeasurable)
        (fun n ↦ (hw_L2 n).integrable one_le_two |>.norm) hsum_norm
    filter_upwards [hae_sum] with ω hω
    exact tendsto_zero_iff_norm_tendsto_zero.2 hω.tendsto_atTop_zero
  have hdiff_L2_lim : ∀ i : Fin N,
      Tendsto (fun n ↦ eLpNorm
        (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i - cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0)
        2 μ) atTop (𝓝 0) := fun i ↦ by
    have hsq_tend := strong_consensus hβ hh_pos h_param hh_ub hφ hℰ α hX₀_meas hX₀_L2 hζ_meas
      hζ_law hζ_indep i i0
    have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt (∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
        cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Filter.Tendsto.sqrt hsq_tend
    have hofReal_tend : Tendsto (fun n ↦ ENNReal.ofReal (Real.sqrt
        (∫ ω, ‖cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
          cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω‖ ^ 2 ∂μ))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsqrt_tend
    refine hofReal_tend.congr fun n ↦ ?_
    symm
    rw [((htraj n i).sub (htraj n i0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
      ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, Pi.sub_apply]
  refine ⟨X_inf, hX_inf_sm, hX_inf_L2, hX_inf_mem, ?_, ?_⟩
  · intro i
    filter_upwards [hdiff_ae i, hX0_ae, hX_inf_ae_eq] with ω h1 h2 h3
    have hadd : (fun n ↦ cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω) =
        fun n ↦ (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i ω -
          cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω) +
          cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 ω := by
      ext n
      abel
    rw [hadd, h3]
    simpa only [zero_add] using h1.add h2
  · intro i
    have hbound : ∀ n, eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i - X_inf) 2 μ ≤
        eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i -
          cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0) 2 μ +
          eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 - X_raw) 2 μ := fun n ↦ by
      have hcongr : eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i - X_inf) 2 μ =
          eLpNorm ((cboTrajectory lam σ h β φ ℰ α X₀ ζ n i -
              cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0) +
            (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 - X_raw)) 2 μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hX_inf_ae_eq] with ω hω
        simp only [Pi.sub_apply, Pi.add_apply, hω]
        abel
      rw [hcongr]
      exact eLpNorm_add_le one_le_two
    have h0_sum : Tendsto (fun n ↦
        eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i -
          cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0) 2 μ +
          eLpNorm (cboTrajectory lam σ h β φ ℰ α X₀ ζ n i0 - X_raw) 2 μ) atTop (𝓝 0) := by
      simpa only [add_zero] using (hdiff_L2_lim i).add hX0_L2_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_sum (fun _ ↦ bot_le)
      hbound

end ConsensusTheorems

end Papers.arxiv_2608_23066
