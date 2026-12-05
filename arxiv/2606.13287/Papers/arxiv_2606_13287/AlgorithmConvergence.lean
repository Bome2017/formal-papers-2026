module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Erickson, Mikael Johansson,
   "Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers",
   arXiv:2606.13287 (v1), https://arxiv.org/abs/2606.13287. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13287.ExpectationConvergence
public import Papers.arxiv_2606_13287.HighProbabilityConvergence
public import Papers.arxiv_2606_13287.StragglerRealization

/-!
# End-to-End Algorithm Convergence Bridges and Uniform-in-Delay Straggler Guarantees

This module connects the sample-path asynchronous execution models (`AsyncSchedule`,
`InitialPoolSchedule`, and `HomogeneousWorkerSchedule`) and per-worker stochastic gradient oracle
bridges directly to the delay-independent expectation and high-probability convergence theorems of
Samuel Erickson and Mikael Johansson, *Clipping Makes Distributed and Federated Asynchronous SGD
Robust to Stragglers* (`arXiv:2606.13287v1`).

Rather than assuming the virtual-iterate perturbation bound, global conditional unbiasedness, or
sampled sub-Weibull tail bounds as top-level inputs, the constructors and theorems here derive them
from smooth objectives, per-worker sub-Weibull gradient noise, bounded concurrency, and the two
algorithmic worker-selection rules (arbitrary adapted worker selection in the homogeneous setting,
and independent uniform worker sampling under bounded first-order heterogeneity in the federated
setting). Finally, we instantiate both convergence modes on the countable-horizon product-measure
straggler model `stragglerClippedASGDRun`, showing that one fixed delay-free schedule `(c, η, T)`
achieves $\epsilon$-stationarity uniformly across every straggler delay $D \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2606_13287.ClippedASGDRun.ofAdaptedHomogeneousSchedule` and
  `Papers.arxiv_2606_13287.ClippedASGDRun.ofUniformHeterogeneousSchedule`: construct a
  `ClippedASGDRun` directly from a sample-path `AsyncSchedule` family, objective smoothness, and
  per-worker conditional unbiasedness and sub-Weibull noise under adapted homogeneous or
  independent uniform heterogeneous worker selection.
* `Papers.arxiv_2606_13287.algorithm_homogeneous_expectation_convergence` and
  `Papers.arxiv_2606_13287.algorithm_homogeneous_high_prob_convergence`: end-to-end convergence
  in expectation and high probability for homogeneous Clipped ASGD from raw per-worker oracle and
  asynchronous schedule hypotheses.
* `Papers.arxiv_2606_13287.algorithm_heterogeneous_expectation_convergence` and
  `Papers.arxiv_2606_13287.algorithm_heterogeneous_high_prob_convergence`: end-to-end convergence
  in expectation and high probability for heterogeneous Clipped ASGD under independent uniform
  worker sampling and bounded first-order heterogeneity.
* `Papers.arxiv_2606_13287.InitialPoolSchedule.sum_norm_grad_le_toAsyncSchedule` and
  `Papers.arxiv_2606_13287.InitialPoolSchedule.avg_norm_grad_le_two_mul_toAsyncSchedule`:
  iterate-stationarity transfer from warm-up-embedded `AsyncSchedule` runs to initial-pool
  asynchronous executions (`InitialPoolSchedule` and `HomogeneousWorkerSchedule`).
* `Papers.arxiv_2606_13287.straggler_expectation_convergence_uniform_in_delay` and
  `Papers.arxiv_2606_13287.straggler_high_prob_convergence_uniform_in_delay`: uniform-in-delay
  intended-domain convergence guarantees on `stragglerClippedASGDRun D` across all delays
  $D \in \mathbb{N}$.

## Source correspondence

* Algorithm 1 (`main.tex:496-519`), Lemma 4.1 (`main.tex:563-570`), Theorem 4.2
  (`main.tex:576-585`), and Theorem 4.3 (`main.tex:604-614`):
  `ClippedASGDRun.ofAdaptedHomogeneousSchedule`,
  `algorithm_homogeneous_expectation_convergence`,
  `algorithm_homogeneous_high_prob_convergence`,
  `InitialPoolSchedule.sum_norm_grad_le_toAsyncSchedule`,
  `InitialPoolSchedule.avg_norm_grad_le_two_mul_toAsyncSchedule`.
* Algorithm 2 (`main.tex:668-684`), Assumption 5.1 (`main.tex:697-700`), Theorem 5.1
  (`main.tex:702-711`), and Theorem 5.2 (`main.tex:724-735`):
  `ClippedASGDRun.ofUniformHeterogeneousSchedule`,
  `algorithm_heterogeneous_expectation_convergence`,
  `algorithm_heterogeneous_high_prob_convergence`,
  `straggler_expectation_convergence_uniform_in_delay`,
  `straggler_high_prob_convergence_uniform_in_delay`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### Section 1: Sample-Path Schedule Bounds and Per-Worker `ClippedASGDRun` Constructors -/

private lemma sum_indicator_worker_select {Ω F : Type*} [AddCommMonoid F] {n : ℕ}
    (worker_t : Ω → Fin n) (H : Fin n → Ω → F) (ω : Ω) :
    (∑ i : Fin n, ({ω' | worker_t ω' = i} : Set Ω).indicator (H i) ω) = H (worker_t ω) ω := by
  rw [Finset.sum_eq_single (worker_t ω)]
  · simp
  · exact fun i _ hi ↦ indicator_of_notMem (by simp [hi.symm]) _
  · exact fun hnot ↦ absurd (Finset.mem_univ (worker_t ω)) hnot

private lemma stronglyMeasurable_sum_finset {ι Ω F : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup F] (s : Finset ι) {g : ι → Ω → F}
    (hg : ∀ i ∈ s, StronglyMeasurable[m] (g i)) :
    StronglyMeasurable[m] (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma stronglyMeasurable_worker_select {Ω F : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup F] {n : ℕ} {worker_t : Ω → Fin n} (hworker : Measurable[m] worker_t)
    {H : Fin n → Ω → F} (hH : ∀ i : Fin n, StronglyMeasurable[m] (H i)) :
    StronglyMeasurable[m] (fun ω ↦ H (worker_t ω) ω) := by
  have hdecomp : (fun ω ↦ H (worker_t ω) ω) =
      ∑ i : Fin n, ({ω | worker_t ω = i} : Set Ω).indicator (H i) := by
    ext ω; rw [Finset.sum_apply, sum_indicator_worker_select]
  rw [hdecomp]
  exact stronglyMeasurable_sum_finset Finset.univ fun i _ ↦
    (hH i).indicator (hworker (measurableSet_singleton i))

private lemma norm_virtualSeq_sub_x₀_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : AsyncSchedule E n τ_C) {x₀ : E} {η c : ℝ}
    (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c) (hη_nn : 0 ≤ η) :
    ∀ t : ℕ, ‖virtualSeq sched.x₀ sched.η sched.g t - x₀‖ ≤ (t : ℝ) * (η * c)
  | 0 => by rw [virtualSeq_zero, hx₀, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | t + 1 => by
    have ih := norm_virtualSeq_sub_x₀_le sched hx₀ hη hc hη_nn t
    have hg : ‖sched.η • sched.g t‖ ≤ η * c := by
      rw [hη, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_nn]
      exact mul_le_mul_of_nonneg_left ((sched.norm_g_le t).trans_eq hc) hη_nn
    rw [virtualSeq_succ, sub_right_comm]
    calc ‖(virtualSeq sched.x₀ sched.η sched.g t - x₀) - sched.η • sched.g t‖
        ≤ ‖virtualSeq sched.x₀ sched.η sched.g t - x₀‖ + ‖sched.η • sched.g t‖ := norm_sub_le _ _
      _ ≤ (t : ℝ) * (η * c) + η * c := add_le_add ih hg
      _ = ((t + 1 : ℕ) : ℝ) * (η * c) := by push_cast; ring

private lemma norm_sched_x_sub_x₀_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : AsyncSchedule E n τ_C) {x₀ : E} {η c : ℝ}
    (hx₀ : sched.x₀ = x₀) (hη : sched.η = η) (hc : sched.c = c) (hη_nn : 0 ≤ η) (t : ℕ) :
    ‖sched.x t - x₀‖ ≤ (t : ℝ) * (η * c) + η * c * (τ_C : ℝ) := by
  have hv : ‖sched.x t - virtualSeq sched.x₀ sched.η sched.g t‖ ≤ η * c * (τ_C : ℝ) := by
    rw [norm_sub_rev]; exact (sched.norm_virtualSeq_sub_le t).trans_eq (by rw [hη, hc])
  have hv0 := norm_virtualSeq_sub_x₀_le sched hx₀ hη hc hη_nn t
  have hsplit : sched.x t - x₀ =
      (sched.x t - virtualSeq sched.x₀ sched.η sched.g t) +
        (virtualSeq sched.x₀ sched.η sched.g t - x₀) := by abel
  rw [hsplit]
  linarith [norm_add_le (sched.x t - virtualSeq sched.x₀ sched.η sched.g t)
    (virtualSeq sched.x₀ sched.η sched.g t - x₀)]

private lemma stronglyMeasurable_virtualSeq_of_sched
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (ℱ : Filtration ℕ mΩ) (sched : Ω → AsyncSchedule E n τ_C)
    {x₀ : E} {η c : ℝ} (hx₀ : ∀ ω, (sched ω).x₀ = x₀)
    (hη : ∀ ω, (sched ω).η = η) (hc : ∀ ω, (sched ω).c = c) (hc_nn : 0 ≤ c)
    (hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t)) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t]
      (fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t)
  | 0 => by simp_rw [virtualSeq_zero, hx₀]; exact stronglyMeasurable_const
  | t + 1 => by
    have ih := (stronglyMeasurable_virtualSeq_of_sched ℱ sched hx₀ hη hc hc_nn hmeas_raw t).mono
      (ℱ.mono (Nat.le_succ t))
    have hg_eq : (fun ω ↦ (sched ω).g t) = fun ω ↦ clip c ((sched ω).rawGrad t) :=
      funext fun ω ↦ by rw [(sched ω).g_eq_clip t, hc ω]
    have hg_meas : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).g t) := by
      rw [hg_eq]; exact (continuous_clip hc_nn).comp_stronglyMeasurable (hmeas_raw t)
    have hstep_eq :
        (fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g (t + 1)) =
          fun ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t - η • (sched ω).g t :=
      funext fun ω ↦ by rw [virtualSeq_succ, hη ω]
    rw [hstep_eq]
    exact ih.sub (hg_meas.const_smul η)

private lemma integrable_grad_and_sq_of_bound
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ} (hsmooth : IsSmoothObjective f grad_f L f_star)
    {x₀ : E} {R : ℝ} {Y : Ω → E} (hY_meas : StronglyMeasurable Y)
    (hY_bound : ∀ ω, ‖Y ω - x₀‖ ≤ R) :
    Integrable (fun ω ↦ grad_f (Y ω)) μ ∧ Integrable (fun ω ↦ ‖grad_f (Y ω)‖ ^ 2) μ := by
  have hgrad_meas : StronglyMeasurable (fun ω ↦ grad_f (Y ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hY_meas
  have hnorm_le : ∀ ω, ‖grad_f (Y ω)‖ ≤ ‖grad_f x₀‖ + L * R := fun ω ↦ by
    have hlip := (hsmooth.norm_grad_sub_le (Y ω) x₀).trans
      (mul_le_mul_of_nonneg_left (hY_bound ω) hsmooth.L_nonneg)
    have htri : ‖grad_f (Y ω)‖ ≤ ‖grad_f (Y ω) - grad_f x₀‖ + ‖grad_f x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (grad_f (Y ω) - grad_f x₀) (grad_f x₀)
    linarith
  refine ⟨Integrable.of_bound hgrad_meas.aestronglyMeasurable (‖grad_f x₀‖ + L * R)
    (ae_of_all _ hnorm_le),
    Integrable.of_bound (hgrad_meas.norm.pow 2).aestronglyMeasurable ((‖grad_f x₀‖ + L * R) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le ω) 2

private lemma integrable_obj_of_bound
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ} (hsmooth : IsSmoothObjective f grad_f L f_star)
    {x₀ : E} {R : ℝ} {Y : Ω → E} (hY_meas : StronglyMeasurable Y)
    (hY_bound : ∀ ω, ‖Y ω - x₀‖ ≤ R) :
    Integrable (fun ω ↦ f (Y ω)) μ := by
  have hf_meas : StronglyMeasurable (fun ω ↦ f (Y ω)) :=
    hsmooth.continuous.comp_stronglyMeasurable hY_meas
  let U : ℝ := f x₀ + R * ‖grad_f x₀‖ + (L / 2) * R ^ 2
  let B : ℝ := max |f_star| |U|
  refine Integrable.of_bound hf_meas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlow : -B ≤ f (Y ω) := by
    have h1 : -|f_star| ≤ f_star := neg_abs_le f_star
    have h2 : |f_star| ≤ B := le_max_left _ _
    linarith [hsmooth.f_star_le (Y ω)]
  have hupp : f (Y ω) ≤ B := by
    have hquad := smooth_quadratic_upper_bound hsmooth.hasGradientAt hsmooth.norm_grad_sub_le
      (Y ω) x₀
    have hinn : ⟪Y ω - x₀, grad_f x₀⟫_ℝ ≤ R * ‖grad_f x₀‖ :=
      (real_inner_le_norm (Y ω - x₀) (grad_f x₀)).trans
        (mul_le_mul_of_nonneg_right (hY_bound ω) (norm_nonneg _))
    have hsq : (L / 2) * ‖Y ω - x₀‖ ^ 2 ≤ (L / 2) * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hY_bound ω) 2)
        (div_nonneg hsmooth.L_nonneg zero_le_two)
    have hle_U : f (Y ω) ≤ U := by dsimp [U]; linarith
    exact hle_U.trans ((le_abs_self U).trans (le_max_right _ _))
  exact abs_le.mpr ⟨hlow, hupp⟩

namespace ClippedASGDRun

/-- Construct a homogeneous `ClippedASGDRun` directly from a sample-path family
`sched : Ω → AsyncSchedule E n τ_C` with deterministic initial point `x₀`, an $L$-smooth objective
`IsSmoothObjective f grad_f L f_star`, an arbitrary `ℱ t`-adapted worker-selection rule
`worker t`, and per-worker unbiased stochastic gradients `localRaw t i` with conditional
sub-Weibull noise `(θ, σ)`. The virtual-iterate perturbation bound, global conditional
unbiasedness, sampled sub-Weibull tail bound, and all moment integrability conditions are derived
automatically. -/
def ofAdaptedHomogeneousSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (L f_star θ σ η c : ℝ) (x₀ : E)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    ClippedASGDRun Ω E n τ_C := by
  have hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact stronglyMeasurable_worker_select
      ((hworker_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (hlocal_meas t)
  have hmeas_tilde := stronglyMeasurable_virtualSeq_of_sched ℱ sched hx₀_eq hη_eq hc_eq
    hc_pos.le hmeas_raw
  have hmeas_noise : ∀ t,
      Measurable (fun ω ↦ ‖(sched ω).rawGrad t - grad_f ((sched ω).x t)‖) := fun t ↦
    (((hmeas_raw t).mono (ℱ.le (t + 1))).sub
      ((hsmooth.continuous_grad.comp_stronglyMeasurable (hmeas_x t)).mono (ℱ.le t))).norm.measurable
  have horacle := fun t ↦ condExp_rawGrad_of_adapted_homogeneous (ℱ t) (ℱ.le t)
    (hworker_meas t) (hlocal_int t) (hunbiased t)
  have hint_raw : ∀ t, Integrable (fun ω ↦ (sched ω).rawGrad t) μ := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).1
  have hcond_raw : ∀ t,
      μ[(fun ω ↦ (sched ω).rawGrad t) | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).2
  have hcond_sw : ∀ t, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_f ((sched ω).x t)‖) μ θ σ := fun t ↦ by
    rw [show (fun ω ↦ ‖(sched ω).rawGrad t - grad_f ((sched ω).x t)‖) =
        fun ω ↦ ‖localRaw t ((sched ω).worker t) ω - grad_f ((sched ω).x t)‖ from
      funext fun ω ↦ by rw [hraw_eq t ω]]
    exact isCondSubWeibull_of_adapted_worker (ℱ t) (ℱ.le t) (grad_fi := fun _ ↦ grad_f)
      (hworker_meas t) (hsw t)
  have hint_x := fun t ↦ integrable_grad_and_sq_of_bound (μ := μ) hsmooth
    ((hmeas_x t).mono (ℱ.le t))
    (fun ω ↦ norm_sched_x_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  have hint_ft := fun t ↦ integrable_obj_of_bound (μ := μ) hsmooth
    ((hmeas_tilde t).mono (ℱ.le t))
    (fun ω ↦ norm_virtualSeq_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  exact
    { μ := μ, ℱ := ℱ, f := f, grad_f := grad_f, grad_fi := fun _ ↦ grad_f
      L := L, f_star := f_star, θ := θ, σ := σ, ζ := 0, η := η, c := c
      x := fun t ω ↦ (sched ω).x t
      x_tilde := fun t ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t
      worker := fun t ω ↦ (sched ω).worker t
      rawGrad := fun t ω ↦ (sched ω).rawGrad t
      g := fun t ω ↦ (sched ω).g t
      smooth := hsmooth, het := isBoundedHeterogeneity_homogeneous grad_f
      η_pos := hη_pos, c_pos := hc_pos, τ_C_pos := hτ_C_pos
      stronglyMeasurable_x := hmeas_x, stronglyMeasurable_x_tilde := hmeas_tilde
      stronglyMeasurable_rawGrad := hmeas_raw, measurable_noiseNorm := hmeas_noise
      integrable_rawGrad := hint_raw, integrable_grad_x := fun t ↦ (hint_x t).1
      integrable_norm_grad_x_sq := fun t ↦ (hint_x t).2, integrable_f_x_tilde := hint_ft
      g_eq_clip := fun t ω ↦ by rw [(sched ω).g_eq_clip t, hc_eq ω]
      x_tilde_zero := fun ω ↦ by simp [virtualSeq_zero, (sched ω).x_zero]
      x_tilde_succ := fun t ω ↦ by simp [virtualSeq_succ, hη_eq ω]
      norm_x_tilde_sub_x_le := fun t ω ↦ by
        simpa only [hη_eq ω, hc_eq ω] using (sched ω).norm_virtualSeq_sub_le t
      condExp_rawGrad := hcond_raw, condSubWeibull_noise := hcond_sw }

/-- Every run built by `ofAdaptedHomogeneousSchedule` satisfies `IsHomogeneous`. -/
theorem isHomogeneous_ofAdaptedHomogeneousSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (grad_f : E → E) (L f_star θ σ η c : ℝ) (x₀ : E)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    (ofAdaptedHomogeneousSchedule μ ℱ f grad_f L f_star θ σ η c x₀ sched localRaw
      hx₀_eq hη_eq hc_eq hraw_eq hsmooth hη_pos hc_pos hτ_C_pos hmeas_x hworker_meas
      hlocal_meas hlocal_int hunbiased hsw).IsHomogeneous := by
  rw [ClippedASGDRun.isHomogeneous_iff]; exact ⟨rfl, fun _ ↦ rfl⟩

/-- Construct a heterogeneous `ClippedASGDRun` directly from a sample-path family
`sched : Ω → AsyncSchedule E n τ_C` with deterministic initial point `x₀`, an $L$-smooth global
objective `IsSmoothObjective f grad_f L f_star`, bounded first-order worker heterogeneity
`IsBoundedHeterogeneity grad_f grad_fi ζ`, independent uniform worker sampling `worker t` relative
to step-data σ-algebras `mData t` (`ℱ t ≤ mData t ≤ ℱ (t + 1)`), and per-worker unbiased
stochastic gradients `localRaw t i` with conditional sub-Weibull noise `(θ, σ)`. -/
def ofUniformHeterogeneousSchedule
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ t, ℱ t ≤ mData t) (hmData : ∀ t, mData t ≤ ℱ (t + 1))
    (f : E → ℝ) (grad_f : E → E) (grad_fi : Fin n → E → E)
    (L f_star θ σ ζ η c : ℝ) (x₀ : E)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hη_eq : ∀ ω, (sched ω).η = η) (hc_eq : ∀ ω, (sched ω).c = c)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hη_pos : 0 < η) (hc_pos : 0 < c) (hτ_C_pos : 1 ≤ τ_C)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (sched ω).worker t))
    (hindep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ (sched ω).worker t) inferInstance) (mData t) μ)
    (hunif : ∀ t (i : Fin n), μ.real {ω | (sched ω).worker t = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ t i, StronglyMeasurable[mData t] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_fi i ((sched ω).x t)‖) μ θ σ) :
    ClippedASGDRun Ω E n τ_C := by
  have hmeas_raw : ∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (sched ω).rawGrad t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact stronglyMeasurable_worker_select (hworker_meas t) fun i ↦
      (hlocal_meas t i).mono (hmData t)
  have hmeas_tilde := stronglyMeasurable_virtualSeq_of_sched ℱ sched hx₀_eq hη_eq hc_eq
    hc_pos.le hmeas_raw
  have hnoise_mData : ∀ t i,
      StronglyMeasurable[mData t]
        (fun ω ↦ localRaw t i ω - grad_fi i ((sched ω).x t)) := fun t i ↦
    (hlocal_meas t i).sub
      (((hcont_fi i).comp_stronglyMeasurable (hmeas_x t)).mono (hmG t))
  have hmeas_noise : ∀ t, Measurable
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) := fun t ↦ by
    have hvec : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ (sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)) := by
      rw [show (fun ω ↦ (sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)) =
          fun ω ↦ localRaw t ((sched ω).worker t) ω -
            grad_fi ((sched ω).worker t) ((sched ω).x t) from
        funext fun ω ↦ by rw [hraw_eq t ω]]
      exact stronglyMeasurable_worker_select (hworker_meas t) fun i ↦
        (hnoise_mData t i).mono (hmData t)
    exact (hvec.mono (ℱ.le (t + 1))).norm.measurable
  have hworker_mΩ : ∀ t, Measurable (fun ω ↦ (sched ω).worker t) := fun t ↦
    (hworker_meas t).mono (ℱ.le (t + 1)) le_rfl
  have horacle := fun t ↦ condExp_rawGrad_of_indep_uniform_worker (ℱ t) (mData t)
    (hmG t) ((hmData t).trans (ℱ.le (t + 1))) hn hhet (hworker_mΩ t) (hindep t) (hunif t)
    (hlocal_meas t) (hlocal_int t) (hunbiased t)
  have hint_raw : ∀ t, Integrable (fun ω ↦ (sched ω).rawGrad t) μ := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).1
  have hcond_raw : ∀ t,
      μ[(fun ω ↦ (sched ω).rawGrad t) | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t) := fun t ↦ by
    rw [show (fun ω ↦ (sched ω).rawGrad t) = fun ω ↦ localRaw t ((sched ω).worker t) ω from
      funext (hraw_eq t)]
    exact (horacle t).2
  have hcond_sw : ∀ t, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) μ θ σ :=
    fun t ↦ by
      rw [show (fun ω ↦ ‖(sched ω).rawGrad t - grad_fi ((sched ω).worker t) ((sched ω).x t)‖) =
          fun ω ↦ ‖localRaw t ((sched ω).worker t) ω -
            grad_fi ((sched ω).worker t) ((sched ω).x t)‖ from
        funext fun ω ↦ by rw [hraw_eq t ω]]
      exact isCondSubWeibull_of_indep_uniform_worker (ℱ t) (mData t)
        (hmG t) ((hmData t).trans (ℱ.le (t + 1))) hn (hworker_mΩ t) (hindep t) (hunif t)
        (fun i ↦ (hnoise_mData t i).norm.measurable) (hsw t)
  have hint_x := fun t ↦ integrable_grad_and_sq_of_bound (μ := μ) hsmooth
    ((hmeas_x t).mono (ℱ.le t))
    (fun ω ↦ norm_sched_x_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  have hint_ft := fun t ↦ integrable_obj_of_bound (μ := μ) hsmooth
    ((hmeas_tilde t).mono (ℱ.le t))
    (fun ω ↦ norm_virtualSeq_sub_x₀_le (sched ω) (hx₀_eq ω) (hη_eq ω) (hc_eq ω) hη_pos.le t)
  exact
    { μ := μ, ℱ := ℱ, f := f, grad_f := grad_f, grad_fi := grad_fi
      L := L, f_star := f_star, θ := θ, σ := σ, ζ := ζ, η := η, c := c
      x := fun t ω ↦ (sched ω).x t
      x_tilde := fun t ω ↦ virtualSeq (sched ω).x₀ (sched ω).η (sched ω).g t
      worker := fun t ω ↦ (sched ω).worker t
      rawGrad := fun t ω ↦ (sched ω).rawGrad t
      g := fun t ω ↦ (sched ω).g t
      smooth := hsmooth, het := hhet, η_pos := hη_pos, c_pos := hc_pos, τ_C_pos := hτ_C_pos
      stronglyMeasurable_x := hmeas_x, stronglyMeasurable_x_tilde := hmeas_tilde
      stronglyMeasurable_rawGrad := hmeas_raw, measurable_noiseNorm := hmeas_noise
      integrable_rawGrad := hint_raw, integrable_grad_x := fun t ↦ (hint_x t).1
      integrable_norm_grad_x_sq := fun t ↦ (hint_x t).2, integrable_f_x_tilde := hint_ft
      g_eq_clip := fun t ω ↦ by rw [(sched ω).g_eq_clip t, hc_eq ω]
      x_tilde_zero := fun ω ↦ by simp [virtualSeq_zero, (sched ω).x_zero]
      x_tilde_succ := fun t ω ↦ by simp [virtualSeq_succ, hη_eq ω]
      norm_x_tilde_sub_x_le := fun t ω ↦ by
        simpa only [hη_eq ω, hc_eq ω] using (sched ω).norm_virtualSeq_sub_le t
      condExp_rawGrad := hcond_raw, condSubWeibull_noise := hcond_sw }

end ClippedASGDRun

/-! ### Section 2: Direct End-to-End Convergence for Homogeneous & Heterogeneous Algorithms -/

/-- **End-to-end convergence in expectation for homogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, per-worker unbiased stochastic
gradients with conditional sub-Weibull noise `(θ, σ)`, and an arbitrary adapted worker-selection
schedule `sched : Ω → AsyncSchedule E n τ_C` initialized at `x₀` with `f x₀ - f_star ≤ Δ`, the
delay-independent schedule `(c, η, T)` achieves
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \le \epsilon$ within the homogeneous
$\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_homogeneous_expectation_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = expectationClipRadius θ σ 0 ε)
    (hη_eq : ∀ ω, (sched ω).η =
      expectationStepSize θ σ 0 L (expectationClipRadius θ σ 0 ε) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    let L_log := expectationLogFactor θ σ 0 ε
    let c := expectationClipRadius θ σ 0 ε
    let η := expectationStepSize θ σ 0 L c ε τ_C
    let T := expectationHorizon Δ η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        ((σ ^ 2 * L_log ^ (2 * θ) * L * Δ) / ε ^ 4 +
          (σ * L_log ^ θ * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((sched ω).x t)‖ ∂μ ≤ ε := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := expectation_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ le_rfl hsmooth.L_pos hΔ_nn hτ_C hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := expectationClipRadius θ σ 0 ε
  let η := expectationStepSize θ σ 0 L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofAdaptedHomogeneousSchedule μ ℱ f grad_f L f_star θ σ η c x₀
    sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth hη_pos hc_pos hτ_C
    hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hhom : run.IsHomogeneous := ClippedASGDRun.isHomogeneous_ofAdaptedHomogeneousSchedule
    μ ℱ f grad_f L f_star θ σ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth
    hη_pos hc_pos hτ_C hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.f_star ≤ Δ := by
    change (∫ ω, f ((sched ω).x 0) ∂μ) - f_star ≤ Δ
    have hx0 : (fun ω ↦ f ((sched ω).x 0)) = fun _ ↦ f x₀ :=
      funext fun ω ↦ congrArg f ((sched ω).x_zero.trans (hx₀_eq ω))
    rw [hx0, integral_const, probReal_univ, one_smul]
    exact hΔ
  exact expectation_convergence_homogeneous run hhom hΔ_nn hε hΔ_run rfl rfl

/-- **End-to-end high-probability convergence for homogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, per-worker unbiased stochastic
gradients with conditional sub-Weibull noise `(θ, σ)`, and an arbitrary adapted worker-selection
schedule `sched : Ω → AsyncSchedule E n τ_C` initialized at `x₀` with `f x₀ - f_star ≤ Δ`, the
delay-independent schedule `(c, η, T)` achieves
$\mathbb{P}(\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla f(x_t)\| \le \epsilon) \ge 1 - \delta$ within the
homogeneous $\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_homogeneous_high_prob_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : E → ℝ} {grad_f : E → E} {L f_star θ σ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = highProbClipRadius θ σ 0 L Δ ε δ τ_C)
    (hη_eq : ∀ ω, (sched ω).η =
      highProbStepSize L (highProbClipRadius θ σ 0 L Δ ε δ τ_C) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ t] (fun ω ↦ (sched ω).worker t))
    (hlocal_meas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_f ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_f ((sched ω).x t)‖) μ θ σ) :
    let T := highProbHorizon θ σ 0 L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ 0 L Δ ε δ τ_C
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((sched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        ((σ ^ 2 * L_eff ^ (2 * θ) * L * Δ) / ε ^ 4 +
          (σ * L_eff ^ θ * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          (σ ^ 2 * L_eff ^ (2 * θ) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := high_prob_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ le_rfl hsmooth.L_pos hΔ_nn hτ_C hε hδ
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := highProbClipRadius θ σ 0 L Δ ε δ τ_C
  let η := highProbStepSize L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofAdaptedHomogeneousSchedule μ ℱ f grad_f L f_star θ σ η c x₀
    sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth hη_pos hc_pos hτ_C
    hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hhom : run.IsHomogeneous := ClippedASGDRun.isHomogeneous_ofAdaptedHomogeneousSchedule
    μ ℱ f grad_f L f_star θ σ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq hsmooth
    hη_pos hc_pos hτ_C hmeas_x hworker_meas hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : ∀ ω, run.f (run.x 0 ω) - run.f_star ≤ Δ := fun ω ↦ by
    change f ((sched ω).x 0) - f_star ≤ Δ
    rw [(sched ω).x_zero, hx₀_eq ω]; exact hΔ
  exact high_prob_convergence_homogeneous run hhom hε hδ hΔ_run rfl rfl

/-- **End-to-end convergence in expectation for heterogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, bounded first-order worker
heterogeneity `IsBoundedHeterogeneity grad_f grad_fi ζ`, independent uniform worker sampling, and
per-worker unbiased stochastic gradients with conditional sub-Weibull noise `(θ, σ)`, the
delay-independent schedule `(c, η, T)` achieves
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \le \epsilon$ within the heterogeneous
$\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_heterogeneous_expectation_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ t, ℱ t ≤ mData t) (hmData : ∀ t, mData t ≤ ℱ (t + 1))
    {f : E → ℝ} {grad_f : E → E} {grad_fi : Fin n → E → E}
    {L f_star θ σ ζ Δ ε : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = expectationClipRadius θ σ ζ ε)
    (hη_eq : ∀ ω, (sched ω).η =
      expectationStepSize θ σ ζ L (expectationClipRadius θ σ ζ ε) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (sched ω).worker t))
    (hindep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ (sched ω).worker t) inferInstance) (mData t) μ)
    (hunif : ∀ t (i : Fin n), μ.real {ω | (sched ω).worker t = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ t i, StronglyMeasurable[mData t] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_fi i ((sched ω).x t)‖) μ θ σ) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ L c ε τ_C
    let T := expectationHorizon Δ η ε
    0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖grad_f ((sched ω).x t)‖ ∂μ ≤ ε := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := expectation_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ hhet.zeta_nonneg hsmooth.L_pos hΔ_nn hτ_C hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := expectationClipRadius θ σ ζ ε
  let η := expectationStepSize θ σ ζ L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofUniformHeterogeneousSchedule hn μ ℱ mData hmG hmData
    f grad_f grad_fi L f_star θ σ ζ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq
    hsmooth hhet hcont_fi hη_pos hc_pos hτ_C hmeas_x hworker_meas hindep hunif
    hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.f_star ≤ Δ := by
    change (∫ ω, f ((sched ω).x 0) ∂μ) - f_star ≤ Δ
    have hx0 : (fun ω ↦ f ((sched ω).x 0)) = fun _ ↦ f x₀ :=
      funext fun ω ↦ congrArg f ((sched ω).x_zero.trans (hx₀_eq ω))
    rw [hx0, integral_const, probReal_univ, one_smul]
    exact hΔ
  exact expectation_convergence_heterogeneous run hΔ_nn hε hΔ_run rfl rfl

/-- **End-to-end high-probability convergence for heterogeneous Clipped ASGD**:
starting directly from `IsSmoothObjective f grad_f L f_star`, bounded first-order worker
heterogeneity `IsBoundedHeterogeneity grad_f grad_fi ζ`, independent uniform worker sampling, and
per-worker unbiased stochastic gradients with conditional sub-Weibull noise `(θ, σ)`, the
delay-independent schedule `(c, η, T)` achieves
$\mathbb{P}(\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla f(x_t)\| \le \epsilon) \ge 1 - \delta$ within the
heterogeneous $\widetilde{O}$ oracle complexity bound. -/
theorem algorithm_heterogeneous_high_prob_convergence
    {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n τ_C : ℕ} (hn : 1 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (mData : ℕ → MeasurableSpace Ω)
    (hmG : ∀ t, ℱ t ≤ mData t) (hmData : ∀ t, mData t ≤ ℱ (t + 1))
    {f : E → ℝ} {grad_f : E → E} {grad_fi : Fin n → E → E}
    {L f_star θ σ ζ Δ ε δ : ℝ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hhet : IsBoundedHeterogeneity grad_f grad_fi ζ)
    (hcont_fi : ∀ i : Fin n, Continuous (grad_fi i))
    (hθ : 0 < θ) (hσ : 0 < σ) (hτ_C : 1 ≤ τ_C)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hΔ : f x₀ - f_star ≤ Δ)
    (sched : Ω → AsyncSchedule E n τ_C) (localRaw : ℕ → Fin n → Ω → E)
    (hx₀_eq : ∀ ω, (sched ω).x₀ = x₀)
    (hc_eq : ∀ ω, (sched ω).c = highProbClipRadius θ σ ζ L Δ ε δ τ_C)
    (hη_eq : ∀ ω, (sched ω).η =
      highProbStepSize L (highProbClipRadius θ σ ζ L Δ ε δ τ_C) ε τ_C)
    (hraw_eq : ∀ t ω, (sched ω).rawGrad t = localRaw t ((sched ω).worker t) ω)
    (hmeas_x : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (sched ω).x t))
    (hworker_meas : ∀ t, Measurable[ℱ (t + 1)] (fun ω ↦ (sched ω).worker t))
    (hindep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ (sched ω).worker t) inferInstance) (mData t) μ)
    (hunif : ∀ t (i : Fin n), μ.real {ω | (sched ω).worker t = i} = 1 / (n : ℝ))
    (hlocal_meas : ∀ t i, StronglyMeasurable[mData t] (localRaw t i))
    (hlocal_int : ∀ t i, Integrable (localRaw t i) μ)
    (hunbiased : ∀ t i, μ[localRaw t i | ℱ t] =ᵐ[μ] fun ω ↦ grad_fi i ((sched ω).x t))
    (hsw : ∀ t i, IsCondSubWeibull (ℱ t)
      (fun ω ↦ ‖localRaw t i ω - grad_fi i ((sched ω).x t)‖) μ θ σ) :
    let T := highProbHorizon θ σ ζ L Δ ε δ τ_C
    let L_eff := highProbEffectiveLog θ σ ζ L Δ ε δ τ_C
    0 < T ∧
      1 - δ ≤ μ.real {ω |
        (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f ((sched ω).x t)‖) ≤ ε} ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * L * Δ) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * (τ_C : ℝ) * L * Δ) / ε ^ 3 +
          ((τ_C : ℝ) * L * Δ) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) := by
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hsmooth.f_star_le x₀)).trans hΔ
  have hmain := high_prob_convergence_clipped_asgd (Ω := Ω) (E := E) (n := n) (τ_C := τ_C)
    hθ hσ hhet.zeta_nonneg hsmooth.L_pos hΔ_nn hτ_C hε hδ
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, _, _, _, _⟩
  let c := highProbClipRadius θ σ ζ L Δ ε δ τ_C
  let η := highProbStepSize L c ε τ_C
  have hc_pos : 0 < c := hε.1.trans_le hcε
  let run := ClippedASGDRun.ofUniformHeterogeneousSchedule hn μ ℱ mData hmG hmData
    f grad_f grad_fi L f_star θ σ ζ η c x₀ sched localRaw hx₀_eq hη_eq hc_eq hraw_eq
    hsmooth hhet hcont_fi hη_pos hc_pos hτ_C hmeas_x hworker_meas hindep hunif
    hlocal_meas hlocal_int hunbiased hsw
  have hΔ_run : ∀ ω, run.f (run.x 0 ω) - run.f_star ≤ Δ := fun ω ↦ by
    change f ((sched ω).x 0) - f_star ≤ Δ
    rw [(sched ω).x_zero, hx₀_eq ω]; exact hΔ
  exact high_prob_convergence_heterogeneous run hε hδ hΔ_run rfl rfl

/-! ### Section 3: Stationarity Transfer for `InitialPoolSchedule` Warm-Up Embeddings -/

namespace InitialPoolSchedule

/-- For any `InitialPoolSchedule`, the sum of gradient norms along `sched.x 0, ..., sched.x (T - 1)`
is bounded by the sum along the first `(τ_C - 1) + T` iterates of its warm-up embedding
`sched.toAsyncSchedule`. -/
theorem sum_norm_grad_le_toAsyncSchedule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C) (hτ : 1 ≤ τ_C)
    (grad_f : E → E) (rawGrad₀ : Fin n → E)
    (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1))) (T : ℕ) :
    (∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖) ≤
      ∑ s ∈ Finset.range (τ_C - 1 + T),
        ‖grad_f ((sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s)‖ := by
  let emb := sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip
  rw [Finset.sum_range_add]
  have htail :
      (∑ t ∈ Finset.range T, ‖grad_f (emb.x (τ_C - 1 + t))‖) =
        ∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖ :=
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp [emb]; rw [sched.toAsyncSchedule_x_add hτ rawGrad₀ hclip₀ worker rawGrad hclip t]
  rw [htail]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- When the horizon satisfies `1 ≤ T` and `τ_C - 1 ≤ T`, the average gradient norm over `T`
iterations of an `InitialPoolSchedule` is at most twice the average gradient norm over
`(τ_C - 1) + T` iterations of `sched.toAsyncSchedule`. -/
theorem avg_norm_grad_le_two_mul_toAsyncSchedule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n τ_C : ℕ} (sched : InitialPoolSchedule E n τ_C) (hτ : 1 ≤ τ_C)
    (grad_f : E → E) (rawGrad₀ : Fin n → E)
    (hclip₀ : ∀ i ∈ sched.C₀, sched.g₀ i = clip sched.c (rawGrad₀ i))
    (worker : ℕ → Fin n) (rawGrad : ℕ → E)
    (hclip : ∀ t, sched.g (t + 1) = clip sched.c (rawGrad (t + 1)))
    {T : ℕ} (hT : 1 ≤ T) (hτT : τ_C - 1 ≤ T) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖) ≤
      2 * ((1 / ((τ_C - 1 + T : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (τ_C - 1 + T),
          ‖grad_f ((sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s)‖) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have htot_pos : (0 : ℝ) < ((τ_C - 1 + T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot_le : ((τ_C - 1 + T : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
    have : τ_C - 1 + T ≤ 2 * T := by omega
    exact_mod_cast this
  have hinv_le : 1 / (T : ℝ) ≤ 2 * (1 / ((τ_C - 1 + T : ℕ) : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ hT_pos htot_pos]; linarith
  let S_emb := ∑ s ∈ Finset.range (τ_C - 1 + T),
    ‖grad_f ((sched.toAsyncSchedule hτ rawGrad₀ hclip₀ worker rawGrad hclip).x s)‖
  have hS_nn : 0 ≤ S_emb := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum := sched.sum_norm_grad_le_toAsyncSchedule hτ grad_f rawGrad₀ hclip₀ worker rawGrad
    hclip T
  calc (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f (sched.x t)‖)
      ≤ (1 / (T : ℝ)) * S_emb := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 * (1 / ((τ_C - 1 + T : ℕ) : ℝ))) * S_emb := mul_le_mul_of_nonneg_right hinv_le hS_nn
    _ = 2 * ((1 / ((τ_C - 1 + T : ℕ) : ℝ)) * S_emb) := mul_assoc _ _ _

end InitialPoolSchedule

/-! ### Section 4: Uniform-in-Delay Convergence on the Heavy-Tailed Straggler Realization -/

/-- **Uniform-in-delay expectation convergence on `stragglerClippedASGDRun`**:
for any heavy-tailed sub-Weibull parameters `θ, σ > 0`, worker heterogeneity `ζ ≥ 0` (covering both
homogeneous `ζ = 0` and strictly heterogeneous `ζ > 0` regimes), and target accuracy
`ε ∈ (0, 1)`, one single delay-free choice of `(c, η, T)` guarantees
$\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_t)\|] \le \epsilon$ simultaneously for **every**
straggler delay $D \in \mathbb{N}$ on the non-degenerate product-measure realization
`stragglerClippedASGDRun D`. -/
theorem straggler_expectation_convergence_uniform_in_delay
    {θ σ ζ ε : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let L_log := expectationLogFactor θ σ ζ ε
    let c := expectationClipRadius θ σ ζ ε
    let η := expectationStepSize θ σ ζ 1 c ε 2
    let T := expectationHorizon (1 / 2) η ε
    0 < c ∧ 0 < η ∧ 0 < T ∧
      (T : ℝ) ≤ 2 + expectationComplexityConst θ *
        (((σ ^ 2 * L_log ^ (2 * θ) + ζ ^ 2) * 1 * (1 / 2)) / ε ^ 4 +
          ((σ * L_log ^ θ + ζ) * 2 * 1 * (1 / 2)) / ε ^ 3 +
          (2 * 1 * (1 / 2)) / ε ^ 2) ∧
      ∀ (D : ℕ) (hc : 0 < c) (hη : 0 < η),
        let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
        (∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.f_star = 1 / 2) ∧
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖run.grad_f (run.x t ω)‖ ∂run.μ ≤ ε := by
  have hmain := expectation_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, hT_pos, htildeO, _, hconv⟩
  have hc_pos : 0 < expectationClipRadius θ σ ζ ε := hε.1.trans_le hcε
  refine ⟨hc_pos, hη_pos, hT_pos, by simpa using htildeO, fun D hc hη ↦ ?_⟩
  let run := stragglerClippedASGDRun D θ σ ζ
    (expectationStepSize θ σ ζ 1 (expectationClipRadius θ σ ζ ε) ε 2)
    (expectationClipRadius θ σ ζ ε) hθ hσ hζ hη hc
  have hinit : ∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.f_star = 1 / 2 :=
    stragglerClippedASGDRun_initial_nondegenerate D θ σ ζ _ _ hθ hσ hζ hη hc
  have hΔ : (∫ ω, run.f (run.x 0 ω) ∂run.μ) - run.f_star ≤ 1 / 2 := by
    have hf0 : ∀ ω, run.f (run.x 0 ω) = 1 / 2 := fun ω ↦ by
      have h := (hinit ω).2; simp only [run, stragglerClippedASGDRun_f_star, sub_zero] at h; exact h
    simp_rw [hf0]
    simp [run]
  exact ⟨hinit, hconv run (by simp [run]) (by simp [run]) (by simp [run]) (by simp [run])
    (by simp [run]) (by simp [run]) hΔ⟩

/-- **Uniform-in-delay high-probability convergence on `stragglerClippedASGDRun`**:
for any heavy-tailed sub-Weibull parameters `θ, σ > 0`, worker heterogeneity `ζ ≥ 0`, target
accuracy `ε ∈ (0, 1)`, and failure probability `δ ∈ (0, 1)`, one single delay-free choice of
`(c, η, T)` guarantees
$\mathbb{P}(\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla f(x_t)\| \le \epsilon) \ge 1 - \delta$
simultaneously for **every** straggler delay $D \in \mathbb{N}$ on `stragglerClippedASGDRun D`. -/
theorem straggler_high_prob_convergence_uniform_in_delay
    {θ σ ζ ε δ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hζ : 0 ≤ ζ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let c := highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2
    let η := highProbStepSize 1 c ε 2
    let T := highProbHorizon θ σ ζ 1 (1 / 2) ε δ 2
    let L_eff := highProbEffectiveLog θ σ ζ 1 (1 / 2) ε δ 2
    0 < c ∧ 0 < η ∧ 0 < T ∧
      (T : ℝ) ≤ 2 + highProbComplexityConst *
        (((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * 1 * (1 / 2)) / ε ^ 4 +
          ((σ * L_eff ^ θ + ζ) * 2 * 1 * (1 / 2)) / ε ^ 3 +
          (2 * 1 * (1 / 2)) / ε ^ 2 +
          ((σ ^ 2 * L_eff ^ (2 * θ) + ζ ^ 2) * Real.log (2 / δ)) / ε ^ 2 +
          Real.log (2 / δ)) ∧
      ∀ (D : ℕ) (hc : 0 < c) (hη : 0 < η),
        let run := stragglerClippedASGDRun D θ σ ζ η c hθ hσ hζ hη hc
        (∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.f_star = 1 / 2) ∧
          1 - δ ≤ run.μ.real {ω |
            (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖run.grad_f (run.x t ω)‖) ≤ ε} := by
  have hmain := high_prob_convergence_clipped_asgd
    (Ω := StragglerSampleSpace) (E := EuclideanVec 2) (n := 2) (τ_C := 2)
    hθ hσ hζ zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : 1 ≤ 2) hε hδ
  dsimp only at hmain ⊢
  rcases hmain with ⟨hcε, _, _, hη_pos, _, hT_pos, _, htildeO, hconv⟩
  have hc_pos : 0 < highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2 := hε.1.trans_le hcε
  refine ⟨hc_pos, hη_pos, hT_pos, by simpa using htildeO, fun D hc hη ↦ ?_⟩
  let run := stragglerClippedASGDRun D θ σ ζ
    (highProbStepSize 1 (highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2) ε 2)
    (highProbClipRadius θ σ ζ 1 (1 / 2) ε δ 2) hθ hσ hζ hη hc
  have hinit : ∀ ω, run.x 0 ω ≠ 0 ∧ run.f (run.x 0 ω) - run.f_star = 1 / 2 :=
    stragglerClippedASGDRun_initial_nondegenerate D θ σ ζ _ _ hθ hσ hζ hη hc
  exact ⟨hinit, hconv run (by simp [run]) (by simp [run]) (by simp [run]) (by simp [run])
    (by simp [run]) (by simp [run]) (fun ω ↦ (hinit ω).2.le)⟩

end Papers.arxiv_2606_13287

end
