module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_08794.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Auxiliary Results on Conditioned Markov Chains

Establishes the Markov recursion, monotonicity, boundary limits, and finite-dimensional path
integral formulas for the persistence probabilities of the MA(1) process with asymmetric Laplace
innovations, together with the conditioned Markov chain preliminaries for long-time positivity
conditioning: uniform upper bounds, the right eigenfunction equation, and convergence to the
Doob $h$-transform Markov chain.

## Main declarations

- `persistenceProb_eq_integral_started`, `persistenceProbStarted_succ`,
  `persistenceProbStarted_one`, `persistenceProbStarted_mono_of_theta_neg`,
  `persistenceProbStarted_antitone_of_theta_pos`,
  `tendsto_persistenceProbStarted_atTop_of_neg`,
  `tendsto_persistenceProbStarted_atBot_of_pos`,
  `persistenceProbStarted_pos_of_asymptotic`, `pathPrevState`, `pathLastState`,
  `ma1ChainLawStarted_survivalEvent_inter_pi`: Markov recursion, monotonicity, limits, positivity,
  and finite-dimensional path integrals.
- `persistenceProbStarted_le_persistenceProb_pred`: uniform upper bound on started persistence
  probabilities.
- `le_of_persistence_asymptotics`, `exists_bound_of_persistence_asymptotics`,
  `isRightEigenfunction_of_persistence_asymptotics`: boundedness and the right eigenfunction
  equation from persistence asymptotics.
- `isMarkovKernel_reducedLimKernelOn_of_rightEigenfunction`,
  `isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics`,
  `hasLimitingCondChain_of_persistence_asymptotics`: Markov property of the reduced kernel and
  convergence of conditioned finite-dimensional distributions to the Doob $h$-transform chain.

## Source correspondence

Corresponds to Section 2.1 (`\label{estimate_Px}`, `\label{eigenfunction_lemma}`,
`\label{Kernel_lim_process}`) of `arXiv:2609.08794`.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Markov recursion, monotonicity, limits, and path integrals -/

/-- One-step Markov disintegration for the canonical homogeneous Markov chain started at `y`. -/
private lemma lintegral_markovChainLaw_dirac_shift {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (y : α)
    {f : (α × α) × (ℕ → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ((ω 0, ω 1), fun k ↦ ω (k + 1))
        ∂(markovChainLaw (Measure.dirac y) κ) =
      ∫⁻ x, (∫⁻ η, f ((y, x), η) ∂(markovChainLaw (Measure.dirac x) κ)) ∂(κ y) := by
  have hf' : Measurable fun η : ℕ → α ↦ f ((y, η 0), η) :=
    hf.comp ((measurable_const.prodMk (measurable_pi_apply 0)).prodMk measurable_id)
  have h0 : (fun ω : ℕ → α ↦ f ((ω 0, ω 1), fun k ↦ ω (k + 1))) =ᵐ[
      markovChainLaw (Measure.dirac y) κ]
      fun ω ↦ f ((y, shift α ω 0), shift α ω) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with ω hω
    have hsh : (fun k ↦ ω (k + 1)) = shift α ω := funext fun k ↦ (shift_apply ω k).symm
    rw [hω, hsh, shift_apply]
  rw [lintegral_congr_ae h0,
    ← lintegral_map (f := fun η : ℕ → α ↦ f ((y, η 0), η)) hf' measurable_shift]
  have hshift : (markovChainLaw (Measure.dirac y) κ).map (shift α) =
      markovChainLaw (κ y) κ := by
    have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac y) κ 1
    simpa [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] using h1
  rw [hshift, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (κ.markovChainKernel.aemeasurable) hf'.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.markovChainKernel_apply]
  refine lintegral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with η hη
  simp [hη]

private lemma integrable_persistenceProbStarted_mul_laplace {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ : ℝ) (n : ℕ) :
    Integrable (fun y ↦ persistenceProbStarted ξ θ y n * laplaceDensity ξ y) volume := by
  refine (integrable_laplaceDensity ξ).mono'
    ((measurable_persistenceProbStarted hξ0 hξ1 θ n).mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (persistenceProbStarted_nonneg ξ θ y n) (laplaceDensity_nonneg hξ0 hξ1 y))]
  exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0 hξ1 y)
    (persistenceProbStarted_le_one hξ0 hξ1 θ y n)

private lemma ofReal_persistenceProbStarted {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ y : ℝ) (n : ℕ) :
    ENNReal.ofReal (persistenceProbStarted ξ θ y n) =
      ma1ChainLawStarted ξ y (survivalEvent θ n) := by
  have := isProbabilityMeasure_ma1ChainLawStarted hξ0 hξ1 y
  rw [persistenceProbStarted_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Unconditional persistence probabilities are obtained by integrating the started persistence
probabilities against the asymmetric Laplace density. -/
lemma persistenceProb_eq_integral_started {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ : ℝ) (n : ℕ) :
    persistenceProb ξ θ n = ∫ y, persistenceProbStarted ξ θ y n * laplaceDensity ξ y := by
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  have hmeas : ma1ChainLaw ξ (survivalEvent θ n) =
      ENNReal.ofReal (∫ y, persistenceProbStarted ξ θ y n * laplaceDensity ξ y) := by
    rw [ma1ChainLaw_eq_markovChainLaw hξ0 hξ1, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply (measurableSet_survivalEvent θ n) (Kernel.aemeasurable _),
      lintegral_laplaceLaw ξ ((Kernel.measurable_coe _ (measurableSet_survivalEvent θ n))),
      ofReal_integral_eq_lintegral_ofReal
        (integrable_persistenceProbStarted_mul_laplace hξ0 hξ1 θ n)
        (ae_of_all _ fun y ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
          (laplaceDensity_nonneg hξ0 hξ1 y))]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.markovChainKernel_apply, ← ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y,
      ← ofReal_persistenceProbStarted hξ0 hξ1 θ y n,
      ← ENNReal.ofReal_mul (laplaceDensity_nonneg hξ0 hξ1 y), mul_comm]
  rw [persistenceProb_def, hmeas, ENNReal.toReal_ofReal]
  exact integral_nonneg fun y ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
    (laplaceDensity_nonneg hξ0 hξ1 y)

/-- One-step Markov recursion for started persistence probabilities. -/
lemma persistenceProbStarted_succ {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ y : ℝ) (n : ℕ) :
    persistenceProbStarted ξ θ y (n + 1) =
      ∫ x in Ioi (θ * y), persistenceProbStarted ξ θ x n * laplaceDensity ξ x := by
  classical
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  let κ : Kernel ℝ ℝ := Kernel.const ℝ (laplaceLaw ξ)
  let f : (ℝ × ℝ) × (ℕ → ℝ) → ℝ≥0∞ := fun p ↦
    if θ * p.1.1 < p.1.2 ∧ p.2 ∈ survivalEvent θ n then 1 else 0
  have hmeas_f : Measurable f := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (measurable_const.mul (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)).inter
      ((measurableSet_survivalEvent θ n).preimage measurable_snd)
  have hstep : ma1ChainLawStarted ξ y (survivalEvent θ (n + 1)) =
      ∫⁻ x in Ioi (θ * y),
        ENNReal.ofReal (persistenceProbStarted ξ θ x n * laplaceDensity ξ x) := by
    rw [ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y,
      ← lintegral_indicator_one (measurableSet_survivalEvent θ (n + 1))]
    have hind : (survivalEvent θ (n + 1)).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) =
        fun ω ↦ f ((ω 0, ω 1), fun k ↦ ω (k + 1)) := by
      ext ω
      rw [survivalEvent_succ, Set.indicator_apply]
      simp [f, Set.mem_inter_iff]
    rw [hind, lintegral_markovChainLaw_dirac_shift (κ := κ) y hmeas_f]
    have hinner : ∀ x : ℝ,
        ∫⁻ η, (if θ * y < x ∧ η ∈ survivalEvent θ n then (1 : ℝ≥0∞) else 0)
            ∂(markovChainLaw (Measure.dirac x) κ) =
          (Ioi (θ * y)).indicator
            (fun x ↦ ma1ChainLawStarted ξ x (survivalEvent θ n)) x := by
      intro x
      by_cases hx : θ * y < x
      · simp only [hx, true_and, Set.mem_Ioi, Set.indicator_of_mem]
        have h1 : (fun η : ℕ → ℝ ↦ if η ∈ survivalEvent θ n then (1 : ℝ≥0∞) else 0) =
            (survivalEvent θ n).indicator 1 := by
          ext η; simp [Set.indicator_apply]
        rw [h1, lintegral_indicator_one (measurableSet_survivalEvent θ n),
          ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 x]
      · simp [hx, Set.mem_Ioi]
    simp_rw [f, hinner]
    change ∫⁻ x, (Ioi (θ * y)).indicator
      (fun x ↦ ma1ChainLawStarted ξ x (survivalEvent θ n)) x ∂(laplaceLaw ξ) = _
    have hmeas_ind : Measurable
        ((Ioi (θ * y)).indicator (fun x ↦ ma1ChainLawStarted ξ x (survivalEvent θ n))) := by
      refine Measurable.indicator ?_ measurableSet_Ioi
      have h_eq : (fun x ↦ ma1ChainLawStarted ξ x (survivalEvent θ n)) =
          fun x ↦ ENNReal.ofReal (persistenceProbStarted ξ θ x n) := by
        ext x; exact (ofReal_persistenceProbStarted hξ0 hξ1 θ x n).symm
      rw [h_eq]
      exact (measurable_persistenceProbStarted hξ0 hξ1 θ n).ennreal_ofReal
    rw [lintegral_laplaceLaw ξ hmeas_ind, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Ioi (θ * y)
    · simp only [Set.indicator_of_mem hx, ← ofReal_persistenceProbStarted hξ0 hξ1 θ x n,
        ← ENNReal.ofReal_mul (laplaceDensity_nonneg hξ0 hξ1 x), mul_comm]
    · simp [Set.indicator_of_notMem hx]
  rw [persistenceProbStarted_def, hstep,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_persistenceProbStarted_mul_laplace hξ0 hξ1 θ n).integrableOn
      (ae_of_all _ fun x ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
        (laplaceDensity_nonneg hξ0 hξ1 x)),
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (laplaceDensity_nonneg hξ0 hξ1 x)

/-- One-step started persistence probability. -/
lemma persistenceProbStarted_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ y : ℝ) :
    persistenceProbStarted ξ θ y 1 = ∫ x in Ioi (θ * y), laplaceDensity ξ x := by
  rw [persistenceProbStarted_succ hξ0 hξ1 θ y 0]
  simp [persistenceProbStarted_zero hξ0 hξ1]

/-- For $\theta < 0$, the started persistence probability is monotone increasing in the initial
state $y$. -/
lemma persistenceProbStarted_mono_of_theta_neg {ξ θ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hθ : θ < 0) (n : ℕ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    persistenceProbStarted ξ θ y₁ n ≤ persistenceProbStarted ξ θ y₂ n := by
  cases n with
  | zero => simp [persistenceProbStarted_zero hξ0 hξ1]
  | succ k =>
    rw [persistenceProbStarted_succ hξ0 hξ1, persistenceProbStarted_succ hξ0 hξ1]
    refine setIntegral_mono_set
      (integrable_persistenceProbStarted_mul_laplace hξ0 hξ1 θ k).integrableOn
      (ae_of_all _ fun x ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
        (laplaceDensity_nonneg hξ0 hξ1 x))
      (Eventually.of_forall fun x hx ↦ ?_)
    exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left hy hθ.le) hx

/-- For $\theta \ge 0$, the started persistence probability is antitone in the initial
state $y$. -/
lemma persistenceProbStarted_antitone_of_theta_pos {ξ θ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hθ : 0 ≤ θ) (n : ℕ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    persistenceProbStarted ξ θ y₂ n ≤ persistenceProbStarted ξ θ y₁ n := by
  cases n with
  | zero => simp [persistenceProbStarted_zero hξ0 hξ1]
  | succ k =>
    rw [persistenceProbStarted_succ hξ0 hξ1, persistenceProbStarted_succ hξ0 hξ1]
    refine setIntegral_mono_set
      (integrable_persistenceProbStarted_mul_laplace hξ0 hξ1 θ k).integrableOn
      (ae_of_all _ fun x ↦ mul_nonneg (persistenceProbStarted_nonneg _ _ _ _)
        (laplaceDensity_nonneg hξ0 hξ1 x))
      (Eventually.of_forall fun x hx ↦ ?_)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy hθ) hx

/-- For $\theta < 0$, sending the starting point $y \to +\infty$ recovers the unconditional
persistence probability at the previous time step. -/
lemma tendsto_persistenceProbStarted_atTop_of_neg {ξ θ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hθ : θ < 0) (n : ℕ) :
    Tendsto (fun y ↦ persistenceProbStarted ξ θ y (n + 1)) atTop
      (𝓝 (persistenceProb ξ θ n)) := by
  let g : ℝ → ℝ := fun x ↦ persistenceProbStarted ξ θ x n * laplaceDensity ξ x
  have hg_int : Integrable g volume := integrable_persistenceProbStarted_mul_laplace hξ0 hξ1 θ n
  have hrew : (fun y ↦ persistenceProbStarted ξ θ y (n + 1)) =
      fun y ↦ ∫ x, (Ioi (θ * y)).indicator g x := by
    ext y
    rw [persistenceProbStarted_succ hξ0 hξ1 θ y n, integral_indicator measurableSet_Ioi]
  rw [hrew, persistenceProb_eq_integral_started hξ0 hξ1 θ n]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ laplaceDensity ξ x) ?_ ?_
    (integrable_laplaceDensity ξ) ?_
  · exact Eventually.of_forall fun y ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi
  · exact Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Ioi (θ * y)
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg
          (mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (laplaceDensity_nonneg hξ0 hξ1 x))]
        exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0 hξ1 x)
          (persistenceProbStarted_le_one hξ0 hξ1 θ x n)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact laplaceDensity_nonneg hξ0 hξ1 x
  · refine ae_of_all _ fun x ↦ ?_
    have hev : ∀ᶠ y in atTop, (Ioi (θ * y)).indicator g x = g x := by
      filter_upwards [eventually_gt_atTop (x / θ)] with y hy
      have hlt : θ * y < x := by
        have h1 := mul_lt_mul_of_neg_left hy hθ
        rwa [mul_div_cancel₀ _ hθ.ne] at h1
      exact Set.indicator_of_mem hlt g
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- For $\theta > 0$, sending the starting point $y \to -\infty$ recovers the unconditional
persistence probability at the previous time step. -/
lemma tendsto_persistenceProbStarted_atBot_of_pos {ξ θ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hθ : 0 < θ) (n : ℕ) :
    Tendsto (fun y ↦ persistenceProbStarted ξ θ y (n + 1)) atBot
      (𝓝 (persistenceProb ξ θ n)) := by
  let g : ℝ → ℝ := fun x ↦ persistenceProbStarted ξ θ x n * laplaceDensity ξ x
  have hg_int : Integrable g volume := integrable_persistenceProbStarted_mul_laplace hξ0 hξ1 θ n
  have hrew : (fun y ↦ persistenceProbStarted ξ θ y (n + 1)) =
      fun y ↦ ∫ x, (Ioi (θ * y)).indicator g x := by
    ext y
    rw [persistenceProbStarted_succ hξ0 hξ1 θ y n, integral_indicator measurableSet_Ioi]
  rw [hrew, persistenceProb_eq_integral_started hξ0 hξ1 θ n]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ laplaceDensity ξ x) ?_ ?_
    (integrable_laplaceDensity ξ) ?_
  · exact Eventually.of_forall fun y ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi
  · exact Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Ioi (θ * y)
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg
          (mul_nonneg (persistenceProbStarted_nonneg _ _ _ _) (laplaceDensity_nonneg hξ0 hξ1 x))]
        exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0 hξ1 x)
          (persistenceProbStarted_le_one hξ0 hξ1 θ x n)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact laplaceDensity_nonneg hξ0 hξ1 x
  · refine ae_of_all _ fun x ↦ ?_
    have hev : ∀ᶠ y in atBot, (Ioi (θ * y)).indicator g x = g x := by
      filter_upwards [eventually_lt_atBot (x / θ)] with y hy
      have hlt : θ * y < x := by
        have h1 := mul_lt_mul_of_pos_left hy hθ
        rwa [mul_div_cancel₀ _ hθ.ne'] at h1
      exact Set.indicator_of_mem hlt g
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Positive persistence asymptotics imply that the survival event eventually has strictly positive
probability. -/
lemma persistenceProbStarted_pos_of_asymptotic {ξ θ x lam c : ℝ} {h : ℝ → ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hhx : 0 < h x)
    (h1 : Tendsto (fun n ↦ persistenceProbStarted ξ θ x n / (c * lam ^ (n + 1))) atTop
      (𝓝 (h x))) :
    ∀ᶠ n in atTop,
      0 < persistenceProbStarted ξ θ x n ∧
        ma1ChainLawStarted ξ x (survivalEvent θ n) ≠ 0 := by
  filter_upwards [h1.eventually (lt_mem_nhds hhx)] with n hn
  have hden : 0 < c * lam ^ (n + 1) := mul_pos hc (pow_pos hlam _)
  have hpos : 0 < persistenceProbStarted ξ θ x n := by
    have := mul_pos hn hden
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  refine ⟨hpos, fun hzero ↦ ?_⟩
  rw [persistenceProbStarted_def, hzero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Previous state before coordinate `k` in a finite trajectory `x : Fin m → ℝ` started at `y`. -/
def pathPrevState (y : ℝ) {m : ℕ} (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  if k.1 = 0 then y else x ⟨k.1 - 1, by omega⟩

lemma pathPrevState_def (y : ℝ) {m : ℕ} (x : Fin m → ℝ) (k : Fin m) :
    pathPrevState y x k = if k.1 = 0 then y else x ⟨k.1 - 1, by omega⟩ := by
  unfold pathPrevState; rfl

/-- Terminal state of a finite trajectory `x : Fin m → ℝ` started at `y` (equal to `y` when
`m = 0`). -/
def pathLastState (y : ℝ) {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  if hm : m = 0 then y else x ⟨m - 1, by omega⟩

lemma pathLastState_def (y : ℝ) {m : ℕ} (x : Fin m → ℝ) :
    pathLastState y x = if hm : m = 0 then y else x ⟨m - 1, by omega⟩ := by
  unfold pathLastState; rfl

private lemma pathPrevState_cons_zero (y x₀ : ℝ) {m : ℕ} (xs : Fin m → ℝ) :
    pathPrevState y (Fin.cons x₀ xs) 0 = y := by
  simp [pathPrevState_def]

private lemma pathPrevState_cons_succ (y x₀ : ℝ) {m : ℕ} (xs : Fin m → ℝ) (k : Fin m) :
    pathPrevState y (Fin.cons x₀ xs) k.succ = pathPrevState x₀ xs k := by
  simp only [pathPrevState_def, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel]
  by_cases hk : k.1 = 0
  · simp [hk]
  · have hidx : (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (m + 1)) =
        Fin.succ ⟨k.1 - 1, by omega⟩ := by
      ext; simp; omega
    rw [hidx, Fin.cons_succ]
    simp [hk]

private lemma pathLastState_cons (y x₀ : ℝ) {m : ℕ} (xs : Fin m → ℝ) :
    pathLastState y (Fin.cons x₀ xs) = pathLastState x₀ xs := by
  simp only [pathLastState_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]
  by_cases hm : m = 0
  · subst hm; simp
  · have hidx : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.succ ⟨m - 1, by omega⟩ := by
      ext; simp; omega
    rw [hidx, Fin.cons_succ]
    simp [hm]

private lemma measurable_pathPrevState (y : ℝ) {m : ℕ} (k : Fin m) :
    Measurable fun x : Fin m → ℝ ↦ pathPrevState y x k := by
  simp only [pathPrevState_def]
  by_cases hk : k.1 = 0
  · simp [hk]
  · simpa [hk] using measurable_pi_apply (⟨k.1 - 1, by omega⟩ : Fin m)

private lemma measurable_pathLastState (y : ℝ) (m : ℕ) :
    Measurable fun x : Fin m → ℝ ↦ pathLastState y x := by
  simp only [pathLastState_def]
  by_cases hm : m = 0
  · simp [hm]
  · simpa [hm] using measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)

private lemma measurable_fin_cons {m : ℕ} :
    Measurable fun p : ℝ × (Fin m → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

private lemma lintegral_pi_fin_succ (m : ℕ) {f : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin (m + 1) → ℝ, f x ∂(Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) =
      ∫⁻ x₀ : ℝ,
        (∫⁻ xs : Fin m → ℝ, f (Fin.cons x₀ xs)
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) := by
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
  rw [← hmp.lintegral_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.measurableEmbedding f,
    lintegral_prod]
  · refine lintegral_congr fun x₀ ↦ lintegral_congr fun xs ↦ ?_
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  · exact (hf.comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.measurable).aemeasurable

/-- Finite-dimensional path integral formula for the started MA(1) Markov chain on the survival
event $\Omega_n$ ($m \le n$). -/
lemma ma1ChainLawStarted_survivalEvent_inter_pi {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ y : ℝ) {m n : ℕ} (hmn : m ≤ n) {A : Set (Fin m → ℝ)} (hA : MeasurableSet A) :
    ma1ChainLawStarted ξ y
        (survivalEvent θ n ∩ {ω | (fun k : Fin m ↦ ω (k.1 + 1)) ∈ A}) =
      ∫⁻ x : Fin m → ℝ,
        A.indicator (fun x ↦
          (∏ k : Fin m,
            if θ * pathPrevState y x k < x k then
              ENNReal.ofReal (laplaceDensity ξ (x k))
            else 0) *
          ENNReal.ofReal
            (persistenceProbStarted ξ θ (pathLastState y x) (n - m))) x
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
  classical
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  induction m generalizing y n with
  | zero =>
    have hpi : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1 := by
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
        ext x; simp
      rw [huniv, Measure.pi_pi]
      simp
    have hconst : ∀ x : Fin 0 → ℝ, x = Fin.elim0 := fun x ↦ Subsingleton.elim x Fin.elim0
    by_cases hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ A
    · have hset : {ω : ℕ → ℝ | (fun k : Fin 0 ↦ ω (k.1 + 1)) ∈ A} = Set.univ := by
        ext ω; simp [hconst _, hmem]
      rw [hset, Set.inter_univ]
      have hind : ∀ x : Fin 0 → ℝ,
          A.indicator (fun x ↦
            (∏ k : Fin 0,
              if θ * pathPrevState y x k < x k then
                ENNReal.ofReal (laplaceDensity ξ (x k))
              else 0) *
            ENNReal.ofReal (persistenceProbStarted ξ θ (pathLastState y x) (n - 0))) x =
          ma1ChainLawStarted ξ y (survivalEvent θ n) := by
        intro x
        rw [hconst x, Set.indicator_of_mem hmem]
        simp [pathLastState_def, ofReal_persistenceProbStarted hξ0 hξ1]
      simp_rw [hind]
      rw [lintegral_const, hpi, mul_one]
    · have hset : {ω : ℕ → ℝ | (fun k : Fin 0 ↦ ω (k.1 + 1)) ∈ A} = ∅ := by
        ext ω; simp [hconst _, hmem]
      rw [hset, Set.inter_empty, measure_empty]
      have hind : ∀ x : Fin 0 → ℝ,
          A.indicator (fun x ↦
            (∏ k : Fin 0,
              if θ * pathPrevState y x k < x k then
                ENNReal.ofReal (laplaceDensity ξ (x k))
              else 0) *
            ENNReal.ofReal (persistenceProbStarted ξ θ (pathLastState y x) (n - 0))) x = 0 := by
        intro x; rw [hconst x, Set.indicator_of_notMem hmem]
      simp_rw [hind, lintegral_zero]
  | succ m ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmn' : m ≤ n' := by omega
    let κ : Kernel ℝ ℝ := Kernel.const ℝ (laplaceLaw ξ)
    have hmeas_evt : MeasurableSet
        (survivalEvent θ (n' + 1) ∩ {ω | (fun k : Fin (m + 1) ↦ ω (k.1 + 1)) ∈ A}) :=
      (measurableSet_survivalEvent θ (n' + 1)).inter
        (hA.preimage (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k.1 + 1)))
    let f : (ℝ × ℝ) × (ℕ → ℝ) → ℝ≥0∞ := fun p ↦
      if θ * p.1.1 < p.1.2 ∧ p.2 ∈ survivalEvent θ n' ∧
          Fin.cons p.1.2 (fun k : Fin m ↦ p.2 (k.1 + 1)) ∈ A then 1 else 0
    have hmeas_f : Measurable f := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have h1 : MeasurableSet {p : (ℝ × ℝ) × (ℕ → ℝ) | θ * p.1.1 < p.1.2} :=
        measurableSet_lt (measurable_const.mul (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_fst)
      have h2 : MeasurableSet {p : (ℝ × ℝ) × (ℕ → ℝ) | p.2 ∈ survivalEvent θ n'} :=
        (measurableSet_survivalEvent θ n').preimage measurable_snd
      have h3 : MeasurableSet {p : (ℝ × ℝ) × (ℕ → ℝ) |
          Fin.cons p.1.2 (fun k : Fin m ↦ p.2 (k.1 + 1)) ∈ A} :=
        hA.preimage (measurable_fin_cons.comp
          ((measurable_snd.comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k.1 + 1)).comp measurable_snd)))
      exact h1.inter (h2.inter h3)
    have hind : (survivalEvent θ (n' + 1) ∩
          {ω | (fun k : Fin (m + 1) ↦ ω (k.1 + 1)) ∈ A}).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) =
        fun ω ↦ f ((ω 0, ω 1), fun k ↦ ω (k + 1)) := by
      ext ω
      rw [survivalEvent_succ, Set.indicator_apply]
      have hcons_eq : Fin.cons (ω 1) (fun k : Fin m ↦ ω (k.1 + 1 + 1)) =
          fun k : Fin (m + 1) ↦ ω (k.1 + 1) := by
        ext k; refine Fin.cases (by simp) (fun j ↦ by simp) k
      simp [f, hcons_eq, Set.mem_inter_iff, and_assoc]
    rw [ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y,
      ← lintegral_indicator_one hmeas_evt, hind,
      lintegral_markovChainLaw_dirac_shift (κ := κ) y hmeas_f]
    have hinner : ∀ x₀ : ℝ,
        ∫⁻ η, f ((y, x₀), η) ∂(markovChainLaw (Measure.dirac x₀) κ) =
          if θ * y < x₀ then
            ma1ChainLawStarted ξ x₀
              (survivalEvent θ n' ∩
                {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A})
          else 0 := by
      intro x₀
      by_cases hx₀ : θ * y < x₀
      · simp only [f, hx₀, true_and, ↓reduceIte]
        have hA₀ : MeasurableSet ((Fin.cons x₀) ⁻¹' A) :=
          hA.preimage (measurable_fin_cons.comp (measurable_const.prodMk measurable_id))
        have hmeas_e₀ : MeasurableSet
            (survivalEvent θ n' ∩
              {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A}) :=
          (measurableSet_survivalEvent θ n').inter
            (hA₀.preimage (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k.1 + 1)))
        have h1 : (fun η : ℕ → ℝ ↦
              if η ∈ survivalEvent θ n' ∧
                Fin.cons x₀ (fun k : Fin m ↦ η (k.1 + 1)) ∈ A then (1 : ℝ≥0∞) else 0) =
            (survivalEvent θ n' ∩
              {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A}).indicator 1 := by
          ext η; simp [Set.indicator_apply, Set.mem_inter_iff]
        rw [h1, lintegral_indicator_one hmeas_e₀,
          ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 x₀]
      · simp [f, hx₀]
    simp_rw [hinner]
    change ∫⁻ x₀, (if θ * y < x₀ then
        ma1ChainLawStarted ξ x₀
          (survivalEvent θ n' ∩
            {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A})
      else 0) ∂(laplaceLaw ξ) = _
    let G : (Fin (m + 1) → ℝ) → ℝ≥0∞ := A.indicator fun x ↦
      (∏ k : Fin (m + 1),
        if θ * pathPrevState y x k < x k then
          ENNReal.ofReal (laplaceDensity ξ (x k))
        else 0) *
      ENNReal.ofReal (persistenceProbStarted ξ θ (pathLastState y x) (n' + 1 - (m + 1)))
    have hmeas_G : Measurable G := by
      refine Measurable.indicator ?_ hA
      refine Measurable.mul ?_ ?_
      · refine Finset.measurable_prod _ fun k _ ↦ ?_
        exact Measurable.ite
          (measurableSet_lt (measurable_const.mul (measurable_pathPrevState y k))
            (measurable_pi_apply k))
          ((measurable_laplaceDensity ξ).comp (measurable_pi_apply k)).ennreal_ofReal
          measurable_const
      · exact ((measurable_persistenceProbStarted hξ0 hξ1 θ _).comp
          (measurable_pathLastState y (m + 1))).ennreal_ofReal
    have hstep_eq : ∀ x₀ : ℝ,
        (if θ * y < x₀ then ENNReal.ofReal (laplaceDensity ξ x₀) else 0) *
            ma1ChainLawStarted ξ x₀
              (survivalEvent θ n' ∩
                {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A}) =
          ∫⁻ xs : Fin m → ℝ, G (Fin.cons x₀ xs)
            ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
      intro x₀
      have hA₀ : MeasurableSet ((Fin.cons x₀) ⁻¹' A) :=
        hA.preimage (measurable_fin_cons.comp (measurable_const.prodMk measurable_id))
      rw [ih x₀ hmn' hA₀, ← lintegral_const_mul' _ _ (by split_ifs <;> simp)]
      refine lintegral_congr fun xs ↦ ?_
      by_cases hmem : Fin.cons x₀ xs ∈ A
      · simp only [G, Set.mem_preimage, hmem, Set.indicator_of_mem, Fin.prod_univ_succ,
          pathPrevState_cons_zero, pathPrevState_cons_succ, pathLastState_cons,
          Fin.cons_zero, Fin.cons_succ, Nat.add_sub_add_right]
        ring
      · simp [G, hmem]
    have hmeas_outer : Measurable fun x₀ : ℝ ↦
        if θ * y < x₀ then
          ma1ChainLawStarted ξ x₀
            (survivalEvent θ n' ∩
              {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A})
        else 0 := by
      let F : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
        if θ * y < p.1 ∧ Fin.cons p.1 p.2 ∈ A then
          (∏ k : Fin m,
            if θ * pathPrevState p.1 p.2 k < p.2 k then
              ENNReal.ofReal (laplaceDensity ξ (p.2 k))
            else 0) *
          ENNReal.ofReal
            (persistenceProbStarted ξ θ (pathLastState p.1 p.2) (n' - m))
        else 0
      have h_eq : (fun x₀ : ℝ ↦
          if θ * y < x₀ then
            ma1ChainLawStarted ξ x₀
              (survivalEvent θ n' ∩
                {η | (fun k : Fin m ↦ η (k.1 + 1)) ∈ (Fin.cons x₀) ⁻¹' A})
          else 0) = fun x₀ ↦
            ∫⁻ xs : Fin m → ℝ, F (x₀, xs)
              ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
        ext x₀
        have hA₀ : MeasurableSet ((Fin.cons x₀) ⁻¹' A) :=
          hA.preimage (measurable_fin_cons.comp (measurable_const.prodMk measurable_id))
        by_cases hx₀ : θ * y < x₀
        · simp only [F, hx₀, ↓reduceIte, true_and, ih x₀ hmn' hA₀]
          refine lintegral_congr fun xs ↦ ?_
          by_cases hm : Fin.cons x₀ xs ∈ A <;> simp [hm]
        · simp [F, hx₀]
      rw [h_eq]
      have hF : Measurable F := by
        refine Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_lt measurable_const measurable_fst).inter
            (hA.preimage measurable_fin_cons)
        · refine Measurable.mul ?_ ?_
          · refine Finset.measurable_prod _ fun k _ ↦ ?_
            have hprev_m : Measurable fun p : ℝ × (Fin m → ℝ) ↦ pathPrevState p.1 p.2 k := by
              simp only [pathPrevState_def]
              by_cases hk : k.1 = 0
              · simp only [hk, ↓reduceIte]; exact measurable_fst
              · simp only [hk, ↓reduceIte]
                exact (measurable_pi_apply (⟨k.1 - 1, by omega⟩ : Fin m)).comp measurable_snd
            exact Measurable.ite
              (measurableSet_lt (measurable_const.mul hprev_m)
                ((measurable_pi_apply k).comp measurable_snd))
              ((measurable_laplaceDensity ξ).comp
                ((measurable_pi_apply k).comp measurable_snd)).ennreal_ofReal
              measurable_const
          · have hlast_m : Measurable fun p : ℝ × (Fin m → ℝ) ↦ pathLastState p.1 p.2 := by
              simp only [pathLastState_def]
              by_cases hm : m = 0
              · simp only [hm, ↓reduceDIte]; exact measurable_fst
              · simp only [hm, ↓reduceDIte]
                exact (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)).comp measurable_snd
            exact ((measurable_persistenceProbStarted hξ0 hξ1 θ _).comp hlast_m).ennreal_ofReal
      exact Measurable.lintegral_prod_right' hF
    rw [lintegral_laplaceLaw ξ hmeas_outer, lintegral_pi_fin_succ m hmeas_G]
    refine lintegral_congr fun x₀ ↦ ?_
    rw [← hstep_eq x₀]
    by_cases hx₀ : θ * y < x₀ <;> simp [hx₀]

/-! ### 2. Uniform upper bound on started persistence probabilities -/

/-- Started persistence probability at step $n + 1$ is bounded above by the unconditional
persistence probability at step $n$. -/
lemma persistenceProbStarted_le_persistenceProb_pred {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ y : ℝ) (n : ℕ) :
    persistenceProbStarted ξ θ y (n + 1) ≤ persistenceProb ξ θ n := by
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  have := isProbabilityMeasure_ma1ChainLaw hξ0 hξ1
  have hshift : (ma1ChainLawStarted ξ y).map (shift ℝ) = ma1ChainLaw ξ := by
    rw [ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y, ma1ChainLaw_eq_markovChainLaw hξ0 hξ1]
    have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac y)
      (Kernel.const ℝ (laplaceLaw ξ)) 1
    simpa [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _)] using h1
  have hsub : survivalEvent θ (n + 1) ⊆ shift ℝ ⁻¹' survivalEvent θ n := by
    rw [survivalEvent_succ]
    exact Set.inter_subset_right
  have hle : ma1ChainLawStarted ξ y (survivalEvent θ (n + 1)) ≤
      ma1ChainLaw ξ (survivalEvent θ n) := by
    calc ma1ChainLawStarted ξ y (survivalEvent θ (n + 1))
        ≤ ma1ChainLawStarted ξ y (shift ℝ ⁻¹' survivalEvent θ n) := measure_mono hsub
      _ = ((ma1ChainLawStarted ξ y).map (shift ℝ)) (survivalEvent θ n) :=
        (Measure.map_apply measurable_shift (measurableSet_survivalEvent θ n)).symm
      _ = ma1ChainLaw ξ (survivalEvent θ n) := by rw [hshift]
  rw [persistenceProbStarted_def, persistenceProb_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

/-! ### 3. Boundedness and the right eigenfunction equation -/

/-- Pointwise upper bound on the limiting eigenfunction $h$ derived from the uniform persistence
bound and persistence asymptotics. -/
lemma le_of_persistence_asymptotics {ξ θ lam c c₂ : ℝ} {h : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hlam : 0 < lam) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h1 : ∀ x, Tendsto (fun n ↦ persistenceProbStarted ξ θ x n / (c * lam ^ (n + 1))) atTop
      (𝓝 (h x)))
    (h2 : Tendsto (fun n ↦ persistenceProb ξ θ n / (c₂ * lam ^ (n + 1))) atTop (𝓝 1))
    (x : ℝ) :
    h x ≤ c₂ / (c * lam) := by
  have hL : Tendsto (fun n ↦ persistenceProbStarted ξ θ x (n + 1) / (c * lam ^ (n + 2))) atTop
      (𝓝 (h x)) :=
    (h1 x).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun n ↦ persistenceProb ξ θ n / (c * lam ^ (n + 2))) atTop
      (𝓝 (c₂ / (c * lam))) := by
    have hmul : Tendsto
        (fun n ↦ (c₂ / (c * lam)) * (persistenceProb ξ θ n / (c₂ * lam ^ (n + 1)))) atTop
        (𝓝 ((c₂ / (c * lam)) * 1)) :=
      h2.const_mul (c₂ / (c * lam))
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    have hne : c₂ ≠ 0 := hc₂.ne'
    have hne' : c ≠ 0 := hc.ne'
    have hlam' : lam ≠ 0 := hlam.ne'
    field_simp [hne, hne', hlam']
    ring
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ ?_)
  exact div_le_div_of_nonneg_right
    (persistenceProbStarted_le_persistenceProb_pred hξ0 hξ1 θ x n)
    (mul_pos hc (pow_pos hlam _)).le

/-- The limiting eigenfunction $h$ is uniformly bounded above on $\mathbb{R}$. -/
lemma exists_bound_of_persistence_asymptotics {ξ θ lam c c₂ : ℝ} {h : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hlam : 0 < lam) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h1 : ∀ x, Tendsto (fun n ↦ persistenceProbStarted ξ θ x n / (c * lam ^ (n + 1))) atTop
      (𝓝 (h x)))
    (h2 : Tendsto (fun n ↦ persistenceProb ξ θ n / (c₂ * lam ^ (n + 1))) atTop (𝓝 1)) :
    ∃ M ≥ 0, ∀ x, h x ≤ M :=
  ⟨c₂ / (c * lam), div_nonneg hc₂.le (mul_pos hc hlam).le,
    le_of_persistence_asymptotics hξ0 hξ1 hlam hc hc₂ h1 h2⟩

/-- Sharp persistence asymptotics for the started and unconditional persistence probabilities imply
that the limiting profile $h$ satisfies the right eigenfunction equation
$\lambda h(x) = \int_{\{y > \theta x\}} h(y) \phi_\xi(y)\, \mathrm{d}y$. -/
theorem isRightEigenfunction_of_persistence_asymptotics {ξ θ lam c c₂ : ℝ} {h : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hlam : 0 < lam) (hc : 0 < c) (hc₂ : 0 < c₂)
    (h1 : ∀ x, Tendsto (fun n ↦ persistenceProbStarted ξ θ x n / (c * lam ^ (n + 1))) atTop
      (𝓝 (h x)))
    (h2 : Tendsto (fun n ↦ persistenceProb ξ θ n / (c₂ * lam ^ (n + 1))) atTop (𝓝 1)) :
    IsRightEigenfunction θ ξ lam h := by
  rw [isRightEigenfunction_def]
  intro x
  have hlim_ratio : Tendsto (fun n ↦ persistenceProb ξ θ n / (c * lam ^ (n + 2))) atTop
      (𝓝 (c₂ / (c * lam))) := by
    have hmul := h2.const_mul (c₂ / (c * lam))
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    have hc2 : c₂ ≠ 0 := hc₂.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    field_simp [hc2, hc0, hlam0]
    ring
  let B : ℝ := c₂ / (c * lam) + 1
  have hevB : ∀ᶠ n in atTop, persistenceProb ξ θ n / (c * lam ^ (n + 2)) ≤ B :=
    hlim_ratio.eventually (ge_mem_nhds (lt_add_one _))
  have hLHS : Tendsto
      (fun n ↦ persistenceProbStarted ξ θ x (n + 2) / (c * lam ^ (n + 2))) atTop
      (𝓝 (lam * h x)) := by
    have hmul := ((h1 x).comp (tendsto_add_atTop_nat 2)).const_mul lam
    refine hmul.congr fun n ↦ ?_
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hc0 : c ≠ 0 := hc.ne'
    dsimp only [Function.comp_apply]
    field_simp [hlam0, hc0]
    ring
  have hRHS : Tendsto
      (fun n ↦ persistenceProbStarted ξ θ x (n + 2) / (c * lam ^ (n + 2))) atTop
      (𝓝 (∫ y in Ioi (θ * x), h y * laplaceDensity ξ y)) := by
    have hrew : ∀ n : ℕ,
        persistenceProbStarted ξ θ x (n + 2) / (c * lam ^ (n + 2)) =
          ∫ y in Ioi (θ * x),
            (persistenceProbStarted ξ θ y (n + 1) / (c * lam ^ (n + 2))) *
              laplaceDensity ξ y := by
      intro n
      rw [persistenceProbStarted_succ hξ0 hξ1 θ x (n + 1), ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      ring
    simp_rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ B * laplaceDensity ξ y) ?_ ?_
      ((integrable_laplaceDensity ξ).const_mul B).integrableOn ?_
    · refine Eventually.of_forall fun n ↦ ?_
      exact (((measurable_persistenceProbStarted hξ0 hξ1 θ (n + 1)).div_const _).mul
        (measurable_laplaceDensity ξ)).aestronglyMeasurable
    · filter_upwards [hevB] with n hn
      refine ae_of_all _ fun y ↦ ?_
      have hden_pos : 0 < c * lam ^ (n + 2) := mul_pos hc (pow_pos hlam _)
      have hnonneg : 0 ≤ (persistenceProbStarted ξ θ y (n + 1) / (c * lam ^ (n + 2))) *
          laplaceDensity ξ y :=
        mul_nonneg (div_nonneg (persistenceProbStarted_nonneg _ _ _ _) hden_pos.le)
          (laplaceDensity_nonneg hξ0 hξ1 y)
      rw [Real.norm_of_nonneg hnonneg]
      refine mul_le_mul_of_nonneg_right ?_ (laplaceDensity_nonneg hξ0 hξ1 y)
      exact (div_le_div_of_nonneg_right
        (persistenceProbStarted_le_persistenceProb_pred hξ0 hξ1 θ y n) hden_pos.le).trans hn
    · refine ae_of_all _ fun y ↦ ?_
      exact ((h1 y).comp (tendsto_add_atTop_nat 1)).mul_const (laplaceDensity ξ y)
  exact tendsto_nhds_unique hLHS hRHS

/-! ### 4. Convergence to the Doob $h$-transform Markov chain -/

/-- The reduced Doob $h$-transform kernel restricted to $\Omega$ is a Markov kernel whenever $h$
is a non-negative right eigenfunction positive on $\Omega$ and vanishing outside $\Omega$. -/
lemma isMarkovKernel_reducedLimKernelOn_of_rightEigenfunction {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {θ ξ lam : ℝ} {h : ℝ → ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hlam : 0 < lam)
    (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ h y * laplaceDensity ξ y) (Ioi (θ * x)) volume)
    (hpos : ∀ x ∈ Ω, 0 < h x) (hzero : ∀ x ∉ Ω, h x = 0)
    (heig : IsRightEigenfunction θ ξ lam h) :
    IsMarkovKernel (reducedLimKernelOn Ω hΩ θ ξ h lam) := by
  rw [reducedLimKernelOn_def, Kernel.isMarkovKernel_subtype_iff]
  intro x hx
  rw [reducedLimKernel_apply_set hh_meas x Ω]
  have hzero_compl : ∫⁻ y in Ω, doobKernelDensity θ ξ h lam x y =
      ∫⁻ y in Ioi (θ * x),
        ENNReal.ofReal ((h x * lam)⁻¹ * (h y * laplaceDensity ξ y)) := by
    rw [← lintegral_indicator hΩ, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyΩ : y ∈ Ω <;> by_cases hyS : θ * x < y
    · simp only [hyΩ, Set.mem_Ioi, hyS, Set.indicator_of_mem, doobKernelDensity_def, ↓reduceIte]
      congr 1; ring
    · simp [hyΩ, Set.mem_Ioi, hyS, doobKernelDensity_def]
    · rw [Set.indicator_of_notMem hyΩ, Set.indicator_of_mem hyS, hzero y hyΩ,
        zero_mul, mul_zero, ENNReal.ofReal_zero]
    · simp [hyΩ, Set.mem_Ioi, hyS]
  rw [hzero_compl, ← ofReal_integral_eq_lintegral_ofReal ((hh_int x hx).const_mul _)]
  · rw [integral_const_mul, ← (isRightEigenfunction_def θ ξ lam h).mp heig x]
    have hx_ne : h x ≠ 0 := (hpos x hx).ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h1 : (h x * lam)⁻¹ * (lam * h x) = 1 := by field_simp [hx_ne, hlam_ne]
    rw [h1, ENNReal.ofReal_one]
  · refine ae_of_all _ fun y ↦ ?_
    exact mul_nonneg (inv_nonneg.mpr (mul_pos (hpos x hx) hlam).le)
      (mul_nonneg (hh_nonneg y) (laplaceDensity_nonneg hξ0 hξ1 y))

/-- Under persistence asymptotics, the reduced Doob $h$-transform kernel restricted to $\Omega$ is
a Markov kernel. -/
theorem isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) {ξ θ lam c c₂ : ℝ} {h : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hh_cont : Continuous h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hlam : 0 < lam) (hc : 0 < c) (hc₂ : 0 < c₂)
    (hpos : ∀ x ∈ Ω, 0 < h x) (hzero : ∀ x ∉ Ω, h x = 0)
    (h1 : ∀ x, Tendsto (fun n ↦ persistenceProbStarted ξ θ x n / (c * lam ^ (n + 1))) atTop
      (𝓝 (h x)))
    (h2 : Tendsto (fun n ↦ persistenceProb ξ θ n / (c₂ * lam ^ (n + 1))) atTop (𝓝 1)) :
    IsMarkovKernel (reducedLimKernelOn Ω hΩ θ ξ h lam) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_persistence_asymptotics hξ0 hξ1 hlam hc hc₂ h1 h2
  have heig := isRightEigenfunction_of_persistence_asymptotics hξ0 hξ1
    hlam hc hc₂ h1 h2
  refine isMarkovKernel_reducedLimKernelOn_of_rightEigenfunction hΩ hξ0 hξ1 hlam
    hh_cont.measurable hh_nonneg ?_ hpos hzero heig
  intro x _
  refine (((integrable_laplaceDensity ξ).const_mul M).mono'
    (hh_cont.measurable.mul (measurable_laplaceDensity ξ)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)).integrableOn
  dsimp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (hh_nonneg y) (laplaceDensity_nonneg hξ0 hξ1 y))]
  exact mul_le_mul_of_nonneg_right (hM y) (laplaceDensity_nonneg hξ0 hξ1 y)

/-- Finite-dimensional path integral formula for the limiting Doob $h$-transform Markov chain on
$\Omega$. -/
private lemma markovChainLaw_reducedLimKernelOn_pi {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {θ ξ lam : ℝ} {h : ℝ → ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hlam : 0 < lam)
    (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x) (hpos : ∀ x ∈ Ω, 0 < h x)
    [IsMarkovKernel (reducedLimKernelOn Ω hΩ θ ξ h lam)]
    (y : Ω) (m : ℕ) {B : Set (Fin m → ℝ)} (hB : MeasurableSet B) :
    markovChainLaw (Measure.dirac y) (reducedLimKernelOn Ω hΩ θ ξ h lam)
        {ω : ℕ → Ω | (fun k : Fin m ↦ (ω (k.1 + 1) : ℝ)) ∈ B} =
      ∫⁻ x : Fin m → ℝ,
        B.indicator ({x : Fin m → ℝ | ∀ k : Fin m, x k ∈ Ω}.indicator fun x ↦
          (∏ k : Fin m,
            (Ioi (θ * pathPrevState y.1 x k)).indicator
              (fun t ↦ ENNReal.ofReal (laplaceDensity ξ t)) (x k)) *
          ENNReal.ofReal (h (pathLastState y.1 x) / (h y.1 * lam ^ m))) x
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
  classical
  suffices hmain :
      markovChainLaw (Measure.dirac y) (reducedLimKernelOn Ω hΩ θ ξ h lam)
          {ω : ℕ → Ω | (fun k : Fin m ↦ (ω (k.1 + 1) : ℝ)) ∈ B} =
        ∫⁻ x : Fin m → ℝ,
          B.indicator (fun x ↦
            if ∀ k : Fin m, x k ∈ Ω then
              (∏ k : Fin m,
                if θ * pathPrevState y.1 x k < x k then
                  ENNReal.ofReal (laplaceDensity ξ (x k))
                else 0) *
              ENNReal.ofReal (h (pathLastState y.1 x) / (h y.1 * lam ^ m))
            else 0) x
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) by
    refine hmain.trans (lintegral_congr fun x ↦ ?_)
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
    · simp [Set.indicator_of_notMem hx]
  let κ' : Kernel Ω Ω := reducedLimKernelOn Ω hΩ θ ξ h lam
  induction m generalizing y with
  | zero =>
    have hpi : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1 := by
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
        ext x; simp
      rw [huniv, Measure.pi_pi]
      simp
    have hconst : ∀ x : Fin 0 → ℝ, x = Fin.elim0 := fun x ↦ Subsingleton.elim x Fin.elim0
    have hypos : h y.1 ≠ 0 := (hpos y.1 y.2).ne'
    by_cases hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ B
    · have hset : {ω : ℕ → Ω | (fun k : Fin 0 ↦ (ω (k.1 + 1) : ℝ)) ∈ B} = Set.univ := by
        ext ω; simp [hconst _, hmem]
      rw [hset, measure_univ]
      have hind : ∀ x : Fin 0 → ℝ,
          B.indicator (fun x ↦
            if ∀ k : Fin 0, x k ∈ Ω then
              (∏ k : Fin 0,
                if θ * pathPrevState y.1 x k < x k then
                  ENNReal.ofReal (laplaceDensity ξ (x k))
                else 0) *
              ENNReal.ofReal (h (pathLastState y.1 x) / (h y.1 * lam ^ 0))
            else 0) x = 1 := by
        intro x
        rw [hconst x, Set.indicator_of_mem hmem]
        simp [pathLastState_def, div_self hypos]
      simp_rw [hind, lintegral_const, hpi, mul_one]
    · have hset : {ω : ℕ → Ω | (fun k : Fin 0 ↦ (ω (k.1 + 1) : ℝ)) ∈ B} = ∅ := by
        ext ω; simp [hconst _, hmem]
      rw [hset, measure_empty]
      have hind : ∀ x : Fin 0 → ℝ,
          B.indicator (fun x ↦
            if ∀ k : Fin 0, x k ∈ Ω then
              (∏ k : Fin 0,
                if θ * pathPrevState y.1 x k < x k then
                  ENNReal.ofReal (laplaceDensity ξ (x k))
                else 0) *
              ENNReal.ofReal (h (pathLastState y.1 x) / (h y.1 * lam ^ 0))
            else 0) x = 0 := by
        intro x; rw [hconst x, Set.indicator_of_notMem hmem]
      simp_rw [hind, lintegral_zero]
  | succ m ih =>
    have hmeas_evt : MeasurableSet
        {ω : ℕ → Ω | (fun k : Fin (m + 1) ↦ (ω (k.1 + 1) : ℝ)) ∈ B} :=
      hB.preimage (measurable_pi_iff.mpr fun k ↦
        measurable_subtype_coe.comp (measurable_pi_apply (k.1 + 1)))
    let f : (Ω × Ω) × (ℕ → Ω) → ℝ≥0∞ := fun p ↦
      if Fin.cons p.1.2.1 (fun k : Fin m ↦ (p.2 (k.1 + 1) : ℝ)) ∈ B then 1 else 0
    have hmeas_f : Measurable f := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have hcons_m : Measurable fun p : (Ω × Ω) × (ℕ → Ω) ↦
          (Fin.cons p.1.2.1 (fun k : Fin m ↦ (p.2 (k.1 + 1) : ℝ)) : Fin (m + 1) → ℝ) :=
        measurable_fin_cons.comp
          ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_pi_iff.mpr fun k ↦
              measurable_subtype_coe.comp ((measurable_pi_apply (k.1 + 1)).comp measurable_snd)))
      exact hB.preimage hcons_m
    have hind : ({ω : ℕ → Ω |
          (fun k : Fin (m + 1) ↦ (ω (k.1 + 1) : ℝ)) ∈ B}).indicator (1 : (ℕ → Ω) → ℝ≥0∞) =
        fun ω ↦ f ((ω 0, ω 1), fun k ↦ ω (k + 1)) := by
      ext ω
      rw [Set.indicator_apply]
      have hcons_eq : Fin.cons (ω 1 : ℝ) (fun k : Fin m ↦ (ω (k.1 + 1 + 1) : ℝ)) =
          fun k : Fin (m + 1) ↦ (ω (k.1 + 1) : ℝ) := by
        ext k; refine Fin.cases (by simp) (fun j ↦ by simp) k
      simp [f, hcons_eq]
    rw [← lintegral_indicator_one hmeas_evt, hind,
      lintegral_markovChainLaw_dirac_shift (κ := κ') y hmeas_f]
    let H : ℝ → ℝ≥0∞ := fun x₀ ↦
      ∫⁻ xs : Fin m → ℝ,
        ((Fin.cons x₀) ⁻¹' B).indicator (fun xs ↦
          if ∀ k : Fin m, xs k ∈ Ω then
            (∏ k : Fin m,
              if θ * pathPrevState x₀ xs k < xs k then
                ENNReal.ofReal (laplaceDensity ξ (xs k))
              else 0) *
            ENNReal.ofReal (h (pathLastState x₀ xs) / (h x₀ * lam ^ m))
          else 0) xs
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
    have hinner : ∀ x₀ : Ω,
        ∫⁻ η, f ((y, x₀), η) ∂(markovChainLaw (Measure.dirac x₀) κ') = H x₀.1 := by
      intro x₀
      have hB₀ : MeasurableSet ((Fin.cons x₀.1) ⁻¹' B) :=
        hB.preimage (measurable_fin_cons.comp (measurable_const.prodMk measurable_id))
      have hmeas_e₀ : MeasurableSet
          {η : ℕ → Ω | (fun k : Fin m ↦ (η (k.1 + 1) : ℝ)) ∈ (Fin.cons x₀.1) ⁻¹' B} :=
        hB₀.preimage (measurable_pi_iff.mpr fun k ↦
          measurable_subtype_coe.comp (measurable_pi_apply (k.1 + 1)))
      have h1 : (fun η : ℕ → Ω ↦ f ((y, x₀), η)) =
          ({η : ℕ → Ω |
            (fun k : Fin m ↦ (η (k.1 + 1) : ℝ)) ∈ (Fin.cons x₀.1) ⁻¹' B}).indicator 1 := by
        ext η; simp [f, Set.indicator_apply]
      rw [h1, lintegral_indicator_one hmeas_e₀]
      exact ih x₀ hB₀
    simp_rw [hinner]
    have hmeas_H : Measurable H := by
      let F : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun p ↦
        if Fin.cons p.1 p.2 ∈ B ∧ ∀ k : Fin m, p.2 k ∈ Ω then
          (∏ k : Fin m,
            if θ * pathPrevState p.1 p.2 k < p.2 k then
              ENNReal.ofReal (laplaceDensity ξ (p.2 k))
            else 0) *
          ENNReal.ofReal (h (pathLastState p.1 p.2) / (h p.1 * lam ^ m))
        else 0
      have hH_eq : H = fun x₀ ↦
          ∫⁻ xs : Fin m → ℝ, F (x₀, xs)
            ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
        ext x₀
        refine lintegral_congr fun xs ↦ ?_
        by_cases h1 : Fin.cons x₀ xs ∈ B <;> by_cases h2 : ∀ k : Fin m, xs k ∈ Ω <;>
          simp [F, h1, h2]
      rw [hH_eq]
      have hF : Measurable F := by
        refine Measurable.ite ?_ ?_ measurable_const
        · exact (hB.preimage measurable_fin_cons).inter
            ((MeasurableSet.univ_pi' fun _ : Fin m ↦ hΩ).preimage measurable_snd)
        · refine Measurable.mul ?_ ?_
          · refine Finset.measurable_prod _ fun k _ ↦ ?_
            have hprev_m : Measurable fun p : ℝ × (Fin m → ℝ) ↦ pathPrevState p.1 p.2 k := by
              simp only [pathPrevState_def]
              by_cases hk : k.1 = 0
              · simp only [hk, ↓reduceIte]; exact measurable_fst
              · simp only [hk, ↓reduceIte]
                exact (measurable_pi_apply (⟨k.1 - 1, by omega⟩ : Fin m)).comp measurable_snd
            exact Measurable.ite
              (measurableSet_lt (measurable_const.mul hprev_m)
                ((measurable_pi_apply k).comp measurable_snd))
              ((measurable_laplaceDensity ξ).comp
                ((measurable_pi_apply k).comp measurable_snd)).ennreal_ofReal
              measurable_const
          · have hlast_m : Measurable fun p : ℝ × (Fin m → ℝ) ↦ pathLastState p.1 p.2 := by
              simp only [pathLastState_def]
              by_cases hm : m = 0
              · simp only [hm, ↓reduceDIte]; exact measurable_fst
              · simp only [hm, ↓reduceDIte]
                exact (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)).comp measurable_snd
            exact ((hh_meas.comp hlast_m).div
              ((hh_meas.comp measurable_fst).mul measurable_const)).ennreal_ofReal
      exact Measurable.lintegral_prod_right' hF
    have hmap_sub : (κ' y).map Subtype.val =
        (reducedLimKernel θ ξ h lam y.1).restrict Ω := by
      simp only [κ', reducedLimKernelOn_apply, map_comap_subtype_coe hΩ]
    rw [← lintegral_map hmeas_H measurable_subtype_coe, hmap_sub,
      reducedLimKernel_apply hh_meas y.1,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        ((measurable_doobKernelDensity hh_meas).of_uncurry_left) hmeas_H hΩ]
    let G : (Fin (m + 1) → ℝ) → ℝ≥0∞ := B.indicator fun x ↦
      if ∀ k : Fin (m + 1), x k ∈ Ω then
        (∏ k : Fin (m + 1),
          if θ * pathPrevState y.1 x k < x k then
            ENNReal.ofReal (laplaceDensity ξ (x k))
          else 0) *
        ENNReal.ofReal (h (pathLastState y.1 x) / (h y.1 * lam ^ (m + 1)))
      else 0
    have hmeas_G : Measurable G := by
      refine Measurable.indicator ?_ hB
      refine Measurable.ite ?_ ?_ measurable_const
      · exact MeasurableSet.univ_pi' fun _ : Fin (m + 1) ↦ hΩ
      · refine Measurable.mul ?_ ?_
        · refine Finset.measurable_prod _ fun k _ ↦ ?_
          exact Measurable.ite
            (measurableSet_lt (measurable_const.mul (measurable_pathPrevState y.1 k))
              (measurable_pi_apply k))
            ((measurable_laplaceDensity ξ).comp (measurable_pi_apply k)).ennreal_ofReal
            measurable_const
        · exact ((hh_meas.comp (measurable_pathLastState y.1 (m + 1))).div_const
            _).ennreal_ofReal
    rw [lintegral_pi_fin_succ m hmeas_G, ← lintegral_indicator hΩ]
    refine lintegral_congr fun x₀ ↦ ?_
    by_cases hx₀Ω : x₀ ∈ Ω
    · simp only [Set.indicator_of_mem hx₀Ω]
      have hd_ne_top : doobKernelDensity θ ξ h lam y.1 x₀ ≠ ⊤ := by
        rw [doobKernelDensity_def]; split_ifs <;> simp
      simp only [Pi.mul_apply]
      dsimp only [H]
      rw [← lintegral_const_mul' _ _ hd_ne_top]
      refine lintegral_congr fun xs ↦ ?_
      have hall :
          (∀ k : Fin (m + 1), (Fin.cons x₀ xs : Fin (m + 1) → ℝ) k ∈ Ω) ↔
            ∀ k : Fin m, xs k ∈ Ω := by
        constructor
        · intro hall k; simpa using hall k.succ
        · intro hall k; refine Fin.cases (by simpa using hx₀Ω) (fun j ↦ by simpa using hall j) k
      by_cases hmem : Fin.cons x₀ xs ∈ B
      · by_cases hxsΩ : ∀ k : Fin m, xs k ∈ Ω
        · simp only [G, Set.mem_preimage, hmem, Set.indicator_of_mem,
            ite_eq_left_iff.mpr (fun h ↦ absurd (hall.mpr hxsΩ) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hxsΩ h),
            Fin.prod_univ_succ, pathPrevState_cons_zero, pathPrevState_cons_succ,
            pathLastState_cons, Fin.cons_zero, Fin.cons_succ]
          by_cases hS : θ * y.1 < x₀
          · simp only [doobKernelDensity_def, hS, ↓reduceIte]
            have h1_nn : 0 ≤ h x₀ / h y.1 * (1 / lam) * laplaceDensity ξ x₀ :=
              mul_nonneg (mul_nonneg (div_nonneg (hh_nonneg x₀) (hh_nonneg y.1))
                (div_nonneg zero_le_one hlam.le)) (laplaceDensity_nonneg hξ0 hξ1 x₀)
            have h_eq : h x₀ / h y.1 * (1 / lam) * laplaceDensity ξ x₀ *
                (h (pathLastState x₀ xs) / (h x₀ * lam ^ m)) =
                laplaceDensity ξ x₀ * (h (pathLastState x₀ xs) / (h y.1 * lam ^ (m + 1))) := by
              have hx₀_ne : h x₀ ≠ 0 := (hpos x₀ hx₀Ω).ne'
              have hy_ne : h y.1 ≠ 0 := (hpos y.1 y.2).ne'
              have hlam_ne : lam ≠ 0 := hlam.ne'
              field_simp [hx₀_ne, hy_ne, hlam_ne]
              ring
            rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul h1_nn,
              h_eq, ENNReal.ofReal_mul (laplaceDensity_nonneg hξ0 hξ1 x₀)]
            ring
          · simp [doobKernelDensity_def, hS]
        · simp [G, hmem, hall, hxsΩ]
      · simp [G, hmem]
    · simp only [Set.indicator_of_notMem hx₀Ω]
      symm
      refine lintegral_eq_zero_iff (hmeas_G.comp
        (measurable_fin_cons.comp (measurable_const.prodMk measurable_id))) |>.mpr
        (ae_of_all _ fun xs ↦ ?_)
      have hnot : ¬ ∀ k : Fin (m + 1), (Fin.cons x₀ xs : Fin (m + 1) → ℝ) k ∈ Ω := fun hall ↦
        hx₀Ω (by simpa using hall (0 : Fin (m + 1)))
      by_cases hmem : Fin.cons x₀ xs ∈ B <;> simp [G, hmem, hnot]

/-- Pair-tuple deterministic map reconstructing $(M_1, \dots, M_m)$ from initial state $y$ and
future coordinates $(X_2, \dots, X_{m+1})$. -/
private def ma1PairTuple (y : ℝ) {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ × ℝ :=
  fun k ↦ (x k, pathPrevState y x k)

private lemma measurable_ma1PairTuple (y : ℝ) (m : ℕ) :
    Measurable (ma1PairTuple y (m := m)) :=
  measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).prodMk (measurable_pathPrevState y k)

private lemma ma1Pair_eq_ma1PairTuple {ω : ℕ → ℝ} {y : ℝ} (h0 : ω 0 = y) (m : ℕ) :
    (fun k : Fin m ↦ ma1Pair (k.1 + 1) ω) =
      ma1PairTuple y (fun k : Fin m ↦ ω (k.1 + 1)) := by
  ext k
  · simp [ma1PairTuple, ma1Pair_succ]
  · simp only [ma1PairTuple, ma1Pair_succ, pathPrevState_def]
    by_cases hk : k.1 = 0
    · simp [hk, h0]
    · simp only [hk, ↓reduceIte, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]

/-- Convergence of the conditioned finite-dimensional distributions to the limiting Doob
$h$-transform Markov chain on $\Omega$. -/
theorem hasLimitingCondChain_of_persistence_asymptotics {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    {ξ θ lam c c₂ : ℝ} {h : ℝ → ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hh_cont : Continuous h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hlam : 0 < lam) (hc : 0 < c) (hc₂ : 0 < c₂)
    (hΩ_cases : (θ ≤ 1 ∧ Ω = Set.univ) ∨ (1 < θ ∧ Ω = Set.Iio 0))
    (hpos : ∀ x ∈ Ω, 0 < h x) (hzero : ∀ x ∉ Ω, h x = 0)
    (h1 : ∀ x, Tendsto (fun n ↦ persistenceProbStarted ξ θ x n / (c * lam ^ (n + 1))) atTop
      (𝓝 (h x)))
    (h2 : Tendsto (fun n ↦ persistenceProb ξ θ n / (c₂ * lam ^ (n + 1))) atTop (𝓝 1)) :
    @HasLimitingCondChain Ω θ ξ (reducedLimKernelOn Ω hΩ θ ξ h lam)
      (isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics hΩ hξ0 hξ1 hh_cont
        hh_nonneg hlam hc hc₂ hpos hzero h1 h2) := by
  classical
  have hmk : IsMarkovKernel (reducedLimKernelOn Ω hΩ θ ξ h lam) :=
    isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics hΩ hξ0 hξ1 hh_cont
      hh_nonneg hlam hc hc₂ hpos hzero h1 h2
  rw [hasLimitingCondChain_def]
  intro y m A hA
  let B : Set (Fin m → ℝ) := ma1PairTuple y.1 ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_ma1PairTuple y.1 m)
  have hmeas_F : Measurable (fun (ω : ℕ → ℝ) (k : Fin m) ↦ ma1Pair (k.1 + 1) ω) :=
    measurable_pi_iff.mpr fun k ↦ measurable_ma1Pair (k.1 + 1)
  have hmeas_FΩ : Measurable
      (fun (ω : ℕ → Ω) (k : Fin m) ↦ ma1Pair (k.1 + 1) fun j ↦ (ω j : ℝ)) :=
    hmeas_F.comp (measurable_pi_iff.mpr fun j ↦ measurable_subtype_coe.comp (measurable_pi_apply j))
  have hpi_meas : SigmaFinite (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := inferInstance
  -- Rewrite the limiting measure via the m-step product integral formula.
  have hlim_eq :
      ((markovChainLaw (Measure.dirac y) (reducedLimKernelOn Ω hΩ θ ξ h lam)).map
          (fun ω (k : Fin m) ↦ ma1Pair (k.1 + 1) fun j ↦ (ω j : ℝ))) A =
        ENNReal.ofReal (∫ x : Fin m → ℝ,
          B.indicator (fun x ↦
            (∏ k : Fin m,
              if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) *
            (h (pathLastState y.1 x) / (h y.1 * lam ^ m))) x
          ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))) := by
    rw [Measure.map_apply hmeas_FΩ hA]
    have hae_lim :
        ((fun (ω : ℕ → Ω) (k : Fin m) ↦ ma1Pair (k.1 + 1) fun j ↦ (ω j : ℝ)) ⁻¹' A : Set (ℕ → Ω))
          =ᵐ[markovChainLaw (Measure.dirac y) (reducedLimKernelOn Ω hΩ θ ξ h lam)]
        {ω : ℕ → Ω | (fun k : Fin m ↦ (ω (k.1 + 1) : ℝ)) ∈ B} := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero
        (reducedLimKernelOn Ω hΩ θ ξ h lam) y] with ω hω
      have h0 : (ω 0 : ℝ) = y.1 := congrArg Subtype.val hω
      exact (by
        change (fun k : Fin m ↦ ma1Pair (k.1 + 1) fun j ↦ (ω j : ℝ)) ∈ A ↔
          (fun k : Fin m ↦ (ω (k.1 + 1) : ℝ)) ∈ B
        rw [ma1Pair_eq_ma1PairTuple h0 m]; rfl)
    rw [measure_congr hae_lim,
      markovChainLaw_reducedLimKernelOn_pi hΩ hξ0 hξ1 hlam hh_cont.measurable hh_nonneg hpos y m hB,
      show (∫⁻ x : Fin m → ℝ, B.indicator _ x ∂_) =
          ∫⁻ x : Fin m → ℝ, B.indicator (fun x ↦
            if ∀ k : Fin m, x k ∈ Ω then
              (∏ k : Fin m,
                if θ * pathPrevState y.1 x k < x k then
                  ENNReal.ofReal (laplaceDensity ξ (x k))
                else 0) *
              ENNReal.ofReal (h (pathLastState y.1 x) / (h y.1 * lam ^ m))
            else 0) x ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) from
        lintegral_congr fun x ↦ by
          by_cases hx : x ∈ B
          · simp only [Set.indicator_of_mem hx, Set.indicator_apply, Set.mem_ofPred_eq,
              Set.mem_Ioi]
          · simp [Set.indicator_of_notMem hx]]
    obtain ⟨M, hM0, hM⟩ := exists_bound_of_persistence_asymptotics hξ0 hξ1 hlam hc hc₂ h1 h2
    have hdom_int : Integrable (fun x : Fin m → ℝ ↦ ∏ k : Fin m, laplaceDensity ξ (x k))
        (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
      Integrable.fintype_prod fun _ ↦ integrable_laplaceDensity ξ
    have hlim_int : Integrable (B.indicator fun x : Fin m → ℝ ↦
        (∏ k : Fin m,
          if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) *
        (h (pathLastState y.1 x) / (h y.1 * lam ^ m)))
        (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
      refine (hdom_int.const_mul (M / (h y.1 * lam ^ m))).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · refine (Measurable.mul ?_ ?_).aestronglyMeasurable.indicator hB
        · refine Finset.measurable_prod _ fun k _ ↦ Measurable.ite
            (measurableSet_lt (measurable_const.mul (measurable_pathPrevState y.1 k))
              (measurable_pi_apply k))
            ((measurable_laplaceDensity ξ).comp (measurable_pi_apply k)) measurable_const
        · exact (hh_cont.measurable.comp (measurable_pathLastState y.1 m)).div_const _
      · by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg]
          · rw [mul_comm (M / _)]
            refine mul_le_mul ?_ ?_
              (div_nonneg (hh_nonneg _) (mul_pos (hpos y.1 y.2) (pow_pos hlam m)).le)
              (Finset.prod_nonneg fun k _ ↦ laplaceDensity_nonneg hξ0 hξ1 (x k))
            · refine Finset.prod_le_prod₀ (fun k _ ↦ by
                split_ifs
                · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
                · exact le_rfl) (fun k _ ↦ by
                split_ifs
                · exact le_rfl
                · exact laplaceDensity_nonneg hξ0 hξ1 (x k))
            · exact div_le_div_of_nonneg_right (hM _) (mul_pos (hpos y.1 y.2) (pow_pos hlam m)).le
          · exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
                split_ifs
                · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
                · exact le_rfl)
              (div_nonneg (hh_nonneg _) (mul_pos (hpos y.1 y.2) (pow_pos hlam m)).le)
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact mul_nonneg (div_nonneg hM0 (mul_pos (hpos y.1 y.2) (pow_pos hlam m)).le)
            (Finset.prod_nonneg fun k _ ↦ laplaceDensity_nonneg hξ0 hξ1 (x k))
    rw [ofReal_integral_eq_lintegral_ofReal hlim_int (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
            split_ifs
            · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
            · exact le_rfl)
          (div_nonneg (hh_nonneg _) (mul_pos (hpos y.1 y.2) (pow_pos hlam m)).le)
      · simp [Set.indicator_of_notMem hx])]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      have hprod_ofReal :
          (∏ k : Fin m,
              if θ * pathPrevState y.1 x k < x k then
                ENNReal.ofReal (laplaceDensity ξ (x k))
              else 0) =
            ENNReal.ofReal (∏ k : Fin m,
              if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by
          split_ifs
          · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
          · exact le_rfl)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      have hprod_nn : 0 ≤ ∏ k : Fin m,
          if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0 :=
        Finset.prod_nonneg fun k _ ↦ by
          split_ifs
          · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
          · exact le_rfl
      by_cases hall : ∀ k : Fin m, x k ∈ Ω
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall)), hprod_ofReal,
          ← ENNReal.ofReal_mul hprod_nn]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hall h))]
        rcases hΩ_cases with ⟨_, rfl⟩ | ⟨hθgt1, rfl⟩
        · exact False.elim (hall fun _ ↦ Set.mem_univ _)
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          simp only [Set.mem_Iio, not_lt] at hj
          by_cases hsurv : ∀ k : Fin m, θ * pathPrevState y.1 x k < x k
          · have hnonneg_from : ∀ (d : ℕ) (hd : j.1 + d < m), 0 ≤ x ⟨j.1 + d, hd⟩ := by
              intro d
              induction d with
              | zero => intro _; simpa using hj
              | succ d ihd =>
                intro hd
                have hlt := hsurv ⟨j.1 + d + 1, hd⟩
                have hprev : pathPrevState y.1 x ⟨j.1 + d + 1, hd⟩ =
                    x ⟨j.1 + d, by omega⟩ := by
                  simp [pathPrevState_def]
                rw [hprev] at hlt
                have hθpos : 0 < θ := lt_trans zero_lt_one hθgt1
                exact (mul_nonneg hθpos.le (ihd (by omega))).trans hlt.le
            have hjm : j.1 < m := j.isLt
            have hm_pos : m ≠ 0 := by omega
            have hlast_nn : 0 ≤ pathLastState y.1 x := by
              simp only [pathLastState_def, hm_pos, ↓reduceDIte]
              have hle : j.1 ≤ m - 1 := by omega
              have h_eq : (⟨m - 1, by omega⟩ : Fin m) = ⟨j.1 + (m - 1 - j.1), by omega⟩ := by
                ext; dsimp; omega
              rw [h_eq]
              exact hnonneg_from (m - 1 - j.1) (by omega)
            have hnotΩ : pathLastState y.1 x ∉ (Set.Iio 0 : Set ℝ) := not_lt.mpr hlast_nn
            simp [hzero _ hnotΩ]
          · push Not at hsurv
            obtain ⟨k, hk⟩ := hsurv
            have hprod0 : (∏ k : Fin m,
                if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k)
                (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk))
            simp [hprod0]
    · simp [Set.indicator_of_notMem hx]
  -- Apply dominated convergence to the real-valued conditioned m-step integrals.
  have hreal_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ x : Fin m → ℝ,
        B.indicator (fun x ↦
          (∏ k : Fin m,
            if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) *
          (persistenceProbStarted ξ θ (pathLastState y.1 x) (n - m) /
            persistenceProbStarted ξ θ y.1 n)) x
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)))
      atTop
      (𝓝 (∫ x : Fin m → ℝ,
        B.indicator (fun x ↦
          (∏ k : Fin m,
            if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) *
          (h (pathLastState y.1 x) / (h y.1 * lam ^ m))) x
        ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)))) := by
    have hpos_ev := persistenceProbStarted_pos_of_asymptotic hlam hc (hpos y.1 y.2) (h1 y.1)
    have hnum_lim : Tendsto
        (fun n : ℕ ↦ persistenceProb ξ θ (n - m - 1) / (c₂ * lam ^ (n - m))) atTop (𝓝 1) := by
      have hshift : Tendsto (fun n : ℕ ↦ n - (m + 1)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (m + 1), fun n hn ↦ by omega⟩
      refine (h2.comp hshift).congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      have hsub1 : n - (m + 1) = n - m - 1 := by omega
      dsimp only [Function.comp_apply]
      rw [hsub1, Nat.sub_add_cancel (by omega)]
    have hbound_lim : Tendsto
        (fun n : ℕ ↦ persistenceProb ξ θ (n - m - 1) / persistenceProbStarted ξ θ y.1 n) atTop
        (𝓝 (c₂ / (c * h y.1 * lam ^ (m + 1)))) := by
      have hdiv := (hnum_lim.div (h1 y.1) (hpos y.1 y.2).ne').const_mul
        (c₂ / (c * lam ^ (m + 1)))
      have hlim_eq : c₂ / (c * lam ^ (m + 1)) * (1 / h y.1) =
          c₂ / (c * h y.1 * lam ^ (m + 1)) := by ring
      rw [hlim_eq] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      have hpow : lam ^ (n + 1) = lam ^ (n - m) * lam ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hc0 : c ≠ 0 := hc.ne'
      have hc2 : c₂ ≠ 0 := hc₂.ne'
      have hlam0 : lam ≠ 0 := hlam.ne'
      dsimp only [Pi.div_apply]
      rw [hpow]
      field_simp [hc0, hc2, hlam0]
    let M₀ : ℝ := c₂ / (c * h y.1 * lam ^ (m + 1)) + 1
    have hM₀_nn : 0 ≤ M₀ := by
      have : 0 ≤ c₂ / (c * h y.1 * lam ^ (m + 1)) :=
        div_nonneg hc₂.le (mul_pos (mul_pos hc (hpos y.1 y.2)) (pow_pos hlam _)).le
      linarith
    have hev_bound : ∀ᶠ n in atTop,
        persistenceProb ξ θ (n - m - 1) / persistenceProbStarted ξ θ y.1 n ≤ M₀ :=
      hbound_lim.eventually (ge_mem_nhds (lt_add_one _))
    have hdom_int : Integrable (fun x : Fin m → ℝ ↦ M₀ * ∏ k : Fin m, laplaceDensity ξ (x k))
        (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
      (Integrable.fintype_prod fun _ ↦ integrable_laplaceDensity ξ).const_mul M₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : Fin m → ℝ ↦ M₀ * ∏ k : Fin m, laplaceDensity ξ (x k)) ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun n ↦ ?_
      refine (Measurable.mul ?_ ?_).aestronglyMeasurable.indicator hB
      · refine Finset.measurable_prod _ fun k _ ↦ Measurable.ite
          (measurableSet_lt (measurable_const.mul (measurable_pathPrevState y.1 k))
            (measurable_pi_apply k))
          ((measurable_laplaceDensity ξ).comp (measurable_pi_apply k)) measurable_const
      · exact ((measurable_persistenceProbStarted hξ0 hξ1 θ (n - m)).comp
          (measurable_pathLastState y.1 m)).div_const _
    · filter_upwards [eventually_ge_atTop (m + 1), hpos_ev, hev_bound] with n hnm hposn hbn
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg]
        · rw [mul_comm M₀]
          refine mul_le_mul ?_ ?_
            (div_nonneg (persistenceProbStarted_nonneg _ _ _ _) hposn.1.le)
            (Finset.prod_nonneg fun k _ ↦ laplaceDensity_nonneg hξ0 hξ1 (x k))
          · refine Finset.prod_le_prod₀ (fun k _ ↦ by
              split_ifs
              · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
              · exact le_rfl) fun k _ ↦ by
              split_ifs
              · exact le_rfl
              · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
          · have hsucc : n - m = (n - m - 1) + 1 := by omega
            rw [hsucc]
            exact (div_le_div_of_nonneg_right
              (persistenceProbStarted_le_persistenceProb_pred hξ0 hξ1 θ (pathLastState y.1 x)
                (n - m - 1)) hposn.1.le).trans hbn
        · exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
              split_ifs
              · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
              · exact le_rfl)
            (div_nonneg (persistenceProbStarted_nonneg _ _ _ _) hposn.1.le)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg hM₀_nn (Finset.prod_nonneg fun k _ ↦ laplaceDensity_nonneg hξ0 hξ1 (x k))
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ B
      · simp_rw [Set.indicator_of_mem hx]
        refine Tendsto.const_mul _ ?_
        have hshift_m : Tendsto (fun n : ℕ ↦ n - m) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m, fun n hn ↦ by omega⟩
        have hratio := (((h1 (pathLastState y.1 x)).comp hshift_m).div (h1 y.1)
          (hpos y.1 y.2).ne').div_const (lam ^ m)
        have hlim_eq' : h (pathLastState y.1 x) / h y.1 / lam ^ m =
            h (pathLastState y.1 x) / (h y.1 * lam ^ m) := by ring
        rw [hlim_eq'] at hratio
        refine hratio.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hnm
        have hpow : lam ^ (n + 1) = lam ^ (n - m + 1) * lam ^ m := by
          rw [← pow_add]; congr 1; omega
        have hc0 : c ≠ 0 := hc.ne'
        have hlam0 : lam ≠ 0 := hlam.ne'
        dsimp only [Function.comp_apply, Pi.div_apply]
        rw [hpow]
        field_simp [hc0, hlam0]
      · simp_rw [Set.indicator_of_notMem hx]
        exact tendsto_const_nhds
  rw [hlim_eq]
  have henn := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hreal_tendsto
  refine henn.congr' ?_
  have hpos_ev := persistenceProbStarted_pos_of_asymptotic hlam hc (hpos y.1 y.2) (h1 y.1)
  filter_upwards [eventually_ge_atTop m, hpos_ev] with n hmn hposn
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  rw [Function.comp_apply, Measure.map_apply hmeas_F hA,
    cond_apply (measurableSet_survivalEvent θ n)]
  have hae_ma1 :
      (survivalEvent θ n ∩ (fun (ω : ℕ → ℝ) (k : Fin m) ↦ ma1Pair (k.1 + 1) ω) ⁻¹' A)
        =ᵐ[ma1ChainLawStarted ξ y.1]
      (survivalEvent θ n ∩ {ω : ℕ → ℝ | (fun k : Fin m ↦ ω (k.1 + 1)) ∈ B}) := by
    rw [ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y.1]
    filter_upwards [markovChainLaw_dirac_ae_apply_zero
      (Kernel.const ℝ (laplaceLaw ξ)) y.1] with ω hω
    exact (by
      change (ω ∈ survivalEvent θ n ∧ (fun k : Fin m ↦ ma1Pair (k.1 + 1) ω) ∈ A) ↔
        (ω ∈ survivalEvent θ n ∧ (fun k : Fin m ↦ ω (k.1 + 1)) ∈ B)
      rw [ma1Pair_eq_ma1PairTuple hω m]; rfl)
  rw [measure_congr hae_ma1,
    ma1ChainLawStarted_survivalEvent_inter_pi hξ0 hξ1 θ y.1 hmn hB,
    ← ofReal_persistenceProbStarted hξ0 hξ1 θ y.1 n,
    ← ENNReal.ofReal_inv_of_pos hposn.1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hdom_n : Integrable
      (B.indicator fun x : Fin m → ℝ ↦
        (∏ k : Fin m,
          if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) *
        (persistenceProbStarted ξ θ (pathLastState y.1 x) (n - m) /
          persistenceProbStarted ξ θ y.1 n))
      (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
    have hdom_pi := (Integrable.fintype_prod fun _ : Fin m ↦ integrable_laplaceDensity ξ).const_mul
      (1 / persistenceProbStarted ξ θ y.1 n)
    refine hdom_pi.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · refine (Measurable.mul ?_ ?_).aestronglyMeasurable.indicator hB
      · refine Finset.measurable_prod _ fun k _ ↦ Measurable.ite
          (measurableSet_lt (measurable_const.mul (measurable_pathPrevState y.1 k))
            (measurable_pi_apply k))
          ((measurable_laplaceDensity ξ).comp (measurable_pi_apply k)) measurable_const
      · exact ((measurable_persistenceProbStarted hξ0 hξ1 θ (n - m)).comp
          (measurable_pathLastState y.1 m)).div_const _
    · by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg]
        · rw [mul_comm (1 / _)]
          refine mul_le_mul ?_ ?_
            (div_nonneg (persistenceProbStarted_nonneg _ _ _ _) hposn.1.le)
            (Finset.prod_nonneg fun k _ ↦ laplaceDensity_nonneg hξ0 hξ1 (x k))
          · refine Finset.prod_le_prod₀ (fun k _ ↦ by
              split_ifs
              · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
              · exact le_rfl) fun k _ ↦ by
              split_ifs
              · exact le_rfl
              · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
          · exact div_le_div_of_nonneg_right
              (persistenceProbStarted_le_one hξ0 hξ1 θ _ _) hposn.1.le
        · exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
              split_ifs
              · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
              · exact le_rfl)
            (div_nonneg (persistenceProbStarted_nonneg _ _ _ _) hposn.1.le)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (div_nonneg zero_le_one hposn.1.le)
          (Finset.prod_nonneg fun k _ ↦ laplaceDensity_nonneg hξ0 hξ1 (x k))
  rw [ofReal_integral_eq_lintegral_ofReal hdom_n (ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
          split_ifs
          · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
          · exact le_rfl)
        (div_nonneg (persistenceProbStarted_nonneg _ _ _ _) hposn.1.le)
    · simp [Set.indicator_of_notMem hx])]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx]
    have hprod_ofReal :
        (∏ k : Fin m,
            if θ * pathPrevState y.1 x k < x k then
              ENNReal.ofReal (laplaceDensity ξ (x k))
            else 0) =
          ENNReal.ofReal (∏ k : Fin m,
            if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by
        split_ifs
        · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
        · exact le_rfl)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    have hprod_nn : 0 ≤ ∏ k : Fin m,
        if θ * pathPrevState y.1 x k < x k then laplaceDensity ξ (x k) else 0 :=
      Finset.prod_nonneg fun k _ ↦ by
        split_ifs
        · exact laplaceDensity_nonneg hξ0 hξ1 (x k)
        · exact le_rfl
    rw [hprod_ofReal, ← ENNReal.ofReal_mul hprod_nn,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hposn.1.le)]
    congr 1; ring
  · simp [Set.indicator_of_notMem hx]

end Papers.arxiv_2609_08794
