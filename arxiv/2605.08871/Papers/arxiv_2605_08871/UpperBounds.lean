module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import Papers.arxiv_2605_08871.Defs
public import Papers.arxiv_2605_08871.Timing

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iteration, Oracle, and Time Complexity Upper Bounds for Rennala MVR

Convergence analysis, oracle complexity, fixed-time and universal-model parallel time complexity
upper bounds, the stepsize round-complexity barrier, and a certified intended-domain instantiation
on the 100-dimensional tridiagonal quadratic benchmark for Rennala MVR.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

* `rennalaMvrLyapunov`, `integrable_rennalaMvrLyapunov`: Lyapunov potential
  $\Psi(x, g) = f(x) - f^* + \frac{\gamma}{2p} \|g - \nabla f(x)\|^2$ and its integrability along
  the Rennala MVR trajectory.
* `rennalaMvr_one_step_variance_le`, `rennalaMvr_lyapunov_descent`: one-step variance recursion via
  prefix-batch independence and Fubini's theorem, and one-step expected Lyapunov decrease under the
  stepsize constraint.
* `rennalaMvr_avg_grad_norm_sq_le`, `rennalaMvr_iteration_complexity`,
  `rennalaMvr_oracle_complexity_le`: general iteration bound, tuned $\varepsilon$-stationarity
  guarantee, and exact-constant oracle complexity bound.
* `rennalaMvrElapsedTimeBound`, `rennalaMvr_time_complexity_exact`,
  `rennalaMvr_time_complexity`: parallel elapsed-time bound under heterogeneous fixed worker
  computation times.
* `rennalaMvr_universal_time_complexity`: implicit completion-time guarantee under the universal
  computation model with time-varying worker rates and its fixed-rate specialization.
* `rennalaMvr_stepsize_round_barrier`: round-complexity lower bound forced by the smoothness-limited
  stepsize constraint regardless of minibatch size.
* `tridiagQuad100_rennalaMvr_iteration_and_time_complexity`: concrete non-vacuity instantiation of
  both the iteration and parallel time complexity theorems on the 100-dimensional tridiagonal
  quadratic benchmark with 10 heterogeneous square-root workers.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{thm:iteration_complexity}`, `\label{eq:rennalamvr_oracle_complexity}`:
  `rennalaMvrLyapunov`, `rennalaMvr_one_step_variance_le`, `rennalaMvr_lyapunov_descent`,
  `rennalaMvr_avg_grad_norm_sq_le`, `rennalaMvr_iteration_complexity`,
  `rennalaMvr_oracle_complexity_le`.
* `\label{thm:time_complexity}`, `\label{eq:time_mvr_eps}`: `rennalaMvrElapsedTimeBound`,
  `rennalaMvr_time_complexity_exact`, `rennalaMvr_time_complexity`.
* `\label{sec:arbitrary_time}` (Theorem "Time Complexity Under the Universal Computation Model"):
  `rennalaMvr_universal_time_complexity`.
* `\label{sec:why}`, `\label{eq:K_barLDelta_over_eps}`:
  `rennalaMvr_stepsize_round_barrier`.
* `\label{sec:quadratic_experiments}`: `tridiagQuad100_rennalaMvr_iteration_and_time_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_08871

/-! ### Lyapunov potential and trajectory integrability -/

section LyapunovDef

variable {E : Type*} [NormedAddCommGroup E]

/-- Lyapunov potential $\Psi(x, g) = f(x) - f^* + \frac{\gamma}{2p} \|g - \nabla f(x)\|^2$ used
in the convergence analysis of Rennala MVR. -/
def rennalaMvrLyapunov (f : E → ℝ) (gradF : E → E) (fStar γ p : ℝ) (x g : E) : ℝ :=
  f x - fStar + (γ / (2 * p)) * ‖g - gradF x‖ ^ 2

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrLyapunov`. -/
theorem rennalaMvrLyapunov_def (f : E → ℝ) (gradF : E → E) (fStar γ p : ℝ) (x g : E) :
    rennalaMvrLyapunov f gradF fStar γ p x g =
      f x - fStar + (γ / (2 * p)) * ‖g - gradF x‖ ^ 2 := rfl

@[simp, grind =]
theorem rennalaMvrLyapunov_apply (f : E → ℝ) (gradF : E → E) (fStar γ p : ℝ) (x g : E) :
    rennalaMvrLyapunov f gradF fStar γ p x g =
      f x - fStar + (γ / (2 * p)) * ‖g - gradF x‖ ^ 2 := rfl

/-- Nonnegativity of `rennalaMvrLyapunov` whenever `fStar` is a global lower bound of `f` and
`0 ≤ γ / (2 * p)`. -/
theorem rennalaMvrLyapunov_nonneg {f : E → ℝ} {gradF : E → E} {fStar γ p : ℝ}
    (hlb : HasLowerBound f fStar) (hγ : 0 ≤ γ) (hp : 0 < p) (x g : E) :
    0 ≤ rennalaMvrLyapunov f gradF fStar γ p x g := by
  rw [rennalaMvrLyapunov_def]
  have hf : 0 ≤ f x - fStar := sub_nonneg.2 (hlb x)
  have hcoeff : 0 ≤ γ / (2 * p) := div_nonneg hγ (by positivity)
  have hsq : 0 ≤ ‖g - gradF x‖ ^ 2 := sq_nonneg _
  positivity

end LyapunovDef

section SmoothIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_add_sq_le_two_mul {u v : E} : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have h3 := sq_nonneg ‖u - v‖
  linarith

private lemma memLp_two_gradF_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) {X : Ω → E}
    (hX_sm : StronglyMeasurable X) (hX : MemLp X 2 P) (x₀ : E) :
    MemLp (fun ω ↦ gradF (X ω)) 2 P := by
  have hsm : StronglyMeasurable (fun ω ↦ gradF (X ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hX_sm
  have hsub_mem : MemLp (fun ω ↦ X ω - x₀) 2 P := hX.sub (memLp_const x₀)
  have hdom : MemLp (fun ω ↦ ‖gradF x₀‖ + L * ‖X ω - x₀‖) 2 P :=
    (memLp_const ‖gradF x₀‖).add (hsub_mem.norm.const_mul L)
  refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ‖gradF (X ω)‖ = ‖gradF x₀ + (gradF (X ω) - gradF x₀)‖ := by abel_nf
    _ ≤ ‖gradF x₀‖ + ‖gradF (X ω) - gradF x₀‖ := norm_add_le _ _
    _ ≤ ‖gradF x₀‖ + L * ‖X ω - x₀‖ := by gcongr; exact hsmooth.lipschitz (X ω) x₀

private lemma integrable_obj_sub_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (fStar : ℝ) {X : Ω → E}
    (hX_sm : StronglyMeasurable X) (hX : MemLp X 2 P) (x₀ : E) :
    Integrable (fun ω ↦ f (X ω) - fStar) P := by
  have hsm : StronglyMeasurable (fun ω ↦ f (X ω) - fStar) :=
    (hsmooth.continuous.comp_stronglyMeasurable hX_sm).sub stronglyMeasurable_const
  have hsub_mem : MemLp (fun ω ↦ X ω - x₀) 2 P := hX.sub (memLp_const x₀)
  have hdom : Integrable
      (fun ω ↦ |f x₀ - fStar| + ‖gradF x₀‖ * ‖X ω - x₀‖ + (L / 2) * ‖X ω - x₀‖ ^ 2) P :=
    ((integrable_const |f x₀ - fStar|).add
      ((hsub_mem.norm.integrable one_le_two).const_mul ‖gradF x₀‖)).add
      ((hsub_mem.integrable_norm_pow two_ne_zero).const_mul (L / 2))
  refine hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsand := hsmooth.abs_sub_sub_inner_le x₀ (X ω)
  have hcs := abs_real_inner_le_norm (gradF x₀) (X ω - x₀)
  have hdecomp : f (X ω) - fStar =
      (f x₀ - fStar) + ⟪gradF x₀, X ω - x₀⟫ + (f (X ω) - f x₀ - ⟪gradF x₀, X ω - x₀⟫) := by ring
  rw [Real.norm_eq_abs, hdecomp]
  calc |(f x₀ - fStar) + ⟪gradF x₀, X ω - x₀⟫ + (f (X ω) - f x₀ - ⟪gradF x₀, X ω - x₀⟫)|
      ≤ |(f x₀ - fStar) + ⟪gradF x₀, X ω - x₀⟫| + |f (X ω) - f x₀ - ⟪gradF x₀, X ω - x₀⟫| :=
        abs_add_le _ _
    _ ≤ |f x₀ - fStar| + |⟪gradF x₀, X ω - x₀⟫| + |f (X ω) - f x₀ - ⟪gradF x₀, X ω - x₀⟫| := by
        linarith [abs_add_le (f x₀ - fStar) ⟪gradF x₀, X ω - x₀⟫]
    _ ≤ |f x₀ - fStar| + ‖gradF x₀‖ * ‖X ω - x₀‖ + (L / 2) * ‖X ω - x₀‖ ^ 2 := by linarith

end SmoothIntegrability

section PrefixHelpers

private def mvrPrefixState {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B₀ B : ℕ}
    (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E) :
    (k : ℕ) → (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ) → E × E
  | 0, pref => (x₀, rennalaMvrInitG stochGrad x₀ pref.1)
  | k + 1, pref =>
    let st := mvrPrefixState stochGrad γ p x₀ k (pref.1, fun i ↦ pref.2 i.castSucc)
    let xNext := mvrStepX γ st.1 st.2
    (xNext, rennalaMvrStepG stochGrad p st.1 xNext st.2 (pref.2 (Fin.last k)))

private lemma rennalaMvrState_eq_mvrPrefixState {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B₀ B : ℕ} (stochGrad : E → Ξ → E) (γ p : ℝ) (x₀ : E)
    (initBatch : Fin B₀ → Ξ) (batches : ℕ → Fin B → Ξ) (k : ℕ) :
    rennalaMvrState stochGrad γ p x₀ initBatch batches k =
      mvrPrefixState stochGrad γ p x₀ k (initBatch, fun i : Fin k ↦ batches i) := by
  induction k with
  | zero => rw [rennalaMvrState_zero]; rfl
  | succ k ih =>
    rw [rennalaMvrState_succ, ih]
    simp only [mvrPrefixState, Fin.val_castSucc, Fin.val_last]

private lemma stronglyMeasurable_finset_sum_fn {Ω ι F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → Ω → F}
    (hf : ∀ i ∈ s, StronglyMeasurable (f i)) : StronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i :=
    funext fun ω ↦ (Finset.sum_apply ω s f).symm
  exact heq ▸ Finset.stronglyMeasurable_sum s hf

private lemma stronglyMeasurable_mvrPrefixState {E Ξ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {B₀ B : ℕ} {stochGrad : E → Ξ → E}
    (hmeas : StronglyMeasurable (Function.uncurry stochGrad)) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    StronglyMeasurable (mvrPrefixState (B₀ := B₀) (B := B) stochGrad γ p x₀ k) := by
  induction k with
  | zero =>
    refine stronglyMeasurable_const.prodMk ?_
    simp_rw [rennalaMvrInitG_def]
    exact (stronglyMeasurable_finset_sum_fn Finset.univ fun j _ ↦
      hmeas.of_uncurry_left.comp_measurable
        ((measurable_pi_apply j).comp measurable_fst)).const_smul (B₀ : ℝ)⁻¹
  | succ k ih =>
    have hprev : Measurable (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦
        (pref.1, fun i : Fin k ↦ pref.2 i.castSucc)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
        (measurable_pi_apply i.castSucc).comp
          (measurable_snd : Measurable (Prod.snd : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) → _)))
    have hst := ih.comp_measurable hprev
    have hx := hst.fst
    have hg := hst.snd
    have hxNext : StronglyMeasurable (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦
        mvrStepX γ (mvrPrefixState stochGrad γ p x₀ k (pref.1, fun i ↦ pref.2 i.castSucc)).1
          (mvrPrefixState stochGrad γ p x₀ k (pref.1, fun i ↦ pref.2 i.castSucc)).2) := by
      simp_rw [mvrStepX_def]; exact hx.sub (hg.const_smul γ)
    have hlast : ∀ j : Fin B, Measurable
        (fun pref : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) ↦ pref.2 (Fin.last k) j) :=
      fun j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
    have hbatch (u : (Fin B₀ → Ξ) × (Fin (k + 1) → Fin B → Ξ) → E) (hu : StronglyMeasurable u) :
        StronglyMeasurable (fun pref ↦ (B : ℝ)⁻¹ • ∑ j : Fin B,
          stochGrad (u pref) (pref.2 (Fin.last k) j)) :=
      (stronglyMeasurable_finset_sum_fn Finset.univ fun j _ ↦
        (hmeas.comp_measurable (hu.measurable.prodMk (hlast j)) :
          StronglyMeasurable fun pref ↦ stochGrad (u pref) (pref.2 (Fin.last k) j))).const_smul
        (B : ℝ)⁻¹
    refine hxNext.prodMk ?_
    simp_rw [rennalaMvrStepG_def]
    exact (hbatch _ hxNext).add ((hg.sub (hbatch _ hx)).const_smul (1 - p))

private lemma memLp_two_minibatch_avg_pi {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Ξ] {B : ℕ} {μ : Measure Ξ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ}
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ) (y : E) :
    MemLp (fun batch : Fin B → Ξ ↦ (B : ℝ)⁻¹ • ∑ j : Fin B, stochGrad y (batch j)) 2
      (Measure.pi (fun _ : Fin B ↦ μ)) := by
  have := hubv.isProbabilityMeasure
  exact (memLp_finsetSum Finset.univ fun j _ ↦
    (measurePreserving_eval (fun _ : Fin B ↦ μ) j).hasLaw.memLp_fun_comp
      (hubv.memLp y)).const_smul (B : ℝ)⁻¹

private lemma integral_minibatch_avg_pi {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Ξ] {B : ℕ} {μ : Measure Ξ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {σ : ℝ} (hB : 1 ≤ B)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ) (y : E) :
    ∫ batch : Fin B → Ξ, (B : ℝ)⁻¹ • ∑ j : Fin B, stochGrad y (batch j)
      ∂Measure.pi (fun _ : Fin B ↦ μ) = gradF y := by
  have := hubv.isProbabilityMeasure
  let μB := Measure.pi (fun _ : Fin B ↦ μ)
  have hmem : ∀ j : Fin B, Integrable (fun batch : Fin B → Ξ ↦ stochGrad y (batch j)) μB :=
    fun j ↦ ((measurePreserving_eval (fun _ : Fin B ↦ μ) j).hasLaw.memLp_fun_comp
      (hubv.memLp y)).integrable one_le_two
  have hterm : ∀ j : Fin B, ∫ batch : Fin B → Ξ, stochGrad y (batch j) ∂μB = gradF y := fun j ↦ by
    rw [show (fun batch : Fin B → Ξ ↦ stochGrad y (batch j)) = stochGrad y ∘ (fun b ↦ b j) from rfl,
      (measurePreserving_eval (fun _ : Fin B ↦ μ) j).hasLaw.integral_comp
        (hubv.stronglyMeasurable_apply y).aestronglyMeasurable, hubv.unbiased y]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  rw [integral_smul, integral_finsetSum _ fun j _ ↦ hmem j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hBpos.ne', one_smul]

end PrefixHelpers

section TrajectoryIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]

/-- Integrability of the squared exact gradient norm along the Rennala MVR trajectory. -/
theorem integrable_norm_gradF_rennalaMvrX_sq {B₀ B : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2)
      (rennalaMvrSampleMeasure μ B₀ B) := by
  have := hubv.isProbabilityMeasure
  exact (memLp_two_gradF_comp (hasLipschitzGrad_of_isMeanSquaredSmooth hf hubv hmss)
    (stronglyMeasurable_rennalaMvrX hubv.stronglyMeasurable_uncurry γ p x₀ k)
    (memLp_two_rennalaMvrX hubv hmss γ p x₀ k) x₀).integrable_norm_pow two_ne_zero

/-- Integrability of the squared estimator error `‖g^k - ∇f(x^k)‖ ^ 2` along Rennala MVR. -/
theorem integrable_norm_rennalaMvrG_sub_gradF_sq {B₀ B : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {σ Lbar : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k -
        gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2)
      (rennalaMvrSampleMeasure μ B₀ B) := by
  have := hubv.isProbabilityMeasure
  have hgrad : MemLp (fun ω ↦ gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)) 2
      (rennalaMvrSampleMeasure μ B₀ B) :=
    memLp_two_gradF_comp (hasLipschitzGrad_of_isMeanSquaredSmooth hf hubv hmss)
      (stronglyMeasurable_rennalaMvrX hubv.stronglyMeasurable_uncurry γ p x₀ k)
      (memLp_two_rennalaMvrX hubv hmss γ p x₀ k) x₀
  exact ((memLp_two_rennalaMvrG hubv hmss γ p x₀ k).sub hgrad).integrable_norm_pow two_ne_zero

/-- Integrability of `f(x^k) - fStar` along the Rennala MVR trajectory. -/
theorem integrable_obj_sub_rennalaMvrX {B₀ B : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {fStar σ Lbar : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    Integrable (fun ω ↦ f (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) - fStar)
      (rennalaMvrSampleMeasure μ B₀ B) := by
  have := hubv.isProbabilityMeasure
  exact integrable_obj_sub_comp (hasLipschitzGrad_of_isMeanSquaredSmooth hf hubv hmss) fStar
    (stronglyMeasurable_rennalaMvrX hubv.stronglyMeasurable_uncurry γ p x₀ k)
    (memLp_two_rennalaMvrX hubv hmss γ p x₀ k) x₀

/-- Integrability of the Rennala MVR Lyapunov potential `Ψ_k(ω)` under `rennalaMvrSampleMeasure`. -/
theorem integrable_rennalaMvrLyapunov {B₀ B : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {fStar σ Lbar : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (γ p : ℝ) (x₀ : E) (k : ℕ) :
    Integrable (fun ω ↦ rennalaMvrLyapunov f gradF fStar γ p
        (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) (rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k))
      (rennalaMvrSampleMeasure μ B₀ B) := by
  simp_rw [rennalaMvrLyapunov_def]
  exact (integrable_obj_sub_rennalaMvrX hf hubv hmss γ p x₀ k).add
    ((integrable_norm_rennalaMvrG_sub_gradF_sq hf hubv hmss γ p x₀ k).const_mul (γ / (2 * p)))

end TrajectoryIntegrability

section LyapunovAndConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]

/-! ### One-step variance recursion -/

private lemma conditional_variance_step_pi_le {B : ℕ} {μ : Measure Ξ} {gradF : E → E}
    {stochGrad : E → Ξ → E} {σ Lbar p : ℝ} (hB : 1 ≤ B)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x xNext g : E) :
    ∫ batch : Fin B → Ξ, ‖rennalaMvrStepG stochGrad p x xNext g batch - gradF xNext‖ ^ 2
        ∂Measure.pi (fun _ : Fin B ↦ μ) ≤
      (1 - p) ^ 2 * ‖g - gradF x‖ ^ 2 + 2 * p ^ 2 * σ ^ 2 / B +
        (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) * ‖xNext - x‖ ^ 2 := by
  have := hubv.isProbabilityMeasure
  let μB := Measure.pi (fun _ : Fin B ↦ μ)
  let avg (y : E) (batch : Fin B → Ξ) : E := (B : ℝ)⁻¹ • ∑ j : Fin B, stochGrad y (batch j)
  let a (batch : Fin B → Ξ) : E := avg xNext batch - gradF xNext
  let b (batch : Fin B → Ξ) : E := avg xNext batch - gradF xNext + gradF x - avg x batch
  let v : E := (1 - p) • (g - gradF x)
  let u (batch : Fin B → Ξ) : E := p • a batch + (1 - p) • b batch
  have hdecomp : ∀ batch : Fin B → Ξ,
      rennalaMvrStepG stochGrad p x xNext g batch - gradF xNext = v + u batch := fun batch ↦ by
    rw [rennalaMvrStepG_def]
    simp only [v, u, a, b, avg, smul_add, smul_sub, sub_smul, one_smul]
    abel
  have ha_mem : MemLp a 2 μB :=
    (memLp_two_minibatch_avg_pi hubv xNext).sub (memLp_const (gradF xNext))
  have hb_mem : MemLp b 2 μB :=
    (((memLp_two_minibatch_avg_pi hubv xNext).sub (memLp_const (gradF xNext))).add
      (memLp_const (gradF x))).sub (memLp_two_minibatch_avg_pi hubv x)
  have hu_mem : MemLp u 2 μB := (ha_mem.const_smul p).add (hb_mem.const_smul (1 - p))
  have ha_int : Integrable a μB := ha_mem.integrable one_le_two
  have hb_int : Integrable b μB := hb_mem.integrable one_le_two
  have hu_int : Integrable u μB := hu_mem.integrable one_le_two
  have ha_zero : ∫ batch, a batch ∂μB = 0 := by
    change ∫ batch, (avg xNext batch - gradF xNext) ∂μB = 0
    rw [integral_sub ((memLp_two_minibatch_avg_pi hubv xNext).integrable one_le_two)
      (integrable_const _), integral_minibatch_avg_pi hB hubv xNext, integral_const, probReal_univ,
      one_smul, sub_self]
  have hb_zero : ∫ batch, b batch ∂μB = 0 := by
    have hsplit : ∀ batch, b batch = a batch - (avg x batch - gradF x) := fun batch ↦ by
      simp only [a, b]; abel
    simp_rw [hsplit]
    have hx_sub_int : Integrable (fun batch ↦ avg x batch - gradF x) μB :=
      ((memLp_two_minibatch_avg_pi hubv x).integrable one_le_two).sub (integrable_const _)
    rw [integral_sub ha_int hx_sub_int, ha_zero, zero_sub,
      integral_sub ((memLp_two_minibatch_avg_pi hubv x).integrable one_le_two) (integrable_const _),
      integral_minibatch_avg_pi hB hubv x, integral_const, probReal_univ, one_smul, sub_self,
      neg_zero]
  have hu_zero : ∫ batch, u batch ∂μB = 0 := by
    change ∫ batch, (p • a batch + (1 - p) • b batch) ∂μB = 0
    rw [integral_add (f := fun batch ↦ p • a batch) (g := fun batch ↦ (1 - p) • b batch)
        (ha_int.smul p) (hb_int.smul (1 - p)),
      integral_smul, integral_smul, ha_zero, hb_zero, smul_zero, smul_zero, add_zero]
  have horth : ∫ batch, ‖v + u batch‖ ^ 2 ∂μB = ‖v‖ ^ 2 + ∫ batch, ‖u batch‖ ^ 2 ∂μB := by
    have hpt : ∀ batch, ‖v + u batch‖ ^ 2 = (‖v‖ ^ 2 + 2 * ⟪v, u batch⟫) + ‖u batch‖ ^ 2 :=
      fun batch ↦ by linarith [norm_add_sq_real v (u batch)]
    have hinner_int : Integrable (fun batch ↦ ⟪v, u batch⟫) μB := by
      have h : Integrable (fun batch ↦ ⟪u batch, v⟫) μB := hu_int.inner_const v
      simpa only [real_inner_comm v] using h
    have hinner_zero : ∫ batch, ⟪v, u batch⟫ ∂μB = 0 := by
      rw [integral_inner hu_int v, hu_zero, inner_zero_right]
    simp_rw [hpt]
    rw [integral_add (f := fun batch ↦ ‖v‖ ^ 2 + 2 * ⟪v, u batch⟫) (g := fun batch ↦ ‖u batch‖ ^ 2)
        ((integrable_const _).add (hinner_int.const_mul 2))
        (hu_mem.integrable_norm_pow two_ne_zero),
      integral_add (f := fun _ ↦ ‖v‖ ^ 2) (g := fun batch ↦ 2 * ⟪v, u batch⟫)
        (integrable_const _) (hinner_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, hinner_zero, mul_zero, add_zero]
  have hu_le : ∫ batch, ‖u batch‖ ^ 2 ∂μB ≤
      (2 * p ^ 2) * (∫ batch, ‖a batch‖ ^ 2 ∂μB) +
        (2 * (1 - p) ^ 2) * (∫ batch, ‖b batch‖ ^ 2 ∂μB) := by
    have hpt : ∀ batch, ‖u batch‖ ^ 2 ≤
        2 * p ^ 2 * ‖a batch‖ ^ 2 + 2 * (1 - p) ^ 2 * ‖b batch‖ ^ 2 := fun batch ↦ by
      calc ‖u batch‖ ^ 2 ≤ 2 * ‖p • a batch‖ ^ 2 + 2 * ‖(1 - p) • b batch‖ ^ 2 :=
            norm_add_sq_le_two_mul
        _ = 2 * p ^ 2 * ‖a batch‖ ^ 2 + 2 * (1 - p) ^ 2 * ‖b batch‖ ^ 2 := by
            simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have ha_sq := ha_mem.integrable_norm_pow two_ne_zero
    have hb_sq := hb_mem.integrable_norm_pow two_ne_zero
    calc ∫ batch, ‖u batch‖ ^ 2 ∂μB
        ≤ ∫ batch, (2 * p ^ 2 * ‖a batch‖ ^ 2 + 2 * (1 - p) ^ 2 * ‖b batch‖ ^ 2) ∂μB :=
          integral_mono (hu_mem.integrable_norm_pow two_ne_zero)
            ((ha_sq.const_mul _).add (hb_sq.const_mul _)) hpt
      _ = (2 * p ^ 2) * (∫ batch, ‖a batch‖ ^ 2 ∂μB) +
            (2 * (1 - p) ^ 2) * (∫ batch, ‖b batch‖ ^ 2 ∂μB) := by
          rw [integral_add (f := fun batch ↦ 2 * p ^ 2 * ‖a batch‖ ^ 2)
              (g := fun batch ↦ 2 * (1 - p) ^ 2 * ‖b batch‖ ^ 2)
              (ha_sq.const_mul _) (hb_sq.const_mul _),
            integral_const_mul, integral_const_mul]
  have hvar : ∫ batch, ‖a batch‖ ^ 2 ∂μB ≤ σ ^ 2 / B := minibatch_variance_pi_le hB hubv xNext
  have hsim : ∫ batch, ‖b batch‖ ^ 2 ∂μB ≤ (Lbar ^ 2 / B) * ‖xNext - x‖ ^ 2 :=
    minibatch_expected_similarity_pi_le hB hubv hmss x xNext
  have hv_norm : ‖v‖ ^ 2 = (1 - p) ^ 2 * ‖g - gradF x‖ ^ 2 := by
    simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hdecomp]
  rw [horth, hv_norm]
  have h1 : 2 * p ^ 2 * ∫ batch, ‖a batch‖ ^ 2 ∂μB ≤ 2 * p ^ 2 * σ ^ 2 / B := by
    have := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 2 * p ^ 2)
    linarith [show 2 * p ^ 2 * (σ ^ 2 / B) = 2 * p ^ 2 * σ ^ 2 / B by ring]
  have h2 : 2 * (1 - p) ^ 2 * ∫ batch, ‖b batch‖ ^ 2 ∂μB ≤
      (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) * ‖xNext - x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsim (by positivity : (0 : ℝ) ≤ 2 * (1 - p) ^ 2)
    linarith [show 2 * (1 - p) ^ 2 * ((Lbar ^ 2 / B) * ‖xNext - x‖ ^ 2) =
      (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) * ‖xNext - x‖ ^ 2 by ring]
  linarith

/-- One-step variance recursion for the Rennala MVR gradient estimator:
`𝔼[‖g^{k+1} - ∇f(x^{k+1})‖²] ≤ (1 - p)² 𝔼[‖g^k - ∇f(x^k)‖²] + 2 p² σ² / B +
  (2 (1 - p)² Lbar² / B) 𝔼[‖x^{k+1} - x^k‖²]`. -/
theorem rennalaMvr_one_step_variance_le {B₀ B : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {σ Lbar γ p : ℝ}
    (hB : 1 ≤ B) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x₀ : E) (k : ℕ) :
    ∫ ω, ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
        gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1))‖ ^ 2
        ∂rennalaMvrSampleMeasure μ B₀ B ≤
      (1 - p) ^ 2 * (∫ ω, ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k -
          gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure μ B₀ B) +
        2 * p ^ 2 * σ ^ 2 / B +
        (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) *
          (∫ ω, ‖rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
            rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k‖ ^ 2
            ∂rennalaMvrSampleMeasure μ B₀ B) := by
  have := hubv.isProbabilityMeasure
  let P := rennalaMvrSampleMeasure μ B₀ B
  let μB := Measure.pi (fun _ : Fin B ↦ μ)
  let proj : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) → (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ) :=
    fun ω ↦ (ω.1, fun i : Fin k ↦ ω.2 i)
  have hproj_meas : Measurable proj :=
    measurable_fst.prodMk (Measurable.of_eval fun i : Fin k ↦
      (measurable_pi_apply (i : ℕ)).comp measurable_snd)
  have hbatch_meas : Measurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ ω.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hpair_meas : Measurable (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦ (proj ω, ω.2 k)) :=
    hproj_meas.prodMk hbatch_meas
  let Ppref := P.map proj
  have hPpref_prob : IsProbabilityMeasure Ppref :=
    ⟨by rw [Measure.map_apply hproj_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_prod : P.map (fun ω ↦ (proj ω, ω.2 k)) = Ppref.prod μB := by
    rw [(indepFun_prefix_batch_rennalaMvrSampleMeasure μ B₀ B k).map_prod_eq_prod_map_map
      hproj_meas.aemeasurable hbatch_meas.aemeasurable,
      (hasLaw_batch_rennalaMvrSampleMeasure μ B₀ B k).map_eq]
  let st := mvrPrefixState (B₀ := B₀) (B := B) stochGrad γ p x₀ k
  have hst_sm : StronglyMeasurable st :=
    stronglyMeasurable_mvrPrefixState hubv.stronglyMeasurable_uncurry γ p x₀ k
  let xk (pref : (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ)) : E := (st pref).1
  let gk (pref : (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ)) : E := (st pref).2
  let xNext (pref : (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ)) : E := mvrStepX γ (xk pref) (gk pref)
  have hxk_sm : StronglyMeasurable xk := hst_sm.fst
  have hgk_sm : StronglyMeasurable gk := hst_sm.snd
  have hxNext_sm : StronglyMeasurable xNext := by
    simp_rw [xNext, mvrStepX_def]; exact hxk_sm.sub (hgk_sm.const_smul γ)
  have hsmooth := hasLipschitzGrad_of_isMeanSquaredSmooth hf hubv hmss
  let F : ((Fin B₀ → Ξ) × (Fin k → Fin B → Ξ)) × (Fin B → Ξ) → ℝ := fun q ↦
    ‖rennalaMvrStepG stochGrad p (xk q.1) (xNext q.1) (gk q.1) q.2 - gradF (xNext q.1)‖ ^ 2
  have hF_sm : StronglyMeasurable F := by
    have hbatch_sm (u : (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ) → E) (hu : StronglyMeasurable u) :
        StronglyMeasurable (fun q : ((Fin B₀ → Ξ) × (Fin k → Fin B → Ξ)) × (Fin B → Ξ) ↦
          (B : ℝ)⁻¹ • ∑ j : Fin B, stochGrad (u q.1) (q.2 j)) :=
      (stronglyMeasurable_finset_sum_fn Finset.univ fun j _ ↦
        (hubv.stronglyMeasurable_uncurry.comp_measurable
          ((hu.measurable.comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp measurable_snd)))).const_smul (B : ℝ)⁻¹
    have hgNext_sm : StronglyMeasurable
        (fun q : ((Fin B₀ → Ξ) × (Fin k → Fin B → Ξ)) × (Fin B → Ξ) ↦
          rennalaMvrStepG stochGrad p (xk q.1) (xNext q.1) (gk q.1) q.2) := by
      simp_rw [rennalaMvrStepG_def]
      exact (hbatch_sm xNext hxNext_sm).add
        (((hgk_sm.comp_measurable measurable_fst).sub (hbatch_sm xk hxk_sm)).const_smul (1 - p))
    exact (hgNext_sm.sub
      (hsmooth.continuous_grad.comp_stronglyMeasurable
        (hxNext_sm.comp_measurable measurable_fst))).norm.pow 2
  have hcomp_eq : ∀ ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ),
      ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
        gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1))‖ ^ 2 =
      F (proj ω, ω.2 k) := fun ω ↦ by
    simp only [F, xk, gk, xNext, st, rennalaMvrG_succ, rennalaMvrX_succ,
      rennalaMvrX_def, rennalaMvrG_def, rennalaMvrState_eq_mvrPrefixState, proj]
  have hF_int_map : Integrable F (Ppref.prod μB) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hF_sm.aestronglyMeasurable hpair_meas.aemeasurable).2
      ((integrable_norm_rennalaMvrG_sub_gradF_sq hf hubv hmss γ p x₀ (k + 1)).congr
        (Filter.Eventually.of_forall hcomp_eq))
  have hlhs_fubini : ∫ ω, ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
        gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1))‖ ^ 2 ∂P =
      ∫ pref, (∫ batch, F (pref, batch) ∂μB) ∂Ppref := by
    simp_rw [hcomp_eq]
    rw [← integral_map hpair_meas.aemeasurable hF_sm.aestronglyMeasurable, hmap_prod,
      integral_prod F hF_int_map]
  let G : (Fin B₀ → Ξ) × (Fin k → Fin B → Ξ) → ℝ := fun pref ↦
    (1 - p) ^ 2 * ‖gk pref - gradF (xk pref)‖ ^ 2 + 2 * p ^ 2 * σ ^ 2 / B +
      (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) * ‖xNext pref - xk pref‖ ^ 2
  have herr_sm : StronglyMeasurable (fun pref ↦ ‖gk pref - gradF (xk pref)‖ ^ 2) :=
    (hgk_sm.sub (hsmooth.continuous_grad.comp_stronglyMeasurable hxk_sm)).norm.pow 2
  have hstep_sm : StronglyMeasurable (fun pref ↦ ‖xNext pref - xk pref‖ ^ 2) :=
    (hxNext_sm.sub hxk_sm).norm.pow 2
  have herr_comp : ∀ ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ),
      ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k -
        gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2 =
      ‖gk (proj ω) - gradF (xk (proj ω))‖ ^ 2 := fun ω ↦ by
    simp only [xk, gk, st, rennalaMvrX_def, rennalaMvrG_def,
      rennalaMvrState_eq_mvrPrefixState, proj]
  have hstep_comp : ∀ ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ),
      ‖rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
        rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k‖ ^ 2 =
      ‖xNext (proj ω) - xk (proj ω)‖ ^ 2 := fun ω ↦ by
    simp only [xk, gk, xNext, st, rennalaMvrX_succ, rennalaMvrX_def,
      rennalaMvrG_def, rennalaMvrState_eq_mvrPrefixState, proj]
  have hstep_int_P : Integrable (fun ω ↦ ‖rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
      rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k‖ ^ 2) P :=
    ((memLp_two_rennalaMvrX hubv hmss γ p x₀ (k + 1)).sub
      (memLp_two_rennalaMvrX hubv hmss γ p x₀ k)).integrable_norm_pow two_ne_zero
  have herr_int_pref : Integrable (fun pref ↦ ‖gk pref - gradF (xk pref)‖ ^ 2) Ppref :=
    (integrable_map_measure herr_sm.aestronglyMeasurable hproj_meas.aemeasurable).2
      ((integrable_norm_rennalaMvrG_sub_gradF_sq hf hubv hmss γ p x₀ k).congr
        (Filter.Eventually.of_forall herr_comp))
  have hstep_int_pref : Integrable (fun pref ↦ ‖xNext pref - xk pref‖ ^ 2) Ppref :=
    (integrable_map_measure hstep_sm.aestronglyMeasurable hproj_meas.aemeasurable).2
      (hstep_int_P.congr (Filter.Eventually.of_forall hstep_comp))
  have hG_int : Integrable G Ppref :=
    ((herr_int_pref.const_mul _).add (integrable_const _)).add (hstep_int_pref.const_mul _)
  have hle_pref : ∫ pref, (∫ batch, F (pref, batch) ∂μB) ∂Ppref ≤ ∫ pref, G pref ∂Ppref :=
    integral_mono hF_int_map.integral_prod_left hG_int fun pref ↦
      conditional_variance_step_pi_le hB hubv hmss (xk pref) (xNext pref) (gk pref)
  have hG_eval : ∫ pref, G pref ∂Ppref =
      (1 - p) ^ 2 * (∫ ω, ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k -
          gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2 ∂P) +
        2 * p ^ 2 * σ ^ 2 / B +
        (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) *
          (∫ ω, ‖rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1) -
            rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k‖ ^ 2 ∂P) := by
    change ∫ pref, (((1 - p) ^ 2 * ‖gk pref - gradF (xk pref)‖ ^ 2 + 2 * p ^ 2 * σ ^ 2 / B) +
      (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) * ‖xNext pref - xk pref‖ ^ 2) ∂Ppref = _
    rw [integral_add
        (f := fun pref ↦ (1 - p) ^ 2 * ‖gk pref - gradF (xk pref)‖ ^ 2 + 2 * p ^ 2 * σ ^ 2 / B)
        (g := fun pref ↦ (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) * ‖xNext pref - xk pref‖ ^ 2)
        ((herr_int_pref.const_mul _).add (integrable_const _)) (hstep_int_pref.const_mul _),
      integral_add (f := fun pref ↦ (1 - p) ^ 2 * ‖gk pref - gradF (xk pref)‖ ^ 2)
        (g := fun _ ↦ 2 * p ^ 2 * σ ^ 2 / B) (herr_int_pref.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    simp_rw [herr_comp, hstep_comp]
    rw [integral_map hproj_meas.aemeasurable herr_sm.aestronglyMeasurable,
      integral_map hproj_meas.aemeasurable hstep_sm.aestronglyMeasurable]
  exact (hlhs_fubini.trans_le hle_pref).trans_eq hG_eval

/-! ### One-step Lyapunov descent and general iteration bound -/

private lemma step_coeff_nonneg {Lbar γ p : ℝ} {B : ℕ} (hL : 0 < Lbar) (hB : 1 ≤ B)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / Real.sqrt (p * B)))) :
    0 ≤ 1 / (2 * γ) - Lbar / 2 - γ * (1 - p) ^ 2 * Lbar ^ 2 / (p * B) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hpB : 0 < p * (B : ℝ) := mul_pos hp0 hBpos
  have hsqrt : 0 < Real.sqrt (p * (B : ℝ)) := Real.sqrt_pos.2 hpB
  set r : ℝ := (1 - p) / Real.sqrt (p * (B : ℝ))
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.2 hp1) hsqrt.le
  have hden : 0 < 2 * Lbar * (1 + r) := by positivity
  have hprod : 2 * γ * Lbar * (1 + r) ≤ 1 := by
    have h := (le_div_iff₀ hden).1 hγ
    linarith
  have h1 : 2 * γ * Lbar ≤ 1 := by
    have : 0 ≤ 2 * γ * Lbar * r := by positivity
    linarith
  have h2 : 2 * γ * Lbar * r ≤ 1 := by
    have : 0 ≤ 2 * γ * Lbar := by positivity
    linarith
  have hL_half : Lbar / 2 ≤ 1 / (4 * γ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * γ)]; linarith
  have hsq : (2 * γ * Lbar * r) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * γ * Lbar) hr]
  have hr2 : r ^ 2 = (1 - p) ^ 2 / (p * (B : ℝ)) := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt hpB.le]
  have hquad_le : 4 * γ ^ 2 * Lbar ^ 2 * (1 - p) ^ 2 / (p * (B : ℝ)) ≤ 1 := by
    have heq : (2 * γ * Lbar * r) ^ 2 = 4 * γ ^ 2 * Lbar ^ 2 * (1 - p) ^ 2 / (p * (B : ℝ)) := by
      rw [mul_pow, hr2]; ring
    linarith
  have hvar_le : γ * (1 - p) ^ 2 * Lbar ^ 2 / (p * (B : ℝ)) ≤ 1 / (4 * γ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * γ)]
    have heq : γ * (1 - p) ^ 2 * Lbar ^ 2 / (p * (B : ℝ)) * (4 * γ) =
        4 * γ ^ 2 * Lbar ^ 2 * (1 - p) ^ 2 / (p * (B : ℝ)) := by ring
    linarith
  have hsum : 1 / (2 * γ) = 1 / (4 * γ) + 1 / (4 * γ) := by field_simp [hγ0.ne']; ring
  linarith

/-- One-step expected Lyapunov descent for Rennala MVR under the stepsize condition
`γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / √(p * B)))`. -/
theorem rennalaMvr_lyapunov_descent {B₀ B : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {fStar σ Lbar γ p : ℝ}
    (hB : 1 ≤ B) (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / Real.sqrt (p * B))))
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x₀ : E) (k : ℕ) :
    ∫ ω, rennalaMvrLyapunov f gradF fStar γ p
        (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1))
        (rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 (k + 1)) ∂rennalaMvrSampleMeasure μ B₀ B ≤
      ∫ ω, rennalaMvrLyapunov f gradF fStar γ p
        (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)
        (rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) ∂rennalaMvrSampleMeasure μ B₀ B -
      (γ / 2) * ∫ ω, ‖gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2
        ∂rennalaMvrSampleMeasure μ B₀ B +
      γ * p * σ ^ 2 / B := by
  have := hubv.isProbabilityMeasure
  let P := rennalaMvrSampleMeasure μ B₀ B
  let xk (ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ)) := rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k
  let gk (ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ)) := rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k
  let xNext (ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ)) := rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 (k + 1)
  let gNext (ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ)) := rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 (k + 1)
  have hsmooth := hasLipschitzGrad_of_isMeanSquaredSmooth hf hubv hmss
  have hpt : ∀ ω, f (xNext ω) - fStar ≤
      (f (xk ω) - fStar) - (γ / 2) * ‖gradF (xk ω)‖ ^ 2 -
        (1 / (2 * γ) - Lbar / 2) * ‖xNext ω - xk ω‖ ^ 2 +
        (γ / 2) * ‖gk ω - gradF (xk ω)‖ ^ 2 := fun ω ↦ by
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (xk ω) (xNext ω)
    have hdiff : xNext ω - xk ω = -(γ • gk ω) := by
      simp only [xNext, xk, gk, rennalaMvrX_succ, mvrStepX_def]; abel
    have hnorm_diff : ‖xNext ω - xk ω‖ ^ 2 = γ ^ 2 * ‖gk ω‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ0.le, mul_pow]
    have hinner : ⟪gradF (xk ω), xNext ω - xk ω⟫ = -(γ * ⟪gk ω, gradF (xk ω)⟫) := by
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_comm (gk ω) (gradF (xk ω))]
    have hsq := norm_sub_sq_real (gk ω) (gradF (xk ω))
    have hsub : (1 / (2 * γ) - Lbar / 2) * ‖xNext ω - xk ω‖ ^ 2 =
        (γ / 2) * ‖gk ω‖ ^ 2 - (Lbar / 2) * ‖xNext ω - xk ω‖ ^ 2 := by
      rw [sub_mul, hnorm_diff]; field_simp [hγ0.ne']
    have hgsq : (γ / 2) * ‖gk ω - gradF (xk ω)‖ ^ 2 =
        (γ / 2) * ‖gk ω‖ ^ 2 - γ * ⟪gk ω, gradF (xk ω)⟫ + (γ / 2) * ‖gradF (xk ω)‖ ^ 2 := by
      rw [hsq]; ring
    linarith
  have hfk_int := integrable_obj_sub_rennalaMvrX (B₀ := B₀) (B := B) (fStar := fStar)
    hf hubv hmss γ p x₀ k
  have hfNext_int := integrable_obj_sub_rennalaMvrX (B₀ := B₀) (B := B) (fStar := fStar)
    hf hubv hmss γ p x₀ (k + 1)
  have hgrad_int := integrable_norm_gradF_rennalaMvrX_sq (B₀ := B₀) (B := B)
    hf hubv hmss γ p x₀ k
  have herr_int := integrable_norm_rennalaMvrG_sub_gradF_sq (B₀ := B₀) (B := B)
    hf hubv hmss γ p x₀ k
  have herrNext_int := integrable_norm_rennalaMvrG_sub_gradF_sq (B₀ := B₀) (B := B)
    hf hubv hmss γ p x₀ (k + 1)
  have hstep_int : Integrable (fun ω ↦ ‖xNext ω - xk ω‖ ^ 2) P :=
    ((memLp_two_rennalaMvrX hubv hmss γ p x₀ (k + 1)).sub
      (memLp_two_rennalaMvrX hubv hmss γ p x₀ k)).integrable_norm_pow two_ne_zero
  have hdesc_int : ∫ ω, (f (xNext ω) - fStar) ∂P ≤
      (∫ ω, (f (xk ω) - fStar) ∂P) - (γ / 2) * (∫ ω, ‖gradF (xk ω)‖ ^ 2 ∂P) -
        (1 / (2 * γ) - Lbar / 2) * (∫ ω, ‖xNext ω - xk ω‖ ^ 2 ∂P) +
        (γ / 2) * (∫ ω, ‖gk ω - gradF (xk ω)‖ ^ 2 ∂P) := by
    have hrhs_int : Integrable (fun ω ↦ ((f (xk ω) - fStar) - (γ / 2) * ‖gradF (xk ω)‖ ^ 2 -
        (1 / (2 * γ) - Lbar / 2) * ‖xNext ω - xk ω‖ ^ 2) +
        (γ / 2) * ‖gk ω - gradF (xk ω)‖ ^ 2) P :=
      ((hfk_int.sub (hgrad_int.const_mul _)).sub (hstep_int.const_mul _)).add
        (herr_int.const_mul _)
    have hmono := integral_mono hfNext_int hrhs_int hpt
    rw [integral_add (f := fun ω ↦ (f (xk ω) - fStar) - (γ / 2) * ‖gradF (xk ω)‖ ^ 2 -
          (1 / (2 * γ) - Lbar / 2) * ‖xNext ω - xk ω‖ ^ 2)
          (g := fun ω ↦ (γ / 2) * ‖gk ω - gradF (xk ω)‖ ^ 2)
          ((hfk_int.sub (hgrad_int.const_mul _)).sub (hstep_int.const_mul _))
          (herr_int.const_mul _),
        integral_sub (f := fun ω ↦ (f (xk ω) - fStar) - (γ / 2) * ‖gradF (xk ω)‖ ^ 2)
          (g := fun ω ↦ (1 / (2 * γ) - Lbar / 2) * ‖xNext ω - xk ω‖ ^ 2)
          (hfk_int.sub (hgrad_int.const_mul _)) (hstep_int.const_mul _),
        integral_sub (f := fun ω ↦ f (xk ω) - fStar) (g := fun ω ↦ (γ / 2) * ‖gradF (xk ω)‖ ^ 2)
          hfk_int (hgrad_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hvar := rennalaMvr_one_step_variance_le (B₀ := B₀) (B := B) (γ := γ) (p := p)
    hB hf hubv hmss x₀ k
  have hcoeff_pos : 0 ≤ γ / (2 * p) := div_nonneg hγ0.le (by positivity)
  have hvar_scaled := mul_le_mul_of_nonneg_left hvar hcoeff_pos
  have hlyap_next : ∫ ω, rennalaMvrLyapunov f gradF fStar γ p (xNext ω) (gNext ω) ∂P =
      (∫ ω, (f (xNext ω) - fStar) ∂P) +
        (γ / (2 * p)) * ∫ ω, ‖gNext ω - gradF (xNext ω)‖ ^ 2 ∂P := by
    simp_rw [rennalaMvrLyapunov_def]
    rw [integral_add (f := fun ω ↦ f (xNext ω) - fStar)
        (g := fun ω ↦ (γ / (2 * p)) * ‖gNext ω - gradF (xNext ω)‖ ^ 2)
        hfNext_int (herrNext_int.const_mul _), integral_const_mul]
  have hlyap_k : ∫ ω, rennalaMvrLyapunov f gradF fStar γ p (xk ω) (gk ω) ∂P =
      (∫ ω, (f (xk ω) - fStar) ∂P) + (γ / (2 * p)) * ∫ ω, ‖gk ω - gradF (xk ω)‖ ^ 2 ∂P := by
    simp_rw [rennalaMvrLyapunov_def]
    rw [integral_add (f := fun ω ↦ f (xk ω) - fStar)
        (g := fun ω ↦ (γ / (2 * p)) * ‖gk ω - gradF (xk ω)‖ ^ 2)
        hfk_int (herr_int.const_mul _), integral_const_mul]
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hstep_nonneg : 0 ≤ ∫ ω, ‖xNext ω - xk ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have herr_nonneg : 0 ≤ ∫ ω, ‖gk ω - gradF (xk ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep_c := step_coeff_nonneg hmss.pos hB hp0 hp1 hγ0 hγ
  have hterm_step : 0 ≤ (1 / (2 * γ) - Lbar / 2 - γ * (1 - p) ^ 2 * Lbar ^ 2 / (p * B)) *
      ∫ ω, ‖xNext ω - xk ω‖ ^ 2 ∂P := mul_nonneg hstep_c hstep_nonneg
  have hterm_err : ((γ / 2) + (γ / (2 * p)) * (1 - p) ^ 2) *
      ∫ ω, ‖gk ω - gradF (xk ω)‖ ^ 2 ∂P ≤
      (γ / (2 * p)) * ∫ ω, ‖gk ω - gradF (xk ω)‖ ^ 2 ∂P := by
    refine mul_le_mul_of_nonneg_right ?_ herr_nonneg
    have heq : γ / 2 + γ / (2 * p) * (1 - p) ^ 2 = (γ / (2 * p)) * (p + (1 - p) ^ 2) := by
      field_simp [hp0.ne']
    rw [heq]
    nlinarith [mul_nonneg hp0.le (sub_nonneg.2 hp1)]
  have hscale_eq : γ / (2 * p) * (2 * p ^ 2 * σ ^ 2 / B) = γ * p * σ ^ 2 / B := by
    field_simp [hp0.ne', hBpos.ne']
  have hstep_eq : γ / (2 * p) * (2 * (1 - p) ^ 2 * Lbar ^ 2 / B) =
      γ * (1 - p) ^ 2 * Lbar ^ 2 / (p * B) := by
    field_simp [hp0.ne', hBpos.ne']
  change ∫ ω, rennalaMvrLyapunov f gradF fStar γ p (xNext ω) (gNext ω) ∂P ≤
    (∫ ω, rennalaMvrLyapunov f gradF fStar γ p (xk ω) (gk ω) ∂P) -
      (γ / 2) * (∫ ω, ‖gradF (xk ω)‖ ^ 2 ∂P) + γ * p * σ ^ 2 / B
  rw [hlyap_next, hlyap_k]
  nlinarith

/-- General iteration complexity bound for Rennala MVR: for every `1 ≤ B₀`, `1 ≤ B`, `1 ≤ K`,
`0 < p ≤ 1`, and stepsize `0 < γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / √(p * B)))`,
`(K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, 𝔼[‖∇f(x^k)‖²] ≤
  2 * Δ / (γ * K) + 2 * p * σ² / B + (1 / (p * K)) * (2 * σ² / B₀)`. -/
theorem rennalaMvr_avg_grad_norm_sq_le {B₀ B K : ℕ} {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {fStar σ Lbar γ p : ℝ}
    (hB₀ : 1 ≤ B₀) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / Real.sqrt (p * B))))
    (hlb : HasLowerBound f fStar)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar) (x₀ : E) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure μ B₀ B ≤
      2 * initialGap f x₀ fStar / (γ * K) + 2 * p * σ ^ 2 / B +
        (1 / (p * K)) * (2 * σ ^ 2 / B₀) := by
  have := hubv.isProbabilityMeasure
  let P := rennalaMvrSampleMeasure μ B₀ B
  let Ψ : ℕ → ℝ := fun k ↦ ∫ ω, rennalaMvrLyapunov f gradF fStar γ p
    (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k) (rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 k) ∂P
  let G : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 k)‖ ^ 2 ∂P
  have hstep : ∀ k, (γ / 2) * G k ≤ (Ψ k - Ψ (k + 1)) + γ * p * σ ^ 2 / B := fun k ↦ by
    have h := rennalaMvr_lyapunov_descent (B₀ := B₀) (B := B) (fStar := fStar)
      hB hp0 hp1 hγ0 hγ hf hubv hmss x₀ k
    linarith
  have hsum : (γ / 2) * ∑ k ∈ Finset.range K, G k ≤ Ψ 0 - Ψ K + (K : ℝ) * (γ * p * σ ^ 2 / B) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range K, (γ / 2) * G k
        ≤ ∑ k ∈ Finset.range K, ((Ψ k - Ψ (k + 1)) + γ * p * σ ^ 2 / B) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (∑ k ∈ Finset.range K, (Ψ k - Ψ (k + 1))) + ∑ _k ∈ Finset.range K, (γ * p * σ ^ 2 / B) :=
          Finset.sum_add_distrib
      _ = (Ψ 0 - Ψ K) + (K : ℝ) * (γ * p * σ ^ 2 / B) := by
          rw [Finset.sum_range_sub' Ψ K, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hΨK_nonneg : 0 ≤ Ψ K :=
    integral_nonneg fun ω ↦ rennalaMvrLyapunov_nonneg hlb hγ0.le hp0 _ _
  have hinit_var : ∫ ω, ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 0 -
      gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0)‖ ^ 2 ∂P ≤ σ ^ 2 / B₀ := by
    let φ : (Fin B₀ → Ξ) → ℝ := fun init ↦
      ‖(B₀ : ℝ)⁻¹ • (∑ j : Fin B₀, stochGrad x₀ (init j)) - gradF x₀‖ ^ 2
    have hφ_sm : StronglyMeasurable φ :=
      (((stronglyMeasurable_finset_sum_fn Finset.univ fun j _ ↦
        (hubv.stronglyMeasurable_apply x₀).comp_measurable (measurable_pi_apply j)).const_smul
        (B₀ : ℝ)⁻¹).sub stronglyMeasurable_const).norm.pow 2
    have hpt : (fun ω : (Fin B₀ → Ξ) × (ℕ → Fin B → Ξ) ↦
        ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 0 -
          gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0)‖ ^ 2) = φ ∘ Prod.fst := by
      ext ω
      simp only [Function.comp_apply, φ, rennalaMvrG_zero, rennalaMvrX_zero, rennalaMvrInitG_def]
    rw [hpt, (hasLaw_initBatch_rennalaMvrSampleMeasure μ B₀ B).integral_comp
      hφ_sm.aestronglyMeasurable]
    exact minibatch_variance_pi_le hB₀ hubv x₀
  have hΨ0_le : Ψ 0 ≤ initialGap f x₀ fStar + (γ / (2 * p)) * (σ ^ 2 / B₀) := by
    have h0_eq : Ψ 0 = initialGap f x₀ fStar + (γ / (2 * p)) *
        ∫ ω, ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 0 -
          gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0)‖ ^ 2 ∂P := by
      have hf0_int := integrable_obj_sub_rennalaMvrX (B₀ := B₀) (B := B) (fStar := fStar)
        hf hubv hmss γ p x₀ 0
      have hg0_int := integrable_norm_rennalaMvrG_sub_gradF_sq (B₀ := B₀) (B := B)
        hf hubv hmss γ p x₀ 0
      change ∫ ω, rennalaMvrLyapunov f gradF fStar γ p
          (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0)
          (rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 0) ∂P = _
      simp_rw [rennalaMvrLyapunov_def]
      rw [integral_add
          (f := fun ω ↦ f (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0) - fStar)
          (g := fun ω ↦ (γ / (2 * p)) * ‖rennalaMvrG stochGrad γ p x₀ ω.1 ω.2 0 -
            gradF (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0)‖ ^ 2)
          hf0_int (hg0_int.const_mul (γ / (2 * p))),
        integral_const_mul]
      have hf0_val : ∫ ω, (f (rennalaMvrX stochGrad γ p x₀ ω.1 ω.2 0) - fStar) ∂P =
          initialGap f x₀ fStar := by
        simp_rw [rennalaMvrX_zero]
        rw [integral_const, probReal_univ, one_smul, initialGap_def]
      rw [hf0_val]
    rw [h0_eq]
    have hcoeff : 0 ≤ γ / (2 * p) := div_nonneg hγ0.le (by positivity)
    linarith [mul_le_mul_of_nonneg_left hinit_var hcoeff]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hB₀pos : (0 : ℝ) < B₀ := Nat.cast_pos.2 (by omega)
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hdiv_pos : 0 < (γ / 2) * (K : ℝ) := by positivity
  have htotal : (γ / 2) * ∑ k ∈ Finset.range K, G k ≤
      initialGap f x₀ fStar + (γ / (2 * p)) * (σ ^ 2 / B₀) + (K : ℝ) * (γ * p * σ ^ 2 / B) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left htotal (inv_nonneg.2 hdiv_pos.le)
  have hlhs : ((γ / 2) * (K : ℝ))⁻¹ * ((γ / 2) * ∑ k ∈ Finset.range K, G k) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G k := by
    field_simp [hγ0.ne', hKpos.ne']
  have hrhs : ((γ / 2) * (K : ℝ))⁻¹ *
      (initialGap f x₀ fStar + (γ / (2 * p)) * (σ ^ 2 / B₀) + (K : ℝ) * (γ * p * σ ^ 2 / B)) =
      2 * initialGap f x₀ fStar / (γ * K) + 2 * p * σ ^ 2 / B +
        (1 / (p * K)) * (σ ^ 2 / B₀) := by
    field_simp [hγ0.ne', hKpos.ne', hp0.ne', hBpos.ne', hB₀pos.ne']
    ring
  have hinit_extra : (1 / (p * K)) * (σ ^ 2 / B₀) ≤ (1 / (p * K)) * (2 * σ ^ 2 / B₀) := by
    have h0 : 0 ≤ (1 / (p * K)) * (σ ^ 2 / B₀) := by positivity
    have h2 : (1 / (p * K)) * (2 * σ ^ 2 / B₀) = 2 * ((1 / (p * K)) * (σ ^ 2 / B₀)) := by ring
    linarith
  linarith

/-! ### Tuned iteration complexity and oracle complexity -/

/-- Tuned iteration complexity of Rennala MVR: with `γ = 1 / (4 * Lbar)`, `p = √ε / σ`,
`B = ⌈6 * σ / √ε⌉₊`, `B₀ = ⌈6 * σ² / ε⌉₊`, and `K ≥ 24 * Δ * Lbar / ε + σ / √ε`, the average
expected squared gradient norm is at most `ε`. -/
theorem rennalaMvr_iteration_complexity {μ : Measure Ξ} {f : E → ℝ}
    {gradF : E → E} {stochGrad : E → Ξ → E} {fStar σ Lbar ε : ℝ} {x₀ : E} {K : ℕ}
    (hlb : HasLowerBound f fStar)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar)
    (hε : 0 < ε) (hεσ : ε < σ ^ 2) (hεΔ : ε < 2 * Lbar * initialGap f x₀ fStar)
    (hK : 24 * initialGap f x₀ fStar * Lbar / ε + σ / Real.sqrt ε ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradF (rennalaMvrX (B₀ := ⌈6 * σ ^ 2 / ε⌉₊) (B := ⌈6 * σ / Real.sqrt ε⌉₊)
            stochGrad (1 / (4 * Lbar)) (Real.sqrt ε / σ) x₀ ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure μ ⌈6 * σ ^ 2 / ε⌉₊ ⌈6 * σ / Real.sqrt ε⌉₊ ≤ ε := by
  have hσ_pos : 0 < σ := by
    rcases hubv.sigma_nonneg.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_pow two_ne_zero] at hεσ; linarith
    · exact hpos
  have hL : 0 < Lbar := hmss.pos
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsqrt_lt : Real.sqrt ε < σ := by
    rw [← Real.sqrt_sq hσ_pos.le]; exact Real.sqrt_lt_sqrt hε.le hεσ
  have hΔ_pos : 0 < initialGap f x₀ fStar := by nlinarith
  set γ : ℝ := 1 / (4 * Lbar)
  set p : ℝ := Real.sqrt ε / σ
  set B₀ : ℕ := ⌈6 * σ ^ 2 / ε⌉₊
  set B : ℕ := ⌈6 * σ / Real.sqrt ε⌉₊
  have hp0 : 0 < p := div_pos hsqrt_pos hσ_pos
  have hp1 : p ≤ 1 := (div_le_one hσ_pos).2 hsqrt_lt.le
  have hγ0 : 0 < γ := by positivity
  have hB₀_ge : 6 * σ ^ 2 / ε ≤ B₀ := Nat.le_ceil _
  have hB_ge : 6 * σ / Real.sqrt ε ≤ B := Nat.le_ceil _
  have hB₀_pos : 1 ≤ B₀ := Nat.ceil_pos.2 (by positivity)
  have hB_pos : 1 ≤ B := Nat.ceil_pos.2 (by positivity)
  have hK_ge_one : 1 ≤ K := by
    have hgt : (1 : ℝ) < K := by
      have h1 : 0 < 24 * initialGap f x₀ fStar * Lbar / ε := by positivity
      have h2 : 1 < σ / Real.sqrt ε := (one_lt_div hsqrt_pos).2 hsqrt_lt
      linarith
    exact_mod_cast hgt.le
  have hpB_ge : (6 : ℝ) ≤ p * B := by
    calc (6 : ℝ) = p * (6 * σ / Real.sqrt ε) := by
          dsimp only [p]; field_simp [hσ_pos.ne', hsqrt_pos.ne']
      _ ≤ p * B := mul_le_mul_of_nonneg_left hB_ge hp0.le
  have hsqrt_pB_ge : 1 ≤ Real.sqrt (p * B) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hratio_le : (1 - p) / Real.sqrt (p * B) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hγ_cond : γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / Real.sqrt (p * B))) := by
    dsimp only [γ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have hmain := rennalaMvr_avg_grad_norm_sq_le hB₀_pos hB_pos hK_ge_one hp0 hp1 hγ0 hγ_cond
    hlb hf hubv hmss x₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hterm1 : 2 * initialGap f x₀ fStar / (γ * K) ≤ ε / 3 := by
    have hK1 : 24 * initialGap f x₀ fStar * Lbar / ε ≤ K := by
      have : 0 < σ / Real.sqrt ε := by positivity
      linarith
    have hK1' : 24 * initialGap f x₀ fStar * Lbar ≤ (K : ℝ) * ε := (div_le_iff₀ hε).1 hK1
    rw [div_le_iff₀ (mul_pos hγ0 hKpos)]
    have heq : ε / 3 * (γ * K) = ((K : ℝ) * ε) / (12 * Lbar) := by dsimp only [γ]; ring
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < 12 * Lbar)]
    linarith
  have hterm2 : 2 * p * σ ^ 2 / B ≤ ε / 3 := by
    have hBpos' : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
    rw [div_le_iff₀ hBpos']
    have hmul : ε / 3 * (6 * σ / Real.sqrt ε) ≤ ε / 3 * B :=
      mul_le_mul_of_nonneg_left hB_ge (by positivity)
    have heq : ε / 3 * (6 * σ / Real.sqrt ε) = 2 * p * σ ^ 2 := by
      dsimp only [p]
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      field_simp [hσ_pos.ne', hsqrt_pos.ne']
      nlinarith
    linarith
  have hterm3 : (1 / (p * K)) * (2 * σ ^ 2 / B₀) ≤ ε / 3 := by
    have hB₀pos' : (0 : ℝ) < B₀ := Nat.cast_pos.2 (by omega)
    have hK2 : σ / Real.sqrt ε ≤ K := by
      have : 0 < 24 * initialGap f x₀ fStar * Lbar / ε := by positivity
      linarith
    have hpK : 1 ≤ p * K := by
      have heq : p * (σ / Real.sqrt ε) = 1 := by
        dsimp only [p]; field_simp [hσ_pos.ne', hsqrt_pos.ne']
      calc (1 : ℝ) = p * (σ / Real.sqrt ε) := heq.symm
        _ ≤ p * K := mul_le_mul_of_nonneg_left hK2 hp0.le
    have hinv_le : 1 / (p * K) ≤ 1 := (div_le_one (by positivity)).2 hpK
    have hinit_le : 2 * σ ^ 2 / B₀ ≤ ε / 3 := by
      rw [div_le_iff₀ hB₀pos']
      have hmul : ε / 3 * (6 * σ ^ 2 / ε) ≤ ε / 3 * B₀ :=
        mul_le_mul_of_nonneg_left hB₀_ge (by positivity)
      have heq : ε / 3 * (6 * σ ^ 2 / ε) = 2 * σ ^ 2 := by field_simp [hε.ne']; ring
      linarith
    have hinit_nonneg : 0 ≤ 2 * σ ^ 2 / B₀ := by positivity
    calc (1 / (p * K)) * (2 * σ ^ 2 / B₀) ≤ 1 * (2 * σ ^ 2 / B₀) :=
          mul_le_mul_of_nonneg_right hinv_le hinit_nonneg
      _ = 2 * σ ^ 2 / B₀ := one_mul _
      _ ≤ ε / 3 := hinit_le
  linarith

end LyapunovAndConvergence

section ComplexityBounds

/-- Oracle complexity corollary: with the tuned parameters of `rennalaMvr_iteration_complexity`,
the total number of stochastic gradient evaluations `B₀ + 2 * B * K` satisfies the exact
universal-constant bound `≤ 336 * (Lbar * Δ * σ / (ε * √ε) + σ² / ε)`. -/
theorem rennalaMvr_oracle_complexity_le {Lbar Δ σ ε : ℝ}
    (hL : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε) (hεσ : ε < σ ^ 2) (hεΔ : ε < 2 * Lbar * Δ) :
    ((⌈6 * σ ^ 2 / ε⌉₊ +
        2 * ⌈6 * σ / Real.sqrt ε⌉₊ * ⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ : ℕ) : ℝ) ≤
      336 * (Lbar * Δ * σ / (ε * Real.sqrt ε) + σ ^ 2 / ε) := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsqrt_lt : Real.sqrt ε < σ := by
    rw [← Real.sqrt_sq hσ.le]; exact Real.sqrt_lt_sqrt hε.le hεσ
  have hΔ_pos : 0 < Δ := by nlinarith
  have h1_lt_sig_sqrt : 1 < σ / Real.sqrt ε := (one_lt_div hsqrt_pos).2 hsqrt_lt
  have h1_lt_sig_sq : 1 < σ ^ 2 / ε := (one_lt_div hε).2 hεσ
  have hB₀_le : (⌈6 * σ ^ 2 / ε⌉₊ : ℝ) ≤ 7 * (σ ^ 2 / ε) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 6 * σ ^ 2 / ε by positivity)
    have heq : 6 * σ ^ 2 / ε = 6 * (σ ^ 2 / ε) := by ring
    linarith
  have hB_le : (⌈6 * σ / Real.sqrt ε⌉₊ : ℝ) ≤ 7 * (σ / Real.sqrt ε) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 6 * σ / Real.sqrt ε by positivity)
    have heq : 6 * σ / Real.sqrt ε = 6 * (σ / Real.sqrt ε) := by ring
    linarith
  have hK_le : (⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ : ℝ) ≤
      24 * (Δ * Lbar / ε) + 2 * (σ / Real.sqrt ε) := by
    have hlt := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 24 * Δ * Lbar / ε + σ / Real.sqrt ε by positivity)
    have heq : 24 * Δ * Lbar / ε = 24 * (Δ * Lbar / ε) := by ring
    linarith
  have hprod : 2 * (⌈6 * σ / Real.sqrt ε⌉₊ : ℝ) *
      (⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ : ℝ) ≤
      2 * (7 * (σ / Real.sqrt ε)) * (24 * (Δ * Lbar / ε) + 2 * (σ / Real.sqrt ε)) := by
    gcongr
  have hsq_sqrt : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hexp : 2 * (7 * (σ / Real.sqrt ε)) * (24 * (Δ * Lbar / ε) + 2 * (σ / Real.sqrt ε)) =
      336 * (Lbar * Δ * σ / (ε * Real.sqrt ε)) + 28 * (σ ^ 2 / ε) := by
    field_simp [hε.ne', hsqrt_pos.ne']
    nlinarith
  have hsig_sq_pos : 0 ≤ σ ^ 2 / ε := by positivity
  push_cast
  linarith

end ComplexityBounds

/-! ### Parallel time complexity under fixed worker speeds -/

section FixedTimeComplexity

/-- Worst-case elapsed parallel time upper bound `2 * T(B₀) + 4 * K * T(B)` for Rennala MVR
initialization (`B₀` single gradients) and `K` iterations (`B` gradient pairs per iteration). -/
def rennalaMvrElapsedTimeBound {n : ℕ} [NeZero n] (τ : Fin n → ℝ) (B₀ B K : ℕ) : ℝ :=
  2 * parallelBatchTime τ B₀ + 4 * K * parallelBatchTime τ B

/-- Defining formula for `Papers.arxiv_2605_08871.rennalaMvrElapsedTimeBound`. -/
theorem rennalaMvrElapsedTimeBound_def {n : ℕ} [NeZero n] (τ : Fin n → ℝ) (B₀ B K : ℕ) :
    rennalaMvrElapsedTimeBound τ B₀ B K =
      2 * parallelBatchTime τ B₀ + 4 * K * parallelBatchTime τ B := rfl

@[simp, grind =]
theorem rennalaMvrElapsedTimeBound_apply {n : ℕ} [NeZero n] (τ : Fin n → ℝ) (B₀ B K : ℕ) :
    rennalaMvrElapsedTimeBound τ B₀ B K =
      2 * parallelBatchTime τ B₀ + 4 * K * parallelBatchTime τ B := rfl

/-- Constant-factor upper bound on `rennalaMvrElapsedTimeBound` for the tuned Rennala MVR
parameters:
`2 * T(B₀) + 4 * K * T(B) ≤ 1152 * ((Lbar * Δ / ε + σ / √ε) * T(σ / √ε) + T(σ² / ε))`. -/
theorem rennalaMvrElapsedTimeBound_le {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {Lbar Δ σ ε : ℝ} (hτ : IsFixedComputationModel τ)
    (hL : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε) (hεσ : ε < σ ^ 2) (hεΔ : ε < 2 * Lbar * Δ) :
    rennalaMvrElapsedTimeBound τ ⌈6 * σ ^ 2 / ε⌉₊ ⌈6 * σ / Real.sqrt ε⌉₊
        ⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ ≤
      1152 * ((Lbar * Δ / ε + σ / Real.sqrt ε) * parallelBatchTime τ (σ / Real.sqrt ε) +
        parallelBatchTime τ (σ ^ 2 / ε)) := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsqrt_lt : Real.sqrt ε < σ := by
    rw [← Real.sqrt_sq hσ.le]; exact Real.sqrt_lt_sqrt hε.le hεσ
  have hΔ_pos : 0 < Δ := by nlinarith
  have h1_lt_sig_sqrt : 1 < σ / Real.sqrt ε := (one_lt_div hsqrt_pos).2 hsqrt_lt
  have hTB₀ : parallelBatchTime τ (⌈6 * σ ^ 2 / ε⌉₊ : ℝ) ≤
      12 * parallelBatchTime τ (σ ^ 2 / ε) := by
    calc parallelBatchTime τ (⌈6 * σ ^ 2 / ε⌉₊ : ℝ)
        ≤ 2 * parallelBatchTime τ (6 * σ ^ 2 / ε) :=
          parallelBatchTime_ceil_le (by positivity) hτ.pos
      _ = 2 * parallelBatchTime τ (6 * (σ ^ 2 / ε)) := by ring_nf
      _ ≤ 2 * (6 * parallelBatchTime τ (σ ^ 2 / ε)) := by
          gcongr
          exact parallelBatchTime_mul_le_of_one_le hτ.pos (by norm_num)
      _ = 12 * parallelBatchTime τ (σ ^ 2 / ε) := by ring
  have hTB : parallelBatchTime τ (⌈6 * σ / Real.sqrt ε⌉₊ : ℝ) ≤
      12 * parallelBatchTime τ (σ / Real.sqrt ε) := by
    calc parallelBatchTime τ (⌈6 * σ / Real.sqrt ε⌉₊ : ℝ)
        ≤ 2 * parallelBatchTime τ (6 * σ / Real.sqrt ε) :=
          parallelBatchTime_ceil_le (by positivity) hτ.pos
      _ = 2 * parallelBatchTime τ (6 * (σ / Real.sqrt ε)) := by ring_nf
      _ ≤ 2 * (6 * parallelBatchTime τ (σ / Real.sqrt ε)) := by
          gcongr
          exact parallelBatchTime_mul_le_of_one_le hτ.pos (by norm_num)
      _ = 12 * parallelBatchTime τ (σ / Real.sqrt ε) := by ring
  have hK_le : (⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ : ℝ) ≤
      24 * (Lbar * Δ / ε + σ / Real.sqrt ε) := by
    have hlt := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 24 * Δ * Lbar / ε + σ / Real.sqrt ε by positivity)
    have heq : 24 * Δ * Lbar / ε = 24 * (Lbar * Δ / ε) := by ring
    linarith
  have hTB_nonneg : 0 ≤ parallelBatchTime τ (σ / Real.sqrt ε) :=
    parallelBatchTime_nonneg hτ.pos (by positivity)
  have hTB_ceil_nonneg : 0 ≤ parallelBatchTime τ (⌈6 * σ / Real.sqrt ε⌉₊ : ℝ) :=
    parallelBatchTime_nonneg hτ.pos (Nat.cast_nonneg _)
  have hTB₀_nonneg : 0 ≤ parallelBatchTime τ (σ ^ 2 / ε) :=
    parallelBatchTime_nonneg hτ.pos (by positivity)
  have hK_nonneg : (0 : ℝ) ≤ ⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ := Nat.cast_nonneg _
  have hterm2 : 4 * (⌈24 * Δ * Lbar / ε + σ / Real.sqrt ε⌉₊ : ℝ) *
      parallelBatchTime τ (⌈6 * σ / Real.sqrt ε⌉₊ : ℝ) ≤
      4 * (24 * (Lbar * Δ / ε + σ / Real.sqrt ε)) *
        (12 * parallelBatchTime τ (σ / Real.sqrt ε)) := by
    gcongr
  rw [rennalaMvrElapsedTimeBound_def]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]

/-- Exact fixed-time complexity theorem for Rennala MVR: under the assumptions and tuned
parameters of `rennalaMvr_iteration_complexity` and `IsFixedComputationModel τ`, any
`K ≥ 24 * Δ * Lbar / ε + σ / √ε` achieves `ε`-stationarity, initialization collects at least `B₀`
fresh gradients within `2 * T(B₀)` seconds, and each iteration collects at least `B` fresh gradient
pairs within `4 * T(B)` seconds. -/
theorem rennalaMvr_time_complexity_exact {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {μ : Measure Ξ} {f : E → ℝ} {gradF : E → E} {stochGrad : E → Ξ → E}
    {fStar σ Lbar ε : ℝ} {x₀ : E} {K : ℕ}
    (hlb : HasLowerBound f fStar)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar)
    (hε : 0 < ε) (hεσ : ε < σ ^ 2) (hεΔ : ε < 2 * Lbar * initialGap f x₀ fStar)
    (hτ : IsFixedComputationModel τ)
    (hK : 24 * initialGap f x₀ fStar * Lbar / ε + σ / Real.sqrt ε ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradF (rennalaMvrX (B₀ := ⌈6 * σ ^ 2 / ε⌉₊) (B := ⌈6 * σ / Real.sqrt ε⌉₊)
            stochGrad (1 / (4 * Lbar)) (Real.sqrt ε / σ) x₀ ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure μ ⌈6 * σ ^ 2 / ε⌉₊ ⌈6 * σ / Real.sqrt ε⌉₊ ≤ ε ∧
      ⌈6 * σ ^ 2 / ε⌉₊ ≤
        ∑ i : Fin n, freshWorkerGrads τ (2 * parallelBatchTime τ ⌈6 * σ ^ 2 / ε⌉₊) i ∧
      ⌈6 * σ / Real.sqrt ε⌉₊ ≤
        ∑ i : Fin n, freshWorkerGrads (fun j ↦ 2 * τ j)
          (4 * parallelBatchTime τ ⌈6 * σ / Real.sqrt ε⌉₊) i := by
  have hσ_pos : 0 < σ := by
    rcases hubv.sigma_nonneg.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_pow two_ne_zero] at hεσ; linarith
    · exact hpos
  have hB₀ : 1 ≤ ⌈6 * σ ^ 2 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hB : 1 ≤ ⌈6 * σ / Real.sqrt ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  exact ⟨rennalaMvr_iteration_complexity hlb hf hubv hmss hε hεσ hεΔ hK,
    le_sum_freshWorkerGrads_two_mul_parallelBatchTime hτ.pos hB₀,
    le_sum_freshWorkerGrads_two_mul_four_mul_parallelBatchTime hτ.pos hB⟩

/-- Main parallel time complexity theorem for Rennala MVR: combines `ε`-stationarity,
initialization and per-iteration fresh batch collection bounds, and the explicit constant-factor
time bound
`rennalaMvrElapsedTimeBound τ B₀ B K ≤ 1152 * ((Lbar * Δ / ε + σ / √ε) * T(σ / √ε) + T(σ² / ε))`. -/
theorem rennalaMvr_time_complexity {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {μ : Measure Ξ} {f : E → ℝ} {gradF : E → E} {stochGrad : E → Ξ → E}
    {fStar σ Lbar ε : ℝ} {x₀ : E}
    (hlb : HasLowerBound f fStar)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar)
    (hε : 0 < ε) (hεσ : ε < σ ^ 2) (hεΔ : ε < 2 * Lbar * initialGap f x₀ fStar)
    (hτ : IsFixedComputationModel τ) :
    let B₀ := ⌈6 * σ ^ 2 / ε⌉₊
    let B := ⌈6 * σ / Real.sqrt ε⌉₊
    let K := ⌈24 * initialGap f x₀ fStar * Lbar / ε + σ / Real.sqrt ε⌉₊
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradF (rennalaMvrX (B₀ := B₀) (B := B)
            stochGrad (1 / (4 * Lbar)) (Real.sqrt ε / σ) x₀ ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure μ B₀ B ≤ ε ∧
      B₀ ≤ ∑ i : Fin n, freshWorkerGrads τ (2 * parallelBatchTime τ B₀) i ∧
      B ≤ ∑ i : Fin n, freshWorkerGrads (fun j ↦ 2 * τ j) (4 * parallelBatchTime τ B) i ∧
      rennalaMvrElapsedTimeBound τ B₀ B K ≤
        1152 * ((Lbar * initialGap f x₀ fStar / ε + σ / Real.sqrt ε) *
            parallelBatchTime τ (σ / Real.sqrt ε) +
          parallelBatchTime τ (σ ^ 2 / ε)) := by
  have hσ_pos : 0 < σ := by
    rcases hubv.sigma_nonneg.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_pow two_ne_zero] at hεσ; linarith
    · exact hpos
  have hexact := rennalaMvr_time_complexity_exact hlb hf hubv hmss hε hεσ hεΔ hτ (Nat.le_ceil _)
  exact ⟨hexact.1, hexact.2.1, hexact.2.2,
    rennalaMvrElapsedTimeBound_le hτ hmss.pos hσ_pos hε hεσ hεΔ⟩

end FixedTimeComplexity

/-! ### Universal computation model time complexity -/

section UniversalTimeComplexity

/-- Finiteness of `universalMvrTime` is downward closed in the iteration index. -/
theorem universalMvrTime_lt_top_of_le {n : ℕ} {rate : Fin n → ℝ → ℝ} {B₀ B j K : ℕ}
    (hfin : universalMvrTime rate B₀ B K < ⊤) (hj : j ≤ K) :
    universalMvrTime rate B₀ B j < ⊤ := by
  induction K with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact hfin
  | succ k ih =>
    rcases hj.eq_or_lt with rfl | hlt
    · exact hfin
    · have hk_lt : universalMvrTime rate B₀ B k < ⊤ := by
        by_contra htop
        have hEq : universalMvrTime rate B₀ B k = ⊤ := top_le_iff.1 (not_lt.1 htop)
        rw [universalMvrTime_succ_def, hEq] at hfin
        simp only [↓reduceIte, lt_self_iff_false] at hfin
      exact ih hk_lt (Nat.lt_succ_iff.1 hlt)

/-- Fixed-rate specialization: for `rate i _ = (τ i)⁻¹` under `IsFixedComputationModel τ`,
`universalMvrTime` is bounded above by `ENNReal.ofReal (rennalaMvrElapsedTimeBound τ B₀ B K)`. -/
theorem rennalaMvr_universal_time_const_inv_le {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    {B₀ B : ℕ} (hτ : IsFixedComputationModel τ) (hB₀ : 1 ≤ B₀) (hB : 1 ≤ B) (K : ℕ) :
    universalMvrTime (fun i _ ↦ (τ i)⁻¹) B₀ B K ≤
      ENNReal.ofReal (rennalaMvrElapsedTimeBound τ B₀ B K) := by
  rw [rennalaMvrElapsedTimeBound_def]
  exact universalMvrTime_const_inv_le hτ.pos hB₀ hB K

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]

/-- Time complexity of Rennala MVR under the universal computation model: for
`K = ⌈24 * Δ * Lbar / ε + σ / √ε⌉₊`, the iterates reach `ε`-stationarity within `K` iterations;
whenever `T_{\mathrm{MVR}}^K < ⊤` (which holds whenever cumulative processing capacity diverges),
initialization completes `≥ B₀` gradients by `T_{\mathrm{MVR}}^0` and each iteration `k < K`
completes `≥ B` gradient pairs over `[T_{\mathrm{MVR}}^k, T_{\mathrm{MVR}}^{k+1}]` with
`T_{\mathrm{MVR}}^0 ≤ ⋯ ≤ T_{\mathrm{MVR}}^K`. -/
theorem rennalaMvr_universal_time_complexity {n : ℕ} {rate : Fin n → ℝ → ℝ}
    {μ : Measure Ξ} {f : E → ℝ} {gradF : E → E} {stochGrad : E → Ξ → E}
    {fStar σ Lbar ε : ℝ} {x₀ : E}
    (hlb : HasLowerBound f fStar)
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hubv : IsUnbiasedBoundedVar μ gradF stochGrad σ)
    (hmss : IsMeanSquaredSmooth μ stochGrad Lbar)
    (hε : 0 < ε) (hεσ : ε < σ ^ 2) (hεΔ : ε < 2 * Lbar * initialGap f x₀ fStar)
    (hU : IsUniversalComputationModel rate) :
    let B₀ := ⌈6 * σ ^ 2 / ε⌉₊
    let B := ⌈6 * σ / Real.sqrt ε⌉₊
    let K := ⌈24 * initialGap f x₀ fStar * Lbar / ε + σ / Real.sqrt ε⌉₊
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradF (rennalaMvrX (B₀ := B₀) (B := B)
            stochGrad (1 / (4 * Lbar)) (Real.sqrt ε / σ) x₀ ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure μ B₀ B ≤ ε ∧
      (universalMvrTime rate B₀ B K < ⊤ →
        universalMvrTime rate B₀ B 0 ≠ ⊤ ∧
          B₀ ≤ ∑ i : Fin n,
            universalWorkerGrads rate 0 (universalMvrTime rate B₀ B 0).toReal i ∧
          ∀ k < K,
            universalMvrTime rate B₀ B k ≤ universalMvrTime rate B₀ B (k + 1) ∧
              universalMvrTime rate B₀ B (k + 1) ≠ ⊤ ∧
              B ≤ ∑ i : Fin n, universalWorkerPairs rate
                (universalMvrTime rate B₀ B k).toReal
                (universalMvrTime rate B₀ B (k + 1)).toReal i) ∧
      (Tendsto (fun t : ℝ ↦ ∑ i : Fin n, ∫ s in (0 : ℝ)..t, rate i s) atTop atTop →
        universalMvrTime rate B₀ B K < ⊤) := by
  refine ⟨rennalaMvr_iteration_complexity hlb hf hubv hmss hε hεσ hεΔ (Nat.le_ceil _),
    fun hfin ↦ ?_,
    fun hdiv ↦ universalMvrTime_lt_top_of_tendsto_atTop hU hdiv _ _ _⟩
  have h0 := universalMvrTime_zero_mem hU (universalMvrTime_lt_top_of_le hfin (Nat.zero_le _))
  refine ⟨h0.1, h0.2, fun k hk ↦ ?_⟩
  exact universalMvrTime_succ_mem hU (universalMvrTime_lt_top_of_le hfin (Nat.succ_le_of_lt hk))

end UniversalTimeComplexity

/-! ### Smoothness-limited stepsize round-complexity barrier -/

section StepsizeBarrier

/-- Smoothness-limited round-complexity barrier: any stepsize `0 < γ` satisfying
`γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / √(p * B)))` obeys `γ ≤ 1 / (2 * Lbar)` regardless of minibatch
size `B ≥ 1`; consequently any `K > 0` achieving `2 * Δ / (γ * K) ≤ ε / 3` must satisfy
`12 * Lbar * Δ / ε ≤ K`, which in the high-noise regime `√ε < σ` exceeds the lower-bound target
`12 * Lbar * Δ / (σ * √ε)` by a factor of `σ / √ε`. -/
theorem rennalaMvr_stepsize_round_barrier {Lbar Δ ε p γ : ℝ} {B : ℕ}
    (hL : 0 < Lbar) (hΔ : 0 < Δ) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hB : 1 ≤ B) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * Lbar * (1 + (1 - p) / Real.sqrt (p * B)))) :
    γ ≤ 1 / (2 * Lbar) ∧
      (∀ K : ℕ, 0 < K → 2 * Δ / (γ * K) ≤ ε / 3 → 12 * Lbar * Δ / ε ≤ K) ∧
      (∀ K : ℕ, 0 < K → 2 * Δ / (γ * K) ≤ ε / 3 → ∀ σ : ℝ, Real.sqrt ε < σ →
        (12 * σ / Real.sqrt ε) * (Lbar * Δ / (σ * Real.sqrt ε)) ≤ K ∧
          12 * Lbar * Δ / (σ * Real.sqrt ε) < K) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hsqrt_pB : 0 < Real.sqrt (p * B) := Real.sqrt_pos.2 (mul_pos hp0 hBpos)
  have hr_nonneg : 0 ≤ (1 - p) / Real.sqrt (p * B) := div_nonneg (sub_nonneg.2 hp1) hsqrt_pB.le
  have hγ_le : γ ≤ 1 / (2 * Lbar) :=
    hγ.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hK_bound : ∀ K : ℕ, 0 < K → 2 * Δ / (γ * K) ≤ ε / 3 → 12 * Lbar * Δ / ε ≤ K := by
    intro K hK hdesc
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have h1 : 2 * Δ ≤ ε / 3 * (γ * K) := (div_le_iff₀ (mul_pos hγ0 hKpos)).1 hdesc
    have h2 : γ * K ≤ (1 / (2 * Lbar)) * K := mul_le_mul_of_nonneg_right hγ_le hKpos.le
    have h3 : 2 * Δ ≤ ε / 3 * ((1 / (2 * Lbar)) * K) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [div_le_iff₀ hε]
    have h4 : 2 * Lbar * (2 * Δ) ≤ 2 * Lbar * (ε / 3 * ((1 / (2 * Lbar)) * K)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 2 * Lbar * (ε / 3 * ((1 / (2 * Lbar)) * K)) = ε * K / 3 := by
      field_simp [hL.ne']
    linarith
  refine ⟨hγ_le, hK_bound, fun K hK hdesc σ hσ ↦ ?_⟩
  have hsqrt_ε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hσ_pos : 0 < σ := hsqrt_ε.trans hσ
  have hfactor_eq : (12 * σ / Real.sqrt ε) * (Lbar * Δ / (σ * Real.sqrt ε)) =
      12 * Lbar * Δ / ε := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    field_simp [hσ_pos.ne', hsqrt_ε.ne', hε.ne']
    nlinarith
  have hK_ge := hK_bound K hK hdesc
  have hstrict : 12 * Lbar * Δ / (σ * Real.sqrt ε) < 12 * Lbar * Δ / ε := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hden_lt : ε < σ * Real.sqrt ε := by nlinarith
    exact div_lt_div_of_pos_left (by positivity) hε hden_lt
  exact ⟨hfactor_eq.trans_le hK_ge, hstrict.trans_le hK_ge⟩

end StepsizeBarrier

/-! ### Intended-domain non-vacuity on the 100-dimensional quadratic benchmark -/

section QuadraticInstantiation

private lemma tridiagQuad100_init_value :
    tridiagQuadObj 100 (tridiagQuadInit 100) = 55 / 2 := by
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx0_zero : tridiagQuadInit 100 (0 : Fin 100) = 10 := by
    simp [tridiagQuadInit_apply, hsqrt100]
  have hx0_ne : ∀ i : Fin 100, i ≠ 0 → tridiagQuadInit 100 i = 0 := fun i hi ↦ by
    have hv : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [tridiagQuadInit_apply, hv]
  have hlin : ⟪tridiagQuadVec 100, tridiagQuadInit 100⟫ = -5 / 2 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 100)]
    · simp only [hx0_zero, tridiagQuadVec_apply, Fin.val_zero, ↓reduceIte, RCLike.inner_apply,
        conj_trivial]
      norm_num
    · intro i _ hi
      rw [hx0_ne i hi, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAx0_zero : ((tridiagQuadMatrix 100).toEuclideanLin (tridiagQuadInit 100)) (0 : Fin 100) =
      5 := by
    change ∑ j : Fin 100, tridiagQuadMatrix 100 0 j * tridiagQuadInit 100 j = 5
    rw [Finset.sum_eq_single (0 : Fin 100)]
    · simp only [tridiagQuadMatrix_apply, Fin.val_zero, ↓reduceIte, hx0_zero]; norm_num
    · intro j _ hj; rw [hx0_ne j hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad : ⟪tridiagQuadInit 100,
      (tridiagQuadMatrix 100).toEuclideanLin (tridiagQuadInit 100)⟫ = 50 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 100)]
    · rw [hAx0_zero, hx0_zero, RCLike.inner_apply, conj_trivial]
      norm_num
    · intro i _ hi; rw [hx0_ne i hi, inner_zero_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [tridiagQuadObj_apply, hquad, hlin]
  norm_num

/-- Initial suboptimality gap `initialGap (tridiagQuadObj 100) (tridiagQuadInit 100) (-1 / 8) =
221 / 8` on the 100-dimensional tridiagonal quadratic benchmark. -/
theorem initialGap_tridiagQuadObj_100 :
    initialGap (tridiagQuadObj 100) (tridiagQuadInit 100) (-1 / 8 : ℝ) = 221 / 8 := by
  rw [initialGap_def, tridiagQuad100_init_value]
  norm_num

/-- Concrete intended-domain non-vacuity instantiation of both `rennalaMvr_iteration_complexity`
and `rennalaMvr_time_complexity` on the 100-dimensional tridiagonal quadratic benchmark (`d = 100`,
`σ_add = 1 / 10`, `σ = 1`, `Lbar = 1`, `fStar = -1 / 8`, `ε = 1 / 4`, with `n = 10` heterogeneous
square-root workers `τ i = √(i + 1)`). -/
theorem tridiagQuad100_rennalaMvr_iteration_and_time_complexity :
    let τ : Fin 10 → ℝ := fun i ↦ Real.sqrt ((i : ℝ) + 1)
    let B₀ := ⌈6 * (1 : ℝ) ^ 2 / (1 / 4 : ℝ)⌉₊
    let B := ⌈6 * (1 : ℝ) / Real.sqrt (1 / 4 : ℝ)⌉₊
    let K := ⌈24 * initialGap (tridiagQuadObj 100) (tridiagQuadInit 100) (-1 / 8 : ℝ) * 1 /
      (1 / 4 : ℝ) + 1 / Real.sqrt (1 / 4 : ℝ)⌉₊
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖tridiagQuadGrad 100 (rennalaMvrX (B₀ := B₀) (B := B) (tridiagStochGrad 100)
            (1 / (4 * 1)) (Real.sqrt (1 / 4 : ℝ) / 1) (tridiagQuadInit 100) ω.1 ω.2 k)‖ ^ 2
          ∂rennalaMvrSampleMeasure (tridiagNoiseMeasure 100 (1 / 10 : ℝ)) B₀ B ≤ 1 / 4 ∧
      B₀ ≤ ∑ i : Fin 10, freshWorkerGrads τ (2 * parallelBatchTime τ B₀) i ∧
      B ≤ ∑ i : Fin 10, freshWorkerGrads (fun j ↦ 2 * τ j) (4 * parallelBatchTime τ B) i ∧
      rennalaMvrElapsedTimeBound τ B₀ B K ≤
        1152 * ((1 * initialGap (tridiagQuadObj 100) (tridiagQuadInit 100) (-1 / 8 : ℝ) /
              (1 / 4 : ℝ) + 1 / Real.sqrt (1 / 4 : ℝ)) *
            parallelBatchTime τ (1 / Real.sqrt (1 / 4 : ℝ)) +
          parallelBatchTime τ ((1 : ℝ) ^ 2 / (1 / 4 : ℝ))) := by
  let τ : Fin 10 → ℝ := fun i ↦ Real.sqrt ((i : ℝ) + 1)
  have hτ : IsFixedComputationModel τ :=
    ⟨fun i ↦ Real.sqrt_pos.2 (by positivity), fun i j hij ↦ by
      have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact Real.sqrt_le_sqrt (by linarith)⟩
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hεσ : (1 / 4 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
  have hεΔ : (1 / 4 : ℝ) <
      2 * 1 * initialGap (tridiagQuadObj 100) (tridiagQuadInit 100) (-1 / 8 : ℝ) := by
    rw [initialGap_tridiagQuadObj_100]; norm_num
  exact rennalaMvr_time_complexity hasLowerBound_tridiagQuadObj_100 (hasFDerivAt_tridiagQuadObj 100)
    isUnbiasedBoundedVar_tridiagStochGrad_100 isMeanSquaredSmooth_tridiagStochGrad_100
    hε hεσ hεΔ hτ

end QuadraticInstantiation

end Papers.arxiv_2605_08871
