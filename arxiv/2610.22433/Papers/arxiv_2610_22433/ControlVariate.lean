module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wei Zhang, Yunyi Zhao, Zuming
   Liu, Wei Zhou, Boon Ping Gan, "BOLT: Multi-Bottleneck Bound-Guided Learning for Flexible
   Job-Shop Scheduling with Time Lags and Resource-Coupled Transport", arXiv:2610.22433 (v1),
   https://arxiv.org/abs/2610.22433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22433.Dynamics
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

import PaperLib.Order.Interval.Subdivision
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Ring

/-!
# Bound-Counterfactual Analytic Credit as a Zero-Mean State Control Variate

Formalization of the analytic credit baseline (`BCB`) from Section 5.4 and Supplement Section XIII:

1. **Finite-action score identity**: For any differentiable finite-action stochastic policy
   `\pi(\theta, a) > 0` summing to `1` near `\theta`,
   `\sum_a \pi(\theta, a) D_\theta \log \pi(\theta, a) = 0`.
2. **State control-variate cancellation**: Subtracting any `\mathcal{F}_t`-measurable
   action-independent state baseline `rPass t` (in particular, the virtual pass-state bound
   difference `(B(s_t) - b_t) \kappa`) from `A_t^{\mathrm{GAE}}` preserves the expected
   advantage-weighted policy gradient estimator.
3. **M2 shaped return identity (Remark S7)**: Subtracting `(B(s_t) - b_t) \kappa` directly from
   the step reward telescopes to `(B(s_0) - B(s_T)) \kappa + \kappa \sum_t (b_t - B(s_t))`.

## Main declarations

- `Papers.arxiv_2610_22433.sum_prob_smul_fderiv_log_eq_zero`.
- `Papers.arxiv_2610_22433.integral_baseline_smul_score_eq_zero`.
- `Papers.arxiv_2610_22433.integral_sum_advantage_sub_baseline_eq`.
- `Papers.arxiv_2610_22433.bcb_unbiased_policy_gradient`.
- `Papers.arxiv_2610_22433.shaped_bound_return`.

## Source correspondence

- `method.tex`,
  `supplementary.pdf` (Section XIII, BCB Lemma, Remark S7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Finite-action score identity -/

section ScoreIdentity

private lemma hasFDerivAt_finset_sum_real {Θ A : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (s : Finset A) (prob : Θ → A → ℝ) (θ : Θ)
    (hdiff : ∀ a ∈ s, DifferentiableAt ℝ (fun θ' ↦ prob θ' a) θ) :
    HasFDerivAt (fun θ' ↦ ∑ a ∈ s, prob θ' a)
      (∑ a ∈ s, fderiv ℝ (fun θ' ↦ prob θ' a) θ) θ := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : HasFDerivAt (fun _ : Θ ↦ (0 : ℝ)) (0 : Θ →L[ℝ] ℝ) θ :=
      hasFDerivAt_const (0 : ℝ) θ
    simpa using h0
  | @insert a s ha ih =>
    have ha_d : HasFDerivAt (fun θ' ↦ prob θ' a) (fderiv ℝ (fun θ' ↦ prob θ' a) θ) θ :=
      (hdiff a (Finset.mem_insert_self a s)).hasFDerivAt
    have hs_d := ih (fun x hx ↦ hdiff x (Finset.mem_insert_of_mem hx))
    have hsum := ha_d.add hs_d
    have hrew₁ : (fun θ' ↦ ∑ x ∈ insert a s, prob θ' x) =
        fun θ' ↦ prob θ' a + ∑ x ∈ s, prob θ' x := by
      ext θ'
      exact Finset.sum_insert ha
    have hrew₂ : (∑ x ∈ insert a s, fderiv ℝ (fun θ' ↦ prob θ' x) θ) =
        fderiv ℝ (fun θ' ↦ prob θ' a) θ + ∑ x ∈ s, fderiv ℝ (fun θ' ↦ prob θ' x) θ :=
      Finset.sum_insert ha
    rw [hrew₁, hrew₂]
    exact hsum

/-- Pointwise score-function identity: if `prob : Θ → A → ℝ` is differentiable at `θ` for each
action `a` in a finite type `A`, satisfies `prob θ a ≠ 0`, and sums to `1` in a neighborhood of
`θ`, then the probability-weighted score `∑ a, prob θ a • D_θ log prob(θ, a)` vanishes. -/
theorem sum_prob_smul_fderiv_log_eq_zero {Θ A : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] (prob : Θ → A → ℝ) (θ : Θ)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ' ↦ prob θ' a) θ)
    (hnz : ∀ a, prob θ a ≠ 0)
    (hsum : ∀ᶠ θ' in nhds θ, ∑ a : A, prob θ' a = 1) :
    ∑ a : A, prob θ a • fderiv ℝ (fun θ' ↦ Real.log (prob θ' a)) θ = 0 := by
  classical
  have hterm : ∀ a : A,
      prob θ a • fderiv ℝ (fun θ' ↦ Real.log (prob θ' a)) θ =
        fderiv ℝ (fun θ' ↦ prob θ' a) θ := by
    intro a
    have hf : HasFDerivAt (fun θ' ↦ prob θ' a) (fderiv ℝ (fun θ' ↦ prob θ' a) θ) θ :=
      (hdiff a).hasFDerivAt
    have hlog : fderiv ℝ (fun θ' ↦ Real.log (prob θ' a)) θ =
        (prob θ a)⁻¹ • fderiv ℝ (fun θ' ↦ prob θ' a) θ :=
      (hf.log (hnz a)).fderiv
    rw [hlog, smul_smul, mul_inv_cancel₀ (hnz a), one_smul]
  simp_rw [hterm]
  have hsum_fderiv :
      HasFDerivAt (fun θ' ↦ ∑ a : A, prob θ' a)
        (∑ a : A, fderiv ℝ (fun θ' ↦ prob θ' a) θ) θ :=
    hasFDerivAt_finset_sum_real Finset.univ prob θ (fun a _ ↦ hdiff a)
  have hconst : HasFDerivAt (fun _ : Θ ↦ (1 : ℝ)) (0 : Θ →L[ℝ] ℝ) θ :=
    hasFDerivAt_const (1 : ℝ) θ
  have heq : HasFDerivAt (fun θ' ↦ ∑ a : A, prob θ' a) (0 : Θ →L[ℝ] ℝ) θ :=
    hconst.congr_of_eventuallyEq hsum
  exact hsum_fderiv.unique heq

/-- Multiplying the score identity by any action-independent baseline scalar `b` preserves zero
expectation across `A`. -/
theorem sum_prob_mul_baseline_smul_fderiv_log_eq_zero {Θ A : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype A]
    (prob : Θ → A → ℝ) (θ : Θ) (b : ℝ)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ' ↦ prob θ' a) θ)
    (hnz : ∀ a, prob θ a ≠ 0)
    (hsum : ∀ᶠ θ' in nhds θ, ∑ a : A, prob θ' a = 1) :
    ∑ a : A, (prob θ a * b) • fderiv ℝ (fun θ' ↦ Real.log (prob θ' a)) θ = 0 := by
  have hrewrite : ∀ a : A,
      (prob θ a * b) • fderiv ℝ (fun θ' ↦ Real.log (prob θ' a)) θ =
        b • (prob θ a • fderiv ℝ (fun θ' ↦ Real.log (prob θ' a)) θ) := by
    intro a
    rw [mul_comm, smul_smul]
  simp_rw [hrewrite, ← Finset.smul_sum,
    sum_prob_smul_fderiv_log_eq_zero prob θ hdiff hnz hsum, smul_zero]

end ScoreIdentity

/-! ### Conditional expectation cancellation and BCB unbiasedness -/

section ControlVariates

open MeasureTheory

private lemma integrable_finset_sum_fn {Ω E ι : Type*}
    {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hrew]
    exact ha_int.add (ih hs_int)

private lemma condExp_finset_sum_ae {Ω E ι : Type*}
    (ℱ : MeasurableSpace Ω) {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | ℱ] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | ℱ] ω := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fn s f hs_int
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hrew]
    refine (condExp_add ha_int hsum_int ℱ).trans ?_
    filter_upwards [ih hs_int] with ω hω
    simp [Finset.sum_insert ha, hω]

private lemma integral_finset_sum_eq {Ω E ι : Type*}
    {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fn s f hs_int
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hrew, integral_add ha_int hsum_int, ih hs_int, Finset.sum_insert ha]

/-- On any finite measure space `(Ω, m, μ)` with sub-σ-algebra `ℱ ≤ m`, if `act : Ω → A` is
measurable with conditional action weights `π θ ω a` given `ℱ` and `b : Ω → ℝ` is `ℱ`-strongly
measurable, then the expected baseline-weighted score vanishes. -/
theorem integral_baseline_smul_score_eq_zero {Ω Θ A : Type*}
    (ℱ : MeasurableSpace Ω) {m : MeasurableSpace Ω} (hℱ : ℱ ≤ m)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (π : Θ → Ω → A → ℝ) (θ : Θ) (act : Ω → A) (b : Ω → ℝ)
    (hb : StronglyMeasurable[ℱ] b)
    (hact : Measurable act)
    (hdiff : ∀ ω a, DifferentiableAt ℝ (fun θ' ↦ π θ' ω a) θ)
    (hnz : ∀ ω a, π θ ω a ≠ 0)
    (hsum : ∀ ω, ∀ᶠ θ' in nhds θ, ∑ a : A, π θ' ω a = 1)
    (hscore_meas : ∀ a, StronglyMeasurable[ℱ]
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π θ' ω a)) θ))
    (hint_score_a : ∀ a, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π θ' ω a)) θ) μ)
    (hcond_ind : ∀ a, μ[fun ω ↦ if act ω = a then (1 : ℝ) else 0 | ℱ] =ᵐ[μ]
      fun ω ↦ π θ ω a)
    (hint_score : Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π θ' ω (act ω))) θ) μ)
    (hint_prod : Integrable
      (fun ω ↦ b ω • fderiv ℝ (fun θ' ↦ Real.log (π θ' ω (act ω))) θ) μ) :
    ∫ ω, b ω • fderiv ℝ (fun θ' ↦ Real.log (π θ' ω (act ω))) θ ∂μ = 0 := by
  let score : Ω → A → (Θ →L[ℝ] ℝ) :=
    fun ω a ↦ fderiv ℝ (fun θ' ↦ Real.log (π θ' ω a)) θ
  let ind : A → Ω → ℝ := fun a ω ↦ if act ω = a then 1 else 0
  have hind_meas : ∀ a, Measurable (ind a) := by
    intro a
    have hset : MeasurableSet {ω | act ω = a} := hact (measurableSet_singleton a)
    exact Measurable.ite hset measurable_const measurable_const
  have hind_int : ∀ a, Integrable (ind a) μ := by
    intro a
    refine Integrable.of_bound (hind_meas a).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    simp only [ind]
    split_ifs <;> norm_num
  have hterm_int : ∀ a, Integrable (fun ω ↦ ind a ω • score ω a) μ := by
    intro a
    have hsm : AEStronglyMeasurable (fun ω ↦ ind a ω • score ω a) μ :=
      (hind_meas a).aestronglyMeasurable.smul ((hscore_meas a).mono hℱ).aestronglyMeasurable
    refine (hint_score_a a).mono hsm ?_
    filter_upwards with ω
    rw [norm_smul]
    have h1 : ‖ind a ω‖ ≤ 1 := by
      simp only [ind]
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hdecomp : (fun ω ↦ score ω (act ω)) = fun ω ↦ ∑ a : A, ind a ω • score ω a := by
    ext ω
    simp [ind]
  have hcond_zero : μ[fun ω ↦ score ω (act ω) | ℱ] =ᵐ[μ] 0 := by
    rw [hdecomp]
    have hsum_ce := condExp_finset_sum_ae ℱ Finset.univ
      (fun a ω ↦ ind a ω • score ω a) (fun a _ ↦ hterm_int a)
    refine hsum_ce.trans ?_
    have hterm_ce : ∀ a : A,
        μ[fun ω ↦ ind a ω • score ω a | ℱ] =ᵐ[μ] fun ω ↦ π θ ω a • score ω a := by
      intro a
      have hpull := condExp_smul_of_aestronglyMeasurable_right
        (hind_int a) (hterm_int a) (hscore_meas a).aestronglyMeasurable
      refine hpull.trans ?_
      filter_upwards [hcond_ind a] with ω hω
      change μ[ind a | ℱ] ω • score ω a = π θ ω a • score ω a
      rw [hω]
    have hsum_ae : (fun ω ↦ ∑ a : A, μ[fun ω ↦ ind a ω • score ω a | ℱ] ω) =ᵐ[μ]
        fun ω ↦ ∑ a : A, π θ ω a • score ω a := by
      filter_upwards [ae_all_iff.mpr hterm_ce] with ω hω
      exact Finset.sum_congr rfl (fun a _ ↦ hω a)
    refine hsum_ae.trans ?_
    filter_upwards with ω
    exact sum_prob_smul_fderiv_log_eq_zero (fun θ' a ↦ π θ' ω a) θ
      (hdiff ω) (hnz ω) (hsum ω)
  rw [← integral_condExp hℱ]
  have hpull_b := condExp_smul_of_aestronglyMeasurable_left
    hb.aestronglyMeasurable hint_prod hint_score
  have hzero_ae : μ[fun ω ↦ b ω • score ω (act ω) | ℱ] =ᵐ[μ] 0 := by
    filter_upwards [hpull_b, hcond_zero] with ω hpull hcond
    change μ[b • fun ω ↦ score ω (act ω) | ℱ] ω = 0
    rw [hpull]
    change b ω • μ[fun ω ↦ score ω (act ω) | ℱ] ω = 0
    rw [hcond, Pi.zero_apply, smul_zero]
  rw [integral_congr_ae hzero_ae]
  simp

/-- Multi-step zero-mean state control variate cancellation: subtracting a sequence of adapted
state-only baselines `rPass t` from advantages `adv t` preserves the expected policy-gradient
sum over `t : Fin T`. -/
theorem integral_sum_advantage_sub_baseline_eq {Ω Θ A : Type*}
    {m : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (T : ℕ) (ℱ : Fin T → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ m)
    (π : Fin T → Θ → Ω → A → ℝ) (θ : Θ) (act : Fin T → Ω → A)
    (adv rPass : Fin T → Ω → ℝ)
    (hrPass : ∀ t, StronglyMeasurable[ℱ t] (rPass t))
    (hact : ∀ t, Measurable (act t))
    (hdiff : ∀ t ω a, DifferentiableAt ℝ (fun θ' ↦ π t θ' ω a) θ)
    (hnz : ∀ t ω a, π t θ ω a ≠ 0)
    (hsum : ∀ t ω, ∀ᶠ θ' in nhds θ, ∑ a : A, π t θ' ω a = 1)
    (hscore_meas : ∀ t a, StronglyMeasurable[ℱ t]
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) θ))
    (hint_score_a : ∀ t a, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) θ) μ)
    (hcond_ind : ∀ t a, (μ[fun ω ↦ if act t ω = a then (1 : ℝ) else 0 | ℱ t]) =ᵐ[μ]
      fun ω ↦ π t θ ω a)
    (hint_score : ∀ t, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ)
    (hint_adv : ∀ t, Integrable
      (fun ω ↦ adv t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ)
    (hint_pass : ∀ t, Integrable
      (fun ω ↦ rPass t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ) :
    ∫ ω, ∑ t : Fin T, (adv t ω - rPass t ω) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ =
      ∫ ω, ∑ t : Fin T, adv t ω •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ := by
  have hint_sub : ∀ t : Fin T, Integrable
      (fun ω ↦ (adv t ω - rPass t ω) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ := by
    intro t
    have hfun : (fun ω ↦ (adv t ω - rPass t ω) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) =
        fun ω ↦ adv t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ -
          rPass t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ := by
      ext ω
      rw [sub_smul]
    rw [hfun]
    exact (hint_adv t).sub (hint_pass t)
  rw [integral_finset_sum_eq Finset.univ
      (fun t ω ↦ (adv t ω - rPass t ω) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ)
      (fun t _ ↦ hint_sub t),
    integral_finset_sum_eq Finset.univ
      (fun t ω ↦ adv t ω •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ)
      (fun t _ ↦ hint_adv t)]
  refine Finset.sum_congr rfl ?_
  intro t _
  have hfun : (fun ω ↦ (adv t ω - rPass t ω) •
      fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) =
      fun ω ↦ adv t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ -
        rPass t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ := by
    ext ω
    rw [sub_smul]
  rw [hfun, integral_sub (hint_adv t) (hint_pass t),
    integral_baseline_smul_score_eq_zero (ℱ t) (hℱ t) μ (π t) θ (act t) (rPass t)
      (hrPass t) (hact t) (hdiff t) (hnz t) (hsum t) (hscore_meas t)
      (hint_score_a t) (hcond_ind t) (hint_score t) (hint_pass t),
    sub_zero]

/-- Bound-counterfactual baseline (`BCB`) unbiasedness for FJSP-TL-T schedules: when `rPass`
is computed from the pre-transition scheduling state `(B(s_t) - passFloor(s_t)) * κ` (hence
adapted to `ℱ t` and independent of the sampled action `act t`), subtracting `rPass` from
the advantage leaves the expected policy-gradient estimator unchanged. -/
theorem bcb_unbiased_policy_gradient (inst : JobShopInstance) {Ω Θ A : Type*}
    {m : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (T : ℕ) (ℱ : Fin T → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ m)
    (state : Fin T → Ω → ScheduleState inst)
    (bound passFloor : ScheduleState inst → ℝ) (κ : ℝ)
    (π : Fin T → Θ → Ω → A → ℝ) (θ : Θ) (act : Fin T → Ω → A)
    (adv : Fin T → Ω → ℝ)
    (hrPass : ∀ t, StronglyMeasurable[ℱ t]
      (fun ω ↦ (bound (state t ω) - passFloor (state t ω)) * κ))
    (hact : ∀ t, Measurable (act t))
    (hdiff : ∀ t ω a, DifferentiableAt ℝ (fun θ' ↦ π t θ' ω a) θ)
    (hnz : ∀ t ω a, π t θ ω a ≠ 0)
    (hsum : ∀ t ω, ∀ᶠ θ' in nhds θ, ∑ a : A, π t θ' ω a = 1)
    (hscore_meas : ∀ t a, StronglyMeasurable[ℱ t]
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) θ))
    (hint_score_a : ∀ t a, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) θ) μ)
    (hcond_ind : ∀ t a, (μ[fun ω ↦ if act t ω = a then (1 : ℝ) else 0 | ℱ t]) =ᵐ[μ]
      fun ω ↦ π t θ ω a)
    (hint_score : ∀ t, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ)
    (hint_adv : ∀ t, Integrable
      (fun ω ↦ adv t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ)
    (hint_pass : ∀ t, Integrable
      (fun ω ↦ ((bound (state t ω) - passFloor (state t ω)) * κ) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ) :
    ∫ ω, ∑ t : Fin T, (adv t ω - (bound (state t ω) - passFloor (state t ω)) * κ) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ =
      ∫ ω, ∑ t : Fin T, adv t ω •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ :=
  integral_sum_advantage_sub_baseline_eq μ T ℱ hℱ π θ act adv
    (fun t ω ↦ (bound (state t ω) - passFloor (state t ω)) * κ)
    hrPass hact hdiff hnz hsum hscore_meas hint_score_a hcond_ind hint_score hint_adv hint_pass

/-- M2 shaped return identity (Remark S7): subtracting the pass reward `(B(s_t) - b_t) * κ`
directly from the step reward `(B(s_t) - B(s_{t+1})) * κ` yields
`(B(s_0) - B(s_T)) * κ + ∑ t, (b_t - B(s_t)) * κ`. -/
theorem shaped_bound_return {S : Type*} (B : S → ℝ) (κ : ℝ)
    (T : ℕ) (s : Fin (T + 1) → S) (b : Fin T → ℝ) :
    ∑ t : Fin T,
        ((B (s t.castSucc) - B (s t.succ)) * κ - (B (s t.castSucc) - b t) * κ) =
      (B (s 0) - B (s (Fin.last T))) * κ +
        ∑ t : Fin T, (b t - B (s t.castSucc)) * κ := by
  have hstep : ∀ t : Fin T,
      (B (s t.castSucc) - B (s t.succ)) * κ - (B (s t.castSucc) - b t) * κ =
        (B (s t.castSucc) - B (s t.succ)) * κ + (b t - B (s t.castSucc)) * κ := by
    intro t
    ring
  simp_rw [hstep, Finset.sum_add_distrib]
  have htel : ∑ t : Fin T, (B (s t.castSucc) - B (s t.succ)) * κ =
      (B (s 0) - B (s (Fin.last T))) * κ := by
    rw [← Finset.sum_mul]
    have hsub : ∑ t : Fin T, (B (s t.succ) - B (s t.castSucc)) =
        B (s (Fin.last T)) - B (s 0) :=
      Order.sum_sub_apply_succ_castSucc B s
    have hneg : ∑ t : Fin T, (B (s t.castSucc) - B (s t.succ)) =
        - ∑ t : Fin T, (B (s t.succ) - B (s t.castSucc)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro t _
      ring
    rw [hneg, hsub]
    ring
  rw [htel]

end ControlVariates

end Papers.arxiv_2610_22433
