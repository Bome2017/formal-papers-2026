module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enoch Hyunwook Kang, "Demystifying the
   Unreasonable Effectiveness of Greedy Alignment Methods", arXiv:2604.17207,
   https://arxiv.org/abs/2604.17207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17207.OnlineConcentration

import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Temperature-Zero Regret for Online RLHF and Online DPO (`arXiv:2604.17207`)

This module proves the main results of Enoch Hyunwook Kang, *Demystifying the Unreasonable
Effectiveness of Greedy Alignment Methods* (`arXiv:2604.17207`):

* `IsGreedyOnlineRLHF`: the greedy online RLHF interaction loop (`main.tex:401-428, 674-679`),
  deploying KL-tilted policies `π_{R̂_t}` and fitting exact ERM estimates `R̂_t ∈ F_P`.
* `online_fixed_scale_control`: Lemma `thm:np_online_fixed_scale_control` (`main.tex:2477-2605`),
  fixed-scale exponential tail bound, almost-sure finiteness, and uniform expected-count bound
  on `ε₀`-substantial rounds.
* `bounded_regret_online_rlhf_explicit`, `bounded_regret_online_rlhf`: Theorem
  `thm:np_bounded_regret` (`main.tex:754-801, 2607-2713`), constant `O(1)` cumulative
  temperature-zero regret for greedy online RLHF with explicit constants.
* `dpo_selector_well_defined`, `dpo_empirical_risk_eq_mnl`: policy-space well-posedness and
  exact empirical-loss equivalence for pairwise (`K = 2`) online DPO (`main.tex:433-515,
  2716-2806`).
* `bounded_regret_online_dpo_explicit`, `bounded_regret_online_dpo`: Theorem
  `thm:np_bounded_regret_dpo` (`main.tex:834-862, 2716-2867`), constant `O(1)` cumulative
  temperature-zero regret for exact online DPO.
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Finset Set Filter TopologicalSpace
open PaperLib.InformationTheory PaperLib.MeasureTheory PaperLib.Probability
open scoped ENNReal NNReal Topology

section GreedyOnlineRLHF

variable {X A P_idx : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- Specification of a greedy online RLHF interaction loop (`main.tex:401-428, 674-679`) for a
model class `P` under reference policy `π₀`, context distribution `d₀`, slate size `K`, and
KL-tilt parameter `η`: initialized at `R̂_0 ≡ 0`, fitting exact ERM `R̂_t ∈ F_P` for `t ≥ 1`,
and deploying the greedy KL-tilted policy `π_{R̂_s}` at round `s + 1` against MNL feedback from
truth `R_p`. -/
structure IsGreedyOnlineRLHF (K : ℕ) (d₀ : Measure X) (π₀ : Kernel X A) (η : ℝ)
    (sel : (X × A → ℝ) → X → A) (P : Set P_idx) (R : P_idx → BoundedReward π₀)
    (proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ K)
    (Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀) : Prop where
  /-- Initialization `R̂_0 ≡ 0`. -/
  init_zero : ∀ (p : P_idx) (hp : p ∈ P) (ω : (proc p hp).Ω),
    Rhat p hp 0 ω = zeroBoundedReward π₀
  /-- Exact ERM fit at every round `t ≥ 1`. -/
  is_erm : ∀ (p : P_idx) (hp : p ∈ P) (t : ℕ), 1 ≤ t → ∀ ω : (proc p hp).Ω,
    IsERMMinimizer (R '' P) t (fun s ↦ (proc p hp).xs s ω) (fun s ↦ (proc p hp).as s ω)
      (fun s ↦ (proc p hp).ys s ω) (Rhat p hp t ω)
  /-- On-policy greedy KL-tilted conditional expected MNL loss formula at every round `s`. -/
  condMnlLoss_eq : ∀ (p : P_idx) (hp : p ∈ P) (s : ℕ) (ω : (proc p hp).Ω)
    (R' : BoundedReward π₀),
    condMnlLoss (proc p hp) s R' ω =
      ∫ x, (∫ a, expectedMnlLoss (K := K) (R p) R' x a
        ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x))) ∂d₀
  /-- Measurability of one-step temperature-zero regret along the ERM iterates. -/
  measurable_regret : ∀ (p : P_idx) (hp : p ∈ P) (t : ℕ),
    Measurable (fun ω : (proc p hp).Ω ↦ oneStepRegret d₀ sel (R p) (Rhat p hp t ω))

omit [BorelSpace A] in
/-- Helper: every reward `R'` with `suppNorm R' ≤ B` is `B`-oscillation-bounded w.r.t. `π₀`. -/
theorem isOscBounded_of_suppNorm_le {π₀ : Kernel X A}
    (R' : BoundedReward π₀) {B : ℝ} (hB : suppNorm R' ≤ B) :
    IsOscBounded π₀ R' B := by
  rw [isOscBounded_iff]
  intro x
  have hae : ∀ᵐ a ∂(π₀ x), ((-B : ℝ) : EReal) ≤ (R' (x, a) : EReal) ∧
      (R' (x, a) : EReal) ≤ (B : EReal) := by
    filter_upwards [supportAt_mem_ae π₀ x] with a ha
    have habs : |R' (x, a)| ≤ B := (abs_apply_le_suppNorm R' ha).trans hB
    exact ⟨EReal.coe_le_coe_iff.mpr (abs_le.mp habs).1,
      EReal.coe_le_coe_iff.mpr (abs_le.mp habs).2⟩
  have hsup : essSup (fun a ↦ (R' (x, a) : EReal)) (π₀ x) ≤ (B : EReal) :=
    essSup_le_of_ae_le (B : EReal) (hae.mono fun _ h ↦ h.2)
  have hinf : ((-B : ℝ) : EReal) ≤ essInf (fun a ↦ (R' (x, a) : EReal)) (π₀ x) :=
    le_essInf_of_ae_le ((-B : ℝ) : EReal) (hae.mono fun _ h ↦ h.1)
  rw [essOsc_eq_sub]
  have hle : essSup (fun a ↦ (R' (x, a) : EReal)) (π₀ x) -
      essInf (fun a ↦ (R' (x, a) : EReal)) (π₀ x) ≤ (B : EReal) - ((-B : ℝ) : EReal) :=
    EReal.sub_le_sub hsup hinf
  refine hle.trans_eq ?_
  rw [← EReal.coe_sub]
  congr 1; ring

omit [BorelSpace A] in
/-- Helper: under greedy KL-tilted deployment, the one-step conditional excess MNL loss
dominates `β^{-K}` times the truth-centered population excess loss (`main.tex:2536-2555`). -/
theorem greedy_condMnlLoss_domination {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hP : P.Nonempty)
    {proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ K}
    {Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀}
    (hRLHF : IsGreedyOnlineRLHF K d₀ π₀ η sel P R proc Rhat)
    {p : P_idx} (hp : p ∈ P) (s : ℕ) (ω : (proc p hp).Ω)
    {R' : BoundedReward π₀} (hR' : R' ∈ R '' P) :
    (tiltRatioBound η (R '' P))⁻¹ ^ K *
        (populationLoss K d₀ π₀ (R p) R' - populationLoss K d₀ π₀ (R p) (R p)) ≤
      condMnlLoss (proc p hp) s R' ω - condMnlLoss (proc p hp) s (R p) ω := by
  have : NeZero K := ⟨by omega⟩
  set B : ℝ := uniformEnvelope (R '' P)
  have hB : 0 ≤ B := hC1.uniformEnvelope_nonneg (hP.image R)
  set β : ℝ := tiltRatioBound η (R '' P)
  have hβ_pos : 0 < β := by
    rw [show β = tiltRatioBound η (R '' P) from rfl, tiltRatioBound_eq_exp]
    exact Real.exp_pos _
  -- Check `suppNorm (Rhat p hp s ω) ≤ B` for both `s = 0` and `s ≥ 1`.
  have hRhat_bdd : suppNorm (Rhat p hp s ω) ≤ B := by
    cases s with
    | zero =>
      rw [hRLHF.init_zero p hp ω, suppNorm_zeroBoundedReward]
      exact hB
    | succ s' =>
      exact hC1.suppNorm_le_uniformEnvelope
        ((isERMMinimizer_iff _ _ _ _ _ _).mp
          (hRLHF.is_erm p hp (s' + 1) (Nat.succ_le_succ (Nat.zero_le _)) ω)).1
  have hRhat_osc : IsOscBounded π₀ (Rhat p hp s ω) B :=
    isOscBounded_of_suppNorm_le (Rhat p hp s ω) hRhat_bdd
  -- Integrability of `expectedMnlLoss` under the tilted slate measure.
  have hint_tilt (S : BoundedReward π₀) (hS : S ∈ R '' P) (x : X) :
      Integrable (fun a ↦ expectedMnlLoss (K := K) (R p) S x a)
        (slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x)) := by
    have : IsProbabilityMeasure (klTiltPolicy π₀ η (Rhat p hp s ω) x) :=
      isProbabilityMeasure_klTiltPolicy (Rhat p hp s ω) η x
    have hmeas : Measurable (fun a ↦ expectedMnlLoss (K := K) (R p) S x a) :=
      (measurable_expectedMnlLoss (K := K) (R p) S).comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.log K + 2 * B) ?_
    have hae_pi : ∀ᵐ a ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x)),
        ∀ k : Fin K, a k ∈ supportAt π₀ x := by
      rw [slateMeasure_eq_pi, ae_all_iff]
      intro k
      have heval := MeasureTheory.measurePreserving_eval
        (fun _ : Fin K ↦ klTiltPolicy π₀ η (Rhat p hp s ω) x) k
      refine heval.quasiMeasurePreserving.ae ?_
      rw [klTiltPolicy_eq_tilted]
      exact tilted_absolutelyContinuous (π₀ x) _ (supportAt_mem_ae π₀ x)
    filter_upwards [hae_pi] with a ha
    have hb := expectedMnlLoss_bounds (K := K) (R p) S (hC1.suppNorm_le_uniformEnvelope hS) x ha
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hint_outer (S : BoundedReward π₀) (hS : S ∈ R '' P) :
      Integrable (fun x ↦ ∫ a, expectedMnlLoss (K := K) (R p) S x a
        ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x))) d₀ := by
    -- Measurability via `slateKernel` on the tilted policy kernel.
    have hRhat_meas : Measurable (fun x : X ↦
        ∫ a, expectedMnlLoss (K := K) (R p) S x a
          ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x))) := by
      -- Build the Markov kernel `x ↦ klTiltPolicy π₀ η (Rhat p hp s ω) x`.
      let R0 := Rhat p hp s ω
      let Z : X → ℝ := fun x ↦ ∫ a', Real.exp (η * R0 (x, a')) ∂(π₀ x)
      have hZ_meas : Measurable Z := by
        have h1 : Measurable (fun q : X × A ↦ Real.exp (η * R0 q)) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul R0.measurable_toFun)
        exact h1.stronglyMeasurable.integral_kernel_prod_right'.measurable
      let dens : X → A → ℝ≥0∞ := fun x a ↦
        ENNReal.ofReal (Real.exp (η * R0 (x, a)) / Z x)
      have hdens_meas : Measurable (Function.uncurry dens) := by
        refine ENNReal.measurable_ofReal.comp ?_
        exact (Real.continuous_exp.measurable.comp
          (measurable_const.mul R0.measurable_toFun)).div (hZ_meas.comp measurable_fst)
      let tiltK : Kernel X A := Kernel.withDensity π₀ dens
      have htiltK_eq : ∀ x, tiltK x = klTiltPolicy π₀ η R0 x := by
        intro x
        ext t ht
        rw [Kernel.withDensity_apply _ hdens_meas, withDensity_apply _ ht,
          klTiltPolicy_eq_tilted, tilted_apply' _ _ ht]
      have : IsMarkovKernel tiltK := ⟨fun x ↦ by
        rw [htiltK_eq x]
        exact isProbabilityMeasure_klTiltPolicy R0 η x⟩
      have hEq : (fun x ↦ ∫ a, expectedMnlLoss (K := K) (R p) S x a
            ∂(slateMeasure K (klTiltPolicy π₀ η R0 x))) =
          fun x ↦ ∫ a, expectedMnlLoss (K := K) (R p) S x a ∂(slateKernel K tiltK x) := by
        funext x; rw [slateKernel_apply, htiltK_eq]
      rw [hEq]
      exact (measurable_expectedMnlLoss (K := K) (R p) S).stronglyMeasurable
        |>.integral_kernel_prod_right'.measurable
    refine Integrable.of_bound hRhat_meas.aestronglyMeasurable (Real.log K + 2 * B) ?_
    filter_upwards with x
    have : IsProbabilityMeasure (klTiltPolicy π₀ η (Rhat p hp s ω) x) :=
      isProbabilityMeasure_klTiltPolicy (Rhat p hp s ω) η x
    have hae_pi : ∀ᵐ a ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x)),
        ∀ k : Fin K, a k ∈ supportAt π₀ x := by
      rw [slateMeasure_eq_pi, ae_all_iff]
      intro k
      have heval := MeasureTheory.measurePreserving_eval
        (fun _ : Fin K ↦ klTiltPolicy π₀ η (Rhat p hp s ω) x) k
      refine heval.quasiMeasurePreserving.ae ?_
      rw [klTiltPolicy_eq_tilted]
      exact tilted_absolutelyContinuous (π₀ x) _ (supportAt_mem_ae π₀ x)
    have hnn : 0 ≤ ∫ a, expectedMnlLoss (K := K) (R p) S x a
        ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x)) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_pi] with a ha
      exact (expectedMnlLoss_bounds (K := K) (R p) S (hC1.suppNorm_le_uniformEnvelope hS) x ha).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ∫ a, expectedMnlLoss (K := K) (R p) S x a
            ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x))
        ≤ ∫ _a, (Real.log K + 2 * B)
            ∂(slateMeasure K (klTiltPolicy π₀ η (Rhat p hp s ω) x)) := by
          refine integral_mono_ae (hint_tilt S hS x) (integrable_const _) ?_
          filter_upwards [hae_pi] with a ha
          exact (expectedMnlLoss_bounds (K := K) (R p) S
            (hC1.suppNorm_le_uniformEnvelope hS) x ha).2
      _ = Real.log K + 2 * B := by simp [integral_const]
  -- Rewrite both sides as integrals of nonnegative KL divergences and apply
  -- `slate_domination_betaK`.
  rw [hRLHF.condMnlLoss_eq p hp s ω R', hRLHF.condMnlLoss_eq p hp s ω (R p),
    ← integral_sub (hint_outer R' hR') (hint_outer (R p) ⟨p, hp, rfl⟩),
    populationLoss_sub_eq_integral_klDiv, ← integral_const_mul]
  refine integral_mono (((integrable_populationLoss_integrand (K := K) (R p) R').sub
    (integrable_populationLoss_integrand (K := K) (R p) (R p))).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.sub_apply]
      rw [← integral_sub (integrable_expectedMnlLoss_slate (K := K) (R p) R' x)
        (integrable_expectedMnlLoss_slate (K := K) (R p) (R p) x)]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      simp only [expectedMnlLoss_sub_eq_sum, ← mnlChoiceProb_apply]
      exact excess_is_kl_support (R p) R' x a) |>.const_mul _)
    ((hint_outer R' hR').sub (hint_outer (R p) ⟨p, hp, rfl⟩)) fun x ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [← integral_sub (hint_tilt R' hR' x) (hint_tilt (R p) ⟨p, hp, rfl⟩ x)]
  have hkl_eq (μ : Measure (Fin K → A)) :
      ∫ a, (expectedMnlLoss (K := K) (R p) R' x a - expectedMnlLoss (K := K) (R p) (R p) x a) ∂μ =
      ∫ a, (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
        (mnlChoiceMeasure R' x a)).toReal ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    simp only [expectedMnlLoss_sub_eq_sum, ← mnlChoiceProb_apply]
    exact excess_is_kl_support (R p) R' x a
  rw [hkl_eq]
  have : IsProbabilityMeasure (klTiltPolicy π₀ η (Rhat p hp s ω) x) :=
    isProbabilityMeasure_klTiltPolicy (Rhat p hp s ω) η x
  have hlr : ∀ᵐ a ∂(π₀ x), ENNReal.ofReal β⁻¹ ≤
      (klTiltPolicy π₀ η (Rhat p hp s ω) x).rnDeriv (π₀ x) a := by
    have hlr_raw := greedy_kl_tilt_lr π₀ hη
      (fun y ↦ ((Rhat p hp s ω).measurable_toFun.comp
        (measurable_const.prodMk measurable_id)).aemeasurable) hRhat_osc x
    filter_upwards [hlr_raw] with a ⟨hlo, _⟩
    have hexp_eq : Real.exp (-2 * η * B) = β⁻¹ :=
      (tiltRatioBound_inv_eq_exp η (R '' P)).symm
    rwa [hexp_eq] at hlo
  have hac : klTiltPolicy π₀ η (Rhat p hp s ω) x ≪ π₀ x := by
    rw [klTiltPolicy_eq_tilted]
    exact tilted_absolutelyContinuous (π₀ x) _
  have hdom := slate_domination_betaK K π₀ x (klTiltPolicy π₀ η (Rhat p hp s ω) x) hβ_pos
    hac hlr
    (g := fun a ↦ (InformationTheory.klDiv (mnlChoiceMeasure (R p) x a)
      (mnlChoiceMeasure R' x a)).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg)
    (((hint_tilt R' hR' x).sub (hint_tilt (R p) ⟨p, hp, rfl⟩ x)).congr
      (ae_of_all _ fun a ↦ by
        dsimp only [Pi.sub_apply]
        simp only [expectedMnlLoss_sub_eq_sum, ← mnlChoiceProb_apply]
        exact excess_is_kl_support (R p) R' x a))
  exact hdom

omit [BorelSpace A] in
/-- Lemma `thm:np_online_fixed_scale_control` (`main.tex:2477-2605`): under `(C1)`–`(C2)`,
for any `ε₀ > 0` and any loss-gap witness `γ₀ > 0` from Lemma `lem:np_automatic_fixed_scale_gap`,
setting `γ = β^{-K} γ₀`, `N_γ = N(F_P, γ/32, ‖·‖_{∞, supp(π₀)})`, and
`c_γ = γ^2 / (128 (log K + 2 B_P)^2)`:
1. `N_γ < ∞`,
2. `P_p(G_p(R̂_t) ≥ ε₀) ≤ 2 N_γ exp(-c_γ t)` for every `p ∈ P` and `t ≥ 1`,
3. `sup_{p ∈ P} E_p[N_{p, ε₀}(∞)] ≤ 1 + ⌈c_γ⁻¹ log(2 N_γ)⌉₊ + (exp c_γ - 1)⁻¹`, and
4. only finitely many rounds satisfy `G_p(R̂_t) ≥ ε₀` `P_p`-almost surely. -/
theorem online_fixed_scale_control {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} (hP : P.Nonempty) {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    {proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ K}
    {Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀}
    (hRLHF : IsGreedyOnlineRLHF K d₀ π₀ η sel P R proc Rhat)
    {ε₀ γ₀ : ℝ} (hγ₀_pos : 0 < γ₀)
    (hγ₀ : ∀ p ∈ P, ∀ q ∈ P, ε₀ ≤ oneStepRegret d₀ sel (R p) (R q) →
      γ₀ ≤ populationLoss K d₀ π₀ (R p) (R q) - populationLoss K d₀ π₀ (R p) (R p)) :
    let BP : ℝ := uniformEnvelope (R '' P)
    let β : ℝ := tiltRatioBound η (R '' P)
    let γ : ℝ := β⁻¹ ^ K * γ₀
    let lmax : ℝ := Real.log K + 2 * BP
    let Nγ_enat : ℕ∞ :=
      Metric.coveringNumber ⟨γ / 32, by
        dsimp only [γ, β]; rw [tiltRatioBound_eq_exp]; positivity⟩ (R '' P)
    let Nγ : ℕ := Nγ_enat.toNat
    let cγ : ℝ := γ ^ 2 / (128 * lmax ^ 2)
    Nγ_enat ≠ ⊤ ∧
    (∀ (p : P_idx) (hp : p ∈ P), ∀ t ≥ 1,
      (proc p hp).P.real {ω | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)} ≤
        2 * (Nγ : ℝ) * Real.exp (-cγ * (t : ℝ))) ∧
    (∀ (p : P_idx) (hp : p ∈ P),
      ∑' t : ℕ, (proc p hp).P.real {ω | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)} ≤
        1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹) ∧
    (∀ (p : P_idx) (hp : p ∈ P),
      ∀ᵐ ω ∂(proc p hp).P, {t : ℕ | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)}.Finite) := by
  intro BP β γ lmax Nγ_enat Nγ cγ
  have hBP : 0 ≤ BP := hC1.uniformEnvelope_nonneg (hP.image R)
  have hβ_pos : 0 < β := by
    dsimp only [β]; rw [tiltRatioBound_eq_exp]; exact Real.exp_pos _
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  -- Covering number finiteness.
  let εnn : ℝ≥0 := ⟨γ / 32, by positivity⟩
  have hεnn_ne : εnn ≠ 0 := by
    intro h0
    have hval : (εnn : ℝ) = 0 := congrArg NNReal.toReal h0
    have hdef : (εnn : ℝ) = γ / 32 := rfl
    linarith
  have hcov : Nγ_enat ≠ ⊤ := by
    obtain ⟨C, hC_sub, hC_fin, hC_cov⟩ :=
      Metric.exists_finite_isCover_of_isCompact hεnn_ne hC1.isCompact
    exact ne_top_of_le_ne_top (Set.Finite.encard_lt_top hC_fin).ne
      (hC_cov.coveringNumber_le_encard hC_sub)
  have hall : ∀ (p : P_idx) (hp : p ∈ P),
      (∀ t ≥ 1, (proc p hp).P.real {ω | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)} ≤
        2 * (Nγ : ℝ) * Real.exp (-cγ * (t : ℝ))) ∧
      (∀ᵐ ω ∂(proc p hp).P, {t : ℕ | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)}.Finite) ∧
      (∑' t : ℕ, (proc p hp).P.real {ω | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)} ≤
        1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹) := by
    intro p hp
    have hgap_p : ∀ s : ℕ, ∀ᵐ ω ∂(proc p hp).P, ∀ R' ∈ R '' P,
        ε₀ ≤ oneStepRegret d₀ sel (R p) R' →
          γ ≤ condMnlLoss (proc p hp) s R' ω - condMnlLoss (proc p hp) s (R p) ω := by
      intro s
      refine ae_of_all _ fun ω R' hR' hG ↦ ?_
      obtain ⟨q, hq, rfl⟩ := hR'
      calc γ = β⁻¹ ^ K * γ₀ := rfl
        _ ≤ β⁻¹ ^ K * (populationLoss K d₀ π₀ (R p) (R q) -
              populationLoss K d₀ π₀ (R p) (R p)) :=
            mul_le_mul_of_nonneg_left (hγ₀ p hp q hq hG) (by positivity)
        _ ≤ condMnlLoss (proc p hp) s (R q) ω - condMnlLoss (proc p hp) s (R p) ω :=
            greedy_condMnlLoss_domination hK hη hC1 hP hRLHF hp s ω ⟨q, hq, rfl⟩
    exact eps_substantial_rounds_from_loss_gap hK (proc p hp) hC1.isCompact hBP
      (fun _ hR' ↦ hC1.suppNorm_le_uniformEnvelope hR') ⟨p, hp, rfl⟩ (Rhat p hp)
      (fun t ht ω ↦ hRLHF.is_erm p hp t ht ω) hγ_pos hgap_p
  exact ⟨hcov, fun p hp ↦ (hall p hp).1, fun p hp ↦ (hall p hp).2.2, fun p hp ↦ (hall p hp).2.1⟩

omit [BorelSpace A] in
/-- Quantitative form of Theorem `thm:np_bounded_regret` (`main.tex:754-801, 2607-2713`):
for any isolation witness `ε₀ > 0` and loss-gap witness `γ₀ > 0`, the greedy online RLHF
cumulative temperature-zero regret is uniformly bounded over all truths `p ∈ P` and all
horizons `T : ℕ` by `Δ_max^P (1 + ⌈c_γ⁻¹ log(2 N_γ)⌉₊ + (exp c_γ - 1)⁻¹)`. -/
theorem bounded_regret_online_rlhf_explicit {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} (hP : P.Nonempty) {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ K}
    {Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀}
    (hRLHF : IsGreedyOnlineRLHF K d₀ π₀ η sel P R proc Rhat)
    {ε₀ γ₀ : ℝ} (hγ₀_pos : 0 < γ₀)
    (hiso : ∀ p ∈ P, ∀ q ∈ P,
      oneStepRegret d₀ sel (R p) (R q) = 0 ∨ ε₀ ≤ oneStepRegret d₀ sel (R p) (R q))
    (hγ₀ : ∀ p ∈ P, ∀ q ∈ P, ε₀ ≤ oneStepRegret d₀ sel (R p) (R q) →
      γ₀ ≤ populationLoss K d₀ π₀ (R p) (R q) - populationLoss K d₀ π₀ (R p) (R p)) :
    let BP : ℝ := uniformEnvelope (R '' P)
    let β : ℝ := tiltRatioBound η (R '' P)
    let γ : ℝ := β⁻¹ ^ K * γ₀
    let lmax : ℝ := Real.log K + 2 * BP
    let Nγ : ℕ :=
      (Metric.coveringNumber ⟨γ / 32, by
        dsimp only [γ, β]; rw [tiltRatioBound_eq_exp]; positivity⟩ (R '' P)).toNat
    let cγ : ℝ := γ ^ 2 / (128 * lmax ^ 2)
    ∀ (p : P_idx) (hp : p ∈ P) (T : ℕ),
      cumulativeRegret (proc p hp).P d₀ sel (R p) (fun t ω ↦ Rhat p hp t ω) T ≤
        maxRewardGap sel P R *
          (1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹) := by
  intro BP β γ lmax Nγ cγ p hp T
  have hBP : 0 ≤ BP := hC1.uniformEnvelope_nonneg (hP.image R)
  have hγ_pos : 0 < γ := by
    dsimp [γ, β]
    rw [tiltRatioBound_eq_exp]
    positivity
  have hlmax_pos : 0 < lmax := by
    have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
    dsimp [lmax]; linarith
  have hcγ_pos : 0 < cγ := by dsimp [cγ]; positivity
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure d₀
  have hΔ_nonneg : 0 ≤ maxRewardGap sel P R := by
    refine maxRewardGap_nonneg ?_ hsel hP hX
    refine ⟨2 * BP, ?_⟩
    rintro d ⟨q, hq, x, a, ha, rfl⟩
    have h1 := (abs_apply_le_suppNorm (R q)
      ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax (R q) ⟨q, hq, rfl⟩ x)).1).trans
      (hC1.suppNorm_le_uniformEnvelope ⟨q, hq, rfl⟩)
    have h2 := (abs_apply_le_suppNorm (R q) ha).trans
      (hC1.suppNorm_le_uniformEnvelope ⟨q, hq, rfl⟩)
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hctrl := (online_fixed_scale_control hK hη hP hC1 hRLHF hγ₀_pos hγ₀).2.1 p hp
  -- Bound each round `t < T` by `Δmax` (for `t = 0`) or `Δmax * P(G_p(R̂_t) ≥ ε₀)` (for `t ≥ 1`).
  have hstep : ∀ t : ℕ, ∫ ω, oneStepRegret d₀ sel (R p) (Rhat p hp t ω) ∂(proc p hp).P ≤
      maxRewardGap sel P R *
        (if t = 0 then (1 : ℝ) else
          (proc p hp).P.real {ω | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω)}) := by
    intro t
    have hmeas_t := hRLHF.measurable_regret p hp t
    have hbounds_t : ∀ ω, 0 ≤ oneStepRegret d₀ sel (R p) (Rhat p hp t ω) ∧
        oneStepRegret d₀ sel (R p) (Rhat p hp t ω) ≤ maxRewardGap sel P R := by
      intro ω
      cases t with
      | zero =>
        rw [hRLHF.init_zero p hp ω]
        exact oneStepRegret_bounds hC1 hsel hp hsel.measurable_zero hsel.zero_mem_support
      | succ t' =>
        have hmem := ((isERMMinimizer_iff _ _ _ _ _ _).mp
          (hRLHF.is_erm p hp (t' + 1) (Nat.succ_le_succ (Nat.zero_le _)) ω)).1
        exact oneStepRegret_bounds hC1 hsel hp (hsel.measurable_mem _ hmem)
          (fun x ↦ ((mem_argMaxSet_iff _ _ _).mp (hsel.mem_argMax _ hmem x)).1)
    have hint_t : Integrable (fun ω ↦ oneStepRegret d₀ sel (R p) (Rhat p hp t ω))
        (proc p hp).P := by
      refine Integrable.of_bound hmeas_t.aestronglyMeasurable (maxRewardGap sel P R)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hbounds_t ω).1]
      exact (hbounds_t ω).2
    cases t with
    | zero =>
      simp only [↓reduceIte, mul_one]
      calc ∫ ω, oneStepRegret d₀ sel (R p) (Rhat p hp 0 ω) ∂(proc p hp).P
          ≤ ∫ _ω, maxRewardGap sel P R ∂(proc p hp).P :=
            integral_mono hint_t (integrable_const _) (fun ω ↦ (hbounds_t ω).2)
        _ = maxRewardGap sel P R := by simp [integral_const]
    | succ t' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      let E : Set (proc p hp).Ω := {ω | ε₀ ≤ oneStepRegret d₀ sel (R p) (Rhat p hp (t' + 1) ω)}
      have hE_meas : MeasurableSet E := hmeas_t measurableSet_Ici
      have hpt_le : ∀ ω, oneStepRegret d₀ sel (R p) (Rhat p hp (t' + 1) ω) ≤
          E.indicator (fun _ ↦ maxRewardGap sel P R) ω := by
        intro ω
        have hmem := ((isERMMinimizer_iff _ _ _ _ _ _).mp
          (hRLHF.is_erm p hp (t' + 1) (Nat.succ_le_succ (Nat.zero_le _)) ω)).1
        obtain ⟨q, hq, hq_eq⟩ := hmem
        by_cases hωE : ω ∈ E
        · rw [Set.indicator_of_mem hωE]
          exact (hbounds_t ω).2
        · rw [Set.indicator_of_notMem hωE]
          have hnot_ge : ¬ε₀ ≤ oneStepRegret d₀ sel (R p) (R q) := by rwa [hq_eq]
          rcases hiso p hp q hq with h0 | hge
          · rw [← hq_eq, h0]
          · exact absurd hge hnot_ge
      calc ∫ ω, oneStepRegret d₀ sel (R p) (Rhat p hp (t' + 1) ω) ∂(proc p hp).P
          ≤ ∫ ω, E.indicator (fun _ ↦ maxRewardGap sel P R) ω ∂(proc p hp).P :=
            integral_mono hint_t ((integrable_const _).indicator hE_meas) hpt_le
        _ = maxRewardGap sel P R * (proc p hp).P.real E := by
            rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
  -- Sum over `t < T` and bound by the infinite series.
  have hsum_le : cumulativeRegret (proc p hp).P d₀ sel (R p) (fun t ω ↦ Rhat p hp t ω) T ≤
      maxRewardGap sel P R *
        (1 + ∑ t ∈ Finset.range (T - 1),
          min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ)))) := by
    rw [cumulativeRegret_eq_sum]
    cases T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub]
      have : 0 ≤ maxRewardGap sel P R * (1 : ℝ) := mul_nonneg hΔ_nonneg zero_le_one
      linarith
    | succ T' =>
      rw [Finset.sum_range_succ']
      have h0 := hstep 0
      simp only [↓reduceIte, mul_one] at h0
      have hrest : ∑ t ∈ Finset.range T',
            ∫ ω, oneStepRegret d₀ sel (R p) (Rhat p hp (t + 1) ω) ∂(proc p hp).P ≤
          maxRewardGap sel P R * ∑ t ∈ Finset.range T',
            min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hs := hstep (t + 1)
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hs
        refine hs.trans (mul_le_mul_of_nonneg_left ?_ hΔ_nonneg)
        exact le_min measureReal_le_one (hctrl (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))
      simp only [Nat.add_sub_cancel]
      linarith
  -- Bound the finite prefix sum by the infinite geometric tail sum.
  have hexp_lt : Real.exp (-cγ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcγ_pos)
  have hsumm : Summable (fun t : ℕ ↦
      min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ)))) := by
    have hgeom : Summable (fun t : ℕ ↦ 2 * (Nγ : ℝ) * (Real.exp (-cγ)) ^ (t + 1)) := by
      simp_rw [pow_succ']
      exact ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left _).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ le_min zero_le_one (by positivity)) (fun t ↦ ?_) hgeom
    refine (min_le_right _ _).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hfin_le_inf : ∑ t ∈ Finset.range (T - 1),
      min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ))) ≤
      ∑' t : ℕ, min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ))) :=
    hsumm.sum_le_tsum (Finset.range (T - 1)) (fun _ _ ↦ le_min zero_le_one (by positivity))
  have htsum := tsum_min_one_exp_le hcγ_pos Nγ
  have hfinal_inner : 1 + ∑ t ∈ Finset.range (T - 1),
        min (1 : ℝ) (2 * (Nγ : ℝ) * Real.exp (-cγ * ((t + 1 : ℕ) : ℝ))) ≤
      1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹ := by
    linarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hfinal_inner hΔ_nonneg)

/-- Theorem `thm:np_bounded_regret` (`main.tex:754-801, 2607-2713`): under `(C1)`–`(C2)`,
greedy online RLHF achieves constant `O(1)` cumulative temperature-zero regret uniformly over
all truths `p ∈ P` and all horizons `T ≥ 1`, with the exact explicit constant from the paper. -/
theorem bounded_regret_online_rlhf {K : ℕ} (hK : 2 ≤ K) {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} (hP : P.Nonempty) {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ K}
    {Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀}
    (hRLHF : IsGreedyOnlineRLHF K d₀ π₀ η sel P R proc Rhat) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧ ∃ (γ₀ : ℝ) (_ : 0 < γ₀),
      let BP : ℝ := uniformEnvelope (R '' P)
      let β : ℝ := tiltRatioBound η (R '' P)
      let γ : ℝ := β⁻¹ ^ K * γ₀
      let lmax : ℝ := Real.log K + 2 * BP
      let Nγ : ℕ :=
        (Metric.coveringNumber ⟨γ / 32, by
          dsimp only [γ, β]; rw [tiltRatioBound_eq_exp]; positivity⟩ (R '' P)).toNat
      let cγ : ℝ := γ ^ 2 / (128 * lmax ^ 2)
      let C : ℝ := maxRewardGap sel P R *
        (1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹)
      (∀ (p : P_idx) (hp : p ∈ P) (T : ℕ),
        cumulativeRegret (proc p hp).P d₀ sel (R p) (fun t ω ↦ Rhat p hp t ω) T ≤ C) ∧
      BddAbove {r : ℝ | ∃ (p : P_idx) (hp : p ∈ P) (T : ℕ), 1 ≤ T ∧
        r = cumulativeRegret (proc p hp).P d₀ sel (R p) (fun t ω ↦ Rhat p hp t ω) T} ∧
      sSup {r : ℝ | ∃ (p : P_idx) (hp : p ∈ P) (T : ℕ), 1 ≤ T ∧
        r = cumulativeRegret (proc p hp).P d₀ sel (R p) (fun t ω ↦ Rhat p hp t ω) T} ≤ C := by
  obtain ⟨ε₀, hε₀, hiso⟩ := automatic_positive_regret_isolation hC1 hC2 hsel
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := automatic_fixed_scale_gap hK hC1 hC2 hsel hε₀
  refine ⟨ε₀, hε₀, γ₀, hγ₀_pos, ?_⟩
  intro BP β γ lmax Nγ cγ C
  have hbound := bounded_regret_online_rlhf_explicit hK hη hP hC1 hsel hRLHF hγ₀_pos
    hiso hγ₀
  refine ⟨hbound, ⟨C, ?_⟩, ?_⟩
  · rintro r ⟨p, hp, T, _, rfl⟩
    exact hbound p hp T
  · refine csSup_le ?_ ?_
    · obtain ⟨p, hp⟩ := hP
      exact ⟨_, p, hp, 1, le_rfl, rfl⟩
    · rintro r ⟨p, hp, T, _, rfl⟩
      exact hbound p hp T

end GreedyOnlineRLHF

section OnlineDPO

variable {X A P_idx : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

omit [BorelSpace A] in
/-- Well-posedness of the DPO temperature-zero selector (`main.tex:2719-2769`): if two centered
continuous rewards `R₁, R₂ ∈ F_P` induce the same KL-tilted policy `π_{R₁} = π_{R₂}` (with
`η > 0`), then `R₁` and `R₂` agree everywhere on `S_x` for `d₀`-a.e. `x`, their canonical
tilt densities agree on `S_x` for `d₀`-a.e. `x`, and their selectors agree `d₀`-a.s. -/
theorem dpo_selector_well_defined {d₀ : Measure X} {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {F : Set (BoundedReward π₀)}
    (hC1 : CompactContinuousRewardClass d₀ π₀ F)
    (hsel : IsSupportArgMaxSelector π₀ F sel)
    {R₁ R₂ : BoundedReward π₀} (hR₁ : R₁ ∈ F) (hR₂ : R₂ ∈ F)
    (hpi : klTiltPolicy π₀ η R₁ = klTiltPolicy π₀ η R₂) :
    (∀ᵐ x ∂d₀, ∀ a ∈ supportAt π₀ x, R₁ (x, a) = R₂ (x, a)) ∧
      (∀ᵐ x ∂d₀, ∀ a ∈ supportAt π₀ x,
        klTiltDensity π₀ η R₁ x a = klTiltDensity π₀ η R₂ x a) ∧
      sel R₁ =ᵐ[d₀] sel R₂ := by
  have hsupp : ∀ᵐ x ∂d₀, ∀ a ∈ supportAt π₀ x, R₁ (x, a) = R₂ (x, a) := by
    filter_upwards [hC1.continuousOn_support R₁ hR₁, hC1.continuousOn_support R₂ hR₂] with x h1 h2
    have hlog1 :=
      MeasureTheory.log_rnDeriv_tilted_left_self (μ := π₀ x) (R₁.integrable_exp_slice η x)
    have hlog2 :=
      MeasureTheory.log_rnDeriv_tilted_left_self (μ := π₀ x) (R₂.integrable_exp_slice η x)
    have hpi_x : klTiltPolicy π₀ η R₁ x = klTiltPolicy π₀ η R₂ x := congrFun hpi x
    set c : ℝ := η⁻¹ * (Real.log (∫ a', Real.exp (η * R₁ (x, a')) ∂(π₀ x)) -
        Real.log (∫ a', Real.exp (η * R₂ (x, a')) ∂(π₀ x)))
    have hconst_ae : (fun a ↦ R₁ (x, a) - R₂ (x, a)) =ᵐ[π₀ x] fun _ ↦ c := by
      filter_upwards [hlog1, hlog2] with a ha1 ha2
      rw [← klTiltPolicy_eq_tilted, hpi_x, klTiltPolicy_eq_tilted] at ha1
      have : η * R₁ (x, a) - Real.log (∫ a', Real.exp (η * R₁ (x, a')) ∂(π₀ x)) =
          η * R₂ (x, a) - Real.log (∫ a', Real.exp (η * R₂ (x, a')) ∂(π₀ x)) := by
        rw [← ha1, ha2]
      have hmul : η * (R₁ (x, a) - R₂ (x, a)) = η * c := by
        dsimp only [c]; field_simp [hη.ne']; linarith
      exact mul_left_cancel₀ hη.ne' hmul
    have hc0 : c = 0 := by
      have hint : ∫ a, (R₁ (x, a) - R₂ (x, a)) ∂(π₀ x) = 0 := by
        rw [integral_sub (R₁.integrable_slice x) (R₂.integrable_slice x),
          (isCentered_iff _ _).mp (hC1.centered R₁ hR₁) x,
          (isCentered_iff _ _).mp (hC1.centered R₂ hR₂) x, sub_self]
      rw [integral_congr_ae hconst_ae] at hint
      simpa [integral_const] using hint
    have hzero_ae : (fun a ↦ R₁ (x, a) - R₂ (x, a)) =ᵐ[π₀ x] 0 := by
      filter_upwards [hconst_ae] with a ha
      rw [ha, hc0, Pi.zero_apply]
    rw [supportAt_eq_support] at h1 h2
    have hsub_cont : ContinuousOn (fun a ↦ R₁ (x, a) - R₂ (x, a)) (π₀ x).support := h1.sub h2
    have hEqOn := support_upgrade_zero hsub_cont hzero_ae
    intro a ha
    rw [supportAt_eq_support] at ha
    have : R₁ (x, a) - R₂ (x, a) = 0 := hEqOn ha
    linarith
  refine ⟨hsupp, ?_, ?_⟩
  · filter_upwards [hsupp] with x hx a ha
    have hZ : ∫ a', Real.exp (η * R₁ (x, a')) ∂(π₀ x) =
        ∫ a', Real.exp (η * R₂ (x, a')) ∂(π₀ x) := by
      refine integral_congr_ae ?_
      filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
      rw [hx a' ha']
    simp only [klTiltDensity_eq_div, hx a ha, hZ]
  · filter_upwards [hsupp] with x hx
    exact hsel.support_ext R₁ R₂ x hx

omit [BorelSpace A] in
/-- Exact one-sample and empirical DPO-to-MNL loss identity for pairwise feedback `K = 2`
(`main.tex:480-515, 2771-2806`):
`L̂_t^{DPO}(π_R) = L̂_t(R)`. -/
theorem dpo_empirical_risk_eq_mnl {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) (R' : BoundedReward π₀) (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin 2 → A) (ys : ℕ → Fin 2) :
    dpoEmpiricalRisk η t xs as ys (klTiltDensity π₀ η R') =
      empiricalRisk t xs as ys R' := by
  simp only [dpoEmpiricalRisk_eq_avg, empiricalRisk_eq_avg]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hZ_pos : 0 < ∫ a', Real.exp (η * R' (xs s, a')) ∂(π₀ (xs s)) :=
    integral_exp_pos (R'.integrable_exp_slice η (xs s))
  have hlog (a : A) :
      Real.log (klTiltDensity π₀ η R' (xs s) a) =
        η * R' (xs s, a) - Real.log (∫ a', Real.exp (η * R' (xs s, a')) ∂(π₀ (xs s))) := by
    rw [klTiltDensity_eq_div, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  rw [hlog, hlog]
  have hcancel : η⁻¹ * ((η * R' (xs s, as s (ys s)) -
        Real.log (∫ a', Real.exp (η * R' (xs s, a')) ∂(π₀ (xs s)))) -
      (η * R' (xs s, as s (1 - ys s)) -
        Real.log (∫ a', Real.exp (η * R' (xs s, a')) ∂(π₀ (xs s))))) =
      R' (xs s, as s (ys s)) - R' (xs s, as s (1 - ys s)) := by
    field_simp [hη.ne']; ring
  rw [hcancel, sigmoid_eq_inv]
  simp only [← mnlVec_apply]
  exact neg_log_sigmoid_eq_mnlLoss_two (mnlVec R' (xs s) (as s)) (ys s)

omit [BorelSpace A] in
/-- Equivalence of exact online DPO minimization and exact reward-space ERM
(`main.tex:2808-2814`). -/
theorem dpo_minimizer_iff_erm_minimizer {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) (F : Set (BoundedReward π₀)) (t : ℕ)
    (xs : ℕ → X) (as : ℕ → Fin 2 → A) (ys : ℕ → Fin 2)
    {Rhat : BoundedReward π₀} (hRhat : Rhat ∈ F) :
    (∀ R' ∈ F, dpoEmpiricalRisk η t xs as ys (klTiltDensity π₀ η Rhat) ≤
      dpoEmpiricalRisk η t xs as ys (klTiltDensity π₀ η R')) ↔
    IsERMMinimizer F t xs as ys Rhat := by
  simp only [isERMMinimizer_iff, dpo_empirical_risk_eq_mnl hη, hRhat, true_and]

omit [BorelSpace A] in
/-- Quantitative form of Theorem `thm:np_bounded_regret_dpo` (`main.tex:834-862, 2716-2867`):
for pairwise feedback `K = 2`, the exact online DPO iterates `π̂_t = π_{R̂_t}` (`t ≥ 1`) with
`π̂_0 = π₀` satisfy the exact same `O(1)` cumulative temperature-zero regret bound as RLHF. -/
theorem bounded_regret_online_dpo_explicit {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} (hP : P.Nonempty) {R : P_idx → BoundedReward π₀}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ 2}
    {Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀}
    (hRLHF : IsGreedyOnlineRLHF 2 d₀ π₀ η sel P R proc Rhat)
    {ε₀ γ₀ : ℝ} (hγ₀_pos : 0 < γ₀)
    (hiso : ∀ p ∈ P, ∀ q ∈ P,
      oneStepRegret d₀ sel (R p) (R q) = 0 ∨ ε₀ ≤ oneStepRegret d₀ sel (R p) (R q))
    (hγ₀ : ∀ p ∈ P, ∀ q ∈ P, ε₀ ≤ oneStepRegret d₀ sel (R p) (R q) →
      γ₀ ≤ populationLoss 2 d₀ π₀ (R p) (R q) - populationLoss 2 d₀ π₀ (R p) (R p)) :
    let BP : ℝ := uniformEnvelope (R '' P)
    let β : ℝ := tiltRatioBound η (R '' P)
    let γ : ℝ := β⁻¹ ^ 2 * γ₀
    let lmax : ℝ := Real.log (2 : ℕ) + 2 * BP
    let Nγ : ℕ :=
      (Metric.coveringNumber ⟨γ / 32, by
        dsimp only [γ, β]; rw [tiltRatioBound_eq_exp]; positivity⟩ (R '' P)).toNat
    let cγ : ℝ := γ ^ 2 / (128 * lmax ^ 2)
    let piHat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → X → Measure A :=
      fun p hp t ω ↦ klTiltPolicy π₀ η (Rhat p hp t ω)
    (∀ (p : P_idx) (hp : p ∈ P) (ω : (proc p hp).Ω),
      piHat p hp 0 ω = fun x ↦ π₀ x) ∧
    (∀ (p : P_idx) (hp : p ∈ P) (t : ℕ), 1 ≤ t → ∀ ω : (proc p hp).Ω,
      piHat p hp t ω ∈ dpoPolicyClass π₀ η (R '' P) ∧
      ∀ R' ∈ R '' P,
        dpoEmpiricalRisk η t (fun s ↦ (proc p hp).xs s ω) (fun s ↦ (proc p hp).as s ω)
          (fun s ↦ (proc p hp).ys s ω) (klTiltDensity π₀ η (Rhat p hp t ω)) ≤
        dpoEmpiricalRisk η t (fun s ↦ (proc p hp).xs s ω) (fun s ↦ (proc p hp).as s ω)
          (fun s ↦ (proc p hp).ys s ω) (klTiltDensity π₀ η R')) ∧
    (∀ (p : P_idx) (hp : p ∈ P) (T : ℕ),
      ∑ t ∈ Finset.range T,
        ∫ ω, dpoOneStepRegret d₀ sel (R p) (sel (Rhat p hp t ω)) ∂(proc p hp).P ≤
      maxRewardGap sel P R *
        (1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp ω
    funext x
    dsimp only
    rw [hRLHF.init_zero p hp ω, klTiltPolicy_zero]
  · intro p hp t ht ω
    have hERM := hRLHF.is_erm p hp t ht ω
    have hmem := ((isERMMinimizer_iff _ _ _ _ _ _).mp hERM).1
    exact ⟨(mem_dpoPolicyClass_iff _ _ _ _).mpr ⟨Rhat p hp t ω, hmem, rfl⟩,
      (dpo_minimizer_iff_erm_minimizer hη (R '' P) t _ _ _ hmem).mpr hERM⟩
  · intro p hp T
    have hreg := bounded_regret_online_rlhf_explicit (le_refl 2) hη hP hC1 hsel hRLHF
      hγ₀_pos hiso hγ₀ p hp T
    simpa only [cumulativeRegret_eq_sum, dpoOneStepRegret_eq_oneStepRegret] using hreg

/-- Theorem `thm:np_bounded_regret_dpo` (`main.tex:834-862, 2716-2867`): under `(C1)`–`(C2)`
for pairwise feedback `K = 2`, exact online DPO achieves constant `O(1)` cumulative
temperature-zero regret uniformly over all truths `p ∈ P` and all horizons `T ≥ 1`. -/
theorem bounded_regret_online_dpo {d₀ : Measure X}
    [IsProbabilityMeasure d₀] {π₀ : Kernel X A} [IsMarkovKernel π₀]
    {η : ℝ} (hη : 0 < η) {sel : (X × A → ℝ) → X → A}
    {P : Set P_idx} (hP : P.Nonempty) {R : P_idx → BoundedReward π₀} {Δmin : ℝ}
    (hC1 : CompactContinuousRewardClass d₀ π₀ (R '' P))
    (hC2 : HasRewardGap d₀ π₀ sel P R Δmin)
    (hsel : IsSupportArgMaxSelector π₀ (R '' P) sel)
    {proc : ∀ p ∈ P, OnlinePreferenceProcess π₀ 2}
    {Rhat : ∀ (p : P_idx) (hp : p ∈ P), ℕ → (proc p hp).Ω → BoundedReward π₀}
    (hRLHF : IsGreedyOnlineRLHF 2 d₀ π₀ η sel P R proc Rhat) :
    ∃ (ε₀ : ℝ), 0 < ε₀ ∧ ∃ (γ₀ : ℝ) (_ : 0 < γ₀),
      let BP : ℝ := uniformEnvelope (R '' P)
      let β : ℝ := tiltRatioBound η (R '' P)
      let γ : ℝ := β⁻¹ ^ 2 * γ₀
      let lmax : ℝ := Real.log (2 : ℕ) + 2 * BP
      let Nγ : ℕ :=
        (Metric.coveringNumber ⟨γ / 32, by
          dsimp only [γ, β]; rw [tiltRatioBound_eq_exp]; positivity⟩ (R '' P)).toNat
      let cγ : ℝ := γ ^ 2 / (128 * lmax ^ 2)
      let C : ℝ := maxRewardGap sel P R *
        (1 + (⌈cγ⁻¹ * Real.log (2 * (Nγ : ℝ))⌉₊ : ℝ) + (Real.exp cγ - 1)⁻¹)
      (∀ (p : P_idx) (hp : p ∈ P) (T : ℕ),
        ∑ t ∈ Finset.range T,
          ∫ ω, dpoOneStepRegret d₀ sel (R p) (sel (Rhat p hp t ω)) ∂(proc p hp).P ≤ C) ∧
      BddAbove {r : ℝ | ∃ (p : P_idx) (hp : p ∈ P) (T : ℕ), 1 ≤ T ∧
        r = ∑ t ∈ Finset.range T,
          ∫ ω, dpoOneStepRegret d₀ sel (R p) (sel (Rhat p hp t ω)) ∂(proc p hp).P} ∧
      sSup {r : ℝ | ∃ (p : P_idx) (hp : p ∈ P) (T : ℕ), 1 ≤ T ∧
        r = ∑ t ∈ Finset.range T,
          ∫ ω, dpoOneStepRegret d₀ sel (R p) (sel (Rhat p hp t ω)) ∂(proc p hp).P} ≤ C := by
  simpa only [cumulativeRegret_eq_sum, dpoOneStepRegret_eq_oneStepRegret] using
    bounded_regret_online_rlhf (le_refl 2) hη hP hC1 hC2 hsel hRLHF

end OnlineDPO

end Papers.arxiv_2604_17207
