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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2604_17207.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reward Family Examples and Analytic Foundations (`arXiv:2604.17207`, Appendix D)

This module proves the first half of Appendix D of Enoch Hyunwook Kang, *Demystifying the
Unreasonable Effectiveness of Greedy Alignment Methods* (`arXiv:2604.17207`):

* `linear_class_compact_continuous`: Proposition `prop:linear_class_compact_continuous`
  (`main.tex:1067-1151`), centered linear reward classes satisfy Condition `(C1)`.
* `neural_class_compact_continuous`: Proposition `prop:neural_class_compact_continuous`
  (`main.tex:1153-1238`), centered neural reward classes satisfy Condition `(C1)`.
* `pi0_centering_wlog_psi`: Lemma `lem:pi0_centering_wlog_psi` (`main.tex:1271-1326`),
  `π₀`-centering leaves MNL probabilities, KL-tilts, argmax sets, and oscillation invariant.
* `mnl_loss_basic`: Lemma `lem:mnl_loss_basic` (`main.tex:1328-1387`), boundedness and
  `2`-Lipschitzness of the MNL log-loss.
* `excess_is_kl_support`: Lemma `lem:excess_is_kl_support` (`main.tex:1389-1422`), one-step
  expected excess MNL loss equals choice-model KL divergence.
* `slate_domination_betaK`: Lemma `lem:slate_domination_betaK` (`main.tex:1424-1459`),
  `β^{-K}` domination of `K`-fold slate expectations.
* `greedy_kl_tilt_lr`: Lemma `lem:greedy_kl_tilt_lr` (`main.tex:1461-1519`), two-sided
  `exp(± 2 η B)` Radon–Nikodym bound for KL-tilted policies under `B`-oscillation bounds.
* `support_upgrade`: Lemma `lem:support_upgrade` (`main.tex:2202-2253`), supportwise upgrade
  of almost-sure equality for continuous functions on `supp(μ)`.
-/

public section

namespace Papers.arxiv_2604_17207

open MeasureTheory ProbabilityTheory Finset Set TopologicalSpace
open PaperLib.InformationTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

section CenteringAndOscillation

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- Helper: adding a finite real constant is an order isomorphism on `EReal`. -/
private noncomputable def erealAddConstIso (c : ℝ) : EReal ≃o EReal where
  toFun y := y + (c : EReal)
  invFun y := y + ((-c : ℝ) : EReal)
  left_inv y := by
    cases y using EReal.rec
    · simp
    · simp only [← EReal.coe_add]; congr 1; ring
    · simp
  right_inv y := by
    cases y using EReal.rec
    · simp
    · simp only [← EReal.coe_add]; congr 1; ring
    · simp
  map_rel_iff' := by
    intro y₁ y₂
    change y₁ + (c : EReal) ≤ y₂ + (c : EReal) ↔ y₁ ≤ y₂
    constructor
    · intro h
      have h' : y₁ + (c : EReal) + ((-c : ℝ) : EReal) ≤ y₂ + (c : EReal) + ((-c : ℝ) : EReal) :=
        add_le_add h le_rfl
      have hl : y₁ + (c : EReal) + ((-c : ℝ) : EReal) = y₁ := by
        cases y₁ using EReal.rec
        · simp
        · simp only [← EReal.coe_add]; congr 1; ring
        · simp
      have hr : y₂ + (c : EReal) + ((-c : ℝ) : EReal) = y₂ := by
        cases y₂ using EReal.rec
        · simp
        · simp only [← EReal.coe_add]; congr 1; ring
        · simp
      rwa [hl, hr] at h'
    · intro h
      exact add_le_add h le_rfl

omit [MetricSpace A] [SeparableSpace A] [BorelSpace A] in
private lemma essSup_ereal_ne_bot {μ : Measure A} [IsProbabilityMeasure μ] (g : A → ℝ) :
    essSup (fun a ↦ (g a : EReal)) μ ≠ ⊥ := by
  intro hbot
  have hle : ∀ᵐ a ∂μ, (g a : EReal) ≤ ⊥ := by
    rw [← hbot]; exact ae_le_essSup
  have hfalse : ∀ᵐ _ ∂μ, False :=
    hle.mono fun a ha ↦ EReal.coe_ne_bot (g a) (le_bot_iff.mp ha)
  have hzero : μ Set.univ = 0 := by
    simpa using ae_iff.mp hfalse
  exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp hzero)

omit [MetricSpace A] [SeparableSpace A] [BorelSpace A] in
private lemma essInf_ereal_ne_top {μ : Measure A} [IsProbabilityMeasure μ] (g : A → ℝ) :
    essInf (fun a ↦ (g a : EReal)) μ ≠ ⊤ := by
  intro htop
  have hge : ∀ᵐ a ∂μ, (⊤ : EReal) ≤ (g a : EReal) := by
    rw [← htop]; exact ae_essInf_le
  have hfalse : ∀ᵐ _ ∂μ, False :=
    hge.mono fun a ha ↦ EReal.coe_ne_top (g a) (top_le_iff.mp ha)
  have hzero : μ Set.univ = 0 := by
    simpa using ae_iff.mp hfalse
  exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp hzero)

omit [SeparableSpace A] [BorelSpace A] in
/-- Lemma `lem:pi0_centering_wlog_psi` (`main.tex:1271-1326`): `π₀`-centering leaves MNL choice
probabilities, KL-tilted policies, temperature-zero argmax sets, and `π₀`-essential oscillation
invariant. -/
theorem pi0_centering_wlog_psi (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (R : X × A → ℝ) (η : ℝ) (x : X) {K : ℕ} (a : Fin K → A) :
    mnlChoiceProb (centerReward π₀ R) x a = mnlChoiceProb R x a ∧
      klTiltPolicy π₀ η (centerReward π₀ R) x = klTiltPolicy π₀ η R x ∧
      argMaxSet (supportAt π₀ x) (fun b ↦ centerReward π₀ R (x, b)) =
        argMaxSet (supportAt π₀ x) (fun b ↦ R (x, b)) ∧
      essOsc π₀ (centerReward π₀ R) x = essOsc π₀ R x := by
  set c : ℝ := ∫ a', R (x, a') ∂(π₀ x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    rw [mnlChoiceProb_apply, mnlChoiceProb_apply]
    have hvec : mnlVec (centerReward π₀ R) x a = fun j ↦ mnlVec R x a j - c := by
      funext j
      rw [mnlVec_apply, mnlVec_apply, centerReward_apply]
    rw [hvec, mnlProb_sub_const]
  · simp only [klTiltPolicy_eq_tilted, centerReward_apply, mul_sub]
    by_cases h_int : Integrable (fun b ↦ Real.exp (η * R (x, b))) (π₀ x)
    · ext s hs
      rw [tilted_apply' _ _ hs, tilted_apply' _ _ hs]
      congr 1; funext b
      have hZ : ∫ a', Real.exp (η * R (x, a') - η * c) ∂(π₀ x) =
          Real.exp (-(η * c)) * ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) := by
        have hEq : (fun a' ↦ Real.exp (η * R (x, a') - η * c)) =
            fun a' ↦ Real.exp (-(η * c)) * Real.exp (η * R (x, a')) := by
          ext a'; rw [Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg]
        rw [hEq, integral_const_mul]
      rw [hZ, Real.exp_sub]
      congr 1
      have he : Real.exp (η * c) ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_neg]
      dsimp only [c]
      field_simp [he]
    · have h_not_int' : ¬ Integrable (fun b ↦ Real.exp (η * R (x, b) - η * c)) (π₀ x) := by
        intro h_int'
        apply h_int
        have hEq : (fun b ↦ Real.exp (η * R (x, b))) =
            fun b ↦ Real.exp (η * c) * Real.exp (η * R (x, b) - η * c) := by
          ext b; rw [← Real.exp_add]; ring_nf
        rw [hEq]
        exact h_int'.const_mul _
      rw [tilted_of_not_integrable h_int, tilted_of_not_integrable h_not_int']
  · have hfun : (fun b ↦ centerReward π₀ R (x, b)) = fun b ↦ R (x, b) - c := by
      funext b; exact centerReward_apply π₀ R x b
    rw [hfun]
    exact argMaxSet_sub_const (supportAt π₀ x) (fun b ↦ R (x, b)) c
  · simp only [essOsc_eq_sub, centerReward_apply]
    have hsup : essSup (fun b ↦ ((R (x, b) - c : ℝ) : EReal)) (π₀ x) =
        essSup (fun b ↦ (R (x, b) : EReal)) (π₀ x) + ((-c : ℝ) : EReal) := by
      have := (erealAddConstIso (-c)).essSup_apply (fun b ↦ (R (x, b) : EReal)) (π₀ x)
      simpa [erealAddConstIso, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using this.symm
    have hinf : essInf (fun b ↦ ((R (x, b) - c : ℝ) : EReal)) (π₀ x) =
        essInf (fun b ↦ (R (x, b) : EReal)) (π₀ x) + ((-c : ℝ) : EReal) := by
      have := (erealAddConstIso (-c)).essInf_apply (fun b ↦ (R (x, b) : EReal)) (π₀ x)
      simpa [erealAddConstIso, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using this.symm
    rw [hsup, hinf]
    set M := essSup (fun b ↦ (R (x, b) : EReal)) (π₀ x)
    set m := essInf (fun b ↦ (R (x, b) : EReal)) (π₀ x)
    have hM : M ≠ ⊥ := essSup_ereal_ne_bot (fun b ↦ R (x, b))
    have hm : m ≠ ⊤ := essInf_ereal_ne_top (fun b ↦ R (x, b))
    clear_value M m
    cases M using EReal.rec with
    | bot => exact absurd rfl hM
    | top =>
      cases m using EReal.rec with
      | top => exact absurd rfl hm
      | bot => simp
      | coe r => simp
    | coe r₁ =>
      cases m using EReal.rec with
      | top => exact absurd rfl hm
      | bot => simp
      | coe r₂ =>
        simp only [← EReal.coe_add, ← EReal.coe_sub]
        congr 1; ring

end CenteringAndOscillation

section RewardClassExamples

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- Centered linear reward `R_θ(x, a) = ⟨θ, φ(x, a)⟩ - E_{A ∼ π₀(·|x)}[⟨θ, φ(x, A)⟩]` as a
`BoundedReward π₀`. -/
noncomputable def centeredLinearReward {d : ℕ} (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (φ : X × A → EuclideanSpace ℝ (Fin d)) (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hφ_bdd : ∀ x : X, ∀ a ∈ supportAt π₀ x, ‖φ (x, a)‖ ≤ Mφ)
    (θ : EuclideanSpace ℝ (Fin d)) : BoundedReward π₀ where
  toFun p := ⟪θ, φ p⟫ - ∫ a', ⟪θ, φ (p.1, a')⟫ ∂(π₀ p.1)
  measurable_toFun := by
    have h1 : Measurable (fun p : X × A ↦ ⟪θ, φ p⟫) :=
      (continuous_const.inner continuous_id).measurable.comp hφ_meas
    have h2 : Measurable (fun x : X ↦ ∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x)) :=
      h1.stronglyMeasurable.integral_kernel_prod_right'.measurable
    exact h1.sub (h2.comp measurable_fst)
  memℓp_support := by
    rw [memℓp_infty_iff]
    refine ⟨2 * ‖θ‖ * max Mφ 0, ?_⟩
    rintro _ ⟨⟨⟨x, a⟩, ha⟩, rfl⟩
    have ha' : a ∈ supportAt π₀ x := (mem_supportGraph_iff π₀ (x, a)).mp ha
    have h1 : |⟪θ, φ (x, a)⟫| ≤ ‖θ‖ * max Mφ 0 := by
      calc |⟪θ, φ (x, a)⟫| ≤ ‖θ‖ * ‖φ (x, a)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖θ‖ * max Mφ 0 :=
          mul_le_mul_of_nonneg_left ((hφ_bdd x a ha').trans (le_max_left _ _)) (norm_nonneg _)
    have h2 : |∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x)| ≤ ‖θ‖ * max Mφ 0 := by
      calc |∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x)|
          ≤ ∫ a', |⟪θ, φ (x, a')⟫| ∂(π₀ x) := abs_integral_le_integral_abs
        _ ≤ ∫ _a', (‖θ‖ * max Mφ 0) ∂(π₀ x) := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine Integrable.abs (Integrable.of_bound ?_ (‖θ‖ * max Mφ 0) ?_)
            · exact ((continuous_const.inner continuous_id).measurable.comp
                (hφ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            · filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
              calc ‖⟪θ, φ (x, a')⟫‖ = |⟪θ, φ (x, a')⟫| := Real.norm_eq_abs _
                _ ≤ ‖θ‖ * ‖φ (x, a')‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖θ‖ * max Mφ 0 :=
                  mul_le_mul_of_nonneg_left
                    ((hφ_bdd x a' ha').trans (le_max_left _ _)) (norm_nonneg _)
          · filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
            calc |⟪θ, φ (x, a')⟫| ≤ ‖θ‖ * ‖φ (x, a')‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖θ‖ * max Mφ 0 :=
                mul_le_mul_of_nonneg_left
                  ((hφ_bdd x a' ha').trans (le_max_left _ _)) (norm_nonneg _)
        _ = ‖θ‖ * max Mφ 0 := by simp [integral_const]
    have htri : |⟪θ, φ (x, a)⟫ - ∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x)| ≤
        |⟪θ, φ (x, a)⟫| + |∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x)| := abs_sub _ _
    dsimp only
    rw [Real.norm_eq_abs]
    linarith

omit [BorelSpace A] in
private lemma centeredLinearReward_apply {d : ℕ} (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (φ : X × A → EuclideanSpace ℝ (Fin d)) (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hφ_bdd : ∀ x : X, ∀ a ∈ supportAt π₀ x, ‖φ (x, a)‖ ≤ Mφ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (a : A) :
    centeredLinearReward π₀ φ hφ_meas hφ_bdd θ (x, a) =
      ⟪θ, φ (x, a)⟫ - ∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x) := by rfl

omit [BorelSpace A] in
/-- Proposition `prop:linear_class_compact_continuous` (`main.tex:1067-1151`): centered linear
reward classes over a compact parameter set `Θ ⊆ ℝ^d` with uniformly support-bounded continuous
features satisfy Condition `(C1)`. -/
theorem linear_class_compact_continuous {d : ℕ} (d₀ : Measure X) (π₀ : Kernel X A)
    [IsMarkovKernel π₀] {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : IsCompact Θ)
    (φ : X × A → EuclideanSpace ℝ (Fin d)) (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_bdd : ∀ x : X, ∀ a ∈ supportAt π₀ x, ‖φ (x, a)‖ ≤ Mφ)
    (hφ_cont : ∀ᵐ x ∂d₀, ContinuousOn (fun a ↦ φ (x, a)) (supportAt π₀ x)) :
    CompactContinuousRewardClass d₀ π₀
      (centeredLinearReward π₀ φ hφ_meas hφ_bdd '' Θ) := by
  have hlip : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin d),
      dist (centeredLinearReward π₀ φ hφ_meas hφ_bdd θ₁)
        (centeredLinearReward π₀ φ hφ_meas hφ_bdd θ₂) ≤ 2 * Mφ * ‖θ₁ - θ₂‖ := by
    intro θ₁ θ₂
    rw [dist_le_iff _ _ (by positivity)]
    intro x a ha
    have hdiff : centeredLinearReward π₀ φ hφ_meas hφ_bdd θ₁ (x, a) -
        centeredLinearReward π₀ φ hφ_meas hφ_bdd θ₂ (x, a) =
        ⟪θ₁ - θ₂, φ (x, a)⟫ - ∫ a', ⟪θ₁ - θ₂, φ (x, a')⟫ ∂(π₀ x) := by
      have hint (θ : EuclideanSpace ℝ (Fin d)) :
          Integrable (fun a' ↦ ⟪θ, φ (x, a')⟫) (π₀ x) := by
        refine Integrable.of_bound
          ((continuous_const.inner continuous_id).measurable.comp
            (hφ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (‖θ‖ * Mφ) ?_
        filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
        calc ‖⟪θ, φ (x, a')⟫‖ = |⟪θ, φ (x, a')⟫| := Real.norm_eq_abs _
          _ ≤ ‖θ‖ * ‖φ (x, a')‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖θ‖ * Mφ := mul_le_mul_of_nonneg_left (hφ_bdd x a' ha') (norm_nonneg _)
      simp only [centeredLinearReward_apply, inner_sub_left]
      rw [integral_sub (hint θ₁) (hint θ₂)]
      ring
    rw [hdiff]
    have h1 : |⟪θ₁ - θ₂, φ (x, a)⟫| ≤ Mφ * ‖θ₁ - θ₂‖ := by
      calc |⟪θ₁ - θ₂, φ (x, a)⟫| ≤ ‖θ₁ - θ₂‖ * ‖φ (x, a)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖θ₁ - θ₂‖ * Mφ := mul_le_mul_of_nonneg_left (hφ_bdd x a ha) (norm_nonneg _)
        _ = Mφ * ‖θ₁ - θ₂‖ := mul_comm _ _
    have h2 : |∫ a', ⟪θ₁ - θ₂, φ (x, a')⟫ ∂(π₀ x)| ≤ Mφ * ‖θ₁ - θ₂‖ := by
      calc |∫ a', ⟪θ₁ - θ₂, φ (x, a')⟫ ∂(π₀ x)|
          ≤ ∫ a', |⟪θ₁ - θ₂, φ (x, a')⟫| ∂(π₀ x) := abs_integral_le_integral_abs
        _ ≤ ∫ _a', (Mφ * ‖θ₁ - θ₂‖) ∂(π₀ x) := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine Integrable.abs (Integrable.of_bound ?_ (Mφ * ‖θ₁ - θ₂‖) ?_)
            · exact ((continuous_const.inner continuous_id).measurable.comp
                (hφ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            · filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
              calc ‖⟪θ₁ - θ₂, φ (x, a')⟫‖ = |⟪θ₁ - θ₂, φ (x, a')⟫| := Real.norm_eq_abs _
                _ ≤ ‖θ₁ - θ₂‖ * ‖φ (x, a')‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖θ₁ - θ₂‖ * Mφ := mul_le_mul_of_nonneg_left (hφ_bdd x a' ha') (norm_nonneg _)
                _ = Mφ * ‖θ₁ - θ₂‖ := mul_comm _ _
          · filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
            calc |⟪θ₁ - θ₂, φ (x, a')⟫| ≤ ‖θ₁ - θ₂‖ * ‖φ (x, a')‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖θ₁ - θ₂‖ * Mφ := mul_le_mul_of_nonneg_left (hφ_bdd x a' ha') (norm_nonneg _)
              _ = Mφ * ‖θ₁ - θ₂‖ := mul_comm _ _
        _ = Mφ * ‖θ₁ - θ₂‖ := by simp [integral_const]
    exact (abs_sub _ _).trans (by linarith)
  have hcont : Continuous (centeredLinearReward π₀ φ hφ_meas hφ_bdd) := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / (2 * Mφ + 1), div_pos hε (by positivity), fun θ' hθ' ↦ ?_⟩
    rw [dist_eq_norm] at hθ'
    calc dist (centeredLinearReward π₀ φ hφ_meas hφ_bdd θ')
          (centeredLinearReward π₀ φ hφ_meas hφ_bdd θ)
        ≤ 2 * Mφ * ‖θ' - θ‖ := hlip θ' θ
      _ ≤ (2 * Mφ + 1) * ‖θ' - θ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (2 * Mφ + 1) * (ε / (2 * Mφ + 1)) :=
          mul_lt_mul_of_pos_left hθ' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ⟨hΘ.image hcont, ?_, ?_⟩
  · rintro _ ⟨θ, _, rfl⟩
    filter_upwards [hφ_cont] with x hx
    have hEq : (fun a ↦ centeredLinearReward π₀ φ hφ_meas hφ_bdd θ (x, a)) =
        fun a ↦ ⟪θ, φ (x, a)⟫ - ∫ a', ⟪θ, φ (x, a')⟫ ∂(π₀ x) :=
      funext fun a ↦ centeredLinearReward_apply π₀ φ hφ_meas hφ_bdd θ x a
    rw [hEq]
    exact ((continuous_const.inner continuous_id).comp_continuousOn hx).sub continuousOn_const
  · rintro _ ⟨θ, _, rfl⟩
    rw [isCentered_iff]
    intro x
    have hint : Integrable (fun a' ↦ ⟪θ, φ (x, a')⟫) (π₀ x) := by
      refine Integrable.of_bound
        ((continuous_const.inner continuous_id).measurable.comp
          (hφ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (‖θ‖ * Mφ) ?_
      filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
      calc ‖⟪θ, φ (x, a')⟫‖ = |⟪θ, φ (x, a')⟫| := Real.norm_eq_abs _
        _ ≤ ‖θ‖ * ‖φ (x, a')‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖θ‖ * Mφ := mul_le_mul_of_nonneg_left (hφ_bdd x a' ha') (norm_nonneg _)
    simp only [centeredLinearReward_apply]
    rw [integral_sub hint (integrable_const _)]
    simp [integral_const]

/-- Centered neural reward `R_θ(x, a) = f_θ(x, a) - E_{A ∼ π₀(·|x)}[f_θ(x, A)]` as a
`BoundedReward π₀`. -/
noncomputable def centeredNeuralReward {m : ℕ} (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (f : EuclideanSpace ℝ (Fin m) → BoundedReward π₀)
    (θ : EuclideanSpace ℝ (Fin m)) : BoundedReward π₀ where
  toFun p := f θ p - ∫ a', f θ (p.1, a') ∂(π₀ p.1)
  measurable_toFun :=
    (f θ).measurable_toFun.sub
      (((f θ).measurable_toFun.stronglyMeasurable.integral_kernel_prod_right'.measurable).comp
        measurable_fst)
  memℓp_support := by
    rw [memℓp_infty_iff]
    refine ⟨2 * suppNorm (f θ), ?_⟩
    rintro _ ⟨⟨⟨x, a⟩, ha⟩, rfl⟩
    have ha' : a ∈ supportAt π₀ x := (mem_supportGraph_iff π₀ (x, a)).mp ha
    have h1 : |f θ (x, a)| ≤ suppNorm (f θ) := abs_apply_le_suppNorm (f θ) ha'
    have h2 : |∫ a', f θ (x, a') ∂(π₀ x)| ≤ suppNorm (f θ) := by
      calc |∫ a', f θ (x, a') ∂(π₀ x)|
          ≤ ∫ a', |f θ (x, a')| ∂(π₀ x) := abs_integral_le_integral_abs
        _ ≤ ∫ _a', suppNorm (f θ) ∂(π₀ x) := by
          refine integral_mono_ae ((f θ).integrable_slice x).abs (integrable_const _) ?_
          filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
          exact abs_apply_le_suppNorm (f θ) ha'
        _ = suppNorm (f θ) := by simp [integral_const]
    dsimp only
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)

omit [BorelSpace A] in
private lemma centeredNeuralReward_apply {m : ℕ} (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (f : EuclideanSpace ℝ (Fin m) → BoundedReward π₀)
    (θ : EuclideanSpace ℝ (Fin m)) (x : X) (a : A) :
    centeredNeuralReward π₀ f θ (x, a) = f θ (x, a) - ∫ a', f θ (x, a') ∂(π₀ x) := by rfl

omit [BorelSpace A] in
/-- Proposition `prop:neural_class_compact_continuous` (`main.tex:1153-1238`): centered parametric /
neural reward classes continuous into `ℓ∞(S_{π₀})` over a compact parameter set `Θ ⊆ ℝ^m`
satisfy Condition `(C1)`. -/
theorem neural_class_compact_continuous {m : ℕ} (d₀ : Measure X) (π₀ : Kernel X A)
    [IsMarkovKernel π₀] {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsCompact Θ)
    (f : EuclideanSpace ℝ (Fin m) → BoundedReward π₀)
    (hf_cont_a : ∀ᵐ x ∂d₀, ∀ θ ∈ Θ, ContinuousOn (fun a ↦ f θ (x, a)) (supportAt π₀ x))
    (hf_cont_θ : ContinuousOn f Θ) :
    CompactContinuousRewardClass d₀ π₀ (centeredNeuralReward π₀ f '' Θ) := by
  have hlip : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin m),
      dist (centeredNeuralReward π₀ f θ₁) (centeredNeuralReward π₀ f θ₂) ≤
        2 * dist (f θ₁) (f θ₂) := by
    intro θ₁ θ₂
    rw [dist_le_iff _ _ (mul_nonneg zero_le_two dist_nonneg)]
    intro x a ha
    have hdiff : centeredNeuralReward π₀ f θ₁ (x, a) - centeredNeuralReward π₀ f θ₂ (x, a) =
        (f θ₁ (x, a) - f θ₂ (x, a)) - ∫ a', (f θ₁ (x, a') - f θ₂ (x, a')) ∂(π₀ x) := by
      simp only [centeredNeuralReward_apply]
      rw [integral_sub ((f θ₁).integrable_slice x) ((f θ₂).integrable_slice x)]
      ring
    rw [hdiff]
    have h1 : |f θ₁ (x, a) - f θ₂ (x, a)| ≤ dist (f θ₁) (f θ₂) := abs_sub_le_dist _ _ ha
    have h2 : |∫ a', (f θ₁ (x, a') - f θ₂ (x, a')) ∂(π₀ x)| ≤ dist (f θ₁) (f θ₂) := by
      calc |∫ a', (f θ₁ (x, a') - f θ₂ (x, a')) ∂(π₀ x)|
          ≤ ∫ a', |f θ₁ (x, a') - f θ₂ (x, a')| ∂(π₀ x) := abs_integral_le_integral_abs
        _ ≤ ∫ _a', dist (f θ₁) (f θ₂) ∂(π₀ x) := by
          refine integral_mono_ae
            (((f θ₁).integrable_slice x).sub ((f θ₂).integrable_slice x)).abs
            (integrable_const _) ?_
          filter_upwards [supportAt_mem_ae π₀ x] with a' ha'
          exact abs_sub_le_dist _ _ ha'
        _ = dist (f θ₁) (f θ₂) := by simp [integral_const]
    exact (abs_sub _ _).trans (by linarith)
  have hcont : ContinuousOn (centeredNeuralReward π₀ f) Θ := by
    intro θ hθ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf_cont_θ θ hθ) (ε / 2)
      (half_pos hε)
    refine ⟨δ, hδ, fun θ' hθ' hdist ↦ ?_⟩
    exact (hlip θ' θ).trans_lt (by linarith [hclose hθ' hdist])
  refine ⟨hΘ.image_of_continuousOn hcont, ?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    filter_upwards [hf_cont_a] with x hx
    have hEq : (fun a ↦ centeredNeuralReward π₀ f θ (x, a)) =
        fun a ↦ f θ (x, a) - ∫ a', f θ (x, a') ∂(π₀ x) :=
      funext fun a ↦ centeredNeuralReward_apply π₀ f θ x a
    rw [hEq]
    exact (hx θ hθ).sub continuousOn_const
  · rintro _ ⟨θ, _, rfl⟩
    rw [isCentered_iff]
    intro x
    simp only [centeredNeuralReward_apply]
    rw [integral_sub ((f θ).integrable_slice x) (integrable_const _)]
    simp [integral_const]

end RewardClassExamples

section MnlAndTiltLemmas

variable {X A : Type*} [MeasurableSpace X] [MetricSpace A] [SeparableSpace A]
  [MeasurableSpace A] [BorelSpace A]

/-- Lemma `lem:mnl_loss_basic` (`main.tex:1328-1387`): boundedness and `2`-Lipschitzness of the
multinomial logit negative log-likelihood. -/
theorem mnl_loss_basic {K : ℕ} [NeZero K] {v : Fin K → ℝ} {B : ℝ}
    (hosc : ∀ j k : Fin K, v j - v k ≤ 2 * B) (y : Fin K) :
    (0 ≤ mnlLoss v y ∧ mnlLoss v y ≤ Real.log K + 2 * B) ∧
      ∀ v' : Fin K → ℝ, |mnlLoss v y - mnlLoss v' y| ≤ 2 * ‖v - v'‖ :=
  ⟨⟨mnlLoss_nonneg v y, mnlLoss_le_of_osc_le hosc y⟩,
    fun v' ↦ abs_mnlLoss_sub_le v v' y⟩

omit [MeasurableSpace X] [MetricSpace A] [SeparableSpace A] [MeasurableSpace A] [BorelSpace A] in
/-- Lemma `lem:excess_is_kl_support` (`main.tex:1389-1422`): one-step expected excess MNL log-loss
equals the choice-model KL divergence `KL(P_{R⋆}(·|x, a) ‖ P_R(·|x, a))`. -/
theorem excess_is_kl_support {K : ℕ} [NeZero K] (Rstar R : X × A → ℝ) (x : X) (a : Fin K → A) :
    ∑ k : Fin K, mnlChoiceProb Rstar x a k *
        (mnlLoss (mnlVec R x a) k - mnlLoss (mnlVec Rstar x a) k) =
      (InformationTheory.klDiv (mnlChoiceMeasure Rstar x a) (mnlChoiceMeasure R x a)).toReal := by
  simp only [mnlChoiceProb_apply, mnlChoiceMeasure_eq]
  exact mnlExcessLoss_eq_toReal_klDiv (mnlVec Rstar x a) (mnlVec R x a)

omit [MetricSpace A] [SeparableSpace A] [BorelSpace A] in
/-- Helper: `Measure.pi` respects scalar-measure domination `c • μ ≤ ν`. -/
theorem smul_pow_slateMeasure_le {K : ℕ} {μ ν : Measure A} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ≥0∞} (h : c • μ ≤ ν) :
    (c ^ K) • slateMeasure K μ ≤ slateMeasure K ν := by
  induction K with
  | zero =>
    rw [pow_zero, one_smul]
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    by_cases h0 : (Fin.elim0 : Fin 0 → A) ∈ s
    · have hs_eq : s = Set.univ := Set.eq_univ_of_forall fun f ↦ by
        convert h0
      simp [hs_eq, measure_univ]
    · have hs_eq : s = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦
        h0 (by convert hf)
      simp [hs_eq]
  | succ K ih =>
    rw [slateMeasure_succ_eq_map_prod K μ, slateMeasure_succ_eq_map_prod K ν]
    have hsmul_prod :
        (c ^ (K + 1)) • (μ.prod (slateMeasure K μ)) =
          (c • μ).prod ((c ^ K) • slateMeasure K μ) := by
      have : IsFiniteMeasure (c • μ) := by
        have hle : (c • μ) Set.univ ≤ ν Set.univ := h Set.univ
        exact ⟨lt_of_le_of_lt hle (measure_lt_top ν Set.univ)⟩
      have : IsFiniteMeasure ((c ^ K) • slateMeasure K μ) := by
        have hle : ((c ^ K) • slateMeasure K μ) Set.univ ≤ (slateMeasure K ν) Set.univ :=
          ih Set.univ
        exact ⟨lt_of_le_of_lt hle (measure_lt_top _ Set.univ)⟩
      refine (Measure.prod_eq fun s t _ _ ↦ ?_).symm
      rw [smul_apply, smul_eq_mul, Measure.prod_prod, smul_apply, smul_eq_mul,
        smul_apply, smul_eq_mul, pow_succ']
      ring
    have hprod : (c ^ (K + 1)) • (μ.prod (slateMeasure K μ)) ≤ ν.prod (slateMeasure K ν) := by
      rw [hsmul_prod]
      exact Measure.prod_mono h ih
    have hmeas : Measurable (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ A) 0).symm :=
      MeasurableEquiv.measurable _
    rw [← Measure.map_smul]
    · exact Measure.map_mono hprod hmeas
    · exact hmeas.aemeasurable

omit [MetricSpace A] [SeparableSpace A] [BorelSpace A] in
private lemma smul_le_of_ae_rnDeriv_le {μ ν : Measure A} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ≥0∞} (hac : ν ≪ μ)
    (hlr : ∀ᵐ a ∂μ, c ≤ ν.rnDeriv μ a) :
    c • μ ≤ ν := by
  rw [Measure.le_iff]
  intro s hs
  have h_with : ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hac).symm
  calc (c • μ) s = c * μ s := rfl
    _ = ∫⁻ _a in s, c ∂μ := (setLIntegral_const s c).symm
    _ ≤ ∫⁻ a in s, ν.rnDeriv μ a ∂μ := setLIntegral_mono_ae' hs (hlr.mono fun _ ha _ ↦ ha)
    _ = ν s := by conv_rhs => rw [h_with, withDensity_apply _ hs]

omit [MetricSpace A] [SeparableSpace A] [BorelSpace A] in
/-- Lemma `lem:slate_domination_betaK` (`main.tex:1424-1459`): if `dπ/dπ₀ ≥ β⁻¹` `π₀`-a.s.
with `π ≪ π₀` and `β > 0`, then for every nonnegative measurable `g : (Fin K → A) → ℝ≥0∞`,
`∫⁻ a, g a dπ^{\otimes K} ≥ β^{-K} ∫⁻ a, g a dπ₀^{\otimes K}`. -/
theorem slate_domination_betaK_lintegral (K : ℕ) (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (x : X) (π : Measure A) [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β)
    (hac : π ≪ π₀ x) (hlr : ∀ᵐ a ∂(π₀ x), ENNReal.ofReal β⁻¹ ≤ π.rnDeriv (π₀ x) a)
    (g : (Fin K → A) → ℝ≥0∞) :
    ENNReal.ofReal (β⁻¹ ^ K) * ∫⁻ a, g a ∂(slateMeasure K (π₀ x)) ≤
      ∫⁻ a, g a ∂(slateMeasure K π) := by
  have hdom : ENNReal.ofReal β⁻¹ • π₀ x ≤ π := smul_le_of_ae_rnDeriv_le hac hlr
  have hpi := smul_pow_slateMeasure_le (K := K) hdom
  rw [ENNReal.ofReal_pow (inv_nonneg.mpr hβ.le)]
  calc ENNReal.ofReal β⁻¹ ^ K * ∫⁻ a, g a ∂(slateMeasure K (π₀ x))
      = ∫⁻ a, g a ∂((ENNReal.ofReal β⁻¹ ^ K) • slateMeasure K (π₀ x)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ a, g a ∂(slateMeasure K π) := lintegral_mono' hpi le_rfl

omit [MetricSpace A] [SeparableSpace A] [BorelSpace A] in
/-- Real-integral form of Lemma `lem:slate_domination_betaK` (`main.tex:1424-1459`). -/
theorem slate_domination_betaK (K : ℕ) (π₀ : Kernel X A) [IsMarkovKernel π₀]
    (x : X) (π : Measure A) [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β)
    (hac : π ≪ π₀ x) (hlr : ∀ᵐ a ∂(π₀ x), ENNReal.ofReal β⁻¹ ≤ π.rnDeriv (π₀ x) a)
    {g : (Fin K → A) → ℝ} (hg_nonneg : ∀ a, 0 ≤ g a)
    (hg_int : Integrable g (slateMeasure K π)) :
    β⁻¹ ^ K * ∫ a, g a ∂(slateMeasure K (π₀ x)) ≤ ∫ a, g a ∂(slateMeasure K π) := by
  have h_lin := slate_domination_betaK_lintegral K π₀ x π hβ hac hlr (fun a ↦ ENNReal.ofReal (g a))
  have hg_int₀ : Integrable g (slateMeasure K (π₀ x)) := by
    have hdom : ENNReal.ofReal β⁻¹ • π₀ x ≤ π := smul_le_of_ae_rnDeriv_le hac hlr
    have hpi := smul_pow_slateMeasure_le (K := K) hdom
    have hsmul : Integrable g ((ENNReal.ofReal β⁻¹ ^ K) • slateMeasure K (π₀ x)) :=
      hg_int.mono_measure hpi
    have hne : ENNReal.ofReal β⁻¹ ^ K ≠ 0 :=
      pow_ne_zero K (ENNReal.ofReal_pos.mpr (inv_pos.mpr hβ)).ne'
    have htop : ENNReal.ofReal β⁻¹ ^ K ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    exact (integrable_smul_measure hne htop).mp hsmul
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hg_int₀ (ae_of_all _ hg_nonneg),
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hβ.le) K)] at h_lin
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg hg_nonneg)).mp h_lin

omit [BorelSpace A] in
/-- Lemma `lem:greedy_kl_tilt_lr` (`main.tex:1461-1519`): under `B`-oscillation-boundedness
`osc_{π₀}(R)(x) ≤ 2 B`, the KL-tilted policy `π_R(· | x)` satisfies
`exp(-2 η B) ≤ dπ_R(·|x)/dπ₀(·|x) ≤ exp(2 η B)` `π₀(·|x)`-almost surely. -/
theorem greedy_kl_tilt_lr (π₀ : Kernel X A) [IsMarkovKernel π₀] {η B : ℝ} (hη : 0 < η)
    {R : X × A → ℝ} (hR_meas : ∀ x : X, AEMeasurable (fun a ↦ R (x, a)) (π₀ x))
    (hR_osc : IsOscBounded π₀ R B) (x : X) :
    ∀ᵐ a ∂(π₀ x),
      ENNReal.ofReal (Real.exp (-2 * η * B)) ≤ (klTiltPolicy π₀ η R x).rnDeriv (π₀ x) a ∧
        (klTiltPolicy π₀ η R x).rnDeriv (π₀ x) a ≤ ENNReal.ofReal (Real.exp (2 * η * B)) := by
  set M_e := essSup (fun a ↦ (R (x, a) : EReal)) (π₀ x)
  set m_e := essInf (fun a ↦ (R (x, a) : EReal)) (π₀ x)
  have hosc_x : M_e - m_e ≤ ((2 * B : ℝ) : EReal) := by
    rw [← essOsc_eq_sub]
    exact (isOscBounded_iff π₀ R B).mp hR_osc x
  have hM_ne_bot : M_e ≠ ⊥ := essSup_ereal_ne_bot (fun a ↦ R (x, a))
  have hm_ne_top : m_e ≠ ⊤ := essInf_ereal_ne_top (fun a ↦ R (x, a))
  have hM_ne_top : M_e ≠ ⊤ := by
    intro htop
    rw [htop] at hosc_x
    have htop_eq : (⊤ : EReal) - m_e = ⊤ := by
      clear_value m_e
      cases m_e using EReal.rec with
      | top => exact absurd rfl hm_ne_top
      | bot => simp
      | coe r => simp
    rw [htop_eq] at hosc_x
    exact EReal.coe_ne_top (2 * B) (top_le_iff.mp hosc_x)
  have hm_ne_bot : m_e ≠ ⊥ := by
    intro hbot
    rw [hbot] at hosc_x
    have htop_eq : M_e - ⊥ = ⊤ := by
      clear_value M_e
      cases M_e using EReal.rec with
      | bot => exact absurd rfl hM_ne_bot
      | top => exact absurd rfl hM_ne_top
      | coe r => simp
    rw [htop_eq] at hosc_x
    exact EReal.coe_ne_top (2 * B) (top_le_iff.mp hosc_x)
  let M : ℝ := M_e.toReal
  let m : ℝ := m_e.toReal
  have hM_eq : (M : EReal) = M_e := EReal.coe_toReal hM_ne_top hM_ne_bot
  have hm_eq : (m : EReal) = m_e := EReal.coe_toReal hm_ne_top hm_ne_bot
  have hMm : M - m ≤ 2 * B := by
    have h' : ((M - m : ℝ) : EReal) ≤ ((2 * B : ℝ) : EReal) := by
      rw [EReal.coe_sub, hM_eq, hm_eq]; exact hosc_x
    exact EReal.coe_le_coe_iff.mp h'
  have hae_bounds : ∀ᵐ a ∂(π₀ x), m ≤ R (x, a) ∧ R (x, a) ≤ M := by
    filter_upwards [ae_essInf_le (f := fun a ↦ (R (x, a) : EReal)) (μ := π₀ x),
      ae_le_essSup (f := fun a ↦ (R (x, a) : EReal)) (μ := π₀ x)] with a ha1 ha2
    change m_e ≤ (R (x, a) : EReal) at ha1
    change (R (x, a) : EReal) ≤ M_e at ha2
    rw [← hm_eq] at ha1
    rw [← hM_eq] at ha2
    exact ⟨EReal.coe_le_coe_iff.mp ha1, EReal.coe_le_coe_iff.mp ha2⟩
  have h_int : Integrable (fun a ↦ Real.exp (η * R (x, a))) (π₀ x) := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((hR_meas x).const_mul η)).aestronglyMeasurable
      (Real.exp (η * M)) ?_
    filter_upwards [hae_bounds] with a ⟨_, hleM⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hleM hη.le)
  have hZ_lower : Real.exp (η * m) ≤ ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) := by
    calc Real.exp (η * m)
        = ∫ _a', Real.exp (η * m) ∂(π₀ x) := by simp [integral_const]
      _ ≤ ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) := by
          refine integral_mono_ae (integrable_const _) h_int ?_
          filter_upwards [hae_bounds] with a' ⟨hm_le, _⟩
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hη.le)
  have hZ_upper : ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) ≤ Real.exp (η * M) := by
    calc ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x)
        ≤ ∫ _a', Real.exp (η * M) ∂(π₀ x) := by
          refine integral_mono_ae h_int (integrable_const _) ?_
          filter_upwards [hae_bounds] with a' ⟨_, hleM⟩
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hleM hη.le)
      _ = Real.exp (η * M) := by simp [integral_const]
  have hZ_pos : 0 < ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) :=
    lt_of_lt_of_le (Real.exp_pos _) hZ_lower
  have hrn := MeasureTheory.rnDeriv_tilted_left_self (μ := π₀ x) ((hR_meas x).const_mul η)
  filter_upwards [hrn, hae_bounds] with a hrna ⟨hm_le, hleM⟩
  rw [klTiltPolicy_eq_tilted, hrna]
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hZ_pos]
    calc Real.exp (-2 * η * B) * ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x)
        ≤ Real.exp (-2 * η * B) * Real.exp (η * M) :=
          mul_le_mul_of_nonneg_left hZ_upper (Real.exp_pos _).le
      _ = Real.exp (η * M - 2 * η * B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (η * m) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ Real.exp (η * R (x, a)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hη.le)
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hZ_pos]
    calc Real.exp (η * R (x, a))
        ≤ Real.exp (η * M) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hleM hη.le)
      _ ≤ Real.exp (2 * η * B + η * m) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (2 * η * B) * Real.exp (η * m) := Real.exp_add _ _
      _ ≤ Real.exp (2 * η * B) * ∫ a', Real.exp (η * R (x, a')) ∂(π₀ x) :=
          mul_le_mul_of_nonneg_left hZ_lower (Real.exp_pos _).le

omit [BorelSpace A] in
/-- Lemma `lem:support_upgrade` (`main.tex:2202-2253`): on a separable metric space, continuous
functions on `supp(μ)` that agree `μ`-a.s. agree everywhere on `supp(μ)`. -/
theorem support_upgrade {μ : Measure A} {f g : A → ℝ}
    (hf : ContinuousOn f μ.support) (hg : ContinuousOn g μ.support) (hfg : f =ᵐ[μ] g) :
    EqOn f g μ.support :=
  ae_eq_of_continuousOn_support hf hg hfg

omit [BorelSpace A] in
/-- Zero-function specialization of Lemma `lem:support_upgrade` (`main.tex:2205-2206`). -/
theorem support_upgrade_zero {μ : Measure A} {f : A → ℝ}
    (hf : ContinuousOn f μ.support) (hf0 : f =ᵐ[μ] 0) :
    EqOn f 0 μ.support :=
  ae_eq_zero_of_continuousOn_support hf hf0

end MnlAndTiltLemmas

end Papers.arxiv_2604_17207
