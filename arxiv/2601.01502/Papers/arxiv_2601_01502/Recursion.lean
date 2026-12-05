module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.Convergence
public import Papers.arxiv_2601_01502.Defs
public import Papers.arxiv_2601_01502.ProbTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Weighted Expected Error Recursion for Multiscale Experience Replay

This module formalizes Proposition 1 (`recursion_proposition`), the weighted expected error
recursion for Multiscale Experience Replay (MER) over both general well-spaced sample schedules
(`recursion_proposition_schedule`) and static-buffer MER epochs (`recursion_proposition`), in
Nakul, Li, and Pananjady, *"Multiscale replay: A robust algorithm for stochastic variational
inequalities with a Markovian buffer"* (`arXiv:2601.01502`).

## Main declarations

- **Coefficient lower bound**: `merCoeffA_ge_half`.
- **Weighted error recursion**: `recursion_proposition_schedule`, `recursion_proposition`.

## Source correspondence

- `\label{recursion_proposition}`: `recursion_proposition_schedule`,
  `recursion_proposition`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

section WeightedRecursion

private lemma schedule_lower_bound {s : ℕ → ℕ} {T_k τk : ℕ}
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1)) :
    ∀ t, 1 ≤ t → t ≤ T_k → t * τk ≤ s t := by
  intro t ht1 htT
  induction t with
  | zero => omega
  | succ m ih =>
      rcases m with _ | m'
      · simpa using hs0
      · have hm1 : 1 ≤ m' + 1 := by omega
        have hmT : m' + 1 < T_k := by omega
        have ihm := ih hm1 hmT.le
        have hst := hs_step (m' + 1) hm1 hmT
        have hmul : (m' + 1 + 1) * τk = (m' + 1) * τk + τk := by ring
        omega

private lemma schedule_index_gap {s : ℕ → ℕ} {T_k τk : ℕ} (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    {t κ : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T_k) (hκ : κ ≤ t - 1) :
    prevSampleIdx s t κ + 1 ≤ s t ∧
      (κ + 1) * τk - 1 ≤ s t - (prevSampleIdx s t κ + 1) := by
  have hmul := schedule_lower_bound hs0 hs_step
  have h1 : 1 ≤ (κ + 1) * τk := Nat.mul_pos (Nat.succ_pos κ) hτk
  by_cases hle : t - κ ≤ 1
  · have htk_eq : t - κ = 1 := by omega
    have ht_eq : t = κ + 1 := by omega
    have hprev : prevSampleIdx s t κ = 0 := prevSampleIdx_of_le_one hle
    have hst : (κ + 1) * τk ≤ s t := ht_eq ▸ hmul t ht1 htT
    rw [hprev]
    omega
  · have hprev : prevSampleIdx s t κ = s (t - κ - 1) := prevSampleIdx_of_gt_one hle
    rw [hprev]
    have hchain : ∀ j : ℕ, t - κ - 1 + j ≤ T_k →
        s (t - κ - 1) + j * τk ≤ s (t - κ - 1 + j) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j' ihj =>
          have hj'1 : 1 ≤ t - κ - 1 + j' := by omega
          have hj'T : t - κ - 1 + j' < T_k := by omega
          have h1' := ihj (by omega)
          have h2' := hs_step (t - κ - 1 + j') hj'1 hj'T
          calc s (t - κ - 1) + (j' + 1) * τk
              = s (t - κ - 1) + j' * τk + τk := by ring
            _ ≤ s (t - κ - 1 + j') + τk := Nat.add_le_add_right h1' τk
            _ ≤ s (t - κ - 1 + (j' + 1)) := by rw [← add_assoc]; exact h2'
    have hκ1 : t - κ - 1 + (κ + 1) = t := by omega
    have hst := hchain (κ + 1) (by omega)
    rw [hκ1] at hst
    omega

private lemma rho_pow_schedule_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {s : ℕ → ℕ} {T_k τk : ℕ} (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    {t κ : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T_k) (hκ : κ ≤ t - 1) :
    ρ ^ (s t - (prevSampleIdx s t κ + 1)) ≤ ρ ^ ((κ + 1) * τk - 1) :=
  pow_le_pow_of_le_one hρ0 hρ1
    (schedule_index_gap hτk hs0 hs_step ht1 htT hκ).2

private lemma integrable_norm_of_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf_sm : StronglyMeasurable f) (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖f ω‖) P := by
  refine (hf_sq.add (integrable_const (1 : ℝ))).mono'
    hf_sm.norm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (‖f ω‖ - 1)]

private lemma scheduledEpochIterate_congr_le {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Set E) (Ftilde : E → Ξ → E) (η : ℝ) (xInit : E)
    (ξ : ℕ → Ξ) {s₁ s₂ : ℕ → ℕ} {T_k m : ℕ} (hs : ∀ u, 1 ≤ u → u ≤ T_k → s₁ u = s₂ u)
    (hm : m ≤ T_k + 1) :
    scheduledEpochIterate X Ftilde η xInit ξ s₁ m =
      scheduledEpochIterate X Ftilde η xInit ξ s₂ m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
      rcases m' with _ | m''
      · rfl
      · have hm1 : 1 ≤ m'' + 1 := by omega
        have hmT : m'' + 1 ≤ T_k := by omega
        rw [scheduledEpochIterate_succ X Ftilde η xInit ξ s₁ hm1,
          scheduledEpochIterate_succ X Ftilde η xInit ξ s₂ hm1,
          ih (by omega), hs (m'' + 1) hm1 hmT]

private lemma prevSampleIdx_congr_le {s₁ s₂ : ℕ → ℕ} {T_k t κ : ℕ}
    (hs : ∀ u, 1 ≤ u → u ≤ T_k → s₁ u = s₂ u) (ht : t ≤ T_k) :
    prevSampleIdx s₁ t κ = prevSampleIdx s₂ t κ := by
  rw [prevSampleIdx_def, prevSampleIdx_def]
  split_ifs with hle
  · rfl
  · exact hs (t - κ - 1) (by omega) (by omega)

private lemma clampSchedule_eq (s : ℕ → ℕ) (T_k u : ℕ) (hu : u ≤ T_k) :
    (if u ≤ T_k then s u else s T_k) = s u := by
  simp only [hu, ↓reduceIte]

private lemma clampSchedule_mono {s : ℕ → ℕ} {T_k τk : ℕ}
    (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1)) (u : ℕ) (hu : 1 ≤ u) :
    (if u ≤ T_k then s u else s T_k) ≤ (if u + 1 ≤ T_k then s (u + 1) else s T_k) := by
  rcases lt_or_ge u T_k with hlt | hge
  · have hu1 : u + 1 ≤ T_k := hlt
    have hle : u ≤ T_k := hlt.le
    simp only [hle, hu1, ↓reduceIte]
    exact (Nat.le_add_right (s u) τk).trans (hs_step u hu hlt)
  · have hnot : ¬u + 1 ≤ T_k := by omega
    simp only [hnot, ↓reduceIte]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp only [le_rfl, ↓reduceIte]
    · have hnot' : ¬u ≤ T_k := by omega
      simp only [hnot', ↓reduceIte, le_rfl]

private lemma projExtendOp_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {F : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hF : IsLipschitzOnSet X F L) :
    Continuous (projExtendOp X F) ∧
      ∀ x y : E, ‖projExtendOp X F x - projExtendOp X F y‖ ≤ L * ‖x - y‖ := by
  have hglob : ∀ x y : E, ‖projExtendOp X F x - projExtendOp X F y‖ ≤ L * ‖x - y‖ := by
    intro x y
    have hmem : ∀ z : E, Metric.nearestPointProj X z ∈ X := fun z ↦ by
      have hm := viProjStep_mem hX_ne hX_closed hX_conv 0 z 0
      rwa [viProjStep_def, zero_smul, sub_zero] at hm
    exact (hF _ (hmem x) _ (hmem y)).trans
      (mul_le_mul_of_nonneg_left (viProjStep_nonexpansive hX_ne hX_closed hX_conv x y) hL)
  refine ⟨?_, hglob⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖projExtendOp X F y - projExtendOp X F x‖ ≤ L * ‖y - x‖ := hglob y x
    _ < (L + 1) * (ε / (L + 1)) := by
        rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
        · rw [← h0, mul_zero]; positivity
        · exact (mul_lt_mul_of_pos_right (by linarith) hpos).trans
            (mul_lt_mul_of_pos_left hy (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma sq_norm_sub_star_integrable {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {F : E → E} {Ftilde : E → Ξ → E}
    (xStar : E) (ξ : Ω → Ξ) (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hξ_m0 : Measurable ξ) (hIntStarSq : Integrable (fun ω ↦ ‖Ftilde xStar (ξ ω)‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖Ftilde xStar (ξ ω) - F xStar‖ ^ 2) P := by
  have hsm : StronglyMeasurable (fun ω ↦ Ftilde xStar (ξ ω)) :=
    (hFtilde_meas.comp (measurable_const.prodMk hξ_m0)).stronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2 * ‖Ftilde xStar (ξ ω)‖ ^ 2 + 2 * ‖F xStar‖ ^ 2) P :=
    (hIntStarSq.const_mul 2).add (integrable_const _)
  refine hdom.mono' ((hsm.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖Ftilde xStar (ξ ω) - F xStar‖ ≤ ‖Ftilde xStar (ξ ω)‖ + ‖F xStar‖ :=
    norm_sub_le _ _
  have hsq := mul_self_le_mul_self (norm_nonneg _) htri
  simp only [sq] at hsq ⊢
  nlinarith [sq_nonneg (‖Ftilde xStar (ξ ω)‖ - ‖F xStar‖)]

private lemma f_xseq_memLp_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Set E} {F : E → E} {L : ℝ} (_hL : 0 ≤ L)
    (xStar : E) (hxStar : xStar ∈ X)
    (hF : IsLipschitzOnSet X F L) {x : Ω → E} (hx_mem : ∀ ω, x ω ∈ X)
    (hFX_sm : StronglyMeasurable (fun ω ↦ F (x ω)))
    (herr_int : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2) P) :
    MemLp (fun ω ↦ F (x ω)) 2 P := by
  refine (memLp_two_iff_integrable_sq_norm hFX_sm.aestronglyMeasurable).2 ?_
  refine ((herr_int.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖F xStar‖ ^ 2))).mono'
    (hFX_sm.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hid : F (x ω) = (F (x ω) - F xStar) + F xStar := by abel
  have htri := norm_add_le (F (x ω) - F xStar) (F xStar)
  rw [← hid] at htri
  have h1 := hF _ (hx_mem ω) _ hxStar
  have h1_sq : ‖F (x ω) - F xStar‖ ^ 2 ≤ L ^ 2 * ‖x ω - xStar‖ ^ 2 := by
    simpa only [sq, mul_mul_mul_comm] using mul_self_le_mul_self (norm_nonneg _) h1
  have hsq := mul_self_le_mul_self (norm_nonneg _) htri
  simp only [sq] at hsq h1_sq ⊢
  have hkey : ‖F (x ω)‖ * ‖F (x ω)‖ ≤
      2 * (L * L) * (‖x ω - xStar‖ * ‖x ω - xStar‖) + 2 * (‖F xStar‖ * ‖F xStar‖) := by
    nlinarith [sq_nonneg (‖F (x ω) - F xStar‖ - ‖F xStar‖)]
  exact hkey

private lemma condExp_ftilde_memLp_two {Ω Ξ E : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {m : MeasurableSpace Ω} {Ftilde : E → Ξ → E} {L1Tilde : ℝ}
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde) {xStar : E}
    {x : Ω → E} (hx_sm : StronglyMeasurable[m₀] x) {ξ : Ω → Ξ} (hξ_m0 : Measurable[m₀] ξ)
    (herr_int : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2) P)
    (hIntStarSq : Integrable (fun ω ↦ ‖Ftilde xStar (ξ ω)‖ ^ 2) P) :
    MemLp (P[fun ω' ↦ Ftilde (x ω') (ξ ω') | m]) 2 P := by
  have hFtilde_sm : StronglyMeasurable[m₀] (fun ω ↦ Ftilde (x ω) (ξ ω)) :=
    (hFtilde_meas.comp (hx_sm.measurable.prodMk hξ_m0)).stronglyMeasurable
  have hsq_g : Integrable (fun ω ↦ ‖Ftilde (x ω) (ξ ω)‖ ^ 2) P := by
    have hdom : Integrable (fun ω ↦
        2 * ‖Ftilde xStar (ξ ω)‖ ^ 2 + 2 * L1Tilde ^ 2 * ‖x ω - xStar‖ ^ 2) P :=
      (hIntStarSq.const_mul 2).add (herr_int.const_mul _)
    refine hdom.mono' (hFtilde_sm.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hid : Ftilde (x ω) (ξ ω) =
        Ftilde xStar (ξ ω) + (Ftilde (x ω) (ξ ω) - Ftilde xStar (ξ ω)) := by abel
    have htri := norm_add_le (Ftilde xStar (ξ ω)) (Ftilde (x ω) (ξ ω) - Ftilde xStar (ξ ω))
    rw [← hid] at htri
    have h1 := hFtilde (x ω) xStar (ξ ω)
    have h1_sq : ‖Ftilde (x ω) (ξ ω) - Ftilde xStar (ξ ω)‖ ^ 2 ≤
        L1Tilde ^ 2 * ‖x ω - xStar‖ ^ 2 := by
      have hsq1 := mul_self_le_mul_self (norm_nonneg _) h1
      simpa only [sq, mul_mul_mul_comm] using hsq1
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    simp only [sq] at hsq h1_sq ⊢
    nlinarith [sq_nonneg (‖Ftilde xStar (ξ ω)‖ - ‖Ftilde (x ω) (ξ ω) - Ftilde xStar (ξ ω)‖)]
  exact ((memLp_two_iff_integrable_sq_norm hFtilde_sm.aestronglyMeasurable).2 hsq_g).condExp
    one_le_two

private lemma step_var_sched_bound {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde σ ζ CM ρ1 ρ2 η : ℝ}
    (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 ≤ ρ1) (hρ1_1 : ρ1 ≤ 1) (_hρ2_0 : 0 ≤ ρ2) (hρ2_1 : ρ2 ≤ 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    (xInit : Ω → E) (hxInit_mem : ∀ ω, xInit ω ∈ X)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (s : ℕ → ℕ) (T_k τk : ℕ) (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m ≤ T_k)
    (herr_m : Integrable (fun ω ↦
      ‖scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s m - xStar‖ ^ 2) P) :
    let Lbar := combinedLipschitz L L1Tilde
    let ρ := max ρ1 ρ2
    let xSeq : ℕ → Ω → E :=
      fun r ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s r
    ∫ ω, ‖Ftilde (xSeq m ω) (ξ (s m) ω) - F (xSeq m ω)‖ ^ 2 ∂P ≤
      σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1)) +
        (ζ ^ 2 + 8 * Lbar ^ 2) * ∫ ω, ‖xSeq m ω - xStar‖ ^ 2 ∂P := by
  intro Lbar ρ xSeq
  have hX_ne : X.Nonempty := ⟨xStar, hxStar⟩
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hρ1_0
  have hρ1 : ρ ≤ 1 := max_le hρ1_1 hρ2_1
  let sC : ℕ → ℕ := fun u ↦ if u ≤ T_k then s u else s T_k
  have hsC_eq : ∀ u, 1 ≤ u → u ≤ T_k → sC u = s u := fun u _ huT ↦ clampSchedule_eq s T_k u huT
  have hsC_mono : ∀ u, 1 ≤ u → sC u ≤ sC (u + 1) := clampSchedule_mono hs_step
  have hgap := schedule_index_gap hτk hs0 hs_step hm1 hmT (Nat.zero_le (m - 1))
  set tc := prevSampleIdx s m 0 + 1
  have htc_eq : tc = prevSampleIdx sC m 0 + 1 := by
    dsimp [tc]; rw [prevSampleIdx_congr_le hsC_eq hmT]
  have htc_sub : tc - 1 = prevSampleIdx sC m 0 := by rw [htc_eq, Nat.add_sub_cancel]
  have hxSeq_eq : xSeq m = fun ω ↦
      scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) sC m :=
    funext fun ω ↦ scheduledEpochIterate_congr_le X Ftilde η (xInit ω) (fun n ↦ ξ n ω)
      (fun u hu1 huT ↦ (hsC_eq u hu1 huT).symm) (by omega)
  have hX_sm : StronglyMeasurable[ℱ (tc - 1)] (xSeq m) := by
    rw [hxSeq_eq, htc_sub]
    have h0 := scheduledEpochIterate_stronglyMeasurable hX_ne hX_closed hX_conv Ftilde
      hFtilde_meas η xInit hxInit_meas ξ hξ_adapt sC hsC_mono m 0
    simpa only [Nat.sub_zero] using h0
  have hF_glob := (projExtendOp_continuous hX_ne hX_closed hX_conv hL hF).2
  have hFtX_meas : Measurable (Function.uncurry (projExtendStochOp X Ftilde)) := by
    have heq : Function.uncurry (projExtendStochOp X Ftilde) =
        Function.uncurry Ftilde ∘ Prod.map (Metric.nearestPointProj X) id := rfl
    rw [heq]
    exact hFtilde_meas.comp
      ((continuous_nearestPointProj_hilbert hX_ne hX_closed hX_conv).measurable.prodMap
        measurable_id)
  have hFtX_lip : ∀ x₁ x₂ ξv,
      ‖projExtendStochOp X Ftilde x₁ ξv - projExtendStochOp X Ftilde x₂ ξv‖ ≤ L1Tilde * ‖x₁ - x₂‖ :=
    fun x₁ x₂ ξv ↦ (hFtilde _ _ ξv).trans
      (mul_le_mul_of_nonneg_left (viProjStep_nonexpansive hX_ne hX_closed hX_conv x₁ x₂) hL1)
  have hBiasStar : ∀ᵐ ω ∂P,
      ‖projExtendOp X F xStar -
        (P[fun ω' ↦ projExtendStochOp X Ftilde xStar (ξ (s m) ω') | ℱ (tc - 1)]) ω‖ ≤
        CM * ρ ^ (s m - tc) := by
    simp_rw [projExtendOp_of_mem hxStar, projExtendStochOp_of_mem hxStar]
    filter_upwards [hopt tc (s m) (by omega) hgap.1] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ1_0 (le_max_left ρ1 ρ2) _) hCM)
  have hVar_tc : ∀ x, ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖projExtendStochOp X Ftilde x (ξ (s m) ω') -
        (P[fun ω'' ↦ projExtendStochOp X Ftilde x (ξ (s m) ω'') | ℱ (tc - 1)]) ω'‖ ^ 2 |
        ℱ (tc - 1)]) ω ≤
        σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2 := by
    intro x
    set u := Metric.nearestPointProj X x
    have huX : u ∈ X := by
      have hm' := viProjStep_mem hX_ne hX_closed hX_conv 0 x 0
      rwa [viProjStep_def, zero_smul, sub_zero] at hm'
    have hu_dist : ‖u - xStar‖ ≤ ‖x - xStar‖ := by
      have h := viProjStep_nonexpansive hX_ne hX_closed hX_conv x xStar
      rwa [Metric.nearestPointProj_of_mem hxStar] at h
    filter_upwards [hVar u huX tc (s m) (by omega) hgap.1] with ω hω
    have hsq_u : ‖u - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hu_dist
    have hζ_nn : 0 ≤ ζ ^ 2 / 2 := by positivity
    exact hω.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_u hζ_nn))
  have hIntStarXSq :
      Integrable (fun ω ↦ ‖projExtendStochOp X Ftilde xStar (ξ (s m) ω)‖ ^ 2) P :=
    (hIntStarSq (s m)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [projExtendStochOp_of_mem hxStar])
  have hbv := bias_variance_bound_meas_of_lipschitz (ℱ.le (tc - 1))
    ((hξ_adapt (s m)).mono (ℱ.le _) le_rfl) hX_sm hFtX_meas hF_glob hFtX_lip hBiasStar hVar_tc
    hIntStarXSq herr_m
  have hx_mem : ∀ ω, xSeq m ω ∈ X := fun ω ↦
    scheduledEpochIterate_mem hX_closed hX_conv Ftilde η (hxInit_mem ω) (fun n ↦ ξ n ω) s m
  have heq_int : ∫ ω, ‖Ftilde (xSeq m ω) (ξ (s m) ω) - F (xSeq m ω)‖ ^ 2 ∂P =
      ∫ ω, ‖projExtendStochOp X Ftilde (xSeq m ω) (ξ (s m) ω) -
        projExtendOp X F (xSeq m ω)‖ ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [projExtendStochOp_of_mem (hx_mem ω), projExtendOp_of_mem (hx_mem ω)])
  rw [heq_int]
  have hpow_le : ρ ^ (2 * (s m - tc)) ≤ ρ ^ (2 * (τk - 1)) := by
    have hsub_le : (0 + 1) * τk - 1 ≤ s m - (prevSampleIdx s m 0 + 1) := hgap.2
    have h2le : 2 * (τk - 1) ≤ 2 * (s m - tc) := by dsimp [tc]; omega
    exact pow_le_pow_of_le_one hρ0 hρ1 h2le
  have hLbar_eq : L + L1Tilde = Lbar := (combinedLipschitz_def L L1Tilde).symm
  have hCM_nn : 0 ≤ 4 * CM ^ 2 := by positivity
  have hpow_sq : (ρ ^ (s m - tc)) ^ 2 = ρ ^ (2 * (s m - tc)) := by
    rw [← pow_mul, mul_comm (s m - tc) 2]
  change ∫ ω, ‖projExtendStochOp X Ftilde (xSeq m ω) (ξ (s m) ω) -
      projExtendOp X F (xSeq m ω)‖ ^ 2 ∂P ≤
    σ ^ 2 + 4 * CM ^ 2 * (ρ ^ (s m - tc)) ^ 2 +
      (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ∫ ω, ‖xSeq m ω - xStar‖ ^ 2 ∂P at hbv
  rw [hpow_sq, hLbar_eq] at hbv
  calc ∫ ω, ‖projExtendStochOp X Ftilde (xSeq m ω) (ξ (s m) ω) -
        projExtendOp X F (xSeq m ω)‖ ^ 2 ∂P
      ≤ σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (s m - tc)) +
          (ζ ^ 2 + 8 * Lbar ^ 2) * ∫ ω, ‖xSeq m ω - xStar‖ ^ 2 ∂P := hbv
    _ ≤ σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1)) +
          (ζ ^ 2 + 8 * Lbar ^ 2) * ∫ ω, ‖xSeq m ω - xStar‖ ^ 2 ∂P := by gcongr

private lemma step_var_star_bound {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde σ ζ CM ρ1 ρ2 : ℝ}
    (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 ≤ ρ1) (hρ1_1 : ρ1 ≤ 1) (hρ2_1 : ρ2 ≤ 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    (s : ℕ → ℕ) (T_k τk : ℕ) (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m ≤ T_k) :
    let ρ := max ρ1 ρ2
    ∫ ω, ‖Ftilde xStar (ξ (s m) ω)‖ ^ 2 ∂P ≤
      2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * ‖F xStar‖ ^ 2 := by
  intro ρ
  have hX_ne : X.Nonempty := ⟨xStar, hxStar⟩
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hρ1_0
  have hρ1 : ρ ≤ 1 := max_le hρ1_1 hρ2_1
  have hgap := schedule_index_gap hτk hs0 hs_step hm1 hmT (Nat.zero_le (m - 1))
  set tc := prevSampleIdx s m 0 + 1
  have hξ_m0 : Measurable (ξ (s m)) := (hξ_adapt (s m)).mono (ℱ.le _) le_rfl
  have hF_glob := (projExtendOp_continuous hX_ne hX_closed hX_conv hL hF).2
  have hFtX_lip : ∀ x₁ x₂ ξv,
      ‖projExtendStochOp X Ftilde x₁ ξv - projExtendStochOp X Ftilde x₂ ξv‖ ≤ L1Tilde * ‖x₁ - x₂‖ :=
    fun x₁ x₂ ξv ↦ (hFtilde _ _ ξv).trans
      (mul_le_mul_of_nonneg_left (viProjStep_nonexpansive hX_ne hX_closed hX_conv x₁ x₂) hL1)
  have hBiasStar : ∀ᵐ ω ∂P,
      ‖projExtendOp X F xStar -
        (P[fun ω' ↦ projExtendStochOp X Ftilde xStar (ξ (s m) ω') | ℱ (tc - 1)]) ω‖ ≤
        CM * ρ ^ (s m - tc) := by
    simp_rw [projExtendOp_of_mem hxStar, projExtendStochOp_of_mem hxStar]
    filter_upwards [hopt tc (s m) (by omega) hgap.1] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ1_0 (le_max_left ρ1 ρ2) _) hCM)
  have hVarStar : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖projExtendStochOp X Ftilde xStar (ξ (s m) ω') -
        (P[fun ω'' ↦ projExtendStochOp X Ftilde xStar (ξ (s m) ω'') | ℱ (tc - 1)]) ω'‖ ^ 2 |
        ℱ (tc - 1)]) ω ≤
        σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖xStar - xStar‖ ^ 2 := by
    simp_rw [projExtendStochOp_of_mem hxStar]
    exact hVar xStar hxStar tc (s m) (by omega) hgap.1
  let gStar : Ω → E := fun ω ↦ projExtendStochOp X Ftilde xStar (ξ (s m) ω)
  have hgStar_eq : gStar = fun ω ↦ Ftilde xStar (ξ (s m) ω) :=
    funext fun ω ↦ projExtendStochOp_of_mem hxStar _
  have hgStar_sm : StronglyMeasurable gStar := by
    rw [hgStar_eq]
    exact (hFtilde_meas.comp (measurable_const.prodMk hξ_m0)).stronglyMeasurable
  have hgStar_sq : Integrable (fun ω ↦ ‖gStar ω‖ ^ 2) P := by
    simpa only [hgStar_eq] using hIntStarSq (s m)
  have hgStar_memLp : MemLp gStar 2 P :=
    (memLp_two_iff_integrable_sq_norm hgStar_sm.aestronglyMeasurable).2 hgStar_sq
  have hIntStarX : Integrable gStar P := hgStar_memLp.integrable one_le_two
  have hCondStarMemLp : MemLp (P[gStar | ℱ (tc - 1)]) 2 P := hgStar_memLp.condExp one_le_two
  have hIntSqStar : Integrable (fun ω ↦ ‖gStar ω - (P[gStar | ℱ (tc - 1)]) ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hgStar_sm.aestronglyMeasurable.sub hCondStarMemLp.aestronglyMeasurable)).1
      (hgStar_memLp.sub hCondStarMemLp)
  have hbv := bias_variance_bound_det (ℱ.le (tc - 1)) xStar
    (fun y ↦ hF_glob y xStar) hFtX_lip hBiasStar hVarStar hIntStarX hIntStarX hIntSqStar
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, projExtendStochOp_of_mem hxStar, projExtendOp_of_mem hxStar] at hbv
  have hpow_le : ρ ^ (2 * (s m - tc)) ≤ ρ ^ (2 * (τk - 1)) := by
    have hsub_le : (0 + 1) * τk - 1 ≤ s m - (prevSampleIdx s m 0 + 1) := hgap.2
    have h2le : 2 * (τk - 1) ≤ 2 * (s m - tc) := by dsimp [tc]; omega
    exact pow_le_pow_of_le_one hρ0 hρ1 h2le
  have hdiff_le : ∫ ω, ‖Ftilde xStar (ξ (s m) ω) - F xStar‖ ^ 2 ∂P ≤
      σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1)) := by
    refine hbv.trans ?_
    have hCM_nn : 0 ≤ 4 * CM ^ 2 := by positivity
    have hpow_sq : (ρ ^ (s m - tc)) ^ 2 = ρ ^ (2 * (s m - tc)) := by
      rw [← pow_mul, mul_comm (s m - tc) 2]
    rw [hpow_sq]
    nlinarith
  have hpt_sq : ∀ ω, ‖Ftilde xStar (ξ (s m) ω)‖ ^ 2 ≤
      2 * ‖Ftilde xStar (ξ (s m) ω) - F xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2 := by
    intro ω
    have hid : Ftilde xStar (ξ (s m) ω) = (Ftilde xStar (ξ (s m) ω) - F xStar) + F xStar := by abel
    have htri := norm_add_le (Ftilde xStar (ξ (s m) ω) - F xStar) (F xStar)
    rw [← hid] at htri
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    simp only [sq] at hsq ⊢
    nlinarith [sq_nonneg (‖Ftilde xStar (ξ (s m) ω) - F xStar‖ - ‖F xStar‖)]
  have h0_diff_int : Integrable (fun ω ↦ ‖Ftilde xStar (ξ (s m) ω) - F xStar‖ ^ 2) P :=
    sq_norm_sub_star_integrable xStar (ξ (s m)) hFtilde_meas hξ_m0 (hIntStarSq (s m))
  have hmono_int : ∫ ω, ‖Ftilde xStar (ξ (s m) ω)‖ ^ 2 ∂P ≤
      ∫ ω, (2 * ‖Ftilde xStar (ξ (s m) ω) - F xStar‖ ^ 2 + 2 * ‖F xStar‖ ^ 2) ∂P :=
    integral_mono (hIntStarSq (s m)) ((h0_diff_int.const_mul 2).add (integrable_const _)) hpt_sq
  rw [integral_add (h0_diff_int.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono_int
  linarith

private lemma step_cross_term_bound {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde CM CB ρ1 ρ2 η : ℝ}
    (hL : 0 ≤ L) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 ≤ ρ1) (hρ1_1 : ρ1 ≤ 1)
    (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
    (hCB : 0 ≤ CB) (hρ2_0 : 0 ≤ ρ2) (hρ2_1 : ρ2 ≤ 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    (xInit : Ω → E) (hxInit_mem : ∀ ω, xInit ω ∈ X)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (s : ℕ → ℕ) (T_k τk : ℕ) (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    (hη0 : 0 ≤ η) {t κ : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T_k) (hκ : κ ≤ t - 1)
    (hFt_op_int : Integrable (fun ω ↦
      Ftilde (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (t - κ))
        (ξ (s t) ω)) P)
    (hFt_diff_sq_int : Integrable (fun ω ↦
      ‖Ftilde (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (t - κ)) (ξ (s t) ω) -
        F (scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (t - κ))‖ ^ 2) P)
    (herr_k : Integrable (fun ω ↦
      ‖scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s (t - κ) - xStar‖ ^ 2) P) :
    let C := combinedMixingConst CM CB;
    let ρ := max ρ1 ρ2;
    let xSeq : ℕ → Ω → E :=
      fun m ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s m;
    let J : ℝ := ∫ ω, ‖xSeq (t - κ) ω - xStar‖ ^ 2 ∂P;
    -η * ∫ ω, inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
        (xSeq (t - κ) ω - xStar) ∂P ≤
      10 * η * CM * ρ ^ ((κ + 1) * τk - 1) + η * C * ρ ^ ((κ + 1) * τk - 1) * J := by
  intro C ρ xSeq J
  have hX_ne : X.Nonempty := ⟨xStar, hxStar⟩
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hρ1_0
  have hρ1 : ρ ≤ 1 := max_le hρ1_1 hρ2_1
  let sC : ℕ → ℕ := fun u ↦ if u ≤ T_k then s u else s T_k
  have hsC_eq : ∀ u, 1 ≤ u → u ≤ T_k → sC u = s u := fun u _ huT ↦ clampSchedule_eq s T_k u huT
  have hsC_mono : ∀ u, 1 ≤ u → sC u ≤ sC (u + 1) := clampSchedule_mono hs_step
  have hgap := schedule_index_gap hτk hs0 hs_step ht1 htT hκ
  set tc := prevSampleIdx s t κ + 1
  have htc_eq : tc = prevSampleIdx sC t κ + 1 := by
    dsimp [tc]; rw [prevSampleIdx_congr_le hsC_eq htT]
  have htc_sub : tc - 1 = prevSampleIdx sC t κ := by rw [htc_eq, Nat.add_sub_cancel]
  have hxSeq_eq : xSeq (t - κ) = fun ω ↦
      scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) sC (t - κ) :=
    funext fun ω ↦ scheduledEpochIterate_congr_le X Ftilde η (xInit ω) (fun n ↦ ξ n ω)
      (fun u hu1 huT ↦ (hsC_eq u hu1 huT).symm) (by omega)
  have hX_sm : StronglyMeasurable[ℱ (tc - 1)] (xSeq (t - κ)) := by
    rw [hxSeq_eq, htc_sub]
    exact scheduledEpochIterate_stronglyMeasurable hX_ne hX_closed hX_conv Ftilde
      hFtilde_meas η xInit hxInit_meas ξ hξ_adapt sC hsC_mono t κ
  have hx_sm_full : StronglyMeasurable (xSeq (t - κ)) := hX_sm.mono (ℱ.le _)
  have hx_mem : ∀ ω, xSeq (t - κ) ω ∈ X := fun ω ↦
    scheduledEpochIterate_mem hX_closed hX_conv Ftilde η (hxInit_mem ω) (fun n ↦ ξ n ω) s (t - κ)
  have hFX_cont := (projExtendOp_continuous hX_ne hX_closed hX_conv hL hF).1
  have hFX_sm : StronglyMeasurable[ℱ (tc - 1)] (fun ω ↦ F (xSeq (t - κ) ω)) := by
    have heq : (fun ω ↦ F (xSeq (t - κ) ω)) = fun ω ↦ projExtendOp X F (xSeq (t - κ) ω) :=
      funext fun ω ↦ (projExtendOp_of_mem (hx_mem ω)).symm
    rw [heq]
    exact hFX_cont.stronglyMeasurable.comp_measurable hX_sm.measurable
  have hX_norm1 : Integrable (fun ω ↦ ‖xSeq (t - κ) ω - xStar‖) P :=
    integrable_norm_of_sq (hx_sm_full.sub stronglyMeasurable_const) herr_k
  have hf_int : Integrable (fun ω ↦ F (xSeq (t - κ) ω)) P := by
    refine ((hX_norm1.const_mul L).add (integrable_const ‖F xStar‖)).mono'
      (hFX_sm.mono (ℱ.le (tc - 1))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hid : F (xSeq (t - κ) ω) = (F (xSeq (t - κ) ω) - F xStar) + F xStar := by abel
    nth_rw 1 [hid]
    exact (norm_add_le _ _).trans (add_le_add (hF _ (hx_mem ω) _ hxStar) le_rfl)
  have h_inner_int : Integrable (fun ω ↦
      inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
        (xSeq (t - κ) ω - xStar)) P := by
    have hdom : Integrable (fun ω ↦
        (1 / 2 : ℝ) * ‖Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖xSeq (t - κ) ω - xStar‖ ^ 2) P :=
      (hFt_diff_sq_int.const_mul _).add (herr_k.const_mul _)
    have hg_sm : StronglyMeasurable (fun ω ↦ Ftilde (xSeq (t - κ) ω) (ξ (s t) ω)) :=
      (hFtilde_meas.comp
        (hx_sm_full.measurable.prodMk ((hξ_adapt (s t)).mono (ℱ.le _) le_rfl))).stronglyMeasurable
    have hsm_in : StronglyMeasurable (fun ω ↦
        inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
          (xSeq (t - κ) ω - xStar)) :=
      (hg_sm.sub (hFX_sm.mono (ℱ.le (tc - 1)))).inner (hx_sm_full.sub stronglyMeasurable_const)
    refine hdom.mono' hsm_in.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hcs := abs_real_inner_le_norm
      (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar)
    rw [Real.norm_eq_abs]
    refine hcs.trans ?_
    nlinarith [sq_nonneg
      (‖Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω)‖ - ‖xSeq (t - κ) ω - xStar‖)]
  have hpull := integral_inner_sub_eq_integral_inner_condExp_sub (ℱ.le (tc - 1))
    hFX_sm hX_sm hFt_op_int hf_int h_inner_int
  have hξ_st : Measurable (ξ (s t)) := (hξ_adapt (s t)).mono (ℱ.le _) le_rfl
  have hstar_int1 : Integrable (fun ω ↦ Ftilde xStar (ξ (s t) ω)) P :=
    ((memLp_two_iff_integrable_sq_norm
      (hFtilde_meas.comp
        (measurable_const.prodMk hξ_st)).stronglyMeasurable.aestronglyMeasurable).2
      (hIntStarSq (s t))).integrable one_le_two
  have hmix_ae := condExp_mixing_norm_ae hX_closed hX_conv hxStar hL hF hFtilde_meas hFtilde
    hopt hdiff hCM hCB hρ1_0 hρ2_0 (by omega : 1 ≤ tc) hgap.1 hξ_st
    hX_sm hx_mem hFt_op_int hstar_int1
  have hpow_le : ρ ^ (s t - tc) ≤ ρ ^ ((κ + 1) * τk - 1) := by
    simpa only [tc] using rho_pow_schedule_le hρ0 hρ1 hτk hs0 hs_step ht1 htT hκ
  have hpt_ae : ∀ᵐ ω ∂P,
      -inner ℝ ((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar) ≤
      CM * ρ ^ ((κ + 1) * τk - 1) * ‖xSeq (t - κ) ω - xStar‖ +
        CB * ρ ^ ((κ + 1) * τk - 1) * ‖xSeq (t - κ) ω - xStar‖ ^ 2 := by
    filter_upwards [hmix_ae] with ω hω
    have hcs : -inner ℝ ((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar) ≤
        ‖(P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
          F (xSeq (t - κ) ω)‖ * ‖xSeq (t - κ) ω - xStar‖ := by
      simpa only [inner_neg_left, norm_neg] using
        real_inner_le_norm (-((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') |
          ℱ (tc - 1)]) ω - F (xSeq (t - κ) ω))) (xSeq (t - κ) ω - xStar)
    have hω' : ‖(P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)‖ ≤
        CM * ρ ^ ((κ + 1) * τk - 1) +
          CB * ρ ^ ((κ + 1) * τk - 1) * ‖xSeq (t - κ) ω - xStar‖ :=
      hω.trans (add_le_add (mul_le_mul_of_nonneg_left hpow_le hCM)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCB) (norm_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_right hω' (norm_nonneg (xSeq (t - κ) ω - xStar))
    nlinarith
  have hce_inner_int : Integrable (fun ω ↦
      -inner ℝ ((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar)) P := by
    have hce_memLp := condExp_ftilde_memLp_two (m := ℱ (tc - 1)) hFtilde_meas hFtilde
      hx_sm_full hξ_st herr_k (hIntStarSq (s t))
    have hF_memLp := f_xseq_memLp_two hL xStar hxStar hF hx_mem
      (hFX_sm.mono (ℱ.le (tc - 1))) herr_k
    have hce_diff_sq : Integrable (fun ω ↦
        ‖(P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
          F (xSeq (t - κ) ω)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        (hce_memLp.aestronglyMeasurable.sub hF_memLp.aestronglyMeasurable)).1
        (hce_memLp.sub hF_memLp)
    have hdom : Integrable (fun ω ↦
        (1 / 2 : ℝ) *
          ‖(P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
            F (xSeq (t - κ) ω)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖xSeq (t - κ) ω - xStar‖ ^ 2) P :=
      (hce_diff_sq.const_mul _).add (herr_k.const_mul _)
    have hsm_ce : StronglyMeasurable (fun ω ↦
        -inner ℝ ((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
          F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar)) :=
      (((stronglyMeasurable_condExp (m := ℱ (tc - 1))).mono (ℱ.le (tc - 1))).sub
        (hFX_sm.mono (ℱ.le (tc - 1)))).inner
        (hx_sm_full.sub stronglyMeasurable_const) |>.neg
    refine hdom.mono' hsm_ce.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_neg]
    have hcs := abs_real_inner_le_norm
      ((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar)
    refine hcs.trans ?_
    nlinarith [sq_nonneg
      (‖(P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)‖ - ‖xSeq (t - κ) ω - xStar‖)]
  have hrhs_int : Integrable (fun ω ↦
      CM * ρ ^ ((κ + 1) * τk - 1) * ‖xSeq (t - κ) ω - xStar‖ +
        CB * ρ ^ ((κ + 1) * τk - 1) * ‖xSeq (t - κ) ω - xStar‖ ^ 2) P :=
    (hX_norm1.const_mul _).add (herr_k.const_mul _)
  have hmono_int := integral_mono_ae hce_inner_int hrhs_int hpt_ae
  rw [integral_add (hX_norm1.const_mul _) (herr_k.const_mul _),
    integral_const_mul, integral_const_mul] at hmono_int
  have hjy := jensen_young_norm_le (fun ω ↦ norm_nonneg (xSeq (t - κ) ω - xStar))
    hX_norm1 herr_k
  have hCMρ_nn : 0 ≤ CM * ρ ^ ((κ + 1) * τk - 1) := mul_nonneg hCM (pow_nonneg hρ0 _)
  have hneg_eq :
      -∫ ω, inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
        (xSeq (t - κ) ω - xStar) ∂P =
      ∫ ω, -inner ℝ ((P[fun ω' ↦ Ftilde (xSeq (t - κ) ω') (ξ (s t) ω') | ℱ (tc - 1)]) ω -
        F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar) ∂P := by
    rw [hpull, ← integral_neg]
  have hcomb1 : -∫ ω, inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
        (xSeq (t - κ) ω - xStar) ∂P ≤
      10 * CM * ρ ^ ((κ + 1) * τk - 1) +
        C * ρ ^ ((κ + 1) * τk - 1) * ∫ ω, ‖xSeq (t - κ) ω - xStar‖ ^ 2 ∂P := by
    have hC_eq : C * ρ ^ ((κ + 1) * τk - 1) =
        CM * ρ ^ ((κ + 1) * τk - 1) * (1 / 40 : ℝ) + CB * ρ ^ ((κ + 1) * τk - 1) := by
      change (CM / 40 + CB) * ρ ^ ((κ + 1) * τk - 1) = _; ring
    rw [hC_eq, hneg_eq]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hcomb1 hη0
  nlinarith

private lemma step_expectation_bound {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde μ σ ζ CM CB ρ1 ρ2 : ℝ}
    (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X) (hmono : IsGenStronglyMonotone X F xStar μ)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 ≤ ρ1) (hρ1_1 : ρ1 ≤ 1)
    (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
    (hCB : 0 ≤ CB) (hρ2_0 : 0 ≤ ρ2) (hρ2_1 : ρ2 ≤ 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    {D : ℝ} (xInit : Ω → E) (hbound : HasBoundedDomainAndInit X xStar xInit D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (s : ℕ → ℕ) (T_k τk : ℕ) (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    {η : ℝ} (hη0 : 0 ≤ η) {t κ : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T_k) (hκ : κ ≤ t - 1) :
    let Lbar := combinedLipschitz L L1Tilde
    let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2
    let xSeq : ℕ → Ω → E :=
      fun m ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s m
    let errSq : ℕ → ℝ := fun m ↦ ∫ ω, ‖xSeq m ω - xStar‖ ^ 2 ∂P
    ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * errSq (t + 1) ≤
      (1 / 2 : ℝ) * errSq t +
        10 * η * CM * ρ ^ ((κ + 1) * τk - 1) +
        η * C * ρ ^ ((κ + 1) * τk - 1) * errSq (t - κ) +
        (1 + (κ : ℝ) / 2) * η ^ 2 *
          (σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + (ζ ^ 2 + 8 * Lbar ^ 2) * errSq t) +
        ∑ t' ∈ Finset.Ico (t - κ) t,
          ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
            η ^ 2 * Lbar ^ 2 * errSq (t - κ) +
            (3 / 2 : ℝ) * η ^ 2 *
              (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * ‖F xStar‖ ^ 2)) := by
  intro Lbar C ρ xSeq errSq
  have hX_ne : X.Nonempty := ⟨xStar, hxStar⟩
  let sC : ℕ → ℕ := fun u ↦ if u ≤ T_k then s u else s T_k
  have hsC_eq : ∀ u, 1 ≤ u → u ≤ T_k → sC u = s u := fun u _ huT ↦ clampSchedule_eq s T_k u huT
  have hsC_mono : ∀ u, 1 ≤ u → sC u ≤ sC (u + 1) := clampSchedule_mono hs_step
  have hxSeq_eq : ∀ m ≤ T_k + 1, xSeq m = fun ω ↦
      scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) sC m :=
    fun m hm ↦ funext fun ω ↦
      scheduledEpochIterate_congr_le X Ftilde η (xInit ω) (fun n ↦ ξ n ω)
        (fun u hu1 huT ↦ (hsC_eq u hu1 huT).symm) hm
  have hx_mem : ∀ m ω, xSeq m ω ∈ X := fun m ω ↦
    scheduledEpochIterate_mem hX_closed hX_conv Ftilde η (hbound.2.2.1 ω) (fun n ↦ ξ n ω) s m
  have hx_sm_full : ∀ m ≤ T_k + 1, StronglyMeasurable (xSeq m) := fun m hm ↦ by
    rw [hxSeq_eq m hm]
    have h0 := scheduledEpochIterate_stronglyMeasurable hX_ne hX_closed hX_conv Ftilde
      hFtilde_meas η xInit hxInit_meas ξ hξ_adapt sC hsC_mono m 0
    rw [Nat.sub_zero] at h0
    exact h0.mono (ℱ.le _)
  have herr_int : ∀ m ≤ T_k + 1, Integrable (fun ω ↦ ‖xSeq m ω - xStar‖ ^ 2) P := fun m hm ↦ by
    rw [hxSeq_eq m hm]
    exact scheduledEpochIterate_integrable_sq hX_closed hX_conv hFtilde_meas hFtilde hxStar
      xInit hbound hxInit_meas ξ hξ_adapt hIntStarSq η sC hsC_mono m
  have hξ_m0 : ∀ n, Measurable (ξ n) := fun n ↦ (hξ_adapt n).mono (ℱ.le n) le_rfl
  have hFX_cont := (projExtendOp_continuous hX_ne hX_closed hX_conv hL hF).1
  have hFt_op_int : ∀ m ≤ T_k + 1, ∀ n, Integrable (fun ω ↦ Ftilde (xSeq m ω) (ξ n ω)) P := by
    intro m hm n
    have hstar1 : Integrable (fun ω ↦ Ftilde xStar (ξ n ω)) P :=
      ((memLp_two_iff_integrable_sq_norm
        (hFtilde_meas.comp
          (measurable_const.prodMk (hξ_m0 n))).stronglyMeasurable.aestronglyMeasurable).2
        (hIntStarSq n)).integrable one_le_two
    have hnorm1 : Integrable (fun ω ↦ ‖xSeq m ω - xStar‖) P :=
      integrable_norm_of_sq ((hx_sm_full m hm).sub stronglyMeasurable_const) (herr_int m hm)
    refine (hstar1.norm.add (hnorm1.const_mul |L1Tilde|)).mono'
      (hFtilde_meas.comp
        ((hx_sm_full m hm).measurable.prodMk (hξ_m0 n))).stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hid : Ftilde (xSeq m ω) (ξ n ω) =
        Ftilde xStar (ξ n ω) + (Ftilde (xSeq m ω) (ξ n ω) - Ftilde xStar (ξ n ω)) := by abel
    nth_rw 1 [hid]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((hFtilde _ _ _).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _))))
  have hFt_diff_sq_int : ∀ m ≤ T_k + 1, ∀ n,
      Integrable (fun ω ↦ ‖Ftilde (xSeq m ω) (ξ n ω) - F (xSeq m ω)‖ ^ 2) P := by
    intro m hm n
    have hdom : Integrable (fun ω ↦
        4 * ‖Ftilde xStar (ξ n ω)‖ ^ 2 +
          4 * (Lbar ^ 2 * ‖xSeq m ω - xStar‖ ^ 2 + ‖F xStar‖ ^ 2)) P :=
      ((hIntStarSq n).const_mul 4).add
        ((((herr_int m hm).const_mul (Lbar ^ 2)).add (integrable_const _)).const_mul 4)
    have hFX_sm : StronglyMeasurable (fun ω ↦ F (xSeq m ω)) := by
      have heq : (fun ω ↦ F (xSeq m ω)) = fun ω ↦ projExtendOp X F (xSeq m ω) :=
        funext fun ω ↦ (projExtendOp_of_mem (hx_mem m ω)).symm
      rw [heq]
      exact hFX_cont.stronglyMeasurable.comp_measurable (hx_sm_full m hm).measurable
    have hft_sm : StronglyMeasurable (fun ω ↦ Ftilde (xSeq m ω) (ξ n ω)) :=
      (hFtilde_meas.comp ((hx_sm_full m hm).measurable.prodMk (hξ_m0 n))).stronglyMeasurable
    refine hdom.mono' ((hft_sm.sub hFX_sm).norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hid : Ftilde (xSeq m ω) (ξ n ω) - F (xSeq m ω) =
        Ftilde xStar (ξ n ω) + ((Ftilde (xSeq m ω) (ξ n ω) - Ftilde xStar (ξ n ω)) +
          (F xStar - F (xSeq m ω)) - F xStar) := by abel
    have ha : ‖(Ftilde (xSeq m ω) (ξ n ω) - Ftilde xStar (ξ n ω)) +
        (F xStar - F (xSeq m ω))‖ ≤ Lbar * ‖xSeq m ω - xStar‖ := by
      have h1' := hFtilde (xSeq m ω) xStar (ξ n ω)
      have h2' : ‖F xStar - F (xSeq m ω)‖ ≤ L * ‖xSeq m ω - xStar‖ := by
        rw [norm_sub_rev (xSeq m ω) xStar]
        exact hF xStar hxStar (xSeq m ω) (hx_mem m ω)
      have htri := (norm_add_le _ _).trans (add_le_add h1' h2')
      have hLsum : L1Tilde * ‖xSeq m ω - xStar‖ + L * ‖xSeq m ω - xStar‖ =
          Lbar * ‖xSeq m ω - xStar‖ := by
        change L1Tilde * _ + L * _ = (L + L1Tilde) * _; ring
      linarith
    have hb : ‖(Ftilde (xSeq m ω) (ξ n ω) - Ftilde xStar (ξ n ω)) +
        (F xStar - F (xSeq m ω)) - F xStar‖ ≤ Lbar * ‖xSeq m ω - xStar‖ + ‖F xStar‖ :=
      (norm_sub_le _ _).trans (add_le_add ha le_rfl)
    set u := Ftilde xStar (ξ n ω)
    set v := (Ftilde (xSeq m ω) (ξ n ω) - Ftilde xStar (ξ n ω)) +
      (F xStar - F (xSeq m ω)) - F xStar
    have htri1 := norm_add_le u v
    rw [← hid] at htri1
    have hsq1 : ‖Ftilde (xSeq m ω) (ξ n ω) - F (xSeq m ω)‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) htri1
    have hsq2 : ‖v‖ ^ 2 ≤ (Lbar * ‖xSeq m ω - xStar‖ + ‖F xStar‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hb
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (Lbar * ‖xSeq m ω - xStar‖ - ‖F xStar‖)]
  have hvar_t := step_var_sched_bound P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar
    hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hρ2_0 hρ2_1 hIntStarSq
    xInit hbound.2.2.1 hxInit_meas s T_k τk hτk hs0 hs_step ht1 htT (herr_int t (by omega))
  have hcross_bound := step_cross_term_bound P ℱ hX_closed hX_conv hL hF xStar hxStar
    hFtilde_meas hFtilde ξ hξ_adapt hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1 hIntStarSq
    xInit hbound.2.2.1 hxInit_meas s T_k τk hτk hs0 hs_step hη0 ht1 htT hκ
    (hFt_op_int (t - κ) (by omega) (s t)) (hFt_diff_sq_int (t - κ) (by omega) (s t))
    (herr_int (t - κ) (by omega))
  have hpt_all : ∀ ω,
      ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * ‖xSeq (t + 1) ω - xStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖xSeq t ω - xStar‖ ^ 2 -
          η * inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
            (xSeq (t - κ) ω - xStar) +
          η ^ 2 * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
          ∑ t' ∈ Finset.Ico (t - κ) t,
            η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
              (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
              Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
              (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2) := fun ω ↦
    one_step_pointwise_bound hX_closed hX_conv hL hL1 hF hxStar hmono hFtilde hη0
      (fun m ↦ ξ (s m) ω) (fun m ↦ xSeq m ω)
      (fun t' ht' ↦ scheduledEpochIterate_succ X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s ht')
      (fun t' ↦ hx_mem t' ω) ht1 hκ
  have h_in_int : Integrable (fun ω ↦
      η * inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
        (xSeq (t - κ) ω - xStar)) P := by
    have hdom : Integrable (fun ω ↦
        |η| * ((1 / 2 : ℝ) * ‖Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖xSeq (t - κ) ω - xStar‖ ^ 2)) P :=
      (((hFt_diff_sq_int (t - κ) (by omega) (s t)).const_mul _).add
        ((herr_int (t - κ) (by omega)).const_mul _)).const_mul |η|
    have hFX_sm : StronglyMeasurable (fun ω ↦ F (xSeq (t - κ) ω)) := by
      have heq : (fun ω ↦ F (xSeq (t - κ) ω)) = fun ω ↦ projExtendOp X F (xSeq (t - κ) ω) :=
        funext fun ω ↦ (projExtendOp_of_mem (hx_mem (t - κ) ω)).symm
      rw [heq]
      exact hFX_cont.stronglyMeasurable.comp_measurable (hx_sm_full (t - κ) (by omega)).measurable
    have hg_sm : StronglyMeasurable (fun ω ↦ Ftilde (xSeq (t - κ) ω) (ξ (s t) ω)) :=
      (hFtilde_meas.comp
        ((hx_sm_full (t - κ) (by omega)).measurable.prodMk (hξ_m0 (s t)))).stronglyMeasurable
    refine hdom.mono'
      (((hg_sm.sub hFX_sm).inner
        ((hx_sm_full (t - κ) (by omega)).sub stronglyMeasurable_const)).const_mul
        η).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hcs := abs_real_inner_le_norm
      (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω)) (xSeq (t - κ) ω - xStar)
    refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (abs_nonneg η)
    nlinarith [sq_nonneg
      (‖Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω)‖ - ‖xSeq (t - κ) ω - xStar‖)]
  have hsum_term_int : ∀ t' ∈ Finset.Ico (t - κ) t, Integrable (fun ω ↦
      η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
        (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
        Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
        (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2)) P := fun t' ht' ↦ by
    rw [Finset.mem_Ico] at ht'
    exact (((((hFt_diff_sq_int t (by omega) (s t)).const_mul _).add
      ((herr_int t' (by omega)).const_mul _)).add
      ((herr_int (t - κ) (by omega)).const_mul _)).add
      ((hIntStarSq (s t')).const_mul _)).const_mul _
  have hrhs_all_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖xSeq t ω - xStar‖ ^ 2 -
        η * inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
          (xSeq (t - κ) ω - xStar) +
        η ^ 2 * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
        ∑ t' ∈ Finset.Ico (t - κ) t,
          η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
            (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2)) P :=
    ((((herr_int t (by omega)).const_mul _).sub h_in_int).add
      ((hFt_diff_sq_int t (by omega) (s t)).const_mul _)).add
      (integrable_finsetSum _ hsum_term_int)
  have hint_mono := integral_mono ((herr_int (t + 1) (by omega)).const_mul _) hrhs_all_int hpt_all
  have h1_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖xSeq t ω - xStar‖ ^ 2) P :=
    (herr_int t (by omega)).const_mul _
  have h3_int : Integrable (fun ω ↦
      η ^ 2 * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2) P :=
    (hFt_diff_sq_int t (by omega) (s t)).const_mul _
  have h12_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖xSeq t ω - xStar‖ ^ 2 -
        η * inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
          (xSeq (t - κ) ω - xStar)) P := h1_int.sub h_in_int
  have h123_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖xSeq t ω - xStar‖ ^ 2 -
        η * inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
          (xSeq (t - κ) ω - xStar) +
        η ^ 2 * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2) P := h12_int.add h3_int
  have hsum_int : Integrable (fun ω ↦
      ∑ t' ∈ Finset.Ico (t - κ) t,
        η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
          (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
          Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
          (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2)) P :=
    integrable_finsetSum _ hsum_term_int
  rw [integral_const_mul] at hint_mono
  have hrhs_rew :
      ∫ ω, ((1 / 2 : ℝ) * ‖xSeq t ω - xStar‖ ^ 2 -
          η * inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
            (xSeq (t - κ) ω - xStar) +
          η ^ 2 * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
          ∑ t' ∈ Finset.Ico (t - κ) t,
            η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
              (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
              Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
              (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2)) ∂P =
        (1 / 2 : ℝ) * errSq t -
          η * ∫ ω, inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
            (xSeq (t - κ) ω - xStar) ∂P +
          η ^ 2 * ∫ ω, ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 ∂P +
          ∑ t' ∈ Finset.Ico (t - κ) t, ∫ ω,
            η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
              (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
              Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
              (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2) ∂P := by
    rw [integral_add h123_int hsum_int, integral_add h12_int h3_int, integral_sub h1_int h_in_int,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ hsum_term_int]
  rw [hrhs_rew] at hint_mono
  have hsum_rew :
      ∑ t' ∈ Finset.Ico (t - κ) t, ∫ ω,
        η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
          (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
          Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
          (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2) ∂P =
      ((κ : ℝ) / 2) * η ^ 2 * ∫ ω, ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 ∂P +
        ∑ t' ∈ Finset.Ico (t - κ) t,
          ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
            η ^ 2 * Lbar ^ 2 * errSq (t - κ) +
            (3 / 2 : ℝ) * η ^ 2 * ∫ ω, ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2 ∂P) := by
    have hterm_eq : ∀ t' ∈ Finset.Ico (t - κ) t,
        ∫ ω, η ^ 2 * ((1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2 +
            (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2) ∂P =
          (1 / 2 : ℝ) * η ^ 2 * ∫ ω, ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 ∂P +
            ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
              η ^ 2 * Lbar ^ 2 * errSq (t - κ) +
              (3 / 2 : ℝ) * η ^ 2 * ∫ ω, ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2 ∂P) := by
      intro t' ht'
      rw [Finset.mem_Ico] at ht'
      have ha_int : Integrable (fun ω ↦
          (1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2) P :=
        (hFt_diff_sq_int t (by omega) (s t)).const_mul _
      have hb_int : Integrable (fun ω ↦ (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2) P :=
        (herr_int t' (by omega)).const_mul _
      have hc_int : Integrable (fun ω ↦ Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2) P :=
        (herr_int (t - κ) (by omega)).const_mul _
      have hd_int : Integrable (fun ω ↦ (3 / 2 : ℝ) * ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2) P :=
        (hIntStarSq (s t')).const_mul _
      have hab_int : Integrable (fun ω ↦
          (1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2) P := ha_int.add hb_int
      have habc_int : Integrable (fun ω ↦
          (1 / 2 : ℝ) * ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 +
            (3 / 2 : ℝ) * Lbar ^ 2 * ‖xSeq t' ω - xStar‖ ^ 2 +
            Lbar ^ 2 * ‖xSeq (t - κ) ω - xStar‖ ^ 2) P := hab_int.add hc_int
      rw [integral_const_mul, integral_add habc_int hd_int,
        integral_add hab_int hc_int, integral_add ha_int hb_int,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp [errSq]; ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      show t - (t - κ) = κ by omega, nsmul_eq_mul]
    ring
  have hsum_t' :
      ∑ t' ∈ Finset.Ico (t - κ) t,
        ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
          η ^ 2 * Lbar ^ 2 * errSq (t - κ) +
          (3 / 2 : ℝ) * η ^ 2 * ∫ ω, ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2 ∂P) ≤
      ∑ t' ∈ Finset.Ico (t - κ) t,
        ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
          η ^ 2 * Lbar ^ 2 * errSq (t - κ) +
          (3 / 2 : ℝ) * η ^ 2 *
            (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * ‖F xStar‖ ^ 2)) := by
    refine Finset.sum_le_sum fun t' ht' ↦ ?_
    rw [Finset.mem_Ico] at ht'
    have hvs := step_var_star_bound P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar
      hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hρ2_1 hIntStarSq
      s T_k τk hτk hs0 hs_step (by omega) (ht'.2.le.trans htT)
    gcongr
  have hvar_scaled : (1 + (κ : ℝ) / 2) * η ^ 2 *
      ∫ ω, ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 ∂P ≤
      (1 + (κ : ℝ) / 2) * η ^ 2 *
        (σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + (ζ ^ 2 + 8 * Lbar ^ 2) * errSq t) :=
    mul_le_mul_of_nonneg_left hvar_t (by positivity)
  rw [hsum_rew] at hint_mono
  set lhsVal := ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * errSq (t + 1)
  set I_in := η * ∫ ω, inner ℝ (Ftilde (xSeq (t - κ) ω) (ξ (s t) ω) - F (xSeq (t - κ) ω))
    (xSeq (t - κ) ω - xStar) ∂P
  set V_t := ∫ ω, ‖Ftilde (xSeq t ω) (ξ (s t) ω) - F (xSeq t ω)‖ ^ 2 ∂P
  have hhint' : lhsVal ≤ (1 / 2 : ℝ) * errSq t - I_in +
      (1 + (κ : ℝ) / 2) * η ^ 2 * V_t +
      ∑ t' ∈ Finset.Ico (t - κ) t,
        ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
          η ^ 2 * Lbar ^ 2 * errSq (t - κ) +
          (3 / 2 : ℝ) * η ^ 2 * ∫ ω, ‖Ftilde xStar (ξ (s t') ω)‖ ^ 2 ∂P) := by
    have hcomb_eq : η ^ 2 * V_t + ((κ : ℝ) / 2) * η ^ 2 * V_t =
        (1 + (κ : ℝ) / 2) * η ^ 2 * V_t := by ring
    change lhsVal ≤ (1 / 2 : ℝ) * errSq t - I_in + η ^ 2 * V_t + _ at hint_mono
    linarith [hint_mono, hcomb_eq]
  have hcross' : -I_in ≤ 10 * η * CM * ρ ^ ((κ + 1) * τk - 1) +
      η * C * ρ ^ ((κ + 1) * τk - 1) * errSq (t - κ) := by
    dsimp [I_in]
    linarith [hcross_bound]
  linarith [hhint', hcross', hvar_scaled, hsum_t']

private lemma weighted_recursion_algebra
    {Lbar C CM μ σ ζ FstarNorm ρ τM η : ℝ} {T_k τk K0 : ℕ}
    (hT_k : 1 ≤ T_k) (hτk : 1 ≤ τk) (hC_nn : 0 ≤ C) (hCM : 0 ≤ CM) (hLbar_nn : 0 ≤ Lbar)
    (hμ : 0 < μ) (hμL : μ ≤ Lbar) (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (hτM_le : τM ≤ (K0 : ℝ) * (τk : ℝ))
    (hρτM : C = 0 ∨ ρ ^ τM = μ / (18 * C))
    (hα_nn : 0 ≤ alphaParam τM (τk : ℝ))
    (hK0_ub : (K0 : ℝ) ≤ alphaParam τM (τk : ℝ) + 1)
    (hη0 : 0 ≤ η)
    (hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2)))
    (hη2 : η ≤ 3 * μ / (8 * (alphaParam τM (τk : ℝ) + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)))
    (errSq : ℕ → ℝ) (herr_nn : ∀ m, 0 ≤ errSq m)
    (hstep : ∀ t, 1 ≤ t → t ≤ T_k →
      let κt := min (t - 1) K0
      ((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * errSq (t + 1) ≤
        (1 / 2 : ℝ) * errSq t + 10 * η * CM * ρ ^ ((κt + 1) * τk - 1) +
          η * C * ρ ^ ((κt + 1) * τk - 1) * errSq (t - κt) +
          (1 + (κt : ℝ) / 2) * η ^ 2 *
            (σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + (ζ ^ 2 + 8 * Lbar ^ 2) * errSq t) +
          ∑ t' ∈ Finset.Ico (t - κt) t,
            ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
              η ^ 2 * Lbar ^ 2 * errSq (t - κt) +
              (3 / 2 : ℝ) * η ^ 2 *
                (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * FstarNorm ^ 2))) :
    merCoeffA Lbar μ η T_k * errSq (T_k + 1) ≤
      merCoeffG C Lbar ζ μ η ρ τk T_k K0 1 * errSq 1 +
        10 * η * CM *
          (∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * merExpWeight μ η t +
            ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * merExpWeight μ η t) +
        merCoeffH μ η T_k K0 * η ^ 2 *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
  set κ : ℕ → ℕ := fun m ↦ min (m - 1) K0
  set Γ : ℕ → ℝ := merExpWeight μ η
  set A : ℕ → ℝ := merCoeffA Lbar μ η
  set G : ℕ → ℝ := merCoeffG C Lbar ζ μ η ρ τk T_k K0
  set H : ℝ := merCoeffH μ η T_k K0
  have hΓ_nn : ∀ n, 0 ≤ Γ n := fun n ↦ by
    change 0 ≤ merExpWeight μ η n
    rw [merExpWeight_def]; exact pow_nonneg (by linarith [mul_nonneg hμ.le hη0]) n
  have hκ_le : ∀ m ∈ Finset.Icc 1 T_k, κ m ≤ m - 1 := fun m _ ↦ min_le_left _ _
  have hAG : ∀ t ∈ Finset.Icc 1 (T_k - 1), G (t + 1) ≤ A t := fun t ht ↦ by
    rw [Finset.mem_Icc] at ht
    exact merCoeffG_succ_le_merCoeffA ht.1 ht.2 hτk hC_nn hLbar_nn hμ hμL hρ_pos hρ_le1
      hτM_le hρτM hα_nn hK0_ub hη0 hη1 hη2
  have htele := sum_Icc_sub_sum_Icc_ge hT_k A G errSq hAG herr_nn
  have hpt : ∀ t ∈ Finset.Icc 1 T_k,
      A t * errSq (t + 1) ≤
        ((1 / 2 : ℝ) + (1 + (κ t : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
            (if κ t = 0 then η * C * ρ ^ (τk - 1) else 0)) * Γ t * errSq t +
          (if κ t = 0 then (0 : ℝ)
            else (η * C * ρ ^ ((κ t + 1) * τk - 1) + (κ t : ℝ) * η ^ 2 * Lbar ^ 2) *
              Γ t * errSq (t - κ t)) +
          ∑ t' ∈ Finset.Ico (t - κ t) t,
            (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ t * errSq t' +
          10 * η * CM * ρ ^ ((κ t + 1) * τk - 1) * Γ t +
          ((κ t : ℝ) + 1) * Γ t * η ^ 2 *
            (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hexp := hstep t ht.1 ht.2
    dsimp only at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (hΓ_nn t)
    have hA_eq : A t * errSq (t + 1) =
        (((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * errSq (t + 1)) * Γ t := by
      change merCoeffA Lbar μ η t * errSq (t + 1) =
        (((1 / 2 : ℝ) - η ^ 2 * Lbar ^ 2 + μ * η) * errSq (t + 1)) * merExpWeight μ η t
      rw [merCoeffA_def]; ring
    have hcard_κ : t - (t - κ t) = κ t := by
      have hle : κ t ≤ t - 1 := min_le_left (t - 1) K0
      omega
    have hsum_split :
        (∑ t' ∈ Finset.Ico (t - κ t) t,
            ((3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq t' +
              η ^ 2 * Lbar ^ 2 * errSq (t - κ t) +
              (3 / 2 : ℝ) * η ^ 2 *
                (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * FstarNorm ^ 2))) * Γ t =
          ∑ t' ∈ Finset.Ico (t - κ t) t,
            (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ t * errSq t' +
          (κ t : ℝ) * η ^ 2 * Lbar ^ 2 * Γ t * errSq (t - κ t) +
          (κ t : ℝ) * (3 / 2 : ℝ) * η ^ 2 *
            (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * FstarNorm ^ 2) * Γ t := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Nat.card_Ico, hcard_κ, nsmul_eq_mul, nsmul_eq_mul, add_mul, add_mul, Finset.sum_mul]
      have hr1 : ∑ x ∈ Finset.Ico (t - κ t) t,
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * errSq x * Γ t =
        ∑ x ∈ Finset.Ico (t - κ t) t,
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ t * errSq x :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hr1]
      ring
    have hpast_split :
        η * C * ρ ^ ((κ t + 1) * τk - 1) * errSq (t - κ t) * Γ t +
          (κ t : ℝ) * η ^ 2 * Lbar ^ 2 * Γ t * errSq (t - κ t) =
        (if κ t = 0 then η * C * ρ ^ (τk - 1) else 0) * Γ t * errSq t +
          (if κ t = 0 then (0 : ℝ)
            else (η * C * ρ ^ ((κ t + 1) * τk - 1) + (κ t : ℝ) * η ^ 2 * Lbar ^ 2) *
              Γ t * errSq (t - κ t)) := by
      by_cases hk0 : κ t = 0
      · simp [hk0]; ring
      · simp [hk0]; ring
    have hnoise_le :
        (1 + (κ t : ℝ) / 2) * η ^ 2 * (σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1))) * Γ t +
          (κ t : ℝ) * (3 / 2 : ℝ) * η ^ 2 *
            (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * FstarNorm ^ 2) * Γ t ≤
        ((κ t : ℝ) + 1) * Γ t * η ^ 2 *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
      have h1 : (1 + (κ t : ℝ) / 2) * (σ ^ 2 + 4 * CM ^ 2 * ρ ^ (2 * (τk - 1))) +
          (κ t : ℝ) * (3 / 2 : ℝ) *
            (2 * σ ^ 2 + 8 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 2 * FstarNorm ^ 2) ≤
          ((κ t : ℝ) + 1) *
            (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
        have hk_nn : (0 : ℝ) ≤ (κ t : ℝ) := Nat.cast_nonneg _
        have hr_nn : 0 ≤ CM ^ 2 * ρ ^ (2 * (τk - 1)) :=
          mul_nonneg (sq_nonneg _) (pow_nonneg hρ_pos.le _)
        nlinarith [sq_nonneg σ, sq_nonneg FstarNorm]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg η)) (hΓ_nn t)
      linarith
    rw [hA_eq]
    linarith [hmul, hsum_split, hpast_split, hnoise_le]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hsum
  have hd1 := double_sum_Icc_Ico_eq T_k κ hκ_le
    (fun m t' ↦ (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m * errSq t')
  have hd2 := double_sum_past_eq T_k κ hκ_le
    (fun m ↦ (η * C * ρ ^ ((κ m + 1) * τk - 1) + (κ m : ℝ) * η ^ 2 * Lbar ^ 2) * Γ m) errSq
  have hG_sum :
      ∑ t ∈ Finset.Icc 1 T_k,
        ((1 / 2 : ℝ) + (1 + (κ t : ℝ) / 2) * η ^ 2 * (ζ ^ 2 + 8 * Lbar ^ 2) +
          (if κ t = 0 then η * C * ρ ^ (τk - 1) else 0)) * Γ t * errSq t +
        ∑ t ∈ Finset.Icc 1 T_k,
          (if κ t = 0 then (0 : ℝ)
            else (η * C * ρ ^ ((κ t + 1) * τk - 1) + (κ t : ℝ) * η ^ 2 * Lbar ^ 2) *
              Γ t * errSq (t - κ t)) +
        ∑ t ∈ Finset.Icc 1 T_k, ∑ t' ∈ Finset.Ico (t - κ t) t,
          (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ t * errSq t' =
      ∑ t ∈ Finset.Icc 1 T_k, G t * errSq t := by
    rw [hd1, hd2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfactor :
        ∑ m ∈ (Finset.Icc (t + 1) T_k).filter (fun m ↦ m - κ m ≤ t),
            (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m * errSq t =
          (∑ m ∈ (Finset.Icc (t + 1) T_k).filter (fun m ↦ m - κ m ≤ t),
            (3 / 2 : ℝ) * η ^ 2 * Lbar ^ 2 * Γ m) * errSq t := (Finset.sum_mul _ _ _).symm
    rw [hfactor]
    have hG_def := merCoeffG_def C Lbar ζ μ η ρ τk T_k K0 t
    dsimp only at hG_def
    change _ = merCoeffG C Lbar ζ μ η ρ τk T_k K0 t * errSq t
    rw [hG_def]
    dsimp only [κ, Γ]
    ring
  have hH_sum :
      ∑ t ∈ Finset.Icc 1 T_k,
        ((κ t : ℝ) + 1) * Γ t * η ^ 2 *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) =
      H * η ^ 2 * (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * FstarNorm ^ 2) := by
    have hH_def : H = ∑ t ∈ Finset.Icc 1 T_k, ((κ t : ℝ) + 1) * Γ t := by
      change merCoeffH μ η T_k K0 = ∑ t ∈ Finset.Icc 1 T_k, ((κ t : ℝ) + 1) * merExpWeight μ η t
      rw [merCoeffH_def]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      have hcast : ((κ t : ℝ) : ℝ) = min ((t : ℝ) - 1) (K0 : ℝ) := by
        dsimp [κ]
        rw [Nat.cast_min, Nat.cast_sub ht.1, Nat.cast_one]
      rw [hcast]
    rw [hH_def, Finset.sum_mul, Finset.sum_mul]
  have hbias_split :
      ∑ t ∈ Finset.Icc 1 T_k, 10 * η * CM * ρ ^ ((κ t + 1) * τk - 1) * Γ t ≤
        10 * η * CM *
          (∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * Γ t +
            ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * Γ t) := by
    have hpart : Finset.Icc 1 T_k = Finset.Icc 1 (min T_k K0) ∪ Finset.Icc (K0 + 1) T_k := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (min T_k K0)) (Finset.Icc (K0 + 1) T_k) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      simp only [Finset.mem_Icc] at ht1 ht2; omega
    have hrew1 : ∑ t ∈ Finset.Icc 1 T_k, 10 * η * CM * ρ ^ ((κ t + 1) * τk - 1) * Γ t =
        10 * η * CM * ∑ t ∈ Finset.Icc 1 T_k, ρ ^ ((κ t + 1) * τk - 1) * Γ t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hrew1, hpart, Finset.sum_union hdisj]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · refine le_of_eq (Finset.sum_congr rfl fun t ht ↦ ?_)
      rw [Finset.mem_Icc] at ht
      have hkt : κ t + 1 = t := by
        dsimp [κ]; rw [min_eq_left (by omega)]; omega
      rw [hkt]
    · refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      have hkt : κ t = K0 := by dsimp [κ]; exact min_eq_right (by omega)
      rw [hkt]
      refine mul_le_mul_of_nonneg_right ?_ (hΓ_nn t)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le1 ?_
      have h1 : 1 ≤ (K0 + 1) * τk := Nat.mul_pos (Nat.succ_pos K0) hτk
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linarith
  have hsum_diff :
      ∑ t ∈ Finset.Icc 1 T_k, (A t * errSq (t + 1) - G t * errSq t) =
        ∑ t ∈ Finset.Icc 1 T_k, A t * errSq (t + 1) -
          ∑ t ∈ Finset.Icc 1 T_k, G t * errSq t := Finset.sum_sub_distrib _ _
  linarith [htele, hsum, hG_sum, hH_sum, hbias_split, hsum_diff]

private lemma weighted_recursion_schedule {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde μ σ ζ CM CB ρ1 ρ2 : ℝ}
    (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X) (hmono : IsGenStronglyMonotone X F xStar μ)
    (hμ : 0 < μ) (hμL : μ ≤ combinedLipschitz L L1Tilde)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 < ρ1) (hρ1_1 : ρ1 < 1)
    (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
    (hCB : 0 ≤ CB) (hρ2_0 : 0 < ρ2) (hρ2_1 : ρ2 < 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    {D : ℝ} (xInit : Ω → E) (hbound : HasBoundedDomainAndInit X xStar xInit D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (s : ℕ → ℕ) (T_k τk : ℕ) (hT_k : 1 ≤ T_k) (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    (hC_mu : combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * combinedLipschitz L L1Tilde ^ 2)))
    (hη2 : η ≤ 3 * μ / (8 * (alphaParam (effectiveMixingTime
      (combinedMixingConst CM CB) μ (max ρ1 ρ2)) (τk : ℝ) + 1) *
        (ζ ^ 2 + 16 * combinedLipschitz L L1Tilde ^ 2))) :
    let Lbar := combinedLipschitz L L1Tilde;
    let C := combinedMixingConst CM CB;
    let ρ := max ρ1 ρ2;
    let τM := effectiveMixingTime C μ ρ;
    let αk := alphaParam τM (τk : ℝ);
    let K0 := Nat.ceil αk;
    let Γ := merExpWeight μ η;
    let A := merCoeffA Lbar μ η;
    let G1 := merCoeffG C Lbar ζ μ η ρ τk T_k K0 1;
    let H := merCoeffH μ η T_k K0;
    let xSeq : ℕ → Ω → E :=
      fun m ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s m;
    let errSq : ℕ → ℝ := fun m ↦ ∫ ω, ‖xSeq m ω - xStar‖ ^ 2 ∂P;
    A T_k * errSq (T_k + 1) ≤
      G1 * errSq 1 +
        10 * η * CM *
          (∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * Γ t +
            ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * Γ t) +
        H * η ^ 2 * (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) := by
  intro Lbar C ρ τM αk K0 Γ A G1 H xSeq errSq
  have hC_nn : 0 ≤ C := combinedMixingConst_nonneg hCM hCB
  have hLbar_nn : 0 ≤ Lbar := combinedLipschitz_nonneg hL hL1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ1_0 (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt hρ1_1 hρ2_1
  have hρ_le1 : ρ ≤ 1 := hρ_lt1.le
  have hτM_nn : 0 ≤ τM := by
    rcases hC_mu with hC0 | hC18
    · change 0 ≤ effectiveMixingTime (combinedMixingConst CM CB) μ ρ
      rw [effectiveMixingTime_def, hC0]; simp
    · exact effectiveMixingTime_nonneg hμ hC18 hρ_pos hρ_lt1
  have hα_nn : 0 ≤ αk := alphaParam_nonneg hτM_nn (Nat.cast_nonneg _)
  have hK0_ub : (K0 : ℝ) ≤ αk + 1 := (Nat.ceil_lt_add_one hα_nn).le
  have hτM_le : τM ≤ (K0 : ℝ) * (τk : ℝ) := by
    have hτk_pos : (0 : ℝ) < (τk : ℝ) := Nat.cast_pos.mpr hτk
    have hceil : αk ≤ (K0 : ℝ) := Nat.le_ceil αk
    have h1 : αk * (τk : ℝ) ≤ (K0 : ℝ) * (τk : ℝ) := mul_le_mul_of_nonneg_right hceil hτk_pos.le
    simpa [αk, alphaParam_def, div_mul_cancel₀ _ hτk_pos.ne'] using h1
  have hρτM : C = 0 ∨ ρ ^ τM = μ / (18 * C) := by
    rcases hC_mu with hC0 | hC18
    · exact Or.inl hC0
    · exact Or.inr (rpow_effectiveMixingTime (by linarith) hμ hρ_pos hρ_lt1.ne)
  have herr_nn : ∀ m, 0 ≤ errSq m := fun m ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact weighted_recursion_algebra hT_k hτk hC_nn hCM hLbar_nn hμ hμL hρ_pos hρ_le1 hτM_le hρτM
    hα_nn hK0_ub hη0 hη1 hη2 errSq herr_nn fun t ht1 htT ↦
      step_expectation_bound (κ := min (t - 1) K0) P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar
        hmono hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0.le hρ1_1.le hdiff hCB hρ2_0.le
        hρ2_1.le hIntStarSq xInit hbound hxInit_meas s T_k τk hτk hs0 hs_step hη0 ht1 htT
        (min_le_left _ K0)

/-- Lower bound `(1 / 2) * Γ_t ≤ A_t` for the weighted MER recursion under the step-size cap. -/
theorem merCoeffA_ge_half {Lbar ζ μ η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ Lbar)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) (t : ℕ) :
    (1 / 2 : ℝ) * merExpWeight μ η t ≤ merCoeffA Lbar μ η t := by
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμL
  have hηL : η * Lbar ^ 2 ≤ (3 / 256 : ℝ) * μ := by
    have hden_pos : 0 < ζ ^ 2 + 16 * Lbar ^ 2 := by positivity
    calc η * Lbar ^ 2
        ≤ (3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))) * Lbar ^ 2 :=
          mul_le_mul_of_nonneg_right hη1 (sq_nonneg _)
      _ ≤ (3 * μ / (16 * (0 + 16 * Lbar ^ 2))) * Lbar ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (sq_nonneg _)
          linarith [sq_nonneg ζ]
      _ = (3 / 256 : ℝ) * μ * (Lbar ^ 2 / Lbar ^ 2) := by ring
      _ = (3 / 256 : ℝ) * μ := by rw [div_self (sq_pos_of_pos hLbar_pos).ne', mul_one]
  have hΓ_nn : 0 ≤ merExpWeight μ η t := by
    rw [merExpWeight_def]
    exact pow_nonneg (by linarith [mul_nonneg hμ.le hη0]) t
  rw [merCoeffA_def]
  refine mul_le_mul_of_nonneg_right ?_ hΓ_nn
  nlinarith [mul_le_mul_of_nonneg_left hηL hη0]

/-- Weighted expected squared error decomposition over any well-spaced sample schedule `s`
satisfying `τ_k ≤ s 1` and `s t + τ_k ≤ s (t + 1)` for `1 ≤ t < T_k`, separating the initial error,
optimal-point bias sum, and stochastic-variance term with integer lookback ceiling
`Nat.ceil α_k`. -/
theorem recursion_proposition_schedule {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde μ σ ζ CM CB ρ1 ρ2 : ℝ}
    (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X) (hmono : IsGenStronglyMonotone X F xStar μ)
    (hμ : 0 < μ) (hμL : μ ≤ combinedLipschitz L L1Tilde)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 < ρ1) (hρ1_1 : ρ1 < 1)
    (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
    (hCB : 0 ≤ CB) (hρ2_0 : 0 < ρ2) (hρ2_1 : ρ2 < 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    {D : ℝ} (xInit : Ω → E) (hbound : HasBoundedDomainAndInit X xStar xInit D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] xInit)
    (s : ℕ → ℕ) (T_k τk : ℕ) (hT_k : 1 ≤ T_k) (hτk : 1 ≤ τk)
    (hs0 : τk ≤ s 1) (hs_step : ∀ t, 1 ≤ t → t < T_k → s t + τk ≤ s (t + 1))
    (hC_mu : combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * combinedLipschitz L L1Tilde ^ 2)))
    (hη2 : η ≤ 3 * μ / (8 * (alphaParam (effectiveMixingTime
      (combinedMixingConst CM CB) μ (max ρ1 ρ2)) (τk : ℝ) + 1) *
        (ζ ^ 2 + 16 * combinedLipschitz L L1Tilde ^ 2))) :
    let Lbar := combinedLipschitz L L1Tilde;
    let C := combinedMixingConst CM CB;
    let ρ := max ρ1 ρ2;
    let τM := effectiveMixingTime C μ ρ;
    let αk := alphaParam τM (τk : ℝ);
    let K0 := Nat.ceil αk;
    let Γ := merExpWeight μ η;
    let A_Tk := merCoeffA Lbar μ η T_k;
    let G1 := merCoeffG C Lbar ζ μ η ρ τk T_k K0 1;
    let H := merCoeffH μ η T_k K0;
    let xSeq : ℕ → Ω → E :=
      fun m ω ↦ scheduledEpochIterate X Ftilde η (xInit ω) (fun n ↦ ξ n ω) s m;
    ∫ ω, ‖xSeq (T_k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (G1 / A_Tk) * ∫ ω, ‖xInit ω - xStar‖ ^ 2 ∂P +
        (10 * η * CM / A_Tk) *
          (∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * Γ t +
            ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * Γ t) +
        (H / A_Tk) * η ^ 2 *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) := by
  intro Lbar C ρ τM αk K0 Γ A_Tk G1 H xSeq
  have hrec := weighted_recursion_schedule P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar hmono
    hμ hμL hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1
    hIntStarSq xInit hbound hxInit_meas s T_k τk hT_k hτk hs0 hs_step hC_mu hη0 hη1 hη2
  dsimp only at hrec
  change A_Tk * ∫ ω, ‖xSeq (T_k + 1) ω - xStar‖ ^ 2 ∂P ≤
    G1 * ∫ ω, ‖xSeq 1 ω - xStar‖ ^ 2 ∂P +
      10 * η * CM *
        (∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * Γ t +
          ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * Γ t) +
      H * η ^ 2 * (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) at hrec
  have hA_pos : 0 < A_Tk := by
    have hΓ_pos : 0 < Γ T_k := by
      change 0 < merExpWeight μ η T_k
      rw [merExpWeight_def]
      exact pow_pos (by linarith [mul_nonneg hμ.le hη0]) T_k
    have hle := merCoeffA_ge_half hμ hμL hη0 hη1 T_k
    linarith
  have hinit_eq : ∫ ω, ‖xSeq 1 ω - xStar‖ ^ 2 ∂P = ∫ ω, ‖xInit ω - xStar‖ ^ 2 ∂P := rfl
  rw [← le_div_iff₀' hA_pos, hinit_eq] at hrec
  refine hrec.trans_eq ?_
  field_simp [hA_pos.ne']

/-- Weighted expected squared error decomposition specialized to epoch `k` of static-buffer MER
(`merIterate`). -/
theorem recursion_proposition {Ω Ξ E : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {X : Set E} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {F : E → E} {Ftilde : E → Ξ → E} {L L1Tilde μ σ ζ CM CB ρ1 ρ2 : ℝ}
    (hL : 0 ≤ L) (hL1 : 0 ≤ L1Tilde) (hF : IsLipschitzOnSet X F L)
    (xStar : E) (hxStar : xStar ∈ X) (hmono : IsGenStronglyMonotone X F xStar μ)
    (hμ : 0 < μ) (hμL : μ ≤ combinedLipschitz L L1Tilde)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hFtilde : IsStochasticLipschitz1 Ftilde L1Tilde)
    (ξ : ℕ → Ω → Ξ) (hξ_adapt : ∀ n, Measurable[ℱ n] (ξ n))
    (hVar : HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ)
    (hopt : HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1)
    (hCM : 0 ≤ CM) (hρ1_0 : 0 < ρ1) (hρ1_1 : ρ1 < 1)
    (hdiff : HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2)
    (hCB : 0 ≤ CB) (hρ2_0 : 0 < ρ2) (hρ2_1 : ρ2 < 1)
    (hIntStarSq : ∀ n, Integrable (fun ω ↦ ‖Ftilde xStar (ξ n ω)‖ ^ 2) P)
    {B k : ℕ} (hBk : 2 ^ k ≤ B)
    {D : ℝ} (xInit : ℕ → Ω → E) (hbound : HasBoundedDomainAndInit X xStar (xInit k) D)
    (hxInit_meas : StronglyMeasurable[ℱ 0] (xInit k))
    (hC_mu : combinedMixingConst CM CB = 0 ∨ μ ≤ 18 * combinedMixingConst CM CB)
    (η : ℕ → ℝ) (hη0 : 0 ≤ η k)
    (hη1 : η k ≤ 3 * μ / (16 * (ζ ^ 2 + 16 * combinedLipschitz L L1Tilde ^ 2)))
    (hη2 : η k ≤ 3 * μ / (8 * (alphaParam (effectiveMixingTime
      (combinedMixingConst CM CB) μ (max ρ1 ρ2)) (replayGap B k : ℝ) + 1) *
        (ζ ^ 2 + 16 * combinedLipschitz L L1Tilde ^ 2))) :
    let Lbar := combinedLipschitz L L1Tilde;
    let C := combinedMixingConst CM CB;
    let ρ := max ρ1 ρ2;
    let T_k := epochSteps k;
    let τk := replayGap B k;
    let τM := effectiveMixingTime C μ ρ;
    let αk := alphaParam τM (τk : ℝ);
    let K0 := Nat.ceil αk;
    let Γ := merExpWeight μ (η k);
    let A_Tk := merCoeffA Lbar μ (η k) T_k;
    let G1 := merCoeffG C Lbar ζ μ (η k) ρ τk T_k K0 1;
    let H := merCoeffH μ (η k) T_k K0;
    ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P ≤
      (G1 / A_Tk) * ∫ ω, ‖xInit k ω - xStar‖ ^ 2 ∂P +
        (10 * (η k) * CM / A_Tk) *
          (∑ t ∈ Finset.Icc 1 (min T_k K0), ρ ^ (t * τk - 1) * Γ t +
            ∑ t ∈ Finset.Icc (K0 + 1) T_k, ρ ^ (τM + (τk : ℝ) - 1) * Γ t) +
        (H / A_Tk) * (η k) ^ 2 *
          (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) := by
  intro Lbar C ρ T_k τk τM αk K0 Γ A_Tk G1 H
  have hT_k : 1 ≤ T_k := epochSteps_pos k
  have hτk : 1 ≤ τk := replayGap_pos hBk
  have hs0 : τk ≤ 1 * τk := by simp
  have hs_step : ∀ t, 1 ≤ t → t < T_k → t * τk + τk ≤ (t + 1) * τk :=
    fun t _ _ ↦ by ring_nf; exact le_rfl
  have hrec := recursion_proposition_schedule P ℱ hX_closed hX_conv hL hL1 hF xStar hxStar hmono
    hμ hμL hFtilde_meas hFtilde ξ hξ_adapt hVar hopt hCM hρ1_0 hρ1_1 hdiff hCB hρ2_0 hρ2_1
    hIntStarSq (xInit k) hbound hxInit_meas (fun m ↦ m * τk) T_k τk hT_k hτk hs0 hs_step
    hC_mu hη0 hη1 hη2
  have hlhs : ∫ ω, ‖scheduledEpochIterate X Ftilde (η k) (xInit k ω) (fun n ↦ ξ n ω)
      (fun m ↦ m * τk) (T_k + 1) - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have heq := scheduledEpochIterate_static_eq_merIterate X Ftilde B η (fun j ↦ xInit j ω)
      (fun n ↦ ξ n ω) k (T_k + 1)
    change ‖scheduledEpochIterate X Ftilde (η k) (xInit k ω) (fun n ↦ ξ n ω)
        (fun m ↦ m * replayGap B k) (T_k + 1) - xStar‖ ^ 2 = _
    rw [heq]
  dsimp only at hrec
  rw [hlhs] at hrec
  exact hrec

end WeightedRecursion

end Papers.arxiv_2601_01502

