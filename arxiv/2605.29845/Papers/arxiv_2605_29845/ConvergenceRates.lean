module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.StochasticSequences
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.ConvergenceSteps
public import Papers.arxiv_2605_29845.ConvergenceAnalysis

/-!
# Convergence Rates (Remark 2 and Erratum 4)

Formalizes the non-asymptotic running-minimum, Cesàro-averaged, and step-size weighted
convergence rate guarantees of Remark 2 ($\mathcal{O}(1/t)$ for consensus errors and
$\mathcal{O}(1/t^{1-\nu})$ for averaged gradients, independent of the quantization stepsizes),
together with Erratum 4 counterexamples showing that summability alone does not yield the
pointwise rates stated in Remark 2 of `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `remark2_convergence_rates`: Remark 2 non-asymptotic running-minimum, Cesàro-average, and
  step-size weighted convergence rates.
- `erratum4_summable_not_pointwise_rate`: counterexample showing $\sum_t a_t < \infty$ does not
  imply $a_t = \mathcal{O}(1/t)$.
- `erratum4_weighted_summable_not_pointwise_rate`: counterexample showing
  $\sum_t \lambda_t a_t < \infty$ does not imply $a_t = \mathcal{O}(1/t^{1-\nu})$.

## Source correspondence

- `...tex`: Section 3.1 Remark 2 and `(lim psi)`, `(lim theta)`,
  `(nabla F)`.
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology

noncomputable section

section Remark2Rates

private lemma running_min_and_cesaro_of_summable {a : ℕ → ℝ} (ha_nn : ∀ t, 0 ≤ a t)
    (ha_sum : Summable a) :
    let C := ∑' k : ℕ, a k
    0 ≤ C ∧
      (∀ t : ℕ, 1 ≤ t → (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, a k ≤ C / (t : ℝ)) ∧
      (∀ (t : ℕ) (ht : 1 ≤ t),
        (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega)) a ≤ C / (t : ℝ)) := by
  intro C
  have hC_nn : 0 ≤ C := tsum_nonneg ha_nn
  refine ⟨hC_nn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsum_le : ∑ k ∈ Finset.range t, a k ≤ C :=
      ha_sum.sum_le_tsum (Finset.range t) fun k _ ↦ ha_nn k
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg t)
  · have hne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    let m_val : ℝ := (Finset.range t).inf' hne a
    have hm_le : ∀ k ∈ Finset.range t, m_val ≤ a k := fun k hk ↦ Finset.inf'_le a hk
    have hmul_le : (t : ℝ) * m_val ≤ C := by
      calc (t : ℝ) * m_val = ∑ _k ∈ Finset.range t, m_val := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range t, a k := Finset.sum_le_sum hm_le
        _ ≤ C := ha_sum.sum_le_tsum (Finset.range t) fun k _ ↦ ha_nn k
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀' ht_pos).mpr hmul_le

private lemma weighted_avg_and_min_of_summable {w a : ℕ → ℝ} {lam0 nu : ℝ}
    (hlam0 : 0 < lam0) (_hnu : 0 ≤ nu) (ha_nn : ∀ t, 0 ≤ a t)
    (hwa_sum : Summable (fun t ↦ w t * a t))
    (hw_pos : ∀ t, 0 < w t)
    (hw_sum_ge : ∀ t : ℕ, 1 ≤ t → lam0 * (t : ℝ) ^ (1 - nu) ≤ ∑ k ∈ Finset.range t, w k) :
    let C := (∑' k : ℕ, w k * a k) / lam0
    0 ≤ C ∧
      (∀ t : ℕ, 1 ≤ t →
        (∑ k ∈ Finset.range t, w k * a k) / (∑ k ∈ Finset.range t, w k) ≤
          C / (t : ℝ) ^ (1 - nu)) ∧
      (∀ (t : ℕ) (ht : 1 ≤ t),
        (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega)) a ≤
          C / (t : ℝ) ^ (1 - nu)) := by
  intro C
  set S : ℝ := ∑' k : ℕ, w k * a k
  have hwa_nn : ∀ t, 0 ≤ w t * a t := fun t ↦ mul_nonneg (hw_pos t).le (ha_nn t)
  have hS_nn : 0 ≤ S := tsum_nonneg hwa_nn
  have hC_nn : 0 ≤ C := div_nonneg hS_nn hlam0.le
  refine ⟨hC_nn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (t : ℝ) ^ (1 - nu) := Real.rpow_pos_of_pos ht_pos _
    have hlow_pos : 0 < lam0 * (t : ℝ) ^ (1 - nu) := mul_pos hlam0 hrpow_pos
    have hsum_le : ∑ k ∈ Finset.range t, w k * a k ≤ S :=
      hwa_sum.sum_le_tsum (Finset.range t) fun k _ ↦ hwa_nn k
    have hden_ge := hw_sum_ge t ht
    have hden_pos : 0 < ∑ k ∈ Finset.range t, w k := lt_of_lt_of_le hlow_pos hden_ge
    calc (∑ k ∈ Finset.range t, w k * a k) / (∑ k ∈ Finset.range t, w k)
        ≤ S / (∑ k ∈ Finset.range t, w k) := div_le_div_of_nonneg_right hsum_le hden_pos.le
      _ ≤ S / (lam0 * (t : ℝ) ^ (1 - nu)) :=
          div_le_div_of_nonneg_left hS_nn hlow_pos hden_ge
      _ = C / (t : ℝ) ^ (1 - nu) := by dsimp [C]; rw [div_div]
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (t : ℝ) ^ (1 - nu) := Real.rpow_pos_of_pos ht_pos _
    have hne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    let m_val : ℝ := (Finset.range t).inf' hne a
    have hm_le : ∀ k ∈ Finset.range t, m_val ≤ a k := fun k hk ↦ Finset.inf'_le a hk
    have hden_ge := hw_sum_ge t ht
    have hm_nn : 0 ≤ m_val := (Finset.le_inf'_iff hne a).mpr fun k _ ↦ ha_nn k
    have hmul_le : m_val * (lam0 * (t : ℝ) ^ (1 - nu)) ≤ S := by
      calc m_val * (lam0 * (t : ℝ) ^ (1 - nu))
          ≤ m_val * ∑ k ∈ Finset.range t, w k := mul_le_mul_of_nonneg_left hden_ge hm_nn
        _ = ∑ k ∈ Finset.range t, w k * m_val := by rw [Finset.mul_sum]; congr 1; ext k; ring
        _ ≤ ∑ k ∈ Finset.range t, w k * a k :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hm_le k hk) (hw_pos k).le
        _ ≤ S := hwa_sum.sum_le_tsum (Finset.range t) fun k _ ↦ hwa_nn k
    rw [le_div_iff₀ hrpow_pos]
    exact (le_div_iff₀ hlam0).mpr (by linarith)

/-- **Remark 2 (Non-asymptotic convergence rates independent of `d_t`)**: Under Assumptions 1–4
and `HasPositiveLeftEigenvector R`, almost surely there exist finite nonnegative constants
`(C_theta, C_psi, C_grad, C_gbar)` such that for all `t ≥ 1` and all agents `i`:
1. the Cesàro averages and running minima of `‖θ_k^i - \bar{\theta}_k‖^2` and
   `‖ψ_k^i - v_i \bar{\psi}_k‖^2` decay at rate `O(1 / t)`;
2. the step-size weighted averages and running minima of `‖\nabla F(\bar{\theta}_k)‖^2` and
   `‖\bar{g}_k‖^2` decay at rate `O(1 / t^{1 - ν})`. -/
theorem remark2_convergence_rates {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    let u := leftPerronVec R C hRC
    let v := rightPerronVec R C hRC
    let barθ := fun t ω ↦ agentAvgTheta u (fun j ↦ θ t j ω)
    let barψ := fun t ω ↦ agentAvgPsi (fun j ↦ ψ t j ω)
    let gbar := fun t ω ↦ ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
      onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)
    ∀ᵐ ω ∂μ,
      (∀ i : Fin m, ∃ C_θ ≥ 0, ∃ C_ψ ≥ 0, ∀ (t : ℕ) (ht : 1 ≤ t),
        (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, ‖θ k i ω - barθ k ω‖ ^ 2 ≤ C_θ / (t : ℝ) ∧
        (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖θ k i ω - barθ k ω‖ ^ 2) ≤ C_θ / (t : ℝ) ∧
        (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, ‖ψ k i ω - v i • barψ k ω‖ ^ 2 ≤ C_ψ / (t : ℝ) ∧
        (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖ψ k i ω - v i • barψ k ω‖ ^ 2) ≤ C_ψ / (t : ℝ)) ∧
      (∃ C_grad ≥ 0, ∃ C_gbar ≥ 0, ∀ (t : ℕ) (ht : 1 ≤ t),
        (∑ k ∈ Finset.range t, algoStepSize lam0 nu k * ‖gradF (barθ k ω)‖ ^ 2) /
          (∑ k ∈ Finset.range t, algoStepSize lam0 nu k) ≤ C_grad / (t : ℝ) ^ (1 - nu) ∧
        (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖gradF (barθ k ω)‖ ^ 2) ≤ C_grad / (t : ℝ) ^ (1 - nu) ∧
        (∑ k ∈ Finset.range t, algoStepSize lam0 nu k * ‖gbar k ω‖ ^ 2) /
          (∑ k ∈ Finset.range t, algoStepSize lam0 nu k) ≤ C_gbar / (t : ℝ) ^ (1 - nu) ∧
        (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖gbar k ω‖ ^ 2) ≤ C_gbar / (t : ℝ) ^ (1 - nu)) := by
  intro u v barθ barψ gbar
  obtain ⟨hlam0, hnu1, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨_, hθ_cons, hψ_cons, hgrad_sum, hgbar_sum, _, _, _⟩ := theorem1_convergence
    hAssump1 hAssump2 hAssump3 hRC hPos hParams hProc hθ0_int hψ0_int
  have hlam_pos : ∀ k : ℕ, 0 < algoStepSize lam0 nu k := fun k ↦ by
    rw [algoStepSize_apply]; positivity
  have hlam_ge : ∀ t : ℕ, 1 ≤ t →
      lam0 * (t : ℝ) ^ (1 - nu) ≤ ∑ k ∈ Finset.range t, algoStepSize lam0 nu k :=
    fun t ht ↦ hParams.sum_algoStepSize_ge ht
  filter_upwards [hθ_cons, hψ_cons, hgrad_sum, hgbar_sum] with ω hθω hψω hgradω hgbarω
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨hCθ_nn, hθ_ces, hθ_min⟩ :=
      running_min_and_cesaro_of_summable (fun _ ↦ sq_nonneg _) (hθω i).1
    obtain ⟨hCψ_nn, hψ_ces, hψ_min⟩ :=
      running_min_and_cesaro_of_summable (fun _ ↦ sq_nonneg _) (hψω i).1
    exact ⟨_, hCθ_nn, _, hCψ_nn, fun t ht ↦ ⟨hθ_ces t ht, hθ_min t ht, hψ_ces t ht, hψ_min t ht⟩⟩
  · obtain ⟨hCg_nn, hg_avg, hg_min⟩ := weighted_avg_and_min_of_summable hlam0 (by linarith)
      (fun _ ↦ sq_nonneg _) hgradω hlam_pos hlam_ge
    obtain ⟨hCb_nn, hb_avg, hb_min⟩ := weighted_avg_and_min_of_summable hlam0 (by linarith)
      (fun _ ↦ sq_nonneg _) hgbarω hlam_pos hlam_ge
    exact ⟨_, hCg_nn, _, hCb_nn, fun t ht ↦ ⟨hg_avg t ht, hg_min t ht, hb_avg t ht, hb_min t ht⟩⟩

end Remark2Rates

section Erratum4Counterexamples

private def fourthSucc (k : ℕ) : ℕ := (k + 1) ^ 4

private lemma fourthSucc_injective : Function.Injective fourthSucc := by
  intro a b h
  have h1 := Nat.pow_left_injective (by norm_num : 4 ≠ 0) h
  omega

private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  have heq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) = polyStepSize 1 1 2 := funext fun k ↦ by
    rw [polyStepSize_apply, Real.rpow_two]
  rw [heq]
  exact (summable_polyStepSize_iff one_pos one_pos).mpr one_lt_two

private lemma summable_of_fourthSucc_factor (f : ℕ → ℝ) (hf_nn : ∀ k, 0 ≤ f k)
    (hf_sum : Summable f) [∀ t, Decidable (∃ k : ℕ, t = fourthSucc k)] :
    let g : ℕ → ℝ := fun t ↦ if h : ∃ k : ℕ, t = fourthSucc k then f (Classical.choose h) else 0
    Summable g := by
  intro g
  refine summable_of_sum_le (c := ∑' k : ℕ, f k)
    (fun t ↦ by dsimp [g]; split_ifs <;> [exact hf_nn _; exact le_rfl])
    (fun s ↦ ?_)
  let K : ℕ := s.sup id + 1
  let img : Finset ℕ := (Finset.range K).image fourthSucc
  have hsub : ∀ t ∈ s, g t ≠ 0 → t ∈ img := by
    intro t ht hne
    dsimp [g] at hne
    split_ifs at hne with h
    · obtain ⟨k, rfl⟩ := h
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      have hk1 : k + 1 ≤ fourthSucc k := by
        dsimp [fourthSucc]
        exact Nat.le_self_pow (by norm_num) (k + 1)
      have hle : fourthSucc k ≤ s.sup id := Finset.le_sup (f := id) ht
      omega
    · exact absurd rfl hne
  have hs_le : ∑ t ∈ s, g t ≤ ∑ t ∈ img, g t := by
    rw [← Finset.sum_filter_ne_zero (s := s) (f := g)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun _ _ _ ↦ by
      dsimp [g]; split_ifs <;> [exact hf_nn _; exact le_rfl])
    rcases Finset.mem_filter.mp ht with ⟨hts, hne⟩
    exact hsub t hts hne
  have himg_eq : ∑ t ∈ img, g t = ∑ k ∈ Finset.range K, f k := by
    dsimp [img]
    rw [Finset.sum_image (fun x _ y _ h ↦ fourthSucc_injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hex : ∃ m : ℕ, fourthSucc k = fourthSucc m := ⟨k, rfl⟩
    dsimp [g]
    rw [dite_eq_left hex, fourthSucc_injective (Classical.choose_spec hex).symm]
  exact hs_le.trans (himg_eq ▸ hf_sum.sum_le_tsum (Finset.range K) fun _ _ ↦ hf_nn _)

/-- **Erratum 4 (Part 1)**: Summability $\sum_t a_t < \infty$ of a nonnegative sequence does not
imply a pointwise rate $a_t = \mathcal{O}(1 / t)$. -/
theorem erratum4_summable_not_pointwise_rate :
    ∃ a : ℕ → ℝ, (∀ t, 0 ≤ a t) ∧ Summable a ∧
      ¬ (∃ C : ℝ, ∀ t ≥ 1, a t ≤ C / (t : ℝ)) ∧
      (∀ (C : ℝ) (N : ℕ), ∃ t ≥ N, C / (t : ℝ) < a t) := by
  classical
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  let a : ℕ → ℝ := fun t ↦ if h : ∃ k : ℕ, t = fourthSucc k then f (Classical.choose h) else 0
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by dsimp [a]; split_ifs <;> positivity
  have ha_sum : Summable a := summable_of_fourthSucc_factor f (fun _ ↦ by positivity)
    summable_inv_succ_sq
  have hfreq : ∀ (C : ℝ) (N : ℕ), ∃ t ≥ N, C / (t : ℝ) < a t := by
    intro C N
    let k : ℕ := max N (⌈max C 0⌉₊ + 1)
    let t : ℕ := fourthSucc k
    have hk_ge_N : N ≤ k := le_max_left _ _
    have hk_gt_C : C < (k : ℝ) + 1 := by
      have h1 : C ≤ (⌈max C 0⌉₊ : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
      have h2 : ⌈max C 0⌉₊ + 1 ≤ k := le_max_right _ _
      have h3 : ((⌈max C 0⌉₊ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h2
      linarith
    have ht_ge_k : k + 1 ≤ t := by
      dsimp [t, fourthSucc]; exact Nat.le_self_pow (by norm_num) (k + 1)
    have ht_pos : (0 : ℝ) < t := by
      exact_mod_cast (by omega : 0 < t)
    have hex : ∃ m : ℕ, t = fourthSucc m := ⟨k, rfl⟩
    have hat : a t = 1 / ((k : ℝ) + 1) ^ 2 := by
      dsimp [a]
      rw [dite_eq_left hex, fourthSucc_injective (Classical.choose_spec hex).symm]
    refine ⟨t, hk_ge_N.trans (by omega), ?_⟩
    rw [hat, div_lt_div_iff₀ ht_pos (by positivity)]
    have hmul : (C * ((k : ℝ) + 1) ^ 2) < ((k : ℝ) + 1) ^ 4 := by
      have hsq_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      calc C * ((k : ℝ) + 1) ^ 2 < ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 :=
            mul_lt_mul_of_pos_right hk_gt_C hsq_pos
        _ ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ hsq_pos.le
            have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
            nlinarith
        _ = ((k : ℝ) + 1) ^ 4 := by ring
    have ht_eq : (t : ℝ) = ((k : ℝ) + 1) ^ 4 := by
      dsimp [t, fourthSucc]; push_cast; ring
    linarith
  refine ⟨a, ha_nn, ha_sum, ?_, hfreq⟩
  rintro ⟨C, hC⟩
  obtain ⟨t, ht1, hlt⟩ := hfreq C 1
  exact not_le_of_gt hlt (hC t ht1)

/-- **Erratum 4 (Part 2)**: For any `lam0 > 0` and `nu ∈ (0, 1)`, summability
$\sum_t \lambda_t a_t < \infty$ does not imply a pointwise rate
$a_t = \mathcal{O}(1 / t^{1 - \nu})$. -/
theorem erratum4_weighted_summable_not_pointwise_rate {lam0 nu : ℝ}
    (hlam0 : 0 < lam0) (hnu0 : 0 < nu) (hnu1 : nu < 1) :
    ∃ a : ℕ → ℝ, (∀ t, 0 ≤ a t) ∧
      Summable (fun t ↦ algoStepSize lam0 nu t * a t) ∧
      ¬ (∃ C : ℝ, ∀ t ≥ 1, a t ≤ C / (t : ℝ) ^ (1 - nu)) ∧
      (∀ (C : ℝ) (N : ℕ), ∃ t ≥ N, C / (t : ℝ) ^ (1 - nu) < a t) := by
  classical
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  let a : ℕ → ℝ := fun t ↦
    if h : ∃ k : ℕ, t = fourthSucc k then
      f (Classical.choose h) / algoStepSize lam0 nu t
    else 0
  have hlam_pos : ∀ t : ℕ, 0 < algoStepSize lam0 nu t := fun t ↦ by
    rw [algoStepSize_apply]; positivity
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ by
    dsimp [a]; split_ifs
    · exact div_nonneg (by positivity) (hlam_pos t).le
    · exact le_rfl
  have hwa_eq : (fun t ↦ algoStepSize lam0 nu t * a t) =
      fun t ↦ if h : ∃ k : ℕ, t = fourthSucc k then f (Classical.choose h) else 0 := by
    ext t; dsimp [a]; split_ifs with h
    · rw [mul_div_cancel₀ _ (hlam_pos t).ne']
    · rw [mul_zero]
  have hwa_sum : Summable (fun t ↦ algoStepSize lam0 nu t * a t) := by
    rw [hwa_eq]
    exact summable_of_fourthSucc_factor f (fun _ ↦ by positivity) summable_inv_succ_sq
  have hfreq : ∀ (C : ℝ) (N : ℕ), ∃ t ≥ N, C / (t : ℝ) ^ (1 - nu) < a t := by
    intro C N
    let k : ℕ := max N (⌈max (C * lam0) 0⌉₊ + 1)
    let t : ℕ := fourthSucc k
    have hk_ge_N : N ≤ k := le_max_left _ _
    have hk_gt : C * lam0 < ((k : ℝ) + 1) ^ 2 := by
      have h1 : C * lam0 ≤ (⌈max (C * lam0) 0⌉₊ : ℝ) := (le_max_left _ 0).trans (Nat.le_ceil _)
      have h2 : ⌈max (C * lam0) 0⌉₊ + 1 ≤ k := le_max_right _ _
      have h3 : (⌈max (C * lam0) 0⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hk_gt1 : C * lam0 < (k : ℝ) + 1 := by linarith
      nlinarith
    have ht_ge_k : k + 1 ≤ t := by
      dsimp [t, fourthSucc]; exact Nat.le_self_pow (by norm_num) (k + 1)
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have ht_rpow_pos : 0 < (t : ℝ) ^ (1 - nu) := Real.rpow_pos_of_pos ht_pos _
    have hex : ∃ m : ℕ, t = fourthSucc m := ⟨k, rfl⟩
    have hat : a t = (1 / ((k : ℝ) + 1) ^ 2) / algoStepSize lam0 nu t := by
      dsimp [a]
      rw [dite_eq_left hex, fourthSucc_injective (Classical.choose_spec hex).symm]
    refine ⟨t, hk_ge_N.trans (by omega), ?_⟩
    have hlow : (t : ℝ) ^ nu ≤ ((t : ℝ) + 1) ^ nu :=
      Real.rpow_le_rpow ht_pos.le (by linarith) hnu0.le
    have hrpow_mul : (t : ℝ) ^ (1 - nu) * (t : ℝ) ^ nu = (t : ℝ) := by
      rw [← Real.rpow_add ht_pos, show (1 - nu) + nu = 1 by ring, Real.rpow_one]
    have ht_eq : (t : ℝ) = ((k : ℝ) + 1) ^ 4 := by
      dsimp [t, fourthSucc]; push_cast; ring
    have hat_eq : a t = ((t : ℝ) + 1) ^ nu / (((k : ℝ) + 1) ^ 2 * lam0) := by
      rw [hat, algoStepSize_apply]; field_simp [hlam0.ne']
    rw [hat_eq, div_lt_div_iff₀ ht_rpow_pos (by positivity)]
    have hstep1 : C * (((k : ℝ) + 1) ^ 2 * lam0) < ((k : ℝ) + 1) ^ 4 := by
      calc C * (((k : ℝ) + 1) ^ 2 * lam0) = (C * lam0) * ((k : ℝ) + 1) ^ 2 := by ring
        _ < ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 :=
            mul_lt_mul_of_pos_right hk_gt (by positivity)
        _ = ((k : ℝ) + 1) ^ 4 := by ring
    have hstep2 : (t : ℝ) ≤ (t : ℝ) ^ (1 - nu) * ((t : ℝ) + 1) ^ nu := by
      calc (t : ℝ) = (t : ℝ) ^ (1 - nu) * (t : ℝ) ^ nu := hrpow_mul.symm
        _ ≤ (t : ℝ) ^ (1 - nu) * ((t : ℝ) + 1) ^ nu :=
            mul_le_mul_of_nonneg_left hlow ht_rpow_pos.le
    linarith
  refine ⟨a, ha_nn, hwa_sum, ?_, hfreq⟩
  rintro ⟨C, hC⟩
  obtain ⟨t, ht1, hlt⟩ := hfreq C 1
  exact not_le_of_gt hlt (hC t ht1)

end Erratum4Counterexamples

end

end Papers.arxiv_2605_29845
